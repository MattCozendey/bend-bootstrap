# Naive: calls of defs in the middle of a run, and the parts of values
# ====================================================================
#
# turn.bend has the call of a value. Here is the call of a def on related
# arguments, under any frames: it ends with a related value (turn.mid from
# def.start). So a fact of Eval on data, such as the sum of two words, is a fact of
# the machine (def.data).
#
# final.bend is imported only for the fills of the laws of ../spec.bend.

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./kit.bend as K
import ./nodes.bend as N
import ./nodes2.bend as M
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./state.bend as S
import ./enter.bend as En
import ./bytes.bend as By
import ./turn.bend as Tn
import ./final.bend as Fi

# Arguments
# ---------

# v is the value of the argument t of the quantity q: a dead one is raw
def Part(+ds: List<&2, Bk.Def>, +q: Bk.Quan, -v: Cd.Val, -t: Bk.Term) -> Data:
  Sigma<&2, &2, Gh.G, g => K.P2({Bool.or(Cd.Quan.is_dead(q), Gh.full(g)) == True{} : Bool}, K.P2(Gh.wf(g, ds), K.P2({Gh.val(Nv.Sigs.of(ds), g) == v : Cd.Val}, {Gh.tm(g) == t : Bk.Term})))>

def of.part(+ds: List<&2, Bk.Def>, +q: Bk.Quan, -v: Cd.Val, -t: Bk.Term, +h: Tn.Of(ds, v, t)) -> Part(ds, q, v, t):
  (+g, +hf, +hw, +ev, +et) = h
  (g, Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hf), hw, ev, et)

# the value of a live argument
def part.of(+ds: List<&2, Bk.Def>, +q: Bk.Quan, hq: {Cd.Quan.is_dead(q) == False{} : Bool}, -v: Cd.Val, -t: Bk.Term, +h: Part(ds, q, v, t)) -> Tn.Of(ds, v, t):
  (+g, +hf, +hw, +ev, +et) = h
  (g, (%hq : {Bool.or(_, Gh.full(g)) == True{} : Bool}; hf : {Bool.or(False{}, Gh.full(g)) == True{} : Bool}), hw, ev, et)

# the machine's list vs holds the arguments xs
def Args(+ds: List<&2, Bk.Def>, xs: List<&2, El.Arg>, -vs: Cd.Val) -> Data:
  match xs:
    case Nil{}:
      {vs == Cd.Val.nil{} : Cd.Val}
    case Con{El.Arg{+q, x}, rest}:
      Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, Cd.Val, ws => K.P2({vs == N.ar(Cd.Quan.is_dead(q), v, ws) : Cd.Val}, K.P2(Part(ds, q, v, x), Args(ds, rest, ws)))>>

def len(xs: List<&2, El.Arg>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+len(rest)

# the same arguments as a ghost, the last one first
def AG(+ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -vs: Cd.Val, -t: Bk.Term, -n: Nat) -> Data:
  Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Gh.G, a => Sigma<&2, &2, Gh.G, R => K.P2(Gh.wa(Gh.G.arg{q, a, R}, ds),
    K.P2({Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}) == vs : Cd.Val}, K.P2({Gh.rt(Gh.xa(Gh.G.arg{q, a, R}), k) == t : Bk.Term}, {S.rln(R) == n : Nat})))>>>

def ap.nil(+a: Cd.Val, +x: Cd.Val, +y: Cd.Val, -ws: Cd.Val, h: {ws == Cd.Val.nil{} : Cd.Val}) -> {Cd.Val.append(a, Cd.Val.con{x, Cd.Val.con{y, Cd.Val.nil{}}}) == Cd.Val.append(Cd.Val.append(a, Cd.Val.con{x, Cd.Val.con{y, Cd.Val.nil{}}}), ws) : Cd.Val}:
  %Equal.sym(Cd.Val, ws, Cd.Val.nil{}, h) : {Cd.Val.append(a, Cd.Val.con{x, Cd.Val.con{y, Cd.Val.nil{}}}) == Cd.Val.append(Cd.Val.append(a, Cd.Val.con{x, Cd.Val.con{y, Cd.Val.nil{}}}), _) : Cd.Val}
  Equal.sym(Cd.Val, Cd.Val.append(Cd.Val.append(a, Cd.Val.con{x, Cd.Val.con{y, Cd.Val.nil{}}}), Cd.Val.nil{}), Cd.Val.append(a, Cd.Val.con{x, Cd.Val.con{y, Cd.Val.nil{}}}), En.app.assoc(a, x, y, Cd.Val.nil{}))

def ag(xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +ws: Cd.Val, +h: Args(ds, xs, ws), +hw: Gh.wa(Gh.G.arg{q, a, R}, ds), +vs: Cd.Val, ev: {Cd.Val.append(Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}), ws) == vs : Cd.Val},
  +t: Bk.Term, et: {El.Term.spine(xs, Gh.rt(Gh.xa(Gh.G.arg{q, a, R}), k)) == t : Bk.Term}, +n: Nat, en: {Nat.add(len(xs), S.rln(R)) == n : Nat}) -> AG(ds, k, vs, t, n):
  match xs:
    case Nil{}:
      +sg = Nv.Sigs.of(ds)
      (q, a, R, hw, Equal.trans(Cd.Val, Gh.vl(sg, Gh.G.arg{q, a, R}), Cd.Val.append(Gh.vl(sg, Gh.G.arg{q, a, R}), ws), vs, ap.nil(Gh.vl(sg, R), N.fl(Cd.Quan.is_dead(q)), Gh.val(sg, a), ws, h), ev), et, en)
    case Con{El.Arg{+q2, +x2}, +rest}:
      (+v, +ws2, +e, (+g, +hf, +gw, +gv, +gt), +hr) = h
      +sg = Nv.Sigs.of(ds)
      +A = {Gh.G.arg{q, a, R} : Gh.G}
      +d = Cd.Quan.is_dead(q2)
      ag(rest, ds, k, q2, g, A, ws2, hr, (hf, gw, hw), vs,
        Equal.trans(Cd.Val, Cd.Val.append(Cd.Val.append(Gh.vl(sg, A), N.ar(d, Gh.val(sg, g), Cd.Val.nil{})), ws2), Cd.Val.append(Gh.vl(sg, A), N.ar(d, Gh.val(sg, g), ws2)), vs, En.app.assoc(Gh.vl(sg, A), N.fl(d), Gh.val(sg, g), ws2),
          Equal.trans(Cd.Val, Cd.Val.append(Gh.vl(sg, A), N.ar(d, Gh.val(sg, g), ws2)), Cd.Val.append(Gh.vl(sg, A), ws), vs,
            Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.append(Gh.vl(sg, A), z), N.ar(d, Gh.val(sg, g), ws2), ws, Equal.trans(Cd.Val, N.ar(d, Gh.val(sg, g), ws2), N.ar(d, v, ws2), ws, Equal.cong(Cd.Val, Cd.Val, z => N.ar(d, z, ws2), Gh.val(sg, g), v, gv), Equal.sym(Cd.Val, ws, N.ar(d, v, ws2), e))), ev)),
        t, (%Equal.sym(Bk.Term, Gh.tm(g), x2, gt) : {El.Term.spine(rest, Bk.Term.App{q2, Gh.rt(Gh.xa(A), k), _}) == t : Bk.Term}; et : {El.Term.spine(rest, Gh.rt(Gh.xa(Gh.G.arg{q2, g, A}), k)) == t : Bk.Term}),
        n, Equal.trans(Nat, Nat.add(len(rest), 1n+S.rln(R)), 1n+Nat.add(len(rest), S.rln(R)), n, K.add_succ(len(rest), S.rln(R)), en))

def ag.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +x: Bk.Term, +xs: List<&2, El.Arg>, +vs: Cd.Val, +h: Args(ds, Con{El.Arg{q, x}, xs}, vs)) -> AG(ds, k, vs, El.Term.spine(Con{El.Arg{q, x}, xs}, Bk.Term.Ref{k}), len(xs)):
  (+v, +ws, +e, (+g, +hf, +gw, +gv, +gt), +hr) = h
  +sg = Nv.Sigs.of(ds)
  +d = Cd.Quan.is_dead(q)
  ag(xs, ds, k, q, g, Gh.G.nil{}, ws, hr, (hf, gw, {==}), vs, Equal.trans(Cd.Val, N.ar(d, Gh.val(sg, g), ws), N.ar(d, v, ws), vs, Equal.cong(Cd.Val, Cd.Val, z => N.ar(d, z, ws), Gh.val(sg, g), v, gv), Equal.sym(Cd.Val, vs, N.ar(d, v, ws), e)),
    El.Term.spine(Con{El.Arg{q, x}, xs}, Bk.Term.Ref{k}), Equal.cong(Bk.Term, Bk.Term, z => El.Term.spine(xs, Bk.Term.App{q, Bk.Term.Ref{k}, z}), Gh.tm(g), x, gt), len(xs), K.add_zero(len(xs)))

# The call of a def
# -----------------

def def.at(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), -vs: Cd.Val, -t: Bk.Term, +n: Nat, hc: S.Few(n, v), +h: AG(ds, k, vs, t, n)) -> Tn.Same(ds, kf, Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), vs, kf), t):
  (+q, +a, +R, +hw, +ev, +et, +en) = h
  (S.Cf.dc{k, v, q, a, R, Nil{}}, (hd, hw, (%Equal.sym(Nat, S.rln(R), n, en) : S.Few(_, v); hc : S.Few(S.rln(R), v)), {==}), {==},
    Equal.cong(Cd.Val, Cd.Step, z => Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), z, kf), Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}), vs, ev), et)

# The def k, a function of the body v, is called with the arguments x and xs. hc:
# its walk needs them all
def def.start(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), +q: Bk.Quan, +x: Bk.Term, +xs: List<&2, El.Arg>, hc: S.Few(len(xs), v), +vs: Cd.Val, +h: Args(ds, Con{El.Arg{q, x}, xs}, vs)) ->
  Tn.Same(ds, kf, Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), vs, kf), El.Term.spine(Con{El.Arg{q, x}, xs}, Bk.Term.Ref{k})):
  def.at(ds, kf, k, v, hd, vs, El.Term.spine(Con{El.Arg{q, x}, xs}, Bk.Term.Ref{k}), len(xs), hc, ag.of(ds, k, q, x, xs, vs, h))

# Data
# ----

def is.data(xs: List<&2, El.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{_, x}, rest}:
      By.isd(x) && is.data(rest)

# the arguments xs, as the machine's list
def dl(xs: List<&2, El.Arg>) -> Cd.Val:
  match xs:
    case Nil{}:
      Cd.Val.nil{}
    case Con{El.Arg{q, x}, rest}:
      N.ar(Cd.Quan.is_dead(q), Sp.Val.of(x), dl(rest))

def data.args(xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +h: {is.data(xs) == True{} : Bool}) -> Args(ds, xs, dl(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      (Sp.Val.of(x), dl(rest), {==}, of.part(ds, q, Sp.Val.of(x), x, Tn.data(ds, x, K.and.l(By.isd(x), is.data(rest), h))), data.args(rest, ds, K.and.r(By.isd(x), is.data(rest), h)))

# the value of data
def data.eq(+ds: List<&2, Bk.Def>, +v: Cd.Val, +u: Bk.Term, +du: {By.isd(u) == True{} : Bool}, +h: Tn.Of(ds, v, u)) -> {v == Sp.Val.of(u) : Cd.Val}:
  (+g, _, +hw, +ev, +et) = h
  +sg = Nv.Sigs.of(ds)
  Equal.trans(Cd.Val, v, Gh.val(sg, g), Sp.Val.of(u), Equal.sym(Cd.Val, Gh.val(sg, g), v, ev), Equal.trans(Cd.Val, Gh.val(sg, g), Sp.Val.of(Gh.tm(g)), Sp.Val.of(u),
    By.val.data(g, sg, ds, hw, (%Equal.sym(Bk.Term, Gh.tm(g), u, et) : {By.isd(_) == True{} : Bool}; du : {By.isd(Gh.tm(g)) == True{} : Bool})), Equal.cong(Bk.Term, Cd.Val, z => Sp.Val.of(z), Gh.tm(g), u, et)))

def def.data.of(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: Cd.Step, +u: Bk.Term, +du: {By.isd(u) == True{} : Bool}, +G: Nat, h: Sigma<&2, &2, Cd.Val, v => K.P2(Tn.To(ds, kf, s, v, G), Tn.Of(ds, v, u))>) -> Tn.To(ds, kf, s, Sp.Val.of(u), G):
  (+v, k, hv) = h
  %data.eq(ds, v, u, du, hv) : Tn.To(ds, kf, s, _, G)
  k

# what Eval gives for a call of k on data, the machine gives
def def.data(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), +q: Bk.Quan, +x: Bk.Term, +xs: List<&2, El.Arg>, hc: S.Few(len(xs), v), +hx: {is.data(Con{El.Arg{q, x}, xs}) == True{} : Bool},
  +u: Bk.Term, +du: {By.isd(u) == True{} : Bool}, +m: Nat, r: {El.Eval.run(m, ds, Some{El.Term.spine(Con{El.Arg{q, x}, xs}, Bk.Term.Ref{k})}) == Some{u} : Maybe<Bk.Term>}) ->
  Tn.To(ds, kf, Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), dl(Con{El.Arg{q, x}, xs}), kf), Sp.Val.of(u), Pg.Program.largest.go(m, ds, El.Term.spine(Con{El.Arg{q, x}, xs}, Bk.Term.Ref{k}))):
  +s = Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), dl(Con{El.Arg{q, x}, xs}), kf)
  def.data.of(ds, kf, s, u, du, Pg.Program.largest.go(m, ds, El.Term.spine(Con{El.Arg{q, x}, xs}, Bk.Term.Ref{k})), Tn.mid(ds, kf, s, El.Term.spine(Con{El.Arg{q, x}, xs}, Bk.Term.Ref{k}), def.start(ds, kf, k, v, hd, q, x, xs, hc, dl(Con{El.Arg{q, x}, xs}), data.args(Con{El.Arg{q, x}, xs}, ds, hx)), m, u, Tn.vl(ds, Sp.Val.of(u), u, Tn.data(ds, u, du)), r))

# The parts of a value
# --------------------
#
# A session goes on with a part of the last value: the k of its Do{req, k}.

def t.q(t: Bk.Term, d: Bk.Quan) -> Bk.Quan:
  match t:
    case Bk.Term.Tup{q, _, _}:
      q
    case _:
      d

def t.a(t: Bk.Term, d: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, a, _}:
      a
    case _:
      d

def t.b(t: Bk.Term, d: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, _, b}:
      b
    case _:
      d

def v.q(v: Cd.Val, d: Bk.Quan) -> Bk.Quan:
  match v:
    case Cd.Val.tup{q, _, _}:
      q
    case _:
      d

def v.a(v: Cd.Val, d: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{_, a, _}:
      a
    case _:
      d

def v.b(v: Cd.Val, d: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{_, _, b}:
      b
    case _:
      d

# from the pair tup{r, x, y} of the machine
def pair.k.t(+ds: List<&2, Bk.Def>, +r: Bk.Quan, +x: Gh.G, +y: Gh.G, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +t: Bk.Term, +hf: {Bool.and(Bool.or(Cd.Quan.is_dead(r), Gh.full(x)), Gh.full(y)) == True{} : Bool}, hw: K.P2(Gh.wf(x, ds), Gh.wf(y, ds)),
  +ev: {Cd.Val.tup{r, Gh.val(Nv.Sigs.of(ds), x), Gh.val(Nv.Sigs.of(ds), y)} == Cd.Val.tup{q, a, b} : Cd.Val}, et: {Bk.Term.Tup{r, Gh.tm(x), Gh.tm(y)} == t : Bk.Term}) ->
  Sigma<&2, &2, Bk.Term, ta => Sigma<&2, &2, Bk.Term, tb => K.P2({Bk.Term.Tup{q, ta, tb} == t : Bk.Term}, K.P2(Part(ds, q, a, ta), Tn.Of(ds, b, tb)))>>:
  (wx, wy) = hw
  +vx = Gh.val(Nv.Sigs.of(ds), x)
  +vy = Gh.val(Nv.Sigs.of(ds), y)
  +eq = {Equal.cong(Cd.Val, Bk.Quan, z => v.q(z, r), Cd.Val.tup{r, vx, vy}, Cd.Val.tup{q, a, b}, ev) : {r == q : Bk.Quan}}
  (Gh.tm(x), Gh.tm(y), (%eq : {Bk.Term.Tup{_, Gh.tm(x), Gh.tm(y)} == t : Bk.Term}; et : {Bk.Term.Tup{q, Gh.tm(x), Gh.tm(y)} == t : Bk.Term}),
    (x, (%eq : {Bool.or(Cd.Quan.is_dead(_), Gh.full(x)) == True{} : Bool}; K.and.l(Bool.or(Cd.Quan.is_dead(r), Gh.full(x)), Gh.full(y), hf) : {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}), wx,
      Equal.cong(Cd.Val, Cd.Val, z => v.a(z, a), Cd.Val.tup{r, vx, vy}, Cd.Val.tup{q, a, b}, ev), {==}),
    (y, K.and.r(Bool.or(Cd.Quan.is_dead(r), Gh.full(x)), Gh.full(y), hf), wy, Equal.cong(Cd.Val, Cd.Val, z => v.b(z, b), Cd.Val.tup{r, vx, vy}, Cd.Val.tup{q, a, b}, ev), {==}))

def pair.k.of(+ds: List<&2, Bk.Def>, -g: Gh.G, w: G2.TV<Nv.Sigs.of(ds), g>, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +t: Bk.Term, +hf: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +ev: {Gh.val(Nv.Sigs.of(ds), g) == Cd.Val.tup{q, a, b} : Cd.Val}, +et: {Gh.tm(g) == t : Bk.Term}) ->
  Sigma<&2, &2, Bk.Term, ta => Sigma<&2, &2, Bk.Term, tb => K.P2({Bk.Term.Tup{q, ta, tb} == t : Bk.Term}, K.P2(Part(ds, q, a, ta), Tn.Of(ds, b, tb)))>>:
  match w:
    case G2.TV.tup{+r, +x, +y, +e}:
      +G = {Gh.G.tup{r, x, y} : Gh.G}
      pair.k.t(ds, r, x, y, q, a, b, t, (%Equal.sym(Gh.G, G, g, e) : {Gh.full(_) == True{} : Bool}; hf : {Gh.full(G) == True{} : Bool}), (%Equal.sym(Gh.G, G, g, e) : Gh.wf(_, ds); hw : Gh.wf(G, ds)),
        (%Equal.sym(Gh.G, G, g, e) : {Gh.val(Nv.Sigs.of(ds), _) == Cd.Val.tup{q, a, b} : Cd.Val}; ev : {Gh.val(Nv.Sigs.of(ds), G) == Cd.Val.tup{q, a, b} : Cd.Val}), (%Equal.sym(Gh.G, G, g, e) : {Gh.tm(_) == t : Bk.Term}; et : {Gh.tm(G) == t : Bk.Term}))
    case G2.TV.no{_, hv}:
      K.ft(Sigma<&2, &2, Bk.Term, ta => Sigma<&2, &2, Bk.Term, tb => K.P2({Bk.Term.Tup{q, ta, tb} == t : Bk.Term}, K.P2(Part(ds, q, a, ta), Tn.Of(ds, b, tb)))>>, (%ev : {M.is_tup(_) == False{} : Bool}; hv : {True{} == False{} : Bool}))

# a pair of the machine is a pair of Eval, and its components are related
def pair.k(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +t: Bk.Term, +h: Tn.Of(ds, Cd.Val.tup{q, a, b}, t)) ->
  Sigma<&2, &2, Bk.Term, ta => Sigma<&2, &2, Bk.Term, tb => K.P2({Bk.Term.Tup{q, ta, tb} == t : Bk.Term}, K.P2(Part(ds, q, a, ta), Tn.Of(ds, b, tb)))>>:
  (+g, +hf, +hw, +ev, +et) = h
  pair.k.of(ds, g, G2.tv(g, Nv.Sigs.of(ds), ds, hw), q, a, b, t, hf, hw, ev, et)

# from the pair Tup{r, x, y} of Eval
def pair.e.t(+ds: List<&2, Bk.Def>, +r: Bk.Quan, +x: Gh.G, +y: Gh.G, +q: Bk.Quan, +ta: Bk.Term, +tb: Bk.Term, +v: Cd.Val, +hf: {Bool.and(Bool.or(Cd.Quan.is_dead(r), Gh.full(x)), Gh.full(y)) == True{} : Bool}, hw: K.P2(Gh.wf(x, ds), Gh.wf(y, ds)),
  ev: {Cd.Val.tup{r, Gh.val(Nv.Sigs.of(ds), x), Gh.val(Nv.Sigs.of(ds), y)} == v : Cd.Val}, +et: {Bk.Term.Tup{r, Gh.tm(x), Gh.tm(y)} == Bk.Term.Tup{q, ta, tb} : Bk.Term}) ->
  Sigma<&2, &2, Cd.Val, a => Sigma<&2, &2, Cd.Val, b => K.P2({Cd.Val.tup{q, a, b} == v : Cd.Val}, K.P2(Part(ds, q, a, ta), Tn.Of(ds, b, tb)))>>:
  (wx, wy) = hw
  +vx = Gh.val(Nv.Sigs.of(ds), x)
  +vy = Gh.val(Nv.Sigs.of(ds), y)
  +eq = {Equal.cong(Bk.Term, Bk.Quan, z => t.q(z, r), Bk.Term.Tup{r, Gh.tm(x), Gh.tm(y)}, Bk.Term.Tup{q, ta, tb}, et) : {r == q : Bk.Quan}}
  (vx, vy, (%eq : {Cd.Val.tup{_, vx, vy} == v : Cd.Val}; ev : {Cd.Val.tup{q, vx, vy} == v : Cd.Val}),
    (x, (%eq : {Bool.or(Cd.Quan.is_dead(_), Gh.full(x)) == True{} : Bool}; K.and.l(Bool.or(Cd.Quan.is_dead(r), Gh.full(x)), Gh.full(y), hf) : {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}), wx, {==},
      Equal.cong(Bk.Term, Bk.Term, z => t.a(z, ta), Bk.Term.Tup{r, Gh.tm(x), Gh.tm(y)}, Bk.Term.Tup{q, ta, tb}, et)),
    (y, K.and.r(Bool.or(Cd.Quan.is_dead(r), Gh.full(x)), Gh.full(y), hf), wy, {==}, Equal.cong(Bk.Term, Bk.Term, z => t.b(z, tb), Bk.Term.Tup{r, Gh.tm(x), Gh.tm(y)}, Bk.Term.Tup{q, ta, tb}, et)))

def pair.e.of(+ds: List<&2, Bk.Def>, -g: Gh.G, w: G2.TV<Nv.Sigs.of(ds), g>, +q: Bk.Quan, +ta: Bk.Term, +tb: Bk.Term, +v: Cd.Val, +hf: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +ev: {Gh.val(Nv.Sigs.of(ds), g) == v : Cd.Val}, +et: {Gh.tm(g) == Bk.Term.Tup{q, ta, tb} : Bk.Term}) ->
  Sigma<&2, &2, Cd.Val, a => Sigma<&2, &2, Cd.Val, b => K.P2({Cd.Val.tup{q, a, b} == v : Cd.Val}, K.P2(Part(ds, q, a, ta), Tn.Of(ds, b, tb)))>>:
  match w:
    case G2.TV.tup{+r, +x, +y, +e}:
      +G = {Gh.G.tup{r, x, y} : Gh.G}
      pair.e.t(ds, r, x, y, q, ta, tb, v, (%Equal.sym(Gh.G, G, g, e) : {Gh.full(_) == True{} : Bool}; hf : {Gh.full(G) == True{} : Bool}), (%Equal.sym(Gh.G, G, g, e) : Gh.wf(_, ds); hw : Gh.wf(G, ds)),
        (%Equal.sym(Gh.G, G, g, e) : {Gh.val(Nv.Sigs.of(ds), _) == v : Cd.Val}; ev : {Gh.val(Nv.Sigs.of(ds), G) == v : Cd.Val}), (%Equal.sym(Gh.G, G, g, e) : {Gh.tm(_) == Bk.Term.Tup{q, ta, tb} : Bk.Term}; et : {Gh.tm(G) == Bk.Term.Tup{q, ta, tb} : Bk.Term}))
    case G2.TV.no{ht, _}:
      K.ft(Sigma<&2, &2, Cd.Val, a => Sigma<&2, &2, Cd.Val, b => K.P2({Cd.Val.tup{q, a, b} == v : Cd.Val}, K.P2(Part(ds, q, a, ta), Tn.Of(ds, b, tb)))>>, (%et : {G2.isT(_) == False{} : Bool}; ht : {True{} == False{} : Bool}))

# a pair of Eval is a pair of the machine, and its components are related
def pair.e(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +ta: Bk.Term, +tb: Bk.Term, +v: Cd.Val, +h: Tn.Of(ds, v, Bk.Term.Tup{q, ta, tb})) ->
  Sigma<&2, &2, Cd.Val, a => Sigma<&2, &2, Cd.Val, b => K.P2({Cd.Val.tup{q, a, b} == v : Cd.Val}, K.P2(Part(ds, q, a, ta), Tn.Of(ds, b, tb)))>>:
  (+g, +hf, +hw, +ev, +et) = h
  pair.e.of(ds, g, G2.tv(g, Nv.Sigs.of(ds), ds, hw), q, ta, tb, v, hf, hw, ev, et)

# labels are equal
def l.k(t: Bk.Term, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Lab{k}:
      k
    case _:
      d

def v.k(v: Cd.Val, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match v:
    case Cd.Val.lab{k}:
      k
    case _:
      d

def lab.k.of(+ds: List<&2, Bk.Def>, -g: Gh.G, w: G2.LV<Nv.Sigs.of(ds), g>, +k: List<&2, Word(8n)>, +t: Bk.Term, +ev: {Gh.val(Nv.Sigs.of(ds), g) == Cd.Val.lab{k} : Cd.Val}, +et: {Gh.tm(g) == t : Bk.Term}) -> {Bk.Term.Lab{k} == t : Bk.Term}:
  match w:
    case G2.LV.lab{+j, +e}:
      %Equal.cong(Cd.Val, List<&2, Word(8n)>, z => v.k(z, j), Cd.Val.lab{j}, Cd.Val.lab{k}, (%Equal.sym(Gh.G, Gh.G.lab{j}, g, e) : {Gh.val(Nv.Sigs.of(ds), _) == Cd.Val.lab{k} : Cd.Val}; ev : {Cd.Val.lab{j} == Cd.Val.lab{k} : Cd.Val})) : {Bk.Term.Lab{_} == t : Bk.Term}
      (%Equal.sym(Gh.G, Gh.G.lab{j}, g, e) : {Gh.tm(_) == t : Bk.Term}; et : {Bk.Term.Lab{j} == t : Bk.Term})
    case G2.LV.no{_, hv}:
      K.ft({Bk.Term.Lab{k} == t : Bk.Term}, (%ev : {M.is_lab(_) == False{} : Bool}; hv : {True{} == False{} : Bool}))

def lab.k(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +t: Bk.Term, +h: Tn.Of(ds, Cd.Val.lab{k}, t)) -> {Bk.Term.Lab{k} == t : Bk.Term}:
  (+g, _, +hw, +ev, +et) = h
  lab.k.of(ds, g, G2.lv(g, Nv.Sigs.of(ds), ds, hw), k, t, ev, et)

def lab.e.of(+ds: List<&2, Bk.Def>, -g: Gh.G, w: G2.LV<Nv.Sigs.of(ds), g>, +k: List<&2, Word(8n)>, +v: Cd.Val, +ev: {Gh.val(Nv.Sigs.of(ds), g) == v : Cd.Val}, +et: {Gh.tm(g) == Bk.Term.Lab{k} : Bk.Term}) -> {Cd.Val.lab{k} == v : Cd.Val}:
  match w:
    case G2.LV.lab{+j, +e}:
      %Equal.cong(Bk.Term, List<&2, Word(8n)>, z => l.k(z, j), Bk.Term.Lab{j}, Bk.Term.Lab{k}, (%Equal.sym(Gh.G, Gh.G.lab{j}, g, e) : {Gh.tm(_) == Bk.Term.Lab{k} : Bk.Term}; et : {Bk.Term.Lab{j} == Bk.Term.Lab{k} : Bk.Term})) : {Cd.Val.lab{_} == v : Cd.Val}
      (%Equal.sym(Gh.G, Gh.G.lab{j}, g, e) : {Gh.val(Nv.Sigs.of(ds), _) == v : Cd.Val}; ev : {Cd.Val.lab{j} == v : Cd.Val})
    case G2.LV.no{ht, _}:
      K.ft({Cd.Val.lab{k} == v : Cd.Val}, (%et : {G2.isL(_) == False{} : Bool}; ht : {True{} == False{} : Bool}))

def lab.e(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Cd.Val, +h: Tn.Of(ds, v, Bk.Term.Lab{k})) -> {Cd.Val.lab{k} == v : Cd.Val}:
  (+g, _, +hw, +ev, +et) = h
  lab.e.of(ds, g, G2.lv(g, Nv.Sigs.of(ds), ds, hw), k, v, ev, et)

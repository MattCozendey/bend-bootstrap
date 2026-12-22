# Naive: the walk of a case tree by the machine: its result
# =========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./weight.bend as Wt
import ./walk.bend as W
import ./eval.bend as E
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./raw.bend as Rw

# the measure of u with the arguments p, before the walk
def uwP(u: Bk.Term, +es: Gh.G, p: Pd.Pn, +F: Nat) -> Nat:
  1n+Wt.uw(u, Wt.gws(es), Pd.wX(Pd.flat(p), F))

# the walk ends at the term u with the environment es and the arguments xs
def EL(tree: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -R: W.WR, -u: Bk.Term, -es: Gh.G, -xs: List<&2, Pd.AI>, -F: Nat) -> Data:
  match tree:
    case True{}:
      {R == W.WR.leaf{u, Gh.te(es), Pd.agx(xs)} : W.WR}
    case False{}:
      Cx.Pg<ds, t, w, El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n)), Wt.uw(u, Wt.gws(es), Pd.wX(xs, F))>

# it ends at the node u, with no argument left
def EW(tree: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -R: W.WR, -u: Bk.Term, -es: Gh.G, -F: Nat) -> Data:
  match tree:
    case True{}:
      {R == W.WR.waits{u, Gh.te(es)} : W.WR}
    case False{}:
      Cx.Pg<ds, t, w, El.Term.subst(u, Gh.te(es), 0n), F>

# from the machine's step s, Eval's term t with the measure w, and Eval's walk
# R, the machine and Eval both get to the end of the walk
type KW<-ds: List<&2, Bk.Def>, -sg: Nm.Trie<Nv.Sig>, -kd: List<&2, Cd.Def>, -tree: Bool, -s: Cd.Step, -t: Bk.Term, -w: Nat, -R: W.WR, -kf: List<&2, Cd.Frame>, -F: Nat> is Data:
  KW.leaf{u: Bk.Term, es: Gh.G, xs: List<&2, Pd.AI>, hs: Gh.wf(es, ds), hx: Pd.XOk(xs, tree, ds),
    k: K.KR(kd, s, Pd.stE(sg, u, es, False{}, Pd.apf(sg, xs, kf))), e: EL(tree, ds, t, w, R, u, es, xs, F)}
  KW.wait{u: Bk.Term, es: Gh.G, ht: {El.Term.takes(u) == True{} : Bool}, hs: Gh.wf(es, ds),
    k: K.KR(kd, s, Cd.Step.ret(Pd.clo(sg, u, es, tree), kf)), e: EW(tree, ds, t, w, R, u, es, F)}
  KW.none{k: K.KR(kd, s, Cd.Step.stuck{}), e: Ev.EN(tree, ds, t, R)}

# the walk of u with the arguments p
def KWof(-ds: List<&2, Bk.Def>, -sg: Nm.Trie<Nv.Sig>, -kd: List<&2, Cd.Def>, -tree: Bool, -kf: List<&2, Cd.Frame>, -F: Nat, -u: Bk.Term, -es: Gh.G, -p: Pd.Pn, -w: Nat) -> Data:
  KW<ds, sg, kd, tree, Pd.stP(sg, u, es, tree, p, kf), El.Term.spine(Pd.ag(p), El.Term.subst(u, Gh.te(es), 0n)), w, W.WP(u, Gh.te(es), Pd.ag(p)), kf, F>

def IH(-u: Bk.Term, -ds: List<&2, Bk.Def>, -sg: Nm.Trie<Nv.Sig>, -kd: List<&2, Cd.Def>, -tree: Bool, -kf: List<&2, Cd.Frame>, -F: Nat) -> Type:
  @+es: Gh.G -> @+p: Pd.Pn -> @+hs: Gh.wf(es, ds) -> @+hp: Pd.POk(p, tree, ds) -> @hf: Pd.Fit(p, u) -> KWof(ds, sg, kd, tree, kf, F, u, es, p, uwP(u, es, p, F))

# Moves before the walk
# ---------------------

# a move of Eval, or of the walk, from t and R to t2 and R2
def LK(tree: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -R: W.WR, -t2: Bk.Term, -w2: Nat, -R2: W.WR) -> Data:
  match tree:
    case True{}:
      {R == R2 : W.WR}
    case False{}:
      Cx.Pg<ds, t, w, t2, w2>

def lk.es(tree: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -R: W.WR, -t2: Bk.Term, -w2: Nat, -R2: W.WR, e: Ev.ES(tree, ds, t, R, t2, R2)) -> LK(tree, ds, t, w, R, t2, w2, R2):
  match tree:
    case True{}:
      e
    case False{}:
      Cx.Pg.steps{0n, e}

def el.map(tree: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -R: W.WR, -t2: Bk.Term, -w2: Nat, -R2: W.WR, +u: Bk.Term, +es: Gh.G, +xs: List<&2, Pd.AI>, +F: Nat,
  l: LK(tree, ds, t, w, R, t2, w2, R2), e: EL(tree, ds, t2, w2, R2, u, es, xs, F)) -> EL(tree, ds, t, w, R, u, es, xs, F):
  match tree:
    case True{}:
      Equal.trans(W.WR, R, R2, W.WR.leaf{u, Gh.te(es), Pd.agx(xs)}, l, e)
    case False{}:
      Cx.pg.trans(ds, t, w, t2, w2, El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n)), Wt.uw(u, Wt.gws(es), Pd.wX(xs, F)), l, e)

def ew.map(tree: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -R: W.WR, -t2: Bk.Term, -w2: Nat, -R2: W.WR, +u: Bk.Term, +es: Gh.G, +F: Nat,
  l: LK(tree, ds, t, w, R, t2, w2, R2), e: EW(tree, ds, t2, w2, R2, u, es, F)) -> EW(tree, ds, t, w, R, u, es, F):
  match tree:
    case True{}:
      Equal.trans(W.WR, R, R2, W.WR.waits{u, Gh.te(es)}, l, e)
    case False{}:
      Cx.pg.trans(ds, t, w, t2, w2, El.Term.subst(u, Gh.te(es), 0n), F, l, e)

def stk.pg(+ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -t2: Bk.Term, -w2: Nat, l: Cx.Pg<ds, t, w, t2, w2>, h: Ev.Stk(ds, t2)) -> Ev.Stk(ds, t):
  match l:
    case Cx.Pg.steps{+j, e}:
      (+i, +v, g, n) = h
      (1n+Nat.add(j, i), v,
        Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(1n+j, i), ds, Some{t}), El.Eval.run(i, ds, El.Eval.run(1n+j, ds, Some{t})), Some{v}, Cx.run.add(1n+j, i, ds, Some{t}),
          (%Equal.sym(Maybe<Bk.Term>, El.Eval.run(1n+j, ds, Some{t}), Some{t2}, e) : {El.Eval.run(i, ds, _) == Some{v} : Maybe<Bk.Term>}; g : {El.Eval.run(i, ds, El.Eval.run(1n+j, ds, Some{t})) == Some{v} : Maybe<Bk.Term>})), n)
    case Cx.Pg.same{e, _, _}:
      %Equal.sym(Bk.Term, t, t2, e) : Ev.Stk(ds, _)
      h

def en.map(tree: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -R: W.WR, -t2: Bk.Term, -w2: Nat, -R2: W.WR,
  l: LK(tree, ds, t, w, R, t2, w2, R2), e: Ev.EN(tree, ds, t2, R2)) -> Ev.EN(tree, ds, t, R):
  match tree:
    case True{}:
      Equal.trans(W.WR, R, R2, W.WR.none{}, l, e)
    case False{}:
      stk.pg(ds, t, w, t2, w2, l, e)

def kw.map(-sg: Nm.Trie<Nv.Sig>, -kf: List<&2, Cd.Frame>, +tree: Bool, +ds: List<&2, Bk.Def>, +kd: List<&2, Cd.Def>, +s: Cd.Step, +t: Bk.Term, -w: Nat, -R: W.WR, -s2: Cd.Step, -t2: Bk.Term, -w2: Nat, -R2: W.WR, +F: Nat,
  k: K.KR(kd, s, s2), l: LK(tree, ds, t, w, R, t2, w2, R2), r: KW<ds, sg, kd, tree, s2, t2, w2, R2, kf, F>) -> KW<ds, sg, kd, tree, s, t, w, R, kf, F>:
  match r:
    case KW.leaf{+u, +es, +xs, hs, hx, k2, e}:
      KW.leaf{u, es, xs, hs, hx, K.kr.trans(kd, s, s2, Pd.stE(sg, u, es, False{}, Pd.apf(sg, xs, kf)), k, k2), el.map(tree, ds, t, w, R, t2, w2, R2, u, es, xs, F, l, e)}
    case KW.wait{+u, +es, ht, hs, k2, e}:
      KW.wait{u, es, ht, hs, K.kr.trans(kd, s, s2, Cd.Step.ret(Pd.clo(sg, u, es, tree), kf), k, k2), ew.map(tree, ds, t, w, R, t2, w2, R2, u, es, F, l, e)}
    case KW.none{k2, e}:
      KW.none{K.kr.trans(kd, s, s2, Cd.Step.stuck{}, k, k2), en.map(tree, ds, t, w, R, t2, w2, R2, l, e)}

# Nodes with no argument
# ----------------------

# no argument waits
def nil(p: Pd.Pn) -> Bool:
  match p:
    case Pd.Pn.args{Nil{}}:
      True{}
    case _:
      False{}

def uw.nd(u: Bk.Term, +ws: List<&2, Nat>, +a: Nat, h: {El.Term.takes(u) == True{} : Bool}) -> {Wt.uw(u, ws, a) == 1n+a : Nat}:
  match u:
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Var{+z0}:
      K.ff({Wt.uw(Bk.Term.Var{z0}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Ref{z0}:
      K.ff({Wt.uw(Bk.Term.Ref{z0}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Ann{z0, z1}:
      K.ff({Wt.uw(Bk.Term.Ann{z0, z1}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Let{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.Let{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Typ{z0}:
      K.ff({Wt.uw(Bk.Term.Typ{z0}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Min{z0, z1}:
      K.ff({Wt.uw(Bk.Term.Min{z0, z1}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.All{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.All{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.App{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.App{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Sig{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.Sig{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Tup{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.Tup{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Enu{z0}:
      K.ff({Wt.uw(Bk.Term.Enu{z0}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Lab{z0}:
      K.ff({Wt.uw(Bk.Term.Lab{z0}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Eql{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.Eql{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Rfl{}:
      K.ff({Wt.uw(Bk.Term.Rfl{}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Rwt{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.Rwt{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)

def wait.e(tree: Bool, -ds: List<&2, Bk.Def>, +u: Bk.Term, +es: Gh.G, +w: Nat, +F: Nat, +ht: {El.Term.takes(u) == True{} : Bool}, hw: {w == uwP(u, es, Pd.Pn.args{Nil{}}, F) : Nat}) ->
  EW(tree, ds, El.Term.subst(u, Gh.te(es), 0n), w, W.WP(u, Gh.te(es), Nil{}), u, es, F):
  match tree:
    case True{}:
      G2.node.waits(u, Gh.te(es), ht)
    case False{}:
      Cx.Pg.same{{==}, 1n, Equal.trans(Nat, w, 1n+Wt.uw(u, Wt.gws(es), F), 2n+F, hw, Equal.cong(Nat, Nat, n => 1n+n, Wt.uw(u, Wt.gws(es), F), 1n+F, uw.nd(u, Wt.gws(es), F, ht)))}

# the walk waits at once
def k.wait(+u: Bk.Term, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, -kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +es: Gh.G, +w: Nat,
  hs: Gh.wf(es, ds), +ht: {El.Term.takes(u) == True{} : Bool}, hw: {w == uwP(u, es, Pd.Pn.args{Nil{}}, F) : Nat}) -> KWof(ds, sg, kd, tree, kf, F, u, es, Pd.Pn.args{Nil{}}, w):
  KW.wait{u, es, ht, hs, K.kr.of1(kd, Pd.stE(sg, u, es, tree, kf), Cd.Step.ret(Pd.clo(sg, u, es, tree), kf), Rw.clo.run(u, sg, es, tree, kd, kf, ht)), wait.e(tree, ds, u, es, w, F, ht, hw)}

# Values
# ------

def imp.mk(b: Bool, -A: Data, f: @e: {b == True{} : Bool} -> A) -> Gh.Imp(b, A):
  match b:
    case True{}:
      f({==})
    case False{}:
      {==}

def vl.imp(+x: Gh.G, +ds: List<&2, Bk.Def>, +h: Gh.wf(x, ds)) -> Gh.Imp(Gh.full(x), E.Vl(ds, Gh.tm(x))):
  imp.mk(Gh.full(x), E.Vl(ds, Gh.tm(x)), e => G2.vl.full(x, ds, h, e))

# an argument that is as it should be has no step to take
def vx.of(tree: Bool, +t: Bool, +q: Bk.Quan, +x: Gh.G, +ds: List<&2, Bk.Def>, h: Pd.IOk(tree, t, q, x, ds)) -> Ev.Vx(tree, ds, q, Gh.tm(x)):
  match tree:
    case True{}:
      {==}
    case False{}:
      (hv, hw) = h
      G2.lv.or(q, Gh.full(x), ds, Gh.tm(x), hv, vl.imp(x, ds, hw))

def vx.q(tree: Bool, +q: Bk.Quan, -ds: List<&2, Bk.Def>, -x: Bk.Term, h: Ev.Vx(tree, ds, Bk.Quan.Q1{}, x)) -> Ev.Vx(tree, ds, q, x):
  match tree:
    case True{}:
      {==}
    case False{}:
      Pd.or.r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}), h)

def vx.f(fs: List<&2, Pd.FI>, +t: Bool, +ds: List<&2, Bk.Def>, h: Pd.FOk(fs, False{}, t, ds)) -> {El.Eval.vals(ds, Pd.bt(fs), False{}) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Pd.FI{+r, +a}, +rest}:
      (_, hi, hr) = h
      K.and.i(Bool.or(Bool.not(El.Quan.live(r)), El.Eval.vals(ds, Gh.tm(a), False{})), El.Eval.vals(ds, Pd.bt(rest), False{}), vx.q(False{}, r, ds, Gh.tm(a), vx.of(False{}, t, Bk.Quan.Q1{}, a, ds, hi)), vx.f(rest, t, ds, hr))

# so has the pair of fields
def vx.fds(tree: Bool, +fs: List<&2, Pd.FI>, +t: Bool, +q: Bk.Quan, +ds: List<&2, Bk.Def>, h: Pd.FOk(fs, tree, t, ds)) -> Ev.Vx(tree, ds, q, Pd.bt(fs)):
  match tree:
    case True{}:
      {==}
    case False{}:
      Pd.or.r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, Pd.bt(fs), False{}), vx.f(fs, t, ds, h))

def iok.q1(+tree: Bool, +t: Bool, q: Bk.Quan, +x: Gh.G, -ds: List<&2, Bk.Def>, hq: {Cd.Quan.is_dead(q) == False{} : Bool}, h: Pd.IOk(tree, t, q, x, ds)) -> Pd.IOk(tree, t, Bk.Quan.Q1{}, x, ds):
  match q:
    case Bk.Quan.Q0{}:
      K.ft(Pd.IOk(tree, t, Bk.Quan.Q1{}, x, ds), hq)
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

# Binders
# -------

def lives.eq(p: Bk.Quan, q: Bk.Quan) -> {El.Quan.lives_as(p, q) == Cd.Bool.is_eq(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def eq.sym(a: Bool, b: Bool) -> {Cd.Bool.is_eq(a, b) == Cd.Bool.is_eq(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def binds.t(+p: Bk.Quan, +q: Bk.Quan, -x: Bk.Term, hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)) == True{} : Bool}, hf: {El.Quan.fits(p, x) == True{} : Bool}) -> {El.Quan.binds(p, q, x) == True{} : Bool}:
  K.and.i(El.Quan.lives_as(p, q), El.Quan.fits(p, x), Equal.trans(Bool, El.Quan.lives_as(p, q), Cd.Bool.is_eq(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)), True{}, lives.eq(p, q), hd), hf)

def binds.d(+p: Bk.Quan, +q: Bk.Quan, -x: Bk.Term, hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)) == False{} : Bool}) -> {El.Quan.binds(p, q, x) == False{} : Bool}:
  %Equal.sym(Bool, El.Quan.lives_as(p, q), False{}, Equal.trans(Bool, El.Quan.lives_as(p, q), Cd.Bool.is_eq(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)), False{}, lives.eq(p, q), hd)) :
    {Bool.and(_, El.Quan.fits(p, x)) == False{} : Bool}
  {==}

def binds.f(+p: Bk.Quan, +q: Bk.Quan, -x: Bk.Term, hf: {El.Quan.fits(p, x) == False{} : Bool}) -> {El.Quan.binds(p, q, x) == False{} : Bool}:
  %Equal.sym(Bool, El.Quan.fits(p, x), False{}, hf) : {Bool.and(El.Quan.lives_as(p, q), _) == False{} : Bool}
  E.and.f(El.Quan.lives_as(p, q))

# the value of a Lam's variable
def con.ok(d0: Bool, d: Bool, t: Bool, tree: Bool, -fx: Bool, hd: {d0 == d : Bool}, h: {Bool.or(tree && t, Bool.or(d, fx)) == True{} : Bool}, -rest: List<&2, Nv.Pend>) ->
  {Bool.or(Nv.Lam.is_raw(d0, Con{Nv.Pend.arg{t}, rest}), fx) == True{} : Bool}:
  match d0 d t tree:
    case True{} _ _ _:
      {==}
    case False{} _ True{} _:
      {==}
    case False{} True{} False{} _:
      K.ff({fx == True{} : Bool}, hd)
    case False{} False{} False{} True{}:
      h
    case False{} False{} False{} False{}:
      h

def con.ok2(d0: Bool, d: Bool, t: Bool, tree: Bool, -fx: Bool, hd: {d0 == d : Bool}, h: {Bool.or(tree && t, Bool.or(d, fx)) == True{} : Bool}, -rest: List<&2, Nv.Pend>) ->
  {Bool.or(Nv.Lam.is_raw(d0, Con{Nv.Pend.two{t}, rest}), fx) == True{} : Bool}:
  match d0 d t tree:
    case True{} _ _ _:
      {==}
    case False{} _ True{} _:
      {==}
    case False{} True{} False{} _:
      K.ff({fx == True{} : Bool}, hd)
    case False{} False{} False{} True{}:
      h
    case False{} False{} False{} False{}:
      h

def con.ok3(d0: Bool, d: Bool, t: Bool, tree: Bool, -fx: Bool, hd: {d0 == d : Bool}, h: {Bool.or(tree && t, Bool.or(d, fx)) == True{} : Bool}, -rest: List<&2, Nv.Pend>) ->
  {Bool.or(Nv.Lam.is_raw(d0, Con{Nv.Pend.field{t}, rest}), fx) == True{} : Bool}:
  match d0 d t tree:
    case True{} _ _ _:
      {==}
    case False{} _ True{} _:
      {==}
    case False{} True{} False{} _:
      K.ff({fx == True{} : Bool}, hd)
    case False{} False{} False{} True{}:
      h
    case False{} False{} False{} False{}:
      h

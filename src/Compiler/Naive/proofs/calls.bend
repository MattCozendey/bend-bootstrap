# Naive: calls that start in the middle of a run
# ===============================================
#
# The theorems of fwd.bend and bwd.bend hold from any state that is Ok, on any
# frames kf. Here they are for the call of a value g: one that an earlier run
# gave, or a def (Gh.G.ref).
#
# final.bend is imported only for the fills of the laws of ../spec.bend.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./eval.bend as E
import ./pend.bend as Pd
import ../spec.bend as Sp
import ./state.bend as S
import ./state3.bend as S3
import ./fwd.bend as Fw
import ./bwd.bend as Bw
import ./bytes.bend as By
import ./sima.bend as Sa
import ./sims.bend as Ss
import ./sigs.bend as Sg
import ./final.bend as Fi

# Lists of values
# ---------------

def or.live(q: Bk.Quan) -> {Bool.or(Cd.Quan.is_dead(q), Bool.not(False{})) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# the call of g with the values x and xs
def cs(g: Gh.G, q: Bk.Quan, x: Gh.G, xs: List<&2, Pd.AI>) -> S.Cf:
  S.Cf.cal{g, q, x, Sa.apfs(False{}, xs, Nil{})}

def cs.ok(-ds: List<&2, Bk.Def>, +g: Gh.G, hg: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, ha: S.AOk(Con{Pd.AI{False{}, q, x}, xs}, False{}, ds)) -> S.Ok(cs(g, q, x, xs), ds):
  ((h1, h2), h3) = ha
  (hg, hw, h1, h2, Sa.apfs.ok(False{}, xs, Nil{}, ds, h3, {==}))

def cs.k(+sg: Nm.Trie<Nv.Sig>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>) -> {Cd.Step.apply(False{}, Gh.val(sg, g), Pd.plx(sg, Con{Pd.AI{False{}, q, x}, xs}), kf) == S.kst(sg, cs(g, q, x, xs), kf) : Cd.Step}:
  Equal.trans(Cd.Step, Cd.Step.apply(False{}, Gh.val(sg, g), Pd.plx(sg, Con{Pd.AI{False{}, q, x}, xs}), kf), Cd.Step.app(Cd.Quan.is_dead(q), Gh.val(sg, g), Gh.val(sg, x), Cd.Step.apply.rest(False{}, Pd.plx(sg, xs), kf)), S.kst(sg, cs(g, q, x, xs), kf),
    Sa.ap.step(q, False{}, or.live(q), Gh.val(sg, g), Gh.val(sg, x), Pd.plx(sg, xs), kf),
    Equal.cong(List<&2, Cd.Frame>, Cd.Step, z => Cd.Step.app(Cd.Quan.is_dead(q), Gh.val(sg, g), Gh.val(sg, x), z), Cd.Step.apply.rest(False{}, Pd.plx(sg, xs), kf), S.kfs(sg, Sa.apfs(False{}, xs, Nil{}), kf), Sa.apfs.k(False{}, xs, sg, Nil{}, kf)))

def cs.tm(-g: Gh.G, -q: Bk.Quan, -x: Gh.G, +xs: List<&2, Pd.AI>) -> {El.Term.spine(Pd.agx(Con{Pd.AI{False{}, q, x}, xs}), Gh.tm(g)) == S.tms(cs(g, q, x, xs)) : Bk.Term}:
  Sa.apfs.tm(False{}, xs, Nil{}, Bk.Term.App{q, Gh.tm(g), Gh.tm(x)})

def cs.al(-g: Gh.G, -q: Bk.Quan, -x: Gh.G, +xs: List<&2, Pd.AI>) -> {True{} == S.als(cs(g, q, x, xs)) : Bool}:
  Sa.apfs.al(False{}, xs, Nil{})

# Calls of values
# ---------------

# what the machine gives, Eval gives; e: a value or wrong{}, so that it is never wrong{}
def call.sound(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, hg: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, ha: S.AOk(Con{Pd.AI{False{}, q, x}, xs}, False{}, ds), +n: Nat, +e: Cd.Step, +he: {S3.nx(e) == False{} : Bool},
  r: {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.apply(False{}, Gh.val(Nv.Sigs.of(ds), g), Pd.plx(Nv.Sigs.of(ds), Con{Pd.AI{False{}, q, x}, xs}), kf)) == e : Cd.Step}) -> Fw.So(True{}, ds, kf, El.Term.spine(Pd.agx(Con{Pd.AI{False{}, q, x}, xs}), Gh.tm(g)), e):
  %Equal.sym(Bk.Term, El.Term.spine(Pd.agx(Con{Pd.AI{False{}, q, x}, xs}), Gh.tm(g)), S.tms(cs(g, q, x, xs)), cs.tm(g, q, x, xs)) : Fw.So(True{}, ds, kf, _, e)
  %Equal.sym(Bool, True{}, S.als(cs(g, q, x, xs)), cs.al(g, q, x, xs)) : Fw.So(_, ds, kf, S.tms(cs(g, q, x, xs)), e)
  Fw.sound(n, ds, kf, e, he, cs(g, q, x, xs), cs.ok(ds, g, hg, hw, q, x, xs, ha), (%cs.k(Nv.Sigs.of(ds), kf, g, q, x, xs) : {Cd.State.run(n, Nv.Book.code(ds), _) == e : Cd.Step}; r : {Cd.State.run(n, Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), cs(g, q, x, xs), kf)) == e : Cd.Step}))

# what Eval gives, the machine gives
def call.complete(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, hg: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, ha: S.AOk(Con{Pd.AI{False{}, q, x}, xs}, False{}, ds), +u: Bk.Term, +hv: E.Vl(ds, u), +m: Nat,
  r: {El.Eval.run(m, ds, Some{El.Term.spine(Pd.agx(Con{Pd.AI{False{}, q, x}, xs}), Gh.tm(g))}) == Some{u} : Maybe<Bk.Term>}) -> Bw.Co(ds, kf, Cd.Step.apply(False{}, Gh.val(Nv.Sigs.of(ds), g), Pd.plx(Nv.Sigs.of(ds), Con{Pd.AI{False{}, q, x}, xs}), kf), u):
  %Equal.sym(Cd.Step, Cd.Step.apply(False{}, Gh.val(Nv.Sigs.of(ds), g), Pd.plx(Nv.Sigs.of(ds), Con{Pd.AI{False{}, q, x}, xs}), kf), S.kst(Nv.Sigs.of(ds), cs(g, q, x, xs), kf), cs.k(Nv.Sigs.of(ds), kf, g, q, x, xs)) : Bw.Co(ds, kf, _, u)
  Bw.complete(m, S.mw(cs(g, q, x, xs)), ds, kf, cs(g, q, x, xs), cs.ok(ds, g, hg, hw, q, x, xs, ha), Equal.sym(Bool, True{}, S.als(cs(g, q, x, xs)), cs.al(g, q, x, xs)), u, hv,
    (m, 0n, {==}, (%cs.tm(g, q, x, xs) : {El.Eval.run(m, ds, Some{_}) == Some{u} : Maybe<Bk.Term>}; r : {El.Eval.run(m, ds, Some{S.tms(cs(g, q, x, xs))}) == Some{u} : Maybe<Bk.Term>})), (0n, {==}))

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

# the value g is the pair of x, whose term is a, and y, whose term is b
type PV<-ds: List<&2, Bk.Def>, -g: Gh.G, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term> is Data:
  PV.mk{x: Gh.G, y: Gh.G, e: {Gh.G.tup{q, x, y} == g : Gh.G}, ta: {Gh.tm(x) == a : Bk.Term}, tb: {Gh.tm(y) == b : Bk.Term},
    hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, wx: Gh.wf(x, ds), hy: {Gh.full(y) == True{} : Bool}, wy: Gh.wf(y, ds)}

def pair.mk(+ds: List<&2, Bk.Def>, +x: Gh.G, +y: Gh.G, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +hf: {Bool.and(Bool.or(Cd.Quan.is_dead(r), Gh.full(x)), Gh.full(y)) == True{} : Bool}, hw: K.P2(Gh.wf(x, ds), Gh.wf(y, ds)), +e: {Bk.Term.Tup{r, Gh.tm(x), Gh.tm(y)} == Bk.Term.Tup{q, a, b} : Bk.Term}) -> PV<ds, Gh.G.tup{r, x, y}, q, a, b>:
  (wx, wy) = hw
  +eq = {Equal.cong(Bk.Term, Bk.Quan, z => t.q(z, r), Bk.Term.Tup{r, Gh.tm(x), Gh.tm(y)}, Bk.Term.Tup{q, a, b}, e) : {r == q : Bk.Quan}}
  PV.mk{x, y, Equal.cong(Bk.Quan, Gh.G, z => Gh.G.tup{z, x, y}, q, r, Equal.sym(Bk.Quan, r, q, eq)),
    Equal.cong(Bk.Term, Bk.Term, z => t.a(z, a), Bk.Term.Tup{r, Gh.tm(x), Gh.tm(y)}, Bk.Term.Tup{q, a, b}, e),
    Equal.cong(Bk.Term, Bk.Term, z => t.b(z, a), Bk.Term.Tup{r, Gh.tm(x), Gh.tm(y)}, Bk.Term.Tup{q, a, b}, e),
    (%eq : {Bool.or(Cd.Quan.is_dead(_), Gh.full(x)) == True{} : Bool}; K.and.l(Bool.or(Cd.Quan.is_dead(r), Gh.full(x)), Gh.full(y), hf) : {Bool.or(Cd.Quan.is_dead(r), Gh.full(x)) == True{} : Bool}), wx,
    K.and.r(Bool.or(Cd.Quan.is_dead(r), Gh.full(x)), Gh.full(y), hf), wy}

def pair.go(+ds: List<&2, Bk.Def>, +g: Gh.G, hf: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +e: {Gh.tm(g) == Bk.Term.Tup{q, a, b} : Bk.Term}, t: G2.TV<Nv.Sigs.of(ds), g>) -> PV<ds, g, q, a, b>:
  match t:
    case G2.TV.tup{+r, +x, +y, +eg}:
      %eg : PV<ds, _, q, a, b>
      pair.mk(ds, x, y, q, r, a, b, (%Equal.sym(Gh.G, Gh.G.tup{r, x, y}, g, eg) : {Gh.full(_) == True{} : Bool}; hf : {Gh.full(Gh.G.tup{r, x, y}) == True{} : Bool}),
        (%Equal.sym(Gh.G, Gh.G.tup{r, x, y}, g, eg) : Gh.wf(_, ds); hw : Gh.wf(Gh.G.tup{r, x, y}, ds)),
        (%Equal.sym(Gh.G, Gh.G.tup{r, x, y}, g, eg) : {Gh.tm(_) == Bk.Term.Tup{q, a, b} : Bk.Term}; e : {Gh.tm(Gh.G.tup{r, x, y}) == Bk.Term.Tup{q, a, b} : Bk.Term}))
    case G2.TV.no{ht, _}:
      K.ft(PV<ds, g, q, a, b>, (%e : {G2.isT(_) == False{} : Bool}; ht : {G2.isT(Gh.tm(g)) == False{} : Bool}))

# a value whose term is a pair is the pair of two values
def pair.of(+ds: List<&2, Bk.Def>, +g: Gh.G, hf: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +e: {Gh.tm(g) == Bk.Term.Tup{q, a, b} : Bk.Term}) -> PV<ds, g, q, a, b>:
  pair.go(ds, g, hf, hw, q, a, b, e, G2.tv(g, Nv.Sigs.of(ds), ds, hw))

# Facts of Eval on data
# ---------------------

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

def da(xs: List<&2, El.Arg>) -> List<&2, Pd.AI>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{El.Arg{q, x}, rest}:
      Con{Pd.AI{False{}, q, By.gd(x)}, da(rest)}

type DA<-xs: List<&2, El.Arg>, -sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>> is Data:
  DA.mk{ht: {Pd.agx(da(xs)) == xs : List<&2, El.Arg>}, hv: {Pd.plx(sg, da(xs)) == dl(xs) : Cd.Val}, ho: S.AOk(da(xs), False{}, ds)}

def or.r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def da.con(+q: Bk.Quan, +x: Bk.Term, +xs: List<&2, El.Arg>, +sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, a: By.GD<x, sg, ds>, b: DA<xs, sg, ds>) -> DA<Con{El.Arg{q, x}, xs}, sg, ds>:
  match a b:
    case By.GD.mk{t1, v1, f1, w1} DA.mk{t2, v2, o2}:
      DA.mk{(%Equal.sym(Bk.Term, Gh.tm(By.gd(x)), x, t1) : {Con{El.Arg{q, _}, Pd.agx(da(xs))} == Con{El.Arg{q, x}, xs} : List<&2, El.Arg>}; (%Equal.sym(List<&2, El.Arg>, Pd.agx(da(xs)), xs, t2) : {Con{El.Arg{q, x}, _} == Con{El.Arg{q, x}, xs} : List<&2, El.Arg>}; {==} : {Con{El.Arg{q, x}, Pd.agx(da(xs))} == Con{El.Arg{q, x}, xs} : List<&2, El.Arg>}) : {Pd.agx(da(Con{El.Arg{q, x}, xs})) == Con{El.Arg{q, x}, xs} : List<&2, El.Arg>}),
        (%v1 : {N.ar(Cd.Quan.is_dead(q), Gh.val(sg, By.gd(x)), Pd.plx(sg, da(xs))) == N.ar(Cd.Quan.is_dead(q), _, dl(xs)) : Cd.Val}; (%v2 : {N.ar(Cd.Quan.is_dead(q), Gh.val(sg, By.gd(x)), Pd.plx(sg, da(xs))) == N.ar(Cd.Quan.is_dead(q), Gh.val(sg, By.gd(x)), _) : Cd.Val}; {==} : {N.ar(Cd.Quan.is_dead(q), Gh.val(sg, By.gd(x)), Pd.plx(sg, da(xs))) == N.ar(Cd.Quan.is_dead(q), Gh.val(sg, By.gd(x)), dl(xs)) : Cd.Val}) : {Pd.plx(sg, da(Con{El.Arg{q, x}, xs})) == dl(Con{El.Arg{q, x}, xs}) : Cd.Val}),
        ((or.r(Cd.Quan.is_dead(q), Gh.full(By.gd(x)), f1), w1), o2)}

def da.ok(xs: List<&2, El.Arg>, +sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, +h: {is.data(xs) == True{} : Bool}) -> DA<xs, sg, ds>:
  match xs:
    case Nil{}:
      DA.mk{{==}, {==}, {==}}
    case Con{El.Arg{+q, +x}, +rest}:
      da.con(q, x, rest, sg, ds, By.gd.ok(x, sg, ds, K.and.l(By.isd(x), is.data(rest), h)), da.ok(rest, sg, ds, K.and.r(By.isd(x), is.data(rest), h)))

def data.vl(u: Bk.Term, +ds: List<&2, Bk.Def>, +h: {By.isd(u) == True{} : Bool}) -> E.Vl(ds, u):
  match u:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      K.and.i(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), El.Eval.vals(ds, b, False{}),
        or.r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{}), data.vl(a, ds, K.and.l(By.isd(a), By.isd(b), h))), data.vl(b, ds, K.and.r(By.isd(a), By.isd(b), h)))
    case Bk.Term.Var{+z0}:
      K.ff(E.Vl(ds, Bk.Term.Var{z0}), h)
    case Bk.Term.Ref{+z0}:
      K.ff(E.Vl(ds, Bk.Term.Ref{z0}), h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(E.Vl(ds, Bk.Term.Ann{z0, z1}), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(E.Vl(ds, Bk.Term.Let{z0, z1, z2}), h)
    case Bk.Term.Typ{+z0}:
      K.ff(E.Vl(ds, Bk.Term.Typ{z0}), h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(E.Vl(ds, Bk.Term.Min{z0, z1}), h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(E.Vl(ds, Bk.Term.All{z0, z1, z2}), h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(E.Vl(ds, Bk.Term.Lam{z0, z1}), h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(E.Vl(ds, Bk.Term.App{z0, z1, z2}), h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(E.Vl(ds, Bk.Term.Sig{z0, z1, z2}), h)
    case Bk.Term.Prj{+z0}:
      K.ff(E.Vl(ds, Bk.Term.Prj{z0}), h)
    case Bk.Term.Enu{+z0}:
      K.ff(E.Vl(ds, Bk.Term.Enu{z0}), h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(E.Vl(ds, Bk.Term.Mat{z0, z1, z2}), h)
    case Bk.Term.Efq{}:
      K.ff(E.Vl(ds, Bk.Term.Efq{}), h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(E.Vl(ds, Bk.Term.Eql{z0, z1, z2}), h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(E.Vl(ds, Bk.Term.Rwt{z0, z1, z2}), h)

# a run that ends at the data u ends with its value
def co.data(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, -s: Cd.Step, +u: Bk.Term, +du: {By.isd(u) == True{} : Bool}, h: Bw.Co(ds, kf, s, u)) -> K.KR(Nv.Book.code(ds), s, Cd.Step.ret(Sp.Val.of(u), kf)):
  (+g, _, hw, +et, kr) = h
  K.kr.eq(Nv.Book.code(ds), s, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf), Cd.Step.ret(Sp.Val.of(u), kf),
    Equal.cong(Cd.Val, Cd.Step, z => Cd.Step.ret(z, kf), Gh.val(Nv.Sigs.of(ds), g), Sp.Val.of(u),
      Equal.trans(Cd.Val, Gh.val(Nv.Sigs.of(ds), g), Sp.Val.of(Gh.tm(g)), Sp.Val.of(u),
        By.val.data(g, Nv.Sigs.of(ds), ds, hw, (%Equal.sym(Bk.Term, Gh.tm(g), u, et) : {By.isd(_) == True{} : Bool}; du : {By.isd(Gh.tm(g)) == True{} : Bool})),
        Equal.cong(Bk.Term, Cd.Val, z => Sp.Val.of(z), Gh.tm(g), u, et))), kr)

def call.data.go(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, hg: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), +q: Bk.Quan, +x: Bk.Term, +xs: List<&2, El.Arg>, +u: Bk.Term, +du: {By.isd(u) == True{} : Bool}, +m: Nat,
  r: {El.Eval.run(m, ds, Some{El.Term.spine(Con{El.Arg{q, x}, xs}, Gh.tm(g))}) == Some{u} : Maybe<Bk.Term>}, a: DA<Con{El.Arg{q, x}, xs}, Nv.Sigs.of(ds), ds>) -> K.KR(Nv.Book.code(ds), Cd.Step.apply(False{}, Gh.val(Nv.Sigs.of(ds), g), dl(Con{El.Arg{q, x}, xs}), kf), Cd.Step.ret(Sp.Val.of(u), kf)):
  match a:
    case DA.mk{t1, v1, o1}:
      %v1 : K.KR(Nv.Book.code(ds), Cd.Step.apply(False{}, Gh.val(Nv.Sigs.of(ds), g), _, kf), Cd.Step.ret(Sp.Val.of(u), kf))
      co.data(ds, kf, Cd.Step.apply(False{}, Gh.val(Nv.Sigs.of(ds), g), Pd.plx(Nv.Sigs.of(ds), da(Con{El.Arg{q, x}, xs})), kf), u, du,
        call.complete(ds, kf, g, hg, hw, q, By.gd(x), da(xs), o1, u, data.vl(u, ds, du), m,
          (%Equal.sym(List<&2, El.Arg>, Pd.agx(da(Con{El.Arg{q, x}, xs})), Con{El.Arg{q, x}, xs}, t1) : {El.Eval.run(m, ds, Some{El.Term.spine(_, Gh.tm(g))}) == Some{u} : Maybe<Bk.Term>}; r : {El.Eval.run(m, ds, Some{El.Term.spine(Pd.agx(da(Con{El.Arg{q, x}, xs})), Gh.tm(g))}) == Some{u} : Maybe<Bk.Term>})))

# what Eval gives for a call of g on data, the machine gives
def call.data(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, hg: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), +q: Bk.Quan, +x: Bk.Term, +xs: List<&2, El.Arg>, +hd: {is.data(Con{El.Arg{q, x}, xs}) == True{} : Bool}, +u: Bk.Term, +du: {By.isd(u) == True{} : Bool}, +m: Nat,
  r: {El.Eval.run(m, ds, Some{El.Term.spine(Con{El.Arg{q, x}, xs}, Gh.tm(g))}) == Some{u} : Maybe<Bk.Term>}) -> K.KR(Nv.Book.code(ds), Cd.Step.apply(False{}, Gh.val(Nv.Sigs.of(ds), g), dl(Con{El.Arg{q, x}, xs}), kf), Cd.Step.ret(Sp.Val.of(u), kf)):
  call.data.go(ds, kf, g, hg, hw, q, x, xs, u, du, m, r, da.ok(Con{El.Arg{q, x}, xs}, Nv.Sigs.of(ds), ds, hd))

# the same for the def k
def def.data(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +hk: S.DefOk(ds, k, v), +q: Bk.Quan, +x: Bk.Term, +xs: List<&2, El.Arg>, +hd: {is.data(Con{El.Arg{q, x}, xs}) == True{} : Bool}, +u: Bk.Term, +du: {By.isd(u) == True{} : Bool}, +m: Nat,
  r: {El.Eval.run(m, ds, Some{El.Term.spine(Con{El.Arg{q, x}, xs}, Bk.Term.Ref{k})}) == Some{u} : Maybe<Bk.Term>}) -> K.KR(Nv.Book.code(ds), N.St(Cd.Code.apply{False{}, Cd.Atom.glo{k}, Cd.Atom.loc{0n}}, P.en1(dl(Con{El.Arg{q, x}, xs})), kf), Cd.Step.ret(Sp.Val.of(u), kf)):
  K.kr.trans(Nv.Book.code(ds), N.St(Cd.Code.apply{False{}, Cd.Atom.glo{k}, Cd.Atom.loc{0n}}, P.en1(dl(Con{El.Arg{q, x}, xs})), kf), Cd.Step.apply(False{}, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), dl(Con{El.Arg{q, x}, xs}), kf), Cd.Step.ret(Sp.Val.of(u), kf),
    (1n, Ss.glo.ap(Nv.Book.code(ds), P.en1(dl(Con{El.Arg{q, x}, xs})), k, Cd.Atom.loc{0n}, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), dl(Con{El.Arg{q, x}, xs}), kf, Sg.glo.val(ds, k, v, K.p2.fst({Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, {El.Term.takes(v) == True{} : Bool}, hk), K.p2.snd({Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, {El.Term.takes(v) == True{} : Bool}, hk)), {==})),
    call.data(ds, kf, Gh.G.ref{k, v}, {==}, hk, q, x, xs, hd, u, du, m, r))


# Naive: the two directions, from any state
# =========================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./eval.bend as E
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./state.bend as S
import ./state3.bend as S3
import ./step.bend as St

# Runs of Eval
# ------------

def tm.or(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{t}:
      t
    case None{}:
      d

def some.inj(+u: Bk.Term, +w: Bk.Term, e: {Some{u} == Some{w} : Maybe<Bk.Term>}) -> {u == w : Bk.Term}:
  Equal.cong(Maybe<Bk.Term>, Bk.Term, m => tm.or(m, u), Some{u}, Some{w}, e)

# t is u, that has no step: no run goes on from it
def run.end(+ds: List<&2, Bk.Def>, +u: Bk.Term, +t: Bk.Term, +m: Nat, +w: Bk.Term, hu: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}, e: {Some{t} == Some{u} : Maybe<Bk.Term>}, em: {El.Eval.run(m, ds, El.Eval.step(ds, t)) == Some{w} : Maybe<Bk.Term>}) -> {u == w : Bk.Term}:
  +et = {some.inj(t, u, e) : {t == u : Bk.Term}}
  Cx.tm.no({u == w : Bk.Term}, w, Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(m, ds, None{}), Some{w}, Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), None{}, Cx.run.none(m, ds)),
    (%hu : {El.Eval.run(m, ds, _) == Some{w} : Maybe<Bk.Term>}; (%et : {El.Eval.run(m, ds, El.Eval.step(ds, _)) == Some{w} : Maybe<Bk.Term>}; em : {El.Eval.run(m, ds, El.Eval.step(ds, u)) == Some{w} : Maybe<Bk.Term>}) : {El.Eval.run(m, ds, None{}) == Some{w} : Maybe<Bk.Term>})))

# a run that ends at a term with no step ends there only
def run.det(j: Nat, m: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +u: Bk.Term, +w: Bk.Term, hu: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}, hw: {El.Eval.step(ds, w) == None{} : Maybe<Bk.Term>},
  ej: {El.Eval.run(j, ds, r) == Some{u} : Maybe<Bk.Term>}, em: {El.Eval.run(m, ds, r) == Some{w} : Maybe<Bk.Term>}) -> {u == w : Bk.Term}:
  match j m r:
    case 0n 0n _:
      some.inj(u, w, Equal.trans(Maybe<Bk.Term>, Some{u}, r, Some{w}, Equal.sym(Maybe<Bk.Term>, r, Some{u}, ej), em))
    case 0n 1n+m1 None{}:
      Cx.tm.no({u == w : Bk.Term}, u, ej)
    case 0n 1n+m1 Some{+t}:
      run.end(ds, u, t, m1, w, hu, ej, em)
    case 1n+j1 0n None{}:
      Cx.tm.no({u == w : Bk.Term}, w, em)
    case 1n+j1 0n Some{+t}:
      Equal.sym(Bk.Term, w, u, run.end(ds, w, t, j1, u, hw, em, ej))
    case 1n+j1 1n+m1 None{}:
      Cx.tm.no({u == w : Bk.Term}, u, ej)
    case 1n+j1 1n+m1 Some{+t}:
      run.det(j1, m1, ds, El.Eval.step(ds, t), u, w, hu, hw, ej, em)

# a stuck term gets to no value
def stk.no(-X: Type, +ds: List<&2, Bk.Def>, +t: Bk.Term, +w: Bk.Term, +m: Nat, h: Ev.Stk(ds, t), em: {El.Eval.run(m, ds, Some{t}) == Some{w} : Maybe<Bk.Term>}, +hv: E.Vl(ds, w)) -> X:
  (+j, +u, ej, n0, n1) = h
  +e = {run.det(j, m, ds, Some{t}, u, w, n0, E.vl.none(ds, w, hv), ej, em) : {u == w : Bk.Term}}
  K.ff(X, Equal.trans(Bool, False{}, El.Eval.vals(ds, u, False{}), True{}, Equal.sym(Bool, El.Eval.vals(ds, u, False{}), False{}, n1), (%Equal.sym(Bk.Term, u, w, e) : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; hv : {El.Eval.vals(ds, u, False{}) == True{} : Bool})))

# Ends
# ----

# a step that is an end stays
def end.run(t: Cd.Step, +j: Nat, +kd: List<&2, Cd.Def>, h: {S3.nx(t) == False{} : Bool}) -> {Cd.State.run(j, kd, t) == t : Cd.Step}:
  match t:
    case Cd.Step.next{+x}:
      K.ft({Cd.State.run(j, kd, Cd.Step.next{x}) == Cd.Step.next{x} : Cd.Step}, h)
    case Cd.Step.done{+v}:
      K.run_done(j, kd, v)
    case Cd.Step.stuck{}:
      K.ft({Cd.State.run(j, kd, Cd.Step.stuck{}) == Cd.Step.stuck{} : Cd.Step}, h)
    case Cd.Step.wrong{}:
      K.run_wrong(j, kd)

# from the state with the term t, the run ends with e; a: Eval gets to t. Then
# Eval gets from t to the value g, and the machine from g to e
def So(a: Bool, -ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -t: Bk.Term, -e: Cd.Step) -> Data:
  match a:
    case True{}:
      Sigma<&2, &2, Gh.G, g => K.P2({Gh.full(g) == True{} : Bool}, K.P2(Gh.wf(g, ds), K.P2(Sigma<&2, &2, Nat, m => {El.Eval.run(m, ds, Some{t}) == Some{Gh.tm(g)} : Maybe<Bk.Term>}>, Sigma<&2, &2, Nat, n => {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf)) == e : Cd.Step}>)))>
    case False{}:
      Empty

def so.steps(+ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, +t: Bk.Term, -u: Bk.Term, -e: Cd.Step, +j: Nat, +ej: {El.Eval.run(1n+j, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}, h: So(True{}, ds, kf, u, e)) -> So(True{}, ds, kf, t, e):
  (+g, h0, h1, (+m, em), h3) = h
  (g, h0, h1, (Nat.add(1n+j, m), Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(1n+j, m), ds, Some{t}), El.Eval.run(m, ds, El.Eval.run(1n+j, ds, Some{t})), Some{Gh.tm(g)}, Cx.run.add(1n+j, m, ds, Some{t}),
    (%Equal.sym(Maybe<Bk.Term>, El.Eval.run(1n+j, ds, Some{t}), Some{u}, ej) : {El.Eval.run(m, ds, _) == Some{Gh.tm(g)} : Maybe<Bk.Term>}; em : {El.Eval.run(m, ds, El.Eval.run(1n+j, ds, Some{t})) == Some{Gh.tm(g)} : Maybe<Bk.Term>}))), h3)

def so.pg(+ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, +t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, -e: Cd.Step, p: Cx.Pg<ds, t, w, u, x>, h: So(True{}, ds, kf, u, e)) -> So(True{}, ds, kf, t, e):
  match p:
    case Cx.Pg.steps{+j, +ej}:
      so.steps(ds, kf, t, u, e, j, ej, h)
    case Cx.Pg.same{e0, _, _}:
      %Equal.sym(Bk.Term, t, u, e0) : So(True{}, ds, kf, _, e)
      h

def so.no(-X: Type, +ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, +u: Bk.Term, -e: Cd.Step, r: Ev.Stk(ds, u), h: So(True{}, ds, kf, u, e)) -> X:
  (+g, +h0, +h1, (+m, em), h3) = h
  stk.no(X, ds, u, Gh.tm(g), m, r, em, G2.vl.full(g, ds, h1, h0))

# from the next state to the state
def so.rv(a: Bool, b: Bool, +ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, +t: Bk.Term, -w: Nat, +u: Bk.Term, -x: Nat, -e: Cd.Step, r: S.Rv(a, b, ds, t, w, u, x), h: So(b, ds, kf, u, e)) -> So(a, ds, kf, t, e):
  match a b:
    case True{} True{}:
      so.pg(ds, kf, t, w, u, x, e, r, h)
    case True{} False{}:
      Empty.absurd(So(True{}, ds, kf, t, e), h)
    case False{} True{}:
      so.no(Empty, ds, kf, u, e, r, h)
    case False{} False{}:
      h

# The machine's end is Eval's
# ---------------------------

def comm(a: Nat, +b: Nat) -> {Nat.add(b, a) == Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      K.add_zero(b)
    case 1n++p:
      Equal.trans(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), 1n+Nat.add(p, b), K.add_succ(b, p), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(b, p), Nat.add(p, b), comm(p, b)))

def comm.s(+f: Nat, +j: Nat) -> {Nat.add(1n+f, j) == Nat.add(1n+j, f) : Nat}:
  Equal.cong(Nat, Nat, n => 1n+n, Nat.add(f, j), Nat.add(j, f), comm(j, f))

def prd(f: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+p:
      p

# the end e after the steps from s to s2
def run.past(-kd: List<&2, Cd.Def>, +kd2: List<&2, Cd.Def>, +s: Cd.Step, -s2: Cd.Step, +e: Cd.Step, +f: Nat, h: {S3.nx(e) == False{} : Bool}, k: K.KR1(kd2, s, s2), r: {Cd.State.run(1n+f, kd2, s) == e : Cd.Step}) -> {Cd.State.run(f, kd2, s2) == e : Cd.Step}:
  (+j, ej) = k
  %ej : {Cd.State.run(f, kd2, _) == e : Cd.Step}
  %K.run_add(1n+j, f, kd2, s) : {_ == e : Cd.Step}
  %comm.s(f, j) : {Cd.State.run(_, kd2, s) == e : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(Nat.add(1n+f, j), kd2, s), Cd.State.run(j, kd2, Cd.State.run(1n+f, kd2, s)), K.run_add(1n+f, j, kd2, s)) : {_ == e : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(1n+f, kd2, s), e, r) : {Cd.State.run(j, kd2, _) == e : Cd.Step}
  end.run(e, j, kd2, h)

def end.stk(-X: Type, +kd: List<&2, Cd.Def>, +s: Cd.Step, +e: Cd.Step, +f: Nat, +h: {S3.nx(e) == False{} : Bool}, k: K.KR(kd, s, Cd.Step.stuck{}), r: {Cd.State.run(f, kd, s) == e : Cd.Step}) -> X:
  (+j, ej) = k
  +a = {Equal.trans(Cd.Step, Cd.State.run(Nat.add(f, j), kd, s), Cd.State.run(j, kd, Cd.State.run(f, kd, s)), e, K.run_add(f, j, kd, s), (%Equal.sym(Cd.Step, Cd.State.run(f, kd, s), e, r) : {Cd.State.run(j, kd, _) == e : Cd.Step}; end.run(e, j, kd, h) : {Cd.State.run(j, kd, Cd.State.run(f, kd, s)) == e : Cd.Step})) : {Cd.State.run(Nat.add(f, j), kd, s) == e : Cd.Step}}
  +b = {Equal.trans(Cd.Step, Cd.State.run(Nat.add(j, f), kd, s), Cd.State.run(f, kd, Cd.State.run(j, kd, s)), Cd.Step.stuck{}, K.run_add(j, f, kd, s), (%Equal.sym(Cd.Step, Cd.State.run(j, kd, s), Cd.Step.stuck{}, ej) : {Cd.State.run(f, kd, _) == Cd.Step.stuck{} : Cd.Step}; K.run_stuck(f, kd) : {Cd.State.run(f, kd, Cd.State.run(j, kd, s)) == Cd.Step.stuck{} : Cd.Step})) : {Cd.State.run(Nat.add(j, f), kd, s) == Cd.Step.stuck{} : Cd.Step}}
  +c = {(%comm(f, j) : {Cd.State.run(_, kd, s) == Cd.Step.stuck{} : Cd.Step}; b : {Cd.State.run(Nat.add(f, j), kd, s) == Cd.Step.stuck{} : Cd.Step}) : {Cd.State.run(Nat.add(f, j), kd, s) == Cd.Step.stuck{} : Cd.Step}}
  K.ft(X, Equal.trans(Bool, True{}, S3.nx(e), False{}, Equal.cong(Cd.Step, Bool, z => S3.nx(z), Cd.Step.stuck{}, e, Equal.trans(Cd.Step, Cd.Step.stuck{}, Cd.State.run(Nat.add(f, j), kd, s), e, Equal.sym(Cd.Step, Cd.State.run(Nat.add(f, j), kd, s), Cd.Step.stuck{}, c), a)), h))

def end.zero(-X: Type, -s: Cd.Step, -e: Cd.Step, h: {S3.nx(e) == False{} : Bool}, n: {S3.nx(s) == True{} : Bool}, r: {s == e : Cd.Step}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, S3.nx(s), False{}, Equal.sym(Bool, S3.nx(s), True{}, n), Equal.trans(Bool, S3.nx(s), S3.nx(e), False{}, Equal.cong(Cd.Step, Bool, z => S3.nx(z), s, e, r), h)))

def so.fin(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +e: Cd.Step, +f: Nat, +g: Gh.G, hg: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), r: {Cd.State.run(f, Nv.Book.code(ds), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf)) == e : Cd.Step}) -> So(True{}, ds, kf, Gh.tm(g), e):
  (g, hg, hw, (0n, {==}), (f, r))

def so.end(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +e: Cd.Step, +f: Nat, +s: S.Cf, +g: Gh.G, hg: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), +es: {s == S.Cf.ret{g, Nil{}} : S.Cf}, k0: {Cd.State.run(f, Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf)) == e : Cd.Step}) -> So(S.als(s), ds, kf, S.tms(s), e):
  %Equal.sym(S.Cf, s, S.Cf.ret{g, Nil{}}, es) : So(S.als(_), ds, kf, S.tms(_), e)
  so.fin(ds, kf, e, f, g, hg, hw, (%es : {Cd.State.run(f, Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), _, kf)) == e : Cd.Step}; k0 : {Cd.State.run(f, Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), S.Cf.ret{g, Nil{}}, kf)) == e : Cd.Step}))

def so.res0(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +e: Cd.Step, +h: {S3.nx(e) == False{} : Bool}, +s: S.Cf, r: S.Res<ds, kf, s>, +k0: {S.kst(Nv.Sigs.of(ds), s, kf) == e : Cd.Step}) -> So(S.als(s), ds, kf, S.tms(s), e):
  match r:
    case S.Res.go{+s2, nf, ok, k, r1}:
      end.zero(So(S.als(s), ds, kf, S.tms(s), e), S.kst(Nv.Sigs.of(ds), s, kf), e, h, S3.kst.nx(s, Nv.Sigs.of(ds), kf, nf), k0)
    case S.Res.stuck{k, r1}:
      end.stk(So(S.als(s), ds, kf, S.tms(s), e), Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), e, 0n, h, k, k0)
    case S.Res.fin{+g, hg, hw, es}:
      so.end(ds, kf, e, 0n, s, g, hg, hw, es, k0)

def so.res1(+f: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +e: Cd.Step, +h: {S3.nx(e) == False{} : Bool}, +s: S.Cf, r: S.Res<ds, kf, s>, +k0: {Cd.State.run(1n+f, Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf)) == e : Cd.Step},
  ih: @+s2: S.Cf -> @ok: S.Ok(s2, ds) -> @k1: {Cd.State.run(f, Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s2, kf)) == e : Cd.Step} -> So(S.als(s2), ds, kf, S.tms(s2), e)) -> So(S.als(s), ds, kf, S.tms(s), e):
  match r:
    case S.Res.go{+s2, nf, ok, k, r1}:
      so.rv(S.als(s), S.als(s2), ds, kf, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), e, r1, ih(s2, ok, run.past(Nv.Book.code(ds), Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), S.kst(Nv.Sigs.of(ds), s2, kf), e, f, h, k, k0)))
    case S.Res.stuck{k, r1}:
      end.stk(So(S.als(s), ds, kf, S.tms(s), e), Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), e, 1n+f, h, k, k0)
    case S.Res.fin{+g, hg, hw, es}:
      so.end(ds, kf, e, 1n+f, s, g, hg, hw, es, k0)

# the run from s ends with e: Eval gets to a value, unless it is stuck before
def sound(f: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +e: Cd.Step, +h: {S3.nx(e) == False{} : Bool}, +s: S.Cf, +ok: S.Ok(s, ds), +k0: {Cd.State.run(f, Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf)) == e : Cd.Step}) -> So(S.als(s), ds, kf, S.tms(s), e):
  match f:
    case 0n:
      so.res0(ds, kf, e, h, s, St.step(s, ds, kf, ok), k0)
    case 1n++f1:
      so.res1(f1, ds, kf, e, h, s, St.step(s, ds, kf, ok), k0, s2 => ok2 => k1 => sound(f1, ds, kf, e, h, s2, ok2, k1))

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
import ../../../Shared/proofs/kit.bend as Ki
import ../../../Theory/proofs/run_live_steps.bend as Ru
import ../../../Theory/proofs/typed_shift.bend as Ty

# Runs of Eval
# ------------
# t is u, that has no step: no run goes on from it
def some.inj(+u: Bk.Term, +w: Bk.Term, e: {Some{u} == Some{w} : Maybe<Bk.Term>}) -> {u == w : Bk.Term}:
  Ty.some_inj(u, w, e)

def run.end(+ds: List<&2, Bk.Def>, +u: Bk.Term, +t: Bk.Term, +m: Nat, +w: Bk.Term, hu: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}, e: {Some{t} == Some{u} : Maybe<Bk.Term>}, em: {El.Eval.run(m, ds, El.Eval.step(ds, t)) == Some{w} : Maybe<Bk.Term>}) -> {u == w : Bk.Term}:
  +et = {Ty.some_inj(t, u, e) : {t == u : Bk.Term}}
  Ru.no_step({u == w : Bk.Term}, w, (%Cx.run.none(m, ds) : {_ == Some{w} : Maybe<Bk.Term>}; (%hu : {El.Eval.run(m, ds, _) == Some{w} : Maybe<Bk.Term>}; (%et : {El.Eval.run(m, ds, El.Eval.step(ds, _)) == Some{w} : Maybe<Bk.Term>}; em : {El.Eval.run(m, ds, El.Eval.step(ds, u)) == Some{w} : Maybe<Bk.Term>}) : {El.Eval.run(m, ds, None{}) == Some{w} : Maybe<Bk.Term>})))

# a run that ends at a term with no step ends there only
def run.det(j: Nat, m: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +u: Bk.Term, +w: Bk.Term, hu: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}, hw: {El.Eval.step(ds, w) == None{} : Maybe<Bk.Term>},
  ej: {El.Eval.run(j, ds, r) == Some{u} : Maybe<Bk.Term>}, em: {El.Eval.run(m, ds, r) == Some{w} : Maybe<Bk.Term>}) -> {u == w : Bk.Term}:
  match j m r:
    case 0n 0n _:
      Ty.some_inj(u, w, (%ej : {_ == Some{w} : Maybe<Bk.Term>}; em))
    case _ 1n+m1 None{}:
      Ru.no_step({u == w : Bk.Term}, u, ej)
    case 0n 1n+m1 Some{+t}:
      run.end(ds, u, t, m1, w, hu, ej, em)
    case 1n+j1 0n None{}:
      Ru.no_step({u == w : Bk.Term}, w, em)
    case 1n+j1 0n Some{+t}:
      Equal.sym(Bk.Term, w, u, run.end(ds, w, t, j1, u, hw, em, ej))
    case 1n+j1 1n+m1 Some{+t}:
      run.det(j1, m1, ds, El.Eval.step(ds, t), u, w, hu, hw, ej, em)

# a stuck term gets to no value
def stk.no(-X: Type, +ds: List<&2, Bk.Def>, +t: Bk.Term, +w: Bk.Term, +m: Nat, h: Ev.Stk(ds, t), em: {El.Eval.run(m, ds, Some{t}) == Some{w} : Maybe<Bk.Term>}, +hv: E.Vl(ds, w)) -> X:
  (+j, +u, ej, n0, n1) = h
  +e = {run.det(j, m, ds, Some{t}, u, w, n0, E.vl.none(ds, w, hv), ej, em) : {u == w : Bk.Term}}
  Ki.ff(X, (%n1 : {_ == True{} : Bool}; (%Equal.sym(Bk.Term, u, w, e) : Ki.Yes(El.Eval.vals(ds, _, False{})); hv : Ki.Yes(El.Eval.vals(ds, u, False{})))))

# Ends
# ----

# a step that is an end stays
def end.run(t: Cd.Step, +j: Nat, +kd: List<&2, Cd.Def>, h: Ki.No(S3.nx(t))) -> {Cd.State.run(j, kd, t) == t : Cd.Step}:
  match t:
    case Cd.Step.next{_}:
      Ki.ft({Cd.State.run(j, kd, t) == t : Cd.Step}, h)
    case Cd.Step.done{+v}:
      K.run_done(j, kd, v)
    case Cd.Step.stuck{}:
      Ki.ft({Cd.State.run(j, kd, t) == t : Cd.Step}, h)
    case Cd.Step.wrong{}:
      K.run_wrong(j, kd)

# from the state with the term t, the run ends with e; a: Eval gets to t. Then
# Eval gets from t to the value g, and the machine from g to e
def So(a: Bool, -ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -t: Bk.Term, -e: Cd.Step) -> Data:
  match a:
    case True{}:
      Sigma<&2, &2, Gh.G, g => Ki.P2({Gh.full(g) == a : Bool}, Ki.P2(Gh.wf(g, ds), Ki.P2(Sigma<&2, &2, Nat, m => {El.Eval.run(m, ds, Some{t}) == Some{Gh.tm(g)} : Maybe<Bk.Term>}>, Sigma<&2, &2, Nat, n => {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf)) == e : Cd.Step}>)))>
    case False{}:
      Empty

# from the next state to the state
def so.rv(a: Bool, b: Bool, +ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, +t: Bk.Term, -w: Nat, +u: Bk.Term, -x: Nat, -e: Cd.Step, r: S.Rv(a, b, ds, t, w, u, x), h: So(b, ds, kf, u, e)) -> So(a, ds, kf, t, e):
  match a b:
    case True{} True{}:
      match r:
        case Cx.Pg.steps{+j, +ej}:
          (+g, h0, h1, (+m, em), h3) = h
          -t1 = El.Eval.run(m, ds, El.Eval.run(1n+j, ds, Some{t}))
          (g, h0, h1, (Nat.add(1n+j, m), Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(1n+j, m), ds, Some{t}), t1, Some{Gh.tm(g)}, Cx.run.add(1n+j, m, ds, Some{t}), (%Equal.sym(Maybe<Bk.Term>, El.Eval.run(1n+j, ds, Some{t}), Some{u}, ej) : {El.Eval.run(m, ds, _) == Some{Gh.tm(g)} : Maybe<Bk.Term>}; em : {t1 == Some{Gh.tm(g)} : Maybe<Bk.Term>}))), h3)
        case Cx.Pg.same{e0, _, _}:
          %Equal.sym(Bk.Term, t, u, e0) : So(True{}, ds, kf, _, e)
          h
    case True{} False{}:
      Empty.absurd(So(a, ds, kf, t, e), h)
    case False{} True{}:
      (+g2, +h02, +h12, (+m2, em2), h32) = h
      stk.no(Empty, ds, u, Gh.tm(g2), m2, r, em2, G2.vl.full(g2, ds, h12, h02))
    case False{} False{}:
      h

# The machine's end is Eval's
# ---------------------------

# the end e after the steps from s to s2
def run.past(+kd2: List<&2, Cd.Def>, +s: Cd.Step, -s2: Cd.Step, +e: Cd.Step, +f: Nat, h: Ki.No(S3.nx(e)), -w: Nat, k: K.KE(kd2, s, s2, w), r: {Cd.State.run(1n+f, kd2, s) == e : Cd.Step}) -> {Cd.State.run(f, kd2, s2) == e : Cd.Step}:
  (+j, ej) = k
  %K.run.of(1n+j, kd2, s, s2, w, ej) : {Cd.State.run(f, kd2, _) == e : Cd.Step}
  %K.run_add(1n+j, f, kd2, s) : {_ == e : Cd.Step}
  %Ki.add.comm(f, j) : {Cd.State.run(1n+_, kd2, s) == e : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(Nat.add(1n+f, j), kd2, s), Cd.State.run(j, kd2, Cd.State.run(1n+f, kd2, s)), K.run_add(1n+f, j, kd2, s)) : {_ == e : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(1n+f, kd2, s), e, r) : {Cd.State.run(j, kd2, _) == e : Cd.Step}
  end.run(e, j, kd2, h)

def end.stk(-X: Type, +kd: List<&2, Cd.Def>, +s: Cd.Step, +e: Cd.Step, +f: Nat, +h: Ki.No(S3.nx(e)), -w: Nat, k: K.KP(kd, s, Cd.Step.stuck{}, w), r: {Cd.State.run(f, kd, s) == e : Cd.Step}) -> X:
  (+j, ej) = k
  -t4 = Cd.State.run(f, kd, Cd.State.run(j, kd, s))
  -t3 = Cd.State.run(j, kd, Cd.State.run(f, kd, s))
  -t2 = Cd.State.run(Nat.add(f, j), kd, s)
  -t1: Cd.Step = Cd.Step.stuck{}
  +a = {Equal.trans(Cd.Step, t2, t3, e, K.run_add(f, j, kd, s), (%Equal.sym(Cd.Step, Cd.State.run(f, kd, s), e, r) : {Cd.State.run(j, kd, _) == e : Cd.Step}; end.run(e, j, kd, h) : {t3 == e : Cd.Step})) : {t2 == e : Cd.Step}}
  +b = {Equal.trans(Cd.Step, Cd.State.run(Nat.add(j, f), kd, s), t4, t1, K.run_add(j, f, kd, s), (%Equal.sym(Cd.Step, Cd.State.run(j, kd, s), t1, K.run.of(j, kd, s, t1, w, ej)) : {Cd.State.run(f, kd, _) == t1 : Cd.Step}; K.run_stuck(f, kd) : {t4 == t1 : Cd.Step})) : {Cd.State.run(Nat.add(j, f), kd, s) == t1 : Cd.Step}}
  +c = {(%Ki.add.comm(j, f) : {Cd.State.run(_, kd, s) == t1 : Cd.Step}; b : {t2 == t1 : Cd.Step}) : {t2 == t1 : Cd.Step}}
  Ki.ft(X, (%h : {True{} == _ : Bool}; %a : {S3.nx(t1) == S3.nx(_) : Bool}; %Equal.sym(Cd.Step, t2, t1, c) : {S3.nx(t1) == S3.nx(_) : Bool}; {==}))

def so.end(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +e: Cd.Step, +f: Nat, +s: S.Cf, +g: Gh.G, hg: Ki.Yes(Gh.full(g)), hw: Gh.wf(g, ds), +es: {s == S.Cf.ret{g, Nil{}} : S.Cf}, k0: {Cd.State.run(f, Nv.Book.code(ds), S.kst(ds, s, kf)) == e : Cd.Step}) -> So(S.als(s), ds, kf, S.tms(s), e):
  %Equal.sym(S.Cf, s, S.Cf.ret{g, Nil{}}, es) : So(S.als(_), ds, kf, S.tms(_), e)
  (g, hg, hw, (0n, {==}), (f, (%es : {Cd.State.run(f, Nv.Book.code(ds), S.kst(ds, _, kf)) == e : Cd.Step}; k0 : {Cd.State.run(f, Nv.Book.code(ds), S.kst(ds, S.Cf.ret{g, Nil{}}, kf)) == e : Cd.Step})))

# the run from s ends with e: Eval gets to a value, unless it is stuck before
def sound(f: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +e: Cd.Step, +h: Ki.No(S3.nx(e)), +s: S.Cf, +ok: S.Ok(s, ds), +k0: {Cd.State.run(f, Nv.Book.code(ds), S.kst(ds, s, kf)) == e : Cd.Step}) -> So(S.als(s), ds, kf, S.tms(s), e):
  match f:
    case 0n:
      -t1 = So(S.als(s), ds, kf, S.tms(s), e)
      {\{S.Res.go: _ => nf => _ => _ => _ => _ => _ => Ki.ft(t1, (%S3.kst.nx(s, ds, kf, ok, nf) : {_ == False{} : Bool}; %h : {S3.nx(S.kst(ds, s, kf)) == _ : Bool}; %k0 : {S3.nx(S.kst(ds, s, kf)) == S3.nx(_) : Bool}; {==})); \{S.Res.stuck: w => k => _ => end.stk(t1, Nv.Book.code(ds), S.kst(ds, s, kf), e, 0n, h, w, k, k0); \{S.Res.fin: g => hg => hw => es => so.end(ds, kf, e, 0n, s, g, hg, hw, es, k0); \{}}}} : @r2: S.Res<ds, kf, s> -> t1}(St.step(s, ds, kf, ok))
    case 1n++f1:
      {\{S.Res.go: +s22 => _ => ok3 => w2 => _ => k2 => r1 => so.rv(S.als(s), S.als(s22), ds, kf, S.tms(s), S.mw(s), S.tms(s22), S.mw(s22), e, r1, sound(f1, ds, kf, e, h, s22, ok3, run.past(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s22, kf), e, f1, h, w2, k2, k0))); \{S.Res.stuck: w2 => k2 => _ => end.stk(So(S.als(s), ds, kf, S.tms(s), e), Nv.Book.code(ds), S.kst(ds, s, kf), e, 1n+f1, h, w2, k2, k0); \{S.Res.fin: g2 => hg2 => hw2 => es2 => so.end(ds, kf, e, 1n+f1, s, g2, hg2, hw2, es2, k0); \{}}}} : @r3: S.Res<ds, kf, s> -> So(S.als(s), ds, kf, S.tms(s), e)}(St.step(s, ds, kf, ok))

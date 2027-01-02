import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./subst_bits.bend as Bi
import ./spine.bend as Sp
import ./eval_runs.bend as Rn
import ./eval_job.bend as J
import ./eval_at.bend as A
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/proofs/act.bend as Ac
import ./store_parts.bend as Stor
import ./conv_ask.bend as Sconv_a
import ./terms.bend as Te

# The walk of a case tree
# =======================

# The value of an index
# ---------------------

def Good(-c: St.Ctx, -w: Mg.Rows, -x: U32, -X: Bk.Term) -> Data:
  Su.Both<St.Is(c, w, x, X), Sl.Tight(X)>

def env_get(n: Nat, -c: St.Ctx, -w: Mg.Rows, l: List<&2, U32>, ES: List<&2, Bk.Term>, +hf: Kt.Yes(N.fits(32n, n)), h: Kt.Yes(Nat.is_lt(n, List.length(&2, Bk.Term, ES))), pl: Su.Env(c, w, l, ES)) -> Good(c, w, E.Env.get(l, U.U(n)), Ev.Env.sub(ES, n)):
  match n l ES:
    case n Nil{} Nil{}:
      Kt.lt.zero(Good(c, w, E.Env.get(l, U.U(n)), Ev.Env.sub(l, n)), n, h)
    case n Nil{} Con{_, _}:
      Empty.absurd(Good(c, w, E.Env.get(l, U.U(n)), Ev.Env.sub(ES, n)), pl)
    case n Con{_, _} Nil{}:
      Empty.absurd(Good(c, w, E.Env.get(l, U.U(n)), Ev.Env.sub(ES, n)), pl)
    case 0n Con{_, _} Con{X, _}:
      Su.Both{p, r} = pl
      p
    case 1n++p Con{_, +rest} Con{X, +more}:
      Su.Both{px, r} = pl
      %Equal.sym(Bool, U32.is_zero(U.U(1n+p)), False{}, Bi.zero_u(p, hf)) : Good(c, w, E.Env.get.go(l, _, U.U(1n+p)), Ev.Env.sub(more, p))
      %Equal.sym(U32, U32.sub(U.U(1n+p), 1), U.U(p), U321.succ.pred(p)) : Good(c, w, E.Env.get(rest, _), Ev.Env.sub(more, p))
      env_get(p, c, w, rest, more, N.fits.pred(32n, p, hf), h, r)

def kind_of(+t: U32, +k: U32, h: Kt.Yes(S.Ref.is(t, k))) -> {Mg.Knd(t) == U32.to_nat(k) : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(x), S.Ref.kind(t), k, Q.eq.of(S.Ref.kind(t), k, h))

def flt_tight(-c: St.Ctx, -w: Mg.Rows, -x: U32, -X: Bk.Term, v: Mg.View1b<St.Ctx.N(c), w, x, 4n, X>) -> Sl.Tight(X):
  match v:
    case Mg.View1b{_, +a, _, _, +Y, _, _, ok, eq}:
      %Equal.sym(Bk.Term, X, Y, eq) : Sl.Tight(_)
      Kt.eq.nat(Mg.Term.loose(Y), 0n, Kt.and.l(Nat.is_eq(Mg.Term.loose(Y), 0n), Mg.Term.below(Y, U32.to_nat(a)), ok))

# the argument x of a node of a tree, with the values l
def var_value(-c: St.Ctx, -w: Mg.Rows, b: Bool, +x: U32, +X: Bk.Term, +l: List<&2, U32>, +ES: List<&2, Bk.Term>, +px: St.Is(c, w, x, X), pl: Su.Env(c, w, l, ES), cv: Su.Covers(X, ES), eb: {S.Ref.is(x, S.K.VAR()) == b : Bool}, h: Kt.Yes(Bool.or(b, S.Ref.is_free(x)))) -> Good(c, w, E.Var.value(b, x, l), Ev.Term.subst(X, ES, 0n)):
  match b:
    case True{}:
      {\{Mg.View0: _ => +eq2 => _ => (%Equal.sym(Bk.Term, X, Te.Var.at(x), eq2) : Good(c, w, E.Env.get(l, S.Ref.at(x)), Ev.Term.subst(_, ES, 0n)); %U321.back(S.Ref.at(x)) : Good(c, w, E.Env.get(l, _), Ev.Env.sub(ES, U32.to_nat(S.Ref.at(x)))); env_get(U32.to_nat(S.Ref.at(x)), c, w, l, ES, Dou.fits.u32(S.Ref.at(x)), Kt.le.lt(U32.to_nat(S.Ref.at(x)), List.length(&2, Bk.Term, ES), (%eq2 : Su.Covers(_, ES); cv)), pl)); \{}} : @v3: Mg.View0<St.Ctx.N(c), x, 23n, X> -> Good(c, w, E.Env.get(l, S.Ref.at(x)), Ev.Term.subst(X, ES, 0n))}(Mg.Is.view(St.Ctx.N(c), w, x, X, px, 23n, kind_of(x, S.K.VAR(), eb)))
    case False{}:
      +tx = By.bool.of(S.Ref.is(x, S.K.FVR()), b2 => @h2: Kt.Yes(Bool.or(b2, S.Ref.is(x, S.K.FLT()))) -> Sl.Tight(X), eb2 => h2 => {\{Mg.View0: _ => eq => _ => (%Equal.sym(Bk.Term, X, Bk.Term.Ref{Mg.Free.name(S.Ref.at(x))}, eq) : Sl.Tight(_); {==}); \{}} : @v2: Mg.View0<St.Ctx.N(c), x, 16n, X> -> Sl.Tight(X)}(Mg.Is.view(St.Ctx.N(c), w, x, X, px, 16n, kind_of(x, S.K.FVR(), eb2))), eb2 => h2 => flt_tight(c, w, x, X, Mg.Is.view(St.Ctx.N(c), w, x, X, px, 4n, kind_of(x, S.K.FLT(), h2))))(h)
      %Equal.sym(Bk.Term, Ev.Term.subst(X, ES, 0n), X, Rn.tight_subst(X, ES, tx)) : Good(c, w, x, _)
      Su.Both{px, tx}

# Calls in a tree
# ---------------

def quan_row(+mm: U32) -> {Mg.Quan.of(S.Quan.of(mm)) == Mg.Quan.of(mm) : Bk.Quan}:
  Equal.cong(U32, Bk.Quan, x => Mg.Quan.up(U32.to_nat(x)), S.Quan.of(S.Quan.of(mm)), S.Quan.of(mm), Stor.quan_quan(mm))

# one more argument: the call of F on X with the values ES
def node_eq(+mm: U32, -F: Bk.Term, -X: Bk.Term, -T: Bk.Term, -ES: List<&2, Bk.Term>, -YS: List<&2, Sp.Call>, eq: {T == Bk.Term.App{Mg.Quan.of(mm), F, X} : Bk.Term}) -> {Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)) == Sp.Calls(J.Con1(S.Quan.of(mm), Ev.Term.subst(X, ES, 0n), YS), Ev.Term.subst(F, ES, 0n)) : Bk.Term}:
  -t2 = Ev.Term.subst(F, ES, 0n)
  -t1 = Ev.Term.subst(X, ES, 0n)
  %Equal.sym(Bk.Term, T, Bk.Term.App{Mg.Quan.of(mm), F, X}, eq) : {Sp.Calls(YS, Ev.Term.subst(_, ES, 0n)) == Sp.Calls(J.Con1(S.Quan.of(mm), t1, YS), t2) : Bk.Term}
  %Equal.sym(Bk.Quan, Mg.Quan.of(S.Quan.of(mm)), Mg.Quan.of(mm), quan_row(mm)) : {Sp.Calls(YS, Bk.Term.App{Mg.Quan.of(mm), t2, t1}) == Sp.Calls(YS, Bk.Term.App{_, t2, t1}) : Bk.Term}
  {==}

def covers_f(+mm: U32, +F: Bk.Term, +X: Bk.Term, -T: Bk.Term, +ES: List<&2, Bk.Term>, eq: {T == Bk.Term.App{Mg.Quan.of(mm), F, X} : Bk.Term}, cv: Su.Covers(T, ES)) -> Su.Covers(F, ES):
  Kt.most_l(Mg.Term.loose(F), Mg.Term.loose(X), List.length(&2, Bk.Term, ES), (%eq : Su.Covers(_, ES); cv))

def covers_x(+mm: U32, +F: Bk.Term, +X: Bk.Term, -T: Bk.Term, +ES: List<&2, Bk.Term>, eq: {T == Bk.Term.App{Mg.Quan.of(mm), F, X} : Bk.Term}, cv: Su.Covers(T, ES)) -> Su.Covers(X, ES):
  Kt.most_r(Mg.Term.loose(F), Mg.Term.loose(X), List.length(&2, Bk.Term, ES), (%eq : Su.Covers(_, ES); cv))

# the machine goes on at a term that was just made
def at_made(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, +t0: U32, +ys: E.Args, +YS: List<&2, Sp.Call>, +Z: Bk.Term, -r: S.St & U32, p0: St.Is(c, w, t0, T0), py: Sp.Args.Is(c, w, ys, YS), q: St.May<m, J.Runs(c, T0, Sp.Calls(YS, Z))>, s: J.Gives(c, w, m, Z, r)
) -> J.Stepped<c, w, m, T0, E.At.let.of(r, t0, ys)>:
  match s:
    case St.Ran{w2, +m2, +t, +T, e, ok, +la, pt, _, p, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Stepped<c, w, m, T0, E.At.let.of(_, t0, ys)>
      J.Stepped{w2, m2, ok, la, J.Jobs.at{t0, t, ys, T, YS, {==},
        J.Here{Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), pt, p, Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, py),
          Sconv_a.may_zip(m2, J.Runs(c, T0, Sp.Calls(YS, Z)), {T == Z : Bk.Term}, J.Runs(c, T0, Sp.Calls(YS, T)), Sl.may_later(w, m, w2, m2, J.Runs(c, T0, Sp.Calls(YS, Z)), la, q), qt, a => b => (%Equal.sym(Bk.Term, T, Z, b) : J.Runs(c, T0, Sp.Calls(YS, _)); a))}}}

# the walk is over at the call t
type Leafed<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -t0: U32, -t: U32, -l: List<&2, U32>, -ys: E.Args, -T: Bk.Term, -ES: List<&2, Bk.Term>, -YS: List<&2, Sp.Call>> is Data:
  Leafed{
    p0: St.Is(c, w, t0, T0), pt: St.Is(c, w, t, T), pl: Su.Env(c, w, l, ES), cv: Su.Covers(T, ES), py: Sp.Args.Is(c, w, ys, YS),
    q: St.May<m, J.Runs(c, T0, Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)))>}

def leaf_next(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, +t0: U32, +l: List<&2, U32>, +ys: E.Args, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>,
  +mm: U32, +F: Bk.Term, +X: Bk.Term, +a: U32, -r: S.St & U32, p0: St.Is(c, w, t0, T0), pf: St.Is(c, w, a, F), pl: Su.Env(c, w, l, ES), cv: Su.Covers(F, ES), py: Sp.Args.Is(c, w, ys, YS),
  q: St.May<m, J.Runs(c, T0, Sp.Calls(J.Con1(S.Quan.of(mm), Ev.Term.subst(X, ES, 0n), YS), Ev.Term.subst(F, ES, 0n)))>, s: J.Gives(c, w, m, Ev.Term.subst(X, ES, 0n), r),
  -n: Nat,
  go: @-w2:Mg.Rows -> @+m2:St.M -> @+x:U32 -> @+Y:Bk.Term -> St.Ok<c, w2, m2> -> Leafed<c, w2, m2, T0, t0, a, l, E.Args.arg{S.Quan.of(mm), x, ys}, F, ES, J.Con1(S.Quan.of(mm), Y, YS)> -> J.Stepped<c, w2, m2, T0, E.Leaf.open(n, E.Leaf{St.st(m2), a, E.Args.arg{S.Quan.of(mm), x, ys}, E.Ref.is_call(a)}, l, t0)>
) -> J.Stepped<c, w, m, T0, E.Leaf.open(n, E.Leaf.arg(r, a, S.Quan.of(mm), ys), l, t0)>:
  match s:
    case St.Ran{w2, +m2, +x, +Y, e, +ok, +la, px, _, tx, qx}:
      -t3 = Ev.Term.subst(F, ES, 0n)
      -t2 = Ev.Term.subst(X, ES, 0n)
      -t1 = J.Runs(c, T0, Sp.Calls(J.Con1(S.Quan.of(mm), t2, YS), t3))
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.Leaf.open(n, E.Leaf.arg(_, a, S.Quan.of(mm), ys), l, t0)>
      J.stepped_later(c, w, m, w2, m2, T0, E.Leaf.open(n, E.Leaf{St.st(m2), a, E.Args.arg{S.Quan.of(mm), x, ys}, E.Ref.is_call(a)}, l, t0), la,
        go(w2, m2, x, Y, ok, Leafed{
          Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), Sl.is_later(c, w, m, w2, m2, la, a, F, pf), Su.env_later(c, w, m, w2, m2, la, l, ES, pl), cv,
          Sp.Args.arg{S.Quan.of(mm), x, ys, Y, YS, {==}, px, tx, Bi.keep_quan(mm), Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, py), {==}},
          Sconv_a.may_zip(m2, t1, {Y == t2 : Bk.Term}, J.Runs(c, T0, Sp.Calls(J.Con1(S.Quan.of(mm), Y, YS), t3)), Sl.may_later(w, m, w2, m2, t1, la, q), qx, u => v => (%Equal.sym(Bk.Term, Y, t2, v) : J.Runs(c, T0, Sp.Calls(J.Con1(S.Quan.of(mm), _, YS), t3)); u))}))

def leaf_call(
  -p: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +t: U32, +l: List<&2, U32>, +ys: E.Args, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>,
  p0: St.Is(c, w, t0, T0), +pl: Su.Env(c, w, l, ES), +cv: Su.Covers(T, ES), py: Sp.Args.Is(c, w, ys, YS), q: St.May<m, J.Runs(c, T0, Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)))>, k: Sp.Called<c, w, t, T>,
  go: @-w2:Mg.Rows -> @+m2:St.M -> @+a:U32 -> @+ys2:E.Args -> @+F:Bk.Term -> @+YS2:List<&2, Sp.Call> -> St.Ok<c, w2, m2> -> Leafed<c, w2, m2, T0, t0, a, l, ys2, F, ES, YS2> -> J.Stepped<c, w2, m2, T0, E.Leaf.open(p, E.Leaf{St.st(m2), a, ys2, E.Ref.is_call(a)}, l, t0)>
) -> J.Stepped<c, w, m, T0, E.Leaf.open(p, E.Leaf.next(S.Row.view(St.st(m), t), l, ys), l, t0)>:
  match k:
    case Sp.Called{+mm, +a, +b, +cc, +F, +X, r, pf, px, hk, +eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), St.View.st(m, mm, a, b, cc), St.view_is(c, w, m, ok, t, mm, a, b, cc, T, r)) : J.Stepped<c, w, m, T0, E.Leaf.open(p, E.Leaf.next(_, l, ys), l, t0)>
      leaf_next(c, w, m, T0, t0, l, ys, T, ES, YS, mm, F, X, a, E.Inst.of(St.st(m), b, l), p0, pf, pl, covers_f(mm, F, X, T, ES, eq, cv), py,
        (%node_eq(mm, F, X, T, ES, YS, eq) : St.May<m, J.Runs(c, T0, _)>; q), Su.inst(c, w, m, ok, hc, b, l, X, ES, px, pl, covers_x(mm, F, X, T, ES, eq, cv)), p,
        w2 => m2 => x => Y => ok2 => lf2 => go(w2, m2, a, E.Args.arg{S.Quan.of(mm), x, ys}, F, J.Con1(S.Quan.of(mm), Y, YS), ok2, lf2))

def leaf_open(
  n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, b: Bool, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +t: U32, +l: List<&2, U32>, +ys: E.Args, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>,
  lf: Leafed<c, w, m, T0, t0, t, l, ys, T, ES, YS>, eb: {E.Ref.is_call(t) == b : Bool}
) -> J.Stepped<c, w, m, T0, E.Leaf.open(n, E.Leaf{St.st(m), t, ys, b}, l, t0)>:
  match n b lf:
    case 0n _ _:
      {\{Sl.Halted: +m22 => e => ok3 => la => o => (%Equal.sym(S.St, S.St.halt(St.st(m)), St.st(m22), e) : J.Stepped<c, w, m, T0, E.Job.done{_, S.RFL()}>; J.stepped_later(c, w, m, w, m22, T0, E.Job.done{St.st(m22), S.RFL()}, la, A.over(c, w, m22, ok3, T0, o))); \{}} : @s2: Sl.Halted<c, w, m, S.St.halt(St.st(m))> -> J.Stepped<c, w, m, T0, E.Job.done{S.St.halt(St.st(m)), S.RFL()}>}(Sl.halt(c, w, m, ok))
    case 1n+p False{} Leafed{p0, pt, pl, cv, py, q}:
      at_made(c, w, m, T0, t0, ys, YS, Ev.Term.subst(T, ES, 0n), E.Inst.of(St.st(m), t, l), p0, py, q, Su.inst(c, w, m, ok, hc, t, l, T, ES, pt, pl, cv))
    case 1n++p True{} Leafed{p0, +pt, +pl, +cv, py, q}:
      leaf_call(p, c, w, m, ok, hc, T0, t0, t, l, ys, T, ES, YS, p0, pl, cv, py, q, Sp.called(c, w, t, T, eb, pt),
        w2 => m2 => a => ys2 => F => YS2 => ok2 => lf2 => leaf_open(p, c, w2, m2, E.Ref.is_call(a), ok2, hc, T0, t0, a, l, ys2, F, ES, YS2, lf2, {==}))

def leaf(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS)
) -> J.Stepped<c, w, m, T0, E.Leaf.of(St.st(m), t, l, t0, ys)>:
  match he wa:
    case J.Here{p0, _, _, _, q} J.Walk{pt, pl, cv, q2}:
      leaf_open(S.Steps.of(t), c, w, m, E.Ref.is_call(t), ok, hc, T0, t0, t, l, ys, T, ES, YS,
        Leafed{p0, pt, pl, cv, py, J.may_run(c, m, T0, Sp.Calls(XS, H), Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)), q, q2)}, {==})

# The kinds of nodes
# ------------------

# the walk goes on at t2, with the values l2, on the arguments YS2
def walked(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -H: Bk.Term, -XS: List<&2, Sp.Call>, -t: U32, -l: List<&2, U32>, -T: Bk.Term, -ES: List<&2, Bk.Term>, -YS: List<&2, Sp.Call>, wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>,
  -t2: U32, -l2: List<&2, U32>, -T2: Bk.Term, -ES2: List<&2, Bk.Term>, -YS2: List<&2, Sp.Call>, pt: St.Is(c, w, t2, T2), pl: Su.Env(c, w, l2, ES2), cv: Su.Covers(T2, ES2),
  r: St.May<m, J.Runs(c, Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)), Sp.Calls(YS2, Ev.Term.subst(T2, ES2, 0n)))>
) -> J.Walk<c, w, m, H, XS, t2, l2, T2, ES2, YS2>:
  match wa:
    case J.Walk{_, _, _, q}:
      J.Walk{pt, pl, cv, J.may_run(c, m, Sp.Calls(XS, H), Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)), Sp.Calls(YS2, Ev.Term.subst(T2, ES2, 0n)), q, r)}

def walk_env(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -H: Bk.Term, -XS: List<&2, Sp.Call>, -t: U32, -l: List<&2, U32>, -T: Bk.Term, -ES: List<&2, Bk.Term>, -YS: List<&2, Sp.Call>, wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>) -> Su.Both<Su.Env(c, w, l, ES), Su.Covers(T, ES)>:
  match wa:
    case J.Walk{_, pl0, cv0, _}:
      Su.Both{pl0, cv0}

def fst(-A: Data, -B: Data, p: Su.Both<A, B>) -> A:
  match p:
    case Su.Both{a, _}:
      a

def snd(-A: Data, -B: Data, p: Su.Both<A, B>) -> B:
  match p:
    case Su.Both{_, b}:
      b
def tree_node(
  -c: St.Ctx, -w: Mg.Rows, node: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS),
  +mm: U32, +a: U32, +b: U32, +F: Bk.Term, +X: Bk.Term, pf: St.Is(c, w, a, F), px: St.Is(c, w, b, X), +eq: {T == Bk.Term.App{Mg.Quan.of(mm), F, X} : Bk.Term}, en: {S.Ref.is_node(t, b) == node : Bool}
) -> J.Stepped<c, w, m, T0, E.Tree.node(node, St.st(m), mm, a, b, t0, h, xs, t, l, ys)>:
  match node:
    case False{}:
      leaf(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, T, ES, YS, he, wa, py)
    case True{}:
      +pc = walk_env(c, w, m, H, XS, t, l, T, ES, YS, wa)
      +pl = fst(Su.Env(c, w, l, ES), Su.Covers(T, ES), pc)
      +cv = snd(Su.Env(c, w, l, ES), Su.Covers(T, ES), pc)
      +X2 = Ev.Term.subst(X, ES, 0n)
      +t1 = J.Con1(S.Quan.of(mm), X2, YS)
      +b2 = E.Var.value(S.Ref.is(b, S.K.VAR()), b, l)
      +g = var_value(c, w, S.Ref.is(b, S.K.VAR()), b, X, l, ES, px, pl, covers_x(mm, F, X, T, ES, eq, cv), {==}, Kt.and.r(S.Ref.is(t, S.K.APL()), Bool.or(S.Ref.is(b, S.K.VAR()), S.Ref.is_free(b)), en))
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.tree{t0, h, xs, a, l, E.Args.arg{S.Quan.of(mm), b2, ys}, H, XS, F, ES, t1, {==}, he,
        walked(c, w, m, H, XS, t, l, T, ES, YS, wa, a, l, F, ES, t1, pf, pl, covers_f(mm, F, X, T, ES, eq, cv),
          St.May.yes{J.run_eq(St.Ctx.ds(c), Sp.Calls(YS, Ev.Term.subst(T, ES, 0n)), Sp.Calls(t1, Ev.Term.subst(F, ES, 0n)), node_eq(mm, F, X, T, ES, YS, eq))}),
        Sp.Args.arg{S.Quan.of(mm), b2, ys, X2, YS, {==}, fst(St.Is(c, w, b2, X2), Sl.Tight(X2), g), snd(St.Is(c, w, b2, X2), Sl.Tight(X2), g), Bi.keep_quan(mm), py, {==}}}}

def tree_lam(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args,
  +H: Bk.Term, +XS: List<&2, Sp.Call>, +T: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +wa: J.Walk<c, w, m, H, XS, t, l, T, ES, YS>, +py: Sp.Args.Is(c, w, ys, YS), p: Sp.Args.Is(c, w, ys, YS),
  +mm: U32, +a: U32, +b: U32, +cc: U32, +F: Bk.Term, +pf: St.Is(c, w, a, F), +eq: {T == Bk.Term.Lam{Mg.Quan.of(mm), F} : Bk.Term}
) -> J.Stepped<c, w, m, T0, E.Tree.lam(St.View.st(m, mm, a, b, cc), t0, h, xs, t, l, ys)>:
  match p:
    case Sp.Args.nil{+e, _}:
      %Equal.sym(E.Args, ys, E.Args.nil{}, e) : J.Stepped<c, w, m, T0, E.Tree.lam(St.View.st(m, mm, a, b, cc), t0, h, xs, t, l, _)>
      (%e : J.Stepped<c, w, m, T0, E.Stuck.of(St.st(m), t0, h, xs, t, l, _)>; A.stuck(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he, t, l, ys, T, ES, YS, wa, py))
    case Sp.Args.arg{+q, +x, +rest, +X, +more, +e, +px, +tx, _, +pr, +eY}:
      +t3 = Ev.Term.subst(F, ES, 1n)
      -t2 = Sp.Calls(more, Ev.Term.subst(F, Con{X, ES}, 0n))
      +t1: Bk.Term = Bk.Term.Lam{Mg.Quan.of(mm), t3}
      %Equal.sym(E.Args, ys, E.Args.arg{q, x, rest}, e) : J.Stepped<c, w, m, T0, E.Tree.lam(St.View.st(m, mm, a, b, cc), t0, h, xs, t, l, _)>
      +pc = walk_env(c, w, m, H, XS, t, l, T, ES, YS, wa)
      +pl = fst(Su.Env(c, w, l, ES), Su.Covers(T, ES), pc)
      +cv = snd(Su.Env(c, w, l, ES), Su.Covers(T, ES), pc)
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.tree{t0, h, xs, a, Con{x, l}, rest, H, XS, F, Con{X, ES}, more, {==}, he,
        walked(c, w, m, H, XS, t, l, T, ES, YS, wa, a, Con{x, l}, F, Con{X, ES}, more, pf, Su.Both{Su.Both{px, tx}, pl}, Ac.le_sub(1n, Mg.Term.loose(F), List.length(&2, Bk.Term, ES), (%eq : Su.Covers(_, ES); cv)),
          St.May.yes{
            %Equal.sym(Bk.Term, T, Bk.Term.Lam{Mg.Quan.of(mm), F}, eq) : J.Runs(c, Sp.Calls(YS, Ev.Term.subst(_, ES, 0n)), t2)
            %Equal.sym(List<&2, Sp.Call>, YS, J.Con1(q, X, more), eY) : J.Runs(c, Sp.Calls(_, t1), t2)
            (%Sb.subst_inst(F, ES, X) : J.Runs(c, Sp.Calls(J.Con1(q, X, more), t1), Sp.Calls(more, _)); J.run_calls(St.Ctx.ds(c), more, Bk.Term.App{Mg.Quan.of(q), t1, X}, Ev.Term.inst(t3, X), Rn.beta(St.Ctx.ds(c), Mg.Quan.of(q), Mg.Quan.of(mm), t3, X)))}), pr}}

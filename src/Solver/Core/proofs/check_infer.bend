import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./eval.bend as El
import ./check_base.bend as B
import ./check_types.bend as T
import ./check_job.bend as J
import ./check_rules.bend as R
import ./check_cx.bend as X
import ./check_step.bend as P
import ./kind_way.bend as KW
import ../../../Shared/proofs/split.bend as By

# The type of a term, by its kind
# ===============================

# Variables
# ---------

def cell_typed(
  +c: St.Ctx, +cs: FT.Cells(), +n: Nat, +S0: Bk.Term, +X0: Bk.Term, +T0: Bk.Term,
  eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X0, T0}} : Maybe<FT.Cell>}, eX: {X0 == S0 : Bk.Term}, s: J.Soft<c, cs, S0, Bk.Term.Rfl{}>
) -> Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, S0, T0)>:
  match s:
    case J.Soft{g, _, _}:
      %eX : Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, _, T0)>
      {\{FT.Got: _ => bt => p => Su.Both{bt, p}; \{}} : @g2: FT.Got<St.Ctx.ds(c), cs, X0, T0> -> Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, X0, T0)>}(FT.good_get(St.Ctx.ds(c), cs, n, X0, T0, eg, g))

# the type of the cell n
def cell_told(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +cs: FT.Cells(), -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: Nat, +S0: Bk.Term, +X0: Bk.Term, +T0: Bk.Term,
  eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X0, T0}} : Maybe<FT.Cell>}, eX: {X0 == S0 : Bk.Term}, +t: U32, +e: List<&2, U32>, pt: B.Valued<c, w, t, e, T0>,
  so: St.May<m, J.Soft<c, cs, S0, Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, S0, Q)
) -> Q(w, m, t, e):
  back(w, m, t, e, Sl.later_refl(w, m), J.Inferred{T0, pt,
    B.may_map(m, J.Soft<c, cs, S0, Bk.Term.Rfl{}>, Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, S0, T0)>, s => cell_typed(c, cs, n, S0, X0, T0, eg, eX, s), so)})

def level_had(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cs: FT.Cells(), -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: Nat, +x: U32, +S0: Bk.Term, px: St.Is(c, w, x, S0),
  -y: Ch.Ty, h: X.Had<c, w, y, cs, n>, so: St.May<m, J.Soft<c, cs, S0, Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, S0, Q)
) -> J.Stepped<c, w, m, Ch.Job.same(St.st(m), y, x), Q>:
  match h:
    case X.Had.none{+e, _}:
      %Equal.sym(Ch.Ty, y, Ch.Ty{0, 0, Nil{}}, e) : J.Stepped<c, w, m, Ch.Job.same(St.st(m), _, x), Q>
      By.bool(U32.is_eq(0, x), b => J.Stepped<c, w, m, Ch.Job.same.if(b, St.st(m), 0, Nil{}), Q>, J.step(c, w, m, ok, Ch.Job.done{St.st(m), 0, Nil{}}, Q, J.JobIs.done{0, Nil{}, {==}, J.NZ.no{{==}}}), J.no(c, w, m, ok, Q))
    case X.Had.some{+v, +t, +e, +X0, +T0, ey, eg, B.TyOf{pv, _, pt}}:
      %Equal.sym(Ch.Ty, y, Ch.Ty{v, t, e}, ey) : J.Stepped<c, w, m, Ch.Job.same(St.st(m), _, x), Q>
      By.bool.of(U32.is_eq(v, x), b2 => J.Stepped<c, w, m, Ch.Job.same.if(b2, St.st(m), t, e), Q>, eb => J.step(c, w, m, ok, Ch.Job.done{St.st(m), t, e}, Q, J.JobIs.done{t, e, {==}, J.nz_yes(t, Q(w, m, t, e), cell_told(c, w, m, cs, Q, n, S0, X0, T0, eg, Sl.is_one(c, w, m, ok, x, X0, S0, (%Q.eq.of(v, x, eb) : St.Is(c, w, _, X0); pv), px), t, e, pt, so, back))}), eb => J.no(c, w, m, ok, Q))

def cx_get(-c: St.Ctx, -w: Mg.Rows, cx: Ch.Cx, +cs: FT.Cells(), -xs: List<&2, Bk.Term>, p: B.CxIs(c, w, cx, cs, xs), +i: U32) -> X.Had<c, w, Ch.Types.get(X.Cx.ts(cx), i), cs, U32.to_nat(i)>:
  match cx p:
    case Ch.Cx{_, _, +ts} B.CxOf{_, _, _, pt}:
      X.tys_get(c, w, ts, cs, pt, U32.is_zero(i), i, {==})

# the variable x of the level i
def level(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +i: U32, +x: U32, +T0: Bk.Term,
  px: St.Is(c, w, x, T0), tx: Sl.Tight(T0), u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Job.level(St.st(m), cx, i, x), Q>:
  match cx u:
    case Ch.Cx{+l, +vs, +ts} P.ToInfer{pc, _, so, back}:
      level_had(c, w, m, ok, cs, Q, U32.to_nat(U32.sub(l, U32.inc(i))), x, J.At(T0, xs), (%R.at_tight(T0, xs, tx) : St.Is(c, w, x, _); px),
        Ch.Types.get(ts, U32.sub(l, U32.inc(i))), cx_get(c, w, cx, cs, xs, pc, U32.sub(l, U32.inc(i))), so, back)

def index_had(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: Nat,
  vs: B.Vals(xs, cs), cv: Su.Covers(Bk.Term.Var{n}, xs), -y: Ch.Ty, h: X.Had<c, w, y, cs, n>, so: St.May<m, J.Soft<c, cs, Ev.Env.sub(xs, n), Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, Ev.Env.sub(xs, n), Q)
) -> J.Stepped<c, w, m, Ch.Job.type(St.st(m), y), Q>:
  match h:
    case X.Had.none{_, h}:
      Empty.absurd(J.Stepped<c, w, m, Ch.Job.type(St.st(m), y), Q>, X.vals_in(xs, cs, n, vs, cv, h))
    case X.Had.some{+v, +t, +e, +X0, +T0, ey, +eg, B.TyOf{_, _, pt}}:
      %Equal.sym(Ch.Ty, y, Ch.Ty{v, t, e}, ey) : J.Stepped<c, w, m, Ch.Job.type(St.st(m), _), Q>
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), t, e}, Q, J.JobIs.done{t, e, {==}, J.nz_yes(t, Q(w, m, t, e),
        cell_told(c, w, m, cs, Q, n, Ev.Env.sub(xs, n), X0, T0, eg, Equal.sym(Bk.Term, Ev.Env.sub(xs, n), X0, X.vals_get(xs, cs, n, vs, cv, X0, T0, eg)), t, e, pt, so, back))})

def closed_tight(+T0: Bk.Term, h: {St.Closed(T0) == True{} : Bool}) -> Sl.Tight(T0):
  K.eq.nat(Mg.Term.loose(T0), 0n, K.and.l(Nat.is_eq(Mg.Term.loose(T0), 0n), Mg.Term.below(T0, 0n), h))

def closed_low(+T0: Bk.Term, h: {St.Closed(T0) == True{} : Bool}) -> FT.Below(0n, T0):
  K.and.r(Nat.is_eq(Mg.Term.loose(T0), 0n), Mg.Term.below(T0, 0n), h)

def tight_shut(+T0: Bk.Term, h: Sl.Tight(T0)) -> {Th.Term.is_closed(T0, 0n) == True{} : Bool}:
  Fr.loose_closed(T0, 0n, (%Equal.sym(Nat, Mg.Term.loose(T0), 0n, h) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}))

def ref_told(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +cs: FT.Cells(), -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +k: Mg.Name, +x: U32, p: El.TypeOf<c, w, k, x>,
  back: J.FinT(c, w, m, cs, Bk.Term.Ref{k}, Q)
) -> J.Stepped<c, w, m, Ch.Job.done{St.st(m), x, Nil{}}, Q>:
  match p:
    case El.TypeOf.none{e}:
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), x, Nil{}}, Q, J.JobIs.done{x, Nil{}, {==}, J.NZ.no{e}})
    case El.TypeOf.some{+T0, +v, +o, +g, pt, +h}:
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), x, Nil{}}, Q, J.JobIs.done{x, Nil{}, {==}, J.nz_yes(x, Q(w, m, x, Nil{}),
        back(w, m, x, Nil{}, Sl.later_refl(w, m), J.Inferred{T0, P.closed_ty(c, w, x, T0, pt, closed_tight(T0, h), Sb.subst_nil(T0, 0n)), St.May.yes{Su.Both{Fr.below_up(T0, 0n, FT.Cells.len(cs), K.le.of_zero(FT.Cells.len(cs)), closed_low(T0, h)), %Fr.bound_same(Bk.Term.Ref{k}, 0n, FT.Cells.len(cs), 0n, {==}, Fr.solid_name(St.Ctx.ds(c), k, k, T0, v, o, so, g)) : TD.TypedD<St.Ctx.ds(c), FT.Ctx(cs), _, FT.Bd(FT.Cells.len(cs), T0, 0n)> %Fr.bound_same(T0, 0n, FT.Cells.len(cs), 0n, tight_shut(T0, closed_tight(T0, h)), closed_low(T0, h)) : TD.TypedD<St.Ctx.ds(c), FT.Ctx(cs), Bk.Term.Ref{k}, _> TD.TypedD.ref{k, k, T0, v, o, g, tight_shut(T0, closed_tight(T0, h)), {==}, {==}}}}}))})

# Terms of two parts
# ------------------

def inf_call(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, hq: B.IsQuan(q), +f: U32, +x: U32, +F: Bk.Term, +V: Bk.Term, pf: St.Is(c, w, f, F), pa: St.Is(c, w, x, V), u: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Q>
) -> J.Stepped<c, w, m, Ch.Job.call{St.st(m), cx, q, f, x}, Q>:
  match u:
    case P.ToInfer{px, cv, so, back}:
      J.step(c, w, m, ok, Ch.Job.call{St.st(m), cx, q, f, x}, Q, J.JobIs.call{cx, q, f, x, cs, xs, F, V, {==}, hq, px, pf, pa, cv, so, back})

def ann_is(
  +c: St.Ctx, +cs: FT.Cells(), +V: Bk.Term, +D: Bk.Term, s: J.Soft<c, cs, Bk.Term.Ann{V, D}, Bk.Term.Rfl{}>, p: Su.Both<J.Holds(c, cs, D, Th.Term.T1()), J.Holds(c, cs, V, D)>
) -> Su.Both<FT.Below(FT.Cells.len(cs), D), J.Holds(c, cs, Bk.Term.Ann{V, D}, D)>:
  match s p:
    case J.Soft{_, b, _} Su.Both{p1, p2}:
      Su.Both{K.and.r(Mg.Term.below(V, FT.Cells.len(cs)), Mg.Term.below(D, FT.Cells.len(cs)), b), R.ann(c, cs, V, D, p1, p2)}

def Quans() -> Bk.Term:
  Bk.Term.Enu{Th.Names.quans()}

# By kinds
# --------

# the quantity of a row, as the job has it
def quan_eq(+n: U32, -T0: Bk.Term, f: Bk.Quan -> Bk.Term, e: {T0 == f(Mg.Quan.of(n)) : Bk.Term}) -> {T0 == f(Mg.Quan.of(S.Quan.of(n))) : Bk.Term}:
  %Equal.sym(Bk.Quan, Mg.Quan.of(S.Quan.of(n)), Mg.Quan.of(n), T.quan_same(n)) : {T0 == f(_) : Bk.Term}
  e

def to_is(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -T0: Bk.Term, -T1: Bk.Term, e: {T0 == T1 : Bk.Term}, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>) -> P.ToInfer<c, w, m, cx, cs, xs, T1, Q>:
  %e : P.ToInfer<c, w, m, cx, cs, xs, _, Q>
  u

def view0(-c: St.Ctx, -w: Mg.Rows, -t: U32, -T0: Bk.Term, p: St.Is(c, w, t, T0), -k: Nat, ek: {Mg.Knd(t) == k : Nat}, f: {Mg.Form(k) == 0n : Nat}) -> Mg.View0<St.Ctx.N(c), t, k, T0>:
  %f : Mg.Viewed(St.Ctx.N(c), w, t, _, k, T0)
  Mg.Is.view(St.Ctx.N(c), w, t, T0, p, k, ek)

# a kind that has no type of its own
def none_row(
  k: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -cx: Ch.Cx, -t: U32, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, r: P.AnyRow<m, t>,
  h: @-n: U32 -> @-a: U32 -> @-b: U32 -> @-d: U32 -> {Ch.Job.no(St.st(m)) == Ch.Infer.row(k, S.View{St.st(m), n, a, b, d}, cx, t) : Ch.Job}
) -> J.Stepped<c, w, m, Ch.Infer.row(k, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case P.AnyRow{n, a, b, d, ev}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(k, _, cx, t), Q>
      %h(n, a, b, d) : J.Stepped<c, w, m, _, Q>
      J.no(c, w, m, ok, Q)

def go_app(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  r: T.Row2<c, w, m, t, 1n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(2n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(2n, _, cx, t), Q>
      inf_call(c, w, m, ok, cx, cs, xs, Q, S.Quan.of(n), T.quan_is(n), a, b, V, D, pa, pb,
        to_is(c, w, m, cx, cs, xs, T0, Bk.Term.App{Mg.Quan.of(S.Quan.of(n)), V, D}, quan_eq(n, T0, q => Bk.Term.App{q, V, D}, eq), Q, u))

def go_apl(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  r: T.Row2<c, w, m, t, 2n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(2n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(2n, _, cx, t), Q>
      inf_call(c, w, m, ok, cx, cs, xs, Q, S.Quan.of(n), T.quan_is(n), a, b, V, D, pa, pb,
        to_is(c, w, m, cx, cs, xs, T0, Bk.Term.App{Mg.Quan.of(S.Quan.of(n)), V, D}, quan_eq(n, T0, q => Bk.Term.App{q, V, D}, eq), Q, u))

def go_ann(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  r: T.Row2<c, w, m, t, 5n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(6n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, +pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(6n, _, cx, t), Q>
      {\{P.ToInfer: +px => +cv => +so => back => J.step(c, w, m, ok, Ch.Job.give{St.st(m), cx, b, Ch.Ex.of(S.T1()), cx, a, Ch.Ex.ty{b, Ch.Cx.e(cx)}, b, Ch.Cx.e(cx)}, Q, J.JobIs.give{cx, b, Ch.Ex.of(S.T1()), cs, xs, D, Th.Term.T1(), cx, a, Ch.Ex.ty{b, Ch.Cx.e(cx)}, cs, xs, V, J.At(D, xs), b, Ch.Cx.e(cx), {==}, J.Asks{px, pb, Fr.most_r(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), P.ty_t1(c, w, m, ok, ba), B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Ann{V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(D, xs), Th.Term.T1()>, s => {\{J.Soft: g => b3 => _ => J.Soft{g, K.and.r(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(J.At(D, xs), FT.Cells.len(cs)), b3), {==}}; \{}} : @s2: J.Soft<c, cs, Bk.Term.Ann{J.At(V, xs), J.At(D, xs)}, Bk.Term.Rfl{}> -> J.Soft<c, cs, J.At(D, xs), Th.Term.T1()>}(s), so)}, J.Asks{px, pa, Fr.most_l(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), B.Valued{D, xs, pb, X.cx_env(c, w, cx, cs, xs, px), Fr.most_r(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), {==}}, B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Ann{V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(V, xs), J.At(D, xs)>, s => {\{J.Soft: g2 => +b2 => _ => J.Soft{g2, K.and.l(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(J.At(D, xs), FT.Cells.len(cs)), b2), K.and.r(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(J.At(D, xs), FT.Cells.len(cs)), b2)}; \{}} : @s3: J.Soft<c, cs, Bk.Term.Ann{J.At(V, xs), J.At(D, xs)}, Bk.Term.Rfl{}> -> J.Soft<c, cs, J.At(V, xs), J.At(D, xs)>}(s), so)}, P.told(c, w, m, cs, J.At(Bk.Term.Ann{V, D}, xs), Q, back, b, Ch.Cx.e(cx), J.At(D, xs), B.Valued{D, xs, pb, X.cx_env(c, w, cx, cs, xs, px), Fr.most_r(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), {==}}, J.Soft<c, cs, J.At(Bk.Term.Ann{V, D}, xs), Bk.Term.Rfl{}>, so, Su.Both<J.Holds(c, cs, J.At(D, xs), Th.Term.T1()), J.Holds(c, cs, J.At(V, xs), J.At(D, xs))>, s => p => ann_is(c, cs, J.At(V, xs), J.At(D, xs), s, p))}); \{}} : @u2: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Ann{V, D}, Q> -> J.Stepped<c, w, m, Ch.Job.give{St.st(m), cx, b, Ch.Ex.of(S.T1()), cx, a, Ch.Ex.ty{b, Ch.Cx.e(cx)}, b, Ch.Cx.e(cx)}, Q>}(to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Ann{V, D}, eq, Q, u))

def go_min(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  r: T.Row2<c, w, m, t, 8n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(9n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(9n, _, cx, t), Q>
      {\{P.ToInfer: +px => +cv => +so => back => J.step(c, w, m, ok, Ch.Job.give{St.st(m), cx, a, Ch.Ex.of(S.QS()), cx, b, Ch.Ex.of(S.QS()), S.QS(), Nil{}}, Q, J.JobIs.give{cx, a, Ch.Ex.of(S.QS()), cs, xs, V, Quans, cx, b, Ch.Ex.of(S.QS()), cs, xs, D, Quans, S.QS(), Nil{}, {==}, J.Asks{px, pa, Fr.most_l(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), P.ty_qs(c, w, m, ok, ba), B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Min{V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(V, xs), Quans>, s => {\{J.Soft: g => b2 => _ => J.Soft{g, K.and.l(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(J.At(D, xs), FT.Cells.len(cs)), b2), {==}}; \{}} : @s2: J.Soft<c, cs, Bk.Term.Min{J.At(V, xs), J.At(D, xs)}, Bk.Term.Rfl{}> -> J.Soft<c, cs, J.At(V, xs), Quans>}(s), so)}, J.Asks{px, pb, Fr.most_r(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), P.ty_qs(c, w, m, ok, ba), B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Min{V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(D, xs), Quans>, s => {\{J.Soft: g2 => b3 => _ => J.Soft{g2, K.and.r(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(J.At(D, xs), FT.Cells.len(cs)), b3), {==}}; \{}} : @s3: J.Soft<c, cs, Bk.Term.Min{J.At(V, xs), J.At(D, xs)}, Bk.Term.Rfl{}> -> J.Soft<c, cs, J.At(D, xs), Quans>}(s), so)}, P.told(c, w, m, cs, J.At(Bk.Term.Min{V, D}, xs), Q, back, S.QS(), Nil{}, Quans, P.ty_qs(c, w, m, ok, ba), Unit, St.May.yes{Unit{}}, Su.Both<J.Holds(c, cs, J.At(V, xs), Quans), J.Holds(c, cs, J.At(D, xs), Quans)>, s => p => {\{Su.Both: p1 => p2 => Su.Both{{==}, R.min(c, cs, J.At(V, xs), J.At(D, xs), p1, p2)}; \{}} : @p3: Su.Both<J.Holds(c, cs, J.At(V, xs), Quans), J.Holds(c, cs, J.At(D, xs), Quans)> -> Su.Both<FT.Below(FT.Cells.len(cs), Quans), J.Holds(c, cs, Bk.Term.Min{J.At(V, xs), J.At(D, xs)}, Quans)>}(p))}); \{}} : @u2: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Min{V, D}, Q> -> J.Stepped<c, w, m, Ch.Job.give{St.st(m), cx, a, Ch.Ex.of(S.QS()), cx, b, Ch.Ex.of(S.QS()), S.QS(), Nil{}}, Q>}(to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Min{V, D}, eq, Q, u))

def go_all(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  r: T.Row2<c, w, m, t, 17n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(3n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, +pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(3n, _, cx, t), Q>
      {\{P.ToInfer: +px => +cv => +so => back => J.step(c, w, m, ok, Ch.Job.give{St.st(m), cx, a, Ch.Ex.of(Ch.Kind.of(S.Quan.of(n), S.T1())), Ch.Cx.bind(cx, a, Ch.Cx.e(cx)), b, Ch.Ex.of(S.T1()), S.T1(), Nil{}}, Q, J.JobIs.give{cx, a, Ch.Ex.of(Ch.Kind.of(S.Quan.of(n), S.T1())), cs, xs, V, Th.Term.kindof(Mg.Quan.of(S.Quan.of(n)), Th.Term.T1()), Ch.Cx.bind(cx, a, Ch.Cx.e(cx)), b, Ch.Ex.of(S.T1()), Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(V, xs)}, cs}, Con{Fr.Term.free(FT.Cells.len(cs)), xs}, D, Th.Term.T1(), S.T1(), Nil{}, {==}, J.Asks{px, pa, T.bind_a(V, D, P.len(xs), cv), P.kind_ty(S.Quan.of(n), T.quan_is(n), c, w, S.T1(), Th.Term.T1(), P.ty_t1(c, w, m, ok, ba), P.ty_t1(c, w, m, ok, ba), P.ty_t2(c, w, m, ok, ba)), B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.All{Mg.Quan.of(S.Quan.of(n)), V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(V, xs), Th.Term.kindof(Mg.Quan.of(S.Quan.of(n)), Th.Term.T1())>, s => {\{J.Soft: g => b2 => _ => J.Soft{g, K.and.l(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(D, xs, 1n), FT.Cells.len(cs)), b2), P.kindof_low(Mg.Quan.of(S.Quan.of(n)), Th.Term.T1(), FT.Cells.len(cs), {==})}; \{}} : @s2: J.Soft<c, cs, Bk.Term.All{Mg.Quan.of(S.Quan.of(n)), J.At(V, xs), Ev.Term.subst(D, xs, 1n)}, Bk.Term.Rfl{}> -> J.Soft<c, cs, J.At(V, xs), Th.Term.kindof(Mg.Quan.of(S.Quan.of(n)), Th.Term.T1())>}(s), so)}, J.Asks{X.cx_bind(c, w, cx, cs, xs, px, ro, a, Ch.Cx.e(cx), J.At(V, xs), B.Valued{V, xs, pa, X.cx_env(c, w, cx, cs, xs, px), T.bind_a(V, D, P.len(xs), cv), {==}}), pb, T.bind_b(V, D, P.len(xs), cv), P.ty_t1(c, w, m, ok, ba), B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.All{Mg.Quan.of(S.Quan.of(n)), V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(V, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Th.Term.T1()>, s => {\{J.Soft: g2 => +b3 => _ => P.soft_bind(c, cs, xs, J.At(V, xs), D, Th.Term.T1(), g2, K.and.l(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(D, xs, 1n), FT.Cells.len(cs)), b3), K.and.r(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(D, xs, 1n), FT.Cells.len(cs)), b3), {==}); \{}} : @s3: J.Soft<c, cs, Bk.Term.All{Mg.Quan.of(S.Quan.of(n)), J.At(V, xs), Ev.Term.subst(D, xs, 1n)}, Bk.Term.Rfl{}> -> J.Soft<c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(V, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Th.Term.T1()>}(s), so)}, P.told(c, w, m, cs, J.At(Bk.Term.All{Mg.Quan.of(S.Quan.of(n)), V, D}, xs), Q, back, S.T1(), Nil{}, Th.Term.T1(), P.ty_t1(c, w, m, ok, ba), J.Soft<c, cs, J.At(Bk.Term.All{Mg.Quan.of(S.Quan.of(n)), V, D}, xs), Bk.Term.Rfl{}>, so, Su.Both<J.Holds(c, cs, J.At(V, xs), Th.Term.kindof(Mg.Quan.of(S.Quan.of(n)), Th.Term.T1())), J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(V, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Th.Term.T1())>, s => p => {\{J.Soft: _ => b4 => _ => \{Su.Both: p1 => p2 => Su.Both{{==}, R.all(c, cs, xs, Mg.Quan.of(S.Quan.of(n)), V, D, K.and.r(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(D, xs, 1n), FT.Cells.len(cs)), b4), p1, p2)}; \{}}; \{}} : @s4: J.Soft<c, cs, J.At(Bk.Term.All{Mg.Quan.of(S.Quan.of(n)), V, D}, xs), Bk.Term.Rfl{}> -> @p3: Su.Both<J.Holds(c, cs, J.At(V, xs), Th.Term.kindof(Mg.Quan.of(S.Quan.of(n)), Th.Term.T1())), J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(V, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Th.Term.T1())> -> Su.Both<FT.Below(FT.Cells.len(cs), Th.Term.T1()), J.Holds(c, cs, J.At(Bk.Term.All{Mg.Quan.of(S.Quan.of(n)), V, D}, xs), Th.Term.T1())>}(s, p))}); \{}} : @u2: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.All{Mg.Quan.of(S.Quan.of(n)), V, D}, Q> -> J.Stepped<c, w, m, Ch.Job.give{St.st(m), cx, a, Ch.Ex.of(Ch.Kind.of(S.Quan.of(n), S.T1())), Ch.Cx.bind(cx, a, Ch.Cx.e(cx)), b, Ch.Ex.of(S.T1()), S.T1(), Nil{}}, Q>}(to_is(c, w, m, cx, cs, xs, T0, Bk.Term.All{Mg.Quan.of(S.Quan.of(n)), V, D}, quan_eq(n, T0, q => Bk.Term.All{q, V, D}, eq), Q, u))

def go_typ(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  r: T.Row1<c, w, m, t, 19n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(4n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row1{+n, +a, +b, +d, +V, ev, pa, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(4n, _, cx, t), Q>
      {\{P.ToInfer: +px => +cv => +so => back => J.step(c, w, m, ok, Ch.Job.one{St.st(m), cx, a, Ch.Ex.of(S.QS()), S.T1()}, Q, J.JobIs.one{cx, a, Ch.Ex.of(S.QS()), S.T1(), cs, xs, V, Quans, {==}, J.Asks{px, pa, cv, P.ty_qs(c, w, m, ok, ba), B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Typ{V}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(V, xs), Quans>, s => {\{J.Soft: g => b2 => _ => J.Soft{g, b2, {==}}; \{}} : @s2: J.Soft<c, cs, Bk.Term.Typ{J.At(V, xs)}, Bk.Term.Rfl{}> -> J.Soft<c, cs, J.At(V, xs), Quans>}(s), so)}, P.told(c, w, m, cs, J.At(Bk.Term.Typ{V}, xs), Q, back, S.T1(), Nil{}, Th.Term.T1(), P.ty_t1(c, w, m, ok, ba), Unit, St.May.yes{Unit{}}, J.Holds(c, cs, J.At(V, xs), Quans), s => p => Su.Both{{==}, R.typ(c, cs, J.At(V, xs), p)})}); \{}} : @u2: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Typ{V}, Q> -> J.Stepped<c, w, m, Ch.Job.one{St.st(m), cx, a, Ch.Ex.of(S.QS()), S.T1()}, Q>}(to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Typ{V}, eq, Q, u))

def go_eql(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  r: T.Row3<c, w, m, t, 21n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(10n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row3{+n, +a, +b, +d, +V, +D, +Z, ev, pa, pb, pd, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(10n, _, cx, t), Q>
      {\{P.ToInfer: px => cv => so => back => J.step(c, w, m, ok, Ch.Job.eql{St.st(m), cx, a, b, d}, Q, J.JobIs.eql{cx, a, b, d, cs, xs, V, D, Z, {==}, px, pa, pb, pd, cv, so, back}); \{}} : @u2: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Eql{V, D, Z}, Q> -> J.Stepped<c, w, m, Ch.Job.eql{St.st(m), cx, a, b, d}, Q>}(to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Eql{V, D, Z}, eq, Q, u))

def go_flt(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0),
  r: T.Row1b<c, w, m, t, 4n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(8n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row1b{+n, +a, +b, +d, +V, ev, _, h, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(8n, _, cx, t), Q>
      level(c, w, m, ok, cx, cs, xs, Q, a, t, T0, pt,
        (%Equal.sym(Bk.Term, T0, V, eq) : Sl.Tight(_); K.eq.nat(Mg.Term.loose(V), 0n, K.and.l(Nat.is_eq(Mg.Term.loose(V), 0n), Mg.Term.below(V, U32.to_nat(a)), h))), u)

def go(
  k: Nat, +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  +ek: {Mg.Knd(t) == k : Nat}, +pt: St.Is(c, w, t, T0), u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.go(KW.Infer.old(k), St.st(m), t, cx), Q>:
  match k:
    case 0n:
      J.no(c, w, m, ok, Q)
    case 1n:
      go_app(c, ba, w, m, ok, cx, ro, cs, xs, Q, t, T0, T.row2(c, w, m, ok, t, T0, pt, 1n, ek, {==}), u)
    case 2n:
      go_apl(c, ba, w, m, ok, cx, ro, cs, xs, Q, t, T0, T.row2(c, w, m, ok, t, T0, pt, 2n, ek, {==}), u)
    case 3n:
      {\{Mg.View0: h => eq => cu0 => {\{P.ToInfer: _ => _ => _ => back => {\{El.Typing: +m2 => +x => f => e => ok2 => +la => p2 => (%Equal.sym(E.Got, E.Def.type(St.st(m), S.Ref.at(t)), E.Got{St.st(m2), x, f}, e) : J.Stepped<c, w, m, Ch.Infer.def(_), Q>; J.step_from(c, w, m, w, m2, la, Ch.Job.done{St.st(m2), x, Nil{}}, Q, ref_told(c, P.solid(c, ba), w, m2, ok2, cs, Q, Mg.Names.get(St.Ctx.N(c), S.Ref.at(t)), x, p2, J.fint_later(c, w, m, w, m2, la, cs, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), S.Ref.at(t))}, Q, back)))); \{}} : @p3: El.Typing<c, w, m, Mg.Names.get(St.Ctx.N(c), S.Ref.at(t)), E.Def.type(St.st(m), S.Ref.at(t))> -> J.Stepped<c, w, m, Ch.Infer.def(E.Def.type(St.st(m), S.Ref.at(t))), Q>}(El.def_type(c, w, m, ok, S.Ref.at(t), K.and.r(S.Ref.is_closed(t), Mg.Names.has(St.Ctx.N(c), S.Ref.at(t)), K.and.r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(St.Ctx.N(c), S.Ref.at(t))), h)), cu0)); \{}} : @u2: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), S.Ref.at(t))}, Q> -> J.Stepped<c, w, m, Ch.Infer.def(E.Def.type(St.st(m), S.Ref.at(t))), Q>}(to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), S.Ref.at(t))}, eq, Q, u)); \{}} : @v2: Mg.View0<St.Ctx.N(c), t, 3n, T0> -> J.Stepped<c, w, m, Ch.Infer.def(E.Def.type(St.st(m), S.Ref.at(t))), Q>}(view0(c, w, t, T0, pt, 3n, ek, {==}))
    case 4n:
      go_flt(c, ba, w, m, ok, cx, ro, cs, xs, Q, t, T0, pt, T.row1b(c, w, m, ok, t, T0, pt, 4n, ek, {==}), u)
    case 5n:
      go_ann(c, ba, w, m, ok, cx, ro, cs, xs, Q, t, T0, T.row2(c, w, m, ok, t, T0, pt, 5n, ek, {==}), u)
    case 6n:
      none_row(12n, c, w, m, ok, cx, t, Q, P.any_row(m, t), n => a => b => d => {==})
    case 7n:
      none_row(12n, c, w, m, ok, cx, t, Q, P.any_row(m, t), n => a => b => d => {==})
    case 8n:
      go_min(c, ba, w, m, ok, cx, ro, cs, xs, Q, t, T0, T.row2(c, w, m, ok, t, T0, pt, 8n, ek, {==}), u)
    case 9n:
      none_row(12n, c, w, m, ok, cx, t, Q, P.any_row(m, t), n => a => b => d => {==})
    case 10n:
      none_row(12n, c, w, m, ok, cx, t, Q, P.any_row(m, t), n => a => b => d => {==})
    case 11n:
      none_row(12n, c, w, m, ok, cx, t, Q, P.any_row(m, t), n => a => b => d => {==})
    case 12n:
      J.no(c, w, m, ok, Q)
    case 13n:
      none_row(12n, c, w, m, ok, cx, t, Q, P.any_row(m, t), n => a => b => d => {==})
    case 14n:
      none_row(12n, c, w, m, ok, cx, t, Q, P.any_row(m, t), n => a => b => d => {==})
    case 15n:
      J.no(c, w, m, ok, Q)
    case 16n:
      {\{Mg.View0: _ => eq3 => _ => level(c, w, m, ok, cx, cs, xs, Q, S.Ref.at(t), t, T0, pt, (%Equal.sym(Bk.Term, T0, Bk.Term.Ref{Mg.Free.name(S.Ref.at(t))}, eq3) : Sl.Tight(_); {==}), u); \{}} : @v4: Mg.View0<St.Ctx.N(c), t, 16n, T0> -> J.Stepped<c, w, m, Ch.Job.level(St.st(m), cx, S.Ref.at(t), t), Q>}(view0(c, w, t, T0, pt, 16n, ek, {==}))
    case 17n:
      go_all(c, ba, w, m, ok, cx, ro, cs, xs, Q, t, T0, T.row2(c, w, m, ok, t, T0, pt, 17n, ek, {==}), u)
    case 18n:
      none_row(12n, c, w, m, ok, cx, t, Q, P.any_row(m, t), n => a => b => d => {==})
    case 19n:
      go_typ(c, ba, w, m, ok, cx, ro, cs, xs, Q, t, T0, T.row1(c, w, m, ok, t, T0, pt, 19n, ek, {==}), u)
    case 20n:
      {\{Mg.ViewL: +ks => _ => _ => eq4 => {\{P.ToInfer: _ => _ => _ => back3 => J.step(c, w, m, ok, Ch.Job.done{St.st(m), S.T2(), Nil{}}, Q, J.JobIs.done{S.T2(), Nil{}, {==}, J.nz_yes(S.T2(), Q(w, m, S.T2(), Nil{}), back3(w, m, S.T2(), Nil{}, Sl.later_refl(w, m), J.Inferred{Th.Term.T2(), P.ty_t2(c, w, m, ok, ba), St.May.yes{Su.Both{{==}, R.enu(c, cs, ks)}}}))}); \{}} : @u23: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Enu{ks}, Q> -> J.Stepped<c, w, m, Ch.Job.done{St.st(m), S.T2(), Nil{}}, Q>}(to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Enu{ks}, eq4, Q, u)); \{}} : @v5: Mg.ViewL<St.Ctx.N(c), w, t, T0> -> J.Stepped<c, w, m, Ch.Job.done{St.st(m), S.T2(), Nil{}}, Q>}(Mg.Is.view(St.Ctx.N(c), w, t, T0, pt, 20n, ek))
    case 21n:
      go_eql(c, ba, w, m, ok, cx, ro, cs, xs, Q, t, T0, T.row3(c, w, m, ok, t, T0, pt, 21n, ek, {==}), u)
    case 22n:
      J.no(c, w, m, ok, Q)
    case 23n:
      {\{Mg.View0: _ => eq2 => _ => {\{Ch.Cx: +l => +vs => +ts => \{P.ToInfer: +pc => cv => so => back2 => index_had(c, w, m, ok, cs, xs, Q, U32.to_nat(S.Ref.at(t)), X.cx_vals(c, w, Ch.Cx{l, vs, ts}, cs, xs, pc), cv, Ch.Types.get(ts, S.Ref.at(t)), cx_get(c, w, Ch.Cx{l, vs, ts}, cs, xs, pc, S.Ref.at(t)), so, back2); \{}}; \{}} : @cx2: Ch.Cx -> @u22: P.ToInfer<c, w, m, cx2, cs, xs, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}, Q> -> J.Stepped<c, w, m, Ch.Job.index(St.st(m), cx2, S.Ref.at(t)), Q>}(cx, to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}, eq2, Q, u)); \{}} : @v3: Mg.View0<St.Ctx.N(c), t, 23n, T0> -> J.Stepped<c, w, m, Ch.Job.index(St.st(m), cx, S.Ref.at(t)), Q>}(view0(c, w, t, T0, pt, 23n, ek, {==}))
    case 24n+j:
      none_row(12n, c, w, m, ok, cx, t, Q, P.any_row(m, t), n => a => b => d => {==})

# One step
# --------

# Ch.Infer.of, after its step is taken
def Of(r: S.St & Bool, +c: Ch.Cx, t: U32) -> Ch.Job:
  (s, over) = r
  Ch.Infer.if(Bool.or(over, Ch.Cx.is_deep(c)), s, c, t)

def step(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  +pt: St.Is(c, w, t, T0), u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.of(St.st(m), cx, t), Q>:
  %Equal.sym(Ch.Job, Ch.Infer.of(St.st(m), cx, t), Of(S.St.tick(St.st(m)), cx, t), {\{St.M: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @m2: St.M -> {Ch.Infer.of(St.st(m2), cx, t) == Of(S.St.tick(St.st(m2)), cx, t) : Ch.Job}}(m)) : J.Stepped<c, w, m, _, Q>
  {\{Sl.Ticked: +m22 => +b => e => +ok2 => +la => _ => (%Equal.sym(S.St & Bool, S.St.tick(St.st(m)), (St.st(m22), b), e) : J.Stepped<c, w, m, Of(_, cx, t), Q>; J.step_from(c, w, m, w, m22, la, Ch.Infer.if(Bool.or(b, Ch.Cx.is_deep(cx)), St.st(m22), cx, t), Q, By.bool.of(Bool.or(b, Ch.Cx.is_deep(cx)), b2 => @ro: (@h: {b2 == False{} : Bool} -> X.Room(cx)) -> J.Stepped<c, w, m22, Ch.Infer.if(b2, St.st(m22), cx, t), Q>, eb => ro => J.no(c, w, m22, ok2, Q), eb => ro => (%Equal.sym(Nat, Ch.Infer.way(S.Ref.kind(t)), KW.Infer.old(U32.to_nat(S.Ref.kind(t))), KW.infer_way(t)) : J.Stepped<c, w, m22, Ch.Infer.go(_, St.st(m22), t, cx), Q>; go(U32.to_nat(S.Ref.kind(t)), c, ba, w, m22, ok2, cx, ro({==}), cs, xs, Q, t, T0, {==}, pt, P.infer_later(c, w, m, w, m22, la, cx, cs, xs, T0, Q, u))))(h => X.room(cx, P.not_deep(b, cx, h))))); \{}} : @k2: Sl.Ticked<c, w, m, S.St.tick(St.st(m))> -> J.Stepped<c, w, m, Of(S.St.tick(St.st(m)), cx, t), Q>}(Sl.tick(c, w, m, ok))

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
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

# The type of a term, by its kind
# ===============================

# Variables
# ---------

def no_cell(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, b: Bool) -> J.Stepped<c, w, m, Ch.Job.same.if(b, St.st(m), 0, Nil{}), Q>:
  match b:
    case True{}:
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), 0, Nil{}}, Q, J.JobIs.done{0, Nil{}, {==}, J.NZ.no{{==}}})
    case False{}:
      J.no(c, w, m, ok, Q)

def cell_got(-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term, -T0: Bk.Term, g: FT.Got<St.Ctx.ds(c), cs, X0, T0>) -> Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, X0, T0)>:
  match g:
    case FT.Got{_, bt, p}:
      Su.Both{bt, p}

def cell_typed(
  +c: St.Ctx, +cs: FT.Cells(), +n: Nat, +S0: Bk.Term, +X0: Bk.Term, +T0: Bk.Term,
  eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X0, T0}} : Maybe<FT.Cell>}, eX: {X0 == S0 : Bk.Term}, s: J.Soft<c, cs, S0, Bk.Term.Rfl{}>
) -> Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, S0, T0)>:
  match s:
    case J.Soft{g, _, _}:
      %eX : Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, _, T0)>
      cell_got(c, cs, X0, T0, FT.good_get(St.Ctx.ds(c), cs, n, X0, T0, eg, g))

# the type of the cell n
def cell_told(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +cs: FT.Cells(), -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: Nat, +S0: Bk.Term, +X0: Bk.Term, +T0: Bk.Term,
  eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X0, T0}} : Maybe<FT.Cell>}, eX: {X0 == S0 : Bk.Term}, +t: U32, +e: List<&2, U32>, pt: B.Valued<c, w, t, e, T0>,
  so: St.May<m, J.Soft<c, cs, S0, Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, S0, Q)
) -> Q(w, m, t, e):
  back(w, m, t, e, Sl.later_refl(w, m), J.Inferred{T0, pt,
    B.may_map(m, J.Soft<c, cs, S0, Bk.Term.Rfl{}>, Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, S0, T0)>, s => cell_typed(c, cs, n, S0, X0, T0, eg, eX, s), so)})

# a variable by its number: a cell with that number has its term
def same_cell(
  b: Bool, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cs: FT.Cells(), -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: Nat, +x: U32, +v: U32, eb: {U32.is_eq(v, x) == b : Bool}, +S0: Bk.Term,
  px: St.Is(c, w, x, S0), +X0: Bk.Term, +T0: Bk.Term, eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X0, T0}} : Maybe<FT.Cell>}, pv: St.Is(c, w, v, X0), +t: U32, +e: List<&2, U32>, pt: B.Valued<c, w, t, e, T0>,
  so: St.May<m, J.Soft<c, cs, S0, Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, S0, Q)
) -> J.Stepped<c, w, m, Ch.Job.same.if(b, St.st(m), t, e), Q>:
  match b:
    case True{}:
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), t, e}, Q, J.JobIs.done{t, e, {==}, J.nz_yes(t, Q(w, m, t, e),
        cell_told(c, w, m, cs, Q, n, S0, X0, T0, eg, Sl.is_one(c, w, m, ok, x, X0, S0, (%Q.eq.of(v, x, eb) : St.Is(c, w, _, X0); pv), px), t, e, pt, so, back))})
    case False{}:
      J.no(c, w, m, ok, Q)

def level_had(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cs: FT.Cells(), -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: Nat, +x: U32, +S0: Bk.Term, px: St.Is(c, w, x, S0),
  -y: Ch.Ty, h: X.Had<c, w, y, cs, n>, so: St.May<m, J.Soft<c, cs, S0, Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, S0, Q)
) -> J.Stepped<c, w, m, Ch.Job.same(St.st(m), y, x), Q>:
  match h:
    case X.Had.none{e, _}:
      %Equal.sym(Ch.Ty, y, Ch.Ty{0, 0, Nil{}}, e) : J.Stepped<c, w, m, Ch.Job.same(St.st(m), _, x), Q>
      no_cell(c, w, m, ok, Q, U32.is_eq(0, x))
    case X.Had.some{+v, +t, +e, +X0, +T0, ey, eg, B.TyOf{pv, tv, pt}}:
      %Equal.sym(Ch.Ty, y, Ch.Ty{v, t, e}, ey) : J.Stepped<c, w, m, Ch.Job.same(St.st(m), _, x), Q>
      same_cell(U32.is_eq(v, x), c, w, m, ok, cs, Q, n, x, v, {==}, S0, px, X0, T0, eg, pv, t, e, pt, so, back)

def cx_get(-c: St.Ctx, -w: Mg.Rows, cx: Ch.Cx, +cs: FT.Cells(), -xs: List<&2, Bk.Term>, p: B.CxIs(c, w, cx, cs, xs), +i: U32) -> X.Had<c, w, Ch.Types.get(X.Cx.ts(cx), i), cs, U32.to_nat(i)>:
  match cx p:
    case Ch.Cx{_, _, +ts} B.CxOf{nl, pv, pr, pt}:
      X.tys_get(c, w, ts, cs, pt, U32.is_zero(i), i, {==})

# the variable x of the level i
def level(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +i: U32, +x: U32, +T0: Bk.Term,
  px: St.Is(c, w, x, T0), tx: Sl.Tight(T0), u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Job.level(St.st(m), cx, i, x), Q>:
  match cx u:
    case Ch.Cx{+l, +vs, +ts} P.ToInfer{pc, cv, so, back}:
      level_had(c, w, m, ok, cs, Q, U32.to_nat(U32.sub(l, U32.inc(i))), x, J.At(T0, xs), (%R.at_tight(T0, xs, tx) : St.Is(c, w, x, _); px),
        Ch.Types.get(ts, U32.sub(l, U32.inc(i))), cx_get(c, w, Ch.Cx{l, vs, ts}, cs, xs, pc, U32.sub(l, U32.inc(i))), so, back)

def index_had(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: Nat,
  vs: B.Vals(xs, cs), cv: Su.Covers(Bk.Term.Var{n}, xs), -y: Ch.Ty, h: X.Had<c, w, y, cs, n>, so: St.May<m, J.Soft<c, cs, Ev.Env.sub(xs, n), Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, Ev.Env.sub(xs, n), Q)
) -> J.Stepped<c, w, m, Ch.Job.type(St.st(m), y), Q>:
  match h:
    case X.Had.none{e, h}:
      Empty.absurd(J.Stepped<c, w, m, Ch.Job.type(St.st(m), y), Q>, X.vals_in(xs, cs, n, vs, cv, h))
    case X.Had.some{+v, +t, +e, +X0, +T0, ey, +eg, B.TyOf{pv, tv, pt}}:
      %Equal.sym(Ch.Ty, y, Ch.Ty{v, t, e}, ey) : J.Stepped<c, w, m, Ch.Job.type(St.st(m), _), Q>
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), t, e}, Q, J.JobIs.done{t, e, {==}, J.nz_yes(t, Q(w, m, t, e),
        cell_told(c, w, m, cs, Q, n, Ev.Env.sub(xs, n), X0, T0, eg, Equal.sym(Bk.Term, Ev.Env.sub(xs, n), X0, X.vals_get(xs, cs, n, vs, cv, X0, T0, eg)), t, e, pt, so, back))})

def index(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +i: U32,
  u: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Var{U32.to_nat(i)}, Q>
) -> J.Stepped<c, w, m, Ch.Job.index(St.st(m), cx, i), Q>:
  match cx u:
    case Ch.Cx{+l, +vs, +ts} P.ToInfer{+pc, cv, so, back}:
      index_had(c, w, m, ok, cs, xs, Q, U32.to_nat(i), X.cx_vals(c, w, Ch.Cx{l, vs, ts}, cs, xs, pc), cv, Ch.Types.get(ts, i), cx_get(c, w, Ch.Cx{l, vs, ts}, cs, xs, pc, i), so, back)

# A def
# -----

def ref_same(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +k: Mg.Name, +T0: Bk.Term, +v: Bk.Term, +o: Bool, +l: Nat, g: {Ev.Book.get(St.Ctx.ds(c), k) == Some{Bk.Def{k, T0, v, o}} : Maybe<Bk.Def>}) -> {Bk.Term.Ref{k} == FT.Bd(l, Bk.Term.Ref{k}, 0n) : Bk.Term}:
  Fr.bound_same(Bk.Term.Ref{k}, 0n, l, 0n, {==}, Fr.solid_name(St.Ctx.ds(c), k, k, T0, v, o, so, g))

def closed_tight(+T0: Bk.Term, h: {St.Closed(T0) == True{} : Bool}) -> Sl.Tight(T0):
  K.eq.nat(Mg.Term.loose(T0), 0n, K.and.l(Nat.is_eq(Mg.Term.loose(T0), 0n), Mg.Term.below(T0, 0n), h))

def closed_low(+T0: Bk.Term, h: {St.Closed(T0) == True{} : Bool}) -> FT.Below(0n, T0):
  K.and.r(Nat.is_eq(Mg.Term.loose(T0), 0n), Mg.Term.below(T0, 0n), h)

def tight_shut(+T0: Bk.Term, h: Sl.Tight(T0)) -> {Th.Term.is_closed(T0, 0n) == True{} : Bool}:
  Fr.loose_closed(T0, 0n, (%Equal.sym(Nat, Mg.Term.loose(T0), 0n, h) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}))

def ref_typed(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +k: Mg.Name, +T0: Bk.Term, +v: Bk.Term, +o: Bool, +g: {Ev.Book.get(St.Ctx.ds(c), k) == Some{Bk.Def{k, T0, v, o}} : Maybe<Bk.Def>}, +h: {St.Closed(T0) == True{} : Bool}
) -> Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, Bk.Term.Ref{k}, T0)>:
  Su.Both{Fr.below_up(T0, 0n, FT.Cells.len(cs), K.le.of_zero(FT.Cells.len(cs)), closed_low(T0, h)),
    %ref_same(c, so, k, T0, v, o, FT.Cells.len(cs), g) : TD.TypedD<St.Ctx.ds(c), FT.Ctx(cs), _, FT.Bd(FT.Cells.len(cs), T0, 0n)>
    %Fr.bound_same(T0, 0n, FT.Cells.len(cs), 0n, tight_shut(T0, closed_tight(T0, h)), closed_low(T0, h)) : TD.TypedD<St.Ctx.ds(c), FT.Ctx(cs), Bk.Term.Ref{k}, _>
    TD.TypedD.ref{k, k, T0, v, o, g, tight_shut(T0, closed_tight(T0, h)), {==}, {==}}}

def ref_told(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +cs: FT.Cells(), -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +k: Mg.Name, +x: U32, p: El.TypeOf<c, w, k, x>,
  back: J.FinT(c, w, m, cs, Bk.Term.Ref{k}, Q)
) -> J.Stepped<c, w, m, Ch.Job.done{St.st(m), x, Nil{}}, Q>:
  match p:
    case El.TypeOf.none{e}:
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), x, Nil{}}, Q, J.JobIs.done{x, Nil{}, {==}, J.NZ.no{e}})
    case El.TypeOf.some{+T0, +v, +o, +g, pt, +h}:
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), x, Nil{}}, Q, J.JobIs.done{x, Nil{}, {==}, J.nz_yes(x, Q(w, m, x, Nil{}),
        back(w, m, x, Nil{}, Sl.later_refl(w, m), J.Inferred{T0, P.closed_ty(c, w, x, T0, pt, closed_tight(T0, h), Sb.subst_nil(T0, 0n)), St.May.yes{ref_typed(c, so, cs, k, T0, v, o, g, h)}}))})

def ref_next(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), -w: Mg.Rows, -m: St.M, +cs: FT.Cells(), -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +k: Mg.Name, -r: E.Got, p: El.Typing<c, w, m, k, r>,
  back: J.FinT(c, w, m, cs, Bk.Term.Ref{k}, Q)
) -> J.Stepped<c, w, m, Ch.Infer.def(r), Q>:
  match p:
    case El.Typing{+m2, +x, f, e, ok, +la, p}:
      %Equal.sym(E.Got, r, E.Got{St.st(m2), x, f}, e) : J.Stepped<c, w, m, Ch.Infer.def(_), Q>
      J.step_from(c, w, m, w, m2, la, Ch.Job.done{St.st(m2), x, Nil{}}, Q,
        ref_told(c, so, w, m2, ok, cs, Q, k, x, p, J.fint_later(c, w, m, w, m2, la, cs, Bk.Term.Ref{k}, Q, back)))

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

def ann_soft_d(+c: St.Ctx, +cs: FT.Cells(), +V: Bk.Term, +D: Bk.Term, s: J.Soft<c, cs, Bk.Term.Ann{V, D}, Bk.Term.Rfl{}>) -> J.Soft<c, cs, D, Th.Term.T1()>:
  match s:
    case J.Soft{g, b, _}:
      J.Soft{g, K.and.r(Mg.Term.below(V, FT.Cells.len(cs)), Mg.Term.below(D, FT.Cells.len(cs)), b), {==}}

def ann_soft_v(+c: St.Ctx, +cs: FT.Cells(), +V: Bk.Term, +D: Bk.Term, s: J.Soft<c, cs, Bk.Term.Ann{V, D}, Bk.Term.Rfl{}>) -> J.Soft<c, cs, V, D>:
  match s:
    case J.Soft{g, +b, _}:
      J.Soft{g, K.and.l(Mg.Term.below(V, FT.Cells.len(cs)), Mg.Term.below(D, FT.Cells.len(cs)), b), K.and.r(Mg.Term.below(V, FT.Cells.len(cs)), Mg.Term.below(D, FT.Cells.len(cs)), b)}

def inf_ann(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +x: U32, +t: U32, +V: Bk.Term, +D: Bk.Term, pv: St.Is(c, w, x, V), +pd: St.Is(c, w, t, D), u: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Ann{V, D}, Q>
) -> J.Stepped<c, w, m, Ch.Job.give{St.st(m), cx, t, Ch.Ex.of(S.T1()), cx, x, Ch.Ex.ty{t, Ch.Cx.e(cx)}, t, Ch.Cx.e(cx)}, Q>:
  match u:
    case P.ToInfer{+px, +cv, +so, back}:
      J.step(c, w, m, ok, Ch.Job.give{St.st(m), cx, t, Ch.Ex.of(S.T1()), cx, x, Ch.Ex.ty{t, Ch.Cx.e(cx)}, t, Ch.Cx.e(cx)}, Q,
        J.JobIs.give{cx, t, Ch.Ex.of(S.T1()), cs, xs, D, Th.Term.T1(), cx, x, Ch.Ex.ty{t, Ch.Cx.e(cx)}, cs, xs, V, J.At(D, xs), t, Ch.Cx.e(cx), {==},
          J.Asks{px, pd, Fr.most_r(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), P.ty_t1(c, w, m, ok, ba),
            B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Ann{V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(D, xs), Th.Term.T1()>, s => ann_soft_d(c, cs, J.At(V, xs), J.At(D, xs), s), so)},
          J.Asks{px, pv, Fr.most_l(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), B.Valued{D, xs, pd, X.cx_env(c, w, cx, cs, xs, px), Fr.most_r(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), {==}},
            B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Ann{V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(V, xs), J.At(D, xs)>, s => ann_soft_v(c, cs, J.At(V, xs), J.At(D, xs), s), so)},
          P.told(c, w, m, cs, J.At(Bk.Term.Ann{V, D}, xs), Q, back, t, Ch.Cx.e(cx), J.At(D, xs),
            B.Valued{D, xs, pd, X.cx_env(c, w, cx, cs, xs, px), Fr.most_r(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), {==}},
            J.Soft<c, cs, J.At(Bk.Term.Ann{V, D}, xs), Bk.Term.Rfl{}>, so, Su.Both<J.Holds(c, cs, J.At(D, xs), Th.Term.T1()), J.Holds(c, cs, J.At(V, xs), J.At(D, xs))>,
            s => p => ann_is(c, cs, J.At(V, xs), J.At(D, xs), s, p))})

def Quans() -> Bk.Term:
  Bk.Term.Enu{Th.Names.quans()}

def min_soft_a(+c: St.Ctx, +cs: FT.Cells(), +V: Bk.Term, +D: Bk.Term, s: J.Soft<c, cs, Bk.Term.Min{V, D}, Bk.Term.Rfl{}>) -> J.Soft<c, cs, V, Quans>:
  match s:
    case J.Soft{g, b, _}:
      J.Soft{g, K.and.l(Mg.Term.below(V, FT.Cells.len(cs)), Mg.Term.below(D, FT.Cells.len(cs)), b), {==}}

def min_soft_b(+c: St.Ctx, +cs: FT.Cells(), +V: Bk.Term, +D: Bk.Term, s: J.Soft<c, cs, Bk.Term.Min{V, D}, Bk.Term.Rfl{}>) -> J.Soft<c, cs, D, Quans>:
  match s:
    case J.Soft{g, b, _}:
      J.Soft{g, K.and.r(Mg.Term.below(V, FT.Cells.len(cs)), Mg.Term.below(D, FT.Cells.len(cs)), b), {==}}

def min_is(+c: St.Ctx, +cs: FT.Cells(), +V: Bk.Term, +D: Bk.Term, p: Su.Both<J.Holds(c, cs, V, Quans), J.Holds(c, cs, D, Quans)>) -> Su.Both<FT.Below(FT.Cells.len(cs), Quans), J.Holds(c, cs, Bk.Term.Min{V, D}, Quans)>:
  match p:
    case Su.Both{p1, p2}:
      Su.Both{{==}, R.min(c, cs, V, D, p1, p2)}

def inf_min(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +a: U32, +b: U32, +V: Bk.Term, +D: Bk.Term, pa: St.Is(c, w, a, V), pb: St.Is(c, w, b, D), u: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Min{V, D}, Q>
) -> J.Stepped<c, w, m, Ch.Job.give{St.st(m), cx, a, Ch.Ex.of(S.QS()), cx, b, Ch.Ex.of(S.QS()), S.QS(), Nil{}}, Q>:
  match u:
    case P.ToInfer{+px, +cv, +so, back}:
      J.step(c, w, m, ok, Ch.Job.give{St.st(m), cx, a, Ch.Ex.of(S.QS()), cx, b, Ch.Ex.of(S.QS()), S.QS(), Nil{}}, Q,
        J.JobIs.give{cx, a, Ch.Ex.of(S.QS()), cs, xs, V, Quans, cx, b, Ch.Ex.of(S.QS()), cs, xs, D, Quans, S.QS(), Nil{}, {==},
          J.Asks{px, pa, Fr.most_l(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), P.ty_qs(c, w, m, ok, ba),
            B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Min{V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(V, xs), Quans>, s => min_soft_a(c, cs, J.At(V, xs), J.At(D, xs), s), so)},
          J.Asks{px, pb, Fr.most_r(Mg.Term.loose(V), Mg.Term.loose(D), P.len(xs), cv), P.ty_qs(c, w, m, ok, ba),
            B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Min{V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(D, xs), Quans>, s => min_soft_b(c, cs, J.At(V, xs), J.At(D, xs), s), so)},
          P.told(c, w, m, cs, J.At(Bk.Term.Min{V, D}, xs), Q, back, S.QS(), Nil{}, Quans, P.ty_qs(c, w, m, ok, ba),
            Unit, St.May.yes{Unit{}}, Su.Both<J.Holds(c, cs, J.At(V, xs), Quans), J.Holds(c, cs, J.At(D, xs), Quans)>,
            s => p => min_is(c, cs, J.At(V, xs), J.At(D, xs), p))})

def typ_soft(+c: St.Ctx, +cs: FT.Cells(), -V: Bk.Term, s: J.Soft<c, cs, Bk.Term.Typ{V}, Bk.Term.Rfl{}>) -> J.Soft<c, cs, V, Quans>:
  match s:
    case J.Soft{g, b, _}:
      J.Soft{g, b, {==}}

def inf_typ(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +a: U32, +V: Bk.Term, pa: St.Is(c, w, a, V), u: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Typ{V}, Q>
) -> J.Stepped<c, w, m, Ch.Job.one{St.st(m), cx, a, Ch.Ex.of(S.QS()), S.T1()}, Q>:
  match u:
    case P.ToInfer{+px, +cv, +so, back}:
      J.step(c, w, m, ok, Ch.Job.one{St.st(m), cx, a, Ch.Ex.of(S.QS()), S.T1()}, Q,
        J.JobIs.one{cx, a, Ch.Ex.of(S.QS()), S.T1(), cs, xs, V, Quans, {==},
          J.Asks{px, pa, cv, P.ty_qs(c, w, m, ok, ba),
            B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Typ{V}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(V, xs), Quans>, s => typ_soft(c, cs, J.At(V, xs), s), so)},
          P.told(c, w, m, cs, J.At(Bk.Term.Typ{V}, xs), Q, back, S.T1(), Nil{}, Th.Term.T1(), P.ty_t1(c, w, m, ok, ba),
            Unit, St.May.yes{Unit{}}, J.Holds(c, cs, J.At(V, xs), Quans), s => p => Su.Both{{==}, R.typ(c, cs, J.At(V, xs), p)})})

# ∀
# -

def all_soft_a(+c: St.Ctx, +cs: FT.Cells(), +q: Bk.Quan, +V: Bk.Term, +D: Bk.Term, s: J.Soft<c, cs, Bk.Term.All{q, V, D}, Bk.Term.Rfl{}>) -> J.Soft<c, cs, V, Th.Term.kindof(q, Th.Term.T1())>:
  match s:
    case J.Soft{g, b, _}:
      J.Soft{g, K.and.l(Mg.Term.below(V, FT.Cells.len(cs)), Mg.Term.below(D, FT.Cells.len(cs)), b), P.kindof_low(q, Th.Term.T1(), FT.Cells.len(cs), {==})}

def all_soft_b(+c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +V: Bk.Term, +D: Bk.Term, s: J.Soft<c, cs, Bk.Term.All{q, V, Ev.Term.subst(D, xs, 1n)}, Bk.Term.Rfl{}>) ->
  J.Soft<c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), V}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Th.Term.T1()>:
  match s:
    case J.Soft{g, +b, _}:
      P.soft_bind(c, cs, xs, V, D, Th.Term.T1(), g, K.and.l(Mg.Term.below(V, FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(D, xs, 1n), FT.Cells.len(cs)), b), K.and.r(Mg.Term.below(V, FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(D, xs, 1n), FT.Cells.len(cs)), b), {==})

def all_is(+c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +V: Bk.Term, +D: Bk.Term, s: J.Soft<c, cs, J.At(Bk.Term.All{q, V, D}, xs), Bk.Term.Rfl{}>,
  p: Su.Both<J.Holds(c, cs, J.At(V, xs), Th.Term.kindof(q, Th.Term.T1())), J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(V, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Th.Term.T1())>
) -> Su.Both<FT.Below(FT.Cells.len(cs), Th.Term.T1()), J.Holds(c, cs, J.At(Bk.Term.All{q, V, D}, xs), Th.Term.T1())>:
  match s p:
    case J.Soft{_, b, _} Su.Both{p1, p2}:
      Su.Both{{==}, R.all(c, cs, xs, q, V, D, K.and.r(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(D, xs, 1n), FT.Cells.len(cs)), b), p1, p2)}

def inf_all(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, hq: B.IsQuan(q), +a: U32, +b: U32, +V: Bk.Term, +D: Bk.Term, +pa: St.Is(c, w, a, V), pb: St.Is(c, w, b, D), u: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.All{Mg.Quan.of(q), V, D}, Q>
) -> J.Stepped<c, w, m, Ch.Job.give{St.st(m), cx, a, Ch.Ex.of(Ch.Kind.of(q, S.T1())), Ch.Cx.bind(cx, a, Ch.Cx.e(cx)), b, Ch.Ex.of(S.T1()), S.T1(), Nil{}}, Q>:
  match u:
    case P.ToInfer{+px, +cv, +so, back}:
      J.step(c, w, m, ok, Ch.Job.give{St.st(m), cx, a, Ch.Ex.of(Ch.Kind.of(q, S.T1())), Ch.Cx.bind(cx, a, Ch.Cx.e(cx)), b, Ch.Ex.of(S.T1()), S.T1(), Nil{}}, Q,
        J.JobIs.give{cx, a, Ch.Ex.of(Ch.Kind.of(q, S.T1())), cs, xs, V, Th.Term.kindof(Mg.Quan.of(q), Th.Term.T1()),
          Ch.Cx.bind(cx, a, Ch.Cx.e(cx)), b, Ch.Ex.of(S.T1()), Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(V, xs)}, cs}, Con{Fr.Term.free(FT.Cells.len(cs)), xs}, D, Th.Term.T1(), S.T1(), Nil{}, {==},
          J.Asks{px, pa, T.bind_a(V, D, P.len(xs), cv), P.kind_ty(q, hq, c, w, S.T1(), Th.Term.T1(), P.ty_t1(c, w, m, ok, ba), P.ty_t1(c, w, m, ok, ba), P.ty_t2(c, w, m, ok, ba)),
            B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.All{Mg.Quan.of(q), V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(V, xs), Th.Term.kindof(Mg.Quan.of(q), Th.Term.T1())>,
              s => all_soft_a(c, cs, Mg.Quan.of(q), J.At(V, xs), Ev.Term.subst(D, xs, 1n), s), so)},
          J.Asks{X.cx_bind(c, w, cx, cs, xs, px, ro, a, Ch.Cx.e(cx), J.At(V, xs), B.Valued{V, xs, pa, X.cx_env(c, w, cx, cs, xs, px), T.bind_a(V, D, P.len(xs), cv), {==}}),
            pb, T.bind_b(V, D, P.len(xs), cv), P.ty_t1(c, w, m, ok, ba),
            B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.All{Mg.Quan.of(q), V, D}, xs), Bk.Term.Rfl{}>, J.Soft<c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(V, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Th.Term.T1()>,
              s => all_soft_b(c, cs, xs, Mg.Quan.of(q), J.At(V, xs), D, s), so)},
          P.told(c, w, m, cs, J.At(Bk.Term.All{Mg.Quan.of(q), V, D}, xs), Q, back, S.T1(), Nil{}, Th.Term.T1(), P.ty_t1(c, w, m, ok, ba),
            J.Soft<c, cs, J.At(Bk.Term.All{Mg.Quan.of(q), V, D}, xs), Bk.Term.Rfl{}>, so,
            Su.Both<J.Holds(c, cs, J.At(V, xs), Th.Term.kindof(Mg.Quan.of(q), Th.Term.T1())), J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(V, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Th.Term.T1())>,
            s => p => all_is(c, cs, xs, Mg.Quan.of(q), V, D, s, p))})

# {a == b : t}
def inf_eql(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +a: U32, +b: U32, +t: U32, +A: Bk.Term, +D: Bk.Term, +T0: Bk.Term, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), pt: St.Is(c, w, t, T0), u: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Eql{A, D, T0}, Q>
) -> J.Stepped<c, w, m, Ch.Job.eql{St.st(m), cx, a, b, t}, Q>:
  match u:
    case P.ToInfer{px, cv, so, back}:
      J.step(c, w, m, ok, Ch.Job.eql{St.st(m), cx, a, b, t}, Q, J.JobIs.eql{cx, a, b, t, cs, xs, A, D, T0, {==}, px, pa, pb, pt, cv, so, back})

def inf_enu(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +ks: List<&2, Mg.Name>, u: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Enu{ks}, Q>
) -> J.Stepped<c, w, m, Ch.Job.done{St.st(m), S.T2(), Nil{}}, Q>:
  match u:
    case P.ToInfer{px, cv, so, back}:
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), S.T2(), Nil{}}, Q, J.JobIs.done{S.T2(), Nil{}, {==}, J.nz_yes(S.T2(), Q(w, m, S.T2(), Nil{}),
        back(w, m, S.T2(), Nil{}, Sl.later_refl(w, m), J.Inferred{Th.Term.T2(), P.ty_t2(c, w, m, ok, ba), St.May.yes{Su.Both{{==}, R.enu(c, cs, ks)}}}))})

def ref_go(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -cx: Ch.Cx, +cs: FT.Cells(), -xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +k: U32,
  hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, cu: {Mg.Names.cut(St.Ctx.N(c), k) == False{} : Bool}, u: P.ToInfer<c, w, m, cx, cs, xs, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), k)}, Q>
) -> J.Stepped<c, w, m, Ch.Infer.def(E.Def.type(St.st(m), k)), Q>:
  match u:
    case P.ToInfer{px, cv, so, back}:
      ref_next(c, P.solid(c, ba), w, m, cs, Q, Mg.Names.get(St.Ctx.N(c), k), E.Def.type(St.st(m), k), El.def_type(c, w, m, ok, k, hk, cu), back)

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
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(6n, _, cx, t), Q>
      inf_ann(c, ba, w, m, ok, cx, cs, xs, Q, a, b, V, D, pa, pb, to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Ann{V, D}, eq, Q, u))

def go_min(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  r: T.Row2<c, w, m, t, 8n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(9n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(9n, _, cx, t), Q>
      inf_min(c, ba, w, m, ok, cx, cs, xs, Q, a, b, V, D, pa, pb, to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Min{V, D}, eq, Q, u))

def go_all(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  r: T.Row2<c, w, m, t, 17n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(3n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(3n, _, cx, t), Q>
      inf_all(c, ba, w, m, ok, cx, ro, cs, xs, Q, S.Quan.of(n), T.quan_is(n), a, b, V, D, pa, pb,
        to_is(c, w, m, cx, cs, xs, T0, Bk.Term.All{Mg.Quan.of(S.Quan.of(n)), V, D}, quan_eq(n, T0, q => Bk.Term.All{q, V, D}, eq), Q, u))

def go_typ(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  r: T.Row1<c, w, m, t, 19n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(4n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row1{+n, +a, +b, +d, +V, ev, pa, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(4n, _, cx, t), Q>
      inf_typ(c, ba, w, m, ok, cx, cs, xs, Q, a, V, pa, to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Typ{V}, eq, Q, u))

def go_eql(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  r: T.Row3<c, w, m, t, 21n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(10n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row3{+n, +a, +b, +d, +V, +D, +Z, ev, pa, pb, pd, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(10n, _, cx, t), Q>
      inf_eql(c, w, m, ok, cx, cs, xs, Q, a, b, d, V, D, Z, pa, pb, pd, to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Eql{V, D, Z}, eq, Q, u))

def go_flt(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0),
  r: T.Row1b<c, w, m, t, 4n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.row(8n, S.Row.view(St.st(m), t), cx, t), Q>:
  match r:
    case T.Row1b{+n, +a, +b, +d, +V, ev, pa, h, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Infer.row(8n, _, cx, t), Q>
      level(c, w, m, ok, cx, cs, xs, Q, a, t, T0, pt,
        (%Equal.sym(Bk.Term, T0, V, eq) : Sl.Tight(_); K.eq.nat(Mg.Term.loose(V), 0n, K.and.l(Nat.is_eq(Mg.Term.loose(V), 0n), Mg.Term.below(V, U32.to_nat(a)), h))), u)

def go_ref(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -cx: Ch.Cx, +cs: FT.Cells(), -xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  v: Mg.View0<St.Ctx.N(c), t, 3n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.def(E.Def.type(St.st(m), S.Ref.at(t))), Q>:
  match v:
    case Mg.View0{h, eq, cu0}:
      ref_go(c, ba, w, m, ok, cx, cs, xs, Q, S.Ref.at(t),
        K.and.r(S.Ref.is_closed(t), Mg.Names.has(St.Ctx.N(c), S.Ref.at(t)), K.and.r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(St.Ctx.N(c), S.Ref.at(t))), h)), cu0,
        to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), S.Ref.at(t))}, eq, Q, u))

def go_var(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  v: Mg.View0<St.Ctx.N(c), t, 23n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Job.index(St.st(m), cx, S.Ref.at(t)), Q>:
  match v:
    case Mg.View0{_, eq, cu0}:
      index(c, w, m, ok, cx, cs, xs, Q, S.Ref.at(t), to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}, eq, Q, u))

def go_fvr(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0),
  v: Mg.View0<St.Ctx.N(c), t, 16n, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Job.level(St.st(m), cx, S.Ref.at(t), t), Q>:
  match v:
    case Mg.View0{_, eq, cu0}:
      level(c, w, m, ok, cx, cs, xs, Q, S.Ref.at(t), t, T0, pt, (%Equal.sym(Bk.Term, T0, Bk.Term.Ref{Mg.Free.name(S.Ref.at(t))}, eq) : Sl.Tight(_); {==}), u)

def go_enu(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  v: Mg.ViewL<St.Ctx.N(c), w, t, T0>, u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Job.done{St.st(m), S.T2(), Nil{}}, Q>:
  match v:
    case Mg.ViewL{+ks, _, _, eq}:
      inf_enu(c, ba, w, m, ok, cx, cs, xs, Q, ks, to_is(c, w, m, cx, cs, xs, T0, Bk.Term.Enu{ks}, eq, Q, u))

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
      go_ref(c, ba, w, m, ok, cx, cs, xs, Q, t, T0, view0(c, w, t, T0, pt, 3n, ek, {==}), u)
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
      go_fvr(c, w, m, ok, cx, cs, xs, Q, t, T0, pt, view0(c, w, t, T0, pt, 16n, ek, {==}), u)
    case 17n:
      go_all(c, ba, w, m, ok, cx, ro, cs, xs, Q, t, T0, T.row2(c, w, m, ok, t, T0, pt, 17n, ek, {==}), u)
    case 18n:
      none_row(12n, c, w, m, ok, cx, t, Q, P.any_row(m, t), n => a => b => d => {==})
    case 19n:
      go_typ(c, ba, w, m, ok, cx, ro, cs, xs, Q, t, T0, T.row1(c, w, m, ok, t, T0, pt, 19n, ek, {==}), u)
    case 20n:
      go_enu(c, ba, w, m, ok, cx, cs, xs, Q, t, T0, Mg.Is.view(St.Ctx.N(c), w, t, T0, pt, 20n, ek), u)
    case 21n:
      go_eql(c, ba, w, m, ok, cx, ro, cs, xs, Q, t, T0, T.row3(c, w, m, ok, t, T0, pt, 21n, ek, {==}), u)
    case 22n:
      J.no(c, w, m, ok, Q)
    case 23n:
      go_var(c, w, m, ok, cx, cs, xs, Q, t, T0, view0(c, w, t, T0, pt, 23n, ek, {==}), u)
    case 24n+j:
      none_row(12n, c, w, m, ok, cx, t, Q, P.any_row(m, t), n => a => b => d => {==})

# One step
# --------

# Ch.Infer.of, after its step is taken
def Of(r: S.St & Bool, +c: Ch.Cx, t: U32) -> Ch.Job:
  (s, over) = r
  Ch.Infer.if(Bool.or(over, Ch.Cx.is_deep(c)), s, c, t)

def of_is(m: St.M, +c: Ch.Cx, t: U32) -> {Ch.Infer.of(St.st(m), c, t) == Of(S.St.tick(St.st(m)), c, t) : Ch.Job}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, v}:
      {==}

def step_if(
  b: Bool, +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, -o: Bool, eb: {Bool.or(o, Ch.Cx.is_deep(cx)) == b : Bool}, ro: @h: {b == False{} : Bool} -> X.Room(cx),
  +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  +pt: St.Is(c, w, t, T0), u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.if(b, St.st(m), cx, t), Q>:
  match b:
    case True{}:
      J.no(c, w, m, ok, Q)
    case False{}:
      %Equal.sym(Nat, Ch.Infer.way(S.Ref.kind(t)), KW.Infer.old(U32.to_nat(S.Ref.kind(t))), KW.infer_way(t)) : J.Stepped<c, w, m, Ch.Infer.go(_, St.st(m), t, cx), Q>
      go(U32.to_nat(S.Ref.kind(t)), c, ba, w, m, ok, cx, ro({==}), cs, xs, Q, t, T0, {==}, pt, u)

def step.at(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  +pt: St.Is(c, w, t, T0), u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>, -r: S.St & Bool, k: Sl.Ticked<c, w, m, r>
) -> J.Stepped<c, w, m, Of(r, cx, t), Q>:
  match k:
    case Sl.Ticked{+m2, +b, e, +ok, +la, _}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), e) : J.Stepped<c, w, m, Of(_, cx, t), Q>
      J.step_from(c, w, m, w, m2, la, Ch.Infer.if(Bool.or(b, Ch.Cx.is_deep(cx)), St.st(m2), cx, t), Q,
        step_if(Bool.or(b, Ch.Cx.is_deep(cx)), c, ba, w, m2, ok, cx, b, {==}, h => X.room(cx, P.not_deep(b, cx, h)), cs, xs, Q, t, T0, pt, P.infer_later(c, w, m, w, m2, la, cx, cs, xs, T0, Q, u)))

def step(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  +pt: St.Is(c, w, t, T0), u: P.ToInfer<c, w, m, cx, cs, xs, T0, Q>
) -> J.Stepped<c, w, m, Ch.Infer.of(St.st(m), cx, t), Q>:
  %Equal.sym(Ch.Job, Ch.Infer.of(St.st(m), cx, t), Of(S.St.tick(St.st(m)), cx, t), of_is(m, cx, t)) : J.Stepped<c, w, m, _, Q>
  step.at(c, ba, w, m, cx, cs, xs, Q, t, T0, pt, u, S.St.tick(St.st(m)), Sl.tick(c, w, m, ok))

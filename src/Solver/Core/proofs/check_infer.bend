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

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as NO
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
import ./subst_terms.bend as Ste
import ./eval_tree.bend as Etr
import ./check_base.bend as B
import ./check_job.bend as J
import ./check_rules.bend as R
import ./check_cx.bend as X
import ./check_step.bend as P
import ./check_infer.bend as In
import ./check_real.bend as Rl
import ./check_rwt.bend as Rw

# A call of a λ or a λ-match on a variable
# ========================================

# the free variables of t are in t with the values e too
def low_of(+t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +l: Nat, +h: FT.Below(l, Ev.Term.subst(t, e, d))) -> FT.Below(l, t):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Ann{+p0, +p1}:
      K.and.i(Mg.Term.below(p0, l), Mg.Term.below(p1, l), low_of(p0, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Mg.Term.below(Ev.Term.subst(p1, e, d), l), h)), low_of(p1, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Mg.Term.below(Ev.Term.subst(p1, e, d), l), h)))
    case Bk.Term.Let{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)), low_of(p2, e, 1n+d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)))
    case Bk.Term.Typ{+p0}:
      low_of(p0, e, d, l, h)
    case Bk.Term.Min{+p0, +p1}:
      K.and.i(Mg.Term.below(p0, l), Mg.Term.below(p1, l), low_of(p0, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Mg.Term.below(Ev.Term.subst(p1, e, d), l), h)), low_of(p1, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Mg.Term.below(Ev.Term.subst(p1, e, d), l), h)))
    case Bk.Term.All{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)), low_of(p2, e, 1n+d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)))
    case Bk.Term.Lam{_, +p1}:
      low_of(p1, e, 1n+d, l, h)
    case Bk.Term.App{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)), low_of(p2, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)))
    case Bk.Term.Sig{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)), low_of(p2, e, 1n+d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)))
    case Bk.Term.Tup{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)), low_of(p2, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)))
    case Bk.Term.Prj{+p0}:
      low_of(p0, e, d, l, h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)), low_of(p2, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), low_of(p0, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h)), K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h))), low_of(p2, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), low_of(p0, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h)), K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, 2n+d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h))), low_of(p2, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h)))))

def good_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, +v: U32, +S0: Bk.Term, g: Etr.Good(c, w, v, S0)) -> Etr.Good(c, w2, v, S0):
  match g:
    case Su.Both{pv, tv}:
      Su.Both{Sl.is_later(c, w, m, w2, m2, la, v, S0, pv), tv}

def named_ok(b: Bool, -c: St.Ctx, -w: Mg.Rows, +p: U32, +R0: Bk.Term, pr: St.Is(c, w, p, R0), eb: {S.Ref.is_closed(p) == b : Bool}) -> {Bool.or(Bool.not(b), Mg.Term.lacks(R0, 0n)) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Ste.lacks_high(R0, 0n, (%Equal.sym(Nat, Mg.Term.loose(R0), 0n, Sl.is_tight(c, w, p, R0, pr, eb)) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}))

def elim_low(+c: St.Ctx, +cs: FT.Cells(), +q0: Bk.Quan, +F1: Bk.Term, +S0: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, s: J.Soft<c, cs, Bk.Term.App{q0, F1, S0}, Y>, e: {Ev.Term.inst(R0, S0) == Y : Bk.Term}) -> FT.Below(FT.Cells.len(cs), Ev.Term.subst(R0, Nil{}, 1n)):
  match s:
    case J.Soft{_, _, y}:
      %Sb.subst_nil(R0, 1n) : FT.Below(FT.Cells.len(cs), _)
      low_of(R0, Con{S0, Nil{}}, 0n, FT.Cells.len(cs), (%Equal.sym(Bk.Term, Ev.Term.inst(R0, S0), Y, e) : FT.Below(FT.Cells.len(cs), _); y))

# the variable of the cell n
def elim_cell(+c: St.Ctx, +cs: FT.Cells(), +n: Nat, +q0: Bk.Quan, +F1: Bk.Term, +S0: Bk.Term, +Y: Bk.Term, +X0: Bk.Term, +T0: Bk.Term, eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X0, T0}} : Maybe<FT.Cell>}, eX: {X0 == S0 : Bk.Term}, s: J.Soft<c, cs, Bk.Term.App{q0, F1, S0}, Y>) ->
  Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, S0, T0)>:
  match s:
    case J.Soft{g, x, _}:
      In.cell_typed(c, cs, n, S0, X0, T0, eg, eX, J.Soft{g, K.and.r(Mg.Term.below(F1, FT.Cells.len(cs)), Mg.Term.below(S0, FT.Cells.len(cs)), x), {==}})

def elim_soft2(+c: St.Ctx, +cs: FT.Cells(), +q0: Bk.Quan, +F1: Bk.Term, +S0: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, +T0: Bk.Term, s: J.Soft<c, cs, Bk.Term.App{q0, F1, S0}, Y>, h: Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, S0, T0)>, k: FT.Below(FT.Cells.len(cs), Ev.Term.subst(R0, Nil{}, 1n))) ->
  J.Soft<c, cs, F1, Bk.Term.All{q0, T0, Ev.Term.subst(R0, Nil{}, 1n)}>:
  match s h:
    case J.Soft{g, x, _} Su.Both{bt, _}:
      J.Soft{g, K.and.l(Mg.Term.below(F1, FT.Cells.len(cs)), Mg.Term.below(S0, FT.Cells.len(cs)), x), K.and.i(Mg.Term.below(T0, FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(R0, Nil{}, 1n), FT.Cells.len(cs)), bt, k)}

def elim_soft(+c: St.Ctx, +cs: FT.Cells(), +n: Nat, +q0: Bk.Quan, +F1: Bk.Term, +S0: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, +X0: Bk.Term, +T0: Bk.Term, eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X0, T0}} : Maybe<FT.Cell>}, eX: {X0 == S0 : Bk.Term},
  z: Su.Both<J.Soft<c, cs, Bk.Term.App{q0, F1, S0}, Y>, {Ev.Term.inst(R0, S0) == Y : Bk.Term}>
) -> J.Soft<c, cs, F1, Bk.Term.All{q0, T0, Ev.Term.subst(R0, Nil{}, 1n)}>:
  match z:
    case Su.Both{+s, e}:
      elim_soft2(c, cs, q0, F1, S0, Y, R0, T0, s, elim_cell(c, cs, n, q0, F1, S0, Y, X0, T0, eg, eX, s), elim_low(c, cs, q0, F1, S0, Y, R0, s, e))

def elim_app(+c: St.Ctx, +cs: FT.Cells(), +q0: Bk.Quan, +F1: Bk.Term, +S0: Bk.Term, +T0: Bk.Term, +K0: Bk.Term, p: J.Holds(c, cs, F1, Bk.Term.All{q0, T0, K0}), h: Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, S0, T0)>) -> J.Holds(c, cs, Bk.Term.App{q0, F1, S0}, Ev.Term.inst(K0, S0)):
  match h:
    case Su.Both{_, x}:
      R.app(c, cs, q0, F1, S0, T0, K0, p, x)

def elim_is(+c: St.Ctx, +cs: FT.Cells(), +n: Nat, +q0: Bk.Quan, +F1: Bk.Term, +S0: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, +X0: Bk.Term, +T0: Bk.Term, eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X0, T0}} : Maybe<FT.Cell>}, eX: {X0 == S0 : Bk.Term},
  z: Su.Both<J.Soft<c, cs, Bk.Term.App{q0, F1, S0}, Y>, {Ev.Term.inst(R0, S0) == Y : Bk.Term}>, p: J.Holds(c, cs, F1, Bk.Term.All{q0, T0, Ev.Term.subst(R0, Nil{}, 1n)})
) -> J.Holds(c, cs, Bk.Term.App{q0, F1, S0}, Y):
  match z:
    case Su.Both{s, e}:
      %e : J.Holds(c, cs, Bk.Term.App{q0, F1, S0}, _)
      %Equal.sym(Bk.Term, R0, Ev.Term.subst(R0, Nil{}, 1n), Sb.subst_nil(R0, 1n)) : J.Holds(c, cs, Bk.Term.App{q0, F1, S0}, Ev.Term.inst(_, S0))
      elim_app(c, cs, q0, F1, S0, T0, Ev.Term.subst(R0, Nil{}, 1n), p, elim_cell(c, cs, n, q0, F1, S0, Y, X0, T0, eg, eX, s))

def both_may(-m: St.M, -A: Data, -D: Data, a: St.May<m, A>, b: St.May<m, D>) -> St.May<m, Su.Both<A, D>>:
  B.may_two(m, A, D, Su.Both<A, D>, a => b => Su.Both{a, b}, a, b)

def elim_check(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +p: U32, +R0: Bk.Term, +pr: St.Is(c, w, p, R0), cr: {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, r: St.May<m, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}>,
  +n: Nat, +d: U32, +e: List<&2, U32>, +X0: Bk.Term, +T0: Bk.Term, +eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X0, T0}} : Maybe<FT.Cell>}, +eX: {X0 == J.At(V, xs) : Bk.Term}, pd: B.Valued<c, w, d, e, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.check{St.st(m), cx, f, Ch.Ex.fun{q, d, e, Ch.Cod.at{Bool.not(S.Ref.is_closed(p)), p, Nil{}}}}, Q>:
  match u:
    case P.ToCheck{px, cv, _, so, back}:
      +z = both_may(m, J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y>, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}, so, r)
      J.step(c, w, m, ok, Ch.Job.check{St.st(m), cx, f, Ch.Ex.fun{q, d, e, Ch.Cod.at{Bool.not(S.Ref.is_closed(p)), p, Nil{}}}}, Q,
        J.JobIs.check{cx, f, Ch.Ex.fun{q, d, e, Ch.Cod.at{Bool.not(S.Ref.is_closed(p)), p, Nil{}}}, cs, xs, F, Bk.Term.All{Mg.Quan.of(q), T0, Ev.Term.subst(R0, Nil{}, 1n)}, {==},
          J.Asks{px, pf, Fr.most_l(Mg.Term.loose(F), Mg.Term.loose(V), P.len(xs), cv),
            B.FunIs{T0, Ev.Term.subst(R0, Nil{}, 1n), hq, pd, B.AtIs{R0, Nil{}, pr, Unit{}, cr, named_ok(S.Ref.is_closed(p), c, w, p, R0, pr, {==}), {==}}, {==}},
            B.may_map(m, Su.Both<J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y>, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}>, J.Soft<c, cs, J.At(F, xs), Bk.Term.All{Mg.Quan.of(q), T0, Ev.Term.subst(R0, Nil{}, 1n)}>, z => elim_soft(c, cs, n, Mg.Quan.of(q), J.At(F, xs), J.At(V, xs), Y, R0, X0, T0, eg, eX, z), z)},
          P.shown(w, m, J.Holds(c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y), Q, back, Su.Both<J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y>, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}>, z, J.Holds(c, cs, J.At(F, xs), Bk.Term.All{Mg.Quan.of(q), T0, Ev.Term.subst(R0, Nil{}, 1n)}), z => p => elim_is(c, cs, n, Mg.Quan.of(q), J.At(F, xs), J.At(V, xs), Y, R0, X0, T0, eg, eX, z, p))})

def elim_if(
  b0: Bool, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +p: U32, +R0: Bk.Term, +pr: St.Is(c, w, p, R0), cr: {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, r: St.May<m, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}>,
  +n: Nat, +v: U32, pv: Etr.Good(c, w, v, J.At(V, xs)), +v2: U32, eb: {U32.is_eq(v2, v) == b0 : Bool}, +d: U32, +e: List<&2, U32>, +X0: Bk.Term, +T0: Bk.Term, +eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X0, T0}} : Maybe<FT.Cell>}, p2: St.Is(c, w, v2, X0), pd: B.Valued<c, w, d, e, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.if(b0, (St.st(m), p), cx, f, q, d, e), Q>:
  match b0 pv:
    case False{} _:
      J.no(c, w, m, ok, Q)
    case True{} Su.Both{pv, _}:
      elim_check(c, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, p, R0, pr, cr, r, n, d, e, X0, T0, eg, Sl.is_one(c, w, m, ok, v, X0, J.At(V, xs), (%NO.eq.of(v2, v, eb) : St.Is(c, w, _, X0); p2), pv), pd, u)

def not_zero(-c: St.Ctx, -w: Mg.Rows, -S0: Bk.Term, -G: Type, p: St.Is(c, w, 0, S0)) -> G:
  Empty.absurd(G, Mg.Is.view(St.Ctx.N(c), w, 0, S0, p, 0n, {==}))

# no cell has the number 0
def elim_none(b0: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -cx: Ch.Cx, -f: U32, -q: U32, +v: U32, -S0: Bk.Term, g: Etr.Good(c, w, v, S0), eb: {U32.is_eq(0, v) == b0 : Bool}, +p: U32, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data) -> J.Stepped<c, w, m, Ch.Elim.if(b0, (St.st(m), p), cx, f, q, 0, Nil{}), Q>:
  match b0 g:
    case False{} _:
      J.no(c, w, m, ok, Q)
    case True{} Su.Both{pv, _}:
      not_zero(c, w, S0, J.Stepped<c, w, m, Ch.Elim.if(True{}, (St.st(m), p), cx, f, q, 0, Nil{}), Q>, (%Equal.sym(U32, 0, v, NO.eq.of(0, v, eb)) : St.Is(c, w, _, S0); pv))

def elim_had(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +p: U32, +R0: Bk.Term, +pr: St.Is(c, w, p, R0), cr: {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, r: St.May<m, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}>,
  +n: Nat, +v: U32, +pv: Etr.Good(c, w, v, J.At(V, xs)), -g: Ch.Ty, h: X.Had<c, w, g, cs, n>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.type(g, (St.st(m), p), cx, f, q, v), Q>:
  match h:
    case X.Had.none{e, _}:
      %Equal.sym(Ch.Ty, g, Ch.Ty{0, 0, Nil{}}, e) : J.Stepped<c, w, m, Ch.Elim.type(_, (St.st(m), p), cx, f, q, v), Q>
      elim_none(U32.is_eq(0, v), c, w, m, ok, cx, f, q, v, J.At(V, xs), pv, {==}, p, Q)
    case X.Had.some{+v2, +d, +e, +X0, +T0, ey, +eg, B.TyOf{p2, _, pd}}:
      %Equal.sym(Ch.Ty, g, Ch.Ty{v2, d, e}, ey) : J.Stepped<c, w, m, Ch.Elim.type(_, (St.st(m), p), cx, f, q, v), Q>
      elim_if(U32.is_eq(v2, v), c, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, p, R0, pr, cr, r, n, v, pv, v2, {==}, d, e, X0, T0, eg, p2, pd, u)

def picked_is(-X1: Bk.Term, -v: U32, -S0: Bk.Term, -top: U32, -R0: Bk.Term, p: Su.Picked<X1, v, S0, top, R0>) -> {Ev.Term.inst(R0, S0) == X1 : Bk.Term}:
  match p:
    case Su.Picked{e, _}:
      e

def picked_eq(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -X1: Bk.Term, -v: U32, -S0: Bk.Term, -top: U32, p: St.Ran<c, w, m, r, R0 => {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, R0 => Su.Picked<X1, v, S0, top, R0>>) ->
  St.Ran<c, w, m, r, R0 => {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, R0 => {Ev.Term.inst(R0, S0) == X1 : Bk.Term}>:
  match p:
    case St.Ran{w2, +m2, t, +R0, e, ok, la, pt, ol, cr, q}:
      St.Ran{w2, m2, t, R0, e, ok, la, pt, ol, cr, B.may_map(m2, Su.Picked<X1, v, S0, top, R0>, {Ev.Term.inst(R0, S0) == X1 : Bk.Term}, p => picked_is(X1, v, S0, top, R0, p), q)}

# X1 with an index for the variable v
def elim_pick(+c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +X1: Bk.Term, +S0: Bk.Term, pt: St.Is(c, w, t, X1), tt: Sl.Tight(X1), g: Etr.Good(c, w, v, S0)) ->
  St.Ran<c, w, m, E.Pick.of(St.st(m), t, v, top), R0 => {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, R0 => {Ev.Term.inst(R0, S0) == X1 : Bk.Term}>:
  match g:
    case Su.Both{pv, tv}:
      picked_eq(c, w, m, E.Pick.of(St.st(m), t, v, top), X1, v, S0, top, Su.pick(c, w, m, ok, hc, t, v, top, X1, S0, pt, tt, pv, tv))

def elim_picked(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +v: U32, +pv: Etr.Good(c, w, v, J.At(V, xs)), +X1: Bk.Term, e1: St.May<m, {X1 == Y : Bk.Term}>, -r: S.St & U32, z: St.Ran<c, w, m, r, R0 => {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, R0 => {Ev.Term.inst(R0, J.At(V, xs)) == X1 : Bk.Term}>,
  +n: Nat, -g: Ch.Ty, h: @-w2: Mg.Rows -> @+m2: St.M -> @+la: St.Later<w, m, w2, m2> -> X.Had<c, w2, g, cs, n>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.type(g, r, cx, f, q, v), Q>:
  match z:
    case St.Ran{w2, +m2, +p, +R0, er, +ok, +la, pr, _, cr, e2}:
      %Equal.sym(S.St & U32, r, (St.st(m2), p), er) : J.Stepped<c, w, m, Ch.Elim.type(g, _, cx, f, q, v), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Elim.type(g, (St.st(m2), p), cx, f, q, v), Q,
        elim_had(c, w2, m2, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, Sl.is_later(c, w, m, w2, m2, la, f, F, pf), V, p, R0, pr, cr,
          B.may_two(m2, {Ev.Term.inst(R0, J.At(V, xs)) == X1 : Bk.Term}, {X1 == Y : Bk.Term}, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}, a => b => Equal.trans(Bk.Term, Ev.Term.inst(R0, J.At(V, xs)), X1, Y, a, b), e2, Sl.may_later(w, m, w2, m2, {X1 == Y : Bk.Term}, la, e1)),
          n, v, good_later(c, w, m, w2, m2, la, v, J.At(V, xs), pv), g, h(w2, m2, la), P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q, u)))

def elim_real(
  +c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +v: U32, +pv: Etr.Good(c, w, v, J.At(V, xs)), -r: S.St & U32, z: St.Ran<c, w, m, r, X1 => Sl.Tight(X1), X1 => {X1 == Y : Bk.Term}>,
  +n: Nat, -g: Ch.Ty, h: @-w2: Mg.Rows -> @+m2: St.M -> @+la: St.Later<w, m, w2, m2> -> X.Had<c, w2, g, cs, n>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.type(g, Ch.Elim.pick(r, v), cx, f, q, v), Q>:
  match z:
    case St.Ran{w2, +m2, +t, +X1, er, +ok, +la, pt, _, tt, e1}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), er) : J.Stepped<c, w, m, Ch.Elim.type(g, Ch.Elim.pick(_, v), cx, f, q, v), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Elim.type(g, E.Pick.of(St.st(m2), t, v, 4294967295), cx, f, q, v), Q,
        elim_picked(c, w2, m2, cx, y, cs, xs, Y, Q, q, hq, f, F, Sl.is_later(c, w, m, w2, m2, la, f, F, pf), V, v, good_later(c, w, m, w2, m2, la, v, J.At(V, xs), pv), X1, e1, E.Pick.of(St.st(m2), t, v, 4294967295),
          elim_pick(c, hc, w2, m2, ok, t, v, 4294967295, X1, J.At(V, xs), pt, tt, good_later(c, w, m, w2, m2, la, v, J.At(V, xs), pv)),
          n, g, w3 => m3 => l3 => h(w3, m3, Sl.later_trans(w, m, w2, m2, w3, m3, la, l3)), P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q, u)))

def elim_go(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +v: U32, +pv: Etr.Good(c, w, v, J.At(V, xs)), +i: U32, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.go(St.st(m), cx, f, q, v, i, y), Q>:
  match cx u:
    case Ch.Cx{+l, +vs, +ts} P.ToCheck{+px, cv, +py, +so, back}:
      elim_real(c, hc, w, m, Ch.Cx{l, vs, ts}, y, cs, xs, Y, Q, q, hq, f, F, pf, V, v, pv, Ch.Real.term(St.st(m), l, y),
        Rl.real(c, hc, ba, w, m, ok, l, y, Y, py, B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y>, FT.Below(U32.to_nat(l), Y), s => Rw.at_level(c, w, Ch.Cx{l, vs, ts}, cs, xs, px, Y, Rw.soft_y(c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y, s)), so)),
        U32.to_nat(i), Ch.Types.get(ts, i), w2 => m2 => la => In.cx_get(c, w2, Ch.Cx{l, vs, ts}, cs, xs, B.cx_later(c, w, m, w2, m2, la, Ch.Cx{l, vs, ts}, cs, xs, px), i), P.ToCheck{px, cv, py, so, back})

def elim_row(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +x: U32, pv: Etr.Good(c, w, x, J.At(V, xs)), r: P.AnyRow<m, x>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.level(S.Row.view(St.st(m), x), cx, f, q, x, y), Q>:
  match r:
    case P.AnyRow{n, +a, b, d, ev}:
      %Equal.sym(S.View, S.Row.view(St.st(m), x), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Elim.level(_, cx, f, q, x, y), Q>
      elim_go(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, x, pv, U32.sub(Ch.Cx.l(cx), U32.inc(a)), u)

def elim_level(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +x: U32, pv: Etr.Good(c, w, x, J.At(V, xs)), u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.of(Bool.pick(Nat, b0, 1n, 2n), St.st(m), cx, f, q, x, y), Q>:
  match b0:
    case True{}:
      elim_go(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, x, pv, U32.sub(Ch.Cx.l(cx), U32.inc(S.Ref.at(x))), u)
    case False{}:
      elim_row(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, x, pv, P.any_row(m, x), u)

def elim_way(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +x: U32, pv: Etr.Good(c, w, E.Var.value(b0, x, Ch.Cx.e(cx)), J.At(V, xs)), u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.of(Bool.pick(Nat, b0, 0n, Bool.pick(Nat, S.Ref.is(x, S.K.FVR()), 1n, 2n)), St.st(m), cx, f, q, x, y), Q>:
  match b0:
    case True{}:
      elim_go(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, Ch.Cx.nth(cx, S.Ref.at(x)), pv, S.Ref.at(x), u)
    case False{}:
      elim_level(S.Ref.is(x, S.K.FVR()), c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, x, pv, u)

def elim(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +x: U32, px: St.Is(c, w, x, V), hx: {Bool.or(S.Ref.is(x, S.K.VAR()), S.Ref.is_free(x)) == True{} : Bool}, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.of(Bool.pick(Nat, S.Ref.is(x, S.K.VAR()), 0n, Bool.pick(Nat, S.Ref.is(x, S.K.FVR()), 1n, 2n)), St.st(m), cx, f, q, x, y), Q>:
  match u:
    case P.ToCheck{+pc, +cv, py, so, back}:
      elim_way(S.Ref.is(x, S.K.VAR()), c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, x,
        Etr.var_value(c, w, S.Ref.is(x, S.K.VAR()), x, V, Ch.Cx.e(cx), xs, px, X.cx_env(c, w, cx, cs, xs, pc), Fr.most_r(Mg.Term.loose(F), Mg.Term.loose(V), P.len(xs), cv), {==}, hx),
        P.ToCheck{pc, cv, py, so, back})

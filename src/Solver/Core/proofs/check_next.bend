import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as NO
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./eval.bend as El
import ./check_base.bend as B
import ./check_cod.bend as Cd
import ./check_types.bend as T
import ./check_job.bend as J
import ./check_rules.bend as R
import ./check_cx.bend as X
import ./check_step.bend as P
import ./check_want.bend as Wt
import ./check_quan.bend as Qn
import ./check_bind.bend as Bi
import ./check_lam.bend as Lm
import ./check_value.bend as V
import ./check_let.bend as Le
import ./check_call.bend as Ca
import ./check_arg.bend as Ag
import ./check_real.bend as Rl
import ./check_rwt.bend as Rw
import ../../../Shared/proofs/split.bend as By

# What follows the result of a job
# ================================

# Two checks, one after the other
# -------------------------------

def both_next(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, -P0: Data, -g: Ch.Got, h: J.Res<c, w, m, g, Ag.Fine(P0)>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, p: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y>, back: J.Fin(w, m, Su.Both<P0, J.Holds(c, cs, J.At(T0, xs), Y)>, Q)
) -> J.Stepped<c, w, m, Ch.Both.next(g, cx, t, y), Q>:
  match h:
    case J.Res{w2, +m2, +r, e, eg, +ok, +la, h}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), r, e}, eg) : J.Stepped<c, w, m, Ch.Both.next(_, cx, t, y), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Both.if(U32.is_zero(r), St.st(m2), cx, t, y), Q,
        {\{J.NZ.no: e3 => (%Equal.sym(U32, r, 0, e3) : J.Stepped<c, w2, m2, Ch.Both.if(U32.is_zero(_), St.st(m2), cx, t, y), Q>; J.no(c, w2, m2, ok, Q)); \{J.NZ.yes: h2 => {\{True: J.no(c, w2, m2, ok, Q); \{False: J.step(c, w2, m2, ok, Ch.Job.check{St.st(m2), cx, t, y}, Q, J.JobIs.check{cx, t, y, cs, xs, T0, Y, {==}, J.asks_later(c, w, m, w2, m2, la, cx, t, y, cs, xs, T0, Y, p), w22 => m22 => t2 => e2 => +la2 => p2 => J.fin_later(w, m, w2, m2, la, Su.Both<P0, J.Holds(c, cs, J.At(T0, xs), Y)>, Q, back)(w22, m22, t2, e2, la2, B.may_two(m22, P0, J.Holds(c, cs, J.At(T0, xs), Y), Su.Both<P0, J.Holds(c, cs, J.At(T0, xs), Y)>, a => b => Su.Both{a, b}, Sl.may_later(w2, m2, w22, m22, P0, la2, h2), p2))}); \{}}} : @b02: Bool -> J.Stepped<c, w2, m2, Ch.Both.if(b02, St.st(m2), cx, t, y), Q>}(U32.is_zero(r)); \{}}} : @h3: J.NZ<r, St.May<m2, P0>> -> J.Stepped<c, w2, m2, Ch.Both.if(U32.is_zero(r), St.st(m2), cx, t, y), Q>}(h))

def give(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -P0: Data, -g: Ch.Got, h: J.Res<c, w, m, g, Ag.Fine(P0)>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +r: U32, +e: List<&2, U32>, back: J.Back(w, m, P0, Q, r, e)
) -> J.Res<c, w, m, Ch.Give.of(g, r, e), Q>:
  match h:
    case J.Res{w2, +m2, +t, e2, eg, +ok, +la, h}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e2}, eg) : J.Res<c, w, m, Ch.Give.of(_, r, e), Q>
      J.res_from(c, w, m, w2, m2, la, Ch.Give.if(U32.is_zero(t), St.st(m2), r, e), Q, {\{J.NZ.no: e0 => (%Equal.sym(U32, t, 0, e0) : J.Res<c, w2, m2, Ch.Give.if(U32.is_zero(_), St.st(m2), r, e), Q>; Ag.res_no(c, w2, m2, ok, Q)); \{J.NZ.yes: h2 => By.bool(U32.is_zero(t), b0 => J.Res<c, w2, m2, Ch.Give.if(b0, St.st(m2), r, e), Q>, Ag.res_no(c, w2, m2, ok, Q), J.Res{w2, m2, r, e, {==}, ok, Sl.later_refl(w2, m2), J.nz_yes(r, Q(w2, m2, r, e), J.back_later(w, m, w2, m2, la, P0, Q, r, e, back)(w2, m2, Sl.later_refl(w2, m2), h2))}); \{}}} : @h3: J.NZ<t, St.May<m2, P0>> -> J.Res<c, w2, m2, Ch.Give.if(U32.is_zero(t), St.st(m2), r, e), Q>}(h))

type AnyIs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -y: Ch.Ex, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -X0: Bk.Term, -Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  AnyIs{px: B.CxIs(c, w, cx, cs, xs), py: B.ExIs(c, w, y, Y), so: St.May<m, FT.Below(FT.Cells.len(cs), Y)>, back: J.Fin(w, m, J.Holds(c, cs, X0, Y), Q)}

def any_some(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +t: U32, +e: List<&2, U32>, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -X0: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  h: J.Inferred<c, w, m, t, e, cs, X0>, u: AnyIs<c, w, m, cx, y, cs, xs, X0, Y, Q>
) -> J.Res<c, w, m, Ch.Any.fits(b0, St.st(m), Ch.Cx.l(cx), t, e, y), Q>:
  match b0 h u:
    case False{} _ _:
      Ag.res_no(c, w, m, ok, Q)
    case True{} J.Inferred{+D, +pd, +a} AnyIs{+px, py, +so, back}:
      {\{St.Said: +w2 => +m2 => +b03 => er => +ok2 => +la => x => (%Equal.sym(S.St & Bool, Ch.Fits.ty(St.st(m), Ch.Cx.l(cx), t, e, y), (St.st(m2), b03), er) : J.Res<c, w, m, Ch.Got.is(_), Q>; J.res_from(c, w, m, w2, m2, la, Ch.Got{St.st(m2), Bool.pick(U32, b03, 1, 0), Nil{}}, Q, By.bool(b03, b02 => @x2: St.If<b02, St.May<m2, (TD.FitsD<St.Ctx.ds(c), D, Y>)>> -> J.Res<c, w2, m2, Ch.Got{St.st(m2), Bool.pick(U32, b02, 1, 0), Nil{}}, Q>, x2 => J.Res{w2, m2, 1, Nil{}, {==}, ok2, Sl.later_refl(w2, m2), J.nz_yes(1, Q(w2, m2, 1, Nil{}), P.shown_now(w2, m2, TD.FitsD<St.Ctx.ds(c), D, Y>, Q, J.fin_later(w, m, w2, m2, la, TD.FitsD<St.Ctx.ds(c), D, Y>, Q, P.shown(w, m, J.Holds(c, cs, X0, Y), Q, back, Le.Typ1(c, cs, X0, D), a, TD.FitsD<St.Ctx.ds(c), D, Y>, a => f => {\{Su.Both: _ => p => R.fits(c, P.solid(c, ba), cs, X0, D, Y, f, p); \{}} : @a3: Le.Typ1(c, cs, X0, D) -> J.Holds(c, cs, X0, Y)}(a))), P.if_get(St.May<m2, (TD.FitsD<St.Ctx.ds(c), D, Y>)>, x2), 1, Nil{}))}, x2 => Ag.res_no(c, w2, m2, ok2, Q))(x))); \{}} : @p2: St.Said<c, w, m, Ch.Fits.ty(St.st(m), Ch.Cx.l(cx), t, e, y), (TD.FitsD<St.Ctx.ds(c), D, Y>)> -> J.Res<c, w, m, Ch.Got.is(Ch.Fits.ty(St.st(m), Ch.Cx.l(cx), t, e, y)), Q>}(Rl.fits_ty(c, hc, ba, w, m, ok, Ch.Cx.l(cx), t, e, D, pd, y, Y, py, B.may_map(m, Le.Typ1(c, cs, X0, D), FT.Below(U32.to_nat(Ch.Cx.l(cx)), D), a => Rw.at_level(c, w, cx, cs, xs, px, D, {\{Su.Both: b2 => _ => b2; \{}} : @a2: Le.Typ1(c, cs, X0, D) -> FT.Below(FT.Cells.len(cs), D)}(a)), a), B.may_map(m, FT.Below(FT.Cells.len(cs), Y), FT.Below(U32.to_nat(Ch.Cx.l(cx)), Y), b => Rw.at_level(c, w, cx, cs, xs, px, Y, b), so)))

def any_next(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -X0: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -g: Ch.Got, h: J.Res<c, w, m, g, Le.Typed1(c, cs, X0)>, u: AnyIs<c, w, m, cx, y, cs, xs, X0, Y, Q>
) -> J.Res<c, w, m, Ch.Any.next(g, Ch.Cx.l(cx), y), Q>:
  match h:
    case J.Res{w2, +m2, +t, +e, eg, +ok, +la, h}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, eg) : J.Res<c, w, m, Ch.Any.next(_, Ch.Cx.l(cx), y), Q>
      J.res_from(c, w, m, w2, m2, la, Ch.Any.fits(Bool.not(U32.is_zero(t)), St.st(m2), Ch.Cx.l(cx), t, e, y), Q,
        {\{J.NZ.no: e0 => (%Equal.sym(U32, t, 0, e0) : J.Res<c, w2, m2, Ch.Any.fits(Bool.not(U32.is_zero(_)), St.st(m2), Ch.Cx.l(cx), _, e, y), Q>; Ag.res_no(c, w2, m2, ok, Q)); \{J.NZ.yes: h2 => any_some(Bool.not(U32.is_zero(t)), c, hc, ba, w2, m2, ok, cx, t, e, y, cs, xs, X0, Y, Q, h2, {\{AnyIs: px => py => so => back => AnyIs{B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), B.ex_later(c, w, m, w2, m2, la, y, Y, py), Sl.may_later(w, m, w2, m2, FT.Below(FT.Cells.len(cs), Y), la, so), J.fin_later(w, m, w2, m2, la, J.Holds(c, cs, X0, Y), Q, back)}; \{}} : @u2: AnyIs<c, w, m, cx, y, cs, xs, X0, Y, Q> -> AnyIs<c, w2, m2, cx, y, cs, xs, X0, Y, Q>}(u)); \{}}} : @h3: J.NZ<t, J.Inferred<c, w2, m2, t, e, cs, X0>> -> J.Res<c, w2, m2, Ch.Any.fits(Bool.not(U32.is_zero(t)), St.st(m2), Ch.Cx.l(cx), t, e, y), Q>}(h))

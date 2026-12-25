import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as NO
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

# What follows the result of a job
# ================================

# Two checks, one after the other
# -------------------------------

def both_some(
  b0: Bool, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -P0: Data, +h: St.May<m, P0>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, p: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y>, back: J.Fin(w, m, Su.Both<P0, J.Holds(c, cs, J.At(T0, xs), Y)>, Q)
) -> J.Stepped<c, w, m, Ch.Both.if(b0, St.st(m), cx, t, y), Q>:
  match b0:
    case True{}:
      J.no(c, w, m, ok, Q)
    case False{}:
      J.step(c, w, m, ok, Ch.Job.check{St.st(m), cx, t, y}, Q, J.JobIs.check{cx, t, y, cs, xs, T0, Y, {==}, p,
        w2 => m2 => t2 => e2 => +la => p => back(w2, m2, t2, e2, la, B.may_two(m2, P0, J.Holds(c, cs, J.At(T0, xs), Y), Su.Both<P0, J.Holds(c, cs, J.At(T0, xs), Y)>, a => b => Su.Both{a, b}, Sl.may_later(w, m, w2, m2, P0, la, h), p))})

def both_got(
  +r: U32, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -P0: Data, h: J.NZ<r, St.May<m, P0>>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, p: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y>, back: J.Fin(w, m, Su.Both<P0, J.Holds(c, cs, J.At(T0, xs), Y)>, Q)
) -> J.Stepped<c, w, m, Ch.Both.if(U32.is_zero(r), St.st(m), cx, t, y), Q>:
  match h:
    case J.NZ.no{e}:
      %Equal.sym(U32, r, 0, e) : J.Stepped<c, w, m, Ch.Both.if(U32.is_zero(_), St.st(m), cx, t, y), Q>
      J.no(c, w, m, ok, Q)
    case J.NZ.yes{h}:
      both_some(U32.is_zero(r), c, w, m, ok, P0, h, Q, cx, t, y, cs, xs, T0, Y, p, back)

def both_next(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, -P0: Data, -g: Ch.Got, h: J.Res<c, w, m, g, Ag.Fine(P0)>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, p: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y>, back: J.Fin(w, m, Su.Both<P0, J.Holds(c, cs, J.At(T0, xs), Y)>, Q)
) -> J.Stepped<c, w, m, Ch.Both.next(g, cx, t, y), Q>:
  match h:
    case J.Res{w2, +m2, +r, e, eg, +ok, +la, h}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), r, e}, eg) : J.Stepped<c, w, m, Ch.Both.next(_, cx, t, y), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Both.if(U32.is_zero(r), St.st(m2), cx, t, y), Q,
        both_got(r, c, w2, m2, ok, P0, h, Q, cx, t, y, cs, xs, T0, Y, J.asks_later(c, w, m, w2, m2, la, cx, t, y, cs, xs, T0, Y, p), J.fin_later(w, m, w2, m2, la, Su.Both<P0, J.Holds(c, cs, J.At(T0, xs), Y)>, Q, back)))

# A result that is known before
# -----------------------------

def give_some(
  b0: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -P0: Data, h: St.May<m, P0>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +r: U32, +e: List<&2, U32>, back: J.Back(w, m, P0, Q, r, e)
) -> J.Res<c, w, m, Ch.Give.if(b0, St.st(m), r, e), Q>:
  match b0:
    case True{}:
      Ag.res_no(c, w, m, ok, Q)
    case False{}:
      J.Res{w, m, r, e, {==}, ok, Sl.later_refl(w, m), J.nz_yes(r, Q(w, m, r, e), back(w, m, Sl.later_refl(w, m), h))}

def give_got(
  +t: U32, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -P0: Data, h: J.NZ<t, St.May<m, P0>>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +r: U32, +e: List<&2, U32>, back: J.Back(w, m, P0, Q, r, e)
) -> J.Res<c, w, m, Ch.Give.if(U32.is_zero(t), St.st(m), r, e), Q>:
  match h:
    case J.NZ.no{e0}:
      %Equal.sym(U32, t, 0, e0) : J.Res<c, w, m, Ch.Give.if(U32.is_zero(_), St.st(m), r, e), Q>
      Ag.res_no(c, w, m, ok, Q)
    case J.NZ.yes{h}:
      give_some(U32.is_zero(t), c, w, m, ok, P0, h, Q, r, e, back)

def give(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -P0: Data, -g: Ch.Got, h: J.Res<c, w, m, g, Ag.Fine(P0)>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +r: U32, +e: List<&2, U32>, back: J.Back(w, m, P0, Q, r, e)
) -> J.Res<c, w, m, Ch.Give.of(g, r, e), Q>:
  match h:
    case J.Res{w2, +m2, +t, e2, eg, +ok, +la, h}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e2}, eg) : J.Res<c, w, m, Ch.Give.of(_, r, e), Q>
      J.res_from(c, w, m, w2, m2, la, Ch.Give.if(U32.is_zero(t), St.st(m2), r, e), Q, give_got(t, c, w2, m2, ok, P0, h, Q, r, e, J.back_later(w, m, w2, m2, la, P0, Q, r, e, back)))

# A type that is asked, and then whether it fits
# ----------------------------------------------

def is_got(b0: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -P0: Data, x: St.If<b0, St.May<m, P0>>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, back: J.Fin(w, m, P0, Q)) -> J.Res<c, w, m, Ch.Got{St.st(m), Bool.pick(U32, b0, 1, 0), Nil{}}, Q>:
  match b0:
    case False{}:
      Ag.res_no(c, w, m, ok, Q)
    case True{}:
      J.Res{w, m, 1, Nil{}, {==}, ok, Sl.later_refl(w, m), J.nz_yes(1, Q(w, m, 1, Nil{}), P.shown_now(w, m, P0, Q, back, P.if_get(St.May<m, P0>, x), 1, Nil{}))}

def is_said(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -P0: Data, -r: S.St & Bool, p: St.Said<c, w, m, r, P0>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, back: J.Fin(w, m, P0, Q)) -> J.Res<c, w, m, Ch.Got.is(r), Q>:
  match p:
    case St.Said{w2, +m2, +b0, er, ok, +la, x}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b0), er) : J.Res<c, w, m, Ch.Got.is(_), Q>
      J.res_from(c, w, m, w2, m2, la, Ch.Got{St.st(m2), Bool.pick(U32, b0, 1, 0), Nil{}}, Q, is_got(b0, c, w2, m2, ok, P0, x, Q, J.fin_later(w, m, w2, m2, la, P0, Q, back)))

def typ1_low(-c: St.Ctx, -cs: FT.Cells(), -V: Bk.Term, -D: Bk.Term, a: Le.Typ1(c, cs, V, D)) -> FT.Below(FT.Cells.len(cs), D):
  match a:
    case Su.Both{b, _}:
      b

def fit_is(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), -V: Bk.Term, +D: Bk.Term, +Y: Bk.Term, a: Le.Typ1(c, cs, V, D), f: TD.FitsD<St.Ctx.ds(c), D, Y>) -> J.Holds(c, cs, V, Y):
  match a:
    case Su.Both{_, p}:
      R.fits(c, so, cs, V, D, Y, f, p)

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
      is_said(c, w, m, TD.FitsD<St.Ctx.ds(c), D, Y>, Ch.Fits.ty(St.st(m), Ch.Cx.l(cx), t, e, y),
        Rl.fits_ty(c, hc, ba, w, m, ok, Ch.Cx.l(cx), t, e, D, pd, y, Y, py,
          B.may_map(m, Le.Typ1(c, cs, X0, D), FT.Below(U32.to_nat(Ch.Cx.l(cx)), D), a => Rw.at_level(c, w, cx, cs, xs, px, D, typ1_low(c, cs, X0, D, a)), a),
          B.may_map(m, FT.Below(FT.Cells.len(cs), Y), FT.Below(U32.to_nat(Ch.Cx.l(cx)), Y), b => Rw.at_level(c, w, cx, cs, xs, px, Y, b), so)), Q,
        P.shown(w, m, J.Holds(c, cs, X0, Y), Q, back, Le.Typ1(c, cs, X0, D), a, TD.FitsD<St.Ctx.ds(c), D, Y>, a => f => fit_is(c, P.solid(c, ba), cs, X0, D, Y, a, f)))

def any_got(
  +t: U32, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +e: List<&2, U32>, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -X0: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  h: J.NZ<t, J.Inferred<c, w, m, t, e, cs, X0>>, u: AnyIs<c, w, m, cx, y, cs, xs, X0, Y, Q>
) -> J.Res<c, w, m, Ch.Any.fits(Bool.not(U32.is_zero(t)), St.st(m), Ch.Cx.l(cx), t, e, y), Q>:
  match h:
    case J.NZ.no{e0}:
      %Equal.sym(U32, t, 0, e0) : J.Res<c, w, m, Ch.Any.fits(Bool.not(U32.is_zero(_)), St.st(m), Ch.Cx.l(cx), _, e, y), Q>
      Ag.res_no(c, w, m, ok, Q)
    case J.NZ.yes{h}:
      any_some(Bool.not(U32.is_zero(t)), c, hc, ba, w, m, ok, cx, t, e, y, cs, xs, X0, Y, Q, h, u)

def any_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -X0: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, u: AnyIs<c, w, m, cx, y, cs, xs, X0, Y, Q>
) -> AnyIs<c, w2, m2, cx, y, cs, xs, X0, Y, Q>:
  match u:
    case AnyIs{px, py, so, back}:
      AnyIs{B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), B.ex_later(c, w, m, w2, m2, la, y, Y, py), Sl.may_later(w, m, w2, m2, FT.Below(FT.Cells.len(cs), Y), la, so), J.fin_later(w, m, w2, m2, la, J.Holds(c, cs, X0, Y), Q, back)}

def any_next(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -X0: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -g: Ch.Got, h: J.Res<c, w, m, g, Le.Typed1(c, cs, X0)>, u: AnyIs<c, w, m, cx, y, cs, xs, X0, Y, Q>
) -> J.Res<c, w, m, Ch.Any.next(g, Ch.Cx.l(cx), y), Q>:
  match h:
    case J.Res{w2, +m2, +t, +e, eg, +ok, +la, h}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, eg) : J.Res<c, w, m, Ch.Any.next(_, Ch.Cx.l(cx), y), Q>
      J.res_from(c, w, m, w2, m2, la, Ch.Any.fits(Bool.not(U32.is_zero(t)), St.st(m2), Ch.Cx.l(cx), t, e, y), Q,
        any_got(t, c, hc, ba, w2, m2, ok, cx, e, y, cs, xs, X0, Y, Q, h, any_later(c, w, m, w2, m2, la, cx, y, cs, xs, X0, Y, Q, u)))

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
import ../../../Theory/proofs/subst.bend as Sb
import ./check_call.bend as Ca
import ./check_arg.bend as Ag
import ./check_rwt.bend as Rw
import ./check_motive.bend as Mo
import ./check_infer.bend as In
import ./check_next.bend as Nx
import ./check_go.bend as Go
import ./check_run.bend as Ru

# The law of the check
# ====================

# in no context
# -------------

def none_is(+T0: Bk.Term) -> {FT.Bd(0n, J.At(T0, Nil{}), 0n) == T0 : Bk.Term}:
  %Sb.subst_nil(T0, 0n) : {FT.Bd(0n, _, 0n) == T0 : Bk.Term}
  Equal.sym(Bk.Term, T0, FT.Bd(0n, T0, 0n), Fr.bound_none(T0, 0n, 0n))

def bare_is(+T0: Bk.Term) -> {FT.Bd(0n, T0, 0n) == T0 : Bk.Term}:
  Equal.sym(Bk.Term, T0, FT.Bd(0n, T0, 0n), Fr.bound_none(T0, 0n, 0n))

def bare(-c: St.Ctx, +T0: Bk.Term, +Y: Bk.Term, h: J.Holds(c, Nil{}, J.At(T0, Nil{}), Y)) -> TD.TypedD<St.Ctx.ds(c), Nil{}, T0, Y>:
  %none_is(T0) : TD.TypedD<St.Ctx.ds(c), Nil{}, _, Y>
  %bare_is(Y) : TD.TypedD<St.Ctx.ds(c), Nil{}, FT.Bd(0n, J.At(T0, Nil{}), 0n), _>
  h

def tight(+T0: Bk.Term, h: {St.Closed(T0) == True{} : Bool}) -> Sl.Tight(T0):
  K.eq.nat(Mg.Term.loose(T0), 0n, K.and.l(Nat.is_eq(Mg.Term.loose(T0), 0n), Mg.Term.below(T0, 0n), h))

def below(+T0: Bk.Term, h: {St.Closed(T0) == True{} : Bool}) -> FT.Below(0n, T0):
  K.and.r(Nat.is_eq(Mg.Term.loose(T0), 0n), Mg.Term.below(T0, 0n), h)

def asks(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +t: U32, +y: U32, +T0: Bk.Term, +Y: Bk.Term, pt: St.Is(c, w, t, T0), py: St.Is(c, w, y, Y), +ct: {St.Closed(T0) == True{} : Bool}, +cy: {St.Closed(Y) == True{} : Bool}
) -> J.Asks<c, w, m, Ch.Cx{0, Nil{}, Nil{}}, t, Ch.Ex.of(y), Nil{}, Nil{}, T0, Y>:
  J.Asks{B.CxOf{{==}, Unit{}, Unit{}, Unit{}}, pt, (%Equal.sym(Nat, Mg.Term.loose(T0), 0n, tight(T0, ct)) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}),
    P.closed_ty(c, w, y, Y, py, tight(Y, cy), Sb.subst_nil(Y, 0n)),
    St.May.yes{J.Soft{Unit{}, (%Sb.subst_nil(T0, 0n) : FT.Below(0n, _); below(T0, ct)), below(Y, cy)}}}

# the answer
# ----------

def said(+t: U32, -P0: Data, p: J.NZ<t, P0>) -> St.If<Bool.not(U32.is_zero(t)), P0>:
  match p:
    case J.NZ.no{e}:
      %Equal.sym(U32, t, 0, e) : St.If<Bool.not(U32.is_zero(_)), P0>
      St.If.no{{==}}
    case J.NZ.yes{p}:
      St.If.yes{p}

def answer(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -P0: Data, -g: Ch.Got, p: J.Res<c, w, m, g, Ag.Fine(P0)>) -> St.Said<c, w, m, Ch.Got.ok(g), P0>:
  match p:
    case J.Res{w2, +m2, +t, e, eg, ok, la, p}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, eg) : St.Said<c, w, m, Ch.Got.ok(_), P0>
      St.Said{w2, m2, Bool.not(U32.is_zero(t)), {==}, ok, la, said(t, St.May<m2, P0>, p)}

def check(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), ba: Sl.Base<c>, +t: U32, +y: U32, +T: Bk.Term, +Y: Bk.Term,
  pt: St.Is(c, w, t, T), py: St.Is(c, w, y, Y), ct: {St.Closed(T) == True{} : Bool}, cy: {St.Closed(Y) == True{} : Bool}
) -> St.Said<c, w, m, Ch.Check(St.st(m), t, y), TD.TypedD<St.Ctx.ds(c), Nil{}, T, Y>>:
  answer(c, w, m, TD.TypedD<St.Ctx.ds(c), Nil{}, T, Y>, Ch.Job.run(S.Steps.of(t), Ch.Job.check{St.st(m), Ch.Cx{0, Nil{}, Nil{}}, t, Ch.Ex.of(y)}),
    Ru.run(S.Steps.of(t), c, hc, ba, w, m, Ch.Job.check{St.st(m), Ch.Cx{0, Nil{}, Nil{}}, t, Ch.Ex.of(y)}, Ag.Fine(TD.TypedD<St.Ctx.ds(c), Nil{}, T, Y>),
      J.JobIs.check{Ch.Cx{0, Nil{}, Nil{}}, t, Ch.Ex.of(y), Nil{}, Nil{}, T, Y, {==}, asks(c, w, m, t, y, T, Y, pt, py, ct, cy),
        w2 => m2 => t2 => e2 => la => p => B.may_map(m2, J.Holds(c, Nil{}, J.At(T, Nil{}), Y), TD.TypedD<St.Ctx.ds(c), Nil{}, T, Y>, h => bare(c, T, Y, h), p)}, ok))

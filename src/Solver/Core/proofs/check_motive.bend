import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Theory/impl.bend as Th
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
import ./check_base.bend as B
import ./check_job.bend as J
import ./check_rules.bend as R
import ./check_cx.bend as X
import ./check_step.bend as P
import ./check_real.bend as Rl
import ./check_rwt.bend as Rw

# A rewrite after its motive
# ==========================

# the motive in its cells
def MotHolds(-c: St.Ctx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -P0: Bk.Term, -H: Bk.Term, -V: Bk.Term) -> Data:
  J.Holds(c, Con{FT.Cell{Fr.Term.free(1n+FT.Cells.len(cs)), H}, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), V}, cs}}, J.At(P0, Con{Fr.Term.free(1n+FT.Cells.len(cs)), Con{Fr.Term.free(FT.Cells.len(cs)), xs}}), Th.Term.T1())

type MotIs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -r: U32, -p: U32, -f: U32, -a: U32, -b: U32, -y: Ch.Ex, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -R0: Bk.Term, -P0: Bk.Term, -F: Bk.Term, -Y: Bk.Term, -A: Bk.Term, -D: Bk.Term, -V: Bk.Term, -Z: Data, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  MotIs{
    px: B.CxIs(c, w, cx, cs, xs), pr: St.Is(c, w, r, R0), pp: St.Is(c, w, p, P0), pf: St.Is(c, w, f, F), cv: Su.Covers(Bk.Term.Rwt{R0, P0, F}, xs), py: B.ExIs(c, w, y, Y),
    pa: St.Is(c, w, a, A), ta: Sl.Tight(A), pb: St.Is(c, w, b, D), tb: Sl.Tight(D), so: St.May<m, Z>, back: J.Fin(w, m, J.Holds(c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y), Q)}

def mot_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +r: U32, +p: U32, +f: U32, +a: U32, +b: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, -V: Bk.Term, -Z: Data, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  u: MotIs<c, w, m, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, Z, Q>
) -> MotIs<c, w2, m2, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, Z, Q>:
  match u:
    case MotIs{px, pr, pp, pf, cv, py, pa, ta, pb, tb, so, back}:
      MotIs{B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), Sl.is_later(c, w, m, w2, m2, la, r, R0, pr), Sl.is_later(c, w, m, w2, m2, la, p, P0, pp), Sl.is_later(c, w, m, w2, m2, la, f, F, pf), cv, B.ex_later(c, w, m, w2, m2, la, y, Y, py),
        Sl.is_later(c, w, m, w2, m2, la, a, A, pa), ta, Sl.is_later(c, w, m, w2, m2, la, b, D, pb), tb, Sl.may_later(w, m, w2, m2, Z, la, so), J.fin_later(w, m, w2, m2, la, J.Holds(c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y), Q, back)}

# the parts of {R0, P0, F} that need no index beside n
def rwt_r(+R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +n: Nat, h: {Nat.is_le(Mg.Term.loose(Bk.Term.Rwt{R0, P0, F}), n) == True{} : Bool}) -> {Nat.is_le(Mg.Term.loose(R0), n) == True{} : Bool}:
  Fr.most_l(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n), n, Fr.most_l(Mg.Most(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n)), Mg.Term.loose(F), n, h))

def rwt_p(+R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +n: Nat, h: {Nat.is_le(Mg.Term.loose(Bk.Term.Rwt{R0, P0, F}), n) == True{} : Bool}) -> {Nat.is_le(Mg.Term.loose(P0), 2n+n) == True{} : Bool}:
  Fr.under(2n, Mg.Term.loose(P0), n, Fr.most_r(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n), n, Fr.most_l(Mg.Most(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n)), Mg.Term.loose(F), n, h)))

def rwt_f(+R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +n: Nat, h: {Nat.is_le(Mg.Term.loose(Bk.Term.Rwt{R0, P0, F}), n) == True{} : Bool}) -> {Nat.is_le(Mg.Term.loose(F), n) == True{} : Bool}:
  Fr.most_r(Mg.Most(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n)), Mg.Term.loose(F), n, h)

# the same for a level
def low_r(+R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +l: Nat, h: FT.Below(l, Bk.Term.Rwt{R0, P0, F})) -> FT.Below(l, R0):
  K.and.l(Mg.Term.below(R0, l), Bool.and(Mg.Term.below(P0, l), Mg.Term.below(F, l)), h)

def low_p(+R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +l: Nat, h: FT.Below(l, Bk.Term.Rwt{R0, P0, F})) -> FT.Below(l, P0):
  K.and.l(Mg.Term.below(P0, l), Mg.Term.below(F, l), K.and.r(Mg.Term.below(R0, l), Bool.and(Mg.Term.below(P0, l), Mg.Term.below(F, l)), h))

def low_f(+R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +l: Nat, h: FT.Below(l, Bk.Term.Rwt{R0, P0, F})) -> FT.Below(l, F):
  K.and.r(Mg.Term.below(P0, l), Mg.Term.below(F, l), K.and.r(Mg.Term.below(R0, l), Bool.and(Mg.Term.below(P0, l), Mg.Term.below(F, l)), h))

# the motive with two values
def low_two(+P0: Bk.Term, +h: Bk.Term, +x: Bk.Term, +xs: List<&2, Bk.Term>, +l: Nat, bp: FT.Below(l, Ev.Term.subst(P0, xs, 2n)), bh: FT.Below(l, h), bx: FT.Below(l, x)) -> FT.Below(l, J.At(P0, Con{h, Con{x, xs}})):
  %Equal.sym(Bk.Term, J.At(P0, Con{h, Con{x, xs}}), FT.At2(Ev.Term.subst(P0, xs, 2n), h, x), R.two_is(P0, h, x, xs)) : FT.Below(l, _)
  Fr.below_subst(Ev.Term.subst(P0, xs, 2n), Con{h, Con{x, Nil{}}}, l, 0n, bp, K.and.i(Mg.Term.below(h, l), Bool.and(Mg.Term.below(x, l), True{}), bh, K.and.i(Mg.Term.below(x, l), True{}, bx, {==})))

# what is known when the motive is a type. R1 is R0, with the values
def Known(-c: St.Ctx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -R0: Bk.Term, -P0: Bk.Term, -F: Bk.Term, -Y: Bk.Term, -A: Bk.Term, -D: Bk.Term, -V: Bk.Term, -H: Bk.Term) -> Data:
  Su.Both<J.Motived<c, cs, J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), A, D, V, H, Y>, MotHolds(c, cs, xs, P0, H, V)>

def low_fits(+c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +H: Bk.Term, +R1: Bk.Term, z: Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), e: {R1 == J.At(R0, xs) : Bk.Term}) -> FT.Below(FT.Cells.len(cs), J.At(P0, Con{R1, Con{D, xs}})):
  match z:
    case Su.Both{J.Motived{J.Soft{_, +x, _}, _, bd, _, _, _}, _}:
      low_two(P0, R1, D, xs, FT.Cells.len(cs), low_p(J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), FT.Cells.len(cs), x),
        Rw.is_low(FT.Cells.len(cs), J.At(R0, xs), R1, e, low_r(J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), FT.Cells.len(cs), x)), bd)

def low_goal(+c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -R0: Bk.Term, -P0: Bk.Term, -F: Bk.Term, +Y: Bk.Term, -A: Bk.Term, -D: Bk.Term, -V: Bk.Term, -H: Bk.Term, z: Known(c, cs, xs, R0, P0, F, Y, A, D, V, H)) -> FT.Below(FT.Cells.len(cs), Y):
  match z:
    case Su.Both{J.Motived{J.Soft{_, _, y}, _, _, _, _, _}, _}:
      y

def body_soft(+c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +H: Bk.Term, z: Known(c, cs, xs, R0, P0, F, Y, A, D, V, H)) -> J.Soft<c, cs, J.At(F, xs), J.At(P0, Con{Bk.Term.Rfl{}, Con{A, xs}})>:
  match z:
    case Su.Both{J.Motived{J.Soft{g, +x, _}, ba, _, _, _, _}, _}:
      J.Soft{g, low_f(J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), FT.Cells.len(cs), x),
        low_two(P0, Bk.Term.Rfl{}, A, xs, FT.Cells.len(cs), low_p(J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), FT.Cells.len(cs), x), {==}, ba)}

def mot_is(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +H: Bk.Term, +R1: Bk.Term,
  z: Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), e: {R1 == J.At(R0, xs) : Bk.Term}, t: TD.FitsD<St.Ctx.ds(c), J.At(P0, Con{R1, Con{D, xs}}), Y>, pf: J.Holds(c, cs, J.At(F, xs), J.At(P0, Con{Bk.Term.Rfl{}, Con{A, xs}}))
) -> J.Holds(c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y):
  match z:
    case Su.Both{J.Motived{J.Soft{_, +x, _}, ba, bd, bt, eh, pr}, pp}:
      R.rwt(c, so, cs, xs, R0, P0, F, A, D, V, Y, pr, ba, bt, low_p(J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), FT.Cells.len(cs), x),
        (%eh : MotHolds(c, cs, xs, P0, _, V); pp), (%e : TD.FitsD<St.Ctx.ds(c), J.At(P0, Con{_, Con{D, xs}}), Y>; t), pf)

# what is known when the types fit too
type Fitted<-c: St.Ctx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -R0: Bk.Term, -P0: Bk.Term, -F: Bk.Term, -Y: Bk.Term, -A: Bk.Term, -D: Bk.Term, -V: Bk.Term, -H: Bk.Term, -R1: Bk.Term> is Data:
  Fitted{z: Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), e: {R1 == J.At(R0, xs) : Bk.Term}, t: TD.FitsD<St.Ctx.ds(c), J.At(P0, Con{R1, Con{D, xs}}), Y>}

def fitted_is(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +H: Bk.Term, +R1: Bk.Term,
  z: Fitted<c, cs, xs, R0, P0, F, Y, A, D, V, H, R1>, pf: J.Holds(c, cs, J.At(F, xs), J.At(P0, Con{Bk.Term.Rfl{}, Con{A, xs}}))
) -> J.Holds(c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y):
  match z:
    case Fitted{z, e, t}:
      mot_is(c, so, cs, xs, R0, P0, F, Y, A, D, V, H, R1, z, e, t, pf)

def mot_last(
  b0: Bool, +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +r: U32, +p: U32, +f: U32, +a: U32, +b: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +H: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +R1: Bk.Term, e: St.May<m, {R1 == J.At(R0, xs) : Bk.Term}>, t: St.If<b0, St.May<m, TD.FitsD<St.Ctx.ds(c), J.At(P0, Con{R1, Con{D, xs}}), Y>>>,
  u: MotIs<c, w, m, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), Q>
) -> J.Stepped<c, w, m, Ch.Rwt.last.if(b0, St.st(m), cx, p, f, a), Q>:
  match b0 u:
    case False{} _:
      J.no(c, w, m, ok, Q)
    case True{} MotIs{+px, pr, pp, pf, +cv, py, pa, ta, pb, tb, +so, back}:
      J.step(c, w, m, ok, Ch.Job.check{St.st(m), cx, f, Ch.Ex.ty{p, Con{S.RFL(), Con{a, Ch.Cx.e(cx)}}}}, Q,
        J.JobIs.check{cx, f, Ch.Ex.ty{p, Con{S.RFL(), Con{a, Ch.Cx.e(cx)}}}, cs, xs, F, J.At(P0, Con{Bk.Term.Rfl{}, Con{A, xs}}), {==},
          J.Asks{px, pf, rwt_f(R0, P0, F, P.len(xs), cv),
            B.Valued{P0, Con{Bk.Term.Rfl{}, Con{A, xs}}, pp, Su.Both{Su.Both{Sl.is_rfl(c, w), {==}}, Su.Both{Su.Both{pa, ta}, X.cx_env(c, w, cx, cs, xs, px)}}, rwt_p(R0, P0, F, P.len(xs), cv), {==}},
            B.may_map(m, Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), J.Soft<c, cs, J.At(F, xs), J.At(P0, Con{Bk.Term.Rfl{}, Con{A, xs}})>, z => body_soft(c, cs, xs, R0, P0, F, Y, A, D, V, H, z), so)},
          P.shown(w, m, J.Holds(c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y), Q, back, Fitted<c, cs, xs, R0, P0, F, Y, A, D, V, H, R1>,
            B.may_three(m, Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), {R1 == J.At(R0, xs) : Bk.Term}, TD.FitsD<St.Ctx.ds(c), J.At(P0, Con{R1, Con{D, xs}}), Y>, Fitted<c, cs, xs, R0, P0, F, Y, A, D, V, H, R1>,
              z => e => t => Fitted{z, e, t}, so, e, P.if_get(St.May<m, TD.FitsD<St.Ctx.ds(c), J.At(P0, Con{R1, Con{D, xs}}), Y>>, t)),
            J.Holds(c, cs, J.At(F, xs), J.At(P0, Con{Bk.Term.Rfl{}, Con{A, xs}})), z => pf => fitted_is(c, P.solid(c, ba), cs, xs, R0, P0, F, Y, A, D, V, H, R1, z, pf))})

def mot_said(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +r: U32, +p: U32, +f: U32, +a: U32, +b: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +H: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +R1: Bk.Term, +e: St.May<m, {R1 == J.At(R0, xs) : Bk.Term}>, -q: S.St & Bool, t: St.Said<c, w, m, q, TD.FitsD<St.Ctx.ds(c), J.At(P0, Con{R1, Con{D, xs}}), Y>>, u: MotIs<c, w, m, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), Q>
) -> J.Stepped<c, w, m, Ch.Rwt.last(q, cx, p, f, a), Q>:
  match t:
    case St.Said{w2, +m2, +b0, eq, +ok, +la, t}:
      %Equal.sym(S.St & Bool, q, (St.st(m2), b0), eq) : J.Stepped<c, w, m, Ch.Rwt.last(_, cx, p, f, a), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Rwt.last.if(b0, St.st(m2), cx, p, f, a), Q,
        mot_last(b0, c, ba, w2, m2, ok, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, H, Q, R1, Sl.may_later(w, m, w2, m2, {R1 == J.At(R0, xs) : Bk.Term}, la, e), t, mot_later(c, w, m, w2, m2, la, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), Q, u)))

def mot_fits(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +r: U32, +p: U32, +f: U32, +a: U32, +b: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +H: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -g: S.St & U32, z: St.Ran<c, w, m, g, R1 => Sl.Tight(R1), R1 => {R1 == J.At(R0, xs) : Bk.Term}>, u: MotIs<c, w, m, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), Q>
) -> J.Stepped<c, w, m, Ch.Motive.fits(g, cx, p, f, a, b, y), Q>:
  match z u:
    case St.Ran{w2, +m2, +r1, +R1, eg, +ok, +la, p1, _, t1, +e1} MotIs{+px, pr, +pp, pf, +cv, +py, pa, ta, +pb, +tb, +so, back}:
      %Equal.sym(S.St & U32, g, (St.st(m2), r1), eg) : J.Stepped<c, w, m, Ch.Motive.fits(_, cx, p, f, a, b, y), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Rwt.last(Ch.Fits.ty(St.st(m2), Ch.Cx.l(cx), p, Con{r1, Con{b, Ch.Cx.e(cx)}}, y), cx, p, f, a), Q,
        mot_said(c, ba, w2, m2, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, H, Q, R1, e1, Ch.Fits.ty(St.st(m2), Ch.Cx.l(cx), p, Con{r1, Con{b, Ch.Cx.e(cx)}}, y),
          Rl.fits_ty(c, hc, ba, w2, m2, ok, Ch.Cx.l(cx), p, Con{r1, Con{b, Ch.Cx.e(cx)}}, J.At(P0, Con{R1, Con{D, xs}}),
            B.Valued{P0, Con{R1, Con{D, xs}}, Sl.is_later(c, w, m, w2, m2, la, p, P0, pp), Su.Both{Su.Both{p1, t1}, Su.Both{Su.Both{Sl.is_later(c, w, m, w2, m2, la, b, D, pb), tb}, X.cx_env(c, w2, cx, cs, xs, B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px))}}, rwt_p(R0, P0, F, P.len(xs), cv), {==}},
            y, Y, B.ex_later(c, w, m, w2, m2, la, y, Y, py),
            B.may_two(m2, Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), {R1 == J.At(R0, xs) : Bk.Term}, FT.Below(U32.to_nat(Ch.Cx.l(cx)), J.At(P0, Con{R1, Con{D, xs}})), z => e => Rw.at_level(c, w, cx, cs, xs, px, J.At(P0, Con{R1, Con{D, xs}}), low_fits(c, cs, xs, R0, P0, F, Y, A, D, V, H, R1, z, e)), Sl.may_later(w, m, w2, m2, Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), la, so), e1),
            B.may_map(m2, Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), FT.Below(U32.to_nat(Ch.Cx.l(cx)), Y), z => Rw.at_level(c, w, cx, cs, xs, px, Y, low_goal(c, cs, xs, R0, P0, F, Y, A, D, V, H, z)), Sl.may_later(w, m, w2, m2, Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), la, so))),
          mot_later(c, w, m, w2, m2, la, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), Q, MotIs{px, pr, pp, pf, cv, py, pa, ta, pb, tb, so, back})))

def mot_some(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +r: U32, +p: U32, +f: U32, +a: U32, +b: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +H: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  h: St.May<m, MotHolds(c, cs, xs, P0, H, V)>, u: MotIs<c, w, m, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, J.Motived<c, cs, J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), A, D, V, H, Y>, Q>
) -> J.Stepped<c, w, m, Ch.Motive.if(b0, St.st(m), cx, p, f, r, a, b, y), Q>:
  match b0 u:
    case True{} _:
      J.no(c, w, m, ok, Q)
    case False{} MotIs{+px, +pr, pp, pf, +cv, py, pa, ta, pb, tb, so, back}:
      mot_fits(c, hc, ba, w, m, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, H, Q, Ch.Cx.inst(St.st(m), cx, r), Su.inst(c, w, m, ok, hc, r, Ch.Cx.e(cx), R0, xs, pr, X.cx_env(c, w, cx, cs, xs, px), rwt_r(R0, P0, F, P.len(xs), cv)),
        MotIs{px, pr, pp, pf, cv, py, pa, ta, pb, tb, B.may_two(m, J.Motived<c, cs, J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), A, D, V, H, Y>, MotHolds(c, cs, xs, P0, H, V), Known(c, cs, xs, R0, P0, F, Y, A, D, V, H), a => b => Su.Both{a, b}, so, h), back})

def mot_got(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +r: U32, +p: U32, +f: U32, +a: U32, +b: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +H: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +t: U32, h: J.NZ<t, St.May<m, MotHolds(c, cs, xs, P0, H, V)>>, u: MotIs<c, w, m, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, J.Motived<c, cs, J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), A, D, V, H, Y>, Q>
) -> J.Stepped<c, w, m, Ch.Motive.if(U32.is_zero(t), St.st(m), cx, p, f, r, a, b, y), Q>:
  match h:
    case J.NZ.no{h}:
      %Equal.sym(U32, t, 0, h) : J.Stepped<c, w, m, Ch.Motive.if(U32.is_zero(_), St.st(m), cx, p, f, r, a, b, y), Q>
      J.no(c, w, m, ok, Q)
    case J.NZ.yes{h}:
      mot_some(U32.is_zero(t), c, hc, ba, w, m, ok, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, H, Q, h, u)

def mot_next(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +r: U32, +p: U32, +f: U32, +a: U32, +b: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +H: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -g: Ch.Got, h: J.Res<c, w, m, g, Rw.Shown1(c, Con{FT.Cell{Fr.Term.free(1n+FT.Cells.len(cs)), H}, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), V}, cs}}, J.At(P0, Con{Fr.Term.free(1n+FT.Cells.len(cs)), Con{Fr.Term.free(FT.Cells.len(cs)), xs}}), Th.Term.T1())>, u: MotIs<c, w, m, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, J.Motived<c, cs, J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), A, D, V, H, Y>, Q>
) -> J.Stepped<c, w, m, Ch.Motive.next(g, cx, p, f, r, a, b, y), Q>:
  match h:
    case J.Res{w2, +m2, +t, e, eg, +ok, +la, h}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, eg) : J.Stepped<c, w, m, Ch.Motive.next(_, cx, p, f, r, a, b, y), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Motive.if(U32.is_zero(t), St.st(m2), cx, p, f, r, a, b, y), Q,
        mot_got(c, hc, ba, w2, m2, ok, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, H, Q, t, h, mot_later(c, w, m, w2, m2, la, cx, r, p, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, J.Motived<c, cs, J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), A, D, V, H, Y>, Q, u)))

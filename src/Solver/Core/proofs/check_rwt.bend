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
import ../conv.bend as Co
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv.bend as Cn
import ./check_base.bend as B
import ./check_cod.bend as Cd
import ./check_types.bend as T
import ./check_job.bend as J
import ./check_rules.bend as R
import ./check_cx.bend as X
import ./check_step.bend as P
import ./check_want.bend as Wt
import ./check_lam.bend as Lm

# Equations and rewrites
# ======================

def eql_a(+l: Nat, +a: Bk.Term, +b: Bk.Term, +D: Bk.Term, h: FT.Below(l, Bk.Term.Eql{a, b, D})) -> FT.Below(l, a):
  K.and.l(Mg.Term.below(a, l), Bool.and(Mg.Term.below(b, l), Mg.Term.below(D, l)), h)

def eql_b(+l: Nat, +a: Bk.Term, +b: Bk.Term, +D: Bk.Term, h: FT.Below(l, Bk.Term.Eql{a, b, D})) -> FT.Below(l, b):
  K.and.l(Mg.Term.below(b, l), Mg.Term.below(D, l), K.and.r(Mg.Term.below(a, l), Bool.and(Mg.Term.below(b, l), Mg.Term.below(D, l)), h))

def eql_t(+l: Nat, +a: Bk.Term, +b: Bk.Term, +D: Bk.Term, h: FT.Below(l, Bk.Term.Eql{a, b, D})) -> FT.Below(l, D):
  K.and.r(Mg.Term.below(b, l), Mg.Term.below(D, l), K.and.r(Mg.Term.below(a, l), Bool.and(Mg.Term.below(b, l), Mg.Term.below(D, l)), h))

# below the level of a context, and below the number that the context has for it
def at_level(-c: St.Ctx, -w: Mg.Rows, +cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, px: B.CxIs(c, w, cx, cs, xs), -Z: Bk.Term, h: FT.Below(FT.Cells.len(cs), Z)) -> FT.Below(U32.to_nat(Ch.Cx.l(cx)), Z):
  %Equal.sym(Nat, U32.to_nat(Ch.Cx.l(cx)), FT.Cells.len(cs), X.cx_len(c, w, cx, cs, xs, px)) : FT.Below(_, Z)
  h

# X2 is X0, which is below the level
def is_low(-l: Nat, -X0: Bk.Term, -X2: Bk.Term, e: {X2 == X0 : Bk.Term}, h: FT.Below(l, X0)) -> FT.Below(l, X2):
  %Equal.sym(Bk.Term, X2, X0, e) : FT.Below(l, _)
  h

def soft_y(-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term, -Y: Bk.Term, s: J.Soft<c, cs, X0, Y>) -> FT.Below(FT.Cells.len(cs), Y):
  match s:
    case J.Soft{_, _, y}:
      y

def soft_x(-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term, -Y: Bk.Term, s: J.Soft<c, cs, X0, Y>) -> FT.Below(FT.Cells.len(cs), X0):
  match s:
    case J.Soft{_, x, _}:
      x

def soft_g(-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term, -Y: Bk.Term, s: J.Soft<c, cs, X0, Y>) -> FT.Good(St.Ctx.ds(c), cs):
  match s:
    case J.Soft{g, _, _}:
      g

# the answer of a function, as the end of a job
def answer(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -P0: Data, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, p: St.Said<c, w, m, r, P0>, back: J.Fin(w, m, P0, Q)) -> J.Stepped<c, w, m, Ch.Job.is(r), Q>:
  match p:
    case St.Said{w2, +m2, b, +e, +ok, +la, St.If.no{eb}}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), e) : J.Stepped<c, w, m, Ch.Job.is(_), Q>
      %Equal.sym(Bool, b, False{}, eb) : J.Stepped<c, w, m, Ch.Job.is((St.st(m2), _)), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.no(St.st(m2)), Q, J.no(c, w2, m2, ok, Q))
    case St.Said{w2, +m2, +b, +e, +ok, +la, St.If.yes{q}}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), e) : J.Stepped<c, w, m, Ch.Job.is(_), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.is((St.st(m2), b)), Q,
        J.step(c, w2, m2, ok, Ch.Job.is((St.st(m2), b)), Q, J.JobIs.done{Bool.pick(U32, b, 1, 0), Nil{}, {==}, J.NZ.yes{back(w2, m2, Bool.pick(U32, b, 1, 0), Nil{}, la, q)}}))

# {==}
# ----

def rfl_is(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +A2: Bk.Term, +D2: Bk.Term, z: Su.Both<{A2 == A : Bk.Term}, {D2 == D : Bk.Term}>, p: TD.ConvD<St.Ctx.ds(c), A2, D2>) -> J.Holds(c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}):
  match z:
    case Su.Both{ea, ed}:
      R.rfl(c, so, cs, A, D, V, (%ea : TD.ConvD<St.Ctx.ds(c), _, D>; (%ed : TD.ConvD<St.Ctx.ds(c), A2, _>; p)))

def rfl_run(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +a: U32, +b: U32, +e: List<&2, U32>, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +pa: B.Valued<c, w, a, e, A>, +pb: B.Valued<c, w, b, e, D>,
  h: Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}, Q>
) -> J.Stepped<c, w, m, Ch.Rfl.a(E.Inst.of(St.st(m), a, e), Ch.Cx.l(cx), b, e), Q>:
  match h:
    case Lm.Headed{+px, cv, +so, back}:
      P.ran_use(c, w, m, E.Inst.of(St.st(m), a, e), A2 => Sl.Tight(A2), A2 => {A2 == A : Bk.Term}, J.Stepped<c, w, m, Ch.Rfl.a(E.Inst.of(St.st(m), a, e), Ch.Cx.l(cx), b, e), Q>, T.inst_valued(c, w, m, ok, hc, a, e, A, pa),
        w1 => m1 => +a1 => +A2 => +e1 => +ok1 => +la1 => +p1 => ol1 => +tt1 => +q1 =>
          P.ran_use(c, w1, m1, E.Inst.of(St.st(m1), b, e), D2 => Sl.Tight(D2), D2 => {D2 == D : Bk.Term}, J.Stepped<c, w, m, Ch.Rfl.a(E.Inst.of(St.st(m), a, e), Ch.Cx.l(cx), b, e), Q>, T.inst_valued(c, w1, m1, ok1, hc, b, e, D, B.valued_later(c, w, m, w1, m1, la1, b, e, D, pb)),
            w2 => m2 => +b2 => +D2 => +e2 => +ok2 => +la2 => +p2 => ol2 => +tt2 => +q2 =>
              %Equal.sym(S.St & U32, E.Inst.of(St.st(m), a, e), (St.st(m1), a1), e1) : J.Stepped<c, w, m, Ch.Rfl.a(_, Ch.Cx.l(cx), b, e), Q>
              %Equal.sym(S.St & U32, E.Inst.of(St.st(m1), b, e), (St.st(m2), b2), e2) : J.Stepped<c, w, m, Ch.Rfl.b(_, Ch.Cx.l(cx), a1), Q>
              J.step_from(c, w, m, w1, m1, la1, Ch.Job.is(Co.Conv.of(St.st(m2), Ch.Cx.l(cx), a1, b2)), Q,
                J.step_from(c, w1, m1, w2, m2, la2, Ch.Job.is(Co.Conv.of(St.st(m2), Ch.Cx.l(cx), a1, b2)), Q,
                  answer(c, w2, m2, Co.Conv.of(St.st(m2), Ch.Cx.l(cx), a1, b2), TD.ConvD<St.Ctx.ds(c), A2, D2>, Q,
                    Cn.conv(c, w2, m2, ok2, hc, ba, Ch.Cx.l(cx), a1, b2, A2, D2, Sl.is_later(c, w1, m1, w2, m2, la2, a1, A2, p1), p2, tt1, tt2,
                      B.may_two(m2, {A2 == A : Bk.Term}, J.Soft<c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}>, FT.Below(U32.to_nat(Ch.Cx.l(cx)), A2),
                        e => s => at_level(c, w, cx, cs, xs, px, A2, is_low(FT.Cells.len(cs), A, A2, e, eql_a(FT.Cells.len(cs), A, D, V, soft_y(c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}, s)))),
                        Sl.may_later(w1, m1, w2, m2, {A2 == A : Bk.Term}, la2, q1), Sl.may_later(w1, m1, w2, m2, J.Soft<c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}>, la2, Sl.may_later(w, m, w1, m1, J.Soft<c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}>, la1, so))),
                      B.may_two(m2, {D2 == D : Bk.Term}, J.Soft<c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}>, FT.Below(U32.to_nat(Ch.Cx.l(cx)), D2),
                        e => s => at_level(c, w, cx, cs, xs, px, D2, is_low(FT.Cells.len(cs), D, D2, e, eql_b(FT.Cells.len(cs), A, D, V, soft_y(c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}, s)))),
                        q2, Sl.may_later(w1, m1, w2, m2, J.Soft<c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}>, la2, Sl.may_later(w, m, w1, m1, J.Soft<c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}>, la1, so)))),
                    P.shown(w2, m2, J.Holds(c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}), Q, J.fin_later(w1, m1, w2, m2, la2, J.Holds(c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}), Q, J.fin_later(w, m, w1, m1, la1, J.Holds(c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{A, D, V}), Q, back)),
                      Su.Both<{A2 == A : Bk.Term}, {D2 == D : Bk.Term}>, B.may_two(m2, {A2 == A : Bk.Term}, {D2 == D : Bk.Term}, Su.Both<{A2 == A : Bk.Term}, {D2 == D : Bk.Term}>, a => b => Su.Both{a, b}, Sl.may_later(w1, m1, w2, m2, {A2 == A : Bk.Term}, la2, q1), q2),
                      TD.ConvD<St.Ctx.ds(c), A2, D2>, z => p => rfl_is(c, P.solid(c, ba), cs, A, D, V, A2, D2, z, p)))))))

def rfl(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, -y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -r: Ch.Eql, g: Wt.EqlGot<c, w, m, r, Y>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Rfl{}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Rfl.eql(r, Ch.Cx.l(cx)), Q>:
  match g:
    case Wt.EqlGot.no{w2, +m2, a, b, t, e, er, ok, la}:
      %Equal.sym(Ch.Eql, r, Ch.Eql{St.st(m2), False{}, a, b, t, e}, er) : J.Stepped<c, w, m, Ch.Rfl.eql(_, Ch.Cx.l(cx)), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.no(St.st(m2)), Q, J.no(c, w2, m2, ok, Q))
    case Wt.EqlGot.yes{w2, +m2, +a, +b, +t, +e, +A, +D, +V, er, +ok, +la, pa, pb, pt, so}:
      %Equal.sym(Ch.Eql, r, Ch.Eql{St.st(m2), True{}, a, b, t, e}, er) : J.Stepped<c, w, m, Ch.Rfl.eql(_, Ch.Cx.l(cx)), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Rfl.a(E.Inst.of(St.st(m2), a, e), Ch.Cx.l(cx), b, e), Q,
        rfl_run(c, hc, ba, w2, m2, ok, cx, cs, xs, Q, a, b, e, A, D, V, pa, pb,
          Lm.check_run(c, ba, w, m, w2, m2, la, cx, y, cs, xs, Bk.Term.Rfl{}, Y, Bk.Term.Eql{A, D, V}, Q, so, u)))

# {a == b : T} as a type
# ----------------------

# the result of a job which shows that X0 has the type Y0
def Shown1(-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term, -Y0: Bk.Term) -> Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data:
  w => m => t => e => St.May<m, J.Holds(c, cs, X0, Y0)>

type EqlIs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -a: U32, -b: U32, -t: U32, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -A: Bk.Term, -D: Bk.Term, -V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  EqlIs{
    px: B.CxIs(c, w, cx, cs, xs), pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), pt: St.Is(c, w, t, V), cv: Su.Covers(Bk.Term.Eql{A, D, V}, xs),
    so: St.May<m, J.Soft<c, cs, J.At(Bk.Term.Eql{A, D, V}, xs), Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, J.At(Bk.Term.Eql{A, D, V}, xs), Q)}

def eql_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +a: U32, +b: U32, +t: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  u: EqlIs<c, w, m, cx, a, b, t, cs, xs, A, D, V, Q>
) -> EqlIs<c, w2, m2, cx, a, b, t, cs, xs, A, D, V, Q>:
  match u:
    case EqlIs{px, pa, pb, pt, cv, so, back}:
      EqlIs{B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), Sl.is_later(c, w, m, w2, m2, la, a, A, pa), Sl.is_later(c, w, m, w2, m2, la, b, D, pb), Sl.is_later(c, w, m, w2, m2, la, t, V, pt), cv,
        Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(Bk.Term.Eql{A, D, V}, xs), Bk.Term.Rfl{}>, la, so), J.fint_later(c, w, m, w2, m2, la, cs, J.At(Bk.Term.Eql{A, D, V}, xs), Q, back)}

def eql_side_a(+c: St.Ctx, +cs: FT.Cells(), +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, s: J.Soft<c, cs, Bk.Term.Eql{A, D, V}, Bk.Term.Rfl{}>) -> J.Soft<c, cs, A, V>:
  match s:
    case J.Soft{g, +x, _}:
      J.Soft{g, eql_a(FT.Cells.len(cs), A, D, V, x), eql_t(FT.Cells.len(cs), A, D, V, x)}

def eql_side_b(+c: St.Ctx, +cs: FT.Cells(), +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, s: J.Soft<c, cs, Bk.Term.Eql{A, D, V}, Bk.Term.Rfl{}>) -> J.Soft<c, cs, D, V>:
  match s:
    case J.Soft{g, +x, _}:
      J.Soft{g, eql_b(FT.Cells.len(cs), A, D, V, x), eql_t(FT.Cells.len(cs), A, D, V, x)}

def eql_is(+c: St.Ctx, +cs: FT.Cells(), +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, pv: J.Holds(c, cs, V, Th.Term.T1()), p: Su.Both<J.Holds(c, cs, A, V), J.Holds(c, cs, D, V)>) -> Su.Both<FT.Below(FT.Cells.len(cs), Th.Term.T2()), J.Holds(c, cs, Bk.Term.Eql{A, D, V}, Th.Term.T2())>:
  match p:
    case Su.Both{pa, pd}:
      Su.Both{{==}, R.eql(c, cs, A, D, V, pv, pa, pd)}

# a term of the context as a type
def cx_valued(-c: St.Ctx, -w: Mg.Rows, +cx: Ch.Cx, -cs: FT.Cells(), +xs: List<&2, Bk.Term>, px: B.CxIs(c, w, cx, cs, xs), +t: U32, +V: Bk.Term, pt: St.Is(c, w, t, V), cv: Su.Covers(V, xs)) -> B.Valued<c, w, t, Ch.Cx.e(cx), J.At(V, xs)>:
  B.Valued{V, xs, pt, X.cx_env(c, w, cx, cs, xs, px), cv, {==}}

def eql_some(
  b0: Bool, +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +a: U32, +b: U32, +t: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  p: St.May<m, J.Holds(c, cs, J.At(V, xs), Th.Term.T1())>, u: EqlIs<c, w, m, cx, a, b, t, cs, xs, A, D, V, Q>
) -> J.Stepped<c, w, m, Ch.Eql.next.if(b0, St.st(m), cx, a, b, t), Q>:
  match b0 u:
    case True{} _:
      J.no(c, w, m, ok, Q)
    case False{} EqlIs{+px, pa, pb, +pt, +cv, +so, back}:
      J.step(c, w, m, ok, Ch.Job.give{St.st(m), cx, a, Ch.Ex.ty{t, Ch.Cx.e(cx)}, cx, b, Ch.Ex.ty{t, Ch.Cx.e(cx)}, S.T2(), Nil{}}, Q,
        J.JobIs.give{cx, a, Ch.Ex.ty{t, Ch.Cx.e(cx)}, cs, xs, A, J.At(V, xs), cx, b, Ch.Ex.ty{t, Ch.Cx.e(cx)}, cs, xs, D, J.At(V, xs), S.T2(), Nil{}, {==},
          J.Asks{px, pa, Wt.cov3_a(A, D, V, P.len(xs), cv), cx_valued(c, w, cx, cs, xs, px, t, V, pt, Wt.cov3_c(A, D, V, P.len(xs), cv)), B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Eql{A, D, V}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(A, xs), J.At(V, xs)>, s => eql_side_a(c, cs, J.At(A, xs), J.At(D, xs), J.At(V, xs), s), so)},
          J.Asks{px, pb, Wt.cov3_b(A, D, V, P.len(xs), cv), cx_valued(c, w, cx, cs, xs, px, t, V, pt, Wt.cov3_c(A, D, V, P.len(xs), cv)), B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Eql{A, D, V}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(D, xs), J.At(V, xs)>, s => eql_side_b(c, cs, J.At(A, xs), J.At(D, xs), J.At(V, xs), s), so)},
          P.told(c, w, m, cs, J.At(Bk.Term.Eql{A, D, V}, xs), Q, back, S.T2(), Nil{}, Th.Term.T2(), P.ty_t2(c, w, m, ok, ba), J.Holds(c, cs, J.At(V, xs), Th.Term.T1()), p,
            Su.Both<J.Holds(c, cs, J.At(A, xs), J.At(V, xs)), J.Holds(c, cs, J.At(D, xs), J.At(V, xs))>, pv => p => eql_is(c, cs, J.At(A, xs), J.At(D, xs), J.At(V, xs), pv, p))})

def eql_got(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +a: U32, +b: U32, +t: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +r: U32, p: J.NZ<r, St.May<m, J.Holds(c, cs, J.At(V, xs), Th.Term.T1())>>, u: EqlIs<c, w, m, cx, a, b, t, cs, xs, A, D, V, Q>
) -> J.Stepped<c, w, m, Ch.Eql.next.if(U32.is_zero(r), St.st(m), cx, a, b, t), Q>:
  match p:
    case J.NZ.no{h}:
      %Equal.sym(U32, r, 0, h) : J.Stepped<c, w, m, Ch.Eql.next.if(U32.is_zero(_), St.st(m), cx, a, b, t), Q>
      J.no(c, w, m, ok, Q)
    case J.NZ.yes{p}:
      eql_some(U32.is_zero(r), c, ba, w, m, ok, cx, a, b, t, cs, xs, A, D, V, Q, p, u)

def eql_next(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +a: U32, +b: U32, +t: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -g: Ch.Got, p: J.Res<c, w, m, g, Shown1(c, cs, J.At(V, xs), Th.Term.T1())>, u: EqlIs<c, w, m, cx, a, b, t, cs, xs, A, D, V, Q>
) -> J.Stepped<c, w, m, Ch.Eql.next(g, cx, a, b, t), Q>:
  match p:
    case J.Res{w2, +m2, +r, +e, eg, +ok, +la, p}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), r, e}, eg) : J.Stepped<c, w, m, Ch.Eql.next(_, cx, a, b, t), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Eql.next.if(U32.is_zero(r), St.st(m2), cx, a, b, t), Q,
        eql_got(c, ba, w2, m2, ok, cx, a, b, t, cs, xs, A, D, V, Q, r, p, eql_later(c, w, m, w2, m2, la, cx, a, b, t, cs, xs, A, D, V, Q, u)))

# No result
# ---------

# g is no ∀ and no equation
type Idle<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -g: Ch.Got> is Data:
  Idle{
    m2: St.M, t: U32, e: List<&2, U32>, eg: {g == Ch.Got{St.st(m2), t, e} : Ch.Got}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>,
    hf: {S.Ref.is(t, 17) == False{} : Bool}, hq: {S.Ref.is(t, 21) == False{} : Bool}}

def idle_halt(-c: St.Ctx, -w: Mg.Rows, -m: St.M, h: Sl.Halted<c, w, m, S.St.halt(St.st(m))>) -> Idle<c, w, m, Ch.Got{S.St.halt(St.st(m)), S.RFL(), Nil{}}>:
  match h:
    case Sl.Halted{+m2, e, ok, la, _}:
      %Equal.sym(S.St, S.St.halt(St.st(m)), St.st(m2), e) : Idle<c, w, m, Ch.Got{_, S.RFL(), Nil{}}>
      Idle{m2, S.RFL(), Nil{}, {==}, ok, la, {==}, {==}}

def idle_run(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>) -> Idle<c, w, m, Ch.Got.of(E.Eval.run(n, E.Job.done{St.st(m), 0}))>:
  match n:
    case 0n:
      idle_halt(c, w, m, Sl.halt(c, w, m, ok))
    case 1n+_:
      Idle{m, 0, Nil{}, {==}, ok, Sl.later_refl(w, m), {==}, {==}}

# the type 0 of a job that has no result
def idle(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -e: List<&2, U32>, -t: U32, et: {t == 0 : U32}) -> Idle<c, w, m, Ch.Got.type(St.st(m), t, e)>:
  %Equal.sym(U32, t, 0, et) : Idle<c, w, m, Ch.Got.type(St.st(m), _, e)>
  idle_run(S.Steps.of(0), c, w, m, ok)

# %r : P; f
# ---------

# X0 is of {A == D : V}, whose parts are below the level
type Ends<-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term, -A: Bk.Term, -D: Bk.Term, -V: Bk.Term> is Data:
  Ends{a: FT.Below(FT.Cells.len(cs), A), d: FT.Below(FT.Cells.len(cs), D), v: FT.Below(FT.Cells.len(cs), V), p: J.Holds(c, cs, X0, Bk.Term.Eql{A, D, V})}

def ends_of(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), -X0: Bk.Term, +R0: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, i: Su.Both<FT.Below(FT.Cells.len(cs), R0), J.Holds(c, cs, X0, R0)>, +r: MF.Run<St.Ctx.ds(c), R0, Bk.Term.Eql{A, D, V}>) -> Ends<c, cs, X0, A, D, V>:
  match i:
    case Su.Both{b, p}:
      +b2 = Fr.run_below(St.Ctx.ds(c), R0, Bk.Term.Eql{A, D, V}, r, so, FT.Cells.len(cs), b)
      Ends{eql_a(FT.Cells.len(cs), A, D, V, b2), eql_b(FT.Cells.len(cs), A, D, V, b2), eql_t(FT.Cells.len(cs), A, D, V, b2), R.run(c, so, cs, X0, R0, Bk.Term.Eql{A, D, V}, r, p)}

def ends_is(-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term, -A: Bk.Term, -D: Bk.Term, -V: Bk.Term, -A2: Bk.Term, -D2: Bk.Term, -V2: Bk.Term, ea: {A2 == A : Bk.Term}, ed: {D2 == D : Bk.Term}, ev: {V2 == V : Bk.Term}, p: Ends<c, cs, X0, A, D, V>) -> Ends<c, cs, X0, A2, D2, V2>:
  %Equal.sym(Bk.Term, A2, A, ea) : Ends<c, cs, X0, _, D2, V2>
  %Equal.sym(Bk.Term, D2, D, ed) : Ends<c, cs, X0, A, _, V2>
  %Equal.sym(Bk.Term, V2, V, ev) : Ends<c, cs, X0, A, D, _>
  p

type RwtIs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -r: U32, -p: U32, -f: U32, -y: Ch.Ex, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -R0: Bk.Term, -P0: Bk.Term, -F: Bk.Term, -Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  RwtIs{
    px: B.CxIs(c, w, cx, cs, xs), pr: St.Is(c, w, r, R0), pp: St.Is(c, w, p, P0), pf: St.Is(c, w, f, F), cv: Su.Covers(Bk.Term.Rwt{R0, P0, F}, xs), py: B.ExIs(c, w, y, Y),
    so: St.May<m, J.Soft<c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y>>, back: J.Fin(w, m, J.Holds(c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y), Q)}

def rwt_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +r: U32, +p: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  u: RwtIs<c, w, m, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q>
) -> RwtIs<c, w2, m2, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q>:
  match u:
    case RwtIs{px, pr, pp, pf, cv, py, so, back}:
      RwtIs{B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), Sl.is_later(c, w, m, w2, m2, la, r, R0, pr), Sl.is_later(c, w, m, w2, m2, la, p, P0, pp), Sl.is_later(c, w, m, w2, m2, la, f, F, pf), cv,
        B.ex_later(c, w, m, w2, m2, la, y, Y, py), Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y>, la, so), J.fin_later(w, m, w2, m2, la, J.Holds(c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y), Q, back)}

# the context has one binder more
def room_two(cx: Ch.Cx, -d: U32, -e: List<&2, U32>, h: X.Roomy(cx)) -> X.Room(Ch.Cx.bind(cx, d, e)):
  match cx:
    case Ch.Cx{+l, _, _}:
      X.room_inc(l, h)

def cx_two(
  -c: St.Ctx, -w: Mg.Rows, +cx: Ch.Cx, +cs: FT.Cells(), -xs: List<&2, Bk.Term>, px: B.CxIs(c, w, cx, cs, xs), +ro: X.Roomy(cx), +t: U32, +V: Bk.Term, pt: B.Valued<c, w, t, Nil{}, V>, +h: U32, +H: Bk.Term, ph: B.Valued<c, w, h, Nil{}, H>
) -> B.CxIs(c, w, Ch.Cx.bind(Ch.Cx.bind(cx, t, Nil{}), h, Nil{}), Con{FT.Cell{Fr.Term.free(1n+FT.Cells.len(cs)), H}, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), V}, cs}}, Con{Fr.Term.free(1n+FT.Cells.len(cs)), Con{Fr.Term.free(FT.Cells.len(cs)), xs}}):
  X.cx_bind(c, w, Ch.Cx.bind(cx, t, Nil{}), Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), V}, cs}, Con{Fr.Term.free(FT.Cells.len(cs)), xs},
    X.cx_bind(c, w, cx, cs, xs, px, X.room(cx, ro), t, Nil{}, V, pt), room_two(cx, t, Nil{}, ro), h, Nil{}, H, ph)

def motived_of(
  -c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term, -P0: Bk.Term, -F: Bk.Term, -Y: Bk.Term, -A: Bk.Term, -D: Bk.Term, -V: Bk.Term, -H: Bk.Term, s: J.Soft<c, cs, Bk.Term.Rwt{X0, P0, F}, Y>, i: Ends<c, cs, X0, A, D, V>, e: {H == Bk.Term.Eql{A, Fr.Term.free(FT.Cells.len(cs)), V} : Bk.Term}
) -> J.Motived<c, cs, X0, P0, F, A, D, V, H, Y>:
  match i:
    case Ends{a, d, v, p}:
      J.Motived{s, a, d, v, e, p}

def tight_eql(-A: Bk.Term, -n: Nat, -V: Bk.Term, ha: Sl.Tight(A), hv: Sl.Tight(V)) -> Sl.Tight(Bk.Term.Eql{A, Fr.Term.free(n), V}):
  %Equal.sym(Nat, Mg.Term.loose(A), 0n, ha) : {Mg.Most(Mg.Most(_, 0n), Mg.Term.loose(V)) == 0n : Nat}
  hv

def rwt_bind(
  +c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +ro: X.Roomy(cx), +r: U32, +p: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +a: U32, +b: U32, +t: U32, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +pa: St.Is(c, w, a, A), +ta: Sl.Tight(A), +pb: St.Is(c, w, b, D), +tb: Sl.Tight(D), +pt: St.Is(c, w, t, V), +tt: Sl.Tight(V),
  i: St.May<m, Ends<c, cs, J.At(R0, xs), A, D, V>>, -h: S.St & U32, z: Sl.made(c, w, m, h, Bk.Term.Eql{A, Fr.Term.free(FT.Cells.len(cs)), V}), u: RwtIs<c, w, m, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q>
) -> J.Stepped<c, w, m, Ch.Rwt.bind(h, cx, r, p, f, a, b, t, y), Q>:
  match z u:
    case St.Ran{w2, +m2, +h2, +H, eh, +ok, +la, ph, _, md, eq} RwtIs{+px, pr, pp, pf, cv, py, so, back}:
      %Equal.sym(S.St & U32, h, (St.st(m2), h2), eh) : J.Stepped<c, w, m, Ch.Rwt.bind(_, cx, r, p, f, a, b, t, y), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.motive{St.st(m2), cx, Ch.Cx.bind(Ch.Cx.bind(cx, t, Nil{}), h2, Nil{}), p, f, r, a, b, y}, Q,
        J.step(c, w2, m2, ok, Ch.Job.motive{St.st(m2), cx, Ch.Cx.bind(Ch.Cx.bind(cx, t, Nil{}), h2, Nil{}), p, f, r, a, b, y}, Q,
          J.JobIs.motive{cx, Ch.Cx.bind(Ch.Cx.bind(cx, t, Nil{}), h2, Nil{}), p, f, r, a, b, y, cs, xs, R0, P0, F, Y, A, D, V, H, {==},
            B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), Sl.is_later(c, w, m, w2, m2, la, r, R0, pr), Sl.is_later(c, w, m, w2, m2, la, p, P0, pp), Sl.is_later(c, w, m, w2, m2, la, f, F, pf), cv, B.ex_later(c, w, m, w2, m2, la, y, Y, py),
            Sl.is_later(c, w, m, w2, m2, la, a, A, pa), ta, Sl.is_later(c, w, m, w2, m2, la, b, D, pb), tb,
            cx_two(c, w2, cx, cs, xs, B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), ro, t, V, T.valued_tight(c, w2, t, V, Sl.is_later(c, w, m, w2, m2, la, t, V, pt), tt),
              h2, H, T.valued_tight(c, w2, h2, H, ph, Cd.made_tight(H, Bk.Term.Eql{A, Fr.Term.free(FT.Cells.len(cs)), V}, md, tight_eql(A, FT.Cells.len(cs), V, ta, tt)))),
            B.may_three(m2, J.Soft<c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y>, Ends<c, cs, J.At(R0, xs), A, D, V>, {H == Bk.Term.Eql{A, Fr.Term.free(FT.Cells.len(cs)), V} : Bk.Term}, J.Motived<c, cs, J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), A, D, V, H, Y>,
              s => i => e => motived_of(c, cs, J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), Y, A, D, V, H, s, i, e),
              Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y>, la, so), Sl.may_later(w, m, w2, m2, Ends<c, cs, J.At(R0, xs), A, D, V>, la, i), eq),
            J.fin_later(w, m, w2, m2, la, J.Holds(c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y), Q, back)}))

def rwt_free(
  +c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +r: U32, +p: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +a: U32, +b: U32, +t: U32, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +pa: St.Is(c, w, a, A), +ta: Sl.Tight(A), +pb: St.Is(c, w, b, D), +tb: Sl.Tight(D), +pt: St.Is(c, w, t, V), +tt: Sl.Tight(V),
  i: St.May<m, Ends<c, cs, J.At(R0, xs), A, D, V>>, u: RwtIs<c, w, m, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q>
) -> J.Stepped<c, w, m, Ch.Rwt.bind(S.Mk.three(St.st(m), S.K.EQL(), a, S.Ref.free(Ch.Cx.l(cx)), t, 0), cx, r, p, f, a, b, t, y), Q>:
  match u:
    case RwtIs{+px, pr, pp, pf, cv, py, so, back}:
      rwt_bind(c, hc, w, m, cx, ro, r, p, f, y, cs, xs, R0, P0, F, Y, Q, a, b, t, A, D, V, pa, ta, pb, tb, pt, tt, i, S.Mk.three(St.st(m), S.K.EQL(), a, S.Ref.free(Ch.Cx.l(cx)), t, 0),
        Sl.mk_three(c, w, m, ok, 21n, a, S.Ref.free(Ch.Cx.l(cx)), t, A, Fr.Term.free(FT.Cells.len(cs)), V, {==}, pa, X.cx_free(c, w, cx, cs, xs, px, X.room(cx, ro)), pt, Cd.older(c, hc, a), Cd.older(c, hc, S.Ref.free(Ch.Cx.l(cx))), Cd.older(c, hc, t)),
        RwtIs{px, pr, pp, pf, cv, py, so, back})

def ends_to(-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term, -A: Bk.Term, -D: Bk.Term, -V: Bk.Term, -A2: Bk.Term, -D2: Bk.Term, -V2: Bk.Term, z: Su.Both<{A2 == A : Bk.Term}, Su.Both<{D2 == D : Bk.Term}, {V2 == V : Bk.Term}>>, p: Ends<c, cs, X0, A, D, V>) -> Ends<c, cs, X0, A2, D2, V2>:
  match z:
    case Su.Both{ea, Su.Both{ed, ev}}:
      ends_is(c, cs, X0, A, D, V, A2, D2, V2, ea, ed, ev, p)

def rwt_run(
  +c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +r: U32, +p: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +a: U32, +b: U32, +t: U32, +e: List<&2, U32>, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +pa: B.Valued<c, w, a, e, A>, +pb: B.Valued<c, w, b, e, D>, +pt: B.Valued<c, w, t, e, V>, +i: St.May<m, Ends<c, cs, J.At(R0, xs), A, D, V>>, u: RwtIs<c, w, m, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q>
) -> J.Stepped<c, w, m, Ch.Rwt.a(E.Inst.of(St.st(m), a, e), cx, r, p, f, b, t, e, y), Q>:
  P.ran_use(c, w, m, E.Inst.of(St.st(m), a, e), A2 => Sl.Tight(A2), A2 => {A2 == A : Bk.Term}, J.Stepped<c, w, m, Ch.Rwt.a(E.Inst.of(St.st(m), a, e), cx, r, p, f, b, t, e, y), Q>, T.inst_valued(c, w, m, ok, hc, a, e, A, pa),
    w1 => m1 => +a1 => +A2 => +e1 => +ok1 => +la1 => +p1 => ol1 => +tt1 => +q1 =>
      P.ran_use(c, w1, m1, E.Inst.of(St.st(m1), b, e), D2 => Sl.Tight(D2), D2 => {D2 == D : Bk.Term}, J.Stepped<c, w, m, Ch.Rwt.a(E.Inst.of(St.st(m), a, e), cx, r, p, f, b, t, e, y), Q>, T.inst_valued(c, w1, m1, ok1, hc, b, e, D, B.valued_later(c, w, m, w1, m1, la1, b, e, D, pb)),
    w2 => m2 => +b2 => +D2 => +e2 => +ok2 => +la2 => +p2 => ol2 => +tt2 => +q2 =>
      P.ran_use(c, w2, m2, E.Inst.of(St.st(m2), t, e), V2 => Sl.Tight(V2), V2 => {V2 == V : Bk.Term}, J.Stepped<c, w, m, Ch.Rwt.a(E.Inst.of(St.st(m), a, e), cx, r, p, f, b, t, e, y), Q>, T.inst_valued(c, w2, m2, ok2, hc, t, e, V, B.valued_later(c, w1, m1, w2, m2, la2, t, e, V, B.valued_later(c, w, m, w1, m1, la1, t, e, V, pt))),
    w3 => m3 => +t3 => +V2 => +e3 => +ok3 => +la3 => +p3 => ol3 => +tt3 => +q3 =>
      %Equal.sym(S.St & U32, E.Inst.of(St.st(m), a, e), (St.st(m1), a1), e1) : J.Stepped<c, w, m, Ch.Rwt.a(_, cx, r, p, f, b, t, e, y), Q>
      %Equal.sym(S.St & U32, E.Inst.of(St.st(m1), b, e), (St.st(m2), b2), e2) : J.Stepped<c, w, m, Ch.Rwt.b(_, cx, r, p, f, a1, t, e, y), Q>
      %Equal.sym(S.St & U32, E.Inst.of(St.st(m2), t, e), (St.st(m3), t3), e3) : J.Stepped<c, w, m, Ch.Rwt.t(_, cx, r, p, f, a1, b2, y), Q>
      J.step_from(c, w, m, w1, m1, la1, Ch.Rwt.bind(S.Mk.three(St.st(m3), S.K.EQL(), a1, S.Ref.free(Ch.Cx.l(cx)), t3, 0), cx, r, p, f, a1, b2, t3, y), Q,
      J.step_from(c, w1, m1, w2, m2, la2, Ch.Rwt.bind(S.Mk.three(St.st(m3), S.K.EQL(), a1, S.Ref.free(Ch.Cx.l(cx)), t3, 0), cx, r, p, f, a1, b2, t3, y), Q,
      J.step_from(c, w2, m2, w3, m3, la3, Ch.Rwt.bind(S.Mk.three(St.st(m3), S.K.EQL(), a1, S.Ref.free(Ch.Cx.l(cx)), t3, 0), cx, r, p, f, a1, b2, t3, y), Q,
        rwt_free(c, hc, w3, m3, ok3, cx, ro, r, p, f, y, cs, xs, R0, P0, F, Y, Q, a1, b2, t3, A2, D2, V2,
          Sl.is_later(c, w2, m2, w3, m3, la3, a1, A2, Sl.is_later(c, w1, m1, w2, m2, la2, a1, A2, p1)), tt1, Sl.is_later(c, w2, m2, w3, m3, la3, b2, D2, p2), tt2, p3, tt3,
          B.may_two(m3, Su.Both<{A2 == A : Bk.Term}, Su.Both<{D2 == D : Bk.Term}, {V2 == V : Bk.Term}>>, Ends<c, cs, J.At(R0, xs), A, D, V>, Ends<c, cs, J.At(R0, xs), A2, D2, V2>, z => i => ends_to(c, cs, J.At(R0, xs), A, D, V, A2, D2, V2, z, i),
            B.may_three(m3, {A2 == A : Bk.Term}, {D2 == D : Bk.Term}, {V2 == V : Bk.Term}, Su.Both<{A2 == A : Bk.Term}, Su.Both<{D2 == D : Bk.Term}, {V2 == V : Bk.Term}>>, a => b => d => Su.Both{a, Su.Both{b, d}}, Sl.may_later(w2, m2, w3, m3, {A2 == A : Bk.Term}, la3, Sl.may_later(w1, m1, w2, m2, {A2 == A : Bk.Term}, la2, q1)), Sl.may_later(w2, m2, w3, m3, {D2 == D : Bk.Term}, la3, q2), q3),
            Sl.may_later(w2, m2, w3, m3, Ends<c, cs, J.At(R0, xs), A, D, V>, la3, Sl.may_later(w1, m1, w2, m2, Ends<c, cs, J.At(R0, xs), A, D, V>, la2, Sl.may_later(w, m, w1, m1, Ends<c, cs, J.At(R0, xs), A, D, V>, la1, i)))),
          rwt_later(c, w2, m2, w3, m3, la3, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q, rwt_later(c, w1, m1, w2, m2, la2, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q, rwt_later(c, w, m, w1, m1, la1, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q, u))))))))))

def rwt_eql(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +ro: X.Roomy(cx), +r: U32, +p: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +R1: Bk.Term, +i: St.May<m, Su.Both<FT.Below(FT.Cells.len(cs), R1), J.Holds(c, cs, J.At(R0, xs), R1)>>, -q: Ch.Eql, g: Wt.EqlGot<c, w, m, q, R1>, u: RwtIs<c, w, m, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q>
) -> J.Stepped<c, w, m, Ch.Rwt.eql(q, cx, r, p, f, y), Q>:
  match g:
    case Wt.EqlGot.no{w2, +m2, a, b, t, e, er, ok, la}:
      %Equal.sym(Ch.Eql, q, Ch.Eql{St.st(m2), False{}, a, b, t, e}, er) : J.Stepped<c, w, m, Ch.Rwt.eql(_, cx, r, p, f, y), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.no(St.st(m2)), Q, J.no(c, w2, m2, ok, Q))
    case Wt.EqlGot.yes{w2, +m2, +a, +b, +t, +e, +A, +D, +V, er, +ok, +la, pa, pb, pt, so}:
      %Equal.sym(Ch.Eql, q, Ch.Eql{St.st(m2), True{}, a, b, t, e}, er) : J.Stepped<c, w, m, Ch.Rwt.eql(_, cx, r, p, f, y), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Rwt.a(E.Inst.of(St.st(m2), a, e), cx, r, p, f, b, t, e, y), Q,
        rwt_run(c, hc, w2, m2, ok, cx, ro, r, p, f, y, cs, xs, R0, P0, F, Y, Q, a, b, t, e, A, D, V, pa, pb, pt,
          B.may_two(m2, Su.Both<FT.Below(FT.Cells.len(cs), R1), J.Holds(c, cs, J.At(R0, xs), R1)>, MF.Run<St.Ctx.ds(c), R1, Bk.Term.Eql{A, D, V}>, Ends<c, cs, J.At(R0, xs), A, D, V>, i => r => ends_of(c, P.solid(c, ba), cs, J.At(R0, xs), R1, A, D, V, i, r), Sl.may_later(w, m, w2, m2, Su.Both<FT.Below(FT.Cells.len(cs), R1), J.Holds(c, cs, J.At(R0, xs), R1)>, la, i), so),
          rwt_later(c, w, m, w2, m2, la, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q, u)))

def rwt_idle(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +r: U32, +p: U32, +f: U32, +y: Ch.Ex, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, -g: Ch.Got, i: Idle<c, w, m, g>
) -> J.Stepped<c, w, m, Ch.Rwt.eql(Ch.Eql.of(g), cx, r, p, f, y), Q>:
  match i:
    case Idle{+m2, +t, e, eg, ok, la, hf, hq}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, eg) : J.Stepped<c, w, m, Ch.Rwt.eql(Ch.Eql.of(_), cx, r, p, f, y), Q>
      %Equal.sym(Bool, S.Ref.is(t, 21), False{}, hq) : J.Stepped<c, w, m, Ch.Rwt.eql(Ch.Eql.if(_, St.st(m2), t, e), cx, r, p, f, y), Q>
      J.step_from(c, w, m, w, m2, la, Ch.Job.no(St.st(m2)), Q, J.no(c, w, m2, ok, Q))

def rwt_got(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +r: U32, +p: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +t: U32, +e: List<&2, U32>, i: J.NZ<t, J.Inferred<c, w, m, t, e, cs, J.At(R0, xs)>>, u: RwtIs<c, w, m, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q>
) -> J.Stepped<c, w, m, Ch.Rwt.eql(Ch.Eql.of(Ch.Got.type(St.st(m), t, e)), cx, r, p, f, y), Q>:
  match i:
    case J.NZ.no{h}:
      rwt_idle(c, w, m, cx, r, p, f, y, Q, Ch.Got.type(St.st(m), t, e), idle(c, w, m, ok, e, t, h))
    case J.NZ.yes{J.Inferred{+R1, pt, i}}:
      rwt_eql(c, hc, ba, w, m, cx, ro, r, p, f, y, cs, xs, R0, P0, F, Y, Q, R1, i, Ch.Eql.of(Ch.Got.type(St.st(m), t, e)),
        Wt.eql_got(c, w, m, Ch.Got.type(St.st(m), t, e), R1, T.got_type(c, w, m, ok, hc, ba, t, e, R1, pt)), u)

# the result of a job that finds the type of X0
def Typed1(-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term) -> Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data:
  w => m => t => e => J.Inferred<c, w, m, t, e, cs, X0>

def rwt_next(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +ro: X.Roomy(cx), +r: U32, +p: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -g: Ch.Got, i: J.Res<c, w, m, g, Typed1(c, cs, J.At(R0, xs))>, u: RwtIs<c, w, m, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q>
) -> J.Stepped<c, w, m, Ch.Rwt.next(g, cx, r, p, f, y), Q>:
  match i:
    case J.Res{w2, +m2, +t, +e, eg, +ok, +la, i}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, eg) : J.Stepped<c, w, m, Ch.Rwt.next(_, cx, r, p, f, y), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Rwt.eql(Ch.Eql.of(Ch.Got.type(St.st(m2), t, e)), cx, r, p, f, y), Q,
        rwt_got(c, hc, ba, w2, m2, ok, cx, ro, r, p, f, y, cs, xs, R0, P0, F, Y, Q, t, e, i, rwt_later(c, w, m, w2, m2, la, cx, r, p, f, y, cs, xs, R0, P0, F, Y, Q, u)))

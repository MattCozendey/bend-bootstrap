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

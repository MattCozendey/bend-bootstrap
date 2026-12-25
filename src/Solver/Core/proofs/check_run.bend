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

# A job with no step left
# =======================

def halted(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -s: S.St, h: Sl.Halted<c, w, m, s>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data) -> J.Res<c, w, m, Ch.Got{s, 0, Nil{}}, Q>:
  match h:
    case Sl.Halted{+m2, e, ok, la, _}:
      %Equal.sym(S.St, s, St.st(m2), e) : J.Res<c, w, m, Ch.Got{_, 0, Nil{}}, Q>
      J.Res{w, m2, 0, Nil{}, {==}, ok, la, J.NZ.no{{==}}}

def halt(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -j: Ch.Job, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, u: J.JobIs<c, w, m, j, Q>) -> J.Res<c, w, m, Ch.Job.halt(j), Q>:
  match u:
    case J.JobIs.done{t, e, ej, q}:
      %Equal.sym(Ch.Job, j, Ch.Job.done{St.st(m), t, e}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.infer{cx, t, cs, xs, T0, ej, px, pt, cv, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.infer{St.st(m), cx, t}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.check{cx, t, y, cs, xs, T0, Y, ej, p, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.check{St.st(m), cx, t, y}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.any{cx, t, y, cs, xs, T0, Y, ej, p, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.any{St.st(m), cx, t, y}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.both{cx, t, y, cs, xs, T0, Y, cx2, t2, y2, cs2, xs2, T2, Y2, ej, p, p2, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.both{St.st(m), cx, t, y, cx2, t2, y2}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.one{cx, t, y, r, cs, xs, T0, Y, ej, p, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.one{St.st(m), cx, t, y, r}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.give{cx, t, y, cs, xs, T0, Y, cx2, t2, y2, cs2, xs2, T2, Y2, r, e, ej, p, p2, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.give{St.st(m), cx, t, y, cx2, t2, y2, r, e}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.eql{cx, a, b, t, cs, xs, A, D, T0, ej, px, pa, pb, pt, cv, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.eql{St.st(m), cx, a, b, t}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.call{cx, q, f, x, cs, xs, F, X0, ej, hq, px, pf, pa, cv, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.call{St.st(m), cx, q, f, x}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.arg{cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, ej, px, pa, cv, pd, pk, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.arg{St.st(m), cx, x, named, d, k, e}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.let{cx, q, v, f, y, cs, xs, V, F, Y, ej, ro, px, hq, pv, pf, cv, py, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.let{St.st(m), cx, q, v, f, y}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.rwt{cx, r, p, f, y, cs, xs, R0, P0, F, Y, ej, ro, px, pr, pp, pf, cv, py, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.rwt{St.st(m), cx, r, p, f, y}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)
    case J.JobIs.motive{cx, cx2, p, f, r, a, b, y, cs, xs, R0, P0, F, Y, A, D, T0, H, ej, px, pr, pp, pf, cv, py, pa, ta, pb, tb, px2, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.motive{St.st(m), cx, cx2, p, f, r, a, b, y}, ej) : J.Res<c, w, m, Ch.Job.halt(_), Q>
      halted(c, w, m, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok), Q)

# All steps
# =========

def Ih(-c: St.Ctx, -p: Nat) -> Type:
  @-w: Mg.Rows -> @+m: St.M -> @-j: Ch.Job -> @-Q: (Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data) -> @u: J.JobIs<c, w, m, j, Q> -> @ok: St.Ok<c, w, m> -> J.Res<c, w, m, Ch.Job.run(p, j), Q>

def then(-c: St.Ctx, -p: Nat, ih: Ih(c, p), -w: Mg.Rows, -m: St.M, -j: Ch.Job, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, s: J.Stepped<c, w, m, j, Q>) -> J.Res<c, w, m, Ch.Job.run(p, j), Q>:
  match s:
    case J.Stepped{w2, +m2, ok, la, u}:
      J.res_from(c, w, m, w2, m2, la, Ch.Job.run(p, j), Q, ih(w2, m2, j, Q, u, ok))

# a type is asked: T0 of the soft facts s
def ask_type(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +t: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, px: B.CxIs(c, w, cx, cs, xs), pt: St.Is(c, w, t, T0), cv: Su.Covers(T0, xs), so: St.May<m, J.Soft<c, cs, J.At(T0, xs), Bk.Term.Rfl{}>>
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, t}), Le.Typed1(c, cs, J.At(T0, xs))>:
  ih(w, m, Ch.Job.infer{St.st(m), cx, t}, Le.Typed1(c, cs, J.At(T0, xs)), J.JobIs.infer{cx, t, cs, xs, T0, {==}, px, pt, cv, so, w2 => m2 => t2 => e2 => la => p => p}, ok)

def ask_check(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, a: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y>
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, y}), Ag.Fine(J.Holds(c, cs, J.At(T0, xs), Y))>:
  ih(w, m, Ch.Job.check{St.st(m), cx, t, y}, Ag.Fine(J.Holds(c, cs, J.At(T0, xs), Y)), J.JobIs.check{cx, t, y, cs, xs, T0, Y, {==}, a, w2 => m2 => t2 => e2 => la => p => p}, ok)

# a term alone
def only(-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term, -Y: Bk.Term, s: J.Soft<c, cs, X0, Y>) -> J.Soft<c, cs, X0, Bk.Term.Rfl{}>:
  match s:
    case J.Soft{g, x, _}:
      J.Soft{g, x, {==}}

def call_f(+c: St.Ctx, +cs: FT.Cells(), -q: Bk.Quan, +F: Bk.Term, +V: Bk.Term, -Y: Bk.Term, s: J.Soft<c, cs, Bk.Term.App{q, F, V}, Y>) -> J.Soft<c, cs, F, Bk.Term.Rfl{}>:
  match s:
    case J.Soft{g, x, _}:
      J.Soft{g, K.and.l(Mg.Term.below(F, FT.Cells.len(cs)), Mg.Term.below(V, FT.Cells.len(cs)), x), {==}}

def let_v(+c: St.Ctx, +cs: FT.Cells(), -q: Bk.Quan, +V: Bk.Term, +F: Bk.Term, -Y: Bk.Term, s: J.Soft<c, cs, Bk.Term.Let{q, V, F}, Y>) -> J.Soft<c, cs, V, Bk.Term.Rfl{}>:
  match s:
    case J.Soft{g, x, _}:
      J.Soft{g, K.and.l(Mg.Term.below(V, FT.Cells.len(cs)), Mg.Term.below(F, FT.Cells.len(cs)), x), {==}}

def rwt_r(+c: St.Ctx, +cs: FT.Cells(), +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, -Y: Bk.Term, s: J.Soft<c, cs, Bk.Term.Rwt{R0, P0, F}, Y>) -> J.Soft<c, cs, R0, Bk.Term.Rfl{}>:
  match s:
    case J.Soft{g, x, _}:
      J.Soft{g, K.and.l(Mg.Term.below(R0, FT.Cells.len(cs)), Bool.and(Mg.Term.below(P0, FT.Cells.len(cs)), Mg.Term.below(F, FT.Cells.len(cs))), x), {==}}

def eql_t(+c: St.Ctx, +cs: FT.Cells(), +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, s: J.Soft<c, cs, Bk.Term.Eql{A, D, V}, Bk.Term.Rfl{}>) -> J.Soft<c, cs, V, Th.Term.T1()>:
  match s:
    case J.Soft{g, x, _}:
      J.Soft{g, Rw.eql_t(FT.Cells.len(cs), A, D, V, x), {==}}

def arg_x(-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term, -F: Bk.Term, -q: Bk.Quan, -D: Bk.Term, -K0: Bk.Term, s: Ca.Argd(c, cs, X0, F, q, D, K0)) -> J.Soft<c, cs, X0, D>:
  match s:
    case Su.Both{x, _}:
      x

# the motive P0 under its two variables
def mot_soft(+c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +A: Bk.Term, +D: Bk.Term, +V: Bk.Term, +H: Bk.Term, -Y: Bk.Term, s: J.Motived<c, cs, R0, Ev.Term.subst(P0, xs, 2n), F, A, D, V, H, Y>) ->
  J.Soft<c, Con{FT.Cell{Fr.Term.free(1n+FT.Cells.len(cs)), H}, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), V}, cs}}, J.At(P0, Con{Fr.Term.free(1n+FT.Cells.len(cs)), Con{Fr.Term.free(FT.Cells.len(cs)), xs}}), Th.Term.T1()>:
  match s:
    case J.Motived{J.Soft{g, x, _}, ba, _, +bt, eh, _}:
      P.soft_bind(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), V}, cs}, Con{Fr.Term.free(FT.Cells.len(cs)), xs}, H, P0, Th.Term.T1(), FT.good_free(St.Ctx.ds(c), cs, FT.Cells.len(cs), {==}, V, bt, g),
        (%Equal.sym(Bk.Term, H, Bk.Term.Eql{A, Fr.Term.free(FT.Cells.len(cs)), V}, eh) : FT.Below(1n+FT.Cells.len(cs), _);
          K.and.i(Mg.Term.below(A, 1n+FT.Cells.len(cs)), Bool.and(Mg.Term.below(Fr.Term.free(FT.Cells.len(cs)), 1n+FT.Cells.len(cs)), Mg.Term.below(V, 1n+FT.Cells.len(cs))), FT.below_more(FT.Cells.len(cs), A, ba),
            K.and.i(Mg.Term.below(Fr.Term.free(FT.Cells.len(cs)), 1n+FT.Cells.len(cs)), Mg.Term.below(V, 1n+FT.Cells.len(cs)), Fr.below_free(FT.Cells.len(cs)), FT.below_more(FT.Cells.len(cs), V, bt)))),
        (%Equal.sym(Bk.Term, Ev.Term.subst(P0, Con{Fr.Term.free(FT.Cells.len(cs)), xs}, 1n), Ev.Term.subst(Ev.Term.subst(P0, xs, 2n), [Fr.Term.free(FT.Cells.len(cs))], 1n), Sb.subst_inst.at(P0, xs, Fr.Term.free(FT.Cells.len(cs)), 1n)) : FT.Below(1n+FT.Cells.len(cs), _);
          Fr.below_subst(Ev.Term.subst(P0, xs, 2n), [Fr.Term.free(FT.Cells.len(cs))], 1n+FT.Cells.len(cs), 1n,
            FT.below_more(FT.Cells.len(cs), Ev.Term.subst(P0, xs, 2n), K.and.l(Mg.Term.below(Ev.Term.subst(P0, xs, 2n), FT.Cells.len(cs)), Mg.Term.below(F, FT.Cells.len(cs)), K.and.r(Mg.Term.below(R0, FT.Cells.len(cs)), Bool.and(Mg.Term.below(Ev.Term.subst(P0, xs, 2n), FT.Cells.len(cs)), Mg.Term.below(F, FT.Cells.len(cs))), x))),
            K.and.i(Mg.Term.below(Fr.Term.free(FT.Cells.len(cs)), 1n+FT.Cells.len(cs)), True{}, Fr.below_free(FT.Cells.len(cs)), {==}))), {==})

def do_infer(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +t: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +px: B.CxIs(c, w, cx, cs, xs), +pt: St.Is(c, w, t, T0), +cv: Su.Covers(T0, xs), +so: St.May<m, J.Soft<c, cs, J.At(T0, xs), Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, J.At(T0, xs), Q)
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Infer.of(S.St.tick(St.st(m)), cx, t)), Q>:
  then(c, p, ih1, w, m, Ch.Infer.of(S.St.tick(St.st(m)), cx, t), Q, In.step(c, ba, w, m, ok, cx, cs, xs, Q, t, T0, pt, P.ToInfer{px, cv, so, back}))

def do_check(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, +p0: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y>, back: J.Fin(w, m, J.Holds(c, cs, J.At(T0, xs), Y), Q)
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Check.of(S.St.tick(St.st(m)), cx, t, y)), Q>:
  match p0:
    case J.Asks{px, pt, cv, py, so}:
      then(c, p, ih1, w, m, Ch.Check.of(S.St.tick(St.st(m)), cx, t, y), Q, Go.step(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, t, T0, pt, P.ToCheck{px, cv, py, so, back}))

def do_any(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, +p0: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y>, back: J.Fin(w, m, J.Holds(c, cs, J.At(T0, xs), Y), Q)
) -> J.Res<c, w, m, Ch.Any.next(Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, t}), Ch.Cx.l(cx), y), Q>:
  match p0:
    case J.Asks{+px, pt, cv, py, +so}:
      Nx.any_next(c, hc, ba, w, m, cx, y, cs, xs, J.At(T0, xs), Y, Q, Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, t}),
        ask_type(c, hc, ba, p, ih1, w, m, ok, cx, t, cs, xs, T0, px, pt, cv, B.may_map(m, J.Soft<c, cs, J.At(T0, xs), Y>, J.Soft<c, cs, J.At(T0, xs), Bk.Term.Rfl{}>, s => only(c, cs, J.At(T0, xs), Y, s), so)),
        Nx.AnyIs{px, py, B.may_map(m, J.Soft<c, cs, J.At(T0, xs), Y>, FT.Below(FT.Cells.len(cs), Y), s => Rw.soft_y(c, cs, J.At(T0, xs), Y, s), so), back})

def do_both(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), ih2: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, +cx2: Ch.Cx, +t2: U32, +y2: Ch.Ex, +cs2: FT.Cells(), +xs2: List<&2, Bk.Term>, +T2: Bk.Term, +Y2: Bk.Term, +p0: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y>, +p2: J.Asks<c, w, m, cx2, t2, y2, cs2, xs2, T2, Y2>, back: J.Fin(w, m, Su.Both<J.Holds(c, cs, J.At(T0, xs), Y), J.Holds(c, cs2, J.At(T2, xs2), Y2)>, Q)
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Both.next(Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, y}), cx2, t2, y2)), Q>:
  then(c, p, ih2, w, m, Ch.Both.next(Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, y}), cx2, t2, y2), Q, Nx.both_next(c, w, m, J.Holds(c, cs, J.At(T0, xs), Y), Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, y}), ask_check(c, hc, ba, p, ih1, w, m, ok, cx, t, y, cs, xs, T0, Y, p0), Q, cx2, t2, y2, cs2, xs2, T2, Y2, p2, back))

def do_one(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +r: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, +p0: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y>, back: J.Back(w, m, J.Holds(c, cs, J.At(T0, xs), Y), Q, r, Nil{})
) -> J.Res<c, w, m, Ch.Give.of(Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, y}), r, Nil{}), Q>:
  Nx.give(c, w, m, J.Holds(c, cs, J.At(T0, xs), Y), Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, y}), ask_check(c, hc, ba, p, ih1, w, m, ok, cx, t, y, cs, xs, T0, Y, p0), Q, r, Nil{}, back)

def do_give(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +t: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, +cx2: Ch.Cx, +t2: U32, +y2: Ch.Ex, +cs2: FT.Cells(), +xs2: List<&2, Bk.Term>, +T2: Bk.Term, +Y2: Bk.Term, +r: U32, +e: List<&2, U32>, +p0: J.Asks<c, w, m, cx, t, y, cs, xs, T0, Y>, +p2: J.Asks<c, w, m, cx2, t2, y2, cs2, xs2, T2, Y2>, back: J.Back(w, m, Su.Both<J.Holds(c, cs, J.At(T0, xs), Y), J.Holds(c, cs2, J.At(T2, xs2), Y2)>, Q, r, e)
) -> J.Res<c, w, m, Ch.Give.of(Ch.Job.run(p, Ch.Job.both{St.st(m), cx, t, y, cx2, t2, y2}), r, e), Q>:
  Nx.give(c, w, m, Su.Both<J.Holds(c, cs, J.At(T0, xs), Y), J.Holds(c, cs2, J.At(T2, xs2), Y2)>, Ch.Job.run(p, Ch.Job.both{St.st(m), cx, t, y, cx2, t2, y2}), ih1(w, m, Ch.Job.both{St.st(m), cx, t, y, cx2, t2, y2}, Ag.Fine(Su.Both<J.Holds(c, cs, J.At(T0, xs), Y), J.Holds(c, cs2, J.At(T2, xs2), Y2)>), J.JobIs.both{cx, t, y, cs, xs, T0, Y, cx2, t2, y2, cs2, xs2, T2, Y2, {==}, p0, p2, w2 => m2 => t3 => e3 => la => p => p}, ok), Q, r, e, back)

def do_eql(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), ih2: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +a: U32, +b: U32, +t: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +A: Bk.Term, +D: Bk.Term, +T0: Bk.Term, +px: B.CxIs(c, w, cx, cs, xs), +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, D), +pt: St.Is(c, w, t, T0), +cv: Su.Covers(Bk.Term.Eql{A, D, T0}, xs), +so: St.May<m, J.Soft<c, cs, J.At(Bk.Term.Eql{A, D, T0}, xs), Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, J.At(Bk.Term.Eql{A, D, T0}, xs), Q)
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Eql.next(Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, Ch.Ex.of(S.T1())}), cx, a, b, t)), Q>:
  then(c, p, ih2, w, m, Ch.Eql.next(Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, Ch.Ex.of(S.T1())}), cx, a, b, t), Q, Rw.eql_next(c, ba, w, m, cx, a, b, t, cs, xs, A, D, T0, Q, Ch.Job.run(p, Ch.Job.check{St.st(m), cx, t, Ch.Ex.of(S.T1())}),
    ask_check(c, hc, ba, p, ih1, w, m, ok, cx, t, Ch.Ex.of(S.T1()), cs, xs, T0, Th.Term.T1(), J.Asks{px, pt, Fr.most_r(Mg.Most(Mg.Term.loose(A), Mg.Term.loose(D)), Mg.Term.loose(T0), P.len(xs), cv), P.ty_t1(c, w, m, ok, ba),
      B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Eql{A, D, T0}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(T0, xs), Th.Term.T1()>, s => eql_t(c, cs, J.At(A, xs), J.At(D, xs), J.At(T0, xs), s), so)}),
    Rw.EqlIs{px, pa, pb, pt, cv, so, back}))

def do_call(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), ih2: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +q: U32, +f: U32, +x: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +F: Bk.Term, +X0: Bk.Term, +hq: B.IsQuan(q), +px: B.CxIs(c, w, cx, cs, xs), +pf: St.Is(c, w, f, F), +pa: St.Is(c, w, x, X0), +cv: Su.Covers(Bk.Term.App{Mg.Quan.of(q), F, X0}, xs), +so: St.May<m, J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, X0}, xs), Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, X0}, xs), Q)
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Call.next(Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, f}), cx, q, x)), Q>:
  then(c, p, ih2, w, m, Ch.Call.next(Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, f}), cx, q, x), Q, Ca.call_next(c, hc, ba, w, m, cx, x, cs, xs, q, F, X0, Q, Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, f}),
    ask_type(c, hc, ba, p, ih1, w, m, ok, cx, f, cs, xs, F, px, pf, Fr.most_l(Mg.Term.loose(F), Mg.Term.loose(X0), P.len(xs), cv), B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, X0}, xs), Bk.Term.Rfl{}>, J.Soft<c, cs, J.At(F, xs), Bk.Term.Rfl{}>, s => call_f(c, cs, Mg.Quan.of(q), J.At(F, xs), J.At(X0, xs), Bk.Term.Rfl{}, s), so)),
    Ca.CallIs{hq, px, pa, cv, so, back}))

def do_arg(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +x: U32, +named: Bool, +d: U32, +k: U32, +e: List<&2, U32>, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +F: Bk.Term, +X0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, +px: B.CxIs(c, w, cx, cs, xs), +pa: St.Is(c, w, x, X0), +cv: Su.Covers(X0, xs), +pd: B.Valued<c, w, d, e, D>, +pk: B.AtIs<c, w, named, k, e, K0>, +so: St.May<m, Su.Both<J.Soft<c, cs, J.At(X0, xs), D>, Su.Both<FT.Below(FT.Cells.len(cs), K0), J.Holds(c, cs, F, Bk.Term.All{q, D, K0})>>>, back: J.FinT(c, w, m, cs, Bk.Term.App{q, F, J.At(X0, xs)}, Q)
) -> J.Res<c, w, m, Ch.Arg.next(Ch.Job.run(p, Ch.Job.check{St.st(m), cx, x, Ch.Ex.ty{d, e}}), cx, x, named, d, k, e), Q>:
  Ag.arg_next(c, hc, ba, w, m, cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, Q, Ch.Job.run(p, Ch.Job.check{St.st(m), cx, x, Ch.Ex.ty{d, e}}),
    ask_check(c, hc, ba, p, ih1, w, m, ok, cx, x, Ch.Ex.ty{d, e}, cs, xs, X0, D, J.Asks{px, pa, cv, pd, B.may_map(m, Ca.Argd(c, cs, J.At(X0, xs), F, q, D, K0), J.Soft<c, cs, J.At(X0, xs), D>, s => arg_x(c, cs, J.At(X0, xs), F, q, D, K0, s), so)}),
    Ag.ArgIs{px, pa, cv, pd, pk, so, back})

def do_let(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), ih2: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +q: U32, +v: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +V: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +ro: {U32.is_lt(Ch.Cx.l(cx), S.LEVELS()) == True{} : Bool}, +px: B.CxIs(c, w, cx, cs, xs), +hq: B.IsQuan(q), +pv: St.Is(c, w, v, V), +pf: St.Is(c, w, f, F), +cv: Su.Covers(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), +py: B.ExIs(c, w, y, Y), +so: St.May<m, J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>>, back: J.Fin(w, m, J.Holds(c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y), Q)
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Let.next(Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, v}), q, cx, v, f, y)), Q>:
  then(c, p, ih2, w, m, Ch.Let.next(Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, v}), q, cx, v, f, y), Q, Le.let_next(c, hc, ba, w, m, cx, v, f, y, cs, xs, q, V, F, Y, Q, Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, v}),
    ask_type(c, hc, ba, p, ih1, w, m, ok, cx, v, cs, xs, V, px, pv, T.bind_a(V, F, P.len(xs), cv), B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>, J.Soft<c, cs, J.At(V, xs), Bk.Term.Rfl{}>, s => let_v(c, cs, Mg.Quan.of(q), J.At(V, xs), Ev.Term.subst(F, xs, 1n), Y, s), so)),
    Le.LetIs{X.room(cx, ro), px, hq, pv, pf, cv, py, so, back}))

def do_rwt(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), ih2: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +r: U32, +p1: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +ro: {U32.is_lt(Ch.Cx.l(cx), S.LEVELS()) == True{} : Bool}, +px: B.CxIs(c, w, cx, cs, xs), +pr: St.Is(c, w, r, R0), +pp: St.Is(c, w, p1, P0), +pf: St.Is(c, w, f, F), +cv: Su.Covers(Bk.Term.Rwt{R0, P0, F}, xs), +py: B.ExIs(c, w, y, Y), +so: St.May<m, J.Soft<c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y>>, back: J.Fin(w, m, J.Holds(c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y), Q)
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Rwt.next(Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, r}), cx, r, p1, f, y)), Q>:
  then(c, p, ih2, w, m, Ch.Rwt.next(Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, r}), cx, r, p1, f, y), Q, Rw.rwt_next(c, hc, ba, w, m, cx, ro, r, p1, f, y, cs, xs, R0, P0, F, Y, Q, Ch.Job.run(p, Ch.Job.infer{St.st(m), cx, r}),
    ask_type(c, hc, ba, p, ih1, w, m, ok, cx, r, cs, xs, R0, px, pr, Fr.most_l(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n), P.len(xs), Fr.most_l(Mg.Most(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n)), Mg.Term.loose(F), P.len(xs), cv)), B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y>, J.Soft<c, cs, J.At(R0, xs), Bk.Term.Rfl{}>, s => rwt_r(c, cs, J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), Y, s), so)),
    Rw.RwtIs{px, pr, pp, pf, cv, py, so, back}))

def do_motive(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -p: Nat, ih1: Ih(c, p), ih2: Ih(c, p), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +cx: Ch.Cx, +cx2: Ch.Cx, +p1: U32, +f: U32, +r: U32, +a: U32, +b: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R0: Bk.Term, +P0: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +D: Bk.Term, +T0: Bk.Term, +H: Bk.Term, +px: B.CxIs(c, w, cx, cs, xs), +pr: St.Is(c, w, r, R0), +pp: St.Is(c, w, p1, P0), +pf: St.Is(c, w, f, F), +cv: Su.Covers(Bk.Term.Rwt{R0, P0, F}, xs), +py: B.ExIs(c, w, y, Y), +pa: St.Is(c, w, a, A), +ta: Sl.Tight(A), +pb: St.Is(c, w, b, D), +tb: Sl.Tight(D), +px2: B.CxIs(c, w, cx2, Con{FT.Cell{Fr.Term.free(1n+FT.Cells.len(cs)), H}, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), T0}, cs}}, Con{Fr.Term.free(1n+FT.Cells.len(cs)), Con{Fr.Term.free(FT.Cells.len(cs)), xs}}), +so: St.May<m, J.Motived<c, cs, J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), A, D, T0, H, Y>>, back: J.Fin(w, m, J.Holds(c, cs, J.At(Bk.Term.Rwt{R0, P0, F}, xs), Y), Q)
) -> J.Res<c, w, m, Ch.Job.run(p, Ch.Motive.next(Ch.Job.run(p, Ch.Job.check{St.st(m), cx2, p1, Ch.Ex.of(S.T1())}), cx, p1, f, r, a, b, y)), Q>:
  then(c, p, ih2, w, m, Ch.Motive.next(Ch.Job.run(p, Ch.Job.check{St.st(m), cx2, p1, Ch.Ex.of(S.T1())}), cx, p1, f, r, a, b, y), Q, Mo.mot_next(c, hc, ba, w, m, cx, r, p1, f, a, b, y, cs, xs, R0, P0, F, Y, A, D, T0, H, Q, Ch.Job.run(p, Ch.Job.check{St.st(m), cx2, p1, Ch.Ex.of(S.T1())}),
    ask_check(c, hc, ba, p, ih1, w, m, ok, cx2, p1, Ch.Ex.of(S.T1()), Con{FT.Cell{Fr.Term.free(1n+FT.Cells.len(cs)), H}, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), T0}, cs}}, Con{Fr.Term.free(1n+FT.Cells.len(cs)), Con{Fr.Term.free(FT.Cells.len(cs)), xs}}, P0, Th.Term.T1(),
      J.Asks{px2, pp, Fr.under(2n, Mg.Term.loose(P0), P.len(xs), Fr.most_r(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n), P.len(xs), Fr.most_l(Mg.Most(Mg.Term.loose(R0), Nat.sub(Mg.Term.loose(P0), 2n)), Mg.Term.loose(F), P.len(xs), cv))), P.ty_t1(c, w, m, ok, ba), B.may_map(m, J.Motived<c, cs, J.At(R0, xs), Ev.Term.subst(P0, xs, 2n), J.At(F, xs), A, D, T0, H, Y>, J.Soft<c, Con{FT.Cell{Fr.Term.free(1n+FT.Cells.len(cs)), H}, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), T0}, cs}}, J.At(P0, Con{Fr.Term.free(1n+FT.Cells.len(cs)), Con{Fr.Term.free(FT.Cells.len(cs)), xs}}), Th.Term.T1()>, s => mot_soft(c, cs, xs, J.At(R0, xs), P0, J.At(F, xs), A, D, T0, H, Y, s), so)}),
    Mo.MotIs{px, pr, pp, pf, cv, py, pa, ta, pb, tb, so, back}))

def run(n: Nat, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, -j: Ch.Job, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, u: J.JobIs<c, w, m, j, Q>, +ok: St.Ok<c, w, m>) -> J.Res<c, w, m, Ch.Job.run(n, j), Q>:
  match n u:
    case 0n u:
      halt(c, w, m, ok, j, Q, u)
    case 1n++p J.JobIs.done{+t, +e, ej, q}:
      %Equal.sym(Ch.Job, j, Ch.Job.done{St.st(m), t, e}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      J.Res{w, m, t, e, {==}, ok, Sl.later_refl(w, m), q}
    case 1n++p J.JobIs.infer{+cx, +t, +cs, +xs, +T0, ej, px, pt, cv, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.infer{St.st(m), cx, t}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_infer(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, t, cs, xs, T0, px, pt, cv, so, back)
    case 1n++p J.JobIs.check{+cx, +t, +y, +cs, +xs, +T0, +Y, ej, +p0, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.check{St.st(m), cx, t, y}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_check(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, t, y, cs, xs, T0, Y, p0, back)
    case 1n++p J.JobIs.any{+cx, +t, +y, +cs, +xs, +T0, +Y, ej, +p0, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.any{St.st(m), cx, t, y}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_any(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, t, y, cs, xs, T0, Y, p0, back)
    case 1n++p J.JobIs.both{+cx, +t, +y, +cs, +xs, +T0, +Y, +cx2, +t2, +y2, +cs2, +xs2, +T2, +Y2, ej, +p0, +p2, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.both{St.st(m), cx, t, y, cx2, t2, y2}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_both(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, t, y, cs, xs, T0, Y, cx2, t2, y2, cs2, xs2, T2, Y2, p0, p2, back)
    case 1n++p J.JobIs.one{+cx, +t, +y, +r, +cs, +xs, +T0, +Y, ej, +p0, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.one{St.st(m), cx, t, y, r}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_one(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, t, y, r, cs, xs, T0, Y, p0, back)
    case 1n++p J.JobIs.give{+cx, +t, +y, +cs, +xs, +T0, +Y, +cx2, +t2, +y2, +cs2, +xs2, +T2, +Y2, +r, +e, ej, +p0, +p2, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.give{St.st(m), cx, t, y, cx2, t2, y2, r, e}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_give(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, t, y, cs, xs, T0, Y, cx2, t2, y2, cs2, xs2, T2, Y2, r, e, p0, p2, back)
    case 1n++p J.JobIs.eql{+cx, +a, +b, +t, +cs, +xs, +A, +D, +T0, ej, px, pa, pb, pt, cv, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.eql{St.st(m), cx, a, b, t}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_eql(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, a, b, t, cs, xs, A, D, T0, px, pa, pb, pt, cv, so, back)
    case 1n++p J.JobIs.call{+cx, q, +f, +x, +cs, +xs, +F, +X0, ej, hq, px, pf, pa, cv, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.call{St.st(m), cx, q, f, x}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_call(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, q, f, x, cs, xs, F, X0, hq, px, pf, pa, cv, so, back)
    case 1n++p J.JobIs.arg{+cx, +x, +named, +d, +k, +e, +cs, +xs, q, +F, +X0, +D, +K0, ej, px, pa, cv, pd, pk, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.arg{St.st(m), cx, x, named, d, k, e}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_arg(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, px, pa, cv, pd, pk, so, back)
    case 1n++p J.JobIs.let{+cx, q, +v, +f, +y, +cs, +xs, +V, +F, +Y, ej, ro, px, hq, pv, pf, cv, py, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.let{St.st(m), cx, q, v, f, y}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_let(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, q, v, f, y, cs, xs, V, F, Y, ro, px, hq, pv, pf, cv, py, so, back)
    case 1n++p J.JobIs.rwt{+cx, +r, +p1, +f, +y, +cs, +xs, +R0, +P0, +F, +Y, ej, ro, px, pr, pp, pf, cv, py, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.rwt{St.st(m), cx, r, p1, f, y}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_rwt(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, r, p1, f, y, cs, xs, R0, P0, F, Y, ro, px, pr, pp, pf, cv, py, so, back)
    case 1n++p J.JobIs.motive{+cx, +cx2, +p1, +f, +r, +a, +b, +y, +cs, +xs, +R0, +P0, +F, +Y, +A, +D, +T0, +H, ej, px, pr, pp, pf, cv, py, pa, ta, pb, tb, px2, so, back}:
      %Equal.sym(Ch.Job, j, Ch.Job.motive{St.st(m), cx, cx2, p1, f, r, a, b, y}, ej) : J.Res<c, w, m, Ch.Job.run(1n+p, _), Q>
      do_motive(c, hc, ba, p, w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w2 => m2 => j2 => Q2 => u2 => ok2 => run(p, c, hc, ba, w2, m2, j2, Q2, u2, ok2), w, m, ok, Q, cx, cx2, p1, f, r, a, b, y, cs, xs, R0, P0, F, Y, A, D, T0, H, px, pr, pp, pf, cv, py, pa, ta, pb, tb, px2, so, back)

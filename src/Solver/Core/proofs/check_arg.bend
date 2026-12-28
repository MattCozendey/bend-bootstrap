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
import ../../../Theory/proofs/par.bend as PR
import ./check_sig.bend as Sg
import ./check_let.bend as Le
import ./check_call.bend as Ca
import ../../../Theory/proofs/meta_par.bend as MP
import ./check_value.bend as V
import ./eval_rest.bend as Re
import ./eval_lacks.bend as Ls

# The type of a call
# ==================

# the value x of the argument A in K0
type Arged<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -l: Nat, -K0: Bk.Term, -A: Bk.Term> is Data:
  Arged{
    -w2: Mg.Rows, m2: St.M, x: U32, X0: Bk.Term, er: {r == (St.st(m2), x) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    px: St.Is(c, w2, x, X0), tx: Sl.Tight(X0), so: St.May<m2, Su.Both<FT.Below(l, Ev.Term.inst(K0, X0)), MF.Run<St.Ctx.ds(c), Ev.Term.inst(K0, X0), Ev.Term.inst(K0, A)>>>}

# the argument A has its type D
def Ready(-c: St.Ctx, +cs: FT.Cells(), -A: Bk.Term, -F: Bk.Term, -q: Bk.Quan, -D: Bk.Term, -K0: Bk.Term) -> Data:
  Su.Both<Ca.Argd(c, cs, A, F, q, D, K0), J.Holds(c, cs, A, D)>

def same_run(-c: St.Ctx, +cs: FT.Cells(), +A: Bk.Term, -F: Bk.Term, -q: Bk.Quan, -D: Bk.Term, +K0: Bk.Term, +X0: Bk.Term, s: Ready(c, cs, A, F, q, D, K0), +e: {Ev.Term.inst(K0, X0) == Ev.Term.inst(K0, A) : Bk.Term}) ->
  Su.Both<FT.Below(FT.Cells.len(cs), Ev.Term.inst(K0, X0)), MF.Run<St.Ctx.ds(c), Ev.Term.inst(K0, X0), Ev.Term.inst(K0, A)>>:
  match s:
    case Su.Both{Su.Both{J.Soft{_, x, _}, Su.Both{k, _}}, _}:
      Su.Both{V.low_inst(FT.Cells.len(cs), K0, X0, A, e, k, x), MF.Run.refl{e}}

def ann_step(+c: St.Ctx, +K0: Bk.Term, +A: Bk.Term, +D: Bk.Term) -> MF.Run<St.Ctx.ds(c), Ev.Term.inst(K0, Bk.Term.Ann{A, D}), Ev.Term.inst(K0, A)>:
  MF.Run.step{Ev.Term.inst(K0, A), MP.Step.of(St.Ctx.ds(c), Ev.Term.inst(K0, Bk.Term.Ann{A, D}), Ev.Term.inst(K0, A),
    MP.par_inst(St.Ctx.ds(c), K0, K0, Bk.Term.Ann{A, D}, A, PR.refl(St.Ctx.ds(c), K0), Th.Par.unann{A, D, PR.refl(St.Ctx.ds(c), A), {==}})), MF.Run.refl{{==}}}

def ann_run(+c: St.Ctx, +cs: FT.Cells(), +A: Bk.Term, -F: Bk.Term, -q: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, +X0: Bk.Term, s: Ready(c, cs, A, F, q, D, K0), e: {X0 == Bk.Term.Ann{A, D} : Bk.Term}) ->
  Su.Both<FT.Below(FT.Cells.len(cs), Ev.Term.inst(K0, X0)), MF.Run<St.Ctx.ds(c), Ev.Term.inst(K0, X0), Ev.Term.inst(K0, A)>>:
  match s:
    case Su.Both{Su.Both{J.Soft{_, x, y}, Su.Both{k, _}}, _}:
      %Equal.sym(Bk.Term, X0, Bk.Term.Ann{A, D}, e) : Su.Both<FT.Below(FT.Cells.len(cs), Ev.Term.inst(K0, _)), MF.Run<St.Ctx.ds(c), Ev.Term.inst(K0, _), Ev.Term.inst(K0, A)>>
      Su.Both{V.low_inst(FT.Cells.len(cs), K0, Bk.Term.Ann{A, D}, Bk.Term.Ann{A, D}, {==}, k, K.and.i(Mg.Term.below(A, FT.Cells.len(cs)), Mg.Term.below(D, FT.Cells.len(cs)), x, y)), ann_step(c, K0, A, D)}

def arged_from(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, la: St.Later<w, m, w1, m1>, -r: S.St & U32, -l: Nat, -K0: Bk.Term, -A: Bk.Term, p: Arged<c, w1, m1, r, l, K0, A>
) -> Arged<c, w, m, r, l, K0, A>:
  match p:
    case Arged{w2, m2, x, X0, er, ok, l2, px, tx, so}:
      Arged{w2, m2, x, X0, er, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), px, tx, so}

def ann_eq(-X1: Bk.Term, -A: Bk.Term, -D2: Bk.Term, -D: Bk.Term, -T2: Bk.Term, e: Su.Both<{X1 == A : Bk.Term}, {D2 == D : Bk.Term}>, e2: {T2 == Bk.Term.Ann{X1, D2} : Bk.Term}) -> {T2 == Bk.Term.Ann{A, D} : Bk.Term}:
  match e:
    case Su.Both{e0, e1}:
      %e0 : {T2 == Bk.Term.Ann{_, D} : Bk.Term}
      %e1 : {T2 == Bk.Term.Ann{X1, _} : Bk.Term}
      e2

def arg_made(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +cs: FT.Cells(), +A: Bk.Term, -F: Bk.Term, -q: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, +s: St.May<m, Ready(c, cs, A, F, q, D, K0)>,
  +X1: Bk.Term, +D2: Bk.Term, t1: Sl.Tight(X1), t2: Sl.Tight(D2), e: St.May<m, Su.Both<{X1 == A : Bk.Term}, {D2 == D : Bk.Term}>>, -r: S.St & U32, p: Sl.made(c, w, m, r, Bk.Term.Ann{X1, D2})
) -> Arged<c, w, m, r, FT.Cells.len(cs), K0, A>:
  match p:
    case St.Ran{w2, +m2, +x, +X0, er, ok, +la, px, _, md, e2}:
      Arged{w2, m2, x, X0, er, ok, la, px, Cd.made_tight(X0, Bk.Term.Ann{X1, D2}, md, Re.tight_two(Mg.Term.loose(X1), Mg.Term.loose(D2), t1, t2)),
        B.may_two(m2, Ready(c, cs, A, F, q, D, K0), {X0 == Bk.Term.Ann{A, D} : Bk.Term}, Su.Both<FT.Below(FT.Cells.len(cs), Ev.Term.inst(K0, X0)), MF.Run<St.Ctx.ds(c), Ev.Term.inst(K0, X0), Ev.Term.inst(K0, A)>>,
          s => e => ann_run(c, cs, A, F, q, D, K0, X0, s, e), Sl.may_later(w, m, w2, m2, Ready(c, cs, A, F, q, D, K0), la, s),
          B.may_two(m2, Su.Both<{X1 == A : Bk.Term}, {D2 == D : Bk.Term}>, {X0 == Bk.Term.Ann{X1, D2} : Bk.Term}, {X0 == Bk.Term.Ann{A, D} : Bk.Term}, a => b => ann_eq(X1, A, D2, D, X0, a, b),
            Sl.may_later(w, m, w2, m2, Su.Both<{X1 == A : Bk.Term}, {D2 == D : Bk.Term}>, la, e), e2))}

def arg_ann(
  +c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, -m: St.M, +cs: FT.Cells(), +A: Bk.Term, -F: Bk.Term, -q: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, +s: St.May<m, Ready(c, cs, A, F, q, D, K0)>,
  +x: U32, +X1: Bk.Term, p1: St.Is(c, w, x, X1), +t1: Sl.Tight(X1), +e1: St.May<m, {X1 == A : Bk.Term}>, -r: S.St & U32, p: St.Ran<c, w, m, r, X2 => Sl.Tight(X2), X2 => {X2 == D : Bk.Term}>
) -> Arged<c, w, m, Ch.Arg.ann(r, x), FT.Cells.len(cs), K0, A>:
  match p:
    case St.Ran{w2, +m2, +d, +D2, er, +ok, +la, +p2, _, +t2, +e2}:
      %Equal.sym(S.St & U32, r, (St.st(m2), d), er) : Arged<c, w, m, Ch.Arg.ann(_, x), FT.Cells.len(cs), K0, A>
      arged_from(c, w, m, w2, m2, la, S.Mk.two(St.st(m2), 5, 0, x, d, 0), FT.Cells.len(cs), K0, A,
        arg_made(c, w2, m2, cs, A, F, q, D, K0, Sl.may_later(w, m, w2, m2, Ready(c, cs, A, F, q, D, K0), la, s), X1, D2, t1, t2,
          B.may_two(m2, {X1 == A : Bk.Term}, {D2 == D : Bk.Term}, Su.Both<{X1 == A : Bk.Term}, {D2 == D : Bk.Term}>, a => b => Su.Both{a, b}, Sl.may_later(w, m, w2, m2, {X1 == A : Bk.Term}, la, e1), e2),
          S.Mk.two(St.st(m2), 5, 0, x, d, 0),
          Sl.mk_two(c, w2, m2, ok, 5n, 0, x, d, X1, D2, {==}, {==}, Sl.is_later(c, w, m, w2, m2, la, x, X1, p1), p2, Cd.older(c, hc, x), Cd.older(c, hc, d), {==})))

def arg_if(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cs: FT.Cells(), +A: Bk.Term, -F: Bk.Term, -q: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, +s: St.May<m, Ready(c, cs, A, F, q, D, K0)>,
  +x: U32, +X1: Bk.Term, +p1: St.Is(c, w, x, X1), +t1: Sl.Tight(X1), +e1: St.May<m, {X1 == A : Bk.Term}>, +d: U32, +e: List<&2, U32>, pd: B.Valued<c, w, d, e, D>
) -> Arged<c, w, m, Ch.Arg.if(b0, St.st(m), x, d, e), FT.Cells.len(cs), K0, A>:
  match b0 pd:
    case True{} B.Valued{+T0, +es, pt, pe, cv, eT}:
      arg_ann(c, hc, w, m, cs, A, F, q, D, K0, s, x, X1, p1, t1, e1, E.Inst.of(St.st(m), d, e),
        (%Equal.sym(Bk.Term, D, Ev.Term.subst(T0, es, 0n), eT) : St.Ran<c, w, m, E.Inst.of(St.st(m), d, e), X2 => Sl.Tight(X2), X2 => {X2 == _ : Bk.Term}>; Su.inst(c, w, m, ok, hc, d, e, T0, es, pt, pe, cv)))
    case False{} _:
      Arged{w, m, x, X1, {==}, ok, Sl.later_refl(w, m), p1, t1,
        B.may_two(m, Ready(c, cs, A, F, q, D, K0), {X1 == A : Bk.Term}, Su.Both<FT.Below(FT.Cells.len(cs), Ev.Term.inst(K0, X1)), MF.Run<St.Ctx.ds(c), Ev.Term.inst(K0, X1), Ev.Term.inst(K0, A)>>,
          s => e => same_run(c, cs, A, F, q, D, K0, X1, s, Equal.cong(Bk.Term, Bk.Term, z => Ev.Term.inst(K0, z), X1, A, e)), s, e1)}

def arg_value(
  +c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, -m: St.M, +cs: FT.Cells(), +A: Bk.Term, -F: Bk.Term, -q: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, +s: St.May<m, Ready(c, cs, A, F, q, D, K0)>,
  +d: U32, +e: List<&2, U32>, pd: B.Valued<c, w, d, e, D>, -r: S.St & U32, p: St.Ran<c, w, m, r, X1 => Sl.Tight(X1), X1 => {X1 == A : Bk.Term}>
) -> Arged<c, w, m, Ch.Arg.value(r, d, e), FT.Cells.len(cs), K0, A>:
  match p:
    case St.Ran{w2, +m2, +x, +X1, er, +ok, +la, p1, _, t1, e1}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), er) : Arged<c, w, m, Ch.Arg.value(_, d, e), FT.Cells.len(cs), K0, A>
      arged_from(c, w, m, w2, m2, la, Ch.Arg.if(S.Ref.takes(x), St.st(m2), x, d, e), FT.Cells.len(cs), K0, A,
        arg_if(S.Ref.takes(x), c, hc, w2, m2, ok, cs, A, F, q, D, K0, Sl.may_later(w, m, w2, m2, Ready(c, cs, A, F, q, D, K0), la, s), x, X1, p1, t1, e1, d, e, B.valued_later(c, w, m, w2, m2, la, d, e, D, pd)))

# the call has its type
def app_ty(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +A: Bk.Term, +F: Bk.Term, +q: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, +R0: Bk.Term, s: Ready(c, cs, A, F, q, D, K0),
  p: Su.Both<FT.Below(FT.Cells.len(cs), R0), MF.Run<St.Ctx.ds(c), R0, Ev.Term.inst(K0, A)>>) -> Le.Typ1(c, cs, Bk.Term.App{q, F, A}, R0):
  match s p:
    case Su.Both{Su.Both{_, Su.Both{_, pf}}, pa} Su.Both{b, r}:
      Su.Both{b, R.back(c, so, cs, Bk.Term.App{q, F, A}, R0, Ev.Term.inst(K0, A), r, R.app(c, cs, q, F, A, D, K0, pf, pa))}

def arg_type(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cs: FT.Cells(), +A: Bk.Term, +F: Bk.Term, +q: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, +s: St.May<m, Ready(c, cs, A, F, q, D, K0)>,
  +named: Bool, +k: U32, +e: List<&2, U32>, pk: B.AtIs<c, w, named, k, e, K0>, -r: S.St & U32, p: Arged<c, w, m, r, FT.Cells.len(cs), K0, A>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  back: J.FinT(c, w, m, cs, Bk.Term.App{q, F, A}, Q)
) -> J.Res<c, w, m, Ch.Arg.type(r, k, e), Q>:
  match p:
    case Arged{w2, +m2, +x, +X0, er, ok, +la, px, tx, so}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), er) : J.Res<c, w, m, Ch.Arg.type(_, k, e), Q>
      J.Res{w2, m2, k, Con{x, e}, {==}, ok, la, J.nz_yes(k, Q(w2, m2, k, Con{x, e}), back(w2, m2, k, Con{x, e}, la,
        J.Inferred{Ev.Term.inst(K0, X0), V.at_valued(c, w2, named, k, e, K0, Sg.at_later(c, w, m, w2, m2, la, named, k, e, K0, pk), x, X0, px, tx),
          B.may_two(m2, Ready(c, cs, A, F, q, D, K0), Su.Both<FT.Below(FT.Cells.len(cs), Ev.Term.inst(K0, X0)), MF.Run<St.Ctx.ds(c), Ev.Term.inst(K0, X0), Ev.Term.inst(K0, A)>>, Le.Typ1(c, cs, Bk.Term.App{q, F, A}, Ev.Term.inst(K0, X0)),
            s => p => app_ty(c, P.solid(c, ba), cs, A, F, q, D, K0, Ev.Term.inst(K0, X0), s, p), Sl.may_later(w, m, w2, m2, Ready(c, cs, A, F, q, D, K0), la, s), so)}))}

def res_no(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data) -> J.Res<c, w, m, Ch.Got{St.st(m), 0, Nil{}}, Q>:
  J.Res{w, m, 0, Nil{}, {==}, ok, Sl.later_refl(w, m), J.NZ.no{{==}}}

# the facts of the job
type ArgIs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -x: U32, -named: Bool, -d: U32, -k: U32, -e: List<&2, U32>, +cs: FT.Cells(), -xs: List<&2, Bk.Term>, -q: Bk.Quan, -F: Bk.Term, -X0: Bk.Term, -D: Bk.Term, -K0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  ArgIs{
    px: B.CxIs(c, w, cx, cs, xs), pa: St.Is(c, w, x, X0), cv: Su.Covers(X0, xs), pd: B.Valued<c, w, d, e, D>, pk: B.AtIs<c, w, named, k, e, K0>,
    so: St.May<m, Ca.Argd(c, cs, J.At(X0, xs), F, q, D, K0)>, back: J.FinT(c, w, m, cs, Bk.Term.App{q, F, J.At(X0, xs)}, Q)}

def arg_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +x: U32, +named: Bool, +d: U32, +k: U32, +e: List<&2, U32>, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +F: Bk.Term, +X0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  u: ArgIs<c, w, m, cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, Q>
) -> ArgIs<c, w2, m2, cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, Q>:
  match u:
    case ArgIs{px, pa, cv, pd, pk, so, back}:
      ArgIs{B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), Sl.is_later(c, w, m, w2, m2, la, x, X0, pa), cv, B.valued_later(c, w, m, w2, m2, la, d, e, D, pd), Sg.at_later(c, w, m, w2, m2, la, named, k, e, K0, pk),
        Sl.may_later(w, m, w2, m2, Ca.Argd(c, cs, J.At(X0, xs), F, q, D, K0), la, so), J.fint_later(c, w, m, w2, m2, la, cs, Bk.Term.App{q, F, J.At(X0, xs)}, Q, back)}

def arg_yes(
  named: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +x: U32, +d: U32, +k: U32, +e: List<&2, U32>, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +F: Bk.Term, +X0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +s: St.May<m, Ready(c, cs, J.At(X0, xs), F, q, D, K0)>, u: ArgIs<c, w, m, cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, Q>
) -> J.Res<c, w, m, Ch.Arg.go(Bool.pick(Nat, named, 1n, 2n), St.st(m), cx, x, d, k, e), Q>:
  match named u:
    case True{} ArgIs{px, pa, cv, pd, pk, _, back}:
      arg_type(c, ba, w, m, cs, J.At(X0, xs), F, q, D, K0, s, True{}, k, e, pk, Ch.Arg.value(E.Inst.of(St.st(m), x, Ch.Cx.e(cx)), d, e),
        arg_value(c, hc, w, m, cs, J.At(X0, xs), F, q, D, K0, s, d, e, pd, E.Inst.of(St.st(m), x, Ch.Cx.e(cx)), Su.inst(c, w, m, ok, hc, x, Ch.Cx.e(cx), X0, xs, pa, X.cx_env(c, w, cx, cs, xs, px), cv)), Q, back)
    case False{} ArgIs{px, pa, cv, pd, +pk, _, back}:
      arg_type(c, ba, w, m, cs, J.At(X0, xs), F, q, D, K0, s, False{}, k, e, pk, (St.st(m), S.RFL()),
        Arged{w, m, S.RFL(), Bk.Term.Rfl{}, {==}, ok, Sl.later_refl(w, m), Sl.is_rfl(c, w), {==},
          B.may_map(m, Ready(c, cs, J.At(X0, xs), F, q, D, K0), Su.Both<FT.Below(FT.Cells.len(cs), Ev.Term.inst(K0, Bk.Term.Rfl{})), MF.Run<St.Ctx.ds(c), Ev.Term.inst(K0, Bk.Term.Rfl{}), Ev.Term.inst(K0, J.At(X0, xs))>>,
            s => same_run(c, cs, J.At(X0, xs), F, q, D, K0, Bk.Term.Rfl{}, s, V.at_any(c, w, k, e, K0, pk, Bk.Term.Rfl{}, J.At(X0, xs))), s)}, Q, back)

def arg_some(
  b0: Bool, +named: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +x: U32, +d: U32, +k: U32, +e: List<&2, U32>, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +F: Bk.Term, +X0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  s: St.May<m, Ready(c, cs, J.At(X0, xs), F, q, D, K0)>, u: ArgIs<c, w, m, cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, Q>
) -> J.Res<c, w, m, Ch.Arg.go(Bool.pick(Nat, b0, 0n, Bool.pick(Nat, named, 1n, 2n)), St.st(m), cx, x, d, k, e), Q>:
  match b0:
    case True{}:
      res_no(c, w, m, ok, Q)
    case False{}:
      arg_yes(named, c, hc, ba, w, m, ok, cx, x, d, k, e, cs, xs, q, F, X0, D, K0, Q, s, u)

def Fine(-P: Data) -> Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data:
  w => m => t => e => St.May<m, P>

def arg_got(
  +t: U32, +named: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +x: U32, +d: U32, +k: U32, +e: List<&2, U32>, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +F: Bk.Term, +X0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  p: J.NZ<t, St.May<m, J.Holds(c, cs, J.At(X0, xs), D)>>, u: ArgIs<c, w, m, cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, Q>
) -> J.Res<c, w, m, Ch.Arg.go(Bool.pick(Nat, U32.is_zero(t), 0n, Bool.pick(Nat, named, 1n, 2n)), St.st(m), cx, x, d, k, e), Q>:
  match p u:
    case J.NZ.no{h} _:
      %Equal.sym(U32, t, 0, h) : J.Res<c, w, m, Ch.Arg.go(Bool.pick(Nat, U32.is_zero(_), 0n, Bool.pick(Nat, named, 1n, 2n)), St.st(m), cx, x, d, k, e), Q>
      res_no(c, w, m, ok, Q)
    case J.NZ.yes{h} ArgIs{px, pa, cv, pd, pk, +so, back}:
      arg_some(U32.is_zero(t), named, c, hc, ba, w, m, ok, cx, x, d, k, e, cs, xs, q, F, X0, D, K0, Q,
        B.may_two(m, Ca.Argd(c, cs, J.At(X0, xs), F, q, D, K0), J.Holds(c, cs, J.At(X0, xs), D), Ready(c, cs, J.At(X0, xs), F, q, D, K0), a => b => Su.Both{a, b}, so, h), ArgIs{px, pa, cv, pd, pk, so, back})

# the value is needed only when the index 0 may be in the type k
def at_lacks(b: Bool, -L: Bool, h: Ls.Imp(b, L)) -> {Bool.or(Bool.not(b), L) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def arg_of(
  +t: U32, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +x: U32, +d: U32, +k: U32, +e: List<&2, U32>, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +F: Bk.Term, +X0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  p: J.NZ<t, St.May<m, J.Holds(c, cs, J.At(X0, xs), D)>>, px: B.CxIs(c, w, cx, cs, xs), pa: St.Is(c, w, x, X0), cv: Su.Covers(X0, xs), pd: B.Valued<c, w, d, e, D>,
  so: St.May<m, Ca.Argd(c, cs, J.At(X0, xs), F, q, D, K0)>, back: J.FinT(c, w, m, cs, Bk.Term.App{q, F, J.At(X0, xs)}, Q),
  +P: Bk.Term, es: List<&2, Bk.Term>, pp: St.Is(c, w, k, P), pe: Su.Env(c, w, e, es), cp: B.Covers1(P, es), eK: {K0 == Ev.Term.subst(P, es, 1n) : Bk.Term},
  o: Ls.Of<m, P, E.Lacks.of(St.st(m), k)>
) -> J.Res<c, w, m, Ch.Arg.lacks(E.Lacks.of(St.st(m), k), t, cx, x, d, k, e), Q>:
  match o:
    case Ls.Of{+b, eo, h}:
      %Equal.sym(S.St & Bool, E.Lacks.of(St.st(m), k), (St.st(m), b), eo) : J.Res<c, w, m, Ch.Arg.lacks(_, t, cx, x, d, k, e), Q>
      arg_got(t, Bool.not(b), c, hc, ba, w, m, ok, cx, x, d, k, e, cs, xs, q, F, X0, D, K0, Q, p,
        ArgIs{px, pa, cv, pd, B.AtIs{P, es, pp, pe, cp, at_lacks(b, Mg.Term.lacks(P, 0n), h), eK}, so, back})

def arg_at(
  +t: U32, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +x: U32, +d: U32, +k: U32, +e: List<&2, U32>, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +F: Bk.Term, +X0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  p: J.NZ<t, St.May<m, J.Holds(c, cs, J.At(X0, xs), D)>>, u: ArgIs<c, w, m, cx, x, True{}, d, k, e, cs, xs, q, F, X0, D, K0, Q>
) -> J.Res<c, w, m, Ch.Arg.lacks(E.Lacks.of(St.st(m), k), t, cx, x, d, k, e), Q>:
  match u:
    case ArgIs{px, pa, cv, pd, B.AtIs{+P, es, +pp, pe, cp, _, eK}, so, back}:
      arg_of(t, c, hc, ba, w, m, ok, cx, x, d, k, e, cs, xs, q, F, X0, D, K0, Q, p, px, pa, cv, pd, so, back, P, es, pp, pe, cp, eK, Ls.of_is(c, w, m, ok, k, P, pp))

def arg_named(
  +t: U32, named: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +x: U32, +d: U32, +k: U32, +e: List<&2, U32>, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +F: Bk.Term, +X0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  p: J.NZ<t, St.May<m, J.Holds(c, cs, J.At(X0, xs), D)>>, u: ArgIs<c, w, m, cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, Q>
) -> J.Res<c, w, m, Ch.Arg.named(named, St.st(m), t, cx, x, d, k, e), Q>:
  match named:
    case True{}:
      arg_at(t, c, hc, ba, w, m, ok, cx, x, d, k, e, cs, xs, q, F, X0, D, K0, Q, p, u)
    case False{}:
      arg_got(t, False{}, c, hc, ba, w, m, ok, cx, x, d, k, e, cs, xs, q, F, X0, D, K0, Q, p, u)

def arg_next(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +x: U32, +named: Bool, +d: U32, +k: U32, +e: List<&2, U32>, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +F: Bk.Term, +X0: Bk.Term, +D: Bk.Term, +K0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -g: Ch.Got, p: J.Res<c, w, m, g, Fine(J.Holds(c, cs, J.At(X0, xs), D))>, u: ArgIs<c, w, m, cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, Q>
) -> J.Res<c, w, m, Ch.Arg.next(g, cx, x, named, d, k, e), Q>:
  match p:
    case J.Res{w2, +m2, +t, +e2, eg, +ok, +la, p}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e2}, eg) : J.Res<c, w, m, Ch.Arg.next(_, cx, x, named, d, k, e), Q>
      J.res_from(c, w, m, w2, m2, la, Ch.Arg.named(named, St.st(m2), t, cx, x, d, k, e), Q,
        arg_named(t, named, c, hc, ba, w2, m2, ok, cx, x, d, k, e, cs, xs, q, F, X0, D, K0, Q, p, arg_later(c, w, m, w2, m2, la, cx, x, named, d, k, e, cs, xs, q, F, X0, D, K0, Q, u)))

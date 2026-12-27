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
import ./check_match.bend as Ma
import ./check_real.bend as Rl
import ./check_sig.bend as Sg
import ./check_infer.bend as In
import ./check_rwt.bend as Rw
import ./check_elim.bend as Em
import ./check_suc.bend as Sc
import ./kind_way.bend as KW

# A check: one step
# =================

def to_ck(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -y: Ch.Ex, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -T0: Bk.Term, -T1: Bk.Term, e: {T0 == T1 : Bk.Term}, -Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>) -> P.ToCheck<c, w, m, cx, y, cs, xs, T1, Y, Q>:
  %e : P.ToCheck<c, w, m, cx, y, cs, xs, _, Y, Q>
  u

# the type of t is asked, and then whether it fits
def any(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.any{St.st(m), cx, t, y}, Q>:
  match u:
    case P.ToCheck{px, cv, py, so, back}:
      J.step(c, w, m, ok, Ch.Job.any{St.st(m), cx, t, y}, Q, J.JobIs.any{cx, t, y, cs, xs, T0, Y, {==}, J.Asks{px, pt, cv, py, so}, back})

def any_row(
  -k: Nat, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>, v: P.AnyRow<m, t>,
  h: @n: U32 -> @a: U32 -> @b: U32 -> @d: U32 -> {Ch.Job.any{St.st(m), cx, t, y} == Ch.Check.row(k, S.View{St.st(m), n, a, b, d}, cx, t, y) : Ch.Job}
) -> J.Stepped<c, w, m, Ch.Check.row(k, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match v:
    case P.AnyRow{n, a, b, d, ev}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(k, _, cx, t, y), Q>
      %h(n, a, b, d) : J.Stepped<c, w, m, _, Q>
      any(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u)

# a label
# -------

def lab_is(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +nm: Mg.Name, +Y: Bk.Term, p: Wt.Labeled<St.Ctx.ds(c), Y, nm>) -> J.Holds(c, cs, Bk.Term.Lab{nm}, Y):
  match p:
    case Wt.Labeled{+ks, r, h}:
      R.back(c, so, cs, Bk.Term.Lab{nm}, Y, Bk.Term.Enu{ks}, r, R.lab(c, cs, nm, ks, h))

def lab(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, -ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +j: U32,
  u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), j)}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.is(Ch.Has.label(Ch.Got.want(St.st(m), y), j)), Q>:
  match u:
    case P.ToCheck{px, cv, py, so, back}:
      P.answered(c, w, m, Ch.Has.label(Ch.Got.want(St.st(m), y), j), Wt.Labeled<St.Ctx.ds(c), Y, Mg.Names.get(St.Ctx.N(c), j)>, Wt.has_want(c, w, m, Ch.Got.want(St.st(m), y), Y, j, Wt.want(c, w, m, ok, hc, ba, y, Y, py)), Q,
        w2 => m2 => t => e => la => p => back(w2, m2, t, e, la, B.may_map(m2, Wt.Labeled<St.Ctx.ds(c), Y, Mg.Names.get(St.Ctx.N(c), j)>, J.Holds(c, cs, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), j)}, Y), p => lab_is(c, P.solid(c, ba), cs, Mg.Names.get(St.Ctx.N(c), j), Y, p), p)))

def efq(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Efq{}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Efq.fun(Ch.Fun.of(St.st(m), y)), Q>:
  match u:
    case P.ToCheck{px, cv, +py, so, back}:
      Ma.efq(c, hc, ba, w, m, cx, cs, xs, Q, Ch.Fun.of(St.st(m), y), Ma.funned(c, ba, w, m, cx, y, cs, xs, Bk.Term.Efq{}, Y, Q, Ch.Fun.of(St.st(m), y), T.fun_of(c, w, m, ok, hc, ba, y, Y, py), P.ToCheck{px, cv, py, so, back}))

def rfl(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Rfl{}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Rfl.eql(Ch.Eql.of(Ch.Got.want(St.st(m), y)), Ch.Cx.l(cx)), Q>:
  match u:
    case P.ToCheck{px, cv, +py, so, back}:
      Rw.rfl(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, Ch.Eql.of(Ch.Got.want(St.st(m), y)), Wt.eql_want(c, w, m, Ch.Got.want(St.st(m), y), Y, Wt.want(c, w, m, ok, hc, ba, y, Y, py)), P.ToCheck{px, cv, py, so, back})

def prj(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +a: U32, +V: Bk.Term, pa: St.Is(c, w, a, V), u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Prj{V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Prj.fun(Ch.Fun.of(St.st(m), y), cx, a), Q>:
  match u:
    case P.ToCheck{px, cv, +py, so, back}:
      Ma.prj(c, hc, ba, w, m, cx, cs, xs, Q, a, V, pa, Ch.Fun.of(St.st(m), y), Ma.funned(c, ba, w, m, cx, y, cs, xs, Bk.Term.Prj{V}, Y, Q, Ch.Fun.of(St.st(m), y), T.fun_of(c, w, m, ok, hc, ba, y, Y, py), P.ToCheck{px, cv, py, so, back}))

def mat(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +j: U32, +hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, +a: U32, +b: U32, +V: Bk.Term, +D: Bk.Term, pa: St.Is(c, w, a, V), pb: St.Is(c, w, b, D), u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Mat{Ma.Nm(c, j), V, D}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Mat.fun(Ch.Fun.of(St.st(m), y), j, cx, a, b), Q>:
  match u:
    case P.ToCheck{px, cv, +py, so, back}:
      Ma.mat(c, hc, ba, w, m, cx, cs, xs, Q, j, hj, a, b, V, D, pa, pb, Ch.Fun.of(St.st(m), y), Ma.funned(c, ba, w, m, cx, y, cs, xs, Bk.Term.Mat{Ma.Nm(c, j), V, D}, Y, Q, Ch.Fun.of(St.st(m), y), T.fun_of(c, w, m, ok, hc, ba, y, Y, py), P.ToCheck{px, cv, py, so, back}))

def lam(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +ro: X.Room(cx), +q: U32, +hq: B.IsQuan(q), +a: U32, +V: Bk.Term, pa: St.Is(c, w, a, V), u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Lam{Mg.Quan.of(q), V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Lam.fun(Ch.Fun.of(St.st(m), y), q, cx, a), Q>:
  match u:
    case P.ToCheck{px, cv, +py, so, back}:
      Lm.lam(c, hc, ba, w, m, cx, ro, y, cs, xs, Y, Q, q, hq, a, V, pa, Ch.Fun.of(St.st(m), y), T.fun_of(c, w, m, ok, hc, ba, y, Y, py), P.ToCheck{px, cv, py, so, back})

def sig(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +ro: X.Room(cx), +q: U32, +hq: B.IsQuan(q), +a: U32, +b: U32, +V: Bk.Term, +D: Bk.Term, pa: St.Is(c, w, a, V), pb: St.Is(c, w, b, D), u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Sig{Mg.Quan.of(q), V, D}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Sig.kind.got(Ch.Got.want(St.st(m), y), q, cx, a, b), Q>:
  match u:
    case P.ToCheck{px, cv, +py, so, back}:
      Sg.sig(c, hc, ba, w, m, cx, ro, y, cs, xs, Y, Q, q, hq, a, b, V, D, pa, pb, Ch.Got.want(St.st(m), y), Wt.want(c, w, m, ok, hc, ba, y, Y, py), P.ToCheck{px, cv, py, so, back})

def tup(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +a: U32, +b: U32, +V: Bk.Term, +D: Bk.Term, pa: St.Is(c, w, a, V), pb: St.Is(c, w, b, D), u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Tup{Mg.Quan.of(q), V, D}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Tup.sig(Ch.Sig.of(Ch.Got.want(St.st(m), y)), q, cx, a, b), Q>:
  match u:
    case P.ToCheck{px, cv, +py, so, back}:
      Sg.tup(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, q, hq, a, b, V, D, pa, pb, Ch.Sig.of(Ch.Got.want(St.st(m), y)), Wt.sig_want(c, w, m, Ch.Got.want(St.st(m), y), Y, Wt.want(c, w, m, ok, hc, ba, y, Y, py)), P.ToCheck{px, cv, py, so, back})

def suc(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +n: U32, +b: U32, +V: Bk.Term, hn: {Mg.Row.b.ok(14n, n, V) == True{} : Bool}, pb: St.Is(c, w, b, V), u: P.ToCheck<c, w, m, cx, y, cs, xs, Mg.Made1(St.Ctx.N(c), 14n, 0, n, V), Y, Q>
) -> J.Stepped<c, w, m, Ch.Suc.got(Ch.Got.want(St.st(m), y), cx, n, b), Q>:
  match u:
    case P.ToCheck{px, cv, +py, so, back}:
      Sc.suc(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, n, b, V, hn, pb, Ch.Got.want(St.st(m), y), Wt.want(c, w, m, ok, hc, ba, y, Y, py), P.ToCheck{px, cv, py, so, back})

def lett(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, ro: X.Roomy(cx), +q: U32, +hq: B.IsQuan(q), +a: U32, +b: U32, +V: Bk.Term, +D: Bk.Term, pa: St.Is(c, w, a, V), pb: St.Is(c, w, b, D), u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Let{Mg.Quan.of(q), V, D}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.let{St.st(m), cx, q, a, b, y}, Q>:
  match u:
    case P.ToCheck{px, cv, +py, so, back}:
      J.step(c, w, m, ok, Ch.Job.let{St.st(m), cx, q, a, b, y}, Q, J.JobIs.let{cx, q, a, b, y, cs, xs, V, D, Y, {==}, ro, px, hq, pa, pb, cv, py, so, back})

def rwt(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, ro: X.Roomy(cx), +a: U32, +b: U32, +d: U32, +V: Bk.Term, +D: Bk.Term, +Z: Bk.Term, pa: St.Is(c, w, a, V), pb: St.Is(c, w, b, D), pd: St.Is(c, w, d, Z), u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Rwt{V, D, Z}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.rwt{St.st(m), cx, a, b, d, y}, Q>:
  match u:
    case P.ToCheck{px, cv, +py, so, back}:
      J.step(c, w, m, ok, Ch.Job.rwt{St.st(m), cx, a, b, d, y}, Q, J.JobIs.rwt{cx, a, b, d, y, cs, xs, V, D, Z, Y, {==}, ro, px, pa, pb, pd, cv, py, so, back})

def go_lab(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, v: Mg.View0<St.Ctx.N(c), t, 15n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.is(Ch.Has.label(Ch.Got.want(St.st(m), y), S.Ref.at(t))), Q>:
  match v:
    case Mg.View0{_, eq, cu0}:
      lab(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, S.Ref.at(t), to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), S.Ref.at(t))}, eq, Y, Q, u))

def go_efq(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, v: Mg.View0<St.Ctx.N(c), t, 12n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Efq.fun(Ch.Fun.of(St.st(m), y)), Q>:
  match v:
    case Mg.View0{_, eq, cu0}:
      efq(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Efq{}, eq, Y, Q, u))

def go_rfl(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, v: Mg.View0<St.Ctx.N(c), t, 22n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Rfl.eql(Ch.Eql.of(Ch.Got.want(St.st(m), y)), Ch.Cx.l(cx)), Q>:
  match v:
    case Mg.View0{_, eq, cu0}:
      rfl(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Rfl{}, eq, Y, Q, u))

# a term with a row
# -----------------

def go_let(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row2<c, w, m, t, 6n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(5n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(5n, _, cx, t, y), Q>
      lett(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, ro, S.Quan.of(n), T.quan_is(n), a, b, V, D, pa, pb, to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Let{Mg.Quan.of(S.Quan.of(n)), V, D}, In.quan_eq(n, T0, q => Bk.Term.Let{q, V, D}, eq), Y, Q, u))

def go_rwt(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row3<c, w, m, t, 7n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(8n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row3{+n, +a, +b, +d, +V, +D, +Z, ev, pa, pb, pd, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(8n, _, cx, t, y), Q>
      rwt(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, ro, a, b, d, V, D, Z, pa, pb, pd, to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Rwt{V, D, Z}, eq, Y, Q, u))

def go_lam(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row1<c, w, m, t, 9n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(0n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row1{+n, +a, +b, +d, +V, ev, pa, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(0n, _, cx, t, y), Q>
      lam(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, X.room(cx, ro), S.Quan.of(n), T.quan_is(n), a, V, pa, to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Lam{Mg.Quan.of(S.Quan.of(n)), V}, In.quan_eq(n, T0, q => Bk.Term.Lam{q, V}, eq), Y, Q, u))

def go_prj(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row1<c, w, m, t, 10n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(7n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row1{+n, +a, +b, +d, +V, ev, pa, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(7n, _, cx, t, y), Q>
      prj(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, a, V, pa, to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Prj{V}, eq, Y, Q, u))

def go_mat(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row2b<c, w, m, t, 11n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(1n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row2b{+n, +a, +b, +d, +V, +D, ev, pa, pb, ha, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(1n, _, cx, t, y), Q>
      mat(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, a, ha, b, d, V, D, pa, pb, to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Mat{Ma.Nm(c, a), V, D}, eq, Y, Q, u))

def go_tup(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row2<c, w, m, t, 13n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(3n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(3n, _, cx, t, y), Q>
      tup(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, S.Quan.of(n), T.quan_is(n), a, b, V, D, pa, pb, to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Tup{Mg.Quan.of(S.Quan.of(n)), V, D}, In.quan_eq(n, T0, q => Bk.Term.Tup{q, V, D}, eq), Y, Q, u))

def go_suc(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row1b<c, w, m, t, 14n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(6n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row1b{+n, +a, +b, +d, +V, ev, pb, hn, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(6n, _, cx, t, y), Q>
      suc(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, a, b, V, hn, pb, to_ck(c, w, m, cx, y, cs, xs, T0, Mg.Made1(St.Ctx.N(c), 14n, 0, a, V), eq, Y, Q, u))

def go_sig(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row2<c, w, m, t, 18n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(9n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(9n, _, cx, t, y), Q>
      sig(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, X.room(cx, ro), S.Quan.of(n), T.quan_is(n), a, b, V, D, pa, pb, to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Sig{Mg.Quan.of(S.Quan.of(n)), V, D}, In.quan_eq(n, T0, q => Bk.Term.Sig{q, V, D}, eq), Y, Q, u))

def node_var(-b: U32, h: {Bool.or(S.Ref.is(b, S.K.VAR()), S.Ref.is_free(b)) == True{} : Bool}) -> {Bool.or(S.Ref.is(b, S.K.VAR()), S.Ref.is_free(b)) == True{} : Bool}:
  h

def apl_if(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), +n: U32, +a: U32, +b: U32, +V: Bk.Term, +D: Bk.Term, pa: St.Is(c, w, a, V), pb: St.Is(c, w, b, D), eq: {T0 == Bk.Term.App{Mg.Quan.of(n), V, D} : Bk.Term}, +eb: {S.Ref.is_node(t, b) == b0 : Bool},
  u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Any.if(b0, St.st(m), cx, t, n, a, b, y), Q>:
  match b0:
    case True{}:
      Em.elim(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, S.Quan.of(n), T.quan_is(n), a, V, pa, D, b, pb, node_var(b, K.and.r(S.Ref.is(t, S.K.APL()), Bool.or(S.Ref.is(b, S.K.VAR()), S.Ref.is_free(b)), eb)), to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.App{Mg.Quan.of(S.Quan.of(n)), V, D}, In.quan_eq(n, T0, q => Bk.Term.App{q, V, D}, eq), Y, Q, u))
    case False{}:
      any(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u)

def go_apl(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row2<c, w, m, t, 2n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(2n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(2n, _, cx, t, y), Q>
      apl_if(S.Ref.is_node(t, b), c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, n, a, b, V, D, pa, pb, eq, {==}, u)

# All kinds
# ---------

def go(
  k: Nat, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, +ek: {Mg.Knd(t) == k : Nat}, +pt: St.Is(c, w, t, T0), u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.go(KW.Check.old(k), St.st(m), t, cx, y), Q>:
  match k:
    case 0n:
      J.no(c, w, m, ok, Q)
    case 1n:
      any_row(14n, c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u, P.any_row(m, t), n => a => b => d => {==})
    case 2n:
      go_apl(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, T.row2(c, w, m, ok, t, T0, pt, 2n, ek, {==}), u)
    case 3n:
      any(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u)
    case 4n:
      any_row(14n, c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u, P.any_row(m, t), n => a => b => d => {==})
    case 5n:
      any_row(14n, c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u, P.any_row(m, t), n => a => b => d => {==})
    case 6n:
      go_let(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, T.row2(c, w, m, ok, t, T0, pt, 6n, ek, {==}), u)
    case 7n:
      go_rwt(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, T.row3(c, w, m, ok, t, T0, pt, 7n, ek, {==}), u)
    case 8n:
      any_row(14n, c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u, P.any_row(m, t), n => a => b => d => {==})
    case 9n:
      go_lam(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, T.row1(c, w, m, ok, t, T0, pt, 9n, ek, {==}), u)
    case 10n:
      go_prj(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, T.row1(c, w, m, ok, t, T0, pt, 10n, ek, {==}), u)
    case 11n:
      go_mat(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, T.row2b(c, w, m, ok, t, T0, pt, 11n, ek, {==}), u)
    case 12n:
      go_efq(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, In.view0(c, w, t, T0, pt, 12n, ek, {==}), u)
    case 13n:
      go_tup(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, T.row2(c, w, m, ok, t, T0, pt, 13n, ek, {==}), u)
    case 14n:
      go_suc(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, T.row1b(c, w, m, ok, t, T0, pt, 14n, ek, {==}), u)
    case 15n:
      go_lab(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, In.view0(c, w, t, T0, pt, 15n, ek, {==}), u)
    case 16n:
      any(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u)
    case 17n:
      any_row(14n, c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u, P.any_row(m, t), n => a => b => d => {==})
    case 18n:
      go_sig(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, T.row2(c, w, m, ok, t, T0, pt, 18n, ek, {==}), u)
    case 19n:
      any_row(14n, c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u, P.any_row(m, t), n => a => b => d => {==})
    case 20n:
      any(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u)
    case 21n:
      any_row(14n, c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u, P.any_row(m, t), n => a => b => d => {==})
    case 22n:
      go_rfl(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, In.view0(c, w, t, T0, pt, 22n, ek, {==}), u)
    case 23n:
      any(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u)
    case 24n+j:
      any_row(14n, c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u, P.any_row(m, t), n => a => b => d => {==})

# One step
# --------

# Ch.Check.of, after its step is taken
def Of(r: S.St & Bool, +c: Ch.Cx, t: U32, y: Ch.Ex) -> Ch.Job:
  (s, over) = r
  Ch.Check.if(Bool.or(over, Ch.Cx.is_deep(c)), s, c, t, y)

def of_is(m: St.M, +c: Ch.Cx, t: U32, y: Ch.Ex) -> {Ch.Check.of(St.st(m), c, t, y) == Of(S.St.tick(St.st(m)), c, t, y) : Ch.Job}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, v}:
      {==}

def step_if(
  b: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, -o: Bool, eb: {Bool.or(o, Ch.Cx.is_deep(cx)) == b : Bool}, ro: @h: {b == False{} : Bool} -> X.Roomy(cx),
  +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  +pt: St.Is(c, w, t, T0), u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.if(b, St.st(m), cx, t, y), Q>:
  match b:
    case True{}:
      J.no(c, w, m, ok, Q)
    case False{}:
      %Equal.sym(Nat, Ch.Check.way(S.Ref.kind(t)), KW.Check.old(U32.to_nat(S.Ref.kind(t))), KW.check_way(t)) : J.Stepped<c, w, m, Ch.Check.go(_, St.st(m), t, cx, y), Q>
      go(U32.to_nat(S.Ref.kind(t)), c, hc, ba, w, m, ok, cx, ro({==}), y, cs, xs, Y, Q, t, T0, {==}, pt, u)

def step.at(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  +pt: St.Is(c, w, t, T0), u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>, -r: S.St & Bool, k: Sl.Ticked<c, w, m, r>
) -> J.Stepped<c, w, m, Of(r, cx, t, y), Q>:
  match k:
    case Sl.Ticked{+m2, +b, e, +ok, +la, _}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), e) : J.Stepped<c, w, m, Of(_, cx, t, y), Q>
      J.step_from(c, w, m, w, m2, la, Ch.Check.if(Bool.or(b, Ch.Cx.is_deep(cx)), St.st(m2), cx, t, y), Q,
        step_if(Bool.or(b, Ch.Cx.is_deep(cx)), c, hc, ba, w, m2, ok, cx, b, {==}, h => P.not_deep(b, cx, h), y, cs, xs, Y, Q, t, T0, pt, P.check_later(c, w, m, w, m2, la, cx, y, cs, xs, T0, Y, Q, u)))

def step(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  +pt: St.Is(c, w, t, T0), u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.of(St.st(m), cx, t, y), Q>:
  %Equal.sym(Ch.Job, Ch.Check.of(St.st(m), cx, t, y), Of(S.St.tick(St.st(m)), cx, t, y), of_is(m, cx, t, y)) : J.Stepped<c, w, m, _, Q>
  step.at(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, t, T0, pt, u, S.St.tick(St.st(m)), Sl.tick(c, w, m, ok))

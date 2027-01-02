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
import ./check_match.bend as Ma
import ./check_real.bend as Rl
import ./check_sig.bend as Sg
import ./check_infer.bend as In
import ./check_rwt.bend as Rw
import ./check_elim.bend as Em
import ./check_suc.bend as Sc
import ./kind_way.bend as KW
import ../../../Shared/proofs/split.bend as By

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
    case P.ToCheck{_, _, py, _, back}:
      P.answered(c, w, m, Ch.Has.label(Ch.Got.want(St.st(m), y), j), Wt.Labeled<St.Ctx.ds(c), Y, Mg.Names.get(St.Ctx.N(c), j)>, Wt.has_want(c, w, m, Ch.Got.want(St.st(m), y), Y, j, Wt.want(c, w, m, ok, hc, ba, y, Y, py)), Q,
        w2 => m2 => t => e => la => p => back(w2, m2, t, e, la, B.may_map(m2, Wt.Labeled<St.Ctx.ds(c), Y, Mg.Names.get(St.Ctx.N(c), j)>, J.Holds(c, cs, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), j)}, Y), p => lab_is(c, P.solid(c, ba), cs, Mg.Names.get(St.Ctx.N(c), j), Y, p), p)))

def efq(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Efq{}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Efq.fun(Ch.Fun.of(St.st(m), y)), Q>:
  match u:
    case P.ToCheck{_, _, +py, _, _}:
      Ma.efq(c, hc, ba, w, m, cx, cs, xs, Q, Ch.Fun.of(St.st(m), y), Ma.funned(c, ba, w, m, cx, y, cs, xs, Bk.Term.Efq{}, Y, Q, Ch.Fun.of(St.st(m), y), T.fun_of(c, w, m, ok, hc, ba, y, Y, py), u))

def rfl(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Rfl{}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Rfl.eql(Ch.Eql.of(Ch.Got.want(St.st(m), y)), Ch.Cx.l(cx)), Q>:
  match u:
    case P.ToCheck{_, _, +py, _, _}:
      Rw.rfl(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, Ch.Eql.of(Ch.Got.want(St.st(m), y)), Wt.eql_want(c, w, m, Ch.Got.want(St.st(m), y), Y, Wt.want(c, w, m, ok, hc, ba, y, Y, py)), u)

def go_lab(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, v: Mg.View0<St.Ctx.N(c), t, 15n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.is(Ch.Has.label(Ch.Got.want(St.st(m), y), S.Ref.at(t))), Q>:
  match v:
    case Mg.View0{_, eq, _}:
      lab(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, S.Ref.at(t), to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), S.Ref.at(t))}, eq, Y, Q, u))

def go_efq(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, v: Mg.View0<St.Ctx.N(c), t, 12n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Efq.fun(Ch.Fun.of(St.st(m), y)), Q>:
  match v:
    case Mg.View0{_, eq, _}:
      efq(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Efq{}, eq, Y, Q, u))

def go_rfl(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, v: Mg.View0<St.Ctx.N(c), t, 22n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Rfl.eql(Ch.Eql.of(Ch.Got.want(St.st(m), y)), Ch.Cx.l(cx)), Q>:
  match v:
    case Mg.View0{_, eq, _}:
      rfl(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Rfl{}, eq, Y, Q, u))

# a term with a row
# -----------------

def go_let(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row2<c, w, m, t, 6n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(5n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(5n, _, cx, t, y), Q>
      {\{P.ToCheck: px => cv => +py => so => back => J.step(c, w, m, ok, Ch.Job.let{St.st(m), cx, S.Quan.of(n), a, b, y}, Q, J.JobIs.let{cx, S.Quan.of(n), a, b, y, cs, xs, V, D, Y, {==}, ro, px, T.quan_is(n), pa, pb, cv, py, so, back}); \{}} : @u2: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Let{Mg.Quan.of(S.Quan.of(n)), V, D}, Y, Q> -> J.Stepped<c, w, m, Ch.Job.let{St.st(m), cx, S.Quan.of(n), a, b, y}, Q>}(to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Let{Mg.Quan.of(S.Quan.of(n)), V, D}, In.quan_eq(n, T0, q => Bk.Term.Let{q, V, D}, eq), Y, Q, u))

def go_rwt(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row3<c, w, m, t, 7n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(8n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row3{+n, +a, +b, +d, +V, +D, +Z, ev, pa, pb, pd, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(8n, _, cx, t, y), Q>
      {\{P.ToCheck: px => cv => +py => so => back => J.step(c, w, m, ok, Ch.Job.rwt{St.st(m), cx, a, b, d, y}, Q, J.JobIs.rwt{cx, a, b, d, y, cs, xs, V, D, Z, Y, {==}, ro, px, pa, pb, pd, cv, py, so, back}); \{}} : @u2: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Rwt{V, D, Z}, Y, Q> -> J.Stepped<c, w, m, Ch.Job.rwt{St.st(m), cx, a, b, d, y}, Q>}(to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Rwt{V, D, Z}, eq, Y, Q, u))

def go_lam(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row1<c, w, m, t, 9n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(0n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row1{+n, +a, +b, +d, +V, ev, pa, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(0n, _, cx, t, y), Q>
      {\{P.ToCheck: +w31 => +w32 => +py => +w33 => +w34 => Lm.lam(c, hc, ba, w, m, cx, X.room(cx, ro), y, cs, xs, Y, Q, S.Quan.of(n), T.quan_is(n), a, V, pa, Ch.Fun.of(St.st(m), y), T.fun_of(c, w, m, ok, hc, ba, y, Y, py), P.ToCheck{w31, w32, py, w33, w34}); \{}} : @u2: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Lam{Mg.Quan.of(S.Quan.of(n)), V}, Y, Q> -> J.Stepped<c, w, m, Ch.Lam.fun(Ch.Fun.of(St.st(m), y), S.Quan.of(n), cx, a), Q>}(to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Lam{Mg.Quan.of(S.Quan.of(n)), V}, In.quan_eq(n, T0, q => Bk.Term.Lam{q, V}, eq), Y, Q, u))

def go_prj(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row1<c, w, m, t, 10n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(7n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row1{+n, +a, +b, +d, +V, ev, pa, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(7n, _, cx, t, y), Q>
      {\{P.ToCheck: +w23 => +w24 => +py => +w25 => +w26 => Ma.prj(c, hc, ba, w, m, cx, cs, xs, Q, a, V, pa, Ch.Fun.of(St.st(m), y), Ma.funned(c, ba, w, m, cx, y, cs, xs, Bk.Term.Prj{V}, Y, Q, Ch.Fun.of(St.st(m), y), T.fun_of(c, w, m, ok, hc, ba, y, Y, py), P.ToCheck{w23, w24, py, w25, w26})); \{}} : @u2: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Prj{V}, Y, Q> -> J.Stepped<c, w, m, Ch.Prj.fun(Ch.Fun.of(St.st(m), y), cx, a), Q>}(to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Prj{V}, eq, Y, Q, u))

def go_mat(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row2b<c, w, m, t, 11n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(1n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row2b{+n, +a, +b, +d, +V, +D, ev, pa, pb, ha, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(1n, _, cx, t, y), Q>
      {\{P.ToCheck: +w27 => +w28 => +py => +w29 => +w30 => Ma.mat(c, hc, ba, w, m, cx, cs, xs, Q, a, ha, b, d, V, D, pa, pb, Ch.Fun.of(St.st(m), y), Ma.funned(c, ba, w, m, cx, y, cs, xs, Bk.Term.Mat{Ma.Nm(c, a), V, D}, Y, Q, Ch.Fun.of(St.st(m), y), T.fun_of(c, w, m, ok, hc, ba, y, Y, py), P.ToCheck{w27, w28, py, w29, w30})); \{}} : @u2: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Mat{Ma.Nm(c, a), V, D}, Y, Q> -> J.Stepped<c, w, m, Ch.Mat.fun(Ch.Fun.of(St.st(m), y), a, cx, b, d), Q>}(to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Mat{Ma.Nm(c, a), V, D}, eq, Y, Q, u))

def go_tup(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row2<c, w, m, t, 13n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(3n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(3n, _, cx, t, y), Q>
      {\{P.ToCheck: +w39 => +w40 => +py => +w41 => +w42 => Sg.tup(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, S.Quan.of(n), T.quan_is(n), a, b, V, D, pa, pb, Ch.Sig.of(Ch.Got.want(St.st(m), y)), Wt.sig_want(c, w, m, Ch.Got.want(St.st(m), y), Y, Wt.want(c, w, m, ok, hc, ba, y, Y, py)), P.ToCheck{w39, w40, py, w41, w42}); \{}} : @u2: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Tup{Mg.Quan.of(S.Quan.of(n)), V, D}, Y, Q> -> J.Stepped<c, w, m, Ch.Tup.sig(Ch.Sig.of(Ch.Got.want(St.st(m), y)), S.Quan.of(n), cx, a, b), Q>}(to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Tup{Mg.Quan.of(S.Quan.of(n)), V, D}, In.quan_eq(n, T0, q => Bk.Term.Tup{q, V, D}, eq), Y, Q, u))

def go_suc(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row1b<c, w, m, t, 14n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(6n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row1b{+n, +a, +b, +d, +V, ev, pb, hn, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(6n, _, cx, t, y), Q>
      {\{P.ToCheck: +w43 => +w44 => +py => +w45 => +w46 => Sc.suc(c, hc, ba, w, m, cx, y, cs, xs, Y, Q, a, b, V, hn, pb, Ch.Got.want(St.st(m), y), Wt.want(c, w, m, ok, hc, ba, y, Y, py), P.ToCheck{w43, w44, py, w45, w46}); \{}} : @u2: P.ToCheck<c, w, m, cx, y, cs, xs, Mg.Made1(St.Ctx.N(c), 14n, 0, a, V), Y, Q> -> J.Stepped<c, w, m, Ch.Suc.got(Ch.Got.want(St.st(m), y), cx, a, b), Q>}(to_ck(c, w, m, cx, y, cs, xs, T0, Mg.Made1(St.Ctx.N(c), 14n, 0, a, V), eq, Y, Q, u))

def go_sig(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row2<c, w, m, t, 18n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(9n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(9n, _, cx, t, y), Q>
      {\{P.ToCheck: +w35 => +w36 => +py => +w37 => +w38 => Sg.sig(c, hc, ba, w, m, cx, X.room(cx, ro), y, cs, xs, Y, Q, S.Quan.of(n), T.quan_is(n), a, b, V, D, pa, pb, Ch.Got.want(St.st(m), y), Wt.want(c, w, m, ok, hc, ba, y, Y, py), P.ToCheck{w35, w36, py, w37, w38}); \{}} : @u2: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Sig{Mg.Quan.of(S.Quan.of(n)), V, D}, Y, Q> -> J.Stepped<c, w, m, Ch.Sig.kind.got(Ch.Got.want(St.st(m), y), S.Quan.of(n), cx, a, b), Q>}(to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.Sig{Mg.Quan.of(S.Quan.of(n)), V, D}, In.quan_eq(n, T0, q => Bk.Term.Sig{q, V, D}, eq), Y, Q, u))

def node_var(-b: U32, h: {Bool.or(S.Ref.is(b, S.K.VAR()), S.Ref.is_free(b)) == True{} : Bool}) -> {Bool.or(S.Ref.is(b, S.K.VAR()), S.Ref.is_free(b)) == True{} : Bool}:
  h

def go_apl(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Roomy(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term, pt: St.Is(c, w, t, T0), r: T.Row2<c, w, m, t, 2n, T0>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.row(2n, S.Row.view(St.st(m), t), cx, t, y), Q>:
  match r:
    case T.Row2{+n, +a, +b, +d, +V, +D, ev, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Check.row(2n, _, cx, t, y), Q>
      {\{True: +eb2 => Em.elim(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, S.Quan.of(n), T.quan_is(n), a, V, pa, D, b, pb, node_var(b, K.and.r(S.Ref.is(t, S.K.APL()), Bool.or(S.Ref.is(b, S.K.VAR()), S.Ref.is_free(b)), eb2)), to_ck(c, w, m, cx, y, cs, xs, T0, Bk.Term.App{Mg.Quan.of(S.Quan.of(n)), V, D}, In.quan_eq(n, T0, q => Bk.Term.App{q, V, D}, eq), Y, Q, u)); \{False: +eb2 => any(c, hc, ba, w, m, ok, cx, ro, y, cs, xs, Y, Q, t, T0, pt, u); \{}}} : @b02: Bool -> @+eb2: {S.Ref.is_node(t, b) == b02 : Bool} -> J.Stepped<c, w, m, Ch.Any.if(b02, St.st(m), cx, t, n, a, b, y), Q>}(S.Ref.is_node(t, b), {==})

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

def step(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +t: U32, +T0: Bk.Term,
  +pt: St.Is(c, w, t, T0), u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Check.of(St.st(m), cx, t, y), Q>:
  %Equal.sym(Ch.Job, Ch.Check.of(St.st(m), cx, t, y), Of(S.St.tick(St.st(m)), cx, t, y), {\{St.M: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @m2: St.M -> {Ch.Check.of(St.st(m2), cx, t, y) == Of(S.St.tick(St.st(m2)), cx, t, y) : Ch.Job}}(m)) : J.Stepped<c, w, m, _, Q>
  {\{Sl.Ticked: +m22 => +b => e => +ok2 => +la => _ => (%Equal.sym(S.St & Bool, S.St.tick(St.st(m)), (St.st(m22), b), e) : J.Stepped<c, w, m, Of(_, cx, t, y), Q>; J.step_from(c, w, m, w, m22, la, Ch.Check.if(Bool.or(b, Ch.Cx.is_deep(cx)), St.st(m22), cx, t, y), Q, By.bool.of(Bool.or(b, Ch.Cx.is_deep(cx)), b2 => @ro: (@h: {b2 == False{} : Bool} -> X.Roomy(cx)) -> J.Stepped<c, w, m22, Ch.Check.if(b2, St.st(m22), cx, t, y), Q>, eb => ro => J.no(c, w, m22, ok2, Q), eb => ro => (%Equal.sym(Nat, Ch.Check.way(S.Ref.kind(t)), KW.Check.old(U32.to_nat(S.Ref.kind(t))), KW.check_way(t)) : J.Stepped<c, w, m22, Ch.Check.go(_, St.st(m22), t, cx, y), Q>; go(U32.to_nat(S.Ref.kind(t)), c, hc, ba, w, m22, ok2, cx, ro({==}), y, cs, xs, Y, Q, t, T0, {==}, pt, P.check_later(c, w, m, w, m22, la, cx, y, cs, xs, T0, Y, Q, u))))(h => P.not_deep(b, cx, h)))); \{}} : @k2: Sl.Ticked<c, w, m, S.St.tick(St.st(m))> -> J.Stepped<c, w, m, Of(S.St.tick(St.st(m)), cx, t, y), Q>}(Sl.tick(c, w, m, ok))

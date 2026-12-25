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

# Matches
# =======

def and_no(b: Bool) -> {False{} == Bool.and(b, False{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the soft facts of a match: Y is a ∀ from D
def match_soft(+c: St.Ctx, +cs: FT.Cells(), +H: Bk.Term, +X0: Bk.Term, eb: {Mg.Term.below(H, FT.Cells.len(cs)) == Mg.Term.below(X0, FT.Cells.len(cs)) : Bool}, +r0: Bk.Quan, +D: Bk.Term, +P0: Bk.Term, s: J.Soft<c, cs, X0, Bk.Term.All{r0, D, P0}>) ->
  Su.Both<J.Soft<c, cs, H, Bk.Term.Rfl{}>, Su.Both<FT.Below(FT.Cells.len(cs), D), FT.Below(FT.Cells.len(cs), P0)>>:
  match s:
    case J.Soft{g, x, +y}:
      Su.Both{J.Soft{g, (%Equal.sym(Bool, Mg.Term.below(H, FT.Cells.len(cs)), Mg.Term.below(X0, FT.Cells.len(cs)), eb) : {_ == True{} : Bool}; x), {==}},
        Su.Both{Lm.all_dom(FT.Cells.len(cs), r0, D, P0, y), Lm.all_cod(FT.Cells.len(cs), r0, D, P0, y)}}

# the type of a match, as a ∀ from D at q. It has none when q is not live
type Ready<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -T0: Bk.Term, -q: U32, -D: Bk.Term, -k: Ch.Cod, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  Ready.no{e: {Ch.Quan.is_live(q) == False{} : Bool}}
  Ready.yes{P0: Bk.Term, hq: B.IsQuan(q), pk: B.CodIs(c, w, k, P0), h: Lm.Headed<c, w, m, cx, cs, xs, T0, Bk.Term.All{Mg.Quan.of(q), D, P0}, Q>}

def ready_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +q: U32, +D: Bk.Term, +k: Ch.Cod, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  p: Ready<c, w, m, cx, cs, xs, T0, q, D, k, Q>
) -> Ready<c, w2, m2, cx, cs, xs, T0, q, D, k, Q>:
  match p:
    case Ready.no{e}:
      Ready.no{e}
    case Ready.yes{+P0, hq, pk, h}:
      Ready.yes{P0, hq, B.cod_later(c, w, m, w2, m2, la, k, P0, pk), Lm.headed_later(c, w, m, w2, m2, la, cx, cs, xs, T0, Bk.Term.All{Mg.Quan.of(q), D, P0}, Q, h)}

type Funned<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -T0: Bk.Term, -r: Ch.Fun, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  Funned{
    -w2: Mg.Rows, m2: St.M, q: U32, d: U32, e: List<&2, U32>, k: Ch.Cod, D: Bk.Term, er: {r == Ch.Fun{St.st(m2), q, d, e, k} : Ch.Fun}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    pd: B.Valued<c, w2, d, e, D>, p: Ready<c, w2, m2, cx, cs, xs, T0, q, D, k, Q>}

def funned(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, -y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -r: Ch.Fun, g: T.FunGot<c, w, m, r, Y>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> Funned<c, w, m, cx, cs, xs, T0, r, Q>:
  match g:
    case T.FunGot.no{w2, m2, d, e, k, D, er, ok, la, pd}:
      Funned{w2, m2, 4, d, e, k, D, er, ok, la, pd, Ready.no{{==}}}
    case T.FunGot.yes{w2, +m2, +q, +d, +e, +k, +D, +K0, er, +ok, +la, +hq, pd, pk, so}:
      Funned{w2, m2, q, d, e, k, D, er, ok, la, pd, Ready.yes{K0, hq, pk, Lm.check_run(c, ba, w, m, w2, m2, la, cx, y, cs, xs, T0, Y, Bk.Term.All{Mg.Quan.of(q), D, K0}, Q, so, u)}}

# λ(a, b)
# -------

def low_pair(+q: Bk.Quan, +P0: Bk.Term, +l: Nat, h: FT.Below(l, P0)) -> FT.Below(l, Th.Term.at_pair(q, P0)):
  Fr.below_subst(Ev.Term.shift(P0, 2n, 1n), [Bk.Term.Tup{q, Bk.Term.Var{1n}, Bk.Term.Var{0n}}], l, 0n, Fr.below_shift(P0, l, 2n, 1n, h), {==})

def Pairs(+q: Bk.Quan, +r0: Bk.Quan, A: Bk.Term, G: Bk.Term, P0: Bk.Term) -> Bk.Term:
  Bk.Term.All{Ev.Quan.fld(q, r0), A, Bk.Term.All{r0, G, Th.Term.at_pair(q, P0)}}

def prj_low(+l: Nat, +q: Bk.Quan, +r0: Bk.Quan, +A: Bk.Term, +G: Bk.Term, +P0: Bk.Term, +h: FT.Below(l, Bk.Term.Sig{q, A, G}), hP: FT.Below(l, P0)) -> FT.Below(l, Pairs(q, r0, A, G, P0)):
  K.and.i(Mg.Term.below(A, l), Bool.and(Mg.Term.below(G, l), Mg.Term.below(Th.Term.at_pair(q, P0), l)), K.and.l(Mg.Term.below(A, l), Mg.Term.below(G, l), h),
    K.and.i(Mg.Term.below(G, l), Mg.Term.below(Th.Term.at_pair(q, P0), l), K.and.r(Mg.Term.below(A, l), Mg.Term.below(G, l), h), low_pair(q, P0, l, hP)))

def prj_soft(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +H: Bk.Term, +q: Bk.Quan, +r0: Bk.Quan, +D: Bk.Term, +A: Bk.Term, +G: Bk.Term, +P0: Bk.Term, s: J.Soft<c, cs, Bk.Term.Prj{H}, Bk.Term.All{r0, D, P0}>, r: MF.Run<St.Ctx.ds(c), D, Bk.Term.Sig{q, A, G}>) ->
  J.Soft<c, cs, H, Pairs(q, r0, A, G, P0)>:
  match s:
    case J.Soft{g, x, +y}:
      J.Soft{g, x, prj_low(FT.Cells.len(cs), q, r0, A, G, P0, Fr.run_below(St.Ctx.ds(c), D, Bk.Term.Sig{q, A, G}, r, so, FT.Cells.len(cs), Lm.all_dom(FT.Cells.len(cs), r0, D, P0, y)), Lm.all_cod(FT.Cells.len(cs), r0, D, P0, y))}

def prj_if(
  b0: Bool, +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +h: U32, +H: Bk.Term, ph: St.Is(c, w, h, H), +q: U32, +hq: B.IsQuan(q), +r0: U32, +hr: B.IsQuan(r0), eb: {Bool.and(U32.is_lt(q, 3), Ch.Quan.is_live(r0)) == b0 : Bool}, +a: U32, +b: U32, +e: List<&2, U32>, +k: Ch.Cod, +D: Bk.Term, +P0: Bk.Term, +A: Bk.Term, +G: Bk.Term, +named: Bool,
  pa: B.Valued<c, w, a, e, A>, pb: B.AtIs<c, w, named, b, e, G>, pk: B.CodIs(c, w, k, P0), +rd: St.May<m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Sig{Mg.Quan.of(q), A, G}>>,
  u: Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Prj{H}, Bk.Term.All{Mg.Quan.of(r0), D, P0}, Q>
) -> J.Stepped<c, w, m, Ch.Prj.if(b0, St.st(m), q, r0, cx, h, a, b, e, k), Q>:
  match b0 pb u:
    case False{} _ _:
      J.no(c, w, m, ok, Q)
    case True{} B.AtIs{+P1, +es, pp, pe, cp, _, +eG} Lm.Headed{px, cv, +so, back}:
      J.step(c, w, m, ok, Ch.Job.check{St.st(m), cx, h, Ch.Ex.fun{S.Quan.fld(q, r0), a, e, Ch.Cod.fst{q, r0, b, e, k}}}, Q,
        J.JobIs.check{cx, h, Ch.Ex.fun{S.Quan.fld(q, r0), a, e, Ch.Cod.fst{q, r0, b, e, k}}, cs, xs, H, Pairs(Mg.Quan.of(q), Mg.Quan.of(r0), A, G, P0), {==},
          J.Asks{px, ph, cv,
            B.FunIs{A, Bk.Term.All{Mg.Quan.of(r0), G, Th.Term.at_pair(Mg.Quan.of(q), P0)}, Qn.fld_is(q, r0, hq, hr), pa, B.FstIs{P1, es, P0, hq, hr, pp, pe, cp, pk, Equal.cong(Bk.Term, Bk.Term, x => Bk.Term.All{Mg.Quan.of(r0), x, Th.Term.at_pair(Mg.Quan.of(q), P0)}, G, Ev.Term.subst(P1, es, 1n), eG)},
              Equal.cong(Bk.Quan, Bk.Term, x => Bk.Term.All{x, A, Bk.Term.All{Mg.Quan.of(r0), G, Th.Term.at_pair(Mg.Quan.of(q), P0)}}, Ev.Quan.fld(Mg.Quan.of(q), Mg.Quan.of(r0)), Mg.Quan.of(S.Quan.fld(q, r0)), Equal.sym(Bk.Quan, Mg.Quan.of(S.Quan.fld(q, r0)), Ev.Quan.fld(Mg.Quan.of(q), Mg.Quan.of(r0)), Qn.fld_same(q, r0, hq, hr)))},
            B.may_two(m, J.Soft<c, cs, J.At(Bk.Term.Prj{H}, xs), Bk.Term.All{Mg.Quan.of(r0), D, P0}>, MF.Run<St.Ctx.ds(c), D, Bk.Term.Sig{Mg.Quan.of(q), A, G}>, J.Soft<c, cs, J.At(H, xs), Pairs(Mg.Quan.of(q), Mg.Quan.of(r0), A, G, P0)>,
              s => r => prj_soft(c, P.solid(c, ba), cs, J.At(H, xs), Mg.Quan.of(q), Mg.Quan.of(r0), D, A, G, P0, s, r), so, rd)},
          P.shown(w, m, J.Holds(c, cs, J.At(Bk.Term.Prj{H}, xs), Bk.Term.All{Mg.Quan.of(r0), D, P0}), Q, back, MF.Run<St.Ctx.ds(c), D, Bk.Term.Sig{Mg.Quan.of(q), A, G}>, rd,
            J.Holds(c, cs, J.At(H, xs), Pairs(Mg.Quan.of(q), Mg.Quan.of(r0), A, G, P0)),
            r => p => R.prj(c, P.solid(c, ba), cs, Mg.Quan.of(r0), Mg.Quan.of(q), J.At(H, xs), D, A, G, P0, Qn.live(r0, hr, K.and.r(U32.is_lt(q, 3), Ch.Quan.is_live(r0), eb)), r, p))})

def prj_ready(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +h: U32, +H: Bk.Term, ph: St.Is(c, w, h, H), +q: U32, hq: B.IsQuan(q), +r0: U32, +a: U32, +b: U32, +e: List<&2, U32>, +k: Ch.Cod, +D: Bk.Term, +A: Bk.Term, +G: Bk.Term, +named: Bool,
  pa: B.Valued<c, w, a, e, A>, pb: B.AtIs<c, w, named, b, e, G>, rd: St.May<m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Sig{Mg.Quan.of(q), A, G}>>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Prj{H}, r0, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Prj.if(Bool.and(U32.is_lt(q, 3), Ch.Quan.is_live(r0)), St.st(m), q, r0, cx, h, a, b, e, k), Q>:
  match u:
    case Ready.no{e0}:
      %Equal.sym(Bool, Ch.Quan.is_live(r0), False{}, e0) : J.Stepped<c, w, m, Ch.Prj.if(Bool.and(U32.is_lt(q, 3), _), St.st(m), q, r0, cx, h, a, b, e, k), Q>
      %and_no(U32.is_lt(q, 3)) : J.Stepped<c, w, m, Ch.Prj.if(_, St.st(m), q, r0, cx, h, a, b, e, k), Q>
      J.no(c, w, m, ok, Q)
    case Ready.yes{+P0, hr, pk, u}:
      prj_if(Bool.and(U32.is_lt(q, 3), Ch.Quan.is_live(r0)), c, ba, w, m, ok, cx, cs, xs, Q, h, H, ph, q, hq, r0, hr, {==}, a, b, e, k, D, P0, A, G, named, pa, pb, pk, rd, u)

def prj_sig(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +h: U32, +H: Bk.Term, ph: St.Is(c, w, h, H), +r0: U32, +k: Ch.Cod, +D: Bk.Term, -g: Ch.Sig, p: T.SigGot<c, w, m, g, D>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Prj{H}, r0, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Prj.sig(g, r0, cx, h, k), Q>:
  match p:
    case T.SigGot.no{w2, +m2, named, d, p, e, er, ok, la}:
      %Equal.sym(Ch.Sig, g, Ch.Sig{St.st(m2), 4, named, d, p, e}, er) : J.Stepped<c, w, m, Ch.Prj.sig(_, r0, cx, h, k), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.no(St.st(m2)), Q, J.no(c, w2, m2, ok, Q))
    case T.SigGot.yes{w2, +m2, +q, +named, +d, +p, +e, +A, +G, er, +ok, +la, hq, pa, pb, so}:
      %Equal.sym(Ch.Sig, g, Ch.Sig{St.st(m2), q, named, d, p, e}, er) : J.Stepped<c, w, m, Ch.Prj.sig(_, r0, cx, h, k), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Prj.if(Bool.and(U32.is_lt(q, 3), Ch.Quan.is_live(r0)), St.st(m2), q, r0, cx, h, d, p, e, k), Q,
        prj_ready(c, ba, w2, m2, ok, cx, cs, xs, Q, h, H, Sl.is_later(c, w, m, w2, m2, la, h, H, ph), q, hq, r0, d, p, e, k, D, A, G, named, pa, pb, so,
          ready_later(c, w, m, w2, m2, la, cx, cs, xs, Bk.Term.Prj{H}, r0, D, k, Q, u)))

def prj(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +h: U32, +H: Bk.Term, ph: St.Is(c, w, h, H), -r: Ch.Fun, u: Funned<c, w, m, cx, cs, xs, Bk.Term.Prj{H}, r, Q>
) -> J.Stepped<c, w, m, Ch.Prj.fun(r, cx, h), Q>:
  match u:
    case Funned{w2, +m2, +q, +d, +e, +k, +D, er, +ok, +la, pd, u}:
      %Equal.sym(Ch.Fun, r, Ch.Fun{St.st(m2), q, d, e, k}, er) : J.Stepped<c, w, m, Ch.Prj.fun(_, cx, h), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Prj.sig(Ch.Sig.of(Ch.Got.type(St.st(m2), d, e)), q, cx, h, k), Q,
        prj_sig(c, ba, w2, m2, cx, cs, xs, Q, h, H, Sl.is_later(c, w, m, w2, m2, la, h, H, ph), q, k, D, Ch.Sig.of(Ch.Got.type(St.st(m2), d, e)),
          T.sig_got(c, w2, m2, Ch.Got.type(St.st(m2), d, e), D, T.got_type(c, w2, m2, ok, hc, ba, d, e, D, pd)), u))

# λ{}
# ---

def efq_enum(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, -t: U32, -R0: Bk.Term, h: {t == S.EMPTY() : U32}, p: Wt.Enumed<c, w, t, R0>) -> {R0 == Bk.Term.Enu{Nil{}} : Bk.Term}:
  match p:
    case Wt.Enumed{ks, pt, eR}:
      Equal.trans(Bk.Term, R0, Bk.Term.Enu{ks}, Bk.Term.Enu{Nil{}}, eR, Sl.is_one(c, w, m, ok, S.EMPTY(), Bk.Term.Enu{ks}, Bk.Term.Enu{Nil{}}, (%h : St.Is(c, w, _, Bk.Term.Enu{ks}); pt), Sl.is_empty(c, w)))

def efq_yes(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, +hl: {Ch.Quan.is_live(q) == True{} : Bool}, -k: Ch.Cod, +D: Bk.Term, +rd: St.May<m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{Nil{}}>>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Efq{}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Job.done{St.st(m), 1, Nil{}}, Q>:
  match u:
    case Ready.no{e}:
      Cd.bool_ft(J.Stepped<c, w, m, Ch.Job.done{St.st(m), 1, Nil{}}, Q>, Ch.Quan.is_live(q), e, hl)
    case Ready.yes{+P0, hq, _, Lm.Headed{_, _, _, back}}:
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), 1, Nil{}}, Q, J.JobIs.done{1, Nil{}, {==}, J.nz_yes(1, Q(w, m, 1, Nil{}),
        P.shown_now(w, m, J.Holds(c, cs, Bk.Term.Efq{}, Bk.Term.All{Mg.Quan.of(q), D, P0}), Q, back,
          B.may_map(m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{Nil{}}>, J.Holds(c, cs, Bk.Term.Efq{}, Bk.Term.All{Mg.Quan.of(q), D, P0}), r => R.efq(c, P.solid(c, ba), cs, Mg.Quan.of(q), D, P0, Qn.live(q, hq, hl), r), rd), 1, Nil{}))})

def efq_if(
  b0: Bool, +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, -k: Ch.Cod, +t: U32, +e: List<&2, U32>, +eb: {Bool.and(U32.is_eq(t, S.EMPTY()), Ch.Quan.is_live(q)) == b0 : Bool}, +D: Bk.Term, +R0: Bk.Term, +pt: B.Valued<c, w, t, e, R0>, rd: St.May<m, MF.Run<St.Ctx.ds(c), D, R0>>,
  u: Ready<c, w, m, cx, cs, xs, Bk.Term.Efq{}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Job.if(b0, St.st(m), 1), Q>:
  match b0:
    case False{}:
      J.no(c, w, m, ok, Q)
    case True{}:
      +et = NO.eq.of(t, S.EMPTY(), K.and.l(U32.is_eq(t, S.EMPTY()), Ch.Quan.is_live(q), eb))
      efq_yes(c, ba, w, m, ok, cx, cs, xs, Q, q, K.and.r(U32.is_eq(t, S.EMPTY()), Ch.Quan.is_live(q), eb), k, D,
        B.may_map(m, MF.Run<St.Ctx.ds(c), D, R0>, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{Nil{}}>,
          r => (%efq_enum(c, w, m, ok, t, R0, et, Wt.enum_of(c, w, t, e, R0, (%Equal.sym(U32, t, S.EMPTY(), et) : {S.Ref.is(_, 20) == True{} : Bool}; {==}), pt)) : MF.Run<St.Ctx.ds(c), D, _>; r), rd), u)

def efq_got(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, +k: Ch.Cod, +D: Bk.Term, -g: Ch.Got, p: T.GotIs<c, w, m, g, D>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Efq{}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Efq.got(g, q), Q>:
  match p:
    case T.GotIs{w2, +m2, +t, +e, +R0, er, +ok, +la, pv, so}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, er) : J.Stepped<c, w, m, Ch.Efq.got(_, q), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.if(Bool.and(U32.is_eq(t, S.EMPTY()), Ch.Quan.is_live(q)), St.st(m2), 1), Q,
        efq_if(Bool.and(U32.is_eq(t, S.EMPTY()), Ch.Quan.is_live(q)), c, ba, w2, m2, ok, cx, cs, xs, Q, q, k, t, e, {==}, D, R0, pv, so, ready_later(c, w, m, w2, m2, la, cx, cs, xs, Bk.Term.Efq{}, q, D, k, Q, u)))

def efq(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -r: Ch.Fun, u: Funned<c, w, m, cx, cs, xs, Bk.Term.Efq{}, r, Q>
) -> J.Stepped<c, w, m, Ch.Efq.fun(r), Q>:
  match u:
    case Funned{w2, +m2, +q, +d, +e, +k, +D, er, +ok, +la, pd, u}:
      %Equal.sym(Ch.Fun, r, Ch.Fun{St.st(m2), q, d, e, k}, er) : J.Stepped<c, w, m, Ch.Efq.fun(_), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Efq.got(Ch.Got.type(St.st(m2), d, e), q), Q,
        efq_got(c, ba, w2, m2, cx, cs, xs, Q, q, k, D, Ch.Got.type(St.st(m2), d, e), T.got_type(c, w2, m2, ok, hc, ba, d, e, D, pd), u))

# λ{k: h; m}
# ----------

type Arms<-c: St.Ctx, -D: Bk.Term, -P0: Bk.Term, -nm: Mg.Name, -ks: List<&2, Mg.Name>, -Y2: Bk.Term, -E2: Bk.Term> is Data:
  Arms{r: MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, h: {Th.Names.has(ks, nm) == True{} : Bool}, e: {Y2 == Ev.Term.inst(P0, Bk.Term.Lab{nm}) : Bk.Term}, f: {E2 == Bk.Term.Enu{Th.Names.erase(ks, nm)} : Bk.Term}}

def arm_soft_h(+c: St.Ctx, +cs: FT.Cells(), +nm: Mg.Name, +H: Bk.Term, +M: Bk.Term, +q: Bk.Quan, +D: Bk.Term, +P0: Bk.Term, -ks: List<&2, Mg.Name>, +Y2: Bk.Term, -E2: Bk.Term, s: J.Soft<c, cs, Bk.Term.Mat{nm, H, M}, Bk.Term.All{q, D, P0}>, a: Arms<c, D, P0, nm, ks, Y2, E2>) -> J.Soft<c, cs, H, Y2>:
  match s a:
    case J.Soft{g, x, y} Arms{_, _, e, _}:
      J.Soft{g, K.and.l(Mg.Term.below(H, FT.Cells.len(cs)), Mg.Term.below(M, FT.Cells.len(cs)), x),
        %Equal.sym(Bk.Term, Y2, Ev.Term.inst(P0, Bk.Term.Lab{nm}), e) : FT.Below(FT.Cells.len(cs), _)
        Fr.below_inst(P0, Bk.Term.Lab{nm}, FT.Cells.len(cs), Lm.all_cod(FT.Cells.len(cs), q, D, P0, y), {==})}

def arm_soft_m(+c: St.Ctx, +cs: FT.Cells(), +nm: Mg.Name, +H: Bk.Term, +M: Bk.Term, +q: Bk.Quan, +D: Bk.Term, +P0: Bk.Term, +ks: List<&2, Mg.Name>, -Y2: Bk.Term, +E2: Bk.Term, s: J.Soft<c, cs, Bk.Term.Mat{nm, H, M}, Bk.Term.All{q, D, P0}>, a: Arms<c, D, P0, nm, ks, Y2, E2>) -> J.Soft<c, cs, M, Bk.Term.All{q, E2, P0}>:
  match s a:
    case J.Soft{g, x, y} Arms{_, _, _, f}:
      J.Soft{g, K.and.r(Mg.Term.below(H, FT.Cells.len(cs)), Mg.Term.below(M, FT.Cells.len(cs)), x),
        %Equal.sym(Bk.Term, E2, Bk.Term.Enu{Th.Names.erase(ks, nm)}, f) : FT.Below(FT.Cells.len(cs), Bk.Term.All{q, _, P0})
        Lm.all_cod(FT.Cells.len(cs), q, D, P0, y)}

def arms_is(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +nm: Mg.Name, +H: Bk.Term, +M: Bk.Term, +q: Bk.Quan, el: {Ev.Quan.live(q) == True{} : Bool}, +D: Bk.Term, +P0: Bk.Term, +ks: List<&2, Mg.Name>, +Y2: Bk.Term, +E2: Bk.Term, a: Arms<c, D, P0, nm, ks, Y2, E2>,
  p: Su.Both<J.Holds(c, cs, H, Y2), J.Holds(c, cs, M, Bk.Term.All{q, E2, P0})>
) -> J.Holds(c, cs, Bk.Term.Mat{nm, H, M}, Bk.Term.All{q, D, P0}):
  match a p:
    case Arms{r, h, e, f} Su.Both{p1, p2}:
      R.mat(c, so, cs, q, nm, ks, H, M, D, P0, el, h, r, (%e : J.Holds(c, cs, H, _); p1), (%f : J.Holds(c, cs, M, Bk.Term.All{q, _, P0}); p2))

def mat_both(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +nm: Mg.Name, +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +hq: B.IsQuan(q), +hl: {Ch.Quan.is_live(q) == True{} : Bool}, +k: Ch.Cod, +D: Bk.Term, +P0: Bk.Term, pk: B.CodIs(c, w, k, P0),
  +ks: List<&2, Mg.Name>, +y2: Ch.Ex, +Y2: Bk.Term, py: B.ExIs(c, w, y2, Y2), +e2: U32, +E2: Bk.Term, pe: St.Is(c, w, e2, E2), te: Sl.Tight(E2), +am: St.May<m, Arms<c, D, P0, nm, ks, Y2, E2>>,
  u: Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Mat{nm, H, M}, Bk.Term.All{Mg.Quan.of(q), D, P0}, Q>
) -> J.Stepped<c, w, m, Ch.Job.both{St.st(m), cx, h, y2, cx, b, Ch.Ex.fun{q, e2, Nil{}, k}}, Q>:
  match u:
    case Lm.Headed{+px, +cv, +so, back}:
      J.step(c, w, m, ok, Ch.Job.both{St.st(m), cx, h, y2, cx, b, Ch.Ex.fun{q, e2, Nil{}, k}}, Q,
        J.JobIs.both{cx, h, y2, cs, xs, H, Y2, cx, b, Ch.Ex.fun{q, e2, Nil{}, k}, cs, xs, M, Bk.Term.All{Mg.Quan.of(q), E2, P0}, {==},
          J.Asks{px, ph, Fr.most_l(Mg.Term.loose(H), Mg.Term.loose(M), P.len(xs), cv), py,
            B.may_two(m, J.Soft<c, cs, J.At(Bk.Term.Mat{nm, H, M}, xs), Bk.Term.All{Mg.Quan.of(q), D, P0}>, Arms<c, D, P0, nm, ks, Y2, E2>, J.Soft<c, cs, J.At(H, xs), Y2>,
              s => a => arm_soft_h(c, cs, nm, J.At(H, xs), J.At(M, xs), Mg.Quan.of(q), D, P0, ks, Y2, E2, s, a), so, am)},
          J.Asks{px, pm, Fr.most_r(Mg.Term.loose(H), Mg.Term.loose(M), P.len(xs), cv), B.FunIs{E2, P0, hq, T.valued_tight(c, w, e2, E2, pe, te), pk, {==}},
            B.may_two(m, J.Soft<c, cs, J.At(Bk.Term.Mat{nm, H, M}, xs), Bk.Term.All{Mg.Quan.of(q), D, P0}>, Arms<c, D, P0, nm, ks, Y2, E2>, J.Soft<c, cs, J.At(M, xs), Bk.Term.All{Mg.Quan.of(q), E2, P0}>,
              s => a => arm_soft_m(c, cs, nm, J.At(H, xs), J.At(M, xs), Mg.Quan.of(q), D, P0, ks, Y2, E2, s, a), so, am)},
          P.shown(w, m, J.Holds(c, cs, J.At(Bk.Term.Mat{nm, H, M}, xs), Bk.Term.All{Mg.Quan.of(q), D, P0}), Q, back, Arms<c, D, P0, nm, ks, Y2, E2>, am,
            Su.Both<J.Holds(c, cs, J.At(H, xs), Y2), J.Holds(c, cs, J.At(M, xs), Bk.Term.All{Mg.Quan.of(q), E2, P0})>,
            a => p => arms_is(c, P.solid(c, ba), cs, nm, J.At(H, xs), J.At(M, xs), Mg.Quan.of(q), Qn.live(q, hq, hl), D, P0, ks, Y2, E2, a, p))})

# what is known before the type of the first arm
type Arms1<-c: St.Ctx, -D: Bk.Term, -nm: Mg.Name, -ks: List<&2, Mg.Name>, -E2: Bk.Term> is Data:
  Arms1{r: MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, h: {Th.Names.has(ks, nm) == True{} : Bool}, f: {E2 == Bk.Term.Enu{Th.Names.erase(ks, nm)} : Bk.Term}}

def arms_of(-c: St.Ctx, -D: Bk.Term, -P0: Bk.Term, -nm: Mg.Name, -ks: List<&2, Mg.Name>, -Y2: Bk.Term, -E2: Bk.Term, a: Arms1<c, D, nm, ks, E2>, e: {Y2 == Ev.Term.inst(P0, Bk.Term.Lab{nm}) : Bk.Term}) -> Arms<c, D, P0, nm, ks, Y2, E2>:
  match a:
    case Arms1{r, h, f}:
      Arms{r, h, e, f}

def arms_one(-c: St.Ctx, -D: Bk.Term, -nm: Mg.Name, -ks: List<&2, Mg.Name>, -E2: Bk.Term, a: Su.Both<MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, {Th.Names.has(ks, nm) == True{} : Bool}>, f: {E2 == Bk.Term.Enu{Th.Names.erase(ks, nm)} : Bk.Term}) -> Arms1<c, D, nm, ks, E2>:
  match a:
    case Su.Both{r, h}:
      Arms1{r, h, f}

def mat_arms(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +nm: Mg.Name, +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +hq: B.IsQuan(q), +hl: {Ch.Quan.is_live(q) == True{} : Bool}, +k: Ch.Cod, +D: Bk.Term, +P0: Bk.Term, pk: B.CodIs(c, w, k, P0),
  +ks: List<&2, Mg.Name>, +e2: U32, +E2: Bk.Term, pe: St.Is(c, w, e2, E2), te: Sl.Tight(E2), +am: St.May<m, Arms1<c, D, nm, ks, E2>>, -r: Ch.Want, z: Cd.Went<c, w, m, r, Ev.Term.inst(P0, Bk.Term.Lab{nm})>,
  u: Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Mat{nm, H, M}, Bk.Term.All{Mg.Quan.of(q), D, P0}, Q>
) -> J.Stepped<c, w, m, Ch.Mat.arms(r, e2, q, cx, h, b, k), Q>:
  match z:
    case Cd.Went{w2, +m2, +y2, +Y2, er, +ok, +la, py, eY}:
      %Equal.sym(Ch.Want, r, Ch.Want{St.st(m2), y2}, er) : J.Stepped<c, w, m, Ch.Mat.arms(_, e2, q, cx, h, b, k), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.both{St.st(m2), cx, h, y2, cx, b, Ch.Ex.fun{q, e2, Nil{}, k}}, Q,
        mat_both(c, ba, w2, m2, ok, cx, cs, xs, Q, nm, h, b, H, M, Sl.is_later(c, w, m, w2, m2, la, h, H, ph), Sl.is_later(c, w, m, w2, m2, la, b, M, pm), q, hq, hl, k, D, P0, B.cod_later(c, w, m, w2, m2, la, k, P0, pk),
          ks, y2, Y2, py, e2, E2, Sl.is_later(c, w, m, w2, m2, la, e2, E2, pe), te,
          B.may_two(m2, Arms1<c, D, nm, ks, E2>, {Y2 == Ev.Term.inst(P0, Bk.Term.Lab{nm}) : Bk.Term}, Arms<c, D, P0, nm, ks, Y2, E2>, a => e => arms_of(c, D, P0, nm, ks, Y2, E2, a, e), Sl.may_later(w, m, w2, m2, Arms1<c, D, nm, ks, E2>, la, am), eY),
          Lm.headed_later(c, w, m, w2, m2, la, cx, cs, xs, Bk.Term.Mat{nm, H, M}, Bk.Term.All{Mg.Quan.of(q), D, P0}, Q, u)))

# the label j of the names
def Nm(c: St.Ctx, j: U32) -> Mg.Name:
  Mg.Names.get(St.Ctx.N(c), j)

def mat_rest(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +hq: B.IsQuan(q), +hl: {Ch.Quan.is_live(q) == True{} : Bool}, +k: Ch.Cod, +D: Bk.Term, +P0: Bk.Term, +pk: B.CodIs(c, w, k, P0),
  +ks: List<&2, Mg.Name>, +rd: St.May<m, Su.Both<MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, {Th.Names.has(ks, Nm(c, j)) == True{} : Bool}>>, -r: S.St & U32, z: St.Ran<c, w, m, r, X0 => Sl.Tight(X0), X0 => {X0 == Bk.Term.Enu{Th.Names.erase(ks, Nm(c, j))} : Bk.Term}>,
  u: Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, Bk.Term.All{Mg.Quan.of(q), D, P0}, Q>
) -> J.Stepped<c, w, m, Ch.Mat.rest(r, j, q, cx, h, b, k), Q>:
  match z:
    case St.Ran{w2, +m2, +e2, +E2, er, +ok, +la, pe, _, te, eE}:
      %Equal.sym(S.St & U32, r, (St.st(m2), e2), er) : J.Stepped<c, w, m, Ch.Mat.rest(_, j, q, cx, h, b, k), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Mat.arms(Ch.Cod.of(St.st(m2), k, S.Ref.lab(j)), e2, q, cx, h, b, k), Q,
        mat_arms(c, ba, w2, m2, cx, cs, xs, Q, Nm(c, j), h, b, H, M, Sl.is_later(c, w, m, w2, m2, la, h, H, ph), Sl.is_later(c, w, m, w2, m2, la, b, M, pm), q, hq, hl, k, D, P0, B.cod_later(c, w, m, w2, m2, la, k, P0, pk), ks, e2, E2, pe, te,
          B.may_two(m2, Su.Both<MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, {Th.Names.has(ks, Nm(c, j)) == True{} : Bool}>, {E2 == Bk.Term.Enu{Th.Names.erase(ks, Nm(c, j))} : Bk.Term}, Arms1<c, D, Nm(c, j), ks, E2>,
            a => f => arms_one(c, D, Nm(c, j), ks, E2, a, f), Sl.may_later(w, m, w2, m2, Su.Both<MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, {Th.Names.has(ks, Nm(c, j)) == True{} : Bool}>, la, rd), eE),
          Ch.Cod.of(St.st(m2), k, S.Ref.lab(j)),
          Cd.cod_go(c, hc, k, w2, m2, ok, P0, B.cod_later(c, w, m, w2, m2, la, k, P0, pk), S.Ref.lab(j), Bk.Term.Lab{Nm(c, j)}, Sl.is_lab(c, w2, j, hj, Sl.name_small(c, w2, m2, ok, j, hj)), {==}),
          Lm.headed_later(c, w, m, w2, m2, la, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, Bk.Term.All{Mg.Quan.of(q), D, P0}, Q, u)))

def mat_live(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +hl: {Ch.Quan.is_live(q) == True{} : Bool}, +k: Ch.Cod, +D: Bk.Term, +t: U32, +hx: {S.Ref.is(t, S.K.ENU()) == True{} : Bool},
  +ks: List<&2, Mg.Name>, pt: St.Is(c, w, t, Bk.Term.Enu{ks}), rd: St.May<m, Su.Both<MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, {Th.Names.has(ks, Nm(c, j)) == True{} : Bool}>>,
  u: Ready<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Mat.rest(S.Labels.erase(St.st(m), t, j), j, q, cx, h, b, k), Q>:
  match u:
    case Ready.no{e}:
      Cd.bool_ft(J.Stepped<c, w, m, Ch.Mat.rest(S.Labels.erase(St.st(m), t, j), j, q, cx, h, b, k), Q>, Ch.Quan.is_live(q), e, hl)
    case Ready.yes{+P0, hq, pk, u}:
      mat_rest(c, hc, ba, w, m, cx, cs, xs, Q, j, hj, h, b, H, M, ph, pm, q, hq, hl, k, D, P0, pk, ks, rd, S.Labels.erase(St.st(m), t, j), Sl.labels_erase(c, w, m, ok, t, j, ks, pt, hj, Cd.older(c, hc, t), hc, hx), u)

def mat_if(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +k: Ch.Cod, +D: Bk.Term, +t: U32, +hx: {S.Ref.is(t, S.K.ENU()) == True{} : Bool},
  +ks: List<&2, Mg.Name>, pt: St.Is(c, w, t, Bk.Term.Enu{ks}), rd: St.May<m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>>,
  +v: Bool, x: St.If<v, St.May<m, {Th.Names.has(ks, Nm(c, j)) == True{} : Bool}>>, +eb: {Bool.and(v, Ch.Quan.is_live(q)) == b0 : Bool}, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Mat.if(b0, St.st(m), t, j, q, cx, h, b, k), Q>:
  match b0:
    case False{}:
      J.no(c, w, m, ok, Q)
    case True{}:
      mat_live(c, hc, ba, w, m, ok, cx, cs, xs, Q, j, hj, h, b, H, M, ph, pm, q, K.and.r(v, Ch.Quan.is_live(q), eb), k, D, t, hx, ks, pt,
        B.may_two(m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, {Th.Names.has(ks, Nm(c, j)) == True{} : Bool}, Su.Both<MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, {Th.Names.has(ks, Nm(c, j)) == True{} : Bool}>, a => h => Su.Both{a, h}, rd,
          P.if_get(St.May<m, {Th.Names.has(ks, Nm(c, j)) == True{} : Bool}>, (%K.and.l(v, Ch.Quan.is_live(q), eb) : St.If<_, St.May<m, {Th.Names.has(ks, Nm(c, j)) == True{} : Bool}>>; x))), u)

def mat_has(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +k: Ch.Cod, +D: Bk.Term, +t: U32, +hx: {S.Ref.is(t, S.K.ENU()) == True{} : Bool},
  +ks: List<&2, Mg.Name>, pt: St.Is(c, w, t, Bk.Term.Enu{ks}), rd: St.May<m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>>,
  -r: S.St & Bool, x: St.Said<c, w, m, r, {Th.Names.has(ks, Nm(c, j)) == True{} : Bool}>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Mat.has(r, t, j, q, cx, h, b, k), Q>:
  match x:
    case St.Said{w2, +m2, +v, er, +ok, +la, x}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), v), er) : J.Stepped<c, w, m, Ch.Mat.has(_, t, j, q, cx, h, b, k), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Mat.if(Bool.and(v, Ch.Quan.is_live(q)), St.st(m2), t, j, q, cx, h, b, k), Q,
        mat_if(Bool.and(v, Ch.Quan.is_live(q)), c, hc, ba, w2, m2, ok, cx, cs, xs, Q, j, hj, h, b, H, M, Sl.is_later(c, w, m, w2, m2, la, h, H, ph), Sl.is_later(c, w, m, w2, m2, la, b, M, pm), q, k, D, t, hx, ks,
          Sl.is_later(c, w, m, w2, m2, la, t, Bk.Term.Enu{ks}, pt), Sl.may_later(w, m, w2, m2, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, la, rd), v, x, {==},
          ready_later(c, w, m, w2, m2, la, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q, u)))

def mat_enum(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +k: Ch.Cod, +D: Bk.Term, +R0: Bk.Term, +t: U32, +hx: {S.Ref.is(t, S.K.ENU()) == True{} : Bool},
  p: Wt.Enumed<c, w, t, R0>, rd: St.May<m, MF.Run<St.Ctx.ds(c), D, R0>>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Mat.has(S.Labels.has(St.st(m), t, j), t, j, q, cx, h, b, k), Q>:
  match p:
    case Wt.Enumed{+ks, +pt, eR}:
      mat_has(c, hc, ba, w, m, cx, cs, xs, Q, j, hj, h, b, H, M, ph, pm, q, k, D, t, hx, ks, pt, (%eR : St.May<m, MF.Run<St.Ctx.ds(c), D, _>>; rd), S.Labels.has(St.st(m), t, j), Sl.labels_has(c, w, m, ok, t, j, ks, pt, hx), u)

def mat_is(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +k: Ch.Cod, +D: Bk.Term, +R0: Bk.Term, +t: U32, +eb: {S.Ref.is(t, 20) == b0 : Bool}, +e: List<&2, U32>,
  pt: B.Valued<c, w, t, e, R0>, rd: St.May<m, MF.Run<St.Ctx.ds(c), D, R0>>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Mat.has(Ch.Has.enum(b0, St.st(m), t, j), t, j, q, cx, h, b, k), Q>:
  match b0:
    case False{}:
      J.no(c, w, m, ok, Q)
    case True{}:
      mat_enum(c, hc, ba, w, m, ok, cx, cs, xs, Q, j, hj, h, b, H, M, ph, pm, q, k, D, R0, t, eb, Wt.enum_of(c, w, t, e, R0, eb, pt), rd, u)

def mat_got(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +k: Ch.Cod, +D: Bk.Term,
  -g: Ch.Got, p: T.GotIs<c, w, m, g, D>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Mat.got(g, j, q, cx, h, b, k), Q>:
  match p:
    case T.GotIs{w2, +m2, +t, +e, +R0, er, +ok, +la, pv, so}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, er) : J.Stepped<c, w, m, Ch.Mat.got(_, j, q, cx, h, b, k), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Mat.has(Ch.Has.enum(S.Ref.is(t, 20), St.st(m2), t, j), t, j, q, cx, h, b, k), Q,
        mat_is(S.Ref.is(t, 20), c, hc, ba, w2, m2, ok, cx, cs, xs, Q, j, hj, h, b, H, M, Sl.is_later(c, w, m, w2, m2, la, h, H, ph), Sl.is_later(c, w, m, w2, m2, la, b, M, pm), q, k, D, R0, t, {==}, e, pv, so,
          ready_later(c, w, m, w2, m2, la, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q, u)))

def mat(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), -r: Ch.Fun, u: Funned<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, r, Q>
) -> J.Stepped<c, w, m, Ch.Mat.fun(r, j, cx, h, b), Q>:
  match u:
    case Funned{w2, +m2, +q, +d, +e, +k, +D, er, +ok, +la, pd, u}:
      %Equal.sym(Ch.Fun, r, Ch.Fun{St.st(m2), q, d, e, k}, er) : J.Stepped<c, w, m, Ch.Mat.fun(_, j, cx, h, b), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Mat.got(Ch.Got.type(St.st(m2), d, e), j, q, cx, h, b, k), Q,
        mat_got(c, hc, ba, w2, m2, cx, cs, xs, Q, j, hj, h, b, H, M, Sl.is_later(c, w, m, w2, m2, la, h, H, ph), Sl.is_later(c, w, m, w2, m2, la, b, M, pm), q, k, D, Ch.Got.type(St.st(m2), d, e),
          T.got_type(c, w2, m2, ok, hc, ba, d, e, D, pd), u))

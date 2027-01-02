import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as NO
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check_base.bend as B
import ./check_cod.bend as Cd
import ./check_types.bend as T
import ./check_job.bend as J
import ./check_rules.bend as R
import ./check_step.bend as P
import ./check_want.bend as Wt
import ./check_quan.bend as Qn
import ./check_lam.bend as Lm
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/proofs/act.bend as Ac
import ./refs.bend as Re
import ./store_name.bend as Sto
import ./subst_join.bend as Ssubst_
import ../../../Theory/proofs/typed_data.bend as Typ
import ../../../Theory/proofs/meta_subst.bend as Met
import ./store_labels.bend as Sto2

# Matches
# =======

# the type of a match, as a ∀ from D at q. It has none when q is not live
type Ready<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -T0: Bk.Term, -q: U32, -D: Bk.Term, -k: Ch.Cod, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  Ready.no{e: K.No(Ch.Quan.is_live(q))}
  Ready.yes{P0: Bk.Term, hq: B.IsQuan(q), pk: B.CodIs(c, w, k, P0), h: Lm.Headed<c, w, m, cx, cs, xs, T0, Bk.Term.All{Mg.Quan.of(q), D, P0}, Q>}

def ready_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +q: U32, +D: Bk.Term, +k: Ch.Cod, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  p: Ready<c, w, m, cx, cs, xs, T0, q, D, k, Q>
) -> Ready<c, w2, m2, cx, cs, xs, T0, q, D, k, Q>:
  match p:
    case Ready.no{_}:
      p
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

def Pairs(+q: Bk.Quan, +r0: Bk.Quan, A: Bk.Term, G: Bk.Term, P0: Bk.Term) -> Bk.Term:
  Bk.Term.All{Ev.Quan.fld(q, r0), A, Bk.Term.All{r0, G, Th.Term.at_pair(q, P0)}}

def prj_low(+l: Nat, +q: Bk.Quan, +r0: Bk.Quan, +A: Bk.Term, +G: Bk.Term, +P0: Bk.Term, +h: FT.Below(l, Bk.Term.Sig{q, A, G}), hP: FT.Below(l, P0)) -> FT.Below(l, Pairs(q, r0, A, G, P0)):
  -t2 = Mg.Term.below(Th.Term.at_pair(q, P0), l)
  -t1 = Mg.Term.below(G, l)
  K.and.i(Mg.Term.below(A, l), Bool.and(t1, t2), K.and.l(Mg.Term.below(A, l), t1, h),
    K.and.i(t1, t2, K.and.r(Mg.Term.below(A, l), t1, h), Fr.below_subst(Ev.Term.shift(P0, 2n, 1n), [Bk.Term.Tup{q, Bk.Term.Var{1n}, Bk.Term.Var{0n}}], l, 0n, Fr.below_shift(P0, l, 2n, 1n, hP), {==})))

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
      +t8: Bk.Term = Bk.Term.Tup{Mg.Quan.of(q), Bk.Term.Var{1n}, Bk.Term.Var{0n}}
      +t7 = S.Quan.fld(q, r0)
      +t6: Bk.Term = Bk.Term.Sig{Mg.Quan.of(q), A, G}
      +t3 = Th.Term.at_pair(Mg.Quan.of(q), P0)
      +t1 = Mg.Quan.of(r0)
      -t5 = Ev.Quan.fld(Mg.Quan.of(q), t1)
      +t4 = Pairs(Mg.Quan.of(q), t1, A, G, P0)
      J.step(c, w, m, ok, Ch.Job.check{St.st(m), cx, h, Ch.Ex.fun{t7, a, e, Ch.Cod.fst{q, r0, b, e, k}}}, Q,
        J.JobIs.check{cx, h, Ch.Ex.fun{t7, a, e, Ch.Cod.fst{q, r0, b, e, k}}, cs, xs, H, t4, {==},
          J.Asks{px, ph, cv,
            B.FunIs{A, Bk.Term.All{t1, G, t3}, {\{Qn.Two: +a0 => +a1 => e => \{Qn.Two: +b0 => +b1 => f => (%Equal.sym(U32, q, Qn.V2(a0, a1), e) : B.IsQuan(S.Quan.fld(_, r0)); %Equal.sym(U32, r0, Qn.V2(b0, b1), f) : B.IsQuan(S.Quan.fld(Qn.V2(a0, a1), _)); {\{True: \{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{False: \{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{}}} : @a02: Bool -> @a12: Bool -> @b02: Bool -> @b12: Bool -> B.IsQuan(S.Quan.fld(Qn.V2(a02, a12), Qn.V2(b02, b12)))}(a0, a1, b0, b1)); \{}}; \{}} : @s2: Qn.Two<q> -> @t2: Qn.Two<r0> -> B.IsQuan(t7)}(Qn.two(q, hq), Qn.two(r0, hr)), pa, B.FstIs{P1, es, P0, hq, hr, pp, pe, cp, pk, Equal.cong(Bk.Term, Bk.Term, x => Bk.Term.All{t1, x, t3}, G, Ev.Term.subst(P1, es, 1n), eG)},
              Equal.cong(Bk.Quan, Bk.Term, x => Bk.Term.All{x, A, Bk.Term.All{t1, G, t3}}, t5, Mg.Quan.of(t7), Equal.sym(Bk.Quan, Mg.Quan.of(t7), t5, {\{Qn.Two: +a0 => +a1 => e => \{Qn.Two: +b0 => +b1 => f => (%Equal.sym(U32, q, Qn.V2(a0, a1), e) : {Mg.Quan.of(S.Quan.fld(_, r0)) == Ev.Quan.fld(Mg.Quan.of(_), t1) : Bk.Quan}; %Equal.sym(U32, r0, Qn.V2(b0, b1), f) : {Mg.Quan.of(S.Quan.fld(Qn.V2(a0, a1), _)) == Ev.Quan.fld(Mg.Quan.of(Qn.V2(a0, a1)), Mg.Quan.of(_)) : Bk.Quan}; {\{True: \{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{False: \{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{}}} : @a02: Bool -> @a12: Bool -> @b02: Bool -> @b12: Bool -> {Mg.Quan.of(S.Quan.fld(Qn.V2(a02, a12), Qn.V2(b02, b12))) == Ev.Quan.fld(Mg.Quan.of(Qn.V2(a02, a12)), Mg.Quan.of(Qn.V2(b02, b12))) : Bk.Quan}}(a0, a1, b0, b1)); \{}}; \{}} : @s2: Qn.Two<q> -> @t2: Qn.Two<r0> -> {Mg.Quan.of(t7) == t5 : Bk.Quan}}(Qn.two(q, hq), Qn.two(r0, hr))))},
            B.may_two(m, J.Soft<c, cs, J.At(Bk.Term.Prj{H}, xs), Bk.Term.All{t1, D, P0}>, MF.Run<St.Ctx.ds(c), D, t6>, J.Soft<c, cs, J.At(H, xs), t4>,
              s => r => {\{J.Soft: g => x2 => +y => J.Soft{g, x2, prj_low(FT.Cells.len(cs), Mg.Quan.of(q), t1, A, G, P0, Fr.run_below(St.Ctx.ds(c), D, t6, r, P.solid(c, ba), FT.Cells.len(cs), Lm.all_dom(FT.Cells.len(cs), t1, D, P0, y)), Lm.all_cod(FT.Cells.len(cs), t1, D, P0, y))}; \{}} : @s2: J.Soft<c, cs, Bk.Term.Prj{J.At(H, xs)}, Bk.Term.All{t1, D, P0}> -> J.Soft<c, cs, J.At(H, xs), t4>}(s), so, rd)},
          P.shown(w, m, J.Holds(c, cs, J.At(Bk.Term.Prj{H}, xs), Bk.Term.All{t1, D, P0}), Q, back, MF.Run<St.Ctx.ds(c), D, t6>, rd,
            J.Holds(c, cs, J.At(H, xs), t4),
            r => p => FT.typed_dom(St.Ctx.ds(c), P.solid(c, ba), FT.Ctx(cs), FT.Cells.len(cs), FT.Bd(FT.Cells.len(cs), Bk.Term.Prj{J.At(H, xs)}, 0n), t1, D, t6, P0, r, Typ.TypedD.prj{t1, Mg.Quan.of(q), FT.Bd(FT.Cells.len(cs), J.At(H, xs), 0n), FT.Bd(FT.Cells.len(cs), A, 0n), FT.Bd(FT.Cells.len(cs), G, 1n), FT.Bd(FT.Cells.len(cs), P0, 1n), Qn.live(r0, hr, K.and.r(U32.is_lt(q, 3), Ch.Quan.is_live(r0), eb)), (%{(%Met.bound_shift(P0, 0n, FT.Cells.len(cs), 2n, 1n, 0n) : {FT.Bd(FT.Cells.len(cs), t3, 2n) == Ev.Term.subst(_, [t8], 0n) : Bk.Term}; Met.bound_inst(Ev.Term.shift(P0, 2n, 1n), t8, 0n, FT.Cells.len(cs), 2n)) : {FT.Bd(FT.Cells.len(cs), t3, 2n) == Th.Term.at_pair(Mg.Quan.of(q), FT.Bd(FT.Cells.len(cs), P0, 1n)) : Bk.Term}} : Typ.TypedD<St.Ctx.ds(c), FT.Ctx(cs), FT.Bd(FT.Cells.len(cs), J.At(H, xs), 0n), Bk.Term.All{t5, FT.Bd(FT.Cells.len(cs), A, 0n), Bk.Term.All{t1, FT.Bd(FT.Cells.len(cs), G, 1n), _}}>; p), {==}, {==}}))})

def prj_ready(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +h: U32, +H: Bk.Term, ph: St.Is(c, w, h, H), +q: U32, hq: B.IsQuan(q), +r0: U32, +a: U32, +b: U32, +e: List<&2, U32>, +k: Ch.Cod, +D: Bk.Term, +A: Bk.Term, +G: Bk.Term, +named: Bool,
  pa: B.Valued<c, w, a, e, A>, pb: B.AtIs<c, w, named, b, e, G>, rd: St.May<m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Sig{Mg.Quan.of(q), A, G}>>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Prj{H}, r0, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Prj.if(Bool.and(U32.is_lt(q, 3), Ch.Quan.is_live(r0)), St.st(m), q, r0, cx, h, a, b, e, k), Q>:
  match u:
    case Ready.no{e0}:
      %Equal.sym(Bool, Ch.Quan.is_live(r0), False{}, e0) : J.Stepped<c, w, m, Ch.Prj.if(Bool.and(U32.is_lt(q, 3), _), St.st(m), q, r0, cx, h, a, b, e, k), Q>
      %By.bool(U32.is_lt(q, 3), b2 => {False{} == Bool.and(b2, False{}) : Bool}, {==}, {==}) : J.Stepped<c, w, m, Ch.Prj.if(_, St.st(m), q, r0, cx, h, a, b, e, k), Q>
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
      -t1 = Ch.Got.type(St.st(m2), d, e)
      %Equal.sym(Ch.Fun, r, Ch.Fun{St.st(m2), q, d, e, k}, er) : J.Stepped<c, w, m, Ch.Prj.fun(_, cx, h), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Prj.sig(Ch.Sig.of(t1), q, cx, h, k), Q,
        prj_sig(c, ba, w2, m2, cx, cs, xs, Q, h, H, Sl.is_later(c, w, m, w2, m2, la, h, H, ph), q, k, D, Ch.Sig.of(t1),
          T.sig_got(c, w2, m2, t1, D, T.got_type(c, w2, m2, ok, hc, ba, d, e, D, pd)), u))

def efq_yes(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, +hl: K.Yes(Ch.Quan.is_live(q)), -k: Ch.Cod, +D: Bk.Term, +rd: St.May<m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{Nil{}}>>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Efq{}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Job.done{St.st(m), 1, Nil{}}, Q>:
  match u:
    case Ready.no{e}:
      Re.true_no(J.Stepped<c, w, m, Ch.Job.done{St.st(m), 1, Nil{}}, Q>, Ch.Quan.is_live(q), e, hl)
    case Ready.yes{+P0, hq, _, Lm.Headed{_, _, _, back}}:
      -t1 = J.Holds(c, cs, Bk.Term.Efq{}, Bk.Term.All{Mg.Quan.of(q), D, P0})
      J.step(c, w, m, ok, Ch.Job.done{St.st(m), 1, Nil{}}, Q, J.JobIs.done{1, Nil{}, {==}, J.nz_yes(1, Q(w, m, 1, Nil{}),
        P.shown_now(w, m, t1, Q, back,
          Ssubst_.may_one(m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{Nil{}}>, t1, r => FT.typed_dom(St.Ctx.ds(c), P.solid(c, ba), FT.Ctx(cs), FT.Cells.len(cs), Bk.Term.Efq{}, Mg.Quan.of(q), D, Bk.Term.Enu{Nil{}}, P0, r, Typ.TypedD.efq{Mg.Quan.of(q), FT.Bd(FT.Cells.len(cs), P0, 1n), Qn.live(q, hq, hl), {==}, {==}}), rd), 1, Nil{}))})

def efq_got(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, +k: Ch.Cod, +D: Bk.Term, -g: Ch.Got, p: T.GotIs<c, w, m, g, D>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Efq{}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Efq.got(g, q), Q>:
  match p:
    case T.GotIs{+w2, +m2, +t, +e, +R0, er, +ok, +la, pv, so}:
      +t1 = Ch.Quan.is_live(q)
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, er) : J.Stepped<c, w, m, Ch.Efq.got(_, q), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.if(Bool.and(U32.is_eq(t, S.EMPTY()), t1), St.st(m2), 1), Q,
        By.bool.of(Bool.and(U32.is_eq(t, S.EMPTY()), t1), b0 => J.Stepped<c, w2, m2, Ch.Job.if(b0, St.st(m2), 1), Q>, +eb => (+et = NO.eq.of(t, S.EMPTY(), K.and.l(U32.is_eq(t, S.EMPTY()), t1, eb)); efq_yes(c, ba, w2, m2, ok, cx, cs, xs, Q, q, K.and.r(U32.is_eq(t, S.EMPTY()), t1, eb), k, D, Ssubst_.may_one(m2, MF.Run<St.Ctx.ds(c), D, R0>, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{Nil{}}>, r => (%{\{Wt.Enumed: ks => pt => eR => (%Sl.is_one(c, w2, m2, ok, S.EMPTY(), Bk.Term.Enu{ks}, Bk.Term.Enu{Nil{}}, (%et : St.Is(c, w2, _, Bk.Term.Enu{ks}); pt), Mg.Is.labs{Nil{}, {==}, {==}, Mg.Labs.none{{==}, {==}}, {==}}) : {R0 == _ : Bk.Term}; eR); \{}} : @p2: Wt.Enumed<c, w2, t, R0> -> {R0 == Bk.Term.Enu{Nil{}} : Bk.Term}}(Wt.enum_of(c, w2, t, e, R0, (%Equal.sym(U32, t, S.EMPTY(), et) : K.Yes(S.Ref.is(_, 20)); {==}), pv)) : MF.Run<St.Ctx.ds(c), D, _>; r), so), ready_later(c, w, m, w2, m2, la, cx, cs, xs, Bk.Term.Efq{}, q, D, k, Q, u))), eb => J.no(c, w2, m2, ok, Q)))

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
  Arms{r: MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, h: K.Yes(Th.Names.has(ks, nm)), e: {Y2 == Ev.Term.inst(P0, Bk.Term.Lab{nm}) : Bk.Term}, f: {E2 == Bk.Term.Enu{Th.Names.erase(ks, nm)} : Bk.Term}}

# what is known before the type of the first arm
type Arms1<-c: St.Ctx, -D: Bk.Term, -nm: Mg.Name, -ks: List<&2, Mg.Name>, -E2: Bk.Term> is Data:
  Arms1{r: MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, h: K.Yes(Th.Names.has(ks, nm)), f: {E2 == Bk.Term.Enu{Th.Names.erase(ks, nm)} : Bk.Term}}

def arms_of(-c: St.Ctx, -D: Bk.Term, -P0: Bk.Term, -nm: Mg.Name, -ks: List<&2, Mg.Name>, -Y2: Bk.Term, -E2: Bk.Term, a: Arms1<c, D, nm, ks, E2>, e: {Y2 == Ev.Term.inst(P0, Bk.Term.Lab{nm}) : Bk.Term}) -> Arms<c, D, P0, nm, ks, Y2, E2>:
  match a:
    case Arms1{r, h, f}:
      Arms{r, h, e, f}

def mat_arms(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +nm: Mg.Name, +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +hq: B.IsQuan(q), +hl: K.Yes(Ch.Quan.is_live(q)), +k: Ch.Cod, +D: Bk.Term, +P0: Bk.Term, pk: B.CodIs(c, w, k, P0),
  +ks: List<&2, Mg.Name>, +e2: U32, +E2: Bk.Term, pe: St.Is(c, w, e2, E2), te: Sl.Tight(E2), +am: St.May<m, Arms1<c, D, nm, ks, E2>>, -r: Ch.Want, z: Cd.Went<c, w, m, r, Ev.Term.inst(P0, Bk.Term.Lab{nm})>,
  u: Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Mat{nm, H, M}, Bk.Term.All{Mg.Quan.of(q), D, P0}, Q>
) -> J.Stepped<c, w, m, Ch.Mat.arms(r, e2, q, cx, h, b, k), Q>:
  match z:
    case Cd.Went{+w2, +m2, +y2, +Y2, er, +ok, +la, py, +eY}:
      -t8 = Mg.Term.below(J.At(M, xs), FT.Cells.len(cs))
      +t7 = Mg.Term.below(J.At(H, xs), FT.Cells.len(cs))
      +t6: Bk.Term = Bk.Term.Mat{nm, H, M}
      -t5 = Ev.Term.inst(P0, Bk.Term.Lab{nm})
      -t4: Bk.Term = Bk.Term.Mat{nm, J.At(H, xs), J.At(M, xs)}
      +t3: Bk.Term = Bk.Term.All{Mg.Quan.of(q), E2, P0}
      -t2: Ch.Job = Ch.Job.both{St.st(m2), cx, h, y2, cx, b, Ch.Ex.fun{q, e2, Nil{}, k}}
      +t1: Bk.Term = Bk.Term.All{Mg.Quan.of(q), D, P0}
      %Equal.sym(Ch.Want, r, Ch.Want{St.st(m2), y2}, er) : J.Stepped<c, w, m, Ch.Mat.arms(_, e2, q, cx, h, b, k), Q>
      J.step_from(c, w, m, w2, m2, la, t2, Q,
        {\{Lm.Headed: +px => +cv => +so => back => J.step(c, w2, m2, ok, t2, Q, J.JobIs.both{cx, h, y2, cs, xs, H, Y2, cx, b, Ch.Ex.fun{q, e2, Nil{}, k}, cs, xs, M, t3, {==}, J.Asks{px, Sl.is_later(c, w, m, w2, m2, la, h, H, ph), K.most_l(Mg.Term.loose(H), Mg.Term.loose(M), P.len(xs), cv), py, B.may_two(m2, J.Soft<c, cs, J.At(t6, xs), t1>, Arms<c, D, P0, nm, ks, Y2, E2>, J.Soft<c, cs, J.At(H, xs), Y2>, s => a5 => {\{J.Soft: g => x => y => \{Arms: _ => _ => e4 => _ => J.Soft{g, K.and.l(t7, t8, x), %Equal.sym(Bk.Term, Y2, t5, e4) : FT.Below(FT.Cells.len(cs), _) Fr.below_inst(P0, Bk.Term.Lab{nm}, FT.Cells.len(cs), Lm.all_cod(FT.Cells.len(cs), Mg.Quan.of(q), D, P0, y), {==})}; \{}}; \{}} : @s2: J.Soft<c, cs, t4, t1> -> @a2: Arms<c, D, P0, nm, ks, Y2, E2> -> J.Soft<c, cs, J.At(H, xs), Y2>}(s, a5), so, B.may_two(m2, Arms1<c, D, nm, ks, E2>, {Y2 == t5 : Bk.Term}, Arms<c, D, P0, nm, ks, Y2, E2>, a => e => arms_of(c, D, P0, nm, ks, Y2, E2, a, e), Sl.may_later(w, m, w2, m2, Arms1<c, D, nm, ks, E2>, la, am), eY))}, J.Asks{px, Sl.is_later(c, w, m, w2, m2, la, b, M, pm), K.most_r(Mg.Term.loose(H), Mg.Term.loose(M), P.len(xs), cv), B.FunIs{E2, P0, hq, T.valued_tight(c, w2, e2, E2, Sl.is_later(c, w, m, w2, m2, la, e2, E2, pe), te), B.cod_later(c, w, m, w2, m2, la, k, P0, pk), {==}}, B.may_two(m2, J.Soft<c, cs, J.At(t6, xs), t1>, Arms<c, D, P0, nm, ks, Y2, E2>, J.Soft<c, cs, J.At(M, xs), t3>, s => a5 => {\{J.Soft: g2 => x2 => y3 => \{Arms: _ => _ => _ => f => J.Soft{g2, K.and.r(t7, t8, x2), %Equal.sym(Bk.Term, E2, Bk.Term.Enu{Th.Names.erase(ks, nm)}, f) : FT.Below(FT.Cells.len(cs), Bk.Term.All{Mg.Quan.of(q), _, P0}) Lm.all_cod(FT.Cells.len(cs), Mg.Quan.of(q), D, P0, y3)}; \{}}; \{}} : @s3: J.Soft<c, cs, t4, t1> -> @a3: Arms<c, D, P0, nm, ks, Y2, E2> -> J.Soft<c, cs, J.At(M, xs), t3>}(s, a5), so, B.may_two(m2, Arms1<c, D, nm, ks, E2>, {Y2 == t5 : Bk.Term}, Arms<c, D, P0, nm, ks, Y2, E2>, a => e => arms_of(c, D, P0, nm, ks, Y2, E2, a, e), Sl.may_later(w, m, w2, m2, Arms1<c, D, nm, ks, E2>, la, am), eY))}, P.shown(w2, m2, J.Holds(c, cs, J.At(t6, xs), t1), Q, back, Arms<c, D, P0, nm, ks, Y2, E2>, B.may_two(m2, Arms1<c, D, nm, ks, E2>, {Y2 == t5 : Bk.Term}, Arms<c, D, P0, nm, ks, Y2, E2>, a => e => arms_of(c, D, P0, nm, ks, Y2, E2, a, e), Sl.may_later(w, m, w2, m2, Arms1<c, D, nm, ks, E2>, la, am), eY), Su.Both<J.Holds(c, cs, J.At(H, xs), Y2), J.Holds(c, cs, J.At(M, xs), t3)>, a5 => p => {\{Arms: r2 => h2 => e3 => f2 => \{Su.Both: p1 => p2 => FT.typed_dom(St.Ctx.ds(c), P.solid(c, ba), FT.Ctx(cs), FT.Cells.len(cs), FT.Bd(FT.Cells.len(cs), t4, 0n), Mg.Quan.of(q), D, Bk.Term.Enu{ks}, P0, r2, Typ.TypedD.mat{Mg.Quan.of(q), nm, ks, FT.Bd(FT.Cells.len(cs), J.At(H, xs), 0n), FT.Bd(FT.Cells.len(cs), J.At(M, xs), 0n), FT.Bd(FT.Cells.len(cs), P0, 1n), Qn.live(q, hq, hl), h2, (%Met.bound_inst(P0, Bk.Term.Lab{nm}, 0n, FT.Cells.len(cs), 0n) : Typ.TypedD<St.Ctx.ds(c), FT.Ctx(cs), FT.Bd(FT.Cells.len(cs), J.At(H, xs), 0n), _>; (%e3 : J.Holds(c, cs, J.At(H, xs), _); p1)), (%f2 : J.Holds(c, cs, J.At(M, xs), Bk.Term.All{Mg.Quan.of(q), _, P0}); p2), {==}, {==}}); \{}}; \{}} : @a4: Arms<c, D, P0, nm, ks, Y2, E2> -> @p3: Su.Both<J.Holds(c, cs, J.At(H, xs), Y2), J.Holds(c, cs, J.At(M, xs), t3)> -> J.Holds(c, cs, t4, t1)}(a5, p))}); \{}} : @u2: Lm.Headed<c, w2, m2, cx, cs, xs, t6, t1, Q> -> J.Stepped<c, w2, m2, t2, Q>}(Lm.headed_later(c, w, m, w2, m2, la, cx, cs, xs, t6, t1, Q, u)))

# the label j of the names
def Nm(c: St.Ctx, j: U32) -> Mg.Name:
  Mg.Names.get(St.Ctx.N(c), j)

def mat_rest(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: St.Yes.has(c, j), +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +hq: B.IsQuan(q), +hl: K.Yes(Ch.Quan.is_live(q)), +k: Ch.Cod, +D: Bk.Term, +P0: Bk.Term, +pk: B.CodIs(c, w, k, P0),
  +ks: List<&2, Mg.Name>, +rd: St.May<m, Su.Both<MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, K.Yes(Th.Names.has(ks, Nm(c, j)))>>, -r: S.St & U32, z: St.Ran<c, w, m, r, X0 => Sl.Tight(X0), X0 => {X0 == Bk.Term.Enu{Th.Names.erase(ks, Nm(c, j))} : Bk.Term}>,
  u: Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, Bk.Term.All{Mg.Quan.of(q), D, P0}, Q>
) -> J.Stepped<c, w, m, Ch.Mat.rest(r, j, q, cx, h, b, k), Q>:
  match z:
    case St.Ran{w2, +m2, +e2, +E2, er, +ok, +la, pe, _, te, eE}:
      -t1 = K.Yes(Th.Names.has(ks, Nm(c, j)))
      %Equal.sym(S.St & U32, r, (St.st(m2), e2), er) : J.Stepped<c, w, m, Ch.Mat.rest(_, j, q, cx, h, b, k), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Mat.arms(Ch.Cod.of(St.st(m2), k, S.Ref.lab(j)), e2, q, cx, h, b, k), Q,
        mat_arms(c, ba, w2, m2, cx, cs, xs, Q, Nm(c, j), h, b, H, M, Sl.is_later(c, w, m, w2, m2, la, h, H, ph), Sl.is_later(c, w, m, w2, m2, la, b, M, pm), q, hq, hl, k, D, P0, B.cod_later(c, w, m, w2, m2, la, k, P0, pk), ks, e2, E2, pe, te,
          B.may_two(m2, Su.Both<MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, t1>, {E2 == Bk.Term.Enu{Th.Names.erase(ks, Nm(c, j))} : Bk.Term}, Arms1<c, D, Nm(c, j), ks, E2>,
            a => f => {\{Su.Both: r2 => h2 => Arms1{r2, h2, f}; \{}} : @a2: Su.Both<MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, t1> -> Arms1<c, D, Nm(c, j), ks, E2>}(a), Sl.may_later(w, m, w2, m2, Su.Both<MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, t1>, la, rd), eE),
          Ch.Cod.of(St.st(m2), k, S.Ref.lab(j)),
          Cd.cod_go(c, hc, k, w2, m2, ok, P0, B.cod_later(c, w, m, w2, m2, la, k, P0, pk), S.Ref.lab(j), Bk.Term.Lab{Nm(c, j)}, Sl.is_lab(c, w2, j, hj, Sto.name_small(c, w2, m2, ok, j, hj)), {==}),
          Lm.headed_later(c, w, m, w2, m2, la, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, Bk.Term.All{Mg.Quan.of(q), D, P0}, Q, u)))

def mat_if(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: St.Yes.has(c, j), +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +k: Ch.Cod, +D: Bk.Term, +t: U32, +hx: K.Yes(S.Ref.is(t, S.K.ENU())),
  +ks: List<&2, Mg.Name>, pt: St.Is(c, w, t, Bk.Term.Enu{ks}), rd: St.May<m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>>,
  +v: Bool, x: St.If<v, St.May<m, K.Yes(Th.Names.has(ks, Nm(c, j)))>>, +eb: {Bool.and(v, Ch.Quan.is_live(q)) == b0 : Bool}, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Mat.if(b0, St.st(m), t, j, q, cx, h, b, k), Q>:
  match b0:
    case False{}:
      J.no(c, w, m, ok, Q)
    case True{}:
      match u:
        case Ready.no{e}:
          Re.true_no(J.Stepped<c, w, m, Ch.Mat.rest(S.Labels.erase(St.st(m), t, j), j, q, cx, h, b, k), Q>, Ch.Quan.is_live(q), e, K.and.r(v, Ch.Quan.is_live(q), eb))
        case Ready.yes{+P0, hq, pk, u2}:
          -t1 = Th.Names.has(ks, Nm(c, j))
          mat_rest(c, hc, ba, w, m, cx, cs, xs, Q, j, hj, h, b, H, M, ph, pm, q, hq, K.and.r(v, Ch.Quan.is_live(q), eb), k, D, P0, pk, ks, B.may_two(m, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, {t1 == b0 : Bool}, Su.Both<MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, {t1 == b0 : Bool}>, a => h => Su.Both{a, h}, rd, P.if_get(St.May<m, {t1 == b0 : Bool}>, (%K.and.l(v, Ch.Quan.is_live(q), eb) : St.If<_, St.May<m, {t1 == b0 : Bool}>>; x))), S.Labels.erase(St.st(m), t, j), Sto2.enum_ran(c, w, m, S.Labels.erase.go(S.Steps.of(t), S.Erase.at(S.Row.view(St.st(m), t), U32.is_zero(S.Ref.at(t)), j), j), Th.Names.erase(ks, Mg.Names.get(St.Ctx.N(c), j)), hc, Sto2.erase_go(S.Steps.of(t), c, w, m, ok, t, j, ks, Sto2.labs_of(St.Ctx.N(c), w, t, ks, pt, hx), hj, hc)), u2)

def mat_got(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: St.Yes.has(c, j), +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), +q: U32, +k: Ch.Cod, +D: Bk.Term,
  -g: Ch.Got, p: T.GotIs<c, w, m, g, D>, u: Ready<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q>
) -> J.Stepped<c, w, m, Ch.Mat.got(g, j, q, cx, h, b, k), Q>:
  match p:
    case T.GotIs{+w2, +m2, +t, +e, +R0, er, +ok, +la, pv, so}:
      -t1 = S.Labels.has(St.st(m2), t, j)
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, er) : J.Stepped<c, w, m, Ch.Mat.got(_, j, q, cx, h, b, k), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Mat.has(Ch.Has.enum(S.Ref.is(t, 20), St.st(m2), t, j), t, j, q, cx, h, b, k), Q,
        By.bool.of(S.Ref.is(t, 20), b0 => J.Stepped<c, w2, m2, Ch.Mat.has(Ch.Has.enum(b0, St.st(m2), t, j), t, j, q, cx, h, b, k), Q>, +eb => {\{Wt.Enumed: +ks => +pt => eR => {\{St.Said: w22 => +m22 => +v => er2 => ok2 => +la2 => x2 => (%Equal.sym(S.St & Bool, t1, (St.st(m22), v), er2) : J.Stepped<c, w2, m2, Ch.Mat.has(_, t, j, q, cx, h, b, k), Q>; J.step_from(c, w2, m2, w22, m22, la2, Ch.Mat.if(Bool.and(v, Ch.Quan.is_live(q)), St.st(m22), t, j, q, cx, h, b, k), Q, mat_if(Bool.and(v, Ch.Quan.is_live(q)), c, hc, ba, w22, m22, ok2, cx, cs, xs, Q, j, hj, h, b, H, M, Sl.is_later(c, w2, m2, w22, m22, la2, h, H, Sl.is_later(c, w, m, w2, m2, la, h, H, ph)), Sl.is_later(c, w2, m2, w22, m22, la2, b, M, Sl.is_later(c, w, m, w2, m2, la, b, M, pm)), q, k, D, t, eb, ks, Sl.is_later(c, w2, m2, w22, m22, la2, t, Bk.Term.Enu{ks}, pt), Sl.may_later(w2, m2, w22, m22, MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, la2, (%eR : St.May<m2, MF.Run<St.Ctx.ds(c), D, _>>; so)), v, x2, {==}, ready_later(c, w2, m2, w22, m22, la2, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q, ready_later(c, w, m, w2, m2, la, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, q, D, k, Q, u))))); \{}} : @x3: St.Said<c, w2, m2, t1, K.Yes(Th.Names.has(ks, Nm(c, j)))> -> J.Stepped<c, w2, m2, Ch.Mat.has(t1, t, j, q, cx, h, b, k), Q>}(Sl.labels_has(c, w2, m2, ok, t, j, ks, pt, eb)); \{}} : @p2: Wt.Enumed<c, w2, t, R0> -> J.Stepped<c, w2, m2, Ch.Mat.has(t1, t, j, q, cx, h, b, k), Q>}(Wt.enum_of(c, w2, t, e, R0, eb, pv)), eb => J.no(c, w2, m2, ok, Q)))

def mat(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +j: U32, +hj: St.Yes.has(c, j), +h: U32, +b: U32, +H: Bk.Term, +M: Bk.Term, ph: St.Is(c, w, h, H), pm: St.Is(c, w, b, M), -r: Ch.Fun, u: Funned<c, w, m, cx, cs, xs, Bk.Term.Mat{Nm(c, j), H, M}, r, Q>
) -> J.Stepped<c, w, m, Ch.Mat.fun(r, j, cx, h, b), Q>:
  match u:
    case Funned{w2, +m2, +q, +d, +e, +k, +D, er, +ok, +la, pd, u}:
      %Equal.sym(Ch.Fun, r, Ch.Fun{St.st(m2), q, d, e, k}, er) : J.Stepped<c, w, m, Ch.Mat.fun(_, j, cx, h, b), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Mat.got(Ch.Got.type(St.st(m2), d, e), j, q, cx, h, b, k), Q,
        mat_got(c, hc, ba, w2, m2, cx, cs, xs, Q, j, hj, h, b, H, M, Sl.is_later(c, w, m, w2, m2, la, h, H, ph), Sl.is_later(c, w, m, w2, m2, la, b, M, pm), q, k, D, Ch.Got.type(St.st(m2), d, e),
          T.got_type(c, w2, m2, ok, hc, ba, d, e, D, pd), u))

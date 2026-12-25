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

# Σ against its kind
# ==================

# G is a kind of types
type Kinds<-c: St.Ctx, -Y: Bk.Term, -G: Bk.Term> is Data:
  Kinds{g: Bk.Term, r: MF.Run<St.Ctx.ds(c), Y, G>, e: {G == Bk.Term.Typ{g} : Bk.Term}}

type IsTyp<-R0: Bk.Term> is Data:
  IsTyp{g: Bk.Term, e: {R0 == Bk.Term.Typ{g} : Bk.Term}}

def typ_row(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -t: U32, -T0: Bk.Term, +es: List<&2, Bk.Term>, -R0: Bk.Term, eT: {R0 == Ev.Term.subst(T0, es, 0n) : Bk.Term}, r: T.Row1<c, w, m, t, 19n, T0>) -> IsTyp<R0>:
  match r:
    case T.Row1{n, a, b, d, +V, ev, pa, eq}:
      IsTyp{J.At(V, es), (%eq : {R0 == Ev.Term.subst(_, es, 0n) : Bk.Term}; eT)}

def typ_of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, -e: List<&2, U32>, -R0: Bk.Term, h: {S.Ref.is(t, 19) == True{} : Bool}, p: B.Valued<c, w, t, e, R0>) -> IsTyp<R0>:
  match p:
    case B.Valued{+T0, +es, +pt, _, _, eT}:
      typ_row(c, w, m, t, T0, es, R0, eT, T.row1(c, w, m, ok, t, T0, pt, 19n, T.kind_is(t, 19, h), {==}))

def kinds_is(-c: St.Ctx, -Y: Bk.Term, -R0: Bk.Term, -G: Bk.Term, k: IsTyp<R0>, r: MF.Run<St.Ctx.ds(c), Y, R0>, +e: {G == R0 : Bk.Term}) -> Kinds<c, Y, G>:
  match k:
    case IsTyp{g, et}:
      Kinds{g, (%Equal.sym(Bk.Term, G, R0, e) : MF.Run<St.Ctx.ds(c), Y, _>; r), Equal.trans(Bk.Term, G, R0, Bk.Term.Typ{g}, e, et)}

def low_kind(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +l: Nat, +Y: Bk.Term, +G: Bk.Term, k: Kinds<c, Y, G>, h: FT.Below(l, Y)) -> FT.Below(l, G):
  match k:
    case Kinds{g, r, _}:
      Fr.run_below(St.Ctx.ds(c), Y, G, r, so, l, h)

def sig_soft_a(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +q: Bk.Quan, +A: Bk.Term, +D: Bk.Term, +Y: Bk.Term, +G: Bk.Term, s: J.Soft<c, cs, Bk.Term.Sig{q, A, D}, Y>, k: Kinds<c, Y, G>) -> J.Soft<c, cs, A, Th.Term.kindof(q, G)>:
  match s:
    case J.Soft{g, x, y}:
      J.Soft{g, K.and.l(Mg.Term.below(A, FT.Cells.len(cs)), Mg.Term.below(D, FT.Cells.len(cs)), x), P.kindof_low(q, G, FT.Cells.len(cs), low_kind(c, so, FT.Cells.len(cs), Y, G, k, y))}

def sig_soft_b(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +A: Bk.Term, +D: Bk.Term, +Y: Bk.Term, +G: Bk.Term, s: J.Soft<c, cs, Bk.Term.Sig{q, A, Ev.Term.subst(D, xs, 1n)}, Y>, k: Kinds<c, Y, G>) ->
  J.Soft<c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), A}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), G>:
  match s:
    case J.Soft{g, +x, y}:
      P.soft_bind(c, cs, xs, A, D, G, g, K.and.l(Mg.Term.below(A, FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(D, xs, 1n), FT.Cells.len(cs)), x), K.and.r(Mg.Term.below(A, FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(D, xs, 1n), FT.Cells.len(cs)), x),
        FT.below_more(FT.Cells.len(cs), G, low_kind(c, so, FT.Cells.len(cs), Y, G, k, y)))

def sig_typ(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +A: Bk.Term, +D: Bk.Term, +Y: Bk.Term, +g: Bk.Term, bD: FT.Below(FT.Cells.len(cs), Ev.Term.subst(D, xs, 1n)), bg: FT.Below(FT.Cells.len(cs), Bk.Term.Typ{g}),
  r: MF.Run<St.Ctx.ds(c), Y, Bk.Term.Typ{g}>, p: Su.Both<J.Holds(c, cs, J.At(A, xs), Th.Term.kindof(q, Bk.Term.Typ{g})), J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(A, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Bk.Term.Typ{g})>
) -> J.Holds(c, cs, J.At(Bk.Term.Sig{q, A, D}, xs), Y):
  match p:
    case Su.Both{p1, p2}:
      R.back(c, so, cs, J.At(Bk.Term.Sig{q, A, D}, xs), Y, Bk.Term.Typ{g}, r, R.sig(c, cs, xs, q, A, D, g, bD, bg, p1, p2))

def sig_is(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +A: Bk.Term, +D: Bk.Term, +Y: Bk.Term, +G: Bk.Term, s: Su.Both<J.Soft<c, cs, J.At(Bk.Term.Sig{q, A, D}, xs), Y>, Kinds<c, Y, G>>,
  p: Su.Both<J.Holds(c, cs, J.At(A, xs), Th.Term.kindof(q, G)), J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(A, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), G)>
) -> J.Holds(c, cs, J.At(Bk.Term.Sig{q, A, D}, xs), Y):
  match s:
    case Su.Both{J.Soft{_, x, y}, Kinds{+g, +r, +e}}:
      sig_typ(c, so, cs, xs, q, A, D, Y, g, K.and.r(Mg.Term.below(J.At(A, xs), FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(D, xs, 1n), FT.Cells.len(cs)), x),
        (%e : FT.Below(FT.Cells.len(cs), _); Fr.run_below(St.Ctx.ds(c), Y, G, r, so, FT.Cells.len(cs), y)), (%e : MF.Run<St.Ctx.ds(c), Y, _>; r),
        (%e : Su.Both<J.Holds(c, cs, J.At(A, xs), Th.Term.kindof(q, _)), J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(A, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), _)>; p))

def sig_go(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Room(cx), -y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, hq: B.IsQuan(q), +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), +g: U32, +G: Bk.Term, +pg: St.Is(c, w, g, G), +tg: Sl.Tight(G), +k: St.May<m, Kinds<c, Y, G>>,
  u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Sig{Mg.Quan.of(q), A, D}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.both{St.st(m), cx, a, Ch.Ex.of(Ch.Kind.of(q, g)), Ch.Cx.bind(cx, a, Ch.Cx.e(cx)), b, Ch.Ex.of(g)}, Q>:
  match u:
    case P.ToCheck{+px, +cv, _, +so, back}:
      J.step(c, w, m, ok, Ch.Job.both{St.st(m), cx, a, Ch.Ex.of(Ch.Kind.of(q, g)), Ch.Cx.bind(cx, a, Ch.Cx.e(cx)), b, Ch.Ex.of(g)}, Q,
        J.JobIs.both{cx, a, Ch.Ex.of(Ch.Kind.of(q, g)), cs, xs, A, Th.Term.kindof(Mg.Quan.of(q), G),
          Ch.Cx.bind(cx, a, Ch.Cx.e(cx)), b, Ch.Ex.of(g), Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(A, xs)}, cs}, Con{Fr.Term.free(FT.Cells.len(cs)), xs}, D, G, {==},
          J.Asks{px, pa, T.bind_a(A, D, P.len(xs), cv), P.kind_ty(q, hq, c, w, g, G, T.valued_tight(c, w, g, G, pg, tg), P.ty_t1(c, w, m, ok, ba), P.ty_t2(c, w, m, ok, ba)),
            B.may_two(m, J.Soft<c, cs, J.At(Bk.Term.Sig{Mg.Quan.of(q), A, D}, xs), Y>, Kinds<c, Y, G>, J.Soft<c, cs, J.At(A, xs), Th.Term.kindof(Mg.Quan.of(q), G)>,
              s => k => sig_soft_a(c, P.solid(c, ba), cs, Mg.Quan.of(q), J.At(A, xs), Ev.Term.subst(D, xs, 1n), Y, G, s, k), so, k)},
          J.Asks{X.cx_bind(c, w, cx, cs, xs, px, ro, a, Ch.Cx.e(cx), J.At(A, xs), B.Valued{A, xs, pa, X.cx_env(c, w, cx, cs, xs, px), T.bind_a(A, D, P.len(xs), cv), {==}}),
            pb, T.bind_b(A, D, P.len(xs), cv), T.valued_tight(c, w, g, G, pg, tg),
            B.may_two(m, J.Soft<c, cs, J.At(Bk.Term.Sig{Mg.Quan.of(q), A, D}, xs), Y>, Kinds<c, Y, G>, J.Soft<c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(A, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), G>,
              s => k => sig_soft_b(c, P.solid(c, ba), cs, xs, Mg.Quan.of(q), J.At(A, xs), D, Y, G, s, k), so, k)},
          P.shown(w, m, J.Holds(c, cs, J.At(Bk.Term.Sig{Mg.Quan.of(q), A, D}, xs), Y), Q, back,
            Su.Both<J.Soft<c, cs, J.At(Bk.Term.Sig{Mg.Quan.of(q), A, D}, xs), Y>, Kinds<c, Y, G>>,
            B.may_two(m, J.Soft<c, cs, J.At(Bk.Term.Sig{Mg.Quan.of(q), A, D}, xs), Y>, Kinds<c, Y, G>, Su.Both<J.Soft<c, cs, J.At(Bk.Term.Sig{Mg.Quan.of(q), A, D}, xs), Y>, Kinds<c, Y, G>>, a => b => Su.Both{a, b}, so, k),
            Su.Both<J.Holds(c, cs, J.At(A, xs), Th.Term.kindof(Mg.Quan.of(q), G)), J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(A, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), G)>,
            s => p => sig_is(c, P.solid(c, ba), cs, xs, Mg.Quan.of(q), A, D, Y, G, s, p))})

def sig_inst(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +ro: X.Room(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, +hq: B.IsQuan(q), +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, D), +R0: Bk.Term, +kt: IsTyp<R0>, +r: St.May<m, MF.Run<St.Ctx.ds(c), Y, R0>>,
  -v: S.St & U32, z: St.Ran<c, w, m, v, G => Sl.Tight(G), G => {G == R0 : Bk.Term}>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Sig{Mg.Quan.of(q), A, D}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Sig.kind(v, q, cx, a, b), Q>:
  match z:
    case St.Ran{w2, +m2, +g, +G, ev, +ok, +la, +pg, _, +tg, +eG}:
      %Equal.sym(S.St & U32, v, (St.st(m2), g), ev) : J.Stepped<c, w, m, Ch.Sig.kind(_, q, cx, a, b), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.both{St.st(m2), cx, a, Ch.Ex.of(Ch.Kind.of(q, g)), Ch.Cx.bind(cx, a, Ch.Cx.e(cx)), b, Ch.Ex.of(g)}, Q,
        sig_go(c, ba, w2, m2, ok, cx, ro, y, cs, xs, Y, Q, q, hq, a, b, A, D, Sl.is_later(c, w, m, w2, m2, la, a, A, pa), Sl.is_later(c, w, m, w2, m2, la, b, D, pb), g, G, pg, tg,
          B.may_two(m2, MF.Run<St.Ctx.ds(c), Y, R0>, {G == R0 : Bk.Term}, Kinds<c, Y, G>, r => e => kinds_is(c, Y, R0, G, kt, r, e), Sl.may_later(w, m, w2, m2, MF.Run<St.Ctx.ds(c), Y, R0>, la, r), eG),
          P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Bk.Term.Sig{Mg.Quan.of(q), A, D}, Y, Q, u)))

def sig_if(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +ro: X.Room(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, +hq: B.IsQuan(q), +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, D), +t: U32, eb: {S.Ref.is(t, 19) == b0 : Bool}, +e: List<&2, U32>, +R0: Bk.Term, +pv: B.Valued<c, w, t, e, R0>, +r: St.May<m, MF.Run<St.Ctx.ds(c), Y, R0>>,
  u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Sig{Mg.Quan.of(q), A, D}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Sig.kind.if(b0, St.st(m), t, e, q, cx, a, b), Q>:
  match b0:
    case False{}:
      J.no(c, w, m, ok, Q)
    case True{}:
      sig_inst(c, ba, w, m, cx, ro, y, cs, xs, Y, Q, q, hq, a, b, A, D, pa, pb, R0, typ_of(c, w, m, ok, t, e, R0, eb, pv), r, E.Inst.of(St.st(m), t, e), T.inst_valued(c, w, m, ok, hc, t, e, R0, pv), u)

def sig(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +cx: Ch.Cx, +ro: X.Room(cx), +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, +hq: B.IsQuan(q), +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, D), -r: Ch.Got, g: Wt.Wanted<c, w, m, r, Y>,
  u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Sig{Mg.Quan.of(q), A, D}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Sig.kind.got(r, q, cx, a, b), Q>:
  match g:
    case Wt.Wanted.none{er, ok}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m), 0, Nil{}}, er) : J.Stepped<c, w, m, Ch.Sig.kind.got(_, q, cx, a, b), Q>
      J.no(c, w, m, ok, Q)
    case Wt.Wanted.is{T.GotIs{w2, +m2, +t, +e, +R0, er, +ok, +la, +pv, +so}}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m2), t, e}, er) : J.Stepped<c, w, m, Ch.Sig.kind.got(_, q, cx, a, b), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Sig.kind.if(S.Ref.is(t, 19), St.st(m2), t, e, q, cx, a, b), Q,
        sig_if(S.Ref.is(t, 19), c, hc, ba, w2, m2, ok, cx, ro, y, cs, xs, Y, Q, q, hq, a, b, A, D, Sl.is_later(c, w, m, w2, m2, la, a, A, pa), Sl.is_later(c, w, m, w2, m2, la, b, D, pb), t, {==}, e, R0, pv, so,
          P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Bk.Term.Sig{Mg.Quan.of(q), A, D}, Y, Q, u)))

# Pairs
# =====

def tup_soft_a(+c: St.Ctx, +cs: FT.Cells(), +q: Bk.Quan, +A: Bk.Term, +Z: Bk.Term, +D: Bk.Term, +K0: Bk.Term, s: J.Soft<c, cs, Bk.Term.Tup{q, A, Z}, Bk.Term.Sig{q, D, K0}>) -> J.Soft<c, cs, A, D>:
  match s:
    case J.Soft{g, x, y}:
      J.Soft{g, K.and.l(Mg.Term.below(A, FT.Cells.len(cs)), Mg.Term.below(Z, FT.Cells.len(cs)), x), K.and.l(Mg.Term.below(D, FT.Cells.len(cs)), Mg.Term.below(K0, FT.Cells.len(cs)), y)}

def tup_soft_b(+c: St.Ctx, +cs: FT.Cells(), +q: Bk.Quan, +A: Bk.Term, +Z: Bk.Term, +D: Bk.Term, +K0: Bk.Term, +X0: Bk.Term, s: J.Soft<c, cs, Bk.Term.Tup{q, A, Z}, Bk.Term.Sig{q, D, K0}>, e: {Ev.Term.inst(K0, X0) == Ev.Term.inst(K0, A) : Bk.Term}) -> J.Soft<c, cs, Z, Ev.Term.inst(K0, X0)>:
  match s:
    case J.Soft{g, +x, y}:
      J.Soft{g, K.and.r(Mg.Term.below(A, FT.Cells.len(cs)), Mg.Term.below(Z, FT.Cells.len(cs)), x),
        V.low_inst(FT.Cells.len(cs), K0, X0, A, e, K.and.r(Mg.Term.below(D, FT.Cells.len(cs)), Mg.Term.below(K0, FT.Cells.len(cs)), y), K.and.l(Mg.Term.below(A, FT.Cells.len(cs)), Mg.Term.below(Z, FT.Cells.len(cs)), x))}

def tup_is(
  +c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +A: Bk.Term, +Z: Bk.Term, +D: Bk.Term, +K0: Bk.Term, +X0: Bk.Term, e: {Ev.Term.inst(K0, X0) == Ev.Term.inst(K0, J.At(A, xs)) : Bk.Term},
  p: Su.Both<J.Holds(c, cs, J.At(A, xs), D), J.Holds(c, cs, J.At(Z, xs), Ev.Term.inst(K0, X0))>
) -> J.Holds(c, cs, J.At(Bk.Term.Tup{q, A, Z}, xs), Bk.Term.Sig{q, D, K0}):
  match p:
    case Su.Both{p1, p2}:
      R.tup(c, cs, xs, q, A, Z, D, K0, p1, (%e : J.Holds(c, cs, J.At(Z, xs), _); p2))

def tup_go(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: Bk.Quan, +a: U32, +b: U32, +A: Bk.Term, +Z: Bk.Term, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, Z), +named: Bool, +d: U32, +p: U32, +e: List<&2, U32>, +D: Bk.Term, +K0: Bk.Term, pd: B.Valued<c, w, d, e, D>, pk: B.AtIs<c, w, named, p, e, K0>,
  +x: U32, +X0: Bk.Term, px: St.Is(c, w, x, X0), tx: Sl.Tight(X0), +eq: St.May<m, {Ev.Term.inst(K0, X0) == Ev.Term.inst(K0, J.At(A, xs)) : Bk.Term}>, h: Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Tup{q, A, Z}, Bk.Term.Sig{q, D, K0}, Q>
) -> J.Stepped<c, w, m, Ch.Job.both{St.st(m), cx, a, Ch.Ex.ty{d, e}, cx, b, Ch.Ex.ty{p, Con{x, e}}}, Q>:
  match h:
    case Lm.Headed{+pc, +cv, +so, back}:
      J.step(c, w, m, ok, Ch.Job.both{St.st(m), cx, a, Ch.Ex.ty{d, e}, cx, b, Ch.Ex.ty{p, Con{x, e}}}, Q,
        J.JobIs.both{cx, a, Ch.Ex.ty{d, e}, cs, xs, A, D, cx, b, Ch.Ex.ty{p, Con{x, e}}, cs, xs, Z, Ev.Term.inst(K0, X0), {==},
          J.Asks{pc, pa, Fr.most_l(Mg.Term.loose(A), Mg.Term.loose(Z), P.len(xs), cv), pd,
            B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.Tup{q, A, Z}, xs), Bk.Term.Sig{q, D, K0}>, J.Soft<c, cs, J.At(A, xs), D>, s => tup_soft_a(c, cs, q, J.At(A, xs), J.At(Z, xs), D, K0, s), so)},
          J.Asks{pc, pb, Fr.most_r(Mg.Term.loose(A), Mg.Term.loose(Z), P.len(xs), cv), V.at_valued(c, w, named, p, e, K0, pk, x, X0, px, tx),
            B.may_two(m, J.Soft<c, cs, J.At(Bk.Term.Tup{q, A, Z}, xs), Bk.Term.Sig{q, D, K0}>, {Ev.Term.inst(K0, X0) == Ev.Term.inst(K0, J.At(A, xs)) : Bk.Term}, J.Soft<c, cs, J.At(Z, xs), Ev.Term.inst(K0, X0)>,
              s => e => tup_soft_b(c, cs, q, J.At(A, xs), J.At(Z, xs), D, K0, X0, s, e), so, eq)},
          P.shown(w, m, J.Holds(c, cs, J.At(Bk.Term.Tup{q, A, Z}, xs), Bk.Term.Sig{q, D, K0}), Q, back, {Ev.Term.inst(K0, X0) == Ev.Term.inst(K0, J.At(A, xs)) : Bk.Term}, eq,
            Su.Both<J.Holds(c, cs, J.At(A, xs), D), J.Holds(c, cs, J.At(Z, xs), Ev.Term.inst(K0, X0))>, e => p => tup_is(c, cs, xs, q, A, Z, D, K0, X0, e, p))})

# the hard facts of the parts of a type, later
def at_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +named: Bool, +p: U32, +e: List<&2, U32>, -K0: Bk.Term, k: B.AtIs<c, w, named, p, e, K0>) -> B.AtIs<c, w2, named, p, e, K0>:
  B.cod_later(c, w, m, w2, m2, la, Ch.Cod.at{named, p, e}, K0, k)

def tup_value(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: Bk.Quan, +a: U32, +b: U32, +A: Bk.Term, +Z: Bk.Term, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, Z), +named: Bool, +d: U32, +p: U32, +e: List<&2, U32>, +D: Bk.Term, +K0: Bk.Term, pd: B.Valued<c, w, d, e, D>, pk: B.AtIs<c, w, named, p, e, K0>,
  -r: S.St & U32, z: Cd.Tupled<c, w, m, r, K0, J.At(A, xs)>, h: Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Tup{q, A, Z}, Bk.Term.Sig{q, D, K0}, Q>
) -> J.Stepped<c, w, m, Ch.Tup.parts(r, cx, a, b, d, p, e), Q>:
  match z:
    case Cd.Tupled{w2, +m2, +x, +X0, er, +ok, +la, px, tx, eq}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), er) : J.Stepped<c, w, m, Ch.Tup.parts(_, cx, a, b, d, p, e), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.both{St.st(m2), cx, a, Ch.Ex.ty{d, e}, cx, b, Ch.Ex.ty{p, Con{x, e}}}, Q,
        tup_go(c, w2, m2, ok, cx, cs, xs, Q, q, a, b, A, Z, Sl.is_later(c, w, m, w2, m2, la, a, A, pa), Sl.is_later(c, w, m, w2, m2, la, b, Z, pb), named, d, p, e, D, K0,
          B.valued_later(c, w, m, w2, m2, la, d, e, D, pd), at_later(c, w, m, w2, m2, la, named, p, e, K0, pk), x, X0, px, tx, eq, Lm.headed_later(c, w, m, w2, m2, la, cx, cs, xs, Bk.Term.Tup{q, A, Z}, Bk.Term.Sig{q, D, K0}, Q, h)))

def tup_px(
  +c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: Bk.Quan, +a: U32, +b: U32, +A: Bk.Term, +Z: Bk.Term, +pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, Z), +named: Bool, +d: U32, +p: U32, +e: List<&2, U32>, +D: Bk.Term, +K0: Bk.Term, pd: B.Valued<c, w, d, e, D>, +pk: B.AtIs<c, w, named, p, e, K0>,
  h: Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Tup{q, A, Z}, Bk.Term.Sig{q, D, K0}, Q>
) -> J.Stepped<c, w, m, Ch.Tup.parts(Ch.Cx.value(named, St.st(m), cx, a), cx, a, b, d, p, e), Q>:
  match h:
    case Lm.Headed{+pc, +cv, so, back}:
      tup_value(c, w, m, cx, cs, xs, Q, q, a, b, A, Z, pa, pb, named, d, p, e, D, K0, pd, pk, Ch.Cx.value(named, St.st(m), cx, a),
        V.cx_value(named, c, hc, w, m, ok, cx, cs, xs, pc, p, e, K0, pk, a, A, pa, Fr.most_l(Mg.Term.loose(A), Mg.Term.loose(Z), P.len(xs), cv)), Lm.Headed{pc, cv, so, back})

def tup_if(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, +r0: U32, eb: {U32.is_eq(q, r0) == b0 : Bool}, +a: U32, +b: U32, +A: Bk.Term, +Z: Bk.Term, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, Z), +named: Bool, +d: U32, +p: U32, +e: List<&2, U32>, +D: Bk.Term, +K0: Bk.Term, +pd: B.Valued<c, w, d, e, D>, +pk: B.AtIs<c, w, named, p, e, K0>,
  h: Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Tup{Mg.Quan.of(q), A, Z}, Bk.Term.Sig{Mg.Quan.of(r0), D, K0}, Q>
) -> J.Stepped<c, w, m, Ch.Tup.if(b0, St.st(m), named, cx, a, b, d, p, e), Q>:
  match b0:
    case False{}:
      J.no(c, w, m, ok, Q)
    case True{}:
      tup_px(c, hc, w, m, ok, cx, cs, xs, Q, Mg.Quan.of(q), a, b, A, Z, pa, pb, named, d, p, e, D, K0, pd, pk,
        (%Equal.sym(U32, q, r0, NO.eq.of(q, r0, eb)) : Lm.Headed<c, w, m, cx, cs, xs, Bk.Term.Tup{Mg.Quan.of(q), A, Z}, Bk.Term.Sig{Mg.Quan.of(_), D, K0}, Q>; h))

def tup(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, -y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, hq: B.IsQuan(q), +a: U32, +b: U32, +A: Bk.Term, +Z: Bk.Term, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, Z), -r: Ch.Sig, g: T.SigGot<c, w, m, r, Y>,
  u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Tup{Mg.Quan.of(q), A, Z}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Tup.sig(r, q, cx, a, b), Q>:
  match g:
    case T.SigGot.no{w2, +m2, named, d, p, e, er, ok, la}:
      %Equal.sym(Ch.Sig, r, Ch.Sig{St.st(m2), 4, named, d, p, e}, er) : J.Stepped<c, w, m, Ch.Tup.sig(_, q, cx, a, b), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Tup.if(U32.is_eq(q, 4), St.st(m2), named, cx, a, b, d, p, e), Q,
        (%Qn.not_four(q, hq) : J.Stepped<c, w2, m2, Ch.Tup.if(_, St.st(m2), named, cx, a, b, d, p, e), Q>; J.no(c, w2, m2, ok, Q)))
    case T.SigGot.yes{w2, +m2, +r0, +named, +d, +p, +e, +D, +K0, er, +ok, +la, hr, pd, pk, so}:
      %Equal.sym(Ch.Sig, r, Ch.Sig{St.st(m2), r0, named, d, p, e}, er) : J.Stepped<c, w, m, Ch.Tup.sig(_, q, cx, a, b), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Tup.if(U32.is_eq(q, r0), St.st(m2), named, cx, a, b, d, p, e), Q,
        tup_if(U32.is_eq(q, r0), c, hc, w2, m2, ok, cx, cs, xs, Q, q, r0, {==}, a, b, A, Z, Sl.is_later(c, w, m, w2, m2, la, a, A, pa), Sl.is_later(c, w, m, w2, m2, la, b, Z, pb), named, d, p, e, D, K0, pd, pk,
          Lm.check_run(c, ba, w, m, w2, m2, la, cx, y, cs, xs, Bk.Term.Tup{Mg.Quan.of(q), A, Z}, Y, Bk.Term.Sig{Mg.Quan.of(r0), D, K0}, Q, so, u)))

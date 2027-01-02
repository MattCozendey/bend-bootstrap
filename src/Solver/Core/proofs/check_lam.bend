import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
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

# λ against ∀
# ===========

# the parts of a type after its head: R0 is ∀ or Σ
def all_dom(+l: Nat, +q: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, h: FT.Below(l, Bk.Term.All{q, D, K0})) -> FT.Below(l, D):
  K.and.l(Mg.Term.below(D, l), Mg.Term.below(K0, l), h)

def all_cod(+l: Nat, +q: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, h: FT.Below(l, Bk.Term.All{q, D, K0})) -> FT.Below(l, K0):
  K.and.r(Mg.Term.below(D, l), Mg.Term.below(K0, l), h)

# what is there after the head of the type
type Headed<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -T0: Bk.Term, -R0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  Headed{px: B.CxIs(c, w, cx, cs, xs), cv: Su.Covers(T0, xs), so: St.May<m, J.Soft<c, cs, J.At(T0, xs), R0>>, back: J.Fin(w, m, J.Holds(c, cs, J.At(T0, xs), R0), Q)}

def headed_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +R0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  h: Headed<c, w, m, cx, cs, xs, T0, R0, Q>
) -> Headed<c, w2, m2, cx, cs, xs, T0, R0, Q>:
  match h:
    case Headed{px, cv, so, back}:
      Headed{B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), cv, Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(T0, xs), R0>, la, so), J.fin_later(w, m, w2, m2, la, J.Holds(c, cs, J.At(T0, xs), R0), Q, back)}

# the job with the head of the type
def check_run(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, -y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, +R0: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +r: St.May<m2, MF.Run<St.Ctx.ds(c), Y, R0>>, u: P.ToCheck<c, w, m, cx, y, cs, xs, T0, Y, Q>
) -> Headed<c, w2, m2, cx, cs, xs, T0, R0, Q>:
  match u:
    case P.ToCheck{px, cv, _, so, back}:
      Headed{B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), cv,
        B.may_two(m2, J.Soft<c, cs, J.At(T0, xs), Y>, MF.Run<St.Ctx.ds(c), Y, R0>, J.Soft<c, cs, J.At(T0, xs), R0>, s => r => {\{J.Soft: g => x => y2 => J.Soft{g, x, Fr.run_below(St.Ctx.ds(c), Y, R0, r, P.solid(c, ba), FT.Cells.len(cs), y2)}; \{}} : @s2: J.Soft<c, cs, J.At(T0, xs), Y> -> J.Soft<c, cs, J.At(T0, xs), R0>}(s), Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(T0, xs), Y>, la, so), r),
        P.shown(w2, m2, J.Holds(c, cs, J.At(T0, xs), Y), Q, J.fin_later(w, m, w2, m2, la, J.Holds(c, cs, J.At(T0, xs), Y), Q, back), MF.Run<St.Ctx.ds(c), Y, R0>, r, J.Holds(c, cs, J.At(T0, xs), R0), r2 => p => R.back(c, P.solid(c, ba), cs, J.At(T0, xs), Y, R0, r2, p))}

def lam_soft2(+c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +F: Bk.Term, +p: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, +Y2: Bk.Term,
  s: Su.Both<J.Soft<c, cs, J.At(Bk.Term.Lam{q, F}, xs), Bk.Term.All{p, D, K0}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}>
) -> J.Soft<c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), D}, cs}, J.At(F, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Y2>:
  match s:
    case Su.Both{s, e}:
      match s:
        case J.Soft{g, x, +y}:
          P.soft_bind(c, cs, xs, D, F, Y2, g, all_dom(FT.Cells.len(cs), p, D, K0, y), x,
            (%Equal.sym(Bk.Term, Y2, Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))), e) : FT.Below(1n+FT.Cells.len(cs), _);
              Fr.below_inst(K0, Fr.Term.free(FT.Cells.len(cs)), 1n+FT.Cells.len(cs), FT.below_more(FT.Cells.len(cs), K0, all_cod(FT.Cells.len(cs), p, D, K0, y)), Fr.below_free(FT.Cells.len(cs)))))

def lam_dom(+c: St.Ctx, +cs: FT.Cells(), -X0: Bk.Term, +p: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, -E: Data, s: Su.Both<J.Soft<c, cs, X0, Bk.Term.All{p, D, K0}>, E>) -> Bi.Dom(c, cs, D):
  match s:
    case Su.Both{s, _}:
      match s:
        case J.Soft{g, _, y}:
          J.Soft{g, all_dom(FT.Cells.len(cs), p, D, K0, y), {==}}

def lam_is(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +F: Bk.Term, +p: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, +Y2: Bk.Term, el: {Ev.Quan.lives_as(p, q) == True{} : Bool},
  s: Su.Both<J.Soft<c, cs, J.At(Bk.Term.Lam{q, F}, xs), Bk.Term.All{p, D, K0}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}>,
  p2: Su.Both<Bi.DataOf<c, cs, q, D>, J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), D}, cs}, J.At(F, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Y2)>
) -> J.Holds(c, cs, J.At(Bk.Term.Lam{q, F}, xs), Bk.Term.All{p, D, K0}):
  match s p2:
    case Su.Both{J.Soft{_, x, y}, e} Su.Both{Bi.DataOf{+W, r, pd}, pf}:
      R.lam(c, so, cs, xs, q, p, D, W, F, K0, Y2, e, el, r, pd, x, all_cod(FT.Cells.len(cs), p, D, K0, y), pf)

def lam_go(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +ro: X.Room(cx), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +p: Bk.Quan, +d: U32, +e: List<&2, U32>, +D: Bk.Term, +K0: Bk.Term, +pd: B.Valued<c, w, d, e, D>, +el: {Ev.Quan.lives_as(p, Mg.Quan.of(q)) == True{} : Bool},
  -r: Ch.Want, g: Cd.Went<c, w, m, r, Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs)))>, h: Headed<c, w, m, cx, cs, xs, Bk.Term.Lam{Mg.Quan.of(q), F}, Bk.Term.All{p, D, K0}, Q>
) -> J.Stepped<c, w, m, Ch.Lam.want(r, q, cx, f, d, e), Q>:
  match g h:
    case Cd.Went{+w2, +m2, +y2, +Y2, er, +ok, +la, py, +eY} Headed{+px, cv, +so, back}:
      %Equal.sym(Ch.Want, r, Ch.Want{St.st(m2), y2}, er) : J.Stepped<c, w, m, Ch.Lam.want(_, q, cx, f, d, e), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.bind(St.st(m2), q, cx, d, e, Ch.Cx.bind(cx, d, e), f, y2), Q,
        Bi.bind(c, hc, ba, w2, m2, ok, cx, cs, xs, d, e, q, hq, D, Ch.Cx.bind(cx, d, e), f, y2, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), D}, cs}, Con{Fr.Term.free(FT.Cells.len(cs)), xs}, F, Y2, Q, Bi.Body{B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), B.valued_later(c, w, m, w2, m2, la, d, e, D, pd), B.may_map(m2, Su.Both<J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}>, Bi.Dom(c, cs, D), s => lam_dom(c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), p, D, K0, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}, s), B.may_two(m2, J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}, Su.Both<J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}>, a => b => Su.Both{a, b}, Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, la, so), eY)), J.Asks{X.cx_bind(c, w2, cx, cs, xs, B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), ro, d, e, D, B.valued_later(c, w, m, w2, m2, la, d, e, D, pd)), Sl.is_later(c, w, m, w2, m2, la, f, F, pf), T.bind_b(Bk.Term.Rfl{}, F, P.len(xs), cv), py, B.may_map(m2, Su.Both<J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}>, J.Soft<c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), D}, cs}, J.At(F, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Y2>, s => lam_soft2(c, cs, xs, Mg.Quan.of(q), F, p, D, K0, Y2, s), B.may_two(m2, J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}, Su.Both<J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}>, a => b => Su.Both{a, b}, Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, la, so), eY))}, P.shown(w2, m2, J.Holds(c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}), Q, J.fin_later(w, m, w2, m2, la, J.Holds(c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}), Q, back), Su.Both<J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}>, B.may_two(m2, J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}, Su.Both<J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}>, a => b => Su.Both{a, b}, Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(Bk.Term.Lam{Mg.Quan.of(q), F}, xs), Bk.Term.All{p, D, K0}>, la, so), eY), Su.Both<Bi.DataOf<c, cs, Mg.Quan.of(q), D>, J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), D}, cs}, J.At(F, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Y2)>, s => p2 => lam_is(c, P.solid(c, ba), cs, xs, Mg.Quan.of(q), F, p, D, K0, Y2, el, s, p2))}))

def lam(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +ro: X.Room(cx), -y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), -r: Ch.Fun, g: T.FunGot<c, w, m, r, Y>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.Lam{Mg.Quan.of(q), F}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Lam.fun(r, q, cx, f), Q>:
  match g:
    case T.FunGot.no{w2, +m2, d, e, k, D, er, ok, la, _}:
      %Equal.sym(Ch.Fun, r, Ch.Fun{St.st(m2), 4, d, e, k}, er) : J.Stepped<c, w, m, Ch.Lam.fun(_, q, cx, f), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.no(St.st(m2)), Q, J.no(c, w2, m2, ok, Q))
    case T.FunGot.yes{w2, +m2, +p, +d, +e, +k, +D, +K0, er, +ok, +la, +hp, pd, pk, so}:
      %Equal.sym(Ch.Fun, r, Ch.Fun{St.st(m2), p, d, e, k}, er) : J.Stepped<c, w, m, Ch.Lam.fun(_, q, cx, f), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Lam.if(Bool.and(U32.is_lt(p, 3), U32.is_eq(U32.min(p, 1), U32.min(q, 1))), St.st(m2), q, cx, f, d, e, k), Q,
        {\{True: eb2 => \{Headed: +px => +w3117 => +w3118 => +w3119 => lam_go(c, hc, ba, w2, m2, cx, ro, cs, xs, Q, q, hq, f, F, Sl.is_later(c, w, m, w2, m2, la, f, F, pf), Mg.Quan.of(p), d, e, D, K0, pd, Qn.lives(p, q, hp, hq, eb2), Ch.Cod.of(St.st(m2), k, S.Ref.free(Ch.Cx.l(cx))), Cd.cod_go(c, hc, k, w2, m2, ok, K0, pk, S.Ref.free(Ch.Cx.l(cx)), Fr.Term.free(FT.Cells.len(cs)), X.cx_free(c, w2, cx, cs, xs, px, ro), {==}), Headed{px, w3117, w3118, w3119}); \{}}; \{False: eb2 => _ => J.no(c, w2, m2, ok, Q); \{}}} : @b2: Bool -> @eb2: {Bool.and(U32.is_lt(p, 3), U32.is_eq(U32.min(p, 1), U32.min(q, 1))) == b2 : Bool} -> @h2: Headed<c, w2, m2, cx, cs, xs, Bk.Term.Lam{Mg.Quan.of(q), F}, Bk.Term.All{Mg.Quan.of(p), D, K0}, Q> -> J.Stepped<c, w2, m2, Ch.Lam.if(b2, St.st(m2), q, cx, f, d, e, k), Q>}(Bool.and(U32.is_lt(p, 3), U32.is_eq(U32.min(p, 1), U32.min(q, 1))), {==}, check_run(c, ba, w, m, w2, m2, la, cx, y, cs, xs, Bk.Term.Lam{Mg.Quan.of(q), F}, Y, Bk.Term.All{Mg.Quan.of(p), D, K0}, Q, so, u)))

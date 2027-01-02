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
import ./eval_need.bend as Seval_n
import ../../../Theory/proofs/meta_subst.bend as Met
import ../../../Theory/proofs/typed_open.bend as Typ

# let
# ===

# what is known of the value: V has the type D, and T2 is V
type Valt<-c: St.Ctx, -cs: FT.Cells(), -V: Bk.Term, -D: Bk.Term, -T2: Bk.Term> is Data:
  Valt{b: FT.Below(FT.Cells.len(cs), D), p: J.Holds(c, cs, V, D), e: {T2 == V : Bk.Term}}

def let_is(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +V: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +D: Bk.Term, +T2: Bk.Term,
  s: Su.Both<J.Soft<c, cs, J.At(Bk.Term.Let{q, V, F}, xs), Y>, Valt<c, cs, J.At(V, xs), D, T2>>, p: Su.Both<Bi.DataOf<c, cs, q, D>, J.Holds(c, Con{FT.Cell{T2, D}, cs}, J.At(F, Con{T2, xs}), Y)>
) -> J.Holds(c, cs, J.At(Bk.Term.Let{q, V, F}, xs), Y):
  match s p:
    case Su.Both{J.Soft{_, +x, y}, Valt{_, pv, e}} Su.Both{Bi.DataOf{+W, r, pd}, pf}:
      +t2 = Mg.Term.below(J.At(V, xs), FT.Cells.len(cs))
      +t1 = Ev.Term.subst(F, xs, 1n)
      FT.rule_let(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), q, J.At(V, xs), D, W, t1, Y, pv, r, pd, K.and.l(t2, Mg.Term.below(t1, FT.Cells.len(cs)), x), K.and.r(t2, Mg.Term.below(t1, FT.Cells.len(cs)), x), y, R.holds_is(c, Con{FT.Cell{J.At(V, xs), D}, cs}, J.At(F, Con{J.At(V, xs), xs}), Ev.Term.inst(t1, J.At(V, xs)), Y, Y, R.body_is(F, J.At(V, xs), xs), {==}, (%e : J.Holds(c, Con{FT.Cell{_, D}, cs}, J.At(F, Con{_, xs}), Y); pf)))

# a let's facts, as its job has them
type LetIs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -v: U32, -f: U32, -y: Ch.Ex, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -q: U32, -V: Bk.Term, -F: Bk.Term, -Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  LetIs{
    ro: X.Room(cx), px: B.CxIs(c, w, cx, cs, xs), hq: B.IsQuan(q), pv: St.Is(c, w, v, V), pf: St.Is(c, w, f, F), cv: Su.Covers(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), py: B.ExIs(c, w, y, Y),
    so: St.May<m, J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>>, back: J.Fin(w, m, J.Holds(c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y), Q)}

def let_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +v: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +V: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  u: LetIs<c, w, m, cx, v, f, y, cs, xs, q, V, F, Y, Q>
) -> LetIs<c, w2, m2, cx, v, f, y, cs, xs, q, V, F, Y, Q>:
  match u:
    case LetIs{ro, px, hq, pv, pf, cv, py, so, back}:
      LetIs{ro, B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), hq, Sl.is_later(c, w, m, w2, m2, la, v, V, pv), Sl.is_later(c, w, m, w2, m2, la, f, F, pf), cv, B.ex_later(c, w, m, w2, m2, la, y, Y, py),
        Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>, la, so), J.fin_later(w, m, w2, m2, la, J.Holds(c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y), Q, back)}

# the type of the value
def Typ1(-c: St.Ctx, -cs: FT.Cells(), -V: Bk.Term, -D: Bk.Term) -> Data:
  Su.Both<FT.Below(FT.Cells.len(cs), D), J.Holds(c, cs, V, D)>

def valt_of(-c: St.Ctx, -cs: FT.Cells(), -V: Bk.Term, -D: Bk.Term, -X1: Bk.Term, -T2: Bk.Term, a: Su.Both<Typ1(c, cs, V, D), {X1 == V : Bk.Term}>, e: {T2 == X1 : Bk.Term}) -> Valt<c, cs, V, D, T2>:
  match a:
    case Su.Both{Su.Both{b, p}, e1}:
      Valt{b, p, (%e1 : {T2 == _ : Bk.Term}; e)}

def let_flt(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +v: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +V: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +t: U32, +e: List<&2, U32>, +D: Bk.Term, +pd: B.Valued<c, w, t, e, D>, +X1: Bk.Term, +t1: Sl.Tight(X1), +a: St.May<m, Su.Both<Typ1(c, cs, J.At(V, xs), D), {X1 == J.At(V, xs) : Bk.Term}>>, -r: S.St & U32, z: Sl.made(c, w, m, r, X1), u: LetIs<c, w, m, cx, v, f, y, cs, xs, q, V, F, Y, Q>
) -> J.Stepped<c, w, m, Ch.Let.at(r, q, cx, t, e, f, y), Q>:
  match z:
    case St.Ran{+w2, +m2, +x, +T2, er, +ok, +la, p2, _, md, +e2}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), er) : J.Stepped<c, w, m, Ch.Let.at(_, q, cx, t, e, f, y), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Job.bind(St.st(m2), q, cx, t, e, Ch.Cx.let(cx, x, t, e), f, y), Q,
        {\{LetIs: ro => +px => hq => _ => pf => cv => py => +so => back => Bi.bind(c, hc, ba, w2, m2, ok, cx, cs, xs, t, e, q, hq, D, Ch.Cx.let(cx, x, t, e), f, y, Con{FT.Cell{T2, D}, cs}, Con{T2, xs}, F, Y, Q, Bi.Body{px, B.valued_later(c, w, m, w2, m2, la, t, e, D, pd), B.may_two(m2, J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>, Valt<c, cs, J.At(V, xs), D, T2>, Bi.Dom(c, cs, D), s => v4 => {\{J.Soft: g2 => _ => _ => \{Valt: b3 => _ => _ => J.Soft{g2, b3, {==}}; \{}}; \{}} : @s3: J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y> -> @v3: Valt<c, cs, J.At(V, xs), D, T2> -> Bi.Dom(c, cs, D)}(s, v4), so, B.may_two(m2, Su.Both<Typ1(c, cs, J.At(V, xs), D), {X1 == J.At(V, xs) : Bk.Term}>, {T2 == X1 : Bk.Term}, Valt<c, cs, J.At(V, xs), D, T2>, a => e => valt_of(c, cs, J.At(V, xs), D, X1, T2, a, e), Sl.may_later(w, m, w2, m2, Su.Both<Typ1(c, cs, J.At(V, xs), D), {X1 == J.At(V, xs) : Bk.Term}>, la, a), e2)), J.Asks{X.cx_let(c, w2, cx, cs, xs, px, ro, x, T2, p2, Seval_n.made_tight(T2, X1, md, t1), t, e, D, B.valued_later(c, w, m, w2, m2, la, t, e, D, pd)), pf, T.bind_b(V, F, P.len(xs), cv), py, B.may_two(m2, J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>, Valt<c, cs, J.At(V, xs), D, T2>, J.Soft<c, Con{FT.Cell{T2, D}, cs}, J.At(F, Con{T2, xs}), Y>, s => v4 => {\{J.Soft: g => +x2 => y2 => \{Valt: b2 => p22 => e22 => (%Equal.sym(Bk.Term, T2, J.At(V, xs), e22) : J.Soft<c, Con{FT.Cell{_, D}, cs}, J.At(F, Con{_, xs}), Y>; +bv = K.and.l(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(F, xs, 1n), FT.Cells.len(cs)), x2); J.Soft{FT.good_value(St.Ctx.ds(c), cs, FT.Cells.len(cs), {==}, J.At(V, xs), D, bv, b2, p22, g), P.low_body(F, J.At(V, xs), xs, FT.Cells.len(cs), K.and.r(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(F, xs, 1n), FT.Cells.len(cs)), x2), FT.below_more(FT.Cells.len(cs), J.At(V, xs), bv)), FT.below_more(FT.Cells.len(cs), Y, y2)}); \{}}; \{}} : @s2: J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y> -> @v2: Valt<c, cs, J.At(V, xs), D, T2> -> J.Soft<c, Con{FT.Cell{T2, D}, cs}, J.At(F, Con{T2, xs}), Y>}(s, v4), so, B.may_two(m2, Su.Both<Typ1(c, cs, J.At(V, xs), D), {X1 == J.At(V, xs) : Bk.Term}>, {T2 == X1 : Bk.Term}, Valt<c, cs, J.At(V, xs), D, T2>, a => e => valt_of(c, cs, J.At(V, xs), D, X1, T2, a, e), Sl.may_later(w, m, w2, m2, Su.Both<Typ1(c, cs, J.At(V, xs), D), {X1 == J.At(V, xs) : Bk.Term}>, la, a), e2))}, P.shown(w2, m2, J.Holds(c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y), Q, back, Su.Both<J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>, Valt<c, cs, J.At(V, xs), D, T2>>, B.may_two(m2, J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>, Valt<c, cs, J.At(V, xs), D, T2>, Su.Both<J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>, Valt<c, cs, J.At(V, xs), D, T2>>, a2 => b => Su.Both{a2, b}, so, B.may_two(m2, Su.Both<Typ1(c, cs, J.At(V, xs), D), {X1 == J.At(V, xs) : Bk.Term}>, {T2 == X1 : Bk.Term}, Valt<c, cs, J.At(V, xs), D, T2>, a => e => valt_of(c, cs, J.At(V, xs), D, X1, T2, a, e), Sl.may_later(w, m, w2, m2, Su.Both<Typ1(c, cs, J.At(V, xs), D), {X1 == J.At(V, xs) : Bk.Term}>, la, a), e2)), Su.Both<Bi.DataOf<c, cs, Mg.Quan.of(q), D>, J.Holds(c, Con{FT.Cell{T2, D}, cs}, J.At(F, Con{T2, xs}), Y)>, s => p => let_is(c, P.solid(c, ba), cs, xs, Mg.Quan.of(q), V, F, Y, D, T2, s, p))}); \{}} : @u2: LetIs<c, w2, m2, cx, v, f, y, cs, xs, q, V, F, Y, Q> -> J.Stepped<c, w2, m2, Ch.Job.bind(St.st(m2), q, cx, t, e, Ch.Cx.let(cx, x, t, e), f, y), Q>}(let_later(c, w, m, w2, m2, la, cx, v, f, y, cs, xs, q, V, F, Y, Q, u)))

def let_value(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +v: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +V: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +t: U32, +e: List<&2, U32>, +D: Bk.Term, +pd: B.Valued<c, w, t, e, D>, a: St.May<m, Typ1(c, cs, J.At(V, xs), D)>, -r: S.St & U32, z: St.Ran<c, w, m, r, X1 => Sl.Tight(X1), X1 => {X1 == J.At(V, xs) : Bk.Term}>, u: LetIs<c, w, m, cx, v, f, y, cs, xs, q, V, F, Y, Q>
) -> J.Stepped<c, w, m, Ch.Let.bind(r, q, cx, Ch.Cx.l(cx), t, e, f, y), Q>:
  match z u:
    case St.Ran{w2, +m2, +x, +X1, er, +ok, +la, p1, _, +t1, +e1} LetIs{+ro, +px, _, _, _, _, _, +so, _}:
      -t4 = U32.to_nat(Ch.Cx.l(cx))
      -t3 = S.Mk(St.st(m2), S.K.FLT(), 0, Ch.Cx.l(cx), x, 0, 0)
      -t2 = Typ1(c, cs, J.At(V, xs), D)
      %Equal.sym(S.St & U32, r, (St.st(m2), x), er) : J.Stepped<c, w, m, Ch.Let.bind(_, q, cx, Ch.Cx.l(cx), t, e, f, y), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Let.at(t3, q, cx, t, e, f, y), Q,
        let_flt(c, hc, ba, w2, m2, cx, v, f, y, cs, xs, q, V, F, Y, Q, t, e, D, B.valued_later(c, w, m, w2, m2, la, t, e, D, pd), X1, t1,
          B.may_two(m2, t2, {X1 == J.At(V, xs) : Bk.Term}, Su.Both<t2, {X1 == J.At(V, xs) : Bk.Term}>, a => e => Su.Both{a, e}, Sl.may_later(w, m, w2, m2, t2, la, a), e1),
          t3,
          V.flt(c, hc, w2, m2, ok, Ch.Cx.l(cx), x, X1, ro, p1, t1,
            B.may_two(m2, J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>, {X1 == J.At(V, xs) : Bk.Term}, FT.Below(t4, X1),
              s => e => {\{J.Soft: _ => x2 => _ => (%Equal.sym(Nat, t4, FT.Cells.len(cs), X.cx_len(c, w, cx, cs, xs, px)) : FT.Below(_, X1); %Equal.sym(Bk.Term, X1, J.At(V, xs), e) : FT.Below(FT.Cells.len(cs), _); K.and.l(Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(F, xs, 1n), FT.Cells.len(cs)), x2)); \{}} : @s2: J.Soft<c, cs, Bk.Term.Let{Mg.Quan.of(q), J.At(V, xs), Ev.Term.subst(F, xs, 1n)}, Y> -> FT.Below(t4, X1)}(s), Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(Bk.Term.Let{Mg.Quan.of(q), V, F}, xs), Y>, la, so), e1)),
          let_later(c, w, m, w2, m2, la, cx, v, f, y, cs, xs, q, V, F, Y, Q, u)))

# the result of the first job, which gives a type
def Typed1(-c: St.Ctx, -cs: FT.Cells(), -X0: Bk.Term) -> Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data:
  w => m => t => e => J.Inferred<c, w, m, t, e, cs, X0>

def let_some(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +v: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +V: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +t: U32, +e: List<&2, U32>, p: J.Inferred<c, w, m, t, e, cs, J.At(V, xs)>, u: LetIs<c, w, m, cx, v, f, y, cs, xs, q, V, F, Y, Q>
) -> J.Stepped<c, w, m, Ch.Let.if(b0, St.st(m), q, cx, v, t, e, f, y), Q>:
  match b0 p u:
    case True{} _ _:
      J.no(c, w, m, ok, Q)
    case False{} J.Inferred{+D, pd, a} LetIs{_, +px, _, +pv, _, +cv, _, _, _}:
      let_value(c, hc, ba, w, m, cx, v, f, y, cs, xs, q, V, F, Y, Q, t, e, D, pd, a, E.Inst.of(St.st(m), v, Ch.Cx.e(cx)),
        Su.inst(c, w, m, ok, hc, v, Ch.Cx.e(cx), V, xs, pv, X.cx_env(c, w, cx, cs, xs, px), T.bind_a(V, F, P.len(xs), cv)), u)

def let_next(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +v: U32, +f: U32, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +V: Bk.Term, +F: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -g: Ch.Got, p: J.Res<c, w, m, g, Typed1(c, cs, J.At(V, xs))>, u: LetIs<c, w, m, cx, v, f, y, cs, xs, q, V, F, Y, Q>
) -> J.Stepped<c, w, m, Ch.Let.next(g, q, cx, v, f, y), Q>:
  match p:
    case J.Res{w2, +m2, +t, +e, eg, +ok, +la, p}:
      -t1 = Ch.Let.if(U32.is_zero(t), St.st(m2), q, cx, v, t, e, f, y)
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, eg) : J.Stepped<c, w, m, Ch.Let.next(_, q, cx, v, f, y), Q>
      J.step_from(c, w, m, w2, m2, la, t1, Q,
        {\{J.NZ.no: h => (%Equal.sym(U32, t, 0, h) : J.Stepped<c, w2, m2, Ch.Let.if(U32.is_zero(_), St.st(m2), q, cx, v, _, e, f, y), Q>; J.no(c, w2, m2, ok, Q)); \{J.NZ.yes: p2 => let_some(U32.is_zero(t), c, hc, ba, w2, m2, ok, cx, v, f, y, cs, xs, q, V, F, Y, Q, t, e, p2, let_later(c, w, m, w2, m2, la, cx, v, f, y, cs, xs, q, V, F, Y, Q, u)); \{}}} : @p3: J.NZ<t, J.Inferred<c, w2, m2, t, e, cs, J.At(V, xs)>> -> J.Stepped<c, w2, m2, t1, Q>}(p))

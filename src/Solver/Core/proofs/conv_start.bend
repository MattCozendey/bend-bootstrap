import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Nq
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co
import ./conv_parts.bend as Cp
import ./conv_sucs.bend as Cs
import ./eval.bend as El
import ./conv_heads.bend as Ch
import ./check_step.bend as Che
import ./eval_at.bend as Eva
import ./subst_join.bend as Ssubst_
import ./conv_kinds.bend as Con
import ../../../Compiler/Wasm/Link/proofs/terms.bend as Te

# The machine of conversion
# =========================

# By the weak heads
# -----------------

# way: how the kinds of a and b are compared
type Way<-a: U32, -b: U32, -n: Nat> is Data:
  Way.rows{e: {n == 0n : Nat}, k: {S.Ref.kind(a) == S.Ref.kind(b) : U32}}
  Way.pairs{e: {n == 1n : Nat}, s: Ch.Side<{S.Ref.kind(a) == 14 : U32}, {S.Ref.kind(b) == 14 : U32}>}
  Way.no{e: {n == 2n : Nat}}

def heads_go(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, y: Bool, +e: {U32.is_eq(a, b) == y : Bool}, z: Bool) -> Ca.Asked<c, w, m, Cv.Ask.heads.go(Bool.pick(Nat, y, 0n, Bool.pick(Nat, z, 1n, 2n)), St.st(m), l, a, b), Q>:
  match y z:
    case True{} _:
      Ca.ask_yes(c, w, m, ok, Q, Ca.mays_use(m, TD.ConvD<St.Ctx.ds(c), A, B>, Q, i, St.May.yes{Ca.one_conv(c, w, m, ok, a, b, A, B, Ca.one_p(c, w, m, l, a, A, oa), Ca.one_p(c, w, m, l, b, B, ob), Nq.eq.of(a, b, e))}))
    case False{} True{}:
      {\{Way.rows: e3 => k => (%Equal.sym(Nat, Cv.Ask.way(a, b), 0n, e3) : Ca.Asked<c, w, m, Cv.Ask.shapes(_, St.st(m), l, a, b, S.Ref.kind(a)), Q>; (%Equal.sym(Cv.Ask, Cv.Ask.rows(S.Row.view(St.st(m), a), S.Ref.kind(a), l, b), Con.Rows(Mg.Knd(a), S.Row.view(St.st(m), a), l, b), Con.rows_is(S.Row.view(St.st(m), a), S.Ref.kind(a), l, b)) : Ca.Asked<c, w, m, _, Q>; Ch.rows(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Mg.Knd(a), {==}, (%k : {U32.to_nat(_) == Mg.Knd(a) : Nat}; {==})))); \{Way.pairs: e3 => s => (%Equal.sym(Nat, Cv.Ask.way(a, b), 1n, e3) : Ca.Asked<c, w, m, Cv.Ask.shapes(_, St.st(m), l, a, b, S.Ref.kind(a)), Q>; Ch.pairs_at(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, s, Sl.parts(c, w, m, ok, a, A, Ca.one_p(c, w, m, l, a, A, oa), Ssubst_.old(c, hc, a)))); \{Way.no: e3 => (%Equal.sym(Nat, Cv.Ask.way(a, b), 2n, e3) : Ca.Asked<c, w, m, Cv.Ask.shapes(_, St.st(m), l, a, b, S.Ref.kind(a)), Q>; Ca.ask_no(c, w, m, ok, Q)); \{}}}} : @h3: Way<a, b, Cv.Ask.way(a, b)> -> Ca.Asked<c, w, m, Cv.Ask.shapes(Cv.Ask.way(a, b), St.st(m), l, a, b, S.Ref.kind(a)), Q>}({\{True: e2 => \{True: _ => ez2 => Way.rows{{==}, Nq.eq.of(S.Ref.kind(a), S.Ref.kind(b), e2)}; \{False: _ => ez2 => Way.no{{==}}; \{}}}; \{False: e2 => _ => \{True: ez2 => Way.pairs{{==}, Ch.side_if(S.Ref.kind(a), S.Ref.kind(b), ez2, e2, U32.is_eq(S.Ref.kind(a), 14), {==}, U32.is_eq(S.Ref.kind(b), 14), {==})}; \{False: ez2 => Way.no{{==}}; \{}}}; \{}}} : @y2: Bool -> @+e2: {U32.is_eq(S.Ref.kind(a), S.Ref.kind(b)) == y2 : Bool} -> @h2: Bool -> @z2: Bool -> @+ez2: {Bool.and(S.Ref.is_pair(a), S.Ref.is_pair(b)) == z2 : Bool} -> Way<a, b, Bool.pick(Nat, y2, Bool.pick(Nat, h2, 0n, 2n), Bool.pick(Nat, z2, 1n, 2n))>}(U32.is_eq(S.Ref.kind(a), S.Ref.kind(b)), {==}, Cv.Kind.has_parts(S.Ref.kind(a)), Bool.and(S.Ref.is_pair(a), S.Ref.is_pair(b)), {==}))
    case False{} False{}:
      Ca.ask_of(c, w, m, ok, l, a, b, A, B, oa, ob, Q, i)

# the weak head of a term with no variable of the level l has none
def one_run(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), +l: U32, -x: U32, -A: Bk.Term, -X: Bk.Term, p: St.Is(c, w, x, X), t: Sl.Tight(X), b: St.May<m, Co.Low(A, l)>, r: St.May<m, MF.Run<ds, A, X>>) -> Ca.One<c, w, m, l, x, X>:
  Ca.One{p, t, Ca.may_zip(m, Co.Low(A, l), MF.Run<ds, A, X>, Co.Low(X, l), b, r, h => q => Fr.run_below(ds, A, X, q, so, U32.to_nat(l), h))}

def heads(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>) -> Ca.Asked<c, w, m, Cv.Ask.heads(St.st(m), l, a, b), Q>:
  Che.ran_use(c, w, m, E.Weak.of(St.st(m), a), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), A, R>, Ca.Asked<c, w, m, Cv.Ask.heads(St.st(m), l, a, b), Q>,
    El.weak(c, w, m, ok, hc, ba, a, A, Ca.one_p(c, w, m, l, a, A, oa), Ca.one_t(c, w, m, l, a, A, oa)),
    w1 => m1 => x => X => e1 => ok1 => la1 => px => _ => tx => rx =>
      Che.ran_use(c, w1, m1, E.Weak.of(St.st(m1), b), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), B, R>, Ca.Asked<c, w, m, Cv.Ask.heads(St.st(m), l, a, b), Q>,
        El.weak(c, w1, m1, ok1, hc, ba, b, B, Sl.is_later(c, w, m, w1, m1, la1, b, B, Ca.one_p(c, w, m, l, b, B, ob)), Ca.one_t(c, w, m, l, b, B, ob)),
        w2 => m2 => y => Y => e2 => ok2 => la2 => py => _ => ty => ry =>
          (+la: St.Later<w, m, w2, m2> = Sl.later_trans(w, m, w1, m1, w2, m2, la1, la2);
           +rx2: St.May<m2, MF.Run<St.Ctx.ds(c), A, X>> = Sl.may_later(w1, m1, w2, m2, MF.Run<St.Ctx.ds(c), A, X>, la2, rx);
           %Equal.sym(S.St & U32, E.Weak.of(St.st(m), a), (St.st(m1), x), e1) : Ca.Asked<c, w, m, Cv.Ask.heads.a(_, l, a, b), Q>;
           %Equal.sym(S.St & U32, E.Weak.of(St.st(m1), b), (St.st(m2), y), e2) : Ca.Asked<c, w, m, Cv.Ask.heads.b(_, l, a, b, x), Q>;
           Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.heads.b((St.st(m2), y), l, a, b, x), Q,
             heads_go(c, w2, m2, ok2, hc, ba, l, x, y, X, Y,
               one_run(c, w2, m2, St.Ctx.ds(c), Che.solid(c, ba), l, x, A, X, Sl.is_later(c, w1, m1, w2, m2, la2, x, X, px), tx, Sl.may_later(w, m, w2, m2, Co.Low(A, l), la, Ca.one_b(c, w, m, l, a, A, oa)), rx2),
               one_run(c, w2, m2, St.Ctx.ds(c), Che.solid(c, ba), l, y, B, Y, py, ty, Sl.may_later(w, m, w2, m2, Co.Low(B, l), la, Ca.one_b(c, w, m, l, b, B, ob)), ry),
               Q,
               Ca.mays_app(m2, MF.Run<St.Ctx.ds(c), B, Y>, TD.ConvD<St.Ctx.ds(c), X, Y> -> Q,
                 Ca.mays_app(m2, MF.Run<St.Ctx.ds(c), A, X>, MF.Run<St.Ctx.ds(c), B, Y> -> TD.ConvD<St.Ctx.ds(c), X, Y> -> Q,
                   Cp.mays_map(m2, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, MF.Run<St.Ctx.ds(c), A, X> -> MF.Run<St.Ctx.ds(c), B, Y> -> TD.ConvD<St.Ctx.ds(c), X, Y> -> Q, Ca.mays_later(w, m, w2, m2, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, la, i),
                     f => ra => rb => z => f(Ca.cv_trans(St.Ctx.ds(c), A, X, B, Ca.cv_run(St.Ctx.ds(c), A, X, ra), Ca.cv_trans(St.Ctx.ds(c), X, Y, B, z, TD.ConvD.sym(St.Ctx.ds(c), B, Y, Ca.cv_run(St.Ctx.ds(c), B, Y, rb)))))), rx2), ry),
               U32.is_eq(x, y), {==}, Te.and.of2(a, x, b, y))))))

# The heads of calls
# ------------------

# a walk that leaves the state as it is
type Stays<-m: St.M, -r: S.St & U32> is Data:
  Stays{t: U32, e: {r == (St.st(m), t) : S.St & U32}}

def climb(n: Nat, +m: St.M, +t: U32, y: Bool) -> Stays<m, Cv.Climb.go(n, Cv.Climb{St.st(m), t, y})>:
  match n y:
    case 0n _:
      Stays{t, {==}}
    case 1n+p False{}:
      Stays{t, {==}}
    case 1n++p True{}:
      {\{Ch.Seen: mm => +a => b => d => e => (%Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, d}, e) : Stays<m, Cv.Climb.go(p, Cv.Climb.next(_))>; climb(p, m, a, E.Ref.is_call(a))); \{}} : @s2: Ch.Seen<m, t> -> Stays<m, Cv.Climb.go(p, Cv.Climb.next(S.Row.view(St.st(m), t)))>}(Ch.seen(m, t))

def call_head(+m: St.M, +t: U32) -> Stays<m, Cv.Call.head(St.st(m), t)>:
  climb(S.Steps.of(t), m, t, E.Ref.is_call(t))

def calls_app(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, +t: U32, +d: U32, +T: Bk.Term, +D: Bk.Term, +ot: Ca.One<c, w, m, l, t, T>, +od: Ca.One<c, w, m, l, d, D>, j: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), T, D> -> TD.ConvD<St.Ctx.ds(c), A, B>>,
  vt: Mg.View2<St.Ctx.N(c), w, t, 1n, T>, vd: Mg.View2<St.Ctx.N(c), w, d, 1n, D>
) -> Ca.Asked<c, w, m, Cv.Calls.a(S.Row.view(St.st(m), t), l, d, a, b), Q>:
  match vt vd:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, _, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, _, +eq2}:
      -t4: Bk.Term = Bk.Term.App{Mg.Quan.of(m2), X2, Y2}
      -t3: Bk.Term = Bk.Term.App{Mg.Quan.of(m1), X1, Y1}
      %Equal.sym(S.View, S.Row.view(St.st(m), t), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, t, m1, a1, b1, c1, T, r1)) : Ca.Asked<c, w, m, Cv.Calls.a(_, l, d, a, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), d), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, d, m2, a2, b2, c2, D, r2)) : Ca.Asked<c, w, m, Cv.Calls.b(_, l, m1, a1, b1, a, b), Q>
      +t1: Sl.Tight(t3) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, t, T, ot))
      +t2: Sl.Tight(t4) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, d, D, od))
      +h1: St.May<m, Co.Low(t3, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, t, T, ot))
      +h2: St.May<m, Co.Low(t4, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, d, D, od))
      {\{True: j2 => Ca.Asked{w, m, ok, Sl.later_refl(w, m), Ca.Ask.Of.calls{l, a1, b1, a2, b2, a, b, X1, Y1, X2, Y2, A, B, {==}, Ca.One{pa1, Eva.tight_l(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb1, Eva.tight_r(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Eva.tight_l(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, Ca.One{pb2, Eva.tight_r(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, oa, ob, j2({==}), i}}; \{False: j2 => heads(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i); \{}}} : @z2: Bool -> @j2: (K.Yes(z2) -> Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> TD.ConvD<St.Ctx.ds(c), A, B>>) -> Ca.Asked<c, w, m, Cv.Calls.if(z2, St.st(m), l, a1, b1, a2, b2, a, b), Q>}(Cv.Quan.same(m1, m2), h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), T, D> -> TD.ConvD<St.Ctx.ds(c), A, B>, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> TD.ConvD<St.Ctx.ds(c), A, B>, j, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), T, D, t3, t4, eq1, eq2, Cp.cq_app(St.Ctx.ds(c), m1, m2, X1, X2, Y1, Y2, h, p, q)))))

def knd_app(+t: U32, h: K.Yes(S.Ref.is(t, S.K.APP()))) -> {Mg.Knd(t) == 1n : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(x), S.Ref.kind(t), 1, Nq.eq.of(S.Ref.kind(t), 1, h))

def calls_of(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, +t: U32, +d: U32, +T: Bk.Term, +D: Bk.Term, +ot: Ca.One<c, w, m, l, t, T>, +od: Ca.One<c, w, m, l, d, D>, j: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), T, D> -> TD.ConvD<St.Ctx.ds(c), A, B>>
) -> Ca.Asked<c, w, m, Cv.Calls.of(St.st(m), l, t, d, a, b), Q>:
  +t2 = S.Ref.is(d, S.K.APP())
  +t1 = S.Ref.is(t, S.K.APP())
  {\{True: e2 => _ => ez2 => Ca.ask_yes(c, w, m, ok, Q, Ca.mays_use(m, TD.ConvD<St.Ctx.ds(c), A, B>, Q, i, Ca.mays_use(m, TD.ConvD<St.Ctx.ds(c), T, D>, TD.ConvD<St.Ctx.ds(c), A, B>, j, St.May.yes{Ca.one_conv(c, w, m, ok, t, d, T, D, Ca.one_p(c, w, m, l, t, T, ot), Ca.one_p(c, w, m, l, d, D, od), Nq.eq.of(t, d, e2))}))); \{False: e2 => \{True: +ez2 => calls_app(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, t, d, T, D, ot, od, j, Mg.Is.view(St.Ctx.N(c), w, t, T, Ca.one_p(c, w, m, l, t, T, ot), 1n, knd_app(t, K.and.l(t1, t2, ez2))), Mg.Is.view(St.Ctx.N(c), w, d, D, Ca.one_p(c, w, m, l, d, D, od), 1n, knd_app(d, K.and.r(t1, t2, ez2)))); \{False: ez2 => heads(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i); \{}}}; \{}}} : @y2: Bool -> @+e2: {U32.is_eq(t, d) == y2 : Bool} -> @z2: Bool -> @+ez2: {Bool.and(t1, t2) == z2 : Bool} -> Ca.Asked<c, w, m, Cv.Calls.go(Bool.pick(Nat, y2, 0n, Bool.pick(Nat, z2, 1n, 2n)), St.st(m), l, t, d, a, b), Q>}(U32.is_eq(t, d), {==}, Bool.and(t1, t2), {==})


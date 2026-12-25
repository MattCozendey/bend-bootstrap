import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/par.bend as Pr
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/meta_conv.bend as MC
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Nq
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/sums.bend as Us
import ../../../Compiler/Link/proofs/num_nat.bend as Nn
import ../../../Compiler/Link/proofs/num_long.bend as Nl
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co
import ./conv_parts.bend as Cp
import ./conv_kinds.bend as Ck
import ./conv_sucs.bend as Cs
import ./eval.bend as El
import ./conv_heads.bend as Ch
import ./conv_table.bend as Ct

# The machine of conversion
# =========================

# By the weak heads
# -----------------

# way: how the kinds of a and b are compared
type Way<-a: U32, -b: U32, -n: Nat> is Data:
  Way.rows{e: {n == 0n : Nat}, k: {S.Ref.kind(a) == S.Ref.kind(b) : U32}}
  Way.pairs{e: {n == 1n : Nat}, s: Ch.Side<{S.Ref.kind(a) == 14 : U32}, {S.Ref.kind(b) == 14 : U32}>}
  Way.no{e: {n == 2n : Nat}}

def way_at(+a: U32, +b: U32, y: Bool, +e: {U32.is_eq(S.Ref.kind(a), S.Ref.kind(b)) == y : Bool}, h: Bool, z: Bool, +ez: {Bool.and(S.Ref.is_pair(a), S.Ref.is_pair(b)) == z : Bool}) -> Way<a, b, Bool.pick(Nat, y, Bool.pick(Nat, h, 0n, 2n), Bool.pick(Nat, z, 1n, 2n))>:
  match y h z:
    case True{} True{} _:
      Way.rows{{==}, Nq.eq.of(S.Ref.kind(a), S.Ref.kind(b), e)}
    case True{} False{} _:
      Way.no{{==}}
    case False{} _ True{}:
      Way.pairs{{==}, Ch.side_if(S.Ref.kind(a), S.Ref.kind(b), ez, e, U32.is_eq(S.Ref.kind(a), 14), {==}, U32.is_eq(S.Ref.kind(b), 14), {==})}
    case False{} _ False{}:
      Way.no{{==}}

def way(+a: U32, +b: U32) -> Way<a, b, Cv.Ask.way(a, b)>:
  way_at(a, b, U32.is_eq(S.Ref.kind(a), S.Ref.kind(b)), {==}, Cv.Kind.has_parts(S.Ref.kind(a)), Bool.and(S.Ref.is_pair(a), S.Ref.is_pair(b)), {==})

def shapes(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, +n: Nat, h: Way<a, b, n>) -> Ca.Asked<c, w, m, Cv.Ask.shapes(n, St.st(m), l, a, b, S.Ref.kind(a)), Q>:
  match h:
    case Way.rows{e, +k}:
      %Equal.sym(Nat, n, 0n, e) : Ca.Asked<c, w, m, Cv.Ask.shapes(_, St.st(m), l, a, b, S.Ref.kind(a)), Q>
      Ch.ask_rows(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, k)
    case Way.pairs{e, +s}:
      %Equal.sym(Nat, n, 1n, e) : Ca.Asked<c, w, m, Cv.Ask.shapes(_, St.st(m), l, a, b, S.Ref.kind(a)), Q>
      Ch.pairs_at(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, s, Sl.parts(c, w, m, ok, a, A, Ca.one_p(c, w, m, l, a, A, oa), Cs.old(c, a, hc)))
    case Way.no{e}:
      %Equal.sym(Nat, n, 2n, e) : Ca.Asked<c, w, m, Cv.Ask.shapes(_, St.st(m), l, a, b, S.Ref.kind(a)), Q>
      Ca.ask_no(c, w, m, ok, Q)

def heads_go(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, y: Bool, +e: {U32.is_eq(a, b) == y : Bool}, z: Bool) -> Ca.Asked<c, w, m, Cv.Ask.heads.go(Bool.pick(Nat, y, 0n, Bool.pick(Nat, z, 1n, 2n)), St.st(m), l, a, b), Q>:
  match y z:
    case True{} _:
      Ca.ask_yes(c, w, m, ok, Q, Ca.mays_use(m, TD.ConvD<St.Ctx.ds(c), A, B>, Q, i, St.May.yes{Ca.one_conv(c, w, m, ok, a, b, A, B, Ca.one_p(c, w, m, l, a, A, oa), Ca.one_p(c, w, m, l, b, B, ob), Nq.eq.of(a, b, e))}))
    case False{} True{}:
      shapes(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Cv.Ask.way(a, b), way(a, b))
    case False{} False{}:
      Ca.ask_of(c, w, m, ok, l, a, b, A, B, oa, ob, Q, i)

# the weak head of a term with no variable of the level l has none
def one_run(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), +l: U32, -x: U32, -A: Bk.Term, -X: Bk.Term, p: St.Is(c, w, x, X), t: Sl.Tight(X), b: St.May<m, Co.Low(A, l)>, r: St.May<m, MF.Run<ds, A, X>>) -> Ca.One<c, w, m, l, x, X>:
  Ca.One{p, t, Ca.may_zip(m, Co.Low(A, l), MF.Run<ds, A, X>, Co.Low(X, l), b, r, h => q => Fr.run_below(ds, A, X, q, so, U32.to_nat(l), h))}

def heads(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>) -> Ca.Asked<c, w, m, Cv.Ask.heads(St.st(m), l, a, b), Q>:
  Co.ran_use(c, w, m, E.Weak.of(St.st(m), a), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), A, R>, Ca.Asked<c, w, m, Cv.Ask.heads(St.st(m), l, a, b), Q>,
    El.weak(c, w, m, ok, hc, ba, a, A, Ca.one_p(c, w, m, l, a, A, oa), Ca.one_t(c, w, m, l, a, A, oa)),
    w1 => m1 => x => X => e1 => ok1 => la1 => px => _ => tx => rx =>
      Co.ran_use(c, w1, m1, E.Weak.of(St.st(m1), b), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), B, R>, Ca.Asked<c, w, m, Cv.Ask.heads(St.st(m), l, a, b), Q>,
        El.weak(c, w1, m1, ok1, hc, ba, b, B, Sl.is_later(c, w, m, w1, m1, la1, b, B, Ca.one_p(c, w, m, l, b, B, ob)), Ca.one_t(c, w, m, l, b, B, ob)),
        w2 => m2 => y => Y => e2 => ok2 => la2 => py => _ => ty => ry =>
          (+la: St.Later<w, m, w2, m2> = Sl.later_trans(w, m, w1, m1, w2, m2, la1, la2);
           +rx2: St.May<m2, MF.Run<St.Ctx.ds(c), A, X>> = Sl.may_later(w1, m1, w2, m2, MF.Run<St.Ctx.ds(c), A, X>, la2, rx);
           %Equal.sym(S.St & U32, E.Weak.of(St.st(m), a), (St.st(m1), x), e1) : Ca.Asked<c, w, m, Cv.Ask.heads.a(_, l, a, b), Q>;
           %Equal.sym(S.St & U32, E.Weak.of(St.st(m1), b), (St.st(m2), y), e2) : Ca.Asked<c, w, m, Cv.Ask.heads.b(_, l, a, b, x), Q>;
           Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.heads.b((St.st(m2), y), l, a, b, x), Q,
             heads_go(c, w2, m2, ok2, hc, ba, l, x, y, X, Y,
               one_run(c, w2, m2, St.Ctx.ds(c), Co.base_so(c, ba), l, x, A, X, Sl.is_later(c, w1, m1, w2, m2, la2, x, X, px), tx, Sl.may_later(w, m, w2, m2, Co.Low(A, l), la, Ca.one_b(c, w, m, l, a, A, oa)), rx2),
               one_run(c, w2, m2, St.Ctx.ds(c), Co.base_so(c, ba), l, y, B, Y, py, ty, Sl.may_later(w, m, w2, m2, Co.Low(B, l), la, Ca.one_b(c, w, m, l, b, B, ob)), ry),
               Q,
               Ca.mays_app(m2, MF.Run<St.Ctx.ds(c), B, Y>, TD.ConvD<St.Ctx.ds(c), X, Y> -> Q,
                 Ca.mays_app(m2, MF.Run<St.Ctx.ds(c), A, X>, MF.Run<St.Ctx.ds(c), B, Y> -> TD.ConvD<St.Ctx.ds(c), X, Y> -> Q,
                   Cp.mays_map(m2, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, MF.Run<St.Ctx.ds(c), A, X> -> MF.Run<St.Ctx.ds(c), B, Y> -> TD.ConvD<St.Ctx.ds(c), X, Y> -> Q, Ca.mays_later(w, m, w2, m2, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, la, i),
                     f => ra => rb => z => f(Ca.cv_heads(St.Ctx.ds(c), A, B, X, Y, ra, rb, z))), rx2), ry),
               U32.is_eq(x, y), {==}, Bool.and(U32.is_eq(a, x), U32.is_eq(b, y)))))))

# The heads of calls
# ------------------

# a walk that leaves the state as it is
type Stays<-m: St.M, -r: S.St & U32> is Data:
  Stays{t: U32, e: {r == (St.st(m), t) : S.St & U32}}

def climb_at(p: Nat, +m: St.M, +t: U32, s: Ch.Seen<m, t>, ih: @+u: U32 -> Stays<m, Cv.Climb.go(p, Cv.Climb.of(St.st(m), u))>) -> Stays<m, Cv.Climb.go(p, Cv.Climb.next(S.Row.view(St.st(m), t)))>:
  match s:
    case Ch.Seen{+mm, +a, +b, +d, +e}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, d}, e) : Stays<m, Cv.Climb.go(p, Cv.Climb.next(_))>
      ih(a)

def climb(n: Nat, +m: St.M, +t: U32, y: Bool) -> Stays<m, Cv.Climb.go(n, Cv.Climb{St.st(m), t, y})>:
  match n y:
    case 0n _:
      Stays{t, {==}}
    case 1n+p False{}:
      Stays{t, {==}}
    case 1n++p True{}:
      climb_at(p, m, t, Ch.seen(m, t), u => climb(p, m, u, E.Ref.is_call(u)))

def call_head(+m: St.M, +t: U32) -> Stays<m, Cv.Call.head(St.st(m), t)>:
  climb(S.Steps.of(t), m, t, E.Ref.is_call(t))

# Two calls of one def
# --------------------

# c2 and d are calls that are parts of a and b. When they convert, so do a and b
def calls_if(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, +f: U32, +x: U32, +g: U32, +y: U32, +F: Bk.Term, +X: Bk.Term, +G: Bk.Term, +Y: Bk.Term,
  +of: Ca.One<c, w, m, l, f, F>, +ox: Ca.One<c, w, m, l, x, X>, +og: Ca.One<c, w, m, l, g, G>, +oy: Ca.One<c, w, m, l, y, Y>,
  z: Bool, j: {z == True{} : Bool} -> Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), A, B>>
) -> Ca.Asked<c, w, m, Cv.Calls.if(z, St.st(m), l, f, x, g, y, a, b), Q>:
  match z:
    case True{}:
      Ca.Asked{w, m, ok, Sl.later_refl(w, m), Ca.Ask.Of.calls{l, f, x, g, y, a, b, F, X, G, Y, A, B, {==}, of, ox, og, oy, oa, ob, j({==}), i}}
    case False{}:
      heads(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i)

def calls_app(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, +t: U32, +d: U32, +T: Bk.Term, +D: Bk.Term, +ot: Ca.One<c, w, m, l, t, T>, +od: Ca.One<c, w, m, l, d, D>, j: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), T, D> -> TD.ConvD<St.Ctx.ds(c), A, B>>,
  vt: Mg.View2<St.Ctx.N(c), w, t, 1n, T>, vd: Mg.View2<St.Ctx.N(c), w, d, 1n, D>
) -> Ca.Asked<c, w, m, Cv.Calls.a(S.Row.view(St.st(m), t), l, d, a, b), Q>:
  match vt vd:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, +k1, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, +k2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, t, m1, a1, b1, c1, T, r1)) : Ca.Asked<c, w, m, Cv.Calls.a(_, l, d, a, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), d), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, d, m2, a2, b2, c2, D, r2)) : Ca.Asked<c, w, m, Cv.Calls.b(_, l, m1, a1, b1, a, b), Q>
      +t1: Sl.Tight(Bk.Term.App{Mg.Quan.of(m1), X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, t, T, ot))
      +t2: Sl.Tight(Bk.Term.App{Mg.Quan.of(m2), X2, Y2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, d, D, od))
      +h1: St.May<m, Co.Low(Bk.Term.App{Mg.Quan.of(m1), X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, t, T, ot))
      +h2: St.May<m, Co.Low(Bk.Term.App{Mg.Quan.of(m2), X2, Y2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, d, D, od))
      calls_if(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, a1, b1, a2, b2, X1, Y1, X2, Y2, Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb1, Cp.most_zr(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Cp.most_zl(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, Ca.One{pb2, Cp.most_zr(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, Cv.Quan.same(m1, m2),
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), T, D> -> TD.ConvD<St.Ctx.ds(c), A, B>, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> TD.ConvD<St.Ctx.ds(c), A, B>, j,
          f => p => q => f(Cp.cv_at(St.Ctx.ds(c), T, D, Bk.Term.App{Mg.Quan.of(m1), X1, Y1}, Bk.Term.App{Mg.Quan.of(m2), X2, Y2}, eq1, eq2, Cp.cq_app(St.Ctx.ds(c), m1, m2, X1, X2, Y1, Y2, h, p, q)))))

def knd_app(+t: U32, h: {S.Ref.is(t, S.K.APP()) == True{} : Bool}) -> {Mg.Knd(t) == 1n : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(x), S.Ref.kind(t), 1, Nq.eq.of(S.Ref.kind(t), 1, h))

def calls_go(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, +t: U32, +d: U32, +T: Bk.Term, +D: Bk.Term, +ot: Ca.One<c, w, m, l, t, T>, +od: Ca.One<c, w, m, l, d, D>, j: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), T, D> -> TD.ConvD<St.Ctx.ds(c), A, B>>,
  y: Bool, +e: {U32.is_eq(t, d) == y : Bool}, z: Bool, +ez: {Bool.and(S.Ref.is(t, S.K.APP()), S.Ref.is(d, S.K.APP())) == z : Bool}
) -> Ca.Asked<c, w, m, Cv.Calls.go(Bool.pick(Nat, y, 0n, Bool.pick(Nat, z, 1n, 2n)), St.st(m), l, t, d, a, b), Q>:
  match y z:
    case True{} _:
      Ca.ask_yes(c, w, m, ok, Q, Ca.mays_use(m, TD.ConvD<St.Ctx.ds(c), A, B>, Q, i, Ca.mays_use(m, TD.ConvD<St.Ctx.ds(c), T, D>, TD.ConvD<St.Ctx.ds(c), A, B>, j, St.May.yes{Ca.one_conv(c, w, m, ok, t, d, T, D, Ca.one_p(c, w, m, l, t, T, ot), Ca.one_p(c, w, m, l, d, D, od), Nq.eq.of(t, d, e))})))
    case False{} True{}:
      calls_app(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, t, d, T, D, ot, od, j,
        Mg.Is.view(St.Ctx.N(c), w, t, T, Ca.one_p(c, w, m, l, t, T, ot), 1n, knd_app(t, K.and.l(S.Ref.is(t, S.K.APP()), S.Ref.is(d, S.K.APP()), ez))),
        Mg.Is.view(St.Ctx.N(c), w, d, D, Ca.one_p(c, w, m, l, d, D, od), 1n, knd_app(d, K.and.r(S.Ref.is(t, S.K.APP()), S.Ref.is(d, S.K.APP()), ez))))
    case False{} False{}:
      heads(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i)

def calls_of(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, +t: U32, +d: U32, +T: Bk.Term, +D: Bk.Term, +ot: Ca.One<c, w, m, l, t, T>, +od: Ca.One<c, w, m, l, d, D>, j: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), T, D> -> TD.ConvD<St.Ctx.ds(c), A, B>>
) -> Ca.Asked<c, w, m, Cv.Calls.of(St.st(m), l, t, d, a, b), Q>:
  calls_go(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, t, d, T, D, ot, od, j, U32.is_eq(t, d), {==}, Bool.and(S.Ref.is(t, S.K.APP()), S.Ref.is(d, S.K.APP())), {==})

def start_if(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, y: Bool) -> Ca.Asked<c, w, m, Cv.Ask.start.if(y, St.st(m), l, a, b), Q>:
  match y:
    case True{}:
      calls_of(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, a, b, A, B, oa, ob, Ca.Mays.yes{x => x})
    case False{}:
      heads(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i)

def start_at(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, ha: Stays<m, Cv.Call.head(St.st(m), a)>, hb: Stays<m, Cv.Call.head(St.st(m), b)>) -> Ca.Asked<c, w, m, Cv.Ask.start(St.st(m), l, a, b), Q>:
  match ha hb:
    case Stays{+x, +ex} Stays{+y, +ey}:
      %Equal.sym(S.St & U32, Cv.Call.head(St.st(m), a), (St.st(m), x), ex) : Ca.Asked<c, w, m, Cv.Ask.start.a(_, l, a, b), Q>
      %Equal.sym(S.St & U32, Cv.Call.head(St.st(m), b), (St.st(m), y), ey) : Ca.Asked<c, w, m, Cv.Ask.start.b(_, l, a, b, x), Q>
      start_if(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, Bool.and(S.Ref.is(x, S.K.REF()), U32.is_eq(x, y)))

def start(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>) -> Ca.Asked<c, w, m, Cv.Ask.start(St.st(m), l, a, b), Q>:
  start_at(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, call_head(m, a), call_head(m, b))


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
import ./known_terms.bend as Kn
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
import ./conv_start.bend as Cg
import ./conv_run.bend as Cr
import ./conv_table.bend as Ct

# The run of the quantities
# =========================
#
# Whether the quantity g is at least h (Th.Above).

# What it asks
# ------------

# Q follows from both claims, or from one of them
type Joins<-m: St.M, -all: Bool, -A: Data, -B: Data, -Q: Data> is Type:
  Joins.both{e: {all == True{} : Bool}, i: Ca.Mays<m, A -> B -> Q>}
  Joins.any{e: {all == False{} : Bool}, i: Ca.Mays<m, Ch.Side<A, B> -> Q>}

def joins_later(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, -all: Bool, -A: Data, -B: Data, -Q: Data, j: Joins<m, all, A, B, Q>) -> Joins<m2, all, A, B, Q>:
  match j:
    case Joins.both{e, i}:
      Joins.both{e, Ca.mays_later(w, m, w2, m2, A -> B -> Q, la, i)}
    case Joins.any{e, i}:
      Joins.any{e, Ca.mays_later(w, m, w2, m2, Ch.Side<A, B> -> Q, la, i)}

type Ge.Of<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: Cv.Ge, -Q: Data> is Type:
  Ge.Of.done{y: Bool, e: {k == Cv.Ge.done{St.st(m), y} : Cv.Ge}, q: St.If<y, St.May<m, Q>>}
  Ge.Of.ask{
    l: U32, g: U32, h: U32, G: Bk.Term, H: Bk.Term, e: {k == Cv.Ge.ask{St.st(m), l, g, h} : Cv.Ge}, og: Ca.One<c, w, m, l, g, G>, oh: Ca.One<c, w, m, l, h, H>, i: Ca.Mays<m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q>}
  Ge.Of.two{
    l: U32, all: Bool, g: U32, h: U32, x: U32, y: U32, G: Bk.Term, H: Bk.Term, X: Bk.Term, Y: Bk.Term, e: {k == Cv.Ge.two{St.st(m), l, all, g, h, x, y} : Cv.Ge},
    og: Ca.One<c, w, m, l, g, G>, oh: Ca.One<c, w, m, l, h, H>, ox: Ca.One<c, w, m, l, x, X>, oy: Ca.One<c, w, m, l, y, Y>, j: Joins<m, all, TD.AboveD<St.Ctx.ds(c), G, H>, TD.AboveD<St.Ctx.ds(c), X, Y>, Q>}

type Ged<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Cv.Ge, -Q: Data> is Type:
  Ged{-w2: Mg.Rows, m2: St.M, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, o: Ge.Of<c, w2, m2, r, Q>}

def ged_from(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, -r: Cv.Ge, -Q: Data, a: Ged<c, w2, m2, r, Q>) -> Ged<c, w, m, r, Q>:
  match a:
    case Ged{w3, m3, ok, lb, o}:
      Ged{w3, m3, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, lb), o}

def ged_done(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Data, +y: Bool, q: St.If<y, St.May<m, Q>>) -> Ged<c, w, m, Cv.Ge.done{St.st(m), y}, Q>:
  Ged{w, m, ok, Sl.later_refl(w, m), Ge.Of.done{y, {==}, q}}

# Labels
# ------

type Quans<-N: Mg.Names> is Data:
  Quans{q0: {Mg.Names.get(N, 1) == Ev.Quan.name(Bk.Quan.Q0{}) : Mg.Name}, q1: {Mg.Names.get(N, 2) == Ev.Quan.name(Bk.Quan.Q1{}) : Mg.Name}, q2: {Mg.Names.get(N, 3) == Ev.Quan.name(Bk.Quan.Q2{}) : Mg.Name}}

def quans_at(-N: Mg.Names, no: St.NamesOk<N>) -> Quans<N>:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kn.Kt.names(), more)}, eq) : Quans<_>
      Quans{{==}, {==}, {==}}

def quans(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Quans<St.Ctx.N(c)>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      quans_at(St.Ctx.N(c), no)

def leaf_eq(-N: Mg.Names, -t: U32, -k: Nat, -T: Bk.Term, v: Mg.View0<N, t, k, T>) -> {T == Mg.Leaf(N, k, S.Ref.at(t)) : Bk.Term}:
  match v:
    case Mg.View0{ok, eq, cu0}:
      eq

def is_q0(-c: St.Ctx, -w: Mg.Rows, -t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), +e: {t == S.Q0() : U32}, q: Quans<St.Ctx.N(c)>) -> {T == Th.Term.quan(Bk.Quan.Q0{}) : Bk.Term}:
  match q:
    case Quans{q0, q1, q2}:
      Equal.trans(Bk.Term, T, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 1)}, Th.Term.quan(Bk.Quan.Q0{}),
        leaf_eq(St.Ctx.N(c), S.Q0(), 15n, T, Mg.Is.view.at(St.Ctx.N(c), w, S.Q0(), T, (%e : St.Is(c, w, _, T); p))),
        Equal.cong(Mg.Name, Bk.Term, k => Bk.Term.Lab{k}, Mg.Names.get(St.Ctx.N(c), 1), Ev.Quan.name(Bk.Quan.Q0{}), q0))

def is_q1(-c: St.Ctx, -w: Mg.Rows, -t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), +e: {t == S.Q1() : U32}, q: Quans<St.Ctx.N(c)>) -> {T == Th.Term.quan(Bk.Quan.Q1{}) : Bk.Term}:
  match q:
    case Quans{q0, q1, q2}:
      Equal.trans(Bk.Term, T, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 2)}, Th.Term.quan(Bk.Quan.Q1{}),
        leaf_eq(St.Ctx.N(c), S.Q1(), 15n, T, Mg.Is.view.at(St.Ctx.N(c), w, S.Q1(), T, (%e : St.Is(c, w, _, T); p))),
        Equal.cong(Mg.Name, Bk.Term, k => Bk.Term.Lab{k}, Mg.Names.get(St.Ctx.N(c), 2), Ev.Quan.name(Bk.Quan.Q1{}), q1))

def is_q2(-c: St.Ctx, -w: Mg.Rows, -t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), +e: {t == S.Q2() : U32}, q: Quans<St.Ctx.N(c)>) -> {T == Th.Term.quan(Bk.Quan.Q2{}) : Bk.Term}:
  match q:
    case Quans{q0, q1, q2}:
      Equal.trans(Bk.Term, T, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 3)}, Th.Term.quan(Bk.Quan.Q2{}),
        leaf_eq(St.Ctx.N(c), S.Q2(), 15n, T, Mg.Is.view.at(St.Ctx.N(c), w, S.Q2(), T, (%e : St.Is(c, w, _, T); p))),
        Equal.cong(Mg.Name, Bk.Term, k => Bk.Term.Lab{k}, Mg.Names.get(St.Ctx.N(c), 3), Ev.Quan.name(Bk.Quan.Q2{}), q2))

# Minima
# ------

# g is the smaller one of two
def min_left(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>, -Q: Data, i: Ca.Mays<m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q>, v: Mg.View2<St.Ctx.N(c), w, g, 8n, G>) -> Ged<c, w, m, Cv.Ge.min(S.Row.view(St.st(m), g), True{}, l, h), Q>:
  match v:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, +k1, +eq1}:
      %Equal.sym(S.View, S.Row.view(St.st(m), g), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, g, m1, a1, b1, c1, G, r1)) : Ged<c, w, m, Cv.Ge.min(_, True{}, l, h), Q>
      +t1: Sl.Tight(Bk.Term.Min{X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, g, G, og))
      +h1: St.May<m, Co.Low(Bk.Term.Min{X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, g, G, og))
      Ged{w, m, ok, Sl.later_refl(w, m), Ge.Of.two{l, True{}, a1, h, b1, h, X1, H, Y1, H, {==}, Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, oh, Ca.One{pb1, Cp.most_zr(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, oh,
        Joins.both{{==}, Cp.mays_map(m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, TD.AboveD<St.Ctx.ds(c), X1, H> -> TD.AboveD<St.Ctx.ds(c), Y1, H> -> Q, i, f => p => q => f(TD.AboveD.min{X1, Y1, p, q, eq1}))}}}

def side_min(-ds: List<&2, Bk.Def>, +G: Bk.Term, +H: Bk.Term, +X: Bk.Term, +Y: Bk.Term, e: {H == Bk.Term.Min{X, Y} : Bk.Term}, s: Ch.Side<TD.AboveD<ds, G, X>, TD.AboveD<ds, G, Y>>) -> TD.AboveD<ds, G, H>:
  match s:
    case Ch.Side.l{p}:
      TD.AboveD.min_a{X, Y, p, e}
    case Ch.Side.r{p}:
      TD.AboveD.min_b{X, Y, p, e}

# h is
def min_right(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>, -Q: Data, i: Ca.Mays<m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q>, v: Mg.View2<St.Ctx.N(c), w, h, 8n, H>) -> Ged<c, w, m, Cv.Ge.min(S.Row.view(St.st(m), h), False{}, l, g), Q>:
  match v:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, +k1, +eq1}:
      %Equal.sym(S.View, S.Row.view(St.st(m), h), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, h, m1, a1, b1, c1, H, r1)) : Ged<c, w, m, Cv.Ge.min(_, False{}, l, g), Q>
      +t1: Sl.Tight(Bk.Term.Min{X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, h, H, oh))
      +h1: St.May<m, Co.Low(Bk.Term.Min{X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, h, H, oh))
      Ged{w, m, ok, Sl.later_refl(w, m), Ge.Of.two{l, False{}, g, a1, g, b1, G, X1, G, Y1, {==}, og, Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, og, Ca.One{pb1, Cp.most_zr(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)},
        Joins.any{{==}, Cp.mays_map(m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, Ch.Side<TD.AboveD<St.Ctx.ds(c), G, X1>, TD.AboveD<St.Ctx.ds(c), G, Y1>> -> Q, i, f => s => f(side_min(St.Ctx.ds(c), G, H, X1, Y1, eq1, s)))}}}

def knd_min(+t: U32, h: {S.Ref.is(t, S.K.MIN()) == True{} : Bool}) -> {Mg.Knd(t) == 8n : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(x), S.Ref.kind(t), 8, Nq.eq.of(S.Ref.kind(t), 8, h))

# it holds by the labels
def by_label(-c: St.Ctx, -w: Mg.Rows, -G: Bk.Term, -H: Bk.Term, +g: U32, +h: U32, pg: St.Is(c, w, g, G), ph: St.Is(c, w, h, H), +q: Quans<St.Ctx.N(c)>,
  x: Bool, +ex: {U32.is_eq(g, S.Q2()) == x : Bool}, y: Bool, +ey: {U32.is_eq(h, S.Q0()) == y : Bool}, z: Bool, +ez: {U32.is_eq(h, S.Q1()) == z : Bool}, t: {Bool.or(x, Bool.or(y, z)) == True{} : Bool}
) -> TD.AboveD<St.Ctx.ds(c), G, H>:
  match x y z:
    case True{} _ _:
      TD.AboveD.q2{is_q2(c, w, g, G, pg, Nq.eq.of(g, S.Q2(), ex), q)}
    case False{} True{} _:
      TD.AboveD.low{Bk.Quan.Q0{}, {==}, is_q0(c, w, h, H, ph, Nq.eq.of(h, S.Q0(), ey), q)}
    case False{} False{} True{}:
      TD.AboveD.low{Bk.Quan.Q1{}, {==}, is_q1(c, w, h, H, ph, Nq.eq.of(h, S.Q1(), ez), q)}
    case False{} False{} False{}:
      K.ff(TD.AboveD<St.Ctx.ds(c), G, H>, t)

def ge_is(+c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -Q: Data, x: St.Said<c, w, m, r, Q>) -> Ged<c, w, m, Cv.Ge.is(r), Q>:
  match x:
    case St.Said{w2, +m2, +y, +e, +ok, +la, +q}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), y), e) : Ged<c, w, m, Cv.Ge.is(_), Q>
      ged_from(c, w, m, w2, m2, la, Cv.Ge.done{St.st(m2), y}, Q, ged_done(c, w2, m2, ok, Q, y, q))

def go(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>, -Q: Data, i: Ca.Mays<m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q>, x: Bool, +ex: {S.Ref.is(g, S.K.MIN()) == x : Bool}, y: Bool, +ey: {S.Ref.is(h, S.K.MIN()) == y : Bool},
  z: Bool, +ez: {Bool.or(U32.is_eq(g, S.Q2()), Bool.or(U32.is_eq(h, S.Q0()), U32.is_eq(h, S.Q1()))) == z : Bool}
) -> Ged<c, w, m, Cv.Ge.go(Bool.pick(Nat, x, 0n, Bool.pick(Nat, y, 1n, Bool.pick(Nat, z, 2n, 3n))), St.st(m), l, g, h), Q>:
  match x y z:
    case True{} _ _:
      min_left(c, w, m, ok, hc, ba, l, g, h, G, H, og, oh, Q, i, Mg.Is.view(St.Ctx.N(c), w, g, G, Ca.one_p(c, w, m, l, g, G, og), 8n, knd_min(g, ex)))
    case False{} True{} _:
      min_right(c, w, m, ok, hc, ba, l, g, h, G, H, og, oh, Q, i, Mg.Is.view(St.Ctx.N(c), w, h, H, Ca.one_p(c, w, m, l, h, H, oh), 8n, knd_min(h, ey)))
    case False{} False{} True{}:
      ged_done(c, w, m, ok, Q, True{}, St.If.yes{Ca.mays_use(m, TD.AboveD<St.Ctx.ds(c), G, H>, Q, i, St.May.yes{
        by_label(c, w, G, H, g, h, Ca.one_p(c, w, m, l, g, G, og), Ca.one_p(c, w, m, l, h, H, oh), quans(c, w, m, ok), U32.is_eq(g, S.Q2()), {==}, U32.is_eq(h, S.Q0()), {==}, U32.is_eq(h, S.Q1()), {==}, ez)})})
    case False{} False{} False{}:
      ge_is(c, w, m, Cv.Conv.of(St.st(m), l, g, h), Q,
        Cr.said_by(c, w, m, Cv.Conv.of(St.st(m), l, g, h), TD.ConvD<St.Ctx.ds(c), G, H>, Q, Cp.mays_map(m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, TD.ConvD<St.Ctx.ds(c), G, H> -> Q, i, f => z => f(TD.AboveD.conv{z})),
          Cr.conv_of(c, w, m, ok, hc, ba, l, g, h, G, H, og, oh)))

def ask(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>, -Q: Data, i: Ca.Mays<m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q>) -> Ged<c, w, m, Cv.Ge.a(E.Weak.of(St.st(m), g), l, h), Q>:
  Co.ran_use(c, w, m, E.Weak.of(St.st(m), g), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), G, R>, Ged<c, w, m, Cv.Ge.a(E.Weak.of(St.st(m), g), l, h), Q>,
    El.weak(c, w, m, ok, hc, ba, g, G, Ca.one_p(c, w, m, l, g, G, og), Ca.one_t(c, w, m, l, g, G, og)),
    w1 => m1 => x => X => e1 => ok1 => la1 => px => _ => tx => rx =>
      Co.ran_use(c, w1, m1, E.Weak.of(St.st(m1), h), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), H, R>, Ged<c, w, m, Cv.Ge.a(E.Weak.of(St.st(m), g), l, h), Q>,
        El.weak(c, w1, m1, ok1, hc, ba, h, H, Sl.is_later(c, w, m, w1, m1, la1, h, H, Ca.one_p(c, w, m, l, h, H, oh)), Ca.one_t(c, w, m, l, h, H, oh)),
        w2 => m2 => y => Y => e2 => ok2 => la2 => py => _ => ty => ry =>
          (+la: St.Later<w, m, w2, m2> = Sl.later_trans(w, m, w1, m1, w2, m2, la1, la2);
           +rx2: St.May<m2, MF.Run<St.Ctx.ds(c), G, X>> = Sl.may_later(w1, m1, w2, m2, MF.Run<St.Ctx.ds(c), G, X>, la2, rx);
           %Equal.sym(S.St & U32, E.Weak.of(St.st(m), g), (St.st(m1), x), e1) : Ged<c, w, m, Cv.Ge.a(_, l, h), Q>;
           %Equal.sym(S.St & U32, E.Weak.of(St.st(m1), h), (St.st(m2), y), e2) : Ged<c, w, m, Cv.Ge.b(_, l, x), Q>;
           ged_from(c, w, m, w2, m2, la, Cv.Ge.b((St.st(m2), y), l, x), Q,
             go(c, w2, m2, ok2, hc, ba, l, x, y, X, Y,
               Cg.one_run(c, w2, m2, St.Ctx.ds(c), Co.base_so(c, ba), l, x, G, X, Sl.is_later(c, w1, m1, w2, m2, la2, x, X, px), tx, Sl.may_later(w, m, w2, m2, Co.Low(G, l), la, Ca.one_b(c, w, m, l, g, G, og)), rx2),
               Cg.one_run(c, w2, m2, St.Ctx.ds(c), Co.base_so(c, ba), l, y, H, Y, py, ty, Sl.may_later(w, m, w2, m2, Co.Low(H, l), la, Ca.one_b(c, w, m, l, h, H, oh)), ry),
               Q,
               Ca.mays_app(m2, MF.Run<St.Ctx.ds(c), H, Y>, TD.AboveD<St.Ctx.ds(c), X, Y> -> Q,
                 Ca.mays_app(m2, MF.Run<St.Ctx.ds(c), G, X>, MF.Run<St.Ctx.ds(c), H, Y> -> TD.AboveD<St.Ctx.ds(c), X, Y> -> Q,
                   Cp.mays_map(m2, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, MF.Run<St.Ctx.ds(c), G, X> -> MF.Run<St.Ctx.ds(c), H, Y> -> TD.AboveD<St.Ctx.ds(c), X, Y> -> Q, Ca.mays_later(w, m, w2, m2, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, la, i),
                     f => ra => rb => z => f(TD.AboveD.pre{X, Y, ra, rb, z})), rx2), ry),
               S.Ref.is(x, S.K.MIN()), {==}, S.Ref.is(y, S.K.MIN()), {==}, Bool.or(U32.is_eq(x, S.Q2()), Bool.or(U32.is_eq(y, S.Q0()), U32.is_eq(y, S.Q1()))), {==})))))

# The run
# -------

def ged_ask(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>, -Q: Data, i: Ca.Mays<m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q>) -> Ged<c, w, m, Cv.Ge.ask{St.st(m), l, g, h}, Q>:
  Ged{w, m, ok, Sl.later_refl(w, m), Ge.Of.ask{l, g, h, G, H, {==}, og, oh, i}}

# after the first question, whose claim is A
def next_if(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>, -A: Data, -Q: Data, all: Bool, j: Joins<m, all, A, TD.AboveD<St.Ctx.ds(c), G, H>, Q>, y: Bool, q: St.If<y, St.May<m, A>>
) -> Ged<c, w, m, Cv.Ge.next.if(all, y, St.st(m), l, g, h), Q>:
  match all j y q:
    case True{} Joins.any{e, i} _ _:
      Ar.no(Ged<c, w, m, Cv.Ge.next.if(True{}, y, St.st(m), l, g, h), Q>, Equal.sym(Bool, True{}, False{}, e))
    case False{} Joins.both{e, i} _ _:
      Ar.no(Ged<c, w, m, Cv.Ge.next.if(False{}, y, St.st(m), l, g, h), Q>, e)
    case True{} Joins.both{e, i} True{} q:
      ged_ask(c, w, m, ok, hc, ba, l, g, h, G, H, og, oh, Q, Ca.mays_app(m, A, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, i, Cr.if_true(St.May<m, A>, q)))
    case True{} Joins.both{e, i} False{} _:
      ged_done(c, w, m, ok, Q, False{}, St.If.no{{==}})
    case False{} Joins.any{e, i} True{} q:
      ged_done(c, w, m, ok, Q, True{}, St.If.yes{Ca.mays_use(m, Ch.Side<A, TD.AboveD<St.Ctx.ds(c), G, H>>, Q, i, Ca.may_map(m, A, Ch.Side<A, TD.AboveD<St.Ctx.ds(c), G, H>>, Cr.if_true(St.May<m, A>, q), x => Ch.Side.l{x}))})
    case False{} Joins.any{e, i} False{} _:
      ged_ask(c, w, m, ok, hc, ba, l, g, h, G, H, og, oh, Q, Cp.mays_map(m, Ch.Side<A, TD.AboveD<St.Ctx.ds(c), G, H>> -> Q, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, i, f => x => f(Ch.Side.r{x})))

def next(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>, -A: Data, -Q: Data, +all: Bool, j: Joins<m, all, A, TD.AboveD<St.Ctx.ds(c), G, H>, Q>, -r: S.St & Bool, x: St.Said<c, w, m, r, A>
) -> Ged<c, w, m, Cv.Ge.next(r, all, l, g, h), Q>:
  match x:
    case St.Said{w2, +m2, +y, +e, +ok, +la, +q}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), y), e) : Ged<c, w, m, Cv.Ge.next(_, all, l, g, h), Q>
      ged_from(c, w, m, w2, m2, la, Cv.Ge.next.if(all, y, St.st(m2), l, g, h), Q,
        next_if(c, w2, m2, ok, hc, ba, l, g, h, G, H, Ca.one_later(c, w, m, w2, m2, la, l, g, G, og), Ca.one_later(c, w, m, w2, m2, la, l, h, H, oh), A, Q, all, joins_later(w, m, w2, m2, la, all, A, TD.AboveD<St.Ctx.ds(c), G, H>, Q, j), y, q))

def halt(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -k: Cv.Ge, -Q: Data, o: Ge.Of<c, w, m, k, Q>) -> St.Said<c, w, m, Cv.Ge.halt(k), Q>:
  match o:
    case Ge.Of.done{+y, +e, +q}:
      %Equal.sym(Cv.Ge, k, Cv.Ge.done{St.st(m), y}, e) : St.Said<c, w, m, Cv.Ge.halt(_), Q>
      Cr.halted(c, w, m, Q, Sl.halt(c, w, m, ok))
    case Ge.Of.ask{+l, +g, +h, +G, +H, +e, +og, +oh, i}:
      %Equal.sym(Cv.Ge, k, Cv.Ge.ask{St.st(m), l, g, h}, e) : St.Said<c, w, m, Cv.Ge.halt(_), Q>
      Cr.halted(c, w, m, Q, Sl.halt(c, w, m, ok))
    case Ge.Of.two{+l, +all, +g, +h, +x, +y, +G, +H, +X, +Y, +e, +og, +oh, +ox, +oy, j}:
      %Equal.sym(Cv.Ge, k, Cv.Ge.two{St.st(m), l, all, g, h, x, y}, e) : St.Said<c, w, m, Cv.Ge.halt(_), Q>
      Cr.halted(c, w, m, Q, Sl.halt(c, w, m, ok))

# a run of fewer steps
def Runs(+c: St.Ctx, -p: Nat) -> Type:
  @-w: Mg.Rows -> @+m: St.M -> @+ok: St.Ok<c, w, m> -> @-k: Cv.Ge -> @-Q: Data -> Ge.Of<c, w, m, k, Q> -> St.Said<c, w, m, Cv.Ge.run(p, k), Q>

def run_ged(+c: St.Ctx, -w: Mg.Rows, -m: St.M, -p: Nat, ih: Runs(c, p), -r: Cv.Ge, -Q: Data, x: Ged<c, w, m, r, Q>) -> St.Said<c, w, m, Cv.Ge.run(p, r), Q>:
  match x:
    case Ged{w2, +m2, +ok, +la, o}:
      Cr.said_from(c, w, m, w2, m2, la, Cv.Ge.run(p, r), Q, ih(w2, m2, ok, r, Q, o))

def step(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, -k: Cv.Ge, -Q: Data, -p: Nat, ih: Runs(c, p), ih2: Runs(c, p), o: Ge.Of<c, w, m, k, Q>) -> St.Said<c, w, m, Cv.Ge.run(1n+p, k), Q>:
  match o:
    case Ge.Of.done{+y, +e, +q}:
      %Equal.sym(Cv.Ge, k, Cv.Ge.done{St.st(m), y}, e) : St.Said<c, w, m, Cv.Ge.run(1n+p, _), Q>
      St.Said{w, m, y, {==}, ok, Sl.later_refl(w, m), q}
    case Ge.Of.ask{+l, +g, +h, +G, +H, +e, +og, +oh, i}:
      %Equal.sym(Cv.Ge, k, Cv.Ge.ask{St.st(m), l, g, h}, e) : St.Said<c, w, m, Cv.Ge.run(1n+p, _), Q>
      run_ged(c, w, m, p, ih, Cv.Ge.a(E.Weak.of(St.st(m), g), l, h), Q, ask(c, w, m, ok, hc, ba, l, g, h, G, H, og, oh, Q, i))
    case Ge.Of.two{+l, +all, +g, +h, +x, +y, +G, +H, +X, +Y, +e, +og, +oh, +ox, +oy, j}:
      %Equal.sym(Cv.Ge, k, Cv.Ge.two{St.st(m), l, all, g, h, x, y}, e) : St.Said<c, w, m, Cv.Ge.run(1n+p, _), Q>
      run_ged(c, w, m, p, ih, Cv.Ge.next(Cv.Ge.run(p, Cv.Ge.ask{St.st(m), l, g, h}), all, l, x, y), Q,
        next(c, w, m, hc, ba, l, x, y, X, Y, ox, oy, TD.AboveD<St.Ctx.ds(c), G, H>, Q, all, j, Cv.Ge.run(p, Cv.Ge.ask{St.st(m), l, g, h}),
          run_ged(c, w, m, p, ih2, Cv.Ge.ask{St.st(m), l, g, h}, TD.AboveD<St.Ctx.ds(c), G, H>, ged_ask(c, w, m, ok, hc, ba, l, g, h, G, H, og, oh, TD.AboveD<St.Ctx.ds(c), G, H>, Ca.Mays.yes{x => x}))))

def run(n: Nat, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, -k: Cv.Ge, -Q: Data, o: Ge.Of<c, w, m, k, Q>) -> St.Said<c, w, m, Cv.Ge.run(n, k), Q>:
  match n:
    case 0n:
      halt(c, w, m, ok, k, Q, o)
    case 1n++p:
      step(c, w, m, ok, hc, ba, k, Q, p,
        w2 => m2 => ok2 => k2 => Q2 => o2 => run(p, c, w2, m2, ok2, hc, ba, k2, Q2, o2),
        w2 => m2 => ok2 => k2 => Q2 => o2 => run(p, c, w2, m2, ok2, hc, ba, k2, Q2, o2), o)

# whether g is at least h, in n steps
def ge_run(n: Nat, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>) -> St.Said<c, w, m, Cv.Ge.run(n, Cv.Ge.ask{St.st(m), l, g, h}), TD.AboveD<St.Ctx.ds(c), G, H>>:
  run(n, c, w, m, ok, hc, ba, Cv.Ge.ask{St.st(m), l, g, h}, TD.AboveD<St.Ctx.ds(c), G, H>, Ge.Of.ask{l, g, h, G, H, {==}, og, oh, Ca.Mays.yes{x => x}})

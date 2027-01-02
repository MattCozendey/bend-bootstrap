import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Nq
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./meaning.bend as Mg
import ./known_terms.bend as Kn
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co
import ./conv_parts.bend as Cp
import ./eval.bend as El
import ./conv_heads.bend as Ch
import ./conv_start.bend as Cg
import ./conv_run.bend as Cr
import ./check_step.bend as Che
import ./eval_at.bend as Eva
import ./subst_join.bend as Ssubst_

# The run of the quantities
# =========================
#
# Whether the quantity g is at least h (Th.Above).

# What it asks
# ------------

# Q follows from both claims, or from one of them
type Joins<-m: St.M, -all: Bool, -A: Data, -B: Data, -Q: Data> is Type:
  Joins.both{e: K.Yes(all), i: Ca.Mays<m, A -> B -> Q>}
  Joins.any{e: K.No(all), i: Ca.Mays<m, Ch.Side<A, B> -> Q>}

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

def quans(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Quans<St.Ctx.N(c)>:
  match ok:
    case St.Ok{no, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      match no:
        case St.NamesOk{k0, more, eq, _, _}:
          %Equal.sym(Mg.Names, St.Ctx.N(c), Con{k0, Kn.append.of2(more)}, eq) : Quans<_>
          Quans{{==}, {==}, {==}}

def leaf_eq(-N: Mg.Names, -t: U32, -k: Nat, -T: Bk.Term, v: Mg.View0<N, t, k, T>) -> {T == Mg.Leaf(N, k, S.Ref.at(t)) : Bk.Term}:
  match v:
    case Mg.View0{_, eq, _}:
      eq

# Minima
# ------

# g is the smaller one of two
def min_left(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>, -Q: Data, i: Ca.Mays<m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q>, v: Mg.View2<St.Ctx.N(c), w, g, 8n, G>) -> Ged<c, w, m, Cv.Ge.min(S.Row.view(St.st(m), g), True{}, l, h), Q>:
  match v:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, _, +eq1}:
      %Equal.sym(S.View, S.Row.view(St.st(m), g), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, g, m1, a1, b1, c1, G, r1)) : Ged<c, w, m, Cv.Ge.min(_, True{}, l, h), Q>
      +t1: Sl.Tight(Bk.Term.Min{X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, g, G, og))
      +h1: St.May<m, Co.Low(Bk.Term.Min{X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, g, G, og))
      Ged{w, m, ok, Sl.later_refl(w, m), Ge.Of.two{l, True{}, a1, h, b1, h, X1, H, Y1, H, {==}, Ca.One{pa1, Eva.tight_l(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, oh, Ca.One{pb1, Eva.tight_r(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, oh,
        Joins.both{{==}, Cp.mays_map(m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, TD.AboveD<St.Ctx.ds(c), X1, H> -> TD.AboveD<St.Ctx.ds(c), Y1, H> -> Q, i, f => p => q => f(TD.AboveD.min{X1, Y1, p, q, eq1}))}}}

# h is
def min_right(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>, -Q: Data, i: Ca.Mays<m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q>, v: Mg.View2<St.Ctx.N(c), w, h, 8n, H>) -> Ged<c, w, m, Cv.Ge.min(S.Row.view(St.st(m), h), False{}, l, g), Q>:
  match v:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, _, +eq1}:
      %Equal.sym(S.View, S.Row.view(St.st(m), h), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, h, m1, a1, b1, c1, H, r1)) : Ged<c, w, m, Cv.Ge.min(_, False{}, l, g), Q>
      +t1: Sl.Tight(Bk.Term.Min{X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, h, H, oh))
      +h1: St.May<m, Co.Low(Bk.Term.Min{X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, h, H, oh))
      Ged{w, m, ok, Sl.later_refl(w, m), Ge.Of.two{l, False{}, g, a1, g, b1, G, X1, G, Y1, {==}, og, Ca.One{pa1, Eva.tight_l(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, og, Ca.One{pb1, Eva.tight_r(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)},
        Joins.any{{==}, Cp.mays_map(m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, Ch.Side<TD.AboveD<St.Ctx.ds(c), G, X1>, TD.AboveD<St.Ctx.ds(c), G, Y1>> -> Q, i, f => s => f({\{Ch.Side.l: p => TD.AboveD.min_a{X1, Y1, p, eq1}; \{Ch.Side.r: p => TD.AboveD.min_b{X1, Y1, p, eq1}; \{}}} : @s2: Ch.Side<TD.AboveD<St.Ctx.ds(c), G, X1>, TD.AboveD<St.Ctx.ds(c), G, Y1>> -> TD.AboveD<St.Ctx.ds(c), G, H>}(s)))}}}

def knd_min(+t: U32, h: K.Yes(S.Ref.is(t, S.K.MIN()))) -> {Mg.Knd(t) == 8n : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(x), S.Ref.kind(t), 8, Nq.eq.of(S.Ref.kind(t), 8, h))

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
        {\{True: ex2 => _ => ey2 => _ => ez2 => t2 => TD.AboveD.q2{{\{Quans: _ => _ => q22 => (%q22 : {G == Bk.Term.Lab{_} : Bk.Term}; leaf_eq(St.Ctx.N(c), S.Q2(), 15n, G, Mg.Is.view.at(St.Ctx.N(c), w, S.Q2(), G, (%Nq.eq.of(g, S.Q2(), ex2) : St.Is(c, w, _, G); Ca.one_p(c, w, m, l, g, G, og))))); \{}} : @q4: Quans<St.Ctx.N(c)> -> {G == Th.Term.quan(Bk.Quan.Q2{}) : Bk.Term}}(quans(c, w, m, ok))}; \{False: ex2 => \{True: ey2 => _ => ez2 => t2 => TD.AboveD.low{Bk.Quan.Q0{}, {==}, {\{Quans: q0 => _ => _ => (%q0 : {H == Bk.Term.Lab{_} : Bk.Term}; leaf_eq(St.Ctx.N(c), S.Q0(), 15n, H, Mg.Is.view.at(St.Ctx.N(c), w, S.Q0(), H, (%Nq.eq.of(h, S.Q0(), ey2) : St.Is(c, w, _, H); Ca.one_p(c, w, m, l, h, H, oh))))); \{}} : @q2: Quans<St.Ctx.N(c)> -> {H == Th.Term.quan(Bk.Quan.Q0{}) : Bk.Term}}(quans(c, w, m, ok))}; \{False: ey2 => \{True: ez2 => t2 => TD.AboveD.low{Bk.Quan.Q1{}, {==}, {\{Quans: _ => q1 => _ => (%q1 : {H == Bk.Term.Lab{_} : Bk.Term}; leaf_eq(St.Ctx.N(c), S.Q1(), 15n, H, Mg.Is.view.at(St.Ctx.N(c), w, S.Q1(), H, (%Nq.eq.of(h, S.Q1(), ez2) : St.Is(c, w, _, H); Ca.one_p(c, w, m, l, h, H, oh))))); \{}} : @q3: Quans<St.Ctx.N(c)> -> {H == Th.Term.quan(Bk.Quan.Q1{}) : Bk.Term}}(quans(c, w, m, ok))}; \{False: ez2 => t2 => K.ff(TD.AboveD<St.Ctx.ds(c), G, H>, t2); \{}}}; \{}}}; \{}}} : @x2: Bool -> @+ex2: {U32.is_eq(g, S.Q2()) == x2 : Bool} -> @y2: Bool -> @+ey2: {U32.is_eq(h, S.Q0()) == y2 : Bool} -> @z2: Bool -> @+ez2: {U32.is_eq(h, S.Q1()) == z2 : Bool} -> @t2: K.Yes(Bool.or(x2, Bool.or(y2, z2))) -> TD.AboveD<St.Ctx.ds(c), G, H>}(U32.is_eq(g, S.Q2()), {==}, U32.is_eq(h, S.Q0()), {==}, U32.is_eq(h, S.Q1()), {==}, ez)})})
    case False{} False{} False{}:
      -t1 = Cv.Conv.of(St.st(m), l, g, h)
      {\{St.Said: w2 => +m2 => +y3 => e => ok2 => la => q => (%Equal.sym(S.St & Bool, t1, (St.st(m2), y3), e) : Ged<c, w, m, Cv.Ge.is(_), Q>; ged_from(c, w, m, w2, m2, la, Cv.Ge.done{St.st(m2), y3}, Q, ged_done(c, w2, m2, ok2, Q, y3, q))); \{}} : @x3: St.Said<c, w, m, t1, Q> -> Ged<c, w, m, Cv.Ge.is(t1), Q>}(Cr.said_by(c, w, m, t1, TD.ConvD<St.Ctx.ds(c), G, H>, Q, Cp.mays_map(m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, TD.ConvD<St.Ctx.ds(c), G, H> -> Q, i, f => z => f(TD.AboveD.conv{z})), Cr.conv_of(c, w, m, ok, hc, ba, l, g, h, G, H, og, oh)))

# The run
# -------

def ged_ask(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>, -Q: Data, i: Ca.Mays<m, TD.AboveD<St.Ctx.ds(c), G, H> -> Q>) -> Ged<c, w, m, Cv.Ge.ask{St.st(m), l, g, h}, Q>:
  Ged{w, m, ok, Sl.later_refl(w, m), Ge.Of.ask{l, g, h, G, H, {==}, og, oh, i}}

# after the first question, whose claim is A
def next_if(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +g: U32, +h: U32, +G: Bk.Term, +H: Bk.Term, +og: Ca.One<c, w, m, l, g, G>, +oh: Ca.One<c, w, m, l, h, H>, -A: Data, -Q: Data, all: Bool, j: Joins<m, all, A, TD.AboveD<St.Ctx.ds(c), G, H>, Q>, y: Bool, q: St.If<y, St.May<m, A>>
) -> Ged<c, w, m, Cv.Ge.next.if(all, y, St.st(m), l, g, h), Q>:
  match all j y q:
    case True{} Joins.any{e, _} _ _:
      K.ff(Ged<c, w, m, Cv.Ge.next.if(all, y, St.st(m), l, g, h), Q>, Equal.sym(Bool, all, False{}, e))
    case False{} Joins.both{e, _} _ _:
      K.ff(Ged<c, w, m, Cv.Ge.next.if(all, y, St.st(m), l, g, h), Q>, e)
    case True{} Joins.both{_, i} True{} q:
      ged_ask(c, w, m, ok, hc, ba, l, g, h, G, H, og, oh, Q, Ca.mays_app(m, A, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, i, Che.if_get(St.May<m, A>, q)))
    case True{} Joins.both{_, _} False{} _:
      ged_done(c, w, m, ok, Q, y, St.If.no{{==}})
    case False{} Joins.any{_, i} True{} q:
      ged_done(c, w, m, ok, Q, y, St.If.yes{Ca.mays_use(m, Ch.Side<A, TD.AboveD<St.Ctx.ds(c), G, H>>, Q, i, Ssubst_.may_one(m, A, Ch.Side<A, TD.AboveD<St.Ctx.ds(c), G, H>>, x => Ch.Side.l{x}, Che.if_get(St.May<m, A>, q)))})
    case False{} Joins.any{_, i} False{} _:
      ged_ask(c, w, m, ok, hc, ba, l, g, h, G, H, og, oh, Q, Cp.mays_map(m, Ch.Side<A, TD.AboveD<St.Ctx.ds(c), G, H>> -> Q, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, i, f => x => f(Ch.Side.r{x})))

# a run of fewer steps
def Runs(+c: St.Ctx, -p: Nat) -> Type:
  @-w: Mg.Rows -> @+m: St.M -> @+ok: St.Ok<c, w, m> -> @-k: Cv.Ge -> @-Q: Data -> Ge.Of<c, w, m, k, Q> -> St.Said<c, w, m, Cv.Ge.run(p, k), Q>

def run_ged(+c: St.Ctx, -w: Mg.Rows, -m: St.M, -p: Nat, ih: Runs(c, p), -r: Cv.Ge, -Q: Data, x: Ged<c, w, m, r, Q>) -> St.Said<c, w, m, Cv.Ge.run(p, r), Q>:
  match x:
    case Ged{w2, +m2, +ok, +la, o}:
      Cr.said_from(c, w, m, w2, m2, la, Cv.Ge.run(p, r), Q, ih(w2, m2, ok, r, Q, o))

def run(n: Nat, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, -k: Cv.Ge, -Q: Data, o: Ge.Of<c, w, m, k, Q>) -> St.Said<c, w, m, Cv.Ge.run(n, k), Q>:
  match n:
    case 0n:
      match o:
        case Ge.Of.done{+y, +e, _}:
          %Equal.sym(Cv.Ge, k, Cv.Ge.done{St.st(m), y}, e) : St.Said<c, w, m, Cv.Ge.halt(_), Q>
          Cr.halted(c, w, m, Q, Sl.halt(c, w, m, ok))
        case Ge.Of.ask{+l, +g, +h, +G, +H, +e, _, _, _}:
          %Equal.sym(Cv.Ge, k, Cv.Ge.ask{St.st(m), l, g, h}, e) : St.Said<c, w, m, Cv.Ge.halt(_), Q>
          Cr.halted(c, w, m, Q, Sl.halt(c, w, m, ok))
        case Ge.Of.two{+l, +all, +g, +h, +x, +y, +G, +H, +X, +Y, +e, _, _, _, _, _}:
          %Equal.sym(Cv.Ge, k, Cv.Ge.two{St.st(m), l, all, g, h, x, y}, e) : St.Said<c, w, m, Cv.Ge.halt(_), Q>
          Cr.halted(c, w, m, Q, Sl.halt(c, w, m, ok))
    case 1n++p:
      match o:
        case Ge.Of.done{+y3, +e4, +q}:
          %Equal.sym(Cv.Ge, k, Cv.Ge.done{St.st(m), y3}, e4) : St.Said<c, w, m, Cv.Ge.run(1n+p, _), Q>
          St.Said{w, m, y3, {==}, ok, Sl.later_refl(w, m), q}
        case Ge.Of.ask{+l2, +g2, +h2, +G, +H, +e4, +og, +oh, i}:
          -t1 = E.Weak.of(St.st(m), g2)
          %Equal.sym(Cv.Ge, k, Cv.Ge.ask{St.st(m), l2, g2, h2}, e4) : St.Said<c, w, m, Cv.Ge.run(1n+p, _), Q>
          run_ged(c, w, m, p, w2 => m2 => ok2 => k2 => Q2 => o2 => run(p, c, w2, m2, ok2, hc, ba, k2, Q2, o2), Cv.Ge.a(t1, l2, h2), Q, Che.ran_use(c, w, m, t1, R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), G, R>, Ged<c, w, m, Cv.Ge.a(t1, l2, h2), Q>, El.weak(c, w, m, ok, hc, ba, g2, G, Ca.one_p(c, w, m, l2, g2, G, og), Ca.one_t(c, w, m, l2, g2, G, og)), w1 => m1 => x => X => e1 => ok1 => la1 => px => _ => tx => rx => Che.ran_use(c, w1, m1, E.Weak.of(St.st(m1), h2), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), H, R>, Ged<c, w, m, Cv.Ge.a(t1, l2, h2), Q>, El.weak(c, w1, m1, ok1, hc, ba, h2, H, Sl.is_later(c, w, m, w1, m1, la1, h2, H, Ca.one_p(c, w, m, l2, h2, H, oh)), Ca.one_t(c, w, m, l2, h2, H, oh)), w2 => m2 => y => Y => e2 => ok2 => la2 => py => _ => ty => ry => (+la: St.Later<w, m, w2, m2> = Sl.later_trans(w, m, w1, m1, w2, m2, la1, la2); +rx2: St.May<m2, MF.Run<St.Ctx.ds(c), G, X>> = Sl.may_later(w1, m1, w2, m2, MF.Run<St.Ctx.ds(c), G, X>, la2, rx); %Equal.sym(S.St & U32, t1, (St.st(m1), x), e1) : Ged<c, w, m, Cv.Ge.a(_, l2, h2), Q>; %Equal.sym(S.St & U32, E.Weak.of(St.st(m1), h2), (St.st(m2), y), e2) : Ged<c, w, m, Cv.Ge.b(_, l2, x), Q>; ged_from(c, w, m, w2, m2, la, Cv.Ge.b((St.st(m2), y), l2, x), Q, go(c, w2, m2, ok2, hc, ba, l2, x, y, X, Y, Cg.one_run(c, w2, m2, St.Ctx.ds(c), Che.solid(c, ba), l2, x, G, X, Sl.is_later(c, w1, m1, w2, m2, la2, x, X, px), tx, Sl.may_later(w, m, w2, m2, Co.Low(G, l2), la, Ca.one_b(c, w, m, l2, g2, G, og)), rx2), Cg.one_run(c, w2, m2, St.Ctx.ds(c), Che.solid(c, ba), l2, y, H, Y, py, ty, Sl.may_later(w, m, w2, m2, Co.Low(H, l2), la, Ca.one_b(c, w, m, l2, h2, H, oh)), ry), Q, Ca.mays_app(m2, MF.Run<St.Ctx.ds(c), H, Y>, TD.AboveD<St.Ctx.ds(c), X, Y> -> Q, Ca.mays_app(m2, MF.Run<St.Ctx.ds(c), G, X>, MF.Run<St.Ctx.ds(c), H, Y> -> TD.AboveD<St.Ctx.ds(c), X, Y> -> Q, Cp.mays_map(m2, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, MF.Run<St.Ctx.ds(c), G, X> -> MF.Run<St.Ctx.ds(c), H, Y> -> TD.AboveD<St.Ctx.ds(c), X, Y> -> Q, Ca.mays_later(w, m, w2, m2, TD.AboveD<St.Ctx.ds(c), G, H> -> Q, la, i), f => ra => rb => z => f(TD.AboveD.pre{X, Y, ra, rb, z})), rx2), ry), S.Ref.is(x, S.K.MIN()), {==}, S.Ref.is(y, S.K.MIN()), {==}, Bool.or(U32.is_eq(x, S.Q2()), Bool.or(U32.is_eq(y, S.Q0()), U32.is_eq(y, S.Q1()))), {==}))))))
        case Ge.Of.two{+l2, +all2, +g2, +h2, +x3, +y3, +G, +H, +X, +Y, +e4, +og, +oh, +ox, +oy, j}:
          -t2 = Cv.Ge.run(p, Cv.Ge.ask{St.st(m), l2, g2, h2})
          %Equal.sym(Cv.Ge, k, Cv.Ge.two{St.st(m), l2, all2, g2, h2, x3, y3}, e4) : St.Said<c, w, m, Cv.Ge.run(1n+p, _), Q>
          run_ged(c, w, m, p, w2 => m2 => ok2 => k2 => Q2 => o2 => run(p, c, w2, m2, ok2, hc, ba, k2, Q2, o2), Cv.Ge.next(t2, all2, l2, x3, y3), Q,
            {\{St.Said: w22 => +m22 => +y2 => e3 => ok22 => +la => q2 => (%Equal.sym(S.St & Bool, t2, (St.st(m22), y2), e3) : Ged<c, w, m, Cv.Ge.next(_, all2, l2, x3, y3), Q>; ged_from(c, w, m, w22, m22, la, Cv.Ge.next.if(all2, y2, St.st(m22), l2, x3, y3), Q, next_if(c, w22, m22, ok22, hc, ba, l2, x3, y3, X, Y, Ca.one_later(c, w, m, w22, m22, la, l2, x3, X, ox), Ca.one_later(c, w, m, w22, m22, la, l2, y3, Y, oy), TD.AboveD<St.Ctx.ds(c), G, H>, Q, all2, {\{Joins.both: e2 => i2 => Joins.both{e2, Ca.mays_later(w, m, w22, m22, (TD.AboveD<St.Ctx.ds(c), G, H>) -> (TD.AboveD<St.Ctx.ds(c), X, Y>) -> Q, la, i2)}; \{Joins.any: e2 => i2 => Joins.any{e2, Ca.mays_later(w, m, w22, m22, Ch.Side<(TD.AboveD<St.Ctx.ds(c), G, H>), (TD.AboveD<St.Ctx.ds(c), X, Y>)> -> Q, la, i2)}; \{}}} : @j2: Joins<m, all2, TD.AboveD<St.Ctx.ds(c), G, H>, TD.AboveD<St.Ctx.ds(c), X, Y>, Q> -> Joins<m22, all2, TD.AboveD<St.Ctx.ds(c), G, H>, TD.AboveD<St.Ctx.ds(c), X, Y>, Q>}(j), y2, q2))); \{}} : @x2: St.Said<c, w, m, t2, (TD.AboveD<St.Ctx.ds(c), G, H>)> -> Ged<c, w, m, Cv.Ge.next(t2, all2, l2, x3, y3), Q>}(run_ged(c, w, m, p, w2 => m2 => ok2 => k2 => Q2 => o2 => run(p, c, w2, m2, ok2, hc, ba, k2, Q2, o2), Cv.Ge.ask{St.st(m), l2, g2, h2}, TD.AboveD<St.Ctx.ds(c), G, H>, ged_ask(c, w, m, ok, hc, ba, l2, g2, h2, G, H, og, oh, TD.AboveD<St.Ctx.ds(c), G, H>, Ca.Mays.yes{x3 => x3}))))

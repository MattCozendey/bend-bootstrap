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
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Nq
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as Us
import ../../../Shared/proofs/nat.bend as Nn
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
import ./conv_start.bend as Cg
import ./conv_run.bend as Cr
import ./conv_ge.bend as Cq
import ./conv_enum.bend as Ce
import ./conv_table.bend as Ct
import ../../../Shared/proofs/split.bend as By

# The run of the types that fit
# =============================

# Two types under a binder
# ------------------------

type Opened<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Cv.Two, -l2: U32, -B: Bk.Term, -D: Bk.Term> is Type:
  Opened{
    -w2: Mg.Rows, m2: St.M, x: U32, y: U32, X: Bk.Term, Y: Bk.Term, e: {r == Cv.Two{St.st(m2), x, y} : Cv.Two}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    ox: Ca.One<c, w2, m2, l2, x, X>, oy: Ca.One<c, w2, m2, l2, y, Y>, j: Ca.Mays<m2, TD.FitsD<St.Ctx.ds(c), X, Y> -> TD.FitsD<St.Ctx.ds(c), B, D>>}

def opened_use(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Cv.Two, -l2: U32, -B: Bk.Term, -D: Bk.Term, -G: Type, t: Opened<c, w, m, r, l2, B, D>,
  k: @-w2: Mg.Rows -> @+m2: St.M -> @+x: U32 -> @+y: U32 -> @+X: Bk.Term -> @+Y: Bk.Term -> @+e: {r == Cv.Two{St.st(m2), x, y} : Cv.Two} -> @+ok: St.Ok<c, w2, m2> -> @+la: St.Later<w, m, w2, m2> ->
    @+ox: Ca.One<c, w2, m2, l2, x, X> -> @+oy: Ca.One<c, w2, m2, l2, y, Y> -> @j: Ca.Mays<m2, TD.FitsD<St.Ctx.ds(c), X, Y> -> TD.FitsD<St.Ctx.ds(c), B, D>> -> G
) -> G:
  match t:
    case Opened{w2, +m2, +x, +y, +X, +Y, +e, +ok, +la, +ox, +oy, j}:
      k(w2, m2, x, y, X, Y, e, ok, la, ox, oy, j)

# What it asks
# ------------

type Fit.Of<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: Cv.Fit, -Q: Data> is Type:
  Fit.Of.done{y: Bool, e: {k == Cv.Fit.done{St.st(m), y} : Cv.Fit}, q: St.If<y, St.May<m, Q>>}
  Fit.Of.ask{
    l: U32, u: U32, t: U32, U: Bk.Term, T: Bk.Term, e: {k == Cv.Fit.ask{St.st(m), l, u, t} : Cv.Fit}, ou: Ca.One<c, w, m, l, u, U>, ot: Ca.One<c, w, m, l, t, T>, i: Ca.Mays<m, TD.FitsD<St.Ctx.ds(c), U, T> -> Q>}
  Fit.Of.two{
    l: U32, u: U32, t: U32, a: U32, b: U32, U: Bk.Term, T: Bk.Term, A: Bk.Term, B: Bk.Term, e: {k == Cv.Fit.two{St.st(m), l, u, t, a, b} : Cv.Fit},
    ou: Ca.One<c, w, m, l, u, U>, ot: Ca.One<c, w, m, l, t, T>, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B),
    ca: {Nat.is_le(Mg.Term.loose(A), 1n) == True{} : Bool}, cb: {Nat.is_le(Mg.Term.loose(B), 1n) == True{} : Bool}, la: St.May<m, Co.Low(A, l)>, lb: St.May<m, Co.Low(B, l)>,
    i: Ca.Mays<m, TD.FitsD<St.Ctx.ds(c), U, T> -> TD.FitsD<St.Ctx.ds(c), A, B> -> Q>}

type Fitd<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Cv.Fit, -Q: Data> is Type:
  Fitd{-w2: Mg.Rows, m2: St.M, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, o: Fit.Of<c, w2, m2, r, Q>}

def fitd_from(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, -r: Cv.Fit, -Q: Data, a: Fitd<c, w2, m2, r, Q>) -> Fitd<c, w, m, r, Q>:
  match a:
    case Fitd{w3, m3, ok, lb, o}:
      Fitd{w3, m3, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, lb), o}

def fitd_done(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Data, +y: Bool, q: St.If<y, St.May<m, Q>>) -> Fitd<c, w, m, Cv.Fit.done{St.st(m), y}, Q>:
  Fitd{w, m, ok, Sl.later_refl(w, m), Fit.Of.done{y, {==}, q}}

def fitd_ask(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +u: U32, +t: U32, +U: Bk.Term, +T: Bk.Term, +ou: Ca.One<c, w, m, l, u, U>, +ot: Ca.One<c, w, m, l, t, T>, -Q: Data, i: Ca.Mays<m, TD.FitsD<St.Ctx.ds(c), U, T> -> Q>) -> Fitd<c, w, m, Cv.Fit.ask{St.st(m), l, u, t}, Q>:
  Fitd{w, m, ok, Sl.later_refl(w, m), Fit.Of.ask{l, u, t, U, T, {==}, ou, ot, i}}

def fit_is(+c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -Q: Data, x: St.Said<c, w, m, r, Q>) -> Fitd<c, w, m, Cv.Fit.is(r), Q>:
  match x:
    case St.Said{w2, +m2, +y, +e, +ok, +la, +q}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), y), e) : Fitd<c, w, m, Cv.Fit.is(_), Q>
      fitd_from(c, w, m, w2, m2, la, Cv.Fit.done{St.st(m2), y}, Q, fitd_done(c, w2, m2, ok, Q, y, q))

# Two heads
# ---------

def typs(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +u: U32, +t: U32, +U: Bk.Term, +T: Bk.Term, +ou: Ca.One<c, w, m, l, u, U>, +ot: Ca.One<c, w, m, l, t, T>, -Q: Data, i: Ca.Mays<m, TD.FitsD<St.Ctx.ds(c), U, T> -> Q>, vu: Mg.View1<St.Ctx.N(c), w, u, 19n, U>, vt: Mg.View1<St.Ctx.N(c), w, t, 19n, T>) -> Fitd<c, w, m, Cv.Fit.rows(S.Row.view(St.st(m), u), True{}, l, t), Q>:
  match vu vt:
    case Mg.View1{+m1, +a1, +b1, +c1, +X1, +r1, +pa1, +eq1} Mg.View1{+m2, +a2, +b2, +c2, +X2, +r2, +pa2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), u), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, u, m1, a1, b1, c1, U, r1)) : Fitd<c, w, m, Cv.Fit.rows(_, True{}, l, t), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, t, m2, a2, b2, c2, T, r2)) : Fitd<c, w, m, Cv.Fit.rows.b(_, True{}, l, m1, a1, b1), Q>
      fit_is(c, w, m, Cv.Ge.run(S.Steps.of(a1), Cv.Ge.ask{St.st(m), l, a1, a2}), Q,
        Cr.said_by(c, w, m, Cv.Ge.run(S.Steps.of(a1), Cv.Ge.ask{St.st(m), l, a1, a2}), TD.AboveD<St.Ctx.ds(c), X1, X2>, Q,
          Cp.mays_map(m, TD.FitsD<St.Ctx.ds(c), U, T> -> Q, TD.AboveD<St.Ctx.ds(c), X1, X2> -> Q, i, f => p => f(TD.FitsD.typ{X1, X2, p, eq1, eq2})),
          Cq.ge_run(S.Steps.of(a1), c, w, m, ok, hc, ba, l, a1, a2, X1, X2,
            Ca.One{pa1, (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, u, U, ou)), (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, u, U, ou))},
            Ca.One{pa2, (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, t, T, ot)), (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, t, T, ot))})))

def alls(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +u: U32, +t: U32, +U: Bk.Term, +T: Bk.Term, +ou: Ca.One<c, w, m, l, u, U>, +ot: Ca.One<c, w, m, l, t, T>, -Q: Data, i: Ca.Mays<m, TD.FitsD<St.Ctx.ds(c), U, T> -> Q>, vu: Mg.View2<St.Ctx.N(c), w, u, 17n, U>, vt: Mg.View2<St.Ctx.N(c), w, t, 17n, T>) -> Fitd<c, w, m, Cv.Fit.rows(S.Row.view(St.st(m), u), False{}, l, t), Q>:
  match vu vt:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, _, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, _, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), u), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, u, m1, a1, b1, c1, U, r1)) : Fitd<c, w, m, Cv.Fit.rows(_, False{}, l, t), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, t, m2, a2, b2, c2, T, r2)) : Fitd<c, w, m, Cv.Fit.rows.b(_, False{}, l, m1, a1, b1), Q>
      +t1: Sl.Tight(Bk.Term.All{Mg.Quan.of(m1), X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, u, U, ou))
      +t2: Sl.Tight(Bk.Term.All{Mg.Quan.of(m2), X2, Y2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, t, T, ot))
      +h1: St.May<m, Co.Low(Bk.Term.All{Mg.Quan.of(m1), X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, u, U, ou))
      +h2: St.May<m, Co.Low(Bk.Term.All{Mg.Quan.of(m2), X2, Y2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, t, T, ot))
      By.bool(Cv.Quan.same(m1, m2), y => @i2: ({y == True{} : Bool} -> Ca.Mays<m, TD.FitsD<St.Ctx.ds(c), X2, X1> -> TD.FitsD<St.Ctx.ds(c), Y1, Y2> -> Q>) -> Fitd<c, w, m, Cv.Fit.all(y, St.st(m), l, a1, b1, a2, b2), Q>, i2 => Fitd{w, m, ok, Sl.later_refl(w, m), Fit.Of.two{l, a2, a1, b1, b2, X2, X1, Y1, Y2, {==}, Ca.One{pa2, Cp.most_zl(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 1n), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 1n), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, pb1, pb2, Cp.sub_le(Mg.Term.loose(Y1), 1n, Cp.most_zr(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 1n), t1)), Cp.sub_le(Mg.Term.loose(Y2), 1n, Cp.most_zr(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 1n), t2)), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2), i2({==})}}, i2 => fitd_done(c, w, m, ok, Q, False{}, St.If.no{{==}}))(h => Cp.mays_map(m, TD.FitsD<St.Ctx.ds(c), U, T> -> Q, TD.FitsD<St.Ctx.ds(c), X2, X1> -> TD.FitsD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(TD.FitsD.all{Mg.Quan.of(m1), X1, Y1, X2, Y2, p, q, eq1, (%Equal.sym(Bk.Quan, Mg.Quan.of(m1), Mg.Quan.of(m2), Cp.quan_eq(m1, m2, h)) : {T == Bk.Term.All{_, X2, Y2} : Bk.Term}; eq2)})))

# way: how u and t are compared
type Way<-u: U32, -t: U32, -n: Nat> is Data:
  Way.same{e: {n == 0n : Nat}, k: {u == t : U32}}
  Way.typ{e: {n == 1n : Nat}, ku: {Mg.Knd(u) == 19n : Nat}, kt: {Mg.Knd(t) == 19n : Nat}}
  Way.enu{e: {n == 2n : Nat}, ku: {Mg.Knd(u) == 20n : Nat}, kt: {Mg.Knd(t) == 20n : Nat}, ht: {S.Ref.is(t, S.K.ENU()) == True{} : Bool}}
  Way.all{e: {n == 3n : Nat}, ku: {Mg.Knd(u) == 17n : Nat}, kt: {Mg.Knd(t) == 17n : Nat}}
  Way.conv{e: {n == 4n : Nat}}

def knd_is(+t: U32, +k: U32, h: {U32.is_eq(S.Ref.kind(t), k) == True{} : Bool}) -> {Mg.Knd(t) == U32.to_nat(k) : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(x), S.Ref.kind(t), k, Nq.eq.of(S.Ref.kind(t), k, h))

def knd_too(+u: U32, +t: U32, +k: U32, e: {U32.is_eq(S.Ref.kind(u), S.Ref.kind(t)) == True{} : Bool}, h: {U32.is_eq(S.Ref.kind(u), k) == True{} : Bool}) -> {Mg.Knd(t) == U32.to_nat(k) : Nat}:
  knd_is(t, k, (%Nq.eq.of(S.Ref.kind(u), S.Ref.kind(t), e) : {U32.is_eq(_, k) == True{} : Bool}; h))

def way_at(+u: U32, +t: U32, a: Bool, +ea: {U32.is_eq(u, t) == a : Bool}, b: Bool, +eb: {U32.is_eq(S.Ref.kind(u), S.Ref.kind(t)) == b : Bool}, x: Bool, +ex: {U32.is_eq(S.Ref.kind(u), S.K.TYP()) == x : Bool},
  y: Bool, +ey: {U32.is_eq(S.Ref.kind(u), S.K.ENU()) == y : Bool}, z: Bool, +ez: {U32.is_eq(S.Ref.kind(u), S.K.ALL()) == z : Bool}
) -> Way<u, t, Bool.pick(Nat, a, 0n, Bool.pick(Nat, b, Bool.pick(Nat, x, 1n, Bool.pick(Nat, y, 2n, Bool.pick(Nat, z, 3n, 4n))), 4n))>:
  match a b x y z:
    case True{} _ _ _ _:
      Way.same{{==}, Nq.eq.of(u, t, ea)}
    case False{} False{} _ _ _:
      Way.conv{{==}}
    case False{} True{} True{} _ _:
      Way.typ{{==}, knd_is(u, 19, ex), knd_too(u, t, 19, eb, ex)}
    case False{} True{} False{} True{} _:
      Way.enu{{==}, knd_is(u, 20, ey), knd_too(u, t, 20, eb, ey), (%Nq.eq.of(S.Ref.kind(u), S.Ref.kind(t), eb) : {U32.is_eq(_, S.K.ENU()) == b : Bool}; ey)}
    case False{} True{} False{} False{} True{}:
      Way.all{{==}, knd_is(u, 17, ez), knd_too(u, t, 17, eb, ez)}
    case False{} True{} False{} False{} False{}:
      Way.conv{{==}}

def through(-m: St.M, +ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, +X: Bk.Term, +Y: Bk.Term, -Q: Data, i: Ca.Mays<m, TD.FitsD<ds, U, T> -> Q>, ru: St.May<m, MF.Run<ds, U, X>>, rt: St.May<m, MF.Run<ds, T, Y>>) -> Ca.Mays<m, TD.FitsD<ds, X, Y> -> Q>:
  Ca.mays_app(m, MF.Run<ds, T, Y>, TD.FitsD<ds, X, Y> -> Q,
    Ca.mays_app(m, MF.Run<ds, U, X>, MF.Run<ds, T, Y> -> TD.FitsD<ds, X, Y> -> Q,
      Cp.mays_map(m, TD.FitsD<ds, U, T> -> Q, MF.Run<ds, U, X> -> MF.Run<ds, T, Y> -> TD.FitsD<ds, X, Y> -> Q, i, f => a => b => z => f(TD.FitsD.trans{X, TD.FitsD.conv{Ca.cv_run(ds, U, X, a)}, TD.FitsD.trans{Y, z, TD.FitsD.conv{TD.ConvD.sym(ds, T, Y, Ca.cv_run(ds, T, Y, b))}}})), ru), rt)

def go(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +u: U32, +t: U32, +U: Bk.Term, +T: Bk.Term, +ou: Ca.One<c, w, m, l, u, U>, +ot: Ca.One<c, w, m, l, t, T>, -Q: Data, i: Ca.Mays<m, TD.FitsD<St.Ctx.ds(c), U, T> -> Q>, +x: U32, +y: U32, +X: Bk.Term, +Y: Bk.Term, +ox: Ca.One<c, w, m, l, x, X>, +oy: Ca.One<c, w, m, l, y, Y>, +ru: St.May<m, MF.Run<St.Ctx.ds(c), U, X>>, +rt: St.May<m, MF.Run<St.Ctx.ds(c), T, Y>>, +n: Nat, h: Way<x, y, n>
) -> Fitd<c, w, m, Cv.Fit.go(n, St.st(m), l, x, y, u, t), Q>:
  match h:
    case Way.same{e, +k}:
      %Equal.sym(Nat, n, 0n, e) : Fitd<c, w, m, Cv.Fit.go(_, St.st(m), l, x, y, u, t), Q>
      fitd_done(c, w, m, ok, Q, True{}, St.If.yes{Ca.mays_use(m, TD.FitsD<St.Ctx.ds(c), X, Y>, Q, through(m, St.Ctx.ds(c), U, T, X, Y, Q, i, ru, rt),
        St.May.yes{TD.FitsD.conv{Ca.one_conv(c, w, m, ok, x, y, X, Y, Ca.one_p(c, w, m, l, x, X, ox), Ca.one_p(c, w, m, l, y, Y, oy), k)}})})
    case Way.typ{e, +ku, +kt}:
      %Equal.sym(Nat, n, 1n, e) : Fitd<c, w, m, Cv.Fit.go(_, St.st(m), l, x, y, u, t), Q>
      typs(c, w, m, ok, hc, ba, l, x, y, X, Y, ox, oy, Q, through(m, St.Ctx.ds(c), U, T, X, Y, Q, i, ru, rt), Mg.Is.view(St.Ctx.N(c), w, x, X, Ca.one_p(c, w, m, l, x, X, ox), 19n, ku), Mg.Is.view(St.Ctx.N(c), w, y, Y, Ca.one_p(c, w, m, l, y, Y, oy), 19n, kt))
    case Way.enu{e, +ku, +kt, +ht}:
      %Equal.sym(Nat, n, 2n, e) : Fitd<c, w, m, Cv.Fit.go(_, St.st(m), l, x, y, u, t), Q>
      {\{Mg.ViewL: +ks => +cl1 => +p1 => +eq1 => \{Mg.ViewL: +js => _ => _ => +eq2 => fit_is(c, w, m, Cv.Enum.fits(St.st(m), x, y), Q, Cr.said_by(c, w, m, Cv.Enum.fits(St.st(m), x, y), {Th.Names.within(ks, js) == True{} : Bool}, Q, Cp.mays_map(m, TD.FitsD<St.Ctx.ds(c), X, Y> -> Q, {Th.Names.within(ks, js) == True{} : Bool} -> Q, through(m, St.Ctx.ds(c), U, T, X, Y, Q, i, ru, rt), f2 => p => f2(TD.FitsD.enu{ks, js, p, eq1, eq2})), Ce.enum_fits(c, w, m, ok, x, y, ht, ks, js, Mg.ViewL{ks, cl1, p1, {==}}, (%eq2 : St.Is(c, w, y, _); Ca.one_p(c, w, m, l, y, Y, oy))))); \{}}; \{}} : @+vu2: Mg.ViewL<St.Ctx.N(c), w, x, X> -> @vt2: Mg.ViewL<St.Ctx.N(c), w, y, Y> -> Fitd<c, w, m, Cv.Fit.is(Cv.Enum.fits(St.st(m), x, y)), Q>}(Mg.Is.view(St.Ctx.N(c), w, x, X, Ca.one_p(c, w, m, l, x, X, ox), 20n, ku), Mg.Is.view(St.Ctx.N(c), w, y, Y, Ca.one_p(c, w, m, l, y, Y, oy), 20n, kt))
    case Way.all{e, +ku, +kt}:
      %Equal.sym(Nat, n, 3n, e) : Fitd<c, w, m, Cv.Fit.go(_, St.st(m), l, x, y, u, t), Q>
      alls(c, w, m, ok, hc, ba, l, x, y, X, Y, ox, oy, Q, through(m, St.Ctx.ds(c), U, T, X, Y, Q, i, ru, rt), Mg.Is.view(St.Ctx.N(c), w, x, X, Ca.one_p(c, w, m, l, x, X, ox), 17n, ku), Mg.Is.view(St.Ctx.N(c), w, y, Y, Ca.one_p(c, w, m, l, y, Y, oy), 17n, kt))
    case Way.conv{e}:
      %Equal.sym(Nat, n, 4n, e) : Fitd<c, w, m, Cv.Fit.go(_, St.st(m), l, x, y, u, t), Q>
      fit_is(c, w, m, Cv.Conv.of(St.st(m), l, u, t), Q,
        Cr.said_by(c, w, m, Cv.Conv.of(St.st(m), l, u, t), TD.ConvD<St.Ctx.ds(c), U, T>, Q, Cp.mays_map(m, TD.FitsD<St.Ctx.ds(c), U, T> -> Q, TD.ConvD<St.Ctx.ds(c), U, T> -> Q, i, f => z => f(TD.FitsD.conv{z})),
          Cr.conv_of(c, w, m, ok, hc, ba, l, u, t, U, T, ou, ot)))

def heads(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +u: U32, +t: U32, +U: Bk.Term, +T: Bk.Term, +ou: Ca.One<c, w, m, l, u, U>, +ot: Ca.One<c, w, m, l, t, T>, -Q: Data, i: Ca.Mays<m, TD.FitsD<St.Ctx.ds(c), U, T> -> Q>) -> Fitd<c, w, m, Cv.Fit.a(E.Weak.of(St.st(m), u), l, t, u), Q>:
  Co.ran_use(c, w, m, E.Weak.of(St.st(m), u), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), U, R>, Fitd<c, w, m, Cv.Fit.a(E.Weak.of(St.st(m), u), l, t, u), Q>,
    El.weak(c, w, m, ok, hc, ba, u, U, Ca.one_p(c, w, m, l, u, U, ou), Ca.one_t(c, w, m, l, u, U, ou)),
    w1 => m1 => +x => X => e1 => ok1 => la1 => px => _ => tx => rx =>
      Co.ran_use(c, w1, m1, E.Weak.of(St.st(m1), t), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), T, R>, Fitd<c, w, m, Cv.Fit.a(E.Weak.of(St.st(m), u), l, t, u), Q>,
        El.weak(c, w1, m1, ok1, hc, ba, t, T, Sl.is_later(c, w, m, w1, m1, la1, t, T, Ca.one_p(c, w, m, l, t, T, ot)), Ca.one_t(c, w, m, l, t, T, ot)),
        w2 => m2 => +y => Y => e2 => ok2 => la2 => py => _ => ty => ry =>
          (+la: St.Later<w, m, w2, m2> = Sl.later_trans(w, m, w1, m1, w2, m2, la1, la2);
           +rx2: St.May<m2, MF.Run<St.Ctx.ds(c), U, X>> = Sl.may_later(w1, m1, w2, m2, MF.Run<St.Ctx.ds(c), U, X>, la2, rx);
           %Equal.sym(S.St & U32, E.Weak.of(St.st(m), u), (St.st(m1), x), e1) : Fitd<c, w, m, Cv.Fit.a(_, l, t, u), Q>;
           %Equal.sym(S.St & U32, E.Weak.of(St.st(m1), t), (St.st(m2), y), e2) : Fitd<c, w, m, Cv.Fit.b(_, l, x, u, t), Q>;
           fitd_from(c, w, m, w2, m2, la, Cv.Fit.b((St.st(m2), y), l, x, u, t), Q,
             go(c, w2, m2, ok2, hc, ba, l, u, t, U, T, Ca.one_later(c, w, m, w2, m2, la, l, u, U, ou), Ca.one_later(c, w, m, w2, m2, la, l, t, T, ot), Q, Ca.mays_later(w, m, w2, m2, TD.FitsD<St.Ctx.ds(c), U, T> -> Q, la, i), x, y, X, Y,
               Cg.one_run(c, w2, m2, St.Ctx.ds(c), Co.base_so(c, ba), l, x, U, X, Sl.is_later(c, w1, m1, w2, m2, la2, x, X, px), tx, Sl.may_later(w, m, w2, m2, Co.Low(U, l), la, Ca.one_b(c, w, m, l, u, U, ou)), rx2),
               Cg.one_run(c, w2, m2, St.Ctx.ds(c), Co.base_so(c, ba), l, y, T, Y, py, ty, Sl.may_later(w, m, w2, m2, Co.Low(T, l), la, Ca.one_b(c, w, m, l, t, T, ot)), ry),
               rx2, ry, Cv.Fit.way(x, y), way_at(x, y, U32.is_eq(x, y), {==}, U32.is_eq(S.Ref.kind(x), S.Ref.kind(y)), {==}, U32.is_eq(S.Ref.kind(x), S.K.TYP()), {==}, U32.is_eq(S.Ref.kind(x), S.K.ENU()), {==}, U32.is_eq(S.Ref.kind(x), S.K.ALL()), {==}))))))

# a run of fewer steps
def Runs(+c: St.Ctx, -p: Nat) -> Type:
  @-w: Mg.Rows -> @+m: St.M -> @+ok: St.Ok<c, w, m> -> @-k: Cv.Fit -> @-Q: Data -> Fit.Of<c, w, m, k, Q> -> St.Said<c, w, m, Cv.Fit.run(p, k), Q>

def run_fitd(+c: St.Ctx, -w: Mg.Rows, -m: St.M, -p: Nat, ih: Runs(c, p), -r: Cv.Fit, -Q: Data, x: Fitd<c, w, m, r, Q>) -> St.Said<c, w, m, Cv.Fit.run(p, r), Q>:
  match x:
    case Fitd{w2, +m2, +ok, +la, o}:
      Cr.said_from(c, w, m, w2, m2, la, Cv.Fit.run(p, r), Q, ih(w2, m2, ok, r, Q, o))

def step(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, -k: Cv.Fit, -Q: Data, -p: Nat, ih: Runs(c, p), ih2: Runs(c, p), o: Fit.Of<c, w, m, k, Q>) -> St.Said<c, w, m, Cv.Fit.run(1n+p, k), Q>:
  match o:
    case Fit.Of.done{+y, +e, +q}:
      %Equal.sym(Cv.Fit, k, Cv.Fit.done{St.st(m), y}, e) : St.Said<c, w, m, Cv.Fit.run(1n+p, _), Q>
      St.Said{w, m, y, {==}, ok, Sl.later_refl(w, m), q}
    case Fit.Of.ask{+l, +u, +t, +U, +T, +e, +ou, +ot, i}:
      %Equal.sym(Cv.Fit, k, Cv.Fit.ask{St.st(m), l, u, t}, e) : St.Said<c, w, m, Cv.Fit.run(1n+p, _), Q>
      run_fitd(c, w, m, p, ih, Cv.Fit.of(U32.is_eq(u, t), St.st(m), l, u, t), Q, {\{True: e2 => fitd_done(c, w, m, ok, Q, True{}, St.If.yes{Ca.mays_use(m, TD.FitsD<St.Ctx.ds(c), U, T>, Q, i, St.May.yes{TD.FitsD.conv{Ca.one_conv(c, w, m, ok, u, t, U, T, Ca.one_p(c, w, m, l, u, U, ou), Ca.one_p(c, w, m, l, t, T, ot), Nq.eq.of(u, t, e2))}})}); \{False: e2 => heads(c, w, m, ok, hc, ba, l, u, t, U, T, ou, ot, Q, i); \{}}} : @y2: Bool -> @e2: {U32.is_eq(u, t) == y2 : Bool} -> Fitd<c, w, m, Cv.Fit.of(y2, St.st(m), l, u, t), Q>}(U32.is_eq(u, t), {==}))
    case Fit.Of.two{+l, +u, +t, +a, +b, +U, +T, +A, +B, +e, +ou, +ot, +pa, +pb, +ca, +cb, +la, +lb, i}:
      %Equal.sym(Cv.Fit, k, Cv.Fit.two{St.st(m), l, u, t, a, b}, e) : St.Said<c, w, m, Cv.Fit.run(1n+p, _), Q>
      run_fitd(c, w, m, p, ih, Cv.Fit.next(Cv.Fit.run(p, Cv.Fit.ask{St.st(m), l, u, t}), l, a, b), Q,
        {\{St.Said: +w2 => +m2 => +y5 => +e4 => +ok3 => +lt => +q5 => (%Equal.sym(S.St & Bool, Cv.Fit.run(p, Cv.Fit.ask{St.st(m), l, u, t}), (St.st(m2), y5), e4) : Fitd<c, w, m, Cv.Fit.next(_, l, a, b), Q>; fitd_from(c, w, m, w2, m2, lt, Cv.Fit.next.if(Bool.and(y5, U32.is_lt(l, S.LEVELS())), St.st(m2), l, a, b), Q, {\{True: q3 => \{True: +ez2 => opened_use(c, w2, m2, Cv.Bind.two(St.st(m2), a, b, [S.Ref.free(l)]), U32.add(l, 1), A, B, Fitd<c, w2, m2, Cv.Fit.next.if(True{}, St.st(m2), l, a, b), Q>, (+n = U32.to_nat(l); +es: List<&2, Bk.Term> = Con{Fr.Term.free(n), Nil{}}; Co.twoed_use(c, w2, m2, Cv.Bind.two(St.st(m2), a, b, [S.Ref.free(l)]), Ev.Term.subst(A, es, 0n), Ev.Term.subst(B, es, 0n), Opened<c, w2, m2, Cv.Bind.two(St.st(m2), a, b, [S.Ref.free(l)]), U32.add(l, 1), A, B>, Co.bind_two(c, w2, m2, ok3, hc, a, b, [S.Ref.free(l)], A, B, es, Sl.is_later(c, w, m, w2, m2, lt, a, A, pa), Sl.is_later(c, w, m, w2, m2, lt, b, B, pb), Su.Both{Su.Both{Co.is_free_at(c, w2, l, n, Nq.lt.trans(l, S.LEVELS(), 16777216, ez2, {==}), {==}), {==}}, Unit{}}, ca, cb), w22 => m22 => x2 => y22 => X2 => Y2 => e22 => ok22 => la3 => px => py => tx => ty => qx => qy => Opened{w22, m22, x2, y22, X2, Y2, e22, ok22, la3, Ca.One{px, tx, Ca.may_zip(m22, Co.Low(A, l), {X2 == Ev.Term.subst(A, es, 0n) : Bk.Term}, Co.Low(X2, U32.add(l, 1)), Sl.may_later(w2, m2, w22, m22, Co.Low(A, l), la3, Sl.may_later(w, m, w2, m2, Co.Low(A, l), lt, la)), qx, h2 => q2 => Co.below_eq(U32.to_nat(U32.add(l, 1)), X2, Ev.Term.subst(A, es, 0n), q2, Co.low_one(A, l, ez2)(h2)))}, Ca.One{py, ty, Ca.may_zip(m22, Co.Low(B, l), {Y2 == Ev.Term.subst(B, es, 0n) : Bk.Term}, Co.Low(Y2, U32.add(l, 1)), Sl.may_later(w2, m2, w22, m22, Co.Low(B, l), la3, Sl.may_later(w, m, w2, m2, Co.Low(B, l), lt, lb)), qy, h2 => q2 => Co.below_eq(U32.to_nat(U32.add(l, 1)), Y2, Ev.Term.subst(B, es, 0n), q2, Co.low_one(B, l, ez2)(h2)))}, Ca.mays_app(m22, {Y2 == Ev.Term.subst(B, es, 0n) : Bk.Term}, TD.FitsD<St.Ctx.ds(c), X2, Y2> -> TD.FitsD<St.Ctx.ds(c), A, B>, Ca.mays_app(m22, {X2 == Ev.Term.subst(A, es, 0n) : Bk.Term}, {Y2 == Ev.Term.subst(B, es, 0n) : Bk.Term} -> TD.FitsD<St.Ctx.ds(c), X2, Y2> -> TD.FitsD<St.Ctx.ds(c), A, B>, Ca.mays_app(m22, Co.Low(B, l), {X2 == Ev.Term.subst(A, es, 0n) : Bk.Term} -> {Y2 == Ev.Term.subst(B, es, 0n) : Bk.Term} -> TD.FitsD<St.Ctx.ds(c), X2, Y2> -> TD.FitsD<St.Ctx.ds(c), A, B>, Ca.mays_app(m22, Co.Low(A, l), Co.Low(B, l) -> {X2 == Ev.Term.subst(A, es, 0n) : Bk.Term} -> {Y2 == Ev.Term.subst(B, es, 0n) : Bk.Term} -> TD.FitsD<St.Ctx.ds(c), X2, Y2> -> TD.FitsD<St.Ctx.ds(c), A, B>, Ca.Mays.yes{hb2 => hd2 => ex => ey => z2 => Fr.fits_body(St.Ctx.ds(c), Co.base_so(c, ba), A, B, n, hb2, hd2, (%ex : TD.FitsD<St.Ctx.ds(c), _, Ev.Term.subst(B, es, 0n)>; %ey : TD.FitsD<St.Ctx.ds(c), X2, _>; z2))}, Sl.may_later(w2, m2, w22, m22, Co.Low(A, l), la3, Sl.may_later(w, m, w2, m2, Co.Low(A, l), lt, la))), Sl.may_later(w2, m2, w22, m22, Co.Low(B, l), la3, Sl.may_later(w, m, w2, m2, Co.Low(B, l), lt, lb))), qx), qy)})), w23 => m23 => x3 => y3 => X => Y => e3 => ok2 => la2 => ox => oy => j => (%Equal.sym(Cv.Two, Cv.Bind.two(St.st(m2), a, b, [S.Ref.free(l)]), Cv.Two{St.st(m23), x3, y3}, e3) : Fitd<c, w2, m2, Cv.Fit.next.at(_, l), Q>; fitd_from(c, w2, m2, w23, m23, la2, Cv.Fit.ask{St.st(m23), U32.inc(l), x3, y3}, Q, (%Co.add_one(l) : Fitd<c, w23, m23, Cv.Fit.ask{St.st(m23), _, x3, y3}, Q>; fitd_ask(c, w23, m23, ok2, hc, ba, U32.add(l, 1), x3, y3, X, Y, ox, oy, Q, Ca.mays_then(m23, TD.FitsD<St.Ctx.ds(c), X, Y>, TD.FitsD<St.Ctx.ds(c), A, B>, Q, Ca.mays_later(w2, m2, w23, m23, TD.FitsD<St.Ctx.ds(c), A, B> -> Q, la2, Ca.mays_app(m2, TD.FitsD<St.Ctx.ds(c), U, T>, TD.FitsD<St.Ctx.ds(c), A, B> -> Q, Ca.mays_later(w, m, w2, m2, (TD.FitsD<St.Ctx.ds(c), U, T>) -> TD.FitsD<St.Ctx.ds(c), A, B> -> Q, lt, i), Cr.if_true(St.May<m2, (TD.FitsD<St.Ctx.ds(c), U, T>)>, q3))), j)))))); \{False: +ez2 => fitd_done(c, w2, m2, ok3, Q, False{}, St.If.no{{==}}); \{}}}; \{False: q3 => _ => +ez2 => fitd_done(c, w2, m2, ok3, Q, False{}, St.If.no{{==}}); \{}}} : @y4: Bool -> @q4: St.If<y4, St.May<m2, (TD.FitsD<St.Ctx.ds(c), U, T>)>> -> @z3: Bool -> @+ez2: {U32.is_lt(l, S.LEVELS()) == z3 : Bool} -> Fitd<c, w2, m2, Cv.Fit.next.if(Bool.and(y4, z3), St.st(m2), l, a, b), Q>}(y5, q5, U32.is_lt(l, S.LEVELS()), {==}))); \{}} : @x4: St.Said<c, w, m, Cv.Fit.run(p, Cv.Fit.ask{St.st(m), l, u, t}), (TD.FitsD<St.Ctx.ds(c), U, T>)> -> Fitd<c, w, m, Cv.Fit.next(Cv.Fit.run(p, Cv.Fit.ask{St.st(m), l, u, t}), l, a, b), Q>}(run_fitd(c, w, m, p, ih2, Cv.Fit.ask{St.st(m), l, u, t}, TD.FitsD<St.Ctx.ds(c), U, T>, fitd_ask(c, w, m, ok, hc, ba, l, u, t, U, T, ou, ot, TD.FitsD<St.Ctx.ds(c), U, T>, Ca.Mays.yes{x => x}))))

def run(n: Nat, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, -k: Cv.Fit, -Q: Data, o: Fit.Of<c, w, m, k, Q>) -> St.Said<c, w, m, Cv.Fit.run(n, k), Q>:
  match n:
    case 0n:
      match o:
        case Fit.Of.done{+y, +e, _}:
          %Equal.sym(Cv.Fit, k, Cv.Fit.done{St.st(m), y}, e) : St.Said<c, w, m, Cv.Fit.halt(_), Q>
          Cr.halted(c, w, m, Q, Sl.halt(c, w, m, ok))
        case Fit.Of.ask{+l, +u, +t, +U, +T, +e, _, _, _}:
          %Equal.sym(Cv.Fit, k, Cv.Fit.ask{St.st(m), l, u, t}, e) : St.Said<c, w, m, Cv.Fit.halt(_), Q>
          Cr.halted(c, w, m, Q, Sl.halt(c, w, m, ok))
        case Fit.Of.two{+l, +u, +t, +a, +b, +U, +T, +A, +B, +e, _, _, _, _, _, _, _, _, _}:
          %Equal.sym(Cv.Fit, k, Cv.Fit.two{St.st(m), l, u, t, a, b}, e) : St.Said<c, w, m, Cv.Fit.halt(_), Q>
          Cr.halted(c, w, m, Q, Sl.halt(c, w, m, ok))
    case 1n++p:
      step(c, w, m, ok, hc, ba, k, Q, p,
        w2 => m2 => ok2 => k2 => Q2 => o2 => run(p, c, w2, m2, ok2, hc, ba, k2, Q2, o2),
        w2 => m2 => ok2 => k2 => Q2 => o2 => run(p, c, w2, m2, ok2, hc, ba, k2, Q2, o2), o)

# whether u fits t
def fits_of(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +u: U32, +t: U32, +U: Bk.Term, +T: Bk.Term, +ou: Ca.One<c, w, m, l, u, U>, +ot: Ca.One<c, w, m, l, t, T>) -> St.Said<c, w, m, Cv.Fits.of(St.st(m), l, u, t), TD.FitsD<St.Ctx.ds(c), U, T>>:
  run(S.Steps.of(u), c, w, m, ok, hc, ba, Cv.Fit.ask{St.st(m), l, u, t}, TD.FitsD<St.Ctx.ds(c), U, T>, Fit.Of.ask{l, u, t, U, T, {==}, ou, ot, Ca.Mays.yes{x => x}})

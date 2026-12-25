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
import ../../../Compiler/shared/wasm/sums.bend as Us
import ../../../Compiler/Link/proofs/num_nat.bend as Nn
import ../../../Compiler/Link/proofs/num_long.bend as Nl
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./array.bend as Ar
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co
import ./conv_parts.bend as Cp

# Two rows of one kind
# ====================

# the question of two rows of the kind k. v: the parts of the first one
def Rows(k: Nat, v: S.View, l: U32, b: U32) -> Cv.Ask:
  match v:
    case S.View{s, m, x, y, z}:
      Cv.Ask.parts(k, S.Row.view(s, b), l, m, x, y, z)

def rows_is(v: S.View, +k: U32, +l: U32, +b: U32) -> {Cv.Ask.rows(v, k, l, b) == Rows(U32.to_nat(k), v, l, b) : Cv.Ask}:
  match v:
    case S.View{s, m, x, y, z}:
      {==}

# Binders
# -------

def up_one(+l: U32, h: {U32.is_lt(l, S.LEVELS()) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(l), U32.to_nat(U32.add(l, 1))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.add(l, 1)), 1n+U32.to_nat(l), Co.level_one(l, h)) : {Nat.is_le(U32.to_nat(l), _) == True{} : Bool}
  Co.le_add(1n, U32.to_nat(l))

def up_two(+l: U32, h: {U32.is_lt(l, S.LEVELS()) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(l), U32.to_nat(U32.add(l, 2))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.add(l, 2)), 2n+U32.to_nat(l), Co.level_two(l, h)) : {Nat.is_le(U32.to_nat(l), _) == True{} : Bool}
  Co.le_add(2n, U32.to_nat(l))

def binder_yes(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +hl: {U32.is_lt(l, S.LEVELS()) == True{} : Bool},
  +a: U32, +x: U32, +b: U32, +d: U32, +A: Bk.Term, +X: Bk.Term, +B: Bk.Term, +D: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ox: Ca.One<c, w, m, l, x, X>,
  pb: St.Is(c, w, b, B), pd: St.Is(c, w, d, D), cb: {Nat.is_le(Mg.Term.loose(B), 1n) == True{} : Bool}, cd: {Nat.is_le(Mg.Term.loose(D), 1n) == True{} : Bool},
  +bb: St.May<m, Co.Low(B, l)>, +bd: St.May<m, Co.Low(D, l)>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, X> -> TD.ConvD<St.Ctx.ds(c), B, D> -> Q>
) -> Ca.Asked<c, w, m, Cv.Ask.binder.if(True{}, St.st(m), l, a, b, x, d), Q>:
  +l2 = U32.add(l, 1)
  Co.opened_use(c, w, m, Cv.Bind.two(St.st(m), b, d, [S.Ref.free(l)]), l2, B, D, Ca.Asked<c, w, m, Cv.Ask.binder.if(True{}, St.st(m), l, a, b, x, d), Q>,
    Co.open_one(c, w, m, ok, hc, ba, l, hl, b, d, B, D, pb, pd, cb, cd, bb, bd),
    w2 => m2 => u => v => U => V => e => ok2 => la => ou => ov => j =>
      (%Equal.sym(Cv.Two, Cv.Bind.two(St.st(m), b, d, [S.Ref.free(l)]), Cv.Two{St.st(m2), u, v}, e) : Ca.Asked<c, w, m, Cv.Ask.bind(_, l, a, x, 1), Q>;
       Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.all{St.st(m2), l2, Cv.Goals.eq{a, x, Cv.Ask.one(u, v)}}, Q,
         Cp.ask_all(c, w2, m2, ok2, l2, Q, Cv.Goals.eq{a, x, Cv.Ask.one(u, v)}, Con{Ca.Eq{A, X}, Con{Ca.Eq{U, V}, Nil{}}},
           Cp.goals_two(c, w2, m2, l2, a, x, A, X,
             Cp.one_up(c, w2, m2, l, l2, a, A, up_one(l, hl), Ca.one_later(c, w, m, w2, m2, la, l, a, A, oa)),
             Cp.one_up(c, w2, m2, l, l2, x, X, up_one(l, hl), Ca.one_later(c, w, m, w2, m2, la, l, x, X, ox)), u, v, U, V, ou, ov),
           Cp.mays_zip(m2, TD.ConvD<St.Ctx.ds(c), A, X> -> TD.ConvD<St.Ctx.ds(c), B, D> -> Q, TD.ConvD<St.Ctx.ds(c), U, V> -> TD.ConvD<St.Ctx.ds(c), B, D>, TD.ConvD<St.Ctx.ds(c), A, X> -> TD.ConvD<St.Ctx.ds(c), U, V> -> Q,
             Ca.mays_later(w, m, w2, m2, TD.ConvD<St.Ctx.ds(c), A, X> -> TD.ConvD<St.Ctx.ds(c), B, D> -> Q, la, i), j, f => g => p => q => f(p, g(q)))))))

def lam_yes(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +hl: {U32.is_lt(l, S.LEVELS()) == True{} : Bool}, +b: U32, +d: U32, +B: Bk.Term, +D: Bk.Term,
  pb: St.Is(c, w, b, B), pd: St.Is(c, w, d, D), cb: {Nat.is_le(Mg.Term.loose(B), 1n) == True{} : Bool}, cd: {Nat.is_le(Mg.Term.loose(D), 1n) == True{} : Bool},
  +bb: St.May<m, Co.Low(B, l)>, +bd: St.May<m, Co.Low(D, l)>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), B, D> -> Q>
) -> Ca.Asked<c, w, m, Cv.Ask.binder.if(True{}, St.st(m), l, 0, b, 0, d), Q>:
  +l2 = U32.add(l, 1)
  Co.opened_use(c, w, m, Cv.Bind.two(St.st(m), b, d, [S.Ref.free(l)]), l2, B, D, Ca.Asked<c, w, m, Cv.Ask.binder.if(True{}, St.st(m), l, 0, b, 0, d), Q>,
    Co.open_one(c, w, m, ok, hc, ba, l, hl, b, d, B, D, pb, pd, cb, cd, bb, bd),
    w2 => m2 => u => v => U => V => e => ok2 => la => ou => ov => j =>
      (%Equal.sym(Cv.Two, Cv.Bind.two(St.st(m), b, d, [S.Ref.free(l)]), Cv.Two{St.st(m2), u, v}, e) : Ca.Asked<c, w, m, Cv.Ask.bind(_, l, 0, 0, 1), Q>;
       Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.all{St.st(m2), l2, Cv.Goals.eq{0, 0, Cv.Ask.one(u, v)}}, Q,
         Cp.ask_all(c, w2, m2, ok2, l2, Q, Cv.Goals.eq{0, 0, Cv.Ask.one(u, v)}, Con{Ca.Eq{U, V}, Nil{}},
           Ca.Goals.Of.skip{0, Cv.Ask.one(u, v), {==}, Cp.goals_eq(c, w2, m2, l2, u, v, U, V, ou, ov, Cv.Goals.nil{}, Nil{}, Cp.goals_nil(c, w2, m2, l2))},
           Ca.mays_then(m2, TD.ConvD<St.Ctx.ds(c), U, V>, TD.ConvD<St.Ctx.ds(c), B, D>, Q, Ca.mays_later(w, m, w2, m2, TD.ConvD<St.Ctx.ds(c), B, D> -> Q, la, i), j)))))

# two rewrites
def rwt_yes(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +hl: {U32.is_lt(l, S.LEVELS()) == True{} : Bool},
  +a: U32, +x: U32, +b: U32, +d: U32, +f: U32, +g: U32, +A: Bk.Term, +X: Bk.Term, +B: Bk.Term, +D: Bk.Term, +F: Bk.Term, +G: Bk.Term,
  +oa: Ca.One<c, w, m, l, a, A>, +ox: Ca.One<c, w, m, l, x, X>, +of: Ca.One<c, w, m, l, f, F>, +og: Ca.One<c, w, m, l, g, G>,
  pb: St.Is(c, w, b, B), pd: St.Is(c, w, d, D), cb: {Nat.is_le(Mg.Term.loose(B), 2n) == True{} : Bool}, cd: {Nat.is_le(Mg.Term.loose(D), 2n) == True{} : Bool},
  +bb: St.May<m, Co.Low(B, l)>, +bd: St.May<m, Co.Low(D, l)>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, X> -> TD.ConvD<St.Ctx.ds(c), B, D> -> TD.ConvD<St.Ctx.ds(c), F, G> -> Q>
) -> Ca.Asked<c, w, m, Cv.Ask.rwts(True{}, St.st(m), l, a, b, f, x, d, g), Q>:
  +l2 = U32.add(l, 2)
  +e2: List<&2, U32> = [S.Ref.free(U32.inc(l)), S.Ref.free(l)]
  Co.opened_use(c, w, m, Cv.Bind.two(St.st(m), b, d, e2), l2, B, D, Ca.Asked<c, w, m, Cv.Ask.rwts(True{}, St.st(m), l, a, b, f, x, d, g), Q>,
    Co.open_two(c, w, m, ok, hc, ba, l, hl, b, d, B, D, pb, pd, cb, cd, bb, bd),
    w2 => m2 => u => v => U => V => e => ok2 => la => ou => ov => j =>
      (%Equal.sym(Cv.Two, Cv.Bind.two(St.st(m), b, d, e2), Cv.Two{St.st(m2), u, v}, e) : Ca.Asked<c, w, m, Cv.Ask.rwt(_, l, a, f, x, g), Q>;
       Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.all{St.st(m2), l2, Cv.Goals.eq{a, x, Cv.Goals.eq{u, v, Cv.Ask.one(f, g)}}}, Q,
         Cp.ask_all(c, w2, m2, ok2, l2, Q, Cv.Goals.eq{a, x, Cv.Goals.eq{u, v, Cv.Ask.one(f, g)}}, Con{Ca.Eq{A, X}, Con{Ca.Eq{U, V}, Con{Ca.Eq{F, G}, Nil{}}}},
           Cp.goals_eq(c, w2, m2, l2, a, x, A, X,
             Cp.one_up(c, w2, m2, l, l2, a, A, up_two(l, hl), Ca.one_later(c, w, m, w2, m2, la, l, a, A, oa)),
             Cp.one_up(c, w2, m2, l, l2, x, X, up_two(l, hl), Ca.one_later(c, w, m, w2, m2, la, l, x, X, ox)),
             Cv.Goals.eq{u, v, Cv.Ask.one(f, g)}, Con{Ca.Eq{U, V}, Con{Ca.Eq{F, G}, Nil{}}},
             Cp.goals_two(c, w2, m2, l2, u, v, U, V, ou, ov, f, g, F, G,
               Cp.one_up(c, w2, m2, l, l2, f, F, up_two(l, hl), Ca.one_later(c, w, m, w2, m2, la, l, f, F, of)),
               Cp.one_up(c, w2, m2, l, l2, g, G, up_two(l, hl), Ca.one_later(c, w, m, w2, m2, la, l, g, G, og)))),
           Cp.mays_zip(m2, TD.ConvD<St.Ctx.ds(c), A, X> -> TD.ConvD<St.Ctx.ds(c), B, D> -> TD.ConvD<St.Ctx.ds(c), F, G> -> Q, TD.ConvD<St.Ctx.ds(c), U, V> -> TD.ConvD<St.Ctx.ds(c), B, D>, TD.ConvD<St.Ctx.ds(c), A, X> -> TD.ConvD<St.Ctx.ds(c), U, V> -> TD.ConvD<St.Ctx.ds(c), F, G> -> Q,
             Ca.mays_later(w, m, w2, m2, TD.ConvD<St.Ctx.ds(c), A, X> -> TD.ConvD<St.Ctx.ds(c), B, D> -> TD.ConvD<St.Ctx.ds(c), F, G> -> Q, la, i), j, h => k => p => q => r => h(p, k(q), r))))))

def rwt_go(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, y: Bool, +e: {U32.is_lt(l, S.LEVELS()) == y : Bool},
  +a: U32, +x: U32, +b: U32, +d: U32, +f: U32, +g: U32, +A: Bk.Term, +X: Bk.Term, +B: Bk.Term, +D: Bk.Term, +F: Bk.Term, +G: Bk.Term,
  +oa: Ca.One<c, w, m, l, a, A>, +ox: Ca.One<c, w, m, l, x, X>, +of: Ca.One<c, w, m, l, f, F>, +og: Ca.One<c, w, m, l, g, G>,
  pb: St.Is(c, w, b, B), pd: St.Is(c, w, d, D), cb: {Nat.is_le(Mg.Term.loose(B), 2n) == True{} : Bool}, cd: {Nat.is_le(Mg.Term.loose(D), 2n) == True{} : Bool},
  +bb: St.May<m, Co.Low(B, l)>, +bd: St.May<m, Co.Low(D, l)>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, X> -> TD.ConvD<St.Ctx.ds(c), B, D> -> TD.ConvD<St.Ctx.ds(c), F, G> -> Q>
) -> Ca.Asked<c, w, m, Cv.Ask.rwts(y, St.st(m), l, a, b, f, x, d, g), Q>:
  match y:
    case False{}:
      Ca.ask_no(c, w, m, ok, Q)
    case True{}:
      rwt_yes(c, w, m, ok, hc, ba, l, e, a, x, b, d, f, g, A, X, B, D, F, G, oa, ox, of, og, pb, pd, cb, cd, bb, bd, Q, i)

def binder_go(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, y: Bool, hl: {y == True{} : Bool} -> {U32.is_lt(l, S.LEVELS()) == True{} : Bool},
  +a: U32, +x: U32, +b: U32, +d: U32, +A: Bk.Term, +X: Bk.Term, +B: Bk.Term, +D: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ox: Ca.One<c, w, m, l, x, X>,
  pb: St.Is(c, w, b, B), pd: St.Is(c, w, d, D), cb: {Nat.is_le(Mg.Term.loose(B), 1n) == True{} : Bool}, cd: {Nat.is_le(Mg.Term.loose(D), 1n) == True{} : Bool},
  +bb: St.May<m, Co.Low(B, l)>, +bd: St.May<m, Co.Low(D, l)>, -Q: Data, i: {y == True{} : Bool} -> Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, X> -> TD.ConvD<St.Ctx.ds(c), B, D> -> Q>
) -> Ca.Asked<c, w, m, Cv.Ask.binder.if(y, St.st(m), l, a, b, x, d), Q>:
  match y:
    case False{}:
      Ca.ask_no(c, w, m, ok, Q)
    case True{}:
      binder_yes(c, w, m, ok, hc, ba, l, hl({==}), a, x, b, d, A, X, B, D, oa, ox, pb, pd, cb, cd, bb, bd, Q, i({==}))

def lam_go(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, y: Bool, hl: {y == True{} : Bool} -> {U32.is_lt(l, S.LEVELS()) == True{} : Bool},
  +b: U32, +d: U32, +B: Bk.Term, +D: Bk.Term,
  pb: St.Is(c, w, b, B), pd: St.Is(c, w, d, D), cb: {Nat.is_le(Mg.Term.loose(B), 1n) == True{} : Bool}, cd: {Nat.is_le(Mg.Term.loose(D), 1n) == True{} : Bool},
  +bb: St.May<m, Co.Low(B, l)>, +bd: St.May<m, Co.Low(D, l)>, -Q: Data, i: {y == True{} : Bool} -> Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), B, D> -> Q>
) -> Ca.Asked<c, w, m, Cv.Ask.binder.if(y, St.st(m), l, 0, b, 0, d), Q>:
  match y:
    case False{}:
      Ca.ask_no(c, w, m, ok, Q)
    case True{}:
      lam_yes(c, w, m, ok, hc, ba, l, hl({==}), b, d, B, D, pb, pd, cb, cd, bb, bd, Q, i({==}))

def k_app(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 1n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 1n, B>
) -> Ca.Asked<c, w, m, Rows(1n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, +kb1, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, +kb2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(1n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(1n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.App{Mg.Quan.of(m1), X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.App{Mg.Quan.of(m2), X2, Y2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.App{Mg.Quan.of(m1), X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.App{Mg.Quan.of(m2), X2, Y2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_when(c, w, m, ok, l, Q, Cv.Quan.same(m1, m2), Cv.Goals.eq{a1, a2, Cv.Ask.one(b1, b2)}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Nil{}}},
        Cp.goals_two(c, w, m, l, a1, a2, X1, X2, Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Cp.most_zl(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, b1, b2, Y1, Y2, Ca.One{pb1, Cp.most_zr(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb2, Cp.most_zr(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}),
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.App{Mg.Quan.of(m1), X1, Y1}, Bk.Term.App{Mg.Quan.of(m2), X2, Y2}, eq1, eq2, Cp.cq_app(St.Ctx.ds(c), m1, m2, X1, X2, Y1, Y2, h, p, q)))))

def k_apl(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 2n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 2n, B>
) -> Ca.Asked<c, w, m, Rows(2n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, +kb1, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, +kb2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(2n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(2n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.App{Mg.Quan.of(m1), X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.App{Mg.Quan.of(m2), X2, Y2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.App{Mg.Quan.of(m1), X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.App{Mg.Quan.of(m2), X2, Y2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_when(c, w, m, ok, l, Q, Cv.Quan.same(m1, m2), Cv.Goals.eq{a1, a2, Cv.Ask.one(b1, b2)}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Nil{}}},
        Cp.goals_two(c, w, m, l, a1, a2, X1, X2, Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Cp.most_zl(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, b1, b2, Y1, Y2, Ca.One{pb1, Cp.most_zr(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb2, Cp.most_zr(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}),
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.App{Mg.Quan.of(m1), X1, Y1}, Bk.Term.App{Mg.Quan.of(m2), X2, Y2}, eq1, eq2, Cp.cq_app(St.Ctx.ds(c), m1, m2, X1, X2, Y1, Y2, h, p, q)))))

def k_tup(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 13n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 13n, B>
) -> Ca.Asked<c, w, m, Rows(13n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, +kb1, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, +kb2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(13n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(13n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Tup{Mg.Quan.of(m1), X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Tup{Mg.Quan.of(m2), X2, Y2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Tup{Mg.Quan.of(m1), X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Tup{Mg.Quan.of(m2), X2, Y2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_when(c, w, m, ok, l, Q, Cv.Quan.same(m1, m2), Cv.Goals.eq{a1, a2, Cv.Ask.one(b1, b2)}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Nil{}}},
        Cp.goals_two(c, w, m, l, a1, a2, X1, X2, Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Cp.most_zl(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, b1, b2, Y1, Y2, Ca.One{pb1, Cp.most_zr(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb2, Cp.most_zr(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}),
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Tup{Mg.Quan.of(m1), X1, Y1}, Bk.Term.Tup{Mg.Quan.of(m2), X2, Y2}, eq1, eq2, Cp.cq_tup(St.Ctx.ds(c), m1, m2, X1, X2, Y1, Y2, h, p, q)))))

def k_min(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 8n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 8n, B>
) -> Ca.Asked<c, w, m, Rows(8n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, +kb1, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, +kb2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(8n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(8n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Min{X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Min{X2, Y2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Min{X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Min{X2, Y2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_all(c, w, m, ok, l, Q, Cv.Goals.eq{a1, a2, Cv.Ask.one(b1, b2)}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Nil{}}}, Cp.goals_two(c, w, m, l, a1, a2, X1, X2, Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Cp.most_zl(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, b1, b2, Y1, Y2, Ca.One{pb1, Cp.most_zr(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb2, Cp.most_zr(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}), Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Min{X1, Y1}, Bk.Term.Min{X2, Y2}, eq1, eq2, Cp.cv_min(St.Ctx.ds(c), X1, X2, Y1, Y2, p, q)))))

def name_at(-N: Mg.Names, -j: U32, +k: U32, e: {j == k : U32}) -> {Mg.Names.get(N, j) == Mg.Names.get(N, k) : Mg.Name}:
  %e : {Mg.Names.get(N, j) == Mg.Names.get(N, _) : Mg.Name}
  {==}

def cv_mats(-ds: List<&2, Bk.Def>, +j: Mg.Name, -k: Mg.Name, e: {j == k : Mg.Name}, +h1: Bk.Term, +h2: Bk.Term, +m1: Bk.Term, +m2: Bk.Term, x: TD.ConvD<ds, h1, h2>, y: TD.ConvD<ds, m1, m2>) -> TD.ConvD<ds, Bk.Term.Mat{j, h1, m1}, Bk.Term.Mat{k, h2, m2}>:
  %e : TD.ConvD<ds, Bk.Term.Mat{j, h1, m1}, Bk.Term.Mat{_, h2, m2}>
  Cp.cv_mat(ds, j, h1, h2, m1, m2, x, y)

def k_mat(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2b<St.Ctx.N(c), w, a, 11n, A>, vb: Mg.View2b<St.Ctx.N(c), w, b, 11n, B>
) -> Ca.Asked<c, w, m, Rows(11n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2b{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pb1, +pc1, +kb1, +eq1} Mg.View2b{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pb2, +pc2, +kb2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(11n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(11n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a1), X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a2), X2, Y2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a1), X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a2), X2, Y2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_when(c, w, m, ok, l, Q, U32.is_eq(a1, a2), Cv.Goals.eq{b1, b2, Cv.Ask.one(c1, c2)}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Nil{}}},
        Cp.goals_two(c, w, m, l, b1, b2, X1, X2, Ca.One{pb1, Cp.most_zl(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb2, Cp.most_zl(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, c1, c2, Y1, Y2, Ca.One{pc1, Cp.most_zr(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pc2, Cp.most_zr(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}),
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a1), X1, Y1}, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a2), X2, Y2}, eq1, eq2, cv_mats(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), a1), Mg.Names.get(St.Ctx.N(c), a2), name_at(St.Ctx.N(c), a1, a2, Nq.eq.of(a1, a2, h)), X1, X2, Y1, Y2, p, q)))))

def k_prj(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View1<St.Ctx.N(c), w, a, 10n, A>, vb: Mg.View1<St.Ctx.N(c), w, b, 10n, B>
) -> Ca.Asked<c, w, m, Rows(10n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View1{+m1, +a1, +b1, +c1, +X1, +r1, +pa1, +eq1} Mg.View1{+m2, +a2, +b2, +c2, +X2, +r2, +pa2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(10n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(10n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Prj{X1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Prj{X2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Prj{X1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Prj{X2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Ca.ask_of(c, w, m, ok, l, a1, a2, X1, X2, Ca.One{pa1, t1, h1}, Ca.One{pa2, t2, h2}, Q,
        Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> Q, i, f => p => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Prj{X1}, Bk.Term.Prj{X2}, eq1, eq2, Cp.cv_prj(St.Ctx.ds(c), X1, X2, p)))))

def k_typ(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View1<St.Ctx.N(c), w, a, 19n, A>, vb: Mg.View1<St.Ctx.N(c), w, b, 19n, B>
) -> Ca.Asked<c, w, m, Rows(19n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View1{+m1, +a1, +b1, +c1, +X1, +r1, +pa1, +eq1} Mg.View1{+m2, +a2, +b2, +c2, +X2, +r2, +pa2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(19n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(19n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Typ{X1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Typ{X2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Typ{X1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Typ{X2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Ca.ask_of(c, w, m, ok, l, a1, a2, X1, X2, Ca.One{pa1, t1, h1}, Ca.One{pa2, t2, h2}, Q,
        Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> Q, i, f => p => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Typ{X1}, Bk.Term.Typ{X2}, eq1, eq2, Cp.cv_typ(St.Ctx.ds(c), X1, X2, p)))))

def quan_lin(+n: Nat) -> {Th.Quan.lin(Mg.Quan.up(n)) == Mg.Quan.up(Nat.min(n, 1n)) : Bk.Quan}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+p:
      {==}

def lin_at(+p: U32) -> {Th.Quan.lin(Mg.Quan.of(p)) == Mg.Quan.up(U32.to_nat(U32.min(S.Quan.of(p), 1))) : Bk.Quan}:
  %Equal.sym(Nat, U32.to_nat(U32.min(S.Quan.of(p), 1)), Nat.min(U32.to_nat(S.Quan.of(p)), 1n), Cp.min_to(S.Quan.of(p), 1)) : {Th.Quan.lin(Mg.Quan.of(p)) == Mg.Quan.up(_) : Bk.Quan}
  quan_lin(U32.to_nat(S.Quan.of(p)))

def lin_eq(+p: U32, +q: U32, h: {U32.is_eq(U32.min(S.Quan.of(p), 1), U32.min(S.Quan.of(q), 1)) == True{} : Bool}) -> {Th.Quan.lin(Mg.Quan.of(p)) == Th.Quan.lin(Mg.Quan.of(q)) : Bk.Quan}:
  %Equal.sym(Bk.Quan, Th.Quan.lin(Mg.Quan.of(p)), Mg.Quan.up(U32.to_nat(U32.min(S.Quan.of(p), 1))), lin_at(p)) : {_ == Th.Quan.lin(Mg.Quan.of(q)) : Bk.Quan}
  %Equal.sym(Bk.Quan, Th.Quan.lin(Mg.Quan.of(q)), Mg.Quan.up(U32.to_nat(U32.min(S.Quan.of(q), 1))), lin_at(q)) : {Mg.Quan.up(U32.to_nat(U32.min(S.Quan.of(p), 1))) == _ : Bk.Quan}
  Equal.cong(U32, Bk.Quan, x => Mg.Quan.up(U32.to_nat(x)), U32.min(S.Quan.of(p), 1), U32.min(S.Quan.of(q), 1), Nq.eq.of(U32.min(S.Quan.of(p), 1), U32.min(S.Quan.of(q), 1), h))

def k_lam(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View1<St.Ctx.N(c), w, a, 9n, A>, vb: Mg.View1<St.Ctx.N(c), w, b, 9n, B>
) -> Ca.Asked<c, w, m, Rows(9n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View1{+m1, +a1, +b1, +c1, +X1, +r1, +pa1, +eq1} Mg.View1{+m2, +a2, +b2, +c2, +X2, +r2, +pa2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(9n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(9n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Lam{Mg.Quan.of(m1), X1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Lam{Mg.Quan.of(m2), X2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Lam{Mg.Quan.of(m1), X1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Lam{Mg.Quan.of(m2), X2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      lam_go(c, w, m, ok, hc, ba, l, Bool.and(U32.is_eq(U32.min(S.Quan.of(m1), 1), U32.min(S.Quan.of(m2), 1)), U32.is_lt(l, S.LEVELS())), h => K.and.r(U32.is_eq(U32.min(S.Quan.of(m1), 1), U32.min(S.Quan.of(m2), 1)), U32.is_lt(l, S.LEVELS()), h), a1, a2, X1, X2, pa1, pa2,
        Cp.sub_le(Mg.Term.loose(X1), 1n, t1), Cp.sub_le(Mg.Term.loose(X2), 1n, t2), h1, h2, Q,
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> Q, i, f => p => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Lam{Mg.Quan.of(m1), X1}, Bk.Term.Lam{Mg.Quan.of(m2), X2}, eq1, eq2,
          Cp.cv_lams(St.Ctx.ds(c), Mg.Quan.of(m1), Mg.Quan.of(m2), X1, X2, lin_eq(m1, m2, K.and.l(U32.is_eq(U32.min(S.Quan.of(m1), 1), U32.min(S.Quan.of(m2), 1)), U32.is_lt(l, S.LEVELS()), h)), p)))))

def k_all(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 17n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 17n, B>
) -> Ca.Asked<c, w, m, Rows(17n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, +kb1, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, +kb2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(17n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(17n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.All{Mg.Quan.of(m1), X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.All{Mg.Quan.of(m2), X2, Y2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.All{Mg.Quan.of(m1), X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.All{Mg.Quan.of(m2), X2, Y2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      binder_go(c, w, m, ok, hc, ba, l, Bool.and(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS())), h => K.and.r(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS()), h), a1, a2, b1, b2, X1, X2, Y1, Y2,
        Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 1n), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Cp.most_zl(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 1n), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, pb1, pb2, Cp.sub_le(Mg.Term.loose(Y1), 1n, Cp.most_zr(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 1n), t1)), Cp.sub_le(Mg.Term.loose(Y2), 1n, Cp.most_zr(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 1n), t2)),
        Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2), Q,
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.All{Mg.Quan.of(m1), X1, Y1}, Bk.Term.All{Mg.Quan.of(m2), X2, Y2}, eq1, eq2,
          Cp.cq_all(St.Ctx.ds(c), m1, m2, X1, X2, Y1, Y2, K.and.l(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS()), h), p, q)))))

def k_sig(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 18n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 18n, B>
) -> Ca.Asked<c, w, m, Rows(18n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, +kb1, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, +kb2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(18n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(18n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Sig{Mg.Quan.of(m1), X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Sig{Mg.Quan.of(m2), X2, Y2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Sig{Mg.Quan.of(m1), X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Sig{Mg.Quan.of(m2), X2, Y2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      binder_go(c, w, m, ok, hc, ba, l, Bool.and(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS())), h => K.and.r(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS()), h), a1, a2, b1, b2, X1, X2, Y1, Y2,
        Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 1n), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Cp.most_zl(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 1n), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, pb1, pb2, Cp.sub_le(Mg.Term.loose(Y1), 1n, Cp.most_zr(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 1n), t1)), Cp.sub_le(Mg.Term.loose(Y2), 1n, Cp.most_zr(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 1n), t2)),
        Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2), Q,
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Sig{Mg.Quan.of(m1), X1, Y1}, Bk.Term.Sig{Mg.Quan.of(m2), X2, Y2}, eq1, eq2,
          Cp.cq_sig(St.Ctx.ds(c), m1, m2, X1, X2, Y1, Y2, K.and.l(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS()), h), p, q)))))

def k_eql(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View3<St.Ctx.N(c), w, a, 21n, A>, vb: Mg.View3<St.Ctx.N(c), w, b, 21n, B>
) -> Ca.Asked<c, w, m, Rows(21n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View3{+m1, +a1, +b1, +c1, +X1, +Y1, +Z1, +r1, +pa1, +pb1, +pc1, +eq1} Mg.View3{+m2, +a2, +b2, +c2, +X2, +Y2, +Z2, +r2, +pa2, +pb2, +pc2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(21n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(21n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Eql{X1, Y1, Z1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Eql{X2, Y2, Z2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Eql{X1, Y1, Z1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Eql{X2, Y2, Z2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_all(c, w, m, ok, l, Q, Cv.Goals.eq{a1, a2, Cv.Goals.eq{b1, b2, Cv.Ask.one(c1, c2)}}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Con{Ca.Eq{Z1, Z2}, Nil{}}}},
        Cp.goals_eq(c, w, m, l, a1, a2, X1, X2, Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Mg.Term.loose(Y1), Cp.most_zl(Mg.Most(Mg.Term.loose(X1), Mg.Term.loose(Y1)), Mg.Term.loose(Z1), t1)), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Bool.and(Mg.Term.below(Y1, U32.to_nat(l)), Mg.Term.below(Z1, U32.to_nat(l))), h1)}, Ca.One{pa2, Cp.most_zl(Mg.Term.loose(X2), Mg.Term.loose(Y2), Cp.most_zl(Mg.Most(Mg.Term.loose(X2), Mg.Term.loose(Y2)), Mg.Term.loose(Z2), t2)), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Bool.and(Mg.Term.below(Y2, U32.to_nat(l)), Mg.Term.below(Z2, U32.to_nat(l))), h2)}, Cv.Goals.eq{b1, b2, Cv.Ask.one(c1, c2)}, Con{Ca.Eq{Y1, Y2}, Con{Ca.Eq{Z1, Z2}, Nil{}}},
          Cp.goals_two(c, w, m, l, b1, b2, Y1, Y2, Ca.One{pb1, Cp.most_zr(Mg.Term.loose(X1), Mg.Term.loose(Y1), Cp.most_zl(Mg.Most(Mg.Term.loose(X1), Mg.Term.loose(Y1)), Mg.Term.loose(Z1), t1)), Cp.may_l(m, Mg.Term.below(Y1, U32.to_nat(l)), Mg.Term.below(Z1, U32.to_nat(l)), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Bool.and(Mg.Term.below(Y1, U32.to_nat(l)), Mg.Term.below(Z1, U32.to_nat(l))), h1))}, Ca.One{pb2, Cp.most_zr(Mg.Term.loose(X2), Mg.Term.loose(Y2), Cp.most_zl(Mg.Most(Mg.Term.loose(X2), Mg.Term.loose(Y2)), Mg.Term.loose(Z2), t2)), Cp.may_l(m, Mg.Term.below(Y2, U32.to_nat(l)), Mg.Term.below(Z2, U32.to_nat(l)), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Bool.and(Mg.Term.below(Y2, U32.to_nat(l)), Mg.Term.below(Z2, U32.to_nat(l))), h2))}, c1, c2, Z1, Z2, Ca.One{pc1, Cp.most_zr(Mg.Most(Mg.Term.loose(X1), Mg.Term.loose(Y1)), Mg.Term.loose(Z1), t1), Cp.may_r(m, Mg.Term.below(Y1, U32.to_nat(l)), Mg.Term.below(Z1, U32.to_nat(l)), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Bool.and(Mg.Term.below(Y1, U32.to_nat(l)), Mg.Term.below(Z1, U32.to_nat(l))), h1))}, Ca.One{pc2, Cp.most_zr(Mg.Most(Mg.Term.loose(X2), Mg.Term.loose(Y2)), Mg.Term.loose(Z2), t2), Cp.may_r(m, Mg.Term.below(Y2, U32.to_nat(l)), Mg.Term.below(Z2, U32.to_nat(l)), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Bool.and(Mg.Term.below(Y2, U32.to_nat(l)), Mg.Term.below(Z2, U32.to_nat(l))), h2))})),
        Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> TD.ConvD<St.Ctx.ds(c), Z1, Z2> -> Q, i, f => p => q => r => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Eql{X1, Y1, Z1}, Bk.Term.Eql{X2, Y2, Z2}, eq1, eq2, Cp.cv_eql(St.Ctx.ds(c), X1, X2, Y1, Y2, Z1, Z2, p, q, r)))))

def k_rwt(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View3<St.Ctx.N(c), w, a, 7n, A>, vb: Mg.View3<St.Ctx.N(c), w, b, 7n, B>
) -> Ca.Asked<c, w, m, Rows(7n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View3{+m1, +a1, +b1, +c1, +X1, +Y1, +Z1, +r1, +pa1, +pb1, +pc1, +eq1} Mg.View3{+m2, +a2, +b2, +c2, +X2, +Y2, +Z2, +r2, +pa2, +pb2, +pc2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(7n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(7n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Rwt{X1, Y1, Z1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Rwt{X2, Y2, Z2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Rwt{X1, Y1, Z1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Rwt{X2, Y2, Z2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      rwt_go(c, w, m, ok, hc, ba, l, U32.is_lt(l, S.LEVELS()), {==}, a1, a2, b1, b2, c1, c2, X1, X2, Y1, Y2, Z1, Z2, Ca.One{pa1, Cp.most_zl(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 2n), Cp.most_zl(Mg.Most(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 2n)), Mg.Term.loose(Z1), t1)), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Bool.and(Mg.Term.below(Y1, U32.to_nat(l)), Mg.Term.below(Z1, U32.to_nat(l))), h1)}, Ca.One{pa2, Cp.most_zl(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 2n), Cp.most_zl(Mg.Most(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 2n)), Mg.Term.loose(Z2), t2)), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Bool.and(Mg.Term.below(Y2, U32.to_nat(l)), Mg.Term.below(Z2, U32.to_nat(l))), h2)}, Ca.One{pc1, Cp.most_zr(Mg.Most(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 2n)), Mg.Term.loose(Z1), t1), Cp.may_r(m, Mg.Term.below(Y1, U32.to_nat(l)), Mg.Term.below(Z1, U32.to_nat(l)), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Bool.and(Mg.Term.below(Y1, U32.to_nat(l)), Mg.Term.below(Z1, U32.to_nat(l))), h1))}, Ca.One{pc2, Cp.most_zr(Mg.Most(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 2n)), Mg.Term.loose(Z2), t2), Cp.may_r(m, Mg.Term.below(Y2, U32.to_nat(l)), Mg.Term.below(Z2, U32.to_nat(l)), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Bool.and(Mg.Term.below(Y2, U32.to_nat(l)), Mg.Term.below(Z2, U32.to_nat(l))), h2))}, pb1, pb2,
        Cp.sub_le(Mg.Term.loose(Y1), 2n, Cp.most_zr(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 2n), Cp.most_zl(Mg.Most(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 2n)), Mg.Term.loose(Z1), t1))), Cp.sub_le(Mg.Term.loose(Y2), 2n, Cp.most_zr(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 2n), Cp.most_zl(Mg.Most(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 2n)), Mg.Term.loose(Z2), t2))), Cp.may_l(m, Mg.Term.below(Y1, U32.to_nat(l)), Mg.Term.below(Z1, U32.to_nat(l)), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Bool.and(Mg.Term.below(Y1, U32.to_nat(l)), Mg.Term.below(Z1, U32.to_nat(l))), h1)), Cp.may_l(m, Mg.Term.below(Y2, U32.to_nat(l)), Mg.Term.below(Z2, U32.to_nat(l)), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Bool.and(Mg.Term.below(Y2, U32.to_nat(l)), Mg.Term.below(Z2, U32.to_nat(l))), h2)), Q,
        Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> TD.ConvD<St.Ctx.ds(c), Z1, Z2> -> Q, i, f => p => q => r => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Rwt{X1, Y1, Z1}, Bk.Term.Rwt{X2, Y2, Z2}, eq1, eq2, Cp.cv_rwt(St.Ctx.ds(c), X1, X2, Y1, Y2, Z1, Z2, p, q, r)))))


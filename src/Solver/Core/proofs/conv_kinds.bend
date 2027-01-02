import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Nq
import ../store.bend as S
import ../conv.bend as Cv
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co
import ./conv_parts.bend as Cp
import ../../../Shared/proofs/split.bend as By
import ./eval_at.bend as Eva
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/arith.bend as A1
import ../../../Theory/proofs/free.bend as Fre
import ../../../Theory/proofs/act.bend as Act
import ../../../Eval/impl.bend as Imp
import ./check_step.bend as Che
import ../../../Shared/proofs/nat.bend as Nat2
import ../../../Theory/proofs/meta_conv.bend as Met

# Two rows of one kind
# ====================

# the question of two rows of the kind k. v: the parts of the first one
def Rows(k: Nat, v: S.View, l: U32, b: U32) -> Cv.Ask:
  match v:
    case S.View{s, m, x, y, z}:
      Cv.Ask.parts(k, S.Row.view(s, b), l, m, x, y, z)

def rows_is(v: S.View, +k: U32, +l: U32, +b: U32) -> {Cv.Ask.rows(v, k, l, b) == Rows(U32.to_nat(k), v, l, b) : Cv.Ask}:
  match v:
    case S.View{_, _, _, _, _}:
      {==}

# Binders
# -------

def up_one(+l: U32, h: K.Yes(U32.is_lt(l, S.LEVELS()))) -> K.Yes(Nat.is_le(U32.to_nat(l), U32.to_nat(U32.add(l, 1)))):
  %Equal.sym(Nat, U32.to_nat(U32.add(l, 1)), 1n+U32.to_nat(l), Co.level_one(l, h)) : K.Yes(Nat.is_le(U32.to_nat(l), _))
  L.le.up(1n, U32.to_nat(l))

def up_two(+l: U32, h: K.Yes(U32.is_lt(l, S.LEVELS()))) -> K.Yes(Nat.is_le(U32.to_nat(l), U32.to_nat(U32.add(l, 2)))):
  %Equal.sym(Nat, U32.to_nat(U32.add(l, 2)), 2n+U32.to_nat(l), Co.level_two(l, h)) : K.Yes(Nat.is_le(U32.to_nat(l), _))
  L.le.up(2n, U32.to_nat(l))

def binder_yes(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +hl: K.Yes(U32.is_lt(l, S.LEVELS())),
  +a: U32, +x: U32, +b: U32, +d: U32, +A: Bk.Term, +X: Bk.Term, +B: Bk.Term, +D: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ox: Ca.One<c, w, m, l, x, X>,
  pb: St.Is(c, w, b, B), pd: St.Is(c, w, d, D), cb: K.Yes(Nat.is_le(Mg.Term.loose(B), 1n)), cd: K.Yes(Nat.is_le(Mg.Term.loose(D), 1n)),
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

def binder_go(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, y: Bool, hl: K.Yes(y) -> K.Yes(U32.is_lt(l, S.LEVELS())),
  +a: U32, +x: U32, +b: U32, +d: U32, +A: Bk.Term, +X: Bk.Term, +B: Bk.Term, +D: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ox: Ca.One<c, w, m, l, x, X>,
  pb: St.Is(c, w, b, B), pd: St.Is(c, w, d, D), cb: K.Yes(Nat.is_le(Mg.Term.loose(B), 1n)), cd: K.Yes(Nat.is_le(Mg.Term.loose(D), 1n)),
  +bb: St.May<m, Co.Low(B, l)>, +bd: St.May<m, Co.Low(D, l)>, -Q: Data, i: K.Yes(y) -> Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, X> -> TD.ConvD<St.Ctx.ds(c), B, D> -> Q>
) -> Ca.Asked<c, w, m, Cv.Ask.binder.if(y, St.st(m), l, a, b, x, d), Q>:
  match y:
    case False{}:
      Ca.ask_no(c, w, m, ok, Q)
    case True{}:
      binder_yes(c, w, m, ok, hc, ba, l, hl({==}), a, x, b, d, A, X, B, D, oa, ox, pb, pd, cb, cd, bb, bd, Q, i({==}))

def k_app(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 1n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 1n, B>
) -> Ca.Asked<c, w, m, Rows(1n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, _, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, _, +eq2}:
      -t4: Bk.Term = Bk.Term.App{Mg.Quan.of(m2), X2, Y2}
      -t3: Bk.Term = Bk.Term.App{Mg.Quan.of(m1), X1, Y1}
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(1n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(1n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(t3) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(t4) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(t3, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(t4, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_when(c, w, m, ok, l, Q, Cv.Quan.same(m1, m2), Cv.Goals.eq{a1, a2, Cv.Ask.one(b1, b2)}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Nil{}}},
        Cp.goals_two(c, w, m, l, a1, a2, X1, X2, Ca.One{pa1, Eva.tight_l(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Eva.tight_l(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, b1, b2, Y1, Y2, Ca.One{pb1, Eva.tight_r(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb2, Eva.tight_r(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}),
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, t3, t4, eq1, eq2, Cp.cq_app(St.Ctx.ds(c), m1, m2, X1, X2, Y1, Y2, h, p, q)))))

def k_apl(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 2n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 2n, B>
) -> Ca.Asked<c, w, m, Rows(2n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, _, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, _, +eq2}:
      -t4: Bk.Term = Bk.Term.App{Mg.Quan.of(m2), X2, Y2}
      -t3: Bk.Term = Bk.Term.App{Mg.Quan.of(m1), X1, Y1}
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(2n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(2n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(t3) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(t4) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(t3, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(t4, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_when(c, w, m, ok, l, Q, Cv.Quan.same(m1, m2), Cv.Goals.eq{a1, a2, Cv.Ask.one(b1, b2)}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Nil{}}},
        Cp.goals_two(c, w, m, l, a1, a2, X1, X2, Ca.One{pa1, Eva.tight_l(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Eva.tight_l(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, b1, b2, Y1, Y2, Ca.One{pb1, Eva.tight_r(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb2, Eva.tight_r(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}),
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, t3, t4, eq1, eq2, Cp.cq_app(St.Ctx.ds(c), m1, m2, X1, X2, Y1, Y2, h, p, q)))))

def k_tup(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 13n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 13n, B>
) -> Ca.Asked<c, w, m, Rows(13n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, _, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, _, +eq2}:
      -t4: Bk.Term = Bk.Term.Tup{Mg.Quan.of(m2), X2, Y2}
      -t3: Bk.Term = Bk.Term.Tup{Mg.Quan.of(m1), X1, Y1}
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(13n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(13n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(t3) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(t4) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(t3, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(t4, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_when(c, w, m, ok, l, Q, Cv.Quan.same(m1, m2), Cv.Goals.eq{a1, a2, Cv.Ask.one(b1, b2)}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Nil{}}},
        Cp.goals_two(c, w, m, l, a1, a2, X1, X2, Ca.One{pa1, Eva.tight_l(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Eva.tight_l(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, b1, b2, Y1, Y2, Ca.One{pb1, Eva.tight_r(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb2, Eva.tight_r(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}),
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, t3, t4, eq1, eq2, (%Cp.quan_eq(m1, m2, h) : TD.ConvD<St.Ctx.ds(c), t3, Bk.Term.Tup{_, X2, Y2}>; Cp.cv_tup(St.Ctx.ds(c), Mg.Quan.of(m1), X1, X2, Y1, Y2, p, q))))))

def k_min(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 8n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 8n, B>
) -> Ca.Asked<c, w, m, Rows(8n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, _, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, _, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(8n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(8n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Min{X1, Y1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Min{X2, Y2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Min{X1, Y1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Min{X2, Y2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_all(c, w, m, ok, l, Q, Cv.Goals.eq{a1, a2, Cv.Ask.one(b1, b2)}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Nil{}}}, Cp.goals_two(c, w, m, l, a1, a2, X1, X2, Ca.One{pa1, Eva.tight_l(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Eva.tight_l(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, b1, b2, Y1, Y2, Ca.One{pb1, Eva.tight_r(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb2, Eva.tight_r(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}), Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Min{X1, Y1}, Bk.Term.Min{X2, Y2}, eq1, eq2, TD.ConvD.of(St.Ctx.ds(c), Bk.Term.Min{X1, Y1}, Bk.Term.Min{X2, Y2}, Met.conv_min(St.Ctx.ds(c), X1, Y1, X2, Y2, TD.ConvD.th(St.Ctx.ds(c), X1, X2, p), TD.ConvD.th(St.Ctx.ds(c), Y1, Y2, q)))))))

def k_mat(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2b<St.Ctx.N(c), w, a, 11n, A>, vb: Mg.View2b<St.Ctx.N(c), w, b, 11n, B>
) -> Ca.Asked<c, w, m, Rows(11n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2b{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pb1, +pc1, _, +eq1} Mg.View2b{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pb2, +pc2, _, +eq2}:
      -t4: Bk.Term = Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a2), X2, Y2}
      +t3 = Mg.Names.get(St.Ctx.N(c), a1)
      -t5: Bk.Term = Bk.Term.Mat{t3, X1, Y1}
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(11n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(11n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(t5) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(t4) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(t5, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(t4, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_when(c, w, m, ok, l, Q, U32.is_eq(a1, a2), Cv.Goals.eq{b1, b2, Cv.Ask.one(c1, c2)}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Nil{}}},
        Cp.goals_two(c, w, m, l, b1, b2, X1, X2, Ca.One{pb1, Eva.tight_l(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pb2, Eva.tight_l(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, c1, c2, Y1, Y2, Ca.One{pc1, Eva.tight_r(Mg.Term.loose(X1), Mg.Term.loose(Y1), t1), Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pc2, Eva.tight_r(Mg.Term.loose(X2), Mg.Term.loose(Y2), t2), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}),
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, t5, t4, eq1, eq2, (%{(%Nq.eq.of(a1, a2, h) : {t3 == Mg.Names.get(St.Ctx.N(c), _) : Mg.Name}; {==}) : {t3 == Mg.Names.get(St.Ctx.N(c), a2) : Mg.Name}} : TD.ConvD<St.Ctx.ds(c), t5, Bk.Term.Mat{_, X2, Y2}>; TD.ConvD.of(St.Ctx.ds(c), t5, Bk.Term.Mat{t3, X2, Y2}, Met.conv_mat(St.Ctx.ds(c), t3, X1, Y1, X2, Y2, TD.ConvD.th(St.Ctx.ds(c), X1, X2, p), TD.ConvD.th(St.Ctx.ds(c), Y1, Y2, q))))))))

def k_prj(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View1<St.Ctx.N(c), w, a, 10n, A>, vb: Mg.View1<St.Ctx.N(c), w, b, 10n, B>
) -> Ca.Asked<c, w, m, Rows(10n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View1{+m1, +a1, +b1, +c1, +X1, +r1, +pa1, +eq1} Mg.View1{+m2, +a2, +b2, +c2, +X2, +r2, +pa2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(10n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(10n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Prj{X1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Prj{X2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Prj{X1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Prj{X2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Ca.ask_of(c, w, m, ok, l, a1, a2, X1, X2, Ca.One{pa1, t1, h1}, Ca.One{pa2, t2, h2}, Q,
        Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> Q, i, f => p => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Prj{X1}, Bk.Term.Prj{X2}, eq1, eq2, TD.ConvD.of(St.Ctx.ds(c), Bk.Term.Prj{X1}, Bk.Term.Prj{X2}, Met.conv_prj(St.Ctx.ds(c), X1, X2, TD.ConvD.th(St.Ctx.ds(c), X1, X2, p)))))))

def k_typ(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View1<St.Ctx.N(c), w, a, 19n, A>, vb: Mg.View1<St.Ctx.N(c), w, b, 19n, B>
) -> Ca.Asked<c, w, m, Rows(19n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View1{+m1, +a1, +b1, +c1, +X1, +r1, +pa1, +eq1} Mg.View1{+m2, +a2, +b2, +c2, +X2, +r2, +pa2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(19n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(19n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(Bk.Term.Typ{X1}) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(Bk.Term.Typ{X2}) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(Bk.Term.Typ{X1}, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(Bk.Term.Typ{X2}, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Ca.ask_of(c, w, m, ok, l, a1, a2, X1, X2, Ca.One{pa1, t1, h1}, Ca.One{pa2, t2, h2}, Q,
        Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> Q, i, f => p => f(Cp.cv_at(St.Ctx.ds(c), A, B, Bk.Term.Typ{X1}, Bk.Term.Typ{X2}, eq1, eq2, TD.ConvD.of(St.Ctx.ds(c), Bk.Term.Typ{X1}, Bk.Term.Typ{X2}, Met.conv_typ(St.Ctx.ds(c), X1, X2, TD.ConvD.th(St.Ctx.ds(c), X1, X2, p)))))))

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

def k_lam(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View1<St.Ctx.N(c), w, a, 9n, A>, vb: Mg.View1<St.Ctx.N(c), w, b, 9n, B>
) -> Ca.Asked<c, w, m, Rows(9n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View1{+m1, +a1, +b1, +c1, +X1, +r1, +pa1, +eq1} Mg.View1{+m2, +a2, +b2, +c2, +X2, +r2, +pa2, +eq2}:
      -t7 = Cv.Bind.two(St.st(m), a1, a2, [S.Ref.free(l)])
      -t6 = Th.Quan.lin(Mg.Quan.of(m2))
      -t5: Bk.Term = Bk.Term.Lam{Mg.Quan.of(m1), X1}
      -t4 = Mg.Quan.up(U32.to_nat(U32.min(S.Quan.of(m1), 1)))
      -t3: Bk.Term = Bk.Term.Lam{Mg.Quan.of(m2), X2}
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(9n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(9n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(t5) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(t3) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(t5, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(t3, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      By.bool(Bool.and(U32.is_eq(U32.min(S.Quan.of(m1), 1), U32.min(S.Quan.of(m2), 1)), U32.is_lt(l, S.LEVELS())), y => @hl: (K.Yes(y) -> K.Yes(U32.is_lt(l, S.LEVELS()))) -> @i2: (K.Yes(y) -> Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), X1, X2> -> Q>) -> Ca.Asked<c, w, m, Cv.Ask.binder.if(y, St.st(m), l, 0, a1, 0, a2), Q>, hl => i2 => (+l2 = U32.add(l, 1); Co.opened_use(c, w, m, t7, l2, X1, X2, Ca.Asked<c, w, m, Cv.Ask.binder.if(True{}, St.st(m), l, 0, a1, 0, a2), Q>, Co.open_one(c, w, m, ok, hc, ba, l, hl({==}), a1, a2, X1, X2, pa1, pa2, A1.sub.none(Mg.Term.loose(X1), 1n, t1), A1.sub.none(Mg.Term.loose(X2), 1n, t2), h1, h2), w2 => m22 => u => v => U => V => e => ok2 => la => ou => ov => j => (%Equal.sym(Cv.Two, t7, Cv.Two{St.st(m22), u, v}, e) : Ca.Asked<c, w, m, Cv.Ask.bind(_, l, 0, 0, 1), Q>; Ca.asked_from(c, w, m, w2, m22, la, Cv.Ask.all{St.st(m22), l2, Cv.Goals.eq{0, 0, Cv.Ask.one(u, v)}}, Q, Cp.ask_all(c, w2, m22, ok2, l2, Q, Cv.Goals.eq{0, 0, Cv.Ask.one(u, v)}, Con{Ca.Eq{U, V}, Nil{}}, Ca.Goals.Of.skip{0, Cv.Ask.one(u, v), {==}, Cp.goals_eq(c, w2, m22, l2, u, v, U, V, ou, ov, Cv.Goals.nil{}, Nil{}, Cp.goals_nil(c, w2, m22, l2))}, Ca.mays_then(m22, TD.ConvD<St.Ctx.ds(c), U, V>, TD.ConvD<St.Ctx.ds(c), X1, X2>, Q, Ca.mays_later(w, m, w2, m22, TD.ConvD<St.Ctx.ds(c), X1, X2> -> Q, la, i2({==})), j)))))), hl => i2 => Ca.ask_no(c, w, m, ok, Q))(h => K.and.r(U32.is_eq(U32.min(S.Quan.of(m1), 1), U32.min(S.Quan.of(m2), 1)), U32.is_lt(l, S.LEVELS()), h))(h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> Q, i, f => p => f(Cp.cv_at(St.Ctx.ds(c), A, B, t5, t3, eq1, eq2, (+r = Th.Quan.lin(Mg.Quan.of(m1)); Ca.cv_trans(St.Ctx.ds(c), t5, Bk.Term.Lam{r, X1}, t3, Cp.cv_lin(St.Ctx.ds(c), Mg.Quan.of(m1), X1), Ca.cv_trans(St.Ctx.ds(c), Bk.Term.Lam{r, X1}, Bk.Term.Lam{r, X2}, t3, TD.ConvD.of(St.Ctx.ds(c), Bk.Term.Lam{r, X1}, Bk.Term.Lam{r, X2}, Met.conv_lam(St.Ctx.ds(c), r, X1, X2, TD.ConvD.th(St.Ctx.ds(c), X1, X2, p))), TD.ConvD.sym(St.Ctx.ds(c), t3, Bk.Term.Lam{r, X2}, (%Equal.sym(Bk.Quan, r, t6, (%Equal.sym(Bk.Quan, Th.Quan.lin(Mg.Quan.of(m1)), t4, lin_at(m1)) : {_ == t6 : Bk.Quan}; %Equal.sym(Bk.Quan, t6, Mg.Quan.up(U32.to_nat(U32.min(S.Quan.of(m2), 1))), lin_at(m2)) : {t4 == _ : Bk.Quan}; (%Nq.eq.of(U32.min(S.Quan.of(m1), 1), U32.min(S.Quan.of(m2), 1), K.and.l(U32.is_eq(U32.min(S.Quan.of(m1), 1), U32.min(S.Quan.of(m2), 1)), U32.is_lt(l, S.LEVELS()), h)) : {t4 == Mg.Quan.up(U32.to_nat(_)) : Bk.Quan}; {==}))) : TD.ConvD<St.Ctx.ds(c), t3, Bk.Term.Lam{_, X2}>; Cp.cv_lin(St.Ctx.ds(c), Mg.Quan.of(m2), X2))))))))))

def k_all(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 17n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 17n, B>
) -> Ca.Asked<c, w, m, Rows(17n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, _, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, _, +eq2}:
      -t4: Bk.Term = Bk.Term.All{Mg.Quan.of(m2), X2, Y2}
      -t3: Bk.Term = Bk.Term.All{Mg.Quan.of(m1), X1, Y1}
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(17n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(17n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(t3) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(t4) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(t3, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(t4, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      binder_go(c, w, m, ok, hc, ba, l, Bool.and(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS())), h => K.and.r(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS()), h), a1, a2, b1, b2, X1, X2, Y1, Y2,
        Ca.One{pa1, Eva.tight_l(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 1n), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Eva.tight_l(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 1n), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, pb1, pb2, A1.sub.none(Mg.Term.loose(Y1), 1n, Eva.tight_r(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 1n), t1)), A1.sub.none(Mg.Term.loose(Y2), 1n, Eva.tight_r(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 1n), t2)),
        Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2), Q,
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, t3, t4, eq1, eq2,
          (%Cp.quan_eq(m1, m2, K.and.l(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS()), h)) : TD.ConvD<St.Ctx.ds(c), t3, Bk.Term.All{_, X2, Y2}>; TD.ConvD.of(St.Ctx.ds(c), t3, Bk.Term.All{Mg.Quan.of(m1), X2, Y2}, Met.conv_all(St.Ctx.ds(c), Mg.Quan.of(m1), X1, Y1, X2, Y2, TD.ConvD.th(St.Ctx.ds(c), X1, X2, p), TD.ConvD.th(St.Ctx.ds(c), Y1, Y2, q))))))))

def k_sig(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View2<St.Ctx.N(c), w, a, 18n, A>, vb: Mg.View2<St.Ctx.N(c), w, b, 18n, B>
) -> Ca.Asked<c, w, m, Rows(18n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View2{+m1, +a1, +b1, +c1, +X1, +Y1, +r1, +pa1, +pb1, _, +eq1} Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, +r2, +pa2, +pb2, _, +eq2}:
      -t4: Bk.Term = Bk.Term.Sig{Mg.Quan.of(m2), X2, Y2}
      -t3: Bk.Term = Bk.Term.Sig{Mg.Quan.of(m1), X1, Y1}
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(18n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(18n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(t3) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t2: Sl.Tight(t4) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +h1: St.May<m, Co.Low(t3, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(t4, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      binder_go(c, w, m, ok, hc, ba, l, Bool.and(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS())), h => K.and.r(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS()), h), a1, a2, b1, b2, X1, X2, Y1, Y2,
        Ca.One{pa1, Eva.tight_l(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 1n), t1), Cp.may_l(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1)}, Ca.One{pa2, Eva.tight_l(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 1n), t2), Cp.may_l(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2)}, pb1, pb2, A1.sub.none(Mg.Term.loose(Y1), 1n, Eva.tight_r(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 1n), t1)), A1.sub.none(Mg.Term.loose(Y2), 1n, Eva.tight_r(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 1n), t2)),
        Cp.may_r(m, Mg.Term.below(X1, U32.to_nat(l)), Mg.Term.below(Y1, U32.to_nat(l)), h1), Cp.may_r(m, Mg.Term.below(X2, U32.to_nat(l)), Mg.Term.below(Y2, U32.to_nat(l)), h2), Q,
        h => Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> Q, i, f => p => q => f(Cp.cv_at(St.Ctx.ds(c), A, B, t3, t4, eq1, eq2,
          (%Cp.quan_eq(m1, m2, K.and.l(Cv.Quan.same(m1, m2), U32.is_lt(l, S.LEVELS()), h)) : TD.ConvD<St.Ctx.ds(c), t3, Bk.Term.Sig{_, X2, Y2}>; TD.ConvD.of(St.Ctx.ds(c), t3, Bk.Term.Sig{Mg.Quan.of(m1), X2, Y2}, Met.conv_sig(St.Ctx.ds(c), Mg.Quan.of(m1), X1, Y1, X2, Y2, TD.ConvD.th(St.Ctx.ds(c), X1, X2, p), TD.ConvD.th(St.Ctx.ds(c), Y1, Y2, q))))))))

def k_eql(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View3<St.Ctx.N(c), w, a, 21n, A>, vb: Mg.View3<St.Ctx.N(c), w, b, 21n, B>
) -> Ca.Asked<c, w, m, Rows(21n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View3{+m1, +a1, +b1, +c1, +X1, +Y1, +Z1, +r1, +pa1, +pb1, +pc1, +eq1} Mg.View3{+m2, +a2, +b2, +c2, +X2, +Y2, +Z2, +r2, +pa2, +pb2, +pc2, +eq2}:
      -t14: Bk.Term = Bk.Term.Eql{X2, Y2, Z2}
      -t13: Bk.Term = Bk.Term.Eql{X1, Y1, Z1}
      +t12 = Mg.Term.below(X2, U32.to_nat(l))
      +t11 = Mg.Term.below(X1, U32.to_nat(l))
      -t10 = Mg.Term.below(Z1, U32.to_nat(l))
      +t9 = Mg.Term.below(Y1, U32.to_nat(l))
      -t8 = Mg.Term.below(Z2, U32.to_nat(l))
      +t7 = Mg.Term.below(Y2, U32.to_nat(l))
      -t4 = Bool.and(t7, t8)
      -t3 = Bool.and(t9, t10)
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(21n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(21n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(t13) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t5 = Eva.tight_l(Nat.max(Mg.Term.loose(X1), Mg.Term.loose(Y1)), Mg.Term.loose(Z1), t1)
      +t2: Sl.Tight(t14) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +t6 = Eva.tight_l(Nat.max(Mg.Term.loose(X2), Mg.Term.loose(Y2)), Mg.Term.loose(Z2), t2)
      +h1: St.May<m, Co.Low(t13, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(t14, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      Cp.ask_all(c, w, m, ok, l, Q, Cv.Goals.eq{a1, a2, Cv.Goals.eq{b1, b2, Cv.Ask.one(c1, c2)}}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{Y1, Y2}, Con{Ca.Eq{Z1, Z2}, Nil{}}}},
        Cp.goals_eq(c, w, m, l, a1, a2, X1, X2, Ca.One{pa1, Eva.tight_l(Mg.Term.loose(X1), Mg.Term.loose(Y1), t5), Cp.may_l(m, t11, t3, h1)}, Ca.One{pa2, Eva.tight_l(Mg.Term.loose(X2), Mg.Term.loose(Y2), t6), Cp.may_l(m, t12, t4, h2)}, Cv.Goals.eq{b1, b2, Cv.Ask.one(c1, c2)}, Con{Ca.Eq{Y1, Y2}, Con{Ca.Eq{Z1, Z2}, Nil{}}},
          Cp.goals_two(c, w, m, l, b1, b2, Y1, Y2, Ca.One{pb1, Eva.tight_r(Mg.Term.loose(X1), Mg.Term.loose(Y1), t5), Cp.may_l(m, t9, t10, Cp.may_r(m, t11, t3, h1))}, Ca.One{pb2, Eva.tight_r(Mg.Term.loose(X2), Mg.Term.loose(Y2), t6), Cp.may_l(m, t7, t8, Cp.may_r(m, t12, t4, h2))}, c1, c2, Z1, Z2, Ca.One{pc1, Eva.tight_r(Nat.max(Mg.Term.loose(X1), Mg.Term.loose(Y1)), Mg.Term.loose(Z1), t1), Cp.may_r(m, t9, t10, Cp.may_r(m, t11, t3, h1))}, Ca.One{pc2, Eva.tight_r(Nat.max(Mg.Term.loose(X2), Mg.Term.loose(Y2)), Mg.Term.loose(Z2), t2), Cp.may_r(m, t7, t8, Cp.may_r(m, t12, t4, h2))})),
        Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> TD.ConvD<St.Ctx.ds(c), Z1, Z2> -> Q, i, f => p => q => r => f(Cp.cv_at(St.Ctx.ds(c), A, B, t13, t14, eq1, eq2, TD.ConvD.of(St.Ctx.ds(c), t13, t14, Met.conv_eql(St.Ctx.ds(c), X1, Y1, Z1, X2, Y2, Z2, TD.ConvD.th(St.Ctx.ds(c), X1, X2, p), TD.ConvD.th(St.Ctx.ds(c), Y1, Y2, q), TD.ConvD.th(St.Ctx.ds(c), Z1, Z2, r)))))))

def k_rwt(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View3<St.Ctx.N(c), w, a, 7n, A>, vb: Mg.View3<St.Ctx.N(c), w, b, 7n, B>
) -> Ca.Asked<c, w, m, Rows(7n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View3{+m1, +a1, +b1, +c1, +X1, +Y1, +Z1, +r1, +pa1, +pb1, +pc1, +eq1} Mg.View3{+m2, +a2, +b2, +c2, +X2, +Y2, +Z2, +r2, +pa2, +pb2, +pc2, +eq2}:
      -t16: Bk.Term = Bk.Term.Rwt{X2, Y2, Z2}
      -t15: Bk.Term = Bk.Term.Rwt{X1, Y1, Z1}
      +t14 = Mg.Term.below(X2, U32.to_nat(l))
      +t13 = Mg.Term.below(X1, U32.to_nat(l))
      -t12 = Mg.Term.below(Z1, U32.to_nat(l))
      +t11 = Mg.Term.below(Y1, U32.to_nat(l))
      -t10 = Mg.Term.below(Z2, U32.to_nat(l))
      +t9 = Mg.Term.below(Y2, U32.to_nat(l))
      -t5 = Bool.and(t9, t10)
      -t4 = Bool.and(t11, t12)
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Rows(7n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(7n, _, l, m1, a1, b1, c1), Q>
      +t1: Sl.Tight(t15) = (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))
      +t6 = Eva.tight_l(Nat.max(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 2n)), Mg.Term.loose(Z1), t1)
      +t2: Sl.Tight(t16) = (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))
      +t7 = Eva.tight_l(Nat.max(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 2n)), Mg.Term.loose(Z2), t2)
      +h1: St.May<m, Co.Low(t15, l)> = (%eq1 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, a, A, oa))
      +h2: St.May<m, Co.Low(t16, l)> = (%eq2 : St.May<m, Co.Low(_, l)>; Ca.one_b(c, w, m, l, b, B, ob))
      By.bool.of(U32.is_lt(l, S.LEVELS()), y => Ca.Asked<c, w, m, Cv.Ask.rwts(y, St.st(m), l, a1, b1, c1, a2, b2, c2), Q>, +e => (+l2 = U32.add(l, 2); +e2: List<&2, U32> = [S.Ref.free(U32.inc(l)), S.Ref.free(l)]; Co.opened_use(c, w, m, Cv.Bind.two(St.st(m), b1, b2, e2), l2, Y1, Y2, Ca.Asked<c, w, m, Cv.Ask.rwts(True{}, St.st(m), l, a1, b1, c1, a2, b2, c2), Q>, (+n = U32.to_nat(l); -t8 = Imp.Term.subst(Y2, Con{Fre.Term.free(1n+n), Con{Fre.Term.free(n), Nil{}}}, 0n); -t3 = Imp.Term.subst(Y1, Con{Fre.Term.free(1n+n), Con{Fre.Term.free(n), Nil{}}}, 0n); +es: List<&2, Bk.Term> = Con{Fre.Term.free(1n+n), Con{Fre.Term.free(n), Nil{}}}; Co.opened(c, w, m, Cv.Bind.two(St.st(m), b1, b2, [S.Ref.free(U32.inc(l)), S.Ref.free(l)]), l, U32.add(l, 2), Y1, Y2, es, Cp.may_l(m, t11, t12, Cp.may_r(m, t13, t4, h1)), Cp.may_l(m, t9, t10, Cp.may_r(m, t14, t5, h2)), Co.low_two(Y1, l, e), Co.low_two(Y2, l, e), hb => hd => z => (%Equal.sym(Bk.Term, Y1, Act.Term.bound(t3, n, 2n, 0n), Fre.undo2(Y1, n, hb)) : TD.ConvD<St.Ctx.ds(c), _, Y2>; %Equal.sym(Bk.Term, Y2, Act.Term.bound(t8, n, 2n, 0n), Fre.undo2(Y2, n, hd)) : TD.ConvD<St.Ctx.ds(c), Act.Term.bound(t3, n, 2n, 0n), _>; Fre.conv_bound(St.Ctx.ds(c), t3, t8, z, Che.solid(c, ba), n, 2n, 0n)), Co.bind_two(c, w, m, ok, hc, b1, b2, [S.Ref.free(U32.inc(l)), S.Ref.free(l)], Y1, Y2, es, pb1, pb2, Su.Both{Su.Both{Co.is_free_at(c, w, U32.inc(l), 1n+n, Nq.lt.trans(U32.inc(l), 16777214, 16777216, Co.inc_room(l, e), {==}), Nat2.inc.to(l, 16777200, e)), {==}}, Su.Both{Su.Both{Co.is_free_at(c, w, l, n, Nq.lt.trans(l, S.LEVELS(), 16777216, e, {==}), {==}), {==}}, Unit{}}}, A1.sub.none(Mg.Term.loose(Y1), 2n, Eva.tight_r(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 2n), t6)), A1.sub.none(Mg.Term.loose(Y2), 2n, Eva.tight_r(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 2n), t7))))), w2 => m22 => u => v => U => V => e3 => ok2 => la => ou => ov => j => (%Equal.sym(Cv.Two, Cv.Bind.two(St.st(m), b1, b2, e2), Cv.Two{St.st(m22), u, v}, e3) : Ca.Asked<c, w, m, Cv.Ask.rwt(_, l, a1, c1, a2, c2), Q>; Ca.asked_from(c, w, m, w2, m22, la, Cv.Ask.all{St.st(m22), l2, Cv.Goals.eq{a1, a2, Cv.Goals.eq{u, v, Cv.Ask.one(c1, c2)}}}, Q, Cp.ask_all(c, w2, m22, ok2, l2, Q, Cv.Goals.eq{a1, a2, Cv.Goals.eq{u, v, Cv.Ask.one(c1, c2)}}, Con{Ca.Eq{X1, X2}, Con{Ca.Eq{U, V}, Con{Ca.Eq{Z1, Z2}, Nil{}}}}, Cp.goals_eq(c, w2, m22, l2, a1, a2, X1, X2, Cp.one_up(c, w2, m22, l, l2, a1, X1, up_two(l, e), Ca.one_later(c, w, m, w2, m22, la, l, a1, X1, Ca.One{pa1, Eva.tight_l(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 2n), t6), Cp.may_l(m, t13, t4, h1)})), Cp.one_up(c, w2, m22, l, l2, a2, X2, up_two(l, e), Ca.one_later(c, w, m, w2, m22, la, l, a2, X2, Ca.One{pa2, Eva.tight_l(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 2n), t7), Cp.may_l(m, t14, t5, h2)})), Cv.Goals.eq{u, v, Cv.Ask.one(c1, c2)}, Con{Ca.Eq{U, V}, Con{Ca.Eq{Z1, Z2}, Nil{}}}, Cp.goals_two(c, w2, m22, l2, u, v, U, V, ou, ov, c1, c2, Z1, Z2, Cp.one_up(c, w2, m22, l, l2, c1, Z1, up_two(l, e), Ca.one_later(c, w, m, w2, m22, la, l, c1, Z1, Ca.One{pc1, Eva.tight_r(Nat.max(Mg.Term.loose(X1), Nat.sub(Mg.Term.loose(Y1), 2n)), Mg.Term.loose(Z1), t1), Cp.may_r(m, t11, t12, Cp.may_r(m, t13, t4, h1))})), Cp.one_up(c, w2, m22, l, l2, c2, Z2, up_two(l, e), Ca.one_later(c, w, m, w2, m22, la, l, c2, Z2, Ca.One{pc2, Eva.tight_r(Nat.max(Mg.Term.loose(X2), Nat.sub(Mg.Term.loose(Y2), 2n)), Mg.Term.loose(Z2), t2), Cp.may_r(m, t9, t10, Cp.may_r(m, t14, t5, h2))})))), Cp.mays_zip(m22, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> TD.ConvD<St.Ctx.ds(c), Z1, Z2> -> Q, TD.ConvD<St.Ctx.ds(c), U, V> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2>, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), U, V> -> TD.ConvD<St.Ctx.ds(c), Z1, Z2> -> Q, Ca.mays_later(w, m, w2, m22, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> TD.ConvD<St.Ctx.ds(c), Z1, Z2> -> Q, la, Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), X1, X2> -> TD.ConvD<St.Ctx.ds(c), Y1, Y2> -> TD.ConvD<St.Ctx.ds(c), Z1, Z2> -> Q, i, f => p => q => r => f(Cp.cv_at(St.Ctx.ds(c), A, B, t15, t16, eq1, eq2, TD.ConvD.of(St.Ctx.ds(c), t15, t16, Met.conv_rwt(St.Ctx.ds(c), X1, Y1, Z1, X2, Y2, Z2, TD.ConvD.th(St.Ctx.ds(c), X1, X2, p), TD.ConvD.th(St.Ctx.ds(c), Y1, Y2, q), TD.ConvD.th(St.Ctx.ds(c), Z1, Z2, r))))))), j, h => k => p2 => q2 => r3 => h(p2, k(q2), r3))))))), e => Ca.ask_no(c, w, m, ok, Q))


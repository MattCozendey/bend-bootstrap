import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Nq
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as Us
import ../../../Shared/proofs/nat.bend as Nn
import ../store.bend as S
import ../conv.bend as Cv
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co
import ./conv_parts.bend as Cp
import ./conv_kinds.bend as Ck
import ../../../Shared/proofs/u32.bend as U321
import ./store_suc.bend as Sto
import ./check_step.bend as Ch
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/double.bend as Dou
import ./top_nums.bend as Stop_nu
import ./subst_join.bend as Ssubst_
import ./eval_need.bend as Seval_n
import ../../../Compiler/Build/proofs/terms.bend as Te
import ../../../Compiler/Spirv/Link/proofs/terms.bend as Te2

# Two runs of successors
# ======================
#
# The successors that both have go away, and the rest is made again.

# Runs
# ----
def cv_sucs(+ds: List<&2, Bk.Def>, n: Nat, +s: Mg.Name, +u: Mg.Name, +X: Bk.Term, +Y: Bk.Term, x: TD.ConvD<ds, X, Y>) -> TD.ConvD<ds, Mg.Sucs(n, s, u, X), Mg.Sucs(n, s, u, Y)>:
  match n:
    case 0n:
      x
    case 1n++n:
      +P = Mg.Sucs(n, s, u, X)
      +R = Mg.Sucs(n, s, u, Y)
      Cp.cv_tup(ds, Bk.Quan.Q1{}, Bk.Term.Lab{s}, Bk.Term.Lab{s}, Te.Tup.Q12(P, u), Bk.Term.Tup{Bk.Quan.Q1{}, R, Bk.Term.Lab{u}},
        TD.ConvD.refl(ds, Bk.Term.Lab{s}),
        Cp.cv_tup(ds, Bk.Quan.Q1{}, P, R, Bk.Term.Lab{u}, Bk.Term.Lab{u}, cv_sucs(ds, n, s, u, X, Y, x), TD.ConvD.refl(ds, Bk.Term.Lab{u})))

# Numbers
# -------

def sub_to(+a: U32, +b: U32, +h: K.Yes(Nat.is_le(U32.to_nat(b), U32.to_nat(a)))) -> {U32.to_nat(U32.sub(a, b)) == Nat.sub(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  %U321.back(a) : {U32.to_nat(U32.sub(_, b)) == Nat.sub(x, y) : Nat}
  %U321.back(b) : {U32.to_nat(U32.sub(U32.from_nat(x), _)) == Nat.sub(x, y) : Nat}
  %Equal.sym(U32, Te2.sub.of2(x, y), U32.from_nat(Nat.sub(x, y)), Us.sub(x, y, h)) : {U32.to_nat(_) == Nat.sub(x, y) : Nat}
  U321.to.from(Nat.sub(x, y), N.fits.le(32n, Nat.sub(x, y), x, A1.sub.le(x, y), Dou.fits.u32(a)))

# the number k without c is no larger, and with it again is k
def sub_small(+k: U32, +c: U32, +top: U32, +h: K.Yes(Nat.is_le(U32.to_nat(c), U32.to_nat(k))), +t: K.Yes(U32.is_lt(k, top))) -> K.Yes(U32.is_lt(U32.sub(k, c), top)):
  Nq.le.lt.trans(U32.sub(k, c), k, top,
    (%Equal.sym(Bool, U32.is_le(U32.sub(k, c), k), Nat.is_le(U32.to_nat(U32.sub(k, c)), U32.to_nat(k)), Nn.le.to(U32.sub(k, c), k)) : K.Yes(_);
     %Equal.sym(Nat, U32.to_nat(U32.sub(k, c)), Nat.sub(U32.to_nat(k), U32.to_nat(c)), sub_to(k, c, h)) : K.Yes(Nat.is_le(_, U32.to_nat(k)));
     A1.sub.le(U32.to_nat(k), U32.to_nat(c))), t)

def sucs_split(+k: U32, +c: U32, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +h: K.Yes(Nat.is_le(U32.to_nat(c), U32.to_nat(k)))) -> {Mg.Sucs(U32.to_nat(k), s, u, X) == Mg.Sucs(U32.to_nat(c), s, u, Mg.Sucs(U32.to_nat(U32.sub(k, c)), s, u, X)) : Bk.Term}:
  +a = U32.to_nat(k)
  +b = U32.to_nat(c)
  %Equal.sym(Nat, U32.to_nat(U32.sub(k, c)), Nat.sub(a, b), sub_to(k, c, h)) : {Mg.Sucs(a, s, u, X) == Mg.Sucs(b, s, u, Mg.Sucs(_, s, u, X)) : Bk.Term}
  %Equal.sym(Bk.Term, Mg.Sucs(b, s, u, Mg.Sucs(Nat.sub(a, b), s, u, X)), Mg.Sucs(Nat.add(b, Nat.sub(a, b)), s, u, X), Sto.sucs_add(b, Nat.sub(a, b), s, u, X)) : {Mg.Sucs(a, s, u, X) == _ : Bk.Term}
  %Equal.sym(Nat, Nat.add(b, Nat.sub(a, b)), a, K.le.sub(b, a, h)) : {Mg.Sucs(a, s, u, X) == Mg.Sucs(_, s, u, X) : Bk.Term}
  {==}

def min_l(+k: U32, +n: U32) -> K.Yes(Nat.is_le(U32.to_nat(U32.min(k, n)), U32.to_nat(k))):
  %Equal.sym(Nat, U32.to_nat(U32.min(k, n)), Nat.min(U32.to_nat(k), U32.to_nat(n)), Cp.min_to(k, n)) : K.Yes(Nat.is_le(_, U32.to_nat(k)))
  A1.min.l(U32.to_nat(k), U32.to_nat(n))

# Made again
# ----------

def made_low(-T: Bk.Term, -X: Bk.Term, +l: U32, p: Sl.Made<T, X>, h: Co.Low(X, l)) -> Co.Low(T, l):
  match p:
    case Sl.Made.is{e}:
      %Equal.sym(Bk.Term, T, X, e) : Co.Low(_, l)
      h
    case Sl.Made.rfl{e}:
      %Equal.sym(Bk.Term, T, Bk.Term.Rfl{}, e) : Co.Low(_, l)
      {==}

def tight_sucs(+c: St.Ctx, +n: U32, +X: Bk.Term, h: Sl.Tight(X)) -> Sl.Tight(Sl.Suced(c, n, X)):
  %Equal.sym(Nat, Mg.Term.loose(Sl.Suced(c, n, X)), Mg.Term.loose(X), Sto.loose_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X)) : {_ == 0n : Nat}
  h

def low_sucs(+c: St.Ctx, +n: U32, +X: Bk.Term, +l: U32, h: Co.Low(X, l)) -> Co.Low(Sl.Suced(c, n, X), l):
  %Equal.sym(Bool, Mg.Term.below(Sl.Suced(c, n, X), U32.to_nat(l)), Mg.Term.below(X, U32.to_nat(l)), Sto.below_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X, U32.to_nat(l))) : K.Yes(_)
  h

def sucs_tight(+c: St.Ctx, +n: U32, +X: Bk.Term, h: Sl.Tight(Sl.Suced(c, n, X))) -> Sl.Tight(X):
  %Sto.loose_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X) : {_ == 0n : Nat}
  h

def sucs_low(+c: St.Ctx, +n: U32, +X: Bk.Term, +l: U32, h: Co.Low(Sl.Suced(c, n, X), l)) -> Co.Low(X, l):
  %Sto.below_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X, U32.to_nat(l)) : K.Yes(_)
  h

def k_suc(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View1b<St.Ctx.N(c), w, a, 14n, A>, vb: Mg.View1b<St.Ctx.N(c), w, b, 14n, B>
) -> Ca.Asked<c, w, m, Ck.Rows(14n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View1b{+m1, +a1, +b1, +c1, +X1, +r1, +p1, +k1, +eq1} Mg.View1b{+m2, +a2, +b2, +c2, +X2, +r2, +p2, +k2, +eq2}:
      -t2 = Sl.Suced(c, a1, X1)
      -t1 = Sl.Suced(c, a2, X2)
      %Equal.sym(S.View, S.Row.view(St.st(m), a), St.View.st(m, m1, a1, b1, c1), St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Ck.Rows(14n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), St.View.st(m, m2, a2, b2, c2), St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(14n, _, l, m1, a1, b1, c1), Q>
      +d = U32.min(a1, a2)
      +X22 = Sl.Suced(c, U32.sub(a1, d), X1)
      +Y2 = Sl.Suced(c, U32.sub(a2, d), X2)
      Ch.ran_use(c, w, m, S.Mk.suc(St.st(m), U32.sub(a1, d), b1), T => Sl.Made<T, X22>, T => {T == X22 : Bk.Term}, Ca.Asked<c, w, m, Cv.Ask.sucs(St.st(m), l, a1, b1, a2, b2), Q>, Sl.mk_suc(c, w, m, ok, U32.sub(a1, d), b1, X1, sub_small(a1, d, 2147483648, min_l(a1, a2), K.and.r(Bool.not(Cmp.is_eq(U32.cmp(a1, 0))), U32.is_lt(a1, 2147483648), k1)), p1, Ssubst_.old(c, hc, b1)), w1 => m1 => t => T => e1 => ok1 => la1 => pt => _ => dt => qt => Ch.ran_use(c, w1, m1, S.Mk.suc(St.st(m1), U32.sub(a2, d), b2), R => Sl.Made<R, Y2>, R => {R == Y2 : Bk.Term}, Ca.Asked<c, w, m, Cv.Ask.sucs(St.st(m), l, a1, b1, a2, b2), Q>, Sl.mk_suc(c, w1, m1, ok1, U32.sub(a2, d), b2, X2, sub_small(a2, d, 2147483648, Stop_nu.min_le(a1, a2), K.and.r(Bool.not(Cmp.is_eq(U32.cmp(a2, 0))), U32.is_lt(a2, 2147483648), k2)), Sl.is_later(c, w, m, w1, m1, la1, b2, X2, p2), Ssubst_.old(c, hc, b2)), w2 => m2 => r => R => e2 => ok2 => la2 => pr => _ => dr => qr => (+la: St.Later<w, m, w2, m2> = Sl.later_trans(w, m, w1, m1, w2, m2, la1, la2); %Equal.sym(S.St & U32, S.Mk.suc(St.st(m), U32.sub(a1, d), b1), (St.st(m1), t), e1) : Ca.Asked<c, w, m, Cv.Ask.sucs.a(_, l, U32.sub(a2, d), b2), Q>; %Equal.sym(S.St & U32, S.Mk.suc(St.st(m1), U32.sub(a2, d), b2), (St.st(m2), r), e2) : Ca.Asked<c, w, m, Cv.Ask.sucs.b(_, l, t), Q>; Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.of(St.st(m2), l, t, r), Q, Ca.ask_of(c, w2, m2, ok2, l, t, r, T, R, Ca.One{Sl.is_later(c, w1, m1, w2, m2, la2, t, T, pt), Seval_n.made_tight(T, X22, dt, tight_sucs(c, U32.sub(a1, d), X1, sucs_tight(c, a1, X1, (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))))), Ssubst_.may_one(m2, Co.Low(X1, l), Co.Low(T, l), h2 => made_low(T, X22, l, dt, low_sucs(c, U32.sub(a1, d), X1, l, h2)), Sl.may_later(w, m, w2, m2, Co.Low(X1, l), la, Ssubst_.may_one(m, Co.Low(A, l), Co.Low(X1, l), h => sucs_low(c, a1, X1, l, (%eq1 : Co.Low(_, l); h)), Ca.one_b(c, w, m, l, a, A, oa))))}, Ca.One{pr, Seval_n.made_tight(R, Y2, dr, tight_sucs(c, U32.sub(a2, d), X2, sucs_tight(c, a2, X2, (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))))), Ssubst_.may_one(m2, Co.Low(X2, l), Co.Low(R, l), h2 => made_low(R, Y2, l, dr, low_sucs(c, U32.sub(a2, d), X2, l, h2)), Sl.may_later(w, m, w2, m2, Co.Low(X2, l), la, Ssubst_.may_one(m, Co.Low(B, l), Co.Low(X2, l), h => sucs_low(c, a2, X2, l, (%eq2 : Co.Low(_, l); h)), Ca.one_b(c, w, m, l, b, B, ob))))}, Q, Ca.mays_app(m2, {R == Y2 : Bk.Term}, TD.ConvD<St.Ctx.ds(c), T, R> -> Q, Ca.mays_app(m2, {T == X22 : Bk.Term}, {R == Y2 : Bk.Term} -> TD.ConvD<St.Ctx.ds(c), T, R> -> Q, Cp.mays_map(m2, TD.ConvD<St.Ctx.ds(c), t2, t1> -> Q, {T == X22 : Bk.Term} -> {R == Y2 : Bk.Term} -> TD.ConvD<St.Ctx.ds(c), T, R> -> Q, Ca.mays_later(w, m, w2, m2, TD.ConvD<St.Ctx.ds(c), t2, t1> -> Q, la, Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), t2, t1> -> Q, i, f => p => f(Cp.cv_at(St.Ctx.ds(c), A, B, t2, t1, eq1, eq2, p)))), f2 => et => er => z => f2((+s = Mg.Names.get(St.Ctx.N(c), 5); +u = Mg.Names.get(St.Ctx.N(c), 4); +d2 = U32.min(a1, a2); +X22 = Sl.Suced(c, U32.sub(a1, d2), X1); +Y2 = Sl.Suced(c, U32.sub(a2, d2), X2); %Equal.sym(Bk.Term, t2, Mg.Sucs(U32.to_nat(d2), s, u, X22), sucs_split(a1, d2, s, u, X1, min_l(a1, a2))) : TD.ConvD<St.Ctx.ds(c), _, t1>; %Equal.sym(Bk.Term, t1, Mg.Sucs(U32.to_nat(d2), s, u, Y2), sucs_split(a2, d2, s, u, X2, Stop_nu.min_le(a1, a2))) : TD.ConvD<St.Ctx.ds(c), Mg.Sucs(U32.to_nat(d2), s, u, X22), _>; cv_sucs(St.Ctx.ds(c), U32.to_nat(d2), s, u, X22, Y2, Co.conv_eq(St.Ctx.ds(c), T, R, X22, Y2, et, er, z))))), Sl.may_later(w1, m1, w2, m2, {T == X22 : Bk.Term}, la2, qt)), qr))))))

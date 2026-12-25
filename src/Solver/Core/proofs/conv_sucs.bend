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
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co
import ./conv_parts.bend as Cp
import ./conv_kinds.bend as Ck

# Two runs of successors
# ======================
#
# The successors that both have go away, and the rest is made again.

# Runs
# ----

def most_zero(a: Nat) -> {Mg.Most(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+a:
      {==}

def and_true(a: Bool) -> {Bool.and(a, True{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def loose_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term) -> {Mg.Term.loose(Mg.Sucs(n, s, u, X)) == Mg.Term.loose(X) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++n:
      %Equal.sym(Nat, Mg.Term.loose(Mg.Sucs(n, s, u, X)), Mg.Term.loose(X), loose_sucs(n, s, u, X)) : {Mg.Most(_, 0n) == Mg.Term.loose(X) : Nat}
      most_zero(Mg.Term.loose(X))

def below_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +l: Nat) -> {Mg.Term.below(Mg.Sucs(n, s, u, X), l) == Mg.Term.below(X, l) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++n:
      %Equal.sym(Bool, Mg.Term.below(Mg.Sucs(n, s, u, X), l), Mg.Term.below(X, l), below_sucs(n, s, u, X, l)) : {Bool.and(_, True{}) == Mg.Term.below(X, l) : Bool}
      and_true(Mg.Term.below(X, l))

def sucs_add(m: Nat, +n: Nat, -s: Mg.Name, -u: Mg.Name, -x: Bk.Term) -> {Mg.Sucs(m, s, u, Mg.Sucs(n, s, u, x)) == Mg.Sucs(Nat.add(m, n), s, u, x) : Bk.Term}:
  match m:
    case 0n:
      {==}
    case 1n++m:
      Equal.cong(Bk.Term, Bk.Term, y => Mg.Suc(s, u, y), Mg.Sucs(m, s, u, Mg.Sucs(n, s, u, x)), Mg.Sucs(Nat.add(m, n), s, u, x), sucs_add(m, n, s, u, x))

def cv_sucs(+ds: List<&2, Bk.Def>, n: Nat, +s: Mg.Name, +u: Mg.Name, +X: Bk.Term, +Y: Bk.Term, x: TD.ConvD<ds, X, Y>) -> TD.ConvD<ds, Mg.Sucs(n, s, u, X), Mg.Sucs(n, s, u, Y)>:
  match n:
    case 0n:
      x
    case 1n++n:
      +P = Mg.Sucs(n, s, u, X)
      +R = Mg.Sucs(n, s, u, Y)
      Cp.cv_tup(ds, Bk.Quan.Q1{}, Bk.Term.Lab{s}, Bk.Term.Lab{s}, Bk.Term.Tup{Bk.Quan.Q1{}, P, Bk.Term.Lab{u}}, Bk.Term.Tup{Bk.Quan.Q1{}, R, Bk.Term.Lab{u}},
        TD.ConvD.refl(ds, Bk.Term.Lab{s}),
        Cp.cv_tup(ds, Bk.Quan.Q1{}, P, R, Bk.Term.Lab{u}, Bk.Term.Lab{u}, cv_sucs(ds, n, s, u, X, Y, x), TD.ConvD.refl(ds, Bk.Term.Lab{u})))

# Numbers
# -------

def nmin_l(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), a) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+a 0n:
      {==}
    case 1n++a 1n++b:
      nmin_l(a, b)

def nmin_r(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}:
  match a b:
    case 0n +b:
      K.le.of_zero(b)
    case 1n+a 0n:
      {==}
    case 1n++a 1n++b:
      nmin_r(a, b)

def nsub_le(a: Nat, b: Nat) -> {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n++a 0n:
      K.le.refl(1n+a)
    case 1n++a 1n++b:
      K.le.succ(Nat.sub(a, b), a, nsub_le(a, b))

def sub_to(+a: U32, +b: U32, +h: {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool}) -> {U32.to_nat(U32.sub(a, b)) == Nat.sub(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  %Nn.from.to(a) : {U32.to_nat(U32.sub(_, b)) == Nat.sub(x, y) : Nat}
  %Nn.from.to(b) : {U32.to_nat(U32.sub(U32.from_nat(x), _)) == Nat.sub(x, y) : Nat}
  %Equal.sym(U32, U32.sub(U32.from_nat(x), U32.from_nat(y)), U32.from_nat(Nat.sub(x, y)), Us.sub(x, y, h)) : {U32.to_nat(_) == Nat.sub(x, y) : Nat}
  Ix.to.from(Nat.sub(x, y), N.fits.le(32n, Nat.sub(x, y), x, nsub_le(x, y), Nn.to.fits(a)))

# the number k without c is no larger, and with it again is k
def sub_small(+k: U32, +c: U32, +top: U32, +h: {Nat.is_le(U32.to_nat(c), U32.to_nat(k)) == True{} : Bool}, +t: {U32.is_lt(k, top) == True{} : Bool}) -> {U32.is_lt(U32.sub(k, c), top) == True{} : Bool}:
  Nq.le.lt.trans(U32.sub(k, c), k, top,
    (%Equal.sym(Bool, U32.is_le(U32.sub(k, c), k), Nat.is_le(U32.to_nat(U32.sub(k, c)), U32.to_nat(k)), Nn.le.to(U32.sub(k, c), k)) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.sub(k, c)), Nat.sub(U32.to_nat(k), U32.to_nat(c)), sub_to(k, c, h)) : {Nat.is_le(_, U32.to_nat(k)) == True{} : Bool};
     nsub_le(U32.to_nat(k), U32.to_nat(c))), t)

def sucs_split(+k: U32, +c: U32, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +h: {Nat.is_le(U32.to_nat(c), U32.to_nat(k)) == True{} : Bool}) -> {Mg.Sucs(U32.to_nat(k), s, u, X) == Mg.Sucs(U32.to_nat(c), s, u, Mg.Sucs(U32.to_nat(U32.sub(k, c)), s, u, X)) : Bk.Term}:
  +a = U32.to_nat(k)
  +b = U32.to_nat(c)
  %Equal.sym(Nat, U32.to_nat(U32.sub(k, c)), Nat.sub(a, b), sub_to(k, c, h)) : {Mg.Sucs(a, s, u, X) == Mg.Sucs(b, s, u, Mg.Sucs(_, s, u, X)) : Bk.Term}
  %Equal.sym(Bk.Term, Mg.Sucs(b, s, u, Mg.Sucs(Nat.sub(a, b), s, u, X)), Mg.Sucs(Nat.add(b, Nat.sub(a, b)), s, u, X), sucs_add(b, Nat.sub(a, b), s, u, X)) : {Mg.Sucs(a, s, u, X) == _ : Bk.Term}
  %Equal.sym(Nat, Nat.add(b, Nat.sub(a, b)), a, K.le.sub(b, a, h)) : {Mg.Sucs(a, s, u, X) == Mg.Sucs(_, s, u, X) : Bk.Term}
  {==}

def min_l(+k: U32, +n: U32) -> {Nat.is_le(U32.to_nat(U32.min(k, n)), U32.to_nat(k)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.min(k, n)), Nat.min(U32.to_nat(k), U32.to_nat(n)), Cp.min_to(k, n)) : {Nat.is_le(_, U32.to_nat(k)) == True{} : Bool}
  nmin_l(U32.to_nat(k), U32.to_nat(n))

def min_r(+k: U32, +n: U32) -> {Nat.is_le(U32.to_nat(U32.min(k, n)), U32.to_nat(n)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.min(k, n)), Nat.min(U32.to_nat(k), U32.to_nat(n)), Cp.min_to(k, n)) : {Nat.is_le(_, U32.to_nat(n)) == True{} : Bool}
  nmin_r(U32.to_nat(k), U32.to_nat(n))

# Made again
# ----------

def made_tight(-T: Bk.Term, -X: Bk.Term, p: Sl.Made<T, X>, h: Sl.Tight(X)) -> Sl.Tight(T):
  match p:
    case Sl.Made.is{e}:
      %Equal.sym(Bk.Term, T, X, e) : Sl.Tight(_)
      h
    case Sl.Made.rfl{e}:
      %Equal.sym(Bk.Term, T, Bk.Term.Rfl{}, e) : Sl.Tight(_)
      {==}

def made_low(-T: Bk.Term, -X: Bk.Term, +l: U32, p: Sl.Made<T, X>, h: Co.Low(X, l)) -> Co.Low(T, l):
  match p:
    case Sl.Made.is{e}:
      %Equal.sym(Bk.Term, T, X, e) : Co.Low(_, l)
      h
    case Sl.Made.rfl{e}:
      %Equal.sym(Bk.Term, T, Bk.Term.Rfl{}, e) : Co.Low(_, l)
      {==}

def tight_sucs(+c: St.Ctx, +n: U32, +X: Bk.Term, h: Sl.Tight(X)) -> Sl.Tight(Sl.Suced(c, n, X)):
  %Equal.sym(Nat, Mg.Term.loose(Sl.Suced(c, n, X)), Mg.Term.loose(X), loose_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X)) : {_ == 0n : Nat}
  h

def low_sucs(+c: St.Ctx, +n: U32, +X: Bk.Term, +l: U32, h: Co.Low(X, l)) -> Co.Low(Sl.Suced(c, n, X), l):
  %Equal.sym(Bool, Mg.Term.below(Sl.Suced(c, n, X), U32.to_nat(l)), Mg.Term.below(X, U32.to_nat(l)), below_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X, U32.to_nat(l))) : {_ == True{} : Bool}
  h

def sucs_tight(+c: St.Ctx, +n: U32, +X: Bk.Term, h: Sl.Tight(Sl.Suced(c, n, X))) -> Sl.Tight(X):
  %loose_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X) : {_ == 0n : Nat}
  h

def sucs_low(+c: St.Ctx, +n: U32, +X: Bk.Term, +l: U32, h: Co.Low(Sl.Suced(c, n, X), l)) -> Co.Low(X, l):
  %below_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X, U32.to_nat(l)) : {_ == True{} : Bool}
  h

def old(+c: St.Ctx, +t: U32, h: Su.Checks(c)) -> St.Older(c, t):
  %Equal.sym(Bool, St.Ctx.checks(c), True{}, h) : {Bool.or(_, Bool.not(Mg.Ref.is_new(t))) == True{} : Bool}
  {==}

# what is said of the terms that are left is said of all of them
def sucs_back(+c: St.Ctx, +k: U32, +n: U32, +X: Bk.Term, +Y: Bk.Term, +T: Bk.Term, +R: Bk.Term,
  et: {T == Sl.Suced(c, U32.sub(k, U32.min(k, n)), X) : Bk.Term}, er: {R == Sl.Suced(c, U32.sub(n, U32.min(k, n)), Y) : Bk.Term}, x: TD.ConvD<St.Ctx.ds(c), T, R>
) -> TD.ConvD<St.Ctx.ds(c), Sl.Suced(c, k, X), Sl.Suced(c, n, Y)>:
  +s = Mg.Names.get(St.Ctx.N(c), 5)
  +u = Mg.Names.get(St.Ctx.N(c), 4)
  +d = U32.min(k, n)
  +X2 = Sl.Suced(c, U32.sub(k, d), X)
  +Y2 = Sl.Suced(c, U32.sub(n, d), Y)
  %Equal.sym(Bk.Term, Sl.Suced(c, k, X), Mg.Sucs(U32.to_nat(d), s, u, X2), sucs_split(k, d, s, u, X, min_l(k, n))) : TD.ConvD<St.Ctx.ds(c), _, Sl.Suced(c, n, Y)>
  %Equal.sym(Bk.Term, Sl.Suced(c, n, Y), Mg.Sucs(U32.to_nat(d), s, u, Y2), sucs_split(n, d, s, u, Y, min_r(k, n))) : TD.ConvD<St.Ctx.ds(c), Mg.Sucs(U32.to_nat(d), s, u, X2), _>
  cv_sucs(St.Ctx.ds(c), U32.to_nat(d), s, u, X2, Y2, Co.conv_eq(St.Ctx.ds(c), T, R, X2, Y2, et, er, x))

def few_l(+a: U32, -b: Bool, h: {Bool.and(Bool.not(U32.is_zero(a)), b) == True{} : Bool}) -> {b == True{} : Bool}:
  K.and.r(Bool.not(U32.is_zero(a)), b, h)

def ask_sucs(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +l: U32, +k: U32, +x: U32, +n: U32, +y: U32, +X: Bk.Term, +Y: Bk.Term,
  +hk: {U32.is_lt(k, 2147483648) == True{} : Bool}, +hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
  +px: St.Is(c, w, x, X), +py: St.Is(c, w, y, Y), +tx: Sl.Tight(X), +ty: Sl.Tight(Y), +lx: St.May<m, Co.Low(X, l)>, +ly: St.May<m, Co.Low(Y, l)>,
  -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), Sl.Suced(c, k, X), Sl.Suced(c, n, Y)> -> Q>
) -> Ca.Asked<c, w, m, Cv.Ask.sucs(St.st(m), l, k, x, n, y), Q>:
  +d = U32.min(k, n)
  +X2 = Sl.Suced(c, U32.sub(k, d), X)
  +Y2 = Sl.Suced(c, U32.sub(n, d), Y)
  Co.ran_use(c, w, m, S.Mk.suc(St.st(m), U32.sub(k, d), x), T => Sl.Made<T, X2>, T => {T == X2 : Bk.Term}, Ca.Asked<c, w, m, Cv.Ask.sucs(St.st(m), l, k, x, n, y), Q>,
    Sl.mk_suc(c, w, m, ok, U32.sub(k, d), x, X, sub_small(k, d, 2147483648, min_l(k, n), hk), px, old(c, x, hc)),
    w1 => m1 => t => T => e1 => ok1 => la1 => pt => _ => dt => qt =>
      Co.ran_use(c, w1, m1, S.Mk.suc(St.st(m1), U32.sub(n, d), y), R => Sl.Made<R, Y2>, R => {R == Y2 : Bk.Term}, Ca.Asked<c, w, m, Cv.Ask.sucs(St.st(m), l, k, x, n, y), Q>,
        Sl.mk_suc(c, w1, m1, ok1, U32.sub(n, d), y, Y, sub_small(n, d, 2147483648, min_r(k, n), hn), Sl.is_later(c, w, m, w1, m1, la1, y, Y, py), old(c, y, hc)),
        w2 => m2 => r => R => e2 => ok2 => la2 => pr => _ => dr => qr =>
          (+la: St.Later<w, m, w2, m2> = Sl.later_trans(w, m, w1, m1, w2, m2, la1, la2);
           %Equal.sym(S.St & U32, S.Mk.suc(St.st(m), U32.sub(k, d), x), (St.st(m1), t), e1) : Ca.Asked<c, w, m, Cv.Ask.sucs.a(_, l, U32.sub(n, d), y), Q>;
           %Equal.sym(S.St & U32, S.Mk.suc(St.st(m1), U32.sub(n, d), y), (St.st(m2), r), e2) : Ca.Asked<c, w, m, Cv.Ask.sucs.b(_, l, t), Q>;
           Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.of(St.st(m2), l, t, r), Q,
             Ca.ask_of(c, w2, m2, ok2, l, t, r, T, R,
               Ca.One{Sl.is_later(c, w1, m1, w2, m2, la2, t, T, pt), made_tight(T, X2, dt, tight_sucs(c, U32.sub(k, d), X, tx)),
                 Ca.may_map(m2, Co.Low(X, l), Co.Low(T, l), Sl.may_later(w, m, w2, m2, Co.Low(X, l), la, lx), h => made_low(T, X2, l, dt, low_sucs(c, U32.sub(k, d), X, l, h)))},
               Ca.One{pr, made_tight(R, Y2, dr, tight_sucs(c, U32.sub(n, d), Y, ty)),
                 Ca.may_map(m2, Co.Low(Y, l), Co.Low(R, l), Sl.may_later(w, m, w2, m2, Co.Low(Y, l), la, ly), h => made_low(R, Y2, l, dr, low_sucs(c, U32.sub(n, d), Y, l, h)))},
               Q,
               Ca.mays_app(m2, {R == Y2 : Bk.Term}, TD.ConvD<St.Ctx.ds(c), T, R> -> Q,
                 Ca.mays_app(m2, {T == X2 : Bk.Term}, {R == Y2 : Bk.Term} -> TD.ConvD<St.Ctx.ds(c), T, R> -> Q,
                   Cp.mays_map(m2, TD.ConvD<St.Ctx.ds(c), Sl.Suced(c, k, X), Sl.Suced(c, n, Y)> -> Q, {T == X2 : Bk.Term} -> {R == Y2 : Bk.Term} -> TD.ConvD<St.Ctx.ds(c), T, R> -> Q,
                     Ca.mays_later(w, m, w2, m2, TD.ConvD<St.Ctx.ds(c), Sl.Suced(c, k, X), Sl.Suced(c, n, Y)> -> Q, la, i),
                     f => et => er => z => f(sucs_back(c, k, n, X, Y, T, R, et, er, z))),
                   Sl.may_later(w1, m1, w2, m2, {T == X2 : Bk.Term}, la2, qt)),
                 qr))))))

def k_suc(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>,
  va: Mg.View1b<St.Ctx.N(c), w, a, 14n, A>, vb: Mg.View1b<St.Ctx.N(c), w, b, 14n, B>
) -> Ca.Asked<c, w, m, Ck.Rows(14n, S.Row.view(St.st(m), a), l, b), Q>:
  match va vb:
    case Mg.View1b{+m1, +a1, +b1, +c1, +X1, +r1, +p1, +k1, +eq1} Mg.View1b{+m2, +a2, +b2, +c2, +X2, +r2, +p2, +k2, +eq2}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), m1, a1, b1, c1}, St.view_is(c, w, m, ok, a, m1, a1, b1, c1, A, r1)) : Ca.Asked<c, w, m, Ck.Rows(14n, _, l, b), Q>
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), m2, a2, b2, c2}, St.view_is(c, w, m, ok, b, m2, a2, b2, c2, B, r2)) : Ca.Asked<c, w, m, Cv.Ask.parts(14n, _, l, m1, a1, b1, c1), Q>
      ask_sucs(c, w, m, ok, hc, l, a1, b1, a2, b2, X1, X2, few_l(a1, U32.is_lt(a1, 2147483648), k1), few_l(a2, U32.is_lt(a2, 2147483648), k2), p1, p2,
        sucs_tight(c, a1, X1, (%eq1 : Sl.Tight(_); Ca.one_t(c, w, m, l, a, A, oa))), sucs_tight(c, a2, X2, (%eq2 : Sl.Tight(_); Ca.one_t(c, w, m, l, b, B, ob))),
        Ca.may_map(m, Co.Low(A, l), Co.Low(X1, l), Ca.one_b(c, w, m, l, a, A, oa), h => sucs_low(c, a1, X1, l, (%eq1 : Co.Low(_, l); h))),
        Ca.may_map(m, Co.Low(B, l), Co.Low(X2, l), Ca.one_b(c, w, m, l, b, B, ob), h => sucs_low(c, a2, X2, l, (%eq2 : Co.Low(_, l); h))), Q,
        Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, TD.ConvD<St.Ctx.ds(c), Sl.Suced(c, a1, X1), Sl.Suced(c, a2, X2)> -> Q, i, f => p => f(Cp.cv_at(St.Ctx.ds(c), A, B, Sl.Suced(c, a1, X1), Sl.Suced(c, a2, X2), eq1, eq2, p))))

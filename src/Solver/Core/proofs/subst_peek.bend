import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/subst.bend as TS
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst_terms.bend as Tm
import ./subst_parts.bend as Pa
import ./subst_bits.bend as Bi
import ./subst_look.bend as Lk
import ./kind_way.bend as KW
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/table.bend as Tb
import ./read_seek.bend as Re
import ../../../Theory/proofs/free.bend as Fr
import ./top_nums.bend as To
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/bools.bend as Bo
import ./store_labels.bend as Sstore_
import ../../../Theory/proofs/meta_subst.bend as Met
import ../../../Theory/proofs/act.bend as Act
import ./store_is.bend as Sto
import ./terms.bend as Te

# A look of a map at a term
# =========================

def pick.FLT(t: U32) -> Nat:
  Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n)

def Fits(+d: Nat) -> Data:
  K.Yes(N.fits(32n, d))

# The values
# ----------

# the numbers e stand for the terms es, none of which needs an index
def Env(-c: St.Ctx, -w: Mg.Rows, e: List<&2, U32>, es: List<&2, Bk.Term>) -> Data:
  match e es:
    case Nil{} Nil{}:
      Unit
    case Con{t, rest} Con{+T, more}:
      K.P2(K.P2(St.Is(c, w, t, T), Sl.Tight(T)), Env(c, w, rest, more))
    case _ _:
      Empty

def env_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, e: List<&2, U32>, es: List<&2, Bk.Term>, p: Env(c, w, e, es)) -> Env(c, w2, e, es):
  match e es:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{T, _}:
      Empty.absurd(Env(c, w2, e, es), p)
    case Con{_, _} Nil{}:
      Empty.absurd(Env(c, w2, e, es), p)
    case Con{t, rest} Con{+T, more}:
      (h, r) = p
      (i, tt) = h
      ((Sl.is_later(c, w, m, w2, m2, a, t, T, i), tt), env_later(c, w, m, w2, m2, a, rest, more, r))

# what the map sub does, as terms
type Subs<-c: St.Ctx, -w: Mg.Rows, -sub: E.Sub, -sb: Pa.Sb> is Data:
  Subs.env{e: List<&2, U32>, es: List<&2, Bk.Term>, eu: {sub == E.Sub.env{e} : E.Sub}, eb: {sb == Pa.Sb.env{es} : Pa.Sb}, pe: Env(c, w, e, es)}
  Subs.pick{
    v: U32, top: U32, V: Bk.Term, eu: {sub == E.Sub.pick{v, top} : E.Sub}, eb: {sb == Pa.Sb.pick{v, top, V} : Pa.Sb}, pv: St.Is(c, w, v, V), tv: Sl.Tight(V)}

def subs_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, -sub: E.Sub, -sb: Pa.Sb, p: Subs<c, w, sub, sb>) -> Subs<c, w2, sub, sb>:
  match p:
    case Subs.env{+e, +es, eu, eb, pe}:
      Subs.env{e, es, eu, eb, env_later(c, w, m, w2, m2, a, e, es, pe)}
    case Subs.pick{+v, top, +V, eu, eb, pv, tv}:
      Subs.pick{v, top, V, eu, eb, Sl.is_later(c, w, m, w2, m2, a, v, V, pv), tv}

# the value x of the index j
type Value<-c: St.Ctx, -w: Mg.Rows, -x: U32, -es: List<&2, Bk.Term>, -j: Nat> is Data:
  Value{V: Bk.Term, px: St.Is(c, w, x, V), tv: Sl.Tight(V), eV: {Ev.Env.sub(es, j) == V : Bk.Term}}

def value_next(-c: St.Ctx, -w: Mg.Rows, -x: U32, -T: Bk.Term, -more: List<&2, Bk.Term>, -j: Nat, p: Value<c, w, x, more, j>) -> Value<c, w, x, Con{T, more}, 1n+j>:
  match p:
    case Value{V, _, _, _}:
      p

def env_get(-c: St.Ctx, -w: Mg.Rows, e: List<&2, U32>, es: List<&2, Bk.Term>, j: Nat, +fj: Fits(j), h: K.Yes(Nat.is_lt(j, List.length(&2, Bk.Term, es))), p: Env(c, w, e, es)) -> Value<c, w, E.Env.get(e, U.U(j)), es, j>:
  match e es j:
    case Nil{} Nil{} +j:
      K.lt.zero(Value<c, w, E.Env.get(e, U.U(j)), e, j>, j, h)
    case Nil{} Con{T, _} +j:
      Empty.absurd(Value<c, w, E.Env.get(e, U.U(j)), es, j>, p)
    case Con{_, _} Nil{} +j:
      Empty.absurd(Value<c, w, E.Env.get(e, U.U(j)), es, j>, p)
    case Con{_, _} Con{+T, _} 0n:
      (i, _) = p
      (i, tt) = i
      Value{T, i, tt, {==}}
    case Con{+t, +rest} Con{+T, +more} 1n++j:
      (_, r) = p
      %Equal.sym(Bool, U32.is_zero(U.U(1n+j)), False{}, Bi.zero_u(j, fj)) : Value<c, w, E.Env.get.go(e, _, U.U(1n+j)), es, 1n+j>
      %Equal.sym(U32, U32.sub(U.U(1n+j), 1), U.U(j), U321.succ.pred(j)) : Value<c, w, E.Env.get.go(rest, U32.is_zero(_), _), es, 1n+j>
      value_next(c, w, E.Env.get(rest, U.U(j)), T, more, j, env_get(c, w, rest, more, j, N.fits.pred(32n, j, fj), h, r))

# The look
# --------

# r is the look at a term X under d binders. stay: R is the result, by the number a. val: so it is, as the value
# a of the index i. row: the parts of X
type Looked<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -sub: E.Sub, -sb: Pa.Sb, -d: Nat, -X: Bk.Term, -r: E.Peek> is Data:
  Looked.stay{
    m2: St.M, a: U32, R: Bk.Term, e: {r == E.Peek.stay(St.st(m2), a) : E.Peek}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>,
    pr: St.Is(c, w, a, R), sh: Pa.Shape<sb, d, X, R>, go: St.May<m2, Pa.Good<sb, d, X, R>>}
  Looked.val{
    i: U32, a: U32, R: Bk.Term, e: {r == E.Peek{1n, 0, S.View{St.st(m), 0, i, 0, 0}} : E.Peek}, ev: {E.Sub.get(sub, i) == a : U32},
    pr: St.Is(c, w, a, R), sh: Pa.Shape<sb, d, X, R>, go: Pa.Good<sb, d, X, R>}
  Looked.row{
    k: Nat, mm: U32, a: U32, b: U32, cc: U32, e: {r == E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}} : E.Peek},
    nd: Lk.Node<c, w, k, mm, a, b, cc, X>}

# t stays
def stay(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +t: U32, +X: Bk.Term, pt: St.Is(c, w, t, X),
  +h: K.Yes(Mg.is_le.of2(X, d)), lo: K.Yes(Pa.Low(sb, X, X))
) -> Looked<c, w, m, sub, sb, d, X, E.Peek.stay(St.st(m), t)>:
  Looked.stay{m, t, X, {==}, ok, Sl.later_refl(w, m), pt, Pa.shape_same(sb, d, X, h), St.May.yes{Pa.Good{ (%Tm.subst_low(X, Pa.Sb.xs(sb), d, h) : {_ == Ev.Term.subst(X, Pa.Sb.ys(sb), d) : Bk.Term}; Tm.subst_low(X, Pa.Sb.ys(sb), d, h)), lo}}}

def halted(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +X: Bk.Term, +a: U32, +R: Bk.Term, pr: St.Is(c, w, a, R), sh: Pa.Shape<sb, d, X, R>, h: Sl.Halted<c, w, m, S.St.halt(St.st(m))>) -> Looked<c, w, m, sub, sb, d, X, E.Peek.stay(S.St.halt(St.st(m)), a)>:
  match h:
    case Sl.Halted{+m2, e, ok, la, o}:
      Looked.stay{m2, a, R, (%e : {E.Peek.stay(S.St.halt(St.st(m)), a) == E.Peek.stay(_, a) : E.Peek}; {==}), ok, la, pr, sh, St.May.dead{o}}

# the row of t
def rowed(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -sub: E.Sub, -sb: Pa.Sb, -d: Nat, +t: U32, -X: Bk.Term, +k: Nat, +mm: U32, +a: U32, +b: U32, +cc: U32,
  ek: {Mg.Knd(t) == k : Nat}, r: Mg.Rowed<w, t, mm, a, b, cc, X>, nd: Lk.Node<c, w, k, mm, a, b, cc, X>
) -> Looked<c, w, m, sub, sb, d, X, E.Peek.row(S.Ref.kind(t), S.Row.view(St.st(m), t))>:
  -t1 = St.View.st(m, mm, a, b, cc)
  %Equal.sym(S.View, S.Row.view(St.st(m), t), t1, St.view_is(c, w, m, ok, t, mm, a, b, cc, X, r)) : Looked<c, w, m, sub, sb, d, X, E.Peek.row(S.Ref.kind(t), _)>
  %Equal.sym(Nat, E.Shape.of(S.Ref.kind(t)), KW.Shape.old(U32.to_nat(S.Ref.kind(t))), KW.shape_way(t)) : Looked<c, w, m, sub, sb, d, X, E.Peek{_, S.Ref.kind(t), t1}>
  Looked.row{k, mm, a, b, cc,
    (%ek : {E.Peek{KW.Shape.old(Mg.Knd(t)), S.Ref.kind(t), t1} == E.Peek{KW.Shape.old(_), U.U(_), t1} : E.Peek};
     Equal.cong(U32, E.Peek, x => E.Peek{KW.Shape.old(Mg.Knd(t)), x, t1}, S.Ref.kind(t), U.U(Mg.Knd(t)), Equal.sym(U32, U32.from_nat(U32.to_nat(Te.and.of2(t))), Te.and.of2(t), U321.back(Te.and.of2(t))))),
    nd}

# How many indexes a term needs
# -----------------------------

type Loosed<-m: St.M, -t: U32, -X: Bk.Term> is Data:
  Loosed{l: U32, e: {S.Loose.of(St.st(m), t) == (St.st(m), l) : S.St & U32}, el: {U32.to_nat(l) == Mg.Term.loose(X) : Nat}}

# Kinds
# -----

# a kind whose row has parts is none of these
def rowy_var(k: Nat, rk: K.Yes(Lk.Rowy(k))) -> K.No(U32.is_eq(U.U(k), 23)):
  Tb.yes(~Lk.Rowy, k => K.No(U32.is_eq(U.U(k), 23)), k, rk, m => {==}, ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}))

def rowy_flt(k: Nat, rk: K.Yes(Lk.Rowy(k))) -> K.No(U32.is_eq(U.U(k), 4)):
  Tb.yes(~Lk.Rowy, k => K.No(U32.is_eq(U.U(k), 4)), k, rk, m => {==}, ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}))

def rowy_stays(k: Nat, rk: K.Yes(Lk.Rowy(k))) -> K.No(E.Kind.stays(U.U(k))):
  Tb.yes(~Lk.Rowy, k => K.No(E.Kind.stays(U.U(k))), k, rk, m => {==}, ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}))

# The look of the map of the values
# ---------------------------------

# the variable i, d or more: the value of i - d
def lift_ge(+es: List<&2, Bk.Term>, d: Nat, +i: Nat, +V: Bk.Term, +h: K.No(Nat.is_lt(i, d)), +eV: {Ev.Env.sub(es, Nat.sub(i, d)) == V : Bk.Term}, +tV: Sl.Tight(V)) -> {Ev.Term.lift(es, d, i) == V : Bk.Term}:
  match d:
    case 0n:
      %K.sub.zero(i) : {Ev.Env.sub(es, _) == V : Bk.Term}
      eV
    case 1n++p:
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), False{}, h) : {Ev.Term.lift.at(_, i, Ev.Term.shift(Ev.Env.sub(es, Nat.sub(i, 1n+p)), 1n+p, 0n)) == V : Bk.Term}
      %Equal.sym(Bk.Term, Ev.Env.sub(es, Nat.sub(i, 1n+p)), V, eV) : {Ev.Term.shift(_, 1n+p, 0n) == V : Bk.Term}
      Equal.sym(Bk.Term, V, Ev.Term.shift(V, 1n+p, 0n), (%K.add.zero(0n) : {V == Ev.Term.shift(V, 1n+p, _) : Bk.Term}; Met.closed_shift(V, 0n, 1n+p, 0n, Act.loose_closed(V, 0n, (%Equal.sym(Nat, Mg.Term.loose(V), 0n, tV) : K.Yes(Nat.is_le(_, 0n)); {==})))))

# The way of the values
# ---------------------

# the variable of the index i, d or more
def env_val(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +t: U32, +e: List<&2, U32>, +es: List<&2, Bk.Term>, +d: Nat, +j: Nat, +i: Nat, +h: K.No(Nat.is_lt(i, d)), +ej: {Nat.sub(i, d) == j : Nat},
  +eu: {U32.sub(S.Ref.at(t), U.U(d)) == U.U(j) : U32}, +v: Value<c, w, E.Env.get(e, U.U(j)), es, j>
) -> Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, Bk.Term.Var{i}, E.Peek{1n, 0, S.View{St.st(m), 0, U32.sub(S.Ref.at(t), U.U(d)), 0, 0}}>:
  match v:
    case Value{+V, px, +tv, +eV}:
      +tV = tv
      Looked.val{U.U(j), E.Env.get(e, U.U(j)), V, Equal.cong(U32, E.Peek, x => E.Peek{1n, 0, S.View{St.st(m), 0, x, 0, 0}}, U32.sub(S.Ref.at(t), U.U(d)), U.U(j), eu), {==}, px,
        Pa.shape_low(Pa.Sb.env{es}, d, Bk.Term.Var{i}, V, tV),
        Pa.Good{
          Equal.trans(Bk.Term, Ev.Term.lift(es, d, i), V, Ev.Term.subst(V, Nil{}, d),
            lift_ge(es, d, i, V, h, (%Equal.sym(Nat, Nat.sub(i, d), j, ej) : {Ev.Env.sub(es, _) == V : Bk.Term}; eV), tV),
            TS.subst_nil(V, d)),
          {==}}}

# how many indexes a variable needs
def var_loose(-t: U32, -X: Bk.Term, eX: {X == Te.Var.at(t) : Bk.Term}) -> {Mg.Term.loose(X) == 1n+U32.to_nat(S.Ref.at(t)) : Nat}:
  %eX : {Mg.Term.loose(X) == Mg.Term.loose(_) : Nat}
  {==}

# The way of a variable
# ---------------------

def low_below(+v: U32, +top: U32, +V: Bk.Term, +X: Bk.Term, +R: Bk.Term, h: K.Yes(Mg.Term.below(R, U32.to_nat(top)))) -> K.Yes(Pa.Low(Pa.Sb.pick{v, top, V}, X, R)):
  -t1 = U32.to_nat(top)
  Bo.or.r(Bool.not(U32.is_eq(v, S.Ref.free(top))), Pa.Imp(Mg.Term.below(X, 1n+t1), Mg.Term.below(R, t1)), Bo.or.l(Mg.Term.below(R, t1), Bool.not(Mg.Term.below(X, 1n+t1)), h))

def zeros_len(n: Nat) -> {List.length(&2, Word(8n), Mg.Zeros(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+n:
      %zeros_len(n) : {1n+List.length(&2, Word(8n), Mg.Zeros(n)) == 1n+_ : Nat}
      {==}

# t has no bit 31, so no free variable
def pick_old(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +X: Bk.Term, +V: Bk.Term, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pv: St.Is(c, w, v, V), +tv: Sl.Tight(V), +nd: K.Yes(Mg.is_le.of2(X, d)), nn: K.No(Mg.Ref.is_new(t))) -> Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.stay(St.st(m), t)>:
  stay(c, w, m, ok, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, t, X, pt, nd, low_below(v, top, V, X, X, Fr.below_up(X, 0n, U32.to_nat(top), K.le.of_zero(U32.to_nat(top)), Sto.old(St.Ctx.N(c), Sstore_.names_ok(c, w, m, ok), w, t, X, pt, nn))))

def kind_is(+t: U32, +k: Nat, ek: {Mg.Knd(t) == k : Nat}) -> {S.Ref.kind(t) == U.U(k) : U32}:
  %U321.back(Te.and.of2(t)) : {_ == U.U(k) : U32}
  %ek : {U.U(Mg.Knd(t)) == U.U(_) : U32}
  {==}

def peek_pick(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +X: Bk.Term, +V: Bk.Term, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pv: St.Is(c, w, v, V), +tv: Sl.Tight(V), +nd: K.Yes(Mg.is_le.of2(X, d))) -> Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(E.Peek.pick.way(t, v), St.st(m), t, U.U(d), top)>:
  -t7: Bk.Term = Bk.Term.Ref{Mg.Free.name(S.Ref.at(t))}
  -t6 = Ev.Term.lift(Con{V, Nil{}}, d, d)
  +t5 = Mg.Ref.is_new(t)
  -t4 = Pa.Imp(Mg.Term.below(t7, 1n+U32.to_nat(top)), Mg.Term.below(t7, U32.to_nat(top)))
  -t3 = E.Kind.stays(S.Ref.kind(t))
  -t2: E.Sub = E.Sub.pick{v, top}
  +t1: Pa.Sb = Pa.Sb.pick{v, top, V}
  By.bool.of(U32.is_eq(t, v), b => Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, b, 1n, Bool.pick(Nat, Bool.or(U32.is_lt(t, 2147483648), t3), 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>, +eb => By.bool.of(U32.is_lt(U.U(d), S.LEVELS()), b2 => Looked<c, w, m, t2, t1, d, X, E.Peek.index(b2, St.st(m), U.U(d))>, +eb2 => Looked.stay{m, S.Ref.var(U.U(d)), Bk.Term.Var{d}, {==}, ok, Sl.later_refl(w, m), (%To.nat_u(d, fd) : St.Is(c, w, S.Ref.var(U.U(d)), Bk.Term.Var{_}); Sl.is_var(c, w, U.U(d), eb2)), Pa.Shape{(%Equal.sym(Nat, Nat.add(d, 1n), 1n+Nat.add(d, 0n), K.add.succ(d, 0n)) : K.Yes(Nat.is_le(1n+d, _)); K.le.add(d, 0n)), Pa.keeps_var(d, X, d, K.le.refl(d))}, St.May.yes{Pa.Good{ (%Equal.sym(Bk.Term, X, V, Sl.is_one(c, w, m, ok, v, X, V, (%Q.eq.of(t, v, eb) : St.Is(c, w, _, X); pt), pv)) : {Ev.Term.subst(_, Nil{}, d) == t6 : Bk.Term}; %TS.subst_nil(V, d) : {_ == t6 : Bk.Term}; Equal.sym(Bk.Term, t6, V, lift_ge(Con{V, Nil{}}, d, d, V, Equal.sym(Bool, False{}, Nat.is_lt(d, d), Equal.sym(Bool, Cmp.is_lt(Nat.cmp(d, d)), False{}, A1.lt.self(d))), (%Equal.sym(Nat, Nat.sub(d, d), 0n, A1.sub.same(d)) : {Ev.Env.sub(Con{V, Nil{}}, _) == V : Bk.Term}; {==}), tv))), low_below(v, top, V, X, Bk.Term.Var{d}, {==})}}}, eb2 => halted(c, w, m, t2, t1, d, X, S.RFL(), Bk.Term.Rfl{}, Sl.is_rfl(c, w), Pa.shape_low(t1, d, X, Bk.Term.Rfl{}, {==}), Sl.halt(c, w, m, ok))), eb => (%Equal.sym(Bool, U32.is_lt(t, 2147483648), Bool.not(t5), Bi.old_lt(t)) : Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(_, t3), 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>; {\{Lk.Look.old: _ => +nn => (%Equal.sym(Bool, t5, False{}, nn) : Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(_), t3), 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>; pick_old(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, nn)); \{Lk.Look.var: _ => +nn => _ => _ => _ => (%Equal.sym(Bool, t5, False{}, nn) : Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(_), t3), 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>; pick_old(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, nn)); \{Lk.Look.free: +ek => cl => +nw => eX => (%Equal.sym(Bool, t5, True{}, nw) : Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(_), t3), 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>; %Equal.sym(U32, S.Ref.kind(t), U.U(16n), kind_is(t, 16n, ek)) : Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(False{}, E.Kind.stays(_)), 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>; stay(c, w, m, ok, t2, t1, d, t, X, pt, nd, (%Equal.sym(Bk.Term, X, t7, eX) : K.Yes(Pa.Low(t1, _, _)); {\{False: eb22 => _ => eq2 => {==}; \{True: eb22 => \{True: eq2 => K.ff(K.Yes(t4), (%eb : K.Yes(_); %Bi.free_bits(t, kind_is(t, 16n, ek), Q.eq.of(U32.and(t, 1610612736), 0, cl), nw) : K.Yes(U32.is_eq(_, v)); %Equal.sym(U32, S.Ref.at(t), top, Q.eq.of(S.Ref.at(t), top, eq2)) : K.Yes(U32.is_eq(S.Ref.free(_), v)); Q.eq.sym(v, S.Ref.free(top), True{}, eb22))); \{False: eq2 => (+n3 = U32.to_nat(S.Ref.at(t)); +k2 = U32.to_nat(top); %Equal.sym(Nat, List.length(&2, Word(8n), Mg.Zeros(n3)), n3, zeros_len(n3)) : K.Yes(Pa.Imp(Nat.is_lt(_, 1n+k2), Nat.is_lt(_, k2))); By.bool.of(Nat.is_lt(n3, 1n+k2), l2 => K.Yes(Pa.Imp(l2, Nat.is_lt(n3, k2))), +el => Bo.or.l(Nat.is_lt(n3, k2), Bool.not(True{}), Re.lt_before(n3, k2, el, By.bool(Nat.is_eq(n3, k2), b22 => @+e: {Nat.is_eq(U32.to_nat(S.Ref.at(t)), U32.to_nat(top)) == b22 : Bool} -> K.No(b22), +e => K.ff(K.No(True{}), (%eq2 : K.Yes(_); %Equal.trans(U32, top, U.U(U32.to_nat(top)), S.Ref.at(t), Equal.sym(U32, U.U(U32.to_nat(top)), top, U321.back(top)), (%K.eq.nat(U32.to_nat(S.Ref.at(t)), U32.to_nat(top), e) : {U.U(_) == S.Ref.at(t) : U32}; U321.back(S.Ref.at(t)))) : K.Yes(U32.is_eq(_, top)); Q.eq.same(top))), e => {==})({==}))), el => Pa.imp_no(False{}, Nat.is_lt(n3, k2), {==}))); \{}}}; \{}}} : @b3: Bool -> @+eb22: {U32.is_eq(v, S.Ref.free(top)) == b3 : Bool} -> @q2: Bool -> @+eq2: {U32.is_eq(S.Ref.at(t), top) == q2 : Bool} -> K.Yes(Bool.or(Bool.not(b3), t4))}(U32.is_eq(v, S.Ref.free(top)), {==}, U32.is_eq(S.Ref.at(t), top), {==})))); \{Lk.Look.enu: +ks => ek => _ => eX => (%Equal.sym(U32, S.Ref.kind(t), U.U(20n), kind_is(t, 20n, ek)) : Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(t5), E.Kind.stays(_)), 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>; %Equal.sym(Bool, Bool.or(Bool.not(t5), True{}), True{}, K.or.t(Bool.not(t5))) : Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, _, 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>; stay(c, w, m, ok, t2, t1, d, t, X, pt, nd, (%Equal.sym(Bk.Term, X, Bk.Term.Enu{ks}, eX) : K.Yes(Pa.Low(t1, _, _)); low_below(v, top, V, Bk.Term.Enu{ks}, Bk.Term.Enu{ks}, {==})))); \{Lk.Look.flt: +mm => +a => +b4 => +cc => ek => r => _ => be => By.bool.of(t5, n2 => Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(n2), t3), 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>, +en2 => (%Equal.sym(U32, S.Ref.kind(t), U.U(4n), (%U321.back(Te.and.of2(t)) : {_ == U.U(4n) : U32}; %ek : {U.U(Mg.Knd(t)) == U.U(_) : U32}; {==})) : Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(False{}, E.Kind.stays(_)), 0n, Bool.pick(Nat, U32.is_eq(_, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>; %Equal.sym(S.View, S.Row.view(St.st(m), t), St.View.st(m, mm, a, b4, cc), St.view_is(c, w, m, ok, t, mm, a, b4, cc, X, r)) : Looked<c, w, m, t2, t1, d, X, E.Peek.valued(_, t, top)>; By.bool.of(U32.is_le(a, top), b23 => Looked<c, w, m, t2, t1, d, X, E.Peek.valued.if(b23, St.st(m), t)>, +eb3 => stay(c, w, m, ok, t2, t1, d, t, X, pt, nd, low_below(v, top, V, X, X, Fr.below_up(X, U32.to_nat(a), U32.to_nat(top), Q.le.nat(a, top, eb3), be))), eb3 => halted(c, w, m, t2, t1, d, X, t, X, pt, Pa.shape_same(t1, d, X, nd), Sl.halt(c, w, m, ok)))), en2 => pick_old(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, en2)); \{Lk.Look.row: +k => mm => a => b4 => cc => +ek => +rk => r => nd2 => By.bool.of(t5, n => Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(n), t3), 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>, +en => (%Equal.sym(Bool, t3, False{}, (%Equal.sym(U32, S.Ref.kind(t), U.U(k), kind_is(t, k, ek)) : K.No(E.Kind.stays(_)); rowy_stays(k, rk))) : Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, _, 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>; %Equal.sym(Bool, S.Ref.is(t, S.K.FLT()), False{}, (%rowy_flt(k, rk) : {S.Ref.is(t, S.K.FLT()) == _ : Bool}; Bi.is_kind(t, k, 4, ek))) : Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, _, 2n, 3n))), St.st(m), t, U.U(d), top)>; rowed(c, w, m, ok, t2, t1, d, t, X, k, mm, a, b4, cc, ek, r, nd2)), en => pick_old(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, en)); \{}}}}}}} : @l3: Lk.Look<c, w, t, X> -> Looked<c, w, m, t2, t1, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(t5), t3), 0n, pick.FLT(t))), St.st(m), t, U.U(d), top)>}(Lk.look(c, w, t, X, pt))))

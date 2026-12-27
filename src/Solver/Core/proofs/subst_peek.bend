import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/subst.bend as TS
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../store.bend as S
import ../eval.bend as E
import ./places.bend as Pl
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst_terms.bend as Tm
import ./subst_parts.bend as Pa
import ./subst_bits.bend as Bi
import ./subst_look.bend as Lk
import ./kind_way.bend as KW

# A look of a map at a term
# =========================

def Fits(+d: Nat) -> Data:
  {N.fits(32n, d) == True{} : Bool}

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
    case Nil{} Con{T, more}:
      Empty.absurd(Env(c, w2, Nil{}, Con{T, more}), p)
    case Con{t, rest} Nil{}:
      Empty.absurd(Env(c, w2, Con{t, rest}, Nil{}), p)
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
    case Value{V, px, tv, eV}:
      Value{V, px, tv, eV}

def env_get(-c: St.Ctx, -w: Mg.Rows, e: List<&2, U32>, es: List<&2, Bk.Term>, j: Nat, +fj: Fits(j), h: {Nat.is_lt(j, List.length(&2, Bk.Term, es)) == True{} : Bool}, p: Env(c, w, e, es)) -> Value<c, w, E.Env.get(e, U.U(j)), es, j>:
  match e es j:
    case Nil{} Nil{} +j:
      K.lt.zero(Value<c, w, E.Env.get(Nil{}, U.U(j)), Nil{}, j>, j, h)
    case Nil{} Con{T, more} +j:
      Empty.absurd(Value<c, w, E.Env.get(Nil{}, U.U(j)), Con{T, more}, j>, p)
    case Con{t, rest} Nil{} +j:
      Empty.absurd(Value<c, w, E.Env.get(Con{t, rest}, U.U(j)), Nil{}, j>, p)
    case Con{+t, rest} Con{+T, more} 0n:
      (i, _) = p
      (i, tt) = i
      Value{T, i, tt, {==}}
    case Con{+t, +rest} Con{+T, +more} 1n++j:
      (_, r) = p
      %Equal.sym(Bool, U32.is_zero(U.U(1n+j)), False{}, Bi.zero_u(j, fj)) : Value<c, w, E.Env.get.go(Con{t, rest}, _, U.U(1n+j)), Con{T, more}, 1n+j>
      %Equal.sym(U32, U32.sub(U.U(1n+j), 1), U.U(j), Ix.succ.pred(j)) : Value<c, w, E.Env.get.go(rest, U32.is_zero(_), _), Con{T, more}, 1n+j>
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
  +h: {Nat.is_le(Mg.Term.loose(X), d) == True{} : Bool}, lo: {Pa.Low(sb, X, X) == True{} : Bool}
) -> Looked<c, w, m, sub, sb, d, X, E.Peek.stay(St.st(m), t)>:
  Looked.stay{m, t, X, {==}, ok, Sl.later_refl(w, m), pt, Pa.shape_same(sb, d, X, h), St.May.yes{Pa.good_same(sb, d, X, h, lo)}}

# no step is left: any term
def over(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +X: Bk.Term, e: {U32.is_zero(St.M.left(m)) == True{} : Bool}) -> Looked<c, w, m, sub, sb, d, X, E.Peek.stay(St.st(m), S.RFL())>:
  Looked.stay{m, S.RFL(), Bk.Term.Rfl{}, {==}, ok, Sl.later_refl(w, m), Sl.is_rfl(c, w), Pa.shape_low(sb, d, X, Bk.Term.Rfl{}, {==}), St.May.dead{e}}

def halted(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +X: Bk.Term, +a: U32, +R: Bk.Term, pr: St.Is(c, w, a, R), sh: Pa.Shape<sb, d, X, R>, h: Sl.Halted<c, w, m, S.St.halt(St.st(m))>) -> Looked<c, w, m, sub, sb, d, X, E.Peek.stay(S.St.halt(St.st(m)), a)>:
  match h:
    case Sl.Halted{+m2, e, ok, la, o}:
      Looked.stay{m2, a, R, Equal.cong(S.St, E.Peek, s => E.Peek.stay(s, a), S.St.halt(St.st(m)), St.st(m2), e), ok, la, pr, sh, St.May.dead{o}}

# the row of t
def rowed(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -sub: E.Sub, -sb: Pa.Sb, -d: Nat, +t: U32, -X: Bk.Term, +k: Nat, +mm: U32, +a: U32, +b: U32, +cc: U32,
  ek: {Mg.Knd(t) == k : Nat}, r: Mg.Rowed<w, t, mm, a, b, cc, X>, nd: Lk.Node<c, w, k, mm, a, b, cc, X>
) -> Looked<c, w, m, sub, sb, d, X, E.Peek.row(S.Ref.kind(t), S.Row.view(St.st(m), t))>:
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, t, mm, a, b, cc, X, r)) : Looked<c, w, m, sub, sb, d, X, E.Peek.row(S.Ref.kind(t), _)>
  %Equal.sym(Nat, E.Shape.of(S.Ref.kind(t)), KW.Shape.old(U32.to_nat(S.Ref.kind(t))), KW.shape_way(t)) : Looked<c, w, m, sub, sb, d, X, E.Peek{_, S.Ref.kind(t), S.View{St.st(m), mm, a, b, cc}}>
  Looked.row{k, mm, a, b, cc,
    (%ek : {E.Peek{KW.Shape.old(Mg.Knd(t)), S.Ref.kind(t), S.View{St.st(m), mm, a, b, cc}} == E.Peek{KW.Shape.old(_), U.U(_), S.View{St.st(m), mm, a, b, cc}} : E.Peek};
     Equal.cong(U32, E.Peek, x => E.Peek{KW.Shape.old(Mg.Knd(t)), x, S.View{St.st(m), mm, a, b, cc}}, S.Ref.kind(t), U.U(Mg.Knd(t)), Bi.kind_u(t))),
    nd}

# How many indexes a term needs
# -----------------------------

type Loosed<-m: St.M, -t: U32, -X: Bk.Term> is Data:
  Loosed{l: U32, e: {S.Loose.of(St.st(m), t) == (St.st(m), l) : S.St & U32}, el: {U32.to_nat(l) == Mg.Term.loose(X) : Nat}}

def min_pick(b: Bool, -x: U32, h: {U32.is_lt(Bool.pick(U32, b, x, 3), 3) == True{} : Bool}) -> {Bool.pick(U32, b, x, 3) == x : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      Tm.no({3 == x : U32}, h)

def min_lt(x: U32, h: {U32.is_lt(U32.min(x, 3), 3) == True{} : Bool}) -> {U32.min(x, 3) == x : U32}:
  match x:
    case U32{+x}:
      min_pick(U32.is_lt(U32{x}, 3), U32{x}, h)

def loose_go(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, +X: Bk.Term, +mm: U32, -a: U32, -b: U32, -cc: U32, +r: Mg.Rowed<w, t, mm, a, b, cc, X>, b1: Bool, +e1: {U32.is_lt(S.Ref.loose(t), 3) == b1 : Bool}, +e2: {S.Ref.is(t, S.K.VAR()) == False{} : Bool}, +lm: {S.Ref.loose(t) == U32.min(S.Mask.loose(mm), 3) : U32}, +cl: {U32.to_nat(S.Mask.loose(mm)) == Mg.Term.loose(X) : Nat}) -> Loosed<m, t, X>:
  match b1:
    case True{}:
      Loosed{S.Ref.loose(t),
        (%Equal.sym(Bool, U32.is_lt(S.Ref.loose(t), 3), True{}, e1) : {S.Loose.go(Bool.pick(Nat, _, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n)), St.st(m), t) == (St.st(m), S.Ref.loose(t)) : S.St & U32};
         {==}),
        (%Equal.sym(U32, S.Ref.loose(t), S.Mask.loose(mm), Equal.trans(U32, S.Ref.loose(t), U32.min(S.Mask.loose(mm), 3), S.Mask.loose(mm), lm, min_lt(S.Mask.loose(mm), (%lm : {U32.is_lt(_, 3) == True{} : Bool}; e1)))) : {U32.to_nat(_) == Mg.Term.loose(X) : Nat};
         cl)}
    case False{}:
      Loosed{S.Mask.loose(mm),
        (%Equal.sym(Bool, U32.is_lt(S.Ref.loose(t), 3), False{}, e1) : {S.Loose.go(Bool.pick(Nat, _, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n)), St.st(m), t) == (St.st(m), S.Mask.loose(mm)) : S.St & U32};
         %Equal.sym(Bool, S.Ref.is(t, S.K.VAR()), False{}, e2) : {S.Loose.go(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, _, 1n, 2n)), St.st(m), t) == (St.st(m), S.Mask.loose(mm)) : S.St & U32};
         %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, t, mm, a, b, cc, X, r)) : {S.Loose.row(_) == (St.st(m), S.Mask.loose(mm)) : S.St & U32};
         {==}),
        cl}

def loose_row(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, +X: Bk.Term, +mm: U32, -a: U32, -b: U32, -cc: U32, +r: Mg.Rowed<w, t, mm, a, b, cc, X>, e2: {S.Ref.is(t, S.K.VAR()) == False{} : Bool}) -> Loosed<m, t, X>:
  match r:
    case Mg.Rowed{+in, +km, +lm, +cl, +nf}:
      loose_go(c, w, m, ok, t, X, mm, a, b, cc, Mg.Rowed{in, km, lm, cl, nf}, U32.is_lt(S.Ref.loose(t), 3), {==}, e2, lm, cl)

# Kinds
# -----

# a kind whose row has parts is none of these
def rowy_var(k: Nat, rk: {Lk.Rowy(k) == True{} : Bool}) -> {U32.is_eq(U.U(k), 23) == False{} : Bool}:
  match k:
    case 0n:
      Tm.no({U32.is_eq(U.U(0n), 23) == False{} : Bool}, rk)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      Tm.no({U32.is_eq(U.U(3n), 23) == False{} : Bool}, rk)
    case 4n:
      Tm.no({U32.is_eq(U.U(4n), 23) == False{} : Bool}, rk)
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      Tm.no({U32.is_eq(U.U(12n), 23) == False{} : Bool}, rk)
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      Tm.no({U32.is_eq(U.U(15n), 23) == False{} : Bool}, rk)
    case 16n:
      Tm.no({U32.is_eq(U.U(16n), 23) == False{} : Bool}, rk)
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      Tm.no({U32.is_eq(U.U(20n), 23) == False{} : Bool}, rk)
    case 21n:
      {==}
    case 22n:
      Tm.no({U32.is_eq(U.U(22n), 23) == False{} : Bool}, rk)
    case 23n:
      Tm.no({U32.is_eq(U.U(23n), 23) == False{} : Bool}, rk)
    case 24n+j:
      Tm.no({U32.is_eq(U.U(24n+j), 23) == False{} : Bool}, rk)

def rowy_flt(k: Nat, rk: {Lk.Rowy(k) == True{} : Bool}) -> {U32.is_eq(U.U(k), 4) == False{} : Bool}:
  match k:
    case 0n:
      Tm.no({U32.is_eq(U.U(0n), 4) == False{} : Bool}, rk)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      Tm.no({U32.is_eq(U.U(3n), 4) == False{} : Bool}, rk)
    case 4n:
      Tm.no({U32.is_eq(U.U(4n), 4) == False{} : Bool}, rk)
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      Tm.no({U32.is_eq(U.U(12n), 4) == False{} : Bool}, rk)
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      Tm.no({U32.is_eq(U.U(15n), 4) == False{} : Bool}, rk)
    case 16n:
      Tm.no({U32.is_eq(U.U(16n), 4) == False{} : Bool}, rk)
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      Tm.no({U32.is_eq(U.U(20n), 4) == False{} : Bool}, rk)
    case 21n:
      {==}
    case 22n:
      Tm.no({U32.is_eq(U.U(22n), 4) == False{} : Bool}, rk)
    case 23n:
      Tm.no({U32.is_eq(U.U(23n), 4) == False{} : Bool}, rk)
    case 24n+j:
      Tm.no({U32.is_eq(U.U(24n+j), 4) == False{} : Bool}, rk)

def rowy_stays(k: Nat, rk: {Lk.Rowy(k) == True{} : Bool}) -> {E.Kind.stays(U.U(k)) == False{} : Bool}:
  match k:
    case 0n:
      Tm.no({E.Kind.stays(U.U(0n)) == False{} : Bool}, rk)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      Tm.no({E.Kind.stays(U.U(3n)) == False{} : Bool}, rk)
    case 4n:
      Tm.no({E.Kind.stays(U.U(4n)) == False{} : Bool}, rk)
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      Tm.no({E.Kind.stays(U.U(12n)) == False{} : Bool}, rk)
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      Tm.no({E.Kind.stays(U.U(15n)) == False{} : Bool}, rk)
    case 16n:
      Tm.no({E.Kind.stays(U.U(16n)) == False{} : Bool}, rk)
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      Tm.no({E.Kind.stays(U.U(20n)) == False{} : Bool}, rk)
    case 21n:
      {==}
    case 22n:
      Tm.no({E.Kind.stays(U.U(22n)) == False{} : Bool}, rk)
    case 23n:
      Tm.no({E.Kind.stays(U.U(23n)) == False{} : Bool}, rk)
    case 24n+j:
      Tm.no({E.Kind.stays(U.U(24n+j)) == False{} : Bool}, rk)


# The look of the map of the values
# ---------------------------------

# the variable i, d or more: the value of i - d
def lift_ge(+es: List<&2, Bk.Term>, d: Nat, +i: Nat, +V: Bk.Term, +h: {Nat.is_lt(i, d) == False{} : Bool}, +eV: {Ev.Env.sub(es, Nat.sub(i, d)) == V : Bk.Term}, +tV: Sl.Tight(V)) -> {Ev.Term.lift(es, d, i) == V : Bk.Term}:
  match d:
    case 0n:
      %K.sub.zero(i) : {Ev.Env.sub(es, _) == V : Bk.Term}
      eV
    case 1n++p:
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), False{}, h) : {Ev.Term.lift.at(_, i, Ev.Term.shift(Ev.Env.sub(es, Nat.sub(i, 1n+p)), 1n+p, 0n)) == V : Bk.Term}
      %Equal.sym(Bk.Term, Ev.Env.sub(es, Nat.sub(i, 1n+p)), V, eV) : {Ev.Term.shift(_, 1n+p, 0n) == V : Bk.Term}
      Equal.sym(Bk.Term, V, Ev.Term.shift(V, 1n+p, 0n), Tm.shift_low(V, 1n+p, 0n, (%Equal.sym(Nat, Mg.Term.loose(V), 0n, tV) : {Nat.is_le(_, 0n) == True{} : Bool}; {==})))

# The way of the values
# ---------------------

# the variable of the index i, d or more
def env_val(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +t: U32, +e: List<&2, U32>, +es: List<&2, Bk.Term>, +d: Nat, +j: Nat, +i: Nat, +h: {Nat.is_lt(i, d) == False{} : Bool}, +ej: {Nat.sub(i, d) == j : Nat},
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

def add_lt(d: Nat, -j: Nat, -n: Nat, h: {Nat.is_lt(Nat.add(d, j), Nat.add(d, n)) == True{} : Bool}) -> {Nat.is_lt(j, n) == True{} : Bool}:
  match d:
    case 0n:
      h
    case 1n+d:
      add_lt(d, j, n, h)

def lt_nat_u(+x: U32, +d: Nat, fd: Fits(d)) -> {U32.is_lt(x, U.U(d)) == Nat.is_lt(U32.to_nat(x), d) : Bool}:
  %Bi.u_of(x) : {U32.is_lt(_, U.U(d)) == Nat.is_lt(U32.to_nat(x), d) : Bool}
  Pl.lt_u(U32.to_nat(x), d, A.fits.u32(x), fd)

def at_less(+x: U32, +d: Nat, h: {Nat.is_le(d, U32.to_nat(x)) == True{} : Bool}) -> {U32.sub(x, U.U(d)) == U.U(Nat.sub(U32.to_nat(x), d)) : U32}:
  %Bi.u_of(x) : {U32.sub(_, U.U(d)) == U.U(Nat.sub(U32.to_nat(x), d)) : U32}
  U.sub(U32.to_nat(x), d, h)

def rest_fits(+x: U32, +d: Nat, h: {Nat.is_le(d, U32.to_nat(x)) == True{} : Bool}) -> Fits(Nat.sub(U32.to_nat(x), d)):
  N.fits.part(d, 32n, Nat.sub(U32.to_nat(x), d), (%Equal.sym(Nat, Nat.add(d, Nat.sub(U32.to_nat(x), d)), U32.to_nat(x), K.le.sub(d, U32.to_nat(x), h)) : {N.fits(32n, _) == True{} : Bool}; A.fits.u32(x)))

def rest_lt(+i: Nat, +d: Nat, +n: Nat, h: {Nat.is_le(d, i) == True{} : Bool}, g: {Nat.is_le(1n+i, Nat.add(d, n)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(i, d), n) == True{} : Bool}:
  add_lt(d, Nat.sub(i, d), n, (%Equal.sym(Nat, Nat.add(d, Nat.sub(i, d)), i, K.le.sub(d, i, h)) : {Nat.is_lt(_, Nat.add(d, n)) == True{} : Bool}; K.le.lt(i, Nat.add(d, n), g)))

# the variable of the index at(t)
def env_var(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +e: List<&2, U32>, +X: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pe: Env(c, w, e, es), +nd: Pa.Needs(X, d, List.length(&2, Bk.Term, es)), +ln: {Mg.Term.loose(X) == 1n+U32.to_nat(S.Ref.at(t)) : Nat}, +eX: {X == Bk.Term.Var{U32.to_nat(S.Ref.at(t))} : Bk.Term},
  b: Bool, +el: {Nat.is_lt(U32.to_nat(S.Ref.at(t)), d) == b : Bool}
) -> Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, True{}, Bool.pick(Nat, b, 0n, 1n), Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n))), St.st(m), t, U.U(d))>:
  match b:
    case True{}:
      stay(c, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, d, t, X, pt, (%Equal.sym(Nat, Mg.Term.loose(X), 1n+U32.to_nat(S.Ref.at(t)), ln) : {Nat.is_le(_, d) == True{} : Bool}; K.lt.le(U32.to_nat(S.Ref.at(t)), d, el)), {==})
    case False{}:
      +i = U32.to_nat(S.Ref.at(t))
      +le = K.lt.not(i, d, el)
      %Equal.sym(Bk.Term, X, Bk.Term.Var{i}, eX) : Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, _, E.Peek{1n, 0, S.View{St.st(m), 0, U32.sub(S.Ref.at(t), U.U(d)), 0, 0}}>
      env_val(c, w, m, t, e, es, d, Nat.sub(i, d), i, el, {==}, at_less(S.Ref.at(t), d, le),
        env_get(c, w, e, es, Nat.sub(i, d), rest_fits(S.Ref.at(t), d, le),
          rest_lt(i, d, List.length(&2, Bk.Term, es), le, (%ln : {Nat.is_le(_, Nat.add(d, List.length(&2, Bk.Term, es))) == True{} : Bool}; nd)), pe))

# a term with a row: way 2, and way 3 when it needs more than d
def env_row.if(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +e: List<&2, U32>, +X: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pe: Env(c, w, e, es), +nd: Pa.Needs(X, d, List.length(&2, Bk.Term, es)), +k: Nat, +mm: U32, +a: U32, +b: U32, +cc: U32, +ek: {Mg.Knd(t) == k : Nat}, +r: Mg.Rowed<w, t, mm, a, b, cc, X>, +nd2: Lk.Node<c, w, k, mm, a, b, cc, X>,
  +l: U32, +el: {U32.to_nat(l) == Mg.Term.loose(X) : Nat}, z: Bool, +ez: {U32.is_le(l, U.U(d)) == z : Bool}
) -> Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env.if(z, St.st(m), t, U.U(d))>:
  match z:
    case True{}:
      stay(c, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, d, t, X, pt,
        (%el : {Nat.is_le(_, d) == True{} : Bool}; %Bi.nat_u(d, fd) : {Nat.is_le(U32.to_nat(l), _) == True{} : Bool}; Q.le.nat(l, U.U(d), ez)), {==})
    case False{}:
      rowed(c, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, d, t, X, k, mm, a, b, cc, ek, r, nd2)

def env_row.at(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +e: List<&2, U32>, +X: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pe: Env(c, w, e, es), +nd: Pa.Needs(X, d, List.length(&2, Bk.Term, es)), +k: Nat, +mm: U32, +a: U32, +b: U32, +cc: U32, +ek: {Mg.Knd(t) == k : Nat}, +r: Mg.Rowed<w, t, mm, a, b, cc, X>, +nd2: Lk.Node<c, w, k, mm, a, b, cc, X>,
  l: Loosed<m, t, X>
) -> Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env.at(S.Loose.of(St.st(m), t), t, U.U(d))>:
  match l:
    case Loosed{+l, e1, el}:
      %Equal.sym(S.St & U32, S.Loose.of(St.st(m), t), (St.st(m), l), e1) : Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env.at(_, t, U.U(d))>
      env_row.if(c, w, m, ok, t, e, X, es, d, fd, pt, pe, nd, k, mm, a, b, cc, ek, r, nd2, l, el, U32.is_le(l, U.U(d)), {==})

def env_row(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +e: List<&2, U32>, +X: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pe: Env(c, w, e, es), +nd: Pa.Needs(X, d, List.length(&2, Bk.Term, es)), +k: Nat, +mm: U32, +a: U32, +b: U32, +cc: U32, +ek: {Mg.Knd(t) == k : Nat}, +r: Mg.Rowed<w, t, mm, a, b, cc, X>, +nd2: Lk.Node<c, w, k, mm, a, b, cc, X>,
  +e2: {S.Ref.is(t, S.K.VAR()) == False{} : Bool}, z: Bool
) -> Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, False{}, Bool.pick(Nat, U32.is_lt(S.Ref.at(t), U.U(d)), 0n, 1n), Bool.pick(Nat, z, 2n, 3n))), St.st(m), t, U.U(d))>:
  match z:
    case True{}:
      rowed(c, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, d, t, X, k, mm, a, b, cc, ek, r, nd2)
    case False{}:
      env_row.at(c, w, m, ok, t, e, X, es, d, fd, pt, pe, nd, k, mm, a, b, cc, ek, r, nd2, loose_row(c, w, m, ok, t, X, mm, a, b, cc, r, e2))

# how many indexes a variable needs
def var_loose(-t: U32, -X: Bk.Term, eX: {X == Bk.Term.Var{U32.to_nat(S.Ref.at(t))} : Bk.Term}) -> {Mg.Term.loose(X) == 1n+U32.to_nat(S.Ref.at(t)) : Nat}:
  Equal.cong(Bk.Term, Nat, x => Mg.Term.loose(x), X, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}, eX)

def env_open(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +e: List<&2, U32>, +X: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pe: Env(c, w, e, es), +nd: Pa.Needs(X, d, List.length(&2, Bk.Term, es)), +ne: {S.Ref.is_closed(t) == False{} : Bool}, l: Lk.Look<c, w, t, X>) -> Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), Bool.pick(Nat, U32.is_lt(S.Ref.at(t), U.U(d)), 0n, 1n), Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n))), St.st(m), t, U.U(d))>:
  match l:
    case Lk.Look.old{cl, nn}:
      Tm.no(Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), Bool.pick(Nat, U32.is_lt(S.Ref.at(t), U.U(d)), 0n, 1n), Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n))), St.st(m), t, U.U(d))>, (%ne : {_ == True{} : Bool}; cl))
    case Lk.Look.free{ek, cl, nw, eX}:
      Tm.no(Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), Bool.pick(Nat, U32.is_lt(S.Ref.at(t), U.U(d)), 0n, 1n), Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n))), St.st(m), t, U.U(d))>, (%ne : {_ == True{} : Bool}; cl))
    case Lk.Look.enu{ks, ek, cl, eX}:
      Tm.no(Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), Bool.pick(Nat, U32.is_lt(S.Ref.at(t), U.U(d)), 0n, 1n), Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n))), St.st(m), t, U.U(d))>, (%ne : {_ == True{} : Bool}; cl))
    case Lk.Look.flt{mm, a, b, cc, ek, r, tX, be}:
      Tm.no(Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), Bool.pick(Nat, U32.is_lt(S.Ref.at(t), U.U(d)), 0n, 1n), Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n))), St.st(m), t, U.U(d))>, (%ne : {_ == True{} : Bool}; Sl.tight_is(c, w, t, X, pt, tX)))
    case Lk.Look.var{ek, nn, lo, lt, +eX}:
      %Equal.sym(Bool, S.Ref.is(t, S.K.VAR()), True{}, Bi.is_kind(t, 23n, 23, ek)) : Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, _, Bool.pick(Nat, U32.is_lt(S.Ref.at(t), U.U(d)), 0n, 1n), Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n))), St.st(m), t, U.U(d))>
      %Equal.sym(Bool, U32.is_lt(S.Ref.at(t), U.U(d)), Nat.is_lt(U32.to_nat(S.Ref.at(t)), d), lt_nat_u(S.Ref.at(t), d, fd)) : Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, True{}, Bool.pick(Nat, _, 0n, 1n), Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n))), St.st(m), t, U.U(d))>
      env_var(c, w, m, ok, t, e, X, es, d, fd, pt, pe, nd, var_loose(t, X, eX), eX, Nat.is_lt(U32.to_nat(S.Ref.at(t)), d), {==})
    case Lk.Look.row{+k, +mm, +a, +b, +cc, +ek, +rk, +r, +nd2}:
      +e2 = Equal.trans(Bool, S.Ref.is(t, S.K.VAR()), U32.is_eq(U.U(k), 23), False{}, Bi.is_kind(t, k, 23, ek), rowy_var(k, rk))
      %Equal.sym(Bool, S.Ref.is(t, S.K.VAR()), False{}, e2) : Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, _, Bool.pick(Nat, U32.is_lt(S.Ref.at(t), U.U(d)), 0n, 1n), Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n))), St.st(m), t, U.U(d))>
      env_row(c, w, m, ok, t, e, X, es, d, fd, pt, pe, nd, k, mm, a, b, cc, ek, r, nd2, e2, U32.is_zero(U.U(d)))

def env_way(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +e: List<&2, U32>, +X: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pe: Env(c, w, e, es), +nd: Pa.Needs(X, d, List.length(&2, Bk.Term, es)), z: Bool, +ez: {S.Ref.is_closed(t) == z : Bool}, l: Lk.Look<c, w, t, X>) -> Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, z, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), Bool.pick(Nat, U32.is_lt(S.Ref.at(t), U.U(d)), 0n, 1n), Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n))), St.st(m), t, U.U(d))>:
  match z:
    case True{}:
      stay(c, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, d, t, X, pt, (%Equal.sym(Nat, Mg.Term.loose(X), 0n, Sl.is_tight(c, w, t, X, pt, ez)) : {Nat.is_le(_, d) == True{} : Bool}; K.le.of_zero(d)), {==})
    case False{}:
      env_open(c, w, m, ok, t, e, X, es, d, fd, pt, pe, nd, ez, l)

def peek_env(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +e: List<&2, U32>, +X: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pe: Env(c, w, e, es), +nd: Pa.Needs(X, d, List.length(&2, Bk.Term, es))) -> Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(E.Peek.env.way(t, U.U(d)), St.st(m), t, U.U(d))>:
  env_way(c, w, m, ok, t, e, X, es, d, fd, pt, pe, nd, S.Ref.is_closed(t), {==}, Lk.look(c, w, t, X, pt))

# The way of a variable
# ---------------------

def low_below(+v: U32, +top: U32, +V: Bk.Term, +X: Bk.Term, +R: Bk.Term, h: {Mg.Term.below(R, U32.to_nat(top)) == True{} : Bool}) -> {Pa.Low(Pa.Sb.pick{v, top, V}, X, R) == True{} : Bool}:
  Pa.or_yes(Bool.not(U32.is_eq(v, S.Ref.free(top))), Pa.Imp(Mg.Term.below(X, 1n+U32.to_nat(top)), Mg.Term.below(R, U32.to_nat(top))),
    Pa.imp_yes(Mg.Term.below(X, 1n+U32.to_nat(top)), Mg.Term.below(R, U32.to_nat(top)), h))

def names_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.NamesOk<St.Ctx.N(c)>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      no

def low_old(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +V: Bk.Term, +X: Bk.Term, pt: St.Is(c, w, t, X), nn: {Mg.Ref.is_new(t) == False{} : Bool}) -> {Pa.Low(Pa.Sb.pick{v, top, V}, X, X) == True{} : Bool}:
  low_below(v, top, V, X, X, Tm.below_up(X, 0n, U32.to_nat(top), K.le.of_zero(U32.to_nat(top)), Sl.is_old(c, w, names_ok(c, w, m, ok), t, X, pt, nn)))

def zeros_len(n: Nat) -> {List.length(&2, Word(8n), Mg.Zeros(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+n:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Word(8n), Mg.Zeros(n)), n, zeros_len(n))

# a free variable that is not v has a lower level than top, when v is that of top
def low_level(+n: Nat, +k: Nat, e: {Nat.is_eq(n, k) == False{} : Bool}, l: Bool, +el: {Nat.is_lt(n, 1n+k) == l : Bool}) -> {Pa.Imp(l, Nat.is_lt(n, k)) == True{} : Bool}:
  match l:
    case True{}:
      Pa.imp_yes(True{}, Nat.is_lt(n, k), Pa.lt_split(n, k, el, e))
    case False{}:
      Pa.imp_no(False{}, Nat.is_lt(n, k), {==})

def eq_nat_no(b: Bool, +x: U32, +y: U32, +e: {Nat.is_eq(U32.to_nat(x), U32.to_nat(y)) == b : Bool}, ne: {U32.is_eq(x, y) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Tm.no({True{} == False{} : Bool},
        (%ne : {_ == True{} : Bool};
         %Equal.trans(U32, y, U.U(U32.to_nat(y)), x, Equal.sym(U32, U.U(U32.to_nat(y)), y, Bi.u_of(y)), (%K.eq.nat(U32.to_nat(x), U32.to_nat(y), e) : {U.U(_) == x : U32}; Bi.u_of(x))) : {U32.is_eq(_, y) == True{} : Bool};
         Q.eq.same(y)))

def low_free(+t: U32, +v: U32, +top: U32, +V: Bk.Term, +ne: {U32.is_eq(t, v) == False{} : Bool}, +hk: {S.Ref.kind(t) == 16 : U32}, +hc: {U32.and(t, 1610612736) == 0 : U32}, +hn: {Mg.Ref.is_new(t) == True{} : Bool},
  b: Bool, +eb: {U32.is_eq(v, S.Ref.free(top)) == b : Bool}, q: Bool, +eq: {U32.is_eq(S.Ref.at(t), top) == q : Bool}
) -> {Bool.or(Bool.not(b), Pa.Imp(Mg.Term.below(Bk.Term.Ref{Mg.Free.name(S.Ref.at(t))}, 1n+U32.to_nat(top)), Mg.Term.below(Bk.Term.Ref{Mg.Free.name(S.Ref.at(t))}, U32.to_nat(top)))) == True{} : Bool}:
  match b q:
    case False{} _:
      {==}
    case True{} True{}:
      Tm.no({Pa.Imp(Mg.Term.below(Bk.Term.Ref{Mg.Free.name(S.Ref.at(t))}, 1n+U32.to_nat(top)), Mg.Term.below(Bk.Term.Ref{Mg.Free.name(S.Ref.at(t))}, U32.to_nat(top))) == True{} : Bool},
        (%ne : {_ == True{} : Bool};
         %Bi.free_bits(t, hk, hc, hn) : {U32.is_eq(_, v) == True{} : Bool};
         %Equal.sym(U32, S.Ref.at(t), top, Q.eq.of(S.Ref.at(t), top, eq)) : {U32.is_eq(S.Ref.free(_), v) == True{} : Bool};
         Q.eq.sym(v, S.Ref.free(top), True{}, eb)))
    case True{} False{}:
      +n = U32.to_nat(S.Ref.at(t))
      +k = U32.to_nat(top)
      %Equal.sym(Nat, List.length(&2, Word(8n), Mg.Zeros(n)), n, zeros_len(n)) : {Pa.Imp(Nat.is_lt(_, 1n+k), Nat.is_lt(_, k)) == True{} : Bool}
      low_level(n, k, eq_nat_no(Nat.is_eq(n, k), S.Ref.at(t), top, {==}, eq), Nat.is_lt(n, 1n+k), {==})

def self_less(d: Nat) -> {Nat.sub(d, d) == 0n : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+d:
      self_less(d)

# v itself: the index d
def pick_here(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +v: U32, +top: U32, +X: Bk.Term, +V: Bk.Term, +d: Nat, +fd: Fits(d), +eX: {X == V : Bk.Term}, +tv: Sl.Tight(V), b: Bool, +eb: {U32.is_lt(U.U(d), S.LEVELS()) == b : Bool}
) -> Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.index(b, St.st(m), U.U(d))>:
  match b:
    case True{}:
      Looked.stay{m, S.Ref.var(U.U(d)), Bk.Term.Var{d}, {==}, ok, Sl.later_refl(w, m),
        (%Bi.nat_u(d, fd) : St.Is(c, w, S.Ref.var(U.U(d)), Bk.Term.Var{_}); Sl.is_var(c, w, U.U(d), eb)),
        Pa.Shape{(%Equal.sym(Nat, Nat.add(d, 1n), 1n+Nat.add(d, 0n), K.add.succ(d, 0n)) : {Nat.is_le(1n+d, _) == True{} : Bool}; K.le.add(d, 0n)), Pa.keeps_var(d, X, d, K.le.refl(d))},
        St.May.yes{Pa.Good{
          (%Equal.sym(Bk.Term, X, V, eX) : {Ev.Term.subst(_, Nil{}, d) == Ev.Term.lift(Con{V, Nil{}}, d, d) : Bk.Term};
           %TS.subst_nil(V, d) : {_ == Ev.Term.lift(Con{V, Nil{}}, d, d) : Bk.Term};
           Equal.sym(Bk.Term, Ev.Term.lift(Con{V, Nil{}}, d, d), V, lift_ge(Con{V, Nil{}}, d, d, V, Equal.sym(Bool, False{}, Nat.is_lt(d, d), TS.not_lt_self(d)), (%Equal.sym(Nat, Nat.sub(d, d), 0n, self_less(d)) : {Ev.Env.sub(Con{V, Nil{}}, _) == V : Bk.Term}; {==}), tv))),
          low_below(v, top, V, X, Bk.Term.Var{d}, {==})}}}
    case False{}:
      halted(c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, S.RFL(), Bk.Term.Rfl{}, Sl.is_rfl(c, w), Pa.shape_low(Pa.Sb.pick{v, top, V}, d, X, Bk.Term.Rfl{}, {==}), Sl.halt(c, w, m, ok))

# a variable with a value
def pick_flt(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +X: Bk.Term, +V: Bk.Term, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pv: St.Is(c, w, v, V), +tv: Sl.Tight(V), +nd: {Nat.is_le(Mg.Term.loose(X), d) == True{} : Bool}, +a: U32, +be: {Mg.Term.below(X, U32.to_nat(a)) == True{} : Bool}, b: Bool, +eb: {U32.is_le(a, top) == b : Bool}) -> Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.valued.if(b, St.st(m), t)>:
  match b:
    case True{}:
      stay(c, w, m, ok, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, t, X, pt, nd, low_below(v, top, V, X, X, Tm.below_up(X, U32.to_nat(a), U32.to_nat(top), Q.le.nat(a, top, eb), be)))
    case False{}:
      halted(c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, t, X, pt, Pa.shape_same(Pa.Sb.pick{v, top, V}, d, X, nd), Sl.halt(c, w, m, ok))

# t has no bit 31, so no free variable
def pick_old(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +X: Bk.Term, +V: Bk.Term, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pv: St.Is(c, w, v, V), +tv: Sl.Tight(V), +nd: {Nat.is_le(Mg.Term.loose(X), d) == True{} : Bool}, nn: {Mg.Ref.is_new(t) == False{} : Bool}) -> Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.stay(St.st(m), t)>:
  stay(c, w, m, ok, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, t, X, pt, nd, low_old(c, w, m, ok, t, v, top, V, X, pt, nn))

def pick_row(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +X: Bk.Term, +V: Bk.Term, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pv: St.Is(c, w, v, V), +tv: Sl.Tight(V), +nd: {Nat.is_le(Mg.Term.loose(X), d) == True{} : Bool}, +k: Nat, +mm: U32, +a: U32, +b: U32, +cc: U32, +ek: {Mg.Knd(t) == k : Nat}, +r: Mg.Rowed<w, t, mm, a, b, cc, X>, +nd2: Lk.Node<c, w, k, mm, a, b, cc, X>,
  +es: {E.Kind.stays(S.Ref.kind(t)) == False{} : Bool}, +ef: {S.Ref.is(t, S.K.FLT()) == False{} : Bool}, n: Bool, +en: {Mg.Ref.is_new(t) == n : Bool}
) -> Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(n), E.Kind.stays(S.Ref.kind(t))), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>:
  match n:
    case True{}:
      %Equal.sym(Bool, E.Kind.stays(S.Ref.kind(t)), False{}, es) : Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, _, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>
      %Equal.sym(Bool, S.Ref.is(t, S.K.FLT()), False{}, ef) : Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, _, 2n, 3n))), St.st(m), t, U.U(d), top)>
      rowed(c, w, m, ok, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, t, X, k, mm, a, b, cc, ek, r, nd2)
    case False{}:
      pick_old(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, en)

def pick_valued(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +X: Bk.Term, +V: Bk.Term, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pv: St.Is(c, w, v, V), +tv: Sl.Tight(V), +nd: {Nat.is_le(Mg.Term.loose(X), d) == True{} : Bool}, +mm: U32, +a: U32, +b: U32, +cc: U32, +ek: {Mg.Knd(t) == 4n : Nat}, +r: Mg.Rowed<w, t, mm, a, b, cc, X>, +be: {Mg.Term.below(X, U32.to_nat(a)) == True{} : Bool}, n: Bool, +en: {Mg.Ref.is_new(t) == n : Bool}
) -> Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(n), E.Kind.stays(S.Ref.kind(t))), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>:
  match n:
    case True{}:
      %Equal.sym(U32, S.Ref.kind(t), U.U(4n), Equal.trans(U32, S.Ref.kind(t), U.U(Mg.Knd(t)), U.U(4n), Bi.kind_u(t), Equal.cong(Nat, U32, x => U.U(x), Mg.Knd(t), 4n, ek))) : Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(False{}, E.Kind.stays(_)), 0n, Bool.pick(Nat, U32.is_eq(_, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, t, mm, a, b, cc, X, r)) : Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.valued(_, t, top)>
      pick_flt(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, a, be, U32.is_le(a, top), {==})
    case False{}:
      pick_old(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, en)

def kind_is(+t: U32, +k: Nat, ek: {Mg.Knd(t) == k : Nat}) -> {S.Ref.kind(t) == U.U(k) : U32}:
  Equal.trans(U32, S.Ref.kind(t), U.U(Mg.Knd(t)), U.U(k), Bi.kind_u(t), Equal.cong(Nat, U32, x => U.U(x), Mg.Knd(t), k, ek))

def pick_look(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +X: Bk.Term, +V: Bk.Term, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pv: St.Is(c, w, v, V), +tv: Sl.Tight(V), +nd: {Nat.is_le(Mg.Term.loose(X), d) == True{} : Bool}, +ne: {U32.is_eq(t, v) == False{} : Bool}, l: Lk.Look<c, w, t, X>) -> Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(Mg.Ref.is_new(t)), E.Kind.stays(S.Ref.kind(t))), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>:
  match l:
    case Lk.Look.old{cl, +nn}:
      %Equal.sym(Bool, Mg.Ref.is_new(t), False{}, nn) : Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(_), E.Kind.stays(S.Ref.kind(t))), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>
      pick_old(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, nn)
    case Lk.Look.var{ek, +nn, lo, lt, eX}:
      %Equal.sym(Bool, Mg.Ref.is_new(t), False{}, nn) : Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(_), E.Kind.stays(S.Ref.kind(t))), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>
      pick_old(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, nn)
    case Lk.Look.free{+ek, +cl, +nw, +eX}:
      %Equal.sym(Bool, Mg.Ref.is_new(t), True{}, nw) : Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(_), E.Kind.stays(S.Ref.kind(t))), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>
      %Equal.sym(U32, S.Ref.kind(t), U.U(16n), kind_is(t, 16n, ek)) : Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(False{}, E.Kind.stays(_)), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>
      stay(c, w, m, ok, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, t, X, pt, nd,
        (%Equal.sym(Bk.Term, X, Bk.Term.Ref{Mg.Free.name(S.Ref.at(t))}, eX) : {Pa.Low(Pa.Sb.pick{v, top, V}, _, _) == True{} : Bool};
         low_free(t, v, top, V, ne, kind_is(t, 16n, ek), U.zero.eq(U32.and(t, 1610612736), cl), nw, U32.is_eq(v, S.Ref.free(top)), {==}, U32.is_eq(S.Ref.at(t), top), {==})))
    case Lk.Look.enu{+ks, +ek, cl, +eX}:
      %Equal.sym(U32, S.Ref.kind(t), U.U(20n), kind_is(t, 20n, ek)) : Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(Bool.not(Mg.Ref.is_new(t)), E.Kind.stays(_)), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>
      %Equal.sym(Bool, Bool.or(Bool.not(Mg.Ref.is_new(t)), True{}), True{}, K.or.t(Bool.not(Mg.Ref.is_new(t)))) : Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, _, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>
      stay(c, w, m, ok, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, t, X, pt, nd, (%Equal.sym(Bk.Term, X, Bk.Term.Enu{ks}, eX) : {Pa.Low(Pa.Sb.pick{v, top, V}, _, _) == True{} : Bool}; low_below(v, top, V, Bk.Term.Enu{ks}, Bk.Term.Enu{ks}, {==})))
    case Lk.Look.flt{+mm, +a, +b, +cc, +ek, +r, tX, +be}:
      pick_valued(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, mm, a, b, cc, ek, r, be, Mg.Ref.is_new(t), {==})
    case Lk.Look.row{+k, +mm, +a, +b, +cc, +ek, +rk, +r, +nd2}:
      pick_row(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, k, mm, a, b, cc, ek, r, nd2,
        (%Equal.sym(U32, S.Ref.kind(t), U.U(k), kind_is(t, k, ek)) : {E.Kind.stays(_) == False{} : Bool}; rowy_stays(k, rk)),
        Equal.trans(Bool, S.Ref.is(t, S.K.FLT()), U32.is_eq(U.U(k), 4), False{}, Bi.is_kind(t, k, 4, ek), rowy_flt(k, rk)), Mg.Ref.is_new(t), {==})

# t is not v
def pick_other(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +X: Bk.Term, +V: Bk.Term, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pv: St.Is(c, w, v, V), +tv: Sl.Tight(V), +nd: {Nat.is_le(Mg.Term.loose(X), d) == True{} : Bool}, +ne: {U32.is_eq(t, v) == False{} : Bool}, l: Lk.Look<c, w, t, X>) -> Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(U32.is_lt(t, 2147483648), E.Kind.stays(S.Ref.kind(t))), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>:
  %Equal.sym(Bool, U32.is_lt(t, 2147483648), Bool.not(Mg.Ref.is_new(t)), Bi.old_lt(t)) : Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, False{}, 1n, Bool.pick(Nat, Bool.or(_, E.Kind.stays(S.Ref.kind(t))), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>
  pick_look(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, ne, l)

def pick_way(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +X: Bk.Term, +V: Bk.Term, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pv: St.Is(c, w, v, V), +tv: Sl.Tight(V), +nd: {Nat.is_le(Mg.Term.loose(X), d) == True{} : Bool}, b: Bool, +eb: {U32.is_eq(t, v) == b : Bool}, l: Lk.Look<c, w, t, X>) -> Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(Bool.pick(Nat, b, 1n, Bool.pick(Nat, Bool.or(U32.is_lt(t, 2147483648), E.Kind.stays(S.Ref.kind(t))), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.FLT()), 2n, 3n))), St.st(m), t, U.U(d), top)>:
  match b:
    case True{}:
      pick_here(c, w, m, ok, v, top, X, V, d, fd, Sl.is_one(c, w, m, ok, v, X, V, (%Q.eq.of(t, v, eb) : St.Is(c, w, _, X); pt), pv), tv, U32.is_lt(U.U(d), S.LEVELS()), {==})
    case False{}:
      pick_other(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, eb, l)

def peek_pick(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +v: U32, +top: U32, +X: Bk.Term, +V: Bk.Term, +d: Nat, +fd: Fits(d), +pt: St.Is(c, w, t, X), +pv: St.Is(c, w, v, V), +tv: Sl.Tight(V), +nd: {Nat.is_le(Mg.Term.loose(X), d) == True{} : Bool}) -> Looked<c, w, m, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, d, X, E.Peek.pick(E.Peek.pick.way(t, v), St.st(m), t, U.U(d), top)>:
  pick_way(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv, nd, U32.is_eq(t, v), {==}, Lk.look(c, w, t, X, pt))

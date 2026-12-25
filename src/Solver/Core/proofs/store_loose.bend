import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/host.bend as Ho
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_rows.bend as R
import ./store_chain.bend as Ch

import ./store_fill.bend as Fi

import ./store_grow.bend as Gr

import ./store_mk.bend as Mk

import ./store_raw.bend as Rw

# How many indexes a term needs, by its number
# ============================================

# Numbers
# -------

def nat_no(-G: Type, -n: Nat, e: {1n+n == 0n : Nat}) -> G:
  Ar.no(G, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+n, 0n, e))

def eq_nat(x: U32, y: U32) -> {U32.is_eq(x, y) == Nat.is_eq(U32.to_nat(x), U32.to_nat(y)) : Bool}:
  match x y:
    case U32{+a} U32{+b}:
      Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), Word.cmp(32n, a, b), Nat.cmp(N.to(32n, a), N.to(32n, b)), Q.cmp.to(32n, a, b))

def lt_nat(x: U32, y: U32) -> {U32.is_lt(x, y) == Nat.is_lt(U32.to_nat(x), U32.to_nat(y)) : Bool}:
  match x y:
    case U32{+a} U32{+b}:
      Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Word.cmp(32n, a, b), Nat.cmp(N.to(32n, a), N.to(32n, b)), Q.cmp.to(32n, a, b))

def gt_nat(x: U32, y: U32) -> {U32.is_gt(x, y) == Nat.is_gt(U32.to_nat(x), U32.to_nat(y)) : Bool}:
  match x y:
    case U32{+a} U32{+b}:
      Equal.cong(Cmp, Bool, z => Cmp.is_gt(z), Word.cmp(32n, a, b), Nat.cmp(N.to(32n, a), N.to(32n, b)), Q.cmp.to(32n, a, b))

# a number of 24 bits has the next one
def inc_nat(+x: U32, h: {U32.is_lt(x, 4294967295) == True{} : Bool}) -> {U32.to_nat(U32.inc(x)) == 1n+U32.to_nat(x) : Nat}:
  +q = U32.to_nat(x)
  +f = Equal.trans(Bool, N.fits(32n, 1n+q), U32.is_lt(U.U(q), 4294967295), True{}, Equal.sym(Bool, U32.is_lt(U.U(q), 4294967295), N.fits(32n, 1n+q), Q.below.top(q, Gr.nat_ok(x))),
    (%Equal.sym(U32, U.U(q), x, Gr.back(x)) : {U32.is_lt(_, 4294967295) == True{} : Bool}; h))
  %Gr.back(x) : {U32.to_nat(U32.inc(_)) == 1n+q : Nat}
  Ix.to.from(1n+q, f)

def min_go(b: Bool, x: U32, e: {U32.is_lt(x, 3) == b : Bool}) -> {U32.min(x, 3) == Bool.pick(U32, b, x, 3) : U32}:
  match x:
    case U32{+a}:
      %e : {Bool.pick(U32, U32.is_lt(U32{a}, 3), U32{a}, 3) == Bool.pick(U32, _, U32{a}, 3) : U32}
      {==}

def three(-G: Type, e: {3 == 0 : U32}) -> G:
  Ar.no(G, Equal.cong(U32, Bool, z => U32.is_zero(z), 3, 0, e))

def min_zero(b: Bool, -x: U32, h: {Bool.pick(U32, b, x, 3) == 0 : U32}) -> {x == 0 : U32}:
  match b:
    case True{}:
      h
    case False{}:
      three({x == 0 : U32}, h)

# The number of a term
# --------------------

# P holds, unless b
type Far<-b: Bool, -P: Data> is Data:
  Far.near{e: {b == True{} : Bool}}
  Far.yes{p: P}

def far_is(-b: Bool, -P: Data, f: Far<b, P>, h: {b == False{} : Bool}) -> P:
  match f:
    case Far.near{e}:
      Ar.no(P, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, h), e))
    case Far.yes{p}:
      p

# l: what the number t or its row says. n: how many indexes the term needs
type Weight<-m: St.M, -t: U32, -n: Nat> is Data:
  Weight{
    l: U32, el: {S.Ref.loose(t) == U32.min(l, 3) : U32}, nl: {U32.to_nat(l) == n : Nat}, fl: {B.Fits(24n, l) == True{} : Bool},
    far: Far<U32.is_lt(l, 3), {S.Loose.go(Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n), St.st(m), t) == (St.st(m), l) : S.St & U32}>}

type Loosed<-m: St.M, -r: S.St & U32, -n: Nat> is Data:
  Loosed{l: U32, e: {r == (St.st(m), l) : S.St & U32}, nl: {U32.to_nat(l) == n : Nat}, fl: {B.Fits(24n, l) == True{} : Bool}}

def loosed_if(
  +m: St.M, +t: U32, -n: Nat, b: Bool, +l: U32, +eb: {U32.is_lt(l, 3) == b : Bool}, el: {S.Ref.loose(t) == U32.min(l, 3) : U32}, nl: {U32.to_nat(l) == n : Nat}, fl: {B.Fits(24n, l) == True{} : Bool},
  far: Far<U32.is_lt(l, 3), {S.Loose.go(Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n), St.st(m), t) == (St.st(m), l) : S.St & U32}>
) -> Loosed<m, S.Loose.of(St.st(m), t), n>:
  match b:
    case True{}:
      +e2 = Equal.trans(U32, S.Ref.loose(t), U32.min(l, 3), l, el, min_go(True{}, l, eb))
      Loosed{l,
        (%Equal.sym(U32, S.Ref.loose(t), l, e2) : {S.Loose.go(Bool.pick(Nat, U32.is_lt(_, 3), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n)), St.st(m), t) == (St.st(m), l) : S.St & U32};
         %Equal.sym(Bool, U32.is_lt(l, 3), True{}, eb) : {S.Loose.go(Bool.pick(Nat, _, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n)), St.st(m), t) == (St.st(m), l) : S.St & U32};
         %Equal.sym(U32, S.Ref.loose(t), l, e2) : {(St.st(m), _) == (St.st(m), l) : S.St & U32};
         {==}), nl, fl}
    case False{}:
      Loosed{l,
        (%Equal.sym(U32, S.Ref.loose(t), 3, Equal.trans(U32, S.Ref.loose(t), U32.min(l, 3), 3, el, min_go(False{}, l, eb))) : {S.Loose.go(Bool.pick(Nat, U32.is_lt(_, 3), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n)), St.st(m), t) == (St.st(m), l) : S.St & U32};
         far_is(U32.is_lt(l, 3), {S.Loose.go(Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n), St.st(m), t) == (St.st(m), l) : S.St & U32}, far, eb)), nl, fl}

def loosed(+m: St.M, +t: U32, -n: Nat, w: Weight<m, t, n>) -> Loosed<m, S.Loose.of(St.st(m), t), n>:
  match w:
    case Weight{+l, el, nl, fl, far}:
      loosed_if(m, t, n, U32.is_lt(l, 3), l, {==}, el, nl, fl, far)

def zero_is(+x: U32, e: {U32.is_zero(x) == True{} : Bool}) -> {x == 0 : U32}:
  U.zero.eq(x, e)

def closed_zero(+t: U32, h: {S.Ref.is_closed(t) == True{} : Bool}) -> {S.Ref.loose(t) == 0 : U32}:
  U.zero.eq(S.Ref.loose(t), Equal.trans(Bool, U32.is_zero(S.Ref.loose(t)), S.Ref.is_closed(t), True{}, Equal.sym(Bool, S.Ref.is_closed(t), U32.is_zero(S.Ref.loose(t)), B.closed_loose(t)), h))

# no index bits: no index
def weight_zero(-m: St.M, +t: U32, -n: Nat, w: Weight<m, t, n>, h: {S.Ref.is_closed(t) == True{} : Bool}) -> {n == 0n : Nat}:
  match w:
    case Weight{+l, el, nl, fl, far}:
      Equal.trans(Nat, n, U32.to_nat(l), 0n, Equal.sym(Nat, U32.to_nat(l), n, nl),
        Equal.cong(U32, Nat, z => U32.to_nat(z), l, 0,
          min_zero(U32.is_lt(l, 3), l,
            Equal.trans(U32, Bool.pick(U32, U32.is_lt(l, 3), l, 3), U32.min(l, 3), 0, Equal.sym(U32, U32.min(l, 3), Bool.pick(U32, U32.is_lt(l, 3), l, 3), min_go(U32.is_lt(l, 3), l, {==})),
              Equal.trans(U32, U32.min(l, 3), S.Ref.loose(t), 0, Equal.sym(U32, S.Ref.loose(t), U32.min(l, 3), el), closed_zero(t, h))))))

def tight(-m: St.M, +t: U32, h: {S.Ref.is_closed(t) == True{} : Bool}) -> Weight<m, t, 0n>:
  Weight{0, closed_zero(t, h), {==}, {==}, Far.near{{==}}}

def knd_is(+t: U32, -k: Nat, +j: U32, e: {Mg.Knd(t) == k : Nat}, -b: Bool, h: {Nat.is_eq(k, U32.to_nat(j)) == b : Bool}) -> {S.Ref.is(t, j) == b : Bool}:
  %h : {S.Ref.is(t, j) == _ : Bool}
  %e : {S.Ref.is(t, j) == Nat.is_eq(_, U32.to_nat(j)) : Bool}
  eq_nat(S.Ref.kind(t), j)

def levels_fit(+x: U32, h: {Nat.is_lt(U32.to_nat(x), U32.to_nat(S.LEVELS())) == True{} : Bool}) -> {Nat.is_lt(1n+U32.to_nat(x), P.Pow(24n)) == True{} : Bool}:
  Fi.le_lt(1n+U32.to_nat(x), U32.to_nat(S.LEVELS()), P.Pow(24n), K.lt.le(U32.to_nat(x), U32.to_nat(S.LEVELS()), h), B.nat_fits(24n, S.LEVELS(), {==}))

def levels_low(+x: U32, h: {U32.is_lt(x, S.LEVELS()) == True{} : Bool}) -> {U32.is_lt(x, 4294967295) == True{} : Bool}:
  Q.lt.trans(x, S.LEVELS(), 4294967295, h, {==})

def weight_var(-m: St.M, +t: U32, +ek: {Mg.Knd(t) == 23n : Nat}, el: {S.Ref.loose(t) == U32.min(U32.inc(S.Ref.at(t)), 3) : U32}, +lt: {U32.is_lt(S.Ref.at(t), S.LEVELS()) == True{} : Bool}) -> Weight<m, t, 1n+U32.to_nat(S.Ref.at(t))>:
  +x = S.Ref.at(t)
  +en = inc_nat(x, levels_low(x, lt))
  Weight{U32.inc(x), el, en,
    B.fits_nat(24n, U32.inc(x), (%Equal.sym(Nat, U32.to_nat(U32.inc(x)), 1n+U32.to_nat(x), en) : {Nat.is_lt(_, P.Pow(24n)) == True{} : Bool}; levels_fit(x, Q.lt.nat(x, S.LEVELS(), lt)))),
    Far.yes{(%Equal.sym(Bool, S.Ref.is(t, S.K.VAR()), True{}, knd_is(t, 23n, S.K.VAR(), ek, True{}, {==})) : {S.Loose.go(Bool.pick(Nat, _, 1n, 2n), St.st(m), t) == (St.st(m), U32.inc(x)) : S.St & U32}; {==})}}

def weight_eq(-m: St.M, -t: U32, -T: Bk.Term, -T2: Bk.Term, e: {T == T2 : Bk.Term}, w: Weight<m, t, Mg.Term.loose(T2)>) -> Weight<m, t, Mg.Term.loose(T)>:
  %Equal.sym(Bk.Term, T, T2, e) : Weight<m, t, Mg.Term.loose(_)>
  w

def weight_leaf(k: Nat, -m: St.M, -N: Mg.Names, +t: U32, ek: {Mg.Knd(t) == k : Nat}, f: {Mg.Form(k) == 0n : Nat}, +ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}) -> Weight<m, t, Mg.Term.loose(Mg.Leaf(N, k, S.Ref.at(t)))>:
  match k:
    case 0n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 0n, S.Ref.at(t)))>, 6n, f)
    case 1n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 1n, S.Ref.at(t)))>, 2n, f)
    case 2n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 2n, S.Ref.at(t)))>, 2n, f)
    case 3n:
      tight(m, t, Mk.and_l(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))
    case 4n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 4n, S.Ref.at(t)))>, 1n, f)
    case 5n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 5n, S.Ref.at(t)))>, 2n, f)
    case 6n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 6n, S.Ref.at(t)))>, 2n, f)
    case 7n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 7n, S.Ref.at(t)))>, 4n, f)
    case 8n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 8n, S.Ref.at(t)))>, 2n, f)
    case 9n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 9n, S.Ref.at(t)))>, 0n, f)
    case 10n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 10n, S.Ref.at(t)))>, 0n, f)
    case 11n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 11n, S.Ref.at(t)))>, 3n, f)
    case 12n:
      tight(m, t, Mk.and_r(Bool.not(Mg.Ref.is_new(t)), S.Ref.is_closed(t), ok))
    case 13n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 13n, S.Ref.at(t)))>, 2n, f)
    case 14n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 14n, S.Ref.at(t)))>, 1n, f)
    case 15n:
      tight(m, t, Mk.and_l(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))
    case 16n:
      tight(m, t, Mk.and_l(S.Ref.is_closed(t), Mg.Ref.is_new(t), ok))
    case 17n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 17n, S.Ref.at(t)))>, 2n, f)
    case 18n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 18n, S.Ref.at(t)))>, 2n, f)
    case 19n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 19n, S.Ref.at(t)))>, 0n, f)
    case 20n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 20n, S.Ref.at(t)))>, 5n, f)
    case 21n:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 21n, S.Ref.at(t)))>, 4n, f)
    case 22n:
      tight(m, t, Mk.and_r(Bool.not(Mg.Ref.is_new(t)), S.Ref.is_closed(t), ok))
    case 23n:
      weight_var(m, t, ek, Q.eq.of(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3), Mk.and_l(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)), U32.is_lt(S.Ref.at(t), S.LEVELS()), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)), U32.is_lt(S.Ref.at(t), S.LEVELS())), ok))),
        Mk.and_r(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)), U32.is_lt(S.Ref.at(t), S.LEVELS()), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)), U32.is_lt(S.Ref.at(t), S.LEVELS())), ok)))
    case 24n+j:
      nat_no(Weight<m, t, Mg.Term.loose(Mg.Leaf(N, 24n+j, S.Ref.at(t)))>, 6n, f)

# a term with a row
def no_var_of(b: Bool, +t: U32, h: {S.Ref.is(t, S.K.VAR()) == b : Bool}, +j: Nat, f: {Mg.Form(Mg.Knd(t)) == 1n+j : Nat}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      nat_no({True{} == False{} : Bool}, j, Equal.sym(Nat, 0n, 1n+j, (%Q.eq.of(S.Ref.kind(t), S.K.VAR(), h) : {Mg.Form(U32.to_nat(_)) == 1n+j : Nat}; f)))

def weight_row(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +j: Nat, f: {Mg.Form(Mg.Knd(t)) == 1n+j : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, -T: Bk.Term, +r: Mg.Rowed<w, t, mm, a, b, cc, T>
) -> Weight<m, t, Mg.Term.loose(T)>:
  match r:
    case Mg.Rowed{+in, +km, +lm, +cl, +nf}:
      Weight{S.Mask.loose(mm), lm, cl, B.mloose_fits(mm),
        Far.yes{(%Equal.sym(Bool, S.Ref.is(t, S.K.VAR()), False{}, no_var_of(S.Ref.is(t, S.K.VAR()), t, {==}, j, f)) : {S.Loose.go(Bool.pick(Nat, _, 1n, 2n), St.st(m), t) == (St.st(m), S.Mask.loose(mm)) : S.St & U32};
              %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, t, mm, a, b, cc, T, Mg.Rowed{in, km, lm, cl, nf})) : {S.Loose.row(_) == (St.st(m), S.Mask.loose(mm)) : S.St & U32};
              {==})}}

def weigh(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T)) -> Weight<m, t, Mg.Term.loose(T)>:
  match p:
    case Mg.Is.leaf{f, lo, eq, cu}:
      weight_eq(m, t, T, Mg.Leaf(St.Ctx.N(c), Mg.Knd(t), S.Ref.at(t)), eq, weight_leaf(Mg.Knd(t), m, St.Ctx.N(c), t, {==}, f, lo))
    case Mg.Is.a{mm, a, b, cc, X, f, r, px, eq}:
      weight_row(c, w, m, ok, t, 0n, f, mm, a, b, cc, T, r)
    case Mg.Is.b{mm, a, b, cc, X, f, r, px, ok2, eq}:
      weight_row(c, w, m, ok, t, 1n, f, mm, a, b, cc, T, r)
    case Mg.Is.ab{mm, a, b, cc, X, Y, f, r, px, py, ok2, eq}:
      weight_row(c, w, m, ok, t, 2n, f, mm, a, b, cc, T, r)
    case Mg.Is.bc{mm, a, b, cc, X, Y, f, r, px, py, ok2, eq}:
      weight_row(c, w, m, ok, t, 3n, f, mm, a, b, cc, T, r)
    case Mg.Is.abc{mm, a, b, cc, X, Y, Z, f, r, px, py, pz, eq}:
      weight_row(c, w, m, ok, t, 4n, f, mm, a, b, cc, T, r)
    case Mg.Is.labs{+ks, f, h, q, eq}:
      weight_eq(m, t, T, Bk.Term.Enu{ks}, eq, tight(m, t, h))

# Of two parts
# ------------

def and_or_bit(a: Bool, b: Bool, c: Bool) -> {Bool.and(Bool.or(a, b), c) == Bool.or(Bool.and(a, c), Bool.and(b, c)) : Bool}:
  match a b c:
    case True{} _ True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} _ _:
      {==}

def and_or_w(w: Nat, x: Word(w), y: Word(w), z: Word(w)) -> {Word.and(w, Word.or(w, x, y), z) == Word.or(w, Word.and(w, x, z), Word.and(w, y, z)) : Word(w)}:
  match w x y z:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +t} WCon{+b, +u} WCon{+c, +v}:
      %Equal.sym(Bool, Bool.and(Bool.or(a, b), c), Bool.or(Bool.and(a, c), Bool.and(b, c)), and_or_bit(a, b, c)) : {WCon{_, Word.and(p, Word.or(p, t, u), v)} == WCon{Bool.or(Bool.and(a, c), Bool.and(b, c)), Word.or(p, Word.and(p, t, v), Word.and(p, u, v))} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), q => WCon{Bool.or(Bool.and(a, c), Bool.and(b, c)), q}, Word.and(p, Word.or(p, t, u), v), Word.or(p, Word.and(p, t, v), Word.and(p, u, v)), and_or_w(p, t, u, v))

def and_or(x: U32, y: U32, z: U32) -> {U32.and(U32.or(x, y), z) == U32.or(U32.and(x, z), U32.and(y, z)) : U32}:
  match x y z:
    case U32{+a} U32{+b} U32{+c}:
      Equal.cong(Word(32n), U32, q => U32{q}, Word.and(32n, Word.or(32n, a, b), c), Word.or(32n, Word.and(32n, a, c), Word.and(32n, b, c)), and_or_w(32n, a, b, c))

def fits_zero(+x: U32, h: {B.Fits(0n, x) == True{} : Bool}) -> {U32.is_zero(x) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(x), Nat.is_eq(U32.to_nat(x), 0n), eq_nat(x, 0)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(x), 0n, K.lt.one(U32.to_nat(x), B.nat_fits(0n, x, h))) : {Nat.is_eq(_, 0n) == True{} : Bool}
  {==}

def closed_both(+a: U32, +b: U32, h: {S.Ref.is_closed(U32.or(a, b)) == True{} : Bool}) -> K.P2({S.Ref.is_closed(a) == True{} : Bool}, {S.Ref.is_closed(b) == True{} : Bool}):
  +x = U32.and(a, 1610612736)
  +y = U32.and(b, 1610612736)
  +q = Ch.or_zero(x, y, Ch.zero_fits(U32.or(x, y), (%and_or(a, b, 1610612736) : {U32.is_zero(_) == True{} : Bool}; h)))
  (fits_zero(x, K.p2.fst({B.Fits(0n, x) == True{} : Bool}, {B.Fits(0n, y) == True{} : Bool}, q)), fits_zero(y, K.p2.snd({B.Fits(0n, x) == True{} : Bool}, {B.Fits(0n, y) == True{} : Bool}, q)))

def gt_le(a: Nat, b: Nat, h: {Nat.is_gt(a, b) == True{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Ar.no({Nat.is_le(0n, 0n) == True{} : Bool}, h)
    case 0n 1n++b:
      Ar.no({Nat.is_le(1n+b, 0n) == True{} : Bool}, h)
    case 1n++a 0n:
      {==}
    case 1n+a 1n+b:
      gt_le(a, b, h)

def gt_sub(a: Nat, b: Nat, h: {Nat.is_gt(a, b) == False{} : Bool}) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n++a 0n:
      Ar.no({Nat.sub(1n+a, 0n) == 0n : Nat}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+a 1n+b:
      gt_sub(a, b, h)

def sub_le(a: Nat, b: Nat) -> {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n++a 0n:
      K.le.refl(a)
    case 1n++a 1n++b:
      K.le.succ(Nat.sub(a, b), a, sub_le(a, b))

def less_if(b: Bool, +x: U32, +d: Nat, +fd: {N.fits(32n, d) == True{} : Bool}, h: {Nat.is_gt(U32.to_nat(x), d) == b : Bool}) -> {U32.to_nat(Bool.pick(U32, b, U32.sub(x, U.U(d)), 0)) == Nat.sub(U32.to_nat(x), d) : Nat}:
  match b:
    case False{}:
      Equal.sym(Nat, Nat.sub(U32.to_nat(x), d), 0n, gt_sub(U32.to_nat(x), d, h))
    case True{}:
      +n = U32.to_nat(x)
      %Gr.back(x) : {U32.to_nat(U32.sub(_, U.U(d))) == Nat.sub(n, d) : Nat}
      %Equal.sym(U32, U32.sub(U.U(n), U.U(d)), U.U(Nat.sub(n, d)), U.sub(n, d, gt_le(n, d, h))) : {U32.to_nat(_) == Nat.sub(n, d) : Nat}
      Ix.to.from(Nat.sub(n, d), N.fits.le(32n, Nat.sub(n, d), n, sub_le(n, d), Gr.nat_ok(x)))

def less(+x: U32, +d: Nat, +fd: {N.fits(32n, d) == True{} : Bool}) -> {U32.to_nat(S.U32.less(x, U.U(d))) == Nat.sub(U32.to_nat(x), d) : Nat}:
  %Equal.sym(Bool, U32.is_gt(x, U.U(d)), Nat.is_gt(U32.to_nat(x), d), (%Ix.to.from(d, fd) : {U32.is_gt(x, U.U(d)) == Nat.is_gt(U32.to_nat(x), _) : Bool}; gt_nat(x, U.U(d)))) : {U32.to_nat(Bool.pick(U32, _, U32.sub(x, U.U(d)), 0)) == Nat.sub(U32.to_nat(x), d) : Nat}
  less_if(Nat.is_gt(U32.to_nat(x), d), x, d, fd, {==})

def most_if(b: Bool, a: Nat, c: Nat, h: {Nat.is_lt(a, c) == b : Bool}) -> {Bool.pick(Nat, b, c, a) == Mg.Most(a, c) : Nat}:
  match b a c:
    case True{} 0n _:
      {==}
    case False{} 0n 0n:
      {==}
    case False{} 0n 1n++c:
      Ar.no({0n == 1n+c : Nat}, Equal.sym(Bool, True{}, False{}, h))
    case True{} 1n++a 0n:
      Ar.no({0n == 1n+a : Nat}, h)
    case False{} 1n+a 0n:
      {==}
    case True{} 1n++a 1n++c:
      Equal.cong(Nat, Nat, z => 1n+z, c, Mg.Most(a, c), most_if(True{}, a, c, h))
    case False{} 1n++a 1n++c:
      Equal.cong(Nat, Nat, z => 1n+z, a, Mg.Most(a, c), most_if(False{}, a, c, h))

def pick_nat(b: Bool, -x: U32, -y: U32) -> {U32.to_nat(Bool.pick(U32, b, x, y)) == Bool.pick(Nat, b, U32.to_nat(x), U32.to_nat(y)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def max_pick(x: U32, y: U32) -> {U32.max(x, y) == Bool.pick(U32, U32.is_lt(x, y), y, x) : U32}:
  match x y:
    case U32{a} U32{b}:
      {==}

def max(+x: U32, +y: U32) -> {U32.to_nat(U32.max(x, y)) == Mg.Most(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  %Equal.sym(U32, U32.max(x, y), Bool.pick(U32, U32.is_lt(x, y), y, x), max_pick(x, y)) : {U32.to_nat(_) == Mg.Most(U32.to_nat(x), U32.to_nat(y)) : Nat}
  %Equal.sym(Nat, U32.to_nat(Bool.pick(U32, U32.is_lt(x, y), y, x)), Bool.pick(Nat, U32.is_lt(x, y), U32.to_nat(y), U32.to_nat(x)), pick_nat(U32.is_lt(x, y), y, x)) : {_ == Mg.Most(U32.to_nat(x), U32.to_nat(y)) : Nat}
  most_if(U32.is_lt(x, y), U32.to_nat(x), U32.to_nat(y), Equal.sym(Bool, U32.is_lt(x, y), Nat.is_lt(U32.to_nat(x), U32.to_nat(y)), lt_nat(x, y)))

def max_fits(b: Bool, -x: U32, -y: U32, fx: {B.Fits(24n, x) == True{} : Bool}, fy: {B.Fits(24n, y) == True{} : Bool}) -> {B.Fits(24n, Bool.pick(U32, b, y, x)) == True{} : Bool}:
  match b:
    case True{}:
      fy
    case False{}:
      fx

def max_24(+x: U32, +y: U32, fx: {B.Fits(24n, x) == True{} : Bool}, fy: {B.Fits(24n, y) == True{} : Bool}) -> {B.Fits(24n, U32.max(x, y)) == True{} : Bool}:
  %Equal.sym(U32, U32.max(x, y), Bool.pick(U32, U32.is_lt(x, y), y, x), max_pick(x, y)) : {B.Fits(24n, _) == True{} : Bool}
  max_fits(U32.is_lt(x, y), x, y, fx, fy)

def less_24(+x: U32, +d: Nat, +fd: {N.fits(32n, d) == True{} : Bool}, fx: {B.Fits(24n, x) == True{} : Bool}) -> {B.Fits(24n, S.U32.less(x, U.U(d))) == True{} : Bool}:
  B.fits_nat(24n, S.U32.less(x, U.U(d)),
    (%Equal.sym(Nat, U32.to_nat(S.U32.less(x, U.U(d))), Nat.sub(U32.to_nat(x), d), less(x, d, fd)) : {Nat.is_lt(_, P.Pow(24n)) == True{} : Bool};
     Fi.le_lt(Nat.sub(U32.to_nat(x), d), U32.to_nat(x), P.Pow(24n), sub_le(U32.to_nat(x), d), B.nat_fits(24n, x, fx))))

def sub_zero(d: Nat) -> {Nat.sub(0n, d) == 0n : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+_:
      {==}

def pair_open(
  +m: St.M, +a: U32, +b: U32, +d: Nat, +fd: {N.fits(32n, d) == True{} : Bool}, -x: Nat, -y: Nat, la: Loosed<m, S.Loose.of(St.st(m), a), x>, lb: Loosed<m, S.Loose.of(St.st(m), b), y>
) -> Loosed<m, S.Loose.pair.a(b, U.U(d), S.Loose.of(St.st(m), a)), Mg.Most(x, Nat.sub(y, d))>:
  match la lb:
    case Loosed{+l, e, +nl, fl} Loosed{+l2, e2, +nl2, +fl2}:
      %Equal.sym(S.St & U32, S.Loose.of(St.st(m), a), (St.st(m), l), e) : Loosed<m, S.Loose.pair.a(b, U.U(d), _), Mg.Most(x, Nat.sub(y, d))>
      %Equal.sym(S.St & U32, S.Loose.of(St.st(m), b), (St.st(m), l2), e2) : Loosed<m, S.Loose.pair.b(l, U.U(d), _), Mg.Most(x, Nat.sub(y, d))>
      Loosed{U32.max(l, S.U32.less(l2, U.U(d))), {==},
        (%nl : {U32.to_nat(U32.max(l, S.U32.less(l2, U.U(d)))) == Mg.Most(_, Nat.sub(y, d)) : Nat};
         %nl2 : {U32.to_nat(U32.max(l, S.U32.less(l2, U.U(d)))) == Mg.Most(U32.to_nat(l), Nat.sub(_, d)) : Nat};
         %less(l2, d, fd) : {U32.to_nat(U32.max(l, S.U32.less(l2, U.U(d)))) == Mg.Most(U32.to_nat(l), _) : Nat};
         max(l, S.U32.less(l2, U.U(d)))),
        max_24(l, S.U32.less(l2, U.U(d)), fl, less_24(l2, d, fd, fl2))}

def pair_if(
  +m: St.M, +a: U32, +b: U32, +d: Nat, fd: {N.fits(32n, d) == True{} : Bool}, -x: Nat, -y: Nat, +wa: Weight<m, a, x>, +wb: Weight<m, b, y>, z: Bool, +ez: {S.Ref.is_closed(U32.or(a, b)) == z : Bool}
) -> Loosed<m, S.Loose.pair.if(z, St.st(m), a, b, U.U(d)), Mg.Most(x, Nat.sub(y, d))>:
  match z:
    case False{}:
      pair_open(m, a, b, d, fd, x, y, loosed(m, a, x, wa), loosed(m, b, y, wb))
    case True{}:
      +q = closed_both(a, b, ez)
      Loosed{0, {==},
        (%Equal.sym(Nat, x, 0n, weight_zero(m, a, x, wa, K.p2.fst({S.Ref.is_closed(a) == True{} : Bool}, {S.Ref.is_closed(b) == True{} : Bool}, q))) : {0n == Mg.Most(_, Nat.sub(y, d)) : Nat};
         %Equal.sym(Nat, y, 0n, weight_zero(m, b, y, wb, K.p2.snd({S.Ref.is_closed(a) == True{} : Bool}, {S.Ref.is_closed(b) == True{} : Bool}, q))) : {0n == Nat.sub(_, d) : Nat};
         Equal.sym(Nat, Nat.sub(0n, d), 0n, sub_zero(d))), {==}}

# of a, and of b under d binders
def pair(
  +m: St.M, +a: U32, +b: U32, +d: Nat, fd: {N.fits(32n, d) == True{} : Bool}, -x: Nat, -y: Nat, wa: Weight<m, a, x>, wb: Weight<m, b, y>
) -> Loosed<m, S.Loose.pair(St.st(m), a, b, U.U(d)), Mg.Most(x, Nat.sub(y, d))>:
  pair_if(m, a, b, d, fd, x, y, wa, wb, S.Ref.is_closed(U32.or(a, b)), {==})

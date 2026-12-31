# roles: the bits of the numbers of names
# =======================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../proofs/word.bend as Wp

# One bit
# -------

# the bit i of w
def At(n: Nat, w: Word(n), i: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+p:
      match w i:
        case WCon{b, _} 0n: b
        case WCon{_, r} 1n+j: At(p, r, j)

# the word with the bit i only
def One(n: Nat, i: Nat) -> Word(n):
  match n i:
    case 0n _: WNil{}
    case 1n+p 0n: WCon{True{}, Word.zero(p)}
    case 1n+p 1n+j: WCon{False{}, One(p, j)}

def Sign(b: Bool) -> Cmp:
  Bool.pick(Cmp, b, GT{}, EQ{})

def sign.one(b: Bool) -> {Word.cmp.fin(Bool.and(b, True{}), False{}, EQ{}) == Sign(b) : Cmp}:
  match b:
    case True{}: {==}
    case False{}: {==}

def sign.more(b: Bool, c: Bool) -> {Word.cmp.fin(Bool.and(b, False{}), False{}, Sign(c)) == Sign(c) : Cmp}:
  match b c:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def and.one(n: Nat, w: Word(n), i: Nat) -> {Word.cmp(n, Word.and(n, w, One(n, i)), Word.zero(n)) == Sign(At(n, w, i)) : Cmp}:
  match n w i:
    case 0n WNil{} _: {==}
    case 1n+(+p) WCon{+b, +r} 0n:
      %Equal.sym(Word(p), Word.and(p, r, Word.zero(p)), Word.zero(p), W.and.zero(p, r)) : {Word.cmp.fin(Bool.and(b, True{}), False{}, Word.cmp(p, _, Word.zero(p))) == Sign(b) : Cmp}
      %Equal.sym(Cmp, Word.cmp(p, Word.zero(p), Word.zero(p)), EQ{}, W.cmp.same(p, Word.zero(p))) : {Word.cmp.fin(Bool.and(b, True{}), False{}, _) == Sign(b) : Cmp}
      sign.one(b)
    case 1n+(+p) WCon{+b, +r} 1n+(+j):
      %Equal.sym(Cmp, Word.cmp(p, Word.and(p, r, One(p, j)), Word.zero(p)), Sign(At(p, r, j)), and.one(p, r, j)) : {Word.cmp.fin(Bool.and(b, False{}), False{}, _) == Sign(At(p, r, j)) : Cmp}
      sign.more(b, At(p, r, j))

def sign.zero(b: Bool) -> {Cmp.is_eq(Sign(b)) == Bool.not(b) : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

# FACT: the machine sees the bit i of w
def zero(+w: Word(32n), +i: Nat) -> {U32.is_eq(U32.and(U32{w}, U32{One(32n, i)}), 0) == Bool.not(At(32n, w, i)) : Bool}:
  %Equal.sym(Cmp, Word.cmp(32n, Word.and(32n, w, One(32n, i)), Word.zero(32n)), Sign(At(32n, w, i)), and.one(32n, w, i)) : {Cmp.is_eq(_) == Bool.not(At(32n, w, i)) : Bool}
  sign.zero(At(32n, w, i))

# FACT: the next bit
def next(i: Nat, h: {Nat.is_lt(i, 24n) == True{} : Bool}) -> {U32.shl(U32{One(32n, i)}) == U32{One(32n, 1n+i)} : U32}:
  match i h:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n _: {==}
    case 9n _: {==}
    case 10n _: {==}
    case 11n _: {==}
    case 12n _: {==}
    case 13n _: {==}
    case 14n _: {==}
    case 15n _: {==}
    case 16n _: {==}
    case 17n _: {==}
    case 18n _: {==}
    case 19n _: {==}
    case 20n _: {==}
    case 21n _: {==}
    case 22n _: {==}
    case 23n _: {==}
    case 24n+(+k) e: K.lt.zero({U32.shl(U32{One(32n, 24n+k)}) == U32{One(32n, 25n+k)} : U32}, k, e)

# Numbers with the same bits
# --------------------------

# the first j bits of v and w are the same
def Past(+n: Nat, j: Nat, +v: Word(n), +w: Word(n)) -> Data:
  match j:
    case 0n: Unit
    case 1n+(+i): Gc.And({At(n, v, i) == At(n, w, i) : Bool}, Past(n, i, v, w))

def tail.if(+p: Nat, +i: Nat, +b: Bool, +d: Bool, +v: Word(p), +w: Word(p), e: {At(p, v, i) == At(p, w, i) : Bool}, h: Gc.And({b == d : Bool}, Past(p, i, v, w))) -> Gc.And({b == d : Bool}, Past(p, 1n+i, v, w)):
  (x, y) = h
  (x, (e, y))

def past.tail(+p: Nat, j: Nat, +b: Bool, +d: Bool, +v: Word(p), +w: Word(p), h: Past(1n+p, 1n+j, WCon{b, v}, WCon{d, w})) -> Gc.And({b == d : Bool}, Past(p, j, v, w)):
  match j h:
    case 0n Tuple{e, _}: (e, Unit{})
    case 1n+(+i) Tuple{e, more}: tail.if(p, i, b, d, v, w, e, past.tail(p, i, b, d, v, w, more))

def past.eq(n: Nat, v: Word(n), w: Word(n), h: Past(n, n, v, w)) -> {v == w : Word(n)}:
  match n v w h:
    case 0n WNil{} WNil{} _: {==}
    case 1n+(+p) WCon{+b, +r} WCon{+d, +s} +h1:
      W.con2.eq(p, b, d, r, s, L.fst({b == d : Bool}, Past(p, p, r, s), past.tail(p, p, b, d, r, s, h1)), past.eq(p, r, s, L.snd({b == d : Bool}, Past(p, p, r, s), past.tail(p, p, b, d, r, s, h1))))

def at.cat(n: Nat, +m: Nat, a: Word(n), +z: Word(m), i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}) -> {At(Nat.add(n, m), W.cat(n, m, a, z), i) == At(n, a, i) : Bool}:
  match n a i h:
    case 0n WNil{} +i0 e: K.lt.zero({At(m, z, i0) == False{} : Bool}, i0, e)
    case 1n+(+p) WCon{+b, +r} 0n _: {==}
    case 1n+(+p) WCon{+b, +r} 1n+(+j) e: at.cat(p, m, r, z, j, e)

def past.cat(+n: Nat, +m: Nat, +a: Word(n), +c: Word(n), +z: Word(m), j: Nat, le: Gc.Le(j, n), h: Past(Nat.add(n, m), j, W.cat(n, m, a, z), W.cat(n, m, c, z))) -> Past(n, j, a, c):
  match j le h:
    case 0n _ _: Unit{}
    case 1n+(+i) +l Tuple{+e, more}:
      ((%at.cat(n, m, a, z, i, K.le.lt(i, n, l)) : {_ == At(n, c, i) : Bool}; %at.cat(n, m, c, z, i, K.le.lt(i, n, l)) : {At(Nat.add(n, m), W.cat(n, m, a, z), i) == _ : Bool}; e),
        past.cat(n, m, a, c, z, i, K.le.trans(i, 1n+i, n, K.le.right(1n, i), l), more))

def past.pad(+v: U32, +w: U32, +a: Word(24n), +c: Word(24n), +ev: {v == U32{Wp.Pad24(a)} : U32}, +ew: {w == U32{Wp.Pad24(c)} : U32}, h: Past(32n, 24n, H.bits(v), H.bits(w))) -> {v == w : U32}:
  %Equal.sym(U32, v, U32{Wp.Pad24(a)}, ev) : {_ == w : U32}
  %Equal.sym(U32, w, U32{Wp.Pad24(c)}, ew) : {U32{Wp.Pad24(a)} == _ : U32}
  Equal.cong(Word(24n), U32, x => U32{Wp.Pad24(x)}, a, c, past.eq(24n, a, c, past.cat(24n, 8n, a, c, Word.zero(8n), 24n, {==},
    (%ev : Past(32n, 24n, H.bits(_), Wp.Pad24(c)); %ew : Past(32n, 24n, H.bits(v), H.bits(_)); h))))

# FACT: two numbers of 24 bits with the same bits are the same
def same(+v: Word(32n), +w: Word(32n), +lv: {U32.is_lt(U32{v}, 16777216) == True{} : Bool}, +lw: {U32.is_lt(U32{w}, 16777216) == True{} : Bool}, h: Past(32n, 24n, v, w)) -> {U32{v} == U32{w} : U32}:
  past.pad(U32{v}, U32{w}, Sd.Word.low(24n, 8n, v), Sd.Word.low(24n, 8n, w), Wp.lt24.pad(U32{v}, lv), Wp.lt24.pad(U32{w}, lw), h)

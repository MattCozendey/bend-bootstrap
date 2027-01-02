# Laws of and, or, xor and not on words
# =====================================
#
# Each law holds for one bit, so for a word at each of its places, and so for a U32.

import Base
import ./word.bend as W
import ./bools.bend as B
import ./kit.bend as K

# Words
# -----

def and.comm(n: Nat, a: Word(n), b: Word(n)) -> {Word.and(n, a, b) == Word.and(n, b, a) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +as} WCon{+b, +bs}:
      W.con2.eq(p, Bool.and(a, b), Bool.and(b, a), Word.and(p, as, bs), Word.and(p, bs, as), K.and.turn(a, b), and.comm(p, as, bs))

def or.comm(n: Nat, a: Word(n), b: Word(n)) -> {Word.or(n, a, b) == Word.or(n, b, a) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +as} WCon{+b, +bs}:
      W.con2.eq(p, Bool.or(a, b), Bool.or(b, a), Word.or(p, as, bs), Word.or(p, bs, as), B.or.comm(a, b), or.comm(p, as, bs))

def and.assoc(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.and(n, Word.and(n, a, b), c) == Word.and(n, a, Word.and(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +as} WCon{+b, +bs} WCon{+c, +cs}:
      W.con2.eq(p, Bool.and(Bool.and(a, b), c), Bool.and(a, Bool.and(b, c)), Word.and(p, Word.and(p, as, bs), cs), Word.and(p, as, Word.and(p, bs, cs)), K.assoc(a, b, c), and.assoc(p, as, bs, cs))

def or.assoc(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.or(n, Word.or(n, a, b), c) == Word.or(n, a, Word.or(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +as} WCon{+b, +bs} WCon{+c, +cs}:
      W.con2.eq(p, Bool.or(Bool.or(a, b), c), Bool.or(a, Bool.or(b, c)), Word.or(p, Word.or(p, as, bs), cs), Word.or(p, as, Word.or(p, bs, cs)), B.or.assoc(a, b, c), or.assoc(p, as, bs, cs))

def and.or(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.and(n, Word.or(n, a, b), c) == Word.or(n, Word.and(n, a, c), Word.and(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +as} WCon{+b, +bs} WCon{+c, +cs}:
      W.con2.eq(p, Bool.and(Bool.or(a, b), c), Bool.or(Bool.and(a, c), Bool.and(b, c)), Word.and(p, Word.or(p, as, bs), cs), Word.or(p, Word.and(p, as, cs), Word.and(p, bs, cs)), B.and.or(a, b, c), and.or(p, as, bs, cs))

def and.same(n: Nat, a: Word(n)) -> {Word.and(n, a, a) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+a, +as}:
      W.con2.eq(p, Bool.and(a, a), a, Word.and(p, as, as), as, B.and.same(a), and.same(p, as))

def or.same(n: Nat, a: Word(n)) -> {Word.or(n, a, a) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+a, +as}:
      W.con2.eq(p, Bool.or(a, a), a, Word.or(p, as, as), as, B.or.same(a), or.same(p, as))

def zero.and(n: Nat, a: Word(n)) -> {Word.and(n, Word.zero(n), a) == Word.zero(n) : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+a, +as}:
      W.con.eq(p, Bool.and(False{}, a), Word.and(p, Word.zero(p), as), Word.zero(p), zero.and(p, as))

def or.ones(n: Nat, a: Word(n)) -> {Word.or(n, a, W.ones(n)) == W.ones(n) : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+a, +as}:
      W.con2.eq(p, Bool.or(a, True{}), True{}, Word.or(p, as, W.ones(p)), W.ones(p), K.or.t(a), or.ones(p, as))

def xor.ones(n: Nat, a: Word(n)) -> {Word.xor(n, a, W.ones(n)) == Word.not(n, a) : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+a, +as}:
      W.con2.eq(p, Bool.xor(a, True{}), Bool.not(a), Word.xor(p, as, W.ones(p)), Word.not(p, as), B.xor.ones(a), xor.ones(p, as))

def xor.zero(n: Nat, a: Word(n)) -> {Word.xor(n, a, Word.zero(n)) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+a, +as}:
      W.con2.eq(p, Bool.xor(a, False{}), a, Word.xor(p, as, Word.zero(p)), as, B.xor.zero(a), xor.zero(p, as))

def xor.back(n: Nat, a: Word(n), b: Word(n)) -> {Word.xor(n, Word.xor(n, a, b), a) == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +as} WCon{+b, +bs}:
      W.con2.eq(p, Bool.xor(Bool.xor(a, b), a), b, Word.xor(p, Word.xor(p, as, bs), as), bs, B.xor.back(a, b), xor.back(p, as, bs))

# U32
# ---

def u32.and.comm(a: U32, b: U32) -> {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{+a} U32{+b}:
      %and.comm(32n, a, b) : {U32{Word.and(32n, a, b)} == U32{_} : U32}
      {==}

def u32.and.assoc(a: U32, b: U32, c: U32) -> {U32.and(U32.and(a, b), c) == U32.and(a, U32.and(b, c)) : U32}:
  match a b c:
    case U32{+a} U32{+b} U32{+c}:
      %and.assoc(32n, a, b, c) : {U32{Word.and(32n, Word.and(32n, a, b), c)} == U32{_} : U32}
      {==}

def u32.or.assoc(a: U32, b: U32, c: U32) -> {U32.or(U32.or(a, b), c) == U32.or(a, U32.or(b, c)) : U32}:
  match a b c:
    case U32{+a} U32{+b} U32{+c}:
      %or.assoc(32n, a, b, c) : {U32{Word.or(32n, Word.or(32n, a, b), c)} == U32{_} : U32}
      {==}

def u32.and.or(a: U32, b: U32, c: U32) -> {U32.and(U32.or(a, b), c) == U32.or(U32.and(a, c), U32.and(b, c)) : U32}:
  match a b c:
    case U32{+a} U32{+b} U32{+c}:
      %and.or(32n, a, b, c) : {U32{Word.and(32n, Word.or(32n, a, b), c)} == U32{_} : U32}
      {==}

def u32.or.same(a: U32) -> {U32.or(a, a) == a : U32}:
  match a:
    case U32{+a}:
      %or.same(32n, a) : {U32{Word.or(32n, a, a)} == U32{_} : U32}
      {==}

def u32.zero.and(a: U32) -> {U32.and(0, a) == 0 : U32}:
  match a:
    case U32{+a}:
      %zero.and(32n, a) : {U32{Word.and(32n, Word.zero(32n), a)} == U32{_} : U32}
      {==}

def u32.xor.zero(a: U32) -> {U32.xor(a, 0) == a : U32}:
  match a:
    case U32{+a}:
      %xor.zero(32n, a) : {U32{Word.xor(32n, a, Word.zero(32n))} == U32{_} : U32}
      {==}

def u32.xor.back(a: U32, b: U32) -> {U32.xor(U32.xor(a, b), a) == b : U32}:
  match a b:
    case U32{+a} U32{+b}:
      %xor.back(32n, a, b) : {U32{Word.xor(32n, Word.xor(32n, a, b), a)} == U32{_} : U32}
      {==}

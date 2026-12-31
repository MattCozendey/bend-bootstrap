# The word of the pieces
# ======================
#
# The first lane says in one word where the pieces start (16 bits), how many they are (8 bits), and their class. Each other lane takes the three out of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/word.bend as Fw
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/floats/view.bend as Fv
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def W16() -> Data:
  Word(16n)

# a in the low bits, b in the high ones
def Two(a: W16(), b: W16()) -> U32:
  U32{Fw.cat(16n, 16n, a, b)}

def Up(+k: U32, +c: U32) -> U32:
  U32.or(U32.shln(k, 16n), U32.shln(c, 24n))

def Low(+x: U32) -> W16():
  Sd.Word.low(16n, 16n, Me.Word.of(x))

def High(+x: U32) -> W16():
  Sd.Word.high(16n, 16n, Me.Word.of(x))

# x has the number k above 16 bits, and the class c above 24
def Has(+x: U32, +k: U32, +c: U32) -> Data:
  Gc.And({U32.and(O.Right(x, 16n), 255) == k : U32}, {O.Right(x, 24n) == c : U32})

def Up.is(+k: U32, +c: U32) -> Data:
  Gc.And({Low(Up(k, c)) == Word.zero(16n) : W16()}, Has(Up(k, c), k, c))

def up(n: Nat, m: Nat, hn: Gc.Le(n, 63n), hm: Gc.Le(m, 3n)) -> Up.is(Gr.U(n), Gr.U(m)):
  match n m hn hm:
    case 0n 0n _ _:
      ({==}, ({==}, {==}))
    case 0n 1n _ _:
      ({==}, ({==}, {==}))
    case 0n 2n _ _:
      ({==}, ({==}, {==}))
    case 0n 3n _ _:
      ({==}, ({==}, {==}))
    case 1n 0n _ _:
      ({==}, ({==}, {==}))
    case 1n 1n _ _:
      ({==}, ({==}, {==}))
    case 1n 2n _ _:
      ({==}, ({==}, {==}))
    case 1n 3n _ _:
      ({==}, ({==}, {==}))
    case 2n 0n _ _:
      ({==}, ({==}, {==}))
    case 2n 1n _ _:
      ({==}, ({==}, {==}))
    case 2n 2n _ _:
      ({==}, ({==}, {==}))
    case 2n 3n _ _:
      ({==}, ({==}, {==}))
    case 3n 0n _ _:
      ({==}, ({==}, {==}))
    case 3n 1n _ _:
      ({==}, ({==}, {==}))
    case 3n 2n _ _:
      ({==}, ({==}, {==}))
    case 3n 3n _ _:
      ({==}, ({==}, {==}))
    case 4n 0n _ _:
      ({==}, ({==}, {==}))
    case 4n 1n _ _:
      ({==}, ({==}, {==}))
    case 4n 2n _ _:
      ({==}, ({==}, {==}))
    case 4n 3n _ _:
      ({==}, ({==}, {==}))
    case 5n 0n _ _:
      ({==}, ({==}, {==}))
    case 5n 1n _ _:
      ({==}, ({==}, {==}))
    case 5n 2n _ _:
      ({==}, ({==}, {==}))
    case 5n 3n _ _:
      ({==}, ({==}, {==}))
    case 6n 0n _ _:
      ({==}, ({==}, {==}))
    case 6n 1n _ _:
      ({==}, ({==}, {==}))
    case 6n 2n _ _:
      ({==}, ({==}, {==}))
    case 6n 3n _ _:
      ({==}, ({==}, {==}))
    case 7n 0n _ _:
      ({==}, ({==}, {==}))
    case 7n 1n _ _:
      ({==}, ({==}, {==}))
    case 7n 2n _ _:
      ({==}, ({==}, {==}))
    case 7n 3n _ _:
      ({==}, ({==}, {==}))
    case 8n 0n _ _:
      ({==}, ({==}, {==}))
    case 8n 1n _ _:
      ({==}, ({==}, {==}))
    case 8n 2n _ _:
      ({==}, ({==}, {==}))
    case 8n 3n _ _:
      ({==}, ({==}, {==}))
    case 9n 0n _ _:
      ({==}, ({==}, {==}))
    case 9n 1n _ _:
      ({==}, ({==}, {==}))
    case 9n 2n _ _:
      ({==}, ({==}, {==}))
    case 9n 3n _ _:
      ({==}, ({==}, {==}))
    case 10n 0n _ _:
      ({==}, ({==}, {==}))
    case 10n 1n _ _:
      ({==}, ({==}, {==}))
    case 10n 2n _ _:
      ({==}, ({==}, {==}))
    case 10n 3n _ _:
      ({==}, ({==}, {==}))
    case 11n 0n _ _:
      ({==}, ({==}, {==}))
    case 11n 1n _ _:
      ({==}, ({==}, {==}))
    case 11n 2n _ _:
      ({==}, ({==}, {==}))
    case 11n 3n _ _:
      ({==}, ({==}, {==}))
    case 12n 0n _ _:
      ({==}, ({==}, {==}))
    case 12n 1n _ _:
      ({==}, ({==}, {==}))
    case 12n 2n _ _:
      ({==}, ({==}, {==}))
    case 12n 3n _ _:
      ({==}, ({==}, {==}))
    case 13n 0n _ _:
      ({==}, ({==}, {==}))
    case 13n 1n _ _:
      ({==}, ({==}, {==}))
    case 13n 2n _ _:
      ({==}, ({==}, {==}))
    case 13n 3n _ _:
      ({==}, ({==}, {==}))
    case 14n 0n _ _:
      ({==}, ({==}, {==}))
    case 14n 1n _ _:
      ({==}, ({==}, {==}))
    case 14n 2n _ _:
      ({==}, ({==}, {==}))
    case 14n 3n _ _:
      ({==}, ({==}, {==}))
    case 15n 0n _ _:
      ({==}, ({==}, {==}))
    case 15n 1n _ _:
      ({==}, ({==}, {==}))
    case 15n 2n _ _:
      ({==}, ({==}, {==}))
    case 15n 3n _ _:
      ({==}, ({==}, {==}))
    case 16n 0n _ _:
      ({==}, ({==}, {==}))
    case 16n 1n _ _:
      ({==}, ({==}, {==}))
    case 16n 2n _ _:
      ({==}, ({==}, {==}))
    case 16n 3n _ _:
      ({==}, ({==}, {==}))
    case 17n 0n _ _:
      ({==}, ({==}, {==}))
    case 17n 1n _ _:
      ({==}, ({==}, {==}))
    case 17n 2n _ _:
      ({==}, ({==}, {==}))
    case 17n 3n _ _:
      ({==}, ({==}, {==}))
    case 18n 0n _ _:
      ({==}, ({==}, {==}))
    case 18n 1n _ _:
      ({==}, ({==}, {==}))
    case 18n 2n _ _:
      ({==}, ({==}, {==}))
    case 18n 3n _ _:
      ({==}, ({==}, {==}))
    case 19n 0n _ _:
      ({==}, ({==}, {==}))
    case 19n 1n _ _:
      ({==}, ({==}, {==}))
    case 19n 2n _ _:
      ({==}, ({==}, {==}))
    case 19n 3n _ _:
      ({==}, ({==}, {==}))
    case 20n 0n _ _:
      ({==}, ({==}, {==}))
    case 20n 1n _ _:
      ({==}, ({==}, {==}))
    case 20n 2n _ _:
      ({==}, ({==}, {==}))
    case 20n 3n _ _:
      ({==}, ({==}, {==}))
    case 21n 0n _ _:
      ({==}, ({==}, {==}))
    case 21n 1n _ _:
      ({==}, ({==}, {==}))
    case 21n 2n _ _:
      ({==}, ({==}, {==}))
    case 21n 3n _ _:
      ({==}, ({==}, {==}))
    case 22n 0n _ _:
      ({==}, ({==}, {==}))
    case 22n 1n _ _:
      ({==}, ({==}, {==}))
    case 22n 2n _ _:
      ({==}, ({==}, {==}))
    case 22n 3n _ _:
      ({==}, ({==}, {==}))
    case 23n 0n _ _:
      ({==}, ({==}, {==}))
    case 23n 1n _ _:
      ({==}, ({==}, {==}))
    case 23n 2n _ _:
      ({==}, ({==}, {==}))
    case 23n 3n _ _:
      ({==}, ({==}, {==}))
    case 24n 0n _ _:
      ({==}, ({==}, {==}))
    case 24n 1n _ _:
      ({==}, ({==}, {==}))
    case 24n 2n _ _:
      ({==}, ({==}, {==}))
    case 24n 3n _ _:
      ({==}, ({==}, {==}))
    case 25n 0n _ _:
      ({==}, ({==}, {==}))
    case 25n 1n _ _:
      ({==}, ({==}, {==}))
    case 25n 2n _ _:
      ({==}, ({==}, {==}))
    case 25n 3n _ _:
      ({==}, ({==}, {==}))
    case 26n 0n _ _:
      ({==}, ({==}, {==}))
    case 26n 1n _ _:
      ({==}, ({==}, {==}))
    case 26n 2n _ _:
      ({==}, ({==}, {==}))
    case 26n 3n _ _:
      ({==}, ({==}, {==}))
    case 27n 0n _ _:
      ({==}, ({==}, {==}))
    case 27n 1n _ _:
      ({==}, ({==}, {==}))
    case 27n 2n _ _:
      ({==}, ({==}, {==}))
    case 27n 3n _ _:
      ({==}, ({==}, {==}))
    case 28n 0n _ _:
      ({==}, ({==}, {==}))
    case 28n 1n _ _:
      ({==}, ({==}, {==}))
    case 28n 2n _ _:
      ({==}, ({==}, {==}))
    case 28n 3n _ _:
      ({==}, ({==}, {==}))
    case 29n 0n _ _:
      ({==}, ({==}, {==}))
    case 29n 1n _ _:
      ({==}, ({==}, {==}))
    case 29n 2n _ _:
      ({==}, ({==}, {==}))
    case 29n 3n _ _:
      ({==}, ({==}, {==}))
    case 30n 0n _ _:
      ({==}, ({==}, {==}))
    case 30n 1n _ _:
      ({==}, ({==}, {==}))
    case 30n 2n _ _:
      ({==}, ({==}, {==}))
    case 30n 3n _ _:
      ({==}, ({==}, {==}))
    case 31n 0n _ _:
      ({==}, ({==}, {==}))
    case 31n 1n _ _:
      ({==}, ({==}, {==}))
    case 31n 2n _ _:
      ({==}, ({==}, {==}))
    case 31n 3n _ _:
      ({==}, ({==}, {==}))
    case 32n 0n _ _:
      ({==}, ({==}, {==}))
    case 32n 1n _ _:
      ({==}, ({==}, {==}))
    case 32n 2n _ _:
      ({==}, ({==}, {==}))
    case 32n 3n _ _:
      ({==}, ({==}, {==}))
    case 33n 0n _ _:
      ({==}, ({==}, {==}))
    case 33n 1n _ _:
      ({==}, ({==}, {==}))
    case 33n 2n _ _:
      ({==}, ({==}, {==}))
    case 33n 3n _ _:
      ({==}, ({==}, {==}))
    case 34n 0n _ _:
      ({==}, ({==}, {==}))
    case 34n 1n _ _:
      ({==}, ({==}, {==}))
    case 34n 2n _ _:
      ({==}, ({==}, {==}))
    case 34n 3n _ _:
      ({==}, ({==}, {==}))
    case 35n 0n _ _:
      ({==}, ({==}, {==}))
    case 35n 1n _ _:
      ({==}, ({==}, {==}))
    case 35n 2n _ _:
      ({==}, ({==}, {==}))
    case 35n 3n _ _:
      ({==}, ({==}, {==}))
    case 36n 0n _ _:
      ({==}, ({==}, {==}))
    case 36n 1n _ _:
      ({==}, ({==}, {==}))
    case 36n 2n _ _:
      ({==}, ({==}, {==}))
    case 36n 3n _ _:
      ({==}, ({==}, {==}))
    case 37n 0n _ _:
      ({==}, ({==}, {==}))
    case 37n 1n _ _:
      ({==}, ({==}, {==}))
    case 37n 2n _ _:
      ({==}, ({==}, {==}))
    case 37n 3n _ _:
      ({==}, ({==}, {==}))
    case 38n 0n _ _:
      ({==}, ({==}, {==}))
    case 38n 1n _ _:
      ({==}, ({==}, {==}))
    case 38n 2n _ _:
      ({==}, ({==}, {==}))
    case 38n 3n _ _:
      ({==}, ({==}, {==}))
    case 39n 0n _ _:
      ({==}, ({==}, {==}))
    case 39n 1n _ _:
      ({==}, ({==}, {==}))
    case 39n 2n _ _:
      ({==}, ({==}, {==}))
    case 39n 3n _ _:
      ({==}, ({==}, {==}))
    case 40n 0n _ _:
      ({==}, ({==}, {==}))
    case 40n 1n _ _:
      ({==}, ({==}, {==}))
    case 40n 2n _ _:
      ({==}, ({==}, {==}))
    case 40n 3n _ _:
      ({==}, ({==}, {==}))
    case 41n 0n _ _:
      ({==}, ({==}, {==}))
    case 41n 1n _ _:
      ({==}, ({==}, {==}))
    case 41n 2n _ _:
      ({==}, ({==}, {==}))
    case 41n 3n _ _:
      ({==}, ({==}, {==}))
    case 42n 0n _ _:
      ({==}, ({==}, {==}))
    case 42n 1n _ _:
      ({==}, ({==}, {==}))
    case 42n 2n _ _:
      ({==}, ({==}, {==}))
    case 42n 3n _ _:
      ({==}, ({==}, {==}))
    case 43n 0n _ _:
      ({==}, ({==}, {==}))
    case 43n 1n _ _:
      ({==}, ({==}, {==}))
    case 43n 2n _ _:
      ({==}, ({==}, {==}))
    case 43n 3n _ _:
      ({==}, ({==}, {==}))
    case 44n 0n _ _:
      ({==}, ({==}, {==}))
    case 44n 1n _ _:
      ({==}, ({==}, {==}))
    case 44n 2n _ _:
      ({==}, ({==}, {==}))
    case 44n 3n _ _:
      ({==}, ({==}, {==}))
    case 45n 0n _ _:
      ({==}, ({==}, {==}))
    case 45n 1n _ _:
      ({==}, ({==}, {==}))
    case 45n 2n _ _:
      ({==}, ({==}, {==}))
    case 45n 3n _ _:
      ({==}, ({==}, {==}))
    case 46n 0n _ _:
      ({==}, ({==}, {==}))
    case 46n 1n _ _:
      ({==}, ({==}, {==}))
    case 46n 2n _ _:
      ({==}, ({==}, {==}))
    case 46n 3n _ _:
      ({==}, ({==}, {==}))
    case 47n 0n _ _:
      ({==}, ({==}, {==}))
    case 47n 1n _ _:
      ({==}, ({==}, {==}))
    case 47n 2n _ _:
      ({==}, ({==}, {==}))
    case 47n 3n _ _:
      ({==}, ({==}, {==}))
    case 48n 0n _ _:
      ({==}, ({==}, {==}))
    case 48n 1n _ _:
      ({==}, ({==}, {==}))
    case 48n 2n _ _:
      ({==}, ({==}, {==}))
    case 48n 3n _ _:
      ({==}, ({==}, {==}))
    case 49n 0n _ _:
      ({==}, ({==}, {==}))
    case 49n 1n _ _:
      ({==}, ({==}, {==}))
    case 49n 2n _ _:
      ({==}, ({==}, {==}))
    case 49n 3n _ _:
      ({==}, ({==}, {==}))
    case 50n 0n _ _:
      ({==}, ({==}, {==}))
    case 50n 1n _ _:
      ({==}, ({==}, {==}))
    case 50n 2n _ _:
      ({==}, ({==}, {==}))
    case 50n 3n _ _:
      ({==}, ({==}, {==}))
    case 51n 0n _ _:
      ({==}, ({==}, {==}))
    case 51n 1n _ _:
      ({==}, ({==}, {==}))
    case 51n 2n _ _:
      ({==}, ({==}, {==}))
    case 51n 3n _ _:
      ({==}, ({==}, {==}))
    case 52n 0n _ _:
      ({==}, ({==}, {==}))
    case 52n 1n _ _:
      ({==}, ({==}, {==}))
    case 52n 2n _ _:
      ({==}, ({==}, {==}))
    case 52n 3n _ _:
      ({==}, ({==}, {==}))
    case 53n 0n _ _:
      ({==}, ({==}, {==}))
    case 53n 1n _ _:
      ({==}, ({==}, {==}))
    case 53n 2n _ _:
      ({==}, ({==}, {==}))
    case 53n 3n _ _:
      ({==}, ({==}, {==}))
    case 54n 0n _ _:
      ({==}, ({==}, {==}))
    case 54n 1n _ _:
      ({==}, ({==}, {==}))
    case 54n 2n _ _:
      ({==}, ({==}, {==}))
    case 54n 3n _ _:
      ({==}, ({==}, {==}))
    case 55n 0n _ _:
      ({==}, ({==}, {==}))
    case 55n 1n _ _:
      ({==}, ({==}, {==}))
    case 55n 2n _ _:
      ({==}, ({==}, {==}))
    case 55n 3n _ _:
      ({==}, ({==}, {==}))
    case 56n 0n _ _:
      ({==}, ({==}, {==}))
    case 56n 1n _ _:
      ({==}, ({==}, {==}))
    case 56n 2n _ _:
      ({==}, ({==}, {==}))
    case 56n 3n _ _:
      ({==}, ({==}, {==}))
    case 57n 0n _ _:
      ({==}, ({==}, {==}))
    case 57n 1n _ _:
      ({==}, ({==}, {==}))
    case 57n 2n _ _:
      ({==}, ({==}, {==}))
    case 57n 3n _ _:
      ({==}, ({==}, {==}))
    case 58n 0n _ _:
      ({==}, ({==}, {==}))
    case 58n 1n _ _:
      ({==}, ({==}, {==}))
    case 58n 2n _ _:
      ({==}, ({==}, {==}))
    case 58n 3n _ _:
      ({==}, ({==}, {==}))
    case 59n 0n _ _:
      ({==}, ({==}, {==}))
    case 59n 1n _ _:
      ({==}, ({==}, {==}))
    case 59n 2n _ _:
      ({==}, ({==}, {==}))
    case 59n 3n _ _:
      ({==}, ({==}, {==}))
    case 60n 0n _ _:
      ({==}, ({==}, {==}))
    case 60n 1n _ _:
      ({==}, ({==}, {==}))
    case 60n 2n _ _:
      ({==}, ({==}, {==}))
    case 60n 3n _ _:
      ({==}, ({==}, {==}))
    case 61n 0n _ _:
      ({==}, ({==}, {==}))
    case 61n 1n _ _:
      ({==}, ({==}, {==}))
    case 61n 2n _ _:
      ({==}, ({==}, {==}))
    case 61n 3n _ _:
      ({==}, ({==}, {==}))
    case 62n 0n _ _:
      ({==}, ({==}, {==}))
    case 62n 1n _ _:
      ({==}, ({==}, {==}))
    case 62n 2n _ _:
      ({==}, ({==}, {==}))
    case 62n 3n _ _:
      ({==}, ({==}, {==}))
    case 63n 0n _ _:
      ({==}, ({==}, {==}))
    case 63n 1n _ _:
      ({==}, ({==}, {==}))
    case 63n 2n _ _:
      ({==}, ({==}, {==}))
    case 63n 3n _ _:
      ({==}, ({==}, {==}))
    case 64n+(+n) +m h _:
      K.ff(Up.is(Gr.U(64n+n), Gr.U(m)), h)
    case +n 4n+(+m) _ h:
      K.ff(Up.is(Gr.U(n), Gr.U(4n+m)), h)

def word.id(x: U32) -> {U32{Me.Word.of(x)} == x : U32}:
  match x:
    case U32{_}:
      {==}

def eta(+x: U32) -> {x == Two(Low(x), High(x)) : U32}:
  %word.id(x) : {_ == Two(Low(x), High(x)) : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Me.Word.of(x), Fw.cat(16n, 16n, Low(x), High(x)), Equal.sym(Word(32n), Fw.cat(16n, 16n, Low(x), High(x)), Me.Word.of(x), Fw.cat.eta(16n, 16n, Me.Word.of(x))))

# a number of 16 bits
def low.word(+p: U32, +h: Gc.Le(U32.to_nat(p), U32.to_nat(65535))) -> {p == Two(Low(p), Word.zero(16n)) : U32}:
  +a = U32.to_nat(p)
  +e = {(%Ar.as.nat(p) : {U32.and(_, 65535) == _ : U32}; Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Nu.from(32n, a), Fw.cat(16n, 16n, Fw.ones(16n), Word.zero(16n))), Nu.from(32n, a), Fv.mask(16n, 16n, 0n, a, Nu.fits.le(16n, a, U32.to_nat(65535), h, {==})))) : {U32.and(p, 65535) == p : U32}}
  +l = Low(p)
  +g = High(p)
  Equal.trans(U32, p, U32.and(p, 65535), Two(l, Word.zero(16n)), Equal.sym(U32, U32.and(p, 65535), p, e), (%Equal.sym(U32, p, Two(l, g), eta(p)) : {U32.and(_, 65535) == Two(l, Word.zero(16n)) : U32};
    Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Fw.cat(16n, 16n, l, g), Fw.cat(16n, 16n, Fw.ones(16n), Word.zero(16n))), Fw.cat(16n, 16n, l, Word.zero(16n)), Fw.mask.low(16n, 16n, l, g))))

def join(+a: W16(), +b: W16()) -> {U32.or(Two(a, Word.zero(16n)), Two(Word.zero(16n), b)) == Two(a, b) : U32}:
  %Fw.or.zero(16n, a) : {U32.or(Two(a, Word.zero(16n)), Two(Word.zero(16n), b)) == Two(_, b) : U32}
  %Fw.zero.or(16n, b) : {U32.or(Two(a, Word.zero(16n)), Two(Word.zero(16n), b)) == Two(Word.or(16n, a, Word.zero(16n)), _) : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, Fw.cat(16n, 16n, a, Word.zero(16n)), Fw.cat(16n, 16n, Word.zero(16n), b)), Fw.cat(16n, 16n, Word.or(16n, a, Word.zero(16n)), Word.or(16n, Word.zero(16n), b)), Fw.or.cat(16n, 16n, a, Word.zero(16n), Word.zero(16n), b))

# the high bits do not see the low ones
def shifts(a: W16(), b: W16()) -> Gc.And({O.Right(Two(a, b), 16n) == O.Right(Two(Word.zero(16n), b), 16n) : U32}, {O.Right(Two(a, b), 24n) == O.Right(Two(Word.zero(16n), b), 24n) : U32}):
  match a b:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WNil{}}}}}}}}}}}}}}}}} WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WNil{}}}}}}}}}}}}}}}}}:
      ({==}, {==})

def Word.of(+p: U32, +k: U32, +c: U32) -> U32:
  U32.or(p, Up(k, c))

def Told(+x: U32, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And({U32.and(x, 65535) == p : U32}, Has(x, k, c))

def told.of(+a: W16(), +b: W16(), +p: U32, +k: U32, +c: U32, +ep: {p == Two(a, Word.zero(16n)) : U32}, +ex: {Up(k, c) == Two(Word.zero(16n), b) : U32}, h: Has(Up(k, c), k, c), s: Gc.And({O.Right(Two(a, b), 16n) == O.Right(Two(Word.zero(16n), b), 16n) : U32}, {O.Right(Two(a, b), 24n) == O.Right(Two(Word.zero(16n), b), 24n) : U32})) -> Told(Word.of(p, k, c), p, k, c):
  match h s:
    case Tuple{h1, h2} Tuple{+s1, +s2}:
      +e = {Equal.trans(U32, Word.of(p, k, c), U32.or(Two(a, Word.zero(16n)), Two(Word.zero(16n), b)), Two(a, b), K.cong2(U32, U32, U32, x => y => U32.or(x, y), p, Two(a, Word.zero(16n)), Up(k, c), Two(Word.zero(16n), b), ep, ex), join(a, b)) : {Word.of(p, k, c) == Two(a, b) : U32}}
      %Equal.sym(U32, Word.of(p, k, c), Two(a, b), e) : Told(_, p, k, c)
      ((%Equal.sym(U32, p, Two(a, Word.zero(16n)), ep) : {U32.and(Two(a, b), 65535) == _ : U32}; Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Fw.cat(16n, 16n, a, b), Fw.cat(16n, 16n, Fw.ones(16n), Word.zero(16n))), Fw.cat(16n, 16n, a, Word.zero(16n)), Fw.mask.low(16n, 16n, a, b))),
        ((%Equal.sym(U32, O.Right(Two(a, b), 16n), O.Right(Two(Word.zero(16n), b), 16n), s1) : {U32.and(_, 255) == k : U32}; %ex : {U32.and(O.Right(_, 16n), 255) == k : U32}; h1), (%Equal.sym(U32, O.Right(Two(a, b), 24n), O.Right(Two(Word.zero(16n), b), 24n), s2) : {_ == c : U32}; %ex : {O.Right(_, 24n) == c : U32}; h2)))

def told.up(+p: U32, +k: U32, +c: U32, +hp: Gc.Le(U32.to_nat(p), U32.to_nat(65535)), u: Up.is(k, c)) -> Told(Word.of(p, k, c), p, k, c):
  match u:
    case (+l, h):
      +x = Up(k, c)
      told.of(Low(p), High(x), p, k, c, low.word(p, hp), (%l : {x == Two(_, High(x)) : U32}; eta(x)), h, shifts(Low(p), High(x)))

# LEMMA: the three are in the word
def told(+p: U32, +k: U32, +c: U32, +hp: Gc.Le(U32.to_nat(p), U32.to_nat(65535)), +hk: Gc.Le(U32.to_nat(k), 63n), +hc: Gc.Le(U32.to_nat(c), 3n)) -> Told(Word.of(p, k, c), p, k, c):
  told.up(p, k, c, hp, (%Ar.as.nat(k) : Up.is(_, c); %Ar.as.nat(c) : Up.is(Gr.U(U32.to_nat(k)), _); up(U32.to_nat(k), U32.to_nat(c), hk, hc)))

# the word of the state, with pieces and without
def many(+p: U32, +k: U32, +c: U32) -> {N.Pieces.word(G.Mode.many(), p, k, c) == Word.of(p, k, c) : U32}:
  {==}

# Link: the tests of a kind
# =========================
#
# The kind of a word (Lk.Wd.kind) says what the test of Native says.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./flat.bend as Ft
import ./rel.bend as Re
import ./look.bend as Lk
import ./range.bend as Ra
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../Spirv/Link/proofs/terms.bend as Te

# Words
# -----

# a and b are the same
def Same(a: Bool, b: Bool) -> Bool:
  match a:
    case False{}:
      Bool.not(b)
    case True{}:
      b

def same(a: Bool, b: Bool, h: K.Yes(Same(a, b))) -> {a == b : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case True{} True{}:
      {==}
    case False{} True{}:
      K.ff({a == b : Bool}, h)
    case True{} False{}:
      K.ff({a == b : Bool}, h)

# Each table is a def without parameters, where the Lean kernel shares what it computes.

def Least(n: Nat) -> Bool:
  U32.is_le(18, Em.Kind.word(n))

def word.least(+m: Nat, h: K.Yes(Nat.is_le(m, 32n))) -> K.Yes(U32.is_le(18, Em.Kind.word(m))):
  K.each(~Least, 32n, m, {==}, h)

def Most(n: Nat) -> Bool:
  U32.is_lt(Em.Kind.word(n), 64)

def word.most(+m: Nat, h: K.Yes(Nat.is_le(m, 32n))) -> K.Yes(U32.is_lt(Em.Kind.word(m), 64)):
  K.each(~Most, 32n, m, {==}, h)

# the kinds below 18 are of no Word
def word.ne(+m: Nat, +j: U32, h: K.Yes(Nat.is_le(m, 32n)), hj: K.Yes(U32.is_lt(j, 18))) -> K.No(U32.is_eq(Em.Kind.word(m), j)):
  Q.eq.sym(j, Em.Kind.word(m), False{}, Q.lt.ne(j, Em.Kind.word(m), Q.lt.le.trans(j, 18, Em.Kind.word(m), hj, word.least(m, h))))

# each size of Words has its own kind
def word.eq(+m: Nat, +j: Nat, +h: K.Yes(Nat.is_le(m, 32n)), +g: K.Yes(Nat.is_le(j, 32n))) -> {U32.is_eq(Em.Kind.word(m), Em.Kind.word(j)) == Nat.is_eq(m, j) : Bool}:
  %Equal.sym(U32, Em.Kind.word(m), U.U(18n+m), U.add(18n, m)) : {U32.is_eq(_, Em.Kind.word(j)) == Nat.is_eq(m, j) : Bool}
  %Equal.sym(U32, Em.Kind.word(j), U.U(18n+j), U.add(18n, j)) : {U32.is_eq(U.U(18n+m), _) == Nat.is_eq(m, j) : Bool}
  %Equal.sym(Cmp, U32.cmp(U.U(18n+m), U.U(18n+j)), Nat.cmp(18n+m, 18n+j), U.cmp(18n+m, 18n+j, N.fits.le(32n, 18n+m, 50n, h, {==}), N.fits.le(32n, 18n+j, 50n, g, {==}))) : {Cmp.is_eq(_) == Nat.is_eq(m, j) : Bool}
  {==}

def size(-n: Nu.Nums, +m: Nat, -x: Word(m), o: Re.Ok(n, Nt.Wd.word{m, x})) -> K.Yes(Nat.is_le(m, 32n)):
  (e, _) = o
  Lk.word.fits(m, x, Nt.Wd.word{m, x}, e)

def No.pair(n: Nat) -> Bool:
  Bool.not(Ra.Range(Em.Kind.word(n), 6, 3))

def No.live(n: Nat) -> Bool:
  Bool.not(Ra.Range(Em.Kind.word(n), 7, 2))

def Con.is(+n: Nat) -> Bool:
  Same(Ra.Range(Em.Kind.word(n), 19, 32), Nat.is_lt(0n, n))

def Con.is.one(n: Nat) -> Bool:
  Con.is(n)


def Room.is(+n: Nat) -> Bool:
  Same(Ra.Range(Em.Kind.word(n), 18, 32), Nat.is_lt(n, 32n))

def Room.is.one(n: Nat) -> Bool:
  Room.is(n)


# the first word of a cell is not the mark of a moved one
def bit1(x: U32) -> Bool:
  match x:
    case U32{WCon{_, WCon{b, _}}}:
      b

def hdr.bit(x: U32) -> K.Yes(bit1(U32.or(15, U32.shln(x, 6n)))):
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# Tests
# -----

def fun(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.fun{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.is_eq.of5(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 10), False{}, Re.lab.ne(n, k, 10, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw658}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw659}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw660}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw661}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw662}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw663}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw664}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 10), False{}, Re.lab.ne(n, k, 10, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 10), False{}, Re.lab.ne(n, k, 10, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 10), False{}, word.ne(c, 10, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.is_eq.of5(n, w), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.is_eq.of5(n, w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.is_eq.of5(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.is_eq.of5(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.is_eq.of5(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.is_eq.of5(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.is_eq.of5(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.is_eq.of5(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.is_eq.of5(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw665}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 10), False{}, Re.arr.ne(n, a, s, k, uw665, 10, o, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)

def exp(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.exp{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.is_eq.of6(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 11), False{}, Re.lab.ne(n, k, 11, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw667}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw668}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw669}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw670}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw671}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw672}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw673}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 11), False{}, Re.lab.ne(n, k, 11, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 11), False{}, Re.lab.ne(n, k, 11, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 11), False{}, word.ne(c, 11, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.is_eq.of6(n, w), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.is_eq.of6(n, w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.is_eq.of6(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.is_eq.of6(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.is_eq.of6(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.is_eq.of6(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.is_eq.of6(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.is_eq.of6(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.is_eq.of6(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw674}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 11), False{}, Re.arr.ne(n, a, s, k, uw674, 11, o, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)

def is_lab(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_lab{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.is_eq.of7(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 5), False{}, Re.lab.ne(n, k, 5, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw676}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw677}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw678}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw679}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw680}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw681}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw682}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 5), False{}, Re.lab.ne(n, k, 5, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 5), False{}, Re.lab.ne(n, k, 5, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 5), False{}, word.ne(c, 5, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.is_eq.of7(n, w), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.is_eq.of7(n, w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.is_eq.of7(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.is_eq.of7(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.is_eq.of7(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.is_eq.of7(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.is_eq.of7(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.is_eq.of7(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.is_eq.of7(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw683}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 5), False{}, Re.arr.ne(n, a, s, k, uw683, 5, o, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)

def con(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.con{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.is_eq.of8(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 9), False{}, Re.lab.ne(n, k, 9, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw685}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw686}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw687}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw688}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw689}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw690}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw691}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 9), False{}, Re.lab.ne(n, k, 9, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 9), False{}, Re.lab.ne(n, k, 9, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 9), False{}, word.ne(c, 9, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.is_eq.of8(n, w), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.is_eq.of8(n, w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.is_eq.of8(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.is_eq.of8(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.is_eq.of8(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.is_eq.of8(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.is_eq.of8(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.is_eq.of8(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.is_eq.of8(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw692}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 9), False{}, Re.arr.ne(n, a, s, k, uw692, 9, o, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)

def pair.q0(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.is_eq.of9(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 6), False{}, Re.lab.ne(n, k, 6, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw694}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw695}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw696}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw697}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw698}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw699}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw700}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 6), False{}, Re.lab.ne(n, k, 6, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 6), False{}, Re.lab.ne(n, k, 6, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 6), False{}, word.ne(c, 6, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Lk.is_eq.of9(n, w), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.is_eq.of9(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.is_eq.of9(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.is_eq.of9(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.is_eq.of9(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.is_eq.of9(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.is_eq.of9(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.is_eq.of9(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw701}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 6), False{}, Re.arr.ne(n, a, s, k, uw701, 6, o, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)

def pair.q1(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.is_eq.of10(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 7), False{}, Re.lab.ne(n, k, 7, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw703}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw704}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw705}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw706}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw707}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw708}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw709}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 7), False{}, Re.lab.ne(n, k, 7, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 7), False{}, Re.lab.ne(n, k, 7, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 7), False{}, word.ne(c, 7, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Lk.is_eq.of10(n, w), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.is_eq.of10(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.is_eq.of10(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.is_eq.of10(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.is_eq.of10(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.is_eq.of10(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.is_eq.of10(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.is_eq.of10(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw710}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 7), False{}, Re.arr.ne(n, a, s, k, uw710, 7, o, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)

def pair.q2(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.is_eq.of11(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 8), False{}, Re.lab.ne(n, k, 8, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw712}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw713}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw714}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw715}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw716}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw717}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw718}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 8), False{}, Re.lab.ne(n, k, 8, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 8), False{}, Re.lab.ne(n, k, 8, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 8), False{}, word.ne(c, 8, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Lk.is_eq.of11(n, w), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.is_eq.of11(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.is_eq.of11(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.is_eq.of11(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.is_eq.of11(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.is_eq.of11(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.is_eq.of11(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.is_eq.of11(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw719}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 8), False{}, Re.arr.ne(n, a, s, k, uw719, 8, o, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)

def nat(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.nat{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.is_eq.of4(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 16), False{}, Re.lab.ne(n, k, 16, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw721}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw722}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw723}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw724}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw725}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw726}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw727}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 16), False{}, Re.lab.ne(n, k, 16, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 16), False{}, Re.lab.ne(n, k, 16, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 16), False{}, word.ne(c, 16, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.is_eq.of4(n, w), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.is_eq.of4(n, w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.is_eq.of4(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.is_eq.of4(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.is_eq.of4(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.is_eq.of4(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.is_eq.of4(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.is_eq.of4(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.is_eq.of4(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw728}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 16), False{}, Re.arr.ne(n, a, s, k, uw728, 16, o, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)

def u32(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.u32{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.is_eq.of2(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 17), False{}, Re.lab.ne(n, k, 17, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw730}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw731}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw732}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw733}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw734}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw735}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw736}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 17), False{}, Re.lab.ne(n, k, 17, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 17), False{}, Re.lab.ne(n, k, 17, mk, u, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 17), False{}, word.ne(c, 17, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.is_eq.of2(n, w), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.is_eq.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.is_eq.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.is_eq.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.is_eq.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.is_eq.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.is_eq.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.is_eq.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.is_eq.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw737}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 17), False{}, Re.arr.ne(n, a, s, k, uw737, 17, o, {==})) : {_ == b : Bool}
      K.inj.of2(b, e)

def is_pair(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_pair{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 6, 3), False{}, Ra.lab(n, k, 6n, 3n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw739}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw740}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw741}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw742}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw743}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw744}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw745}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 6, 3), False{}, Ra.lab(n, k, 6n, 3n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 6, 3), False{}, Ra.lab(n, k, 6n, 3n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, Ra.Range(Em.Kind.word(c), 6, 3), False{}, K.not.t(Ra.Range(Em.Kind.word(c), 6, 3), K.each(~No.pair, 32n, c, {==}, size(n, c, x0, o)))) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw746}:
      %Equal.sym(Bool, Ra.Range(Em.Flat.kind(s, k), 6, 3), False{}, Ra.past(Em.Flat.kind(s, k), 6n, 3n, Re.arr.big(n, a, s, k, uw746, o), {==}, {==}, r => {==})) : {_ == b : Bool}
      K.inj.of2(b, e)

def live(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.live{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 7, 2), False{}, Ra.lab(n, k, 7n, 2n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw748}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw749}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw750}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw751}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw752}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw753}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw754}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 7, 2), False{}, Ra.lab(n, k, 7n, 2n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 7, 2), False{}, Ra.lab(n, k, 7n, 2n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, Ra.Range(Em.Kind.word(c), 7, 2), False{}, K.not.t(Ra.Range(Em.Kind.word(c), 7, 2), K.each(~No.live, 32n, c, {==}, size(n, c, x0, o)))) : {_ == b : Bool}
      K.inj.of2(b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw755}:
      %Equal.sym(Bool, Ra.Range(Em.Flat.kind(s, k), 7, 2), False{}, Ra.past(Em.Flat.kind(s, k), 7n, 2n, Re.arr.big(n, a, s, k, uw755, o), {==}, {==}, r => {==})) : {_ == b : Bool}
      K.inj.of2(b, e)

def fwd(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.fwd{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.is_eq.of3(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw756}:
      (_, h) = o
      (u, _) = h
      %K.inj.of2(b, e) : {Lk.is_eq.of3(n, w) == _ : Bool}
      Re.lab.ne(n, k, 13, mk, u, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw757}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw758}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw759}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw760}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw761}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw762}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw763}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {Lk.is_eq.of3(n, w) == _ : Bool}
      Re.lab.ne(n, k, 13, mk, u, {==})
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {Lk.is_eq.of3(n, w) == _ : Bool}
      Re.lab.ne(n, k, 13, mk, u, {==})
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.word{+c, +x0}:
      %K.inj.of2(b, e) : {Lk.is_eq.of3(n, w) == _ : Bool}
      word.ne(c, 13, size(n, c, x0, o), {==})
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.is_eq.of3(n, w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      %K.inj.of2(b, e) : {Lk.is_eq.of3(n, w) == _ : Bool}
      By.bool.of(U32.is_eq(Em.Kind.hdr(c), 13), b2 => K.No(b2), e2 => (%hdr.bit(U32.from_nat(c)) : K.No(_); (%Q.eq.of(Em.Kind.hdr(c), 13, e2) : {bit1(Em.Kind.hdr(c)) == bit1(_) : Bool}; {==})), e2 => {==})
    case Nt.Wd.fwd{+a}:
      K.some.inj(Bool, Lk.is_eq.of3(n, w), b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.is_eq.of3(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.is_eq.of3(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.is_eq.of3(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.is_eq.of3(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.is_eq.of3(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw764}:
      %K.inj.of2(b, e) : {Lk.is_eq.of3(n, w) == _ : Bool}
      Re.arr.ne(n, a, s, k, uw764, 13, o, {==})

def word(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +j: Nat, +hj: K.Yes(Nat.is_le(j, 32n)), +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.word{j}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.is_eq.word(n, w, j) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw765}:
      (_, h) = o
      (u, _) = h
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Re.lab.ne(n, k, Em.Kind.word(j), mk, u, word.most(j, hj))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw766}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw767}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw768}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw769}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw770}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw771}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw772}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Re.lab.ne(n, k, Em.Kind.word(j), mk, u, word.most(j, hj))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Re.lab.ne(n, k, Em.Kind.word(j), mk, u, word.most(j, hj))
    case Nt.Wd.lab{+k}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.rfl{}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.opq{}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.nil{}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.nat{+c}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.word{+c, +x0}:
      %K.some.inj(Bool, Nat.is_eq(c, j), b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      word.eq(c, j, size(n, c, x0, o), hj)
    case Nt.Wd.u32{+x0}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.fun{+f}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.exp{+f}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, w), False{}, word.ne(j, Lk.Wd.kind(n, w), hj, {==}))
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.is_eq.word(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.is_eq.word(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.is_eq.word(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.is_eq.word(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.is_eq.word(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.is_eq.word(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.is_eq.word(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.is_eq.word(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw773}:
      %K.inj.of2(b, e) : {Lk.is_eq.word(n, w, j) == _ : Bool}
      Re.arr.ne(n, a, s, k, uw773, Em.Kind.word(j), o, word.most(j, hj))

def is_ctor(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_ctor{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.not.of2(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw774}:
      (_, h) = o
      (u, _) = h
      %K.inj.of3(b, e) : {Lk.not.of2(n, w) == _ : Bool}
      K.not.f(U32.is_lt(Nu.Lab(n, k), 16), Q.lt.not(16, Nu.Lab(n, k), Re.lab.past(n, k, 16, mk, u, {==})))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw775}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw776}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw777}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw778}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw779}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw780}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw781}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %K.inj.of3(b, e) : {Lk.not.of2(n, w) == _ : Bool}
      K.not.f(U32.is_lt(Nu.Lab(n, k), 16), Q.lt.not(16, Nu.Lab(n, k), Re.lab.past(n, k, 16, mk, u, {==})))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %K.inj.of3(b, e) : {Lk.not.of2(n, w) == _ : Bool}
      K.not.f(U32.is_lt(Nu.Lab(n, k), 16), Q.lt.not(16, Nu.Lab(n, k), Re.lab.past(n, k, 16, mk, u, {==})))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), 16)), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      %K.inj.of3(b, e) : {Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), 16)) == _ : Bool}
      K.not.f(U32.is_lt(Em.Kind.word(1n+c), 16), Q.lt.not(16, Em.Kind.word(1n+c), Q.lt.le.trans(16, 18, Em.Kind.word(1n+c), {==}, word.least(1n+c, size(n, 1n+c, WCon{b0, x0}, o)))))
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.not.of2(n, w), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.not.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.not.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.not.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.not.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.not.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.not.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.not.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.not.of2(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw782}:
      %K.inj.of3(b, e) : {Lk.not.of2(n, w) == _ : Bool}
      K.not.f(U32.is_lt(Em.Flat.kind(s, k), 16), Q.lt.not(16, Em.Flat.kind(s, k), Ft.past(16, s, k, Re.arr.fits(n, a, s, k, uw782, o), Q.lt.trans(16, 64, 16777216, {==}, {==}))))

def data(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.data{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.Bit.flags(w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw783}:
      (_, h) = o
      (_, h2) = h
      (_, h3) = h2
      %K.some.inj(Bool, d, b, e) : {Lk.Bit.flags(w) == _ : Bool}
      Tg.owned.data(uw783, d, c, h3)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw784}:
      %K.some.inj(Bool, d, b, e) : {Lk.Bit.flags(w) == _ : Bool}
      Tg.owned.data(uw784, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw785}:
      %K.some.inj(Bool, d, b, e) : {Lk.Bit.flags(w) == _ : Bool}
      Tg.owned.data(uw785, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw786}:
      %K.some.inj(Bool, d, b, e) : {Lk.Bit.flags(w) == _ : Bool}
      Tg.owned.data(uw786, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw787}:
      %K.some.inj(Bool, d, b, e) : {Lk.Bit.flags(w) == _ : Bool}
      Tg.owned.data(uw787, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw788}:
      %K.some.inj(Bool, d, b, e) : {Lk.Bit.flags(w) == _ : Bool}
      Tg.owned.data(uw788, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw789}:
      %K.some.inj(Bool, d, b, e) : {Lk.Bit.flags(w) == _ : Bool}
      Tg.owned.data(uw789, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw790}:
      %K.some.inj(Bool, d, b, e) : {Lk.Bit.flags(w) == _ : Bool}
      Tg.owned.data(uw790, d, 0n, {==})
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.word{+c, +x0}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.Bit.flags(w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.Bit.flags(w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.Bit.flags(w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.Bit.flags(w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.Bit.flags(w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.Bit.flags(w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.Bit.flags(w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.Bit.flags(w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      K.some.inj(Bool, Lk.Bit.flags(w), b, e)

def unique(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.unique{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.Bit.flags2(w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw783}:
      (_, h) = o
      (_, h2) = h
      (_, h3) = h2
      %K.some.inj(Bool, uw783, b, e) : {Lk.Bit.flags2(w) == _ : Bool}
      Tg.owned.unique(uw783, d, c, h3)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw784}:
      %K.some.inj(Bool, uw784, b, e) : {Lk.Bit.flags2(w) == _ : Bool}
      Tg.owned.unique(uw784, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw785}:
      %K.some.inj(Bool, uw785, b, e) : {Lk.Bit.flags2(w) == _ : Bool}
      Tg.owned.unique(uw785, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw786}:
      %K.some.inj(Bool, uw786, b, e) : {Lk.Bit.flags2(w) == _ : Bool}
      Tg.owned.unique(uw786, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw787}:
      %K.some.inj(Bool, uw787, b, e) : {Lk.Bit.flags2(w) == _ : Bool}
      Tg.owned.unique(uw787, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw788}:
      %K.some.inj(Bool, uw788, b, e) : {Lk.Bit.flags2(w) == _ : Bool}
      Tg.owned.unique(uw788, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw789}:
      %K.some.inj(Bool, uw789, b, e) : {Lk.Bit.flags2(w) == _ : Bool}
      Tg.owned.unique(uw789, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw790}:
      %K.some.inj(Bool, uw790, b, e) : {Lk.Bit.flags2(w) == _ : Bool}
      Tg.owned.unique(uw790, d, 0n, {==})
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.word{+c, +x0}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.Bit.flags2(w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Lk.Bit.flags2(w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Lk.Bit.flags2(w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.Bit.flags2(w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.Bit.flags2(w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.Bit.flags2(w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.Bit.flags2(w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.Bit.flags2(w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      K.some.inj(Bool, Lk.Bit.flags2(w), b, e)

def ptr(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.ptr{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.Bit.flags3(w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw792}:
      (_, h) = o
      (_, h2) = h
      (_, h3) = h2
      %K.inj.of3(b, e) : {Lk.Bit.flags3(w) == _ : Bool}
      Tg.owned.ptr(uw792, d, c, h3)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw793}:
      %K.inj.of3(b, e) : {Lk.Bit.flags3(w) == _ : Bool}
      Tg.owned.ptr(uw793, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw794}:
      %K.inj.of3(b, e) : {Lk.Bit.flags3(w) == _ : Bool}
      Tg.owned.ptr(uw794, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw795}:
      %K.inj.of3(b, e) : {Lk.Bit.flags3(w) == _ : Bool}
      Tg.owned.ptr(uw795, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw796}:
      %K.inj.of3(b, e) : {Lk.Bit.flags3(w) == _ : Bool}
      Tg.owned.ptr(uw796, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw797}:
      %K.inj.of3(b, e) : {Lk.Bit.flags3(w) == _ : Bool}
      Tg.owned.ptr(uw797, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw798}:
      %K.inj.of3(b, e) : {Lk.Bit.flags3(w) == _ : Bool}
      Tg.owned.ptr(uw798, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw799}:
      %K.inj.of3(b, e) : {Lk.Bit.flags3(w) == _ : Bool}
      Tg.owned.ptr(uw799, d, 0n, {==})
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.word{+c, +x0}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Lk.Bit.flags3(w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.fwd{+a}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Lk.Bit.flags3(w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Lk.Bit.flags3(w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Lk.Bit.flags3(w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Lk.Bit.flags3(w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Lk.Bit.flags3(w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      K.some.inj(Bool, Lk.Bit.flags3(w), b, e)

def hdr.less.bits(a: Word(18n)) -> K.Yes(U32.is_lt(U32.or(15, U32.shln(U32{W.cat(18n, 14n, a, Word.zero(14n))}, 6n)), 16777216)):
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}:
      {==}

def arr(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.arr{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ft.Has(Lk.Wd.kind(n, w)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw801}:
      (_, h) = o
      (u, _) = h
      %K.inj.of2(b, e) : {Ft.Has(Lk.Wd.kind(n, w)) == _ : Bool}
      Ft.has.no(Nu.Lab(n, k), Nu.below(n, k, mk))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw802}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw803}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw804}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw805}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw806}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw807}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw808}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {Ft.Has(Lk.Wd.kind(n, w)) == _ : Bool}
      Ft.has.no(Nu.Lab(n, k), Nu.below(n, k, mk))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {Ft.Has(Lk.Wd.kind(n, w)) == _ : Bool}
      Ft.has.no(Nu.Lab(n, k), Nu.below(n, k, mk))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.word{+c, +x0}:
      %K.inj.of2(b, e) : {Ft.Has(Lk.Wd.kind(n, w)) == _ : Bool}
      Ft.has.no(Em.Kind.word(c), Q.lt.trans(Em.Kind.word(c), 64, 16777216, word.most(c, size(n, c, x0, o)), {==}))
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, w)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      (_, u) = o
      %K.inj.of2(b, e) : {Ft.Has(Lk.Wd.kind(n, w)) == _ : Bool}
      Ft.has.no(Em.Kind.hdr(c), (%Equal.sym(U32, U32.from_nat(c), U32{N.from(32n, c)}, N.u32.from(c)) : K.Yes(U32.is_lt(U32.or(15, U32.shln(_, 6n)), 16777216)); %N.pad(c, 18n, 14n, u) : K.Yes(U32.is_lt(U32.or(15, U32.shln(U32{_}, 6n)), 16777216)); %Equal.sym(Word(32n), Sd.Word.pad(18n, 14n, N.from(18n, c)), W.cat(18n, 14n, N.from(18n, c), Word.zero(14n)), W.pad.cat(18n, 14n, N.from(18n, c))) : K.Yes(U32.is_lt(U32.or(15, U32.shln(U32{_}, 6n)), 16777216)); hdr.less.bits(N.from(18n, c))))
    case Nt.Wd.fwd{+a}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, w)), b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, w)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, w)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, w)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, w)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, w)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw809}:
      %K.inj.of3(b, e) : {Ft.Has(Lk.Wd.kind(n, w)) == _ : Bool}
      Ft.any(x => K.Yes(Ft.Has(x)), Te.from_nat.of4(s, k), Ft.fits(s, k, Re.arr.fits(n, a, s, k, uw809, o)), a2 => (%Equal.sym(U32, U32.shrn(Ft.High(a2), 24n), U32{W.cat(8n, 24n, Ft.Top(), Word.zero(24n))}, Ft.shr(a2, Ft.Top())) : K.Yes(U32.is_eq(_, 1)); {==}))

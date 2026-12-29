# Link: the tests of a kind
# =========================
#
# The kind of a word (Lk.Wd.kind) says what the test of Native says.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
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
import ./words.bend as Wo
import ../../../../Shared/proofs/u32.bend as U321

# Words
# -----

# a and b are the same
def Same(a: Bool, b: Bool) -> Bool:
  match a:
    case False{}:
      Bool.not(b)
    case True{}:
      b

def same(a: Bool, b: Bool, h: {Same(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case True{} True{}:
      {==}
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)

# Each table is a def without parameters, where the Lean kernel shares what it computes.

def Least(n: Nat) -> Bool:
  U32.is_le(18, Em.Kind.word(n))

def word.least.all() -> {Wo.Each(~Least, 32n, 0n) == True{} : Bool}:
  {==}

def word.least(+m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_le(18, Em.Kind.word(m)) == True{} : Bool}:
  Wo.each(~Least, 32n, m, word.least.all(), h)

def Most(n: Nat) -> Bool:
  U32.is_lt(Em.Kind.word(n), 64)

def word.most.all() -> {Wo.Each(~Most, 32n, 0n) == True{} : Bool}:
  {==}

def word.most(+m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_lt(Em.Kind.word(m), 64) == True{} : Bool}:
  Wo.each(~Most, 32n, m, word.most.all(), h)

# the kinds below 18 are of no Word
def word.ne(+m: Nat, +j: U32, h: {Nat.is_le(m, 32n) == True{} : Bool}, hj: {U32.is_lt(j, 18) == True{} : Bool}) -> {U32.is_eq(Em.Kind.word(m), j) == False{} : Bool}:
  Q.eq.sym(j, Em.Kind.word(m), False{}, Q.lt.ne(j, Em.Kind.word(m), Q.lt.le.trans(j, 18, Em.Kind.word(m), hj, word.least(m, h))))

# each size of Words has its own kind
def word.eq(+m: Nat, +j: Nat, +h: {Nat.is_le(m, 32n) == True{} : Bool}, +g: {Nat.is_le(j, 32n) == True{} : Bool}) -> {U32.is_eq(Em.Kind.word(m), Em.Kind.word(j)) == Nat.is_eq(m, j) : Bool}:
  %Equal.sym(U32, Em.Kind.word(m), U.U(18n+m), U.add(18n, m)) : {U32.is_eq(_, Em.Kind.word(j)) == Nat.is_eq(m, j) : Bool}
  %Equal.sym(U32, Em.Kind.word(j), U.U(18n+j), U.add(18n, j)) : {U32.is_eq(U.U(18n+m), _) == Nat.is_eq(m, j) : Bool}
  %Equal.sym(Cmp, U32.cmp(U.U(18n+m), U.U(18n+j)), Nat.cmp(18n+m, 18n+j), U.cmp(18n+m, 18n+j, N.fits.le(32n, 18n+m, 50n, h, {==}), N.fits.le(32n, 18n+j, 50n, g, {==}))) : {Cmp.is_eq(_) == Nat.is_eq(m, j) : Bool}
  {==}

def size(-n: Nu.Nums, +m: Nat, -x: Word(m), o: Re.Ok(n, Nt.Wd.word{m, x})) -> {Nat.is_le(m, 32n) == True{} : Bool}:
  (e, _) = o
  Lk.word.fits(m, x, Nt.Wd.word{m, x}, e)

def No.pair(n: Nat) -> Bool:
  Bool.not(Ra.Range(Em.Kind.word(n), 6, 3))

def word.no_pair.all() -> {Wo.Each(~No.pair, 32n, 0n) == True{} : Bool}:
  {==}

def word.no_pair(+m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 6, 3) == False{} : Bool}:
  K.not.t(Ra.Range(Em.Kind.word(m), 6, 3), Wo.each(~No.pair, 32n, m, word.no_pair.all(), h))

def No.live(n: Nat) -> Bool:
  Bool.not(Ra.Range(Em.Kind.word(n), 7, 2))

def word.no_live.all() -> {Wo.Each(~No.live, 32n, 0n) == True{} : Bool}:
  {==}

def word.no_live(+m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 7, 2) == False{} : Bool}:
  K.not.t(Ra.Range(Em.Kind.word(m), 7, 2), Wo.each(~No.live, 32n, m, word.no_live.all(), h))

def Con.at(+n: Nat) -> Bool:
  Same(Ra.Range(Em.Kind.word(n), 19, 32), Nat.is_lt(0n, n))

def Con.is(n: Nat) -> Bool:
  Con.at(n)

def word.con.all() -> {Wo.Each(~Con.is, 32n, 0n) == True{} : Bool}:
  {==}

def word.con(+m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 19, 32) == Nat.is_lt(0n, m) : Bool}:
  same(Ra.Range(Em.Kind.word(m), 19, 32), Nat.is_lt(0n, m), Wo.each(~Con.is, 32n, m, word.con.all(), h))

def Room.at(+n: Nat) -> Bool:
  Same(Ra.Range(Em.Kind.word(n), 18, 32), Nat.is_lt(n, 32n))

def Room.is(n: Nat) -> Bool:
  Room.at(n)

def word.room.all() -> {Wo.Each(~Room.is, 32n, 0n) == True{} : Bool}:
  {==}

def word.room(+m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 18, 32) == Nat.is_lt(m, 32n) : Bool}:
  same(Ra.Range(Em.Kind.word(m), 18, 32), Nat.is_lt(m, 32n), Wo.each(~Room.is, 32n, m, word.room.all(), h))

# the first word of a cell is not the mark of a moved one
def bit1(x: U32) -> Bool:
  match x:
    case U32{WCon{_, WCon{b, _}}}:
      b

def hdr.bit(x: U32) -> {bit1(U32.or(15, U32.shln(x, 6n))) == True{} : Bool}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def hdr.ne.of(b: Bool, +m: Nat, e: {U32.is_eq(Em.Kind.hdr(m), 13) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      %hdr.bit(U32.from_nat(m)) : {_ == False{} : Bool}
      Equal.cong(U32, Bool, x => bit1(x), Em.Kind.hdr(m), 13, U321.u32.eq(Em.Kind.hdr(m), 13, e))

def hdr.ne(+m: Nat) -> {U32.is_eq(Em.Kind.hdr(m), 13) == False{} : Bool}:
  hdr.ne.of(U32.is_eq(Em.Kind.hdr(m), 13), m, {==})

def not.f(a: Bool, h: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  match a:
    case True{}:
      K.ft({Bool.not(True{}) == True{} : Bool}, h)
    case False{}:
      {==}

# Tests
# -----

def fun(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.fun{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 10) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw657}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 10), False{}, Re.lab.ne(n, k, 10, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw658}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw658}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw659}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw659}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw660}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw660}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw661}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw661}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw662}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw662}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw663}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw663}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw664}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw664}), 10), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 10), False{}, Re.lab.ne(n, k, 10, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 10), False{}, Re.lab.ne(n, k, 10, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), 10), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), 10), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), 10), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), 10), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{c}), 10), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 10), False{}, word.ne(c, 10, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 10), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), 10), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), 10), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), 10) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 10) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 10) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), 10) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), 10) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 10) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 10) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 10) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw665}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 10), False{}, Re.arr.ne(n, a, s, k, uw665, 10, o, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def exp(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.exp{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 11) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw666}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 11), False{}, Re.lab.ne(n, k, 11, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw667}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw667}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw668}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw668}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw669}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw669}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw670}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw670}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw671}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw671}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw672}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw672}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw673}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw673}), 11), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 11), False{}, Re.lab.ne(n, k, 11, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 11), False{}, Re.lab.ne(n, k, 11, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), 11), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), 11), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), 11), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), 11), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{c}), 11), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 11), False{}, word.ne(c, 11, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 11), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), 11), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), 11), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), 11) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 11) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 11) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), 11) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), 11) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 11) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 11) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 11) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw674}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 11), False{}, Re.arr.ne(n, a, s, k, uw674, 11, o, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def is_lab(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_lab{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 5) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw675}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 5), False{}, Re.lab.ne(n, k, 5, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw676}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw676}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw677}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw677}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw678}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw678}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw679}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw679}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw680}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw680}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw681}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw681}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw682}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw682}), 5), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 5), False{}, Re.lab.ne(n, k, 5, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 5), False{}, Re.lab.ne(n, k, 5, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), 5), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), 5), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), 5), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), 5), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{c}), 5), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 5), False{}, word.ne(c, 5, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 5), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), 5), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), 5), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), 5) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 5) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 5) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), 5) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), 5) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 5) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 5) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 5) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw683}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 5), False{}, Re.arr.ne(n, a, s, k, uw683, 5, o, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def con(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.con{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 9) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw684}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 9), False{}, Re.lab.ne(n, k, 9, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw685}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw685}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw686}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw686}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw687}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw687}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw688}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw688}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw689}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw689}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw690}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw690}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw691}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw691}), 9), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 9), False{}, Re.lab.ne(n, k, 9, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 9), False{}, Re.lab.ne(n, k, 9, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), 9), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), 9), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), 9), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), 9), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{c}), 9), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 9), False{}, word.ne(c, 9, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 9), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), 9), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), 9), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), 9) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 9) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 9) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), 9) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), 9) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 9) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 9) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 9) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw692}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 9), False{}, Re.arr.ne(n, a, s, k, uw692, 9, o, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def pair.q0(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 6) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw693}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 6), False{}, Re.lab.ne(n, k, 6, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw694}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw694}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw695}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw695}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw696}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw696}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw697}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw697}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw698}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw698}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw699}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw699}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw700}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw700}), 6), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 6), False{}, Re.lab.ne(n, k, 6, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 6), False{}, Re.lab.ne(n, k, 6, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), 6), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), 6), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), 6), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), 6), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{c}), 6), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 6), False{}, word.ne(c, 6, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 6), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), 6), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), 6), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), 6), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 6) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 6) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), 6) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), 6) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 6) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 6) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 6) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw701}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 6), False{}, Re.arr.ne(n, a, s, k, uw701, 6, o, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def pair.q1(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 7) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw702}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 7), False{}, Re.lab.ne(n, k, 7, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw703}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw703}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw704}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw704}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw705}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw705}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw706}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw706}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw707}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw707}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw708}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw708}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw709}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw709}), 7), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 7), False{}, Re.lab.ne(n, k, 7, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 7), False{}, Re.lab.ne(n, k, 7, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), 7), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), 7), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), 7), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), 7), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{c}), 7), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 7), False{}, word.ne(c, 7, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 7), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), 7), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), 7), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), 7), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 7) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 7) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), 7) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), 7) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 7) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 7) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 7) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw710}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 7), False{}, Re.arr.ne(n, a, s, k, uw710, 7, o, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def pair.q2(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 8) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw711}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 8), False{}, Re.lab.ne(n, k, 8, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw712}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw712}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw713}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw713}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw714}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw714}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw715}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw715}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw716}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw716}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw717}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw717}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw718}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw718}), 8), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 8), False{}, Re.lab.ne(n, k, 8, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 8), False{}, Re.lab.ne(n, k, 8, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), 8), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), 8), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), 8), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), 8), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{c}), 8), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 8), False{}, word.ne(c, 8, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 8), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), 8), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), 8), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), 8), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 8) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 8) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), 8) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), 8) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 8) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 8) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 8) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw719}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 8), False{}, Re.arr.ne(n, a, s, k, uw719, 8, o, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def nat(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.nat{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 16) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw720}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 16), False{}, Re.lab.ne(n, k, 16, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw721}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw721}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw722}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw722}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw723}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw723}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw724}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw724}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw725}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw725}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw726}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw726}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw727}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw727}), 16), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 16), False{}, Re.lab.ne(n, k, 16, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 16), False{}, Re.lab.ne(n, k, 16, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), 16), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), 16), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), 16), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), 16), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{c}), 16), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 16), False{}, word.ne(c, 16, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 16), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), 16), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), 16), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), 16) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 16) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 16) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), 16) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), 16) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 16) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 16) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 16) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw728}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 16), False{}, Re.arr.ne(n, a, s, k, uw728, 16, o, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def u32(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.u32{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 17) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw729}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 17), False{}, Re.lab.ne(n, k, 17, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw730}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw730}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw731}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw731}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw732}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw732}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw733}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw733}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw734}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw734}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw735}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw735}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw736}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw736}), 17), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 17), False{}, Re.lab.ne(n, k, 17, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 17), False{}, Re.lab.ne(n, k, 17, mk, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), 17), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), 17), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), 17), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), 17), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{c}), 17), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, U32.is_eq(Em.Kind.word(c), 17), False{}, word.ne(c, 17, size(n, c, x0, o), {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 17), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), 17), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), 17), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), 17) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 17) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 17) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), 17) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), 17) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 17) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 17) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 17) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw737}:
      %Equal.sym(Bool, U32.is_eq(Em.Flat.kind(s, k), 17), False{}, Re.arr.ne(n, a, s, k, uw737, 17, o, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def is_pair(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_pair{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw738}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 6, 3), False{}, Ra.lab(n, k, 6n, 3n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw739}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw739}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw740}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw740}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw741}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw741}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw742}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw742}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw743}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw743}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw744}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw744}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw745}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw745}), 6, 3), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 6, 3), False{}, Ra.lab(n, k, 6n, 3n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 6, 3), False{}, Ra.lab(n, k, 6n, 3n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.lab{k}), 6, 3), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.rfl{}), 6, 3), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.opq{}), 6, 3), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.nil{}), 6, 3), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.nat{c}), 6, 3), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, Ra.Range(Em.Kind.word(c), 6, 3), False{}, word.no_pair(c, size(n, c, x0, o))) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 6, 3), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.fun{f}), 6, 3), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.exp{f}), 6, 3), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.none{}), 6, 3), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.adr{a}), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.num{c}), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 6, 3) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw746}:
      %Equal.sym(Bool, Ra.Range(Em.Flat.kind(s, k), 6, 3), False{}, Ra.past(Em.Flat.kind(s, k), 6n, 3n, Re.arr.big(n, a, s, k, uw746, o), {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def live(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.live{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw747}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 7, 2), False{}, Ra.lab(n, k, 7n, 2n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw748}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw748}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw749}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw749}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw750}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw750}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw751}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw751}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw752}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw752}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw753}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw753}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw754}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw754}), 7, 2), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 7, 2), False{}, Ra.lab(n, k, 7n, 2n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 7, 2), False{}, Ra.lab(n, k, 7n, 2n, mk, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.lab{k}), 7, 2), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.rfl{}), 7, 2), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.opq{}), 7, 2), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.nil{}), 7, 2), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.nat{c}), 7, 2), b, e)
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(Bool, Ra.Range(Em.Kind.word(c), 7, 2), False{}, word.no_live(c, size(n, c, x0, o))) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 7, 2), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.fun{f}), 7, 2), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.exp{f}), 7, 2), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.none{}), 7, 2), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.adr{a}), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.num{c}), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ra.Range(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 7, 2) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw755}:
      %Equal.sym(Bool, Ra.Range(Em.Flat.kind(s, k), 7, 2), False{}, Ra.past(Em.Flat.kind(s, k), 7n, 2n, Re.arr.big(n, a, s, k, uw755, o), {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def fwd(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.fwd{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 13) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw756}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw756}), 13), False{}, b, Re.lab.ne(n, k, 13, mk, u, {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw757}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw757}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw758}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw758}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw759}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw759}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw760}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw760}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw761}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw761}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw762}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw762}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw763}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw763}), 13), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ctor{k}), 13), False{}, b, Re.lab.ne(n, k, 13, mk, u, {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.odd{k}), 13), False{}, b, Re.lab.ne(n, k, 13, mk, u, {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), 13), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), 13), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), 13), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), 13), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{c}), 13), b, e)
    case Nt.Wd.word{+c, +x0}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.word{c, x0}), 13), False{}, b, word.ne(c, 13, size(n, c, x0, o), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 13), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), 13), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), 13), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), 13) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 13), False{}, b, hdr.ne(c), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.fwd{+a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 13), b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), 13) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), 13) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 13) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 13) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 13) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw764}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.arr{a, s, k, uw764}), 13), False{}, b, Re.arr.ne(n, a, s, k, uw764, 13, o, {==}), K.some.inj(Bool, False{}, b, e))

def word(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +j: Nat, +hj: {Nat.is_le(j, 32n) == True{} : Bool}, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.word{j}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), Em.Kind.word(j)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw765}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw765}), Em.Kind.word(j)), False{}, b, Re.lab.ne(n, k, Em.Kind.word(j), mk, u, word.most(j, hj)), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw766}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw766}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw766}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw766}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw767}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw767}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw767}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw767}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw768}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw768}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw768}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw768}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw769}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw769}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw769}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw769}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw770}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw770}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw770}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw770}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw771}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw771}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw771}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw771}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw772}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw772}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw772}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw772}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ctor{k}), Em.Kind.word(j)), False{}, b, Re.lab.ne(n, k, Em.Kind.word(j), mk, u, word.most(j, hj)), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.odd{k}), Em.Kind.word(j)), False{}, b, Re.lab.ne(n, k, Em.Kind.word(j), mk, u, word.most(j, hj)), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.lab{k}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.lab{k}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.rfl{}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.rfl{}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.rfl{}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.opq{}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.opq{}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.opq{}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nil{}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.nil{}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.nil{}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nat{+c}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{c}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.nat{c}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.nat{c}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.word{+c, +x0}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.word{c, x0}), Em.Kind.word(j)), Nat.is_eq(c, j), b, word.eq(c, j, size(n, c, x0, o), hj), K.some.inj(Bool, Nat.is_eq(c, j), b, e))
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.u32{x0}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.u32{x0}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.fun{+f}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.fun{f}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.fun{f}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.exp{+f}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.exp{f}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.exp{f}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.none{}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), Em.Kind.word(j)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), Em.Kind.word(j)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), Em.Kind.word(j)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), Em.Kind.word(j)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), Em.Kind.word(j)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), Em.Kind.word(j)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), Em.Kind.word(j)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), Em.Kind.word(j)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw773}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.arr{a, s, k, uw773}), Em.Kind.word(j)), False{}, b, Re.arr.ne(n, a, s, k, uw773, Em.Kind.word(j), o, word.most(j, hj)), K.some.inj(Bool, False{}, b, e))

def is_ctor(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_ctor{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.not(U32.is_lt(Lk.Wd.kind(n, w), 16)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw774}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw774}), 16)), True{}, b, not.f(U32.is_lt(Nu.Lab(n, k), 16), Q.lt.not(16, Nu.Lab(n, k), Re.lab.past(n, k, 16, mk, u, {==}))), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw775}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw775}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw776}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw776}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw777}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw777}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw778}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw778}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw779}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw779}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw780}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw780}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw781}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw781}), 16)), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ctor{k}), 16)), True{}, b, not.f(U32.is_lt(Nu.Lab(n, k), 16), Q.lt.not(16, Nu.Lab(n, k), Re.lab.past(n, k, 16, mk, u, {==}))), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.odd{k}), 16)), True{}, b, not.f(U32.is_lt(Nu.Lab(n, k), 16), Q.lt.not(16, Nu.Lab(n, k), Re.lab.past(n, k, 16, mk, u, {==}))), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.lab{k}), 16)), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.rfl{}), 16)), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.opq{}), 16)), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.nil{}), 16)), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.nat{0n}), 16)), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), 16)), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.word{0n, WNil{}}), 16)), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), 16)), True{}, b, not.f(U32.is_lt(Em.Kind.word(1n+c), 16), Q.lt.not(16, Em.Kind.word(1n+c), Q.lt.le.trans(16, 18, Em.Kind.word(1n+c), {==}, word.least(1n+c, size(n, 1n+c, WCon{b0, x0}, o))))), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.u32{x0}), 16)), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.fun{f}), 16)), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.exp{f}), 16)), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.none{}), 16)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 16)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 16)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.adr{a}), 16)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.num{c}), 16)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 16)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 16)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 16)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw782}:
      Equal.trans(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.arr{a, s, k, uw782}), 16)), True{}, b, not.f(U32.is_lt(Em.Flat.kind(s, k), 16), Q.lt.not(16, Em.Flat.kind(s, k), Re.arr.past(n, a, s, k, uw782, 16, o, {==}))), K.some.inj(Bool, True{}, b, e))

def data(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.data{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(U32.shrn(Lk.Wd.flags(w), 4n)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw783}:
      (_, h) = o
      (_, h2) = h
      (_, h3) = h2
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw783}), 4n)), d, b, Tg.owned.data(uw783, d, c, h3), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw784}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw784}), 4n)), d, b, Tg.owned.data(uw784, d, 2n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw785}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw785}), 4n)), d, b, Tg.owned.data(uw785, d, 2n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw786}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw786}), 4n)), d, b, Tg.owned.data(uw786, d, 2n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw787}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw787}), 4n)), d, b, Tg.owned.data(uw787, d, 2n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw788}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw788}), 4n)), d, b, Tg.owned.data(uw788, d, 0n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw789}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw789}), 4n)), d, b, Tg.owned.data(uw789, d, 0n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw790}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw790}), 4n)), d, b, Tg.owned.data(uw790, d, 0n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ctor{k}), 4n)), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.odd{k}), 4n)), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.lab{k}), 4n)), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.rfl{}), 4n)), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.opq{}), 4n)), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.nil{}), 4n)), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.nat{c}), 4n)), b, e)
    case Nt.Wd.word{+c, +x0}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.word{c, x0}), 4n)), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.u32{x0}), 4n)), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.fun{f}), 4n)), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.exp{f}), 4n)), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.none{}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.hdr{c, f}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.fwd{a}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.adr{a}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.num{c}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.slot{a, c}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.raw{bs}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.flat{ws, pg}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.arr{a, s, k, False{}}), 4n)), b, e)
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.arr{a, s, k, True{}}), 4n)), b, e)

def unique(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.unique{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(U32.shrn(Lk.Wd.flags(w), 6n)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw783}:
      (_, h) = o
      (_, h2) = h
      (_, h3) = h2
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw783}), 6n)), uw783, b, Tg.owned.unique(uw783, d, c, h3), K.some.inj(Bool, uw783, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw784}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw784}), 6n)), uw784, b, Tg.owned.unique(uw784, d, 2n, {==}), K.some.inj(Bool, uw784, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw785}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw785}), 6n)), uw785, b, Tg.owned.unique(uw785, d, 2n, {==}), K.some.inj(Bool, uw785, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw786}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw786}), 6n)), uw786, b, Tg.owned.unique(uw786, d, 2n, {==}), K.some.inj(Bool, uw786, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw787}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw787}), 6n)), uw787, b, Tg.owned.unique(uw787, d, 2n, {==}), K.some.inj(Bool, uw787, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw788}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw788}), 6n)), uw788, b, Tg.owned.unique(uw788, d, 0n, {==}), K.some.inj(Bool, uw788, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw789}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw789}), 6n)), uw789, b, Tg.owned.unique(uw789, d, 0n, {==}), K.some.inj(Bool, uw789, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw790}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw790}), 6n)), uw790, b, Tg.owned.unique(uw790, d, 0n, {==}), K.some.inj(Bool, uw790, b, e))
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ctor{k}), 6n)), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.odd{k}), 6n)), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.lab{k}), 6n)), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.rfl{}), 6n)), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.opq{}), 6n)), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.nil{}), 6n)), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.nat{c}), 6n)), b, e)
    case Nt.Wd.word{+c, +x0}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.word{c, x0}), 6n)), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.u32{x0}), 6n)), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.fun{f}), 6n)), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.exp{f}), 6n)), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.none{}), 6n)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.hdr{c, f}), 6n)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.fwd{a}), 6n)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.adr{a}), 6n)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.num{c}), 6n)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.slot{a, c}), 6n)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.raw{bs}), 6n)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.flat{ws, pg}), 6n)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.arr{a, s, k, False{}}), 6n)), b, e)
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.arr{a, s, k, True{}}), 6n)), b, e)

def ptr(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.ptr{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(U32.shrn(Lk.Wd.flags(w), 5n)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw792}:
      (_, h) = o
      (_, h2) = h
      (_, h3) = h2
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw792}), 5n)), True{}, b, Tg.owned.ptr(uw792, d, c, h3), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw793}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw793}), 5n)), True{}, b, Tg.owned.ptr(uw793, d, 2n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw794}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw794}), 5n)), True{}, b, Tg.owned.ptr(uw794, d, 2n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw795}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw795}), 5n)), True{}, b, Tg.owned.ptr(uw795, d, 2n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw796}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw796}), 5n)), True{}, b, Tg.owned.ptr(uw796, d, 2n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw797}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw797}), 5n)), True{}, b, Tg.owned.ptr(uw797, d, 0n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw798}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw798}), 5n)), True{}, b, Tg.owned.ptr(uw798, d, 0n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw799}:
      Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw799}), 5n)), True{}, b, Tg.owned.ptr(uw799, d, 0n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ctor{k}), 5n)), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.odd{k}), 5n)), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.lab{k}), 5n)), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.rfl{}), 5n)), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.opq{}), 5n)), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.nil{}), 5n)), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.nat{c}), 5n)), b, e)
    case Nt.Wd.word{+c, +x0}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.word{c, x0}), 5n)), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.u32{x0}), 5n)), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.fun{f}), 5n)), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.exp{f}), 5n)), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.none{}), 5n)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.hdr{c, f}), 5n)), b, e)
    case Nt.Wd.fwd{+a}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.fwd{a}), 5n)), b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.adr{a}), 5n)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.num{c}), 5n)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.slot{a, c}), 5n)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.raw{bs}), 5n)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.flat{ws, pg}), 5n)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.arr{a, s, k, False{}}), 5n)), b, e)
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      K.some.inj(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.arr{a, s, k, True{}}), 5n)), b, e)

def hdr.less.bits(a: Word(18n)) -> {U32.is_lt(U32.or(15, U32.shln(U32{W.cat(18n, 14n, a, Word.zero(14n))}, 6n)), 16777216) == True{} : Bool}:
  match a:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WNil{}}}}}}}}}}}}}}}}}}}:
      {==}

# the first word of a cell is no flat array
def hdr.less(+m: Nat, h: {N.fits(18n, m) == True{} : Bool}) -> {U32.is_lt(Em.Kind.hdr(m), 16777216) == True{} : Bool}:
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(32n, m)}, N.u32.from(m)) : {U32.is_lt(U32.or(15, U32.shln(_, 6n)), 16777216) == True{} : Bool}
  %N.pad(m, 18n, 14n, h) : {U32.is_lt(U32.or(15, U32.shln(U32{_}, 6n)), 16777216) == True{} : Bool}
  %Equal.sym(Word(32n), Sd.Word.pad(18n, 14n, N.from(18n, m)), W.cat(18n, 14n, N.from(18n, m), Word.zero(14n)), W.pad.cat(18n, 14n, N.from(18n, m))) : {U32.is_lt(U32.or(15, U32.shln(U32{_}, 6n)), 16777216) == True{} : Bool}
  hdr.less.bits(N.from(18n, m))

def arr(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.arr{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ft.Has(Lk.Wd.kind(n, w)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw801}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw801})), False{}, b, Ft.has.no(Nu.Lab(n, k), Nu.below(n, k, mk)), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw802}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw802})), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw803}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw803})), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw804}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw804})), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw805}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw805})), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw806}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw806})), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw807}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw807})), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw808}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw808})), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.ctor{k})), False{}, b, Ft.has.no(Nu.Lab(n, k), Nu.below(n, k, mk)), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.odd{k})), False{}, b, Ft.has.no(Nu.Lab(n, k), Nu.below(n, k, mk)), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.lab{k})), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.rfl{})), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.opq{})), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.nil{})), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.nat{c})), b, e)
    case Nt.Wd.word{+c, +x0}:
      Equal.trans(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.word{c, x0})), False{}, b, Ft.has.no(Em.Kind.word(c), Q.lt.trans(Em.Kind.word(c), 64, 16777216, word.most(c, size(n, c, x0, o)), {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.u32{x0})), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.fun{f})), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.exp{f})), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, Nt.Wd.none{})) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      (_, u) = o
      Equal.trans(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.hdr{c, f})), False{}, b, Ft.has.no(Em.Kind.hdr(c), hdr.less(c, u)), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.fwd{+a}:
      K.some.inj(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.fwd{a})), b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, Nt.Wd.adr{a})) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, Nt.Wd.num{c})) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, Nt.Wd.slot{a, c})) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, Nt.Wd.raw{bs})) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ft.Has(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg})) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw809}:
      Equal.trans(Bool, Ft.Has(Lk.Wd.kind(n, Nt.Wd.arr{a, s, k, uw809})), True{}, b, Ft.has(s, k, Re.arr.fits(n, a, s, k, uw809, o)), K.some.inj(Bool, True{}, b, e))

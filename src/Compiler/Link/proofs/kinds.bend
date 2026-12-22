# Link: the tests of a kind
# =========================
#
# The kind of a word (Lk.Wd.kind) says what the test of Native says.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./range.bend as Ra
import ./special.bend as Sp

# Words
# -----

def word.least(m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_le(18, Em.Kind.word(m)) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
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
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n:
      {==}
    case 33n++q:
      K.ff({U32.is_le(18, Em.Kind.word(33n+q)) == True{} : Bool}, h)

def word.most(m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_lt(Em.Kind.word(m), 64) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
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
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n:
      {==}
    case 33n++q:
      K.ff({U32.is_lt(Em.Kind.word(33n+q), 64) == True{} : Bool}, h)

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

def word.no_pair(m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 6, 3) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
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
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n:
      {==}
    case 33n++q:
      K.ff({Ra.Range(Em.Kind.word(33n+q), 6, 3) == False{} : Bool}, h)

def word.no_live(m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 7, 2) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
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
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n:
      {==}
    case 33n++q:
      K.ff({Ra.Range(Em.Kind.word(33n+q), 7, 2) == False{} : Bool}, h)

def word.con(m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 19, 32) == Nat.is_lt(0n, m) : Bool}:
  match m:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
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
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n:
      {==}
    case 33n++q:
      K.ff({Ra.Range(Em.Kind.word(33n+q), 19, 32) == Nat.is_lt(0n, 33n+q) : Bool}, h)

def word.room(m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 18, 32) == Nat.is_lt(m, 32n) : Bool}:
  match m:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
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
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n:
      {==}
    case 33n++q:
      K.ff({Ra.Range(Em.Kind.word(33n+q), 18, 32) == Nat.is_lt(33n+q, 32n) : Bool}, h)

# the first word of a cell is not the mark of a moved one
def bit1(x: U32) -> Bool:
  match x:
    case U32{WCon{_, WCon{b, _}}}:
      b

def hdr.bit(x: U32) -> {bit1(U32.or(15, U32.shln(x, 7n))) == True{} : Bool}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def hdr.ne.of(b: Bool, +m: Nat, e: {U32.is_eq(Em.Kind.hdr(m), 13) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      %hdr.bit(U32.from_nat(m)) : {_ == False{} : Bool}
      Equal.cong(U32, Bool, x => bit1(x), Em.Kind.hdr(m), 13, Fg.u32.eq(Em.Kind.hdr(m), 13, e))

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

def fun(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.fun{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 10) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 10), False{}, Re.lab.ne(n, k, 10, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 10), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 10), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 10), False{}, Re.lab.ne(n, k, 10, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 10), False{}, Re.lab.ne(n, k, 10, u, {==})) : {_ == b : Bool}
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

def exp(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.exp{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 11) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 11), False{}, Re.lab.ne(n, k, 11, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 11), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 11), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 11), False{}, Re.lab.ne(n, k, 11, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 11), False{}, Re.lab.ne(n, k, 11, u, {==})) : {_ == b : Bool}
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

def is_lab(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_lab{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 5) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 5), False{}, Re.lab.ne(n, k, 5, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 5), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 5), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 5), False{}, Re.lab.ne(n, k, 5, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 5), False{}, Re.lab.ne(n, k, 5, u, {==})) : {_ == b : Bool}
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

def con(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.con{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 9) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 9), False{}, Re.lab.ne(n, k, 9, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 9), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 9), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 9), False{}, Re.lab.ne(n, k, 9, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 9), False{}, Re.lab.ne(n, k, 9, u, {==})) : {_ == b : Bool}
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

def pair.q0(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 6) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 6), False{}, Re.lab.ne(n, k, 6, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 6), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 6), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 6), False{}, Re.lab.ne(n, k, 6, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 6), False{}, Re.lab.ne(n, k, 6, u, {==})) : {_ == b : Bool}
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

def pair.q1(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 7) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 7), False{}, Re.lab.ne(n, k, 7, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 7), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 7), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 7), False{}, Re.lab.ne(n, k, 7, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 7), False{}, Re.lab.ne(n, k, 7, u, {==})) : {_ == b : Bool}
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

def pair.q2(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 8) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 8), False{}, Re.lab.ne(n, k, 8, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 8), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 8), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 8), False{}, Re.lab.ne(n, k, 8, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 8), False{}, Re.lab.ne(n, k, 8, u, {==})) : {_ == b : Bool}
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

def nat(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.nat{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 16) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 16), False{}, Re.lab.ne(n, k, 16, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 16), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 16), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 16), False{}, Re.lab.ne(n, k, 16, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 16), False{}, Re.lab.ne(n, k, 16, u, {==})) : {_ == b : Bool}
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

def u32(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.u32{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 17) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 17), False{}, Re.lab.ne(n, k, 17, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 17), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 17), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 17), False{}, Re.lab.ne(n, k, 17, u, {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), 17), False{}, Re.lab.ne(n, k, 17, u, {==})) : {_ == b : Bool}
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

def is_pair(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_pair{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 6, 3), False{}, Ra.lab(n, k, 6n, 3n, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 6, 3), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 6, 3), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 6, 3), False{}, Ra.lab(n, k, 6n, 3n, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 6, 3), False{}, Ra.lab(n, k, 6n, 3n, u, {==}, {==}, r => {==})) : {_ == b : Bool}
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

def live(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.live{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 7, 2), False{}, Ra.lab(n, k, 7n, 2n, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 7, 2), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ra.Range(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 7, 2), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 7, 2), False{}, Ra.lab(n, k, 7n, 2n, u, {==}, {==}, r => {==})) : {_ == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 7, 2), False{}, Ra.lab(n, k, 7n, 2n, u, {==}, {==}, r => {==})) : {_ == b : Bool}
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

def fwd(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.fwd{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 13) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), 13), False{}, b, Re.lab.ne(n, k, 13, u, {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 13), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 13), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ctor{k}), 13), False{}, b, Re.lab.ne(n, k, 13, u, {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.odd{k}), 13), False{}, b, Re.lab.ne(n, k, 13, u, {==}), K.some.inj(Bool, False{}, b, e))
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

def word(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +j: Nat, +hj: {Nat.is_le(j, 32n) == True{} : Bool}, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.word{j}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), Em.Kind.word(j)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Em.Kind.word(j)), False{}, b, Re.lab.ne(n, k, Em.Kind.word(j), u, word.most(j, hj)), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Em.Kind.word(j)), False{}, b, Q.eq.sym(Em.Kind.word(j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), False{}, word.ne(j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), hj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ctor{k}), Em.Kind.word(j)), False{}, b, Re.lab.ne(n, k, Em.Kind.word(j), u, word.most(j, hj)), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.odd{k}), Em.Kind.word(j)), False{}, b, Re.lab.ne(n, k, Em.Kind.word(j), u, word.most(j, hj)), K.some.inj(Bool, False{}, b, e))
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

def is_ctor(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_ctor{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.not(U32.is_lt(Lk.Wd.kind(n, w), 16)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), 16)), True{}, b, not.f(U32.is_lt(Nu.Lab(n, k), 16), Q.lt.not(16, Nu.Lab(n, k), Re.lab.past(n, k, 16, u, {==}))), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 16)), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 16)), b, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.ctor{k}), 16)), True{}, b, not.f(U32.is_lt(Nu.Lab(n, k), 16), Q.lt.not(16, Nu.Lab(n, k), Re.lab.past(n, k, 16, u, {==}))), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, Nt.Wd.odd{k}), 16)), True{}, b, not.f(U32.is_lt(Nu.Lab(n, k), 16), Q.lt.not(16, Nu.Lab(n, k), Re.lab.past(n, k, 16, u, {==}))), K.some.inj(Bool, True{}, b, e))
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

def data(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.data{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Fg.Bit(U32.shrn(Lk.Wd.flags(w), 4n)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (_, h3) = h2
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), 4n)), d, b, Tg.flags.data(d, c, h3), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 4n)), d, b, Tg.flags.data(d, 2n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 4n)), d, b, Tg.flags.data(d, 2n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 4n)), d, b, Tg.flags.data(d, 2n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 4n)), d, b, Tg.flags.data(d, 2n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 4n)), d, b, Tg.flags.data(d, 0n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 4n)), d, b, Tg.flags.data(d, 0n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 4n)), d, b, Tg.flags.data(d, 0n, {==}), K.some.inj(Bool, d, b, e))
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ctor{k}), 4n)), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.odd{k}), 4n)), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.lab{k}), 4n)), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.rfl{}), 4n)), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.opq{}), 4n)), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.nil{}), 4n)), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.nat{c}), 4n)), b, e)
    case Nt.Wd.word{+c, +x0}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.word{c, x0}), 4n)), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.u32{x0}), 4n)), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.fun{f}), 4n)), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.exp{f}), 4n)), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.none{}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.hdr{c, f}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.fwd{a}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.adr{a}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.num{c}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.slot{a, c}), 4n)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.raw{bs}), 4n)) == b : Bool}, b, e)

def ptr(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.ptr{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Fg.Bit(U32.shrn(Lk.Wd.flags(w), 5n)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (_, h3) = h2
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), 5n)), True{}, b, Tg.flags.ptr(d, c, h3), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), 5n)), True{}, b, Tg.flags.ptr(d, 2n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), 5n)), True{}, b, Tg.flags.ptr(d, 2n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), 5n)), True{}, b, Tg.flags.ptr(d, 2n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), 5n)), True{}, b, Tg.flags.ptr(d, 2n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), 5n)), True{}, b, Tg.flags.ptr(d, 0n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), 5n)), True{}, b, Tg.flags.ptr(d, 0n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      Equal.trans(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), 5n)), True{}, b, Tg.flags.ptr(d, 0n, {==}), K.some.inj(Bool, True{}, b, e))
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ctor{k}), 5n)), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.odd{k}), 5n)), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.lab{k}), 5n)), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.rfl{}), 5n)), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.opq{}), 5n)), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.nil{}), 5n)), b, e)
    case Nt.Wd.nat{+c}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.nat{c}), 5n)), b, e)
    case Nt.Wd.word{+c, +x0}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.word{c, x0}), 5n)), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.u32{x0}), 5n)), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.fun{f}), 5n)), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.exp{f}), 5n)), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.none{}), 5n)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.hdr{c, f}), 5n)), b, e)
    case Nt.Wd.fwd{+a}:
      K.some.inj(Bool, Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.fwd{a}), 5n)), b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.adr{a}), 5n)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.num{c}), 5n)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.slot{a, c}), 5n)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Fg.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.raw{bs}), 5n)) == b : Bool}, b, e)

def ctor(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +j: Tb.Key(), +m: Nu.Made(n), +uj: Nu.Used(n, j), +s: Sp.Other(j), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.ctor{j}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), Nu.Lab(n, j)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Nu.Lab(n, j)), Sd.Name.is_eq(k, j), b, Re.lab.eq(n, k, j, m, u, uj), K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ctor{k}), Nu.Lab(n, j)), Sd.Name.is_eq(k, j), b, Re.lab.eq(n, k, j, m, u, uj), K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.odd{k}), Nu.Lab(n, j)), Sd.Name.is_eq(k, j), b, Re.lab.eq(n, k, j, m, u, uj), K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e))
    case Nt.Wd.lab{+k}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.lab{k}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.lab{k}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.lab{k}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.rfl{}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.rfl{}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.rfl{}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.rfl{}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.opq{}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.opq{}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.opq{}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.opq{}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nil{}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nil{}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.nil{}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.nil{}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{0n}), Nu.Lab(n, j)), Sd.Name.is_eq(Nt.Name.zero(), j), b, Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{0n}), Nu.Lab(n, j)), False{}, Sd.Name.is_eq(Nt.Name.zero(), j), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.nat{0n}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.nat{0n}), uj, {==})), Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.zero(), j), False{}, Sp.not.zero(j, s))), K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.zero(), j), b, e))
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), Nu.Lab(n, j)), Sd.Name.is_eq(Nt.Name.succ(), j), b, Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), Nu.Lab(n, j)), False{}, Sd.Name.is_eq(Nt.Name.succ(), j), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), uj, {==})), Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.succ(), j), False{}, Sp.not.succ(j, s))), K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.succ(), j), b, e))
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.word{0n, WNil{}}), Nu.Lab(n, j)), Sd.Name.is_eq(Pg.Program.name.wnil(), j), b, Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.word{0n, WNil{}}), Nu.Lab(n, j)), False{}, Sd.Name.is_eq(Pg.Program.name.wnil(), j), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.word{0n, WNil{}}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.word{0n, WNil{}}), uj, {==})), Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wnil(), j), False{}, Sp.not.wnil(j, s))), K.some.inj(Bool, Sd.Name.is_eq(Pg.Program.name.wnil(), j), b, e))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), Nu.Lab(n, j)), Sd.Name.is_eq(Pg.Program.name.wcon(), j), b, Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), Nu.Lab(n, j)), False{}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), uj, word.most(1n+c, size(n, 1n+c, WCon{b0, x0}, o)))), Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wcon(), j), False{}, Sp.not.wcon(j, s))), K.some.inj(Bool, Sd.Name.is_eq(Pg.Program.name.wcon(), j), b, e))
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), Nu.Lab(n, j)), Sd.Name.is_eq(Nt.Name.u32(), j), b, Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.u32{x0}), Nu.Lab(n, j)), False{}, Sd.Name.is_eq(Nt.Name.u32(), j), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.u32{x0}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.u32{x0}), uj, {==})), Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.u32(), j), False{}, Sp.not.u32(j, s))), K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.u32(), j), b, e))
    case Nt.Wd.fun{+f}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fun{f}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.fun{f}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.fun{f}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.exp{+f}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.exp{f}), Nu.Lab(n, j)), False{}, b, Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.exp{f}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.exp{f}), uj, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.none{}:
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, Nt.Wd.none{}), Nu.Lab(n, j)), False{}, b, Re.lab.none(n, j, m), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), Nu.Lab(n, j)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), Nu.Lab(n, j)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), Nu.Lab(n, j)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), Nu.Lab(n, j)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), Nu.Lab(n, j)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), Nu.Lab(n, j)) == b : Bool}, b, e)

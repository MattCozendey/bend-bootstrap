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

# the first word of a cell has low 6 bits equal to 15 (never 13 or any other low kind != 15)
def hdr.low6(x: U32) -> {U32.and(63, U32.or(15, U32.shln(x, 6n))) == 15 : U32}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def hdr.ne.of(b: Bool, +m: Nat, +j: U32, hj: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool}, e: {U32.is_eq(Em.Kind.hdr(m), j) == b : Bool}) -> {b == False{} : Bool}:
  match b e:
    case False{} _: {==}
    case True{} +e0:
      +ej = U321.u32.eq(Em.Kind.hdr(m), j, e0)
      +h15 : {U32.and(63, j) == 15 : U32} = (%ej : {U32.and(63, _) == 15 : U32}; hdr.low6(U32.from_nat(m)))
      %h15 : {U32.is_eq(_, 15) == False{} : Bool}
      hj

def hdr.ne.low(+m: Nat, +j: U32, hj: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool}) -> {U32.is_eq(Em.Kind.hdr(m), j) == False{} : Bool}:
  hdr.ne.of(U32.is_eq(Em.Kind.hdr(m), j), m, j, hj, {==})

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

def not.f(a: Bool, h: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  match a:
    case True{}: K.ft({Bool.not(True{}) == True{} : Bool}, h)
    case False{}: {==}

# Shared classification of words and tests
# ----------------------------------------

def Res.ok(m: Maybe<&2, Bool>, r: Bool) -> Maybe<&2, Bool>:
  match m:
    case None{}: Some{r}
    case Some{v}: Some{v}

def res.ok(-m: Maybe<&2, Bool>, +r: Bool, -b: Bool, h: {Res.ok(m, r) == Some{r} : Maybe<&2, Bool>}, e: {m == Some{b} : Maybe<&2, Bool>}) -> {r == b : Bool}:
  +hs : {Some{b} == Some{r} : Maybe<&2, Bool>} = (%e : {Res.ok(_, r) == Some{r} : Maybe<&2, Bool>}; h)
  K.some.inj(Bool, r, b, Equal.sym(Maybe<&2, Bool>, Some{b}, Some{r}, hs))

def nth(-A: Data, i: Nat, xs: List<&2, A>, d: A) -> A:
  match i xs:
    case 0n Con{x, _}: x
    case 1n+p Con{_, rest}: nth(A, p, rest, d)
    case _ _: d

# The constant kind of a word (matching Lk.Wd.kind on all non-dynamic words), or 0 for dynamic words
def Wd.low(w: Nt.Wd) -> U32:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}: 0
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}: 6
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}: 7
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}: 8
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}: 9
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}: 10
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}: 11
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}: 12
    case Nt.Wd.ctor{_}: 0
    case Nt.Wd.odd{_}: 0
    case Nt.Wd.lab{_}: 5
    case Nt.Wd.rfl{}: 2
    case Nt.Wd.opq{}: 3
    case Nt.Wd.nil{}: 4
    case Nt.Wd.nat{_}: 16
    case Nt.Wd.word{_, _}: 0
    case Nt.Wd.u32{_}: 17
    case Nt.Wd.fun{_}: 10
    case Nt.Wd.exp{_}: 11
    case Nt.Wd.hdr{_, _}: 0
    case Nt.Wd.fwd{_}: 13
    case Nt.Wd.arr{_, _, _, _}: 0
    case _: 33554431

def Wd.is_word(w: Nt.Wd, j: Nat) -> Bool:
  match w:
    case Nt.Wd.word{c, _}: Nat.is_eq(c, j)
    case Nt.Wd.hdr{c, _}: U32.is_eq(Em.Kind.hdr(c), Em.Kind.word(j))
    case _: False{}

def Wd.pair(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.hdr{c, _}: Ra.Range(Em.Kind.hdr(c), 6, 3)
    case w0: Ra.Range(Wd.low(w0), 6, 3)

def Wd.live(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.hdr{c, _}: Ra.Range(Em.Kind.hdr(c), 7, 2)
    case w0: Ra.Range(Wd.low(w0), 7, 2)

def Wd.is_ctor(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}: True{}
    case Nt.Wd.ctor{_}: True{}
    case Nt.Wd.odd{_}: True{}
    case Nt.Wd.word{_, _}: True{}
    case Nt.Wd.arr{_, _, _, _}: True{}
    case Nt.Wd.hdr{c, _}: Bool.not(U32.is_lt(Em.Kind.hdr(c), 16))
    case w0: Bool.not(U32.is_lt(Wd.low(w0), 16))

def Wd.is_arr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.arr{_, _, _, _}: True{}
    case w0: Ft.Has(Wd.low(w0))

def Wd.data(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, d, _, _}: d
    case w0: U321.Bit(U32.shrn(Lk.Wd.flags(w0), 4n))

def Wd.unique(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _, u}: u
    case w0: U321.Bit(U32.shrn(Lk.Wd.flags(w0), 6n))

def Wd.ptr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _, _}: True{}
    case w0: U321.Bit(U32.shrn(Lk.Wd.flags(w0), 5n))

def All.lhs(+w: Nt.Wd, +y: Nt.Wd, +j: Nat) -> List<&2, Maybe<&2, Bool>>:
  [ Res.ok(Nt.Test.run(Nt.Test.fun{}, w, y), U32.is_eq(Wd.low(w), 10))
  , Res.ok(Nt.Test.run(Nt.Test.exp{}, w, y), U32.is_eq(Wd.low(w), 11))
  , Res.ok(Nt.Test.run(Nt.Test.is_lab{}, w, y), U32.is_eq(Wd.low(w), 5))
  , Res.ok(Nt.Test.run(Nt.Test.con{}, w, y), U32.is_eq(Wd.low(w), 9))
  , Res.ok(Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, y), U32.is_eq(Wd.low(w), 6))
  , Res.ok(Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, y), U32.is_eq(Wd.low(w), 7))
  , Res.ok(Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, y), U32.is_eq(Wd.low(w), 8))
  , Res.ok(Nt.Test.run(Nt.Test.num{Nt.Num.nat{}}, w, y), U32.is_eq(Wd.low(w), 16))
  , Res.ok(Nt.Test.run(Nt.Test.num{Nt.Num.u32{}}, w, y), U32.is_eq(Wd.low(w), 17))
  , Res.ok(Nt.Test.run(Nt.Test.fwd{}, w, y), U32.is_eq(Wd.low(w), 13))
  , Res.ok(Nt.Test.run(Nt.Test.is_pair{}, w, y), Wd.pair(w))
  , Res.ok(Nt.Test.run(Nt.Test.live{}, w, y), Wd.live(w))
  , Res.ok(Nt.Test.run(Nt.Test.num{Nt.Num.word{j}}, w, y), Wd.is_word(w, j))
  , Res.ok(Nt.Test.run(Nt.Test.is_ctor{}, w, y), Wd.is_ctor(w))
  , Res.ok(Nt.Test.run(Nt.Test.arr{}, w, y), Wd.is_arr(w))
  , Res.ok(Nt.Test.run(Nt.Test.data{}, w, y), Wd.data(w))
  , Res.ok(Nt.Test.run(Nt.Test.unique{}, w, y), Wd.unique(w))
  , Res.ok(Nt.Test.run(Nt.Test.ptr{}, w, y), Wd.ptr(w)) ]

def All.rhs(+w: Nt.Wd, +j: Nat) -> List<&2, Maybe<&2, Bool>>:
  [ Some{U32.is_eq(Wd.low(w), 10)}
  , Some{U32.is_eq(Wd.low(w), 11)}
  , Some{U32.is_eq(Wd.low(w), 5)}
  , Some{U32.is_eq(Wd.low(w), 9)}
  , Some{U32.is_eq(Wd.low(w), 6)}
  , Some{U32.is_eq(Wd.low(w), 7)}
  , Some{U32.is_eq(Wd.low(w), 8)}
  , Some{U32.is_eq(Wd.low(w), 16)}
  , Some{U32.is_eq(Wd.low(w), 17)}
  , Some{U32.is_eq(Wd.low(w), 13)}
  , Some{Wd.pair(w)}
  , Some{Wd.live(w)}
  , Some{Wd.is_word(w, j)}
  , Some{Wd.is_ctor(w)}
  , Some{Wd.is_arr(w)}
  , Some{Wd.data(w)}
  , Some{Wd.unique(w)}
  , Some{Wd.ptr(w)} ]

def all.res(w: Nt.Wd, -y: Nt.Wd, -j: Nat) -> {All.lhs(w, y, j) == All.rhs(w, j) : List<&2, Maybe<&2, Bool>>}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}: {==}
    case Nt.Wd.ctor{_}: {==}
    case Nt.Wd.odd{_}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{0n}: {==}
    case Nt.Wd.nat{1n+_}: {==}
    case Nt.Wd.word{0n, WNil{}}: {==}
    case Nt.Wd.word{1n+_, WCon{_, _}}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.raw{_}: {==}
    case Nt.Wd.flat{_, _}: {==}
    case Nt.Wd.arr{_, _, _, False{}}: {==}
    case Nt.Wd.arr{_, _, _, True{}}: {==}

def all.at(+i: Nat, +w: Nt.Wd, -y: Nt.Wd, -j: Nat) ->
  {nth(Maybe<&2, Bool>, i, All.lhs(w, y, j), None{}) == nth(Maybe<&2, Bool>, i, All.rhs(w, j), None{}) : Maybe<&2, Bool>}:
  Equal.cong(List<&2, Maybe<&2, Bool>>, Maybe<&2, Bool>, xs => nth(Maybe<&2, Bool>, i, xs, None{}), All.lhs(w, y, j), All.rhs(w, j), all.res(w, y, j))

def kind.eq.low(w: Nt.Wd, +n: Nu.Nums, +j: U32, +mk: Nu.Made(n), o: Re.Ok(n, w),
  +hj: {U32.is_lt(j, 18) == True{} : Bool}, +h0: {U32.is_eq(0, j) == False{} : Bool},
  +h15: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool}) ->
  {U32.is_eq(Lk.Wd.kind(n, w), j) == U32.is_eq(Wd.low(w), j) : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +u}:
      (_, (in_k, _)) = o
      Equal.trans(Bool, U32.is_eq(Nu.Lab(n, k), j), False{}, U32.is_eq(0, j), Re.lab.ne(n, k, j, mk, in_k, Q.lt.trans(j, 18, 64, hj, {==})), Equal.sym(Bool, U32.is_eq(0, j), False{}, h0))
    case Nt.Wd.ctor{+k}:
      (_, in_k) = o
      Equal.trans(Bool, U32.is_eq(Nu.Lab(n, k), j), False{}, U32.is_eq(0, j), Re.lab.ne(n, k, j, mk, in_k, Q.lt.trans(j, 18, 64, hj, {==})), Equal.sym(Bool, U32.is_eq(0, j), False{}, h0))
    case Nt.Wd.odd{+k}:
      (_, in_k) = o
      Equal.trans(Bool, U32.is_eq(Nu.Lab(n, k), j), False{}, U32.is_eq(0, j), Re.lab.ne(n, k, j, mk, in_k, Q.lt.trans(j, 18, 64, hj, {==})), Equal.sym(Bool, U32.is_eq(0, j), False{}, h0))
    case Nt.Wd.word{+c, +x0}:
      Equal.trans(Bool, U32.is_eq(Em.Kind.word(c), j), False{}, U32.is_eq(0, j), word.ne(c, j, size(n, c, x0, o), hj), Equal.sym(Bool, U32.is_eq(0, j), False{}, h0))
    case Nt.Wd.hdr{+c, +f}:
      Equal.trans(Bool, U32.is_eq(Em.Kind.hdr(c), j), False{}, U32.is_eq(0, j), hdr.ne.low(c, j, h15), Equal.sym(Bool, U32.is_eq(0, j), False{}, h0))
    case Nt.Wd.arr{+a, +s, +k, +u}:
      Equal.trans(Bool, U32.is_eq(Em.Flat.kind(s, k), j), False{}, U32.is_eq(0, j), Re.arr.ne(n, a, s, k, u, j, o, Q.lt.trans(j, 18, 64, hj, {==})), Equal.sym(Bool, U32.is_eq(0, j), False{}, h0))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.raw{_}: {==}
    case Nt.Wd.flat{_, _}: {==}

def low.test(+i: Nat, +w: Nt.Wd, +n: Nu.Nums, +j: U32, -t: Nt.Test, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w),
  +hj: {U32.is_lt(j, 18) == True{} : Bool}, +h0: {U32.is_eq(0, j) == False{} : Bool},
  +h15: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool},
  hok: {Res.ok(Nt.Test.run(t, w, y), U32.is_eq(Wd.low(w), j)) == Some{U32.is_eq(Wd.low(w), j)} : Maybe<&2, Bool>},
  e: {Nt.Test.run(t, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), j) == b : Bool}:
  Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, w), j), U32.is_eq(Wd.low(w), j), b,
    kind.eq.low(w, n, j, mk, o, hj, h0, h15), res.ok(Nt.Test.run(t, w, y), U32.is_eq(Wd.low(w), j), b, hok, e))

def list3.eq(+a1: Bool, +b1: Bool, +a2: Bool, +b2: Bool, +a3: Bool, +b3: Bool,
  h1: {a1 == b1 : Bool}, h2: {a2 == b2 : Bool}, h3: {a3 == b3 : Bool}) -> {[a1, a2, a3] == [b1, b2, b3] : List<&2, Bool>}:
  %h1 : {[a1, a2, a3] == [_, b2, b3] : List<&2, Bool>}
  %h2 : {[a1, a2, a3] == [a1, _, b3] : List<&2, Bool>}
  %h3 : {[a1, a2, a3] == [a1, a2, _] : List<&2, Bool>}
  {==}

def list4.eq(+a1: Bool, +b1: Bool, +a2: Bool, +b2: Bool, +a3: Bool, +b3: Bool, +a4: Bool, +b4: Bool,
  h1: {a1 == b1 : Bool}, h2: {a2 == b2 : Bool}, h3: {a3 == b3 : Bool}, h4: {a4 == b4 : Bool}) ->
  {[a1, a2, a3, a4] == [b1, b2, b3, b4] : List<&2, Bool>}:
  %h1 : {[a1, a2, a3, a4] == [_, b2, b3, b4] : List<&2, Bool>}
  %h2 : {[a1, a2, a3, a4] == [a1, _, b3, b4] : List<&2, Bool>}
  %h3 : {[a1, a2, a3, a4] == [a1, a2, _, b4] : List<&2, Bool>}
  %h4 : {[a1, a2, a3, a4] == [a1, a2, a3, _] : List<&2, Bool>}
  {==}

def K4.lhs(+n: Nu.Nums, +w: Nt.Wd) -> List<&2, Bool>:
  [Ra.Range(Lk.Wd.kind(n, w), 6, 3), Ra.Range(Lk.Wd.kind(n, w), 7, 2), Bool.not(U32.is_lt(Lk.Wd.kind(n, w), 16)), Ft.Has(Lk.Wd.kind(n, w))]

def K4.rhs(+w: Nt.Wd) -> List<&2, Bool>:
  [Wd.pair(w), Wd.live(w), Wd.is_ctor(w), Wd.is_arr(w)]

def k4.lab(+n: Nu.Nums, +k: List<&2, Word(8n)>, +mk: Nu.Made(n), +in_k: Nu.Used(n, k)) ->
  {[Ra.Range(Nu.Lab(n, k), 6, 3), Ra.Range(Nu.Lab(n, k), 7, 2), Bool.not(U32.is_lt(Nu.Lab(n, k), 16)), Ft.Has(Nu.Lab(n, k))] == [False{}, False{}, True{}, False{}] : List<&2, Bool>}:
  list4.eq(Ra.Range(Nu.Lab(n, k), 6, 3), False{}, Ra.Range(Nu.Lab(n, k), 7, 2), False{}, Bool.not(U32.is_lt(Nu.Lab(n, k), 16)), True{}, Ft.Has(Nu.Lab(n, k)), False{},
    Ra.lab(n, k, 6n, 3n, mk, in_k, {==}, {==}, r => {==}),
    Ra.lab(n, k, 7n, 2n, mk, in_k, {==}, {==}, r => {==}),
    not.f(U32.is_lt(Nu.Lab(n, k), 16), Q.lt.not(16, Nu.Lab(n, k), Re.lab.past(n, k, 16, mk, in_k, {==}))),
    Ft.has.no(Nu.Lab(n, k), Nu.below(n, k, mk)))

def k4.eq(w: Nt.Wd, +n: Nu.Nums, +mk: Nu.Made(n), o: Re.Ok(n, w)) ->
  {K4.lhs(n, w) == K4.rhs(w) : List<&2, Bool>}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +u}:
      (_, (in_k, _)) = o; k4.lab(n, k, mk, in_k)
    case Nt.Wd.ctor{+k}:
      (_, in_k) = o; k4.lab(n, k, mk, in_k)
    case Nt.Wd.odd{+k}:
      (_, in_k) = o; k4.lab(n, k, mk, in_k)
    case Nt.Wd.word{0n, WNil{}}: {==}
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      +sz = size(n, 1n+c, WCon{b0, x0}, o)
      list4.eq(Ra.Range(Em.Kind.word(1n+c), 6, 3), False{}, Ra.Range(Em.Kind.word(1n+c), 7, 2), False{}, Bool.not(U32.is_lt(Em.Kind.word(1n+c), 16)), True{}, Ft.Has(Em.Kind.word(1n+c)), False{},
        word.no_pair(1n+c, sz), word.no_live(1n+c, sz),
        not.f(U32.is_lt(Em.Kind.word(1n+c), 16), Q.lt.not(16, Em.Kind.word(1n+c), Q.lt.le.trans(16, 18, Em.Kind.word(1n+c), {==}, word.least(1n+c, sz)))),
        Ft.has.no(Em.Kind.word(1n+c), Q.lt.trans(Em.Kind.word(1n+c), 64, 16777216, word.most(1n+c, sz), {==})))
    case Nt.Wd.arr{+a, +s, +k, +u}:
      +f = Re.arr.fits(n, a, s, k, u, o)
      +bg = Ft.not.lt(Em.Flat.kind(s, k), 64, Q.lt.not(64, Em.Flat.kind(s, k), Ft.past(64, s, k, f, {==})))
      list4.eq(Ra.Range(Em.Flat.kind(s, k), 6, 3), False{}, Ra.Range(Em.Flat.kind(s, k), 7, 2), False{}, Bool.not(U32.is_lt(Em.Flat.kind(s, k), 16)), True{}, Ft.Has(Em.Flat.kind(s, k)), True{},
        Ra.past(Em.Flat.kind(s, k), 6n, 3n, bg, {==}, {==}, r => {==}),
        Ra.past(Em.Flat.kind(s, k), 7n, 2n, bg, {==}, {==}, r => {==}),
        not.f(U32.is_lt(Em.Flat.kind(s, k), 16), Q.lt.not(16, Em.Flat.kind(s, k), Ft.past(16, s, k, f, {==}))),
        Ft.has(s, k, f))
    case Nt.Wd.hdr{+c, +f}:
      (_, u) = o
      list4.eq(Ra.Range(Em.Kind.hdr(c), 6, 3), Ra.Range(Em.Kind.hdr(c), 6, 3), Ra.Range(Em.Kind.hdr(c), 7, 2), Ra.Range(Em.Kind.hdr(c), 7, 2), Bool.not(U32.is_lt(Em.Kind.hdr(c), 16)), Bool.not(U32.is_lt(Em.Kind.hdr(c), 16)), Ft.Has(Em.Kind.hdr(c)), False{},
        {==}, {==}, {==}, Ft.has.no(Em.Kind.hdr(c), hdr.less(c, u)))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.raw{_}: {==}
    case Nt.Wd.flat{_, _}: {==}

def flags.ptr(+u: Bool, +d: Bool, +m: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {[U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 4n)), U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 6n)), U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 5n))] == [d, u, True{}] : List<&2, Bool>}:
  list3.eq(U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 4n)), d,
           U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 6n)), u,
           U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 5n)), True{},
    Tg.owned.data(u, d, m, hm), Tg.owned.unique(u, d, m, hm), Tg.owned.ptr(u, d, m, hm))

def flags.eq(w: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, w)) ->
  {[U321.Bit(U32.shrn(Lk.Wd.flags(w), 4n)), U321.Bit(U32.shrn(Lk.Wd.flags(w), 6n)), U321.Bit(U32.shrn(Lk.Wd.flags(w), 5n))] == [Wd.data(w), Wd.unique(w), Wd.ptr(w)] : List<&2, Bool>}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +u}: (_, (_, (_, h3))) = o; flags.ptr(u, d, c, h3)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +u}: flags.ptr(u, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +u}: flags.ptr(u, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +u}: flags.ptr(u, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u}: flags.ptr(u, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u}: flags.ptr(u, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u}: flags.ptr(u, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u}: flags.ptr(u, d, 0n, {==})
    case Nt.Wd.ctor{_}: {==}
    case Nt.Wd.odd{_}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.word{_, _}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.raw{_}: {==}
    case Nt.Wd.flat{_, _}: {==}
    case Nt.Wd.arr{_, _, _, _}: {==}

def flag.at(+k: Nat, +w: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, w)) ->
  {nth(Bool, k, [U321.Bit(U32.shrn(Lk.Wd.flags(w), 4n)), U321.Bit(U32.shrn(Lk.Wd.flags(w), 6n)), U321.Bit(U32.shrn(Lk.Wd.flags(w), 5n))], False{}) == nth(Bool, k, [Wd.data(w), Wd.unique(w), Wd.ptr(w)], False{}) : Bool}:
  Equal.cong(List<&2, Bool>, Bool, xs => nth(Bool, k, xs, False{}),
    [U321.Bit(U32.shrn(Lk.Wd.flags(w), 4n)), U321.Bit(U32.shrn(Lk.Wd.flags(w), 6n)), U321.Bit(U32.shrn(Lk.Wd.flags(w), 5n))],
    [Wd.data(w), Wd.unique(w), Wd.ptr(w)], flags.eq(w, n, o))

def word.low.ne(+j: Nat, +k: U32, hj: {Nat.is_le(j, 32n) == True{} : Bool}, hk: {U32.is_lt(k, 18) == True{} : Bool}) -> {U32.is_eq(k, Em.Kind.word(j)) == False{} : Bool}:
  Q.eq.sym(Em.Kind.word(j), k, False{}, word.ne(j, k, hj, hk))

def word.big.ne(+j: Nat, hj: {Nat.is_le(j, 32n) == True{} : Bool}) -> {U32.is_eq(33554431, Em.Kind.word(j)) == False{} : Bool}:
  Q.eq.sym(Em.Kind.word(j), 33554431, False{}, Q.lt.ne(Em.Kind.word(j), 33554431, Q.lt.trans(Em.Kind.word(j), 64, 33554431, word.most(j, hj), {==})))

# Tests
# -----

def fun(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.fun{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 10) == b : Bool}:
  low.test(0n, w, n, 10, Nt.Test.fun{}, y, b, mk, o, {==}, {==}, {==}, all.at(0n, w, y, 0n), e)

def exp(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.exp{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 11) == b : Bool}:
  low.test(1n, w, n, 11, Nt.Test.exp{}, y, b, mk, o, {==}, {==}, {==}, all.at(1n, w, y, 0n), e)

def is_lab(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_lab{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 5) == b : Bool}:
  low.test(2n, w, n, 5, Nt.Test.is_lab{}, y, b, mk, o, {==}, {==}, {==}, all.at(2n, w, y, 0n), e)

def con(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.con{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 9) == b : Bool}:
  low.test(3n, w, n, 9, Nt.Test.con{}, y, b, mk, o, {==}, {==}, {==}, all.at(3n, w, y, 0n), e)

def pair.q0(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 6) == b : Bool}:
  low.test(4n, w, n, 6, Nt.Test.pair{Bk.Quan.Q0{}}, y, b, mk, o, {==}, {==}, {==}, all.at(4n, w, y, 0n), e)

def pair.q1(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 7) == b : Bool}:
  low.test(5n, w, n, 7, Nt.Test.pair{Bk.Quan.Q1{}}, y, b, mk, o, {==}, {==}, {==}, all.at(5n, w, y, 0n), e)

def pair.q2(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 8) == b : Bool}:
  low.test(6n, w, n, 8, Nt.Test.pair{Bk.Quan.Q2{}}, y, b, mk, o, {==}, {==}, {==}, all.at(6n, w, y, 0n), e)

def nat(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.nat{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 16) == b : Bool}:
  low.test(7n, w, n, 16, Nt.Test.num{Nt.Num.nat{}}, y, b, mk, o, {==}, {==}, {==}, all.at(7n, w, y, 0n), e)

def u32(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.u32{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 17) == b : Bool}:
  low.test(8n, w, n, 17, Nt.Test.num{Nt.Num.u32{}}, y, b, mk, o, {==}, {==}, {==}, all.at(8n, w, y, 0n), e)

def fwd(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.fwd{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 13) == b : Bool}:
  low.test(9n, w, n, 13, Nt.Test.fwd{}, y, b, mk, o, {==}, {==}, {==}, all.at(9n, w, y, 0n), e)

def is_pair(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_pair{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}:
  Equal.trans(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), Wd.pair(w), b, Equal.cong(List<&2, Bool>, Bool, xs => nth(Bool, 0n, xs, False{}), K4.lhs(n, w), K4.rhs(w), k4.eq(w, n, mk, o)), res.ok(Nt.Test.run(Nt.Test.is_pair{}, w, y), Wd.pair(w), b, all.at(10n, w, y, 0n), e))

def live(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.live{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}:
  Equal.trans(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), Wd.live(w), b, Equal.cong(List<&2, Bool>, Bool, xs => nth(Bool, 1n, xs, False{}), K4.lhs(n, w), K4.rhs(w), k4.eq(w, n, mk, o)), res.ok(Nt.Test.run(Nt.Test.live{}, w, y), Wd.live(w), b, all.at(11n, w, y, 0n), e))

def word.eq.pred(w: Nt.Wd, +n: Nu.Nums, +j: Nat, +hj: {Nat.is_le(j, 32n) == True{} : Bool}, +mk: Nu.Made(n), o: Re.Ok(n, w)) ->
  {U32.is_eq(Lk.Wd.kind(n, w), Em.Kind.word(j)) == Wd.is_word(w, j) : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +u}: (_, (in_k, _)) = o; Re.lab.ne(n, k, Em.Kind.word(j), mk, in_k, word.most(j, hj))
    case Nt.Wd.ctor{+k}: (_, in_k) = o; Re.lab.ne(n, k, Em.Kind.word(j), mk, in_k, word.most(j, hj))
    case Nt.Wd.odd{+k}: (_, in_k) = o; Re.lab.ne(n, k, Em.Kind.word(j), mk, in_k, word.most(j, hj))
    case Nt.Wd.word{+c, +x0}: word.eq(c, j, size(n, c, x0, o), hj)
    case Nt.Wd.arr{+a, +s, +k, +u}: Re.arr.ne(n, a, s, k, u, Em.Kind.word(j), o, word.most(j, hj))
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}: word.low.ne(j, 6, hj, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}: word.low.ne(j, 7, hj, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}: word.low.ne(j, 8, hj, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}: word.low.ne(j, 9, hj, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}: word.low.ne(j, 10, hj, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}: word.low.ne(j, 11, hj, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}: word.low.ne(j, 12, hj, {==})
    case Nt.Wd.lab{_}: word.low.ne(j, 5, hj, {==})
    case Nt.Wd.rfl{}: word.low.ne(j, 2, hj, {==})
    case Nt.Wd.opq{}: word.low.ne(j, 3, hj, {==})
    case Nt.Wd.nil{}: word.low.ne(j, 4, hj, {==})
    case Nt.Wd.nat{_}: word.low.ne(j, 16, hj, {==})
    case Nt.Wd.u32{_}: word.low.ne(j, 17, hj, {==})
    case Nt.Wd.fun{_}: word.low.ne(j, 10, hj, {==})
    case Nt.Wd.exp{_}: word.low.ne(j, 11, hj, {==})
    case Nt.Wd.fwd{_}: word.low.ne(j, 13, hj, {==})
    case Nt.Wd.none{}: word.big.ne(j, hj)
    case Nt.Wd.adr{_}: word.big.ne(j, hj)
    case Nt.Wd.num{_}: word.big.ne(j, hj)
    case Nt.Wd.slot{_, _}: word.big.ne(j, hj)
    case Nt.Wd.raw{_}: word.big.ne(j, hj)
    case Nt.Wd.flat{_, _}: word.big.ne(j, hj)

def word(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +j: Nat, +hj: {Nat.is_le(j, 32n) == True{} : Bool}, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.word{j}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), Em.Kind.word(j)) == b : Bool}:
  Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, w), Em.Kind.word(j)), Wd.is_word(w, j), b, word.eq.pred(w, n, j, hj, mk, o), res.ok(Nt.Test.run(Nt.Test.num{Nt.Num.word{j}}, w, y), Wd.is_word(w, j), b, all.at(12n, w, y, j), e))

def is_ctor(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_ctor{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.not(U32.is_lt(Lk.Wd.kind(n, w), 16)) == b : Bool}:
  Equal.trans(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, w), 16)), Wd.is_ctor(w), b, Equal.cong(List<&2, Bool>, Bool, xs => nth(Bool, 2n, xs, False{}), K4.lhs(n, w), K4.rhs(w), k4.eq(w, n, mk, o)), res.ok(Nt.Test.run(Nt.Test.is_ctor{}, w, y), Wd.is_ctor(w), b, all.at(13n, w, y, 0n), e))

def arr(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.arr{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ft.Has(Lk.Wd.kind(n, w)) == b : Bool}:
  Equal.trans(Bool, Ft.Has(Lk.Wd.kind(n, w)), Wd.is_arr(w), b, Equal.cong(List<&2, Bool>, Bool, xs => nth(Bool, 3n, xs, False{}), K4.lhs(n, w), K4.rhs(w), k4.eq(w, n, mk, o)), res.ok(Nt.Test.run(Nt.Test.arr{}, w, y), Wd.is_arr(w), b, all.at(14n, w, y, 0n), e))

def data(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.data{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(U32.shrn(Lk.Wd.flags(w), 4n)) == b : Bool}:
  Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(w), 4n)), Wd.data(w), b, flag.at(0n, w, n, o), res.ok(Nt.Test.run(Nt.Test.data{}, w, y), Wd.data(w), b, all.at(15n, w, y, 0n), e))

def unique(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.unique{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(U32.shrn(Lk.Wd.flags(w), 6n)) == b : Bool}:
  Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(w), 6n)), Wd.unique(w), b, flag.at(1n, w, n, o), res.ok(Nt.Test.run(Nt.Test.unique{}, w, y), Wd.unique(w), b, all.at(16n, w, y, 0n), e))

def ptr(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.ptr{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(U32.shrn(Lk.Wd.flags(w), 5n)) == b : Bool}:
  Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(w), 5n)), Wd.ptr(w), b, flag.at(2n, w, n, o), res.ok(Nt.Test.run(Nt.Test.ptr{}, w, y), Wd.ptr(w), b, all.at(17n, w, y, 0n), e))

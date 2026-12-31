# Link: the tests of a kind
# =========================
#
# The kind of a word (Lk.Wd.kind) says what the test of Native says.

import Base
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../shared/proofs/word.bend as WoP
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./flat.bend as Ft
import ./rel.bend as Re
import ./look.bend as Lk
import ./range.bend as Ra
import ./words.bend as Wo
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nms

# Words
# -----

# a and b are the same
def Same(a: Bool, b: Bool) -> Bool:
  match a:
    case False{}: Bool.not(b)
    case True{}: b

def same(a: Bool, b: Bool, h: {Same(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}: K.ff({False{} == True{} : Bool}, h)
    case True{} False{}: K.ff({True{} == False{} : Bool}, h)

# Each table is a def without parameters, where the Lean kernel shares what it computes.

def Least(n: Nat) -> Bool:
  U32.is_le(18, Em.Kind.word(n))

def word.least.all() -> {Wo.Each(~Least, Nms.n32(), 0n) == True{} : Bool}:
  {==}

def word.least(+m: Nat, h: {Nat.is_le(m, Nms.n32()) == True{} : Bool}) -> {U32.is_le(18, Em.Kind.word(m)) == True{} : Bool}:
  Wo.each(~Least, Nms.n32(), m, word.least.all(), h)

def Most(n: Nat) -> Bool:
  U32.is_lt(Em.Kind.word(n), 64)

def word.most.all() -> {Wo.Each(~Most, Nms.n32(), 0n) == True{} : Bool}:
  {==}

def word.most(+m: Nat, h: {Nat.is_le(m, Nms.n32()) == True{} : Bool}) -> {U32.is_lt(Em.Kind.word(m), 64) == True{} : Bool}:
  Wo.each(~Most, Nms.n32(), m, word.most.all(), h)

# the kinds below 18 are of no Word
def word.ne(+m: Nat, +j: U32, h: {Nat.is_le(m, Nms.n32()) == True{} : Bool}, hj: {U32.is_lt(j, 18) == True{} : Bool}) -> {U32.is_eq(Em.Kind.word(m), j) == False{} : Bool}:
  WoP.word.kind.ne_lt18(m, j, h, hj)

# each size of Words has its own kind
def word.eq(+m: Nat, +j: Nat, +h: {Nat.is_le(m, Nms.n32()) == True{} : Bool}, +g: {Nat.is_le(j, Nms.n32()) == True{} : Bool}) -> {U32.is_eq(Em.Kind.word(m), Em.Kind.word(j)) == Nat.is_eq(m, j) : Bool}:
  %Equal.sym(U32, Em.Kind.word(m), U.U(18n+m), U.add(Nms.n18(), m)) : {U32.is_eq(_, Em.Kind.word(j)) == Nat.is_eq(m, j) : Bool}
  %Equal.sym(U32, Em.Kind.word(j), U.U(18n+j), U.add(Nms.n18(), j)) : {U32.is_eq(U.U(18n+m), _) == Nat.is_eq(m, j) : Bool}
  %Equal.sym(Cmp, U32.cmp(U.U(18n+m), U.U(18n+j)), Nat.cmp(18n+m, 18n+j), U.cmp(18n+m, 18n+j, N.fits.le(Nms.n32(), 18n+m, Nms.n50(), h, {==}), N.fits.le(Nms.n32(), 18n+j, Nms.n50(), g, {==}))) : {Cmp.is_eq(_) == Nat.is_eq(m, j) : Bool}
  {==}

def size(-n: Nu.Nums, +m: Nat, -x: Word(m), o: Re.Ok(n, Nt.Wd.word{m, x})) -> {Nat.is_le(m, Nms.n32()) == True{} : Bool}:
  (e, _) = o
  Lk.word.fits(m, x, Nt.Wd.word{m, x}, e)

def No.pair(n: Nat) -> Bool:
  Bool.not(Ra.Range(Em.Kind.word(n), 6, 3))

def word.no_pair.all() -> {Wo.Each(~No.pair, Nms.n32(), 0n) == True{} : Bool}:
  {==}

def word.no_pair(+m: Nat, h: {Nat.is_le(m, Nms.n32()) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 6, 3) == False{} : Bool}:
  K.not.t(Ra.Range(Em.Kind.word(m), 6, 3), Wo.each(~No.pair, Nms.n32(), m, word.no_pair.all(), h))

def No.live(n: Nat) -> Bool:
  Bool.not(Ra.Range(Em.Kind.word(n), 7, 2))

def word.no_live.all() -> {Wo.Each(~No.live, Nms.n32(), 0n) == True{} : Bool}:
  {==}

def word.no_live(+m: Nat, h: {Nat.is_le(m, Nms.n32()) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 7, 2) == False{} : Bool}:
  K.not.t(Ra.Range(Em.Kind.word(m), 7, 2), Wo.each(~No.live, Nms.n32(), m, word.no_live.all(), h))

def Con.at(+n: Nat) -> Bool:
  Same(Ra.Range(Em.Kind.word(n), 19, 32), Nat.is_lt(0n, n))

def Con.is(n: Nat) -> Bool:
  Con.at(n)

def word.con.all() -> {Wo.Each(~Con.is, Nms.n32(), 0n) == True{} : Bool}:
  {==}

def word.con(+m: Nat, h: {Nat.is_le(m, Nms.n32()) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 19, 32) == Nat.is_lt(0n, m) : Bool}:
  same(Ra.Range(Em.Kind.word(m), 19, 32), Nat.is_lt(0n, m), Wo.each(~Con.is, Nms.n32(), m, word.con.all(), h))

def Room.at(+n: Nat) -> Bool:
  Same(Ra.Range(Em.Kind.word(n), 18, 32), Nat.is_lt(n, Nms.n32()))

def Room.is(n: Nat) -> Bool:
  Room.at(n)

def word.room.all() -> {Wo.Each(~Room.is, Nms.n32(), 0n) == True{} : Bool}:
  {==}

def word.room(+m: Nat, h: {Nat.is_le(m, Nms.n32()) == True{} : Bool}) -> {Ra.Range(Em.Kind.word(m), 18, 32) == Nat.is_lt(m, Nms.n32()) : Bool}:
  same(Ra.Range(Em.Kind.word(m), 18, 32), Nat.is_lt(m, Nms.n32()), Wo.each(~Room.is, Nms.n32(), m, word.room.all(), h))

def hdr.ne.low(+m: Nat, +j: U32, hj: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool}) -> {U32.is_eq(Em.Kind.hdr(m), j) == False{} : Bool}:
  WoP.hdr.ne.low(m, j, hj)

def hdr.less.bits(a: Word(Nms.n18())) -> {U32.is_lt(U32.or(15, U32.shln(U32{W.cat(Nms.n18(), 14n, a, Word.zero(14n))}, 6n)), 16777216) == True{} : Bool}:
  match a:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WNil{}}}}}}}}}}}}}}}}}}}:
      {==}

# the first word of a cell is no flat array
def hdr.less(+m: Nat, h: {N.fits(Nms.n18(), m) == True{} : Bool}) -> {U32.is_lt(Em.Kind.hdr(m), 16777216) == True{} : Bool}:
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(Nms.n32(), m)}, N.u32.from(m)) : {U32.is_lt(U32.or(15, U32.shln(_, 6n)), 16777216) == True{} : Bool}
  %N.pad(m, Nms.n18(), 14n, h) : {U32.is_lt(U32.or(15, U32.shln(U32{_}, 6n)), 16777216) == True{} : Bool}
  %Equal.sym(Word(Nms.n32()), Sd.Word.pad(Nms.n18(), 14n, N.from(Nms.n18(), m)), W.cat(Nms.n18(), 14n, N.from(Nms.n18(), m), Word.zero(14n)), W.pad.cat(Nms.n18(), 14n, N.from(Nms.n18(), m))) : {U32.is_lt(U32.or(15, U32.shln(U32{_}, 6n)), 16777216) == True{} : Bool}
  hdr.less.bits(N.from(Nms.n18(), m))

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

type All.Deep is Data:
  All.Deep.none{}
  All.Deep.ptr{t: Nt.Cell, d: Bool, a: Nat, u: Bool}
  All.Deep.nat{n: Nat}
  All.Deep.word{n: Nat, x: Word(n)}
  All.Deep.arr{a: Nat, s: Nat, k: Nat, u: Bool}

def All.Deep.of(w: Nt.Wd) -> All.Deep:
  match w:
    case Nt.Wd.ptr{t, d, a, u}: All.Deep.ptr{t, d, a, u}
    case Nt.Wd.nat{n}: All.Deep.nat{n}
    case Nt.Wd.word{n, x}: All.Deep.word{n, x}
    case Nt.Wd.arr{a, s, k, u}: All.Deep.arr{a, s, k, u}
    case _: All.Deep.none{}

def All.res.d(d: All.Deep, w: Nt.Wd, y: Nt.Wd, j: Nat) -> List<&2, Maybe<&2, Bool>>:
  match d:
    case All.Deep.none{}: All.rhs(w, j)
    case All.Deep.ptr{t, d0, a, u}: All.lhs(Nt.Wd.ptr{t, d0, a, u}, y, j)
    case All.Deep.nat{n}: All.lhs(Nt.Wd.nat{n}, y, j)
    case All.Deep.word{n, x}: All.lhs(Nt.Wd.word{n, x}, y, j)
    case All.Deep.arr{a, s, k, u}: All.lhs(Nt.Wd.arr{a, s, k, u}, y, j)

def all.res.ptr(t: Nt.Cell, -d: Bool, -a: Nat, -u: Bool, -y: Nt.Wd, -j: Nat) -> {All.lhs(Nt.Wd.ptr{t, d, a, u}, y, j) == All.rhs(Nt.Wd.ptr{t, d, a, u}, j) : List<&2, Maybe<&2, Bool>>}:
  match t:
    case Nt.Cell.ctor{_, _}: {==}
    case Nt.Cell.pair{Bk.Quan.Q0{}}: {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}}: {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}}: {==}
    case Nt.Cell.con{}: {==}
    case Nt.Cell.fun{}: {==}
    case Nt.Cell.exp{}: {==}
    case Nt.Cell.frame{}: {==}

def All.rhs.d(d: All.Deep, w: Nt.Wd, j: Nat) -> List<&2, Maybe<&2, Bool>>:
  match d:
    case All.Deep.none{}: All.rhs(w, j)
    case All.Deep.ptr{t, d0, a, u}: All.rhs(Nt.Wd.ptr{t, d0, a, u}, j)
    case All.Deep.nat{n}: All.rhs(Nt.Wd.nat{n}, j)
    case All.Deep.word{n, x}: All.rhs(Nt.Wd.word{n, x}, j)
    case All.Deep.arr{a, s, k, u}: All.rhs(Nt.Wd.arr{a, s, k, u}, j)

def all.rhs.eq(w: Nt.Wd, -j: Nat) -> {All.rhs(w, j) == All.rhs.d(All.Deep.of(w), w, j) : List<&2, Maybe<&2, Bool>>}:
  Nv.wd.at.f(Nms.n99(), List<&2, Maybe<&2, Bool>>, w, z => All.rhs(z, j), z => All.rhs.d(All.Deep.of(z), z, j), z => r => {r == All.rhs.d(All.Deep.of(z), z, j) : List<&2, Maybe<&2, Bool>>}, _ => {==}, {==}, Unit{})

def all.res.by(d: All.Deep, -w: Nt.Wd, -y: Nt.Wd, -j: Nat) -> {All.res.d(d, w, y, j) == All.rhs.d(d, w, j) : List<&2, Maybe<&2, Bool>>}:
  match d:
    case All.Deep.none{}: {==}
    case All.Deep.ptr{t, d0, a, u}: all.res.ptr(t, d0, a, u, y, j)
    case All.Deep.nat{0n}: {==}
    case All.Deep.nat{1n+_}: {==}
    case All.Deep.word{0n, WNil{}}: {==}
    case All.Deep.word{1n+_, WCon{_, _}}: {==}
    case All.Deep.arr{_, _, _, False{}}: {==}
    case All.Deep.arr{_, _, _, True{}}: {==}

def all.res(w: Nt.Wd, -y: Nt.Wd, -j: Nat) -> {All.lhs(w, y, j) == All.rhs(w, j) : List<&2, Maybe<&2, Bool>>}:
  Nv.wd.at.f(Nms.n99(), List<&2, Maybe<&2, Bool>>, w, z => All.lhs(z, y, j), z => All.res.d(All.Deep.of(z), z, y, j), z => r => {r == All.rhs(z, j) : List<&2, Maybe<&2, Bool>>},
    +z => Equal.trans(List<&2, Maybe<&2, Bool>>, All.res.d(All.Deep.of(z), z, y, j), All.rhs.d(All.Deep.of(z), z, j), All.rhs(z, j), all.res.by(All.Deep.of(z), z, y, j), Equal.sym(List<&2, Maybe<&2, Bool>>, All.rhs(z, j), All.rhs.d(All.Deep.of(z), z, j), all.rhs.eq(z, j))), {==}, Unit{})

def all.at(+i: Nat, +w: Nt.Wd, -y: Nt.Wd, -j: Nat) ->
  {nth(Maybe<&2, Bool>, i, All.lhs(w, y, j), None{}) == nth(Maybe<&2, Bool>, i, All.rhs(w, j), None{}) : Maybe<&2, Bool>}:
  Equal.cong(List<&2, Maybe<&2, Bool>>, Maybe<&2, Bool>, xs => nth(Maybe<&2, Bool>, i, xs, None{}), All.lhs(w, y, j), All.rhs(w, j), all.res(w, y, j))

def Wd.dyn(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _, _}: True{}
    case Nt.Wd.ctor{_}: True{}
    case Nt.Wd.odd{_}: True{}
    case Nt.Wd.word{_, _}: True{}
    case Nt.Wd.hdr{_, _}: True{}
    case Nt.Wd.arr{_, _, _, _}: True{}
    case _: False{}

def Kind.d.b(dyn: Bool, w: Nt.Wd, n: Nu.Nums) -> U32:
  match dyn:
    case True{}: Lk.Wd.kind(n, w)
    case False{}: Wd.low(w)

def kind.eq.d(w: Nt.Wd, +n: Nu.Nums) -> {Lk.Wd.kind(n, w) == Kind.d.b(Wd.dyn(w), w, n) : U32}:
  Nv.wd.at.f(Nms.n99(), U32, w, z => Lk.Wd.kind(n, z), z => Kind.d.b(Wd.dyn(z), z, n), z => r => {r == Kind.d.b(Wd.dyn(z), z, n) : U32}, _ => {==}, {==}, Unit{})

def wd.dyn.elim(w: Nt.Wd, -G: Nt.Wd -> Type,
  h_ptr: @+t: Nt.Cell -> @+d: Bool -> @+a: Nat -> @+u: Bool -> G(Nt.Wd.ptr{t, d, a, u}),
  h_ctor: @+k: List<&2, Word(8n)> -> G(Nt.Wd.ctor{k}),
  h_odd: @+k: List<&2, Word(8n)> -> G(Nt.Wd.odd{k}),
  h_word: @+c: Nat -> @+x0: Word(c) -> G(Nt.Wd.word{c, x0}),
  h_hdr: @+c: Nat -> @+f: Nt.Fn -> G(Nt.Wd.hdr{c, f}),
  h_arr: @+a: Nat -> @+s: Nat -> @+k: Nat -> @+u: Bool -> G(Nt.Wd.arr{a, s, k, u}),
  h_low: @+z: Nt.Wd -> {Wd.dyn(z) == False{} : Bool} -> G(z)) -> G(w):
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +u}: h_ptr(t, d, a, u)
    case Nt.Wd.ctor{+k}: h_ctor(k)
    case Nt.Wd.odd{+k}: h_odd(k)
    case Nt.Wd.lab{+k}: h_low(Nt.Wd.lab{k}, {==})
    case Nt.Wd.rfl{}: h_low(Nt.Wd.rfl{}, {==})
    case Nt.Wd.opq{}: h_low(Nt.Wd.opq{}, {==})
    case Nt.Wd.nil{}: h_low(Nt.Wd.nil{}, {==})
    case Nt.Wd.nat{+k}: h_low(Nt.Wd.nat{k}, {==})
    case Nt.Wd.word{+c, +x0}: h_word(c, x0)
    case Nt.Wd.u32{+k}: h_low(Nt.Wd.u32{k}, {==})
    case Nt.Wd.fun{+f}: h_low(Nt.Wd.fun{f}, {==})
    case Nt.Wd.exp{+f}: h_low(Nt.Wd.exp{f}, {==})
    case Nt.Wd.none{}: h_low(Nt.Wd.none{}, {==})
    case Nt.Wd.hdr{+c, +f}: h_hdr(c, f)
    case Nt.Wd.fwd{+a}: h_low(Nt.Wd.fwd{a}, {==})
    case Nt.Wd.adr{+a}: h_low(Nt.Wd.adr{a}, {==})
    case Nt.Wd.num{+k}: h_low(Nt.Wd.num{k}, {==})
    case Nt.Wd.arr{+a, +s, +k, +u}: h_arr(a, s, k, u)
    case Nt.Wd.flat{+a, +b}: h_low(Nt.Wd.flat{a, b}, {==})
    case Nt.Wd.slot{+a, +b}: h_low(Nt.Wd.slot{a, b}, {==})
    case Nt.Wd.raw{+a}: h_low(Nt.Wd.raw{a}, {==})

def kind.eq.ptr(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +n: Nu.Nums, +j: U32, +mk: Nu.Made(n), o: Re.Ok(n, Nt.Wd.ptr{t, d, a, u}),
  +hj: {U32.is_lt(j, 18) == True{} : Bool}, +h0: {U32.is_eq(0, j) == False{} : Bool}) ->
  {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{t, d, a, u}), j) == U32.is_eq(Wd.low(Nt.Wd.ptr{t, d, a, u}), j) : Bool}:
  match t o:
    case Nt.Cell.ctor{+k, _} o0:
      (_, o1) = o0
      (+in_k, _) = o1
      Equal.trans(Bool, U32.is_eq(Nu.Lab(n, k), j), False{}, U32.is_eq(0, j), Re.lab.ne(n, k, j, mk, in_k, Q.lt.trans(j, 18, 64, hj, {==})), Equal.sym(Bool, U32.is_eq(0, j), False{}, h0))
    case Nt.Cell.pair{Bk.Quan.Q0{}} _: {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}} _: {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}} _: {==}
    case Nt.Cell.con{} _: {==}
    case Nt.Cell.fun{} _: {==}
    case Nt.Cell.exp{} _: {==}
    case Nt.Cell.frame{} _: {==}

def kind.eq.lab(+k: List<&2, Word(8n)>, +n: Nu.Nums, +j: U32, +mk: Nu.Made(n), +in_k: Nu.Used(n, k),
  +hj: {U32.is_lt(j, 18) == True{} : Bool}, +h0: {U32.is_eq(0, j) == False{} : Bool}) ->
  {U32.is_eq(Nu.Lab(n, k), j) == U32.is_eq(0, j) : Bool}:
  Equal.trans(Bool, U32.is_eq(Nu.Lab(n, k), j), False{}, U32.is_eq(0, j), Re.lab.ne(n, k, j, mk, in_k, Q.lt.trans(j, 18, 64, hj, {==})), Equal.sym(Bool, U32.is_eq(0, j), False{}, h0))

def kind.eq.low.k(w: Nt.Wd, +n: Nu.Nums, +j: U32, +mk: Nu.Made(n), o: Re.Ok(n, w),
  +hj: {U32.is_lt(j, 18) == True{} : Bool}, +h0: {U32.is_eq(0, j) == False{} : Bool},
  +h15: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool}) ->
  {U32.is_eq(Lk.Wd.kind(n, w), j) == U32.is_eq(Wd.low(w), j) : Bool}:
  wd.dyn.elim(w, z => Re.Ok(n, z) -> {U32.is_eq(Lk.Wd.kind(n, z), j) == U32.is_eq(Wd.low(z), j) : Bool},
    +t => +d => +a => +u => o0 => kind.eq.ptr(t, d, a, u, n, j, mk, o0, hj, h0),
    +k => o0 => kind.eq.lab(k, n, j, mk, K.p2.snd({Nt.Wd.fit(Nt.Wd.ctor{k}) == Some{Nt.Wd.ctor{k}} : Maybe<&2, Nt.Wd>}, Nu.Used(n, k), o0), hj, h0),
    +k => o0 => kind.eq.lab(k, n, j, mk, K.p2.snd({Nt.Wd.fit(Nt.Wd.odd{k}) == Some{Nt.Wd.odd{k}} : Maybe<&2, Nt.Wd>}, Nu.Used(n, k), o0), hj, h0),
    +c => +x0 => o0 => Equal.trans(Bool, U32.is_eq(Em.Kind.word(c), j), False{}, U32.is_eq(0, j), word.ne(c, j, size(n, c, x0, o0), hj), Equal.sym(Bool, U32.is_eq(0, j), False{}, h0)),
    +c => +f => _ => Equal.trans(Bool, U32.is_eq(Em.Kind.hdr(c), j), False{}, U32.is_eq(0, j), hdr.ne.low(c, j, h15), Equal.sym(Bool, U32.is_eq(0, j), False{}, h0)),
    +a => +s => +k => +u => o0 => Equal.trans(Bool, U32.is_eq(Em.Flat.kind(s, k), j), False{}, U32.is_eq(0, j), Re.arr.ne(n, a, s, k, u, j, o0, Q.lt.trans(j, 18, 64, hj, {==})), Equal.sym(Bool, U32.is_eq(0, j), False{}, h0)),
    +z => e => _ => (%Equal.sym(U32, Lk.Wd.kind(n, z), Kind.d.b(Wd.dyn(z), z, n), kind.eq.d(z, n)) : {U32.is_eq(_, j) == U32.is_eq(Wd.low(z), j) : Bool}; %Equal.sym(Bool, Wd.dyn(z), False{}, e) : {U32.is_eq(Kind.d.b(_, z, n), j) == U32.is_eq(Wd.low(z), j) : Bool}; {==}))(o)

def low.test(+w: Nt.Wd, +n: Nu.Nums, +j: U32, -t: Nt.Test, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w),
  +hj: {U32.is_lt(j, 18) == True{} : Bool}, +h0: {U32.is_eq(0, j) == False{} : Bool},
  +h15: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool},
  hok: {Res.ok(Nt.Test.run(t, w, y), U32.is_eq(Wd.low(w), j)) == Some{U32.is_eq(Wd.low(w), j)} : Maybe<&2, Bool>},
  e: {Nt.Test.run(t, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), j) == b : Bool}:
  Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, w), j), U32.is_eq(Wd.low(w), j), b,
    kind.eq.low.k(w, n, j, mk, o, hj, h0, h15), res.ok(Nt.Test.run(t, w, y), U32.is_eq(Wd.low(w), j), b, hok, e))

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
    Bo.not.of_false(U32.is_lt(Nu.Lab(n, k), 16), Q.lt.not(16, Nu.Lab(n, k), Re.lab.past(n, k, 16, mk, in_k, {==}))),
    Ft.has.no(Nu.Lab(n, k), Nu.below(n, k, mk)))

def k4.ptr(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +n: Nu.Nums, +mk: Nu.Made(n), o: Re.Ok(n, Nt.Wd.ptr{t, d, a, u})) ->
  {K4.lhs(n, Nt.Wd.ptr{t, d, a, u}) == K4.rhs(Nt.Wd.ptr{t, d, a, u}) : List<&2, Bool>}:
  match t o:
    case Nt.Cell.ctor{+k, _} o0:
      (_, o1) = o0
      (+in_k, _) = o1
      k4.lab(n, k, mk, in_k)
    case Nt.Cell.pair{Bk.Quan.Q0{}} _: {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}} _: {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}} _: {==}
    case Nt.Cell.con{} _: {==}
    case Nt.Cell.fun{} _: {==}
    case Nt.Cell.exp{} _: {==}
    case Nt.Cell.frame{} _: {==}

def k4.word(c: Nat, x0: Word(c), +n: Nu.Nums, o: Re.Ok(n, Nt.Wd.word{c, x0})) ->
  {K4.lhs(n, Nt.Wd.word{c, x0}) == K4.rhs(Nt.Wd.word{c, x0}) : List<&2, Bool>}:
  match c x0 o:
    case 0n WNil{} _: {==}
    case 1n++c0 WCon{+b0, +x1} o0:
      +sz = size(n, 1n+c0, WCon{b0, x1}, o0)
      list4.eq(Ra.Range(Em.Kind.word(1n+c0), 6, 3), False{}, Ra.Range(Em.Kind.word(1n+c0), 7, 2), False{}, Bool.not(U32.is_lt(Em.Kind.word(1n+c0), 16)), True{}, Ft.Has(Em.Kind.word(1n+c0)), False{},
        word.no_pair(1n+c0, sz), word.no_live(1n+c0, sz),
        Bo.not.of_false(U32.is_lt(Em.Kind.word(1n+c0), 16), Q.lt.not(16, Em.Kind.word(1n+c0), Q.lt.le.trans(16, 18, Em.Kind.word(1n+c0), {==}, word.least(1n+c0, sz)))),
        Ft.has.no(Em.Kind.word(1n+c0), Q.lt.trans(Em.Kind.word(1n+c0), 64, 16777216, word.most(1n+c0, sz), {==})))

def k4.hdr(+c: Nat, +f: Nt.Fn, +n: Nu.Nums, o: Re.Ok(n, Nt.Wd.hdr{c, f})) ->
  {K4.lhs(n, Nt.Wd.hdr{c, f}) == K4.rhs(Nt.Wd.hdr{c, f}) : List<&2, Bool>}:
  (_, u) = o
  list4.eq(Ra.Range(Em.Kind.hdr(c), 6, 3), Ra.Range(Em.Kind.hdr(c), 6, 3), Ra.Range(Em.Kind.hdr(c), 7, 2), Ra.Range(Em.Kind.hdr(c), 7, 2), Bool.not(U32.is_lt(Em.Kind.hdr(c), 16)), Bool.not(U32.is_lt(Em.Kind.hdr(c), 16)), Ft.Has(Em.Kind.hdr(c)), False{},
    {==}, {==}, {==}, Ft.has.no(Em.Kind.hdr(c), hdr.less(c, u)))

def k4.arr(+a: Nat, +s: Nat, +k: Nat, +u: Bool, +n: Nu.Nums, o: Re.Ok(n, Nt.Wd.arr{a, s, k, u})) ->
  {K4.lhs(n, Nt.Wd.arr{a, s, k, u}) == K4.rhs(Nt.Wd.arr{a, s, k, u}) : List<&2, Bool>}:
  +f = Re.arr.fits(n, a, s, k, u, o)
  +bg = Ft.not.lt(Em.Flat.kind(s, k), 64, Q.lt.not(64, Em.Flat.kind(s, k), Ft.past(64, s, k, f, {==})))
  list4.eq(Ra.Range(Em.Flat.kind(s, k), 6, 3), False{}, Ra.Range(Em.Flat.kind(s, k), 7, 2), False{}, Bool.not(U32.is_lt(Em.Flat.kind(s, k), 16)), True{}, Ft.Has(Em.Flat.kind(s, k)), True{},
    Ra.past(Em.Flat.kind(s, k), 6n, 3n, bg, {==}, {==}, r => {==}),
    Ra.past(Em.Flat.kind(s, k), 7n, 2n, bg, {==}, {==}, r => {==}),
    Bo.not.of_false(U32.is_lt(Em.Flat.kind(s, k), 16), Q.lt.not(16, Em.Flat.kind(s, k), Ft.past(16, s, k, f, {==}))),
    Ft.has(s, k, f))

def K4.d.b(dyn: Bool, w: Nt.Wd, n: Nu.Nums) -> List<&2, Bool>:
  match dyn:
    case True{}: K4.lhs(n, w)
    case False{}: K4.rhs(w)

def k4.eq.d(w: Nt.Wd, +n: Nu.Nums) -> {K4.lhs(n, w) == K4.d.b(Wd.dyn(w), w, n) : List<&2, Bool>}:
  Nv.wd.at.f(Nms.n99(), List<&2, Bool>, w, z => K4.lhs(n, z), z => K4.d.b(Wd.dyn(z), z, n), z => r => {r == K4.d.b(Wd.dyn(z), z, n) : List<&2, Bool>}, _ => {==}, {==}, Unit{})

def k4.eq(w: Nt.Wd, +n: Nu.Nums, +mk: Nu.Made(n), o: Re.Ok(n, w)) ->
  {K4.lhs(n, w) == K4.rhs(w) : List<&2, Bool>}:
  wd.dyn.elim(w, z => Re.Ok(n, z) -> {K4.lhs(n, z) == K4.rhs(z) : List<&2, Bool>},
    +t => +d => +a => +u => o0 => k4.ptr(t, d, a, u, n, mk, o0),
    +k => o0 => k4.lab(n, k, mk, K.p2.snd({Nt.Wd.fit(Nt.Wd.ctor{k}) == Some{Nt.Wd.ctor{k}} : Maybe<&2, Nt.Wd>}, Nu.Used(n, k), o0)),
    +k => o0 => k4.lab(n, k, mk, K.p2.snd({Nt.Wd.fit(Nt.Wd.odd{k}) == Some{Nt.Wd.odd{k}} : Maybe<&2, Nt.Wd>}, Nu.Used(n, k), o0)),
    +c => +x0 => o0 => k4.word(c, x0, n, o0),
    +c => +f => o0 => k4.hdr(c, f, n, o0),
    +a => +s => +k => +u => o0 => k4.arr(a, s, k, u, n, o0),
    +z => e => _ => (%Equal.sym(List<&2, Bool>, K4.lhs(n, z), K4.d.b(Wd.dyn(z), z, n), k4.eq.d(z, n)) : {_ == K4.rhs(z) : List<&2, Bool>}; %Equal.sym(Bool, Wd.dyn(z), False{}, e) : {K4.d.b(_, z, n) == K4.rhs(z) : List<&2, Bool>}; {==}))(o)

def flags.ptr(+u: Bool, +d: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nms.n16()) == True{} : Bool}) ->
  {[U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 4n)), U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 6n)), U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 5n))] == [d, u, True{}] : List<&2, Bool>}:
  list3.eq(U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 4n)), d,
           U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 6n)), u,
           U321.Bit(U32.shrn(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 5n)), True{},
    Tg.owned.data(u, d, m, hm), Tg.owned.unique(u, d, m, hm), Tg.owned.ptr(u, d, m, hm))

def flags.eq.ptr(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +n: Nu.Nums, o: Re.Ok(n, Nt.Wd.ptr{t, d, a, u})) ->
  {[U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{t, d, a, u}), 4n)), U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{t, d, a, u}), 6n)), U321.Bit(U32.shrn(Lk.Wd.flags(Nt.Wd.ptr{t, d, a, u}), 5n))] == [d, u, True{}] : List<&2, Bool>}:
  match t o:
    case Nt.Cell.ctor{_, +c} o0:
      (_, o1) = o0
      (_, o2) = o1
      (_, h3) = o2
      flags.ptr(u, d, c, h3)
    case Nt.Cell.pair{Bk.Quan.Q0{}} _: flags.ptr(u, d, 2n, {==})
    case Nt.Cell.pair{Bk.Quan.Q1{}} _: flags.ptr(u, d, 2n, {==})
    case Nt.Cell.pair{Bk.Quan.Q2{}} _: flags.ptr(u, d, 2n, {==})
    case Nt.Cell.con{} _: flags.ptr(u, d, 2n, {==})
    case Nt.Cell.fun{} _: flags.ptr(u, d, 0n, {==})
    case Nt.Cell.exp{} _: flags.ptr(u, d, 0n, {==})
    case Nt.Cell.frame{} _: flags.ptr(u, d, 0n, {==})

def Flags.lhs(+w: Nt.Wd) -> List<&2, Bool>:
  [U321.Bit(U32.shrn(Lk.Wd.flags(w), 4n)), U321.Bit(U32.shrn(Lk.Wd.flags(w), 6n)), U321.Bit(U32.shrn(Lk.Wd.flags(w), 5n))]

def Flags.rhs(+w: Nt.Wd) -> List<&2, Bool>:
  [Wd.data(w), Wd.unique(w), Wd.ptr(w)]

def flags.eq(w: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, w)) -> {Flags.lhs(w) == Flags.rhs(w) : List<&2, Bool>}:
  Nv.wd.at.f(0n, List<&2, Bool>, w, z => Flags.lhs(z), z => Flags.rhs(z), z => r => Re.Ok(n, z) -> {r == Flags.rhs(z) : List<&2, Bool>}, _ => _ => {==}, {==}, +t => +d => +a => +u => o0 => flags.eq.ptr(t, d, a, u, n, o0))(o)

def flag.at(+k: Nat, +w: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, w)) ->
  {nth(Bool, k, Flags.lhs(w), False{}) == nth(Bool, k, Flags.rhs(w), False{}) : Bool}:
  Equal.cong(List<&2, Bool>, Bool, xs => nth(Bool, k, xs, False{}), Flags.lhs(w), Flags.rhs(w), flags.eq(w, n, o))

def word.low.ne(+j: Nat, +k: U32, hj: {Nat.is_le(j, Nms.n32()) == True{} : Bool}, hk: {U32.is_lt(k, 18) == True{} : Bool}) -> {U32.is_eq(k, Em.Kind.word(j)) == False{} : Bool}:
  Q.eq.sym(Em.Kind.word(j), k, False{}, word.ne(j, k, hj, hk))

def word.big.ne(+j: Nat, hj: {Nat.is_le(j, Nms.n32()) == True{} : Bool}) -> {U32.is_eq(33554431, Em.Kind.word(j)) == False{} : Bool}:
  Q.eq.sym(Em.Kind.word(j), 33554431, False{}, Q.lt.ne(Em.Kind.word(j), 33554431, Q.lt.trans(Em.Kind.word(j), 64, 33554431, word.most(j, hj), {==})))

def low.ne.word.if(b: Bool, +k: U32, +j: Nat, hj: {Nat.is_le(j, Nms.n32()) == True{} : Bool}, e: {U32.is_lt(k, 18) == b : Bool}, h: {Bool.or(b, U32.is_eq(k, 33554431)) == True{} : Bool}) -> {U32.is_eq(k, Em.Kind.word(j)) == False{} : Bool}:
  match b e h:
    case True{} e0 _: word.low.ne(j, k, hj, e0)
    case False{} _ h0:
      %Equal.sym(U32, k, 33554431, U321.u32.eq(k, 33554431, h0)) : {U32.is_eq(_, Em.Kind.word(j)) == False{} : Bool}
      word.big.ne(j, hj)

def word.eq.ptr(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +n: Nu.Nums, +j: Nat, +hj: {Nat.is_le(j, Nms.n32()) == True{} : Bool}, +mk: Nu.Made(n), o: Re.Ok(n, Nt.Wd.ptr{t, d, a, u})) ->
  {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{t, d, a, u}), Em.Kind.word(j)) == Wd.is_word(Nt.Wd.ptr{t, d, a, u}, j) : Bool}:
  match t o:
    case Nt.Cell.ctor{+k, _} o0:
      (_, o1) = o0
      (+in_k, _) = o1
      Re.lab.ne(n, k, Em.Kind.word(j), mk, in_k, word.most(j, hj))
    case Nt.Cell.pair{Bk.Quan.Q0{}} _: word.low.ne(j, 6, hj, {==})
    case Nt.Cell.pair{Bk.Quan.Q1{}} _: word.low.ne(j, 7, hj, {==})
    case Nt.Cell.pair{Bk.Quan.Q2{}} _: word.low.ne(j, 8, hj, {==})
    case Nt.Cell.con{} _: word.low.ne(j, 9, hj, {==})
    case Nt.Cell.fun{} _: word.low.ne(j, 10, hj, {==})
    case Nt.Cell.exp{} _: word.low.ne(j, 11, hj, {==})
    case Nt.Cell.frame{} _: word.low.ne(j, 12, hj, {==})

def word.low.ok.b(dyn: Bool, +w: Nt.Wd) -> Bool:
  match dyn:
    case True{}: True{}
    case False{}: Bool.or(U32.is_lt(Wd.low(w), 18), U32.is_eq(Wd.low(w), 33554431))

def word.low.ok.all(w: Nt.Wd) -> {word.low.ok.b(Wd.dyn(w), w) == True{} : Bool}:
  Nv.wd.at.f(Nms.n99(), Bool, w, z => word.low.ok.b(Wd.dyn(z), z), _ => True{}, _ => b => {b == True{} : Bool}, _ => {==}, {==}, Unit{})

def word.is.b(dyn: Bool, w: Nt.Wd, j: Nat) -> Bool:
  match dyn:
    case True{}: Wd.is_word(w, j)
    case False{}: False{}

def word.is.d(w: Nt.Wd, +j: Nat) -> {Wd.is_word(w, j) == word.is.b(Wd.dyn(w), w, j) : Bool}:
  Nv.wd.at.f(Nms.n99(), Bool, w, z => Wd.is_word(z, j), z => word.is.b(Wd.dyn(z), z, j), z => b => {b == word.is.b(Wd.dyn(z), z, j) : Bool}, _ => {==}, {==}, Unit{})

def word.eq.low(+z: Nt.Wd, +n: Nu.Nums, +j: Nat, hj: {Nat.is_le(j, Nms.n32()) == True{} : Bool}, +e: {Wd.dyn(z) == False{} : Bool}) ->
  {U32.is_eq(Lk.Wd.kind(n, z), Em.Kind.word(j)) == Wd.is_word(z, j) : Bool}:
  %Equal.sym(U32, Lk.Wd.kind(n, z), Kind.d.b(Wd.dyn(z), z, n), kind.eq.d(z, n)) : {U32.is_eq(_, Em.Kind.word(j)) == Wd.is_word(z, j) : Bool}
  %Equal.sym(Bool, Wd.is_word(z, j), word.is.b(Wd.dyn(z), z, j), word.is.d(z, j)) : {U32.is_eq(Kind.d.b(Wd.dyn(z), z, n), Em.Kind.word(j)) == _ : Bool}
  +hok = {(%e : {word.low.ok.b(_, z) == True{} : Bool}; word.low.ok.all(z)) : {Bool.or(U32.is_lt(Wd.low(z), 18), U32.is_eq(Wd.low(z), 33554431)) == True{} : Bool}}
  %Equal.sym(Bool, Wd.dyn(z), False{}, e) : {U32.is_eq(Kind.d.b(_, z, n), Em.Kind.word(j)) == word.is.b(_, z, j) : Bool}
  low.ne.word.if(U32.is_lt(Wd.low(z), 18), Wd.low(z), j, hj, {==}, hok)

def word.eq.pred(w: Nt.Wd, +n: Nu.Nums, +j: Nat, +hj: {Nat.is_le(j, Nms.n32()) == True{} : Bool}, +mk: Nu.Made(n), o: Re.Ok(n, w)) ->
  {U32.is_eq(Lk.Wd.kind(n, w), Em.Kind.word(j)) == Wd.is_word(w, j) : Bool}:
  wd.dyn.elim(w, z => Re.Ok(n, z) -> {U32.is_eq(Lk.Wd.kind(n, z), Em.Kind.word(j)) == Wd.is_word(z, j) : Bool},
    +t => +d => +a => +u => o0 => word.eq.ptr(t, d, a, u, n, j, hj, mk, o0),
    +k => o0 => Re.lab.ne(n, k, Em.Kind.word(j), mk, K.p2.snd({Nt.Wd.fit(Nt.Wd.ctor{k}) == Some{Nt.Wd.ctor{k}} : Maybe<&2, Nt.Wd>}, Nu.Used(n, k), o0), word.most(j, hj)),
    +k => o0 => Re.lab.ne(n, k, Em.Kind.word(j), mk, K.p2.snd({Nt.Wd.fit(Nt.Wd.odd{k}) == Some{Nt.Wd.odd{k}} : Maybe<&2, Nt.Wd>}, Nu.Used(n, k), o0), word.most(j, hj)),
    +c => +x0 => o0 => word.eq(c, j, size(n, c, x0, o0), hj),
    +c => +f => _ => {==},
    +a => +s => +k => +u => o0 => Re.arr.ne(n, a, s, k, u, Em.Kind.word(j), o0, word.most(j, hj)),
    +z => e => _ => word.eq.low(z, n, j, hj, e))(o)

# Tests
# -----

def fun(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.fun{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 10) == b : Bool}:
  low.test(w, n, 10, Nt.Test.fun{}, y, b, mk, o, {==}, {==}, {==}, all.at(0n, w, y, 0n), e)

def exp(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.exp{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 11) == b : Bool}:
  low.test(w, n, 11, Nt.Test.exp{}, y, b, mk, o, {==}, {==}, {==}, all.at(1n, w, y, 0n), e)

def is_lab(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_lab{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 5) == b : Bool}:
  low.test(w, n, 5, Nt.Test.is_lab{}, y, b, mk, o, {==}, {==}, {==}, all.at(2n, w, y, 0n), e)

def con(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.con{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 9) == b : Bool}:
  low.test(w, n, 9, Nt.Test.con{}, y, b, mk, o, {==}, {==}, {==}, all.at(3n, w, y, 0n), e)

def pair.q0(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 6) == b : Bool}:
  low.test(w, n, 6, Nt.Test.pair{Bk.Quan.Q0{}}, y, b, mk, o, {==}, {==}, {==}, all.at(4n, w, y, 0n), e)

def pair.q1(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 7) == b : Bool}:
  low.test(w, n, 7, Nt.Test.pair{Bk.Quan.Q1{}}, y, b, mk, o, {==}, {==}, {==}, all.at(5n, w, y, 0n), e)

def pair.q2(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 8) == b : Bool}:
  low.test(w, n, 8, Nt.Test.pair{Bk.Quan.Q2{}}, y, b, mk, o, {==}, {==}, {==}, all.at(6n, w, y, 0n), e)

def nat(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.nat{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 16) == b : Bool}:
  low.test(w, n, 16, Nt.Test.num{Nt.Num.nat{}}, y, b, mk, o, {==}, {==}, {==}, all.at(7n, w, y, 0n), e)

def u32(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.u32{}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 17) == b : Bool}:
  low.test(w, n, 17, Nt.Test.num{Nt.Num.u32{}}, y, b, mk, o, {==}, {==}, {==}, all.at(8n, w, y, 0n), e)

def fwd(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.fwd{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), 13) == b : Bool}:
  low.test(w, n, 13, Nt.Test.fwd{}, y, b, mk, o, {==}, {==}, {==}, all.at(9n, w, y, 0n), e)

def is_pair(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_pair{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ra.Range(Lk.Wd.kind(n, w), 6, 3) == b : Bool}:
  Equal.trans(Bool, Ra.Range(Lk.Wd.kind(n, w), 6, 3), Wd.pair(w), b, Equal.cong(List<&2, Bool>, Bool, xs => nth(Bool, 0n, xs, False{}), K4.lhs(n, w), K4.rhs(w), k4.eq(w, n, mk, o)), res.ok(Nt.Test.run(Nt.Test.is_pair{}, w, y), Wd.pair(w), b, all.at(10n, w, y, 0n), e))

def live(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.live{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ra.Range(Lk.Wd.kind(n, w), 7, 2) == b : Bool}:
  Equal.trans(Bool, Ra.Range(Lk.Wd.kind(n, w), 7, 2), Wd.live(w), b, Equal.cong(List<&2, Bool>, Bool, xs => nth(Bool, 1n, xs, False{}), K4.lhs(n, w), K4.rhs(w), k4.eq(w, n, mk, o)), res.ok(Nt.Test.run(Nt.Test.live{}, w, y), Wd.live(w), b, all.at(11n, w, y, 0n), e))

def word(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +j: Nat, +hj: {Nat.is_le(j, Nms.n32()) == True{} : Bool}, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.num{Nt.Num.word{j}}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Lk.Wd.kind(n, w), Em.Kind.word(j)) == b : Bool}:
  Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, w), Em.Kind.word(j)), Wd.is_word(w, j), b, word.eq.pred(w, n, j, hj, mk, o), res.ok(Nt.Test.run(Nt.Test.num{Nt.Num.word{j}}, w, y), Wd.is_word(w, j), b, all.at(12n, w, y, j), e))

def is_ctor(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.is_ctor{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.not(U32.is_lt(Lk.Wd.kind(n, w), 16)) == b : Bool}:
  Equal.trans(Bool, Bool.not(U32.is_lt(Lk.Wd.kind(n, w), 16)), Wd.is_ctor(w), b, Equal.cong(List<&2, Bool>, Bool, xs => nth(Bool, 2n, xs, False{}), K4.lhs(n, w), K4.rhs(w), k4.eq(w, n, mk, o)), res.ok(Nt.Test.run(Nt.Test.is_ctor{}, w, y), Wd.is_ctor(w), b, all.at(13n, w, y, 0n), e))

def arr(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +mk: Nu.Made(n), o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.arr{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Ft.Has(Lk.Wd.kind(n, w)) == b : Bool}:
  Equal.trans(Bool, Ft.Has(Lk.Wd.kind(n, w)), Wd.is_arr(w), b, Equal.cong(List<&2, Bool>, Bool, xs => nth(Bool, 3n, xs, False{}), K4.lhs(n, w), K4.rhs(w), k4.eq(w, n, mk, o)), res.ok(Nt.Test.run(Nt.Test.arr{}, w, y), Wd.is_arr(w), b, all.at(14n, w, y, 0n), e))

def data(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.data{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(U32.shrn(Lk.Wd.flags(w), 4n)) == b : Bool}:
  Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(w), 4n)), Wd.data(w), b, flag.at(0n, w, n, o), res.ok(Nt.Test.run(Nt.Test.data{}, w, y), Wd.data(w), b, all.at(15n, w, y, 0n), e))

def unique(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.unique{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(U32.shrn(Lk.Wd.flags(w), 6n)) == b : Bool}:
  Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(w), 6n)), Wd.unique(w), b, flag.at(1n, w, n, o), res.ok(Nt.Test.run(Nt.Test.unique{}, w, y), Wd.unique(w), b, all.at(Nms.n16(), w, y, 0n), e))

def ptr(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.ptr{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(U32.shrn(Lk.Wd.flags(w), 5n)) == b : Bool}:
  Equal.trans(Bool, U321.Bit(U32.shrn(Lk.Wd.flags(w), 5n)), Wd.ptr(w), b, flag.at(2n, w, n, o), res.ok(Nt.Test.run(Nt.Test.ptr{}, w, y), Wd.ptr(w), b, all.at(Nms.n17(), w, y, 0n), e))

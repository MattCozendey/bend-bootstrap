# Link: what the code finds of a constructor
# ==========================================
#
# Each part of the code of a test of constructors says one thing of the word: its label,
# whether it is a number, how many fields it has. Here is what each part says, as a Bool on
# words, and that the halves of the word give it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/limits.bend as Lm
import ./table.bend as Tb
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./range.bend as Ra
import ./kinds.bend as Kd
import ./equal.bend as Eq
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By
import ./shown.bend as Wy
import ../../../../Shared/proofs/word.bend as Wor

# Words
# -----

def is_eq.Count(x: Nt.Wd, i: Nat) -> Bool:
  U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i))

def and.Lw2(+n: Nu.Nums, +x: Nt.Wd) -> Bool:
  Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0))

def and.Lw(+n: Nu.Nums, +x: Nt.Wd) -> Bool:
  Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0))

def and.Hi(+n: Nu.Nums, +x: Nt.Wd, j: Tb.Key()) -> Bool:
  Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0))

def Sort.is_value(s: Nt.Sort) -> Bool:
  match s:
    case Nt.Sort.value{}:
      True{}
    case _:
      False{}

def Sort.is_seen(s: Nt.Sort) -> Bool:
  match s:
    case Nt.Sort.value{}:
      True{}
    case Nt.Sort.none{}:
      True{}
    case _:
      False{}

def is_value(x: Nt.Wd) -> Bool:
  Sort.is_value(Nt.Wd.sort(x))

# or none{}
def is_seen(x: Nt.Wd) -> Bool:
  Sort.is_seen(Nt.Wd.sort(x))

def sort.seen(s: Nt.Sort, h: K.Yes(Sort.is_value(s))) -> K.Yes(Sort.is_seen(s)):
  match s:
    case Nt.Sort.value{}:
      {==}
    case Nt.Sort.none{}:
      {==}
    case Nt.Sort.head{}:
      h
    case Nt.Sort.other{}:
      h
    case Nt.Sort.raw{}:
      h

def seen(x: Nt.Wd, h: K.Yes(is_value(x))) -> K.Yes(is_seen(x)):
  sort.seen(Nt.Wd.sort(x), h)

def may(ok: Bool, -m: Maybe<&2, Bool>, -b: Bool, e: {Nt.Test.run.if(ok, m) == Some{b} : Maybe<&2, Bool>}) -> K.Yes(ok):
  match ok:
    case True{}:
      {==}
    case False{}:
      K.none.some(Bool, K.Yes(False{}), b, e)

# a test that only a value has an answer to
def Asks(+o: Nt.Test) -> Data:
  K.P2(K.No(Nt.Test.is_ok(o, Nt.Sort.none{})), K.P2(K.No(Nt.Test.is_ok(o, Nt.Sort.head{})), K.P2(K.No(Nt.Test.is_ok(o, Nt.Sort.other{})), K.No(Nt.Test.is_ok(o, Nt.Sort.raw{})))))

def asks(s: Nt.Sort, -o: Nt.Test, a: Asks(o), h: K.Yes(Nt.Test.is_ok(o, s))) -> K.Yes(Sort.is_value(s)):
  match s:
    case Nt.Sort.value{}:
      {==}
    case Nt.Sort.none{}:
      (n, _) = a
      %n : K.Yes(_)
      h
    case Nt.Sort.head{}:
      (_, a1) = a
      (d, _) = a1
      %d : K.Yes(_)
      h
    case Nt.Sort.other{}:
      (_, a1) = a
      (_, a2) = a1
      (t, _) = a2
      %t : K.Yes(_)
      h
    case Nt.Sort.raw{}:
      (_, a1) = a
      (_, a2) = a1
      (_, r) = a2
      %r : K.Yes(_)
      h

def vis(+x: Nt.Wd, +o: Nt.Test, a: Asks(o), +y: Nt.Wd, -b: Bool, e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> K.Yes(is_value(x)):
  asks(Nt.Wd.sort(x), o, a, may(Nt.Test.is_ok(o, Nt.Wd.sort(x)), Nt.Test.calc(o, x, y), b, e))

def vis.ctor.of(s: Nt.Sort, +k: Tb.Key(), h: K.Yes(Nt.Test.is_ok(Nt.Test.ctor{k}, s))) -> K.Yes(Sort.is_seen(s)):
  match s:
    case Nt.Sort.value{}:
      h
    case Nt.Sort.none{}:
      h
    case Nt.Sort.head{}:
      h
    case Nt.Sort.other{}:
      h
    case Nt.Sort.raw{}:
      h

# x has the label j, and is no number
def Lab(x: Nt.Wd, +j: Tb.Key()) -> Bool:
  Wy.Way.lab(Wy.Way.of(x), j)

# its kind is no label
def Packed(x: Nt.Wd) -> Bool:
  Wy.Way.packed(Wy.Way.of(x))

# it is Data and no pointer
def Plain(x: Nt.Wd) -> Bool:
  Wy.Way.plain(Wy.Way.of(x))

# its cell has c words
def Counts(x: Nt.Wd, +c: Nat) -> Bool:
  Wy.Way.counts(Wy.Way.of(x), c)

# it is the constructor j with no fields; with a cell of c fields
def Bare(+x: Nt.Wd, +j: Tb.Key()) -> Bool:
  Bool.and(Plain(x), Lab(x, j))

def Celled(+x: Nt.Wd, +j: Tb.Key(), +c: Nat) -> Bool:
  Bool.and(Lab(x, j), Counts(x, c))

# it is a number that the special constructor s is
def Is(s: Nt.Special, x: Nt.Wd) -> Bool:
  Wy.Way.is(Wy.Way.of(x), Wy.key(s))

# Parts
# -----

def label(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: K.Yes(is_seen(x)), +j: Tb.Key(), +uj: Nu.Used(n, j)) -> {U32.is_eq(Lk.Wd.kind(n, x), Nu.Lab(n, j)) == Lab(x, j) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      Re.lab.eq(n, k, j, m, u, uj)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw513}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw514}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw515}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw516}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw517}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw518}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw519}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Re.lab.eq(n, k, j, m, u, uj)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Re.lab.eq(n, k, j, m, u, uj)
    case Nt.Wd.lab{+k}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.rfl{}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.opq{}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.nil{}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.nat{0n}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.nat{1n++c}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), m, uj, {==}))
    case Nt.Wd.word{0n, WNil{}}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      +t1 = Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}})
      Q.eq.sym(Nu.Lab(n, j), t1, False{}, Re.lab.ne(n, j, t1, m, uj, Kd.word.most(1n+c, Kd.size(n, 1n+c, WCon{b0, x0}, o))))
    case Nt.Wd.u32{+x0}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.fun{+f}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.exp{+f}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.none{}:
      Q.eq.sym(Nu.Lab(n, j), 33554431, False{}, Q.lt.ne(Nu.Lab(n, j), 33554431, Nu.label(n, j, m)))
    case Nt.Wd.hdr{_, _}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), Nu.Lab(n, j)) == Lab(x, j) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), Nu.Lab(n, j)) == Lab(x, j) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), Nu.Lab(n, j)) == Lab(x, j) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), Nu.Lab(n, j)) == Lab(x, j) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), Nu.Lab(n, j)) == Lab(x, j) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), Nu.Lab(n, j)) == Lab(x, j) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), Nu.Lab(n, j)) == Lab(x, j) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw520}:
      Re.arr.lab(n, a, s, k, uw520, j, m, o)

def packed(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: K.Yes(is_value(x))) -> {U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      Q.le.not(64, Nu.Lab(n, k), Nu.used(n, k, m, u))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      {==}
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Q.le.not(64, Nu.Lab(n, k), Nu.used(n, k, m, u))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Q.le.not(64, Nu.Lab(n, k), Nu.used(n, k, m, u))
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{0n}:
      {==}
    case Nt.Wd.nat{1n++c}:
      {==}
    case Nt.Wd.word{0n, WNil{}}:
      {==}
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Kd.word.most(1n+c, Kd.size(n, 1n+c, WCon{b0, x0}, o))
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw529}:
      Q.le.not(64, Em.Flat.kind(s, k), Re.arr.big(n, a, s, k, uw529, o))

def plain(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: K.Yes(is_value(x))) -> {U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, +c}, +d, _, +uw530}:
      (_, h) = o
      (u, h2) = h
      (h0, h3) = h2
      Tg.owned.no_cell(uw530, d, c, h3)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, _, +uw531}:
      Tg.owned.no_cell(uw531, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, _, +uw532}:
      Tg.owned.no_cell(uw532, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, _, +uw533}:
      Tg.owned.no_cell(uw533, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, _, +uw534}:
      Tg.owned.no_cell(uw534, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, _, +uw535}:
      Tg.owned.no_cell(uw535, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, _, +uw536}:
      Tg.owned.no_cell(uw536, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, _, +uw537}:
      Tg.owned.no_cell(uw537, d, 0n, {==})
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{0n}:
      {==}
    case Nt.Wd.nat{1n++c}:
      {==}
    case Nt.Wd.word{0n, WNil{}}:
      {==}
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}, v)
    case Nt.Wd.arr{_, _, _, False{}}:
      {==}
    case Nt.Wd.arr{_, _, _, True{}}:
      {==}

def counts(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: K.Yes(is_value(x)), +i: Nat, +hi: K.Yes(Nat.is_lt(i, 16n))) -> {is_eq.Count(x, i) == Counts(x, i) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, +c}, +d, _, +uw539}:
      (_, h) = o
      (u, h2) = h
      (h0, h3) = h2
      (%Equal.sym(U32, U32.and(Tg.Owned.flags(uw539, d, c), 47), Tg.Count(c), Tg.owned.count(uw539, d, c, h3)) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(c, i) : Bool};
        Tg.count.eq(c, i, h3, hi) : {U32.is_eq(U32.and(Tg.Owned.flags(uw539, d, c), 47), Tg.Count(i)) == Nat.is_eq(c, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, _, +uw540}:
      -t1 = U32.and(Tg.Owned(uw540, Em.Wd.ptr.flags(d, 2n)), 47)
      (%Equal.sym(U32, t1, Tg.Count(2n), Tg.owned.count(uw540, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(t1, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, _, +uw541}:
      -t2 = U32.and(Tg.Owned(uw541, Em.Wd.ptr.flags(d, 2n)), 47)
      (%Equal.sym(U32, t2, Tg.Count(2n), Tg.owned.count(uw541, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(t2, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, _, +uw542}:
      -t3 = U32.and(Tg.Owned(uw542, Em.Wd.ptr.flags(d, 2n)), 47)
      (%Equal.sym(U32, t3, Tg.Count(2n), Tg.owned.count(uw542, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(t3, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, _, +uw543}:
      -t4 = U32.and(Tg.Owned(uw543, Em.Wd.ptr.flags(d, 2n)), 47)
      (%Equal.sym(U32, t4, Tg.Count(2n), Tg.owned.count(uw543, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(t4, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, _, +uw544}:
      -t5 = U32.and(Tg.Owned(uw544, Em.Wd.ptr.flags(d, 0n)), 47)
      (%Equal.sym(U32, t5, Tg.Count(0n), Tg.owned.count(uw544, d, 0n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool};
        Tg.count.eq(0n, i, {==}, hi) : {U32.is_eq(t5, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, _, +uw545}:
      -t6 = U32.and(Tg.Owned(uw545, Em.Wd.ptr.flags(d, 0n)), 47)
      (%Equal.sym(U32, t6, Tg.Count(0n), Tg.owned.count(uw545, d, 0n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool};
        Tg.count.eq(0n, i, {==}, hi) : {U32.is_eq(t6, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, _, +uw546}:
      -t7 = U32.and(Tg.Owned(uw546, Em.Wd.ptr.flags(d, 0n)), 47)
      (%Equal.sym(U32, t7, Tg.Count(0n), Tg.owned.count(uw546, d, 0n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool};
        Tg.count.eq(0n, i, {==}, hi) : {U32.is_eq(t7, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool})
    case Nt.Wd.ctor{_}:
      Tg.count.some(i, hi)
    case Nt.Wd.odd{_}:
      Tg.count.some(i, hi)
    case Nt.Wd.lab{_}:
      Tg.count.some(i, hi)
    case Nt.Wd.rfl{}:
      Tg.count.some(i, hi)
    case Nt.Wd.opq{}:
      Tg.count.some(i, hi)
    case Nt.Wd.nil{}:
      Tg.count.some(i, hi)
    case Nt.Wd.nat{0n}:
      Tg.count.some(i, hi)
    case Nt.Wd.nat{1n++c}:
      Tg.count.some(i, hi)
    case Nt.Wd.word{0n, WNil{}}:
      Tg.count.some(i, hi)
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      Tg.count.some(i, hi)
    case Nt.Wd.u32{_}:
      Tg.count.some(i, hi)
    case Nt.Wd.fun{_}:
      Tg.count.some(i, hi)
    case Nt.Wd.exp{_}:
      Tg.count.some(i, hi)
    case Nt.Wd.none{}:
      K.ff({is_eq.Count(x, i) == Counts(x, i) : Bool}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({is_eq.Count(x, i) == Counts(x, i) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({is_eq.Count(x, i) == Counts(x, i) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({is_eq.Count(x, i) == Counts(x, i) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({is_eq.Count(x, i) == Counts(x, i) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({is_eq.Count(x, i) == Counts(x, i) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({is_eq.Count(x, i) == Counts(x, i) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({is_eq.Count(x, i) == Counts(x, i) : Bool}, v)
    case Nt.Wd.arr{_, _, _, False{}}:
      Tg.count.some(i, hi)
    case Nt.Wd.arr{_, _, _, True{}}:
      Tg.count.some(i, hi)

# words of other flags are not the same

def bare(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: K.Yes(is_value(x)), +j: Tb.Key(), +uj: Nu.Used(n, j)) -> {and.Hi(n, x, j) == Bare(x, j) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw548}:
      (_, h) = o
      (u, h2) = h
      (h0, h3) = h2
      +t1 = Tg.Owned.flags(uw548, d, c)
      Eq.no.flags(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), By.bool.of(U32.is_eq(t1, 16), b => K.No(b), e => (%Tg.owned.no_cell(uw548, d, c, h3) : {True{} == _ : Bool}; %Equal.sym(U32, t1, 16, Q.eq.of(t1, 16, e)) : {True{} == U32.is_eq(U32.and(_, 63), 16) : Bool}; {==}), e => {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw549}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw550}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw551}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw552}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw553}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw554}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw555}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      +t2 = Sd.Name.is_eq(k, j)
      (%Equal.sym(Bool, U32.is_eq(Em.Hi(Nu.Lab(n, k), 16), Em.Hi(Nu.Lab(n, j), 16)), Bool.and(U32.is_eq(Nu.Lab(n, k), Nu.Lab(n, j)), U32.is_eq(16, 16)), Tg.eq(Nu.Lab(n, k), 16, Nu.Lab(n, j), 16, Re.few(n, k, m), {==}, Re.few(n, j, m), {==})) : {Bool.and(_, U32.is_eq(0, 0)) == t2 : Bool};
        %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), Nu.Lab(n, j)), t2, Re.lab.eq(n, k, j, m, u, uj)) : {Bool.and(Bool.and(_, U32.is_eq(16, 16)), U32.is_eq(0, 0)) == t2 : Bool};
        By.bool(t2, a2 => {Bool.and(Bool.and(a2, True{}), True{}) == a2 : Bool}, {==}, {==}) : {and.Hi(n, x, j) == t2 : Bool})
    case Nt.Wd.odd{+k}:
      Eq.no.flags(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.lab{+k}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.rfl{}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.opq{}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.nil{}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.nat{0n}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.nat{1n++c}:
      Eq.no(Nt.Wd.nat{1n+c}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nat{1n+c}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), m, uj, {==})))
    case Nt.Wd.word{0n, WNil{}}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      +t3: Nt.Wd = Nt.Wd.word{1n+c, WCon{b0, x0}}
      Eq.no(t3, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, t3), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, t3), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, t3), m, uj, Kd.word.most(1n+c, Kd.size(n, 1n+c, WCon{b0, x0}, o)))))
    case Nt.Wd.u32{+x0}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.fun{+f}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.exp{+f}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.none{}:
      K.ff({and.Hi(n, x, j) == Bare(x, j) : Bool}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({and.Hi(n, x, j) == Bare(x, j) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({and.Hi(n, x, j) == Bare(x, j) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({and.Hi(n, x, j) == Bare(x, j) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({and.Hi(n, x, j) == Bare(x, j) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({and.Hi(n, x, j) == Bare(x, j) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({and.Hi(n, x, j) == Bare(x, j) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({and.Hi(n, x, j) == Bare(x, j) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw556}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Re.arr.lab(n, a, s, k, uw556, j, m, o))

def celled(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +v: K.Yes(is_value(x)), +t: K.Yes(Lk.Wd.is_tagged(x)), +j: Tb.Key(), +uj: Nu.Used(n, j), +i: Nat, +hi: K.Yes(Nat.is_lt(i, 16n))) ->
  {U32.is_eq(U32.and(Re.Hi(n, x), 4294967215), Em.Hi(Nu.Lab(n, j), Tg.Count(i))) == Celled(x, j, i) : Bool}:
  -t2 = Celled(x, j, i)
  +a = Lk.Wd.kind(n, x)
  +f = Lk.Wd.flags(x)
  -t1 = U32.is_eq(U32.and(f, 47), Tg.Count(i))
  +l = Nu.Lab(n, j)
  -t3 = Em.Hi(l, Tg.Count(i))
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(a, f), Lk.hi(x, n, t)) : {U32.is_eq(U32.and(_, 4294967215), t3) == t2 : Bool}
  %Equal.sym(U32, U32.and(Em.Hi(a, f), 4294967215), Em.Hi(a, U32.and(f, 47)), Tg.both(a, f, x3 => y => {U32.and(Em.Hi(x3, y), 4294967215) == Em.Hi(x3, U32.and(y, 47)) : U32}, Lk.few(x, n, m, o), Lk.seven(x, n, o), +a2 => +g => (-t4 = U32.and(Tg.Fl(g), 47); (%Equal.sym(U32, Em.Hi(Tg.Kd(a2), Tg.Fl(g)), Tg.Tag(a2, g), Tg.hi.tag(a2, g)) : {U32.and(_, 4294967215) == Em.Hi(Tg.Kd(a2), t4) : U32}; %Equal.sym(U32, t4, Tg.Fl(H.and.bits(g)), Tg.fl.clear(g)) : {U32.and(Tg.Tag(a2, g), 4294967215) == Em.Hi(Tg.Kd(a2), _) : U32}; %Equal.sym(U32, Em.Hi(Tg.Kd(a2), Tg.Fl(H.and.bits(g))), Tg.Tag(a2, H.and.bits(g)), Tg.hi.tag(a2, H.and.bits(g))) : {U32.and(Tg.Tag(a2, g), 4294967215) == _ : U32}; (%Equal.sym(Word(32n), Word.and(32n, Wor.cat(7n, 25n, g, a2), Wor.cat(7n, 25n, Sd.Word.low(7n, 25n, H.bits(47)), Wor.ones(25n))), Wor.cat(7n, 25n, H.and.bits(g), Word.and(25n, a2, Wor.ones(25n))), Wor.and.cat(7n, 25n, g, Sd.Word.low(7n, 25n, H.bits(47)), a2, Wor.ones(25n))) : {U32{_} == Tg.Tag(a2, H.and.bits(g)) : U32}; Equal.cong(Word(25n), U32, x2 => U32{Wor.cat(7n, 25n, H.and.bits(g), x2)}, Word.and(25n, a2, Wor.ones(25n)), a2, Wor.and.ones(25n, a2))) : {U32.and(Em.Hi(Tg.Kd(a2), Tg.Fl(g)), 4294967215) == Em.Hi(Tg.Kd(a2), t4) : U32})))) : {U32.is_eq(_, t3) == t2 : Bool}
  %Equal.sym(Bool, U32.is_eq(Em.Hi(a, U32.and(f, 47)), t3), Bool.and(U32.is_eq(a, l), t1), Tg.eq(a, U32.and(f, 47), l, Tg.Count(i), Lk.few(x, n, m, o), {\{Tuple: +g => e => (%Equal.sym(U32, f, Tg.Fl(g), e) : Tg.Seven(U32.and(_, 47)); %Equal.sym(U32, U32.and(Tg.Fl(g), 47), Tg.Fl(H.and.bits(g)), Tg.fl.clear(g)) : Tg.Seven(_); Tg.fl.seven(H.and.bits(g))); \{}} : @p2: Sigma<&2, &2, Word(7n), g2 => {f == Tg.Fl(g2) : U32}> -> Tg.Seven(U32.and(f, 47))}(Tg.fl.of(f, Lk.seven(x, n, o))), Re.few(n, j, m), Tg.count.six(i, hi))) : {_ == t2 : Bool}
  %Equal.sym(Bool, U32.is_eq(a, l), Lab(x, j), label(x, n, m, o, seen(x, v), j, uj)) : {Bool.and(_, t1) == t2 : Bool}
  %Equal.sym(Bool, t1, Counts(x, i), counts(x, n, m, o, v, i, hi)) : {Bool.and(Lab(x, j), _) == t2 : Bool}
  {==}

def zero(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: K.Yes(is_seen(x))) -> {and.Lw(n, x) == Is(Nt.Special.zero{}, x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw565}:
      (_, h) = o
      (u, _) = h
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw566}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw567}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw568}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw569}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw570}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw571}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw572}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.lab{+k}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.rfl{}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.opq{}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.nil{}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.nat{0n}:
      {==}
    case Nt.Wd.nat{1n++c}:
      (e1, _) = o
      U321.succ.zero(c, Lm.fits(1n+c, Re.fit.if(Nt.Nat.fits(1n+c), Nt.Wd.nat{1n+c}, Nt.Wd.nat{1n+c}, e1)))
    case Nt.Wd.word{0n, WNil{}}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Eq.no(Nt.Wd.word{1n+c, WCon{b0, x0}}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), 0), Kd.word.ne(1n+c, 16, Kd.size(n, 1n+c, WCon{b0, x0}, o), {==}))
    case Nt.Wd.u32{+x0}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.fun{+f}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.exp{+f}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      K.ff({and.Lw(n, x) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({and.Lw(n, x) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({and.Lw(n, x) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({and.Lw(n, x) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({and.Lw(n, x) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({and.Lw(n, x) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({and.Lw(n, x) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw573}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), Re.arr.ne(n, a, s, k, uw573, 16, o, {==}))

def wnil(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: K.Yes(is_seen(x))) -> {and.Lw2(n, x) == Is(Nt.Special.wnil{}, x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw574}:
      (_, h) = o
      (u, _) = h
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), Re.lab.ne(n, k, 18, m, u, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw575}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw576}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw577}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw578}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw579}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw580}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw581}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), Re.lab.ne(n, k, 18, m, u, {==}))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), Re.lab.ne(n, k, 18, m, u, {==}))
    case Nt.Wd.lab{+k}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.rfl{}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.opq{}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.nil{}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.nat{0n}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.nat{1n++c}:
      Eq.no(Nt.Wd.nat{1n+c}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nat{1n+c}), 0), {==})
    case Nt.Wd.word{0n, WNil{}}:
      {==}
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Eq.no(Nt.Wd.word{1n+c, WCon{b0, x0}}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), 0), Kd.word.eq(1n+c, 0n, Kd.size(n, 1n+c, WCon{b0, x0}, o), {==}))
    case Nt.Wd.u32{+x0}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.fun{+f}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.exp{+f}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      K.ff({and.Lw2(n, x) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({and.Lw2(n, x) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({and.Lw2(n, x) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({and.Lw2(n, x) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({and.Lw2(n, x) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({and.Lw2(n, x) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({and.Lw2(n, x) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw582}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), Re.arr.ne(n, a, s, k, uw582, 18, o, {==}))

def wcon(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: K.Yes(is_seen(x))) -> {Ra.Range(Lk.Wd.kind(n, x), 19, 32) == Is(Nt.Special.wcon{}, x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      Ra.lab(n, k, 19n, 32n, m, u, {==}, {==}, r => {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      {==}
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Ra.lab(n, k, 19n, 32n, m, u, {==}, {==}, r => {==})
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Ra.lab(n, k, 19n, 32n, m, u, {==}, {==}, r => {==})
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{0n}:
      {==}
    case Nt.Wd.nat{1n++c}:
      {==}
    case Nt.Wd.word{0n, WNil{}}:
      {==}
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Kd.same(Ra.Range(Em.Kind.word(1n+c), 19, 32), Nat.is_lt(0n, 1n+c), K.each(~Kd.Con.is.one, 32n, 1n+c, {==}, Kd.size(n, 1n+c, WCon{b0, x0}, o)))
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      K.ff({Ra.Range(Lk.Wd.kind(n, x), 19, 32) == Is(Nt.Special.wcon{}, x) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({Ra.Range(Lk.Wd.kind(n, x), 19, 32) == Is(Nt.Special.wcon{}, x) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({Ra.Range(Lk.Wd.kind(n, x), 19, 32) == Is(Nt.Special.wcon{}, x) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({Ra.Range(Lk.Wd.kind(n, x), 19, 32) == Is(Nt.Special.wcon{}, x) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({Ra.Range(Lk.Wd.kind(n, x), 19, 32) == Is(Nt.Special.wcon{}, x) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({Ra.Range(Lk.Wd.kind(n, x), 19, 32) == Is(Nt.Special.wcon{}, x) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({Ra.Range(Lk.Wd.kind(n, x), 19, 32) == Is(Nt.Special.wcon{}, x) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw591}:
      Ra.past(Em.Flat.kind(s, k), 19n, 32n, Re.arr.big(n, a, s, k, uw591, o), {==}, {==}, r => {==})

def u32(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: K.Yes(is_seen(x))) -> {Lk.is_eq.of2(n, x) == Is(Nt.Special.u32{}, x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, h) = o
      (u, _) = h
      Re.lab.ne(n, k, 17, m, u, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      {==}
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Re.lab.ne(n, k, 17, m, u, {==})
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Re.lab.ne(n, k, 17, m, u, {==})
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{0n}:
      {==}
    case Nt.Wd.nat{1n++c}:
      {==}
    case Nt.Wd.word{0n, WNil{}}:
      {==}
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Kd.word.ne(1n+c, 17, Kd.size(n, 1n+c, WCon{b0, x0}, o), {==})
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      K.ff({Lk.is_eq.of2(n, x) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({Lk.is_eq.of2(n, x) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({Lk.is_eq.of2(n, x) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({Lk.is_eq.of2(n, x) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({Lk.is_eq.of2(n, x) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({Lk.is_eq.of2(n, x) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({Lk.is_eq.of2(n, x) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw600}:
      Re.arr.ne(n, a, s, k, uw600, 17, o, {==})

# what the code of a Nat that is not 0 looks for
def Next(+h: U32, +l: U32) -> Bool:
  U321.Lt(H.minus(h, 2064, U32.is_ge(l, 1)), U32.sub(l, 1), 0, 4294967295)

def next.no(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +t: K.Yes(Lk.Wd.is_tagged(x)), +k: K.No(Lk.is_eq.of4(n, x))) -> K.No(Next(Re.Hi(n, x), Re.Lw(n, x))):
  +h = Re.Hi(n, x)
  +l = Re.Lw(n, x)
  +s = H.minus(h, 2064, U32.is_ge(l, 1))
  +r = U32.is_lt(U32.sub(l, 1), 4294967295)
  %Equal.sym(Bool, U32.is_eq(s, 0), False{}, By.bool(U32.is_ge(l, 1), b => K.No(U32.is_eq(H.minus(h, 2064, b), 0)), (%Equal.sym(U32, H.minus(h, 2064, True{}), U32.sub(h, 2064), H.minus.t(h, 2064)) : K.No(U32.is_eq(_, 0)); Q.sub.ne(h, 2064, Eq.hi.ne(x, n, 16, 16, m, o, t, {==}, {==}, k))), By.bool.of(U32.is_eq(H.minus(h, 2064, False{}), 0), b => K.No(b), e => (%Eq.hi.ne(x, n, 16, 17, m, o, t, {==}, {==}, k) : {True{} == _ : Bool}; %{\{U32: +x2 => \{U32: +y2 => h2 => (-t3 = Word.inc(32n, y2); (-t2 = Word.inc(32n, Word.adc(32n, Word.zero(32n), y2, False{}, False{})); (+d = Word.adc(32n, x2, y2, True{}, False{}); -t1 = Word.adc(32n, d, y2, False{}, True{}); (%Equal.trans(Word(32n), x2, t1, t3, Equal.sym(Word(32n), t1, x2, N.sub.add(32n, x2, y2, False{})), (%Equal.sym(Word(32n), d, Word.zero(32n), (%h2 : {H.bits(U32{d}) == H.bits(_) : Word(32n)}; {==})) : {Word.adc(32n, _, y2, False{}, True{}) == t3 : Word(32n)}; %Equal.sym(Word(32n), Word.adc(32n, Word.zero(32n), y2, False{}, True{}), t2, N.adc.inc(32n, Word.zero(32n), y2)) : {_ == t3 : Word(32n)}; (%N.zero.add(32n, y2) : {t2 == Word.inc(32n, _) : Word(32n)}; {==}) : {t1 == t3 : Word(32n)})) : {U32{x2} == U32{_} : U32}; {==})))); \{}}; \{}} : @a2: U32 -> @b2: U32 -> @h2: {H.minus(a2, b2, False{}) == 0 : U32} -> {a2 == U32.inc(b2) : U32}}(h, 2064, Q.eq.of(H.minus(h, 2064, False{}), 0, e)) : {True{} == U32.is_eq(h, _) : Bool}; Equal.sym(Bool, U32.is_eq(h, h), True{}, Q.eq.same(h))), e => {==}))) : K.No(Bool.or(U32.is_lt(s, 0), Bool.and(_, r)))
  %Equal.sym(Bool, U32.is_lt(s, 0), False{}, Tg.ge.lt(U32.cmp(s, 0), H.ge.zero(s))) : K.No(Bool.or(_, False{}))
  {==}

def next.nat(+c: Nat, +f: K.Yes(N.fits(32n, 1n+c))) -> K.Yes(Next(2064, U.U(1n+c))):
  %Equal.sym(U32, U32.sub(U.U(1n+c), 1), U.U(c), U321.succ.pred(c)) : K.Yes(U321.Lt(H.minus(2064, 2064, U32.is_ge(U.U(1n+c), 1)), _, 0, 4294967295))
  %Equal.sym(Cmp, U32.cmp(U.U(1n+c), U.U(1n)), Nat.cmp(1n+c, 1n), U.cmp(1n+c, 1n, f, {==})) : K.Yes(U321.Lt(H.minus(2064, 2064, Cmp.is_ge(_)), U.U(c), 0, 4294967295))
  %Equal.sym(Bool, Cmp.is_ge(Nat.cmp(c, 0n)), True{}, By.nat(c, c2 => K.Yes(Cmp.is_ge(Nat.cmp(c2, 0n))), {==}, _ => {==})) : K.Yes(U321.Lt(H.minus(2064, 2064, _), U.U(c), 0, 4294967295))
  %f : {U32.is_lt(U.U(c), 4294967295) == _ : Bool}
  Q.below.top(c, N.fits.pred(32n, c, f))

def succ(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: K.Yes(is_seen(x))) -> {Next(Re.Hi(n, x), Re.Lw(n, x)) == Is(Nt.Special.succ{}, x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw601}:
      (_, h) = o
      (u, _) = h
      next.no(x, n, m, o, {==}, Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw602}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw603}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw604}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw605}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw606}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw607}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw608}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      next.no(x, n, m, o, {==}, Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      next.no(x, n, m, o, {==}, Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.lab{+k}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.rfl{}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.opq{}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.nil{}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.nat{0n}:
      {==}
    case Nt.Wd.nat{1n++c}:
      (e1, _) = o
      next.nat(c, Lm.fits(1n+c, Re.fit.if(Nt.Nat.fits(1n+c), Nt.Wd.nat{1n+c}, Nt.Wd.nat{1n+c}, e1)))
    case Nt.Wd.word{0n, WNil{}}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      next.no(Nt.Wd.word{1n+c, WCon{b0, x0}}, n, m, o, {==}, Kd.word.ne(1n+c, 16, Kd.size(n, 1n+c, WCon{b0, x0}, o), {==}))
    case Nt.Wd.u32{+x0}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.fun{+f}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.exp{+f}:
      next.no(x, n, m, o, {==}, {==})
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      K.ff({Next(Re.Hi(n, x), Re.Lw(n, x)) == Is(Nt.Special.succ{}, x) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({Next(Re.Hi(n, x), Re.Lw(n, x)) == Is(Nt.Special.succ{}, x) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({Next(Re.Hi(n, x), Re.Lw(n, x)) == Is(Nt.Special.succ{}, x) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({Next(Re.Hi(n, x), Re.Lw(n, x)) == Is(Nt.Special.succ{}, x) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({Next(Re.Hi(n, x), Re.Lw(n, x)) == Is(Nt.Special.succ{}, x) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({Next(Re.Hi(n, x), Re.Lw(n, x)) == Is(Nt.Special.succ{}, x) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({Next(Re.Hi(n, x), Re.Lw(n, x)) == Is(Nt.Special.succ{}, x) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw609}:
      next.no(x, n, m, o, {==}, Re.arr.ne(n, a, s, k, uw609, 16, o, {==}))

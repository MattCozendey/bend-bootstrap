# Link: what the code finds of a constructor
# ==========================================
#
# Each part of the code of a test of constructors says one thing of the word: its label,
# whether it is a number, how many fields it has. Here is what each part says, as a Bool on
# words, and that the halves of the word give it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ./table.bend as Tb
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./range.bend as Ra
import ./kinds.bend as Kd
import ./equal.bend as Eq
import ../../../../Shared/proofs/u32.bend as U321

# Words
# -----

def is_value(x: Nt.Wd) -> Bool:
  match x:
    case Nt.Wd.none{}:
      False{}
    case Nt.Wd.hdr{_, _}:
      False{}
    case Nt.Wd.fwd{_}:
      False{}
    case Nt.Wd.adr{_}:
      False{}
    case Nt.Wd.num{_}:
      False{}
    case Nt.Wd.slot{_, _}:
      False{}
    case Nt.Wd.raw{_}:
      False{}
    case Nt.Wd.flat{_, _}:
      False{}
    case _:
      True{}

# or none{}
def is_seen(x: Nt.Wd) -> Bool:
  match x:
    case Nt.Wd.none{}:
      True{}
    case +x0:
      is_value(x0)

def seen(x: Nt.Wd, h: {is_value(x) == True{} : Bool}) -> {is_seen(x) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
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
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      h
    case Nt.Wd.fwd{_}:
      h
    case Nt.Wd.adr{_}:
      h
    case Nt.Wd.num{_}:
      h
    case Nt.Wd.slot{_, _}:
      h
    case Nt.Wd.raw{_}:
      h
    case Nt.Wd.flat{_, _}:
      h
    case Nt.Wd.arr{_, _, _, _}:
      h

# x has the label j
def Lab(x: Nt.Wd, +j: Tb.Key()) -> Bool:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{k, _}, _, _, uw508}:
      Sd.Name.is_eq(k, j)
    case Nt.Wd.ctor{k}:
      Sd.Name.is_eq(k, j)
    case Nt.Wd.odd{k}:
      Sd.Name.is_eq(k, j)
    case _:
      False{}

# its kind is no label
def Packed(x: Nt.Wd) -> Bool:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw509}:
      False{}
    case Nt.Wd.ctor{_}:
      False{}
    case Nt.Wd.odd{_}:
      False{}
    case Nt.Wd.arr{_, _, _, _}:
      False{}
    case _:
      True{}

# it is Data and no pointer
def Plain(x: Nt.Wd) -> Bool:
  match x:
    case Nt.Wd.ctor{_}:
      True{}
    case Nt.Wd.lab{_}:
      True{}
    case Nt.Wd.rfl{}:
      True{}
    case Nt.Wd.nat{_}:
      True{}
    case Nt.Wd.word{_, _}:
      True{}
    case Nt.Wd.u32{_}:
      True{}
    case Nt.Wd.arr{_, _, _, _}:
      True{}
    case _:
      False{}

# its cell has c words
def Counts(x: Nt.Wd, +c: Nat) -> Bool:
  match x:
    case Nt.Wd.ptr{t, _, _, uw510}:
      Nat.is_eq(Lk.Cell.count(t), c)
    case _:
      False{}

# it is the constructor j with no fields; with a cell of c fields
def Bare(x: Nt.Wd, +j: Tb.Key()) -> Bool:
  match x:
    case Nt.Wd.ctor{k}:
      Sd.Name.is_eq(k, j)
    case _:
      False{}

def Celled(x: Nt.Wd, +j: Tb.Key(), +c: Nat) -> Bool:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{k, m}, _, _, uw511}:
      Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(m, c))
    case _:
      False{}

# it is a number that the special constructor s is
def Is(s: Nt.Special, x: Nt.Wd) -> Bool:
  match s x:
    case Nt.Special.zero{} Nt.Wd.nat{0n}:
      True{}
    case Nt.Special.succ{} Nt.Wd.nat{1n+_}:
      True{}
    case Nt.Special.wnil{} Nt.Wd.word{0n, _}:
      True{}
    case Nt.Special.wcon{} Nt.Wd.word{1n+_, _}:
      True{}
    case Nt.Special.u32{} Nt.Wd.u32{_}:
      True{}
    case _ _:
      False{}

# Parts
# -----

def label(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}, +j: Tb.Key(), +uj: Nu.Used(n, j)) -> {U32.is_eq(Lk.Wd.kind(n, x), Nu.Lab(n, j)) == Lab(x, j) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw512}:
      (_, h) = o
      (u, _) = h
      Re.lab.eq(n, k, j, m, u, uj)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw513}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw513}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw513}), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw514}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw514}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw514}), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw515}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw515}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw515}), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw516}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw516}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw516}), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw517}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw517}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw517}), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw518}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw518}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw518}), m, uj, {==}))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw519}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw519}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw519}), m, uj, {==}))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Re.lab.eq(n, k, j, m, u, uj)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Re.lab.eq(n, k, j, m, u, uj)
    case Nt.Wd.lab{+k}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.lab{k}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.lab{k}), m, uj, {==}))
    case Nt.Wd.rfl{}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.rfl{}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.rfl{}), m, uj, {==}))
    case Nt.Wd.opq{}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.opq{}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.opq{}), m, uj, {==}))
    case Nt.Wd.nil{}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.nil{}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.nil{}), m, uj, {==}))
    case Nt.Wd.nat{0n}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.nat{0n}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.nat{0n}), m, uj, {==}))
    case Nt.Wd.nat{1n++c}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), m, uj, {==}))
    case Nt.Wd.word{0n, WNil{}}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.word{0n, WNil{}}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.word{0n, WNil{}}), m, uj, {==}))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), m, uj, Kd.word.most(1n+c, Kd.size(n, 1n+c, WCon{b0, x0}, o))))
    case Nt.Wd.u32{+x0}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.u32{x0}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.u32{x0}), m, uj, {==}))
    case Nt.Wd.fun{+f}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.fun{f}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.fun{f}), m, uj, {==}))
    case Nt.Wd.exp{+f}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.exp{f}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.exp{f}), m, uj, {==}))
    case Nt.Wd.none{}:
      Re.lab.none(n, j, m)
    case Nt.Wd.hdr{+c, +f}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), Nu.Lab(n, j)) == Lab(Nt.Wd.hdr{c, f}, j) : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), Nu.Lab(n, j)) == Lab(Nt.Wd.fwd{a}, j) : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), Nu.Lab(n, j)) == Lab(Nt.Wd.adr{a}, j) : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), Nu.Lab(n, j)) == Lab(Nt.Wd.num{c}, j) : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), Nu.Lab(n, j)) == Lab(Nt.Wd.slot{a, c}, j) : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), Nu.Lab(n, j)) == Lab(Nt.Wd.raw{bs}, j) : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), Nu.Lab(n, j)) == Lab(Nt.Wd.flat{ws, pg}, j) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw520}:
      Re.arr.lab(n, a, s, k, uw520, j, m, o)

def packed(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}) -> {U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw521}:
      (_, h) = o
      (u, _) = h
      Q.le.not(64, Nu.Lab(n, k), Nu.used(n, k, m, u))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw522}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw523}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw524}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw525}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw526}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw527}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw528}:
      {==}
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Q.le.not(64, Nu.Lab(n, k), Nu.used(n, k, m, u))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Q.le.not(64, Nu.Lab(n, k), Nu.used(n, k, m, u))
    case Nt.Wd.lab{+k}:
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
    case Nt.Wd.u32{+x0}:
      {==}
    case Nt.Wd.fun{+f}:
      {==}
    case Nt.Wd.exp{+f}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, Nt.Wd.none{}), 64) == Packed(Nt.Wd.none{}) : Bool}, v)
    case Nt.Wd.hdr{+c, +f}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 64) == Packed(Nt.Wd.hdr{c, f}) : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 64) == Packed(Nt.Wd.fwd{a}) : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, Nt.Wd.adr{a}), 64) == Packed(Nt.Wd.adr{a}) : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, Nt.Wd.num{c}), 64) == Packed(Nt.Wd.num{c}) : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 64) == Packed(Nt.Wd.slot{a, c}) : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 64) == Packed(Nt.Wd.raw{bs}) : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({U32.is_lt(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 64) == Packed(Nt.Wd.flat{ws, pg}) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw529}:
      Q.le.not(64, Em.Flat.kind(s, k), Re.arr.big(n, a, s, k, uw529, o))

def plain(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}) -> {U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw530}:
      (_, h) = o
      (u, h2) = h
      (h0, h3) = h2
      Tg.owned.no_cell(uw530, d, c, h3)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw531}:
      Tg.owned.no_cell(uw531, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw532}:
      Tg.owned.no_cell(uw532, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw533}:
      Tg.owned.no_cell(uw533, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw534}:
      Tg.owned.no_cell(uw534, d, 2n, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw535}:
      Tg.owned.no_cell(uw535, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw536}:
      Tg.owned.no_cell(uw536, d, 0n, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw537}:
      Tg.owned.no_cell(uw537, d, 0n, {==})
    case Nt.Wd.ctor{+k}:
      {==}
    case Nt.Wd.odd{+k}:
      {==}
    case Nt.Wd.lab{+k}:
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
      {==}
    case Nt.Wd.u32{+x0}:
      {==}
    case Nt.Wd.fun{+f}:
      {==}
    case Nt.Wd.exp{+f}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.none{}), 63), 16) == Plain(Nt.Wd.none{}) : Bool}, v)
    case Nt.Wd.hdr{+c, +f}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.hdr{c, f}), 63), 16) == Plain(Nt.Wd.hdr{c, f}) : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.fwd{a}), 63), 16) == Plain(Nt.Wd.fwd{a}) : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.adr{a}), 63), 16) == Plain(Nt.Wd.adr{a}) : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.num{c}), 63), 16) == Plain(Nt.Wd.num{c}) : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.slot{a, c}), 63), 16) == Plain(Nt.Wd.slot{a, c}) : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.raw{bs}), 63), 16) == Plain(Nt.Wd.raw{bs}) : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.flat{ws, pg}), 63), 16) == Plain(Nt.Wd.flat{ws, pg}) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      {==}

def counts(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) -> {U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)) == Counts(x, i) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw539}:
      (_, h) = o
      (u, h2) = h
      (h0, h3) = h2
      (%Equal.sym(U32, U32.and(Tg.Owned(uw539, Em.Wd.ptr.flags(d, c)), 47), Tg.Count(c), Tg.owned.count(uw539, d, c, h3)) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(c, i) : Bool};
        Tg.count.eq(c, i, h3, hi) : {U32.is_eq(U32.and(Tg.Owned(uw539, Em.Wd.ptr.flags(d, c)), 47), Tg.Count(i)) == Nat.is_eq(c, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw540}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw540, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(2n), Tg.owned.count(uw540, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw540, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw541}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw541, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(2n), Tg.owned.count(uw541, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw541, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw542}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw542, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(2n), Tg.owned.count(uw542, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw542, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw543}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw543, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(2n), Tg.owned.count(uw543, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw543, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw544}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw544, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(0n), Tg.owned.count(uw544, d, 0n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool};
        Tg.count.eq(0n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw544, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(i)) == Nat.is_eq(0n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw545}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw545, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(0n), Tg.owned.count(uw545, d, 0n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool};
        Tg.count.eq(0n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw545, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(i)) == Nat.is_eq(0n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw546}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw546, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(0n), Tg.owned.count(uw546, d, 0n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool};
        Tg.count.eq(0n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw546, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(i)) == Nat.is_eq(0n, i) : Bool})
    case Nt.Wd.ctor{+k}:
      Tg.count.some(i, hi)
    case Nt.Wd.odd{+k}:
      Tg.count.some(i, hi)
    case Nt.Wd.lab{+k}:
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
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Tg.count.some(i, hi)
    case Nt.Wd.u32{+x0}:
      Tg.count.some(i, hi)
    case Nt.Wd.fun{+f}:
      Tg.count.some(i, hi)
    case Nt.Wd.exp{+f}:
      Tg.count.some(i, hi)
    case Nt.Wd.none{}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.none{}), 47), Tg.Count(i)) == Counts(Nt.Wd.none{}, i) : Bool}, v)
    case Nt.Wd.hdr{+c, +f}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.hdr{c, f}), 47), Tg.Count(i)) == Counts(Nt.Wd.hdr{c, f}, i) : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.fwd{a}), 47), Tg.Count(i)) == Counts(Nt.Wd.fwd{a}, i) : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.adr{a}), 47), Tg.Count(i)) == Counts(Nt.Wd.adr{a}, i) : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.num{c}), 47), Tg.Count(i)) == Counts(Nt.Wd.num{c}, i) : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.slot{a, c}), 47), Tg.Count(i)) == Counts(Nt.Wd.slot{a, c}, i) : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.raw{bs}), 47), Tg.Count(i)) == Counts(Nt.Wd.raw{bs}, i) : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(Nt.Wd.flat{ws, pg}), 47), Tg.Count(i)) == Counts(Nt.Wd.flat{ws, pg}, i) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      Tg.count.some(i, hi)
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      Tg.count.some(i, hi)

def and.twice(a: Bool) -> {Bool.and(Bool.and(a, True{}), True{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def flags.ne.of(b: Bool, +u: Bool, +d: Bool, +c: Nat, h: {Nat.is_lt(c, 16n) == True{} : Bool}, e: {U32.is_eq(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 16) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      %Tg.owned.no_cell(u, d, c, h) : {True{} == _ : Bool}
      %Equal.sym(U32, Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 16, Q.eq.of(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 16, e)) : {True{} == U32.is_eq(U32.and(_, 63), 16) : Bool}
      {==}

def flags.ne(+u: Bool, +d: Bool, +c: Nat, h: {Nat.is_lt(c, 16n) == True{} : Bool}) -> {U32.is_eq(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 16) == False{} : Bool}:
  flags.ne.of(U32.is_eq(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 16), u, d, c, h, {==})

# words of other flags are not the same
def by_flags(+x: Nt.Wd, +n: Nu.Nums, +j: U32, +g: U32, +m: Nu.Made(n), +o: Re.Ok(n, x), t: {Lk.Wd.is_tagged(x) == True{} : Bool}, hj: Tg.Few(j), hg: Tg.Seven(g), -c: Bool, k: {U32.is_eq(Lk.Wd.flags(x), g) == False{} : Bool}) ->
  {Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(j, g)), c) == False{} : Bool}:
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Lk.hi(x, n, t)) : {Bool.and(U32.is_eq(_, Em.Hi(j, g)), c) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Em.Hi(j, g)), Bool.and(U32.is_eq(Lk.Wd.kind(n, x), j), U32.is_eq(Lk.Wd.flags(x), g)), Tg.eq(Lk.Wd.kind(n, x), Lk.Wd.flags(x), j, g, Lk.few(x, n, m, o), Lk.seven(x, n, o), hj, hg)) : {Bool.and(_, c) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Lk.Wd.flags(x), g), False{}, k) : {Bool.and(Bool.and(U32.is_eq(Lk.Wd.kind(n, x), j), _), c) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(U32.is_eq(Lk.Wd.kind(n, x), j), False{}), False{}, K.and.f(U32.is_eq(Lk.Wd.kind(n, x), j))) : {Bool.and(_, c) == False{} : Bool}
  {==}

def bare(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}, +j: Tb.Key(), +uj: Nu.Used(n, j)) -> {Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw548}:
      (_, h) = o
      (u, h2) = h
      (h0, h3) = h2
      by_flags(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw548}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw548}), 0), flags.ne(uw548, d, c, h3))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw549}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw549}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw549}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw549}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw549}), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw550}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw550}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw550}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw550}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw550}), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw551}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw551}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw551}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw551}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw551}), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw552}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw552}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw552}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw552}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw552}), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw553}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw553}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw553}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw553}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw553}), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw554}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw554}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw554}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw554}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw554}), m, uj, {==})))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw555}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw555}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw555}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw555}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw555}), m, uj, {==})))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      (%Equal.sym(Bool, U32.is_eq(Em.Hi(Nu.Lab(n, k), 16), Em.Hi(Nu.Lab(n, j), 16)), Bool.and(U32.is_eq(Nu.Lab(n, k), Nu.Lab(n, j)), U32.is_eq(16, 16)), Tg.eq(Nu.Lab(n, k), 16, Nu.Lab(n, j), 16, Re.few(n, k, m), {==}, Re.few(n, j, m), {==})) : {Bool.and(_, U32.is_eq(0, 0)) == Sd.Name.is_eq(k, j) : Bool};
        %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), Nu.Lab(n, j)), Sd.Name.is_eq(k, j), Re.lab.eq(n, k, j, m, u, uj)) : {Bool.and(Bool.and(_, U32.is_eq(16, 16)), U32.is_eq(0, 0)) == Sd.Name.is_eq(k, j) : Bool};
        and.twice(Sd.Name.is_eq(k, j)) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ctor{k}), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, Nt.Wd.ctor{k}), 0)) == Sd.Name.is_eq(k, j) : Bool})
    case Nt.Wd.odd{+k}:
      by_flags(Nt.Wd.odd{k}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.odd{k}), 0), {==})
    case Nt.Wd.lab{+k}:
      Eq.no(Nt.Wd.lab{k}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.lab{k}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.lab{k}), m, uj, {==})))
    case Nt.Wd.rfl{}:
      Eq.no(Nt.Wd.rfl{}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.rfl{}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.rfl{}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.rfl{}), m, uj, {==})))
    case Nt.Wd.opq{}:
      Eq.no(Nt.Wd.opq{}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.opq{}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.opq{}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.opq{}), m, uj, {==})))
    case Nt.Wd.nil{}:
      Eq.no(Nt.Wd.nil{}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nil{}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.nil{}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.nil{}), m, uj, {==})))
    case Nt.Wd.nat{0n}:
      Eq.no(Nt.Wd.nat{0n}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nat{0n}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.nat{0n}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.nat{0n}), m, uj, {==})))
    case Nt.Wd.nat{1n++c}:
      Eq.no(Nt.Wd.nat{1n+c}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nat{1n+c}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.nat{1n+c}), m, uj, {==})))
    case Nt.Wd.word{0n, WNil{}}:
      Eq.no(Nt.Wd.word{0n, WNil{}}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{0n, WNil{}}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.word{0n, WNil{}}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.word{0n, WNil{}}), m, uj, {==})))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Eq.no(Nt.Wd.word{1n+c, WCon{b0, x0}}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), m, uj, Kd.word.most(1n+c, Kd.size(n, 1n+c, WCon{b0, x0}, o)))))
    case Nt.Wd.u32{+x0}:
      Eq.no(Nt.Wd.u32{x0}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.u32{x0}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.u32{x0}), m, uj, {==})))
    case Nt.Wd.fun{+f}:
      Eq.no(Nt.Wd.fun{f}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.fun{f}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.fun{f}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.fun{f}), m, uj, {==})))
    case Nt.Wd.exp{+f}:
      Eq.no(Nt.Wd.exp{f}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.exp{f}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.exp{f}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.exp{f}), m, uj, {==})))
    case Nt.Wd.none{}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.none{}), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, Nt.Wd.none{}), 0)) == Bare(Nt.Wd.none{}, j) : Bool}, v)
    case Nt.Wd.hdr{+c, +f}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.hdr{c, f}), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, Nt.Wd.hdr{c, f}), 0)) == Bare(Nt.Wd.hdr{c, f}, j) : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fwd{a}), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, Nt.Wd.fwd{a}), 0)) == Bare(Nt.Wd.fwd{a}, j) : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), 0)) == Bare(Nt.Wd.adr{a}, j) : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), 0)) == Bare(Nt.Wd.num{c}, j) : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.slot{a, c}), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, Nt.Wd.slot{a, c}), 0)) == Bare(Nt.Wd.slot{a, c}, j) : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.raw{bs}), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, Nt.Wd.raw{bs}), 0)) == Bare(Nt.Wd.raw{bs}, j) : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.flat{ws, pg}), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, Nt.Wd.flat{ws, pg}), 0)) == Bare(Nt.Wd.flat{ws, pg}, j) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw556}:
      Eq.no(Nt.Wd.arr{a, s, k, uw556}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, uw556}), 0), Re.arr.lab(n, a, s, k, uw556, j, m, o))

def celled.and(x: Nt.Wd, +j: Tb.Key(), +i: Nat) -> {Bool.and(Lab(x, j), Counts(x, i)) == Celled(x, j, i) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw557}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw558}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw559}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw560}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw561}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw562}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw563}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw564}:
      {==}
    case Nt.Wd.ctor{+k}:
      K.and.f(Sd.Name.is_eq(k, j))
    case Nt.Wd.odd{+k}:
      K.and.f(Sd.Name.is_eq(k, j))
    case Nt.Wd.lab{+k}:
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
      {==}
    case Nt.Wd.u32{+x0}:
      {==}
    case Nt.Wd.fun{+f}:
      {==}
    case Nt.Wd.exp{+f}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+c, +f}:
      {==}
    case Nt.Wd.fwd{+a}:
      {==}
    case Nt.Wd.adr{+a}:
      {==}
    case Nt.Wd.num{+c}:
      {==}
    case Nt.Wd.slot{+a, +c}:
      {==}
    case Nt.Wd.raw{+bs}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def celled(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +v: {is_value(x) == True{} : Bool}, +t: {Lk.Wd.is_tagged(x) == True{} : Bool}, +j: Tb.Key(), +uj: Nu.Used(n, j), +i: Nat, +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) ->
  {U32.is_eq(U32.and(Re.Hi(n, x), 4294967215), Em.Hi(Nu.Lab(n, j), Tg.Count(i))) == Celled(x, j, i) : Bool}:
  +a = Lk.Wd.kind(n, x)
  +f = Lk.Wd.flags(x)
  +l = Nu.Lab(n, j)
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(a, f), Lk.hi(x, n, t)) : {U32.is_eq(U32.and(_, 4294967215), Em.Hi(l, Tg.Count(i))) == Celled(x, j, i) : Bool}
  %Equal.sym(U32, U32.and(Em.Hi(a, f), 4294967215), Em.Hi(a, U32.and(f, 47)), Tg.clear(a, f, Lk.few(x, n, m, o), Lk.seven(x, n, o))) : {U32.is_eq(_, Em.Hi(l, Tg.Count(i))) == Celled(x, j, i) : Bool}
  %Equal.sym(Bool, U32.is_eq(Em.Hi(a, U32.and(f, 47)), Em.Hi(l, Tg.Count(i))), Bool.and(U32.is_eq(a, l), U32.is_eq(U32.and(f, 47), Tg.Count(i))), Tg.eq(a, U32.and(f, 47), l, Tg.Count(i), Lk.few(x, n, m, o), Tg.and.six(f, Lk.seven(x, n, o)), Re.few(n, j, m), Tg.count.six(i, hi))) : {_ == Celled(x, j, i) : Bool}
  %Equal.sym(Bool, U32.is_eq(a, l), Lab(x, j), label(x, n, m, o, seen(x, v), j, uj)) : {Bool.and(_, U32.is_eq(U32.and(f, 47), Tg.Count(i))) == Celled(x, j, i) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32.and(f, 47), Tg.Count(i)), Counts(x, i), counts(x, n, m, o, v, i, hi)) : {Bool.and(Lab(x, j), _) == Celled(x, j, i) : Bool}
  celled.and(x, j, i)

def zero(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.zero{}, x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw565}:
      (_, h) = o
      (u, _) = h
      Eq.no(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw565}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw565}), 0), Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw566}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw566}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw566}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw567}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw567}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw567}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw568}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw568}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw568}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw569}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw569}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw569}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw570}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw570}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw570}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw571}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw571}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw571}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw572}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw572}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw572}), 0), {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Eq.no(Nt.Wd.ctor{k}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ctor{k}), 0), Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Eq.no(Nt.Wd.odd{k}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.odd{k}), 0), Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.lab{+k}:
      Eq.no(Nt.Wd.lab{k}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), 0), {==})
    case Nt.Wd.rfl{}:
      Eq.no(Nt.Wd.rfl{}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.rfl{}), 0), {==})
    case Nt.Wd.opq{}:
      Eq.no(Nt.Wd.opq{}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.opq{}), 0), {==})
    case Nt.Wd.nil{}:
      Eq.no(Nt.Wd.nil{}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nil{}), 0), {==})
    case Nt.Wd.nat{0n}:
      {==}
    case Nt.Wd.nat{1n++c}:
      (e1, _) = o
      U321.succ.zero(c, Lm.fits(1n+c, Re.fit.if(Nt.Nat.fits(1n+c), Nt.Wd.nat{1n+c}, Nt.Wd.nat{1n+c}, e1)))
    case Nt.Wd.word{0n, WNil{}}:
      Eq.no(Nt.Wd.word{0n, WNil{}}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{0n, WNil{}}), 0), {==})
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Eq.no(Nt.Wd.word{1n+c, WCon{b0, x0}}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), 0), Kd.word.ne(1n+c, 16, Kd.size(n, 1n+c, WCon{b0, x0}, o), {==}))
    case Nt.Wd.u32{+x0}:
      Eq.no(Nt.Wd.u32{x0}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), 0), {==})
    case Nt.Wd.fun{+f}:
      Eq.no(Nt.Wd.fun{f}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.fun{f}), 0), {==})
    case Nt.Wd.exp{+f}:
      Eq.no(Nt.Wd.exp{f}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.exp{f}), 0), {==})
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+c, +f}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.hdr{c, f}), 2064), U32.is_eq(Re.Lw(n, Nt.Wd.hdr{c, f}), 0)) == Is(Nt.Special.zero{}, Nt.Wd.hdr{c, f}) : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fwd{a}), 2064), U32.is_eq(Re.Lw(n, Nt.Wd.fwd{a}), 0)) == Is(Nt.Special.zero{}, Nt.Wd.fwd{a}) : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), 2064), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), 0)) == Is(Nt.Special.zero{}, Nt.Wd.adr{a}) : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), 2064), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), 0)) == Is(Nt.Special.zero{}, Nt.Wd.num{c}) : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.slot{a, c}), 2064), U32.is_eq(Re.Lw(n, Nt.Wd.slot{a, c}), 0)) == Is(Nt.Special.zero{}, Nt.Wd.slot{a, c}) : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.raw{bs}), 2064), U32.is_eq(Re.Lw(n, Nt.Wd.raw{bs}), 0)) == Is(Nt.Special.zero{}, Nt.Wd.raw{bs}) : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.flat{ws, pg}), 2064), U32.is_eq(Re.Lw(n, Nt.Wd.flat{ws, pg}), 0)) == Is(Nt.Special.zero{}, Nt.Wd.flat{ws, pg}) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw573}:
      Eq.no(Nt.Wd.arr{a, s, k, uw573}, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, uw573}), 0), Re.arr.ne(n, a, s, k, uw573, 16, o, {==}))

def wnil(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.wnil{}, x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw574}:
      (_, h) = o
      (u, _) = h
      Eq.no(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw574}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw574}), 0), Re.lab.ne(n, k, 18, m, u, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw575}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw575}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw575}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw576}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw576}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw576}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw577}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw577}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw577}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw578}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw578}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw578}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw579}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw579}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw579}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw580}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw580}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw580}), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw581}:
      Eq.no(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw581}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw581}), 0), {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Eq.no(Nt.Wd.ctor{k}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ctor{k}), 0), Re.lab.ne(n, k, 18, m, u, {==}))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Eq.no(Nt.Wd.odd{k}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.odd{k}), 0), Re.lab.ne(n, k, 18, m, u, {==}))
    case Nt.Wd.lab{+k}:
      Eq.no(Nt.Wd.lab{k}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), 0), {==})
    case Nt.Wd.rfl{}:
      Eq.no(Nt.Wd.rfl{}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.rfl{}), 0), {==})
    case Nt.Wd.opq{}:
      Eq.no(Nt.Wd.opq{}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.opq{}), 0), {==})
    case Nt.Wd.nil{}:
      Eq.no(Nt.Wd.nil{}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nil{}), 0), {==})
    case Nt.Wd.nat{0n}:
      Eq.no(Nt.Wd.nat{0n}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nat{0n}), 0), {==})
    case Nt.Wd.nat{1n++c}:
      Eq.no(Nt.Wd.nat{1n+c}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nat{1n+c}), 0), {==})
    case Nt.Wd.word{0n, WNil{}}:
      {==}
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Eq.no(Nt.Wd.word{1n+c, WCon{b0, x0}}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), 0), Kd.word.eq(1n+c, 0n, Kd.size(n, 1n+c, WCon{b0, x0}, o), {==}))
    case Nt.Wd.u32{+x0}:
      Eq.no(Nt.Wd.u32{x0}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), 0), {==})
    case Nt.Wd.fun{+f}:
      Eq.no(Nt.Wd.fun{f}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.fun{f}), 0), {==})
    case Nt.Wd.exp{+f}:
      Eq.no(Nt.Wd.exp{f}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.exp{f}), 0), {==})
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+c, +f}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.hdr{c, f}), 2320), U32.is_eq(Re.Lw(n, Nt.Wd.hdr{c, f}), 0)) == Is(Nt.Special.wnil{}, Nt.Wd.hdr{c, f}) : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fwd{a}), 2320), U32.is_eq(Re.Lw(n, Nt.Wd.fwd{a}), 0)) == Is(Nt.Special.wnil{}, Nt.Wd.fwd{a}) : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), 2320), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), 0)) == Is(Nt.Special.wnil{}, Nt.Wd.adr{a}) : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), 2320), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), 0)) == Is(Nt.Special.wnil{}, Nt.Wd.num{c}) : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.slot{a, c}), 2320), U32.is_eq(Re.Lw(n, Nt.Wd.slot{a, c}), 0)) == Is(Nt.Special.wnil{}, Nt.Wd.slot{a, c}) : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.raw{bs}), 2320), U32.is_eq(Re.Lw(n, Nt.Wd.raw{bs}), 0)) == Is(Nt.Special.wnil{}, Nt.Wd.raw{bs}) : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.flat{ws, pg}), 2320), U32.is_eq(Re.Lw(n, Nt.Wd.flat{ws, pg}), 0)) == Is(Nt.Special.wnil{}, Nt.Wd.flat{ws, pg}) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw582}:
      Eq.no(Nt.Wd.arr{a, s, k, uw582}, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, uw582}), 0), Re.arr.ne(n, a, s, k, uw582, 18, o, {==}))

def wcon(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {Ra.Range(Lk.Wd.kind(n, x), 19, 32) == Is(Nt.Special.wcon{}, x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw583}:
      (_, h) = o
      (u, _) = h
      Ra.lab(n, k, 19n, 32n, m, u, {==}, {==}, r => {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw584}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw585}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw586}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw587}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw588}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw589}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw590}:
      {==}
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Ra.lab(n, k, 19n, 32n, m, u, {==}, {==}, r => {==})
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Ra.lab(n, k, 19n, 32n, m, u, {==}, {==}, r => {==})
    case Nt.Wd.lab{+k}:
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
      Kd.word.con(1n+c, Kd.size(n, 1n+c, WCon{b0, x0}, o))
    case Nt.Wd.u32{+x0}:
      {==}
    case Nt.Wd.fun{+f}:
      {==}
    case Nt.Wd.exp{+f}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+c, +f}:
      K.ff({Ra.Range(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 19, 32) == Is(Nt.Special.wcon{}, Nt.Wd.hdr{c, f}) : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({Ra.Range(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 19, 32) == Is(Nt.Special.wcon{}, Nt.Wd.fwd{a}) : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({Ra.Range(Lk.Wd.kind(n, Nt.Wd.adr{a}), 19, 32) == Is(Nt.Special.wcon{}, Nt.Wd.adr{a}) : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({Ra.Range(Lk.Wd.kind(n, Nt.Wd.num{c}), 19, 32) == Is(Nt.Special.wcon{}, Nt.Wd.num{c}) : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({Ra.Range(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 19, 32) == Is(Nt.Special.wcon{}, Nt.Wd.slot{a, c}) : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({Ra.Range(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 19, 32) == Is(Nt.Special.wcon{}, Nt.Wd.raw{bs}) : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Ra.Range(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 19, 32) == Is(Nt.Special.wcon{}, Nt.Wd.flat{ws, pg}) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw591}:
      Ra.past(Em.Flat.kind(s, k), 19n, 32n, Re.arr.big(n, a, s, k, uw591, o), {==}, {==}, r => {==})

def u32(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {U32.is_eq(Lk.Wd.kind(n, x), 17) == Is(Nt.Special.u32{}, x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw592}:
      (_, h) = o
      (u, _) = h
      Re.lab.ne(n, k, 17, m, u, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw593}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw594}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw595}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw596}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw597}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw598}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw599}:
      {==}
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Re.lab.ne(n, k, 17, m, u, {==})
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Re.lab.ne(n, k, 17, m, u, {==})
    case Nt.Wd.lab{+k}:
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
    case Nt.Wd.u32{+x0}:
      {==}
    case Nt.Wd.fun{+f}:
      {==}
    case Nt.Wd.exp{+f}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+c, +f}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.hdr{c, f}), 17) == Is(Nt.Special.u32{}, Nt.Wd.hdr{c, f}) : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.fwd{a}), 17) == Is(Nt.Special.u32{}, Nt.Wd.fwd{a}) : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.adr{a}), 17) == Is(Nt.Special.u32{}, Nt.Wd.adr{a}) : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.num{c}), 17) == Is(Nt.Special.u32{}, Nt.Wd.num{c}) : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.slot{a, c}), 17) == Is(Nt.Special.u32{}, Nt.Wd.slot{a, c}) : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.raw{bs}), 17) == Is(Nt.Special.u32{}, Nt.Wd.raw{bs}) : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, Nt.Wd.flat{ws, pg}), 17) == Is(Nt.Special.u32{}, Nt.Wd.flat{ws, pg}) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw600}:
      Re.arr.ne(n, a, s, k, uw600, 17, o, {==})

# what the code of a Nat that is not 0 looks for
def Next(+h: U32, +l: U32) -> Bool:
  U321.Lt(H.minus(h, 2064, U32.is_ge(l, 1)), U32.sub(l, 1), 0, 4294967295)

def next.ne(b: Bool, +h: U32, +l: U32, +e: {U32.is_eq(h, 2064) == False{} : Bool}, +g: {U32.is_eq(h, 2065) == False{} : Bool}) -> {U32.is_eq(H.minus(h, 2064, b), 0) == False{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(U32, H.minus(h, 2064, True{}), U32.sub(h, 2064), H.minus.t(h, 2064)) : {U32.is_eq(_, 0) == False{} : Bool}
      Q.sub.ne(h, 2064, e)
    case False{}:
      Q.minus.ne(h, 2064, g)

def next.no(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +t: {Lk.Wd.is_tagged(x) == True{} : Bool}, +k: {U32.is_eq(Lk.Wd.kind(n, x), 16) == False{} : Bool}) -> {Next(Re.Hi(n, x), Re.Lw(n, x)) == False{} : Bool}:
  +h = Re.Hi(n, x)
  +l = Re.Lw(n, x)
  +s = H.minus(h, 2064, U32.is_ge(l, 1))
  +r = U32.is_lt(U32.sub(l, 1), 4294967295)
  %Equal.sym(Bool, U32.is_eq(s, 0), False{}, next.ne(U32.is_ge(l, 1), h, l, Eq.hi.ne(x, n, 16, 16, m, o, t, {==}, {==}, k), Eq.hi.ne(x, n, 16, 17, m, o, t, {==}, {==}, k))) : {Bool.or(U32.is_lt(s, 0), Bool.and(_, r)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(s, 0), False{}, Tg.ge.lt(U32.cmp(s, 0), H.ge.zero(s))) : {Bool.or(_, False{}) == False{} : Bool}
  {==}

def ge.zero(c: Nat) -> {Cmp.is_ge(Nat.cmp(c, 0n)) == True{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+_:
      {==}

def next.nat(+c: Nat, +f: {N.fits(32n, 1n+c) == True{} : Bool}) -> {Next(2064, U.U(1n+c)) == True{} : Bool}:
  %Equal.sym(U32, U32.sub(U.U(1n+c), 1), U.U(c), U321.succ.pred(c)) : {U321.Lt(H.minus(2064, 2064, U32.is_ge(U.U(1n+c), 1)), _, 0, 4294967295) == True{} : Bool}
  %Equal.sym(Cmp, U32.cmp(U.U(1n+c), U.U(1n)), Nat.cmp(1n+c, 1n), U.cmp(1n+c, 1n, f, {==})) : {U321.Lt(H.minus(2064, 2064, Cmp.is_ge(_)), U.U(c), 0, 4294967295) == True{} : Bool}
  %Equal.sym(Bool, Cmp.is_ge(Nat.cmp(c, 0n)), True{}, ge.zero(c)) : {U321.Lt(H.minus(2064, 2064, _), U.U(c), 0, 4294967295) == True{} : Bool}
  Equal.trans(Bool, U32.is_lt(U.U(c), 4294967295), N.fits(32n, 1n+c), True{}, Q.below.top(c, N.fits.pred(32n, c, f)), f)

def succ(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {Next(Re.Hi(n, x), Re.Lw(n, x)) == Is(Nt.Special.succ{}, x) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw601}:
      (_, h) = o
      (u, _) = h
      next.no(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw601}, n, m, o, {==}, Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw602}:
      next.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw602}, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw603}:
      next.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw603}, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw604}:
      next.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw604}, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw605}:
      next.no(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw605}, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw606}:
      next.no(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw606}, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw607}:
      next.no(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw607}, n, m, o, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw608}:
      next.no(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw608}, n, m, o, {==}, {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      next.no(Nt.Wd.ctor{k}, n, m, o, {==}, Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      next.no(Nt.Wd.odd{k}, n, m, o, {==}, Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.lab{+k}:
      next.no(Nt.Wd.lab{k}, n, m, o, {==}, {==})
    case Nt.Wd.rfl{}:
      next.no(Nt.Wd.rfl{}, n, m, o, {==}, {==})
    case Nt.Wd.opq{}:
      next.no(Nt.Wd.opq{}, n, m, o, {==}, {==})
    case Nt.Wd.nil{}:
      next.no(Nt.Wd.nil{}, n, m, o, {==}, {==})
    case Nt.Wd.nat{0n}:
      {==}
    case Nt.Wd.nat{1n++c}:
      (e1, _) = o
      next.nat(c, Lm.fits(1n+c, Re.fit.if(Nt.Nat.fits(1n+c), Nt.Wd.nat{1n+c}, Nt.Wd.nat{1n+c}, e1)))
    case Nt.Wd.word{0n, WNil{}}:
      next.no(Nt.Wd.word{0n, WNil{}}, n, m, o, {==}, {==})
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      next.no(Nt.Wd.word{1n+c, WCon{b0, x0}}, n, m, o, {==}, Kd.word.ne(1n+c, 16, Kd.size(n, 1n+c, WCon{b0, x0}, o), {==}))
    case Nt.Wd.u32{+x0}:
      next.no(Nt.Wd.u32{x0}, n, m, o, {==}, {==})
    case Nt.Wd.fun{+f}:
      next.no(Nt.Wd.fun{f}, n, m, o, {==}, {==})
    case Nt.Wd.exp{+f}:
      next.no(Nt.Wd.exp{f}, n, m, o, {==}, {==})
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+c, +f}:
      K.ff({Next(Re.Hi(n, Nt.Wd.hdr{c, f}), Re.Lw(n, Nt.Wd.hdr{c, f})) == Is(Nt.Special.succ{}, Nt.Wd.hdr{c, f}) : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({Next(Re.Hi(n, Nt.Wd.fwd{a}), Re.Lw(n, Nt.Wd.fwd{a})) == Is(Nt.Special.succ{}, Nt.Wd.fwd{a}) : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({Next(Re.Hi(n, Nt.Wd.adr{a}), Re.Lw(n, Nt.Wd.adr{a})) == Is(Nt.Special.succ{}, Nt.Wd.adr{a}) : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({Next(Re.Hi(n, Nt.Wd.num{c}), Re.Lw(n, Nt.Wd.num{c})) == Is(Nt.Special.succ{}, Nt.Wd.num{c}) : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({Next(Re.Hi(n, Nt.Wd.slot{a, c}), Re.Lw(n, Nt.Wd.slot{a, c})) == Is(Nt.Special.succ{}, Nt.Wd.slot{a, c}) : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({Next(Re.Hi(n, Nt.Wd.raw{bs}), Re.Lw(n, Nt.Wd.raw{bs})) == Is(Nt.Special.succ{}, Nt.Wd.raw{bs}) : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Next(Re.Hi(n, Nt.Wd.flat{ws, pg}), Re.Lw(n, Nt.Wd.flat{ws, pg})) == Is(Nt.Special.succ{}, Nt.Wd.flat{ws, pg}) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw609}:
      next.no(Nt.Wd.arr{a, s, k, uw609}, n, m, o, {==}, Re.arr.ne(n, a, s, k, uw609, 16, o, {==}))

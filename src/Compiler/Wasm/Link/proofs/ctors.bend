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
    case Nt.Wd.ptr{Nt.Cell.ctor{k, _}, _, _, _}:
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
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}:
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
    case Nt.Wd.ptr{t, _, _, _}:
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
    case Nt.Wd.ptr{Nt.Cell.ctor{k, m}, _, _, _}:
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
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), m, uj, Kd.word.most(1n+c, Kd.size(n, 1n+c, WCon{b0, x0}, o))))
    case Nt.Wd.u32{+x0}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.fun{+f}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.exp{+f}:
      Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==}))
    case Nt.Wd.none{}:
      Re.lab.none(n, j, m)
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

def packed(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}) -> {U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}:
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

def plain(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}) -> {U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}:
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

def counts(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) -> {U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)) == Counts(x, i) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, +c}, +d, _, +uw539}:
      (_, h) = o
      (u, h2) = h
      (h0, h3) = h2
      (%Equal.sym(U32, U32.and(Tg.Owned(uw539, Em.Wd.ptr.flags(d, c)), 47), Tg.Count(c), Tg.owned.count(uw539, d, c, h3)) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(c, i) : Bool};
        Tg.count.eq(c, i, h3, hi) : {U32.is_eq(U32.and(Tg.Owned(uw539, Em.Wd.ptr.flags(d, c)), 47), Tg.Count(i)) == Nat.is_eq(c, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, _, +uw540}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw540, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(2n), Tg.owned.count(uw540, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw540, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, _, +uw541}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw541, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(2n), Tg.owned.count(uw541, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw541, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, _, +uw542}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw542, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(2n), Tg.owned.count(uw542, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw542, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, _, +uw543}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw543, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(2n), Tg.owned.count(uw543, d, 2n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(2n, i) : Bool};
        Tg.count.eq(2n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw543, Em.Wd.ptr.flags(d, 2n)), 47), Tg.Count(i)) == Nat.is_eq(2n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, _, +uw544}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw544, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(0n), Tg.owned.count(uw544, d, 0n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool};
        Tg.count.eq(0n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw544, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(i)) == Nat.is_eq(0n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, _, +uw545}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw545, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(0n), Tg.owned.count(uw545, d, 0n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool};
        Tg.count.eq(0n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw545, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(i)) == Nat.is_eq(0n, i) : Bool})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, _, +uw546}:
      (%Equal.sym(U32, U32.and(Tg.Owned(uw546, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(0n), Tg.owned.count(uw546, d, 0n, {==})) : {U32.is_eq(_, Tg.Count(i)) == Nat.is_eq(0n, i) : Bool};
        Tg.count.eq(0n, i, {==}, hi) : {U32.is_eq(U32.and(Tg.Owned(uw546, Em.Wd.ptr.flags(d, 0n)), 47), Tg.Count(i)) == Nat.is_eq(0n, i) : Bool})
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
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)) == Counts(x, i) : Bool}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)) == Counts(x, i) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)) == Counts(x, i) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)) == Counts(x, i) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)) == Counts(x, i) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)) == Counts(x, i) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)) == Counts(x, i) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)) == Counts(x, i) : Bool}, v)
    case Nt.Wd.arr{_, _, _, False{}}:
      Tg.count.some(i, hi)
    case Nt.Wd.arr{_, _, _, True{}}:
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
      %Tg.owned.no_cell(u, d, c, h) : {b == _ : Bool}
      %Equal.sym(U32, Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 16, Q.eq.of(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 16, e)) : {b == U32.is_eq(U32.and(_, 63), 16) : Bool}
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
      by_flags(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), flags.ne(uw548, d, c, h3))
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
      (%Equal.sym(Bool, U32.is_eq(Em.Hi(Nu.Lab(n, k), 16), Em.Hi(Nu.Lab(n, j), 16)), Bool.and(U32.is_eq(Nu.Lab(n, k), Nu.Lab(n, j)), U32.is_eq(16, 16)), Tg.eq(Nu.Lab(n, k), 16, Nu.Lab(n, j), 16, Re.few(n, k, m), {==}, Re.few(n, j, m), {==})) : {Bool.and(_, U32.is_eq(0, 0)) == Sd.Name.is_eq(k, j) : Bool};
        %Equal.sym(Bool, U32.is_eq(Nu.Lab(n, k), Nu.Lab(n, j)), Sd.Name.is_eq(k, j), Re.lab.eq(n, k, j, m, u, uj)) : {Bool.and(Bool.and(_, U32.is_eq(16, 16)), U32.is_eq(0, 0)) == Sd.Name.is_eq(k, j) : Bool};
        and.twice(Sd.Name.is_eq(k, j)) : {Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Sd.Name.is_eq(k, j) : Bool})
    case Nt.Wd.odd{+k}:
      by_flags(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), {==})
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
      Eq.no(Nt.Wd.word{1n+c, WCon{b0, x0}}, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), m, uj, Kd.word.most(1n+c, Kd.size(n, 1n+c, WCon{b0, x0}, o)))))
    case Nt.Wd.u32{+x0}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.fun{+f}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.exp{+f}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, {==})))
    case Nt.Wd.none{}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw556}:
      Eq.no(x, n, Nu.Lab(n, j), 16, m, o, {==}, Re.few(n, j, m), {==}, U32.is_eq(Re.Lw(n, x), 0), Re.arr.lab(n, a, s, k, uw556, j, m, o))

def celled.and(x: Nt.Wd, +j: Tb.Key(), +i: Nat) -> {Bool.and(Lab(x, j), Counts(x, i)) == Celled(x, j, i) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}:
      {==}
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
      K.and.f(Sd.Name.is_eq(k, j))
    case Nt.Wd.odd{+k}:
      K.and.f(Sd.Name.is_eq(k, j))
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
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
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
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.zero{}, x) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw573}:
      Eq.no(x, n, 16, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), Re.arr.ne(n, a, s, k, uw573, 16, o, {==}))

def wnil(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.wnil{}, x) : Bool}:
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
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.wnil{}, x) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw582}:
      Eq.no(x, n, 18, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), Re.arr.ne(n, a, s, k, uw582, 18, o, {==}))

def wcon(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {Ra.Range(Lk.Wd.kind(n, x), 19, 32) == Is(Nt.Special.wcon{}, x) : Bool}:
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
      Kd.word.con(1n+c, Kd.size(n, 1n+c, WCon{b0, x0}, o))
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

def u32(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {U32.is_eq(Lk.Wd.kind(n, x), 17) == Is(Nt.Special.u32{}, x) : Bool}:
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
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), 17) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), 17) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), 17) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), 17) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), 17) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), 17) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.is_eq(Lk.Wd.kind(n, x), 17) == Is(Nt.Special.u32{}, x) : Bool}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw600}:
      Re.arr.ne(n, a, s, k, uw600, 17, o, {==})

# what the code of a Nat that is not 0 looks for
def Next(+h: U32, +l: U32) -> Bool:
  U321.Lt(H.minus(h, 2064, U32.is_ge(l, 1)), U32.sub(l, 1), 0, 4294967295)

def next.ne(b: Bool, +h: U32, +l: U32, +e: {U32.is_eq(h, 2064) == False{} : Bool}, +g: {U32.is_eq(h, 2065) == False{} : Bool}) -> {U32.is_eq(H.minus(h, 2064, b), 0) == False{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(U32, H.minus(h, 2064, b), U32.sub(h, 2064), H.minus.t(h, 2064)) : {U32.is_eq(_, 0) == False{} : Bool}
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

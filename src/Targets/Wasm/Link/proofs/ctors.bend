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

def Is.num(k: Nat, s: Nt.Special) -> Bool:
  match k s:
    case 0n Nt.Special.zero{}: True{}
    case 1n Nt.Special.succ{}: True{}
    case 2n Nt.Special.wnil{}: True{}
    case 3n Nt.Special.wcon{}: True{}
    case 4n Nt.Special.u32{}: True{}
    case _ _: False{}

# it is a number that the special constructor s is
def Is(s: Nt.Special, x: Nt.Wd) -> Bool:
  match x:
    case Nt.Wd.nat{0n}: Is.num(0n, s)
    case Nt.Wd.nat{1n+_}: Is.num(1n, s)
    case Nt.Wd.word{0n, _}: Is.num(2n, s)
    case Nt.Wd.word{1n+_, _}: Is.num(3n, s)
    case Nt.Wd.u32{_}: Is.num(4n, s)
    case _: False{}

# Parts
# -----

def Nth(k: Nat, xs: List<&2, Bool>) -> Bool:
  match k xs:
    case 0n Con{b, _}:
      b
    case 1n+p Con{_, rest}:
      Nth(p, rest)
    case _ Nil{}:
      False{}

def proj(+k: Nat, -xs: List<&2, Bool>, -ys: List<&2, Bool>, h: {xs == ys : List<&2, Bool>}) -> {Nth(k, xs) == Nth(k, ys) : Bool}:
  Equal.cong(List<&2, Bool>, Bool, l => Nth(k, l), xs, ys, h)

def Val.lhs(+n: Nu.Nums, +x: Nt.Wd, +i: Nat) -> List<&2, Bool>:
  [U32.is_lt(Lk.Wd.kind(n, x), 64), U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16), U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)), Lk.Wd.is_tagged(x)]

def Val.rhs(+x: Nt.Wd, +i: Nat) -> List<&2, Bool>:
  [Packed(x), Plain(x), Counts(x, i), True{}]

def val.ptr(+u: Bool, +d: Bool, +c: Nat, +i: Nat, +p: Bool, +q: Bool, +hc: {Nat.is_lt(c, 16n) == True{} : Bool}, +hi: {Nat.is_lt(i, 16n) == True{} : Bool}, hp: {p == q : Bool}) ->
  {[p, U32.is_eq(U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 63), 16), U32.is_eq(U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 47), Tg.Count(i)), True{}] == [q, False{}, Nat.is_eq(c, i), True{}] : List<&2, Bool>}:
  %Equal.sym(Bool, p, q, hp) : {[_, U32.is_eq(U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 63), 16), U32.is_eq(U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 47), Tg.Count(i)), True{}] == [q, False{}, Nat.is_eq(c, i), True{}] : List<&2, Bool>}
  %Equal.sym(Bool, U32.is_eq(U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 63), 16), False{}, Tg.owned.no_cell(u, d, c, hc)) :
    {[q, _, U32.is_eq(U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 47), Tg.Count(i)), True{}] == [q, False{}, Nat.is_eq(c, i), True{}] : List<&2, Bool>}
  %Equal.sym(U32, U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 47), Tg.Count(c), Tg.owned.count(u, d, c, hc)) :
    {[q, False{}, U32.is_eq(_, Tg.Count(i)), True{}] == [q, False{}, Nat.is_eq(c, i), True{}] : List<&2, Bool>}
  %Equal.sym(Bool, U32.is_eq(Tg.Count(c), Tg.Count(i)), Nat.is_eq(c, i), Tg.count.eq(c, i, hc, hi)) : {[q, False{}, _, True{}] == [q, False{}, Nat.is_eq(c, i), True{}] : List<&2, Bool>}
  {==}

def val.non(+p: Bool, +q: Bool, +pl: Bool, +fl: U32, +i: Nat, hp: {p == q : Bool}, hf: {U32.is_eq(U32.and(fl, 63), 16) == pl : Bool}, hc: {U32.is_eq(U32.and(fl, 47), Tg.Count(i)) == False{} : Bool}) ->
  {[p, U32.is_eq(U32.and(fl, 63), 16), U32.is_eq(U32.and(fl, 47), Tg.Count(i)), True{}] == [q, pl, False{}, True{}] : List<&2, Bool>}:
  %Equal.sym(Bool, p, q, hp) : {[_, U32.is_eq(U32.and(fl, 63), 16), U32.is_eq(U32.and(fl, 47), Tg.Count(i)), True{}] == [q, pl, False{}, True{}] : List<&2, Bool>}
  %Equal.sym(Bool, U32.is_eq(U32.and(fl, 63), 16), pl, hf) : {[q, _, U32.is_eq(U32.and(fl, 47), Tg.Count(i)), True{}] == [q, pl, False{}, True{}] : List<&2, Bool>}
  %Equal.sym(Bool, U32.is_eq(U32.and(fl, 47), Tg.Count(i)), False{}, hc) : {[q, pl, _, True{}] == [q, pl, False{}, True{}] : List<&2, Bool>}
  {==}

def val.arr(uw: Bool, +n: Nu.Nums, +a: Nat, +s: Nat, +k: Nat, +o: Re.Ok(n, Nt.Wd.arr{a, s, k, uw}), +i: Nat, +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) ->
  {Val.lhs(n, Nt.Wd.arr{a, s, k, uw}, i) == Val.rhs(Nt.Wd.arr{a, s, k, uw}, i) : List<&2, Bool>}:
  match uw:
    case False{}:
      val.non(U32.is_lt(Em.Flat.kind(s, k), 64), False{}, True{}, 16, i, Q.le.not(64, Em.Flat.kind(s, k), Re.arr.big(n, a, s, k, False{}, o)), {==}, Tg.count.some(i, hi))
    case True{}:
      val.non(U32.is_lt(Em.Flat.kind(s, k), 64), False{}, True{}, 80, i, Q.le.not(64, Em.Flat.kind(s, k), Re.arr.big(n, a, s, k, True{}, o)), {==}, Tg.count.some(i, hi))

def val.eq(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) ->
  {Val.lhs(n, x, i) == Val.rhs(x, i) : List<&2, Bool>}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw}:
      (_, (u, (_, h3))) = o
      val.ptr(uw, d, c, i, U32.is_lt(Nu.Lab(n, k), 64), False{}, h3, hi, Q.le.not(64, Nu.Lab(n, k), Nu.used(n, k, m, u)))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw}:
      val.ptr(uw, d, 2n, i, True{}, True{}, {==}, hi, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw}:
      val.ptr(uw, d, 2n, i, True{}, True{}, {==}, hi, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw}:
      val.ptr(uw, d, 2n, i, True{}, True{}, {==}, hi, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw}:
      val.ptr(uw, d, 2n, i, True{}, True{}, {==}, hi, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw}:
      val.ptr(uw, d, 0n, i, True{}, True{}, {==}, hi, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw}:
      val.ptr(uw, d, 0n, i, True{}, True{}, {==}, hi, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw}:
      val.ptr(uw, d, 0n, i, True{}, True{}, {==}, hi, {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      val.non(U32.is_lt(Nu.Lab(n, k), 64), False{}, True{}, 16, i, Q.le.not(64, Nu.Lab(n, k), Nu.used(n, k, m, u)), {==}, Tg.count.some(i, hi))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      val.non(U32.is_lt(Nu.Lab(n, k), 64), False{}, False{}, 0, i, Q.le.not(64, Nu.Lab(n, k), Nu.used(n, k, m, u)), {==}, Tg.count.some(i, hi))
    case Nt.Wd.lab{_}:
      val.non(True{}, True{}, True{}, 16, i, {==}, {==}, Tg.count.some(i, hi))
    case Nt.Wd.rfl{}:
      val.non(True{}, True{}, True{}, 16, i, {==}, {==}, Tg.count.some(i, hi))
    case Nt.Wd.opq{}:
      val.non(True{}, True{}, False{}, 0, i, {==}, {==}, Tg.count.some(i, hi))
    case Nt.Wd.nil{}:
      val.non(True{}, True{}, False{}, 0, i, {==}, {==}, Tg.count.some(i, hi))
    case Nt.Wd.nat{_}:
      val.non(True{}, True{}, True{}, 16, i, {==}, {==}, Tg.count.some(i, hi))
    case Nt.Wd.word{0n, WNil{}}:
      val.non(True{}, True{}, True{}, 16, i, {==}, {==}, Tg.count.some(i, hi))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      val.non(U32.is_lt(Em.Num.kind(Nt.Num.word{1n+c}), 64), True{}, True{}, 16, i, Kd.word.most(1n+c, Kd.size(n, 1n+c, WCon{b0, x0}, o)), {==}, Tg.count.some(i, hi))
    case Nt.Wd.u32{_}:
      val.non(True{}, True{}, True{}, 16, i, {==}, {==}, Tg.count.some(i, hi))
    case Nt.Wd.fun{_}:
      val.non(True{}, True{}, False{}, 0, i, {==}, {==}, Tg.count.some(i, hi))
    case Nt.Wd.exp{_}:
      val.non(True{}, True{}, False{}, 0, i, {==}, {==}, Tg.count.some(i, hi))
    case Nt.Wd.arr{+a, +s, +k, +uw}:
      val.arr(uw, n, a, s, k, o, i, hi)
    case Nt.Wd.none{}:
      K.ff({Val.lhs(n, Nt.Wd.none{}, i) == Val.rhs(Nt.Wd.none{}, i) : List<&2, Bool>}, v)
    case Nt.Wd.hdr{+c, +f}:
      K.ff({Val.lhs(n, Nt.Wd.hdr{c, f}, i) == Val.rhs(Nt.Wd.hdr{c, f}, i) : List<&2, Bool>}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({Val.lhs(n, Nt.Wd.fwd{a}, i) == Val.rhs(Nt.Wd.fwd{a}, i) : List<&2, Bool>}, v)
    case Nt.Wd.adr{+a}:
      K.ff({Val.lhs(n, Nt.Wd.adr{a}, i) == Val.rhs(Nt.Wd.adr{a}, i) : List<&2, Bool>}, v)
    case Nt.Wd.num{+c}:
      K.ff({Val.lhs(n, Nt.Wd.num{c}, i) == Val.rhs(Nt.Wd.num{c}, i) : List<&2, Bool>}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({Val.lhs(n, Nt.Wd.slot{a, c}, i) == Val.rhs(Nt.Wd.slot{a, c}, i) : List<&2, Bool>}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({Val.lhs(n, Nt.Wd.raw{bs}, i) == Val.rhs(Nt.Wd.raw{bs}, i) : List<&2, Bool>}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Val.lhs(n, Nt.Wd.flat{ws, pg}, i) == Val.rhs(Nt.Wd.flat{ws, pg}, i) : List<&2, Bool>}, v)

def packed(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}) -> {U32.is_lt(Lk.Wd.kind(n, x), 64) == Packed(x) : Bool}:
  proj(0n, Val.lhs(n, x, 0n), Val.rhs(x, 0n), val.eq(x, n, m, o, v, 0n, {==}))

def plain(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}) -> {U32.is_eq(U32.and(Lk.Wd.flags(x), 63), 16) == Plain(x) : Bool}:
  proj(1n, Val.lhs(n, x, 0n), Val.rhs(x, 0n), val.eq(x, n, m, o, v, 0n, {==}))

def counts(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) -> {U32.is_eq(U32.and(Lk.Wd.flags(x), 47), Tg.Count(i)) == Counts(x, i) : Bool}:
  proj(2n, Val.lhs(n, x, i), Val.rhs(x, i), val.eq(x, n, m, o, v, i, hi))

def val.tagged(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}) -> {Lk.Wd.is_tagged(x) == True{} : Bool}:
  proj(3n, Val.lhs(n, x, 0n), Val.rhs(x, 0n), val.eq(x, n, m, o, v, 0n, {==}))

def lab.packed(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_value(x) == True{} : Bool}, +j: Tb.Key(), +uj: Nu.Used(n, j), hp: {Packed(x) == True{} : Bool}) ->
  {U32.is_eq(Lk.Wd.kind(n, x), Nu.Lab(n, j)) == False{} : Bool}:
  Q.eq.sym(Nu.Lab(n, j), Lk.Wd.kind(n, x), False{}, Re.lab.ne(n, j, Lk.Wd.kind(n, x), m, uj, Equal.trans(Bool, U32.is_lt(Lk.Wd.kind(n, x), 64), Packed(x), True{}, packed(x, n, m, o, v), hp)))

def label(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}, +j: Tb.Key(), +uj: Nu.Used(n, j)) -> {U32.is_eq(Lk.Wd.kind(n, x), Nu.Lab(n, j)) == Lab(x, j) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _}:
      (_, (u, _)) = o
      Re.lab.eq(n, k, j, m, u, uj)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +uw}:
      lab.packed(Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, uw}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw}:
      lab.packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw}:
      lab.packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw}:
      lab.packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw}:
      lab.packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Re.lab.eq(n, k, j, m, u, uj)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Re.lab.eq(n, k, j, m, u, uj)
    case Nt.Wd.lab{+k}:
      lab.packed(Nt.Wd.lab{k}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.rfl{}:
      lab.packed(Nt.Wd.rfl{}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.opq{}:
      lab.packed(Nt.Wd.opq{}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.nil{}:
      lab.packed(Nt.Wd.nil{}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.nat{+c}:
      lab.packed(Nt.Wd.nat{c}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.word{+s, +w}:
      lab.packed(Nt.Wd.word{s, w}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.u32{+x0}:
      lab.packed(Nt.Wd.u32{x0}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.fun{+f}:
      lab.packed(Nt.Wd.fun{f}, n, m, o, {==}, j, uj, {==})
    case Nt.Wd.exp{+f}:
      lab.packed(Nt.Wd.exp{f}, n, m, o, {==}, j, uj, {==})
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
    case Nt.Wd.arr{+a, +s, +k, +uw}:
      Re.arr.lab(n, a, s, k, uw, j, m, o)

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

def bare.core(x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key()) ->
  {Bool.and(Bool.and(Lab(x, j), U32.is_eq(Lk.Wd.flags(x), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw}:
      (_, (_, (_, h3))) = o
      %Equal.sym(Bool, U32.is_eq(Tg.Owned(uw, Em.Wd.ptr.flags(d, c)), 16), False{}, flags.ne(uw, d, c, h3)) : {Bool.and(Bool.and(Sd.Name.is_eq(k, j), _), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw}), 0)) == False{} : Bool}
      %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, j), False{}), False{}, K.and.f(Sd.Name.is_eq(k, j))) : {Bool.and(_, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw}), 0)) == False{} : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _}:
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
      and.twice(Sd.Name.is_eq(k, j))
    case Nt.Wd.odd{+k}:
      %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, j), False{}), False{}, K.and.f(Sd.Name.is_eq(k, j))) : {Bool.and(_, True{}) == False{} : Bool}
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

def bare(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +v: {is_value(x) == True{} : Bool}, +j: Tb.Key(), +uj: Nu.Used(n, j)) -> {Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(Nu.Lab(n, j), 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}:
  +a = Lk.Wd.kind(n, x)
  +f = Lk.Wd.flags(x)
  +l = Nu.Lab(n, j)
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(a, f), Lk.hi(x, n, val.tagged(x, n, m, o, v))) : {Bool.and(U32.is_eq(_, Em.Hi(l, 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}
  %Equal.sym(Bool, U32.is_eq(Em.Hi(a, f), Em.Hi(l, 16)), Bool.and(U32.is_eq(a, l), U32.is_eq(f, 16)), Tg.eq(a, f, l, 16, Lk.few(x, n, m, o), Lk.seven(x, n, o), Re.few(n, j, m), {==})) : {Bool.and(_, U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}
  %Equal.sym(Bool, U32.is_eq(a, l), Lab(x, j), label(x, n, m, o, seen(x, v), j, uj)) : {Bool.and(Bool.and(_, U32.is_eq(f, 16)), U32.is_eq(Re.Lw(n, x), 0)) == Bare(x, j) : Bool}
  bare.core(x, n, o, j)

def celled.and(x: Nt.Wd, +j: Tb.Key(), +i: Nat) -> {Bool.and(Lab(x, j), Counts(x, i)) == Celled(x, j, i) : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}:
      {==}
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _}:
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

def Spec.lhs(+n: Nu.Nums, +x: Nt.Wd) -> List<&2, Bool>:
  [Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0)), Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)), Ra.Range(Lk.Wd.kind(n, x), 19, 32), U32.is_eq(Lk.Wd.kind(n, x), 17), Next(Re.Hi(n, x), Re.Lw(n, x))]

def Spec.rhs(+x: Nt.Wd) -> List<&2, Bool>:
  [Is(Nt.Special.zero{}, x), Is(Nt.Special.wnil{}, x), Is(Nt.Special.wcon{}, x), Is(Nt.Special.u32{}, x), Is(Nt.Special.succ{}, x)]

def spec.plain(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +t: {Lk.Wd.is_tagged(x) == True{} : Bool},
  +b2: Bool, +b3: Bool, +k16: {U32.is_eq(Lk.Wd.kind(n, x), 16) == False{} : Bool}, k18: {U32.is_eq(Lk.Wd.kind(n, x), 18) == False{} : Bool},
  h2: {Ra.Range(Lk.Wd.kind(n, x), 19, 32) == b2 : Bool}, h3: {U32.is_eq(Lk.Wd.kind(n, x), 17) == b3 : Bool}) ->
  {Spec.lhs(n, x) == [False{}, False{}, b2, b3, False{}] : List<&2, Bool>}:
  %Equal.sym(Bool, Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0)), False{}, Eq.no(x, n, 16, 16, m, o, t, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), k16)) :
    {[_, Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)), Ra.Range(Lk.Wd.kind(n, x), 19, 32), U32.is_eq(Lk.Wd.kind(n, x), 17), Next(Re.Hi(n, x), Re.Lw(n, x))] == [False{}, False{}, b2, b3, False{}] : List<&2, Bool>}
  %Equal.sym(Bool, Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)), False{}, Eq.no(x, n, 18, 16, m, o, t, {==}, {==}, U32.is_eq(Re.Lw(n, x), 0), k18)) :
    {[False{}, _, Ra.Range(Lk.Wd.kind(n, x), 19, 32), U32.is_eq(Lk.Wd.kind(n, x), 17), Next(Re.Hi(n, x), Re.Lw(n, x))] == [False{}, False{}, b2, b3, False{}] : List<&2, Bool>}
  %Equal.sym(Bool, Ra.Range(Lk.Wd.kind(n, x), 19, 32), b2, h2) : {[False{}, False{}, _, U32.is_eq(Lk.Wd.kind(n, x), 17), Next(Re.Hi(n, x), Re.Lw(n, x))] == [False{}, False{}, b2, b3, False{}] : List<&2, Bool>}
  %Equal.sym(Bool, U32.is_eq(Lk.Wd.kind(n, x), 17), b3, h3) : {[False{}, False{}, b2, _, Next(Re.Hi(n, x), Re.Lw(n, x))] == [False{}, False{}, b2, b3, False{}] : List<&2, Bool>}
  %Equal.sym(Bool, Next(Re.Hi(n, x), Re.Lw(n, x)), False{}, next.no(x, n, m, o, t, k16)) : {[False{}, False{}, b2, b3, _] == [False{}, False{}, b2, b3, False{}] : List<&2, Bool>}
  {==}

def spec.lab(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +t: {Lk.Wd.is_tagged(x) == True{} : Bool}, +k: Tb.Key(), +u: Nu.Used(n, k), +ek: {Lk.Wd.kind(n, x) == Nu.Lab(n, k) : U32}) ->
  {Spec.lhs(n, x) == [False{}, False{}, False{}, False{}, False{}] : List<&2, Bool>}:
  spec.plain(x, n, m, o, t, False{}, False{},
    (%Equal.sym(U32, Lk.Wd.kind(n, x), Nu.Lab(n, k), ek) : {U32.is_eq(_, 16) == False{} : Bool}; Re.lab.ne(n, k, 16, m, u, {==})),
    (%Equal.sym(U32, Lk.Wd.kind(n, x), Nu.Lab(n, k), ek) : {U32.is_eq(_, 18) == False{} : Bool}; Re.lab.ne(n, k, 18, m, u, {==})),
    (%Equal.sym(U32, Lk.Wd.kind(n, x), Nu.Lab(n, k), ek) : {Ra.Range(_, 19, 32) == False{} : Bool}; Ra.lab(n, k, 19n, 32n, m, u, {==}, {==}, r => {==})),
    (%Equal.sym(U32, Lk.Wd.kind(n, x), Nu.Lab(n, k), ek) : {U32.is_eq(_, 17) == False{} : Bool}; Re.lab.ne(n, k, 17, m, u, {==})))

def spec.eq(x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {Spec.lhs(n, x) == Spec.rhs(x) : List<&2, Bool>}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw}:
      (_, (u, _)) = o
      spec.lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw}, n, m, o, {==}, k, u, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw}:
      spec.plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw}:
      spec.plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw}:
      spec.plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw}:
      spec.plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw}:
      spec.plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw}:
      spec.plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw}:
      spec.plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      spec.lab(Nt.Wd.ctor{k}, n, m, o, {==}, k, u, {==})
    case Nt.Wd.odd{+k}:
      (_, u) = o
      spec.lab(Nt.Wd.odd{k}, n, m, o, {==}, k, u, {==})
    case Nt.Wd.lab{+k}:
      spec.plain(Nt.Wd.lab{k}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.rfl{}:
      spec.plain(Nt.Wd.rfl{}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.opq{}:
      spec.plain(Nt.Wd.opq{}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.nil{}:
      spec.plain(Nt.Wd.nil{}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.nat{0n}:
      %Equal.sym(Bool, Bool.and(U32.is_eq(2064, 2320), U32.is_eq(0, 0)), False{}, {==}) : {[True{}, _, False{}, False{}, False{}] == [True{}, False{}, False{}, False{}, False{}] : List<&2, Bool>}
      {==}
    case Nt.Wd.nat{1n++c}:
      (e1, _) = o
      +fc = Lm.fits(1n+c, Re.fit.if(Nt.Nat.fits(1n+c), Nt.Wd.nat{1n+c}, Nt.Wd.nat{1n+c}, e1))
      %Equal.sym(Bool, U32.is_eq(U.U(1n+c), 0), False{}, U321.succ.zero(c, fc)) : {[_, False{}, False{}, False{}, Next(2064, U.U(1n+c))] == [False{}, False{}, False{}, False{}, True{}] : List<&2, Bool>}
      %Equal.sym(Bool, Next(2064, U.U(1n+c)), True{}, next.nat(c, fc)) : {[False{}, False{}, False{}, False{}, _] == [False{}, False{}, False{}, False{}, True{}] : List<&2, Bool>}
      {==}
    case Nt.Wd.word{0n, WNil{}}:
      {==}
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      +sz = Kd.size(n, 1n+c, WCon{b0, x0}, o)
      spec.plain(Nt.Wd.word{1n+c, WCon{b0, x0}}, n, m, o, {==}, True{}, False{}, Kd.word.ne(1n+c, 16, sz, {==}), Kd.word.eq(1n+c, 0n, sz, {==}), Kd.word.con(1n+c, sz), Kd.word.ne(1n+c, 17, sz, {==}))
    case Nt.Wd.u32{+x0}:
      spec.plain(Nt.Wd.u32{x0}, n, m, o, {==}, False{}, True{}, {==}, {==}, {==}, {==})
    case Nt.Wd.fun{+f}:
      spec.plain(Nt.Wd.fun{f}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.exp{+f}:
      spec.plain(Nt.Wd.exp{f}, n, m, o, {==}, False{}, False{}, {==}, {==}, {==}, {==})
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+c, +f}:
      K.ff({Spec.lhs(n, Nt.Wd.hdr{c, f}) == Spec.rhs(Nt.Wd.hdr{c, f}) : List<&2, Bool>}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({Spec.lhs(n, Nt.Wd.fwd{a}) == Spec.rhs(Nt.Wd.fwd{a}) : List<&2, Bool>}, v)
    case Nt.Wd.adr{+a}:
      K.ff({Spec.lhs(n, Nt.Wd.adr{a}) == Spec.rhs(Nt.Wd.adr{a}) : List<&2, Bool>}, v)
    case Nt.Wd.num{+c}:
      K.ff({Spec.lhs(n, Nt.Wd.num{c}) == Spec.rhs(Nt.Wd.num{c}) : List<&2, Bool>}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({Spec.lhs(n, Nt.Wd.slot{a, c}) == Spec.rhs(Nt.Wd.slot{a, c}) : List<&2, Bool>}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({Spec.lhs(n, Nt.Wd.raw{bs}) == Spec.rhs(Nt.Wd.raw{bs}) : List<&2, Bool>}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Spec.lhs(n, Nt.Wd.flat{ws, pg}) == Spec.rhs(Nt.Wd.flat{ws, pg}) : List<&2, Bool>}, v)
    case Nt.Wd.arr{+a, +s, +k, +uw}:
      spec.plain(Nt.Wd.arr{a, s, k, uw}, n, m, o, {==}, False{}, False{}, Re.arr.ne(n, a, s, k, uw, 16, o, {==}), Re.arr.ne(n, a, s, k, uw, 18, o, {==}), Ra.past(Em.Flat.kind(s, k), 19n, 32n, Re.arr.big(n, a, s, k, uw, o), {==}, {==}, r => {==}), Re.arr.ne(n, a, s, k, uw, 17, o, {==}))

def zero(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {Bool.and(U32.is_eq(Re.Hi(n, x), 2064), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.zero{}, x) : Bool}:
  proj(0n, Spec.lhs(n, x), Spec.rhs(x), spec.eq(x, n, m, o, v))

def wnil(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {Bool.and(U32.is_eq(Re.Hi(n, x), 2320), U32.is_eq(Re.Lw(n, x), 0)) == Is(Nt.Special.wnil{}, x) : Bool}:
  proj(1n, Spec.lhs(n, x), Spec.rhs(x), spec.eq(x, n, m, o, v))

def wcon(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {Ra.Range(Lk.Wd.kind(n, x), 19, 32) == Is(Nt.Special.wcon{}, x) : Bool}:
  proj(2n, Spec.lhs(n, x), Spec.rhs(x), spec.eq(x, n, m, o, v))

def u32(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {U32.is_eq(Lk.Wd.kind(n, x), 17) == Is(Nt.Special.u32{}, x) : Bool}:
  proj(3n, Spec.lhs(n, x), Spec.rhs(x), spec.eq(x, n, m, o, v))

def succ(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), v: {is_seen(x) == True{} : Bool}) -> {Next(Re.Hi(n, x), Re.Lw(n, x)) == Is(Nt.Special.succ{}, x) : Bool}:
  proj(4n, Spec.lhs(n, x), Spec.rhs(x), spec.eq(x, n, m, o, v))

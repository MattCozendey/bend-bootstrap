# Link: what tests see of a word
# ==============================
#
# The high half of a word is its kind and its flags (hi), but for an address, a number and
# a slot. Tests look at the kind, at some flags, or compare the whole word.

import Base
import ../../../Book/impl.bend as Bk
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/fixed.bend as Fx
import ../../shared/wasm/frag.bend as Fg
import ../../shared/wasm/limits.bend as Lm
import ./table.bend as Tb
import ./nums.bend as Nu
import ./low.bend as Lo
import ./tag.bend as Tg
import ./rel.bend as Re

# Kinds and flags
# ---------------

def Cell.kind(+n: Nu.Nums, t: Nt.Cell) -> U32:
  match t:
    case Nt.Cell.ctor{+k, _}:
      Nu.Lab(n, k)
    case Nt.Cell.pair{q}:
      Em.Kind.pair(q)
    case Nt.Cell.con{}:
      9
    case Nt.Cell.fun{}:
      10
    case Nt.Cell.exp{}:
      11
    case Nt.Cell.frame{}:
      12

def Kind(+n: Nu.Nums, w: Nt.Wd) -> U32:
  match w:
    case Nt.Wd.ptr{t, _, _}:
      Cell.kind(n, t)
    case Nt.Wd.ctor{+k}:
      Nu.Lab(n, k)
    case Nt.Wd.odd{+k}:
      Nu.Lab(n, k)
    case Nt.Wd.lab{_}:
      5
    case Nt.Wd.rfl{}:
      2
    case Nt.Wd.opq{}:
      3
    case Nt.Wd.nil{}:
      4
    case Nt.Wd.nat{_}:
      16
    case Nt.Wd.word{m, _}:
      Em.Kind.word(m)
    case Nt.Wd.u32{_}:
      17
    case Nt.Wd.fun{_}:
      10
    case Nt.Wd.exp{_}:
      11
    case Nt.Wd.hdr{m, _}:
      Em.Kind.hdr(m)
    case Nt.Wd.fwd{_}:
      13
    case _:
      67108863

# how many words the flags of a pointer say
def Cell.count(t: Nt.Cell) -> Nat:
  match t:
    case Nt.Cell.ctor{_, m}:
      m
    case Nt.Cell.pair{_}:
      2n
    case Nt.Cell.con{}:
      2n
    case _:
      0n

def Flags(w: Nt.Wd) -> U32:
  match w:
    case Nt.Wd.ptr{t, d, _}:
      Em.Wd.ptr.flags(d, Cell.count(t))
    case Nt.Wd.ctor{_}:
      16
    case Nt.Wd.lab{_}:
      16
    case Nt.Wd.rfl{}:
      16
    case Nt.Wd.nat{_}:
      16
    case Nt.Wd.word{_, _}:
      16
    case Nt.Wd.u32{_}:
      16
    case Nt.Wd.none{}:
      63
    case _:
      0

# the words that have a kind
def is_tagged(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.adr{_}:
      False{}
    case Nt.Wd.num{_}:
      False{}
    case Nt.Wd.slot{_, _}:
      False{}
    case Nt.Wd.raw{_}:
      False{}
    case _:
      True{}

def cell.hi(t: Nt.Cell, +d: Bool, +a: Nat, +n: Nu.Nums) -> {Re.Hi(n, Nt.Wd.ptr{t, d, a}) == Em.Hi(Cell.kind(n, t), Em.Wd.ptr.flags(d, Cell.count(t))) : U32}:
  match t:
    case Nt.Cell.ctor{+k, +m}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def ref.hi(f: Nt.Fn, +hi: U32, +n: Nu.Nums) -> {Re.As.hi(Lo.Low.code(Em.Ref.put(hi, f, Nil{}), n)) == hi : U32}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

# the high half of a word that has a kind
def hi(w: Nt.Wd, +n: Nu.Nums, h: {is_tagged(w) == True{} : Bool}) -> {Re.Hi(n, w) == Em.Hi(Kind(n, w), Flags(w)) : U32}:
  match w:
    case Nt.Wd.ptr{+t, +d, +a}:
      cell.hi(t, d, a, n)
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
    case Nt.Wd.nat{+m}:
      {==}
    case Nt.Wd.word{+m, +x}:
      {==}
    case Nt.Wd.u32{+x}:
      {==}
    case Nt.Wd.fun{+f}:
      ref.hi(f, Em.Hi(10, 0), n)
    case Nt.Wd.exp{+f}:
      ref.hi(f, Em.Hi(11, 0), n)
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+m, +f}:
      ref.hi(f, Em.Hi(Em.Kind.hdr(m), 0), n)
    case Nt.Wd.fwd{+a}:
      {==}
    case Nt.Wd.adr{+a}:
      K.ff({Re.Hi(n, Nt.Wd.adr{a}) == Em.Hi(Kind(n, Nt.Wd.adr{a}), Flags(Nt.Wd.adr{a})) : U32}, h)
    case Nt.Wd.num{+m}:
      K.ff({Re.Hi(n, Nt.Wd.num{m}) == Em.Hi(Kind(n, Nt.Wd.num{m}), Flags(Nt.Wd.num{m})) : U32}, h)
    case Nt.Wd.slot{+a, +m}:
      K.ff({Re.Hi(n, Nt.Wd.slot{a, m}) == Em.Hi(Kind(n, Nt.Wd.slot{a, m}), Flags(Nt.Wd.slot{a, m})) : U32}, h)
    case Nt.Wd.raw{+bs}:
      K.ff({Re.Hi(n, Nt.Wd.raw{bs}) == Em.Hi(Kind(n, Nt.Wd.raw{bs}), Flags(Nt.Wd.raw{bs})) : U32}, h)

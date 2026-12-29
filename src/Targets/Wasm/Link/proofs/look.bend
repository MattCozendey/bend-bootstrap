# Link: what tests see of a word
# ==============================
#
# The high half of a word is its kind and its flags (hi), but for an address, a number and
# a slot. Tests look at the kind, at some flags, or compare the whole word.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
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

def Wd.kind(+n: Nu.Nums, w: Nt.Wd) -> U32:
  match w:
    case Nt.Wd.ptr{t, _, _, uw838}:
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
    case Nt.Wd.arr{_, s, k, uw839}:
      Em.Flat.kind(s, k)
    case _:
      33554431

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

def Wd.flags(w: Nt.Wd) -> U32:
  match w:
    case Nt.Wd.ptr{t, d, _, u}:
      Tg.Owned(u, Em.Wd.ptr.flags(d, Cell.count(t)))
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
      127
    case Nt.Wd.arr{_, _, _, u}:
      Tg.Owned(u, 16)
    case _:
      0

# the words that have a kind
def Wd.is_tagged(w: Nt.Wd) -> Bool:
  match w:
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

def cell.hi(t: Nt.Cell, +d: Bool, +a: Nat, u: Bool, +n: Nu.Nums) -> {Re.Hi(n, Nt.Wd.ptr{t, d, a, u}) == Em.Hi(Cell.kind(n, t), Tg.Owned(u, Em.Wd.ptr.flags(d, Cell.count(t)))) : U32}:
  match t u:
    case Nt.Cell.ctor{+k, +m} False{}:
      {==}
    case Nt.Cell.ctor{+k, +m} True{}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q0{}} False{}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q0{}} True{}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}} False{}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}} True{}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}} False{}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}} True{}:
      {==}
    case Nt.Cell.con{} False{}:
      {==}
    case Nt.Cell.con{} True{}:
      {==}
    case Nt.Cell.fun{} False{}:
      {==}
    case Nt.Cell.fun{} True{}:
      {==}
    case Nt.Cell.exp{} False{}:
      {==}
    case Nt.Cell.exp{} True{}:
      {==}
    case Nt.Cell.frame{} False{}:
      {==}
    case Nt.Cell.frame{} True{}:
      {==}

def ref.hi(f: Nt.Fn, +hi: U32, +n: Nu.Nums) -> {Re.As.hi(Lo.Low.code(Em.Ref.put(hi, f, Nil{}), n)) == hi : U32}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

# the high half of a word that has a kind
def hi(w: Nt.Wd, +n: Nu.Nums, h: {Wd.is_tagged(w) == True{} : Bool}) -> {Re.Hi(n, w) == Em.Hi(Wd.kind(n, w), Wd.flags(w)) : U32}:
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      cell.hi(t, d, a, u, n)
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
      K.ff({Re.Hi(n, Nt.Wd.adr{a}) == Em.Hi(Wd.kind(n, Nt.Wd.adr{a}), Wd.flags(Nt.Wd.adr{a})) : U32}, h)
    case Nt.Wd.num{+m}:
      K.ff({Re.Hi(n, Nt.Wd.num{m}) == Em.Hi(Wd.kind(n, Nt.Wd.num{m}), Wd.flags(Nt.Wd.num{m})) : U32}, h)
    case Nt.Wd.slot{+a, +m}:
      K.ff({Re.Hi(n, Nt.Wd.slot{a, m}) == Em.Hi(Wd.kind(n, Nt.Wd.slot{a, m}), Wd.flags(Nt.Wd.slot{a, m})) : U32}, h)
    case Nt.Wd.raw{+bs}:
      K.ff({Re.Hi(n, Nt.Wd.raw{bs}) == Em.Hi(Wd.kind(n, Nt.Wd.raw{bs}), Wd.flags(Nt.Wd.raw{bs})) : U32}, h)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Re.Hi(n, Nt.Wd.flat{ws, pg}) == Em.Hi(Wd.kind(n, Nt.Wd.flat{ws, pg}), Wd.flags(Nt.Wd.flat{ws, pg})) : U32}, h)
    case Nt.Wd.arr{_, _, _, False{}}:
      {==}
    case Nt.Wd.arr{_, _, _, True{}}:
      {==}

# Kinds are small
# ---------------

def word.few(m: Nat, h: {Nat.is_le(m, 32n) == True{} : Bool}) -> Tg.Few(Em.Kind.word(m)):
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
      K.ff(Tg.Few(Em.Kind.word(33n+q)), h)

def hdr.bits(a: Word(18n)) -> Tg.Few(U32.or(15, U32.shln(U32{W.cat(18n, 14n, a, Word.zero(14n))}, 6n))):
  match a:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WNil{}}}}}}}}}}}}}}}}}}}:
      {==}

def hdr.few(+m: Nat, h: {N.fits(18n, m) == True{} : Bool}) -> Tg.Few(Em.Kind.hdr(m)):
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(32n, m)}, N.u32.from(m)) : Tg.Few(U32.or(15, U32.shln(_, 6n)))
  %N.pad(m, 18n, 14n, h) : Tg.Few(U32.or(15, U32.shln(U32{_}, 6n)))
  %Equal.sym(Word(32n), Sd.Word.pad(18n, 14n, N.from(18n, m)), W.cat(18n, 14n, N.from(18n, m), Word.zero(14n)), W.pad.cat(18n, 14n, N.from(18n, m))) : Tg.Few(U32.or(15, U32.shln(U32{_}, 6n)))
  hdr.bits(N.from(18n, m))

def cell.few(t: Nt.Cell, +n: Nu.Nums, m: Nu.Made(n)) -> Tg.Few(Cell.kind(n, t)):
  match t:
    case Nt.Cell.ctor{+k, _}:
      Re.few(n, k, m)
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

def cell.seven(t: Nt.Cell, +d: Bool, +u: Bool, +n: Nu.Nums, h: Re.Held(n, t)) -> Tg.Seven(Tg.Owned(u, Em.Wd.ptr.flags(d, Cell.count(t)))):
  match t:
    case Nt.Cell.ctor{_, +c}:
      (_, h2) = h
      (_, h3) = h2
      Tg.owned.seven(u, d, c, h3)
    case Nt.Cell.pair{_}:
      Tg.owned.seven(u, d, 2n, {==})
    case Nt.Cell.con{}:
      Tg.owned.seven(u, d, 2n, {==})
    case Nt.Cell.fun{}:
      Tg.owned.seven(u, d, 0n, {==})
    case Nt.Cell.exp{}:
      Tg.owned.seven(u, d, 0n, {==})
    case Nt.Cell.frame{}:
      Tg.owned.seven(u, d, 0n, {==})

def word.fits(+m: Nat, -w0: Word(m), -v: Nt.Wd, h: {Nt.Wd.fit(Nt.Wd.word{m, w0}) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nat.is_le(m, 32n) == True{} : Bool}:
  Re.fit.if(Nat.is_le(m, 32n), Nt.Wd.word{m, w0}, v, h)

def few(w: Nt.Wd, +n: Nu.Nums, m: Nu.Made(n), o: Re.Ok(n, w)) -> Tg.Few(Wd.kind(n, w)):
  match w:
    case Nt.Wd.ptr{+t, _, _, +uw842}:
      cell.few(t, n, m)
    case Nt.Wd.ctor{+k}:
      Re.few(n, k, m)
    case Nt.Wd.odd{+k}:
      Re.few(n, k, m)
    case Nt.Wd.word{+j, +x}:
      (e, _) = o
      word.few(j, word.fits(j, x, Nt.Wd.word{j, x}, e))
    case Nt.Wd.hdr{+j, _}:
      (_, h) = o
      hdr.few(j, h)
    case Nt.Wd.arr{+a, +s, +k, +uw843}:
      Re.arr.few(n, a, s, k, uw843, o)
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
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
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

def seven(w: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, w)) -> Tg.Seven(Wd.flags(w)):
  match w:
    case Nt.Wd.ptr{+t, +d, _, +u}:
      (_, h) = o
      cell.seven(t, d, u, n, h)
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.hdr{_, _}:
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
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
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
    case Nt.Wd.arr{_, _, _, False{}}:
      {==}
    case Nt.Wd.arr{_, _, _, True{}}:
      {==}

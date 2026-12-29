# Link: a test sees a word that has a kind
# ========================================
#
# Native gives no result for a test of a word that it may not see. So when it gives one,
# the word is whole (Re.Whole), and for most tests it has a kind.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk

# the tests of values, or of the first word of a cell, or of none{}
def Test.is_kind(o: Nt.Test) -> Bool:
  match o:
    case Nt.Test.eq{}:
      False{}
    case Nt.Test.lt{}:
      False{}
    case Nt.Test.none{}:
      False{}
    case _:
      True{}

def raw.no(o: Nt.Test) -> {Nt.Test.is_ok(o, Nt.Sort.raw{}) == False{} : Bool}:
  match o:
    case Nt.Test.eq{}:
      {==}
    case Nt.Test.lt{}:
      {==}
    case Nt.Test.is_ctor{}:
      {==}
    case Nt.Test.ctor{_}:
      {==}
    case Nt.Test.count{_, _}:
      {==}
    case Nt.Test.exact{_, _}:
      {==}
    case Nt.Test.is_pair{}:
      {==}
    case Nt.Test.pair{_}:
      {==}
    case Nt.Test.live{}:
      {==}
    case Nt.Test.fun{}:
      {==}
    case Nt.Test.exp{}:
      {==}
    case Nt.Test.is_lab{}:
      {==}
    case Nt.Test.lab{_}:
      {==}
    case Nt.Test.same{}:
      {==}
    case Nt.Test.rfl{}:
      {==}
    case Nt.Test.nil{}:
      {==}
    case Nt.Test.con{}:
      {==}
    case Nt.Test.none{}:
      {==}
    case Nt.Test.small{}:
      {==}
    case Nt.Test.bits{}:
      {==}
    case Nt.Test.num{_}:
      {==}
    case Nt.Test.rel{_}:
      {==}
    case Nt.Test.ptr{}:
      {==}
    case Nt.Test.data{}:
      {==}
    case Nt.Test.fwd{}:
      {==}
    case Nt.Test.arr{}:
      {==}
    case Nt.Test.unique{}:
      {==}

def other.no(o: Nt.Test, h: {Test.is_kind(o) == True{} : Bool}) -> {Nt.Test.is_ok(o, Nt.Sort.other{}) == False{} : Bool}:
  match o:
    case Nt.Test.eq{}:
      K.ff({Nt.Test.is_ok(Nt.Test.eq{}, Nt.Sort.other{}) == False{} : Bool}, h)
    case Nt.Test.lt{}:
      K.ff({Nt.Test.is_ok(Nt.Test.lt{}, Nt.Sort.other{}) == False{} : Bool}, h)
    case Nt.Test.is_ctor{}:
      {==}
    case Nt.Test.ctor{_}:
      {==}
    case Nt.Test.count{_, _}:
      {==}
    case Nt.Test.exact{_, _}:
      {==}
    case Nt.Test.is_pair{}:
      {==}
    case Nt.Test.pair{_}:
      {==}
    case Nt.Test.live{}:
      {==}
    case Nt.Test.fun{}:
      {==}
    case Nt.Test.exp{}:
      {==}
    case Nt.Test.is_lab{}:
      {==}
    case Nt.Test.lab{_}:
      {==}
    case Nt.Test.same{}:
      {==}
    case Nt.Test.rfl{}:
      {==}
    case Nt.Test.nil{}:
      {==}
    case Nt.Test.con{}:
      {==}
    case Nt.Test.none{}:
      K.ff({Nt.Test.is_ok(Nt.Test.none{}, Nt.Sort.other{}) == False{} : Bool}, h)
    case Nt.Test.small{}:
      {==}
    case Nt.Test.bits{}:
      {==}
    case Nt.Test.num{_}:
      {==}
    case Nt.Test.rel{_}:
      {==}
    case Nt.Test.ptr{}:
      {==}
    case Nt.Test.data{}:
      {==}
    case Nt.Test.fwd{}:
      {==}
    case Nt.Test.arr{}:
      {==}
    case Nt.Test.unique{}:
      {==}

def not_ok(-G: Type, b: Bool, -r: Maybe<&2, Bool>, -c: Bool, h: {b == False{} : Bool}, e: {Nt.Test.run.if(b, r) == Some{c} : Maybe<&2, Bool>}) -> G:
  match b:
    case True{}:
      K.ft(G, h)
    case False{}:
      K.none.some(Bool, G, c, e)

# a word that is tested is no bytes of the host
def whole(x: Nt.Wd, +o: Nt.Test, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +b: Bool, r: Re.Is(n, x, hx, lx), e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Re.Whole(n, x, hx, lx):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +uw1619}:
      r
    case Nt.Wd.ctor{+k}:
      r
    case Nt.Wd.odd{+k}:
      r
    case Nt.Wd.lab{+k}:
      r
    case Nt.Wd.rfl{}:
      r
    case Nt.Wd.opq{}:
      r
    case Nt.Wd.nil{}:
      r
    case Nt.Wd.nat{+c}:
      r
    case Nt.Wd.word{+c, +x0}:
      r
    case Nt.Wd.u32{+x0}:
      r
    case Nt.Wd.fun{+f}:
      r
    case Nt.Wd.exp{+f}:
      r
    case Nt.Wd.none{}:
      r
    case Nt.Wd.hdr{+c, +f}:
      r
    case Nt.Wd.fwd{+a}:
      r
    case Nt.Wd.adr{+a}:
      r
    case Nt.Wd.num{+c}:
      r
    case Nt.Wd.slot{+a, +c}:
      r
    case Nt.Wd.raw{+bs}:
      not_ok(Re.Whole(n, Nt.Wd.raw{bs}, hx, lx), Nt.Test.is_ok(o, Nt.Sort.raw{}), Nt.Test.calc(o, Nt.Wd.raw{bs}, y), b, raw.no(o), e)
    case Nt.Wd.flat{+ws, +pg}:
      not_ok(Re.Whole(n, Nt.Wd.flat{ws, pg}, hx, lx), Nt.Test.is_ok(o, Nt.Sort.raw{}), Nt.Test.calc(o, Nt.Wd.flat{ws, pg}, y), b, raw.no(o), e)
    case Nt.Wd.arr{_, _, _, _}:
      r

def tagged(x: Nt.Wd, +o: Nt.Test, +y: Nt.Wd, +b: Bool, +h: {Test.is_kind(o) == True{} : Bool}, e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.Wd.is_tagged(x) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +uw1620}:
      {==}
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
    case Nt.Wd.nat{+c}:
      {==}
    case Nt.Wd.word{+c, +x0}:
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
      not_ok({False{} == True{} : Bool}, Nt.Test.is_ok(o, Nt.Sort.other{}), Nt.Test.calc(o, Nt.Wd.adr{a}, y), b, other.no(o, h), e)
    case Nt.Wd.num{+c}:
      not_ok({False{} == True{} : Bool}, Nt.Test.is_ok(o, Nt.Sort.other{}), Nt.Test.calc(o, Nt.Wd.num{c}, y), b, other.no(o, h), e)
    case Nt.Wd.slot{+a, +c}:
      not_ok({False{} == True{} : Bool}, Nt.Test.is_ok(o, Nt.Sort.other{}), Nt.Test.calc(o, Nt.Wd.slot{a, c}, y), b, other.no(o, h), e)
    case Nt.Wd.raw{+bs}:
      not_ok({False{} == True{} : Bool}, Nt.Test.is_ok(o, Nt.Sort.raw{}), Nt.Test.calc(o, Nt.Wd.raw{bs}, y), b, raw.no(o), e)
    case Nt.Wd.flat{+ws, +pg}:
      not_ok({False{} == True{} : Bool}, Nt.Test.is_ok(o, Nt.Sort.raw{}), Nt.Test.calc(o, Nt.Wd.flat{ws, pg}, y), b, raw.no(o), e)
    case Nt.Wd.arr{_, _, _, _}:
      {==}

# Its halves
# ----------

def Whole.ok(-n: Nu.Nums, -x: Nt.Wd, -hx: U32, -lx: U32, w: Re.Whole(n, x, hx, lx)) -> Re.Ok(n, x):
  (a, _) = w
  a

def kind(+n: Nu.Nums, +x: Nt.Wd, +hx: U32, -lx: U32, +m: Nu.Made(n), w: Re.Whole(n, x, hx, lx), +t: {Lk.Wd.is_tagged(x) == True{} : Bool}) -> {U32.shrn(hx, 7n) == Lk.Wd.kind(n, x) : U32}:
  (+k, r) = w
  (eh, _) = r
  %Equal.sym(U32, hx, Re.Hi(n, x), eh) : {U32.shrn(_, 7n) == Lk.Wd.kind(n, x) : U32}
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Lk.hi(x, n, t)) : {U32.shrn(_, 7n) == Lk.Wd.kind(n, x) : U32}
  Tg.kind(Lk.Wd.kind(n, x), Lk.Wd.flags(x), Lk.few(x, n, m, k), Lk.seven(x, n, k))

def high(+n: Nu.Nums, +x: Nt.Wd, +hx: U32, -lx: U32, w: Re.Whole(n, x, hx, lx), +t: {Lk.Wd.is_tagged(x) == True{} : Bool}) -> {hx == Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)) : U32}:
  (_, r) = w
  (eh, _) = r
  Equal.trans(U32, hx, Re.Hi(n, x), Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), eh, Lk.hi(x, n, t))

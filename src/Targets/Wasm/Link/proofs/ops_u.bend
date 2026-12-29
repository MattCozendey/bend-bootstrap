# Link: the bit of one owner
# ==========================
#
# Op.share, Op.keep, Op.own and Op.fresh read and set bit 38 of a word, which is bit 6 of its
# high half. For a value that bit is the bit u (Nt.Wd.u), and only a pointer or a flat array
# has it set.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./tag.bend as Tg
import ./look.bend as Lk
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./good.bend as Go
import ../../../../Shared/proofs/word.bend as W
import ./ops_tag.bend as Ot

# Numbers of the bit
# ------------------

# the bit u in the high half, alone; and the mask that keeps a word with u
def B64(u: Bool) -> U32:
  match u:
    case True{}:
      64
    case False{}:
      0

def KM(u: Bool) -> U32:
  match u:
    case True{}:
      4294967295
    case False{}:
      4294967231

def or.ones(x: U32) -> {U32.or(x, 4294967295) == 4294967295 : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, y => U32{y}, Word.or(32n, w, W.ones(32n)), W.ones(32n), Tg.ones.or(32n, w))

# Flags of a pointer
# ------------------

def owned.low(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 63) == Em.Wd.ptr.flags(d, m) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.and(Tg.Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 63) == Em.Wd.ptr.flags(d0, 16n+q) : U32}, q, h)

def owned.set(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.or(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 64) == Tg.Owned(True{}, Em.Wd.ptr.flags(d, m)) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.or(Tg.Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 64) == Tg.Owned(True{}, Em.Wd.ptr.flags(d0, 16n+q)) : U32}, q, h)

def owned.bit(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 64) == B64(u) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.and(Tg.Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 64) == B64(u0) : U32}, q, h)

def owned.keep(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.or(Tg.Owned(u, Em.Wd.ptr.flags(d, m)), 4294967231) == KM(u) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.or(Tg.Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 4294967231) == KM(u0) : U32}, q, h)

# Words
# -----

# a value has its whole word in its halves

def whole(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, v: {Nt.Wd.is_value(x) == True{} : Bool}, rx: Re.Is(n, x, hx, lx)) -> Re.Whole(n, x, hx, lx):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      rx
    case Nt.Wd.ctor{+k}:
      rx
    case Nt.Wd.odd{+k}:
      rx
    case Nt.Wd.lab{+k}:
      rx
    case Nt.Wd.rfl{}:
      rx
    case Nt.Wd.opq{}:
      rx
    case Nt.Wd.nil{}:
      rx
    case Nt.Wd.nat{+c}:
      rx
    case Nt.Wd.word{+c, +x0}:
      rx
    case Nt.Wd.u32{+x0}:
      rx
    case Nt.Wd.fun{+f0}:
      rx
    case Nt.Wd.exp{+f0}:
      rx
    case Nt.Wd.arr{+a, +s, +k, +u}:
      rx
    case Nt.Wd.none{}:
      K.ff(Re.Whole(n, Nt.Wd.none{}, hx, lx), v)
    case Nt.Wd.hdr{+c, +f0}:
      K.ff(Re.Whole(n, Nt.Wd.hdr{c, f0}, hx, lx), v)
    case Nt.Wd.fwd{+a}:
      K.ff(Re.Whole(n, Nt.Wd.fwd{a}, hx, lx), v)
    case Nt.Wd.adr{+a}:
      K.ff(Re.Whole(n, Nt.Wd.adr{a}, hx, lx), v)
    case Nt.Wd.num{+c}:
      K.ff(Re.Whole(n, Nt.Wd.num{c}, hx, lx), v)
    case Nt.Wd.slot{+a, +c}:
      K.ff(Re.Whole(n, Nt.Wd.slot{a, c}, hx, lx), v)
    case Nt.Wd.raw{+bs}:
      K.ff(Re.Whole(n, Nt.Wd.raw{bs}, hx, lx), v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff(Re.Whole(n, Nt.Wd.flat{ws, pg}, hx, lx), v)

def tagged(+x: Nt.Wd, v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {Lk.Wd.is_tagged(x) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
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
    case Nt.Wd.fun{+f0}:
      {==}
    case Nt.Wd.exp{+f0}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, +u}:
      {==}
    case Nt.Wd.none{}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.none{}) == True{} : Bool}, v)
    case Nt.Wd.hdr{+c, +f0}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.hdr{c, f0}) == True{} : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.fwd{a}) == True{} : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.adr{a}) == True{} : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.num{c}) == True{} : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.slot{a, c}) == True{} : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.raw{bs}) == True{} : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.flat{ws, pg}) == True{} : Bool}, v)

def tagged.u(+x: Nt.Wd, +b: Bool, v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {Lk.Wd.is_tagged(Nt.Wd.with_u(x, b)) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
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
    case Nt.Wd.fun{+f0}:
      {==}
    case Nt.Wd.exp{+f0}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, +u}:
      {==}
    case Nt.Wd.none{}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(Nt.Wd.none{}, b)) == True{} : Bool}, v)
    case Nt.Wd.hdr{+c, +f0}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(Nt.Wd.hdr{c, f0}, b)) == True{} : Bool}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(Nt.Wd.fwd{a}, b)) == True{} : Bool}, v)
    case Nt.Wd.adr{+a}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(Nt.Wd.adr{a}, b)) == True{} : Bool}, v)
    case Nt.Wd.num{+c}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(Nt.Wd.num{c}, b)) == True{} : Bool}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(Nt.Wd.slot{a, c}, b)) == True{} : Bool}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(Nt.Wd.raw{bs}, b)) == True{} : Bool}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(Nt.Wd.flat{ws, pg}, b)) == True{} : Bool}, v)

def room.value(+x: Nt.Wd, r: {Nt.Wd.has_room(x) == True{} : Bool}) -> {Nt.Wd.is_value(x) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      {==}
    case Nt.Wd.ctor{+k}:
      K.ff({Nt.Wd.is_value(Nt.Wd.ctor{k}) == True{} : Bool}, r)
    case Nt.Wd.odd{+k}:
      K.ff({Nt.Wd.is_value(Nt.Wd.odd{k}) == True{} : Bool}, r)
    case Nt.Wd.lab{+k}:
      K.ff({Nt.Wd.is_value(Nt.Wd.lab{k}) == True{} : Bool}, r)
    case Nt.Wd.rfl{}:
      K.ff({Nt.Wd.is_value(Nt.Wd.rfl{}) == True{} : Bool}, r)
    case Nt.Wd.opq{}:
      K.ff({Nt.Wd.is_value(Nt.Wd.opq{}) == True{} : Bool}, r)
    case Nt.Wd.nil{}:
      K.ff({Nt.Wd.is_value(Nt.Wd.nil{}) == True{} : Bool}, r)
    case Nt.Wd.nat{+c}:
      K.ff({Nt.Wd.is_value(Nt.Wd.nat{c}) == True{} : Bool}, r)
    case Nt.Wd.word{+c, +x0}:
      K.ff({Nt.Wd.is_value(Nt.Wd.word{c, x0}) == True{} : Bool}, r)
    case Nt.Wd.u32{+x0}:
      K.ff({Nt.Wd.is_value(Nt.Wd.u32{x0}) == True{} : Bool}, r)
    case Nt.Wd.fun{+f0}:
      K.ff({Nt.Wd.is_value(Nt.Wd.fun{f0}) == True{} : Bool}, r)
    case Nt.Wd.exp{+f0}:
      K.ff({Nt.Wd.is_value(Nt.Wd.exp{f0}) == True{} : Bool}, r)
    case Nt.Wd.arr{+a, +s, +k, +u}:
      {==}
    case Nt.Wd.none{}:
      K.ff({Nt.Wd.is_value(Nt.Wd.none{}) == True{} : Bool}, r)
    case Nt.Wd.hdr{+c, +f0}:
      K.ff({Nt.Wd.is_value(Nt.Wd.hdr{c, f0}) == True{} : Bool}, r)
    case Nt.Wd.fwd{+a}:
      K.ff({Nt.Wd.is_value(Nt.Wd.fwd{a}) == True{} : Bool}, r)
    case Nt.Wd.adr{+a}:
      K.ff({Nt.Wd.is_value(Nt.Wd.adr{a}) == True{} : Bool}, r)
    case Nt.Wd.num{+c}:
      K.ff({Nt.Wd.is_value(Nt.Wd.num{c}) == True{} : Bool}, r)
    case Nt.Wd.slot{+a, +c}:
      K.ff({Nt.Wd.is_value(Nt.Wd.slot{a, c}) == True{} : Bool}, r)
    case Nt.Wd.raw{+bs}:
      K.ff({Nt.Wd.is_value(Nt.Wd.raw{bs}) == True{} : Bool}, r)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Nt.Wd.is_value(Nt.Wd.flat{ws, pg}) == True{} : Bool}, r)

def kind.same(+x: Nt.Wd, +b: Bool, +n: Nu.Nums) -> {Lk.Wd.kind(n, Nt.Wd.with_u(x, b)) == Lk.Wd.kind(n, x) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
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
    case Nt.Wd.fun{+f0}:
      {==}
    case Nt.Wd.exp{+f0}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, +u}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+c, +f0}:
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
    case Nt.Wd.flat{+ws, +pg}:
      {==}

def same(+x: Nt.Wd) -> {Nt.Wd.with_u(x, Nt.Wd.u(x)) == x : Nt.Wd}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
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
    case Nt.Wd.fun{+f0}:
      {==}
    case Nt.Wd.exp{+f0}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, +u}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+c, +f0}:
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
    case Nt.Wd.flat{+ws, +pg}:
      {==}

def sound.same(+x: Nt.Wd, +b: Bool, +n: Nu.Nums, so: Re.Sound(n, x)) -> Re.Sound(n, Nt.Wd.with_u(x, b)):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      so
    case Nt.Wd.ctor{+k}:
      so
    case Nt.Wd.odd{+k}:
      so
    case Nt.Wd.lab{+k}:
      so
    case Nt.Wd.rfl{}:
      so
    case Nt.Wd.opq{}:
      so
    case Nt.Wd.nil{}:
      so
    case Nt.Wd.nat{+c}:
      so
    case Nt.Wd.word{+c, +x0}:
      so
    case Nt.Wd.u32{+x0}:
      so
    case Nt.Wd.fun{+f0}:
      so
    case Nt.Wd.exp{+f0}:
      so
    case Nt.Wd.arr{+a, +s, +k, +u}:
      so
    case Nt.Wd.none{}:
      so
    case Nt.Wd.hdr{+c, +f0}:
      so
    case Nt.Wd.fwd{+a}:
      so
    case Nt.Wd.adr{+a}:
      so
    case Nt.Wd.num{+c}:
      so
    case Nt.Wd.slot{+a, +c}:
      so
    case Nt.Wd.raw{+bs}:
      so
    case Nt.Wd.flat{+ws, +pg}:
      so

def arr.lw(+a: Nat, +s: Nat, +k: Nat, b: Bool, u: Bool, +n: Nu.Nums) -> {Re.Lw(n, Nt.Wd.arr{a, s, k, b}) == Re.Lw(n, Nt.Wd.arr{a, s, k, u}) : U32}:
  match b u:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def lw.same(+x: Nt.Wd, +b: Bool, +n: Nu.Nums) -> {Re.Lw(n, Nt.Wd.with_u(x, b)) == Re.Lw(n, x) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      Equal.trans(U32, Re.Lw(n, Nt.Wd.ptr{t, d, a, b}), Op.Al(a), Re.Lw(n, Nt.Wd.ptr{t, d, a, u}), Ot.cell.lo(t, d, a, b, n), Equal.sym(U32, Re.Lw(n, Nt.Wd.ptr{t, d, a, u}), Op.Al(a), Ot.cell.lo(t, d, a, u, n)))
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
    case Nt.Wd.fun{+f0}:
      {==}
    case Nt.Wd.exp{+f0}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, +u}:
      arr.lw(a, s, k, b, u, n)
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+c, +f0}:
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
    case Nt.Wd.flat{+ws, +pg}:
      {==}

def flags.low(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {U32.and(Lk.Wd.flags(x), 63) == Lk.Wd.flags(Nt.Wd.with_u(x, False{})) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      (_, hd) = o
      owned.low(u, d, Lk.Cell.count(t), Ot.cell.small(t, n, hd))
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
    case Nt.Wd.fun{+f0}:
      {==}
    case Nt.Wd.exp{+f0}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.none{}), 63) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.none{}, False{})) : U32}, v)
    case Nt.Wd.hdr{+c, +f0}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.hdr{c, f0}), 63) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.hdr{c, f0}, False{})) : U32}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.fwd{a}), 63) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.fwd{a}, False{})) : U32}, v)
    case Nt.Wd.adr{+a}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.adr{a}), 63) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.adr{a}, False{})) : U32}, v)
    case Nt.Wd.num{+c}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.num{c}), 63) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.num{c}, False{})) : U32}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.slot{a, c}), 63) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.slot{a, c}, False{})) : U32}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.raw{bs}), 63) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.raw{bs}, False{})) : U32}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.flat{ws, pg}), 63) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.flat{ws, pg}, False{})) : U32}, v)

def flags.set(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), r: {Nt.Wd.has_room(x) == True{} : Bool}) -> {U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      (_, hd) = o
      owned.set(u, d, Lk.Cell.count(t), Ot.cell.small(t, n, hd))
    case Nt.Wd.ctor{+k}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.ctor{k}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.ctor{k}, True{})) : U32}, r)
    case Nt.Wd.odd{+k}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.odd{k}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.odd{k}, True{})) : U32}, r)
    case Nt.Wd.lab{+k}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.lab{k}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.lab{k}, True{})) : U32}, r)
    case Nt.Wd.rfl{}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.rfl{}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.rfl{}, True{})) : U32}, r)
    case Nt.Wd.opq{}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.opq{}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.opq{}, True{})) : U32}, r)
    case Nt.Wd.nil{}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.nil{}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.nil{}, True{})) : U32}, r)
    case Nt.Wd.nat{+c}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.nat{c}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.nat{c}, True{})) : U32}, r)
    case Nt.Wd.word{+c, +x0}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.word{c, x0}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.word{c, x0}, True{})) : U32}, r)
    case Nt.Wd.u32{+x0}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.u32{x0}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.u32{x0}, True{})) : U32}, r)
    case Nt.Wd.fun{+f0}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.fun{f0}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.fun{f0}, True{})) : U32}, r)
    case Nt.Wd.exp{+f0}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.exp{f0}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.exp{f0}, True{})) : U32}, r)
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.none{}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.none{}, True{})) : U32}, r)
    case Nt.Wd.hdr{+c, +f0}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.hdr{c, f0}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.hdr{c, f0}, True{})) : U32}, r)
    case Nt.Wd.fwd{+a}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.fwd{a}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.fwd{a}, True{})) : U32}, r)
    case Nt.Wd.adr{+a}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.adr{a}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.adr{a}, True{})) : U32}, r)
    case Nt.Wd.num{+c}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.num{c}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.num{c}, True{})) : U32}, r)
    case Nt.Wd.slot{+a, +c}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.slot{a, c}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.slot{a, c}, True{})) : U32}, r)
    case Nt.Wd.raw{+bs}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.raw{bs}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.raw{bs}, True{})) : U32}, r)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.flat{ws, pg}), 64) == Lk.Wd.flags(Nt.Wd.with_u(Nt.Wd.flat{ws, pg}, True{})) : U32}, r)

def flags.bit(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {U32.and(Lk.Wd.flags(x), 64) == B64(Nt.Wd.u(x)) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      (_, hd) = o
      owned.bit(u, d, Lk.Cell.count(t), Ot.cell.small(t, n, hd))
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
    case Nt.Wd.fun{+f0}:
      {==}
    case Nt.Wd.exp{+f0}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.none{}), 64) == B64(Nt.Wd.u(Nt.Wd.none{})) : U32}, v)
    case Nt.Wd.hdr{+c, +f0}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.hdr{c, f0}), 64) == B64(Nt.Wd.u(Nt.Wd.hdr{c, f0})) : U32}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.fwd{a}), 64) == B64(Nt.Wd.u(Nt.Wd.fwd{a})) : U32}, v)
    case Nt.Wd.adr{+a}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.adr{a}), 64) == B64(Nt.Wd.u(Nt.Wd.adr{a})) : U32}, v)
    case Nt.Wd.num{+c}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.num{c}), 64) == B64(Nt.Wd.u(Nt.Wd.num{c})) : U32}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.slot{a, c}), 64) == B64(Nt.Wd.u(Nt.Wd.slot{a, c})) : U32}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.raw{bs}), 64) == B64(Nt.Wd.u(Nt.Wd.raw{bs})) : U32}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({U32.and(Lk.Wd.flags(Nt.Wd.flat{ws, pg}), 64) == B64(Nt.Wd.u(Nt.Wd.flat{ws, pg})) : U32}, v)

def flags.keep(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {U32.or(Lk.Wd.flags(x), 4294967231) == KM(Nt.Wd.u(x)) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      (_, hd) = o
      owned.keep(u, d, Lk.Cell.count(t), Ot.cell.small(t, n, hd))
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
    case Nt.Wd.fun{+f0}:
      {==}
    case Nt.Wd.exp{+f0}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.none{}), 4294967231) == KM(Nt.Wd.u(Nt.Wd.none{})) : U32}, v)
    case Nt.Wd.hdr{+c, +f0}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.hdr{c, f0}), 4294967231) == KM(Nt.Wd.u(Nt.Wd.hdr{c, f0})) : U32}, v)
    case Nt.Wd.fwd{+a}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.fwd{a}), 4294967231) == KM(Nt.Wd.u(Nt.Wd.fwd{a})) : U32}, v)
    case Nt.Wd.adr{+a}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.adr{a}), 4294967231) == KM(Nt.Wd.u(Nt.Wd.adr{a})) : U32}, v)
    case Nt.Wd.num{+c}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.num{c}), 4294967231) == KM(Nt.Wd.u(Nt.Wd.num{c})) : U32}, v)
    case Nt.Wd.slot{+a, +c}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.slot{a, c}), 4294967231) == KM(Nt.Wd.u(Nt.Wd.slot{a, c})) : U32}, v)
    case Nt.Wd.raw{+bs}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.raw{bs}), 4294967231) == KM(Nt.Wd.u(Nt.Wd.raw{bs})) : U32}, v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({U32.or(Lk.Wd.flags(Nt.Wd.flat{ws, pg}), 4294967231) == KM(Nt.Wd.u(Nt.Wd.flat{ws, pg})) : U32}, v)

# Halves
# ------

def hi.clear(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {U32.and(Re.Hi(n, x), 4294967231) == Re.Hi(n, Nt.Wd.with_u(x, False{})) : U32}:
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Lk.hi(x, n, tagged(x, v))) : {U32.and(_, 4294967231) == Re.Hi(n, Nt.Wd.with_u(x, False{})) : U32}
  %Equal.sym(U32, U32.and(Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), 4294967231), Em.Hi(Lk.Wd.kind(n, x), U32.and(Lk.Wd.flags(x), 63)), Tg.no_u(Lk.Wd.kind(n, x), Lk.Wd.flags(x), Lk.few(x, n, m, o), Lk.seven(x, n, o))) : {_ == Re.Hi(n, Nt.Wd.with_u(x, False{})) : U32}
  %Equal.sym(U32, U32.and(Lk.Wd.flags(x), 63), Lk.Wd.flags(Nt.Wd.with_u(x, False{})), flags.low(x, n, o, v)) : {Em.Hi(Lk.Wd.kind(n, x), _) == Re.Hi(n, Nt.Wd.with_u(x, False{})) : U32}
  %kind.same(x, False{}, n) : {Em.Hi(_, Lk.Wd.flags(Nt.Wd.with_u(x, False{}))) == Re.Hi(n, Nt.Wd.with_u(x, False{})) : U32}
  Equal.sym(U32, Re.Hi(n, Nt.Wd.with_u(x, False{})), Em.Hi(Lk.Wd.kind(n, Nt.Wd.with_u(x, False{})), Lk.Wd.flags(Nt.Wd.with_u(x, False{}))), Lk.hi(Nt.Wd.with_u(x, False{}), n, tagged.u(x, False{}, v)))

def hi.set(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +r: {Nt.Wd.has_room(x) == True{} : Bool}) -> {U32.or(Re.Hi(n, x), 64) == Re.Hi(n, Nt.Wd.with_u(x, True{})) : U32}:
  +v = room.value(x, r)
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Lk.hi(x, n, tagged(x, v))) : {U32.or(_, 64) == Re.Hi(n, Nt.Wd.with_u(x, True{})) : U32}
  %Equal.sym(U32, U32.or(Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), 64), Em.Hi(Lk.Wd.kind(n, x), U32.or(Lk.Wd.flags(x), 64)), Tg.or(Lk.Wd.kind(n, x), Lk.Wd.flags(x), 64, Lk.few(x, n, m, o), Lk.seven(x, n, o), {==})) : {_ == Re.Hi(n, Nt.Wd.with_u(x, True{})) : U32}
  %Equal.sym(U32, U32.or(Lk.Wd.flags(x), 64), Lk.Wd.flags(Nt.Wd.with_u(x, True{})), flags.set(x, n, o, r)) : {Em.Hi(Lk.Wd.kind(n, x), _) == Re.Hi(n, Nt.Wd.with_u(x, True{})) : U32}
  %kind.same(x, True{}, n) : {Em.Hi(_, Lk.Wd.flags(Nt.Wd.with_u(x, True{}))) == Re.Hi(n, Nt.Wd.with_u(x, True{})) : U32}
  Equal.sym(U32, Re.Hi(n, Nt.Wd.with_u(x, True{})), Em.Hi(Lk.Wd.kind(n, Nt.Wd.with_u(x, True{})), Lk.Wd.flags(Nt.Wd.with_u(x, True{}))), Lk.hi(Nt.Wd.with_u(x, True{}), n, tagged.u(x, True{}, v)))

def hi.bit(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {U32.and(Re.Hi(n, x), 64) == B64(Nt.Wd.u(x)) : U32}:
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Lk.hi(x, n, tagged(x, v))) : {U32.and(_, 64) == B64(Nt.Wd.u(x)) : U32}
  %Equal.sym(U32, U32.and(Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), 64), U32.and(Lk.Wd.flags(x), 64), Tg.mask(Lk.Wd.kind(n, x), Lk.Wd.flags(x), 64, Lk.few(x, n, m, o), Lk.seven(x, n, o), {==})) : {_ == B64(Nt.Wd.u(x)) : U32}
  flags.bit(x, n, o, v)

def hi.keep(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {U32.or(Re.Hi(n, x), 4294967231) == KM(Nt.Wd.u(x)) : U32}:
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Lk.hi(x, n, tagged(x, v))) : {U32.or(_, 4294967231) == KM(Nt.Wd.u(x)) : U32}
  %Equal.sym(U32, U32.or(Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), 4294967231), U32.or(Lk.Wd.flags(x), 4294967231), Tg.orm(Lk.Wd.kind(n, x), Lk.Wd.flags(x), Lk.few(x, n, m, o), Lk.seven(x, n, o))) : {_ == KM(Nt.Wd.u(x)) : U32}
  flags.keep(x, n, o, v)

# with the bit b of a second word

def keep.hi(b: Bool, +x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {U32.and(Re.Hi(n, x), KM(b)) == Re.Hi(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), b))) : U32}:
  match b:
    case True{}:
      %Equal.sym(Bool, Bool.and(Nt.Wd.u(x), True{}), Nt.Wd.u(x), K.and.t(Nt.Wd.u(x))) : {U32.and(Re.Hi(n, x), 4294967295) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}
      %Equal.sym(Nt.Wd, Nt.Wd.with_u(x, Nt.Wd.u(x)), x, same(x)) : {U32.and(Re.Hi(n, x), 4294967295) == Re.Hi(n, _) : U32}
      H.u32.and.ones(Re.Hi(n, x))
    case False{}:
      %Equal.sym(Bool, Bool.and(Nt.Wd.u(x), False{}), False{}, K.and.f(Nt.Wd.u(x))) : {U32.and(Re.Hi(n, x), 4294967231) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}
      hi.clear(x, n, m, o, v)

def own.hi(b: Bool, +x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +r: {Nt.Wd.has_room(x) == True{} : Bool}) -> {U32.or(Re.Hi(n, x), B64(b)) == Re.Hi(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), b))) : U32}:
  match b:
    case True{}:
      %Equal.sym(Bool, Bool.or(Nt.Wd.u(x), True{}), True{}, K.or.t(Nt.Wd.u(x))) : {U32.or(Re.Hi(n, x), 64) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}
      hi.set(x, n, m, o, r)
    case False{}:
      %Equal.sym(Bool, Bool.or(Nt.Wd.u(x), False{}), Nt.Wd.u(x), K.or.f(Nt.Wd.u(x))) : {U32.or(Re.Hi(n, x), 0) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}
      %Equal.sym(Nt.Wd, Nt.Wd.with_u(x, Nt.Wd.u(x)), x, same(x)) : {U32.or(Re.Hi(n, x), 0) == Re.Hi(n, _) : U32}
      H.u32.or.zero(Re.Hi(n, x))

# The code
# --------

def share.code(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U32.and(hx, 4294967231), U32.and(lx, 4294967295), st):
  Pc.frag(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.no_u{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.and(hx, 4294967231), U32.and(lx, 4294967295)}, st}, h, l, r, {==}, {==})

def fresh.code(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, U32.or(hx, 64), U32.or(lx, 0), st):
  Pc.frag(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{64, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.or(hx, 64), U32.or(lx, 0)}, st}, h, l, r, {==}, {==})

def keep.code(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, U32.and(hx, U32.or(hy, 4294967231)), U32.and(lx, U32.or(ly, 4294967295)), st):
  Pc.frag(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.no_u{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, Con{Fg.El.w{U32.and(hx, U32.or(hy, 4294967231)), U32.and(lx, U32.or(ly, 4294967295))}, st}, h, l, r, {==}, {==})

def own.code(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, U32.or(hx, U32.and(hy, 64)), U32.or(lx, U32.and(ly, 0)), st):
  Pc.frag(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{64, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, Con{Fg.El.w{U32.or(hx, U32.and(hy, 64)), U32.or(lx, U32.and(ly, 0))}, st}, h, l, r, {==}, {==})

# The operations
# --------------

def share.of(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +e: {Nt.Op.calc(Nt.Op.share{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, +c: {Nt.Wd.is_value(x) == True{} : Bool}, +v: {Nt.Wd.is_value(x) == True{} : Bool}, wh: Re.Whole(Pc.Pl.n(p), x, hx, lx)) -> Go.Good(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+o, +q) = wh
  +n = Pc.Pl.n(p)
  +e1 = {(%c : {Nt.Op.fit(_, Nt.Wd.with_u(x, False{})) == Some{w} : Maybe<&2, Nt.Wd>}; e) : {Some{Nt.Wd.with_u(x, False{})} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(Nt.Wd.with_u(x, False{}), w, e1, f) : {Nt.Wd.fit(Nt.Wd.with_u(x, False{})) == Some{Nt.Wd.with_u(x, False{})} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.with_u(x, False{}), w, e1,
    Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, st}, h, l, ps, Nt.Wd.with_u(x, False{}), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), q,
      Go.with(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}, h, l, ps, st, Nt.Wd.with_u(x, False{}), U32.and(Re.Hi(n, x), 4294967231), U32.and(Re.Lw(n, x), 4294967295), (fv, sound.same(x, False{}, n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), o))), hi.clear(x, n, m, o, v), Equal.trans(U32, U32.and(Re.Lw(n, x), 4294967295), Re.Lw(n, x), Re.Lw(n, Nt.Wd.with_u(x, False{})), H.u32.and.ones(Re.Lw(n, x)), Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, False{})), Re.Lw(n, x), lw.same(x, False{}, n))),
        share.code(p, ps, Re.Hi(n, x), Re.Lw(n, x), st, h, l, r))))

def share(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.share{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  +c = Re.fit.if(Nt.Wd.is_value(x), Nt.Wd.with_u(x, False{}), w, e)
  +v = {c : {Nt.Wd.is_value(x) == True{} : Bool}}
  share.of(x, y, p, ps, hx, lx, st, h, l, w, r, m, e, f, c, v, whole(x, Pc.Pl.n(p), hx, lx, v, rx))

def fresh.of(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +e: {Nt.Op.calc(Nt.Op.fresh{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, +c: {Nt.Wd.has_room(x) == True{} : Bool}, +v: {Nt.Wd.is_value(x) == True{} : Bool}, wh: Re.Whole(Pc.Pl.n(p), x, hx, lx)) -> Go.Good(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+o, +q) = wh
  +n = Pc.Pl.n(p)
  +e1 = {(%c : {Nt.Op.fit(_, Nt.Wd.with_u(x, True{})) == Some{w} : Maybe<&2, Nt.Wd>}; e) : {Some{Nt.Wd.with_u(x, True{})} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(Nt.Wd.with_u(x, True{}), w, e1, f) : {Nt.Wd.fit(Nt.Wd.with_u(x, True{})) == Some{Nt.Wd.with_u(x, True{})} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.with_u(x, True{}), w, e1,
    Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, st}, h, l, ps, Nt.Wd.with_u(x, True{}), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), q,
      Go.with(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}, h, l, ps, st, Nt.Wd.with_u(x, True{}), U32.or(Re.Hi(n, x), 64), U32.or(Re.Lw(n, x), 0), (fv, sound.same(x, True{}, n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), o))), hi.set(x, n, m, o, c), Equal.trans(U32, U32.or(Re.Lw(n, x), 0), Re.Lw(n, x), Re.Lw(n, Nt.Wd.with_u(x, True{})), H.u32.or.zero(Re.Lw(n, x)), Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, True{})), Re.Lw(n, x), lw.same(x, True{}, n))),
        fresh.code(p, ps, Re.Hi(n, x), Re.Lw(n, x), st, h, l, r))))

def fresh(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.fresh{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  +c = Re.fit.if(Nt.Wd.has_room(x), Nt.Wd.with_u(x, True{}), w, e)
  +v = {room.value(x, c) : {Nt.Wd.is_value(x) == True{} : Bool}}
  fresh.of(x, y, p, ps, hx, lx, st, h, l, w, r, m, e, f, c, v, whole(x, Pc.Pl.n(p), hx, lx, v, rx))

def keep.of(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +e: {Nt.Op.calc(Nt.Op.keep{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, +c: {Bool.and(Nt.Wd.is_value(x), Nt.Wd.is_value(y)) == True{} : Bool}, +cx: {Nt.Wd.is_value(x) == True{} : Bool}, +vx: {Nt.Wd.is_value(x) == True{} : Bool}, +vy: {Nt.Wd.is_value(y) == True{} : Bool}, wx: Re.Whole(Pc.Pl.n(p), x, hx, lx), wy: Re.Whole(Pc.Pl.n(p), y, hy, ly)) -> Go.Good(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = wx
  (+oy, +qy) = wy
  +n = Pc.Pl.n(p)
  +e1 = {(%c : {Nt.Op.fit(_, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))) == Some{w} : Maybe<&2, Nt.Wd>}; e) : {Some{Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), w, e1, f) : {Nt.Wd.fit(Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))) == Some{Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), w, e1,
    Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x0, y0}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), qx,
      Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), st), hy, ly, Re.Hi(n, y), Re.Lw(n, y), qy,
        Go.with(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, y), Re.Lw(n, y)}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, st, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), U32.and(Re.Hi(n, x), U32.or(Re.Hi(n, y), 4294967231)), U32.and(Re.Lw(n, x), U32.or(Re.Lw(n, y), 4294967295)), (fv, sound.same(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)), n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), ox))), (%Equal.sym(U32, U32.or(Re.Hi(n, y), 4294967231), KM(Nt.Wd.u(y)), hi.keep(y, n, m, oy, vy)) : {U32.and(Re.Hi(n, x), _) == Re.Hi(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; keep.hi(Nt.Wd.u(y), x, n, m, ox, vx)), (%Equal.sym(U32, U32.or(Re.Lw(n, y), 4294967295), 4294967295, or.ones(Re.Lw(n, y))) : {U32.and(Re.Lw(n, x), _) == Re.Lw(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; Equal.trans(U32, U32.and(Re.Lw(n, x), 4294967295), Re.Lw(n, x), Re.Lw(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))), H.u32.and.ones(Re.Lw(n, x)), Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))), Re.Lw(n, x), lw.same(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)), n)))),
          keep.code(p, ps, Re.Hi(n, x), Re.Lw(n, x), Re.Hi(n, y), Re.Lw(n, y), st, h, l, r)))))

def keep(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.keep{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  +c = Re.fit.if(Bool.and(Nt.Wd.is_value(x), Nt.Wd.is_value(y)), Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), w, e)
  +cx = {K.and.l(Nt.Wd.is_value(x), Nt.Wd.is_value(y), c) : {Nt.Wd.is_value(x) == True{} : Bool}}
  +vy = {K.and.r(Nt.Wd.is_value(x), Nt.Wd.is_value(y), c) : {Nt.Wd.is_value(y) == True{} : Bool}}
  +vx = {cx : {Nt.Wd.is_value(x) == True{} : Bool}}
  keep.of(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, e, f, c, cx, vx, vy, whole(x, Pc.Pl.n(p), hx, lx, vx, rx), whole(y, Pc.Pl.n(p), hy, ly, vy, ry))

def own.of(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +e: {Nt.Op.calc(Nt.Op.own{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, +c: {Bool.and(Nt.Wd.has_room(x), Nt.Wd.is_value(y)) == True{} : Bool}, +cx: {Nt.Wd.has_room(x) == True{} : Bool}, +vx: {Nt.Wd.is_value(x) == True{} : Bool}, +vy: {Nt.Wd.is_value(y) == True{} : Bool}, wx: Re.Whole(Pc.Pl.n(p), x, hx, lx), wy: Re.Whole(Pc.Pl.n(p), y, hy, ly)) -> Go.Good(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = wx
  (+oy, +qy) = wy
  +n = Pc.Pl.n(p)
  +e1 = {(%c : {Nt.Op.fit(_, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))) == Some{w} : Maybe<&2, Nt.Wd>}; e) : {Some{Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), w, e1, f) : {Nt.Wd.fit(Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))) == Some{Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), w, e1,
    Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x0, y0}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), qx,
      Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), st), hy, ly, Re.Hi(n, y), Re.Lw(n, y), qy,
        Go.with(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, y), Re.Lw(n, y)}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, st, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), U32.or(Re.Hi(n, x), U32.and(Re.Hi(n, y), 64)), U32.or(Re.Lw(n, x), U32.and(Re.Lw(n, y), 0)), (fv, sound.same(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)), n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), ox))), (%Equal.sym(U32, U32.and(Re.Hi(n, y), 64), B64(Nt.Wd.u(y)), hi.bit(y, n, m, oy, vy)) : {U32.or(Re.Hi(n, x), _) == Re.Hi(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; own.hi(Nt.Wd.u(y), x, n, m, ox, cx)), (%Equal.sym(U32, U32.and(Re.Lw(n, y), 0), 0, H.u32.and.zero(Re.Lw(n, y))) : {U32.or(Re.Lw(n, x), _) == Re.Lw(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; Equal.trans(U32, U32.or(Re.Lw(n, x), 0), Re.Lw(n, x), Re.Lw(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))), H.u32.or.zero(Re.Lw(n, x)), Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))), Re.Lw(n, x), lw.same(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)), n)))),
          own.code(p, ps, Re.Hi(n, x), Re.Lw(n, x), Re.Hi(n, y), Re.Lw(n, y), st, h, l, r)))))

def own(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.own{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  +c = Re.fit.if(Bool.and(Nt.Wd.has_room(x), Nt.Wd.is_value(y)), Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), w, e)
  +cx = {K.and.l(Nt.Wd.has_room(x), Nt.Wd.is_value(y), c) : {Nt.Wd.has_room(x) == True{} : Bool}}
  +vy = {K.and.r(Nt.Wd.has_room(x), Nt.Wd.is_value(y), c) : {Nt.Wd.is_value(y) == True{} : Bool}}
  +vx = {room.value(x, cx) : {Nt.Wd.is_value(x) == True{} : Bool}}
  own.of(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, e, f, c, cx, vx, vy, whole(x, Pc.Pl.n(p), hx, lx, vx, rx), whole(y, Pc.Pl.n(p), hy, ly, vy, ry))


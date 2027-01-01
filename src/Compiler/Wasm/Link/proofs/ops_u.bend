# Link: the bit of one owner
# ==========================
#
# Op.share, Op.keep, Op.own and Op.fresh read and set bit 38 of a word, which is bit 6 of its
# high half. For a value that bit is the bit u (Nt.Wd.u), and only a pointer or a flat array
# has it set.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Native/impl.bend as Nt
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
    case Nt.Wd.ptr{_, _, _, _}:
      rx
    case Nt.Wd.ctor{_}:
      rx
    case Nt.Wd.odd{_}:
      rx
    case Nt.Wd.lab{_}:
      rx
    case Nt.Wd.rfl{}:
      rx
    case Nt.Wd.opq{}:
      rx
    case Nt.Wd.nil{}:
      rx
    case Nt.Wd.nat{_}:
      rx
    case Nt.Wd.word{_, _}:
      rx
    case Nt.Wd.u32{_}:
      rx
    case Nt.Wd.fun{_}:
      rx
    case Nt.Wd.exp{_}:
      rx
    case Nt.Wd.arr{_, _, _, _}:
      rx
    case Nt.Wd.none{}:
      K.ff(Re.Whole(n, x, hx, lx), v)
    case Nt.Wd.hdr{_, _}:
      K.ff(Re.Whole(n, x, hx, lx), v)
    case Nt.Wd.fwd{_}:
      K.ff(Re.Whole(n, x, hx, lx), v)
    case Nt.Wd.adr{_}:
      K.ff(Re.Whole(n, x, hx, lx), v)
    case Nt.Wd.num{_}:
      K.ff(Re.Whole(n, x, hx, lx), v)
    case Nt.Wd.slot{_, _}:
      K.ff(Re.Whole(n, x, hx, lx), v)
    case Nt.Wd.raw{_}:
      K.ff(Re.Whole(n, x, hx, lx), v)
    case Nt.Wd.flat{_, _}:
      K.ff(Re.Whole(n, x, hx, lx), v)

def tagged(+x: Nt.Wd, v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {Lk.Wd.is_tagged(x) == True{} : Bool}:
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
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{}:
      K.ff({Lk.Wd.is_tagged(x) == True{} : Bool}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({Lk.Wd.is_tagged(x) == True{} : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({Lk.Wd.is_tagged(x) == True{} : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({Lk.Wd.is_tagged(x) == True{} : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({Lk.Wd.is_tagged(x) == True{} : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({Lk.Wd.is_tagged(x) == True{} : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({Lk.Wd.is_tagged(x) == True{} : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({Lk.Wd.is_tagged(x) == True{} : Bool}, v)

def tagged.u(+x: Nt.Wd, +b: Bool, v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {Lk.Wd.is_tagged(Nt.Wd.with_u(x, b)) == True{} : Bool}:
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
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(x, b)) == True{} : Bool}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(x, b)) == True{} : Bool}, v)
    case Nt.Wd.fwd{_}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(x, b)) == True{} : Bool}, v)
    case Nt.Wd.adr{_}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(x, b)) == True{} : Bool}, v)
    case Nt.Wd.num{_}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(x, b)) == True{} : Bool}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(x, b)) == True{} : Bool}, v)
    case Nt.Wd.raw{_}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(x, b)) == True{} : Bool}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({Lk.Wd.is_tagged(Nt.Wd.with_u(x, b)) == True{} : Bool}, v)

def room.value(+x: Nt.Wd, r: {Nt.Wd.has_room(x) == True{} : Bool}) -> {Nt.Wd.is_value(x) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.odd{_}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.lab{_}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.rfl{}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.opq{}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.nil{}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.nat{_}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.word{_, _}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.u32{_}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.fun{_}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.exp{_}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.hdr{_, _}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.fwd{_}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.adr{_}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.num{_}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.slot{_, _}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.raw{_}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)
    case Nt.Wd.flat{_, _}:
      K.ff({Nt.Wd.is_value(x) == True{} : Bool}, r)

def kind.same(+x: Nt.Wd, +b: Bool, +n: Nu.Nums) -> {Lk.Wd.kind(n, Nt.Wd.with_u(x, b)) == Lk.Wd.kind(n, x) : U32}:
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
    case Nt.Wd.arr{_, _, _, _}:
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

def same(+x: Nt.Wd) -> {Nt.Wd.with_u(x, Nt.Wd.u(x)) == x : Nt.Wd}:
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
    case Nt.Wd.arr{_, _, _, _}:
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

def sound.same(+x: Nt.Wd, +b: Bool, +n: Nu.Nums, so: Re.Sound(n, x)) -> Re.Sound(n, Nt.Wd.with_u(x, b)):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      so
    case Nt.Wd.ctor{_}:
      so
    case Nt.Wd.odd{_}:
      so
    case Nt.Wd.lab{_}:
      so
    case Nt.Wd.rfl{}:
      so
    case Nt.Wd.opq{}:
      so
    case Nt.Wd.nil{}:
      so
    case Nt.Wd.nat{_}:
      so
    case Nt.Wd.word{_, _}:
      so
    case Nt.Wd.u32{_}:
      so
    case Nt.Wd.fun{_}:
      so
    case Nt.Wd.exp{_}:
      so
    case Nt.Wd.arr{_, _, _, _}:
      so
    case Nt.Wd.none{}:
      so
    case Nt.Wd.hdr{_, _}:
      so
    case Nt.Wd.fwd{_}:
      so
    case Nt.Wd.adr{_}:
      so
    case Nt.Wd.num{_}:
      so
    case Nt.Wd.slot{_, _}:
      so
    case Nt.Wd.raw{_}:
      so
    case Nt.Wd.flat{_, _}:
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
      Equal.trans(U32, Re.Lw(n, Nt.Wd.ptr{t, d, a, b}), Op.Al(a), Re.Lw(n, x), Ot.cell.lo(t, d, a, b, n), Equal.sym(U32, Re.Lw(n, x), Op.Al(a), Ot.cell.lo(t, d, a, u, n)))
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
    case Nt.Wd.arr{+a, +s, +k, +u}:
      arr.lw(a, s, k, b, u, n)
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

def flags.low(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {U32.and(Lk.Wd.flags(x), 63) == Lk.Wd.flags(Nt.Wd.with_u(x, False{})) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, _, +u}:
      (_, hd) = o
      owned.low(u, d, Lk.Cell.count(t), Ot.cell.small(t, n, hd))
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
    case Nt.Wd.arr{_, _, _, False{}}:
      {==}
    case Nt.Wd.arr{_, _, _, True{}}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == Lk.Wd.flags(Nt.Wd.with_u(x, False{})) : U32}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == Lk.Wd.flags(Nt.Wd.with_u(x, False{})) : U32}, v)
    case Nt.Wd.fwd{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == Lk.Wd.flags(Nt.Wd.with_u(x, False{})) : U32}, v)
    case Nt.Wd.adr{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == Lk.Wd.flags(Nt.Wd.with_u(x, False{})) : U32}, v)
    case Nt.Wd.num{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == Lk.Wd.flags(Nt.Wd.with_u(x, False{})) : U32}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == Lk.Wd.flags(Nt.Wd.with_u(x, False{})) : U32}, v)
    case Nt.Wd.raw{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == Lk.Wd.flags(Nt.Wd.with_u(x, False{})) : U32}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == Lk.Wd.flags(Nt.Wd.with_u(x, False{})) : U32}, v)

def flags.set(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), r: {Nt.Wd.has_room(x) == True{} : Bool}) -> {U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, _, +u}:
      (_, hd) = o
      owned.set(u, d, Lk.Cell.count(t), Ot.cell.small(t, n, hd))
    case Nt.Wd.ctor{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.odd{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.lab{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.rfl{}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.opq{}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.nil{}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.nat{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.word{_, _}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.u32{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.fun{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.exp{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.arr{_, _, _, False{}}:
      {==}
    case Nt.Wd.arr{_, _, _, True{}}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.hdr{_, _}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.fwd{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.adr{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.num{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.slot{_, _}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.raw{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == Lk.Wd.flags(Nt.Wd.with_u(x, True{})) : U32}, r)

def flags.bit(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {U32.and(Lk.Wd.flags(x), 64) == B64(Nt.Wd.u(x)) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, _, +u}:
      (_, hd) = o
      owned.bit(u, d, Lk.Cell.count(t), Ot.cell.small(t, n, hd))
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
    case Nt.Wd.arr{_, _, _, False{}}:
      {==}
    case Nt.Wd.arr{_, _, _, True{}}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.and(Lk.Wd.flags(x), 64) == B64(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({U32.and(Lk.Wd.flags(x), 64) == B64(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.fwd{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 64) == B64(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.adr{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 64) == B64(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.num{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 64) == B64(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({U32.and(Lk.Wd.flags(x), 64) == B64(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.raw{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 64) == B64(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.and(Lk.Wd.flags(x), 64) == B64(Nt.Wd.u(x)) : U32}, v)

def flags.keep(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), v: {Nt.Wd.is_value(x) == True{} : Bool}) -> {U32.or(Lk.Wd.flags(x), 4294967231) == KM(Nt.Wd.u(x)) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, _, +u}:
      (_, hd) = o
      owned.keep(u, d, Lk.Cell.count(t), Ot.cell.small(t, n, hd))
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
    case Nt.Wd.arr{_, _, _, False{}}:
      {==}
    case Nt.Wd.arr{_, _, _, True{}}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.or(Lk.Wd.flags(x), 4294967231) == KM(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({U32.or(Lk.Wd.flags(x), 4294967231) == KM(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.fwd{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 4294967231) == KM(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.adr{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 4294967231) == KM(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.num{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 4294967231) == KM(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({U32.or(Lk.Wd.flags(x), 4294967231) == KM(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.raw{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 4294967231) == KM(Nt.Wd.u(x)) : U32}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.or(Lk.Wd.flags(x), 4294967231) == KM(Nt.Wd.u(x)) : U32}, v)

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
      %Equal.sym(Bool, Bool.and(Nt.Wd.u(x), b), Nt.Wd.u(x), K.and.t(Nt.Wd.u(x))) : {U32.and(Re.Hi(n, x), 4294967295) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}
      %Equal.sym(Nt.Wd, Nt.Wd.with_u(x, Nt.Wd.u(x)), x, same(x)) : {U32.and(Re.Hi(n, x), 4294967295) == Re.Hi(n, _) : U32}
      H.u32.and.ones(Re.Hi(n, x))
    case False{}:
      %Equal.sym(Bool, Bool.and(Nt.Wd.u(x), b), b, K.and.f(Nt.Wd.u(x))) : {U32.and(Re.Hi(n, x), 4294967231) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}
      hi.clear(x, n, m, o, v)

def own.hi(b: Bool, +x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +r: {Nt.Wd.has_room(x) == True{} : Bool}) -> {U32.or(Re.Hi(n, x), B64(b)) == Re.Hi(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), b))) : U32}:
  match b:
    case True{}:
      %Equal.sym(Bool, Bool.or(Nt.Wd.u(x), b), b, K.or.t(Nt.Wd.u(x))) : {U32.or(Re.Hi(n, x), 64) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}
      hi.set(x, n, m, o, r)
    case False{}:
      %Equal.sym(Bool, Bool.or(Nt.Wd.u(x), b), Nt.Wd.u(x), K.or.f(Nt.Wd.u(x))) : {U32.or(Re.Hi(n, x), 0) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}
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

def share.of(+x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +f: {Nt.Wd.fit(Nt.Wd.with_u(x, False{})) == Some{Nt.Wd.with_u(x, False{})} : Maybe<&2, Nt.Wd>}, +v: {Nt.Wd.is_value(x) == True{} : Bool}, wh: Re.Whole(Pc.Pl.n(p), x, hx, lx)) -> Go.Good(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Nt.Wd.with_u(x, False{}), st):
  (+o, +q) = wh
  +n = Pc.Pl.n(p)
    Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, st}, h, l, ps, Nt.Wd.with_u(x, False{}), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), q,
      Go.with(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}, h, l, ps, st, Nt.Wd.with_u(x, False{}), U32.and(Re.Hi(n, x), 4294967231), U32.and(Re.Lw(n, x), 4294967295), (f, sound.same(x, False{}, n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), o))), hi.clear(x, n, m, o, v), Equal.trans(U32, U32.and(Re.Lw(n, x), 4294967295), Re.Lw(n, x), Re.Lw(n, Nt.Wd.with_u(x, False{})), H.u32.and.ones(Re.Lw(n, x)), Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, False{})), Re.Lw(n, x), lw.same(x, False{}, n))),
        share.code(p, ps, Re.Hi(n, x), Re.Lw(n, x), st, h, l, r)))


def fresh.of(+x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +f: {Nt.Wd.fit(Nt.Wd.with_u(x, True{})) == Some{Nt.Wd.with_u(x, True{})} : Maybe<&2, Nt.Wd>}, +c: {Nt.Wd.has_room(x) == True{} : Bool}, wh: Re.Whole(Pc.Pl.n(p), x, hx, lx)) -> Go.Good(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Nt.Wd.with_u(x, True{}), st):
  (+o, +q) = wh
  +n = Pc.Pl.n(p)
    Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, st}, h, l, ps, Nt.Wd.with_u(x, True{}), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), q,
      Go.with(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}, h, l, ps, st, Nt.Wd.with_u(x, True{}), U32.or(Re.Hi(n, x), 64), U32.or(Re.Lw(n, x), 0), (f, sound.same(x, True{}, n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), o))), hi.set(x, n, m, o, c), Equal.trans(U32, U32.or(Re.Lw(n, x), 0), Re.Lw(n, x), Re.Lw(n, Nt.Wd.with_u(x, True{})), H.u32.or.zero(Re.Lw(n, x)), Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, True{})), Re.Lw(n, x), lw.same(x, True{}, n))),
        fresh.code(p, ps, Re.Hi(n, x), Re.Lw(n, x), st, h, l, r)))


def keep.of(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +f: {Nt.Wd.fit(Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))) == Some{Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))} : Maybe<&2, Nt.Wd>}, +vx: {Nt.Wd.is_value(x) == True{} : Bool}, +vy: {Nt.Wd.is_value(y) == True{} : Bool}, wx: Re.Whole(Pc.Pl.n(p), x, hx, lx), wy: Re.Whole(Pc.Pl.n(p), y, hy, ly)) -> Go.Good(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), st):
  (+ox, +qx) = wx
  (+oy, +qy) = wy
  +n = Pc.Pl.n(p)
    Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x0, y0}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), qx,
      Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), st), hy, ly, Re.Hi(n, y), Re.Lw(n, y), qy,
        Go.with(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, y), Re.Lw(n, y)}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, st, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), U32.and(Re.Hi(n, x), U32.or(Re.Hi(n, y), 4294967231)), U32.and(Re.Lw(n, x), U32.or(Re.Lw(n, y), 4294967295)), (f, sound.same(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)), n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), ox))), (%Equal.sym(U32, U32.or(Re.Hi(n, y), 4294967231), KM(Nt.Wd.u(y)), hi.keep(y, n, m, oy, vy)) : {U32.and(Re.Hi(n, x), _) == Re.Hi(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; keep.hi(Nt.Wd.u(y), x, n, m, ox, vx)), (%Equal.sym(U32, U32.or(Re.Lw(n, y), 4294967295), 4294967295, or.ones(Re.Lw(n, y))) : {U32.and(Re.Lw(n, x), _) == Re.Lw(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; Equal.trans(U32, U32.and(Re.Lw(n, x), 4294967295), Re.Lw(n, x), Re.Lw(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))), H.u32.and.ones(Re.Lw(n, x)), Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))), Re.Lw(n, x), lw.same(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)), n)))),
          keep.code(p, ps, Re.Hi(n, x), Re.Lw(n, x), Re.Hi(n, y), Re.Lw(n, y), st, h, l, r))))


def own.of(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +f: {Nt.Wd.fit(Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))) == Some{Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))} : Maybe<&2, Nt.Wd>}, +cx: {Nt.Wd.has_room(x) == True{} : Bool}, +vy: {Nt.Wd.is_value(y) == True{} : Bool}, wx: Re.Whole(Pc.Pl.n(p), x, hx, lx), wy: Re.Whole(Pc.Pl.n(p), y, hy, ly)) -> Go.Good(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), st):
  (+ox, +qx) = wx
  (+oy, +qy) = wy
  +n = Pc.Pl.n(p)
    Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x0, y0}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), qx,
      Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), st), hy, ly, Re.Hi(n, y), Re.Lw(n, y), qy,
        Go.with(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, y), Re.Lw(n, y)}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, st, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), U32.or(Re.Hi(n, x), U32.and(Re.Hi(n, y), 64)), U32.or(Re.Lw(n, x), U32.and(Re.Lw(n, y), 0)), (f, sound.same(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)), n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), ox))), (%Equal.sym(U32, U32.and(Re.Hi(n, y), 64), B64(Nt.Wd.u(y)), hi.bit(y, n, m, oy, vy)) : {U32.or(Re.Hi(n, x), _) == Re.Hi(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; own.hi(Nt.Wd.u(y), x, n, m, ox, cx)), (%Equal.sym(U32, U32.and(Re.Lw(n, y), 0), 0, H.u32.and.zero(Re.Lw(n, y))) : {U32.or(Re.Lw(n, x), _) == Re.Lw(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; Equal.trans(U32, U32.or(Re.Lw(n, x), 0), Re.Lw(n, x), Re.Lw(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))), H.u32.or.zero(Re.Lw(n, x)), Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))), Re.Lw(n, x), lw.same(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)), n)))),
          own.code(p, ps, Re.Hi(n, x), Re.Lw(n, x), Re.Hi(n, y), Re.Lw(n, y), st, h, l, r))))



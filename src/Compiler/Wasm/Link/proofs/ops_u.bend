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
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/logic.bend as Lo
import ../../../../Shared/shared.bend as Sha

# Numbers of the bit
# ------------------

# the bit u in the high half, alone; and the mask that keeps a word with u
def flags.with_u2(x: Nt.Wd) -> U32:
  Lk.Wd.flags(Nt.Wd.with_u(x, False{}))

def ff.Yes(-x: Nt.Wd, r: {False{} == True{} : Bool}) -> K.Yes(Nt.Wd.is_value(x)):
  K.ff(K.Yes(Nt.Wd.is_value(x)), r)

def flags.with_u(x: Nt.Wd) -> U32:
  Lk.Wd.flags(Nt.Wd.with_u(x, True{}))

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

# Flags of a pointer
# ------------------

def owned.low(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> {U32.and(Tg.Owned.flags(u, d, m), 63) == Em.Wd.ptr.flags(d, m) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.and(Tg.Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 63) == Em.Wd.ptr.flags(d0, 16n+q) : U32}, q, h)

def owned.set(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> {U32.or(Tg.Owned.flags(u, d, m), 64) == Tg.Owned(True{}, Em.Wd.ptr.flags(d, m)) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.or(Tg.Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 64) == Tg.Owned(True{}, Em.Wd.ptr.flags(d0, 16n+q)) : U32}, q, h)

def owned.bit(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> {U32.and(Tg.Owned.flags(u, d, m), 64) == B64(u) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.and(Tg.Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 64) == B64(u0) : U32}, q, h)

def owned.keep(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> {U32.or(Tg.Owned.flags(u, d, m), 4294967231) == KM(u) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.or(Tg.Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 4294967231) == KM(u0) : U32}, q, h)

# Words
# -----

# a value has its whole word in its halves

def whole(+x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, v: K.Yes(Nt.Wd.is_value(x)), rx: Re.Is(n, x, hx, lx)) -> Re.Whole(n, x, hx, lx):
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

def tagged(+x: Nt.Wd, v: K.Yes(Nt.Wd.is_value(x))) -> K.Yes(Lk.Wd.is_tagged(x)):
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
      K.ff(K.Yes(Lk.Wd.is_tagged(x)), v)
    case Nt.Wd.hdr{_, _}:
      K.ff(K.Yes(Lk.Wd.is_tagged(x)), v)
    case Nt.Wd.fwd{_}:
      K.ff(K.Yes(Lk.Wd.is_tagged(x)), v)
    case Nt.Wd.adr{_}:
      K.ff(K.Yes(Lk.Wd.is_tagged(x)), v)
    case Nt.Wd.num{_}:
      K.ff(K.Yes(Lk.Wd.is_tagged(x)), v)
    case Nt.Wd.slot{_, _}:
      K.ff(K.Yes(Lk.Wd.is_tagged(x)), v)
    case Nt.Wd.raw{_}:
      K.ff(K.Yes(Lk.Wd.is_tagged(x)), v)
    case Nt.Wd.flat{_, _}:
      K.ff(K.Yes(Lk.Wd.is_tagged(x)), v)

def tagged.u(+x: Nt.Wd, +b: Bool, v: K.Yes(Nt.Wd.is_value(x))) -> K.Yes(Lk.Wd.is_tagged(Nt.Wd.with_u(x, b))):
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
      K.ff(K.Yes(Lk.Wd.is_tagged(Nt.Wd.with_u(x, b))), v)
    case Nt.Wd.hdr{_, _}:
      K.ff(K.Yes(Lk.Wd.is_tagged(Nt.Wd.with_u(x, b))), v)
    case Nt.Wd.fwd{_}:
      K.ff(K.Yes(Lk.Wd.is_tagged(Nt.Wd.with_u(x, b))), v)
    case Nt.Wd.adr{_}:
      K.ff(K.Yes(Lk.Wd.is_tagged(Nt.Wd.with_u(x, b))), v)
    case Nt.Wd.num{_}:
      K.ff(K.Yes(Lk.Wd.is_tagged(Nt.Wd.with_u(x, b))), v)
    case Nt.Wd.slot{_, _}:
      K.ff(K.Yes(Lk.Wd.is_tagged(Nt.Wd.with_u(x, b))), v)
    case Nt.Wd.raw{_}:
      K.ff(K.Yes(Lk.Wd.is_tagged(Nt.Wd.with_u(x, b))), v)
    case Nt.Wd.flat{_, _}:
      K.ff(K.Yes(Lk.Wd.is_tagged(Nt.Wd.with_u(x, b))), v)

def room.value(+x: Nt.Wd, r: K.Yes(Nt.Wd.has_room(x))) -> K.Yes(Nt.Wd.is_value(x)):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      ff.Yes(x, r)
    case Nt.Wd.odd{_}:
      ff.Yes(x, r)
    case Nt.Wd.lab{_}:
      ff.Yes(x, r)
    case Nt.Wd.rfl{}:
      ff.Yes(x, r)
    case Nt.Wd.opq{}:
      ff.Yes(x, r)
    case Nt.Wd.nil{}:
      ff.Yes(x, r)
    case Nt.Wd.nat{_}:
      ff.Yes(x, r)
    case Nt.Wd.word{_, _}:
      ff.Yes(x, r)
    case Nt.Wd.u32{_}:
      ff.Yes(x, r)
    case Nt.Wd.fun{_}:
      ff.Yes(x, r)
    case Nt.Wd.exp{_}:
      ff.Yes(x, r)
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{}:
      ff.Yes(x, r)
    case Nt.Wd.hdr{_, _}:
      ff.Yes(x, r)
    case Nt.Wd.fwd{_}:
      ff.Yes(x, r)
    case Nt.Wd.adr{_}:
      ff.Yes(x, r)
    case Nt.Wd.num{_}:
      ff.Yes(x, r)
    case Nt.Wd.slot{_, _}:
      ff.Yes(x, r)
    case Nt.Wd.raw{_}:
      ff.Yes(x, r)
    case Nt.Wd.flat{_, _}:
      ff.Yes(x, r)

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

def lw.same(+x: Nt.Wd, +b: Bool, +n: Nu.Nums) -> {Re.Lw(n, Nt.Wd.with_u(x, b)) == Re.Lw(n, x) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      %Equal.sym(U32, Re.Lw(n, x), Op.Al(a), Ot.cell.lo(t, d, a, u, n)) : {Re.Lw(n, Nt.Wd.ptr{t, d, a, b}) == _ : U32}
      Ot.cell.lo(t, d, a, b, n)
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
      By.bool(b, b2 => {Re.Lw(n, Nt.Wd.arr{a, s, k, b2}) == Re.Lw(n, Nt.Wd.arr{a, s, k, u}) : U32}, By.bool(u, u2 => {Re.Lw(n, Nt.Wd.arr{a, s, k, True{}}) == Re.Lw(n, Nt.Wd.arr{a, s, k, u2}) : U32}, {==}, {==}), By.bool(u, u2 => {Re.Lw(n, Nt.Wd.arr{a, s, k, False{}}) == Re.Lw(n, Nt.Wd.arr{a, s, k, u2}) : U32}, {==}, {==}))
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

def flags.low(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), v: K.Yes(Nt.Wd.is_value(x))) -> {U32.and(Lk.Wd.flags(x), 63) == flags.with_u2(x) : U32}:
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
      K.ff({U32.and(Lk.Wd.flags(x), 63) == flags.with_u2(x) : U32}, v)
    case Nt.Wd.hdr{_, _}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == flags.with_u2(x) : U32}, v)
    case Nt.Wd.fwd{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == flags.with_u2(x) : U32}, v)
    case Nt.Wd.adr{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == flags.with_u2(x) : U32}, v)
    case Nt.Wd.num{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == flags.with_u2(x) : U32}, v)
    case Nt.Wd.slot{_, _}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == flags.with_u2(x) : U32}, v)
    case Nt.Wd.raw{_}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == flags.with_u2(x) : U32}, v)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.and(Lk.Wd.flags(x), 63) == flags.with_u2(x) : U32}, v)

def flags.set(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), r: K.Yes(Nt.Wd.has_room(x))) -> {U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}:
  match x:
    case Nt.Wd.ptr{+t, +d, _, +u}:
      (_, hd) = o
      owned.set(u, d, Lk.Cell.count(t), Ot.cell.small(t, n, hd))
    case Nt.Wd.ctor{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.odd{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.lab{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.rfl{}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.opq{}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.nil{}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.nat{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.word{_, _}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.u32{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.fun{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.exp{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.arr{_, _, _, False{}}:
      {==}
    case Nt.Wd.arr{_, _, _, True{}}:
      {==}
    case Nt.Wd.none{}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.hdr{_, _}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.fwd{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.adr{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.num{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.slot{_, _}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.raw{_}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)
    case Nt.Wd.flat{_, _}:
      K.ff({U32.or(Lk.Wd.flags(x), 64) == flags.with_u(x) : U32}, r)

def flags.bit(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), v: K.Yes(Nt.Wd.is_value(x))) -> {U32.and(Lk.Wd.flags(x), 64) == B64(Nt.Wd.u(x)) : U32}:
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

def flags.keep(+x: Nt.Wd, +n: Nu.Nums, o: Re.Ok(n, x), v: K.Yes(Nt.Wd.is_value(x))) -> {U32.or(Lk.Wd.flags(x), 4294967231) == KM(Nt.Wd.u(x)) : U32}:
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

def hi.clear(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +v: K.Yes(Nt.Wd.is_value(x))) -> {U32.and(Re.Hi(n, x), 4294967231) == Re.Hi(n, Nt.Wd.with_u(x, False{})) : U32}:
  +t1 = Nt.Wd.with_u(x, False{})
  %Equal.sym(U32, Re.Hi(n, x), Lk.hi.kind(n, x), Lk.hi(x, n, tagged(x, v))) : {U32.and(_, 4294967231) == Re.Hi(n, t1) : U32}
  %Equal.sym(U32, U32.and(Lk.hi.kind(n, x), 4294967231), Em.Hi(Lk.Wd.kind(n, x), U32.and(Lk.Wd.flags(x), 63)), Tg.no_u(Lk.Wd.kind(n, x), Lk.Wd.flags(x), Lk.few(x, n, m, o), Lk.seven(x, n, o))) : {_ == Re.Hi(n, t1) : U32}
  %Equal.sym(U32, U32.and(Lk.Wd.flags(x), 63), flags.with_u2(x), flags.low(x, n, o, v)) : {Em.Hi(Lk.Wd.kind(n, x), _) == Re.Hi(n, t1) : U32}
  %kind.same(x, False{}, n) : {Em.Hi(_, flags.with_u2(x)) == Re.Hi(n, t1) : U32}
  Equal.sym(U32, Re.Hi(n, t1), Em.Hi(Lk.Wd.kind(n, t1), flags.with_u2(x)), Lk.hi(t1, n, tagged.u(x, False{}, v)))

def hi.set(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), +r: K.Yes(Nt.Wd.has_room(x))) -> {U32.or(Re.Hi(n, x), 64) == Re.Hi(n, Nt.Wd.with_u(x, True{})) : U32}:
  +t1 = Nt.Wd.with_u(x, True{})
  +v = room.value(x, r)
  %Equal.sym(U32, Re.Hi(n, x), Lk.hi.kind(n, x), Lk.hi(x, n, tagged(x, v))) : {U32.or(_, 64) == Re.Hi(n, t1) : U32}
  %Equal.sym(U32, U32.or(Lk.hi.kind(n, x), 64), Em.Hi(Lk.Wd.kind(n, x), U32.or(Lk.Wd.flags(x), 64)), Lo.u32.or.assoc(U32.shl(U32.shl(U32.shl(U32.shl(U32.shl(U32.shl(U32.shl(Lk.Wd.kind(n, x)))))))), Lk.Wd.flags(x), 64)) : {_ == Re.Hi(n, t1) : U32}
  %Equal.sym(U32, U32.or(Lk.Wd.flags(x), 64), flags.with_u(x), flags.set(x, n, o, r)) : {Em.Hi(Lk.Wd.kind(n, x), _) == Re.Hi(n, t1) : U32}
  %kind.same(x, True{}, n) : {Em.Hi(_, flags.with_u(x)) == Re.Hi(n, t1) : U32}
  Equal.sym(U32, Re.Hi(n, t1), Em.Hi(Lk.Wd.kind(n, t1), flags.with_u(x)), Lk.hi(t1, n, tagged.u(x, True{}, v)))

# The operations
# --------------

def share.of(+x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +f: {Nt.Wd.fit(Nt.Wd.with_u(x, False{})) == Some{Nt.Wd.with_u(x, False{})} : Maybe<&2, Nt.Wd>}, +v: K.Yes(Nt.Wd.is_value(x)), wh: Re.Whole(Pc.Pl.n(p), x, hx, lx)) -> Go.Good(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Nt.Wd.with_u(x, False{}), st):
  (+o, q) = wh
  +n = Pc.Pl.n(p)
  Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, st}, h, l, ps, Nt.Wd.with_u(x, False{}), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), q,
    Go.with(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}, h, l, ps, st, Nt.Wd.with_u(x, False{}), U32.and(Re.Hi(n, x), 4294967231), U32.and(Re.Lw(n, x), 4294967295), (f, sound.same(x, False{}, n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), o))), hi.clear(x, n, m, o, v), (%Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, False{})), Re.Lw(n, x), lw.same(x, False{}, n)) : {U32.and(Re.Lw(n, x), 4294967295) == _ : U32}; H.u32.and.ones(Re.Lw(n, x))),
      Pc.frag(p, Em.Op.fin(Nt.Op.share{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.no_u{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}, h, l, Con{Fg.El.w{U32.and(Re.Hi(n, x), 4294967231), U32.and(Re.Lw(n, x), 4294967295)}, st}, h, l, r, {==}, {==})))

def fresh.of(+x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +f: {Nt.Wd.fit(Nt.Wd.with_u(x, True{})) == Some{Nt.Wd.with_u(x, True{})} : Maybe<&2, Nt.Wd>}, +c: K.Yes(Nt.Wd.has_room(x)), wh: Re.Whole(Pc.Pl.n(p), x, hx, lx)) -> Go.Good(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Nt.Wd.with_u(x, True{}), st):
  (+o, q) = wh
  +n = Pc.Pl.n(p)
  Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, st}, h, l, ps, Nt.Wd.with_u(x, True{}), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), q,
    Go.with(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}, h, l, ps, st, Nt.Wd.with_u(x, True{}), U32.or(Re.Hi(n, x), 64), U32.or(Re.Lw(n, x), 0), (f, sound.same(x, True{}, n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), o))), hi.set(x, n, m, o, c), (%Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, True{})), Re.Lw(n, x), lw.same(x, True{}, n)) : {U32.or(Re.Lw(n, x), 0) == _ : U32}; H.u32.or.zero(Re.Lw(n, x))),
      Pc.frag(p, Em.Op.fin(Nt.Op.fresh{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{64, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}, h, l, Con{Fg.El.w{U32.or(Re.Hi(n, x), 64), U32.or(Re.Lw(n, x), 0)}, st}, h, l, r, {==}, {==})))

def keep.of(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +f: {Nt.Wd.fit(Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))) == Some{Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))} : Maybe<&2, Nt.Wd>}, +vx: K.Yes(Nt.Wd.is_value(x)), +vy: K.Yes(Nt.Wd.is_value(y)), wx: Re.Whole(Pc.Pl.n(p), x, hx, lx), wy: Re.Whole(Pc.Pl.n(p), y, hy, ly)) -> Go.Good(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), st):
  (+ox, qx) = wx
  (+oy, qy) = wy
  +n = Pc.Pl.n(p)
  Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x0, y0}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), qx,
    Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), st), hy, ly, Re.Hi(n, y), Re.Lw(n, y), qy,
      Go.with(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, y), Re.Lw(n, y)}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, st, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y))), U32.and(Re.Hi(n, x), U32.or(Re.Hi(n, y), 4294967231)), U32.and(Re.Lw(n, x), U32.or(Re.Lw(n, y), 4294967295)), (f, sound.same(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)), n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), ox))), (%Equal.sym(U32, U32.or(Re.Hi(n, y), 4294967231), KM(Nt.Wd.u(y)), (%Equal.sym(U32, Re.Hi(n, y), Em.Hi(Lk.Wd.kind(n, y), Lk.Wd.flags(y)), Lk.hi(y, n, tagged(y, vy))) : {U32.or(_, 4294967231) == KM(Nt.Wd.u(y)) : U32}; %Equal.sym(U32, U32.or(Em.Hi(Lk.Wd.kind(n, y), Lk.Wd.flags(y)), 4294967231), U32.or(Lk.Wd.flags(y), 4294967231), Tg.both(Lk.Wd.kind(n, y), Lk.Wd.flags(y), x => y2 => {U32.or(Em.Hi(x, y2), 4294967231) == U32.or(y2, 4294967231) : U32}, Lk.few(y, n, m, oy), Lk.seven(y, n, oy), +a => +g => (%Equal.sym(U32, Em.Hi(Tg.Kd(a), Tg.Fl(g)), Tg.Tag(a, g), Tg.hi.tag(a, g)) : {U32.or(_, 4294967231) == U32.or(Tg.Fl(g), 4294967231) : U32}; (+m2 = {Sha.Word.low(7n, 25n, H.bits(4294967231)) : Word(7n)}; %Equal.sym(Word(32n), Word.or(32n, W.cat(7n, 25n, g, a), W.cat(7n, 25n, m2, W.ones(25n))), W.cat(7n, 25n, Word.or(7n, g, m2), Word.or(25n, a, W.ones(25n))), W.or.cat(7n, 25n, g, m2, a, W.ones(25n))) : {U32{_} == U32.or(Tg.Fl(g), 4294967231) : U32}; %Equal.sym(Word(25n), Word.or(25n, a, W.ones(25n)), W.ones(25n), Lo.or.ones(25n, a)) : {U32{W.cat(7n, 25n, Word.or(7n, g, m2), _)} == U32.or(Tg.Fl(g), 4294967231) : U32}; %Equal.sym(Word(32n), Word.or(32n, W.cat(7n, 25n, g, Word.zero(25n)), W.cat(7n, 25n, m2, W.ones(25n))), W.cat(7n, 25n, Word.or(7n, g, m2), Word.or(25n, Word.zero(25n), W.ones(25n))), W.or.cat(7n, 25n, g, m2, Word.zero(25n), W.ones(25n))) : {U32{W.cat(7n, 25n, Word.or(7n, g, m2), W.ones(25n))} == U32{_} : U32}; {==}) : {U32.or(Em.Hi(Tg.Kd(a), Tg.Fl(g)), 4294967231) == U32.or(Tg.Fl(g), 4294967231) : U32}))) : {_ == KM(Nt.Wd.u(y)) : U32}; flags.keep(y, n, oy, vy))) : {U32.and(Re.Hi(n, x), _) == Re.Hi(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; By.bool(Nt.Wd.u(y), b => {U32.and(Re.Hi(n, x), KM(b)) == Re.Hi(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), b))) : U32}, (%Equal.sym(Bool, Bool.and(Nt.Wd.u(x), True{}), Nt.Wd.u(x), K.and.t(Nt.Wd.u(x))) : {U32.and(Re.Hi(n, x), 4294967295) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}; %Equal.sym(Nt.Wd, Nt.Wd.with_u(x, Nt.Wd.u(x)), x, same(x)) : {U32.and(Re.Hi(n, x), 4294967295) == Re.Hi(n, _) : U32}; H.u32.and.ones(Re.Hi(n, x))), (%Equal.sym(Bool, Bool.and(Nt.Wd.u(x), False{}), False{}, K.and.f(Nt.Wd.u(x))) : {U32.and(Re.Hi(n, x), 4294967231) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}; hi.clear(x, n, m, ox, vx)))), (%Equal.sym(U32, U32.or(Re.Lw(n, y), 4294967295), 4294967295, {\{U32: +w => (%Lo.or.ones(32n, w) : {U32{Word.or(32n, w, W.ones(32n))} == U32{_} : U32}; {==}); \{}} : @x2: U32 -> {U32.or(x2, 4294967295) == 4294967295 : U32}}(Re.Lw(n, y))) : {U32.and(Re.Lw(n, x), _) == Re.Lw(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; (%Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)))), Re.Lw(n, x), lw.same(x, Bool.and(Nt.Wd.u(x), Nt.Wd.u(y)), n)) : {U32.and(Re.Lw(n, x), 4294967295) == _ : U32}; H.u32.and.ones(Re.Lw(n, x)))),
        Pc.frag(p, Em.Op.fin(Nt.Op.keep{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.mask{C.Mask.no_u{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{Re.Hi(n, y), Re.Lw(n, y)}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, Con{Fg.El.w{U32.and(Re.Hi(n, x), U32.or(Re.Hi(n, y), 4294967231)), U32.and(Re.Lw(n, x), U32.or(Re.Lw(n, y), 4294967295))}, st}, h, l, r, {==}, {==}))))

def own.of(+x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +f: {Nt.Wd.fit(Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))) == Some{Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))} : Maybe<&2, Nt.Wd>}, +cx: K.Yes(Nt.Wd.has_room(x)), +vy: K.Yes(Nt.Wd.is_value(y)), wx: Re.Whole(Pc.Pl.n(p), x, hx, lx), wy: Re.Whole(Pc.Pl.n(p), y, hy, ly)) -> Go.Good(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), st):
  (+ox, qx) = wx
  (+oy, qy) = wy
  +n = Pc.Pl.n(p)
  Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x0, y0}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), st), hx, lx, Re.Hi(n, x), Re.Lw(n, x), qx,
    Go.one(x0 => y0 => Go.Good(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x0, y0}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), st), hy, ly, Re.Hi(n, y), Re.Lw(n, y), qy,
      Go.with(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(n, y), Re.Lw(n, y)}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, ps, st, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y))), U32.or(Re.Hi(n, x), U32.and(Re.Hi(n, y), 64)), U32.or(Re.Lw(n, x), U32.and(Re.Lw(n, y), 0)), (f, sound.same(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)), n, K.p2.snd({Nt.Wd.fit(x) == Some{x} : Maybe<&2, Nt.Wd>}, Re.Sound(n, x), ox))), (%Equal.sym(U32, U32.and(Re.Hi(n, y), 64), B64(Nt.Wd.u(y)), (%Equal.sym(U32, Re.Hi(n, y), Em.Hi(Lk.Wd.kind(n, y), Lk.Wd.flags(y)), Lk.hi(y, n, tagged(y, vy))) : {U32.and(_, 64) == B64(Nt.Wd.u(y)) : U32}; %Equal.sym(U32, U32.and(Em.Hi(Lk.Wd.kind(n, y), Lk.Wd.flags(y)), 64), U32.and(Lk.Wd.flags(y), 64), Tg.mask(Lk.Wd.kind(n, y), Lk.Wd.flags(y), 64, Lk.few(y, n, m, oy), Lk.seven(y, n, oy), {==})) : {_ == B64(Nt.Wd.u(y)) : U32}; flags.bit(y, n, oy, vy))) : {U32.or(Re.Hi(n, x), _) == Re.Hi(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; By.bool(Nt.Wd.u(y), b => {U32.or(Re.Hi(n, x), B64(b)) == Re.Hi(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), b))) : U32}, (%Equal.sym(Bool, Bool.or(Nt.Wd.u(x), True{}), True{}, K.or.t(Nt.Wd.u(x))) : {U32.or(Re.Hi(n, x), 64) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}; hi.set(x, n, m, ox, cx)), (%Equal.sym(Bool, Bool.or(Nt.Wd.u(x), False{}), Nt.Wd.u(x), K.or.f(Nt.Wd.u(x))) : {U32.or(Re.Hi(n, x), 0) == Re.Hi(n, Nt.Wd.with_u(x, _)) : U32}; %Equal.sym(Nt.Wd, Nt.Wd.with_u(x, Nt.Wd.u(x)), x, same(x)) : {U32.or(Re.Hi(n, x), 0) == Re.Hi(n, _) : U32}; H.u32.or.zero(Re.Hi(n, x))))), (%Equal.sym(U32, U32.and(Re.Lw(n, y), 0), 0, H.u32.and.zero(Re.Lw(n, y))) : {U32.or(Re.Lw(n, x), _) == Re.Lw(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))) : U32}; (%Equal.sym(U32, Re.Lw(n, Nt.Wd.with_u(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)))), Re.Lw(n, x), lw.same(x, Bool.or(Nt.Wd.u(x), Nt.Wd.u(y)), n)) : {U32.or(Re.Lw(n, x), 0) == _ : U32}; H.u32.or.zero(Re.Lw(n, x)))),
        Pc.frag(p, Em.Op.fin(Nt.Op.own{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{64, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{Re.Hi(n, y), Re.Lw(n, y)}, Con{Fg.El.w{Re.Hi(n, x), Re.Lw(n, x)}, st}}, h, l, Con{Fg.El.w{U32.or(Re.Hi(n, x), U32.and(Re.Hi(n, y), 64)), U32.or(Re.Lw(n, x), U32.and(Re.Lw(n, y), 0))}, st}, h, l, r, {==}, {==}))))


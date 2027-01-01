# The program asks the host, and the host answers
# ===============================================
#
# For the laws of ./lanes_done_parts.bend. FACT move.of: when only the first words of control change, all that a program knows stays (Move of ./lanes_part_grow.bend). FACT put.none: an input for 0 bytes changes the count alone.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../shared/proofs/word.bend as Wo
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/buffers.bend as Bf
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/rest.bend as Hr
import ../../Machine/proofs/writes.bend as W
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/proofs/alone.bend as Al
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_boots.bend as B
import ./lanes_done_input.bend as Di
import ./lanes_done_parts.bend as Dp
import ./lanes_follow_same.bend as Fs
import ./lanes_mark_wake.bend as Wk
import ./lanes_now.bend as N
import ./lanes_part_grow.bend as Pg
import ./lanes_part_step.bend as Ps
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def Bs() -> Data:
  List<&2, Word(8n)>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The first words of control
# --------------------------

def move.size(+two: Nat, +ws: List<&2, Lo.Low>, +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, +lt: Yes(U32.is_lt(p, 65536)), +c34: S.Control.is(v, 34, p), +s1: {W.Size(v, 1) == Some{U32.mul(p, 16384)} : Mu()}, +s2: {W.Size(v, 2) == Some{q} : Mu()}, +o: Pg.One(two, v), +z: S.Control.is(v, 0, 0), +z2: S.Control.is(w, 0, 0), +fw: Wk.Few(ws),
  +o1: Fs.Off(ws, 1), +o34: Fs.Off(ws, 34), +o38: Fs.Off(ws, 38), +c5: S.Control.is(w, 5, 0), +h: Lo.Lows(ws, v, w)) -> Pg.Move(two, v, w):
  (_, +f) = o
  (Wk.puts(two, ws, v, w, p, q, Nm.fits.more(Nms.n30(), 2n, Sl.Slice.size(two), f), z, z2, (lt, s1), s2, fw, h),
    ((p, (p, (((lt, s1), (lt, Equal.trans(Mu(), W.Size(w, 1), W.Size(v, 1), Some{U32.mul(p, 16384)}, Lo.size(ws, v, w, 1, h), s1))), (Oi.u32.le_refl(p), Equal.trans(Mu(), Me.Read(w, 0, 34), Me.Read(v, 0, 34), Some{p}, Fs.lows.off(ws, v, w, 34, h, o34), c34))))),
      ((Lo.size(ws, v, w, 2, h), Fs.lows.off(ws, v, w, 38, h, o38)), (Fs.lows.off(ws, v, w, 1, h, o1), c5))))

def move.of(+two: Nat, +ws: List<&2, Lo.Low>, +v: Mm.Buffers, +w: Mm.Buffers, b: Dp.Both(v), +o: Pg.One(two, v), +z: S.Control.is(v, 0, 0), +z2: S.Control.is(w, 0, 0), +fw: Wk.Few(ws),
  +o1: Fs.Off(ws, 1), +o34: Fs.Off(ws, 34), +o38: Fs.Off(ws, 38), +c5: S.Control.is(w, 5, 0), +h: Lo.Lows(ws, v, w)) -> Pg.Move(two, v, w):
  ((+p, (+n, (+c, (+s, (+l, +e))))), (+q, (_, (_, +s2)))) = b
  move.size(two, ws, v, w, p, U32.mul(q, 16384), l, c, (%e : {W.Size(v, 1) == Some{_} : Mu()}; s), s2, o, z, z2, fw, o1, o34, o38, c5, h)

# No bytes are asked for
# ----------------------

def none.at(xs: Bs(), +cs: Mm.Buffers, +b: Mm.Buffer, +e: {Mm.Buffers.at(cs, 1) == Some{b} : MB()}, h: {Dp.Len(xs) == 0n : Nat}) -> {Di.New(cs, b, 0, xs) == cs : Mm.Buffers}:
  match xs h:
    case Nil{} _:
      Al.with.same(cs, 1, b, e)
    case Con{+x, +r} h0:
      K.ff({Di.New(cs, b, 0, Con{x, r}) == cs : Mm.Buffers}, Equal.cong(Nat, Bool, y => Nat.is_eq(y, 0n), 1n+Dp.Len(r), 0n, h0))

def has.none(+b: Mm.Buffer) -> Yes(Sv.Spirv.has(b, 0, 0)):
  +s = Mm.Buffer.size(b)
  %Equal.sym(Bool, U32.is_lt(s, 0), False{}, Wo.u32.lt.zero(s)) : Yes(Bool.not(_) && Bool.not(U32.is_lt(U32.mul(U32.sub(s, 0), 4), 0)))
  %Equal.sym(Bool, U32.is_lt(U32.mul(U32.sub(s, 0), 4), 0), False{}, Wo.u32.lt.zero(U32.mul(U32.sub(s, 0), 4))) : Yes(Bool.not(_))
  {==}

def nat.zero(n: Nat, h: {Nat.is_lt(0n, n) == False{} : Bool}) -> {n == 0n : Nat}:
  match n h:
    case 0n _:
      {==}
    case 1n+m h0:
      K.ft({1n+m == 0n : Nat}, h0)

def len.zero(+x: Bs(), +f: {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool}, +s: {U32.is_lt(0, U32.from_nat(Dp.Len(x))) == False{} : Bool}) -> {Dp.Len(x) == 0n : Nat}:
  nat.zero(Dp.Len(x), (%Di.fits.len(x, f) : {Nat.is_lt(0n, _) == False{} : Bool}; (%Na.lt.to(0, U32.from_nat(Dp.Len(x))) : {_ == False{} : Bool}; s)))

# an input is given: u has the status 1, and w is what the program finds
def asks(u: Mm.Buffers, x: Bs()) -> Mm.Buffers:
  Sv.Spirv.with_control(u, 4, U32.from_nat(Dp.Len(x)))

def put.long(+u: Mm.Buffers, +x: Bs(), +b: Mm.Buffer, +eb: {Mm.Buffers.at(asks(u, x), 1) == Some{b} : MB()}, +f: {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool}, +n: {Dp.Len(x) == 0n : Nat}, +s: {U32.is_lt(0, U32.from_nat(Dp.Len(x))) == False{} : Bool}) -> {Sv.Spirv.put(u, 0, 0, x) == Some{asks(u, x)} : MS()}:
  +cs = asks(u, x)
  +e = {Equal.cong(Nat, U32, y => U32.from_nat(y), Dp.Len(x), 0n, n) : {U32.from_nat(Dp.Len(x)) == 0 : U32}}
  Equal.trans(MS(), Sv.Spirv.put(u, 0, 0, x), Di.Puts(Mm.Buffers.at(cs, 1), cs, 0, x), Some{cs}, Di.put.long(u, 0, 0, x, s),
    Equal.trans(MS(), Di.Puts(Mm.Buffers.at(cs, 1), cs, 0, x), Some{Di.New(cs, b, 0, x)}, Some{cs}, Di.puts.to(cs, b, 0, x, eb, (%Equal.sym(U32, U32.from_nat(Dp.Len(x)), 0, e) : Yes(Sv.Spirv.has(b, 0, _)); has.none(b))),
      Equal.cong(Mm.Buffers, MS(), y => Some{y}, Di.New(cs, b, 0, x), cs, none.at(x, cs, b, eb, n))))

# FACT
def put.at(q: Bool, +u: Mm.Buffers, +x: Bs(), +b: Mm.Buffer, +eb: {Mm.Buffers.at(asks(u, x), 1) == Some{b} : MB()}, +f: {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool}, +s: {U32.is_lt(0, U32.from_nat(Dp.Len(x))) == q : Bool}) -> {Sv.Spirv.put(u, 0, 0, x) == Some{asks(u, x)} : MS()}:
  match q:
    case True{}:
      Di.put.short(u, 0, 0, x, s)
    case False{}:
      put.long(u, x, b, eb, f, len.zero(x, f, s), s)

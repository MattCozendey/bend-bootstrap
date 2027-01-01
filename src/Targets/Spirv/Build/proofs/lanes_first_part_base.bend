# What the turns of Turn.out behind a run need
# ============================================
#
# For First.law (./lanes_first_part_law.bend). Base: the words that a turn of Turn.out reads, its own variables excepted.
#
# LEMMA moves: Base holds behind what the host does between two turns.
# LEMMA puts: and behind a turn that writes a variable of a frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/block.bend as Lb
import ../../Link/proofs/buffers.bend as Bf
import ../../Link/proofs/state.bend as Ls
import ./lanes_boots.bend as B
import ./lanes_follow.bend as Fo
import ./lanes_first_part_kept.bend as Fk
import ./lanes_now.bend as N
import ./lanes_part_grow.bend as Pg
import ./lanes_part_step.bend as Ps
import ./lanes_scans.bend as Lsc
import ./lanes_state.bend as S
import ./lanes_ways.bend as Wy

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the first words of the memory
def Mem(+v: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, b => Hp.Ex(U32, c => Gc.And({Me.Read(v, 1, 0) == Some{a} : Mu()}, Gc.And({Me.Read(v, 1, 1) == Some{b} : Mu()}, {Me.Read(v, 1, 2) == Some{c} : Mu()})))))

def Base(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Pg.One(two, v), Gc.And(Gc.And(S.Control.is(v, 0, 0), {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}), Gc.And(Ps.Exact(v), Gc.And(B.Regs.there(v), Mem(v)))))

# The host
# --------

def count1(+v: Mm.Buffers, +w: Mm.Buffers, m: Pg.Memory(v, w)) -> Wy.Count.true(w, 34, 1):
  (_, (+q, ((_, (+l, +s)), (_, +c)))) = m
  (q, (c, (l, s)))

def count2(+v: Mm.Buffers, +w: Mm.Buffers, +h: Gc.And(Fo.Size.same(v, w, 2), Fo.Word.same(v, w, 38)), c: Wy.Count.true(v, 38, 2)) -> Wy.Count.true(w, 38, 2):
  (+p, (+r, (+l, +s))) = c
  (p, (Equal.trans(Mu(), Me.Read(w, 0, 38), Me.Read(v, 0, 38), Some{p}, Pg.same38(v, w, h), r), (l, Equal.trans(Mu(), W.Size(w, 2), W.Size(v, 2), Some{U32.mul(p, 16384)}, Pg.same2(v, w, h), s))))

def both.moves(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: Pg.Move(two, v, w), b: Ps.Exact(v)) -> Ps.Exact(w):
  (_, b2) = b
  (count1(v, w, Pg.memory(two, v, w, h)), count2(v, w, Pg.arrays(two, v, w, h), b2))

def count.same(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +b: U32, +e: {Mm.Buffers.at(u, b) == Mm.Buffers.at(v, b) : Maybe<&2, Mm.Buffer>}, +k: {Me.Read(u, 0, i) == Me.Read(v, 0, i) : Mu()}, c: Wy.Count.true(v, i, b)) -> Wy.Count.true(u, i, b):
  (+p, (+r, (+l, +s))) = c
  (p, (Equal.trans(Mu(), Me.Read(u, 0, i), Me.Read(v, 0, i), Some{p}, k, r), (l, Equal.trans(Mu(), W.Size(u, b), W.Size(v, b), Some{U32.mul(p, 16384)}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), d => W.Size.of(d), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), e), s))))

def exact.same(+v: Mm.Buffers, +u: Mm.Buffers, m: Ps.Mild(v, u), b: Ps.Exact(v)) -> Ps.Exact(u):
  ((+e1, +e2), (+a, +c)) = m
  (b1, b2) = b
  (count.same(v, u, 34, 1, e1, a, b1), count.same(v, u, 38, 2, e2, c, b2))

def regs.moves(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: Pg.Move(two, v, w), +s: Pg.One(two, v), r: B.Regs.there(v)) -> B.Regs.there(w):
  (+a, (+e, +n)) = r
  (a, (Fk.word(two, v, w, G.Reg.start(), a, h, s, {==}, {==}, e), n))

def mem.moves(+v: Mm.Buffers, +w: Mm.Buffers, +l: N.Longer(v, w, 1), m: Mem(v)) -> Mem(w):
  (+a, (+b, (+c, (+x, (+y, +z))))) = m
  (a, (b, (c, (Lsc.longer(1, v, w, l, 0, a, x), (Lsc.longer(1, v, w, l, 1, b, y), Lsc.longer(1, v, w, l, 2, c, z))))))

def code.moves(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: Pg.Move(two, v, w)) -> Lb.Same3(v, w):
  Pg.code(two, v, w, Pg.puts.of(two, v, w, h))

def code.read(+v: Mm.Buffers, +w: Mm.Buffers, +x: U32, +s: Lb.Same3(v, w), +r: {Me.Read(v, 3, 4) == Some{x} : Mu()}) -> {Me.Read(w, 3, 4) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(w, 3, 4), Me.Read(v, 3, 4), Some{x}, Lb.same3.read(v, w, 4, s), r)

# LEMMA
def moves(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: Pg.Move(two, v, w), x: Base(two, v)) -> Base(two, w):
  (+s, ((_, +r), (+b, (+g, +m)))) = x
  (Pg.one.still(two, v, w, h, s), ((Pg.zero(two, v, w, Pg.puts.of(two, v, w, h)), code.read(v, w, Gr.U(two), code.moves(two, v, w, h), r)), (both.moves(two, v, w, h, b), (regs.moves(two, v, w, h, s, g), mem.moves(v, w, Pg.long(two, v, w, Pg.puts.of(two, v, w, h)), m)))))

# A variable of a frame
# ---------------------

# the frames start at the word 128
def ne.of(b: Bool, +j: U32, +x: U32, +e: {U32.is_eq(j, x) == b : Bool}, +a: Yes(U32.is_lt(j, 128)), +c: {U32.is_lt(x, 128) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, U32.is_lt(x, 128), False{}, Equal.sym(Bool, U32.is_lt(x, 128), True{}, (%Q.eq.of(j, x, e) : Yes(U32.is_lt(_, 128)); a)), c)

def far.lo(+k: Nat, +f: Yes(Nm.fits(Nms.n31(), k)), +g: Gc.Le(64n, k)) -> {U32.is_lt(Ls.At(k), 128) == False{} : Bool}:
  %Equal.sym(U32, Ls.At(k), Gr.U(Nat.double(k)), Ls.at.u(k)) : {U32.is_lt(_, 128) == False{} : Bool}
  Nu.lt.no(Nat.double(k), 128n, Q.fits.double(k, Nms.n31(), f), {==}, Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}, Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{128n}, Li.E.d{Li.E.v{0n}}, (g, (g, Unit{})), {==}))

def far.hi(+k: Nat, +f: Yes(Nm.fits(Nms.n31(), k)), +g: Gc.Le(64n, k)) -> {U32.is_lt(U32.add(Ls.At(k), 1), 128) == False{} : Bool}:
  %Equal.sym(U32, U32.add(Ls.At(k), 1), Gr.U(1n+Nat.double(k)), Ls.at.next.u(k)) : {U32.is_lt(_, 128) == False{} : Bool}
  Nu.lt.no(1n+Nat.double(k), 128n, Q.fits.bit(True{}, k, Nms.n31(), f), {==}, Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}, Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{128n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, (g, (g, Unit{})), {==}))

# LEMMA
def low(+v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +lo: U32, +hi: U32, +p: W.Put(v, 0, Ls.At(k), lo, hi, u), +f: Yes(Nm.fits(Nms.n31(), k)), +g: Gc.Le(64n, k), +j: U32, +a: Yes(U32.is_lt(j, 128))) -> {Me.Read(u, 0, j) == Me.Read(v, 0, j) : Mu()}:
  W.puts.other(v, 0, Ls.At(k), lo, hi, u, 0, j, p, Ls.apart.ne(0, Ls.At(k), j, ne.of(U32.is_eq(j, Ls.At(k)), j, Ls.At(k), {==}, a, far.lo(k, f, g))),
    Ls.apart.ne(0, U32.add(Ls.At(k), 1), j, ne.of(U32.is_eq(j, U32.add(Ls.At(k), 1)), j, U32.add(Ls.At(k), 1), {==}, a, far.hi(k, f, g))))

def mild(+v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +lo: U32, +hi: U32, +p: W.Put(v, 0, Ls.At(k), lo, hi, u), +f: Yes(Nm.fits(Nms.n31(), k)), +g: Gc.Le(64n, k)) -> Ps.Mild(v, u):
  ((Bf.put(v, 0, Ls.At(k), lo, hi, u, 1, p, {==}), Bf.put(v, 0, Ls.At(k), lo, hi, u, 2, p, {==})), (low(v, u, k, lo, hi, p, f, g, 34, {==}), low(v, u, k, lo, hi, p, f, g, 38, {==})))

def same.read(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +e: {Mm.Buffers.at(u, 1) == Mm.Buffers.at(v, 1) : Maybe<&2, Mm.Buffer>}, +r: {Me.Read(v, 1, i) == Some{x} : Mu()}) -> {Me.Read(u, 1, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(u, 1, i), Me.Read(v, 1, i), Some{x}, Bf.read(v, u, i, 1, e), r)

def mem.same(+v: Mm.Buffers, +u: Mm.Buffers, +e: {Mm.Buffers.at(u, 1) == Mm.Buffers.at(v, 1) : Maybe<&2, Mm.Buffer>}, m: Mem(v)) -> Mem(u):
  (+a, (+b, (+c, (+x, (+y, +z))))) = m
  (a, (b, (c, (same.read(v, u, 0, a, e, x), (same.read(v, u, 1, b, e, y), same.read(v, u, 2, c, e, z))))))

def regs.same(+v: Mm.Buffers, +u: Mm.Buffers, +e: {Me.Read(u, 0, G.Reg.start()) == Me.Read(v, 0, G.Reg.start()) : Mu()}, r: B.Regs.there(v)) -> B.Regs.there(u):
  (+a, (+c, +n)) = r
  (a, (Equal.trans(Mu(), Me.Read(u, 0, G.Reg.start()), Me.Read(v, 0, G.Reg.start()), Some{a}, e, c), n))

def one.same(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: {W.Size(u, 0) == W.Size(v, 0) : Mu()}, s: Pg.One(two, v)) -> Pg.One(two, u):
  (+a, f) = s
  (Equal.trans(Mu(), W.Size(u, 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, e, a), f)

# LEMMA
def puts(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +lo: U32, +hi: U32, +p: W.Put(v, 0, Ls.At(k), lo, hi, u), +f: Yes(Nm.fits(Nms.n31(), k)), +g: Gc.Le(64n, k), x: Base(two, v)) -> Base(two, u):
  (+s, ((+z, +r), (+b, (+h, +m)))) = x
  (one.same(two, v, u, W.puts.size(v, 0, Ls.At(k), lo, hi, u, 0, p), s), ((Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{0}, low(v, u, k, lo, hi, p, f, g, 0, {==}), z), code.read(v, u, Gr.U(two), Lb.same3.put(v, 0, Ls.At(k), lo, hi, u, p, {==}), r)),
    (exact.same(v, u, mild(v, u, k, lo, hi, p, f, g), b), (regs.same(v, u, low(v, u, k, lo, hi, p, f, g, G.Reg.start(), {==}), h), mem.same(v, u, Bf.put(v, 0, Ls.At(k), lo, hi, u, 1, p, {==}), m)))))

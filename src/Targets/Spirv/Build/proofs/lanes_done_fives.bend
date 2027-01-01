# The word 5 of control, between the way and the lane
# ===================================================
#
# For Fives of ./lanes_boots.bend: the buffers of the way and those of the lane may differ there, and only there. LEMMA back: when it is 0 on both sides, they do not differ. LEMMA make: with 0 in that word, any buffers of a lane are such a way's end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/first_view.bend as Fw
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/host/low.bend as Lo
import ./lanes_state.bend as S
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_first.bend as Fs
import ./lanes_unasked.bend as Qu
import ./lanes_rides.bend as Ri

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Put(+m: Mm.Buffers, +x: U32) -> Mm.Buffers:
  Sv.Spirv.with_control(m, 5, x)

# One word
# --------

def five(+m: Mm.Buffers, +x: U32, +i5: W.In(m, 0, 5)) -> S.Control.is(Put(m, x), 5, x):
  W.there(m, 0, 5, x, Put(m, x), Wh.puts(m, 5, x, i5))

# a write of what is there already
def same(b: Bool, +m: Mm.Buffers, +x: U32, +j: U32, +e: {U32.is_eq(j, 5) == b : Bool}, +i5: W.In(m, 0, 5), +h: S.Control.is(m, 5, x)) -> {Me.Read(m, 0, j) == Me.Read(Put(m, x), 0, j) : Mu()}:
  match b:
    case False{}:
      Equal.sym(Mu(), Me.Read(Put(m, x), 0, j), Me.Read(m, 0, j), Wh.kept(m, 5, x, j, i5, e))
    case True{}:
      %Equal.sym(U32, j, 5, Q.eq.of(j, 5, e)) : {Me.Read(m, 0, _) == Me.Read(Put(m, x), 0, _) : Mu()}
      Equal.trans(Mu(), Me.Read(m, 0, 5), Some{x}, Me.Read(Put(m, x), 0, 5), h, Equal.sym(Mu(), Me.Read(Put(m, x), 0, 5), Some{x}, five(m, x, i5)))

# two writes, and the second one puts back what was there
def twice(b: Bool, +m: Mm.Buffers, +x: U32, +j: U32, +e: {U32.is_eq(j, 5) == b : Bool}, +i5: W.In(m, 0, 5), +k5: W.In(Put(m, 0), 0, 5), +h: S.Control.is(m, 5, x)) -> {Me.Read(Put(Put(m, 0), x), 0, j) == Me.Read(m, 0, j) : Mu()}:
  match b:
    case False{}:
      Equal.trans(Mu(), Me.Read(Put(Put(m, 0), x), 0, j), Me.Read(Put(m, 0), 0, j), Me.Read(m, 0, j), Wh.kept(Put(m, 0), 5, x, j, k5, e), Wh.kept(m, 5, 0, j, i5, e))
    case True{}:
      %Equal.sym(U32, j, 5, Q.eq.of(j, 5, e)) : {Me.Read(Put(Put(m, 0), x), 0, _) == Me.Read(m, 0, _) : Mu()}
      Equal.trans(Mu(), Me.Read(Put(Put(m, 0), x), 0, 5), Some{x}, Me.Read(m, 0, 5), five(Put(m, 0), x, k5), Equal.sym(Mu(), Me.Read(m, 0, 5), Some{x}, h))

# All words
# ---------

def sames(n: Nat, +m: Mm.Buffers, +x: U32, +i5: W.In(m, 0, 5), +h: S.Control.is(m, 5, x)) -> Sc.Words.same(n, m, Put(m, x), Gr.U(0n)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ((%Equal.sym(U32, U32.add(Gr.U(0n), Gr.U(p)), Gr.U(p), Fw.zero.add(Gr.U(p))) : {Me.Read(m, 0, Gr.U(p)) == Me.Read(Put(m, x), 0, _) : Mu()}; same(U32.is_eq(Gr.U(p), 5), m, x, Gr.U(p), {==}, i5, h)), sames(p, m, x, i5, h))

def twices(n: Nat, +m: Mm.Buffers, +x: U32, +i5: W.In(m, 0, 5), +k5: W.In(Put(m, 0), 0, 5), +h: S.Control.is(m, 5, x)) -> Sc.Words.same(n, Put(Put(m, 0), x), m, Gr.U(0n)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ((%Equal.sym(U32, U32.add(Gr.U(0n), Gr.U(p)), Gr.U(p), Fw.zero.add(Gr.U(p))) : {Me.Read(Put(Put(m, 0), x), 0, Gr.U(p)) == Me.Read(m, 0, _) : Mu()}; twice(U32.is_eq(Gr.U(p), 5), m, x, Gr.U(p), {==}, i5, k5, h)), twices(p, m, x, i5, k5, h))

# The other buffers, and the size
# -------------------------------

def other(+m: Mm.Buffers, +x: U32, +b: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}) -> {Mm.Buffers.at(Put(m, x), b) == Mm.Buffers.at(m, b) : MB()}:
  Bh.other(m, 5, x, b, o)

def size(+m: Mm.Buffers, +x: U32, +g: Lo.Big(m)) -> {W.Size(Put(m, x), 0) == W.Size(m, 0) : Mu()}:
  Ri.size.put(m, 5, x, g, {==})

def big(+m: Mm.Buffers, +x: U32, +g: Lo.Big(m)) -> Lo.Big(Put(m, x)):
  Lo.big.move(m, Put(m, x), g, size(m, x, g))

def big.back(+m: Mm.Buffers, +x: U32, h: Lo.Big(Put(m, x))) -> Lo.Big(m):
  Ri.big.back([Bl.Mark{5, x}], m, (%Ri.puts(m, 5, x) : Lo.Big(_); h))

def in.five(+m: Mm.Buffers, +g: Lo.Big(m)) -> W.In(m, 0, 5):
  Lo.big.in(m, 5, g, {==})

# The lemmas
# ----------

def zero.of(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +x: U32, +vw: S.View.of(v, 0n, two, Put(e, x)), +i5: W.In(e, 0, 5), +av: S.Control.is(v, 5, 0)) -> {x == 0 : U32}:
  K.some.inj(U32, x, 0, Equal.trans(Mu(), Some{x}, Me.Read(Put(e, x), 0, 5), Some{0}, Equal.sym(Mu(), Me.Read(Put(e, x), 0, 5), Some{x}, five(e, x, i5)),
    Equal.trans(Mu(), Me.Read(Put(e, x), 0, 5), Me.Read(v, 0, 5), Some{0}, Ft.inside(Put(e, x), v, Sl.Slice.size(two), 5n, {==}, vw), av)))

def view.size(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: S.View.of(v, 0n, two, w)) -> {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}:
  (_, (s, _)) = h
  s

def self(+two: Nat, +e: Mm.Buffers, +g: Lo.Big(e), +se: {W.Size(Put(e, 0), 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +h: S.Control.is(e, 5, 0)) -> S.View.of(Put(e, 0), 0n, two, e):
  (sames(Sl.Slice.size(two), e, 0, in.five(e, g), h), (Equal.trans(Mu(), W.Size(e, 0), W.Size(Put(e, 0), 0), Some{Gr.U(Sl.Slice.size(two))}, Equal.sym(Mu(), W.Size(Put(e, 0), 0), W.Size(e, 0), size(e, 0, g)), se),
    (Equal.sym(MB(), Mm.Buffers.at(Put(e, 0), 1), Mm.Buffers.at(e, 1), other(e, 0, 1, {==})), (Equal.sym(MB(), Mm.Buffers.at(Put(e, 0), 2), Mm.Buffers.at(e, 2), other(e, 0, 2, {==})), Equal.sym(MB(), Mm.Buffers.at(Put(e, 0), 3), Mm.Buffers.at(e, 3), other(e, 0, 3, {==}))))))

# LEMMA
def back(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(two), h: B.Fives(two, e, v), +ae: S.Control.is(e, 5, 0), +av: S.Control.is(v, 5, 0)) -> Qu.Rides(two, e, v):
  (+x, +vw) = h
  +g = {big.back(e, x, Fs.big(two, v, Put(e, x), f, vw)) : Lo.Big(e)}
  +w0 = {(%zero.of(two, e, v, x, vw, in.five(e, g), av) : S.View.of(v, 0n, two, Put(e, _)); vw) : S.View.of(v, 0n, two, Put(e, 0))}
  Inr{(Nil{}, (Unit{}, Ri.view.then(Sl.Slice.size(two), e, Put(e, 0), v, self(two, e, g, view.size(two, v, Put(e, 0), w0), ae), w0)))}

# LEMMA
def make(+two: Nat, +v: Mm.Buffers, +x: U32, +g: Lo.Big(v), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +h: S.Control.is(v, 5, x)) -> B.Fives(two, Put(v, 0), v):
  +k = {big(v, 0, g) : Lo.Big(Put(v, 0))}
  (x, (twices(Sl.Slice.size(two), v, x, in.five(v, g), in.five(Put(v, 0), k), h),
    (Equal.trans(Mu(), W.Size(Put(Put(v, 0), x), 0), W.Size(Put(v, 0), 0), Some{Gr.U(Sl.Slice.size(two))}, size(Put(v, 0), x, k), Equal.trans(Mu(), W.Size(Put(v, 0), 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, size(v, 0, g), s)),
      (Equal.trans(MB(), Mm.Buffers.at(Put(Put(v, 0), x), 1), Mm.Buffers.at(Put(v, 0), 1), Mm.Buffers.at(v, 1), other(Put(v, 0), x, 1, {==}), other(v, 0, 1, {==})),
        (Equal.trans(MB(), Mm.Buffers.at(Put(Put(v, 0), x), 2), Mm.Buffers.at(Put(v, 0), 2), Mm.Buffers.at(v, 2), other(Put(v, 0), x, 2, {==}), other(v, 0, 2, {==})),
          Equal.trans(MB(), Mm.Buffers.at(Put(Put(v, 0), x), 3), Mm.Buffers.at(Put(v, 0), 3), Mm.Buffers.at(v, 3), other(Put(v, 0), x, 3, {==}), other(v, 0, 3, {==})))))))

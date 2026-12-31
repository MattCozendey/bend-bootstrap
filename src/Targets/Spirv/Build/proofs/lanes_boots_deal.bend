# Who has what in a dispatch between two turns
# ============================================
#
# Between the last call of a turn and the first call of the next one (./lanes_boots.bend) only the first lane has work. So the deal is simple: the first lane has all of the memory and of the arrays, all lanes read the
# program, and control is as in each dispatch (../../Machine/proofs/control.bend). When the lanes end and stay in it, one after the other, then they never race and each ends alone: the two premises of M1 that speak of a lane
# alone need no proof of their own (../../Machine/proofs/together_seq.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/together_order.bend as Or
import ../../Machine/proofs/together_seq.bend as Sq
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/deal_word.bend as Dw
import ./lanes_main.bend as M

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the memory, of 2 m words
def Mem(+m: Nat) -> Dd.Places():
  [Dd.Place{Gc.Spot{0n, m}, [C.Part{Nat.double(m), 1n}]}]

def Cuts(+two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +m: Nat) -> Cu.Cuts():
  Dd.Cuts(two, b, w, code, arr, Mem(m))

# b: the bank that the dispatch reads, w: its lanes. code, arr and 2 m: the words of the program, of the arrays and of the memory
def Deal(+two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +m: Nat) -> D.Deals():
  Cu.Dealt(Cuts(two, b, w, code, arr, m))

def full(+m: Nat) -> Dd.Full(Mem(m)):
  (K.add.zero(Nat.double(m)), Unit{})

def fine(+two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +m: Nat) -> Yes(D.Deals.fine(Deal(two, b, w, code, arr, m))):
  Cu.fine(Cuts(two, b, w, code, arr, m), Dd.fine(two, b, w, code, arr, Mem(m), full(m), {==}))

# the lanes of the dispatch d, one after the other, from the buffers bs: each ends and stays in its deal
def InOrder(+d: M.Disp, +ds: D.Deals(), +bs: Mm.Buffers) -> Data:
  Sq.Seq(M.Disp.n(d), 0n, G.Group.shader(), M.Vars(d), M.Disp.k(d), ds, bs)

# LAW: then no two lanes race
def apart(+d: M.Disp, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +m: Nat, +bs: Mm.Buffers, h: InOrder(d, Deal(two, b, w, code, arr, m), bs)) -> Or.Apart(Tl.Touches.of(M.Disp.n(d), 0n, G.Group.shader(), M.Vars(d), M.Disp.k(d), bs)):
  Sq.apart(M.Disp.n(d), G.Group.shader(), M.Vars(d), M.Disp.k(d), Deal(two, b, w, code, arr, m), bs, fine(two, b, w, code, arr, m), h)

# LAW: and each lane ends alone
def alone(+d: M.Disp, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +m: Nat, +bs: Mm.Buffers, h: InOrder(d, Deal(two, b, w, code, arr, m), bs)) -> Sq.Alone(M.Disp.n(d), 0n, G.Group.shader(), M.Vars(d), M.Disp.k(d), bs):
  Sq.alone(M.Disp.n(d), G.Group.shader(), M.Vars(d), M.Disp.k(d), Deal(two, b, w, code, arr, m), bs, fine(two, b, w, code, arr, m), h)

# LAW: and the word 1 of control, which names the module that the host runs next, is as before. z: after all lanes
def module(+d: M.Disp, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +m: Nat, +bs: Mm.Buffers, +z: Mm.Buffers, h: InOrder(d, Deal(two, b, w, code, arr, m), bs), +r: {T.Runs(M.Disp.n(d), 0n, G.Group.shader(), M.Vars(d), M.Disp.k(d), bs) == Some{z} : Maybe<&2, Mm.Buffers>}) ->
    {Me.Read(z, 0, 1) == Me.Read(bs, 0, 1) : Maybe<&2, U32>}:
  Sq.still(M.Disp.n(d), 0n, G.Group.shader(), M.Vars(d), M.Disp.k(d), Deal(two, b, w, code, arr, m), bs, z, 0, 1, h, Dw.lanes(M.Disp.n(d), 0n, two, b, w, code, arr, Mem(m)), r)

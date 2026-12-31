# The heap of a lane from one place of a run to a later one
# =========================================================
#
# As any/since.bend of ../../../../shared/roles/proofs, with no word of the places before the first cell. Made by handover/inside/own.py

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as RqQ
import ../../../../../Compiler/Select/proofs/own/walk_runs.bend as RnQ
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../shared/roles/proofs/any/fine.bend as Hv

def Since(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +i: Ss.Here) -> Data:
  Hp.Ex(Nat, a => SsQ.Here.after(own9, a, h, i))

def refl(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here) -> Since(own9, x, h, h):
  (0n, ShQ.after.refl(own9, h))

def one(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +i: Ss.Here, after: SsQ.Here.after(own9, a, h, i), low: Unit) -> Since(own9, x, h, i):
  (a, after)

def join(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +j: Ss.Here, s: Since(own9, x, h, i), t: Since(own9, x, i, j)) -> Since(own9, x, h, j):
  match s t:
    case Tuple{+a, one1} Tuple{+b, two}:
      (Nat.add(a, b), RqQ.after.join(own9, a, b, h, i, j, one1, two))

def next(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: Ss.Here, a: RnQ.Next(own9, x, h, k)) -> SsQ.Here.after(own9, 0n, h, k):
  (_, b) = a
  b

def helper(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +n: Nat, +u: Nat, +has: Cl.T(Cl.has(Hv.Runs(), u)), +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here,
  +e: {Gc.Fn.run(n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), gs) == Nt.Res.ret{w, SsQ.Here.state(own9, i)} : Nt.Res}) -> Unit:
  Unit{}

def cell(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here, +e: {Nt.State.cell(SsQ.Here.state(own9, h), t, ws) == Nt.Made{w, SsQ.Here.state(own9, i)} : Nt.Made}) -> Unit:
  Unit{}

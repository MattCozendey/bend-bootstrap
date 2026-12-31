# rt_split.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/rt_split.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def Leaf.then(+own9: Ow.Own, +x: Ss.Fix, +p: Nat, +w: Nt.Wd, r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, v => s2 => Gv9.Ins.run(own9, 1n+p, Me0.Leaf.rest(), Nt.Wds.snoc([w], v), s2, Ss.Fix.fs(x)))

# rt_fields.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/rt_fields.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def After(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, w => s2 => Gv9.Ins.run(own9, n, Me0.Fields.back(), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

def Leaf.after(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, w => s2 => Gv9.Ins.run(own9, n, Me0.Fields.back.leaf(), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

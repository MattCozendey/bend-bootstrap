# tree_call.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/tree_call.bend as Me0
import ../../../../../Compiler/Select/proofs/tree_job.bend as Jb
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def Then(+own9: Ow.Own, +x: Ss.Fix, +j: Jb.Job, +q: Nat, +r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, w => s => Gv9.Ins.run(own9, q, Me0.After(), Me0.Ls(j, w), s, Ss.Fix.fs(x)))

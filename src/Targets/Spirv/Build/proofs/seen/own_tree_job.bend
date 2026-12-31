# tree_job.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Select/proofs/own/tree_job.bend as Me0
import ./own_tree_kit.bend as TkQ0
import ./own_tree_run.bend as TuQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/tree_job.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/tree_run.bend as Tu
import ./own_sim_spec.bend as SsQ0
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def none(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, +ok: Me0.Ok(own9, x, j), +n: Nat, +ls: List<&2, Nt.Wd>, +e: {Me9.J.write(j) == None{} : Maybe<&2, Fl.Val>}) -> Me0.Want(own9, x, j, TkQ0.Run(own9, x, n, Tu.None.code(), ls, Me9.J.h(j))):
  Me0.gives.is(own9, x, j, None{}, TkQ0.Run(own9, x, n, Tu.None.code(), ls, Me9.J.h(j)), e, TuQ0.none.run(own9, x, n, Me9.J.room(j), ls, Me9.J.h(j), Me0.ok.live(own9, x, j, ok), None{}, {==}))

def Go(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job) -> Data:
  Me0.Want(own9, x, j, SsQ0.Helper.run(own9, x, Me9.J.q(j), Rt.Rt.tree.down(), Me9.Args(j), Me9.J.h(j)))

law down:
  for +own9: Ow.Own
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(own9, x)
  for +j: Me9.Job
  for +ok: Me0.Ok(own9, x, j)
  Go(own9, x, j)

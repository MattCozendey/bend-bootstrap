# tree_set.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./own_tree_kit.bend as TkQ0
import ../../../../../Compiler/Select/proofs/tree_job.bend as Jb
import ../../../../../Compiler/Select/proofs/own/tree_job.bend as JbQ
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Select/proofs/walk_fast.bend as Fa
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Shared/leaf.bend as Lf
import ../../../../../Compiler/Select/proofs/tree_set.bend as Me9
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/tree_num.bend as Tn
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ../../../../../Compiler/Select/proofs/walk_test.bend as Wx

def Split(+own9: Ow.Own, +x: Ss.Fix, +j: Jb.Job) -> Type:
  @+k: Ss.Here -> JbQ.Ok(own9, x, Jb.J.at(j, k)) -> JbQ.Want(own9, x, Jb.J.at(j, k), TkQ0.Run(own9, x, Jb.J.q(j), Rt.Tree.split(6n), Nt.Wds.snoc(Jb.Args(j), Nt.Wd.none{}), k))

law call:
  for +own9: Ow.Own
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(own9, x)
  for +j: Jb.Job
  for +ok: JbQ.Ok(own9, x, j)
  for +ds: List<&2, A.Blk>
  for +f: NdQ.Flats(own9, x, Jb.J.h(j), ds)
  for +p: Nat
  for +s: Nat
  for +k: Nat
  for +uw: Bool
  for +sh: A.Sh
  for +es: List<&2, A.Row()>
  for +t: Lf.Leaf<Fl.Val>
  for +o: Fa.Opened(Jb.J.v(j), ds, p, s, k, sh, es, t)
  for +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
  for +en: {Jb.J.n(j) == W.Size(k) : Nat}
  for +lt: Tn.Lt(Jb.J.i(j), W.Size(k))
  for +kept: Wx.Kept(Jb.J.y(j), Jb.J.u(j))
  for split: Split(own9, x, j)
  JbQ.Want(own9, x, j, TkQ0.Run(own9, x, Jb.J.q(j), Me9.Set.code(), Jb.Args(j), Jb.J.h(j)))

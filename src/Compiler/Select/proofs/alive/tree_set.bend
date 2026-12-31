# tree_set.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./tree_job.bend as JbQ
import ../../../Runtime/impl.bend as Rt
import ../sim_spec.bend as Ss
import ../tree_job.bend as Jb
import ../../../Native/impl.bend as Nt
import ../tree_kit.bend as Tk
import ./sim_spec.bend as SsQ
import ../tree_set.bend as Me9
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../../Shared/leaf.bend as Lf
import ../../../Flow/impl.bend as Fl
import ../walk_test.bend as Wx
import ../walk_fast.bend as Fa
import ../sim_node.bend as Nd
import ../walk_val.bend as W
import ../tree_num.bend as Tn
import ./sim_node.bend as NdQ
import ./tree_kit.bend as TkQ

def Split(+x: Ss.Fix, +j: Jb.Job) -> Type:
  @+k: Ss.Here -> JbQ.Ok(x, Jb.J.at(j, k)) -> JbQ.Want(x, Jb.J.at(j, k), Tk.Run(x, Jb.J.q(j), Rt.Tree.split(6n), Nt.Wds.snoc(Jb.Args(j), Nt.Wd.none{}), k))

law call:
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(x)
  for +j: Jb.Job
  for +ok: JbQ.Ok(x, j)
  for +ds: List<&2, A.Blk>
  for +f: Nd.Flats(x, Jb.J.h(j), ds)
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
  for split: Split(x, j)
  JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.Set.code(), Jb.Args(j), Jb.J.h(j)))

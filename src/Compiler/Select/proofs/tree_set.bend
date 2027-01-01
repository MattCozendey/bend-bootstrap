# selection: the call of Rt.array.set in Rt.tree.down
# ===================================================
#
# The array w is flat, and the new element is whole Data. Rt.array.set gives a new version of w,
# and the way back starts; or it gives none, and the array is split like one of two halves.

import Base
import ../../../Shared/leaf.bend as Lf
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Native/impl.bend as Nt
import ../../Runtime/proofs/arr_spec.bend as A
import ./sim_spec.bend as Ss
import ./sim_node.bend as Nd
import ./walk_fast.bend as Fa
import ./walk_test.bend as Wx
import ./walk_val.bend as W
import ./tree_num.bend as Tn
import ./tree_kit.bend as Tk
import ./tree_job.bend as Jb

def Set.code() -> Nt.Ins:
  Nt.Ins.call{Sl.Rt.array.set(), [Rt.L(0n), Sl.Exp.num(Rt.L(2n)), Rt.L(3n)], Rt.If1(Nt.Test.none{}, Rt.L(5n), Rt.Tree.split(6n),
    Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.N(8n)), Rt.Go(Rt.Rt.tree.up(), [Rt.L(5n), Rt.L(4n)])})}

# the code after a call that gave none does its work, in each heap that the call can leave
def Split(+x: Ss.Fix, +j: Jb.Job) -> Type:
  @+k: Ss.Here -> Jb.Ok(x, Jb.J.at(j, k)) -> Jb.Want(x, Jb.J.at(j, k), Tk.Run(x, Jb.J.q(j), Rt.Tree.split(6n), Nt.Wds.snoc(Jb.Args(j), Nt.Wd.none{}), k))

law call:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +j: Jb.Job
  for +ok: Jb.Ok(x, j)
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
  Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Set.code(), Jb.Args(j), Jb.J.h(j)))

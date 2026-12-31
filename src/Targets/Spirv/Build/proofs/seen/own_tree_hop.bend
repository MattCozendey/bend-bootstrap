# tree_hop.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_arr_write.bend as Aw0
import ./own_rt_kit.bend as RkQ0
import ./own_rt_norm.bend as RnQ0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/tree_hop.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./plain_rt_kit.bend as Rk0
import ../../../../../Compiler/Select/proofs/own/tree_hop.bend as Me0
import ../../../../../Compiler/Runtime/proofs/arr_write.bend as Aw

def next.of(+own9: Ow.Own, h: Ss.Here, +ls: List<&2, Nt.Wd>, f: {Nt.Nat.fits(8n+Me9.Here.hp(h)) == True{} : Bool}) -> Aw0.Next.is(own9, SsQ.Here.state(own9, h), ls, Me9.Next.wd(h)):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      RkQ0.exp.op(own9, Ss.Here{m, r, g, new, old}, Nt.Op.plus{}, Rt.Reg(Nt.Reg.hp()), Rt.N(8n), ls, Nt.Wd.adr{Gc.Regs.hp(r)}, Nt.Wd.num{8n}, Some{Nt.Wd.adr{8n+Gc.Regs.hp(r)}}, RnQ0.reg.hp(own9, m, r, g, ls), RkQ0.exp.imm(own9, Ss.Here{m, r, g, new, old}, Nt.Wd.num{8n}, ls), O.plus(Gc.Regs.hp(r), 8n, f))

def hop.run(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 8n), +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>) ->
  {Gv9.Ins.run(own9, n, Nt.Ins.set{Nt.Reg.hp(), Aw.Next.exp(), c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)) == Gv9.Ins.run(own9, n, c, ls, SsQ.Here.state(own9, Me9.Hop(h)), Ss.Fix.fs(x)) : Nt.Res}:
  Equal.trans(Nt.Res, Gv9.Ins.run(own9, n, Nt.Ins.set{Nt.Reg.hp(), Aw.Next.exp(), c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Gv9.Ins.run(own9, n, c, ls, Nt.State.set(SsQ.Here.state(own9, h), Nt.Reg.hp(), Me9.Next.wd(h)), Ss.Fix.fs(x)), Gv9.Ins.run(own9, n, c, ls, SsQ.Here.state(own9, Me9.Hop(h)), Ss.Fix.fs(x)),
    Rk0.run.set(own9, n, Nt.Reg.hp(), Aw.Next.exp(), c, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.Next.wd(h), next.of(own9, h, ls, Me0.hp.fits(own9, x, fine, h, live, room))),
    Equal.cong(Nt.State, Nt.Res, s => Gv9.Ins.run(own9, n, c, ls, s, Ss.Fix.fs(x)), Nt.State.set(SsQ.Here.state(own9, h), Nt.Reg.hp(), Me9.Next.wd(h)), SsQ.Here.state(own9, Me9.Hop(h)), Me0.set.of(own9, h)))

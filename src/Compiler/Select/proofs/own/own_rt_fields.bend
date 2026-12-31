# rt_fields.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9

def state.at(+own9: Dp9.Deep(), +t: Nt.Wd, +mc: List<&2, Nt.Wd>, +rc: Gc.Regs, +gc: Hp.Eng, +r2: Gc.Regs, +g: Hp.Eng, er: {rc == r2 : Gc.Regs}, eg: {gc == g : Hp.Eng}) -> {Nt.Res.ret{t, Ow.state(Dp9.own(own9), mc, rc, gc)} == Nt.Res.ret{t, Ow.state(Dp9.own(own9), mc, r2, g)} : Nt.Res}:
  %er : {Nt.Res.ret{t, Ow.state(Dp9.own(own9), mc, rc, gc)} == Nt.Res.ret{t, Ow.state(Dp9.own(own9), mc, _, g)} : Nt.Res}
  %eg : {Nt.Res.ret{t, Ow.state(Dp9.own(own9), mc, rc, gc)} == Nt.Res.ret{t, Ow.state(Dp9.own(own9), mc, rc, _)} : Nt.Res}
  {==}

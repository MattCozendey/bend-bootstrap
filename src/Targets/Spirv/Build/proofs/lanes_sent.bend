# The frames that the steps of the model make
# ===========================================
#
# For ./lanes_hops_more.bend, ./lanes_order_frames.bend and ./lanes_order_whole.bend. This file stands in front of lanes_hops_more.bend.
#
# Turn.half of ./lanes_now.bend reads the flags of the new frame in the memory, and the lane may have pages that the model has not. So these are the new frames with flags or without, and no buffer is read.

import Base
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_now.bend as N

def Mu() -> Data:
  Maybe<&2, U32>

def Code() -> Sh.Exp:
  Ma.Eq(Ma.V(Ma.Code()), Ma.K(Ma.Op.number(Ma.Op.new{})))

def High() -> Sh.Exp:
  G.IsFrame(Ma.V(Ma.RH()))

def Vars.frame(+vs: List<&2, U32>, +m: Mm.Buffers) -> N.Halfs():
  N.Half.if(N.Turn.is_fork(Me.Exp.eval(Ma.And(Code(), High()), 0, vs, m)), vs)

def Cfg.frame(d: Md.Cfg) -> N.Halfs():
  match d:
    case Md.Cfg.on{+vs, +m, _, _}:
      Vars.frame(vs, m)
    case _:
      Nil{}

# after the turn from c to d. The end of a dispatch is no turn
def Run.frame(run: Mu(), +d: Md.Cfg) -> N.Halfs():
  match run:
    case Some{0}:
      Nil{}
    case Some{_}:
      Cfg.frame(d)
    case None{}:
      Nil{}

def Cfg.made(c: Md.Cfg, +d: Md.Cfg) -> N.Halfs():
  match c:
    case Md.Cfg.on{vs, _, _, _}:
      Run.frame(Me.At(U32, vs, 0, 0), d)
    case _:
      Nil{}

def One(+c: Md.Cfg, +most: U32) -> N.Halfs():
  Bool.pick(N.Halfs(), Mk.Cfg.mark(c), Nil{}, Cfg.made(c, Su.Step(c, most)))

# of the first k steps from c on, the first one first. At a mark the machine makes no cell
def Frames(k: Nat, +c: Md.Cfg, +most: U32) -> N.Halfs():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      List.append(&2, N.Half, One(c, most), Frames(p, Mk.Step(c, most), most))

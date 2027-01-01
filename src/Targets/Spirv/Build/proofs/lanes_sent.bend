# The frames that Native makes on a way, and those that the steps of the model make
# ================================================================================
#
# The words of Ways.order.law of ./lanes_turns_order.bend that the text of Follows.more (./lanes_hops_more.bend) needs too: this file stands in front of both. Asked: Native makes the list as on the way to a stop. Ordered: these frames are some of as, in this order. Frames: what k steps of the model make.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lane_ruled.bend as Ru
import ./lanes_last.bend as La
import ./lanes_now.bend as N

# What Native makes
# -----------------

# the address of each frame on the way to the stop g, in order, by the noted run of a function up to its jump r. All of them are of the last function before it, the one at g1: the functions before that one make none
def Framed.last(+as: List<&2, Nat>, g1: P.Stop, +fs: P.Fs(), g: P.Stop) -> Data:
  match g1 g:
    case P.Stop{+n, +f, +us, +s} P.Stop{+j, +f2, +ws, +t}:
      Hp.Ex(Nt.Ins, c => Gc.And({Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}, Hp.Ex(Nt.Res, r => Gc.And({Lg.run(n, c, us, s, fs) == Lg.Logs(as, r) : Nt.Res}, {Ru.Hop(r, fs) == Ho.tail(j, f2, ws, t) : Nt.Res}))))

def Framed(+as: List<&2, Nat>, g0: P.Stop, +fs: P.Fs(), +g: P.Stop) -> Data:
  match g0:
    case P.Stop{+n, +f, +us, +s}:
      Hp.Ex(P.Stop, g1 => Gc.And(Gc.Alt({P.Stop{n, f, us, s} == g1 : P.Stop}, Hp.Ex(Nt.Ins, c => Gc.And({Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}, Pc.Passes(La.Frames.only(Nil{}), n, c, us, s, fs, g1)))), Framed.last(as, g1, fs, g)))

# What the lane pushes
# --------------------

# the two halves of the pointer to a frame that was made just now, at the address a
def Half.at(h: N.Half, +n: Lr.Nums, +a: Nat) -> Data:
  match h:
    case N.Half{+lo, +hi}:
      Lr.Is(n, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, True{}}, lo, hi)

# hs are some of the frames as, in this order, each place of as once at most
def Pushed(as: List<&2, Nat>, +n: Lr.Nums, +hs: N.Halfs()) -> Data:
  match as hs:
    case Nil{} Nil{}:
      Unit
    case Nil{} Con{_, _}:
      Empty
    case Con{_, _} Nil{}:
      Unit
    case Con{+a, rest} Con{+h, +hs0}:
      Gc.Alt(Gc.And(Half.at(h, n, a), Pushed(rest, n, hs0)), Pushed(rest, n, Con{h, hs0}))

# none: nothing is asked and nothing is said
def Ordered(as: Maybe<&2, List<&2, Nat>>, +n: Lr.Nums, +hs: N.Halfs()) -> Data:
  match as:
    case None{}:
      Unit
    case Some{+ls}:
      Pushed(ls, n, hs)

# with a list: that Native makes these frames, and that the functions of the runtime that the noted run leaves out make none
def Asked(as: Maybe<&2, List<&2, Nat>>, a: Wk.Aim, +g0: P.Stop, +fs: P.Fs()) -> Data:
  match as a:
    case None{} _:
      Unit
    case Some{+ls} Wk.Aim.stop{+g}:
      Gc.And(Ru.Stills(Lg.Helpers(), fs), Framed(ls, g0, fs, g))
    case Some{_} _:
      Empty

# What the model makes
# --------------------
#
# Turn.half of ./lanes_now.bend reads the flags of the new frame in the memory, and the lane may have pages that the model has not. So these are the new frames with flags or without, and no buffer is read.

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

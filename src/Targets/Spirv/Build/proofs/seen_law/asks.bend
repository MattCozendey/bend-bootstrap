# When a call goes to the collector
# =================================
#
# How many words the function of a call asks for, and whether the registers have room for them. ../lanes_now.bend needs it, so it stands before the state of the lanes.

import Base
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Flow/impl.bend as Fl

def Step.room(t: Fl.Step) -> Nat:
  match t:
    case Fl.Step.next{Fl.State{c, _, _}}:
      Fl.Code.room(c)
    case _:
      0n

# how many words the function of the call c asks for
def Call.room(+bs: List<&2, Fl.Block>, c: Ss.Call) -> Nat:
  match c:
    case Ss.Call.done{_}:
      0n
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Step.room(Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}))
    case Ss.Call.eval{_, _}:
      Nat.add(3n, Fl.Split.room())
    case Ss.Call.apply{_, _, _, _}:
      3n
    case Ss.Call.call{_, _, _, _, _}:
      3n

def Here.regs(h: Ss.Here) -> Gc.Regs:
  match h:
    case Ss.Here{_, r, _, _, _}:
      r

# a function that asks for m0 words goes to the collector. The registers alone say it, whatever the engine answers later
def Asks(m0: Nat, +r: Gc.Regs) -> Bool:
  match m0:
    case 0n:
      False{}
    case 1n+a:
      Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)))

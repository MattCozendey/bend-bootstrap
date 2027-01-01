# The frames that a lane makes on its way to the next call
# ========================================================
#
# A code makes its frames in the last function before the next call: a function that starts again after a collection makes none. The run that keeps a rule (../../../../Compiler/Native/proofs/checked.bend) says it: it is wrong when it
# makes a frame at an address that is not in the list. Next.call of ./lanes_block.bend uses the rule and the addresses here.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Words() -> Data:
  List<&2, Nt.Wd>

def Funs() -> Data:
  List<&2, Nt.Fun>

def Frames.only(+as: List<&2, Nat>) -> Ck.Rule:
  Ck.Rule{0n, Nil{}, Nil{}, Nil{}, Some{as}, False{}}

# as are the addresses of frames of d, each above the one before, as Forks.at of ./lanes_block.bend. w: the word of the frames of d, in the memory m
def News(as: List<&2, Nat>, +d: Ss.Call, +m: Words(), +w: Nt.Wd, +k: Nat) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      Hp.Ex(Fl.Frame, f => Hp.Ex(S.Frames(), fs => Gc.And(N.On(S.Call.frames(d), Con{f, fs}), Gc.And(Gc.Le(k, List.length(&2, Fl.Frame, fs)),
        Gc.And({Ck.Adr(N.Frame.down(Nat.sub(List.length(&2, Fl.Frame, S.Call.frames(d)), 1n+List.length(&2, Fl.Frame, fs)), m, w), 0n) == a : Nat}, News(rest, d, m, w, 1n+List.length(&2, Fl.Frame, fs)))))))

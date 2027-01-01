# sim_below.bend: the step of a call keeps the frames below the call

import Base
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./sim_spec.bend as Ss

def Fms() -> Data:
  List<&2, Fl.Frame>

def Call.below(c: Ss.Call) -> Fms():
  match c:
    case Ss.Call.done{_}:
      Nil{}
    case Ss.Call.block{_, _, _, fs}:
      fs
    case Ss.Call.eval{_, fs}:
      fs
    case Ss.Call.apply{_, _, _, fs}:
      fs
    case Ss.Call.call{_, _, _, _, fs}:
      fs

# Flow puts some frames above those of c, and takes none of them. When c gives a value that is there, it takes the top frame
def Keeps(+bs: List<&2, Fl.Block>, +c: Ss.Call) -> Data:
  Hp.Ex(Fms(), js => {Ss.Step.frames(Ss.Call.step(bs, c)) == List.append(&2, Fl.Frame, js, Call.below(c)) : Fms()})

def keeps.of(+bs: List<&2, Fl.Block>, +c: Ss.Call, +s: Fl.State, +js: Fms(), +e: {Ss.Call.step(bs, c) == Fl.Step.next{s} : Fl.Step}, k: {Ss.Step.frames(Fl.Step.next{s}) == List.append(&2, Fl.Frame, js, Call.below(c)) : Fms()}) -> Keeps(bs, c):
  (js, (%Equal.sym(Fl.Step, Ss.Call.step(bs, c), Fl.Step.next{s}, e) : {Ss.Step.frames(_) == List.append(&2, Fl.Frame, js, Call.below(c)) : Fms()}; k))

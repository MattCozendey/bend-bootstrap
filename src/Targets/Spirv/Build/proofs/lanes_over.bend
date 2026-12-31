# How a dispatch of all lanes ends
# ================================
#
# N.State of lanes_now.bend also holds after the last call (Ss.Call.done) of the program, until the host answers a question that is not for pages (N.Status.now). Then the state is Boots (`last` of lanes_boots_last.bend). So a
# dispatch leaves N.State, with nothing to answer but pages, or the turn is over.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# the program is alone after its last call, with the value v
def Over(+v: Fl.Val) -> S.All:
  N.Alone(Ss.Call.done{v}, None{})

# a is such a state, for some value
def Is.over(+a: S.All) -> Data:
  Hp.Ex(Fl.Val, v => {a == Over(v) : S.All})

# the turn is over: these are the premises of Done.law of lanes_boots.bend
def Last(+t: N.Turn, +bs: Mm.Buffers) -> Type:
  Sigma<Fl.Val, v => N.Means(t, Over(v)) & N.Works.now(t, Over(v), Mm.Buffers.settle(bs))>

# the program asks for nothing, or for pages, or the run ends for want of memory
def Goes(+bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, q => Gc.And(S.Control.is(bs, 0, q), Gc.Alt({q == 0 : U32}, Gc.Alt({q == 4 : U32}, {q == 5 : U32}))))

def Ends(+t: N.Turn, +bs: Mm.Buffers) -> Type:
  Either<(N.State(t, bs) & Goes(Mm.Buffers.settle(bs))), Last(t, bs)>

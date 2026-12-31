# The last call of a turn, in the state of all lanes
# ==================================================
#
# N.State of lanes_now.bend also holds after the last call (Ss.Call.done) of the program. But no dispatch may begin there, unless a stop is not over: the runtime says the request and asks how long the next input is, and
# when that is empty the first lane goes on into the next turn without a question. So Lane.law and X1.law begin before the last call, and may end right after it. Then the state is Boots (`last` of lanes_boots_last.bend).
# At a question the lane stops, so no dispatch comes from before the last call into the next turn.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# whether the program has more calls in this turn
def Goes(a: S.All) -> Data:
  match a:
    case S.All{Con{S.Task{_, _, S.Point.call{c}, _}, _}, _, _}:
      N.Call.goes(c)
    case _:
      Unit

# the program is alone after its last call, with the value v
def Over(+v: Fl.Val) -> S.All:
  N.Alone(Ss.Call.done{v}, None{})

def Is.over(+a: S.All) -> Data:
  Hp.Ex(Fl.Val, v => {a == Over(v) : S.All})

# In a dispatch
# -------------

# BEFORE THE LANE l has its turn, with N.Within(t, l, w0, a, bs): the first lane does not begin after the last call. Another lane may, as the first one was before it
def Unsaid(+t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Gc.Le(1n, l), Gc.Alt(Goes(a), N.Mid.stop(t, l, w0, a, bs)))

# AFTER o LANES, o at least 1, with N.Within(t, o, w0, a, bs): after the last call the program is alone and has no checkpoint, or a stop is not over
def Sure(+t: N.Turn, +o: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Gc.Alt(Goes(a), Is.over(a)), Gc.Alt(N.Mid.off(t, o, w0, a, bs), N.Mid.stop(t, o, w0, a, bs)))

# Between two dispatches
# ----------------------

# THE STATE WITH WHICH A DISPATCH OF X1.law BEGINS
def Begins(+t: N.Turn, +bs: Mm.Buffers) -> Type:
  Sigma<S.All, a => N.Means(t, a) & Gc.And(N.Between(t, a, Mm.Buffers.settle(bs)), Gc.Alt(Goes(a), N.Stops.now(t, a, Mm.Buffers.settle(bs))))>

# after the last call: these are the premises of Done.law of lanes_boots.bend
def Last(+t: N.Turn, +bs: Mm.Buffers) -> Type:
  Sigma<Fl.Val, v => N.Means(t, Over(v)) & N.Works.now(t, Over(v), Mm.Buffers.settle(bs))>

# AND WITH WHICH IT ENDS
def Ends(+t: N.Turn, +bs: Mm.Buffers) -> Type:
  Either<Begins(t, bs), Last(t, bs)>

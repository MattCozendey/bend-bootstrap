# The forks of a way in the order of Native
# =========================================
#
# For ./lanes_hops_more.bend and ./lanes_turns_order.bend. Asked: the list of the frames that the run of Native makes on a way, by its noted run. Ordered: the halves that a lane, or the model, pushed are some of these frames, in this order.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins_walk.bend as Wk
import ./lanes_now.bend as N
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/logged.bend as Lg
import ./lanes_last.bend as La
import ./lane_ruled.bend as Ru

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

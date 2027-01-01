# The frames that Native makes on the way to a stop, in order
# ===========================================================
#
# For Ways.order.law of ./lanes_turns_order.bend, which gives the forks of a way in this order. Its answers of the collector stand before the list of the frames, so a run with another rule has other answers and says nothing here. What can be shown is this: a call of a function that
# makes no frame (Stills) pushes no fork. So the clause asks for each function on the way that it calls such functions alone:
#
#   Lg.run  notes each frame and leaves a mark behind a call of a function that is not in Lg.Helpers
#   mute    the collector: it calls functions of Collectors alone, and makes no frame

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/ins_walk.bend as Wk
import ./lane_ruled.bend as Ru
import ./lane_quiets.bend as Qu
import ./lane_mute.bend as Mu

def Adrs() -> Data:
  List<&2, Nat>

def Words() -> Data:
  List<&2, Nt.Wd>

# the functions that make no frame
def Stills(+fs: P.Fs()) -> Data:
  Gc.And(Ru.Stills(Lg.Helpers(), fs), Ru.Stills(Qu.Collectors(), fs))

# the code c with the words us makes its frames at the addresses as, from the first one on, and goes on with the function g
def Hop(+as: Adrs(), +n: Nat, +c: Nt.Ins, +us: Words(), +s: Nt.State, +fs: P.Fs(), +j: Nat, +g: Nt.Fn, +ws: Words(), +t: Nt.State) -> Data:
  Gc.Alt({Lg.run(n, c, us, s, fs) == Lg.Logs(as, Ho.tail(j, g, ws, t)) : Nt.Res},
    Gc.And({as == Nil{} : Adrs()}, Gc.And({Mu.mute(c, Qu.Collectors()) == True{} : Bool}, {Ho.run(n, c, us, s, fs) == Ho.tail(j, g, ws, t) : Nt.Res})))

# m functions stand before the stop g, and as are the addresses of all their frames in order
def Framed(m: Nat, +as: Adrs(), g0: P.Stop, +fs: P.Fs(), +g: P.Stop) -> Data:
  match m g0:
    case 0n g1:
      Gc.And({as == Nil{} : Adrs()}, {g1 == g : P.Stop})
    case 1n+p P.Stop{+n, +f, +us, +s}:
      Hp.Ex(Nt.Ins, c => Hp.Ex(Nat, j => Hp.Ex(Nt.Fn, h => Hp.Ex(Words(), ws => Hp.Ex(Nt.State, t => Hp.Ex(Adrs(), xs => Hp.Ex(Adrs(), ys => Gc.And(Gc.And({as == List.append(&2, Nat, xs, ys) : Adrs()}, {Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}),
        Gc.And(Hop(xs, n, c, us, s, fs, j, h, ws, t), Framed(p, ys, P.Stop{j, h, ws, t}, fs, g))))))))))

def Given(+as: Adrs(), +g0: P.Stop, +fs: P.Fs(), +g: P.Stop) -> Data:
  Gc.And(Stills(fs), Hp.Ex(Nat, m => Framed(m, as, g0, fs, g)))

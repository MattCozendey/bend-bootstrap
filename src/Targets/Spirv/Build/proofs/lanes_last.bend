# The frames that a lane makes on its way to the next call
# ========================================================
#
# A code makes its frames in the last function before the next call: a function that starts again after a collection makes none. The run that keeps a rule (../../../../Compiler/Native/proofs/checked.bend) says it: it is wrong when it
# makes a frame at an address that is not in the list. The text is from ./lanes_turns.bend, whose law needs it at each next call; Block.law of ./lanes_block.bend gives it.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/passes.bend as Ps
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
  Ck.Rule{0n, Nil{}, Nil{}, Nil{}, Some{as}}

# as are the addresses of frames of d, each above the one before, as Forks.at of ./lanes_block.bend. w: the word of the frames of d, in the memory m
def News(as: List<&2, Nat>, +d: Ss.Call, +m: Words(), +w: Nt.Wd, +k: Nat) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      Hp.Ex(Fl.Frame, f => Hp.Ex(S.Frames(), fs => Gc.And(N.On(S.Call.frames(d), Con{f, fs}), Gc.And(Gc.Le(k, List.length(&2, Fl.Frame, fs)),
        Gc.And({Ck.Adr(N.Frame.down(Nat.sub(List.length(&2, Fl.Frame, S.Call.frames(d)), 1n+List.length(&2, Fl.Frame, fs)), m, w), 0n) == a : Nat}, News(rest, d, m, w, 1n+List.length(&2, Fl.Frame, fs)))))))

# the function f with the words ws has the code c
def Code.is(+gs: Funs(), +f: Nt.Fn, +ws: Words(), +c: Nt.Ins) -> Data:
  {Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}

# from the function f to the function f1, by no step or by some functions that make no frame
def Without(+gs: Funs(), +n: Nat, +f: Nt.Fn, +ws: Words(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Words(), +t: Nt.State) -> Data:
  Gc.Alt(Gc.And({n == j : Nat}, Gc.And({f == f1 : Nt.Fn}, Gc.And({ws == us : Words()}, {s == t : Nt.State}))),
    Hp.Ex(Nt.Ins, c => Gc.And(Code.is(gs, f, ws, c), Pc.Passes(Frames.only(Nil{}), n, c, ws, s, gs, Ps.Stop{j, f1, us, t}))))

# The run of o with the words ws from the state s, which comes to o2 with the words us in the state t where the call d is, comes there from a function f1 at once. f1 makes frames of d alone, and what is before it makes none. m: the memory of t
def Next.call(+gs: Funs(), +n: Nat, +o: Ss.Go, +ws: Words(), +s: Nt.State, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +us: Words(), +t: Nt.State, +m: Words()) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Fn, f2 => Hp.Ex(Nat, j1 => Hp.Ex(Nt.Fn, f1 => Hp.Ex(Words(), vs => Hp.Ex(Nt.State, s1 => Hp.Ex(Nt.Ins, c => Hp.Ex(List<&2, Nat>, as =>
    Gc.And(Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, {Ss.Go.fn(o2) == Some{f2} : Maybe<&2, Nt.Fn>}), Gc.And(Without(gs, n, f, ws, s, j1, f1, vs, s1), Gc.And(Code.is(gs, f1, vs, c),
      Gc.And({Hc.run(Frames.only(as), j1, c, vs, s1, gs) == Ho.tail(j, f2, us, t) : Nt.Res}, News(as, d, m, N.Call.word(d, us), 0n)))))))))))))

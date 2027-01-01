# The limit of a program
# ======================
#
# A driver that is free has its most pages, and the program stays in them: at most l words live in the turn that starts at s, and no block asks for more than m0. The state says this limit, and the source of the program gives it.
# Bound is a part of M.Right of ./lanes_main.bend, and a premise of Next.law of ./lanes_solo_call.bend. Without it a program may leave its limit, and then the state of the next call, which speaks of the limit, is false.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/run_memory.bend as Rm
import ../../tuning.bend as Tn
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# the limit q leaves 16 pages of the most that there are
def Leaves(q: Gc.Lim, +max: Nat) -> Data:
  match q:
    case Gc.Lim.none{}:
      Unit
    case Gc.Lim.most{+l, +m}:
      Gc.Le(Nat.add(Gc.Need.words(Tn.layout(), l, m), Nat.mul(16n, Nt.Page.words())), Nat.mul(max, Nt.Page.words()))

def Ends(s: Fl.Step) -> Data:
  match s:
    case Fl.Step.next{_}:
      Empty
    case _:
      Unit

# The turn that starts at s ends, and never has more than l words on the way
def Lives(+bs: S.Blocks(), +s: Fl.Step, +l: Nat) -> Data:
  Hp.Ex(Nat, n => Gc.And(Ends(Fl.State.run(n, bs, s)), Gc.Le(Fs.Run.words(n, bs, s), l)))

# THE LIMIT of the program: l words that live, and m0 that one block asks for
def Limited(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +l: Nat, +m0: Nat) -> Data:
  Gc.And(Gc.And({Ss.Fix.q(fx) == Rm.Bounds(l, m0) : Gc.Lim}, Gc.And(Gc.Lim.grants(Tn.layout(), Ss.Fix.q(fx), Ss.Fix.max(fx), Nil{}), Leaves(Ss.Fix.q(fx), Ss.Fix.max(fx)))), Gc.And(Gc.Le(Fs.Blocks.room(N.Prog.blocks(g)), m0), Lives(N.Prog.blocks(g), s, l)))

# what is true of each program: the state says no limit, or the program stays in it
def Bound(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> Data:
  Gc.Alt({Ss.Fix.q(fx) == Gc.Lim.none{} : Gc.Lim}, Hp.Ex(Nat, l => Hp.Ex(Nat, m => Limited(g, fx, s, l, m))))

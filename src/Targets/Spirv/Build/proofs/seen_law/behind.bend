# The rule that leaves the watched words, and when a call goes to the collector
# =============================================================================
#
# The body of a call, behind its room test, touches none of the watched words: ./behind_law.bend. Only a collection does, and it is over before the body starts.

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Lw9
import ../lanes_block.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Flow/impl.bend as Fl

# The watched words
# -----------------

# the rule own9 without the 960 words from its first word on, which are the watched ones: it has four words before them
def Behind(own9: Gv9.Wide) -> Gv9.Wide:
  match own9:
    case Gv9.Wide{Lw9.Low{+first, +shut, +cap}, +seen, +pg, +n9}:
      Gv9.Wide{Lw9.Low{Nat.add(960n, first), shut, 1n+cap}, seen, pg, n9}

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

# the run of o comes to the body of its function with n1 steps and the words ws1 in the memory h1: at once, or by a collection, which starts the function again
def Starts(b: Bool, +own9: Gv9.Wide, +x: Ss.Fix, +p: Me0.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +h1: Ss.Here, +n1: Nat, +ws1: Me0.Words()) -> Data:
  match b:
    case False{}:
      Gc.And({n1 == n : Nat}, Gc.And({h1 == h : Ss.Here}, {ws1 == ws : Me0.Words()}))
    case True{}:
      Gc.And({n == 2n+n1 : Nat}, Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Ins, c => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, Gc.And({Nt.Fun.code(Nt.Fun.find(Me0.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>},
        Gv9.Passes(own9, n, c, ws, Me0.Lane.state(p, h), Me0.Lane.fs(x), Ps.Stop{n1, f, ws1, Me0.Lane.state(p, h1)}))))))

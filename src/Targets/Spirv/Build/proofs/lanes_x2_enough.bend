# X2: how many turns are enough for a run with one lane
# =====================================================
#
# The program q, the input i and the responses rs. Only what the numbers are, as data: that they are enough is in ./lanes_x2_rest.bend

import Base
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/Naive/turns.bend as Nw
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/spec.bend as Ls
import ../../Link/proofs/session.bend as Ss
import ./lanes_session.bend as Ses
import ./alone_x2.bend as Ax

def Bs() -> Data:
  List<&2, List<&2, Word(8n)>>

# when the run in Native takes f steps, the machine takes so many
def Whole(+q: Fs.Prog, +rs: Bs(), +f: Nat) -> Nat:
  Nat.add(91n, Ss.TurnsBound(rs, Ses.Fb(Ax.Src(q), f)))

# f steps are enough in Native. free: whether the driver has no limits. Then it has the memory that the program needs; else Flow says the trace
def Ended(free: Bool, +q: Fs.Prog, +i: List<&2, Word(8n)>, +rs: Bs(), +pages: Word(64n), +f: Nat) -> Data:
  match free:
    case True{}:
      Hp.Ex(Sn.Session.Trace, tr => {Ax.Low(f, q, i, rs, Ls.Pages(pages), Nil{}) == Nw.Trace.end(tr) : Nt.End})
    case False{}:
      Hp.Ex(Sn.Session.Trace, tr => Hp.Ex(Nat, m => Gc.And({Fs.Flow.run(m, q, i, rs) == Nw.Trace.end(tr) : Nt.End}, {f == Ax.Steps(m, q, i, rs) : Nat})))

def Counted(+free: Bool, +q: Fs.Prog, +i: List<&2, Word(8n)>, +rs: Bs(), +pages: Word(64n), +n: Nat) -> Data:
  Hp.Ex(Nat, f => Gc.And({n == Whole(q, rs, f) : Nat}, Ended(free, q, i, rs, pages, f)))

# n turns of the machine are enough from the start on. c: whether it is known that the run ends. A driver with limits may run a program that never ends
def Enough(free: Bool, c: Maybe<&2, Nat>, +q: Fs.Prog, +i: List<&2, Word(8n)>, +rs: Bs(), +pages: Word(64n), +n: Nat) -> Data:
  match free c:
    case True{} _:
      Counted(True{}, q, i, rs, pages, n)
    case False{} Some{_}:
      Counted(False{}, q, i, rs, pages, n)
    case False{} None{}:
      Unit

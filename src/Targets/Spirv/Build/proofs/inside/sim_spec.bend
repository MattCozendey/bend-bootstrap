# How a call or a code ends when Flow is in one block all the time
# ================================================================
#
# Ends.call and Ends of Compiler/Select/proofs/sim_spec.bend, with Goes in place of Path: no step before the last state leaves the block. The other files of
# this folder but sim_path.bend are copies of those of Select/proofs that say something of Ends. A script made them, and nothing in them is new.

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/lanes_flag.bend as Fg

def Path(+i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State) -> Data:
  Fg.Goes(i, bs, t, s)

def Ends.call(+x: Ss.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, c => Hp.Ex(Nat, p => Gc.And(Path(i, Ss.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step}, Gc.And({Ss.Tail.call(s) == Some{c} : Maybe<&2, Ss.Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), Ss.Is.call(x, c, p, r)))))))))

def Ends(+x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.wrong(x, t), Gc.Alt(Ss.Ends.stuck(x, t, r), Gc.Alt(Ss.Ends.more(b, n, r), Gc.Alt(Ss.Ends.memory(x, t, r), Ends.call(x, k, n, t, r)))))

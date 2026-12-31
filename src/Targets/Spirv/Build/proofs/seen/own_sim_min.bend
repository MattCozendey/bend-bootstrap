# sim_min.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def loc.eq(+own9: Ow.Own, +l: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, ew: {w == y : Nt.Wd}, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, l), Nt.Exp.loc{i}, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, l), Nt.Exp.loc{i}, ls) == Some{y} : Maybe<&2, Nt.Wd>}:
  %ew : {Gv9.State.exp(own9, SsQ.Here.state(own9, l), Nt.Exp.loc{i}, ls) == Some{_} : Maybe<&2, Nt.Wd>}
  g

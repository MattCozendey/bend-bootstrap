# sim_pt.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as Me0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def Pt.eval(+own9: Ow.Own, +p: Me9.Pt, b: Fl.Atom) -> Maybe<&2, Nt.Wd>:
  Gv9.State.exp(own9, Me0.Pt.state(own9, p), Me9.Pt.exp(p, b), Me9.Pt.ls(p))

# sim_ctor.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./own_sim_atoms.bend as SaQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss

def atoms.held(+own9: Ow.Own, p: Sp.Pt, -as: List<&2, Fl.Atom>, -vs: Fl.Val, w: SaQ0.Atoms.word(own9, p, as, vs)) -> Ss.T(Re.Val.is_good(vs, Re.Place.held{})):
  match p w:
    case Sp.Pt{_, _, _, _, _, _, _} Tuple{good, _}:
      good

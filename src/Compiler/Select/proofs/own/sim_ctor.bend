# sim_ctor.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_ctor.bend as Me9
import ./sim_val.bend as SvQ
import ../../../Flow/impl.bend as Fl
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../sim_pt.bend as Sp
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ./sim_atoms.bend as SaQ
import ./sim_pt.bend as SpQ
import ./sim_end.bend as SnQ
import ./sim_test.bend as StQ
import ./sim_two.bend as SwQ
import ./sim_call.bend as ScQ
import ./sim_op.bend as SoQ

def some.word(+own9: Ow.Own, +v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, term: Ss.T(Fl.Val.is_term(v)), holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}:
  Me9.some.of(v, w, term, SvQ.tree.word(own9, Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def all.nil(+own9: Ow.Own, h: Ss.Here) -> SsQ.Here.all(own9, h, Gc.Tree.nil{}, Nil{}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Unit{}

def atoms.held(+own9: Ow.Own, p: Sp.Pt, -as: List<&2, Fl.Atom>, -vs: Fl.Val, w: SaQ.Atoms.word(own9, p, as, vs)) -> Ss.T(Re.Val.is_good(vs, Re.Place.held{})):
  match p w:
    case Sp.Pt{_, _, _, _, _, _, _} Tuple{good, _}:
      good

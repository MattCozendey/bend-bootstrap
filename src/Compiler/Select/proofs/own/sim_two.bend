# sim_two.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_val.bend as SvQ
import ./sim_pt.bend as SpQ
import ./sim_end.bend as SnQ
import ./sim_test.bend as StQ

def test.two(+own9: Ow.Own, h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +i: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Nt.Wd, +b: Bool, g1: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  g2: {Nt.State.exp(SsQ.Here.state(own9, h), i, ls) == Some{u} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(o, w, u) == Some{b} : Maybe<&2, Bool>}) -> {Nt.State.test(SsQ.Here.state(own9, h), o, e, i, ls) == Some{b} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), e, ls), Some{w}, g1) : {Nt.Exp.test.run(o, _, Nt.State.exp(Ow.state(own9, m, r, g0), i, ls)) == Some{b} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), i, ls), Some{u}, g2) : {Nt.Exp.test.run(o, Some{w}, _) == Some{b} : Maybe<&2, Bool>}
      t

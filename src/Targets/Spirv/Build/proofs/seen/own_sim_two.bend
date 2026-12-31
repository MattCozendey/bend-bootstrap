# sim_two.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def test.two(+own9: Ow.Own, h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +i: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Nt.Wd, +b: Bool, g1: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  g2: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), i, ls) == Some{u} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(o, w, u) == Some{b} : Maybe<&2, Bool>}) -> {Gv9.State.test(own9, SsQ.Here.state(own9, h), o, e, i, ls) == Some{b} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), e, ls), Some{w}, g1) : {Nt.Exp.test.run(o, _, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), i, ls)) == Some{b} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), i, ls), Some{u}, g2) : {Nt.Exp.test.run(o, Some{w}, _) == Some{b} : Maybe<&2, Bool>}
      t

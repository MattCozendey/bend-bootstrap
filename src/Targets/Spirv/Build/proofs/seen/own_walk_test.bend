# walk_test.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/walk_test.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def kept.exp(+own9: Ow.Own, h: Ss.Here, +a: Nt.Exp, +x: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +ga: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), a, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Sl.Exp.kept(a, x), ls) == Me9.Keep(w, Gv9.State.exp(own9, SsQ.Here.state(own9, h), x, ls)) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      +st = SsQ.Here.state(own9, Ss.Here{m, r, g, new, old})
      +mx = {Gv9.State.exp(own9, st, x, ls) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, st, a, ls), Some{w}, ga) : {Me9.When(Nt.Exp.test.run(Nt.Test.data{}, _, Me9.None1()), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.arr{}, _, Me9.None1()), Me9.Nil1(), mx)) == Me9.Keep(w, mx) : Maybe<&2, Nt.Wd>}
      {==}

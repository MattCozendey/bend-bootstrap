# sim_seen.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/sim_seen.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def seen.run(+own9: Ow.Own, t: Sl.Tree, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +w: Nt.Wd, g: {Gv9.Exp.run(own9, e, ls, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}, known: Me0.Is.known(w)) ->
  {Gv9.Exp.run(own9, Sl.Exp.seen(t, e), ls, m, gs, pages) == Some{Me0.Seen(t, w)} : Maybe<&2, Nt.Wd>}:
  match t:
    case Sl.Tree.none{}:
      g
    case Sl.Tree.leaf{}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.Exp.run(own9, e, ls, m, gs, pages), Some{w}, g) : {Me0.Run(_) == Some{Me0.Tree.seen(w)} : Maybe<&2, Nt.Wd>}
      Me0.run.is(w, known)
    case Sl.Tree.node{}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.Exp.run(own9, e, ls, m, gs, pages), Some{w}, g) : {Me0.Run(_) == Some{Me0.Tree.seen(w)} : Maybe<&2, Nt.Wd>}
      Me0.run.is(w, known)

# sim_min.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def last.test(+own9: Ow.Own, s: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, g: {Nt.Wds.get(ls, i) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.test(own9, s, Nt.Test.none{}, Nt.Exp.loc{i}, Sl.Exp.any(), ls) == Some{True{}} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Some{Nt.Wd.none{}}, g) : {Nt.Exp.test.run(Nt.Test.none{}, _, Some{Nt.Wd.none{}}) == Some{True{}} : Maybe<&2, Bool>}
      {==}

def imm.exp(+own9: Ow.Own, s: Nt.State, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Gv9.State.exp(own9, s, Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

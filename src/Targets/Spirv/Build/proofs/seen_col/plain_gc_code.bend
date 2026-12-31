# gc_code.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ./plain_gc_steps.bend as St0
import ../../../../../Compiler/Runtime/proofs/gc_code.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sl

def none.ends(+own9: Gv9.Low, +p: Nat, +ls: List<&2, Nt.Wd>, +j: Nat, +v: Nt.Wd, +d: Nt.Ins, t: Nt.State, +fs: List<&2, Nt.Fun>, +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.Ins.run(own9, 1n+p, Rt.If1(Nt.Test.none{}, Rt.L(j), Rt.Ret(v), d), ls, t, fs) == Nt.Res.ret{v, t} : Nt.Res}:
  match t:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      St0.if.yes(own9, p, Nt.Test.none{}, Rt.L(j), Sl.Exp.any(), Rt.Ret(v), d, ls, Nt.State{m, gs, pages, max, oks}, fs, Me0.test.get(Nt.Test.none{}, Nt.Wds.get(ls, j), Nt.Wd.none{}, True{}, at, {==}))

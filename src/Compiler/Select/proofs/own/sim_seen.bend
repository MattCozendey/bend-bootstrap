# sim_seen.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_seen.bend as Me9
import ../../impl.bend as Sl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_val.bend as SvQ
import ./sim_node.bend as NdQ

def seen.exp(+own9: Ow.Own, +t: Sl.Tree, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, known: Me9.Is.known(w)) -> {Nt.State.exp(SsQ.Here.state(own9, h), Sl.Exp.seen(t, e), ls) == Some{Me9.Seen(t, w)} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      Me9.seen.run(t, e, ls, m, Ow.regs(own9, r), Hp.Eng.pages(g0), w, g, known)

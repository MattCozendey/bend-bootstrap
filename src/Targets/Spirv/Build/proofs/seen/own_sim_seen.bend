# sim_seen.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./plain_sim_seen.bend as Me90
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/sim_seen.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def seen.exp(+own9: Ow.Own, +t: Sl.Tree, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, known: Me9.Is.known(w)) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Sl.Exp.seen(t, e), ls) == Some{Me9.Seen(t, w)} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      Me90.seen.run(own9, t, e, ls, m, Ow.regs(own9, r), Hp.Eng.pages(g0), w, g, known)

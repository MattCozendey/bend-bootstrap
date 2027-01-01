# sim_pt.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss

def At(+own9: Ow.Own, +x: Ss.Fix, +p: Me9.Pt, +a: Nat) -> Data:
  Gc.And(SsQTz.Here.live(own9, x, Me9.Pt.h(p)), Gc.And(Ss.Here.room(Me9.Pt.h(p), a), Gc.And({List.length(&2, Nt.Wd, Me9.Pt.ls(p)) == Me9.Pt.n(p) : Nat}, Gc.And(SeQ.Env.rel(own9, Me9.Pt.e(p), Me9.Pt.env(p), 0n, Me9.Pt.ls(p), Me9.Pt.h(p)),
    Gc.And(SeQ.Exp.holds(own9, Me9.Pt.k(p), Re.Frames.tree(Me9.Pt.fs(p)), Me9.Pt.ls(p), Me9.Pt.h(p)), Gc.And(Ss.T(Re.Val.is_good(Me9.Pt.e(p), Re.Place.held{})), Ss.T(SgQ.Frames.good(own9, Me9.Pt.fs(p)))))))))

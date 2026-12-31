# sim_local.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ./own_sim_pt.bend as SpQ0
import ../../../../../Compiler/Select/proofs/own/sim_local.bend as Me0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_local.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane_tops.bend as Tp

def at.set(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, +i: Nat, +w: Nt.Wd, +v: Fl.Val, +ev: {Fl.Val.at(Sp.Pt.e(pt), i) == Some{v} : Maybe<&2, Fl.Val>}, load: Ss.T(Me9.Is.load(Sl.Env.at(Sp.Pt.env(pt), i))), +holds: SeQ.Exp.holds(own9, Sp.Pt.loc(pt), Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt)),
  at: SpQ0.At(own9, top9, x, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), room)) -> SpQ0.At(own9, top9, x, Sp.Pt{Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt)}, room):
  match at:
    case Tuple{live, Tuple{r, Tuple{len, Tuple{+rel, Tuple{top, good}}}}}:
      (live, (r, (len, (Me0.set.rel(own9, Sp.Pt.e(pt), i, Sp.Pt.env(pt), i, Sp.Pt.loc(pt), 0n, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), v, (%K.add.zero(i) : Gc.Lt(_, Se.Env.size(Sp.Pt.env(pt))); Me0.level.lt(own9, Sp.Pt.e(pt), i, Sp.Pt.env(pt), 0n, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), v, ev, rel)),
        Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)), ev, Me9.at.same(Sp.Pt.env(pt), i, Sp.Pt.loc(pt), load), holds, rel), (top, good)))))

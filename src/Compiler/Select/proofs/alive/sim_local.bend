# sim_local.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../sim_local.bend as Me9
import ./sim_pt.bend as SpQ
import ../../impl.bend as Sl
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_pt.bend as Sp
import ../../../Native/impl.bend as Nt
import ../sim_env.bend as Se
import ../rel.bend as Re
import ../../../../Shared/proofs/kit.bend as K
import ./sim_spec.bend as SsQ
import ./sim_heap.bend as ShQ
import ./sim_env.bend as SeQ
import ./sim_end.bend as SnQ
import ./sim_atoms.bend as SaQ

def at.set(+x: Ss.Fix, +room: Nat, +pt: Sp.Pt, +i: Nat, +w: Nt.Wd, +v: Fl.Val, +ev: {Fl.Val.at(Sp.Pt.e(pt), i) == Some{v} : Maybe<&2, Fl.Val>}, load: Ss.T(Me9.Is.load(Sl.Env.at(Sp.Pt.env(pt), i))), +holds: Se.Exp.holds(Sp.Pt.loc(pt), Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt)),
  at: SpQ.At(x, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), room)) -> SpQ.At(x, Sp.Pt{Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt)}, room):
  match at:
    case Tuple{live, Tuple{r, Tuple{len, Tuple{+rel, Tuple{top, good}}}}}:
      (live, (r, (len, (Me9.set.rel(Sp.Pt.e(pt), i, Sp.Pt.env(pt), i, Sp.Pt.loc(pt), 0n, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), v, (%K.add.zero(i) : Gc.Lt(_, Se.Env.size(Sp.Pt.env(pt))); Me9.level.lt(Sp.Pt.e(pt), i, Sp.Pt.env(pt), 0n, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), v, ev, rel)),
        Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)), ev, Me9.at.same(Sp.Pt.env(pt), i, Sp.Pt.loc(pt), load), holds, rel), (top, good)))))

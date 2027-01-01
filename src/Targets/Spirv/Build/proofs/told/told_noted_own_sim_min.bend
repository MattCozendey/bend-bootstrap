# own_sim_min.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane_tops.bend as Tp

def new.get(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, -a: Nat, p0: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, p0, a), +w: Nt.Wd) -> {Nt.Wds.get(Nt.Wds.snoc(Sp.Pt.ls(p0), w), Sp.Pt.n(p0)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p0 at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      %len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}
      Se.get.last(ls, w)

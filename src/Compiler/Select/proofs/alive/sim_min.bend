# sim_min.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_pt.bend as SpQ
import ../sim_spec.bend as Ss
import ../sim_pt.bend as Sp
import ../../../Native/impl.bend as Nt
import ../sim_env.bend as Se
import ./sim_spec.bend as SsQ
import ./sim_env.bend as SeQ
import ./sim_end.bend as SnQ
import ./sim_atoms.bend as SaQ
import ./sim_tail.bend as TlQ

def new.get(+x: Ss.Fix, -a: Nat, p0: Sp.Pt, at: SpQ.At(x, p0, a), +w: Nt.Wd) -> {Nt.Wds.get(Nt.Wds.snoc(Sp.Pt.ls(p0), w), Sp.Pt.n(p0)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p0 at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      %len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}
      Se.get.last(ls, w)

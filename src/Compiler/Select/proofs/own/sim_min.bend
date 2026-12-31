# sim_min.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_pt.bend as SpQ
import ../sim_pt.bend as Sp
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../sim_env.bend as Se
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_spec.bend as SsQ
import ./sim_val.bend as SvQ
import ./sim_env.bend as SeQ
import ./sim_end.bend as SnQ
import ./sim_test.bend as StQ
import ./sim_atoms.bend as SaQ
import ./sim_tail.bend as TlQ

def new.get(+own9: Ow.Own, +x: Ss.Fix, -a: Nat, p0: Sp.Pt, at: SpQ.At(own9, x, p0, a), +w: Nt.Wd) -> {Nt.Wds.get(Nt.Wds.snoc(Sp.Pt.ls(p0), w), Sp.Pt.n(p0)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p0 at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      %len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}
      Se.get.last(ls, w)

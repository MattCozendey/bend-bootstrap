# sim_min.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_pt.bend as SpQ
import ../sim_env.bend as Se
import ../sim_pt.bend as Sp
import ./sim_val.bend as SvQ
import ./sim_env.bend as SeQ
import ./sim_end.bend as SnQ
import ./sim_test.bend as StQ
import ./sim_two.bend as SwQ
import ./sim_call.bend as ScQ
import ./sim_atoms.bend as SaQ
import ./sim_tail.bend as TlQ

def loc.eq(+own9: Ow.Own, +l: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, ew: {w == y : Nt.Wd}, g: {Nt.State.exp(SsQ.Here.state(own9, l), Nt.Exp.loc{i}, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(SsQ.Here.state(own9, l), Nt.Exp.loc{i}, ls) == Some{y} : Maybe<&2, Nt.Wd>}:
  %ew : {Nt.State.exp(SsQ.Here.state(own9, l), Nt.Exp.loc{i}, ls) == Some{_} : Maybe<&2, Nt.Wd>}
  g

def new.get(+own9: Ow.Own, +x: Ss.Fix, -a: Nat, p0: Sp.Pt, at: SpQ.At(own9, x, p0, a), +w: Nt.Wd) -> {Nt.Wds.get(Nt.Wds.snoc(Sp.Pt.ls(p0), w), Sp.Pt.n(p0)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p0 at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      %len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}
      Se.get.last(ls, w)

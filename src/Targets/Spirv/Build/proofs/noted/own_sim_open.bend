# sim_open.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ./own_sim_pt.bend as SpQ0
import ./own_sim_atoms.bend as SaQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../lane_tops.bend as Tp

def one.at(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, +at: SpQ0.At(own9, top9, x, pt, room), +u: Fl.Val, +w1: Nt.Wd, holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), w1), g1: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) ->
  SpQ0.At(own9, top9, x, Sp.Pt.value(Sp.Pt.local(pt, w1, Sp.Pt.h(pt)), Sp.Pt.loc(pt), u), room):
  +p1 = Sp.Pt.local(pt, w1, Sp.Pt.h(pt))
  SpQ0.at.value(own9, top9, x, room, p1, SpQ0.at.local(own9, top9, x, 0n, room, pt, at, w1, Sp.Pt.h(pt), SaQ0.at.live(own9, top9, x, room, pt, at), ShQ.after.refl(own9, Sp.Pt.h(pt))), Sp.Pt.loc(pt), u, SpQ0.at.last(own9, top9, x, room, pt, at, w1, Sp.Pt.h(pt), Re.Tree.of(u), holds), g1)

def get.new(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ0.At(own9, top9, x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(SsQ.Here.state(own9, i), Sp.Pt.loc(p), Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      SeQ.exp.loc(own9, i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

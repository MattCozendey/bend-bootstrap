# sim_open.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_pt.bend as SpQ
import ./sim_atoms.bend as SaQ
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../sim_pt.bend as Sp
import ../sim_heap.bend as Sh
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ./sim_spec.bend as SsQ
import ./sim_array.bend as SyQ
import ../../impl.bend as Sl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_env.bend as Se
import ../../../Runtime/proofs/arr_half.bend as Af
import ./sim_heap.bend as ShQ
import ./sim_row.bend as SwQ
import ./sim_env.bend as SeQ
import ./sim_end.bend as SnQ
import ./sim_flat.bend as SfQ
import ./sim_node.bend as NdQ

def one.at(+x: Ss.Fix, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, room), +u: Fl.Val, +w1: Nt.Wd, holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), w1), g1: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) ->
  SpQ.At(x, Sp.Pt.value(Sp.Pt.local(pt, w1, Sp.Pt.h(pt)), Sp.Pt.loc(pt), u), room):
  +p1 = Sp.Pt.local(pt, w1, Sp.Pt.h(pt))
  SpQ.at.value(x, room, p1, SpQ.at.local(x, 0n, room, pt, at, w1, Sp.Pt.h(pt), SaQ.at.live(x, room, pt, at), Sh.after.refl(Sp.Pt.h(pt))), Sp.Pt.loc(pt), u, SpQ.at.last(x, room, pt, at, w1, Sp.Pt.h(pt), Re.Tree.of(u), holds), g1)

def half.word(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Fl.Val, +v: Fl.Val, +z: Fl.Val, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w),
  +at: {Hp.Tree.at(Re.Val.tree(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), Af.Half.i(first)) == Some{Re.Tree.of(z)} : Maybe<&2, Gc.Tree>}) -> Se.Evals(Sl.Exp.half(l, first), Re.Tree.of(z), ls, h):
  SyQ.half(x, fine, h, live, first, l, ls, w, Fl.Val.is_data(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), Re.Val.tree(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), Re.Tree.of(z), Sp.tree.value(z), g, holds, at)

def get.new(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ.At(x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(Ss.Here.state(i), Sp.Pt.loc(p), Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      Se.exp.loc(i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

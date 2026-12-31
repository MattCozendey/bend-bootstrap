# sim_open.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_pt.bend as SpQ
import ./sim_atoms.bend as SaQ
import ./sim_heap.bend as ShQ
import ../../../Flow/impl.bend as Fl
import ../rel.bend as Re
import ../sim_pt.bend as Sp
import ./sim_env.bend as SeQ
import ./sim_array.bend as SyQ
import ../../../Runtime/proofs/arr_half.bend as Af
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../impl.bend as Sl
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../sim_flat.bend as Sf
import ../sim_open.bend as Me9
import ../sim_env.bend as Se
import ./sim_row.bend as SwQ
import ./sim_val.bend as SvQ
import ./sim_end.bend as SnQ
import ./sim_test.bend as StQ
import ./sim_call.bend as ScQ
import ./sim_flat.bend as SfQ
import ./sim_node.bend as NdQ

def get.loc(+own9: Ow.Own, h: Ss.Here, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def one.at(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, room), +u: Fl.Val, +w1: Nt.Wd, holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), w1), g1: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) ->
  SpQ.At(own9, x, Sp.Pt.value(Sp.Pt.local(pt, w1, Sp.Pt.h(pt)), Sp.Pt.loc(pt), u), room):
  +p1 = Sp.Pt.local(pt, w1, Sp.Pt.h(pt))
  SpQ.at.value(own9, x, room, p1, SpQ.at.local(own9, x, 0n, room, pt, at, w1, Sp.Pt.h(pt), SaQ.at.live(own9, x, room, pt, at), ShQ.after.refl(own9, Sp.Pt.h(pt))), Sp.Pt.loc(pt), u, SpQ.at.last(own9, x, room, pt, at, w1, Sp.Pt.h(pt), Re.Tree.of(u), holds), g1)

def half.word(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Fl.Val, +v: Fl.Val, +z: Fl.Val, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w),
  +at: {Hp.Tree.at(Re.Val.tree(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), Af.Half.i(first)) == Some{Re.Tree.of(z)} : Maybe<&2, Gc.Tree>}) -> SeQ.Evals(own9, Sl.Exp.half(l, first), Re.Tree.of(z), ls, h):
  SyQ.half(own9, x, fine, h, live, first, l, ls, w, Fl.Val.is_data(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), Re.Val.tree(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), Re.Tree.of(z), Sp.tree.value(z), g, holds, at)

def leaf.open(+own9: Ow.Own, h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{t, d, zs}, w)) -> Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, Sf.Here.mem(h), w), ShQ.Here.cell(own9, h, t, d, zs, w)):
  match h:
    case Ss.Here{+mm, _, _, +new, +old}:
      Ow.open(own9, t, d, zs, mm, new, old, w, holds)

def leaf.pointer(+own9: Ow.Own, h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, c: ShQ.Here.cell(own9, h, t, d, zs, w)) -> {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+mm, _, _, +new, +old}:
      Me9.ptr.is(t, d, w, Ow.pointer(own9, t, d, zs, mm, new, old, w, c))

def get.new(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ.At(own9, x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(SsQ.Here.state(own9, i), Sp.Pt.loc(p), Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      SeQ.exp.loc(own9, i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

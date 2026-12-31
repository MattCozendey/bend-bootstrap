# tree_kit.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../tree_kit.bend as Me9
import ./sim_heap.bend as ShQ
import ../../impl.bend as Sl
import ../tree_view.bend as Tv
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_pt.bend as Sp
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../walk_val.bend as W
import ../sim_array.bend as Ar
import ../../../Runtime/proofs/arr_half.bend as Af
import ./sim_array.bend as ArQ
import ./sim_pt.bend as SpQ
import ./sim_open.bend as SoQ
import ./rt_kit.bend as RkQ
import ./tree_spec.bend as TsQ
import ./tree_view.bend as TvQ

def leaf.part(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +u: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: Ss.Here.holds(h, Re.Tree.of(W.Leaf(u)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: Me9.Exp.is(h, e, ls, w)) -> Me9.Part(h, Nt.Exp.load{e, 0n}, ls, u):
  +d = Fl.Val.is_data(W.Leaf(u))
  +zs = {Gc.Tree.con{Re.Tree.of(u), Gc.Tree.nil{}} : Gc.Tree}
  ShQ.load.cell(x, fine, h, live, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, Me9.solid.of(h, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, deep, holds), 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), e, ls, g)

def node.part(b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: Ss.Here.holds(h, Re.Tree.of(W.Node(a, c)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: Me9.Exp.is(h, e, ls, w)) -> Me9.Part(h, Nt.Exp.load{e, Af.Half.i(b)}, ls, Me9.Side(b, a, c)):
  match b:
    case True{}:
      ShQ.load.cell(x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, Me9.solid.of(h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, deep, holds), 0n, Re.Tree.of(a), {==}, Sp.tree.value(a), e, ls, g)
    case False{}:
      ShQ.load.cell(x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, Me9.solid.of(h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, deep, holds), 1n, Re.Tree.of(c), {==}, Sp.tree.value(c), e, ls, g)

def node.half(b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, holds: Ss.Here.holds(h, Re.Tree.of(W.Node(a, c)), w), +l: Nat, +ls: List<&2, Nt.Wd>, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) -> Me9.Part(h, Sl.Exp.half(l, b), ls, Me9.Side(b, a, c)):
  match b:
    case True{}:
      ArQ.half(x, fine, h, live, True{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), Re.Tree.of(a), Sp.tree.value(a), g, holds, {==})
    case False{}:
      ArQ.half(x, fine, h, live, False{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), Re.Tree.of(c), Sp.tree.value(c), g, holds, {==})

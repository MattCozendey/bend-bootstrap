# tree_kit.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Select/proofs/own/tree_kit.bend as MeTz
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/tree_view.bend as Tv
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ../../../../../Compiler/Runtime/proofs/arr_half.bend as Af
import ../../../../../Compiler/Select/proofs/sim_array.bend as Ar
import ../../../../../Compiler/Select/proofs/tree_kit.bend as Me9
import ./told_own_sim_array.bend as ArQTz

def leaf.part(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +u: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Leaf(u)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: MeTz.Exp.is(own9, h, e, ls, w)) -> MeTz.Part(own9, h, Nt.Exp.load{e, 0n}, ls, u):
  +d = Fl.Val.is_data(W.Leaf(u))
  +zs = {Gc.Tree.con{Re.Tree.of(u), Gc.Tree.nil{}} : Gc.Tree}
  ShQTz.load.cell(own9, x, fine, h, live, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, MeTz.solid.of(own9, h, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, deep, holds), 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), e, ls, g)

def node.part(+own9: Ow.Own, b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Node(a, c)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: MeTz.Exp.is(own9, h, e, ls, w)) -> MeTz.Part(own9, h, Nt.Exp.load{e, Af.Half.i(b)}, ls, Me9.Side(b, a, c)):
  match b:
    case True{}:
      ShQTz.load.cell(own9, x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, MeTz.solid.of(own9, h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, deep, holds), 0n, Re.Tree.of(a), {==}, Sp.tree.value(a), e, ls, g)
    case False{}:
      ShQTz.load.cell(own9, x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, MeTz.solid.of(own9, h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, deep, holds), 1n, Re.Tree.of(c), {==}, Sp.tree.value(c), e, ls, g)

def node.half(+own9: Ow.Own, b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Node(a, c)), w), +l: Nat, +ls: List<&2, Nt.Wd>, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) -> MeTz.Part(own9, h, Sl.Exp.half(l, b), ls, Me9.Side(b, a, c)):
  match b:
    case True{}:
      ArQTz.half(own9, x, fine, h, live, True{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), Re.Tree.of(a), Sp.tree.value(a), g, holds, {==})
    case False{}:
      ArQTz.half(own9, x, fine, h, live, False{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), Re.Tree.of(c), Sp.tree.value(c), g, holds, {==})

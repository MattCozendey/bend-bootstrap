# tree_kit.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../tree_kit.bend as Me9
import ./sim_val.bend as SvQ
import ../sim_pt.bend as Sp
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../tree_view.bend as Tv
import ../rel.bend as Re
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../impl.bend as Sl
import ../tree_flow.bend as Tf
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ./sim_heap.bend as ShQ
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../walk_val.bend as W
import ../sim_array.bend as Ar
import ../../../Runtime/proofs/arr_half.bend as Af
import ./sim_array.bend as ArQ
import ./sim_pt.bend as SpQ
import ./sim_open.bend as SoQ
import ./sim_test.bend as StQ
import ./rt_kit.bend as RkQ
import ./tree_spec.bend as TsQ
import ./tree_view.bend as TvQ

def celled(+own9: Ow.Own, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +term: Ss.T(Fl.Val.is_term(v)), deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> Me9.Celled(v, w):
  Me9.celled.at(v, w, term, deep, SvQ.tree.word(own9, Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def kind(+own9: Ow.Own, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> Me9.Sort(v, w):
  +c = {celled(own9, h, v, w, term, deep, holds) : Me9.Celled(v, w)}
  Me9.kind.of(Tf.Is(v, Sl.Name.leaf(), 1n), Tf.Is(v, Sl.Name.node(), 2n), v, w, good, {==}, {==}, Me9.exact.of(v, w, Sl.Name.leaf(), 1n, term, c), Me9.exact.of(v, w, Sl.Name.node(), 2n, term, c))

def solid.open(+own9: Ow.Own, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, deep: Tv.Deep(w), o: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, w), Ow.Cell(own9, t, d, zs, m, new, old, w))) -> Ow.Cell(own9, t, d, zs, m, new, old, w):
  match o:
    case Inl{f}:
      Me9.flat.arr(t, d, zs, m, w, Ow.Cell(own9, t, d, zs, m, new, old, w), deep, f)
    case Inr{c}:
      c

def solid.of(+own9: Ow.Own, h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{t, d, zs}, w)) -> ShQ.Here.cell(own9, h, t, d, zs, w):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      solid.open(own9, t, d, zs, m, new, old, w, deep, Ow.open(own9, t, d, zs, m, new, old, w, holds))

def Part(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +u: Fl.Val) -> Data:
  Hp.Ex(Nt.Wd, y => Gc.And(Me9.Exp.is(h, e, ls, y), SsQ.Here.holds(own9, h, Re.Tree.of(u), y)))

def leaf.part(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +u: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Leaf(u)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: Me9.Exp.is(h, e, ls, w)) -> Part(own9, h, Nt.Exp.load{e, 0n}, ls, u):
  +d = Fl.Val.is_data(W.Leaf(u))
  +zs = {Gc.Tree.con{Re.Tree.of(u), Gc.Tree.nil{}} : Gc.Tree}
  ShQ.load.cell(own9, x, fine, h, live, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, solid.of(own9, h, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, deep, holds), 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), e, ls, g)

def node.part(+own9: Ow.Own, b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Node(a, c)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: Me9.Exp.is(h, e, ls, w)) -> Part(own9, h, Nt.Exp.load{e, Af.Half.i(b)}, ls, Me9.Side(b, a, c)):
  match b:
    case True{}:
      ShQ.load.cell(own9, x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, solid.of(own9, h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, deep, holds), 0n, Re.Tree.of(a), {==}, Sp.tree.value(a), e, ls, g)
    case False{}:
      ShQ.load.cell(own9, x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, solid.of(own9, h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, deep, holds), 1n, Re.Tree.of(c), {==}, Sp.tree.value(c), e, ls, g)

def node.half(+own9: Ow.Own, b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Node(a, c)), w), +l: Nat, +ls: List<&2, Nt.Wd>, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) -> Part(own9, h, Sl.Exp.half(l, b), ls, Me9.Side(b, a, c)):
  match b:
    case True{}:
      ArQ.half(own9, x, fine, h, live, True{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), Re.Tree.of(a), Sp.tree.value(a), g, holds, {==})
    case False{}:
      ArQ.half(own9, x, fine, h, live, False{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), Re.Tree.of(c), Sp.tree.value(c), g, holds, {==})

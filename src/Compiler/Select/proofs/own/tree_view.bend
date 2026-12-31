# tree_view.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../tree_view.bend as Me9
import ./sim_node.bend as NdQ
import ../../../Flow/impl.bend as Fl
import ../sim_node.bend as Nd
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/arr_spec.bend as A
import ../sim_make.bend as Mk
import ../rel.bend as Re
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ./walk_fast.bend as FaQ
import ./tree_spec.bend as TsQ

def view.at(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds)) -> Me9.View(x, h, v, w):
  Me9.view.of(x, h, v, term, good, w, ds, f, NdQ.shape.here(own9, h, Re.Tree.of(v), w, ds, Ss.Fix.max(x), Nd.flats.is(x, h, ds, f), Nd.flats.most(x, h, ds, f), Mk.tree.whole(v), holds))

def view.ds(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), i: Hp.Ex(List<&2, A.Blk>, ds => Nd.Flats(x, h, ds))) -> Me9.View(x, h, v, w):
  match i:
    case Tuple{+ds, f}:
      view.at(own9, x, h, v, term, good, w, holds, ds, f)

def view(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> Me9.View(x, h, v, w):
  view.ds(own9, x, h, v, term, good, w, holds, NdQ.flats(own9, x, h, live))

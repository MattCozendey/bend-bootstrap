# tree_view.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_node.bend as NdQ
import ../../../Runtime/proofs/arr_spec.bend as A
import ../walk_fast.bend as Fa
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/leaf.bend as Lf
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../tree_view.bend as Me9
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ./walk_fast.bend as FaQ
import ../../../Runtime/proofs/arr_node.bend as An
import ../rel.bend as Re
import ./sim_spec.bend as SsQ
import ../sim_make.bend as Mk
import ./tree_spec.bend as TsQ

def Flat(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd) -> Data:
  Hp.Ex(List<&2, A.Blk>, ds => K.P2(NdQ.Flats(own9, x, h, ds), Hp.Ex(Nat, p => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => K.P2({w == Nt.Wd.arr{p, s, k, u} : Nt.Wd},
    Hp.Ex(A.Sh, sh => Hp.Ex(List<&2, A.Row()>, es => Hp.Ex(Lf.Leaf<Fl.Val>, t => Fa.Opened(v, ds, p, s, k, sh, es, t)))))))))))

def View(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd) -> Data:
  Gc.Alt(Me9.Deep(w), Flat(own9, x, h, v, w))

def view.of(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), q: An.Shape(ds, w, Re.Tree.of(v))) -> View(own9, x, h, v, w):
  match q:
    case Inl{no}:
      Inl{no}
    case Inr{Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{ew, arr}}}}}}:
      Inr{(ds, (f, (p, (s, (k, (u, (ew, FaQ.open(own9, x, h, ds, f, v, term, good, p, s, k, arr))))))))}

def view.at(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds)) -> View(own9, x, h, v, w):
  view.of(own9, x, h, v, term, good, w, ds, f, NdQ.shape.here(own9, h, Re.Tree.of(v), w, ds, Ss.Fix.max(x), NdQ.flats.is(own9, x, h, ds, f), NdQ.flats.most(own9, x, h, ds, f), Mk.tree.whole(v), holds))

def view.ds(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), i: Hp.Ex(List<&2, A.Blk>, ds => NdQ.Flats(own9, x, h, ds))) -> View(own9, x, h, v, w):
  match i:
    case Tuple{+ds, f}:
      view.at(own9, x, h, v, term, good, w, holds, ds, f)

def view(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> View(own9, x, h, v, w):
  view.ds(own9, x, h, v, term, good, w, holds, NdQ.flats(own9, x, h, live))

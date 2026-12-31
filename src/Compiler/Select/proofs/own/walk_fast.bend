# walk_fast.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_node.bend as NdQ
import ../walk_fast.bend as Me9
import ./walk_runs.bend as RnQ
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Runtime/proofs/arr_cell.bend as Ace
import ../../../Runtime/proofs/arr_node.bend as An
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/leaf.bend as Lf
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../../Shared/proofs/kit.bend as K
import ./sim_val.bend as SvQ
import ../sim_pt.bend as Sp
import ../sim_val.bend as Sv
import ../walk_test.bend as Wx
import ./sim_pt.bend as SpQ
import ./sim_end.bend as SnQ
import ./sim_flat.bend as SfQ
import ./walk_test.bend as WxQ

def open(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +good: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +p: Nat, +s: Nat, +k: Nat, arr: A.Arr(ds, p, s, k, Re.Tree.of(a))) -> Hp.Ex(A.Sh, sh => Hp.Ex(List<&2, A.Row()>, es => Hp.Ex(Lf.Leaf<Fl.Val>, t => Me9.Opened(a, ds, p, s, k, sh, es, t)))):
  match arr:
    case Tuple{+sh, Tuple{+es, Tuple{+sees, Tuple{+len, Tuple{_, tree}}}}}:
      +flat = RnQ.flat.now(own9, x, h, ds, f)
      +fl = Nt.State.flat(SsQ.Here.state(own9, h))
      (sh, (es, Me9.open.of(a, term, good, ds, p, s, k, sh, es, sees, len, An.deep.sees(fl, ds, Ss.Fix.max(x), p, sh, es, k, s, flat, len, sees), Ace.dir.fine(ds, Nt.Flat.ws(fl), p, sh, es, Ace.flat.in(fl, ds, Ss.Fix.max(x), flat), sees), tree)))

def Has(+own9: Ow.Own, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd) -> Data:
  K.P2(Ss.T(Re.Val.is_good(v, Re.Place.value{})), SsQ.Here.holds(own9, h, Re.Tree.of(v), w))

def has.good(+own9: Ow.Own, -h: Ss.Here, -v: Fl.Val, -w: Nt.Wd, a: Has(own9, h, v, w)) -> Ss.T(Re.Val.is_good(v, Re.Place.value{})):
  (g, _) = a
  g

def has.holds(+own9: Ow.Own, -h: Ss.Here, -v: Fl.Val, -w: Nt.Wd, a: Has(own9, h, v, w)) -> SsQ.Here.holds(own9, h, Re.Tree.of(v), w):
  (_, b) = a
  b

def has.word(+own9: Ow.Own, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, a: Has(own9, h, v, w)) -> Hp.Ex(Sv.Ad, b => {w == Sv.Val.word(v, b) : Nt.Wd}):
  SvQ.tree.word(own9, Re.Tree.of(v), h, w, Sp.tree.value(v), has.holds(own9, h, v, w, a))

def vs.of(+own9: Ow.Own, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +a: Has(own9, h, v, w)) -> Wx.Vs(w):
  Me9.vs.at(v, w, has.word(own9, h, v, w, a))

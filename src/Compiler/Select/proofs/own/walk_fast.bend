# walk_fast.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../rel.bend as Re
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_val.bend as SvQ
import ../sim_pt.bend as Sp
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_val.bend as Sv
import ../walk_fast.bend as Me9
import ../walk_test.bend as Wx
import ./sim_pt.bend as SpQ
import ./sim_end.bend as SnQ
import ./sim_flat.bend as SfQ
import ./sim_node.bend as NdQ
import ./walk_runs.bend as RnQ
import ./walk_test.bend as WxQ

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

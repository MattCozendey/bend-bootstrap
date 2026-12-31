# sim_reval.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ./sim_test.bend as StQ
import ./sim_heap.bend as ShQ
import ../../../../Book/impl.bend as Bk
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../../../Runtime/impl.bend as Rt
import ../sim_pt.bend as Sp
import ../sim_spec.bend as Ss
import ../sim_val.bend as Sv
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_val.bend as SvQ
import ./sim_env.bend as SeQ
import ./sim_pt.bend as SpQ
import ./sim_end.bend as SnQ
import ./sim_tail.bend as TlQ
import ./sim_take.bend as TkQ

def part(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +i: Sv.Ad, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i)), +i1: Nat, +d: Fl.Val, +at: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i1) == Some{Re.Tree.of(d)} : Maybe<&2, Gc.Tree>}, +ls: List<&2, Nt.Wd>, +g: {Nt.State.exp(SsQ.Here.state(own9, h), Rt.L(0n), ls) == Some{Sv.Val.word(Fl.Val.tup{q, a, b}, i)} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Sv.Ad, j => StQ.Has(own9, h, ls, Nt.Exp.load{Rt.L(0n), i1}, d, j)):
  StQ.has.of(own9, h, ls, Nt.Exp.load{Rt.L(0n), i1}, d, ShQ.load(own9, x, fine, h, live, Nt.Cell.pair{q}, {==}, Fl.Val.is_data(Fl.Val.tup{q, a, b}), Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Sv.Val.word(Fl.Val.tup{q, a, b}, i), h1, i1, Re.Tree.of(d), at, Sp.tree.value(d), Rt.L(0n), ls, g))

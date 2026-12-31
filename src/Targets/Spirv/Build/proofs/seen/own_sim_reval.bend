# sim_reval.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_sim_test.bend as StQ0
import ./own_sim_heap.bend as ShQ0
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv

def part(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +i: Sv.Ad, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i)), +i1: Nat, +d: Fl.Val, +at: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i1) == Some{Re.Tree.of(d)} : Maybe<&2, Gc.Tree>}, +ls: List<&2, Nt.Wd>, +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Rt.L(0n), ls) == Some{Sv.Val.word(Fl.Val.tup{q, a, b}, i)} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Sv.Ad, j => StQ0.Has(own9, h, ls, Nt.Exp.load{Rt.L(0n), i1}, d, j)):
  StQ0.has.of(own9, h, ls, Nt.Exp.load{Rt.L(0n), i1}, d, ShQ0.load(own9, x, fine, h, live, Nt.Cell.pair{q}, {==}, Fl.Val.is_data(Fl.Val.tup{q, a, b}), Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Sv.Val.word(Fl.Val.tup{q, a, b}, i), h1, i1, Re.Tree.of(d), at, Sp.tree.value(d), Rt.L(0n), ls, g))

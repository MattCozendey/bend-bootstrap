# sim_reval.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ./sim_heap.bend as ShQ
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/impl.bend as Rt
import ../sim_test.bend as St
import ../sim_pt.bend as Sp
import ../sim_val.bend as Sv
import ../rel.bend as Re
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../../../../Book/impl.bend as Bk
import ./sim_env.bend as SeQ
import ./sim_pt.bend as SpQ
import ./sim_end.bend as SnQ
import ./sim_tail.bend as TlQ

def part(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +i: Sv.Ad, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i)), +i1: Nat, +d: Fl.Val, +at: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i1) == Some{Re.Tree.of(d)} : Maybe<&2, Gc.Tree>}, +ls: List<&2, Nt.Wd>, +g: {Nt.State.exp(Ss.Here.state(h), Rt.L(0n), ls) == Some{Sv.Val.word(Fl.Val.tup{q, a, b}, i)} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Sv.Ad, j => St.Has(h, ls, Nt.Exp.load{Rt.L(0n), i1}, d, j)):
  St.has.of(h, ls, Nt.Exp.load{Rt.L(0n), i1}, d, ShQ.load(x, fine, h, live, Nt.Cell.pair{q}, {==}, Fl.Val.is_data(Fl.Val.tup{q, a, b}), Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Sv.Val.word(Fl.Val.tup{q, a, b}, i), h1, i1, Re.Tree.of(d), at, Sp.tree.value(d), Rt.L(0n), ls, g))

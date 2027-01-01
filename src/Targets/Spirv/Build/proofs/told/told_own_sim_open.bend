# sim_open.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ./told_own_sim_array.bend as SyQTz
import ../../../../../Compiler/Runtime/proofs/arr_half.bend as Af
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def half.word(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Fl.Val, +v: Fl.Val, +z: Fl.Val, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w),
  +at: {Hp.Tree.at(Re.Val.tree(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), Af.Half.i(first)) == Some{Re.Tree.of(z)} : Maybe<&2, Gc.Tree>}) -> SeQ.Evals(own9, Sl.Exp.half(l, first), Re.Tree.of(z), ls, h):
  SyQTz.half(own9, x, fine, h, live, first, l, ls, w, Fl.Val.is_data(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), Re.Val.tree(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), Re.Tree.of(z), Sp.tree.value(z), g, holds, at)

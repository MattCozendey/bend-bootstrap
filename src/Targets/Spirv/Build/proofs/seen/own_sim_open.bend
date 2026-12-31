# sim_open.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_env.bend as SeQ0
import ./own_sim_array.bend as SyQ0
import ../../../../../Compiler/Runtime/proofs/arr_half.bend as Af
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ

def get.loc(+own9: Ow.Own, h: Ss.Here, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def half.word(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Fl.Val, +v: Fl.Val, +z: Fl.Val, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w),
  +at: {Hp.Tree.at(Re.Val.tree(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), Af.Half.i(first)) == Some{Re.Tree.of(z)} : Maybe<&2, Gc.Tree>}) -> SeQ0.Evals(own9, Sl.Exp.half(l, first), Re.Tree.of(z), ls, h):
  SyQ0.half(own9, x, fine, h, live, first, l, ls, w, Fl.Val.is_data(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), Re.Val.tree(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), Re.Tree.of(z), Sp.tree.value(z), g, holds, at)

def get.new(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ.At(own9, x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, i), Sp.Pt.loc(p), Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      SeQ0.exp.loc(own9, i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

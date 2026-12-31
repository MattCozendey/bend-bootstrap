# sim_rapply.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_env.bend as SeQ
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_spec.bend as SsQ
import ../sim_rapply.bend as Me9
import ./sim_heap.bend as ShQ
import ../sim_pt.bend as Sp
import ../../impl.bend as Sl
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../rel.bend as Re
import ../../../Flow/impl.bend as Fl
import ../../../Flow/proofs/view.bend as Fv
import ../../../Runtime/impl.bend as Rt
import ../sim_val.bend as Sv
import ./sim_pt.bend as SpQ
import ../sim_env.bend as Se
import ./sim_val.bend as SvQ
import ./sim_end.bend as SnQ
import ./sim_test.bend as StQ
import ./sim_atoms.bend as SaQ
import ./sim_op.bend as SoQ
import ./sim_tail.bend as TlQ
import ./sim_take.bend as TkQ

def eval.eq(+own9: Ow.Own, +e: Nt.Exp, +c: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, q: {Nt.State.exp(Ss.Here.state(h), e, ls) == Nt.State.exp(Ss.Here.state(h), c, ls) : Maybe<&2, Nt.Wd>}, ev: SeQ.Evals(own9, c, z, ls, h)) -> SeQ.Evals(own9, e, z, ls, h):
  match ev:
    case Tuple{+w, Tuple{g, holds}}:
      (w, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), e, ls), Nt.State.exp(Ss.Here.state(h), c, ls), Some{w}, q, g), holds))

def part.cell(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +i: Nat, +u: Fl.Val, +at: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, +e: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Nat, +uj: Bool,
  +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b))}, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj})) ->
  SeQ.Evals(own9, Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Re.Tree.of(u), ls, h):
  eval.eq(own9, Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Nt.Exp.load{e, i}, Re.Tree.of(u), ls, h, Me9.pick(True{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, i}, c, ls, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}, g, {==}),
    ShQ.load(own9, x, fine, h, live, Nt.Cell.con{}, {==}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}, holds, i, Re.Tree.of(u), at, Sp.tree.value(u), e, ls, g))

def head(+own9: Ow.Own, b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(Fl.Val.con{a, b}, j)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), Sv.Val.word(Fl.Val.con{a, b}, j))) ->
  SeQ.Evals(own9, Rt.Head(e), Re.Tree.of(a), ls, h):
  Fv.val.at.f(11n, Gc.Tree, b, u => Re.Tree.of(Fl.Val.con{a, u}), u => Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(u))},
    u => z => @+g0: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Tree.word(z, j)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, h, z, Sv.Tree.word(z, j)) -> SeQ.Evals(own9, Rt.Head(e), Re.Tree.of(a), ls, h),
    +u => +g0 => +h0 => part.cell(own9, x, fine, h, live, a, u, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g0, h0), {==},
    +g0 => +h0 => eval.eq(own9, Rt.Head(e), e, Re.Tree.of(a), ls, h, Me9.pick(False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 0n}, e, ls, Sv.Val.word(a, j), g0, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Sv.Val.word(a, j), (g0, h0))))(g, holds)

def tail(+own9: Ow.Own, b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(Fl.Val.con{a, b}, j)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), Sv.Val.word(Fl.Val.con{a, b}, j))) ->
  SeQ.Evals(own9, Rt.Tail(e), Re.Tree.of(b), ls, h):
  Fv.val.at.f(11n, Gc.Tree, b, u => Re.Tree.of(Fl.Val.con{a, u}), u => Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(u))},
    u => z => @+g0: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Tree.word(z, j)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, h, z, Sv.Tree.word(z, j)) -> SeQ.Evals(own9, Rt.Tail(e), Re.Tree.of(u), ls, h),
    +u => +g0 => +h0 => part.cell(own9, x, fine, h, live, a, u, 1n, u, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g0, h0), {==},
    +g0 => _ => eval.eq(own9, Rt.Tail(e), Rt.W(Nt.Wd.nil{}), Gc.Tree.leaf{Nt.Wd.nil{}}, ls, h, Me9.pick(False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 1n}, Rt.W(Nt.Wd.nil{}), ls, Sv.Val.word(a, j), g0, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Nt.Wd.nil{}, (Se.exp.imm(h, Nt.Wd.nil{}, ls), SpQ.leaf.here(own9, h, Nt.Wd.nil{}, {==})))))(g, holds)

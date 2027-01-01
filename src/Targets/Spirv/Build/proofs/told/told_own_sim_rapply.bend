# sim_rapply.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Select/proofs/own/sim_rapply.bend as MeTz
import ./told_own_sim_heap.bend as ShQTz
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
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ

def part.cell(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +i: Nat, +u: Fl.Val, +at: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, +e: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Nat, +uj: Bool,
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b))}, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj})) ->
  SeQ.Evals(own9, Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Re.Tree.of(u), ls, h):
  MeTz.eval.eq(own9, Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Nt.Exp.load{e, i}, Re.Tree.of(u), ls, h, MeTz.pick(own9, True{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, i}, c, ls, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}, g, {==}),
    ShQTz.load(own9, x, fine, h, live, Nt.Cell.con{}, {==}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}, holds, i, Re.Tree.of(u), at, Sp.tree.value(u), e, ls, g))

def head(+own9: Ow.Own, b: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.word(Fl.Val.con{a, b}, j)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), Sv.Val.word(Fl.Val.con{a, b}, j))) ->
  SeQ.Evals(own9, Rt.Head(e), Re.Tree.of(a), ls, h):
  Fv.val.at.f(11n, Gc.Tree, b, u => Re.Tree.of(Fl.Val.con{a, u}), u => Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(u))},
    u => z => @+g0: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Sv.Tree.word(z, j)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, h, z, Sv.Tree.word(z, j)) -> SeQ.Evals(own9, Rt.Head(e), Re.Tree.of(a), ls, h),
    +u => +g0 => +h0 => part.cell(own9, x, fine, h, live, a, u, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g0, h0), {==},
    +g0 => +h0 => MeTz.eval.eq(own9, Rt.Head(e), e, Re.Tree.of(a), ls, h, MeTz.pick(own9, False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 0n}, e, ls, Sv.Val.word(a, j), g0, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Sv.Val.word(a, j), (g0, h0))))(g, holds)

def tail(+own9: Ow.Own, b: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.word(Fl.Val.con{a, b}, j)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), Sv.Val.word(Fl.Val.con{a, b}, j))) ->
  SeQ.Evals(own9, Rt.Tail(e), Re.Tree.of(b), ls, h):
  Fv.val.at.f(11n, Gc.Tree, b, u => Re.Tree.of(Fl.Val.con{a, u}), u => Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(u))},
    u => z => @+g0: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Sv.Tree.word(z, j)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, h, z, Sv.Tree.word(z, j)) -> SeQ.Evals(own9, Rt.Tail(e), Re.Tree.of(u), ls, h),
    +u => +g0 => +h0 => part.cell(own9, x, fine, h, live, a, u, 1n, u, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g0, h0), {==},
    +g0 => _ => MeTz.eval.eq(own9, Rt.Tail(e), Rt.W(Nt.Wd.nil{}), Gc.Tree.leaf{Nt.Wd.nil{}}, ls, h, MeTz.pick(own9, False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 1n}, Rt.W(Nt.Wd.nil{}), ls, Sv.Val.word(a, j), g0, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Nt.Wd.nil{}, (SeQ.exp.imm(own9, h, Nt.Wd.nil{}, ls), SpQ.leaf.here(own9, h, Nt.Wd.nil{}, {==})))))(g, holds)

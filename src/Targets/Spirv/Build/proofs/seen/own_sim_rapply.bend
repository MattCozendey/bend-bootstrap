# sim_rapply.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_sim_env.bend as SeQ0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_end.bend as SnQ0
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ./own_sim_heap.bend as ShQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ

def eval.eq(+own9: Ow.Own, +e: Nt.Exp, +c: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, q: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Gv9.State.exp(own9, SsQ.Here.state(own9, h), c, ls) : Maybe<&2, Nt.Wd>}, ev: SeQ0.Evals(own9, c, z, ls, h)) -> SeQ0.Evals(own9, e, z, ls, h):
  match ev:
    case Tuple{+w, Tuple{g, holds}}:
      (w, (Equal.trans(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls), Gv9.State.exp(own9, SsQ.Here.state(own9, h), c, ls), Some{w}, q, g), holds))

def pick(+own9: Ow.Own, b: Bool, h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +a: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.if{o, e, Sl.Exp.any(), a, c}, ls) == Gv9.State.exp(own9, SsQ.Here.state(own9, h), Tl.Exp.pick(b, a, c), ls) : Maybe<&2, Nt.Wd>}:
  match b h:
    case True{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, SsQ.Here.state(own9, Ss.Here{m, r0, g0, new, old}), o, e, Sl.Exp.any(), ls), Some{True{}}, SnQ0.test.one(own9, Ss.Here{m, r0, g0, new, old}, o, e, ls, w, True{}, g, t)) :
        {Nt.Exp.if.run(_, Gv9.State.exp(own9, SsQ.Here.state(own9, Ss.Here{m, r0, g0, new, old}), a, ls), Gv9.State.exp(own9, SsQ.Here.state(own9, Ss.Here{m, r0, g0, new, old}), c, ls)) == Gv9.State.exp(own9, SsQ.Here.state(own9, Ss.Here{m, r0, g0, new, old}), a, ls) : Maybe<&2, Nt.Wd>}
      {==}
    case False{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, SsQ.Here.state(own9, Ss.Here{m, r0, g0, new, old}), o, e, Sl.Exp.any(), ls), Some{False{}}, SnQ0.test.one(own9, Ss.Here{m, r0, g0, new, old}, o, e, ls, w, False{}, g, t)) :
        {Nt.Exp.if.run(_, Gv9.State.exp(own9, SsQ.Here.state(own9, Ss.Here{m, r0, g0, new, old}), a, ls), Gv9.State.exp(own9, SsQ.Here.state(own9, Ss.Here{m, r0, g0, new, old}), c, ls)) == Gv9.State.exp(own9, SsQ.Here.state(own9, Ss.Here{m, r0, g0, new, old}), c, ls) : Maybe<&2, Nt.Wd>}
      {==}

def part.cell(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +i: Nat, +u: Fl.Val, +at: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, +e: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Nat, +uj: Bool,
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b))}, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj})) ->
  SeQ0.Evals(own9, Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Re.Tree.of(u), ls, h):
  eval.eq(own9, Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Nt.Exp.load{e, i}, Re.Tree.of(u), ls, h, pick(own9, True{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, i}, c, ls, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}, g, {==}),
    ShQ0.load(own9, x, fine, h, live, Nt.Cell.con{}, {==}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}, holds, i, Re.Tree.of(u), at, Sp.tree.value(u), e, ls, g))

def head(+own9: Ow.Own, b: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Sv.Ad, +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.word(Fl.Val.con{a, b}, j)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), Sv.Val.word(Fl.Val.con{a, b}, j))) ->
  SeQ0.Evals(own9, Rt.Head(e), Re.Tree.of(a), ls, h):
  Fv.val.at.f(11n, Gc.Tree, b, u => Re.Tree.of(Fl.Val.con{a, u}), u => Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(u))},
    u => z => @+g0: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{Sv.Tree.word(z, j)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, h, z, Sv.Tree.word(z, j)) -> SeQ0.Evals(own9, Rt.Head(e), Re.Tree.of(a), ls, h),
    +u => +g0 => +h0 => part.cell(own9, x, fine, h, live, a, u, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g0, h0), {==},
    +g0 => +h0 => eval.eq(own9, Rt.Head(e), e, Re.Tree.of(a), ls, h, pick(own9, False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 0n}, e, ls, Sv.Val.word(a, j), g0, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Sv.Val.word(a, j), (g0, h0))))(g, holds)

def tail(+own9: Ow.Own, b: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Sv.Ad, +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.word(Fl.Val.con{a, b}, j)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), Sv.Val.word(Fl.Val.con{a, b}, j))) ->
  SeQ0.Evals(own9, Rt.Tail(e), Re.Tree.of(b), ls, h):
  Fv.val.at.f(11n, Gc.Tree, b, u => Re.Tree.of(Fl.Val.con{a, u}), u => Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(u))},
    u => z => @+g0: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{Sv.Tree.word(z, j)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, h, z, Sv.Tree.word(z, j)) -> SeQ0.Evals(own9, Rt.Tail(e), Re.Tree.of(u), ls, h),
    +u => +g0 => +h0 => part.cell(own9, x, fine, h, live, a, u, 1n, u, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g0, h0), {==},
    +g0 => _ => eval.eq(own9, Rt.Tail(e), Rt.W(Nt.Wd.nil{}), Gc.Tree.leaf{Nt.Wd.nil{}}, ls, h, pick(own9, False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 1n}, Rt.W(Nt.Wd.nil{}), ls, Sv.Val.word(a, j), g0, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Nt.Wd.nil{}, (SeQ0.exp.imm(own9, h, Nt.Wd.nil{}, ls), SpQ.leaf.here(own9, h, Nt.Wd.nil{}, {==})))))(g, holds)

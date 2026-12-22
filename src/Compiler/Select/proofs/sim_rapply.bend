# selection: Rt.apply does what Flow does
# =======================================
#
# Its words are the function f, the list p of its arguments, each after its label, and the
# frame k. It gives f to k when there are no arguments. Else it calls Rt.call with the first
# one, and the frame Rt.apply keeps the others.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as Li
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So
import ./sim_tail.bend as Tl
import ./sim_round.bend as Rd
import ./sim_makes.bend as Mk
import ./sim_rkit.bend as Rk
import ./sim_take.bend as Tk

# Lists
# -----

def eval.eq(+e: Nt.Exp, +c: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, q: {Nt.State.exp(Ss.Here.state(h), e, ls) == Nt.State.exp(Ss.Here.state(h), c, ls) : Maybe<&2, Nt.Wd>}, ev: Se.Evals(c, z, ls, h)) -> Se.Evals(e, z, ls, h):
  match ev:
    case Tuple{+w, Tuple{g, holds}}:
      (w, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), e, ls), Nt.State.exp(Ss.Here.state(h), c, ls), Some{w}, q, g), holds))

# the word w passes the test o or not: the value is that of a, or of c
def pick(b: Bool, h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +a: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.if{o, e, Sl.Exp.any(), a, c}, ls) == Nt.State.exp(Ss.Here.state(h), Tl.Exp.pick(b, a, c), ls) : Maybe<&2, Nt.Wd>}:
  match b h:
    case True{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Ss.Here.state(Ss.Here{m, r0, g0, new, old}), o, e, Sl.Exp.any(), ls), Some{True{}}, Sn.test.one(Ss.Here{m, r0, g0, new, old}, o, e, ls, w, True{}, g, t)) :
        {Nt.Exp.if.run(_, Nt.State.exp(Ss.Here.state(Ss.Here{m, r0, g0, new, old}), a, ls), Nt.State.exp(Ss.Here.state(Ss.Here{m, r0, g0, new, old}), c, ls)) == Nt.State.exp(Ss.Here.state(Ss.Here{m, r0, g0, new, old}), a, ls) : Maybe<&2, Nt.Wd>}
      {==}
    case False{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Ss.Here.state(Ss.Here{m, r0, g0, new, old}), o, e, Sl.Exp.any(), ls), Some{False{}}, Sn.test.one(Ss.Here{m, r0, g0, new, old}, o, e, ls, w, False{}, g, t)) :
        {Nt.Exp.if.run(_, Nt.State.exp(Ss.Here.state(Ss.Here{m, r0, g0, new, old}), a, ls), Nt.State.exp(Ss.Here.state(Ss.Here{m, r0, g0, new, old}), c, ls)) == Nt.State.exp(Ss.Here.state(Ss.Here{m, r0, g0, new, old}), c, ls) : Maybe<&2, Nt.Wd>}
      {==}

# the part i of a list of more than one value: a load
def part.cell(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +b: Fl.Val, +i: Nat, +u: Fl.Val, +at: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, +e: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Nat,
  +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.ptr{Nt.Cell.con{}, False{}, j}} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b))}, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j})) ->
  Se.Evals(Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Re.Tree.of(u), ls, h):
  eval.eq(Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Nt.Exp.load{e, i}, Re.Tree.of(u), ls, h, pick(True{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, i}, c, ls, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j}, g, {==}),
    Sh.load(x, fine, h, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, j}, holds, i, Re.Tree.of(u), at, Sp.tree.value(u), e, ls, g))

# LAW: the head of a list
def head(b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Nat, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(Fl.Val.con{a, b}, j)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), Sv.Val.word(Fl.Val.con{a, b}, j))) ->
  Se.Evals(Rt.Head(e), Re.Tree.of(a), ls, h):
  match b:
    case Fl.Val.lab{+k1}:
      part.cell(x, fine, h, live, a, Fl.Val.lab{k1}, 0n, a, {==}, e, e, ls, j, g, holds)
    case Fl.Val.rfl{}:
      part.cell(x, fine, h, live, a, Fl.Val.rfl{}, 0n, a, {==}, e, e, ls, j, g, holds)
    case Fl.Val.opq{}:
      part.cell(x, fine, h, live, a, Fl.Val.opq{}, 0n, a, {==}, e, e, ls, j, g, holds)
    case Fl.Val.tup{+q1, +a1, +b1}:
      part.cell(x, fine, h, live, a, Fl.Val.tup{q1, a1, b1}, 0n, a, {==}, e, e, ls, j, g, holds)
    case Fl.Val.ctor{+k1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.ctor{k1, vs1}, 0n, a, {==}, e, e, ls, j, g, holds)
    case Fl.Val.nat{+n1}:
      part.cell(x, fine, h, live, a, Fl.Val.nat{n1}, 0n, a, {==}, e, e, ls, j, g, holds)
    case Fl.Val.u32{+u1}:
      part.cell(x, fine, h, live, a, Fl.Val.u32{u1}, 0n, a, {==}, e, e, ls, j, g, holds)
    case Fl.Val.word{+n1, +w1}:
      part.cell(x, fine, h, live, a, Fl.Val.word{n1, w1}, 0n, a, {==}, e, e, ls, j, g, holds)
    case Fl.Val.odd{+k1}:
      part.cell(x, fine, h, live, a, Fl.Val.odd{k1}, 0n, a, {==}, e, e, ls, j, g, holds)
    case Fl.Val.fun{+f1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.fun{f1, vs1}, 0n, a, {==}, e, e, ls, j, g, holds)
    case Fl.Val.exp{+f1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.exp{f1, vs1}, 0n, a, {==}, e, e, ls, j, g, holds)
    case Fl.Val.nil{}:
      eval.eq(Rt.Head(e), e, Re.Tree.of(a), ls, h, pick(False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 0n}, e, ls, Sv.Val.word(a, j), g, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Sv.Val.word(a, j), (g, holds)))
    case Fl.Val.con{+a1, +b1}:
      part.cell(x, fine, h, live, a, Fl.Val.con{a1, b1}, 0n, a, {==}, e, e, ls, j, g, holds)

# LAW: the tail of a list
def tail(b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Nat, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(Fl.Val.con{a, b}, j)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), Sv.Val.word(Fl.Val.con{a, b}, j))) ->
  Se.Evals(Rt.Tail(e), Re.Tree.of(b), ls, h):
  match b:
    case Fl.Val.lab{+k1}:
      part.cell(x, fine, h, live, a, Fl.Val.lab{k1}, 1n, Fl.Val.lab{k1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)
    case Fl.Val.rfl{}:
      part.cell(x, fine, h, live, a, Fl.Val.rfl{}, 1n, Fl.Val.rfl{}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)
    case Fl.Val.opq{}:
      part.cell(x, fine, h, live, a, Fl.Val.opq{}, 1n, Fl.Val.opq{}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)
    case Fl.Val.tup{+q1, +a1, +b1}:
      part.cell(x, fine, h, live, a, Fl.Val.tup{q1, a1, b1}, 1n, Fl.Val.tup{q1, a1, b1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)
    case Fl.Val.ctor{+k1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.ctor{k1, vs1}, 1n, Fl.Val.ctor{k1, vs1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)
    case Fl.Val.nat{+n1}:
      part.cell(x, fine, h, live, a, Fl.Val.nat{n1}, 1n, Fl.Val.nat{n1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)
    case Fl.Val.u32{+u1}:
      part.cell(x, fine, h, live, a, Fl.Val.u32{u1}, 1n, Fl.Val.u32{u1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)
    case Fl.Val.word{+n1, +w1}:
      part.cell(x, fine, h, live, a, Fl.Val.word{n1, w1}, 1n, Fl.Val.word{n1, w1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)
    case Fl.Val.odd{+k1}:
      part.cell(x, fine, h, live, a, Fl.Val.odd{k1}, 1n, Fl.Val.odd{k1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)
    case Fl.Val.fun{+f1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.fun{f1, vs1}, 1n, Fl.Val.fun{f1, vs1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)
    case Fl.Val.exp{+f1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.exp{f1, vs1}, 1n, Fl.Val.exp{f1, vs1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)
    case Fl.Val.nil{}:
      eval.eq(Rt.Tail(e), Rt.W(Nt.Wd.nil{}), Gc.Tree.leaf{Nt.Wd.nil{}}, ls, h, pick(False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 1n}, Rt.W(Nt.Wd.nil{}), ls, Sv.Val.word(a, j), g, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Nt.Wd.nil{}, (Se.exp.imm(h, Nt.Wd.nil{}, ls), Sp.leaf.here(h, Nt.Wd.nil{}, {==}))))
    case Fl.Val.con{+a1, +b1}:
      part.cell(x, fine, h, live, a, Fl.Val.con{a1, b1}, 1n, Fl.Val.con{a1, b1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, j, g, holds)

# a local for the value of e
def let(+x: Ss.Fix, +n: Nat, +h: Ss.Here, +e: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +z: Gc.Tree, -p: Nt.Res -> Data, ev: Se.Evals(e, z, ls, h), go: @+w: Nt.Wd -> Ss.Here.holds(h, z, w) -> p(Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)))) -> p(Nt.Ins.run(n, Nt.Ins.let{e, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match ev:
    case Tuple{+w, Tuple{g, holds}}:
      %Equal.sym(Nt.Res, Nt.Ins.run(n, Nt.Ins.let{e, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, e, c, ls, Ss.Here.state(h), Ss.Fix.fs(x), w, g)) : p(_)
      go(w, holds)

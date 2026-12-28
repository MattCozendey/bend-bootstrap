# selection: Rt.apply does what Flow does
# =======================================
#
# Its words are the function f, the list p of its arguments, each after its label, and the
# frame k. It gives f to k when there are no arguments. Else it calls Rt.call with the first
# one, and the frame Rt.apply keeps the others.

import Base
import ../../../Shared/proofs/kit.bend as K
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
def part.cell(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +b: Fl.Val, +i: Nat, +u: Fl.Val, +at: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, +e: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Nat, +uj: Bool,
  +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b))}, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj})) ->
  Se.Evals(Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Re.Tree.of(u), ls, h):
  eval.eq(Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Nt.Exp.load{e, i}, Re.Tree.of(u), ls, h, pick(True{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, i}, c, ls, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}, g, {==}),
    Sh.load(x, fine, h, live, Nt.Cell.con{}, {==}, False{}, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}, holds, i, Re.Tree.of(u), at, Sp.tree.value(u), e, ls, g))

# LAW: the head of a list
def head(b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(Fl.Val.con{a, b}, j)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), Sv.Val.word(Fl.Val.con{a, b}, j))) ->
  Se.Evals(Rt.Head(e), Re.Tree.of(a), ls, h):
  match b:
    case Fl.Val.lab{+k1}:
      part.cell(x, fine, h, live, a, Fl.Val.lab{k1}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.rfl{}:
      part.cell(x, fine, h, live, a, Fl.Val.rfl{}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.opq{}:
      part.cell(x, fine, h, live, a, Fl.Val.opq{}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.tup{+q1, +a1, +b1}:
      part.cell(x, fine, h, live, a, Fl.Val.tup{q1, a1, b1}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.ctor{+k1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.ctor{k1, vs1}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.nat{+n1}:
      part.cell(x, fine, h, live, a, Fl.Val.nat{n1}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.u32{+u1}:
      part.cell(x, fine, h, live, a, Fl.Val.u32{u1}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.word{+n1, +w1}:
      part.cell(x, fine, h, live, a, Fl.Val.word{n1, w1}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.odd{+k1}:
      part.cell(x, fine, h, live, a, Fl.Val.odd{k1}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.fun{+f1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.fun{f1, vs1}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.exp{+f1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.exp{f1, vs1}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.nil{}:
      eval.eq(Rt.Head(e), e, Re.Tree.of(a), ls, h, pick(False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 0n}, e, ls, Sv.Val.word(a, j), g, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Sv.Val.word(a, j), (g, holds)))
    case Fl.Val.con{+a1, +b1}:
      part.cell(x, fine, h, live, a, Fl.Val.con{a1, b1}, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)

# LAW: the tail of a list
def tail(b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(Fl.Val.con{a, b}, j)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), Sv.Val.word(Fl.Val.con{a, b}, j))) ->
  Se.Evals(Rt.Tail(e), Re.Tree.of(b), ls, h):
  match b:
    case Fl.Val.lab{+k1}:
      part.cell(x, fine, h, live, a, Fl.Val.lab{k1}, 1n, Fl.Val.lab{k1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.rfl{}:
      part.cell(x, fine, h, live, a, Fl.Val.rfl{}, 1n, Fl.Val.rfl{}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.opq{}:
      part.cell(x, fine, h, live, a, Fl.Val.opq{}, 1n, Fl.Val.opq{}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.tup{+q1, +a1, +b1}:
      part.cell(x, fine, h, live, a, Fl.Val.tup{q1, a1, b1}, 1n, Fl.Val.tup{q1, a1, b1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.ctor{+k1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.ctor{k1, vs1}, 1n, Fl.Val.ctor{k1, vs1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.nat{+n1}:
      part.cell(x, fine, h, live, a, Fl.Val.nat{n1}, 1n, Fl.Val.nat{n1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.u32{+u1}:
      part.cell(x, fine, h, live, a, Fl.Val.u32{u1}, 1n, Fl.Val.u32{u1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.word{+n1, +w1}:
      part.cell(x, fine, h, live, a, Fl.Val.word{n1, w1}, 1n, Fl.Val.word{n1, w1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.odd{+k1}:
      part.cell(x, fine, h, live, a, Fl.Val.odd{k1}, 1n, Fl.Val.odd{k1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.fun{+f1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.fun{f1, vs1}, 1n, Fl.Val.fun{f1, vs1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.exp{+f1, +vs1}:
      part.cell(x, fine, h, live, a, Fl.Val.exp{f1, vs1}, 1n, Fl.Val.exp{f1, vs1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.nil{}:
      eval.eq(Rt.Tail(e), Rt.W(Nt.Wd.nil{}), Gc.Tree.leaf{Nt.Wd.nil{}}, ls, h, pick(False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 1n}, Rt.W(Nt.Wd.nil{}), ls, Sv.Val.word(a, j), g, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Nt.Wd.nil{}, (Se.exp.imm(h, Nt.Wd.nil{}, ls), Sp.leaf.here(h, Nt.Wd.nil{}, {==}))))
    case Fl.Val.con{+a1, +b1}:
      part.cell(x, fine, h, live, a, Fl.Val.con{a1, b1}, 1n, Fl.Val.con{a1, b1}, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)

# a local for the value of e
def let(+x: Ss.Fix, +n: Nat, +h: Ss.Here, +e: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +z: Gc.Tree, -p: Nt.Res -> Data, ev: Se.Evals(e, z, ls, h), go: @+w: Nt.Wd -> Ss.Here.holds(h, z, w) -> p(Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)))) -> p(Nt.Ins.run(n, Nt.Ins.let{e, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match ev:
    case Tuple{+w, Tuple{g, holds}}:
      %Equal.sym(Nt.Res, Nt.Ins.run(n, Nt.Ins.let{e, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, e, c, ls, Ss.Here.state(h), Ss.Fix.fs(x), w, g)) : p(_)
      go(w, holds)

# Which call follows
# ------------------

# the last argument: Rt.call gets the frame k
def last(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +q0: List<&2, Word(8n)>, +a: Fl.Val, +w1: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +l: Sv.Ad, +a3: Ss.Here.holds(h, Gc.Tree.leaf{Nt.Wd.lab{q0}}, w3), +a5: Ss.Here.holds(h, Re.Tree.of(a), w5), +o5: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +a6: Ss.Here.holds(h, Re.Tree.of(Fl.Val.nil{}), Sv.Val.word(Fl.Val.nil{}, l))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, Fl.Val.nil{}}}, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.nil{}, Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), Rt.Frame(Fl.Rt.apply(t), Rt.L(2n), Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)]))), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], Ss.Here.state(h), Ss.Fix.fs(x))):
  Rk.same(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, Fl.Val.nil{}}}, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.nil{}, Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), Rt.Frame(Fl.Rt.apply(t), Rt.L(2n), Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)]))), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], Ss.Here.state(h), Ss.Fix.fs(x)),
    St.run.one(n, True{}, Nt.Test.nil{}, Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), Rt.Frame(Fl.Rt.apply(t), Rt.L(2n), Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)])), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], h, Ss.Fix.fs(x), Nt.Wd.nil{}, Se.exp.loc(h, 6n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], Nt.Wd.nil{}, {==}), {==}),
    Rk.pass(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, Fl.Val.nil{}}}, fs}, Ss.Call.call{t, q0, v, a, fs}, Nt.Ins.run(n, Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==}, _ => Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.V{1n}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}),
      Mk.jump(n, x, Ss.Call.call{t, q0, v, a, fs}, [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)], [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], h, [w3, Sv.Val.word(v, i), w5, wk], Sc.exps.con(h, Rt.L(3n), [Rt.L(0n), Rt.L(5n), Rt.L(2n)], [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], w3, [Sv.Val.word(v, i), w5, wk], Se.exp.loc(h, 3n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], w3, {==}), Sc.exps.con(h, Rt.L(0n), [Rt.L(5n), Rt.L(2n)], [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], Sv.Val.word(v, i), [w5, wk], Se.exp.loc(h, 0n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], Sv.Val.word(v, i), {==}), Sc.exps.con(h, Rt.L(5n), [Rt.L(2n)], [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], w5, [wk], Se.exp.loc(h, 5n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], w5, {==}), Sc.exps.one(h, Rt.L(2n), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], wk, Se.exp.loc(h, 2n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(Fl.Val.nil{}, l)], wk, {==}))))), {==}, (live, Sh.room.less(h, 0n, 3n, room)),
          Sa.all.con(h, Gc.Tree.leaf{Nt.Wd.lab{q0}}, Gc.Tree.con{Re.Tree.of(v), Re.Pair.trees(Re.Tree.of(a), Re.Frames.tree(fs))}, w3, [Sv.Val.word(v, i), w5, wk], a3, Sa.all.con(h, Re.Tree.of(v), Re.Pair.trees(Re.Tree.of(a), Re.Frames.tree(fs)), Sv.Val.word(v, i), [w5, wk], h1, So.all.two(h, Re.Tree.of(a), Re.Frames.tree(fs), w5, wk, a5, hk))),
          K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(a, Re.Place.value{}), Re.Frames.are_good(fs), K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(a, Re.Place.value{}), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, o1), o5), gf))))

# there are more: the frame Rt.apply keeps them
def framed(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +q0: List<&2, Word(8n)>, +a: Fl.Val, +w1: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +l: Sv.Ad, +a3: Ss.Here.holds(h, Gc.Tree.leaf{Nt.Wd.lab{q0}}, w3), +a5: Ss.Here.holds(h, Re.Tree.of(a), w5), +o5: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +rest: Fl.Val, +or: Ss.T(Re.Val.is_good(rest, Re.Place.value{})), +w: Nt.Wd, +h3: Ss.Here, +live3: Ss.Here.live(x, h3), +after: Ss.Here.after(3n, h, h3), +hw: Ss.Here.holds(h3, Re.Frames.tree(Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs}), w)) -> Mk.Makes(x, n, Ss.Call.call{t, q0, v, a, Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs}}, Nt.Ins.run(n, Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)]), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], Ss.Here.state(h3), Ss.Fix.fs(x))):
  Mk.jump(n, x, Ss.Call.call{t, q0, v, a, Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs}}, [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)], [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], h3, [w3, Sv.Val.word(v, i), w5, w], Sc.exps.con(h3, Rt.L(3n), [Rt.L(0n), Rt.L(5n), Rt.L(7n)], [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], w3, [Sv.Val.word(v, i), w5, w], Se.exp.loc(h3, 3n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], w3, {==}), Sc.exps.con(h3, Rt.L(0n), [Rt.L(5n), Rt.L(7n)], [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], Sv.Val.word(v, i), [w5, w], Se.exp.loc(h3, 0n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], Sv.Val.word(v, i), {==}), Sc.exps.con(h3, Rt.L(5n), [Rt.L(7n)], [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], w5, [w], Se.exp.loc(h3, 5n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], w5, {==}), Sc.exps.one(h3, Rt.L(7n), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], w, Se.exp.loc(h3, 7n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], w, {==}))))), {==}, (live3, Sh.room.after(3n, h, h3, after, 0n, room)),
          Sa.all.con(h3, Gc.Tree.leaf{Nt.Wd.lab{q0}}, Gc.Tree.con{Re.Tree.of(v), Re.Pair.trees(Re.Tree.of(a), Re.Frames.tree(Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs}))}, w3, [Sv.Val.word(v, i), w5, w], Sh.keep(3n, h, h3, after, Gc.Tree.leaf{Nt.Wd.lab{q0}}, w3, a3), Sa.all.con(h3, Re.Tree.of(v), Re.Pair.trees(Re.Tree.of(a), Re.Frames.tree(Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs})), Sv.Val.word(v, i), [w5, w], Sh.keep(3n, h, h3, after, Re.Tree.of(v), Sv.Val.word(v, i), h1), So.all.two(h3, Re.Tree.of(a), Re.Frames.tree(Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs}), w5, w, Sh.keep(3n, h, h3, after, Re.Tree.of(a), w5, a5), hw))),
          K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(a, Re.Place.value{}), Re.Frames.are_good(Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs}), K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(a, Re.Place.value{}), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, o1), o5), K.and.i(Re.Val.is_good(Fl.Val.con{rest, Fl.Val.nil{}}, Re.Place.held{}), Re.Frames.are_good(fs), K.and.i(Re.Val.is_good(rest, Re.Place.value{}), True{}, or, {==}), gf)))

def more(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +q0: List<&2, Word(8n)>, +a: Fl.Val, +w1: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +l: Sv.Ad, +a3: Ss.Here.holds(h, Gc.Tree.leaf{Nt.Wd.lab{q0}}, w3), +a5: Ss.Here.holds(h, Re.Tree.of(a), w5), +o5: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +rest: Fl.Val, +or: Ss.T(Re.Val.is_good(rest, Re.Place.value{})), +a6: Ss.Here.holds(h, Re.Tree.of(rest), Sv.Val.word(rest, l)), +no: {Nt.Test.run(Nt.Test.nil{}, Sv.Val.word(rest, l), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}) == Ss.Call.step(Ss.Fix.bs(x), Ss.Call.call{t, q0, v, a, Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs}}) : Fl.Step}, +less: Gc.Le(Rd.Call.words(Ss.Call.call{t, q0, v, a, Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs}}), Nat.add(17n, Rd.Call.words(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs})))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.nil{}, Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), Rt.Frame(Fl.Rt.apply(t), Rt.L(2n), Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)]))), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l)], Ss.Here.state(h), Ss.Fix.fs(x))):
  Rk.same(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.nil{}, Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), Rt.Frame(Fl.Rt.apply(t), Rt.L(2n), Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)]))), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l)], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Frame(Fl.Rt.apply(t), Rt.L(2n), Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)])), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l)], Ss.Here.state(h), Ss.Fix.fs(x)),
    St.run.one(n, False{}, Nt.Test.nil{}, Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), Rt.Frame(Fl.Rt.apply(t), Rt.L(2n), Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)])), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l)], h, Ss.Fix.fs(x), Sv.Val.word(rest, l), Se.exp.loc(h, 6n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l)], Sv.Val.word(rest, l), {==}), no),
    Tk.frame(x, fine, n, h, live, room, Fl.Rt.apply(t), Rt.L(2n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)]), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l)], wk, Se.exp.loc(h, 2n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l)], wk, {==}), fs, hk, rest, Rt.L(6n), l, Se.exp.loc(h, 6n, [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l)], Sv.Val.word(rest, l), {==}), a6, r => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, r),
      +w => +h3 => +live3 => +after => +hw => Rk.pass(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, Ss.Call.call{t, q0, v, a, Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs}}, Nt.Ins.run(n, Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)]), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], Ss.Here.state(h3), Ss.Fix.fs(x)), step, {==}, _ => less, framed(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, w, h3, live3, after, hw))))

# what the test for nil asks of a list: its head is a term
def Rest.term(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.con{a, _}:
      Fl.Val.is_term(a)
    case _:
      True{}

def fin(rest: Fl.Val, +t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +q0: List<&2, Word(8n)>, +a: Fl.Val, +w1: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +l: Sv.Ad, +a3: Ss.Here.holds(h, Gc.Tree.leaf{Nt.Wd.lab{q0}}, w3), +a5: Ss.Here.holds(h, Re.Tree.of(a), w5), +o5: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +or: Ss.T(Re.Val.is_good(rest, Re.Place.value{})), +a6: Ss.Here.holds(h, Re.Tree.of(rest), Sv.Val.word(rest, l)), +tr: Ss.T(Rest.term(rest))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.nil{}, Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), Rt.Frame(Fl.Rt.apply(t), Rt.L(2n), Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)]))), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l)], Ss.Here.state(h), Ss.Fix.fs(x))):
  match rest:
    case Fl.Val.lab{+k1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.lab{k1}, or, a6, {==}, {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.lab{k1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))
    case Fl.Val.rfl{}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.rfl{}, or, a6, {==}, {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.rfl{}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))
    case Fl.Val.opq{}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.opq{}, or, a6, {==}, {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.opq{}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))
    case Fl.Val.tup{+q1, +a1, +b1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.tup{q1, a1, b1}, or, a6, {==}, {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{q1, a1, b1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))
    case Fl.Val.ctor{+k1, +vs1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.ctor{k1, vs1}, or, a6, Sv.test.nil(Fl.Val.ctor{k1, vs1}, l, Nt.Wd.none{}, {==}), {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k1, vs1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))
    case Fl.Val.nat{+n1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.nat{n1}, or, a6, Sv.test.nil(Fl.Val.nat{n1}, l, Nt.Wd.none{}, {==}), {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.nat{n1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))
    case Fl.Val.u32{+u1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.u32{u1}, or, a6, Sv.test.nil(Fl.Val.u32{u1}, l, Nt.Wd.none{}, {==}), {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.u32{u1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))
    case Fl.Val.word{+n1, +ww}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.word{n1, ww}, or, a6, Sv.test.nil(Fl.Val.word{n1, ww}, l, Nt.Wd.none{}, {==}), {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.word{n1, ww}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))
    case Fl.Val.odd{+k1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.odd{k1}, or, a6, {==}, {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.odd{k1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))
    case Fl.Val.fun{+f1, +vs1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.fun{f1, vs1}, or, a6, Sv.test.nil(Fl.Val.fun{f1, vs1}, l, Nt.Wd.none{}, {==}), {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.fun{f1, vs1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))
    case Fl.Val.exp{+f1, +vs1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.exp{f1, vs1}, or, a6, Sv.test.nil(Fl.Val.exp{f1, vs1}, l, Nt.Wd.none{}, {==}), {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.exp{f1, vs1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))
    case Fl.Val.nil{}:
      last(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, a6)
    case Fl.Val.con{+a1, +b1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, Fl.Val.con{a1, b1}, or, a6, St.nil.con(b1, a1, l, tr), {==}, Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.con{a1, b1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{17n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==}))

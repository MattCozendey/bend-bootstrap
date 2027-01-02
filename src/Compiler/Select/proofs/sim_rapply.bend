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
import ../../../Shared/proofs/lin.bend as L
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
import ./rt_kit.bend as Srt_kit
import ./sim_row.bend as Ssim_ro
import ./terms.bend as Te

# Lists
# -----

def p.P() -> L.E:
  L.P{L.C{0n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.P{L.C{3n}, L.P{L.C{0n}, L.P{L.V{2n}, L.P{L.V{3n}, L.C{0n}}}}}, L.C{0n}}}}}

def p.C() -> L.E:
  L.P{L.C{17n}, L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.P{L.C{0n}, L.P{L.P{L.C{2n}, L.P{L.V{1n}, L.P{L.V{3n}, L.C{0n}}}}, L.C{0n}}}}, L.P{L.V{2n}, L.C{0n}}}}}

def eval.eq(+e: Nt.Exp, +c: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, q: {Ss.exp.state(h, e, ls) == Ss.exp.state(h, c, ls) : Maybe<&2, Nt.Wd>}, ev: Se.Evals(c, z, ls, h)) -> Se.Evals(e, z, ls, h):
  match ev:
    case Tuple{+w, Tuple{g, holds}}:
      (w, (Equal.trans(Maybe<&2, Nt.Wd>, Ss.exp.state(h, e, ls), Ss.exp.state(h, c, ls), Some{w}, q, g), holds))

# the word w passes the test o or not: the value is that of a, or of c
def pick(b: Bool, h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +a: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +g: {Ss.exp.state(h, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.if{o, e, Sl.Exp.any(), a, c}, ls) == Nt.State.exp(Ss.Here.state(h), Tl.Exp.pick(b, a, c), ls) : Maybe<&2, Nt.Wd>}:
  match b h:
    case True{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Ss.Here.state(h), o, e, Sl.Exp.any(), ls), Some{b}, Srt_kit.test.one(h, o, e, ls, w, b, g, t)) :
        {Nt.Exp.if.run(_, Ss.exp.state(h, a, ls), Ss.exp.state(h, c, ls)) == Ss.exp.state(h, a, ls) : Maybe<&2, Nt.Wd>}
      {==}
    case False{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Ss.Here.state(h), o, e, Sl.Exp.any(), ls), Some{b}, Srt_kit.test.one(h, o, e, ls, w, b, g, t)) :
        {Nt.Exp.if.run(_, Ss.exp.state(h, a, ls), Ss.exp.state(h, c, ls)) == Ss.exp.state(h, c, ls) : Maybe<&2, Nt.Wd>}
      {==}

# the part i of a list of more than one value: a load
def part.cell(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +b: Fl.Val, +i: Nat, +u: Fl.Val, +at: {Hp.Tree.at(Re.trees.of(a, b), i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, +e: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Nat, +uj: Bool,
  +g: {Ss.exp.state(h, e, ls) == Some{Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.trees.of(a, b)}, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj})) ->
  Se.Evals(Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Re.Tree.of(u), ls, h):
  eval.eq(Nt.Exp.if{Nt.Test.con{}, e, Sl.Exp.any(), Nt.Exp.load{e, i}, c}, Nt.Exp.load{e, i}, Re.Tree.of(u), ls, h, pick(True{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, i}, c, ls, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}, g, {==}),
    Sh.load(x, fine, h, live, Nt.Cell.con{}, {==}, False{}, Re.trees.of(a, b), Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, uj}, holds, i, Re.Tree.of(u), at, Sp.tree.value(u), e, ls, g))

# LAW: the head of a list
def head(b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +term: K.Yes(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Sv.Ad, +g: {Ss.exp.state(h, e, ls) == Some{Sv.word.con(a, b, j)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), Sv.word.con(a, b, j))) ->
  Se.Evals(Rt.Head(e), Re.Tree.of(a), ls, h):
  match b:
    case Fl.Val.lab{+k1}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.rfl{}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.opq{}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.tup{+q1, +a1, +b1}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.ctor{+k1, +vs1}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.nat{+n1}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.u32{+u1}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.word{+n1, +w1}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.odd{+k1}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.fun{+f1, +vs1}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.exp{+f1, +vs1}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.nil{}:
      eval.eq(Rt.Head(e), e, Re.Tree.of(a), ls, h, pick(False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 0n}, e, ls, Sv.Val.word(a, j), g, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Sv.Val.word(a, j), (g, holds)))
    case Fl.Val.con{+a1, +b1}:
      part.cell(x, fine, h, live, a, b, 0n, a, {==}, e, e, ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)

# LAW: the tail of a list
def tail(b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +term: K.Yes(Fl.Val.is_term(a)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +j: Sv.Ad, +g: {Ss.exp.state(h, e, ls) == Some{Sv.word.con(a, b, j)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), Sv.word.con(a, b, j))) ->
  Se.Evals(Rt.Tail(e), Re.Tree.of(b), ls, h):
  match b:
    case Fl.Val.lab{+k1}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.rfl{}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.opq{}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.tup{+q1, +a1, +b1}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.ctor{+k1, +vs1}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.nat{+n1}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.u32{+u1}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.word{+n1, +w1}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.odd{+k1}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.fun{+f1, +vs1}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.exp{+f1, +vs1}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)
    case Fl.Val.nil{}:
      eval.eq(Rt.Tail(e), Rt.W(Nt.Wd.nil{}), Gc.Tree.leaf{Nt.Wd.nil{}}, ls, h, pick(False{}, h, Nt.Test.con{}, e, Nt.Exp.load{e, 1n}, Rt.W(Nt.Wd.nil{}), ls, Sv.Val.word(a, j), g, Sv.test.con(a, j, Nt.Wd.none{}, term)), (Nt.Wd.nil{}, (Se.exp.imm(h, Nt.Wd.nil{}, ls), Ssim_ro.leaf.holds(h, Nt.Wd.nil{}, {==}))))
    case Fl.Val.con{+a1, +b1}:
      part.cell(x, fine, h, live, a, b, 1n, b, {==}, e, Rt.W(Nt.Wd.nil{}), ls, Sv.Ad.a(j), Sv.Ad.u(j), g, holds)

# a local for the value of e
def let(+x: Ss.Fix, +n: Nat, +h: Ss.Here, +e: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +z: Gc.Tree, -p: Nt.Res -> Data, ev: Se.Evals(e, z, ls, h), go: @+w: Nt.Wd -> Ss.Here.holds(h, z, w) -> p(Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)))) -> p(Nt.Ins.run(n, Nt.Ins.let{e, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match ev:
    case Tuple{+w, Tuple{g, holds}}:
      %Equal.sym(Nt.Res, Nt.Ins.run(n, Nt.Ins.let{e, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, e, c, ls, Ss.Here.state(h), Ss.Fix.fs(x), w, g)) : p(_)
      go(w, holds)

def more(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Sv.holds.of(h, v, i), +hk: Ss.holds.tree(h, fs, wk), +term: K.Yes(Fl.Val.is_term(v)), +o1: K.Yes(Re.is_good.value(v)), +gf: K.Yes(Re.Frames.are_good(fs)), +q0: List<&2, Word(8n)>, +a: Fl.Val, +w1: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +l: Sv.Ad, +a3: Ss.Here.holds(h, Gc.Tree.leaf{Nt.Wd.lab{q0}}, w3), +a5: Ss.holds.of(h, a, w5), +o5: K.Yes(Re.is_good.value(a)), +rest: Fl.Val, +or: K.Yes(Re.is_good.value(rest)), +a6: Sv.holds.of(h, rest, l), +no: {Nt.Test.run(Nt.Test.nil{}, Sv.Val.word(rest, l), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.apply{t, v, Te.con.lab(q0, a, rest), fs}) == Ss.Call.step(Ss.Fix.bs(x), Ss.Call.call{t, q0, v, a, Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs}}) : Fl.Step}, +less: Gc.Le(Rd.Call.words(Ss.Call.call{t, q0, v, a, Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}, fs}}), Nat.add(17n, Rd.Call.words(Ss.Call.apply{t, v, Te.con.lab(q0, a, rest), fs})))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Te.con.lab(q0, a, rest), fs}, Nt.Ins.run(n, Te.If1.nil(t), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l)], Ss.Here.state(h), Ss.Fix.fs(x))):
  +t5: Ss.Call = Ss.Call.apply{t, v, Te.con.lab(q0, a, rest), fs}
  +t4 = Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)])
  +t8 = Rt.Frame(Fl.Rt.apply(t), Rt.L(2n), Rt.L(6n), t4)
  +t3: Fl.Frame = Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}
  +t7 = Re.Pair.trees(Re.Tree.of(a), Re.Frames.tree(Con{t3, fs}))
  +t2 = Sv.Val.word(rest, l)
  +t1 = Sv.Val.word(v, i)
  +t6 = Srt_kit.exp.loc(h, 6n, [t1, w1, wk, w3, w4, w5, t2], t2, {==})
  Rk.same(x, n, t5, Nt.Ins.run(n, Te.If1.nil(t), [t1, w1, wk, w3, w4, w5, t2], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, t8, [t1, w1, wk, w3, w4, w5, t2], Ss.Here.state(h), Ss.Fix.fs(x)),
    St.run.one(n, False{}, Nt.Test.nil{}, Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), t8, [t1, w1, wk, w3, w4, w5, t2], h, Ss.Fix.fs(x), t2, t6, no),
    Tk.frame(x, fine, n, h, live, room, Fl.Rt.apply(t), Rt.L(2n), t4, [t1, w1, wk, w3, w4, w5, t2], wk, Srt_kit.exp.loc(h, 2n, [t1, w1, wk, w3, w4, w5, t2], wk, {==}), fs, hk, rest, Rt.L(6n), l, t6, a6, r => Rd.Round(x, Sn.Code.steps(x), 1n, n, t5, r),
      +w => +h3 => live3 => +after => hw => Rk.pass(x, n, t5, Ss.Call.call{t, q0, v, a, Con{t3, fs}}, Nt.Ins.run(n, t4, [t1, w1, wk, w3, w4, w5, t2, w], Ss.Here.state(h3), Ss.Fix.fs(x)), step, {==}, _ => less, Mk.jump(n, x, Ss.Call.call{t, q0, v, a, Con{t3, fs}}, [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)], [t1, w1, wk, w3, w4, w5, t2, w], h3, [w3, t1, w5, w], Srt_kit.exps.con(h3, Rt.L(3n), [Rt.L(0n), Rt.L(5n), Rt.L(7n)], [t1, w1, wk, w3, w4, w5, t2, w], w3, [t1, w5, w], Srt_kit.exp.loc(h3, 3n, [t1, w1, wk, w3, w4, w5, t2, w], w3, {==}), Srt_kit.exps.con(h3, Rt.L(0n), [Rt.L(5n), Rt.L(7n)], [t1, w1, wk, w3, w4, w5, t2, w], t1, [w5, w], Srt_kit.exp.loc(h3, 0n, [t1, w1, wk, w3, w4, w5, t2, w], t1, {==}), Srt_kit.exps.con(h3, Rt.L(5n), [Rt.L(7n)], [t1, w1, wk, w3, w4, w5, t2, w], w5, [w], Srt_kit.exp.loc(h3, 5n, [t1, w1, wk, w3, w4, w5, t2, w], w5, {==}), Sc.exps.one(h3, Rt.L(7n), [t1, w1, wk, w3, w4, w5, t2, w], w, Srt_kit.exp.loc(h3, 7n, [t1, w1, wk, w3, w4, w5, t2, w], w, {==}))))), {==}, (live3, Sh.room.after(3n, h, h3, after, 0n, room)), Sa.all.con(h3, Gc.Tree.leaf{Nt.Wd.lab{q0}}, Gc.Tree.con{Re.Tree.of(v), t7}, w3, [t1, w5, w], Sh.keep(3n, h, h3, after, Gc.Tree.leaf{Nt.Wd.lab{q0}}, w3, a3), Sa.all.con(h3, Re.Tree.of(v), t7, t1, [w5, w], Sh.keep(3n, h, h3, after, Re.Tree.of(v), t1, h1), Srt_kit.all.two(h3, Re.Tree.of(a), Re.Frames.tree(Con{t3, fs}), w5, w, Sh.keep(3n, h, h3, after, Re.Tree.of(a), w5, a5), hw))), K.and.i(Fl.Val.is_term(v) && Re.is_good.value(v) && Re.is_good.value(a), Re.Frames.are_good(Con{t3, fs}), K.and.i(Fl.Val.is_term(v) && Re.is_good.value(v), Re.is_good.value(a), K.and.i(Fl.Val.is_term(v), Re.is_good.value(v), term, o1), o5), K.and.i(Re.Val.is_good(Fl.Val.con{rest, Fl.Val.nil{}}, Re.Place.held{}), Re.Frames.are_good(fs), K.and.i(Re.is_good.value(rest), True{}, or, {==}), gf))))))

# what the test for nil asks of a list: its head is a term
def Rest.term(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.con{a, _}:
      Fl.Val.is_term(a)
    case _:
      True{}

def fin(rest: Fl.Val, +t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Sv.holds.of(h, v, i), +hk: Ss.holds.tree(h, fs, wk), +term: K.Yes(Fl.Val.is_term(v)), +o1: K.Yes(Re.is_good.value(v)), +gf: K.Yes(Re.Frames.are_good(fs)), +q0: List<&2, Word(8n)>, +a: Fl.Val, +w1: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +l: Sv.Ad, +a3: Ss.Here.holds(h, Gc.Tree.leaf{Nt.Wd.lab{q0}}, w3), +a5: Ss.holds.of(h, a, w5), +o5: K.Yes(Re.is_good.value(a)), +or: K.Yes(Re.is_good.value(rest)), +a6: Sv.holds.of(h, rest, l), +tr: K.Yes(Rest.term(rest))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Te.con.lab(q0, a, rest), fs}, Nt.Ins.run(n, Te.If1.nil(t), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l)], Ss.Here.state(h), Ss.Fix.fs(x))):
  match rest:
    case Fl.Val.lab{+k1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, {==}, {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))
    case Fl.Val.rfl{}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, {==}, {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))
    case Fl.Val.opq{}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, {==}, {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))
    case Fl.Val.tup{+q1, +a1, +b1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, {==}, {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))
    case Fl.Val.ctor{+k1, +vs1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, Sv.test.nil(rest, l, Nt.Wd.none{}, {==}), {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))
    case Fl.Val.nat{+n1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, Sv.test.nil(rest, l, Nt.Wd.none{}, {==}), {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))
    case Fl.Val.u32{+u1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, Sv.test.nil(rest, l, Nt.Wd.none{}, {==}), {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))
    case Fl.Val.word{+n1, +ww}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, Sv.test.nil(rest, l, Nt.Wd.none{}, {==}), {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))
    case Fl.Val.odd{+k1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, {==}, {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))
    case Fl.Val.fun{+f1, +vs1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, Sv.test.nil(rest, l, Nt.Wd.none{}, {==}), {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))
    case Fl.Val.exp{+f1, +vs1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, Sv.test.nil(rest, l, Nt.Wd.none{}, {==}), {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))
    case Fl.Val.nil{}:
      +t6 = Re.Pair.trees(Re.Tree.of(a), Re.Frames.tree(fs))
      +t5 = Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)])
      +t4: Ss.Call = Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, Fl.Val.nil{}}}, fs}
      +t2 = Sv.Val.word(v, i)
      +t1 = Sv.Val.word(Fl.Val.nil{}, l)
      +t3 = Nt.Ins.run(n, t5, [t2, w1, wk, w3, w4, w5, t1], Ss.Here.state(h), Ss.Fix.fs(x))
      Rk.same(x, n, t4, Nt.Ins.run(n, Te.If1.nil(t), [t2, w1, wk, w3, w4, w5, t1], Ss.Here.state(h), Ss.Fix.fs(x)), t3, St.run.one(n, True{}, Nt.Test.nil{}, Rt.L(6n), t5, Rt.Frame(Fl.Rt.apply(t), Rt.L(2n), Rt.L(6n), Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)])), [t2, w1, wk, w3, w4, w5, t1], h, Ss.Fix.fs(x), Nt.Wd.nil{}, Srt_kit.exp.loc(h, 6n, [t2, w1, wk, w3, w4, w5, t1], Nt.Wd.nil{}, {==}), {==}), Rk.pass(x, n, t4, Ss.Call.call{t, q0, v, a, fs}, t3, {==}, {==}, _ => L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs)], Nil{}, L.P{L.C{0n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{0n}}}}}, L.P{L.C{17n}, L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.P{L.C{0n}, L.P{L.V{1n}, L.C{0n}}}}, L.P{L.V{2n}, L.C{0n}}}}}, {==}), Mk.jump(n, x, Ss.Call.call{t, q0, v, a, fs}, [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)], [t2, w1, wk, w3, w4, w5, t1], h, [w3, t2, w5, wk], Srt_kit.exps.con(h, Rt.L(3n), [Rt.L(0n), Rt.L(5n), Rt.L(2n)], [t2, w1, wk, w3, w4, w5, t1], w3, [t2, w5, wk], Srt_kit.exp.loc(h, 3n, [t2, w1, wk, w3, w4, w5, t1], w3, {==}), Srt_kit.exps.con(h, Rt.L(0n), [Rt.L(5n), Rt.L(2n)], [t2, w1, wk, w3, w4, w5, t1], t2, [w5, wk], Srt_kit.exp.loc(h, 0n, [t2, w1, wk, w3, w4, w5, t1], t2, {==}), Srt_kit.exps.con(h, Rt.L(5n), [Rt.L(2n)], [t2, w1, wk, w3, w4, w5, t1], w5, [wk], Srt_kit.exp.loc(h, 5n, [t2, w1, wk, w3, w4, w5, t1], w5, {==}), Sc.exps.one(h, Rt.L(2n), [t2, w1, wk, w3, w4, w5, t1], wk, Srt_kit.exp.loc(h, 2n, [t2, w1, wk, w3, w4, w5, t1], wk, {==}))))), {==}, (live, Sh.room.less(h, 0n, 3n, room)), Sa.all.con(h, Gc.Tree.leaf{Nt.Wd.lab{q0}}, Gc.Tree.con{Re.Tree.of(v), t6}, w3, [t2, w5, wk], a3, Sa.all.con(h, Re.Tree.of(v), t6, t2, [w5, wk], h1, Srt_kit.all.two(h, Re.Tree.of(a), Re.Frames.tree(fs), w5, wk, a5, hk))), K.and.i(Fl.Val.is_term(v) && Re.is_good.value(v) && Re.is_good.value(a), Re.Frames.are_good(fs), K.and.i(Fl.Val.is_term(v) && Re.is_good.value(v), Re.is_good.value(a), K.and.i(Fl.Val.is_term(v), Re.is_good.value(v), term, o1), o5), gf))))
    case Fl.Val.con{+a1, +b1}:
      more(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, w1, w3, w4, w5, l, a3, a5, o5, rest, or, a6, St.nil.con(b1, a1, l, tr), {==}, L.le([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Re.words.tree2(fs), Gc.Tree.words(Re.Tree.of(rest))], Nil{}, p.P(), p.C(), {==}))

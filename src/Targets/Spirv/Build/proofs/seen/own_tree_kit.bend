# tree_kit.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_gc_spec.bend as Gc0
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_test.bend as StQ0
import ../../../../../Compiler/Select/proofs/tree_kit.bend as Me9
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ./plain_sim_run.bend as Sr0
import ./own_rt_kit.bend as RkQ0
import ./own_sim_spec.bend as SsQ0
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ./plain_rt_kit.bend as Rk0
import ../../../../../Compiler/Select/proofs/tree_num.bend as Tn
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ../../../../../Compiler/Select/proofs/tree_view.bend as Tv
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ./own_sim_heap.bend as ShQ0
import ../../../../../Compiler/Select/proofs/own/tree_kit.bend as Me0
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_half.bend as Af
import ../../../../../Compiler/Select/proofs/sim_array.bend as Ar
import ./own_sim_array.bend as ArQ0

def Run(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Nt.Res:
  Gv9.Ins.run(own9, n, c, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x))

def Exp.is(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}

def one(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, g: Exp.is(own9, h, e, ls, w), t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
  k: p(Run(own9, x, n, Sr.Pick(b, c, d), ls, h))) -> p(Run(own9, x, n, Nt.Ins.if{o, e, Sl.Exp.any(), c, d}, ls, h)):
  Me9.res.same(p, Run(own9, x, n, Nt.Ins.if{o, e, Sl.Exp.any(), c, d}, ls, h), Run(own9, x, n, Sr.Pick(b, c, d), ls, h), StQ0.run.one(own9, n, b, o, e, c, d, ls, h, Ss.Fix.fs(x), w, g, t), k)

def two(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Exp, +f: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +y: Nt.Wd, g1: Exp.is(own9, h, e, ls, w), g2: Exp.is(own9, h, f, ls, y), t: {Nt.Test.run(o, w, y) == Some{b} : Maybe<&2, Bool>},
  k: p(Run(own9, x, n, Sr.Pick(b, c, d), ls, h))) -> p(Run(own9, x, n, Nt.Ins.if{o, e, f, c, d}, ls, h)):
  Me9.res.same(p, Run(own9, x, n, Nt.Ins.if{o, e, f, c, d}, ls, h), Run(own9, x, n, Sr.Pick(b, c, d), ls, h), Sr0.run.if(own9, n, b, o, e, f, c, d, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), RkQ0.test.two(own9, h, o, e, f, ls, w, y, Some{b}, g1, g2, t)), k)

def let(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, g: Exp.is(own9, h, e, ls, w), k: p(Run(own9, x, n, d, Nt.Wds.snoc(ls, w), h))) -> p(Run(own9, x, n, Nt.Ins.let{e, d}, ls, h)):
  Me9.res.same(p, Run(own9, x, n, Nt.Ins.let{e, d}, ls, h), Run(own9, x, n, d, Nt.Wds.snoc(ls, w), h), Sr0.run.let(own9, n, e, d, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, g), k)

def ret(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, g: Exp.is(own9, h, e, ls, w), k: p(Nt.Res.ret{w, SsQ.Here.state(own9, h)})) -> p(Run(own9, x, n, Nt.Ins.ret{e}, ls, h)):
  Me9.res.same(p, Run(own9, x, n, Nt.Ins.ret{e}, ls, h), Nt.Res.ret{w, SsQ.Here.state(own9, h)}, Sr0.run.ret(own9, n, e, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, g), k)

def go(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, g: {Gv9.State.exps(own9, SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, k: p(SsQ0.Helper.run(own9, x, n, u, ws, h))) -> p(Run(own9, x, 1n+n, Rt.Go(u, es), ls, h)):
  Me9.res.same(p, Run(own9, x, 1n+n, Rt.Go(u, es), ls, h), SsQ0.Helper.run(own9, x, n, u, ws, h), Sr0.run.jump(own9, n, Nt.Fn.rt{u}, es, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), ws, g), k)

def fun(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +u: Nat, +m: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +h: Ss.Here, found: {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}) == Some{Rt.Def(u, m, c)} : Maybe<&2, Nt.Fun>}, len: Ss.T(Nat.is_eq(m, List.length(&2, Nt.Wd, ws))), k: p(Run(own9, x, n, c, ws, h))) -> p(SsQ0.Helper.run(own9, x, n, u, ws, h)):
  Me9.res.same(p, SsQ0.Helper.run(own9, x, n, u, ws, h), Run(own9, x, n, c, ws, h), Rk0.fn.run(own9, n, Nt.Fn.rt{u}, m, c, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), found, len), k)

# go and fun for a function without a mark; they do not hold for one with a mark
def free.go(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, g: {Gv9.State.exps(own9, SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, k: p(SsQ0.Helper.run(own9, x, n, u, ws, h)), no: {Ck.Is.bulk(Nt.Fn.rt{u}) == False{} : Bool}) -> p(Run(own9, x, 1n+n, Rt.Go(u, es), ls, h)):
  Me9.res.same(p, Run(own9, x, 1n+n, Rt.Go(u, es), ls, h), SsQ0.Helper.run(own9, x, n, u, ws, h), Equal.trans(Nt.Res, Run(own9, x, 1n+n, Rt.Go(u, es), ls, h), Gc0.Fn.at(own9, n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Sr0.run.jump(own9, n, Nt.Fn.rt{u}, es, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), ws, g), Equal.sym(Nt.Res, Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Gc0.Fn.at(own9, n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Rk0.free.at(own9, n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), no))), k)

def free.fun(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +u: Nat, +m: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +h: Ss.Here, found: {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}) == Some{Rt.Def(u, m, c)} : Maybe<&2, Nt.Fun>}, len: Ss.T(Nat.is_eq(m, List.length(&2, Nt.Wd, ws))), k: p(Run(own9, x, n, c, ws, h)), no: {Ck.Is.bulk(Nt.Fn.rt{u}) == False{} : Bool}) -> p(SsQ0.Helper.run(own9, x, n, u, ws, h)):
  Me9.res.same(p, SsQ0.Helper.run(own9, x, n, u, ws, h), Run(own9, x, n, c, ws, h), Rk0.free.run(own9, n, Nt.Fn.rt{u}, m, c, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), found, len, no), k)

def loc(+own9: Ow.Own, +h: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, -w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Exp.is(own9, h, Rt.L(i), ls, w):
  RkQ0.exp.loc(own9, h, i, ls, w, g)

def imm(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> Exp.is(own9, h, Rt.W(w), ls, w):
  RkQ0.exp.imm(own9, h, w, ls)

def shl(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +n: Nat, +g: Exp.is(own9, h, e, ls, Tn.Wn(n))) -> Exp.is(own9, h, Rt.Op.u32(Nt.Prim.u32_shl{}, e, e), ls, Tn.Wn(Nat.double(n))):
  RkQ0.exp.op(own9, h, Nt.Op.prim{Nt.Prim.u32_shl{}}, e, e, ls, Tn.Wn(n), Tn.Wn(n), Some{Tn.Wn(Nat.double(n))}, g, g, Tn.op.shl(n))

def shr(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +n: Nat, +f: W.Fits(n), +g: Exp.is(own9, h, e, ls, Tn.Wn(n))) -> Exp.is(own9, h, Rt.Op.u32(Nt.Prim.u32_shr{}, e, e), ls, Tn.Wn(Nt.Nat.half(n))):
  RkQ0.exp.op(own9, h, Nt.Op.prim{Nt.Prim.u32_shr{}}, e, e, ls, Tn.Wn(n), Tn.Wn(n), Some{Tn.Wn(Nt.Nat.half(n))}, g, g, Tn.op.shr(n, f))

def sub(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Nat, +j: Nat, le: W.T(Nat.is_le(j, i)), g1: Exp.is(own9, h, e, ls, Tn.Wn(i)), g2: Exp.is(own9, h, f, ls, Tn.Wn(j))) -> Exp.is(own9, h, Rt.Op.u32(Nt.Prim.u32_sub{}, e, f), ls, Tn.Wn(Nat.sub(i, j))):
  RkQ0.exp.op(own9, h, Nt.Op.prim{Nt.Prim.u32_sub{}}, e, f, ls, Tn.Wn(i), Tn.Wn(j), Some{Tn.Wn(Nat.sub(i, j))}, g1, g2, Tn.op.sub(i, j, le))

def count(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +p: Nat, +s: Nat, +k: Nat, +u: Bool, g: Exp.is(own9, h, e, ls, Nt.Wd.arr{p, s, k, u})) -> Exp.is(own9, h, Sl.Exp.count(e), ls, Tn.Wn(W.Size(k))):
  RkQ0.exp.op(own9, h, Nt.Op.count{}, e, Sl.Exp.any(), ls, Nt.Wd.arr{p, s, k, u}, Nt.Wd.none{}, Some{Tn.Wn(W.Size(k))}, g, imm(own9, h, Nt.Wd.none{}, ls), Tv.count(p, s, k, u, Nt.Wd.none{}))

def Part(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +u: Fl.Val) -> Data:
  Hp.Ex(Nt.Wd, y => Gc.And(Exp.is(own9, h, e, ls, y), SsQ.Here.holds(own9, h, Re.Tree.of(u), y)))

def leaf.part(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +u: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Leaf(u)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: Exp.is(own9, h, e, ls, w)) -> Part(own9, h, Nt.Exp.load{e, 0n}, ls, u):
  +d = Fl.Val.is_data(W.Leaf(u))
  +zs = {Gc.Tree.con{Re.Tree.of(u), Gc.Tree.nil{}} : Gc.Tree}
  ShQ0.load.cell(own9, x, fine, h, live, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, Me0.solid.of(own9, h, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, deep, holds), 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), e, ls, g)

def node.part(+own9: Ow.Own, b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Node(a, c)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: Exp.is(own9, h, e, ls, w)) -> Part(own9, h, Nt.Exp.load{e, Af.Half.i(b)}, ls, Me9.Side(b, a, c)):
  match b:
    case True{}:
      ShQ0.load.cell(own9, x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, Me0.solid.of(own9, h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, deep, holds), 0n, Re.Tree.of(a), {==}, Sp.tree.value(a), e, ls, g)
    case False{}:
      ShQ0.load.cell(own9, x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, Me0.solid.of(own9, h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, deep, holds), 1n, Re.Tree.of(c), {==}, Sp.tree.value(c), e, ls, g)

def node.half(+own9: Ow.Own, b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Node(a, c)), w), +l: Nat, +ls: List<&2, Nt.Wd>, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) -> Part(own9, h, Sl.Exp.half(l, b), ls, Me9.Side(b, a, c)):
  match b:
    case True{}:
      ArQ0.half(own9, x, fine, h, live, True{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), Re.Tree.of(a), Sp.tree.value(a), g, holds, {==})
    case False{}:
      ArQ0.half(own9, x, fine, h, live, False{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), Re.Tree.of(c), Sp.tree.value(c), g, holds, {==})

# tree_kit.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../tree_kit.bend as Me9
import ./sim_test.bend as StQ
import ../../impl.bend as Sl
import ../sim_run.bend as Sr
import ./rt_kit.bend as RkQ
import ../../../Runtime/impl.bend as Rt
import ../rt_kit.bend as Rk
import ../tree_num.bend as Tn
import ../walk_val.bend as W
import ../tree_view.bend as Tv
import ./sim_val.bend as SvQ
import ../../../Flow/impl.bend as Fl
import ../rel.bend as Re
import ../sim_pt.bend as Sp
import ../tree_flow.bend as Tf
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ./sim_heap.bend as ShQ
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/arr_half.bend as Af
import ../sim_array.bend as Ar
import ./sim_array.bend as ArQ
import ./sim_pt.bend as SpQ
import ./sim_seen.bend as SkQ
import ./sim_open.bend as SoQ
import ./tree_spec.bend as TsQ
import ./tree_view.bend as TvQ

def Run(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Nt.Res:
  Nt.Ins.run(n, c, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x))

def Exp.is(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}

def one(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, g: Exp.is(own9, h, e, ls, w), t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
  k: p(Run(own9, x, n, Sr.Pick(b, c, d), ls, h))) -> p(Run(own9, x, n, Nt.Ins.if{o, e, Sl.Exp.any(), c, d}, ls, h)):
  Me9.res.same(p, Run(own9, x, n, Nt.Ins.if{o, e, Sl.Exp.any(), c, d}, ls, h), Run(own9, x, n, Sr.Pick(b, c, d), ls, h), StQ.run.one(own9, n, b, o, e, c, d, ls, h, Ss.Fix.fs(x), w, g, t), k)

def two(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Exp, +f: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +y: Nt.Wd, g1: Exp.is(own9, h, e, ls, w), g2: Exp.is(own9, h, f, ls, y), t: {Nt.Test.run(o, w, y) == Some{b} : Maybe<&2, Bool>},
  k: p(Run(own9, x, n, Sr.Pick(b, c, d), ls, h))) -> p(Run(own9, x, n, Nt.Ins.if{o, e, f, c, d}, ls, h)):
  Me9.res.same(p, Run(own9, x, n, Nt.Ins.if{o, e, f, c, d}, ls, h), Run(own9, x, n, Sr.Pick(b, c, d), ls, h), Sr.run.if(n, b, o, e, f, c, d, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), RkQ.test.two(own9, h, o, e, f, ls, w, y, Some{b}, g1, g2, t)), k)

def let(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, g: Exp.is(own9, h, e, ls, w), k: p(Run(own9, x, n, d, Nt.Wds.snoc(ls, w), h))) -> p(Run(own9, x, n, Nt.Ins.let{e, d}, ls, h)):
  Me9.res.same(p, Run(own9, x, n, Nt.Ins.let{e, d}, ls, h), Run(own9, x, n, d, Nt.Wds.snoc(ls, w), h), Sr.run.let(n, e, d, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, g), k)

def ret(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, g: Exp.is(own9, h, e, ls, w), k: p(Nt.Res.ret{w, SsQ.Here.state(own9, h)})) -> p(Run(own9, x, n, Nt.Ins.ret{e}, ls, h)):
  Me9.res.same(p, Run(own9, x, n, Nt.Ins.ret{e}, ls, h), Nt.Res.ret{w, SsQ.Here.state(own9, h)}, Sr.run.ret(n, e, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, g), k)

def go(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, g: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, k: p(SsQ.Helper.run(own9, x, n, u, ws, h))) -> p(Run(own9, x, 1n+n, Rt.Go(u, es), ls, h)):
  Me9.res.same(p, Run(own9, x, 1n+n, Rt.Go(u, es), ls, h), SsQ.Helper.run(own9, x, n, u, ws, h), Sr.run.jump(n, Nt.Fn.rt{u}, es, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), ws, g), k)

def fun(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +u: Nat, +m: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +h: Ss.Here, found: {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}) == Some{Rt.Def(u, m, c)} : Maybe<&2, Nt.Fun>}, len: Ss.T(Nat.is_eq(m, List.length(&2, Nt.Wd, ws))), k: p(Run(own9, x, n, c, ws, h))) -> p(SsQ.Helper.run(own9, x, n, u, ws, h)):
  Me9.res.same(p, SsQ.Helper.run(own9, x, n, u, ws, h), Run(own9, x, n, c, ws, h), Rk.fn.run(n, Nt.Fn.rt{u}, m, c, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), found, len), k)

def loc(+own9: Ow.Own, +h: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, -w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Exp.is(own9, h, Rt.L(i), ls, w):
  RkQ.exp.loc(own9, h, i, ls, w, g)

def imm(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> Exp.is(own9, h, Rt.W(w), ls, w):
  RkQ.exp.imm(own9, h, w, ls)

def shl(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +n: Nat, +g: Exp.is(own9, h, e, ls, Tn.Wn(n))) -> Exp.is(own9, h, Rt.Op.u32(Nt.Prim.u32_shl{}, e, e), ls, Tn.Wn(Nat.double(n))):
  RkQ.exp.op(own9, h, Nt.Op.prim{Nt.Prim.u32_shl{}}, e, e, ls, Tn.Wn(n), Tn.Wn(n), Some{Tn.Wn(Nat.double(n))}, g, g, Tn.op.shl(n))

def shr(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +n: Nat, +f: W.Fits(n), +g: Exp.is(own9, h, e, ls, Tn.Wn(n))) -> Exp.is(own9, h, Rt.Op.u32(Nt.Prim.u32_shr{}, e, e), ls, Tn.Wn(Nt.Nat.half(n))):
  RkQ.exp.op(own9, h, Nt.Op.prim{Nt.Prim.u32_shr{}}, e, e, ls, Tn.Wn(n), Tn.Wn(n), Some{Tn.Wn(Nt.Nat.half(n))}, g, g, Tn.op.shr(n, f))

def sub(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Nat, +j: Nat, le: W.T(Nat.is_le(j, i)), g1: Exp.is(own9, h, e, ls, Tn.Wn(i)), g2: Exp.is(own9, h, f, ls, Tn.Wn(j))) -> Exp.is(own9, h, Rt.Op.u32(Nt.Prim.u32_sub{}, e, f), ls, Tn.Wn(Nat.sub(i, j))):
  RkQ.exp.op(own9, h, Nt.Op.prim{Nt.Prim.u32_sub{}}, e, f, ls, Tn.Wn(i), Tn.Wn(j), Some{Tn.Wn(Nat.sub(i, j))}, g1, g2, Tn.op.sub(i, j, le))

def count(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +p: Nat, +s: Nat, +k: Nat, +u: Bool, g: Exp.is(own9, h, e, ls, Nt.Wd.arr{p, s, k, u})) -> Exp.is(own9, h, Sl.Exp.count(e), ls, Tn.Wn(W.Size(k))):
  RkQ.exp.op(own9, h, Nt.Op.count{}, e, Sl.Exp.any(), ls, Nt.Wd.arr{p, s, k, u}, Nt.Wd.none{}, Some{Tn.Wn(W.Size(k))}, g, imm(own9, h, Nt.Wd.none{}, ls), Tv.count(p, s, k, u, Nt.Wd.none{}))

def celled(+own9: Ow.Own, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +term: Ss.T(Fl.Val.is_term(v)), deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> Me9.Celled(v, w):
  Me9.celled.at(v, w, term, deep, SvQ.tree.word(own9, Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def kind(+own9: Ow.Own, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> Me9.Sort(v, w):
  +c = {celled(own9, h, v, w, term, deep, holds) : Me9.Celled(v, w)}
  Me9.kind.of(Tf.Is(v, Sl.Name.leaf(), 1n), Tf.Is(v, Sl.Name.node(), 2n), v, w, good, {==}, {==}, Me9.exact.of(v, w, Sl.Name.leaf(), 1n, term, c), Me9.exact.of(v, w, Sl.Name.node(), 2n, term, c))

def solid.open(+own9: Ow.Own, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, deep: Tv.Deep(w), o: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, w), Ow.Cell(own9, t, d, zs, m, new, old, w))) -> Ow.Cell(own9, t, d, zs, m, new, old, w):
  match o:
    case Inl{f}:
      Me9.flat.arr(t, d, zs, m, w, Ow.Cell(own9, t, d, zs, m, new, old, w), deep, f)
    case Inr{c}:
      c

def solid.of(+own9: Ow.Own, h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{t, d, zs}, w)) -> ShQ.Here.cell(own9, h, t, d, zs, w):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      solid.open(own9, t, d, zs, m, new, old, w, deep, Ow.open(own9, t, d, zs, m, new, old, w, holds))

def Part(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +u: Fl.Val) -> Data:
  Hp.Ex(Nt.Wd, y => Gc.And(Exp.is(own9, h, e, ls, y), SsQ.Here.holds(own9, h, Re.Tree.of(u), y)))

def leaf.part(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +u: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Leaf(u)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: Exp.is(own9, h, e, ls, w)) -> Part(own9, h, Nt.Exp.load{e, 0n}, ls, u):
  +d = Fl.Val.is_data(W.Leaf(u))
  +zs = {Gc.Tree.con{Re.Tree.of(u), Gc.Tree.nil{}} : Gc.Tree}
  ShQ.load.cell(own9, x, fine, h, live, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, solid.of(own9, h, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, deep, holds), 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), e, ls, g)

def node.part(+own9: Ow.Own, b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Node(a, c)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: Exp.is(own9, h, e, ls, w)) -> Part(own9, h, Nt.Exp.load{e, Af.Half.i(b)}, ls, Me9.Side(b, a, c)):
  match b:
    case True{}:
      ShQ.load.cell(own9, x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, solid.of(own9, h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, deep, holds), 0n, Re.Tree.of(a), {==}, Sp.tree.value(a), e, ls, g)
    case False{}:
      ShQ.load.cell(own9, x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, solid.of(own9, h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), w, deep, holds), 1n, Re.Tree.of(c), {==}, Sp.tree.value(c), e, ls, g)

def node.half(+own9: Ow.Own, b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Node(a, c)), w), +l: Nat, +ls: List<&2, Nt.Wd>, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) -> Part(own9, h, Sl.Exp.half(l, b), ls, Me9.Side(b, a, c)):
  match b:
    case True{}:
      ArQ.half(own9, x, fine, h, live, True{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), Re.Tree.of(a), Sp.tree.value(a), g, holds, {==})
    case False{}:
      ArQ.half(own9, x, fine, h, live, False{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Me9.Node.trees(a, c), Re.Tree.of(c), Sp.tree.value(c), g, holds, {==})

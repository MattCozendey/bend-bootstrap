# tree_size.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../tree_size.bend as Me9
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../rel.bend as Re
import ../tree_kit.bend as Tk
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./tree_kit.bend as TkQ
import ../tree_num.bend as Tn
import ../../impl.bend as Sl
import ../../../Runtime/impl.bend as Rt
import ../walk_val.bend as W
import ../rt_kit.bend as Rk
import ../tree_spec.bend as Ts
import ../../../../Shared/proofs/nums.bend as Nu
import ../tree_flow.bend as Tf
import ../tree_view.bend as Tv
import ./tree_view.bend as TvQ
import ../../../../Shared/proofs/kit.bend as K
import ./tree_spec.bend as TsQ
import ./walk_fast.bend as FaQ
import ./rt_kit.bend as RkQ

def Before(+own9: Ow.Own, e: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat) -> Type:
  match e:
    case 0n:
      Unit
    case 1n+(+p):
      @+v: Fl.Val -> @+w: Nt.Wd -> @+n: Nat -> Tk.Fine(v) -> SsQ.Here.holds(own9, h, Re.Tree.of(v), w) -> Me9.Says(x, h, p, 1n+m, v, w, n)

def next.go(+own9: Ow.Own, +p: Nat, n: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat, +a: Fl.Val, +w: Nt.Wd, fa: Tk.Fine(a), i: TkQ.Part(own9, h, Sl.Exp.half(0n, True{}), Me9.Args(w, m), a), ih: Before(own9, 1n+p, x, h, m)) -> Me9.Said(1n+p, m, Fl.Depth.node(True{}, Fl.Val.depth(a)), h, n, Tk.Run(x, n, Rt.Go(Sl.Rt.tree.size(), Me9.Half.es()), Me9.Args(w, m), h)):
  match n i:
    case 0n _:
      Inl{({==}, {==})}
    case 1n+(+q) Tuple{+y, Tuple{g, holds}}:
      Tk.go(r => Me9.Said(1n+p, m, Fl.Depth.node(True{}, Fl.Val.depth(a)), h, 1n+q, r), x, q, Sl.Rt.tree.size(), Me9.Half.es(), Me9.Args(w, m), h, Me9.Args(y, 1n+m),
        Rk.exps.two(h, Sl.Exp.half(0n, True{}), Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(1n), Rt.L(1n)), Me9.Args(w, m), y, Tn.Wn(W.Size(1n+m)), g, Tk.shl(h, Rt.L(1n), Me9.Args(w, m), W.Size(m), Tk.loc(h, 1n, Me9.Args(w, m), Tn.Wn(W.Size(m)), {==}))),
        Me9.later(p, m, Fl.Val.depth(a), h, q, Ss.Helper.run(x, q, Sl.Rt.tree.size(), Me9.Args(y, 1n+m), h), ih(a)(y)(q)(fa)(holds)))

def next(+own9: Ow.Own, e: Nat, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +a: Fl.Val, +w: Nt.Wd, fa: Tk.Fine(a), i: TkQ.Part(own9, h, Sl.Exp.half(0n, True{}), Me9.Args(w, m), a), ih: Before(own9, e, x, h, m)) -> Me9.Said(e, m, Fl.Depth.node(True{}, Fl.Val.depth(a)), h, n, Tk.Run(x, n, Me9.Next.code(), Me9.Args(w, m), h)):
  match e:
    case 0n:
      +d = Fl.Depth.node(True{}, Fl.Val.depth(a))
      Tk.two(r => Me9.Said(0n, m, d, h, n, r), x, n, False{}, Nt.Test.rel{Nt.Rel.lt{}}, Rt.L(1n), Me9.Small(), Rt.Go(Sl.Rt.tree.size(), Me9.Half.es()), Me9.None.code(), Me9.Args(w, m), h, Tn.Wn(W.Size(m)), Ts.Wu(2147483648), Tk.loc(h, 1n, Me9.Args(w, m), Tn.Wn(W.Size(m)), {==}), Tk.imm(h, Ts.Wu(2147483648), Me9.Args(w, m)),
        Me9.lt.end(m, em),
        Tk.ret(r => Me9.Said(0n, m, d, h, n, r), x, n, Rt.W(Nt.Wd.nil{}), Me9.Args(w, m), h, Nt.Wd.nil{}, Tk.imm(h, Nt.Wd.nil{}, Me9.Args(w, m)), Me9.said.last(0n, m, d, h, n, Nt.Wd.nil{}, Me9.big.depth(Fl.Val.depth(a), m, em))))
    case 1n+(+p):
      +d = Fl.Depth.node(True{}, Fl.Val.depth(a))
      Tk.two(r => Me9.Said(1n+p, m, d, h, n, r), x, n, True{}, Nt.Test.rel{Nt.Rel.lt{}}, Rt.L(1n), Me9.Small(), Rt.Go(Sl.Rt.tree.size(), Me9.Half.es()), Me9.None.code(), Me9.Args(w, m), h, Tn.Wn(W.Size(m)), Ts.Wu(2147483648), Tk.loc(h, 1n, Me9.Args(w, m), Tn.Wn(W.Size(m)), {==}), Tk.imm(h, Ts.Wu(2147483648), Me9.Args(w, m)),
        Me9.lt.top(m, p, em),
        next.go(own9, p, n, x, h, m, a, w, fa, i, ih))

def half(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +a: Fl.Val, +c: Fl.Val, +ev: {v == W.Node(a, c) : Fl.Val}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd,
  +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), ih: Before(own9, e, x, h, m)) -> Me9.G(x, h, e, m, v, w, n, Me9.Next.code()):
  %Equal.sym(Fl.Val, v, W.Node(a, c), ev) : Me9.G(x, h, e, m, _, w, n, Me9.Next.code())
  next(own9, e, n, x, h, m, em, a, w, Tk.node.fine(True{}, a, c, (%ev : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good)),
    TkQ.node.half(own9, True{}, x, fine, h, live, a, c, w, (%ev : SsQ.Here.holds(own9, h, Re.Tree.of(_), w); holds), 0n, Me9.Args(w, m), {==}), ih)

def cell.of(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd,
  +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +deep: Tv.Deep(w), s: Tk.Sort(v, w), ih: Before(own9, e, x, h, m)) -> Me9.G(x, h, e, m, v, w, n, Me9.Code()):
  match s:
    case Inl{Tuple{Tuple{+u, ev0}, t}}:
      +ev = {ev0 : {v == W.Leaf(u) : Fl.Val}}
      +sn = Tk.exact.of(v, w, Sl.Name.node(), 2n, term, TkQ.celled(own9, h, v, w, term, deep, holds))
      Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), (%ev : Tk.Says(Tk.Node.test(), w, Tf.Is(_, Sl.Name.node(), 2n)); sn),
        Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Leaf.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), deep,
          Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Me9.None.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), t,
            Me9.ret.n(e, n, x, h, m, Me9.m.le(e, m, em), v, (%Equal.sym(Fl.Val, v, W.Leaf(u), ev) : {Fl.Val.depth(_) == Some{0n} : Maybe<&2, Nat>}; {==}), w))))
    case Inr{Tuple{no, Inl{Tuple{Tuple{+a, Tuple{+c, ev}}, t}}}}:
      Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), t,
        half(own9, e, n, x, fine, h, live, m, em, v, a, c, ev, good, w, holds, ih))
    case Inr{Tuple{no, Inr{Tuple{no2, Tuple{f1, f2}}}}}:
      Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), no2,
        Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Leaf.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), deep,
          Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Me9.None.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), no,
            (%Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(v), None{}, Tf.none.depth(v, f1, f2)) : Me9.Said(e, m, _, h, n, Tk.Run(x, n, Me9.None.code(), Me9.Args(w, m), h));
              Tk.ret(r => Me9.Said(e, m, None{}, h, n, r), x, n, Rt.W(Nt.Wd.nil{}), Me9.Args(w, m), h, Nt.Wd.nil{}, Tk.imm(h, Nt.Wd.nil{}, Me9.Args(w, m)), Me9.said.last(e, m, None{}, h, n, Nt.Wd.nil{}, {==}))))))

def view(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), i: Tv.View(x, h, v, w), ih: Before(own9, e, x, h, m)) -> Me9.G(x, h, e, m, v, w, n, Me9.Code()):
  match i:
    case Inl{+deep}:
      cell.of(own9, e, n, x, fine, h, live, m, em, v, term, good, w, holds, deep, TkQ.kind(own9, h, v, w, term, good, deep, holds), ih)
    case Inr{f}:
      Me9.flat(e, n, x, h, m, em, v, w, f)

def step(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, f: Tk.Fine(v), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), ih: Before(own9, e, x, h, m)) -> Me9.Says(x, h, e, m, v, w, n):
  match f:
    case Tuple{+term, +good}:
      Tk.fun(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, Sl.Rt.tree.size(), 2n, Me9.Code(), Me9.Args(w, m), h, Tk.size.found(x), {==}, view(own9, e, n, x, fine, h, live, m, em, v, term, good, w, holds, TvQ.view(own9, x, h, live, v, term, good, w, holds), ih))

def walk(+own9: Ow.Own, e: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +w: Nt.Wd, +n: Nat, f: Tk.Fine(v), +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> Me9.Says(x, h, e, m, v, w, n):
  match e:
    case 0n:
      step(own9, 0n, n, x, fine, h, live, m, em, v, f, w, holds, Unit{})
    case 1n+(+p):
      step(own9, 1n+p, n, x, fine, h, live, m, em, v, f, w, holds, v2 => w2 => n2 => f2 => h2 => walk(own9, p, x, fine, h, live, 1n+m, Equal.trans(Nat, Nat.add(p, 1n+m), 1n+Nat.add(p, m), Nu.n31(), K.add.succ(p, m), em), v2, w2, n2, f2, h2))

def TsQ.size(own9, x, fine, h, live, v, term, good, w, holds, n):
  Me9.last(x, h, v, n, Ss.Helper.run(x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h), walk(own9, Nu.n31(), x, fine, h, live, 0n, {==}, v, w, n, (term, good), holds))

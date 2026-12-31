# tree_size.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../tree_size.bend as Me9
import ./tree_kit.bend as TkQ
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../walk_val.bend as W
import ../tree_kit.bend as Tk
import ../../impl.bend as Sl
import ../tree_view.bend as Tv
import ../../../Runtime/impl.bend as Rt
import ../tree_flow.bend as Tf
import ./tree_view.bend as TvQ
import ../../../../Shared/proofs/kit.bend as K
import ./tree_spec.bend as TsQ
import ../tree_spec.bend as Ts
import ./rt_kit.bend as RkQ

def half(+e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +a: Fl.Val, +c: Fl.Val, +ev: {v == W.Node(a, c) : Fl.Val}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd,
  +holds: Ss.Here.holds(h, Re.Tree.of(v), w), ih: Me9.Before(e, x, h, m)) -> Me9.G(x, h, e, m, v, w, n, Me9.Next.code()):
  %Equal.sym(Fl.Val, v, W.Node(a, c), ev) : Me9.G(x, h, e, m, _, w, n, Me9.Next.code())
  Me9.next(e, n, x, h, m, em, a, w, Tk.node.fine(True{}, a, c, (%ev : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good)),
    TkQ.node.half(True{}, x, fine, h, live, a, c, w, (%ev : Ss.Here.holds(h, Re.Tree.of(_), w); holds), 0n, Me9.Args(w, m), {==}), ih)

def cell.of(+e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd,
  +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +deep: Tv.Deep(w), s: Tk.Sort(v, w), ih: Me9.Before(e, x, h, m)) -> Me9.G(x, h, e, m, v, w, n, Me9.Code()):
  match s:
    case Inl{Tuple{Tuple{+u, ev0}, t}}:
      +ev = {ev0 : {v == W.Leaf(u) : Fl.Val}}
      +sn = Tk.exact.of(v, w, Sl.Name.node(), 2n, term, Tk.celled(h, v, w, term, deep, holds))
      Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), (%ev : Tk.Says(Tk.Node.test(), w, Tf.Is(_, Sl.Name.node(), 2n)); sn),
        Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Leaf.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), deep,
          Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Me9.None.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), t,
            Me9.ret.n(e, n, x, h, m, Me9.m.le(e, m, em), v, (%Equal.sym(Fl.Val, v, W.Leaf(u), ev) : {Fl.Val.depth(_) == Some{0n} : Maybe<&2, Nat>}; {==}), w))))
    case Inr{Tuple{no, Inl{Tuple{Tuple{+a, Tuple{+c, ev}}, t}}}}:
      Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), t,
        half(e, n, x, fine, h, live, m, em, v, a, c, ev, good, w, holds, ih))
    case Inr{Tuple{no, Inr{Tuple{no2, Tuple{f1, f2}}}}}:
      Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), no2,
        Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Leaf.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), deep,
          Tk.one(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Me9.None.code(), Me9.Args(w, m), h, w, Me9.loc0(h, w, m), no,
            (%Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(v), None{}, Tf.none.depth(v, f1, f2)) : Me9.Said(e, m, _, h, n, Tk.Run(x, n, Me9.None.code(), Me9.Args(w, m), h));
              Tk.ret(r => Me9.Said(e, m, None{}, h, n, r), x, n, Rt.W(Nt.Wd.nil{}), Me9.Args(w, m), h, Nt.Wd.nil{}, Tk.imm(h, Nt.Wd.nil{}, Me9.Args(w, m)), Me9.said.last(e, m, None{}, h, n, Nt.Wd.nil{}, {==}))))))

def view(+e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), i: Tv.View(x, h, v, w), ih: Me9.Before(e, x, h, m)) -> Me9.G(x, h, e, m, v, w, n, Me9.Code()):
  match i:
    case Inl{+deep}:
      cell.of(e, n, x, fine, h, live, m, em, v, term, good, w, holds, deep, Tk.kind(h, v, w, term, good, deep, holds), ih)
    case Inr{f}:
      Me9.flat(e, n, x, h, m, em, v, w, f)

def step(+e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, f: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), ih: Me9.Before(e, x, h, m)) -> Me9.Says(x, h, e, m, v, w, n):
  match f:
    case Tuple{+term, +good}:
      Tk.fun(r => Me9.Said(e, m, Fl.Val.depth(v), h, n, r), x, n, Sl.Rt.tree.size(), 2n, Me9.Code(), Me9.Args(w, m), h, Tk.size.found(x), {==}, view(e, n, x, fine, h, live, m, em, v, term, good, w, holds, TvQ.view(x, h, live, v, term, good, w, holds), ih))

def walk(e: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +w: Nt.Wd, +n: Nat, f: Tk.Fine(v), +holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> Me9.Says(x, h, e, m, v, w, n):
  match e:
    case 0n:
      step(0n, n, x, fine, h, live, m, em, v, f, w, holds, Unit{})
    case 1n+(+p):
      step(1n+p, n, x, fine, h, live, m, em, v, f, w, holds, v2 => w2 => n2 => f2 => h2 => walk(p, x, fine, h, live, 1n+m, Equal.trans(Nat, Nat.add(p, 1n+m), 1n+Nat.add(p, m), Nu.n31(), K.add.succ(p, m), em), v2, w2, n2, f2, h2))

def TsQ.size(x, fine, h, live, v, term, good, w, holds, n):
  Me9.last(x, h, v, n, Ss.Helper.run(x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h), walk(Nu.n31(), x, fine, h, live, 0n, {==}, v, w, n, (term, good), holds))

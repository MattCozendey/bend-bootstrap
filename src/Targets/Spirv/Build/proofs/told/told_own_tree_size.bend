# tree_size.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Select/proofs/own/tree_size.bend as MeTz
import ./told_own_tree_kit.bend as TkQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/tree_size.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/tree_kit.bend as Tk
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/tree_flow.bend as Tf
import ../../../../../Compiler/Select/proofs/own/tree_kit.bend as TkQ
import ../../../../../Compiler/Select/proofs/tree_view.bend as Tv
import ../../../../../Compiler/Select/proofs/own/tree_view.bend as TvQ
import ./told_own_tree_view.bend as TvQTz
import ../../../../../Shared/proofs/kit.bend as K
import ./told_own_tree_spec.bend as TsQTz
import ../../../../../Compiler/Select/proofs/tree_spec.bend as Ts

def half(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +a: Fl.Val, +c: Fl.Val, +ev: {v == W.Node(a, c) : Fl.Val}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd,
  +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), ih: MeTz.Before(own9, e, x, h, m)) -> MeTz.G(own9, x, h, e, m, v, w, n, Me9.Next.code()):
  %Equal.sym(Fl.Val, v, W.Node(a, c), ev) : MeTz.G(own9, x, h, e, m, _, w, n, Me9.Next.code())
  MeTz.next(own9, e, n, x, h, m, em, a, w, Tk.node.fine(True{}, a, c, (%ev : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good)),
    TkQTz.node.half(own9, True{}, x, fine, h, live, a, c, w, (%ev : SsQ.Here.holds(own9, h, Re.Tree.of(_), w); holds), 0n, Me9.Args(w, m), {==}), ih)

def cell.of(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd,
  +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +deep: Tv.Deep(w), s: Tk.Sort(v, w), ih: MeTz.Before(own9, e, x, h, m)) -> MeTz.G(own9, x, h, e, m, v, w, n, Me9.Code()):
  match s:
    case Inl{Tuple{Tuple{+u, ev0}, t}}:
      +ev = {ev0 : {v == W.Leaf(u) : Fl.Val}}
      +sn = Tk.exact.of(v, w, Sl.Name.node(), 2n, term, TkQ.celled(own9, h, v, w, term, deep, holds))
      TkQ.one(own9, r => MeTz.Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, MeTz.loc0(own9, h, w, m), (%ev : Tk.Says(Tk.Node.test(), w, Tf.Is(_, Sl.Name.node(), 2n)); sn),
        TkQ.one(own9, r => MeTz.Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Leaf.code(), Me9.Args(w, m), h, w, MeTz.loc0(own9, h, w, m), deep,
          TkQ.one(own9, r => MeTz.Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Me9.None.code(), Me9.Args(w, m), h, w, MeTz.loc0(own9, h, w, m), t,
            MeTz.ret.n(own9, e, n, x, h, m, Me9.m.le(e, m, em), v, (%Equal.sym(Fl.Val, v, W.Leaf(u), ev) : {Fl.Val.depth(_) == Some{0n} : Maybe<&2, Nat>}; {==}), w))))
    case Inr{Tuple{no, Inl{Tuple{Tuple{+a, Tuple{+c, ev}}, t}}}}:
      TkQ.one(own9, r => MeTz.Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, MeTz.loc0(own9, h, w, m), t,
        half(own9, e, n, x, fine, h, live, m, em, v, a, c, ev, good, w, holds, ih))
    case Inr{Tuple{no, Inr{Tuple{no2, Tuple{f1, f2}}}}}:
      TkQ.one(own9, r => MeTz.Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, MeTz.loc0(own9, h, w, m), no2,
        TkQ.one(own9, r => MeTz.Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Leaf.code(), Me9.Args(w, m), h, w, MeTz.loc0(own9, h, w, m), deep,
          TkQ.one(own9, r => MeTz.Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Me9.None.code(), Me9.Args(w, m), h, w, MeTz.loc0(own9, h, w, m), no,
            (%Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(v), None{}, Tf.none.depth(v, f1, f2)) : MeTz.Said(own9, e, m, _, h, n, TkQ.Run(own9, x, n, Me9.None.code(), Me9.Args(w, m), h));
              TkQ.ret(own9, r => MeTz.Said(own9, e, m, None{}, h, n, r), x, n, Rt.W(Nt.Wd.nil{}), Me9.Args(w, m), h, Nt.Wd.nil{}, TkQ.imm(own9, h, Nt.Wd.nil{}, Me9.Args(w, m)), MeTz.said.last(own9, e, m, None{}, h, n, Nt.Wd.nil{}, {==}))))))

def view(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), i: TvQ.View(own9, x, h, v, w), ih: MeTz.Before(own9, e, x, h, m)) -> MeTz.G(own9, x, h, e, m, v, w, n, Me9.Code()):
  match i:
    case Inl{+deep}:
      cell.of(own9, e, n, x, fine, h, live, m, em, v, term, good, w, holds, deep, TkQ.kind(own9, h, v, w, term, good, deep, holds), ih)
    case Inr{f}:
      MeTz.flat(own9, e, n, x, h, m, em, v, w, f)

def step(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, f: Tk.Fine(v), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), ih: MeTz.Before(own9, e, x, h, m)) -> MeTz.Says(own9, x, h, e, m, v, w, n):
  match f:
    case Tuple{+term, +good}:
      TkQ.fun(own9, r => MeTz.Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, Sl.Rt.tree.size(), 2n, Me9.Code(), Me9.Args(w, m), h, Tk.size.found(x), {==}, view(own9, e, n, x, fine, h, live, m, em, v, term, good, w, holds, TvQTz.view(own9, x, h, live, v, term, good, w, holds), ih))

def walk(+own9: Ow.Own, e: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +w: Nt.Wd, +n: Nat, f: Tk.Fine(v), +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> MeTz.Says(own9, x, h, e, m, v, w, n):
  match e:
    case 0n:
      step(own9, 0n, n, x, fine, h, live, m, em, v, f, w, holds, Unit{})
    case 1n+(+p):
      step(own9, 1n+p, n, x, fine, h, live, m, em, v, f, w, holds, v2 => w2 => n2 => f2 => h2 => walk(own9, p, x, fine, h, live, 1n+m, Equal.trans(Nat, Nat.add(p, 1n+m), 1n+Nat.add(p, m), Nu.n31(), K.add.succ(p, m), em), v2, w2, n2, f2, h2))

def TsQTz.size(own9, x, fine, h, live, v, term, good, w, holds, n):
  MeTz.last(own9, x, h, v, n, SsQ.Helper.run(own9, x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h), walk(own9, Nu.n31(), x, fine, h, live, 0n, {==}, v, w, n, (term, good), holds))

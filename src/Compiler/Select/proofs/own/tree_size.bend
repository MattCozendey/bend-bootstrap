# tree_size.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../tree_size.bend as Me9
import ./sim_spec.bend as SsQ
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../tree_kit.bend as Tk
import ../tree_spec.bend as Ts
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../impl.bend as Sl
import ../rel.bend as Re
import ./tree_kit.bend as TkQ
import ./rt_kit.bend as RkQ
import ../../../Runtime/impl.bend as Rt
import ../tree_num.bend as Tn
import ../walk_val.bend as W
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/kit.bend as K
import ../tree_flow.bend as Tf
import ../tree_view.bend as Tv
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/leaf.bend as Lf
import ./tree_view.bend as TvQ
import ./tree_spec.bend as TsQ
import ./walk_fast.bend as FaQ

def Said(+own9: Ow.Own, +e: Nat, +m: Nat, +d: Maybe<&2, Nat>, +h: Ss.Here, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Tk.Short(1n+e, n, r), {r == Nt.Res.ret{Ts.Size.wd(Fl.Size.of(Me9.Up(m, d))), SsQ.Here.state(own9, h)} : Nt.Res})

def Says(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +e: Nat, +m: Nat, +v: Fl.Val, +w: Nt.Wd, +n: Nat) -> Data:
  Said(own9, e, m, Fl.Val.depth(v), h, n, SsQ.Helper.run(own9, x, n, Sl.Rt.tree.size(), Me9.Args(w, m), h))

def Before(+own9: Ow.Own, e: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat) -> Type:
  match e:
    case 0n:
      Unit
    case 1n+(+p):
      @+v: Fl.Val -> @+w: Nt.Wd -> @+n: Nat -> Tk.Fine(v) -> SsQ.Here.holds(own9, h, Re.Tree.of(v), w) -> Says(own9, x, h, p, 1n+m, v, w, n)

def said.last(+own9: Ow.Own, -e: Nat, -m: Nat, +d: Maybe<&2, Nat>, +h: Ss.Here, -n: Nat, +w: Nt.Wd, q: {w == Ts.Size.wd(Fl.Size.of(Me9.Up(m, d))) : Nt.Wd}) -> Said(own9, e, m, d, h, n, Nt.Res.ret{w, SsQ.Here.state(own9, h)}):
  Inr{Equal.cong(Nt.Wd, Nt.Res, y => Nt.Res.ret{y, SsQ.Here.state(own9, h)}, w, Ts.Size.wd(Fl.Size.of(Me9.Up(m, d))), q)}

def later(+own9: Ow.Own, +p: Nat, +m: Nat, +d: Maybe<&2, Nat>, +h: Ss.Here, +n: Nat, -r: Nt.Res, s: Said(own9, p, 1n+m, d, h, n, r)) -> Said(own9, 1n+p, m, Fl.Depth.node(True{}, d), h, 1n+n, r):
  match s:
    case Inl{Tuple{g, l}}:
      Inl{(g, l)}
    case Inr{g}:
      Inr{(%Me9.up.node(d, m) : {r == Nt.Res.ret{Ts.Size.wd(Fl.Size.of(_)), SsQ.Here.state(own9, h)} : Nt.Res}; g)}

def next.go(+own9: Ow.Own, +p: Nat, n: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat, +a: Fl.Val, +w: Nt.Wd, fa: Tk.Fine(a), i: TkQ.Part(own9, h, Sl.Exp.half(0n, True{}), Me9.Args(w, m), a), ih: Before(own9, 1n+p, x, h, m)) -> Said(own9, 1n+p, m, Fl.Depth.node(True{}, Fl.Val.depth(a)), h, n, TkQ.Run(own9, x, n, Rt.Go(Sl.Rt.tree.size(), Me9.Half.es()), Me9.Args(w, m), h)):
  match n i:
    case 0n _:
      Inl{({==}, {==})}
    case 1n+(+q) Tuple{+y, Tuple{g, holds}}:
      TkQ.go(own9, r => Said(own9, 1n+p, m, Fl.Depth.node(True{}, Fl.Val.depth(a)), h, 1n+q, r), x, q, Sl.Rt.tree.size(), Me9.Half.es(), Me9.Args(w, m), h, Me9.Args(y, 1n+m),
        RkQ.exps.two(own9, h, Sl.Exp.half(0n, True{}), Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(1n), Rt.L(1n)), Me9.Args(w, m), y, Tn.Wn(W.Size(1n+m)), g, TkQ.shl(own9, h, Rt.L(1n), Me9.Args(w, m), W.Size(m), TkQ.loc(own9, h, 1n, Me9.Args(w, m), Tn.Wn(W.Size(m)), {==}))),
        later(own9, p, m, Fl.Val.depth(a), h, q, SsQ.Helper.run(own9, x, q, Sl.Rt.tree.size(), Me9.Args(y, 1n+m), h), ih(a)(y)(q)(fa)(holds)))

def next(+own9: Ow.Own, e: Nat, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +a: Fl.Val, +w: Nt.Wd, fa: Tk.Fine(a), i: TkQ.Part(own9, h, Sl.Exp.half(0n, True{}), Me9.Args(w, m), a), ih: Before(own9, e, x, h, m)) -> Said(own9, e, m, Fl.Depth.node(True{}, Fl.Val.depth(a)), h, n, TkQ.Run(own9, x, n, Me9.Next.code(), Me9.Args(w, m), h)):
  match e:
    case 0n:
      +d = Fl.Depth.node(True{}, Fl.Val.depth(a))
      TkQ.two(own9, r => Said(own9, 0n, m, d, h, n, r), x, n, False{}, Nt.Test.rel{Nt.Rel.lt{}}, Rt.L(1n), Me9.Small(), Rt.Go(Sl.Rt.tree.size(), Me9.Half.es()), Me9.None.code(), Me9.Args(w, m), h, Tn.Wn(W.Size(m)), Ts.Wu(2147483648), TkQ.loc(own9, h, 1n, Me9.Args(w, m), Tn.Wn(W.Size(m)), {==}), TkQ.imm(own9, h, Ts.Wu(2147483648), Me9.Args(w, m)),
        Me9.lt.end(m, em),
        TkQ.ret(own9, r => Said(own9, 0n, m, d, h, n, r), x, n, Rt.W(Nt.Wd.nil{}), Me9.Args(w, m), h, Nt.Wd.nil{}, TkQ.imm(own9, h, Nt.Wd.nil{}, Me9.Args(w, m)), said.last(own9, 0n, m, d, h, n, Nt.Wd.nil{}, Me9.big.depth(Fl.Val.depth(a), m, em))))
    case 1n+(+p):
      +d = Fl.Depth.node(True{}, Fl.Val.depth(a))
      TkQ.two(own9, r => Said(own9, 1n+p, m, d, h, n, r), x, n, True{}, Nt.Test.rel{Nt.Rel.lt{}}, Rt.L(1n), Me9.Small(), Rt.Go(Sl.Rt.tree.size(), Me9.Half.es()), Me9.None.code(), Me9.Args(w, m), h, Tn.Wn(W.Size(m)), Ts.Wu(2147483648), TkQ.loc(own9, h, 1n, Me9.Args(w, m), Tn.Wn(W.Size(m)), {==}), TkQ.imm(own9, h, Ts.Wu(2147483648), Me9.Args(w, m)),
        Me9.lt.top(m, p, em),
        next.go(own9, p, n, x, h, m, a, w, fa, i, ih))

def G(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +e: Nat, +m: Nat, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +c: Nt.Ins) -> Data:
  Said(own9, e, m, Fl.Val.depth(v), h, n, TkQ.Run(own9, x, n, c, Me9.Args(w, m), h))

def loc0(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +m: Nat) -> TkQ.Exp.is(own9, h, Rt.L(0n), Me9.Args(w, m), w):
  TkQ.loc(own9, h, 0n, Me9.Args(w, m), w, {==})

def loc1(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +m: Nat) -> TkQ.Exp.is(own9, h, Rt.L(1n), Me9.Args(w, m), Tn.Wn(W.Size(m))):
  TkQ.loc(own9, h, 1n, Me9.Args(w, m), Tn.Wn(W.Size(m)), {==})

def half(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +a: Fl.Val, +c: Fl.Val, +ev: {v == W.Node(a, c) : Fl.Val}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd,
  +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), ih: Before(own9, e, x, h, m)) -> G(own9, x, h, e, m, v, w, n, Me9.Next.code()):
  %Equal.sym(Fl.Val, v, W.Node(a, c), ev) : G(own9, x, h, e, m, _, w, n, Me9.Next.code())
  next(own9, e, n, x, h, m, em, a, w, Tk.node.fine(True{}, a, c, (%ev : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good)),
    TkQ.node.half(own9, True{}, x, fine, h, live, a, c, w, (%ev : SsQ.Here.holds(own9, h, Re.Tree.of(_), w); holds), 0n, Me9.Args(w, m), {==}), ih)

def ret.n(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat, +le: Gc.Le(m, Nu.n31()), +v: Fl.Val, +ed: {Fl.Val.depth(v) == Some{0n} : Maybe<&2, Nat>}, +w: Nt.Wd) -> G(own9, x, h, e, m, v, w, n, Nt.Ins.ret{Rt.L(1n)}):
  %Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(v), Some{0n}, ed) : Said(own9, e, m, _, h, n, TkQ.Run(own9, x, n, Nt.Ins.ret{Rt.L(1n)}, Me9.Args(w, m), h))
  TkQ.ret(own9, r => Said(own9, e, m, Some{0n}, h, n, r), x, n, Rt.L(1n), Me9.Args(w, m), h, Tn.Wn(W.Size(m)), loc1(own9, h, w, m), said.last(own9, e, m, Some{0n}, h, n, Tn.Wn(W.Size(m)),
    (%Equal.sym(Nat, Nat.add(m, 0n), m, K.add.zero(m)) : {Tn.Wn(W.Size(m)) == Ts.Size.wd(Fl.Size.of(Some{_})) : Nt.Wd}; Me9.size.at(m, le))))

def cell.of(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd,
  +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +deep: Tv.Deep(w), s: Tk.Sort(v, w), ih: Before(own9, e, x, h, m)) -> G(own9, x, h, e, m, v, w, n, Me9.Code()):
  match s:
    case Inl{Tuple{Tuple{+u, ev0}, t}}:
      +ev = {ev0 : {v == W.Leaf(u) : Fl.Val}}
      +sn = Tk.exact.of(v, w, Sl.Name.node(), 2n, term, TkQ.celled(own9, h, v, w, term, deep, holds))
      TkQ.one(own9, r => Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, loc0(own9, h, w, m), (%ev : Tk.Says(Tk.Node.test(), w, Tf.Is(_, Sl.Name.node(), 2n)); sn),
        TkQ.one(own9, r => Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Leaf.code(), Me9.Args(w, m), h, w, loc0(own9, h, w, m), deep,
          TkQ.one(own9, r => Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Me9.None.code(), Me9.Args(w, m), h, w, loc0(own9, h, w, m), t,
            ret.n(own9, e, n, x, h, m, Me9.m.le(e, m, em), v, (%Equal.sym(Fl.Val, v, W.Leaf(u), ev) : {Fl.Val.depth(_) == Some{0n} : Maybe<&2, Nat>}; {==}), w))))
    case Inr{Tuple{no, Inl{Tuple{Tuple{+a, Tuple{+c, ev}}, t}}}}:
      TkQ.one(own9, r => Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, loc0(own9, h, w, m), t,
        half(own9, e, n, x, fine, h, live, m, em, v, a, c, ev, good, w, holds, ih))
    case Inr{Tuple{no, Inr{Tuple{no2, Tuple{f1, f2}}}}}:
      TkQ.one(own9, r => Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(w, m), h, w, loc0(own9, h, w, m), no2,
        TkQ.one(own9, r => Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Leaf.code(), Me9.Args(w, m), h, w, loc0(own9, h, w, m), deep,
          TkQ.one(own9, r => Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Me9.None.code(), Me9.Args(w, m), h, w, loc0(own9, h, w, m), no,
            (%Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(v), None{}, Tf.none.depth(v, f1, f2)) : Said(own9, e, m, _, h, n, TkQ.Run(own9, x, n, Me9.None.code(), Me9.Args(w, m), h));
              TkQ.ret(own9, r => Said(own9, e, m, None{}, h, n, r), x, n, Rt.W(Nt.Wd.nil{}), Me9.Args(w, m), h, Nt.Wd.nil{}, TkQ.imm(own9, h, Nt.Wd.nil{}, Me9.Args(w, m)), said.last(own9, e, m, None{}, h, n, Nt.Wd.nil{}, {==}))))))

def flat.first(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +le: Gc.Le(k, Nu.n31()), +ed: {Fl.Val.depth(v) == Some{k} : Maybe<&2, Nat>}) -> G(own9, x, h, e, 0n, v, Nt.Wd.arr{p, s, k, uw}, n, Me9.Flat.code()):
  +w = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
  %Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(v), Some{k}, ed) : Said(own9, e, 0n, _, h, n, TkQ.Run(own9, x, n, Me9.Flat.code(), Me9.Args(w, 0n), h))
  TkQ.two(own9, r => Said(own9, e, 0n, Some{k}, h, n, r), x, n, True{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(1n), Rt.One(), Nt.Ins.ret{Sl.Exp.count(Rt.L(0n))}, Me9.Prod.code(), Me9.Args(w, 0n), h, Tn.Wn(1n), Tn.Wn(1n),
    loc1(own9, h, w, 0n), TkQ.imm(own9, h, Tn.Wn(1n), Me9.Args(w, 0n)), {==},
    TkQ.ret(own9, r => Said(own9, e, 0n, Some{k}, h, n, r), x, n, Sl.Exp.count(Rt.L(0n)), Me9.Args(w, 0n), h, Tn.Wn(W.Size(k)), TkQ.count(own9, h, Rt.L(0n), Me9.Args(w, 0n), p, s, k, uw, loc0(own9, h, w, 0n)), said.last(own9, e, 0n, Some{k}, h, n, Tn.Wn(W.Size(k)), Me9.size.at(k, le))))

def prod.end(+own9: Ow.Own, b: Bool, +j: Nat, +eb: {Nat.is_lt(j, Nu.n32()) == b : Bool}, +e: Nat, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +w: Nt.Wd, +m: Nat) -> Said(own9, e, 0n, Some{j}, h, n, TkQ.Run(own9, x, n, Me9.Prod.test(), Nt.Wds.snoc(Me9.Args(w, m), Tn.Wn(W.Size(j))), h)):
  match b:
    case True{}:
      +ls = Nt.Wds.snoc(Me9.Args(w, m), Tn.Wn(W.Size(j)))
      +le = {K.lt.le(j, Nu.n32(), eb) : Gc.Le(j, Nu.n31())}
      +g = {TkQ.loc(own9, h, 2n, ls, Tn.Wn(W.Size(j)), {==}) : TkQ.Exp.is(own9, h, Rt.L(2n), ls, Tn.Wn(W.Size(j)))}
      TkQ.two(own9, r => Said(own9, e, 0n, Some{j}, h, n, r), x, n, False{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(2n), Rt.W(Sl.Wd.of(Fl.Val.u32{0})), Me9.None.code(), Nt.Ins.ret{Rt.L(2n)}, ls, h, Tn.Wn(W.Size(j)), Tn.Wn(0n),
        g, TkQ.imm(own9, h, Tn.Wn(0n), ls),
        (%Me9.size.nz(j) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(W.Size(j)), Tn.Wn(0n)) == Some{_} : Maybe<&2, Bool>}; Tn.test.eq(W.Size(j), 0n, Tn.fits.pow(j, le), {==})),
        TkQ.ret(own9, r => Said(own9, e, 0n, Some{j}, h, n, r), x, n, Rt.L(2n), ls, h, Tn.Wn(W.Size(j)), g, said.last(own9, e, 0n, Some{j}, h, n, Tn.Wn(W.Size(j)), Me9.size.at(j, le))))
    case False{}:
      +ls = Nt.Wds.snoc(Me9.Args(w, m), Tn.Wn(W.Size(j)))
      +g = {TkQ.loc(own9, h, 2n, ls, Tn.Wn(W.Size(j)), {==}) : TkQ.Exp.is(own9, h, Rt.L(2n), ls, Tn.Wn(W.Size(j)))}
      TkQ.two(own9, r => Said(own9, e, 0n, Some{j}, h, n, r), x, n, True{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(2n), Rt.W(Sl.Wd.of(Fl.Val.u32{0})), Me9.None.code(), Nt.Ins.ret{Rt.L(2n)}, ls, h, Tn.Wn(W.Size(j)), Tn.Wn(0n),
        g, TkQ.imm(own9, h, Tn.Wn(0n), ls),
        (%Equal.sym(U32, U.U(W.Size(j)), 0, Me9.size.big(j, eb)) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Ts.Wu(_), Tn.Wn(0n)) == Some{True{}} : Maybe<&2, Bool>}; {==}),
        TkQ.ret(own9, r => Said(own9, e, 0n, Some{j}, h, n, r), x, n, Rt.W(Nt.Wd.nil{}), ls, h, Nt.Wd.nil{}, TkQ.imm(own9, h, Nt.Wd.nil{}, ls), said.last(own9, e, 0n, Some{j}, h, n, Nt.Wd.nil{}, Me9.big.when(Nat.is_lt(j, Nu.n32()), U32.from_nat(W.Size(j)), eb))))

def flat.prod(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +ed: {Fl.Val.depth(v) == Some{k} : Maybe<&2, Nat>}) -> G(own9, x, h, e, m, v, Nt.Wd.arr{p, s, k, uw}, n, Me9.Prod.code()):
  +w = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
  %Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(v), Some{k}, ed) : Said(own9, e, m, _, h, n, TkQ.Run(own9, x, n, Me9.Prod.code(), Me9.Args(w, m), h))
  TkQ.let(own9, r => Said(own9, e, m, Some{k}, h, n, r), x, n, Rt.Op.u32(Nt.Prim.u32_mul{}, Rt.L(1n), Sl.Exp.count(Rt.L(0n))), Me9.Prod.test(), Me9.Args(w, m), h, Tn.Wn(W.Size(Nat.add(m, k))),
    RkQ.exp.op(own9, h, Nt.Op.prim{Nt.Prim.u32_mul{}}, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Me9.Args(w, m), Tn.Wn(W.Size(m)), Tn.Wn(W.Size(k)), Some{Tn.Wn(W.Size(Nat.add(m, k)))}, loc1(own9, h, w, m), TkQ.count(own9, h, Rt.L(0n), Me9.Args(w, m), p, s, k, uw, loc0(own9, h, w, m)), Me9.op.mul(m, k, Tn.fits.pow(m, Me9.m.le(e, m, em)))),
    prod.end(own9, Nat.is_lt(Nat.add(m, k), Nu.n32()), Nat.add(m, k), {==}, e, n, x, h, w, m))

def flat.of(+own9: Ow.Own, m: Nat, +e: Nat, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +le: Gc.Le(k, Nu.n31()), +t: Lf.Leaf<Fl.Val>, +ist: Ss.T(W.Tr.is(k, t)), +ev: {v == W.Tr.val(t) : Fl.Val}) -> G(own9, x, h, e, m, v, Nt.Wd.arr{p, s, k, uw}, n, Me9.Flat.code()):
  match m:
    case 0n:
      flat.first(own9, e, n, x, h, v, p, s, k, uw, le, (%Equal.sym(Fl.Val, v, W.Tr.val(t), ev) : {Fl.Val.depth(_) == Some{k} : Maybe<&2, Nat>}; Tv.depth(k, t, ist)))
    case 1n+(+q):
      +w = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
      TkQ.two(own9, r => Said(own9, e, 1n+q, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(1n), Rt.One(), Nt.Ins.ret{Sl.Exp.count(Rt.L(0n))}, Me9.Prod.code(), Me9.Args(w, 1n+q), h, Tn.Wn(W.Size(1n+q)), Tn.Wn(1n),
        loc1(own9, h, w, 1n+q), TkQ.imm(own9, h, Tn.Wn(1n), Me9.Args(w, 1n+q)), Me9.one.no(q, Tn.fits.pow(1n+q, Me9.m.le(e, 1n+q, em))),
        flat.prod(own9, e, n, x, h, 1n+q, em, v, p, s, k, uw, (%Equal.sym(Fl.Val, v, W.Tr.val(t), ev) : {Fl.Val.depth(_) == Some{k} : Maybe<&2, Nat>}; Tv.depth(k, t, ist))))

def flat(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +w: Nt.Wd, f: TvQ.Flat(own9, x, h, v, w)) -> G(own9, x, h, e, m, v, w, n, Me9.Code()):
  match f:
    case Tuple{+ds, Tuple{_, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{_, Tuple{_, Tuple{+deep, Tuple{_, Tuple{+ea, Tuple{+ist, _}}}}}}}}}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{p, s, k, uw}, ew) : G(own9, x, h, e, m, v, _, n, Me9.Code())
      TkQ.one(own9, r => Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Node.test(), Rt.L(0n), Me9.Next.code(), Me9.Rest.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, m), h, Nt.Wd.arr{p, s, k, uw}, loc0(own9, h, Nt.Wd.arr{p, s, k, uw}, m), {==},
        TkQ.one(own9, r => Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Leaf.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, m), h, Nt.Wd.arr{p, s, k, uw}, loc0(own9, h, Nt.Wd.arr{p, s, k, uw}, m), {==},
          flat.of(own9, m, e, n, x, h, em, v, p, s, k, uw, Tv.deep.lt(k, deep), t, ist, ea)))

def view(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), i: TvQ.View(own9, x, h, v, w), ih: Before(own9, e, x, h, m)) -> G(own9, x, h, e, m, v, w, n, Me9.Code()):
  match i:
    case Inl{+deep}:
      cell.of(own9, e, n, x, fine, h, live, m, em, v, term, good, w, holds, deep, TkQ.kind(own9, h, v, w, term, good, deep, holds), ih)
    case Inr{f}:
      flat(own9, e, n, x, h, m, em, v, w, f)

def step(+own9: Ow.Own, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, f: Tk.Fine(v), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), ih: Before(own9, e, x, h, m)) -> Says(own9, x, h, e, m, v, w, n):
  match f:
    case Tuple{+term, +good}:
      TkQ.fun(own9, r => Said(own9, e, m, Fl.Val.depth(v), h, n, r), x, n, Sl.Rt.tree.size(), 2n, Me9.Code(), Me9.Args(w, m), h, Tk.size.found(x), {==}, view(own9, e, n, x, fine, h, live, m, em, v, term, good, w, holds, TvQ.view(own9, x, h, live, v, term, good, w, holds), ih))

def walk(+own9: Ow.Own, e: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +m: Nat, +em: {Nat.add(e, m) == Nu.n31() : Nat}, +v: Fl.Val, +w: Nt.Wd, +n: Nat, f: Tk.Fine(v), +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> Says(own9, x, h, e, m, v, w, n):
  match e:
    case 0n:
      step(own9, 0n, n, x, fine, h, live, m, em, v, f, w, holds, Unit{})
    case 1n+(+p):
      step(own9, 1n+p, n, x, fine, h, live, m, em, v, f, w, holds, v2 => w2 => n2 => f2 => h2 => walk(own9, p, x, fine, h, live, 1n+m, Equal.trans(Nat, Nat.add(p, 1n+m), 1n+Nat.add(p, m), Nu.n31(), K.add.succ(p, m), em), v2, w2, n2, f2, h2))

def last(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +n: Nat, -r: Nt.Res, s: Said(own9, Nu.n31(), 0n, Fl.Val.depth(v), h, n, r)) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), {r == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), SsQ.Here.state(own9, h)} : Nt.Res}):
  match s:
    case Inl{Tuple{g, l}}:
      Inl{(g, K.lt.le.lt(n, Nu.n32(), Ss.Helper.steps(x), l, K.le.add(Nu.n32(), Nat.add(Nu.n32(), Ss.Far(x)))))}
    case Inr{g}:
      Inr{(%Me9.up.zero(Fl.Val.depth(v)) : {r == Nt.Res.ret{Ts.Size.wd(Fl.Size.of(_)), SsQ.Here.state(own9, h)} : Nt.Res}; g)}

def TsQ.size(own9, x, fine, h, live, v, term, good, w, holds, n):
  last(own9, x, h, v, n, SsQ.Helper.run(own9, x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h), walk(own9, Nu.n31(), x, fine, h, live, 0n, {==}, v, w, n, (term, good), holds))

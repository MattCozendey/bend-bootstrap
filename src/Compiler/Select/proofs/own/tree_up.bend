# tree_up.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../tree_up.bend as Me9
import ./sim_atoms.bend as SaQ
import ./rt_kit.bend as RkQ
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../sim_ctor.bend as Sc
import ../../impl.bend as Sl
import ../sim_spec.bend as Ss
import ../tree_kit.bend as Tk
import ../walk_val.bend as W
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./tree_kit.bend as TkQ
import ./sim_heap.bend as ShQ
import ./sim_val.bend as SvQ
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_heap.bend as Sh
import ../../../../Shared/proofs/kit.bend as K
import ../sim_pt.bend as Sp
import ./sim_pt.bend as SpQ
import ./sim_ctor.bend as ScQ
import ./tree_spec.bend as TsQ

def node.tree(+own9: Ow.Own, +h: Ss.Here, +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(a), +fc: Tk.Fine(c), +wa: Nt.Wd, +wc: Nt.Wd, +ha: SsQ.Here.holds(own9, h, Re.Tree.of(a), wa), +hc: SsQ.Here.holds(own9, h, Re.Tree.of(c), wc)) ->
  {Gc.Tree.cell{Me9.Node.cell(), Nt.Cell.is_data(Me9.Node.cell(), [wa, wc]), Re.Val.tree(Me9.Node.list(a, c), True{})} == Re.Tree.of(W.Node(a, c)) : Gc.Tree}:
  Sc.ctor.tree(Sl.Name.node(), Me9.Node.list(a, c), [wa, wc], 2n, {==}, {==}, SaQ.all.data(own9, h, Me9.Node.list(a, c), [wa, wc], Me9.node.list(a, c, fa, fc), RkQ.all.two(own9, h, Re.Tree.of(a), Re.Tree.of(c), wa, wc, ha, hc)))

def Node.go(+own9: Ow.Own, +x: Ss.Fix, +b: Nat, +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +v: Fl.Val, +z: Gc.Tree) -> Type:
  @+w: Nt.Wd -> @+k: Ss.Here -> SsQ.Here.live(own9, x, k) -> SsQ.Here.after(own9, 2n, h, k) -> SsQ.Here.holds(own9, k, Re.Tree.of(v), w) -> SsQ.Gives(own9, x, b, k, z, TkQ.Run(own9, x, n, c, Nt.Wds.snoc(ls, w), k))

def node.goes(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +b: Nat, +n: Nat, +ea: Nt.Exp, +ec: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(a), +fc: Tk.Fine(c), +wa: Nt.Wd, +wc: Nt.Wd, +ha: SsQ.Here.holds(own9, h, Re.Tree.of(a), wa), +hc: SsQ.Here.holds(own9, h, Re.Tree.of(c), wc),
  +ga: TkQ.Exp.is(own9, h, ea, ls, wa), +gc: TkQ.Exp.is(own9, h, ec, ls, wc), +z: Gc.Tree, go: Node.go(own9, x, b, n, d, ls, h, W.Node(a, c), z)) -> SsQ.Gives(own9, x, 2n+b, h, z, TkQ.Run(own9, x, n, Nt.Ins.cell{Me9.Node.cell(), [ea, ec], d}, ls, h)):
  +zs = {Re.Val.tree(Me9.Node.list(a, c), True{}) : Gc.Tree}
  +ws = {[wa, wc] : List<&2, Nt.Wd>}
  RkQ.cell.goes(own9, x, b, n, Me9.Node.cell(), [ea, ec], d, ls, h, ws, zs, z, RkQ.exps.two(own9, h, ea, ec, ls, wa, wc, ga, gc),
    ShQ.cell(own9, x, fine, h, live, Me9.Node.cell(), ws, zs, RkQ.all.two(own9, h, Re.Tree.of(a), Re.Tree.of(c), wa, wc, ha, hc), ({==}, ({==}, {==})), room),
    +w => +k => +live2 => +after => +holds => go(w, k, live2, after, (%node.tree(own9, h, a, c, fa, fc, wa, wc, ha, hc) : SsQ.Here.holds(own9, k, _, w); holds)))

def Goal(+own9: Ow.Own, +x: Ss.Fix, +ps: List<&2, Me9.Step>, +h: Ss.Here, +u: Fl.Val, +r: Nt.Res) -> Data:
  SsQ.Gives(own9, x, Me9.Path.room(ps), h, Re.Tree.of(Me9.Plug(ps, u)), r)

def nil.is(+own9: Ow.Own, +h: Ss.Here, +p: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Me9.Nil.tree(), p)) -> {p == Nt.Wd.nil{} : Nt.Wd}:
  Me9.nil.word(p, SvQ.tree.word(own9, Me9.Nil.tree(), h, p, {==}, holds))

def up.nil(+own9: Ow.Own, +x: Ss.Fix, +q: Nat, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +u: Fl.Val, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(u), w), +p: Nt.Wd, +ep: {p == Nt.Wd.nil{} : Nt.Wd}) -> Goal(own9, x, Nil{}, h, u, TkQ.Run(own9, x, q, Me9.Up.code(), [w, p], h)):
  %Equal.sym(Nt.Wd, p, Nt.Wd.nil{}, ep) : Goal(own9, x, Nil{}, h, u, TkQ.Run(own9, x, q, Me9.Up.code(), [w, _], h))
  +ls = {[w, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
  TkQ.one(own9, r => Goal(own9, x, Nil{}, h, u, r), x, q, False{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Me9.Up.cell([Rt.L(0n), Me9.Up.other()]), Me9.Up.two(), ls, h, Nt.Wd.nil{}, TkQ.loc(own9, h, 1n, ls, Nt.Wd.nil{}, {==}), {==},
    TkQ.one(own9, r => Goal(own9, x, Nil{}, h, u, r), x, q, False{}, Nt.Test.exact{Sl.Name.leaf(), 2n}, Rt.L(1n), Me9.Up.cell([Me9.Up.other(), Rt.L(0n)]), Nt.Ins.ret{Rt.L(0n)}, ls, h, Nt.Wd.nil{}, TkQ.loc(own9, h, 1n, ls, Nt.Wd.nil{}, {==}), {==},
      TkQ.ret(own9, r => Goal(own9, x, Nil{}, h, u, r), x, q, Rt.L(0n), ls, h, w, TkQ.loc(own9, h, 0n, ls, w, {==}), RkQ.gives.old(own9, x, 0n, h, Re.Tree.of(u), w, live, holds))))

def Before(+own9: Ow.Own, +x: Ss.Fix, +rest: List<&2, Me9.Step>, +q: Nat) -> Type:
  @+h: Ss.Here -> SsQ.Here.live(own9, x, h) -> Ss.Here.room(h, Me9.Path.room(rest)) -> @+u: Fl.Val -> Tk.Fine(u) -> @+w: Nt.Wd -> SsQ.Here.holds(own9, h, Re.Tree.of(u), w) -> @+p: Nt.Wd -> SsQ.Here.holds(own9, h, Me9.Path.tree(rest), p) ->
    Goal(own9, x, rest, h, u, SsQ.Helper.run(own9, x, q, Rt.Rt.tree.up(), [w, p], h))

def next.of(+own9: Ow.Own, +x: Ss.Fix, +q: Nat, +rest: List<&2, Me9.Step>, +k: Ss.Here, +live: SsQ.Here.live(own9, x, k), +room: Ss.Here.room(k, Me9.Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +p: Nt.Wd, +y: Nt.Wd, +holds: SsQ.Here.holds(own9, k, Re.Tree.of(u), y),
  g: Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(SsQ.Here.state(own9, k), Nt.Exp.load{Rt.L(1n), 1n}, [w, p, y]) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, k, Me9.Path.tree(rest), v))), ih: Before(own9, x, rest, q)) -> Goal(own9, x, rest, k, u, TkQ.Run(own9, x, 1n+q, Me9.Up.next(), [w, p, y], k)):
  (+v, (+e, more)) = g
  TkQ.go(own9, r => Goal(own9, x, rest, k, u, r), x, q, Rt.Rt.tree.up(), [Rt.L(2n), Nt.Exp.load{Rt.L(1n), 1n}], [w, p, y], k, [y, v], RkQ.exps.two(own9, k, Rt.L(2n), Nt.Exp.load{Rt.L(1n), 1n}, [w, p, y], y, v, TkQ.loc(own9, k, 2n, [w, p, y], y, {==}), e),
    ih(k, live, room, u, fu, y, holds, v, more))

def next(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +q: Nat, +b: Bool, +d: Bool, +o: Fl.Val, +rest: List<&2, Me9.Step>, +h: Ss.Here, +room: Ss.Here.room(h, 2n+Me9.Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +p: Nt.Wd, +path: SsQ.Here.holds(own9, h, Me9.Path.tree(Con{Me9.Step{b, d, o}, rest}), p), ih: Before(own9, x, rest, q)) ->
  Node.go(own9, x, Me9.Path.room(rest), 1n+q, Me9.Up.next(), [w, p], h, u, Re.Tree.of(Me9.Plug(rest, u))):
  +y => +k => +live => +after => +holds => next.of(own9, x, q, rest, k, live, ShQ.room.after(own9, 2n, h, k, after, Me9.Path.room(rest), room), u, fu, w, p, y, holds,
    ShQ.load(own9, x, fine, k, live, Me9.Step.cell(b), Me9.step.solid(b), d, Re.Pair.trees(Re.Tree.of(o), Me9.Path.tree(rest)), p, ShQ.keep(own9, 2n, h, k, after, Me9.Path.tree(Con{Me9.Step{b, d, o}, rest}), p, path), 1n, Me9.Path.tree(rest), {==}, Me9.path.value(rest), Rt.L(1n), [w, p, y], TkQ.loc(own9, k, 1n, [w, p, y], p, {==})), ih)

def up.word(+own9: Ow.Own, b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +q: Nat, +d: Bool, +o: Fl.Val, +fo: Tk.Fine(o), +rest: List<&2, Me9.Step>, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 2n+Me9.Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(u), w), +p: Nt.Wd, +path: SsQ.Here.holds(own9, h, Me9.Path.tree(Con{Me9.Step{b, d, o}, rest}), p), +j: Nat, +uj: Bool, +ep: {p == Nt.Wd.ptr{Me9.Step.cell(b), d, j, uj} : Nt.Wd},
  +y: Nt.Wd, +ey: TkQ.Exp.is(own9, h, Me9.Up.other(), [w, p], y), +hy: SsQ.Here.holds(own9, h, Re.Tree.of(o), y), ih: Before(own9, x, rest, q)) -> Goal(own9, x, Con{Me9.Step{b, d, o}, rest}, h, u, TkQ.Run(own9, x, 1n+q, Me9.Up.code(), [w, p], h)):
  match b:
    case True{}:
      TkQ.one(own9, r => Goal(own9, x, Con{Me9.Step{True{}, d, o}, rest}, h, u, r), x, 1n+q, True{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Me9.Up.cell([Rt.L(0n), Me9.Up.other()]), Me9.Up.two(), [w, p], h, p, TkQ.loc(own9, h, 1n, [w, p], p, {==}),
        (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Me9.Step.cell(True{}), d, j, uj}, ep) : Tk.Says(Nt.Test.exact{Sl.Name.tuple(), 2n}, _, True{}); {==}),
        node.goes(own9, x, fine, Me9.Path.room(rest), 1n+q, Rt.L(0n), Me9.Up.other(), Me9.Up.next(), [w, p], h, live, Sh.room.less(h, 2n, Me9.Path.room(rest), room), u, o, fu, fo, w, y, holds, hy, TkQ.loc(own9, h, 0n, [w, p], w, {==}), ey, Re.Tree.of(Me9.Plug(rest, W.Node(u, o))),
          next(own9, x, fine, q, True{}, d, o, rest, h, room, W.Node(u, o), Me9.node.fine(u, o, fu, fo), w, p, path, ih)))
    case False{}:
      TkQ.one(own9, r => Goal(own9, x, Con{Me9.Step{False{}, d, o}, rest}, h, u, r), x, 1n+q, False{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Me9.Up.cell([Rt.L(0n), Me9.Up.other()]), Me9.Up.two(), [w, p], h, p, TkQ.loc(own9, h, 1n, [w, p], p, {==}),
        (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Me9.Step.cell(False{}), d, j, uj}, ep) : Tk.Says(Nt.Test.exact{Sl.Name.tuple(), 2n}, _, False{}); {==}),
        TkQ.one(own9, r => Goal(own9, x, Con{Me9.Step{False{}, d, o}, rest}, h, u, r), x, 1n+q, True{}, Nt.Test.exact{Sl.Name.leaf(), 2n}, Rt.L(1n), Me9.Up.cell([Me9.Up.other(), Rt.L(0n)]), Nt.Ins.ret{Rt.L(0n)}, [w, p], h, p, TkQ.loc(own9, h, 1n, [w, p], p, {==}),
          (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Me9.Step.cell(False{}), d, j, uj}, ep) : Tk.Says(Nt.Test.exact{Sl.Name.leaf(), 2n}, _, True{}); {==}),
          node.goes(own9, x, fine, Me9.Path.room(rest), 1n+q, Me9.Up.other(), Rt.L(0n), Me9.Up.next(), [w, p], h, live, Sh.room.less(h, 2n, Me9.Path.room(rest), room), o, u, fo, fu, y, w, hy, holds, ey, TkQ.loc(own9, h, 0n, [w, p], w, {==}), Re.Tree.of(Me9.Plug(rest, W.Node(o, u))),
            next(own9, x, fine, q, False{}, d, o, rest, h, room, W.Node(o, u), Me9.node.fine(o, u, fo, fu), w, p, path, ih))))

def up.con(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +q: Nat, +b: Bool, +d: Bool, +o: Fl.Val, +fo: Tk.Fine(o), +rest: List<&2, Me9.Step>, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 2n+Me9.Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(u), w), +p: Nt.Wd, +path: SsQ.Here.holds(own9, h, Me9.Path.tree(Con{Me9.Step{b, d, o}, rest}), p),
  i: Hp.Ex(Nat, j => Hp.Ex(Bool, uj => {p == Nt.Wd.ptr{Me9.Step.cell(b), d, j, uj} : Nt.Wd})), g: TkQ.Part(own9, h, Me9.Up.other(), [w, p], o), ih: Before(own9, x, rest, q)) -> Goal(own9, x, Con{Me9.Step{b, d, o}, rest}, h, u, TkQ.Run(own9, x, 1n+q, Me9.Up.code(), [w, p], h)):
  (+j, (+uj, ep0)) = i
  (+y, (+ey, hy)) = g
  +ep = {ep0 : {p == Nt.Wd.ptr{Me9.Step.cell(b), d, j, uj} : Nt.Wd}}
  +hy1 = {hy : SsQ.Here.holds(own9, h, Re.Tree.of(o), y)}
  up.word(own9, b, x, fine, q, d, o, fo, rest, h, live, room, u, fu, w, holds, p, path, j, uj, ep, y, ey, hy1, ih)

def up(+own9: Ow.Own, ps: List<&2, Me9.Step>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), q: Nat, steps: Gc.Le(Me9.Path.len(ps), q), f: Me9.Path.fine(ps), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Me9.Path.room(ps)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(u), w), +p: Nt.Wd, +path: SsQ.Here.holds(own9, h, Me9.Path.tree(ps), p)) ->
  Goal(own9, x, ps, h, u, SsQ.Helper.run(own9, x, q, Rt.Rt.tree.up(), [w, p], h)):
  match ps q steps f:
    case Nil{} +q0 _ _:
      TkQ.fun(own9, r => Goal(own9, x, Nil{}, h, u, r), x, q0, Rt.Rt.tree.up(), 2n, Me9.Up.code(), [w, p], h, Tk.up.found(x), {==}, up.nil(own9, x, q0, h, live, u, w, holds, p, nil.is(own9, h, p, path)))
    case Con{Me9.Step{+b, +d, +o}, +rest} 0n s _:
      K.ff(Goal(own9, x, Con{Me9.Step{b, d, o}, rest}, h, u, SsQ.Helper.run(own9, x, 0n, Rt.Rt.tree.up(), [w, p], h)), s)
    case Con{Me9.Step{+b, +d, +o}, +rest} 1n+(+q1) +s Tuple{+fo, +more}:
      +zs = {Re.Pair.trees(Re.Tree.of(o), Me9.Path.tree(rest)) : Gc.Tree}
      TkQ.fun(own9, r => Goal(own9, x, Con{Me9.Step{b, d, o}, rest}, h, u, r), x, 1n+q1, Rt.Rt.tree.up(), 2n, Me9.Up.code(), [w, p], h, Tk.up.found(x), {==},
        up.con(own9, x, fine, q1, b, d, o, fo, rest, h, live, room, u, fu, w, holds, p, path, ShQ.pointer(own9, h, Me9.Step.cell(b), Me9.step.solid(b), d, zs, p, path),
          ShQ.load(own9, x, fine, h, live, Me9.Step.cell(b), Me9.step.solid(b), d, zs, p, path, 0n, Re.Tree.of(o), {==}, Sp.tree.value(o), Rt.L(1n), [w, p], TkQ.loc(own9, h, 1n, [w, p], p, {==})),
          h2 => live2 => room2 => u2 => fu2 => w2 => holds2 => p2 => path2 => up(own9, rest, x, fine, q1, s, more, h2, live2, room2, u2, fu2, w2, holds2, p2, path2)))

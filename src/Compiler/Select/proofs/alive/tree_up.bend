# tree_up.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../tree_kit.bend as Tk
import ../tree_up.bend as Me9
import ./rt_kit.bend as RkQ
import ./sim_heap.bend as ShQ
import ../rt_kit.bend as Rk
import ../walk_val.bend as W
import ../../impl.bend as Sl
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_heap.bend as Sh
import ../sim_pt.bend as Sp
import ../../../../Shared/proofs/kit.bend as K
import ./sim_pt.bend as SpQ
import ./sim_atoms.bend as SaQ
import ./tree_spec.bend as TsQ
import ./tree_kit.bend as TkQ

def Node.go(+x: Ss.Fix, +b: Nat, +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +v: Fl.Val, +z: Gc.Tree) -> Type:
  @+w: Nt.Wd -> @+k: Ss.Here -> SsQ.Here.live(x, k) -> Ss.Here.after(2n, h, k) -> Ss.Here.holds(k, Re.Tree.of(v), w) -> SsQ.Gives(x, b, k, z, Tk.Run(x, n, c, Nt.Wds.snoc(ls, w), k))

def node.goes(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +b: Nat, +n: Nat, +ea: Nt.Exp, +ec: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(a), +fc: Tk.Fine(c), +wa: Nt.Wd, +wc: Nt.Wd, +ha: Ss.Here.holds(h, Re.Tree.of(a), wa), +hc: Ss.Here.holds(h, Re.Tree.of(c), wc),
  +ga: Tk.Exp.is(h, ea, ls, wa), +gc: Tk.Exp.is(h, ec, ls, wc), +z: Gc.Tree, go: Node.go(x, b, n, d, ls, h, W.Node(a, c), z)) -> SsQ.Gives(x, 2n+b, h, z, Tk.Run(x, n, Nt.Ins.cell{Me9.Node.cell(), [ea, ec], d}, ls, h)):
  +zs = {Re.Val.tree(Me9.Node.list(a, c), True{}) : Gc.Tree}
  +ws = {[wa, wc] : List<&2, Nt.Wd>}
  RkQ.cell.goes(x, b, n, Me9.Node.cell(), [ea, ec], d, ls, h, ws, zs, z, Rk.exps.two(h, ea, ec, ls, wa, wc, ga, gc),
    ShQ.cell(x, fine, h, live, Me9.Node.cell(), ws, zs, Rk.all.two(h, Re.Tree.of(a), Re.Tree.of(c), wa, wc, ha, hc), ({==}, ({==}, {==})), room),
    +w => +k => +live2 => +after => +holds => go(w, k, live2, after, (%Me9.node.tree(h, a, c, fa, fc, wa, wc, ha, hc) : Ss.Here.holds(k, _, w); holds)))

def Goal(+x: Ss.Fix, +ps: List<&2, Me9.Step>, +h: Ss.Here, +u: Fl.Val, +r: Nt.Res) -> Data:
  SsQ.Gives(x, Me9.Path.room(ps), h, Re.Tree.of(Me9.Plug(ps, u)), r)

def up.nil(+x: Ss.Fix, +q: Nat, +h: Ss.Here, +live: SsQ.Here.live(x, h), +u: Fl.Val, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(u), w), +p: Nt.Wd, +ep: {p == Nt.Wd.nil{} : Nt.Wd}) -> Goal(x, Nil{}, h, u, Tk.Run(x, q, Me9.Up.code(), [w, p], h)):
  %Equal.sym(Nt.Wd, p, Nt.Wd.nil{}, ep) : Goal(x, Nil{}, h, u, Tk.Run(x, q, Me9.Up.code(), [w, _], h))
  +ls = {[w, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
  Tk.one(r => Goal(x, Nil{}, h, u, r), x, q, False{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Me9.Up.cell([Rt.L(0n), Me9.Up.other()]), Me9.Up.two(), ls, h, Nt.Wd.nil{}, Tk.loc(h, 1n, ls, Nt.Wd.nil{}, {==}), {==},
    Tk.one(r => Goal(x, Nil{}, h, u, r), x, q, False{}, Nt.Test.exact{Sl.Name.leaf(), 2n}, Rt.L(1n), Me9.Up.cell([Me9.Up.other(), Rt.L(0n)]), Nt.Ins.ret{Rt.L(0n)}, ls, h, Nt.Wd.nil{}, Tk.loc(h, 1n, ls, Nt.Wd.nil{}, {==}), {==},
      Tk.ret(r => Goal(x, Nil{}, h, u, r), x, q, Rt.L(0n), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), RkQ.gives.old(x, 0n, h, Re.Tree.of(u), w, live, holds))))

def Before(+x: Ss.Fix, +rest: List<&2, Me9.Step>, +q: Nat) -> Type:
  @+h: Ss.Here -> SsQ.Here.live(x, h) -> Ss.Here.room(h, Me9.Path.room(rest)) -> @+u: Fl.Val -> Tk.Fine(u) -> @+w: Nt.Wd -> Ss.Here.holds(h, Re.Tree.of(u), w) -> @+p: Nt.Wd -> Ss.Here.holds(h, Me9.Path.tree(rest), p) ->
    Goal(x, rest, h, u, Ss.Helper.run(x, q, Rt.Rt.tree.up(), [w, p], h))

def next.of(+x: Ss.Fix, +q: Nat, +rest: List<&2, Me9.Step>, +k: Ss.Here, +live: SsQ.Here.live(x, k), +room: Ss.Here.room(k, Me9.Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +p: Nt.Wd, +y: Nt.Wd, +holds: Ss.Here.holds(k, Re.Tree.of(u), y),
  g: Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(k), Nt.Exp.load{Rt.L(1n), 1n}, [w, p, y]) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(k, Me9.Path.tree(rest), v))), ih: Before(x, rest, q)) -> Goal(x, rest, k, u, Tk.Run(x, 1n+q, Me9.Up.next(), [w, p, y], k)):
  (+v, (+e, more)) = g
  Tk.go(r => Goal(x, rest, k, u, r), x, q, Rt.Rt.tree.up(), [Rt.L(2n), Nt.Exp.load{Rt.L(1n), 1n}], [w, p, y], k, [y, v], Rk.exps.two(k, Rt.L(2n), Nt.Exp.load{Rt.L(1n), 1n}, [w, p, y], y, v, Tk.loc(k, 2n, [w, p, y], y, {==}), e),
    ih(k, live, room, u, fu, y, holds, v, more))

def next(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +q: Nat, +b: Bool, +d: Bool, +o: Fl.Val, +rest: List<&2, Me9.Step>, +h: Ss.Here, +room: Ss.Here.room(h, 2n+Me9.Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +p: Nt.Wd, +path: Ss.Here.holds(h, Me9.Path.tree(Con{Me9.Step{b, d, o}, rest}), p), ih: Before(x, rest, q)) ->
  Node.go(x, Me9.Path.room(rest), 1n+q, Me9.Up.next(), [w, p], h, u, Re.Tree.of(Me9.Plug(rest, u))):
  +y => +k => +live => +after => +holds => next.of(x, q, rest, k, live, Sh.room.after(2n, h, k, after, Me9.Path.room(rest), room), u, fu, w, p, y, holds,
    ShQ.load(x, fine, k, live, Me9.Step.cell(b), Me9.step.solid(b), d, Re.Pair.trees(Re.Tree.of(o), Me9.Path.tree(rest)), p, Sh.keep(2n, h, k, after, Me9.Path.tree(Con{Me9.Step{b, d, o}, rest}), p, path), 1n, Me9.Path.tree(rest), {==}, Me9.path.value(rest), Rt.L(1n), [w, p, y], Tk.loc(k, 1n, [w, p, y], p, {==})), ih)

def up.word(b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +q: Nat, +d: Bool, +o: Fl.Val, +fo: Tk.Fine(o), +rest: List<&2, Me9.Step>, +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, 2n+Me9.Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(u), w), +p: Nt.Wd, +path: Ss.Here.holds(h, Me9.Path.tree(Con{Me9.Step{b, d, o}, rest}), p), +j: Nat, +uj: Bool, +ep: {p == Nt.Wd.ptr{Me9.Step.cell(b), d, j, uj} : Nt.Wd},
  +y: Nt.Wd, +ey: Tk.Exp.is(h, Me9.Up.other(), [w, p], y), +hy: Ss.Here.holds(h, Re.Tree.of(o), y), ih: Before(x, rest, q)) -> Goal(x, Con{Me9.Step{b, d, o}, rest}, h, u, Tk.Run(x, 1n+q, Me9.Up.code(), [w, p], h)):
  match b:
    case True{}:
      Tk.one(r => Goal(x, Con{Me9.Step{True{}, d, o}, rest}, h, u, r), x, 1n+q, True{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Me9.Up.cell([Rt.L(0n), Me9.Up.other()]), Me9.Up.two(), [w, p], h, p, Tk.loc(h, 1n, [w, p], p, {==}),
        (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Me9.Step.cell(True{}), d, j, uj}, ep) : Tk.Says(Nt.Test.exact{Sl.Name.tuple(), 2n}, _, True{}); {==}),
        node.goes(x, fine, Me9.Path.room(rest), 1n+q, Rt.L(0n), Me9.Up.other(), Me9.Up.next(), [w, p], h, live, Sh.room.less(h, 2n, Me9.Path.room(rest), room), u, o, fu, fo, w, y, holds, hy, Tk.loc(h, 0n, [w, p], w, {==}), ey, Re.Tree.of(Me9.Plug(rest, W.Node(u, o))),
          next(x, fine, q, True{}, d, o, rest, h, room, W.Node(u, o), Me9.node.fine(u, o, fu, fo), w, p, path, ih)))
    case False{}:
      Tk.one(r => Goal(x, Con{Me9.Step{False{}, d, o}, rest}, h, u, r), x, 1n+q, False{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Me9.Up.cell([Rt.L(0n), Me9.Up.other()]), Me9.Up.two(), [w, p], h, p, Tk.loc(h, 1n, [w, p], p, {==}),
        (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Me9.Step.cell(False{}), d, j, uj}, ep) : Tk.Says(Nt.Test.exact{Sl.Name.tuple(), 2n}, _, False{}); {==}),
        Tk.one(r => Goal(x, Con{Me9.Step{False{}, d, o}, rest}, h, u, r), x, 1n+q, True{}, Nt.Test.exact{Sl.Name.leaf(), 2n}, Rt.L(1n), Me9.Up.cell([Me9.Up.other(), Rt.L(0n)]), Nt.Ins.ret{Rt.L(0n)}, [w, p], h, p, Tk.loc(h, 1n, [w, p], p, {==}),
          (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Me9.Step.cell(False{}), d, j, uj}, ep) : Tk.Says(Nt.Test.exact{Sl.Name.leaf(), 2n}, _, True{}); {==}),
          node.goes(x, fine, Me9.Path.room(rest), 1n+q, Me9.Up.other(), Rt.L(0n), Me9.Up.next(), [w, p], h, live, Sh.room.less(h, 2n, Me9.Path.room(rest), room), o, u, fo, fu, y, w, hy, holds, ey, Tk.loc(h, 0n, [w, p], w, {==}), Re.Tree.of(Me9.Plug(rest, W.Node(o, u))),
            next(x, fine, q, False{}, d, o, rest, h, room, W.Node(o, u), Me9.node.fine(o, u, fo, fu), w, p, path, ih))))

def up.con(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +q: Nat, +b: Bool, +d: Bool, +o: Fl.Val, +fo: Tk.Fine(o), +rest: List<&2, Me9.Step>, +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, 2n+Me9.Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(u), w), +p: Nt.Wd, +path: Ss.Here.holds(h, Me9.Path.tree(Con{Me9.Step{b, d, o}, rest}), p),
  i: Hp.Ex(Nat, j => Hp.Ex(Bool, uj => {p == Nt.Wd.ptr{Me9.Step.cell(b), d, j, uj} : Nt.Wd})), g: Tk.Part(h, Me9.Up.other(), [w, p], o), ih: Before(x, rest, q)) -> Goal(x, Con{Me9.Step{b, d, o}, rest}, h, u, Tk.Run(x, 1n+q, Me9.Up.code(), [w, p], h)):
  (+j, (+uj, ep0)) = i
  (+y, (+ey, hy)) = g
  +ep = {ep0 : {p == Nt.Wd.ptr{Me9.Step.cell(b), d, j, uj} : Nt.Wd}}
  +hy1 = {hy : Ss.Here.holds(h, Re.Tree.of(o), y)}
  up.word(b, x, fine, q, d, o, fo, rest, h, live, room, u, fu, w, holds, p, path, j, uj, ep, y, ey, hy1, ih)

def up(ps: List<&2, Me9.Step>, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), q: Nat, steps: Gc.Le(Me9.Path.len(ps), q), f: Me9.Path.fine(ps), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Me9.Path.room(ps)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(u), w), +p: Nt.Wd, +path: Ss.Here.holds(h, Me9.Path.tree(ps), p)) ->
  Goal(x, ps, h, u, Ss.Helper.run(x, q, Rt.Rt.tree.up(), [w, p], h)):
  match ps q steps f:
    case Nil{} +q0 _ _:
      Tk.fun(r => Goal(x, Nil{}, h, u, r), x, q0, Rt.Rt.tree.up(), 2n, Me9.Up.code(), [w, p], h, Tk.up.found(x), {==}, up.nil(x, q0, h, live, u, w, holds, p, Me9.nil.is(h, p, path)))
    case Con{Me9.Step{+b, +d, +o}, +rest} 0n s _:
      K.ff(Goal(x, Con{Me9.Step{b, d, o}, rest}, h, u, Ss.Helper.run(x, 0n, Rt.Rt.tree.up(), [w, p], h)), s)
    case Con{Me9.Step{+b, +d, +o}, +rest} 1n+(+q1) +s Tuple{+fo, +more}:
      +zs = {Re.Pair.trees(Re.Tree.of(o), Me9.Path.tree(rest)) : Gc.Tree}
      Tk.fun(r => Goal(x, Con{Me9.Step{b, d, o}, rest}, h, u, r), x, 1n+q1, Rt.Rt.tree.up(), 2n, Me9.Up.code(), [w, p], h, Tk.up.found(x), {==},
        up.con(x, fine, q1, b, d, o, fo, rest, h, live, room, u, fu, w, holds, p, path, Sh.pointer(h, Me9.Step.cell(b), Me9.step.solid(b), d, zs, p, path),
          ShQ.load(x, fine, h, live, Me9.Step.cell(b), Me9.step.solid(b), d, zs, p, path, 0n, Re.Tree.of(o), {==}, Sp.tree.value(o), Rt.L(1n), [w, p], Tk.loc(h, 1n, [w, p], p, {==})),
          h2 => live2 => room2 => u2 => fu2 => w2 => holds2 => p2 => path2 => up(rest, x, fine, q1, s, more, h2, live2, room2, u2, fu2, w2, holds2, p2, path2)))

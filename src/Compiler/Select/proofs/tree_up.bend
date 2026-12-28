# selection: Rt.tree.up makes the arrays on a path anew
# =====================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_pt.bend as Sp
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_atoms.bend as Sa
import ./sim_ctor.bend as Sc
import ./rt_kit.bend as Rk
import ./walk_val.bend as W
import ./tree_spec.bend as Ts
import ./tree_kit.bend as Tk

# Paths
# -----

# one array on the way: whether the way goes into its first half, its other half, and whether its cell
# is Data
type Step is Data:
  Step{b: Bool, d: Bool, o: Fl.Val}

def Step.name(b: Bool) -> List<&2, Word(8n)>:
  match b:
    case True{}:
      Sl.Name.tuple()
    case False{}:
      Sl.Name.leaf()

def Step.cell(b: Bool) -> Nt.Cell:
  Nt.Cell.ctor{Step.name(b), 2n}

def Nil.tree() -> Gc.Tree:
  Gc.Tree.leaf{Nt.Wd.nil{}}

def Path.tree(ps: List<&2, Step>) -> Gc.Tree:
  match ps:
    case Nil{}:
      Nil.tree()
    case Con{Step{b, d, o}, rest}:
      Gc.Tree.cell{Step.cell(b), d, Re.Pair.trees(Re.Tree.of(o), Path.tree(rest))}

def Path.fine(ps: List<&2, Step>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Step{_, _, o}, rest}:
      Gc.And(Tk.Fine(o), Path.fine(rest))

def Path.len(ps: List<&2, Step>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Path.len(rest)

def Path.room(ps: List<&2, Step>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{_, rest}:
      2n+Path.room(rest)

# the array with the half v, on the side b, and the half o
def Both(b: Bool, v: Fl.Val, o: Fl.Val) -> Fl.Val:
  match b:
    case True{}:
      W.Node(v, o)
    case False{}:
      W.Node(o, v)

# the array at the start of the path, with v at its end
def Plug(ps: List<&2, Step>, v: Fl.Val) -> Fl.Val:
  match ps:
    case Nil{}:
      v
    case Con{Step{b, _, o}, rest}:
      Plug(rest, Both(b, v, o))

def Plug.maybe(+ps: List<&2, Step>, v: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  match v:
    case Some{x}:
      Some{Plug(ps, x)}
    case None{}:
      None{}

def path.value(ps: List<&2, Step>) -> Ss.T(Sh.Is.value(Path.tree(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Step{_, _, _}, _}:
      {==}

# The parts are good
# ------------------

def node.list(+a: Fl.Val, +c: Fl.Val, fa: Tk.Fine(a), fc: Tk.Fine(c)) -> Ss.T(Re.Val.is_good(Fl.Val.con{a, Fl.Val.con{c, Fl.Val.nil{}}}, Re.Place.fields{})):
  (+ta, +ga) = fa
  (+tc, +gc) = fc
  K.and.i(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(Fl.Val.con{c, Fl.Val.nil{}}, Re.Place.fields{}), K.and.i(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), ta, ga),
    K.and.i(Fl.Val.is_term(c) && Re.Val.is_good(c, Re.Place.value{}), Re.Val.is_good(Fl.Val.nil{}, Re.Place.fields{}), K.and.i(Fl.Val.is_term(c), Re.Val.is_good(c, Re.Place.value{}), tc, gc), {==}))

def node.fine(+a: Fl.Val, +c: Fl.Val, fa: Tk.Fine(a), fc: Tk.Fine(c)) -> Tk.Fine(W.Node(a, c)):
  ({==}, node.list(a, c, fa, fc))

def both.fine(b: Bool, +v: Fl.Val, +o: Fl.Val, fv: Tk.Fine(v), fo: Tk.Fine(o)) -> Tk.Fine(Both(b, v, o)):
  match b:
    case True{}:
      node.fine(v, o, fv, fo)
    case False{}:
      node.fine(o, v, fo, fv)

def plug.fine(ps: List<&2, Step>, +v: Fl.Val, f: Path.fine(ps), fv: Tk.Fine(v)) -> Tk.Fine(Plug(ps, v)):
  match ps f:
    case Nil{} _:
      fv
    case Con{Step{+b, _, +o}, +rest} Tuple{fo, more}:
      plug.fine(rest, Both(b, v, o), more, both.fine(b, v, o, fv, fo))

# A new node
# ----------

def Node.cell() -> Nt.Cell:
  Nt.Cell.ctor{Sl.Name.node(), 2n}

def Node.list(+a: Fl.Val, +c: Fl.Val) -> Fl.Val:
  Fl.Val.con{a, Fl.Val.con{c, Fl.Val.nil{}}}

def node.tree(+h: Ss.Here, +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(a), +fc: Tk.Fine(c), +wa: Nt.Wd, +wc: Nt.Wd, +ha: Ss.Here.holds(h, Re.Tree.of(a), wa), +hc: Ss.Here.holds(h, Re.Tree.of(c), wc)) ->
  {Gc.Tree.cell{Node.cell(), Nt.Cell.is_data(Node.cell(), [wa, wc]), Re.Val.tree(Node.list(a, c), True{})} == Re.Tree.of(W.Node(a, c)) : Gc.Tree}:
  Sc.ctor.tree(Sl.Name.node(), Node.list(a, c), [wa, wc], 2n, {==}, {==}, Sa.all.data(h, Node.list(a, c), [wa, wc], node.list(a, c, fa, fc), Rk.all.two(h, Re.Tree.of(a), Re.Tree.of(c), wa, wc, ha, hc)))

# what the code c does with the new node of a and c
def Node.go(+x: Ss.Fix, +b: Nat, +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +v: Fl.Val, +z: Gc.Tree) -> Type:
  @+w: Nt.Wd -> @+k: Ss.Here -> Ss.Here.live(x, k) -> Ss.Here.after(2n, h, k) -> Ss.Here.holds(k, Re.Tree.of(v), w) -> Ss.Gives(x, b, k, z, Tk.Run(x, n, c, Nt.Wds.snoc(ls, w), k))

def node.goes(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +b: Nat, +n: Nat, +ea: Nt.Exp, +ec: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(a), +fc: Tk.Fine(c), +wa: Nt.Wd, +wc: Nt.Wd, +ha: Ss.Here.holds(h, Re.Tree.of(a), wa), +hc: Ss.Here.holds(h, Re.Tree.of(c), wc),
  +ga: Tk.Exp.is(h, ea, ls, wa), +gc: Tk.Exp.is(h, ec, ls, wc), +z: Gc.Tree, go: Node.go(x, b, n, d, ls, h, W.Node(a, c), z)) -> Ss.Gives(x, 2n+b, h, z, Tk.Run(x, n, Nt.Ins.cell{Node.cell(), [ea, ec], d}, ls, h)):
  +zs = {Re.Val.tree(Node.list(a, c), True{}) : Gc.Tree}
  +ws = {[wa, wc] : List<&2, Nt.Wd>}
  Rk.cell.goes(x, b, n, Node.cell(), [ea, ec], d, ls, h, ws, zs, z, Rk.exps.two(h, ea, ec, ls, wa, wc, ga, gc),
    Sh.cell(x, fine, h, live, Node.cell(), ws, zs, Rk.all.two(h, Re.Tree.of(a), Re.Tree.of(c), wa, wc, ha, hc), ({==}, ({==}, {==})), room),
    +w => +k => +live2 => +after => +holds => go(w, k, live2, after, (%node.tree(h, a, c, fa, fc, wa, wc, ha, hc) : Ss.Here.holds(k, _, w); holds)))

# The function
# ------------

def Up.next() -> Nt.Ins:
  Rt.Go(Rt.Rt.tree.up(), [Rt.L(2n), Nt.Exp.load{Rt.L(1n), 1n}])

def Up.cell(+es: List<&2, Nt.Exp>) -> Nt.Ins:
  Nt.Ins.cell{Node.cell(), es, Up.next()}

def Up.other() -> Nt.Exp:
  Nt.Exp.load{Rt.L(1n), 0n}

def Up.two() -> Nt.Ins:
  Rt.If1(Nt.Test.exact{Sl.Name.leaf(), 2n}, Rt.L(1n), Up.cell([Up.other(), Rt.L(0n)]), Nt.Ins.ret{Rt.L(0n)})

def Up.code() -> Nt.Ins:
  Rt.If1(Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Up.cell([Rt.L(0n), Up.other()]), Up.two())

def Goal(+x: Ss.Fix, +ps: List<&2, Step>, +h: Ss.Here, +u: Fl.Val, +r: Nt.Res) -> Data:
  Ss.Gives(x, Path.room(ps), h, Re.Tree.of(Plug(ps, u)), r)

# the word of the empty path
def nil.word(+h: Ss.Here, +p: Nt.Wd, e: Hp.Ex(Sv.Ad, a => {p == Sv.Tree.word(Nil.tree(), a) : Nt.Wd})) -> {p == Nt.Wd.nil{} : Nt.Wd}:
  (_, f) = e
  f

def nil.is(+h: Ss.Here, +p: Nt.Wd, +holds: Ss.Here.holds(h, Nil.tree(), p)) -> {p == Nt.Wd.nil{} : Nt.Wd}:
  nil.word(h, p, Sv.tree.word(Nil.tree(), h, p, {==}, holds))

def up.nil(+x: Ss.Fix, +q: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +u: Fl.Val, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(u), w), +p: Nt.Wd, +ep: {p == Nt.Wd.nil{} : Nt.Wd}) -> Goal(x, Nil{}, h, u, Tk.Run(x, q, Up.code(), [w, p], h)):
  %Equal.sym(Nt.Wd, p, Nt.Wd.nil{}, ep) : Goal(x, Nil{}, h, u, Tk.Run(x, q, Up.code(), [w, _], h))
  +ls = {[w, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
  Tk.one(r => Goal(x, Nil{}, h, u, r), x, q, False{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Up.cell([Rt.L(0n), Up.other()]), Up.two(), ls, h, Nt.Wd.nil{}, Tk.loc(h, 1n, ls, Nt.Wd.nil{}, {==}), {==},
    Tk.one(r => Goal(x, Nil{}, h, u, r), x, q, False{}, Nt.Test.exact{Sl.Name.leaf(), 2n}, Rt.L(1n), Up.cell([Up.other(), Rt.L(0n)]), Nt.Ins.ret{Rt.L(0n)}, ls, h, Nt.Wd.nil{}, Tk.loc(h, 1n, ls, Nt.Wd.nil{}, {==}), {==},
      Tk.ret(r => Goal(x, Nil{}, h, u, r), x, q, Rt.L(0n), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), Rk.gives.old(x, 0n, h, Re.Tree.of(u), w, live, holds))))

# the function for a shorter path
def Before(+x: Ss.Fix, +rest: List<&2, Step>, +q: Nat) -> Type:
  @+h: Ss.Here -> Ss.Here.live(x, h) -> Ss.Here.room(h, Path.room(rest)) -> @+u: Fl.Val -> Tk.Fine(u) -> @+w: Nt.Wd -> Ss.Here.holds(h, Re.Tree.of(u), w) -> @+p: Nt.Wd -> Ss.Here.holds(h, Path.tree(rest), p) ->
    Goal(x, rest, h, u, Ss.Helper.run(x, q, Rt.Rt.tree.up(), [w, p], h))

def step.solid(b: Bool) -> {Ah.Cell.is_solid(Step.cell(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def next.of(+x: Ss.Fix, +q: Nat, +rest: List<&2, Step>, +k: Ss.Here, +live: Ss.Here.live(x, k), +room: Ss.Here.room(k, Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +p: Nt.Wd, +y: Nt.Wd, +holds: Ss.Here.holds(k, Re.Tree.of(u), y),
  g: Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(k), Nt.Exp.load{Rt.L(1n), 1n}, [w, p, y]) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(k, Path.tree(rest), v))), ih: Before(x, rest, q)) -> Goal(x, rest, k, u, Tk.Run(x, 1n+q, Up.next(), [w, p, y], k)):
  (+v, (+e, more)) = g
  Tk.go(r => Goal(x, rest, k, u, r), x, q, Rt.Rt.tree.up(), [Rt.L(2n), Nt.Exp.load{Rt.L(1n), 1n}], [w, p, y], k, [y, v], Rk.exps.two(k, Rt.L(2n), Nt.Exp.load{Rt.L(1n), 1n}, [w, p, y], y, v, Tk.loc(k, 2n, [w, p, y], y, {==}), e),
    ih(k, live, room, u, fu, y, holds, v, more))

def next(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nat, +b: Bool, +d: Bool, +o: Fl.Val, +rest: List<&2, Step>, +h: Ss.Here, +room: Ss.Here.room(h, 2n+Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +p: Nt.Wd, +path: Ss.Here.holds(h, Path.tree(Con{Step{b, d, o}, rest}), p), ih: Before(x, rest, q)) ->
  Node.go(x, Path.room(rest), 1n+q, Up.next(), [w, p], h, u, Re.Tree.of(Plug(rest, u))):
  +y => +k => +live => +after => +holds => next.of(x, q, rest, k, live, Sh.room.after(2n, h, k, after, Path.room(rest), room), u, fu, w, p, y, holds,
    Sh.load(x, fine, k, live, Step.cell(b), step.solid(b), d, Re.Pair.trees(Re.Tree.of(o), Path.tree(rest)), p, Sh.keep(2n, h, k, after, Path.tree(Con{Step{b, d, o}, rest}), p, path), 1n, Path.tree(rest), {==}, path.value(rest), Rt.L(1n), [w, p, y], Tk.loc(k, 1n, [w, p, y], p, {==})), ih)

def up.word(b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nat, +d: Bool, +o: Fl.Val, +fo: Tk.Fine(o), +rest: List<&2, Step>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n+Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(u), w), +p: Nt.Wd, +path: Ss.Here.holds(h, Path.tree(Con{Step{b, d, o}, rest}), p), +j: Nat, +uj: Bool, +ep: {p == Nt.Wd.ptr{Step.cell(b), d, j, uj} : Nt.Wd},
  +y: Nt.Wd, +ey: Tk.Exp.is(h, Up.other(), [w, p], y), +hy: Ss.Here.holds(h, Re.Tree.of(o), y), ih: Before(x, rest, q)) -> Goal(x, Con{Step{b, d, o}, rest}, h, u, Tk.Run(x, 1n+q, Up.code(), [w, p], h)):
  match b:
    case True{}:
      Tk.one(r => Goal(x, Con{Step{True{}, d, o}, rest}, h, u, r), x, 1n+q, True{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Up.cell([Rt.L(0n), Up.other()]), Up.two(), [w, p], h, p, Tk.loc(h, 1n, [w, p], p, {==}),
        (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Step.cell(True{}), d, j, uj}, ep) : Tk.Says(Nt.Test.exact{Sl.Name.tuple(), 2n}, _, True{}); {==}),
        node.goes(x, fine, Path.room(rest), 1n+q, Rt.L(0n), Up.other(), Up.next(), [w, p], h, live, Sh.room.less(h, 2n, Path.room(rest), room), u, o, fu, fo, w, y, holds, hy, Tk.loc(h, 0n, [w, p], w, {==}), ey, Re.Tree.of(Plug(rest, W.Node(u, o))),
          next(x, fine, q, True{}, d, o, rest, h, room, W.Node(u, o), node.fine(u, o, fu, fo), w, p, path, ih)))
    case False{}:
      Tk.one(r => Goal(x, Con{Step{False{}, d, o}, rest}, h, u, r), x, 1n+q, False{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Up.cell([Rt.L(0n), Up.other()]), Up.two(), [w, p], h, p, Tk.loc(h, 1n, [w, p], p, {==}),
        (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Step.cell(False{}), d, j, uj}, ep) : Tk.Says(Nt.Test.exact{Sl.Name.tuple(), 2n}, _, False{}); {==}),
        Tk.one(r => Goal(x, Con{Step{False{}, d, o}, rest}, h, u, r), x, 1n+q, True{}, Nt.Test.exact{Sl.Name.leaf(), 2n}, Rt.L(1n), Up.cell([Up.other(), Rt.L(0n)]), Nt.Ins.ret{Rt.L(0n)}, [w, p], h, p, Tk.loc(h, 1n, [w, p], p, {==}),
          (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Step.cell(False{}), d, j, uj}, ep) : Tk.Says(Nt.Test.exact{Sl.Name.leaf(), 2n}, _, True{}); {==}),
          node.goes(x, fine, Path.room(rest), 1n+q, Up.other(), Rt.L(0n), Up.next(), [w, p], h, live, Sh.room.less(h, 2n, Path.room(rest), room), o, u, fo, fu, y, w, hy, holds, ey, Tk.loc(h, 0n, [w, p], w, {==}), Re.Tree.of(Plug(rest, W.Node(o, u))),
            next(x, fine, q, False{}, d, o, rest, h, room, W.Node(o, u), node.fine(o, u, fo, fu), w, p, path, ih))))

def up.con(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nat, +b: Bool, +d: Bool, +o: Fl.Val, +fo: Tk.Fine(o), +rest: List<&2, Step>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n+Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(u), w), +p: Nt.Wd, +path: Ss.Here.holds(h, Path.tree(Con{Step{b, d, o}, rest}), p),
  i: Hp.Ex(Nat, j => Hp.Ex(Bool, uj => {p == Nt.Wd.ptr{Step.cell(b), d, j, uj} : Nt.Wd})), g: Tk.Part(h, Up.other(), [w, p], o), ih: Before(x, rest, q)) -> Goal(x, Con{Step{b, d, o}, rest}, h, u, Tk.Run(x, 1n+q, Up.code(), [w, p], h)):
  (+j, (+uj, ep0)) = i
  (+y, (+ey, hy)) = g
  +ep = {ep0 : {p == Nt.Wd.ptr{Step.cell(b), d, j, uj} : Nt.Wd}}
  +hy1 = {hy : Ss.Here.holds(h, Re.Tree.of(o), y)}
  up.word(b, x, fine, q, d, o, fo, rest, h, live, room, u, fu, w, holds, p, path, j, uj, ep, y, ey, hy1, ih)

# the function up
def up(ps: List<&2, Step>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), q: Nat, steps: Gc.Le(Path.len(ps), q), f: Path.fine(ps), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Path.room(ps)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(u), w), +p: Nt.Wd, +path: Ss.Here.holds(h, Path.tree(ps), p)) ->
  Goal(x, ps, h, u, Ss.Helper.run(x, q, Rt.Rt.tree.up(), [w, p], h)):
  match ps q steps f:
    case Nil{} +q0 _ _:
      Tk.fun(r => Goal(x, Nil{}, h, u, r), x, q0, Rt.Rt.tree.up(), 2n, Up.code(), [w, p], h, Tk.up.found(x), {==}, up.nil(x, q0, h, live, u, w, holds, p, nil.is(h, p, path)))
    case Con{Step{+b, +d, +o}, +rest} 0n s _:
      K.ff(Goal(x, Con{Step{b, d, o}, rest}, h, u, Ss.Helper.run(x, 0n, Rt.Rt.tree.up(), [w, p], h)), s)
    case Con{Step{+b, +d, +o}, +rest} 1n+(+q1) +s Tuple{+fo, +more}:
      +zs = {Re.Pair.trees(Re.Tree.of(o), Path.tree(rest)) : Gc.Tree}
      Tk.fun(r => Goal(x, Con{Step{b, d, o}, rest}, h, u, r), x, 1n+q1, Rt.Rt.tree.up(), 2n, Up.code(), [w, p], h, Tk.up.found(x), {==},
        up.con(x, fine, q1, b, d, o, fo, rest, h, live, room, u, fu, w, holds, p, path, Sh.pointer(h, Step.cell(b), step.solid(b), d, zs, p, path),
          Sh.load(x, fine, h, live, Step.cell(b), step.solid(b), d, zs, p, path, 0n, Re.Tree.of(o), {==}, Sp.tree.value(o), Rt.L(1n), [w, p], Tk.loc(h, 1n, [w, p], p, {==})),
          h2 => live2 => room2 => u2 => fu2 => w2 => holds2 => p2 => path2 => up(rest, x, fine, q1, s, more, h2, live2, room2, u2, fu2, w2, holds2, p2, path2)))

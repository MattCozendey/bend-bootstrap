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
import ../../../Shared/proofs/lin.bend as L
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
import ../../../Shared/proofs/split.bend as By

# Paths
# -----

# one array on the way: whether the way goes into its first half, its other half, and whether its cell
# is Data
type Step is Data:
  Step{b: Bool, d: Bool, o: Fl.Val}

def Step.cell(b: Bool) -> Nt.Cell:
  Nt.Cell.ctor{By.bool(b, b2 => List<&2, Word(8n)>, Sl.Name.tuple(), Sl.Name.leaf()), 2n}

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
      v

# The parts are good
# ------------------

def node.list(+a: Fl.Val, +c: Fl.Val, fa: Tk.Fine(a), fc: Tk.Fine(c)) -> Ss.T(Re.Val.is_good(Fl.Val.con{a, Fl.Val.con{c, Fl.Val.nil{}}}, Re.Place.fields{})):
  (+ta, +ga) = fa
  (+tc, +gc) = fc
  K.and.i(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(Fl.Val.con{c, Fl.Val.nil{}}, Re.Place.fields{}), K.and.i(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), ta, ga),
    K.and.i(Fl.Val.is_term(c) && Re.Val.is_good(c, Re.Place.value{}), Re.Val.is_good(Fl.Val.nil{}, Re.Place.fields{}), K.and.i(Fl.Val.is_term(c), Re.Val.is_good(c, Re.Place.value{}), tc, gc), {==}))

def node.fine(+a: Fl.Val, +c: Fl.Val, fa: Tk.Fine(a), fc: Tk.Fine(c)) -> Tk.Fine(W.Node(a, c)):
  ({==}, node.list(a, c, fa, fc))

def plug.fine(ps: List<&2, Step>, +v: Fl.Val, f: Path.fine(ps), +fv: Tk.Fine(v)) -> Tk.Fine(Plug(ps, v)):
  match ps f:
    case Nil{} _:
      fv
    case Con{Step{+b, _, +o}, +rest} Tuple{+fo, more}:
      plug.fine(rest, Both(b, v, o), more, By.bool(b, b2 => Tk.Fine(Both(b2, v, o)), node.fine(v, o, fv, fo), node.fine(o, v, fo, fv)))

# A new node
# ----------

def Node.cell() -> Nt.Cell:
  Nt.Cell.ctor{Sl.Name.node(), 2n}

def Node.list(+a: Fl.Val, +c: Fl.Val) -> Fl.Val:
  Fl.Val.con{a, Fl.Val.con{c, Fl.Val.nil{}}}

# what the code c does with the new node of a and c
def Node.go(+x: Ss.Fix, +b: Nat, +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +v: Fl.Val, +z: Gc.Tree) -> Type:
  @+w: Nt.Wd -> @+k: Ss.Here -> Ss.Here.live(x, k) -> Ss.Here.after(2n, h, k) -> Ss.Here.holds(k, Re.Tree.of(v), w) -> Ss.Gives(x, b, k, z, Tk.Run(x, n, c, Nt.Wds.snoc(ls, w), k))

def node.goes(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +b: Nat, +n: Nat, +ea: Nt.Exp, +ec: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(a), +fc: Tk.Fine(c), +wa: Nt.Wd, +wc: Nt.Wd, +ha: Ss.Here.holds(h, Re.Tree.of(a), wa), +hc: Ss.Here.holds(h, Re.Tree.of(c), wc),
  +ga: Tk.Exp.is(h, ea, ls, wa), +gc: Tk.Exp.is(h, ec, ls, wc), +z: Gc.Tree, go: Node.go(x, b, n, d, ls, h, W.Node(a, c), z)) -> Ss.Gives(x, 2n+b, h, z, Tk.Run(x, n, Nt.Ins.cell{Node.cell(), [ea, ec], d}, ls, h)):
  +zs = {Re.Val.tree(Node.list(a, c), True{}) : Gc.Tree}
  +ws = {[wa, wc] : List<&2, Nt.Wd>}
  Rk.cell.goes(x, b, n, Node.cell(), [ea, ec], d, ls, h, ws, zs, z, Rk.exps.two(h, ea, ec, ls, wa, wc, ga, gc),
    Sh.cell(x, fine, h, live, Node.cell(), ws, zs, Rk.all.two(h, Re.Tree.of(a), Re.Tree.of(c), wa, wc, ha, hc), ({==}, ({==}, {==})), room),
    +w => +k => +live2 => +after => +holds => go(w, k, live2, after, (%Sc.ctor.tree(Sl.Name.node(), Node.list(a, c), [wa, wc], 2n, {==}, {==}, Sa.all.data(h, Node.list(a, c), [wa, wc], node.list(a, c, fa, fc), Rk.all.two(h, Re.Tree.of(a), Re.Tree.of(c), wa, wc, ha, hc))) : Ss.Here.holds(k, _, w); holds)))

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

def next(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nat, +b: Bool, +d: Bool, +o: Fl.Val, +rest: List<&2, Step>, +h: Ss.Here, +room: Ss.Here.room(h, 2n+Path.room(rest)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +p: Nt.Wd, +path: Ss.Here.holds(h, Path.tree(Con{Step{b, d, o}, rest}), p), ih: Before(x, rest, q)) ->
  Node.go(x, Path.room(rest), 1n+q, Up.next(), [w, p], h, u, Re.Tree.of(Plug(rest, u))):
  +y => +k => +live => +after => +holds => {\{Tuple: +v => \{Tuple: +e => more => Tk.go(r => Goal(x, rest, k, u, r), x, q, Rt.Rt.tree.up(), [Rt.L(2n), Nt.Exp.load{Rt.L(1n), 1n}], [w, p, y], k, [y, v], Rk.exps.two(k, Rt.L(2n), Nt.Exp.load{Rt.L(1n), 1n}, [w, p, y], y, v, Tk.loc(k, 2n, [w, p, y], y, {==}), e), ih(k, live, Sh.room.after(2n, h, k, after, Path.room(rest), room), u, fu, y, holds, v, more)); \{}}; \{}} : @g2: Hp.Ex(Nt.Wd, v2 => Gc.And({Nt.State.exp(Ss.Here.state(k), Nt.Exp.load{Rt.L(1n), 1n}, [w, p, y]) == Some{v2} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(k, Path.tree(rest), v2))) -> Goal(x, rest, k, u, Tk.Run(x, 1n+q, Up.next(), [w, p, y], k))}(Sh.load(x, fine, k, live, Step.cell(b), step.solid(b), d, Re.Pair.trees(Re.Tree.of(o), Path.tree(rest)), p, Sh.keep(2n, h, k, after, Path.tree(Con{Step{b, d, o}, rest}), p, path), 1n, Path.tree(rest), {==}, {\{Nil: {==}; \{Con: \{Step: _ => _ => _ => _ => {==}; \{}}; \{}}} : @ps2: List<&2, Step> -> Ss.T(Sh.Is.value(Path.tree(ps2)))}(rest), Rt.L(1n), [w, p, y], Tk.loc(k, 1n, [w, p, y], p, {==})))

# the function up
def up(ps: List<&2, Step>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), q: Nat, steps: Gc.Le(Path.len(ps), q), f: Path.fine(ps), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Path.room(ps)), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(u), w), +p: Nt.Wd, +path: Ss.Here.holds(h, Path.tree(ps), p)) ->
  Goal(x, ps, h, u, Ss.Helper.run(x, q, Rt.Rt.tree.up(), [w, p], h)):
  match ps q steps f:
    case Nil{} +q0 _ _:
      Tk.fun(r => Goal(x, ps, h, u, r), x, q0, Rt.Rt.tree.up(), 2n, Up.code(), [w, p], h, Tk.up.found(x), {==}, (%Equal.sym(Nt.Wd, p, Nt.Wd.nil{}, {\{Tuple: _ => f2 => f2; \{}} : @e2: Hp.Ex(Sv.Ad, a => {p == Sv.Tree.word(Nil.tree(), a) : Nt.Wd}) -> {p == Nt.Wd.nil{} : Nt.Wd}}(Sv.tree.word(Nil.tree(), h, p, {==}, path))) : Goal(x, Nil{}, h, u, Tk.Run(x, q0, Up.code(), [w, _], h)); +ls = {[w, Nt.Wd.nil{}] : List<&2, Nt.Wd>}; Tk.one(r2 => Goal(x, Nil{}, h, u, r2), x, q0, False{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Up.cell([Rt.L(0n), Up.other()]), Up.two(), ls, h, Nt.Wd.nil{}, Tk.loc(h, 1n, ls, Nt.Wd.nil{}, {==}), {==}, Tk.one(r2 => Goal(x, Nil{}, h, u, r2), x, q0, False{}, Nt.Test.exact{Sl.Name.leaf(), 2n}, Rt.L(1n), Up.cell([Up.other(), Rt.L(0n)]), Nt.Ins.ret{Rt.L(0n)}, ls, h, Nt.Wd.nil{}, Tk.loc(h, 1n, ls, Nt.Wd.nil{}, {==}), {==}, Tk.ret(r2 => Goal(x, Nil{}, h, u, r2), x, q0, Rt.L(0n), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), Rk.gives.old(x, 0n, h, Re.Tree.of(u), w, live, holds))))))
    case Con{Step{_, _, _}, _} 0n s _:
      K.ff(Goal(x, ps, h, u, Ss.Helper.run(x, 0n, Rt.Rt.tree.up(), [w, p], h)), s)
    case Con{Step{+b, +d, +o}, +rest} 1n+(+q1) +s Tuple{+fo, +more}:
      +zs = {Re.Pair.trees(Re.Tree.of(o), Path.tree(rest)) : Gc.Tree}
      Tk.fun(r => Goal(x, ps, h, u, r), x, 1n+q1, Rt.Rt.tree.up(), 2n, Up.code(), [w, p], h, Tk.up.found(x), {==},
        {\{Tuple: +j => \{Tuple: +uj => ep0 => \{Tuple: +y => \{Tuple: +ey => hy => (+ep = {ep0 : {p == Nt.Wd.ptr{Step.cell(b), d, j, uj} : Nt.Wd}}; +hy1 = {hy : Ss.Here.holds(h, Re.Tree.of(o), y)}; By.bool(b, b2 => @+path22: Ss.Here.holds(h, Path.tree(Con{Step{b2, d, o}, rest}), p) -> @+ep2: {p == Nt.Wd.ptr{Step.cell(b2), d, j, uj} : Nt.Wd} -> Goal(x, Con{Step{b2, d, o}, rest}, h, u, Tk.Run(x, 1n+q1, Up.code(), [w, p], h)), +path22 => +ep2 => Tk.one(r3 => Goal(x, Con{Step{True{}, d, o}, rest}, h, u, r3), x, 1n+q1, True{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Up.cell([Rt.L(0n), Up.other()]), Up.two(), [w, p], h, p, Tk.loc(h, 1n, [w, p], p, {==}), (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Step.cell(True{}), d, j, uj}, ep2) : Tk.Says(Nt.Test.exact{Sl.Name.tuple(), 2n}, _, True{}); {==}), node.goes(x, fine, Path.room(rest), 1n+q1, Rt.L(0n), Up.other(), Up.next(), [w, p], h, live, Sh.room.less(h, 2n, Path.room(rest), room), u, o, fu, fo, w, y, holds, hy1, Tk.loc(h, 0n, [w, p], w, {==}), ey, Re.Tree.of(Plug(rest, W.Node(u, o))), next(x, fine, q1, True{}, d, o, rest, h, room, W.Node(u, o), node.fine(u, o, fu, fo), w, p, path22, h2 => live2 => room2 => u2 => fu2 => w2 => holds2 => p2 => path2 => up(rest, x, fine, q1, s, more, h2, live2, room2, u2, fu2, w2, holds2, p2, path2)))), +path22 => +ep2 => Tk.one(r3 => Goal(x, Con{Step{False{}, d, o}, rest}, h, u, r3), x, 1n+q1, False{}, Nt.Test.exact{Sl.Name.tuple(), 2n}, Rt.L(1n), Up.cell([Rt.L(0n), Up.other()]), Up.two(), [w, p], h, p, Tk.loc(h, 1n, [w, p], p, {==}), (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Step.cell(False{}), d, j, uj}, ep2) : Tk.Says(Nt.Test.exact{Sl.Name.tuple(), 2n}, _, False{}); {==}), Tk.one(r3 => Goal(x, Con{Step{False{}, d, o}, rest}, h, u, r3), x, 1n+q1, True{}, Nt.Test.exact{Sl.Name.leaf(), 2n}, Rt.L(1n), Up.cell([Up.other(), Rt.L(0n)]), Nt.Ins.ret{Rt.L(0n)}, [w, p], h, p, Tk.loc(h, 1n, [w, p], p, {==}), (%Equal.sym(Nt.Wd, p, Nt.Wd.ptr{Step.cell(False{}), d, j, uj}, ep2) : Tk.Says(Nt.Test.exact{Sl.Name.leaf(), 2n}, _, True{}); {==}), node.goes(x, fine, Path.room(rest), 1n+q1, Up.other(), Rt.L(0n), Up.next(), [w, p], h, live, Sh.room.less(h, 2n, Path.room(rest), room), o, u, fo, fu, y, w, hy1, holds, ey, Tk.loc(h, 0n, [w, p], w, {==}), Re.Tree.of(Plug(rest, W.Node(o, u))), next(x, fine, q1, False{}, d, o, rest, h, room, W.Node(o, u), node.fine(o, u, fo, fu), w, p, path22, h2 => live2 => room2 => u2 => fu2 => w2 => holds2 => p2 => path2 => up(rest, x, fine, q1, s, more, h2, live2, room2, u2, fu2, w2, holds2, p2, path2))))))(path)(ep)); \{}}; \{}}; \{}}; \{}} : @i2: Hp.Ex(Nat, j2 => Hp.Ex(Bool, uj2 => {p == Nt.Wd.ptr{Step.cell(b), d, j2, uj2} : Nt.Wd})) -> @g2: Tk.Part(h, Up.other(), [w, p], o) -> Goal(x, Con{Step{b, d, o}, rest}, h, u, Tk.Run(x, 1n+q1, Up.code(), [w, p], h))}(Sh.pointer(h, Step.cell(b), step.solid(b), d, zs, p, path), Sh.load(x, fine, h, live, Step.cell(b), step.solid(b), d, zs, p, path, 0n, Re.Tree.of(o), {==}, Sp.tree.value(o), Rt.L(1n), [w, p], Tk.loc(h, 1n, [w, p], p, {==}))))

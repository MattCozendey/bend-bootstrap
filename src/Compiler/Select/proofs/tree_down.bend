# selection: Rt.tree.down finds the part of an array that gets the new element
# ==========================================================================
#
# It goes down to the part, with a path of cells, and Rt.tree.up goes back with the path
# (tree_up.bend). A flat array on the way gets one version more; when it can not, it splits.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_els.bend as Ae
import ../../Runtime/proofs/arr_tree.bend as At
import ../../Runtime/proofs/arr_half.bend as Af
import ../../Runtime/proofs/arr_copy.bend as Ac
import ../../Runtime/proofs/arr_set.bend as As2
import ../../Runtime/proofs/arr_new.bend as An2
import ../../Runtime/proofs/arr_shape.bend as Ash
import ../../Runtime/proofs/arr_hold.bend as Ah
import ../../Runtime/proofs/arr_write.bend as Aw
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_pt.bend as Sp
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_atoms.bend as Sa
import ./sim_ctor.bend as Sc
import ./sim_node.bend as Nd
import ./sim_funs.bend as Sd
import ./rt_kit.bend as Rk
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_tree.bend as Wt
import ./walk_test.bend as Wx
import ./walk_fast.bend as Fa
import ./walk_runs.bend as Rn
import ./walk_row.bend as Rw
import ./tree_spec.bend as Ts
import ./tree_num.bend as Tn
import ./tree_flow.bend as Tf
import ./tree_view.bend as Tv
import ./tree_look.bend as Lk
import ./tree_kit.bend as Tk
import ./tree_run.bend as Tu
import ./tree_at.bend as Ta
import ./tree_hop.bend as Th
import ./tree_up.bend as Tup
import ./tree_job.bend as Jb
import ../../../Shared/proofs/split.bend as By

# The way back
# ------------

# the part is z now, in the heap k, after a words
def back(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +k: Ss.Here, +a: Nat, +live: Ss.Here.live(x, k), +after: Ss.Here.after(a, Jb.J.h(j), k), +le: Gc.Le(Nat.add(a, Tup.Path.room(Jb.J.ps(j))), Jb.J.room(j)), +z: Fl.Val, +fz: Tk.Fine(z), +w: Nt.Wd, +holds: Ss.Here.holds(k, Re.Tree.of(z), w), +q: Nat, +steps: Gc.Le(Tup.Path.len(Jb.J.ps(j)), q), +e: {Jb.J.write(j) == Some{z} : Maybe<&2, Fl.Val>}) ->
  Jb.Want(x, j, Ss.Helper.run(x, q, Rt.Rt.tree.up(), [w, Jb.J.p(j)], k)):
  +r = Ss.Helper.run(x, q, Rt.Rt.tree.up(), [w, Jb.J.p(j)], k)
  +ps = Jb.J.ps(j)
  Jb.gives.is(x, j, Some{z}, r, e, Jb.finds.after(x, a, Tup.Path.room(ps), Jb.J.room(j), Jb.J.h(j), k, Some{Tup.Plug(ps, z)}, r, after, le,
    (Tup.plug.fine(ps, z, Jb.ok.fp(x, j, ok), fz), Tup.up(ps, x, fine, q, steps, Jb.ok.fp(x, j, ok), k, live, Sh.room.after(a, Jb.J.h(j), k, after, Tup.Path.room(ps), Jb.room.le(Jb.J.h(j), Nat.add(a, Tup.Path.room(ps)), Jb.J.room(j), le, Jb.ok.room(x, j, ok))), z, fz, w, holds, Jb.J.p(j), Sh.keep(a, Jb.J.h(j), k, after, Tup.Path.tree(ps), Jb.J.p(j), Jb.ok.p(x, j, ok))))))

# New cells
# ---------

def cell(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +k: Ss.Here, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, e: {Nt.State.cell(Ss.Here.state(h), t, ws) == Nt.Made{w, Ss.Here.state(k)} : Nt.Made},
  g: p(Tk.Run(x, n, c, Nt.Wds.snoc(ls, w), k))) -> p(Tk.Run(x, n, Nt.Ins.cell{t, es, c}, ls, h)):
  Tk.res.same(p, Tk.Run(x, n, Nt.Ins.cell{t, es, c}, ls, h), Tk.Run(x, n, c, Nt.Wds.snoc(ls, w), k), Sr.run.cell(n, t, es, c, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, w, Ss.Here.state(k), exps, e), g)

# the array of one element
def Leaf.cell() -> Nt.Cell:
  Nt.Cell.ctor{Sl.Name.leaf(), 1n}

def Leaf.list(+y: Fl.Val) -> Fl.Val:
  Fl.Val.con{y, Fl.Val.nil{}}

def leaf.list(+y: Fl.Val, f: Tk.Fine(y)) -> Ss.T(Re.Val.is_good(Leaf.list(y), Re.Place.fields{})):
  (+t, +g) = f
  K.and.i(Fl.Val.is_term(y) && Re.Val.is_good(y, Re.Place.value{}), Re.Val.is_good(Fl.Val.nil{}, Re.Place.fields{}), K.and.i(Fl.Val.is_term(y), Re.Val.is_good(y, Re.Place.value{}), t, g), {==})

def all.one(h: Ss.Here, +y: Fl.Val, +w: Nt.Wd, holds: Ss.Here.holds(h, Re.Tree.of(y), w)) -> Ss.Here.all(h, Re.Val.tree(Leaf.list(y), True{}), [w]):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (holds, Unit{})

def room.any(+a: Nat, +e: Nat, +r: Nat, +pos: Gc.Le(1n, e), +le: Gc.Le(a, 9n)) -> Gc.Le(a, Jb.Room(e, r)):
  L.le([a, e, r], [L.F{L.C{1n}, L.V{1n}}, L.F{L.C{1n}, L.V{1n}}, L.F{L.C{1n}, L.V{1n}}, L.F{L.C{1n}, L.V{1n}}, L.F{L.V{0n}, L.C{9n}}], L.V{0n}, L.P{L.C{5n}, L.P{L.P{L.P{L.V{1n}, L.V{1n}}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}}, (pos, (pos, (pos, (pos, (le, {==}))))))

def leaf(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +l: Nat, +ls: List<&2, Nt.Wd>, +g3: {Nt.Wds.get(ls, 3n) == Some{Jb.J.u(j)} : Maybe<&2, Nt.Wd>}, gl: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), l) == Some{w} : Maybe<&2, Nt.Wd>}, g4: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), 4n) == Some{Jb.J.p(j)} : Maybe<&2, Nt.Wd>}, +pos: Gc.Le(1n, Jb.J.e(j)), +e: {Jb.J.write(j) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}) ->
  Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.leaf(l), ls, Jb.J.h(j))):
  {\{Tuple: +w2 => \{Tuple: +k => \{Tuple: +ec => \{Tuple: +live => \{Tuple: +after => holds0 => (+y = Jb.J.y(j); +h = Jb.J.h(j); +fy = {Jb.ok.fy(x, j, ok) : Tk.Fine(y)}; +holds = {(%Sc.ctor.tree(Sl.Name.leaf(), Leaf.list(y), [Jb.J.u(j)], 1n, {==}, {==}, Sa.all.data(h, Leaf.list(y), [Jb.J.u(j)], leaf.list(y, fy), all.one(h, y, Jb.J.u(j), Jb.ok.y(x, j, ok)))) : Ss.Here.holds(k, _, w2); holds0) : Ss.Here.holds(k, Re.Tree.of(W.Leaf(y)), w2)}; cell(r => Jb.Want(x, j, r), x, Jb.J.q(j), Leaf.cell(), [Rt.L(3n)], Rt.Go(Rt.Rt.tree.up(), [Rt.L(l), Rt.L(4n)]), ls, h, [Jb.J.u(j)], w2, k, Rk.exps.con(h, Rt.L(3n), Nil{}, ls, Jb.J.u(j), Nil{}, Tk.loc(h, 3n, ls, Jb.J.u(j), g3), Rk.exps.nil(h, ls)), ec, {\{Zero: s2 => K.ff(Jb.Want(x, j, Tk.Run(x, 0n, Rt.Go(Rt.Rt.tree.up(), [Rt.L(l), Rt.L(4n)]), Nt.Wds.snoc(ls, w2), k)), s2); \{Succ: +q12 => s2 => (+l1 = Nt.Wds.snoc(ls, w2); Tk.go(r2 => Jb.Want(x, j, r2), x, q12, Rt.Rt.tree.up(), [Rt.L(l), Rt.L(4n)], l1, k, [w2, Jb.J.p(j)], Rk.exps.two(k, Rt.L(l), Rt.L(4n), l1, w2, Jb.J.p(j), Tk.loc(k, l, l1, w2, gl(w2)), Tk.loc(k, 4n, l1, Jb.J.p(j), g4(w2))), back(x, fine, j, ok, k, 1n, live, after, L.le([1n, Jb.J.e(j), Tup.Path.room(Jb.J.ps(j))], [L.F{L.C{1n}, L.V{1n}}, L.F{L.C{1n}, L.V{1n}}, L.F{L.C{1n}, L.V{1n}}, L.F{L.C{1n}, L.V{1n}}, L.F{L.V{0n}, L.C{9n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.C{5n}, L.P{L.P{L.P{L.V{1n}, L.V{1n}}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}}, (pos, (pos, (pos, (pos, ({==}, {==})))))), W.Leaf(y), ({==}, leaf.list(y, fy)), w2, holds, q12, s2, e))); \{}}} : @q2: Nat -> @+pos2: Gc.Le(1n+Tup.Path.len(Jb.J.ps(j)), q2) -> Jb.Want(x, j, Tk.Run(x, q2, Rt.Go(Rt.Rt.tree.up(), [Rt.L(l), Rt.L(4n)]), Nt.Wds.snoc(ls, w2), k))}(Jb.J.q(j), L.le([Jb.J.e(j), Tup.Path.len(Jb.J.ps(j)), Jb.J.q(j)], [L.F{L.C{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{0n}}, L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, (pos, (pos, (Jb.ok.steps(x, j, ok), {==}))))))); \{}}; \{}}; \{}}; \{}}; \{}} : @made2: Sh.Made.here(x, Jb.J.h(j), Leaf.cell(), [Jb.J.u(j)], Re.Val.tree(Leaf.list(Jb.J.y(j)), True{})) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.leaf(l), ls, Jb.J.h(j)))}(Sh.cell(x, fine, Jb.J.h(j), Jb.ok.live(x, j, ok), Leaf.cell(), [Jb.J.u(j)], Re.Val.tree(Leaf.list(Jb.J.y(j)), True{}), all.one(Jb.J.h(j), Jb.J.y(j), Jb.J.u(j), Jb.ok.y(x, j, ok)), ({==}, ({==}, {==})), Jb.room.le(Jb.J.h(j), 1n, Jb.J.room(j), room.any(1n, Jb.J.e(j), Tup.Path.room(Jb.J.ps(j)), pos, {==}), Jb.ok.room(x, j, ok))))

# Down one half
# -------------

# the locals, with the word z of a write that gave nothing when c is False
def At(+j: Jb.Job, c: Bool, +z: Nt.Wd) -> List<&2, Nt.Wd>:
  match c:
    case True{}:
      Jb.Args(j)
    case False{}:
      Nt.Wds.snoc(Jb.Args(j), z)

# the number of the next local
def Lo(c: Bool) -> Nat:
  match c:
    case True{}:
      5n
    case False{}:
      6n

def At1(+j: Jb.Job, +c: Bool, +z: Nt.Wd) -> List<&2, Nt.Wd>:
  Nt.Wds.snoc(At(j, c, z), Tn.Wn(Nt.Nat.half(Jb.J.n(j))))

def At2(+j: Jb.Job, +c: Bool, +z: Nt.Wd, +p: Nt.Wd) -> List<&2, Nt.Wd>:
  Nt.Wds.snoc(At1(j, c, z), p)

def Not(b: Bool) -> Bool:
  match b:
    case True{}:
      False{}
    case False{}:
      True{}

def Num(b: Bool, +l: Nat) -> Nt.Exp:
  match b:
    case True{}:
      Rt.L(2n)
    case False{}:
      Rt.Op.u32(Nt.Prim.u32_sub{}, Rt.L(2n), Rt.L(l))

# ep: the half that has the element; eo: the other one
def Side.es(+b: Bool, +l: Nat, +ep: Nt.Exp) -> List<&2, Nt.Exp>:
  [ep, Rt.L(l), Num(b, l), Rt.L(3n), Rt.L(1n+l)]

def Side.code(+b: Bool, +l: Nat, +ep: Nt.Exp, +eo: Nt.Exp) -> Nt.Ins:
  Nt.Ins.cell{Tup.Step.cell(b), [eo, Rt.L(4n)], Rt.Go(Rt.Rt.tree.down(), Side.es(b, l, ep))}

def Half(+j: Jb.Job, +b: Bool, +a: Fl.Val, +c: Fl.Val, +d: Bool, +wa: Nt.Wd, +p: Nt.Wd, +e: Nat, +q: Nat, +k: Ss.Here) -> Jb.Job:
  Jb.Job{Tk.Side(b, a, c), wa, Nt.Nat.half(Jb.J.n(j)), Ta.Place(b, Jb.J.i(j), Nt.Nat.half(Jb.J.n(j))), Jb.J.y(j), Jb.J.u(j), Con{Tup.Step{b, d, Tk.Side(Not(b), a, c)}, Jb.J.ps(j)}, p, e, q, k}

# the function for a smaller array
def Below(e: Nat, +x: Ss.Fix) -> Type:
  match e:
    case 0n:
      Unit
    case 1n+(+p):
      @+j: Jb.Job -> Jb.Ok(x, j) -> {Jb.J.e(j) == p : Nat} -> Jb.Go(x, j)

def room.half(+e: Nat, +p: Nat, +r: Nat, +ee: {e == 1n+p : Nat}) -> Gc.Le(Nat.add(2n, Jb.Room(p, 2n+r)), Jb.Room(e, r)):
  %Equal.sym(Nat, e, 1n+p, ee) : Gc.Le(Nat.add(2n, Jb.Room(p, 2n+r)), Jb.Room(_, r))
  L.le([p, r], Nil{}, L.P{L.C{2n}, L.P{L.C{5n}, L.P{L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.C{2n}, L.V{1n}}}}}, L.P{L.C{5n}, L.P{L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}}, L.V{1n}}}, {==})

def at2.n(c: Bool, +j: Jb.Job, +z: Nt.Wd, +p: Nt.Wd) -> {Nt.Wds.get(At2(j, c, z, p), Lo(c)) == Some{Tn.Wn(Nt.Nat.half(Jb.J.n(j)))} : Maybe<&2, Nt.Wd>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def at2.i(c: Bool, +j: Jb.Job, +z: Nt.Wd, +p: Nt.Wd) -> {Nt.Wds.get(At2(j, c, z, p), 2n) == Some{Tn.Wn(Jb.J.i(j))} : Maybe<&2, Nt.Wd>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# the call for the half b, after the new cell of the path
def side.go(+x: Ss.Fix, +j: Jb.Job, +ok: Jb.Ok(x, j), +b: Bool, +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(Tk.Side(b, a, c)), +fo: Tk.Fine(Tk.Side(Not(b), a, c)), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == True{} : Bool}, +eb: {Nat.is_lt(Jb.J.i(j), Nt.Nat.half(Jb.J.n(j))) == b : Bool},
  +t: Bool, +z: Nt.Wd, +ep: Nt.Exp, +d: Bool, +p: Nt.Wd, +k: Ss.Here, +live: Ss.Here.live(x, k), +after: Ss.Here.after(2n, Jb.J.h(j), k), +hp: Ss.Here.holds(k, Tup.Path.tree(Con{Tup.Step{b, d, Tk.Side(Not(b), a, c)}, Jb.J.ps(j)}), p),
  part: Tk.Part(k, ep, At2(j, t, z, p), Tk.Side(b, a, c)), +e: Nat, +ee: {Jb.J.e(j) == 1n+e : Nat}, q: Nat, +eq: {Jb.J.q(j) == q : Nat}, +sq: Gc.Le(1n, q), ih: Below(1n+e, x)) -> Jb.Want(x, j, Tk.Run(x, q, Rt.Go(Rt.Rt.tree.down(), Side.es(b, Lo(t), ep)), At2(j, t, z, p), k)):
  match part q:
    case _ 0n:
      K.ff(Jb.Want(x, j, Tk.Run(x, 0n, Rt.Go(Rt.Rt.tree.down(), Side.es(b, Lo(t), ep)), At2(j, t, z, p), k)), sq)
    case Tuple{+wa, Tuple{+ga, +ha}} 1n+(+q1):
      +s = Half(j, b, a, c, d, wa, p, e, q1, k)
      Tk.go(r => Jb.Want(x, j, r), x, q1, Rt.Rt.tree.down(), Side.es(b, Lo(t), ep), At2(j, t, z, p), k, Jb.Args(s), (+ls = At2(j, t, z, p); +m3 = Nt.Nat.half(Jb.J.n(j)); +l = Lo(t); +o2 = Ta.Place(b, Jb.J.i(j), m3); Rk.exps.con(k, ep, [Rt.L(l), Num(b, l), Rt.L(3n), Rt.L(1n+l)], ls, wa, [Tn.Wn(m3), Tn.Wn(o2), Jb.J.u(j), p], ga, Rk.exps.con(k, Rt.L(l), [Num(b, l), Rt.L(3n), Rt.L(1n+l)], ls, Tn.Wn(m3), [Tn.Wn(o2), Jb.J.u(j), p], Tk.loc(k, l, ls, Tn.Wn(m3), at2.n(t, j, z, p)), Rk.exps.con(k, Num(b, l), [Rt.L(3n), Rt.L(1n+l)], ls, Tn.Wn(o2), [Jb.J.u(j), p], By.bool(b, b23 => @+eb2: {Nat.is_lt(Jb.J.i(j), Nt.Nat.half(Jb.J.n(j))) == b23 : Bool} -> Tk.Exp.is(k, Num(b23, Lo(t)), At2(j, t, z, p), Tn.Wn(Ta.Place(b23, Jb.J.i(j), Nt.Nat.half(Jb.J.n(j))))), +eb2 => Tk.loc(k, 2n, At2(j, t, z, p), Tn.Wn(Jb.J.i(j)), at2.i(t, j, z, p)), +eb2 => (+m22 = Nt.Nat.half(Jb.J.n(j)); Tk.sub(k, Rt.L(2n), Rt.L(Lo(t)), At2(j, t, z, p), Jb.J.i(j), m22, K.lt.not(Jb.J.i(j), m22, eb2), Tk.loc(k, 2n, At2(j, t, z, p), Tn.Wn(Jb.J.i(j)), at2.i(t, j, z, p)), Tk.loc(k, Lo(t), At2(j, t, z, p), Tn.Wn(m22), at2.n(t, j, z, p)))))(eb), Rk.exps.two(k, Rt.L(3n), Rt.L(1n+l), ls, Jb.J.u(j), p, Tk.loc(k, 3n, ls, Jb.J.u(j), By.bool(t, c2 => {Nt.Wds.get(At2(j, c2, z, p), 3n) == Some{Jb.J.u(j)} : Maybe<&2, Nt.Wd>}, {==}, {==})), Tk.loc(k, 1n+l, ls, p, By.bool(t, c3 => {Nt.Wds.get(At2(j, c3, z, p), 1n+Lo(c3)) == Some{p} : Maybe<&2, Nt.Wd>}, {==}, {==}))))))),
        (+m = Nt.Nat.half(Jb.J.n(j)); +o = Fl.Val.write(Tk.Side(b, a, c), m, Ta.Place(b, Jb.J.i(j), m), Jb.J.y(j)); +ps = Jb.J.ps(j); %Equal.sym(Fl.Val, Jb.J.v(j), W.Node(a, c), ev) : Ts.Finds(x, Jb.J.room(j), Jb.J.h(j), Tup.Plug.maybe(ps, Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j))), Ss.Helper.run(x, q1, Rt.Rt.tree.down(), Jb.Args(s), k)); %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.write(W.Node(a, c), Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)), Fl.Pick.val(b, Lk.Fst(a, c, o), Lk.Snd(a, c, o)), (+m2 = Nt.Nat.half(Jb.J.n(j)); +q2 = {Fl.Pick.val(b, Lk.Fst(a, c, Fl.Val.write(Tk.Side(b, a, c), m2, Ta.Place(b, Jb.J.i(j), m2), Jb.J.y(j))), Lk.Snd(a, c, Fl.Val.write(Tk.Side(b, a, c), m2, Ta.Place(b, Jb.J.i(j), m2), Jb.J.y(j)))) : Maybe<&2, Fl.Val>}; %Equal.sym(Bool, Fl.Half.is(Jb.J.n(j), m2), True{}, e1) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(Jb.J.i(j), m2), Lk.Fst(a, c, Fl.Val.write(a, m2, Jb.J.i(j), Jb.J.y(j))), Lk.Snd(a, c, Fl.Val.write(c, m2, Nat.sub(Jb.J.i(j), m2), Jb.J.y(j))))) == q2 : Maybe<&2, Fl.Val>}; %Equal.sym(Bool, Nat.is_lt(Jb.J.i(j), m2), b, eb) : {Fl.Pick.val(_, Lk.Fst(a, c, Fl.Val.write(a, m2, Jb.J.i(j), Jb.J.y(j))), Lk.Snd(a, c, Fl.Val.write(c, m2, Nat.sub(Jb.J.i(j), m2), Jb.J.y(j)))) == q2 : Maybe<&2, Fl.Val>}; By.bool(b, b22 => {Fl.Pick.val(b22, Lk.Fst(a, c, Fl.Val.write(a, m2, Jb.J.i(j), Jb.J.y(j))), Lk.Snd(a, c, Fl.Val.write(c, m2, Nat.sub(Jb.J.i(j), m2), Jb.J.y(j)))) == Fl.Pick.val(b22, Lk.Fst(a, c, Fl.Val.write(Tk.Side(b22, a, c), m2, Ta.Place(b22, Jb.J.i(j), m2), Jb.J.y(j))), Lk.Snd(a, c, Fl.Val.write(Tk.Side(b22, a, c), m2, Ta.Place(b22, Jb.J.i(j), m2), Jb.J.y(j)))) : Maybe<&2, Fl.Val>}, {==}, {==}))) : Ts.Finds(x, Jb.J.room(j), Jb.J.h(j), Tup.Plug.maybe(ps, _), Ss.Helper.run(x, q1, Rt.Rt.tree.down(), Jb.Args(s), k)); %Equal.sym(Maybe<&2, Fl.Val>, Tup.Plug.maybe(ps, Fl.Pick.val(b, Lk.Fst(a, c, o), Lk.Snd(a, c, o))), Tup.Plug.maybe(Con{Tup.Step{b, d, Tk.Side(Not(b), a, c)}, ps}, o), {\{True: \{Some: _ => {==}; \{None: {==}; \{}}}; \{False: \{Some: _ => {==}; \{None: {==}; \{}}}; \{}}} : @b2: Bool -> @r2: Maybe<&2, Fl.Val> -> {Tup.Plug.maybe(ps, Fl.Pick.val(b2, Lk.Fst(a, c, r2), Lk.Snd(a, c, r2))) == Tup.Plug.maybe(Con{Tup.Step{b2, d, Tk.Side(Not(b2), a, c)}, ps}, r2) : Maybe<&2, Fl.Val>}}(b, o)) : Ts.Finds(x, Jb.J.room(j), Jb.J.h(j), _, Ss.Helper.run(x, q1, Rt.Rt.tree.down(), Jb.Args(s), k)); Jb.finds.after(x, 2n, Jb.Room(e, 2n+Tup.Path.room(ps)), Jb.J.room(j), Jb.J.h(j), k, Tup.Plug.maybe(Con{Tup.Step{b, d, Tk.Side(Not(b), a, c)}, ps}, o), Ss.Helper.run(x, q1, Rt.Rt.tree.down(), Jb.Args(s), k), after, room.half(Jb.J.e(j), e, Tup.Path.room(ps), ee), ih(s)((+n = Jb.J.n(j); +h = Jb.J.h(j); +r3 = Tup.Path.room(Jb.J.ps(j)); (live, (ha, (Sh.keep(2n, h, k, after, Re.Tree.of(Jb.J.y(j)), Jb.J.u(j), Jb.ok.y(x, j, ok)), (hp, (fa, (Jb.ok.fy(x, j, ok), ((fo, Jb.ok.fp(x, j, ok)), (Tu.fits.next(e, n, (%ee : {N.fits(_, n) == True{} : Bool}; Jb.ok.fe(x, j, ok))), (Tn.fits.half(n, Jb.ok.fn(x, j, ok)), (Ta.place.fits(b, Jb.J.i(j), Nt.Nat.half(n), Jb.ok.fi(x, j, ok)), (L.le([e, Tup.Path.len(Jb.J.ps(j)), q1], [L.F{L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}}, L.P{L.C{2n}, L.V{2n}}}], L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, ((%ee : Jb.Steps(_, Tup.Path.len(Jb.J.ps(j)), 1n+q1); (%eq : Jb.Steps(Jb.J.e(j), Tup.Path.len(Jb.J.ps(j)), _); Jb.ok.steps(x, j, ok))), {==})), (L.le([e, 2n+Ac.Steps(Ss.Fix.max(x)), q1], [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, ((%ee : Jb.Big(x, _, 1n+q1); (%eq : Jb.Big(x, Jb.J.e(j), _); Jb.ok.big(x, j, ok))), {==})), Sh.room.after(2n, h, k, after, Jb.Room(e, 2n+r3), Jb.room.le(h, Nat.add(2n, Jb.Room(e, 2n+r3)), Jb.J.room(j), room.half(Jb.J.e(j), e, r3, ee), Jb.ok.room(x, j, ok)))))))))))))))))({==}))))

def at1.n(c: Bool, +j: Jb.Job, +z: Nt.Wd) -> {Nt.Wds.get(At1(j, c, z), Lo(c)) == Some{Tn.Wn(Nt.Nat.half(Jb.J.n(j)))} : Maybe<&2, Nt.Wd>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def at0.n(c: Bool, +j: Jb.Job, +z: Nt.Wd) -> {Nt.Wds.get(At(j, c, z), 1n) == Some{Tn.Wn(Jb.J.n(j))} : Maybe<&2, Nt.Wd>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# the expression ep gives the half b, also after a new cell
def Later(+x: Ss.Fix, +j: Jb.Job, +t: Bool, +z: Nt.Wd, +ep: Nt.Exp, +v: Fl.Val) -> Type:
  @+p: Nt.Wd -> @+k: Ss.Here -> Ss.Here.live(x, k) -> Ss.Here.after(2n, Jb.J.h(j), k) -> Tk.Part(k, ep, At2(j, t, z, p), v)

def pos.of(+e: Nat, +p: Nat, +ee: {e == 1n+p : Nat}) -> Gc.Le(1n, e):
  %Equal.sym(Nat, e, 1n+p, ee) : Gc.Le(1n, _)
  L.le([p], Nil{}, L.C{1n}, L.P{L.C{1n}, L.V{0n}}, {==})

def pos.steps(+x: Ss.Fix, +e: Nat, +q: Nat, +big: Jb.Big(x, e, q)) -> Gc.Le(1n, q):
  L.le([e, Ac.Steps(Ss.Fix.max(x)), q], [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}}], L.C{1n}, L.V{2n}, (big, {==}))

def side.made(+x: Ss.Fix, +j: Jb.Job, +ok: Jb.Ok(x, j), +b: Bool, +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(Tk.Side(b, a, c)), +fo: Tk.Fine(Tk.Side(Not(b), a, c)), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == True{} : Bool}, +eb: {Nat.is_lt(Jb.J.i(j), Nt.Nat.half(Jb.J.n(j))) == b : Bool},
  +t: Bool, +z: Nt.Wd, +ep: Nt.Exp, +eo: Nt.Exp, +wo: Nt.Wd, +go: Tk.Exp.is(Jb.J.h(j), eo, At1(j, t, z), wo), part: Later(x, j, t, z, ep, Tk.Side(b, a, c)), +e: Nat, +ee: {Jb.J.e(j) == 1n+e : Nat}, ih: Below(1n+e, x),
  made: Sh.Made.here(x, Jb.J.h(j), Tup.Step.cell(b), [wo, Jb.J.p(j)], Re.Pair.trees(Re.Tree.of(Tk.Side(Not(b), a, c)), Tup.Path.tree(Jb.J.ps(j))))) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Side.code(b, Lo(t), ep, eo), At1(j, t, z), Jb.J.h(j))):
  (+p, (+k, (+ec, (+live, (+after0, holds0))))) = made
  +h = Jb.J.h(j)
  +after = {after0 : Ss.Here.after(2n, h, k)}
  +d = Nt.Cell.is_data(Tup.Step.cell(b), [wo, Jb.J.p(j)])
  +hp = {holds0 : Ss.Here.holds(k, Tup.Path.tree(Con{Tup.Step{b, d, Tk.Side(Not(b), a, c)}, Jb.J.ps(j)}), p)}
  cell(r => Jb.Want(x, j, r), x, Jb.J.q(j), Tup.Step.cell(b), [eo, Rt.L(4n)], Rt.Go(Rt.Rt.tree.down(), Side.es(b, Lo(t), ep)), At1(j, t, z), h, [wo, Jb.J.p(j)], p, k, Rk.exps.two(h, eo, Rt.L(4n), At1(j, t, z), wo, Jb.J.p(j), go, Tk.loc(h, 4n, At1(j, t, z), Jb.J.p(j), By.bool(t, c2 => {Nt.Wds.get(At1(j, c2, z), 4n) == Some{Jb.J.p(j)} : Maybe<&2, Nt.Wd>}, {==}, {==}))), ec,
    side.go(x, j, ok, b, a, c, fa, fo, ev, e1, eb, t, z, ep, d, p, k, live, after, hp, part(p)(k)(live)(after), e, ee, Jb.J.q(j), {==}, pos.steps(x, Jb.J.e(j), Jb.J.q(j), Jb.ok.big(x, j, ok)), ih))

def side(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +b: Bool, +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(Tk.Side(b, a, c)), +fo: Tk.Fine(Tk.Side(Not(b), a, c)), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == True{} : Bool}, +eb: {Nat.is_lt(Jb.J.i(j), Nt.Nat.half(Jb.J.n(j))) == b : Bool},
  +t: Bool, +z: Nt.Wd, +ep: Nt.Exp, +eo: Nt.Exp, other: Tk.Part(Jb.J.h(j), eo, At1(j, t, z), Tk.Side(Not(b), a, c)), part: Later(x, j, t, z, ep, Tk.Side(b, a, c)), +e: Nat, +ee: {Jb.J.e(j) == 1n+e : Nat}, ih: Below(1n+e, x)) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Side.code(b, Lo(t), ep, eo), At1(j, t, z), Jb.J.h(j))):
  (+wo, (+go, ho)) = other
  +h = Jb.J.h(j)
  side.made(x, j, ok, b, a, c, fa, fo, ev, e1, eb, t, z, ep, eo, wo, go, part, e, ee, ih,
    Sh.cell(x, fine, h, Jb.ok.live(x, j, ok), Tup.Step.cell(b), [wo, Jb.J.p(j)], Re.Pair.trees(Re.Tree.of(Tk.Side(Not(b), a, c)), Tup.Path.tree(Jb.J.ps(j))), Rk.all.two(h, Re.Tree.of(Tk.Side(Not(b), a, c)), Tup.Path.tree(Jb.J.ps(j)), wo, Jb.J.p(j), ho, Jb.ok.p(x, j, ok)), By.bool(b, b2 => Hp.Cell.shape(Tup.Step.cell(b2), [wo, Jb.J.p(j)]), ({==}, ({==}, {==})), ({==}, ({==}, {==}))),
      Jb.room.le(h, 2n, Jb.J.room(j), room.any(2n, Jb.J.e(j), Tup.Path.room(Jb.J.ps(j)), pos.of(Jb.J.e(j), e, ee), {==}), Jb.ok.room(x, j, ok))))

# Both halves
# -----------

# the expression of the half b
def Pick.exp(b: Bool, ex: Nt.Exp, ey: Nt.Exp) -> Nt.Exp:
  match b:
    case True{}:
      ex
    case False{}:
      ey

# what the expressions of the halves give, now and after a new cell
def Halves(+x: Ss.Fix, +j: Jb.Job, +ex: Nt.Exp, +ey: Nt.Exp, +a: Fl.Val, +c: Fl.Val) -> Type:
  @+b: Bool -> @+more: List<&2, Nt.Wd> -> @+k: Ss.Here -> Ss.Here.live(x, k) -> Ss.Here.after(2n, Jb.J.h(j), k) -> Tk.Part(k, Pick.exp(b, ex, ey), Con{Jb.J.w(j), more}, Tk.Side(b, a, c))

# the code after the half of n
def push(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +a: Fl.Val, +c: Fl.Val, +good: Ss.T(Re.Val.is_good(W.Node(a, c), Re.Place.value{})), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == True{} : Bool}, +t: Bool, +z: Nt.Wd, +ex: Nt.Exp, +ey: Nt.Exp, one: Halves(x, j, ex, ey, a, c), two: Halves(x, j, ex, ey, a, c), +e: Nat, +ee: {Jb.J.e(j) == 1n+e : Nat}, ih: Below(1n+e, x)) ->
  Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.push(Lo(t), ex, ey), At1(j, t, z), Jb.J.h(j))):
  +h = Jb.J.h(j)
  +m = Nt.Nat.half(Jb.J.n(j))
  +b = Nat.is_lt(Jb.J.i(j), m)
  +ls = At1(j, t, z)
  +l = Lo(t)
  Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), b, Ta.Lt.test(), Rt.L(2n), Rt.L(l), Side.code(True{}, l, ex, ey), Side.code(False{}, l, ey, ex), ls, h, Tn.Wn(Jb.J.i(j)), Tn.Wn(m), Tk.loc(h, 2n, ls, Tn.Wn(Jb.J.i(j)), {\{True: {==}; \{False: {==}; \{}}} : @c2: Bool -> {Nt.Wds.get(At1(j, c2, z), 2n) == Some{Tn.Wn(Jb.J.i(j))} : Maybe<&2, Nt.Wd>}}(t)), Tk.loc(h, l, ls, Tn.Wn(m), at1.n(t, j, z)), Tn.test.lt(Jb.J.i(j), m, Jb.ok.fi(x, j, ok), Tn.fits.half(Jb.J.n(j), Jb.ok.fn(x, j, ok))),
    {\{True: g2 => g2; \{False: g2 => g2; \{}}} : @b2: Bool -> @g2: Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Side.code(b2, l, Pick.exp(b2, ex, ey), Pick.exp(Not(b2), ex, ey)), ls, Jb.J.h(j))) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Sr.Pick(b2, Side.code(True{}, l, ex, ey), Side.code(False{}, l, ey, ex)), ls, Jb.J.h(j)))}(b, side(x, fine, j, ok, b, a, c, Tk.node.fine(b, a, c, good), Tk.node.fine(Not(b), a, c, good), ev, e1, {==}, t, z, Pick.exp(b, ex, ey), Pick.exp(Not(b), ex, ey), {\{True: one(Not(b))([Tn.Wn(Jb.J.n(j)), Tn.Wn(Jb.J.i(j)), Jb.J.u(j), Jb.J.p(j), Tn.Wn(Nt.Nat.half(Jb.J.n(j)))])(Jb.J.h(j))(Jb.ok.live(x, j, ok))(Rk.after.up(2n, Jb.J.h(j), Jb.J.h(j), Sh.after.refl(Jb.J.h(j)))); \{False: one(Not(b))([Tn.Wn(Jb.J.n(j)), Tn.Wn(Jb.J.i(j)), Jb.J.u(j), Jb.J.p(j), z, Tn.Wn(Nt.Nat.half(Jb.J.n(j)))])(Jb.J.h(j))(Jb.ok.live(x, j, ok))(Rk.after.up(2n, Jb.J.h(j), Jb.J.h(j), Sh.after.refl(Jb.J.h(j)))); \{}}} : @t3: Bool -> Tk.Part(Jb.J.h(j), Pick.exp(Not(b), ex, ey), At1(j, t3, z), Tk.Side(Not(b), a, c))}(t), {\{True: +p => +k => +live => +after => two(b)([Tn.Wn(Jb.J.n(j)), Tn.Wn(Jb.J.i(j)), Jb.J.u(j), Jb.J.p(j), Tn.Wn(Nt.Nat.half(Jb.J.n(j))), p])(k)(live)(after); \{False: +p => +k => +live => +after => two(b)([Tn.Wn(Jb.J.n(j)), Tn.Wn(Jb.J.i(j)), Jb.J.u(j), Jb.J.p(j), z, Tn.Wn(Nt.Nat.half(Jb.J.n(j))), p])(k)(live)(after); \{}}} : @t2: Bool -> Later(x, j, t2, z, Pick.exp(b, ex, ey), Tk.Side(b, a, c))}(t), e, ee, ih)))

def write.odd(+j: Jb.Job, +a: Fl.Val, +c: Fl.Val, +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == False{} : Bool}) -> {Jb.J.write(j) == None{} : Maybe<&2, Fl.Val>}:
  +m = Nt.Nat.half(Jb.J.n(j))
  %Equal.sym(Fl.Val, Jb.J.v(j), W.Node(a, c), ev) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}
  %Equal.sym(Bool, Fl.Half.is(Jb.J.n(j), m), False{}, e1) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(Jb.J.i(j), m), Lk.Fst(a, c, Fl.Val.write(a, m, Jb.J.i(j), Jb.J.y(j))), Lk.Snd(a, c, Fl.Val.write(c, m, Nat.sub(Jb.J.i(j), m), Jb.J.y(j))))) == None{} : Maybe<&2, Fl.Val>}
  {==}

def node.in(b: Bool, e: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +a: Fl.Val, +c: Fl.Val, +good: Ss.T(Re.Val.is_good(W.Node(a, c), Re.Place.value{})), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == b : Bool}, +t: Bool, +z: Nt.Wd, +ex: Nt.Exp, +ey: Nt.Exp, one: Halves(x, j, ex, ey, a, c), two: Halves(x, j, ex, ey, a, c), +ee: {Jb.J.e(j) == e : Nat}, ih: Below(e, x)) ->
  Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Sr.Pick(b, Rt.Tree.push(Lo(t), ex, ey), Tu.None.code()), At1(j, t, z), Jb.J.h(j))):
  match b e:
    case False{} _:
      Jb.none(x, j, ok, Jb.J.q(j), At1(j, t, z), write.odd(j, a, c, ev, e1))
    case True{} 0n:
      K.ff(Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.push(Lo(t), ex, ey), At1(j, t, z), Jb.J.h(j))), (%Tu.fits.zero(Jb.J.n(j), (%ee : {N.fits(_, Jb.J.n(j)) == b : Bool}; Jb.ok.fe(x, j, ok))) : {Fl.Half.is(_, Nt.Nat.half(_)) == b : Bool}; e1))
    case True{} 1n+(+p):
      push(x, fine, j, ok, a, c, good, ev, e1, t, z, ex, ey, one, two, p, ee, ih)

# an array of the two halves a and c
def node(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +a: Fl.Val, +c: Fl.Val, +good: Ss.T(Re.Val.is_good(W.Node(a, c), Re.Place.value{})), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +t: Bool, +z: Nt.Wd, +ex: Nt.Exp, +ey: Nt.Exp, one: Halves(x, j, ex, ey, a, c), two: Halves(x, j, ex, ey, a, c), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Below(e, x)) ->
  Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.half(Rt.L(1n), Lo(t), Rt.Tree.push(Lo(t), ex, ey)), At(j, t, z), Jb.J.h(j))):
  +n = Jb.J.n(j)
  +h = Jb.J.h(j)
  Tu.half(r => Jb.Want(x, j, r), x, Jb.J.q(j), n, Jb.ok.fn(x, j, ok), Lo(t), At(j, t, z), h, Rt.Tree.push(Lo(t), ex, ey), Tk.loc(h, 1n, At(j, t, z), Tn.Wn(n), at0.n(t, j, z)), By.bool(t, c2 => {Nt.Wds.get(At1(j, c2, z), 1n) == Some{Tn.Wn(Jb.J.n(j))} : Maybe<&2, Nt.Wd>}, {==}, {==}), at1.n(t, j, z),
    node.in(Fl.Half.is(n, Nt.Nat.half(n)), e, x, fine, j, ok, a, c, good, ev, {==}, t, z, ex, ey, one, two, ee, ih))

# The halves of a cell, and of a flat array
# -----------------------------------------

def cell.halves(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +a: Fl.Val, +c: Fl.Val, +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +deep: Tv.Deep(Jb.J.w(j)), b: Bool, +more: List<&2, Nt.Wd>, +k: Ss.Here, +live: Ss.Here.live(x, k), +after: Ss.Here.after(2n, Jb.J.h(j), k)) -> Tk.Part(k, Pick.exp(b, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Exp.load{Rt.L(0n), 1n}), Con{Jb.J.w(j), more}, Tk.Side(b, a, c)):
  match b:
    case True{}:
      Tk.node.part(b, x, fine, k, live, a, c, Jb.J.w(j), deep, (%ev : Ss.Here.holds(k, Re.Tree.of(_), Jb.J.w(j)); Sh.keep(2n, Jb.J.h(j), k, after, Re.Tree.of(Jb.J.v(j)), Jb.J.w(j), Jb.ok.v(x, j, ok))), Rt.L(0n), Con{Jb.J.w(j), more}, Tk.loc(k, 0n, Con{Jb.J.w(j), more}, Jb.J.w(j), {==}))
    case False{}:
      Tk.node.part(b, x, fine, k, live, a, c, Jb.J.w(j), deep, (%ev : Ss.Here.holds(k, Re.Tree.of(_), Jb.J.w(j)); Sh.keep(2n, Jb.J.h(j), k, after, Re.Tree.of(Jb.J.v(j)), Jb.J.w(j), Jb.ok.v(x, j, ok))), Rt.L(0n), Con{Jb.J.w(j), more}, Tk.loc(k, 0n, Con{Jb.J.w(j), more}, Jb.J.w(j), {==}))

def flat.halves(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +a: Fl.Val, +c: Fl.Val, +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +p: Nat, +s: Nat, +n: Nat, +uw: Bool, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, n, uw} : Nt.Wd}, +b: Bool, +more: List<&2, Nt.Wd>, +k: Ss.Here, +live: Ss.Here.live(x, k), +after: Ss.Here.after(2n, Jb.J.h(j), k)) -> Tk.Part(k, Pick.exp(b, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n))), Con{Jb.J.w(j), more}, Tk.Side(b, a, c)):
  +w1 = {Nt.Wd.arr{p, s, n, uw} : Nt.Wd}
  %Equal.sym(Nt.Wd, Jb.J.w(j), w1, ew) : Tk.Part(k, Pick.exp(b, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n))), Con{_, more}, Tk.Side(b, a, c))
  {\{Tuple: +y => \{Tuple: g => holds => (y, ({\{True: \{Ss.Here: _ => _ => _ => _ => _ => g2 => g2; \{}}; \{False: \{Ss.Here: _ => _ => _ => _ => _ => g2 => g2; \{}}; \{}}} : @b2: Bool -> @k2: Ss.Here -> @g2: Tk.Exp.is(k2, Sl.Exp.half(0n, b2), Con{Nt.Wd.arr{p, s, n, uw}, more}, y) -> Tk.Exp.is(k2, Pick.exp(b2, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n))), Con{Nt.Wd.arr{p, s, n, uw}, more}, y)}(b, k, g), holds)); \{}}; \{}} : @part2: Tk.Part(k, Sl.Exp.half(0n, b), Con{Nt.Wd.arr{p, s, n, uw}, more}, Tk.Side(b, a, c)) -> Tk.Part(k, Pick.exp(b, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n))), Con{Nt.Wd.arr{p, s, n, uw}, more}, Tk.Side(b, a, c))}(Tk.node.half(b, x, fine, k, live, a, c, w1, (%ew : Ss.Here.holds(k, Re.Tree.of(W.Node(a, c)), _); %ev : Ss.Here.holds(k, Re.Tree.of(_), Jb.J.w(j)); Sh.keep(2n, Jb.J.h(j), k, after, Re.Tree.of(Jb.J.v(j)), Jb.J.w(j), Jb.ok.v(x, j, ok))), 0n, Con{w1, more}, {==}))

# A flat array that splits
# ------------------------

def pos.one(e: Nat, +n: Nat, +f: {N.fits(e, n) == True{} : Bool}, +en: {n == 1n : Nat}) -> Gc.Le(1n, e):
  match e:
    case 0n:
      K.ff(Gc.Le(1n, 0n), (%Equal.sym(Nat, 1n, 0n, (%en : {_ == 0n : Nat}; Tu.fits.zero(n, f))) : {Nat.is_eq(_, 0n) == True{} : Bool}; {==}))
    case 1n+(+p):
      pos.of(1n+p, p, {==})

def leaf.at(t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +z: Nt.Wd, +pos: Gc.Le(1n, Jb.J.e(j)), +e: {Jb.J.write(j) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.leaf(Lo(t)), At(j, t, z), Jb.J.h(j))):
  match t:
    case True{}:
      leaf(x, fine, j, ok, 5n, Jb.Args(j), {==}, _ => {==}, _ => {==}, pos, e)
    case False{}:
      leaf(x, fine, j, ok, 6n, Nt.Wds.snoc(Jb.Args(j), z), {==}, _ => {==}, _ => {==}, pos, e)

def Split.code(+l: Nat) -> Nt.Ins:
  Rt.Tree.half(Rt.L(1n), l, Rt.Tree.push(l, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n))))

def split.put(t: W.Tr, +ist: Ss.T(W.Tr.is(0n, t)), +i: Nat, +y: Fl.Val, +lt: Tn.Lt(i, 1n)) -> {Fl.Val.write(W.Tr.val(t), 1n, i, y) == Some{W.Leaf(y)} : Maybe<&2, Fl.Val>}:
  match t:
    case W.Tr.leaf{+e}:
      Lk.put.leaf.hit(e, i, y, lt)
    case W.Tr.node{_, _}:
      K.ff({Fl.Val.write(W.Tr.val(t), 1n, i, y) == Some{W.Leaf(y)} : Maybe<&2, Fl.Val>}, ist)

def split.good(+v: Fl.Val, +w: Fl.Val, f: Tk.Fine(v), +e: {v == w : Fl.Val}) -> Ss.T(Re.Val.is_good(w, Re.Place.value{})):
  (_, good) = f
  %e : Ss.T(Re.Val.is_good(_, Re.Place.value{}))
  good

def split(k: Nat, +t: W.Tr, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +ist: Ss.T(W.Tr.is(k, t)), +ea: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +p: Nat, +s: Nat, +n: Nat, +uw: Bool, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, n, uw} : Nt.Wd}, +en: {Jb.J.n(j) == W.Size(k) : Nat}, +lt: Tn.Lt(Jb.J.i(j), W.Size(k)), +c: Bool, +z: Nt.Wd, +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Below(e, x)) ->
  Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.split(Lo(c)), At(j, c, z), Jb.J.h(j))):
  match k t:
    case 0n _:
      +l = Lo(c)
      +ls = At(j, c, z)
      +h = Jb.J.h(j)
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Rt.Tree.leaf(l), Split.code(l), ls, h, Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), Tk.loc(h, 1n, ls, Tn.Wn(Jb.J.n(j)), at0.n(c, j, z)), Tk.imm(h, Tn.Wn(1n), ls), Ta.eq.is(Jb.J.n(j), 1n, Jb.ok.fn(x, j, ok), {==}, True{}, (%Equal.sym(Nat, Jb.J.n(j), 1n, en) : {Nat.is_eq(_, 1n) == True{} : Bool}; {==})),
        leaf.at(c, x, fine, j, ok, z, pos.one(Jb.J.e(j), Jb.J.n(j), Jb.ok.fe(x, j, ok), en), (%Equal.sym(Fl.Val, Jb.J.v(j), W.Tr.val(t), ea) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}; %Equal.sym(Nat, Jb.J.n(j), 1n, en) : {Fl.Val.write(W.Tr.val(t), _, Jb.J.i(j), Jb.J.y(j)) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}; split.put(t, ist, Jb.J.i(j), Jb.J.y(j), lt))))
    case 1n+(_) W.Tr.leaf{_}:
      K.ff(Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.split(Lo(c)), At(j, c, z), Jb.J.h(j))), ist)
    case 1n+(+k1) W.Tr.node{+a, +b}:
      +l = Lo(c)
      +ls = At(j, c, z)
      +h = Jb.J.h(j)
      +good = {split.good(Jb.J.v(j), W.Tr.val(t), Jb.ok.fv(x, j, ok), ea) : Ss.T(Re.Val.is_good(W.Node(W.Tr.val(a), W.Tr.val(b)), Re.Place.value{}))}
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Rt.Tree.leaf(l), Split.code(l), ls, h, Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), Tk.loc(h, 1n, ls, Tn.Wn(Jb.J.n(j)), at0.n(c, j, z)), Tk.imm(h, Tn.Wn(1n), ls), Ta.eq.is(Jb.J.n(j), 1n, Jb.ok.fn(x, j, ok), {==}, False{}, (%Equal.sym(Nat, Jb.J.n(j), W.Size(1n+k1), en) : {Nat.is_eq(_, 1n) == False{} : Bool}; By.nat(W.Size(k1), m => {Nat.is_eq(Nat.double(m), 1n) == False{} : Bool}, {==}, _ => {==}))),
        node(x, fine, j, ok, W.Tr.val(a), W.Tr.val(b), good, ea, c, z, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n)),
          d => more => k2 => live => after => flat.halves(x, fine, j, ok, W.Tr.val(a), W.Tr.val(b), ea, p, s, n, uw, ew, d, more, k2, live, after),
          d => more => k2 => live => after => flat.halves(x, fine, j, ok, W.Tr.val(a), W.Tr.val(b), ea, p, s, n, uw, ew, d, more, k2, live, after), e, ee, ih))

# selection: the node of an array
# ===============================
#
# The constructor ANode of two values comes from Rt.node: a cell, or a flat array.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Names/proof.bend as Np
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_node.bend as Nd

# Words
# -----

def ctor.whole(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree) -> Ss.T(Nd.Is.whole(Re.Ctor.tree(n, k, d, xs))):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def held.whole(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, h: Ss.T(Nd.Is.whole(Gc.Tree.leaf{w}))) -> Ss.T(Nd.Is.whole(Re.Held.tree(n, w, t, f, xs))):
  match n:
    case 0n:
      h
    case 1n+_:
      {==}

def list.whole(b: Fl.Val, +x: Gc.Tree, +y: Gc.Tree, h: Ss.T(Nd.Is.whole(x))) -> Ss.T(Nd.Is.whole(Re.List.tree(b, x, y))):
  match b:
    case Fl.Val.nil{}:
      h
    case Fl.Val.con{_, _}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}

# LAW: the tree of a value is no array that a word says
def tree.whole(v: Fl.Val) -> Ss.T(Nd.Is.whole(Re.Tree.of(v))):
  match v:
    case Fl.Val.con{+a, +b}:
      list.whole(b, Re.Tree.of(a), Re.Tree.of(b), tree.whole(a))
    case Fl.Val.ctor{+k, +vs}:
      ctor.whole(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}))
    case Fl.Val.fun{+f, +vs}:
      held.whole(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==})
    case Fl.Val.exp{+f, +vs}:
      held.whole(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==})
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nil{}:
      {==}

# Names
# -----

def Is.of(+t: Sl.Tree, +k: List<&2, Word(8n)>, +n: Nat) -> Data:
  match t:
    case Sl.Tree.leaf{}:
      Gc.And({k == Sl.Name.leaf() : List<&2, Word(8n)>}, {n == 1n : Nat})
    case Sl.Tree.node{}:
      Gc.And({k == Sl.Name.node() : List<&2, Word(8n)>}, {n == 2n : Nat})
    case Sl.Tree.none{}:
      Unit

def of.leaf(b: Bool, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(k, Sl.Name.leaf()) == b : Bool}) -> Is.of(Sl.Tree.if(b, Sl.Tree.leaf{}), k, 1n):
  match b:
    case True{}:
      (Np.name.eq(k, Sl.Name.leaf(), e), {==})
    case False{}:
      Unit{}

def of.node(b: Bool, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(k, Sl.Name.node()) == b : Bool}) -> Is.of(Sl.Tree.if(b, Sl.Tree.node{}), k, 2n):
  match b:
    case True{}:
      (Np.name.eq(k, Sl.Name.node(), e), {==})
    case False{}:
      Unit{}

# what Tree.of says is so
def of(+k: List<&2, Word(8n)>, n: Nat) -> Is.of(Sl.Tree.of(k, n), k, n):
  match n:
    case 0n:
      Unit{}
    case 1n:
      of.leaf(Sd.Name.is_eq(k, Sl.Name.leaf()), k, {==})
    case 2n:
      of.node(Sd.Name.is_eq(k, Sl.Name.node()), k, {==})
    case 3n+_:
      Unit{}

# The node
# --------

def Node.val(+u: Fl.Val, +v: Fl.Val) -> Fl.Val:
  Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}

def two.good(+u: Fl.Val, +v: Fl.Val, t1: Ss.T(Fl.Val.is_term(u)), g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), t2: Ss.T(Fl.Val.is_term(v)), g2: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) ->
  Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})):
  K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(Fl.Val.con{v, Fl.Val.nil{}}, Re.Place.fields{}), K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), t1, g1),
    K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), t2, g2), {==}))

# the tree of the node is that of its value
def node.tree(+u: Fl.Val, +v: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, e: {Nt.Wd.all_data([w, y]) == Fl.Val.is_data.go(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}) : Bool}) -> {Nd.Node.tree(w, y, Re.Tree.of(u), Re.Tree.of(v)) == Re.Tree.of(Node.val(u, v)) : Gc.Tree}:
  Equal.cong(Bool, Gc.Tree, d => Gc.Tree.cell{Nt.Cell.ctor{Sl.Name.node(), 2n}, d, Nd.Node.trees(Re.Tree.of(u), Re.Tree.of(v))}, Nt.Wd.all_data([w, y]), Fl.Val.is_data.go(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), e)

def node.more(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +pt: Sp.Pt, +p: Nat, +v: Fl.Val, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +c: Nt.Ins, a: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Nd.Enough(x), p, Ss.Helper.run(x, p, Sl.Rt.node(), ws, Sp.Pt.h(pt)))) ->
  Sn.Pt.goal(x, 1n+p, d, pt, v, Nt.Ins.call{Sl.Rt.node(), es, c}):
  (r, l) = g
  Sn.ends.more(x, Sn.Code.steps(x), 1n, 1n+p, Sn.Pt.next(pt, d, v), Sn.Pt.run(x, pt, 1n+p, Nt.Ins.call{Sl.Rt.node(), es, c}), Sr.run.call(p, Sl.Rt.node(), es, c, Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), ws, Nt.Res.more{}, a, r), l)

def node.use(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +pt: Sp.Pt, +p: Nat, +room: Nat, +at: Sp.At(x, pt, Nat.add(2n, room)), +z: Gc.Tree, +v: Fl.Val, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +tree: {z == Re.Tree.of(v) : Gc.Tree}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn.Continue(x, 1n+p, d, room), g: Nd.Ends(x, 2n, Sp.Pt.h(pt), z, p, Ss.Helper.run(x, p, Sl.Rt.node(), ws, Sp.Pt.h(pt)))) -> Sn.Pt.goal(x, 1n+p, d, pt, v, Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}):
  match g:
    case Inl{q}:
      node.more(x, 1n+p, d, pt, p, v, es, ws, Sn.Pt.bind(pt, d), a, q)
    case Inr{Tuple{+w, Tuple{+i, Tuple{r, Tuple{live, Tuple{after, holds}}}}}}:
      Sc.call.ret(x, Sn.Code.steps(x), 1n, p, Sn.Pt.next(pt, d, v), Sl.Rt.node(), es, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), ws, w, i, a, r,
        Sa.bind.point(x, 1n+p, d, 2n, room, pt, at, v, i, live, after, w, (%tree : Ss.Here.holds(i, _, w); holds), good, ih))

def node.words(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val, +es: List<&2, Nt.Exp>, +w: Nt.Wd, +y: Nt.Wd,
  a: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{[w, y]} : Maybe<&2, List<&2, Nt.Wd>>}, +one: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), w), +two: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), y), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}):
  match n:
    case 0n:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Sn.Pt.next(pt, d, Node.val(u, v)), Sn.Pt.run(x, pt, 0n, Nt.Ins.call{Sl.Rt.node(), es, Sn.Pt.bind(pt, d)}), {==}, {==})
    case 1n+(+p):
      node.use(x, 1n+p, d, pt, p, room, at, Nd.Node.tree(w, y, Re.Tree.of(u), Re.Tree.of(v)), Node.val(u, v), es, [w, y], a,
        node.tree(u, v, w, y, Sa.all.data(Sp.Pt.h(pt), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, [w, y], good, Nd.both(Sp.Pt.h(pt), w, y, Re.Tree.of(u), Re.Tree.of(v), one, two))), good, ih,
        Nd.node(x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(2n, room), pt, at), Sa.at.room(x, 2n, room, pt, at, {==}), w, y, Re.Tree.of(u), Re.Tree.of(v), tree.whole(u), tree.whole(v), one, two, p))

# LAW: the call of Rt.node is the operation
def node(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val,
  w1: Sn.Atom.word(pt, a, u), w2: Sn.Atom.word(pt, b, v), +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match w1 w2:
    case Tuple{Tuple{+w, Tuple{g1, +h1}}, +o1} Tuple{Tuple{+y, Tuple{g2, +h2}}, +o2}:
      node.words(n, x, fine, d, room, pt, at, u, v, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], w, y, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), w, [y], g1, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), y, g2)), h1, h2, two.good(u, v, t1, o1, t2, o2), ih)

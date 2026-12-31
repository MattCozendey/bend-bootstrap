# The link after a block
# ======================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./rest.bend as Re
import ./stops.bend as St
import ./blocks.bend as Bl
import ./release_run.bend as Rn
import ./rows.bend as R
import ./wake.bend as Wa
import ./look.bend as Lo
import ./build.bend as Nb
import ./relabel.bend as Rb
import ./relabel_tabs.bend as Rv
import ./owing.bend as Ow
import ./going.bend as Go
import ./bond.bend as Bd
import ./kids_read.bend as Kr
import ./keys_moved.bend as Ky
import ./new_block.bend as Nk
import ./row_cut.bend as Rc0
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The users are counted
# ---------------------

def settle.end(+l: L.Link, +a: L.Link, +c: L.Link, +e: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), x: Go.Near(l, a), y: Go.Near(a, c), z: K.P2(Go.Going(e, d, g, h, Nil{}, Nil{}), Go.Near(c, e))) -> K.P2(St.Fine(e, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Go.Near(l, e)):
  match z:
    case Tuple{f, n}:
      Tuple{Go.shut(e, d, g, h, f), Go.near.then(l, a, e, x, Go.near.then(a, c, e, y, n))}

def settle(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +ks: L.Us(), +m: Maybe<&2, U32>, +hk: Rv.Nodes(l, ks), +hn: So(I.l.node(l, n)), f: Go.Going(l, d, g, h, Con{n, ks}, Ow.olds(m))) -> K.P2(St.Fine(L.Link.lose_maybe(L.Link.use(L.Link.use_all(ks, l), n), m), Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Go.Near(l, L.Link.lose_maybe(L.Link.use(L.Link.use_all(ks, l), n), m))):
  +a = {Go.use_all(ks, l, d, g, h, [n], Ow.olds(m), hk, Nk.swap(l, d, g, h, n, ks, Ow.olds(m), f)) : K.P2(Go.Going(L.Link.use_all(ks, l), d, g, h, [n], Ow.olds(m)), Go.Near(l, L.Link.use_all(ks, l)))}
  +na = {Go.snd(Go.Going(L.Link.use_all(ks, l), d, g, h, [n], Ow.olds(m)), Go.Near(l, L.Link.use_all(ks, l)), a) : Go.Near(l, L.Link.use_all(ks, l))}
  +c = {Go.use(L.Link.use_all(ks, l), d, g, h, n, Nil{}, Ow.olds(m), (%Equal.sym(Bool, I.l.node(L.Link.use_all(ks, l), n), I.l.node(l, n), Ev.out(i => {I.l.node(L.Link.use_all(ks, l), i) == I.l.node(l, i) : Bool}, Go.near.nodes(l, L.Link.use_all(ks, l), na), n)) : So(_); hn), Go.fst(Go.Going(L.Link.use_all(ks, l), d, g, h, [n], Ow.olds(m)), Go.Near(l, L.Link.use_all(ks, l)), a)) : K.P2(Go.Going(L.Link.use(L.Link.use_all(ks, l), n), d, g, h, Nil{}, Ow.olds(m)), Go.Near(L.Link.use_all(ks, l), L.Link.use(L.Link.use_all(ks, l), n)))}
  settle.end(l, L.Link.use_all(ks, l), L.Link.use(L.Link.use_all(ks, l), n), L.Link.lose_maybe(L.Link.use(L.Link.use_all(ks, l), n), m), d, g, h, na, Go.snd(Go.Going(L.Link.use(L.Link.use_all(ks, l), n), d, g, h, Nil{}, Ow.olds(m)), Go.Near(L.Link.use_all(ks, l), L.Link.use(L.Link.use_all(ks, l), n)), c), Go.lose_maybe(m, L.Link.use(L.Link.use_all(ks, l), n), d, g, h, Nil{}, Go.fst(Go.Going(L.Link.use(L.Link.use_all(ks, l), n), d, g, h, Nil{}, Ow.olds(m)), Go.Near(L.Link.use_all(ks, l), L.Link.use(L.Link.use_all(ks, l), n)), c)))

# The nodes with the new one
# --------------------------

type No is Data:
  No{l: L.Link, n: U32, y: L.Shape, ks: L.Us()}

def no.know(q: No) -> Data:
  match q:
    case No{+l, _, _, +ks}:
      Rv.Nodes(l, ks)

def no.goal(q: No, +j: U32) -> Data:
  match q:
    case No{+l, +n, +y, +ks}:
      So(Tt.so(I.has(ks, j), I.l.node(Nb.noded(l, n, y), j)))

def pick.true(b: Bool, -a: Bool, h: So(a)) -> So(Tt.pick(b, True{}, a)):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def no.each(+q: No, +h: no.know(q), +j: U32) -> no.goal(q, j):
  match q:
    case No{+l, +n, +y, +ks}:
      %Equal.sym(Bool, I.l.node(Nb.noded(l, n, y), j), Tt.pick(U32.is_eq(n, j), True{}, I.l.node(l, j)), Nb.noded.node(l, n, y, j)) : So(Tt.so(I.has(ks, j), _))
      Rb.so.map(I.has(ks, j), I.l.node(l, j), Tt.pick(U32.is_eq(n, j), True{}, I.l.node(l, j)), Ev.out(i => So(Tt.so(I.has(ks, i), I.l.node(l, i))), h, j), _ => i => pick.true(U32.is_eq(n, j), I.l.node(l, j), i))

def nodes(+l: L.Link, +n: U32, +y: L.Shape, +ks: L.Us(), +h: Rv.Nodes(l, ks)) -> Rv.Nodes(Nb.noded(l, n, y), ks):
  Ev.in(~No, ~no.know, ~no.goal, ~no.each, No{l, n, y, ks}, h)

def node.new(+l: L.Link, +n: U32, +y: L.Shape) -> So(I.l.node(Nb.noded(l, n, y), n)):
  %Equal.sym(Bool, I.l.node(Nb.noded(l, n, y), n), Tt.pick(U32.is_eq(n, n), True{}, I.l.node(l, n)), Nb.noded.node(l, n, y, n)) : So(_)
  %Equal.sym(Bool, U32.is_eq(n, n), True{}, At.eq.refl(n)) : So(Tt.pick(_, True{}, I.l.node(l, n)))
  {==}

def rk.goal(q: Rb.All, +c: U32) -> Data:
  match q:
    case Rb.All{+l, _, _, +g, _, _}:
      Rb.On(I.c.has(l, c), {I.rank(g, c) == I.rank(g, c) : Nat})

def rk.each(+q: Rb.All, +h: Unit, +c: U32) -> rk.goal(q, c):
  match q:
    case Rb.All{+l, _, _, +g, _, _}:
      Nk.on.intro(I.c.has(l, c), {I.rank(g, c) == I.rank(g, c) : Nat}, {==})

def ranks.same(+l: L.Link, +g: I.Ranks()) -> Rb.Ranks(l, g, g):
  Ev.in(~Rb.All, ~q => Unit, ~rk.goal, ~rk.each, Rb.All{l, Tr.Tree.none{}, Tr.Tree.none{}, g, g, I.X.none()}, Unit{})

# The link
# --------


# the link after the block, when the side of w is s
def after(+l: L.Link, +w: L.Who, +k: U32, +ks: L.Us(), +n: U32, +size: Nat, +s: L.Side) -> L.Link:
  L.Link.lose_maybe(L.Link.use(L.Link.use_all(ks, L.Link.set(Nb.noded(l, n, L.Shape{ks, size, 0n}), w, L.Side.key(s, k, n))), n), Tr.Tree.get(~U32, L.Side.keys(s), k))

def Mean.d(e: Bl.Mean) -> I.Items():
  match e:
    case Bl.Mean{d, _, _, _}:
      d

def Said(+l: L.Link, +m: L.Link, +e: Bl.Mean, +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, -t: L.Dict(U32)) -> Data:
  K.P2(St.Fine(m, Wa.plain(Mean.d(e), g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), K.P2(Bl.Blocks(m, e), Ky.Moved(l, m, Mean.d(e), w, t)))

def old(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -h: I.Ranks(), f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)) -> W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)):
  match f:
    case Tuple{a, _}:
      a

def shape.none(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)) -> {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}:
  Ow.fresh(Re.seen(l), Re.users(l, n), Re.Held{h, Nil{}}, n, hh, Ev.out(i => Re.Node.of(Re.seen(l), Re.users(l, i), Re.Held{h, Nil{}}, i), Go.nodes(l, d, g, h, f), n))

def children(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u)) -> Kr.Kids(l, d, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), vs):
  Kr.kids(kids, l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old(l, d, g, h, f), w, Kr.said(w, u), Kr.reads(w, l, d, u, tb), vs, hv)

def good(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u)) -> Kr.Good(l, d, L.Us.map(kids, L.Side.keys(L.Link.side(l, w)))):
  Go.snd({Bl.vals(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), d) == Some{vs} : Maybe<&2, Bl.Vals()>}, Kr.Good(l, d, L.Us.map(kids, L.Side.keys(L.Link.side(l, w)))), children(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb))

def items(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u)) -> Rb.Items(l, d, Tr.Tree.add(~Bo.Item, d, n, x)):
  Nk.items(l, d, n, x, shape.none(l, d, g, h, n, hh, f))

def goods(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u)) -> Ev.Every(j => So(Tt.so(I.has(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), j), I.l.node(l, j) && I.d.value(Tr.Tree.add(~Bo.Item, d, n, x), j)))):
  Ev.in(~Nk.Gd, ~Nk.gd.know, ~Nk.gd.goal, ~Nk.gd.each, Nk.Gd{l, d, Tr.Tree.add(~Bo.Item, d, n, x), L.Us.map(kids, L.Side.keys(L.Link.side(l, w)))}, Tuple{items(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb), good(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb)})

def kid.nodes(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u)) -> Rv.Nodes(l, L.Us.map(kids, L.Side.keys(L.Link.side(l, w)))):
  Ev.in(~Nk.Gd, ~Nk.gd.know, ~Nk.gd.nodes, ~Nk.gd.nodes.each, Nk.Gd{l, d, Tr.Tree.add(~Bo.Item, d, n, x), L.Us.map(kids, L.Side.keys(L.Link.side(l, w)))}, Tuple{items(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb), good(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb)})

def item.new(+d: I.Items(), +n: U32, +x: Bo.Item) -> So(I.d.item(Tr.Tree.add(~Bo.Item, d, n, x), n)):
  %Equal.sym(Maybe<&2, Bo.Item>, Tr.Tree.get(~Bo.Item, Tr.Tree.add(~Bo.Item, d, n, x), n), Some{x}, Nk.got.new(~Bo.Item, d, n, x)) : So(Maybe.is_some(&2, Bo.Item, _))
  {==}

def fine2(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u)) -> St.Fine(l, Wa.plain(Tr.Tree.add(~Bo.Item, d, n, x), g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n):
  Bd.re.fine(l, d, Tr.Tree.add(~Bo.Item, d, n, x), g, g, h, items(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb), ranks.same(l, g), f)

def alive(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u), +aw: R.Awake(l, w)) -> So(Bool.not(I.s.dead(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w))):
  Rc0.dead.no(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Ky.hush.idle(l, Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, Go.with.hush(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n})), aw))

def going(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u), +k: U32, +aw: R.Awake(l, w)) -> Go.Going(L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), Tr.Tree.add(~Bo.Item, d, n, x), g, Tr.Tree.add(~Nat, h, n, size), Con{n, L.Us.map(kids, L.Side.keys(L.Link.side(l, w)))}, Ow.olds(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k))):
  Go.key(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), Tr.Tree.add(~Bo.Item, d, n, x), g, Tr.Tree.add(~Nat, h, n, size), w, k, n, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), alive(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb, aw), node.new(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), Go.node(l, Tr.Tree.add(~Bo.Item, d, n, x), g, h, n, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, hh, goods(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb), item.new(d, n, x), fine2(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb)))

def set.nodes(+l: L.Link, +w: L.Who, +s: L.Side) -> Lo.Same.nodes(l, L.Link.set(l, w, s)):
  Rn.nodes.eq(l, L.Link.set(l, w, s), At.set.shapes(l, w, s))

def settled(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u), +k: U32, +aw: R.Awake(l, w)) -> K.P2(St.Fine(after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), Wa.plain(Tr.Tree.add(~Bo.Item, d, n, x), g, Re.Held{Tr.Tree.add(~Nat, h, n, size), Nil{}}), Nil{}, 0n, 0n), Go.Near(L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)))):
  +sn = {set.nodes(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))) : Lo.Same.nodes(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))))}
  settle(L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), Tr.Tree.add(~Bo.Item, d, n, x), g, Tr.Tree.add(~Nat, h, n, size), n, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k), Go.nodes.to(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), sn, nodes(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), kid.nodes(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb))),
    (%Equal.sym(Bool, I.l.node(L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), n), I.l.node(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), n), Ev.out(i => {I.l.node(L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), i) == I.l.node(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), i) : Bool}, sn, n)) : So(_); node.new(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n})), going(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb, k, aw))

# The meaning
# -----------

def new.says(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +ns: Bo.Names, +bs: T.Bytes(), +hx: {Bo.Body.is(ns, vs, bs) == Some{x} : Maybe<&2, Bo.Item>}) -> {Bl.says(ns, Bl.vals(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), Tr.Tree.add(~Bo.Item, d, n, x)), Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), n)) == I.item(Tr.Tree.add(~Bo.Item, d, n, x), n) : Maybe<&2, Bo.Item>}:
  %Equal.sym(Maybe<&2, Bl.Vals()>, Bl.vals(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), Tr.Tree.add(~Bo.Item, d, n, x)), Some{vs}, Equal.trans(Maybe<&2, Bl.Vals()>, Bl.vals(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), Tr.Tree.add(~Bo.Item, d, n, x)), Bl.vals(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), d), Some{vs}, Rv.vals(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), l, d, Tr.Tree.add(~Bo.Item, d, n, x), items(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb), kid.nodes(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb)), Go.fst({Bl.vals(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), d) == Some{vs} : Maybe<&2, Bl.Vals()>}, Kr.Good(l, d, L.Us.map(kids, L.Side.keys(L.Link.side(l, w)))), children(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb)))) : {Bl.says(ns, _, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), n)) == I.item(Tr.Tree.add(~Bo.Item, d, n, x), n) : Maybe<&2, Bo.Item>}
  %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), n), Some{bs}, Nk.got.new(~T.Bytes(), b, n, bs)) : {Bl.says(ns, Some{vs}, _) == I.item(Tr.Tree.add(~Bo.Item, d, n, x), n) : Maybe<&2, Bo.Item>}
  %Equal.sym(Maybe<&2, Bo.Item>, I.item(Tr.Tree.add(~Bo.Item, d, n, x), n), Some{x}, Nk.got.new(~Bo.Item, d, n, x)) : {Bl.says(ns, Some{vs}, Some{bs}) == _ : Maybe<&2, Bo.Item>}
  hx

def blocks(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +ns: Bo.Names, +bs: T.Bytes(), +hx: {Bo.Body.is(ns, vs, bs) == Some{x} : Maybe<&2, Bo.Item>}, +hb: Bl.Blocks(l, Bl.Mean{d, b, o, ns})) -> Bl.Blocks(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), Bl.Mean{Tr.Tree.add(~Bo.Item, d, n, x), Tr.Tree.add(~T.Bytes(), b, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), o)), ns}):
  +hs = {shape.none(l, d, g, h, n, hh, f) : {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}}
  Nk.blocks(l, Bl.Mean{Tr.Tree.add(~Bo.Item, d, n, x), Tr.Tree.add(~T.Bytes(), b, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), o)), ns}, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}, Rv.blocks(l, d, Tr.Tree.add(~Bo.Item, d, n, x), g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, b, Tr.Tree.add(~T.Bytes(), b, n, bs), o, Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), o)), ns, old(l, d, g, h, f), items(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb), Nk.bodies(l, b, n, bs, hs), Nk.olds(l, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), o), hs), hb),
    Tuple{new.says(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb, b, o, ns, bs, hx), Ev.in(~Nk.Hi, ~Nk.hi.know, ~Nk.hi.goal, ~Nk.hi.each, Nk.Hi{l, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), o, n}, Tuple{hs, kid.nodes(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb)})})

# All of it
# ---------

def said.at(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +ns: Bo.Names, +bs: T.Bytes(), +hx: {Bo.Body.is(ns, vs, bs) == Some{x} : Maybe<&2, Bo.Item>}, +k: U32, +aw: R.Awake(l, w), +hb: Bl.Blocks(l, Bl.Mean{d, b, o, ns})) -> Said(l, after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), Bl.Mean{Tr.Tree.add(~Bo.Item, d, n, x), Tr.Tree.add(~T.Bytes(), b, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), o)), ns}, g, Tr.Tree.add(~Nat, h, n, size), w, Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n)):
  +st = {settled(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb, k, aw) : K.P2(St.Fine(after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), Wa.plain(Tr.Tree.add(~Bo.Item, d, n, x), g, Re.Held{Tr.Tree.add(~Nat, h, n, size), Nil{}}), Nil{}, 0n, 0n), Go.Near(L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w))))}
  +nr = {Go.snd(St.Fine(after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), Wa.plain(Tr.Tree.add(~Bo.Item, d, n, x), g, Re.Held{Tr.Tree.add(~Nat, h, n, size), Nil{}}), Nil{}, 0n, 0n), Go.Near(L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w))), st) : Go.Near(L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)))}
  Tuple{Go.fst(St.Fine(after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), Wa.plain(Tr.Tree.add(~Bo.Item, d, n, x), g, Re.Held{Tr.Tree.add(~Nat, h, n, size), Nil{}}), Nil{}, 0n, 0n), Go.Near(L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w))), st), Tuple{Bl.fewer(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), Bl.Mean{Tr.Tree.add(~Bo.Item, d, n, x), Tr.Tree.add(~T.Bytes(), b, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), o)), ns}, Rn.fewer.then(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), Rn.fewer.eq(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), At.set.shapes(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n)))), Ky.near.fewer(L.Link.set(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w, L.Side.with_keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n))), after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), nr)), blocks(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb, b, o, ns, bs, hx, hb)),
    Ky.moved(l, Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), Tr.Tree.add(~Bo.Item, d, n, x), w, Tr.Tree.add(~U32, L.Side.keys(L.Link.side(Nb.noded(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}), w)), k, n), Go.with.hush(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n})), Go.with.left(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n})), nr, aw)}}

# LAW: the link after a block
def said(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: L.Us(), +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : Maybe<&2, Bl.Vals()>}, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), +tb: Bd.Tabs(l, d, w, u), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +ns: Bo.Names, +bs: T.Bytes(), +hx: {Bo.Body.is(ns, vs, bs) == Some{x} : Maybe<&2, Bo.Item>}, +k: U32, +aw: R.Awake(l, w), +hb: Bl.Blocks(l, Bl.Mean{d, b, o, ns})) -> Said(l, L.Link.block(l, w, Ro.Slice{k, kids, L.Body{n, size}}), Bl.Mean{Tr.Tree.add(~Bo.Item, d, n, x), Tr.Tree.add(~T.Bytes(), b, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), o)), ns}, g, Tr.Tree.add(~Nat, h, n, size), w, Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n)):
  %Nb.noded.side(l, n, L.Shape{L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), size, 0n}, w) : Said(l, after(l, w, k, L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), n, size, _), Bl.Mean{Tr.Tree.add(~Bo.Item, d, n, x), Tr.Tree.add(~T.Bytes(), b, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, w))), o)), ns}, g, Tr.Tree.add(~Nat, h, n, size), w, Tr.Tree.add(~U32, L.Side.keys(_), k, n))
  said.at(l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb, b, o, ns, bs, hx, k, aw, hb)

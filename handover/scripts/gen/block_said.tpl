# The link after a block
# ======================

IMPORTS
#def SH = Maybe<&2, L.Shape>
#def US = L.Us()
#def BY = L.Dict(T.Bytes())
#def VS = Maybe<&2, Bl.Vals()>
#def XN = I.X{«NX», None{}, I.Due{None{}, None{}}}
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The users are counted
# ---------------------

#def UA = L.Link.use_all(ks, l)
#def UN = L.Link.use(«UA», n)
#def UL = L.Link.lose_maybe(«UN», m)
#def FN = St.Fine(«UL», Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)
def settle.end(+l: L.Link, +a: L.Link, +c: L.Link, +e: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), x: Go.Near(l, a), y: Go.Near(a, c), z: K.P2(Go.Going(e, d, g, h, Nil{}, Nil{}), Go.Near(c, e))) -> K.P2(St.Fine(e, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Go.Near(l, e)):
  match z:
    case Tuple{f, n}:
      Tuple{Go.shut(e, d, g, h, f), Go.near.then(l, a, e, x, Go.near.then(a, c, e, y, n))}

def settle(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +ks: «US», +m: «MU», +hk: Rv.Nodes(l, ks), +hn: So(I.l.node(l, n)), f: Go.Going(l, d, g, h, Con{n, ks}, Ow.olds(m))) -> K.P2(«FN», Go.Near(l, «UL»)):
  +a = {Go.use_all(ks, l, d, g, h, [n], Ow.olds(m), hk, Nk.swap(l, d, g, h, n, ks, Ow.olds(m), f)) : K.P2(Go.Going(«UA», d, g, h, [n], Ow.olds(m)), Go.Near(l, «UA»))}
  +na = {Go.snd(Go.Going(«UA», d, g, h, [n], Ow.olds(m)), Go.Near(l, «UA»), a) : Go.Near(l, «UA»)}
  +c = {Go.use(«UA», d, g, h, n, Nil{}, Ow.olds(m), (%Equal.sym(Bool, I.l.node(«UA», n), I.l.node(l, n), Ev.out(i => {I.l.node(«UA», i) == I.l.node(l, i) : Bool}, Go.near.nodes(l, «UA», na), n)) : So(_); hn), Go.fst(Go.Going(«UA», d, g, h, [n], Ow.olds(m)), Go.Near(l, «UA»), a)) : K.P2(Go.Going(«UN», d, g, h, Nil{}, Ow.olds(m)), Go.Near(«UA», «UN»))}
  settle.end(l, «UA», «UN», «UL», d, g, h, na, Go.snd(Go.Going(«UN», d, g, h, Nil{}, Ow.olds(m)), Go.Near(«UA», «UN»), c), Go.lose_maybe(m, «UN», d, g, h, Nil{}, Go.fst(Go.Going(«UN», d, g, h, Nil{}, Ow.olds(m)), Go.Near(«UA», «UN»), c)))

# The nodes with the new one
# --------------------------

type No is Data:
  No{l: L.Link, n: U32, y: L.Shape, ks: «US»}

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

def nodes(+l: L.Link, +n: U32, +y: L.Shape, +ks: «US», +h: Rv.Nodes(l, ks)) -> Rv.Nodes(Nb.noded(l, n, y), ks):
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

#def KT = L.Side.keys(L.Link.side(l, w))
#def KS = L.Us.map(kids, «KT»)
#def D2 = Tr.Tree.add(~Bo.Item, d, n, x)
#def H2 = Tr.Tree.add(~Nat, h, n, size)
#def B2 = Tr.Tree.add(~T.Bytes(), b, n, bs)
#def O2 = Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(«KS», o))
#def SY = L.Shape{«KS», size, 0n}
#def L1 = Nb.noded(l, n, «SY»)
#def S1 = L.Link.side(«L1», w)
#def T1 = Tr.Tree.add(~U32, L.Side.keys(«S1»), k, n)
#def K1 = L.Link.set(«L1», w, L.Side.with_keys(«S1», «T1»))
#def G1 = Tr.Tree.get(~U32, L.Side.keys(«S1»), k)
#def FL = St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)
#def M2 = Bl.Mean{«D2», «B2», «O2», ns}

# the link after the block, when the side of w is s
def after(+l: L.Link, +w: L.Who, +k: U32, +ks: «US», +n: U32, +size: Nat, +s: L.Side) -> L.Link:
  L.Link.lose_maybe(L.Link.use(L.Link.use_all(ks, L.Link.set(Nb.noded(l, n, L.Shape{ks, size, 0n}), w, L.Side.key(s, k, n))), n), Tr.Tree.get(~U32, L.Side.keys(s), k))

def Mean.d(e: Bl.Mean) -> I.Items():
  match e:
    case Bl.Mean{d, _, _, _}:
      d

def Said(+l: L.Link, +m: L.Link, +e: Bl.Mean, +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, -t: L.Dict(U32)) -> Data:
  K.P2(St.Fine(m, Wa.plain(Mean.d(e), g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), K.P2(Bl.Blocks(m, e), Ky.Moved(l, m, Mean.d(e), w, t)))

#def CTX = +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +kids: «US», +n: U32, +size: Nat, +x: Bo.Item, +vs: Bl.Vals(), +u: Ro.Talk, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(Kr.said(w, u), kids) == Some{vs} : «VS»}, +f: «FL», +tb: Bd.Tabs(l, d, w, u)
#def CTV = l, d, g, h, w, kids, n, size, x, vs, u, hh, hv, f, tb
def old(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -h: I.Ranks(), f: «FL») -> W.Spots(y => I.Local(l, d, g, «XN», y)):
  match f:
    case Tuple{a, _}:
      a

def shape.none(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +f: «FL») -> {I.shape(l, n) == None{} : «SH»}:
  Ow.fresh(Re.seen(l), Re.users(l, n), Re.Held{h, Nil{}}, n, hh, Ev.out(i => Re.Node.of(Re.seen(l), Re.users(l, i), Re.Held{h, Nil{}}, i), Go.nodes(l, d, g, h, f), n))

def children(«CTX») -> Kr.Kids(l, d, «KS», vs):
  Kr.kids(kids, l, d, g, «XN», old(l, d, g, h, f), w, Kr.said(w, u), Kr.reads(w, l, d, u, tb), vs, hv)

def good(«CTX») -> Kr.Good(l, d, «KS»):
  Go.snd({Bl.vals(«KS», d) == Some{vs} : «VS»}, Kr.Good(l, d, «KS»), children(«CTV»))

def items(«CTX») -> Rb.Items(l, d, «D2»):
  Nk.items(l, d, n, x, shape.none(l, d, g, h, n, hh, f))

def goods(«CTX») -> Ev.Every(j => So(Tt.so(I.has(«KS», j), I.l.node(l, j) && I.d.value(«D2», j)))):
  Ev.in(~Nk.Gd, ~Nk.gd.know, ~Nk.gd.goal, ~Nk.gd.each, Nk.Gd{l, d, «D2», «KS»}, Tuple{items(«CTV»), good(«CTV»)})

def kid.nodes(«CTX») -> Rv.Nodes(l, «KS»):
  Ev.in(~Nk.Gd, ~Nk.gd.know, ~Nk.gd.nodes, ~Nk.gd.nodes.each, Nk.Gd{l, d, «D2», «KS»}, Tuple{items(«CTV»), good(«CTV»)})

def item.new(+d: I.Items(), +n: U32, +x: Bo.Item) -> So(I.d.item(«D2», n)):
  %Equal.sym(«MI», Tr.Tree.get(~Bo.Item, «D2», n), Some{x}, Nk.got.new(~Bo.Item, d, n, x)) : So(Maybe.is_some(&2, Bo.Item, _))
  {==}

def fine2(«CTX») -> St.Fine(l, Wa.plain(«D2», g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n):
  Bd.re.fine(l, d, «D2», g, g, h, items(«CTV»), ranks.same(l, g), f)

#def E1 = Go.with.hush(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, «SY»))
def alive(«CTX», +aw: R.Awake(l, w)) -> So(Bool.not(I.s.dead(«L1», w))):
  Rc0.dead.no(«S1», Ky.hush.idle(l, «L1», w, «E1», aw))

def going(«CTX», +k: U32, +aw: R.Awake(l, w)) -> Go.Going(«K1», «D2», g, «H2», Con{n, «KS»}, Ow.olds(«G1»)):
  Go.key(«L1», «D2», g, «H2», w, k, n, «KS», alive(«CTV», aw), node.new(l, n, «SY»), Go.node(l, «D2», g, h, n, «KS», size, hh, goods(«CTV»), item.new(d, n, x), fine2(«CTV»)))

def set.nodes(+l: L.Link, +w: L.Who, +s: L.Side) -> Lo.Same.nodes(l, L.Link.set(l, w, s)):
  Rn.nodes.eq(l, L.Link.set(l, w, s), At.set.shapes(l, w, s))

#def AF = after(l, w, k, «KS», n, size, «S1»)
#def FAF = St.Fine(«AF», Wa.plain(«D2», g, Re.Held{«H2», Nil{}}), Nil{}, 0n, 0n)
def settled(«CTX», +k: U32, +aw: R.Awake(l, w)) -> K.P2(«FAF», Go.Near(«K1», «AF»)):
  +sn = {set.nodes(«L1», w, L.Side.with_keys(«S1», «T1»)) : Lo.Same.nodes(«L1», «K1»)}
  settle(«K1», «D2», g, «H2», n, «KS», «G1», Go.nodes.to(«L1», «K1», «KS», sn, nodes(l, n, «SY», «KS», kid.nodes(«CTV»))),
    (%Equal.sym(Bool, I.l.node(«K1», n), I.l.node(«L1», n), Ev.out(i => {I.l.node(«K1», i) == I.l.node(«L1», i) : Bool}, sn, n)) : So(_); node.new(l, n, «SY»)), going(«CTV», k, aw))

# The meaning
# -----------

#def BCX = +b: «BY», +o: I.Ranks(), +ns: Bo.Names, +bs: T.Bytes(), +hx: {Bo.Body.is(ns, vs, bs) == Some{x} : «MI»}
#def BCV = b, o, ns, bs, hx
def new.says(«CTX», «BCX») -> {Bl.says(ns, Bl.vals(«KS», «D2»), Tr.Tree.get(~T.Bytes(), «B2», n)) == I.item(«D2», n) : «MI»}:
  %Equal.sym(«VS», Bl.vals(«KS», «D2»), Some{vs}, Equal.trans(«VS», Bl.vals(«KS», «D2»), Bl.vals(«KS», d), Some{vs}, Rv.vals(«KS», l, d, «D2», items(«CTV»), kid.nodes(«CTV»)), Go.fst({Bl.vals(«KS», d) == Some{vs} : «VS»}, Kr.Good(l, d, «KS»), children(«CTV»)))) : {Bl.says(ns, _, Tr.Tree.get(~T.Bytes(), «B2», n)) == I.item(«D2», n) : «MI»}
  %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), «B2», n), Some{bs}, Nk.got.new(~T.Bytes(), b, n, bs)) : {Bl.says(ns, Some{vs}, _) == I.item(«D2», n) : «MI»}
  %Equal.sym(«MI», I.item(«D2», n), Some{x}, Nk.got.new(~Bo.Item, d, n, x)) : {Bl.says(ns, Some{vs}, Some{bs}) == _ : «MI»}
  hx

def blocks(«CTX», «BCX», +hb: Bl.Blocks(l, Bl.Mean{d, b, o, ns})) -> Bl.Blocks(«L1», «M2»):
  +hs = {shape.none(l, d, g, h, n, hh, f) : {I.shape(l, n) == None{} : «SH»}}
  Nk.blocks(l, «M2», n, «SY», Rv.blocks(l, d, «D2», g, «XN», b, «B2», o, «O2», ns, old(l, d, g, h, f), items(«CTV»), Nk.bodies(l, b, n, bs, hs), Nk.olds(l, o, n, 1n+Nk.tall(«KS», o), hs), hb),
    Tuple{new.says(«CTV», «BCV»), Ev.in(~Nk.Hi, ~Nk.hi.know, ~Nk.hi.goal, ~Nk.hi.each, Nk.Hi{l, «KS», o, n}, Tuple{hs, kid.nodes(«CTV»)})})

# All of it
# ---------

def said.at(«CTX», «BCX», +k: U32, +aw: R.Awake(l, w), +hb: Bl.Blocks(l, Bl.Mean{d, b, o, ns})) -> Said(l, «AF», «M2», g, «H2», w, «T1»):
  +st = {settled(«CTV», k, aw) : K.P2(«FAF», Go.Near(«K1», «AF»))}
  +nr = {Go.snd(«FAF», Go.Near(«K1», «AF»), st) : Go.Near(«K1», «AF»)}
  Tuple{Go.fst(«FAF», Go.Near(«K1», «AF»), st), Tuple{Bl.fewer(«L1», «AF», «M2», Rn.fewer.then(«L1», «K1», «AF», Rn.fewer.eq(«L1», «K1», At.set.shapes(«L1», w, L.Side.with_keys(«S1», «T1»))), Ky.near.fewer(«K1», «AF», nr)), blocks(«CTV», «BCV», hb)),
    Ky.moved(l, «L1», «AF», «D2», w, «T1», «E1», Go.with.left(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, «SY»)), nr, aw)}}

#def SL = Ro.Slice{k, kids, L.Body{n, size}}
#def BK = L.Link.block(l, w, «SL»)
# LAW: the link after a block
def said(«CTX», «BCX», +k: U32, +aw: R.Awake(l, w), +hb: Bl.Blocks(l, Bl.Mean{d, b, o, ns})) -> Said(l, «BK», «M2», g, «H2», w, Tr.Tree.add(~U32, «KT», k, n)):
  %Nb.noded.side(l, n, «SY», w) : Said(l, after(l, w, k, «KS», n, size, _), «M2», g, «H2», w, Tr.Tree.add(~U32, L.Side.keys(_), k, n))
  said.at(«CTV», «BCV», k, aw, hb)

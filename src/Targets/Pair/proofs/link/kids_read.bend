# The children of a block that is said
# ====================================
#
# A speaker names the children by its keys, and the link knows the node of each key. So the children are nodes, and have the values that the talk says.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./blocks.bend as Bl
import ./talks.bend as Ta
import ./relabel.bend as Rb
import ./bond.bend as Bd
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the table of a talk that has the blocks that w said
def said(w: L.Who, u: Ro.Talk) -> Ro.Blocks():
  match w:
    case L.Who.one{}:
      W.sent(u)
    case L.Who.two{}:
      W.sent(u)
    case L.Who.out{}:
      Ro.Talk.got(u)

def with(w: L.Who, u: Ro.Talk, t: Ro.Blocks()) -> Ro.Talk:
  match w u:
    case L.Who.one{} Ro.Talk{got, _, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, t, lent, wait, open, work, rest, asked}
    case L.Who.two{} Ro.Talk{got, _, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, t, lent, wait, open, work, rest, asked}
    case L.Who.out{} Ro.Talk{_, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{t, sent, lent, wait, open, work, rest, asked}

# what the link says of a key
def key(+d: I.Items(), t: L.Dict(U32), +k: U32) -> Maybe<&2, Bo.Item>:
  I.by(U32, Bo.Item, Tr.Tree.get(~U32, t, k), n => I.item(d, n))

def Reads(-tab: Ro.Blocks(), -t: L.Dict(U32), -d: I.Items()) -> Data:
  Ev.Every(k => {Ro.Table.get(~Bo.Item, tab, k) == key(d, t, k) : Maybe<&2, Bo.Item>})

# the keys of w are what its talk says
def of.one(w: L.Who, +l: L.Link, +d: I.Items(), +u: Ro.Talk, +k: U32, h: {Ta.talk4(u, k) == Ta.side4(d, l, w, k) : Ta.Four}) -> {Ro.Table.get(~Bo.Item, said(w, u), k) == key(d, L.Side.keys(L.Link.side(l, w)), k) : Maybe<&2, Bo.Item>}:
  match w:
    case L.Who.one{}:
      Equal.cong(Ta.Four, Maybe<&2, Bo.Item>, z => Ta.Four.sent(z), Ta.talk4(u, k), Ta.side4(d, l, L.Who.one{}, k), h)
    case L.Who.two{}:
      Equal.cong(Ta.Four, Maybe<&2, Bo.Item>, z => Ta.Four.sent(z), Ta.talk4(u, k), Ta.side4(d, l, L.Who.two{}, k), h)
    case L.Who.out{}:
      Equal.cong(Ta.Four, Maybe<&2, Bo.Item>, z => Ta.Four.got(z), Ta.talk4(u, k), Ta.side4(d, l, L.Who.out{}, k), h)

type Rd4 is Data:
  Rd4{w: L.Who, l: L.Link, d: I.Items(), u: Ro.Talk}

def rd.know(q: Rd4) -> Data:
  match q:
    case Rd4{w, l, d, u}:
      Ev.Every(k => {Ta.talk4(u, k) == Ta.side4(d, l, w, k) : Ta.Four})

def rd.goal(q: Rd4, +k: U32) -> Data:
  match q:
    case Rd4{+w, +l, +d, +u}:
      {Ro.Table.get(~Bo.Item, said(w, u), k) == key(d, L.Side.keys(L.Link.side(l, w)), k) : Maybe<&2, Bo.Item>}

def rd.each(+q: Rd4, +h: rd.know(q), +k: U32) -> rd.goal(q, k):
  match q:
    case Rd4{+w, +l, +d, +u}:
      of.one(w, l, d, u, k, Ev.out(i => {Ta.talk4(u, i) == Ta.side4(d, l, w, i) : Ta.Four}, h, k))

def reads(+w: L.Who, +l: L.Link, +d: I.Items(), +u: Ro.Talk, h: Bd.Tabs(l, d, w, u)) -> Reads(said(w, u), L.Side.keys(L.Link.side(l, w)), d):
  match h:
    case Tuple{+a, _}:
      Ev.in(~Rd4, ~rd.know, ~rd.goal, ~rd.each, Rd4{w, l, d, u}, a)

# The children
# ------------

def Good(+l: L.Link, +d: I.Items(), +ks: L.Us()) -> Data:
  Ev.Every(j => So(Tt.so(I.has(ks, j), I.l.node(l, j) && I.d.value(d, j))))

type Cn is Data:
  Cn{l: L.Link, d: I.Items(), c: U32, r: L.Us()}

def cn.know(q: Cn) -> Data:
  match q:
    case Cn{+l, +d, +c, +r}:
      K.P2(So(I.l.node(l, c) && I.d.value(d, c)), Good(l, d, r))

def cn.goal(q: Cn, +j: U32) -> Data:
  match q:
    case Cn{+l, +d, +c, +r}:
      So(Tt.so(I.has(Con{c, r}, j), I.l.node(l, j) && I.d.value(d, j)))

def cn.if(b: Bool, +l: L.Link, +d: I.Items(), +c: U32, +j: U32, -x: Bool, e: {U32.is_eq(c, j) == b : Bool}, h: So(I.l.node(l, c) && I.d.value(d, c)), g: So(Tt.so(x, I.l.node(l, j) && I.d.value(d, j)))) -> So(Tt.so(b || x, I.l.node(l, j) && I.d.value(d, j))):
  match b:
    case True{}:
      %Q.eq.of(c, j, e) : So(I.l.node(l, _) && I.d.value(d, _))
      h
    case False{}:
      g

def cn.each(+q: Cn, +h: cn.know(q), +j: U32) -> cn.goal(q, j):
  match q h:
    case Cn{+l, +d, +c, +r} Tuple{+a, +b}:
      cn.if(U32.is_eq(c, j), l, d, c, j, I.has(r, j), {==}, a, Ev.out(i => So(Tt.so(I.has(r, i), I.l.node(l, i) && I.d.value(d, i))), b, j))

def nil.goal(q: Cn, +j: U32) -> Data:
  match q:
    case Cn{+l, +d, _, _}:
      So(Tt.so(I.has(Nil{}, j), I.l.node(l, j) && I.d.value(d, j)))

def nil.each(+q: Cn, +h: Unit, +j: U32) -> nil.goal(q, j):
  match q:
    case Cn{_, _, _, _}:
      {==}

# the first child
def One(m: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), -v: Fl.Val) -> Data:
  K.P2({Ro.Item.value(I.item(d, Maybe.default(&2, U32, m, 0))) == Some{v} : Maybe<&2, Fl.Val>}, So(I.l.node(l, Maybe.default(&2, U32, m, 0)) && I.d.value(d, Maybe.default(&2, U32, m, 0))))

def is.value(-m: Maybe<&2, Fl.Val>, -v: Fl.Val, h: {m == Some{v} : Maybe<&2, Fl.Val>}) -> So(Maybe.is_some(&2, Fl.Val, m)):
  %Equal.sym(Maybe<&2, Fl.Val>, m, Some{v}, h) : So(Maybe.is_some(&2, Fl.Val, _))
  {==}

def and.of(a: Bool, -b: Bool, x: So(a), y: So(b)) -> So(a && b):
  match a:
    case True{}:
      y
    case False{}:
      K.ff(So(False{}), x)

def one(m: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +w: L.Who, +k: U32, -v: Fl.Val, +e: {Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k) == m : Maybe<&2, U32>}, +h: {Ro.Item.value(I.by(U32, Bo.Item, m, n => I.item(d, n))) == Some{v} : Maybe<&2, Fl.Val>}) -> One(m, l, d, v):
  match m:
    case Some{+c}:
      Tuple{h, and.of(I.l.node(l, c), I.d.value(d, c), Rb.key.node(l, d, g, x, old, w, k, c, e), is.value(Ro.Item.value(I.item(d, c)), v, h))}
    case None{}:
      K.none.some(Fl.Val, One(None{}, l, d, v), v, h)

def two(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Bl.Vals()>) -> Maybe<&2, Bl.Vals()>:
  Maybe.bind(&2, Fl.Val, Bl.Vals(), m, v => Maybe.map(&2, Bl.Vals(), Bl.Vals(), vs => Con{v, vs}, n))

def Kids(+l: L.Link, +d: I.Items(), +ks: L.Us(), -vs: Bl.Vals()) -> Data:
  K.P2({Bl.vals(ks, d) == Some{vs} : Maybe<&2, Bl.Vals()>}, Good(l, d, ks))

def more(+c: U32, +r: L.Us(), +l: L.Link, +d: I.Items(), +v: Fl.Val, +us: Bl.Vals(), h: K.P2({Ro.Item.value(I.item(d, c)) == Some{v} : Maybe<&2, Fl.Val>}, So(I.l.node(l, c) && I.d.value(d, c))), g: Kids(l, d, r, us)) -> Kids(l, d, Con{c, r}, Con{v, us}):
  match h g:
    case Tuple{a, +b} Tuple{x, +y}:
      Tuple{(%Equal.sym(Maybe<&2, Fl.Val>, Ro.Item.value(I.item(d, c)), Some{v}, a) : {two(_, Bl.vals(r, d)) == Some{Con{v, us}} : Maybe<&2, Bl.Vals()>}; %Equal.sym(Maybe<&2, Bl.Vals()>, Bl.vals(r, d), Some{us}, x) : {two(Some{v}, _) == Some{Con{v, us}} : Maybe<&2, Bl.Vals()>}; {==}),
        Ev.in(~Cn, ~cn.know, ~cn.goal, ~cn.each, Cn{l, d, c, r}, Tuple{b, y})}

def step(mv: Maybe<&2, Fl.Val>, mn: Maybe<&2, Bl.Vals()>, +c: U32, +r: L.Us(), +l: L.Link, +d: I.Items(), +vs: Bl.Vals(), h: @+v: Fl.Val -> {mv == Some{v} : Maybe<&2, Fl.Val>} -> K.P2({Ro.Item.value(I.item(d, c)) == Some{v} : Maybe<&2, Fl.Val>}, So(I.l.node(l, c) && I.d.value(d, c))),
  g: @+us: Bl.Vals() -> {mn == Some{us} : Maybe<&2, Bl.Vals()>} -> Kids(l, d, r, us), e: {two(mv, mn) == Some{vs} : Maybe<&2, Bl.Vals()>}) -> Kids(l, d, Con{c, r}, vs):
  match mv mn:
    case Some{+v} Some{+us}:
      %K.some.inj(Bl.Vals(), Con{v, us}, vs, e) : Kids(l, d, Con{c, r}, _)
      more(c, r, l, d, v, us, h(v)({==}), g(us)({==}))
    case Some{_} None{}:
      K.none.some(Bl.Vals(), Kids(l, d, Con{c, r}, vs), vs, e)
    case None{} _:
      K.none.some(Bl.Vals(), Kids(l, d, Con{c, r}, vs), vs, e)

# LAW: the children are nodes and have these values
def kids(ks: L.Us(), +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +w: L.Who, +tab: Ro.Blocks(), +rd: Reads(tab, L.Side.keys(L.Link.side(l, w)), d), +vs: Bl.Vals(), h: {Ro.Blocks.values(tab, ks) == Some{vs} : Maybe<&2, Bl.Vals()>}) -> Kids(l, d, L.Us.map(ks, L.Side.keys(L.Link.side(l, w))), vs):
  match ks:
    case Nil{}:
      %K.some.inj(Bl.Vals(), Nil{}, vs, h) : Kids(l, d, Nil{}, _)
      Tuple{{==}, Ev.in(~Cn, ~q => Unit, ~nil.goal, ~nil.each, Cn{l, d, 0, Nil{}}, Unit{})}
    case Con{+k, +r}:
      step(Ro.Item.value(Ro.Table.get(~Bo.Item, tab, k)), Ro.Blocks.values(tab, r), Maybe.default(&2, U32, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), 0), L.Us.map(r, L.Side.keys(L.Link.side(l, w))), l, d, vs,
        +v => e => one(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), l, d, g, x, old, w, k, v, {==}, (%Ev.out(i => {Ro.Table.get(~Bo.Item, tab, i) == key(d, L.Side.keys(L.Link.side(l, w)), i) : Maybe<&2, Bo.Item>}, rd, k) : {Ro.Item.value(_) == Some{v} : Maybe<&2, Fl.Val>}; e)),
        +us => e => kids(r, l, d, g, x, old, w, tab, rd, us, e), h)

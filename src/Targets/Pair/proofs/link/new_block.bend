# A block is said
# ===============
#
# The block gets the node n, that nobody has. The key names it from now on.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./sees.bend as Se
import ./blocks.bend as Bl
import ./entries.bend as Et
import ../../../../Shared/proofs/tree.bend as Tp
import ./build.bend as Nb
import ./relabel.bend as Rb
import ./relabel_tabs.bend as Rv
import ./owing.bend as Ow
import ./release_rest.bend as Or0
import ./going.bend as Go
import ./kids_read.bend as Kr
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Entries that are new stay out of the way
# ----------------------------------------

type Ad<-A: Data> is Data:
  Ad{l: L.Link, t: L.Dict(A), n: U32, y: A}

def ad.know(~A: Data, q: Ad<A>) -> Data:
  match q:
    case Ad{l, _, n, _}:
      {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}

def ad.goal(~A: Data, q: Ad<A>, +j: U32) -> Data:
  match q:
    case Ad{+l, +t, +n, +y}:
      Rb.On(I.l.node(l, j), {Tr.Tree.get(~A, Tr.Tree.add(~A, t, n, y), j) == Tr.Tree.get(~A, t, j) : Maybe<&2, A>})

def on.intro(b: Bool, -P: Data, p: P) -> Rb.On(b, P):
  match b:
    case True{}:
      p
    case False{}:
      Unit{}

def ad.if(~A: Data, b: Bool, +l: L.Link, +t: L.Dict(A), +n: U32, +y: A, +j: U32, e: {U32.is_eq(n, j) == b : Bool}, hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}) -> Rb.On(I.l.node(l, j), {Tb.pick(A, b, Some{y}, Tr.Tree.get(~A, t, j)) == Tr.Tree.get(~A, t, j) : Maybe<&2, A>}):
  match b:
    case True{}:
      %Q.eq.of(n, j, e) : Rb.On(I.l.node(l, _), {Some{y} == Tr.Tree.get(~A, t, _) : Maybe<&2, A>})
      %Equal.sym(Maybe<&2, L.Shape>, I.shape(l, n), None{}, hs) : Rb.On(Maybe.is_some(&2, L.Shape, _), {Some{y} == Tr.Tree.get(~A, t, n) : Maybe<&2, A>})
      Unit{}
    case False{}:
      on.intro(I.l.node(l, j), {Tr.Tree.get(~A, t, j) == Tr.Tree.get(~A, t, j) : Maybe<&2, A>}, {==})

def ad.each(~A: Data, +q: Ad<A>, +h: ad.know(~A, q), +j: U32) -> ad.goal(~A, q, j):
  match q:
    case Ad{+l, +t, +n, +y}:
      %Equal.sym(Maybe<&2, A>, Tr.Tree.get(~A, Tr.Tree.add(~A, t, n, y), j), Tb.pick(A, U32.is_eq(n, j), Some{y}, Tr.Tree.get(~A, t, j)), Tb.dict.add(~A, t, n, y, j)) : Rb.On(I.l.node(l, j), {_ == Tr.Tree.get(~A, t, j) : Maybe<&2, A>})
      ad.if(~A, U32.is_eq(n, j), l, t, n, y, j, {==}, h)

def items(+l: L.Link, +d: I.Items(), +n: U32, +x: Bo.Item, +hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}) -> Rb.Items(l, d, Tr.Tree.add(~Bo.Item, d, n, x)):
  Ev.in(~Ad<Bo.Item>, ~q => ad.know(~Bo.Item, q), ~q => ad.goal(~Bo.Item, q), ~q => h => j => ad.each(~Bo.Item, q, h, j), Ad{l, d, n, x}, hs)

def bodies(+l: L.Link, +b: L.Dict(T.Bytes()), +n: U32, +bs: T.Bytes(), +hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}) -> Rv.Bodies(l, b, Tr.Tree.add(~T.Bytes(), b, n, bs)):
  Ev.in(~Ad<T.Bytes()>, ~q => ad.know(~T.Bytes(), q), ~q => ad.goal(~T.Bytes(), q), ~q => h => j => ad.each(~T.Bytes(), q, h, j), Ad{l, b, n, bs}, hs)

def on.map(b: Bool, -P: Data, -R: Data, f: P -> R, h: Rb.On(b, P)) -> Rb.On(b, R):
  match b:
    case True{}:
      f(h)
    case False{}:
      Unit{}

def old.goal(q: Ad<Nat>, +j: U32) -> Data:
  match q:
    case Ad{+l, +t, +n, +y}:
      Rb.On(I.l.node(l, j), {I.rank(Tr.Tree.add(~Nat, t, n, y), j) == I.rank(t, j) : Nat})

def old.each(+q: Ad<Nat>, +h: ad.know(~Nat, q), +j: U32) -> old.goal(q, j):
  match q:
    case Ad{+l, +t, +n, +y}:
      on.map(I.l.node(l, j), {Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, t, n, y), j) == Tr.Tree.get(~Nat, t, j) : Maybe<&2, Nat>}, {I.rank(Tr.Tree.add(~Nat, t, n, y), j) == I.rank(t, j) : Nat},
        e => Equal.cong(Maybe<&2, Nat>, Nat, z => Maybe.default(&2, Nat, z, 0n), Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, t, n, y), j), Tr.Tree.get(~Nat, t, j), e), ad.each(~Nat, Ad{l, t, n, y}, h, j))

def olds(+l: L.Link, +o: I.Ranks(), +n: U32, +y: Nat, +hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}) -> Rv.Olds(l, o, Tr.Tree.add(~Nat, o, n, y)):
  Ev.in(~Ad<Nat>, ~q => ad.know(~Nat, q), ~old.goal, ~old.each, Ad{l, o, n, y}, hs)

# what is there after an add
def got.new(~A: Data, +t: L.Dict(A), +n: U32, +y: A) -> {Tr.Tree.get(~A, Tr.Tree.add(~A, t, n, y), n) == Some{y} : Maybe<&2, A>}:
  Tp.get.same(~A, t, n, y)

# The sizes
# ---------

type Wg is Data:
  Wg{h: I.Ranks(), b: L.Dict(T.Bytes()), n: U32, size: Nat, bs: T.Bytes()}

def wg.know(q: Wg) -> Data:
  match q:
    case Wg{h, b, _, size, +bs}:
      K.P2(Et.Weighs(h, b), {Ro.size(bs) == size : Nat})

def wg.goal(q: Wg, +j: U32) -> Data:
  match q:
    case Wg{+h, +b, +n, +size, +bs}:
      Et.Weighed(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j), Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, size), j))

def wg.if(c: Bool, -m: Maybe<&2, T.Bytes()>, -s: Maybe<&2, Nat>, +size: Nat, +bs: T.Bytes(), e: {Ro.size(bs) == size : Nat}, h: Et.Weighed(m, s)) -> Et.Weighed(Tb.pick(T.Bytes(), c, Some{bs}, m), Tb.pick(Nat, c, Some{size}, s)):
  match c:
    case True{}:
      Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, size, Ro.size(bs), Equal.sym(Nat, Ro.size(bs), size, e))
    case False{}:
      h

def wg.each(+q: Wg, +k: wg.know(q), +j: U32) -> wg.goal(q, j):
  match q k:
    case Wg{+h, +b, +n, +size, +bs} Tuple{+a, +e}:
      %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j), Tb.pick(T.Bytes(), U32.is_eq(n, j), Some{bs}, Tr.Tree.get(~T.Bytes(), b, j)), Tb.dict.add(~T.Bytes(), b, n, bs, j)) : Et.Weighed(_, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, size), j))
      %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, size), j), Tb.pick(Nat, U32.is_eq(n, j), Some{size}, Tr.Tree.get(~Nat, h, j)), Tb.dict.add(~Nat, h, n, size, j)) : Et.Weighed(Tb.pick(T.Bytes(), U32.is_eq(n, j), Some{bs}, Tr.Tree.get(~T.Bytes(), b, j)), _)
      wg.if(U32.is_eq(n, j), Tr.Tree.get(~T.Bytes(), b, j), Tr.Tree.get(~Nat, h, j), size, bs, e, Ev.out(i => Et.Weighed(Tr.Tree.get(~T.Bytes(), b, i), Tr.Tree.get(~Nat, h, i)), a, j))

def weighs(+h: I.Ranks(), +b: L.Dict(T.Bytes()), +n: U32, +size: Nat, +bs: T.Bytes(), +a: Et.Weighs(h, b), +e: {Ro.size(bs) == size : Nat}) -> Et.Weighs(Tr.Tree.add(~Nat, h, n, size), Tr.Tree.add(~T.Bytes(), b, n, bs)):
  Ev.in(~Wg, ~wg.know, ~wg.goal, ~wg.each, Wg{h, b, n, size, bs}, Tuple{a, e})

# The order
# ---------

# more than each of them
def tall(ks: L.Us(), +o: I.Ranks()) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{k, r}:
      Nat.add(I.rank(o, k), tall(r, o))

def tall.if(b: Bool, +k: U32, +r: L.Us(), +o: I.Ranks(), +j: U32, e: {U32.is_eq(k, j) == b : Bool}, h: So(b || I.has(r, j)), ih: So(I.has(r, j)) -> Li.Le(I.rank(o, j), tall(r, o))) -> Li.Le(I.rank(o, j), Nat.add(I.rank(o, k), tall(r, o))):
  match b:
    case True{}:
      %Q.eq.of(k, j, e) : Li.Le(I.rank(o, _), Nat.add(I.rank(o, k), tall(r, o)))
      K.le.add(I.rank(o, k), tall(r, o))
    case False{}:
      K.le.trans(I.rank(o, j), tall(r, o), Nat.add(I.rank(o, k), tall(r, o)), ih(h), K.le.right(I.rank(o, k), tall(r, o)))

def tall.le(ks: L.Us(), +o: I.Ranks(), +j: U32, h: So(I.has(ks, j))) -> Li.Le(I.rank(o, j), tall(ks, o)):
  match ks:
    case Nil{}:
      K.ff(Li.Le(I.rank(o, j), 0n), h)
    case Con{+k, +r}:
      tall.if(U32.is_eq(k, j), k, r, o, j, {==}, h, i => tall.le(r, o, j, i))

type Hi is Data:
  Hi{l: L.Link, ks: L.Us(), o: I.Ranks(), n: U32}

def hi.know(q: Hi) -> Data:
  match q:
    case Hi{+l, +ks, o, n}:
      K.P2({I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, Rv.Nodes(l, ks))

def hi.goal(q: Hi, +j: U32) -> Data:
  match q:
    case Hi{_, +ks, +o, +n}:
      So(Tt.so(I.has(ks, j), I.g.less(Tr.Tree.add(~Nat, o, n, 1n+tall(ks, o)), j, n)))

def so.intro(a: Bool, -b: Bool, f: So(a) -> So(b)) -> So(Tt.so(a, b)):
  match a:
    case True{}:
      f({==})
    case False{}:
      {==}

def hi.each(+q: Hi, +h: hi.know(q), +j: U32) -> hi.goal(q, j):
  match q h:
    case Hi{+l, +ks, +o, +n} Tuple{+hs, +hn}:
      so.intro(I.has(ks, j), I.g.less(Tr.Tree.add(~Nat, o, n, 1n+tall(ks, o)), j, n), +i =>
        (%Equal.sym(Nat, I.rank(Tr.Tree.add(~Nat, o, n, 1n+tall(ks, o)), j), I.rank(o, j), Rv.old(l, o, Tr.Tree.add(~Nat, o, n, 1n+tall(ks, o)), olds(l, o, n, 1n+tall(ks, o), hs), j, Rb.mp(I.has(ks, j), I.l.node(l, j), Ev.out(z => So(Tt.so(I.has(ks, z), I.l.node(l, z))), hn, j), i))) : So(Nat.is_lt(_, I.rank(Tr.Tree.add(~Nat, o, n, 1n+tall(ks, o)), n)));
          %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, o, n, 1n+tall(ks, o)), n), Some{1n+tall(ks, o)}, got.new(~Nat, o, n, 1n+tall(ks, o))) : So(Nat.is_lt(I.rank(o, j), Maybe.default(&2, Nat, _, 0n)));
          K.le.lt.lt(I.rank(o, j), tall(ks, o), 1n+tall(ks, o), tall.le(ks, o, j, i), K.lt.next(tall(ks, o)))))

# The blocks with the new one
# ---------------------------

type Nw is Data:
  Nw{l: L.Link, e: Bl.Mean, n: U32, y: L.Shape}

def nw.know(q: Nw) -> Data:
  match q:
    case Nw{+l, +e, +n, +y}:
      K.P2(Bl.Blocks(l, e), Bl.Block.at(Tc.bone(Unit{}, Some{y}), e, n))

def nw.goal(q: Nw, +j: U32) -> Data:
  match q:
    case Nw{+l, +e, +n, +y}:
      Bl.Block.at(Tc.bone(Unit{}, I.shape(Nb.noded(l, n, y), j)), e, j)

def nw.if(b: Bool, +l: L.Link, +e: Bl.Mean, +n: U32, +y: L.Shape, +j: U32, c: {U32.is_eq(n, j) == b : Bool}, a: Bl.Block.at(Tc.bone(Unit{}, I.shape(l, j)), e, j), h: Bl.Block.at(Tc.bone(Unit{}, Some{y}), e, n)) -> Bl.Block.at(Tc.bone(Unit{}, Tb.pick(L.Shape, b, Some{y}, I.shape(l, j))), e, j):
  match b:
    case True{}:
      %Q.eq.of(n, j, c) : Bl.Block.at(Tc.bone(Unit{}, Some{y}), e, _)
      h
    case False{}:
      a

def nw.each(+q: Nw, +h: nw.know(q), +j: U32) -> nw.goal(q, j):
  match q h:
    case Nw{+l, +e, +n, +y} Tuple{+a, +b}:
      %Equal.sym(Maybe<&2, L.Shape>, I.shape(Nb.noded(l, n, y), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{y}, I.shape(l, j)), Nb.noded.get(l, n, y, j)) : Bl.Block.at(Tc.bone(Unit{}, _), e, j)
      nw.if(U32.is_eq(n, j), l, e, n, y, j, {==}, Ev.out(i => Bl.Block.at(Tc.bone(Unit{}, I.shape(l, i)), e, i), a, j), b)

def blocks(+l: L.Link, +e: Bl.Mean, +n: U32, +y: L.Shape, +a: Bl.Blocks(l, e), +b: Bl.Block.at(Tc.bone(Unit{}, Some{y}), e, n)) -> Bl.Blocks(Nb.noded(l, n, y), e):
  Ev.in(~Nw, ~nw.know, ~nw.goal, ~nw.each, Nw{l, e, n, y}, Tuple{a, b})

# The children, for the larger table
# ----------------------------------

type Gd is Data:
  Gd{l: L.Link, d: I.Items(), d2: I.Items(), ks: L.Us()}

def gd.know(q: Gd) -> Data:
  match q:
    case Gd{+l, +d, +d2, +ks}:
      K.P2(Rb.Items(l, d, d2), Kr.Good(l, d, ks))

def gd.goal(q: Gd, +j: U32) -> Data:
  match q:
    case Gd{+l, _, +d2, +ks}:
      So(Tt.so(I.has(ks, j), I.l.node(l, j) && I.d.value(d2, j)))

def gd.nodes(q: Gd, +j: U32) -> Data:
  match q:
    case Gd{+l, _, _, +ks}:
      So(Tt.so(I.has(ks, j), I.l.node(l, j)))

def gd.each(+q: Gd, +h: gd.know(q), +j: U32) -> gd.goal(q, j):
  match q h:
    case Gd{+l, +d, +d2, +ks} Tuple{+kd, +a}:
      Rb.so.map(I.has(ks, j), I.l.node(l, j) && I.d.value(d, j), I.l.node(l, j) && I.d.value(d2, j), Ev.out(i => So(Tt.so(I.has(ks, i), I.l.node(l, i) && I.d.value(d, i))), a, j), _ => i => Rb.and.keep(I.l.node(l, j), I.d.value(d, j), I.d.value(d2, j), i,
        n => v => (%Equal.sym(Maybe<&2, Bo.Item>, I.item(d2, j), I.item(d, j), Rb.item(l, d, d2, kd, j, n)) : So(Maybe.is_some(&2, Fl.Val, Ro.Item.value(_))); v)))

def gd.nodes.each(+q: Gd, +h: gd.know(q), +j: U32) -> gd.nodes(q, j):
  match q h:
    case Gd{+l, +d, +d2, +ks} Tuple{+kd, +a}:
      Rb.so.map(I.has(ks, j), I.l.node(l, j) && I.d.value(d, j), I.l.node(l, j), Ev.out(i => So(Tt.so(I.has(ks, i), I.l.node(l, i) && I.d.value(d, i))), a, j), _ => i => Se.and.l(I.l.node(l, j), I.d.value(d, j), i))

# The users in the order of the link
# ----------------------------------

type Sw is Data:
  Sw{s: Re.Seen, t: L.Dict(L.Call), h: I.Ranks(), n: U32, ks: L.Us(), vs: L.Us()}

def sw.know(q: Sw) -> Data:
  match q:
    case Sw{+s, +t, +h, +n, +ks, +vs}:
      Ev.Every(j => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, Con{n, ks}, vs, j))

def sw.goal(q: Sw, +j: U32) -> Data:
  match q:
    case Sw{+s, +t, +h, +n, +ks, +vs}:
      Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, List.append(&2, U32, ks, [n]), vs, j)

def last.times(+ks: L.Us(), +n: U32, +j: U32) -> {I.times(Con{n, ks}, j) == I.times(List.append(&2, U32, ks, [n]), j) : Nat}:
  Equal.trans(Nat, Nat.add(I.one_if(U32.is_eq(n, j)), I.times(ks, j)), Nat.add(I.times(ks, j), Nat.add(I.one_if(U32.is_eq(n, j)), 0n)), I.times(List.append(&2, U32, ks, [n]), j),
    Li.eq([I.one_if(U32.is_eq(n, j)), I.times(ks, j)], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Unit{}, {==}, {==}), Equal.sym(Nat, I.times(List.append(&2, U32, ks, [n]), j), Nat.add(I.times(ks, j), Nat.add(I.one_if(U32.is_eq(n, j)), 0n)), Or0.times.append(ks, [n], j)))

def sw.each(+q: Sw, +h: sw.know(q), +j: U32) -> sw.goal(q, j):
  match q:
    case Sw{+s, +t, +h2, +n, +ks, +vs}:
      %last.times(ks, n, j) : K.P2(Ow.Own.is(Re.shape(s, j), Tr.Tree.get(~Nat, h2, j), Re.others(s, Re.owed(Re.Held{h2, Nil{}}, I.sum(~L.Call, ~I.call.uses, t, j), j), j), _, I.times(vs, j)), {Re.bodies(s, j) == I.one_if(L.Dict.has(~Nat, h2, j)) : Nat})
      Ev.out(i => Ow.Own(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h2, Nil{}}, Con{n, ks}, vs, i), h, j)

def swap(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +ks: L.Us(), +vs: L.Us(), f: Go.Going(l, d, g, h, Con{n, ks}, vs)) -> Go.Going(l, d, g, h, List.append(&2, U32, ks, [n]), vs):
  match f:
    case Tuple{a, Tuple{+c, b}}:
      Tuple{a, Tuple{Ev.in(~Sw, ~sw.know, ~sw.goal, ~sw.each, Sw{Re.seen(l), L.Link.calls(l), h, n, ks, vs}, c), b}}

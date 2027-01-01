# What the blocks of a link mean
# ==============================
#
# d has the item of each node. Here: the bytes of a node say this item, for the values of its children. And the children of a node are older than it, so there are no rings.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./every.bend as Ev
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./release_run.bend as Rn

# d: the items, b: the bytes, o: how old a node is, ns: the names of the program
type Mean is Data:
  Mean{d: I.Items(), b: L.Dict(T.Bytes()), o: I.Ranks(), ns: Bo.Names}

def Vals() -> Data:
  List<&2, Fl.Val>

def vals(ks: L.Us(), +d: I.Items()) -> Maybe<&2, Vals()>:
  match ks:
    case Nil{}:
      Some{Nil{}}
    case Con{k, r}:
      Maybe.bind(&2, Fl.Val, Vals(), Ro.Item.value(I.item(d, k)), v => Maybe.map(&2, Vals(), Vals(), vs => Con{v, vs}, vals(r, d)))

def says(ns: Bo.Names, vs: Maybe<&2, Vals()>, bs: Maybe<&2, T.Bytes()>) -> Maybe<&2, Bo.Item>:
  Maybe.bind(&2, Vals(), Bo.Item, vs, l => Maybe.bind(&2, T.Bytes(), Bo.Item, bs, body => Bo.Body.is(ns, l, body)))

def Block.at(y: Maybe<&2, L.Shape>, +e: Mean, +n: U32) -> Data:
  match y e:
    case None{} _:
      Unit
    case Some{L.Shape{+kids, _, _}} Mean{+d, b, +o, ns}:
      K.P2({says(ns, vals(kids, d), Tr.Tree.get(~T.Bytes(), b, n)) == I.item(d, n) : Maybe<&2, Bo.Item>}, Ev.Every(k => {Tt.so(I.has(kids, k), I.g.less(o, k, n)) == True{} : Bool}))

def Blocks(-l: L.Link, +e: Mean) -> Data:
  Ev.Every(n => Block.at(Tc.bone(Unit{}, I.shape(l, n)), e, n))

# fewer blocks mean the same
type Two is Data:
  Two{l: L.Link, m: L.Link, e: Mean}

def two.know(q: Two) -> Data:
  match q:
    case Two{l, m, +e}:
      K.P2(Rn.Fewer(l, m), Blocks(l, e))

def two.goal(q: Two, +n: U32) -> Data:
  match q:
    case Two{_, m, +e}:
      Block.at(Tc.bone(Unit{}, I.shape(m, n)), e, n)

def few.at(m: Maybe<&2, L.Shape>, -a: Maybe<&2, L.Shape>, +e: Mean, +n: U32, f: Tc.Few(L.Shape, m, a), h: Block.at(a, e, n)) -> Block.at(m, e, n):
  match m:
    case None{}:
      Unit{}
    case Some{y}:
      %f : Block.at(_, e, n)
      h

def two.each(+q: Two, +hs: two.know(q), +n: U32) -> two.goal(q, n):
  match q hs:
    case Two{+l, +m, +e} Tuple{+f, +h}:
      few.at(Tc.bone(Unit{}, I.shape(m, n)), Tc.bone(Unit{}, I.shape(l, n)), e, n, Ev.out(j => Tc.Few(L.Shape, Tc.bone(Unit{}, I.shape(m, j)), Tc.bone(Unit{}, I.shape(l, j))), f, n), Ev.out(j => Block.at(Tc.bone(Unit{}, I.shape(l, j)), e, j), h, n))

def fewer(+l: L.Link, +m: L.Link, +e: Mean, +f: Rn.Fewer(l, m), +h: Blocks(l, e)) -> Blocks(m, e):
  Ev.in(~Two, ~two.know, ~two.goal, ~two.each, Two{l, m, e}, Tuple{f, h})

# A block that is read
# --------------------

# has: where the children are
def cell(+has: L.Dict(U32), k: U32) -> U32:
  Maybe.default(&2, U32, Tr.Tree.get(~U32, has, k), 0)

def Held(ks: L.Us(), +got: Ro.Blocks(), +has: L.Dict(U32), +d: I.Items()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, r}:
      K.P2({Ro.Table.get(~Bo.Item, got, cell(has, k)) == I.item(d, k) : Maybe<&2, Bo.Item>}, Held(r, got, has, d))

def values.is(ks: L.Us(), +got: Ro.Blocks(), +has: L.Dict(U32), +d: I.Items(), h: Held(ks, got, has, d)) -> {Ro.Blocks.values(got, L.Us.map(ks, has)) == vals(ks, d) : Maybe<&2, Vals()>}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{+k, +r} Tuple{a, b}:
      %a : {Maybe.bind(&2, Fl.Val, Vals(), Ro.Item.value(Ro.Table.get(~Bo.Item, got, cell(has, k))), v => Maybe.map(&2, Vals(), Vals(), vs => Con{v, vs}, Ro.Blocks.values(got, L.Us.map(r, has)))) ==
        Maybe.bind(&2, Fl.Val, Vals(), Ro.Item.value(_), v => Maybe.map(&2, Vals(), Vals(), vs => Con{v, vs}, vals(r, d))) : Maybe<&2, Vals()>}
      %values.is(r, got, has, d, b) : {Maybe.bind(&2, Fl.Val, Vals(), Ro.Item.value(Ro.Table.get(~Bo.Item, got, cell(has, k))), v => Maybe.map(&2, Vals(), Vals(), vs => Con{v, vs}, Ro.Blocks.values(got, L.Us.map(r, has)))) ==
        Maybe.bind(&2, Fl.Val, Vals(), Ro.Item.value(Ro.Table.get(~Bo.Item, got, cell(has, k))), v => Maybe.map(&2, Vals(), Vals(), vs => Con{v, vs}, _)) : Maybe<&2, Vals()>}
      {==}

def add.is(+ns: Bo.Names, +got: Ro.Blocks(), +c: U32, +ks: L.Us(), +has: L.Dict(U32), +d: I.Items(), +bs: Maybe<&2, T.Bytes()>, +x: Bo.Item, h: Held(ks, got, has, d), e: {says(ns, vals(ks, d), bs) == Some{x} : Maybe<&2, Bo.Item>}) ->
  {Ro.Blocks.add(ns, got, c, L.Us.map(ks, has), bs) == Some{Ro.Table.put(~Bo.Item, got, c, x)} : Maybe<&2, Ro.Blocks()>}:
  %Equal.sym(Maybe<&2, Vals()>, Ro.Blocks.values(got, L.Us.map(ks, has)), vals(ks, d), values.is(ks, got, has, d, h)) :
    {Maybe.map(&2, Bo.Item, Ro.Blocks(), y => Ro.Table.put(~Bo.Item, got, c, y), says(ns, _, bs)) == Some{Ro.Table.put(~Bo.Item, got, c, x)} : Maybe<&2, Ro.Blocks()>}
  %Equal.sym(Maybe<&2, Bo.Item>, says(ns, vals(ks, d), bs), Some{x}, e) : {Maybe.map(&2, Bo.Item, Ro.Blocks(), y => Ro.Table.put(~Bo.Item, got, c, y), _) == Some{Ro.Table.put(~Bo.Item, got, c, x)} : Maybe<&2, Ro.Blocks()>}
  {==}

# Blocks of a row
# ---------------

def Slices() -> Data:
  List<&2, Ro.Slice<L.Body>>

# one after the other
def adds(ss: Slices(), +ns: Bo.Names, +b: L.Dict(T.Bytes()), got: Maybe<&2, Ro.Blocks()>) -> Maybe<&2, Ro.Blocks()>:
  match ss got:
    case Nil{} g:
      g
    case Con{Ro.Slice{c, ks, L.Body{n, _}}, r} Some{g}:
      adds(r, ns, b, Ro.Blocks.add(ns, g, c, ks, Tr.Tree.get(~T.Bytes(), b, n)))
    case Con{_, _} None{}:
      None{}

def adds.none(ss: Slices(), -ns: Bo.Names, -b: L.Dict(T.Bytes())) -> {None{} == adds(ss, ns, b, None{}) : Maybe<&2, Ro.Blocks()>}:
  match ss:
    case Nil{}:
      {==}
    case Con{Ro.Slice{_, _, L.Body{_, _}}, _}:
      {==}

def adds.last(ss: Slices(), +ns: Bo.Names, +b: L.Dict(T.Bytes()), got: Maybe<&2, Ro.Blocks()>, +ts: Slices()) -> {adds(List.append(&2, Ro.Slice<L.Body>, ss, ts), ns, b, got) == adds(ts, ns, b, adds(ss, ns, b, got)) : Maybe<&2, Ro.Blocks()>}:
  match ss got:
    case Nil{} _:
      {==}
    case Con{Ro.Slice{+c, +ks, L.Body{+n, _}}, +r} Some{+g}:
      adds.last(r, ns, b, Ro.Blocks.add(ns, g, c, ks, Tr.Tree.get(~T.Bytes(), b, n)), ts)
    case Con{_, _} None{}:
      adds.none(ts, ns, b)

def Heaps() -> Data:
  Ne.Heap<T.Bytes()>

def no.body(vs: Maybe<&2, Vals()>, -ns: Bo.Names) -> {says(ns, vs, None{}) == None{} : Maybe<&2, Bo.Item>}:
  match vs:
    case Some{_}:
      {==}
    case None{}:
      {==}

# the bytes of a body, that is there when the block is added
def body.is(m: Maybe<&2, T.Bytes()>, +ns: Bo.Names, +g: Ro.Blocks(), +c: U32, +ks: L.Us(), -r: Slices(), +b: L.Dict(T.Bytes()), -g2: Ro.Blocks(), h: {adds(r, ns, b, Ro.Blocks.add(ns, g, c, ks, m)) == Some{g2} : Maybe<&2, Ro.Blocks()>}, none: {None{} == adds(r, ns, b, None{}) : Maybe<&2, Ro.Blocks()>}) ->
  {Ro.Blocks.add(ns, g, c, ks, Some{Maybe.default(&2, T.Bytes(), m, Nil{})}) == Ro.Blocks.add(ns, g, c, ks, m) : Maybe<&2, Ro.Blocks()>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Ro.Blocks(), {Ro.Blocks.add(ns, g, c, ks, Some{Nil{}}) == Ro.Blocks.add(ns, g, c, ks, None{}) : Maybe<&2, Ro.Blocks()>}, g2,
        Equal.trans(Maybe<&2, Ro.Blocks()>, None{}, adds(r, ns, b, None{}), Some{g2}, none, (%no.body(Ro.Blocks.values(g, ks), ns) : {adds(r, ns, b, Maybe.map(&2, Bo.Item, Ro.Blocks(), y => Ro.Table.put(~Bo.Item, g, c, y), _)) == Some{g2} : Maybe<&2, Ro.Blocks()>}; h)))

def read.next(m: Maybe<&2, Ro.Blocks()>, +r: Slices(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +g2: Ro.Blocks(), h: {adds(r, ns, b, m) == Some{g2} : Maybe<&2, Ro.Blocks()>},
  ih: @+g: Ro.Blocks() -> {adds(r, ns, b, Some{g}) == Some{g2} : Maybe<&2, Ro.Blocks()>} -> {Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{}, r, Ne.Heap{names, b}), ns, Some{g}) == Some{g2} : Maybe<&2, Ro.Blocks()>}) ->
  {Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{}, r, Ne.Heap{names, b}), ns, m) == Some{g2} : Maybe<&2, Ro.Blocks()>}:
  match m:
    case Some{+g}:
      ih(g, h)
    case None{}:
      K.none.some(Ro.Blocks(), {Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{}, r, Ne.Heap{names, b}), ns, None{}) == Some{g2} : Maybe<&2, Ro.Blocks()>}, g2, Equal.trans(Maybe<&2, Ro.Blocks()>, None{}, adds(r, ns, b, None{}), Some{g2}, adds.none(r, ns, b), h))

# the row that a role reads
def slices.read(ss: Slices(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +g: Ro.Blocks(), +g2: Ro.Blocks(), +h: {adds(ss, ns, b, Some{g}) == Some{g2} : Maybe<&2, Ro.Blocks()>}) ->
  {Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{}, ss, Ne.Heap{names, b}), ns, Some{g}) == Some{g2} : Maybe<&2, Ro.Blocks()>}:
  match ss:
    case Nil{}:
      h
    case Con{Ro.Slice{+c, +ks, L.Body{+n, _}}, +r}:
      %Equal.sym(Maybe<&2, Ro.Blocks()>, Ro.Blocks.add(ns, g, c, ks, Some{Maybe.default(&2, T.Bytes(), Tr.Tree.get(~T.Bytes(), b, n), Nil{})}), Ro.Blocks.add(ns, g, c, ks, Tr.Tree.get(~T.Bytes(), b, n)), body.is(Tr.Tree.get(~T.Bytes(), b, n), ns, g, c, ks, r, b, g2, h, adds.none(r, ns, b))) :
        {Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{}, r, Ne.Heap{names, b}), ns, _) == Some{g2} : Maybe<&2, Ro.Blocks()>}
      read.next(Ro.Blocks.add(ns, g, c, ks, Tr.Tree.get(~T.Bytes(), b, n)), r, ns, names, b, g2, h, +g3 => +e => slices.read(r, ns, names, b, g3, g2, e))

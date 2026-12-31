# The blocks of a message
# =======================
#
# b has the bytes of each block. A message gives the place of a block and its size, and the law reads the bytes there. Here: what the law reads is what the cut gave.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./tables.bend as Tb
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./blocks.bend as Bl

def Bytes() -> Data:
  L.Dict(T.Bytes())

def MB() -> Data:
  Maybe<&2, T.Bytes()>

# what stands at an address
def at(b: Bytes(), a: Nat, n: Nat) -> MB():
  Ne.Body.read(Tr.Tree.get(~T.Bytes(), b, U32.from_nat(a)), n)

# Entries.read for these bytes
def reads(es: List<&2, Ro.Entry>, +ns: Bo.Names, +b: Bytes(), s: Maybe<&2, Ro.Sent>) -> Maybe<&2, Ro.Sent>:
  match es s:
    case Nil{} now:
      now
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, k, kids}, rest} Some{Ro.Sent{sent, lent}}:
      reads(rest, ns, b, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, at(b, a, n))))
    case Con{Ro.Entry.retire{k}, rest} Some{Ro.Sent{sent, lent}}:
      reads(rest, ns, b, Some{Ro.Sent{Ro.Table.del(~Bo.Item, sent, k), lent}})
    case _ None{}:
      None{}

# The size of a block is that of its bytes
# ----------------------------------------

def Sized(+b: Bytes(), +n: U32, +size: Nat) -> Data:
  {at(b, U32.to_nat(n), size) == Tr.Tree.get(~T.Bytes(), b, n) : MB()}

def All(ss: Bl.Slices(), +b: Bytes()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{Ro.Slice{_, _, L.Body{+n, +size}}, r}:
      K.P2(Sized(b, n, size), All(r, b))

# h says how many bytes each body has that is there
def Weighed(m: MB(), -s: Maybe<&2, Nat>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+bs}:
      {s == Some{Ro.size(bs)} : Maybe<&2, Nat>}

def Weighs(-h: I.Ranks(), -b: Bytes()) -> Data:
  Ev.Every(n => Weighed(Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~Nat, h, n)))

def read.is(m: MB(), +size: Nat, h: {Maybe.map(&2, T.Bytes(), Nat, bs => Ro.size(bs), m) == Some{size} : Maybe<&2, Nat>}) -> {Ne.Body.read(m, size) == m : MB()}:
  match m:
    case None{}:
      {==}
    case Some{+bs}:
      %Equal.cong(Maybe<&2, Nat>, Nat, z => Maybe.default(&2, Nat, z, 0n), Some{Ro.size(bs)}, Some{size}, h) : {Bool.pick(MB(), Nat.is_eq(Ro.size(bs), _), Some{bs}, None{}) == Some{bs} : MB()}
      %Equal.sym(Bool, Nat.is_eq(Ro.size(bs), Ro.size(bs)), True{}, K.eq.refl(Ro.size(bs))) : {Bool.pick(MB(), _, Some{bs}, None{}) == Some{bs} : MB()}
      {==}

def weighed.map(m: MB(), -s: Maybe<&2, Nat>, +size: Nat, h: Weighed(m, s), e: {s == Some{size} : Maybe<&2, Nat>}) -> {Ne.Body.read(m, size) == m : MB()}:
  match m:
    case None{}:
      {==}
    case Some{+bs}:
      read.is(Some{bs}, size, Equal.trans(Maybe<&2, Nat>, Some{Ro.size(bs)}, s, Some{size}, Equal.sym(Maybe<&2, Nat>, s, Some{Ro.size(bs)}, h), e))

def sized(+b: Bytes(), +h: I.Ranks(), +n: U32, +size: Nat, +hw: Weighs(h, b), e: {Tr.Tree.get(~Nat, h, n) == Some{size} : Maybe<&2, Nat>}) -> Sized(b, n, size):
  %Equal.sym(U32, U32.from_nat(U32.to_nat(n)), n, Na.from.to(n)) : {Ne.Body.read(Tr.Tree.get(~T.Bytes(), b, _), size) == Tr.Tree.get(~T.Bytes(), b, n) : MB()}
  weighed.map(Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~Nat, h, n), size, Ev.out(j => Weighed(Tr.Tree.get(~T.Bytes(), b, j), Tr.Tree.get(~Nat, h, j)), hw, n), e)

# The blocks of the cut
# ---------------------

def lents(ss: Bl.Slices(), lent: List<&2, Ro.Spot>) -> List<&2, Ro.Spot>:
  match ss:
    case Nil{}:
      lent
    case Con{Ro.Slice{_, _, L.Body{n, size}}, r}:
      lents(r, Con{Ro.Spot{U32.to_nat(n), size}, lent})

def next(m: Maybe<&2, Ro.Blocks()>, +r: Bl.Slices(), +es: List<&2, Ro.Entry>, +ns: Bo.Names, +b: Bytes(), +lent: List<&2, Ro.Spot>, +g2: Ro.Blocks(), h: {Bl.adds(r, ns, b, m) == Some{g2} : Maybe<&2, Ro.Blocks()>},
  ih: @+g: Ro.Blocks() -> {Bl.adds(r, ns, b, Some{g}) == Some{g2} : Maybe<&2, Ro.Blocks()>} -> {reads(L.Slices.entries(r, es), ns, b, Some{Ro.Sent{g, lent}}) == reads(es, ns, b, Some{Ro.Sent{g2, lents(r, lent)}}) : Maybe<&2, Ro.Sent>}) ->
  {reads(L.Slices.entries(r, es), ns, b, Ro.Sent.with(lent, m)) == reads(es, ns, b, Some{Ro.Sent{g2, lents(r, lent)}}) : Maybe<&2, Ro.Sent>}:
  match m:
    case Some{+g}:
      ih(g)(h)
    case None{}:
      K.none.some(Ro.Blocks(), {reads(L.Slices.entries(r, es), ns, b, None{}) == reads(es, ns, b, Some{Ro.Sent{g2, lents(r, lent)}}) : Maybe<&2, Ro.Sent>}, g2, Equal.trans(Maybe<&2, Ro.Blocks()>, None{}, Bl.adds(r, ns, b, None{}), Some{g2}, Bl.adds.none(r, ns, b), h))

# LAW: the blocks of a cut are read
def slices(ss: Bl.Slices(), +es: List<&2, Ro.Entry>, +ns: Bo.Names, +b: Bytes(), +g: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +g2: Ro.Blocks(), h: {Bl.adds(ss, ns, b, Some{g}) == Some{g2} : Maybe<&2, Ro.Blocks()>}, a: All(ss, b)) ->
  {reads(L.Slices.entries(ss, es), ns, b, Some{Ro.Sent{g, lent}}) == reads(es, ns, b, Some{Ro.Sent{g2, lents(ss, lent)}}) : Maybe<&2, Ro.Sent>}:
  match ss a:
    case Nil{} _:
      Equal.cong(Maybe<&2, Ro.Blocks()>, Maybe<&2, Ro.Sent>, z => reads(es, ns, b, Ro.Sent.with(lent, z)), Some{g}, Some{g2}, h)
    case Con{Ro.Slice{+c, +ks, L.Body{+n, +size}}, +r} Tuple{e, a2}:
      %Equal.sym(MB(), at(b, U32.to_nat(n), size), Tr.Tree.get(~T.Bytes(), b, n), e) : {reads(L.Slices.entries(r, es), ns, b, Ro.Sent.with(Con{Ro.Spot{U32.to_nat(n), size}, lent}, Ro.Blocks.add(ns, g, c, ks, _))) == reads(es, ns, b, Some{Ro.Sent{g2, lents(r, Con{Ro.Spot{U32.to_nat(n), size}, lent})}}) : Maybe<&2, Ro.Sent>}
      next(Ro.Blocks.add(ns, g, c, ks, Tr.Tree.get(~T.Bytes(), b, n)), r, es, ns, b, Con{Ro.Spot{U32.to_nat(n), size}, lent}, g2, h, +g3 => h3 => slices(r, es, ns, b, g3, Con{Ro.Spot{U32.to_nat(n), size}, lent}, g2, h3, a2))

# Cells that are given up
# -----------------------

def gone(ks: L.Us(), +t: Ro.Blocks()) -> Ro.Blocks():
  match ks:
    case Nil{}:
      t
    case Con{+k, r}:
      gone(r, Ro.Table.del(~Bo.Item, t, k))

def retired(ks: L.Us(), +es: List<&2, Ro.Entry>, +ns: Bo.Names, +b: Bytes(), +g: Ro.Blocks(), +lent: List<&2, Ro.Spot>) -> {reads(L.Us.retire(ks, es), ns, b, Some{Ro.Sent{g, lent}}) == reads(es, ns, b, Some{Ro.Sent{gone(ks, g), lent}}) : Maybe<&2, Ro.Sent>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      retired(r, es, ns, b, Ro.Table.del(~Bo.Item, g, k), lent)

def pick.two(a: Bool, b: Bool, -m: Maybe<&2, Bo.Item>) -> {Tb.pick(Bo.Item, b, None{}, Tb.pick(Bo.Item, a, None{}, m)) == Tb.pick(Bo.Item, a || b, None{}, m) : Maybe<&2, Bo.Item>}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def gone.get(ks: L.Us(), +t: Ro.Blocks(), +j: U32) -> {Ro.Table.get(~Bo.Item, gone(ks, t), j) == Tb.pick(Bo.Item, I.has(ks, j), None{}, Ro.Table.get(~Bo.Item, t, j)) : Maybe<&2, Bo.Item>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      Equal.trans(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, gone(r, Ro.Table.del(~Bo.Item, t, k)), j), Tb.pick(Bo.Item, I.has(r, j), None{}, Ro.Table.get(~Bo.Item, Ro.Table.del(~Bo.Item, t, k), j)), Tb.pick(Bo.Item, U32.is_eq(k, j) || I.has(r, j), None{}, Ro.Table.get(~Bo.Item, t, j)), gone.get(r, Ro.Table.del(~Bo.Item, t, k), j),
        (%Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Table.del(~Bo.Item, t, k), j), Tb.pick(Bo.Item, U32.is_eq(k, j), None{}, Ro.Table.get(~Bo.Item, t, j)), Tb.table.del(~Bo.Item, t, k, j)) : {Tb.pick(Bo.Item, I.has(r, j), None{}, _) == Tb.pick(Bo.Item, U32.is_eq(k, j) || I.has(r, j), None{}, Ro.Table.get(~Bo.Item, t, j)) : Maybe<&2, Bo.Item>};
          pick.two(U32.is_eq(k, j), I.has(r, j), Ro.Table.get(~Bo.Item, t, j))))

def gone.once(ks: L.Us(), +t: Ro.Blocks(), h: Op.Once(~Bo.Item, t)) -> Op.Once(~Bo.Item, gone(ks, t)):
  match ks:
    case Nil{}:
      h
    case Con{+k, +r}:
      gone.once(r, Ro.Table.del(~Bo.Item, t, k), Op.once.del(~Bo.Item, t, k, h))

# One message after the other
# ---------------------------

def ent.app(es: List<&2, Ro.Entry>, fs: List<&2, Ro.Entry>) -> List<&2, Ro.Entry>:
  List.append(&2, Ro.Entry, es, fs)

def reads.none(es: List<&2, Ro.Entry>, -ns: Bo.Names, -b: Bytes()) -> {None{} == reads(es, ns, b, None{}) : Maybe<&2, Ro.Sent>}:
  match es:
    case Nil{}:
      {==}
    case Con{Ro.Entry.block{Ro.Spot{_, _}, _, _}, _}:
      {==}
    case Con{Ro.Entry.retire{_}, _}:
      {==}

def reads.app(es: List<&2, Ro.Entry>, +fs: List<&2, Ro.Entry>, +ns: Bo.Names, +b: Bytes(), s: Maybe<&2, Ro.Sent>) -> {reads(ent.app(es, fs), ns, b, s) == reads(fs, ns, b, reads(es, ns, b, s)) : Maybe<&2, Ro.Sent>}:
  match es s:
    case Nil{} None{}:
      {==}
    case Nil{} Some{Ro.Sent{_, _}}:
      {==}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} Some{Ro.Sent{+sent, +lent}}:
      reads.app(rest, fs, ns, b, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, at(b, a, n))))
    case Con{Ro.Entry.retire{+k}, +rest} Some{Ro.Sent{+sent, +lent}}:
      reads.app(rest, fs, ns, b, Some{Ro.Sent{Ro.Table.del(~Bo.Item, sent, k), lent}})
    case Con{Ro.Entry.block{Ro.Spot{_, _}, _, _}, _} None{}:
      reads.none(fs, ns, b)
    case Con{Ro.Entry.retire{_}, _} None{}:
      reads.none(fs, ns, b)

# The blocks that the cut takes have their sizes
# ----------------------------------------------

def Fits.at(m: Maybe<&2, L.Shape>, +b: Bytes(), +n: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{y}:
      Sized(b, n, W.Shape.size(y))

def Fits(-t: L.Dict(L.Shape), +b: Bytes()) -> Data:
  Ev.Every(n => Fits.at(Tr.Tree.get(~L.Shape, t, n), b, n))

def Job.ok(j: L.Job, +b: Bytes()) -> Data:
  match j:
    case L.Job.visit{_}:
      Unit
    case L.Job.emit{+n, x}:
      Sized(b, n, W.Shape.size(x))

def Jobs.ok(js: List<&2, L.Job>, +b: Bytes()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{j, r}:
      K.P2(Job.ok(j, b), Jobs.ok(r, b))

def visits(ns: L.Us(), +js: List<&2, L.Job>, +b: Bytes(), h: Jobs.ok(js, b)) -> Jobs.ok(L.Jobs.visit(ns, js), b):
  match ns:
    case Nil{}:
      h
    case Con{+n, +r}:
      Tuple{Unit{}, visits(r, js, b, h)}

def Cut.ok(c: L.Cut, +b: Bytes()) -> Data:
  match c:
    case L.Cut{_, rev, _}:
      All(rev, b)

# after one job
def Did(m: Maybe<&2, L.Cutting>, +b: Bytes()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{L.Cutting{js, c}}:
      K.P2(Jobs.ok(js, b), Cut.ok(c, b))

def weigh(f: Bool, -w: Nat, +n: U32, +x: L.Shape, +r: List<&2, L.Job>, c: L.Cut, +b: Bytes(), hx: Sized(b, n, W.Shape.size(x)), hr: Jobs.ok(r, b), hc: Cut.ok(c, b)) -> Did(L.Cut.weigh(f, w, n, x, r, c), b):
  match f c:
    case True{} L.Cut{_, _, _}:
      Tuple{visits(L.Shape.kids(x), Con{L.Job.emit{n, x}, r}, b, Tuple{hx, hr}), hc}
    case False{} _:
      Unit{}

def visit(has: Bool, x: Maybe<&2, L.Shape>, +n: U32, +r: List<&2, L.Job>, +c: L.Cut, +b: Bytes(), hx: Fits.at(x, b, n), hr: Jobs.ok(r, b), hc: Cut.ok(c, b)) -> Did(L.Cut.visit(has, x, n, r, c), b):
  match has x hx:
    case False{} Some{+y} e:
      weigh(Nat.is_le(L.Shape.weight(y), L.Cut.room(c)), L.Shape.weight(y), n, y, r, c, b, e, hr, hc)
    case False{} None{} _:
      Tuple{hr, hc}
    case True{} None{} _:
      Tuple{hr, hc}
    case True{} Some{_} _:
      Tuple{hr, hc}

def emit(c: L.Cut, +o: Bool, +n: U32, x: L.Shape, +b: Bytes(), hx: Sized(b, n, W.Shape.size(x)), hc: Cut.ok(c, b)) -> Cut.ok(L.Cut.emit(c, o, n, x), b):
  match c x:
    case L.Cut{_, _, _} L.Shape{_, _, _}:
      Tuple{hx, hc}

def cutting(f: Bool, +r: List<&2, L.Job>, +c: L.Cut, +b: Bytes(), hr: Jobs.ok(r, b), hc: Cut.ok(c, b)) -> Did(L.Cutting.if(f, L.Cutting{r, c}), b):
  match f:
    case True{}:
      Tuple{hr, hc}
    case False{}:
      Unit{}

def step(j: L.Job, +r: List<&2, L.Job>, +t: L.Dict(L.Shape), +o: Bool, +slots: U32, +c: L.Cut, +b: Bytes(), +ht: Fits(t, b), hj: Job.ok(j, b), hr: Jobs.ok(r, b), hc: Cut.ok(c, b)) -> Did(L.Cut.step(j, r, t, o, slots, c), b):
  match j hj:
    case L.Job.visit{+n} _:
      visit(L.Dict.has(~U32, L.View.has(L.Cut.view(c)), n), Tr.Tree.get(~L.Shape, t, n), n, r, c, b, Ev.out(i => Fits.at(Tr.Tree.get(~L.Shape, t, i), b, i), ht, n), hr, hc)
    case L.Job.emit{+n, +x} e:
      cutting(o || U32.is_lt(L.View.next(L.Cut.view(c), o, n), slots), r, L.Cut.emit(c, o, n, x), b, hr, emit(c, o, n, x, b, e, hc))

def Done(m: Maybe<&2, L.Cut>, +b: Bytes()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{c}:
      Cut.ok(c, b)

def then(m: Maybe<&2, L.Cutting>, -nx: List<&2, L.Job> -> L.Cut -> Maybe<&2, L.Cut>, +b: Bytes(), h: Did(m, b), ih: @+js: List<&2, L.Job> -> @+c: L.Cut -> Jobs.ok(js, b) -> Cut.ok(c, b) -> Done(nx(js)(c), b)) -> Done(L.Cutting.then(m, nx), b):
  match m h:
    case None{} _:
      Unit{}
    case Some{L.Cutting{+js, +c}} Tuple{x, y}:
      ih(js)(c)(x)(y)

# LAW: all blocks of a cut have the size of their bytes
def go(n: Nat, js: List<&2, L.Job>, +t: L.Dict(L.Shape), +o: Bool, +slots: U32, +c: L.Cut, +b: Bytes(), +ht: Fits(t, b), hj: Jobs.ok(js, b), hc: Cut.ok(c, b)) -> Done(L.Cut.go(n, js, t, o, slots, c), b):
  match n js hj:
    case 0n Nil{} _:
      hc
    case 1n+_ Nil{} _:
      hc
    case 0n Con{_, _} _:
      Unit{}
    case 1n+(+m) Con{+j, +r} Tuple{x, y}:
      then(L.Cut.step(j, r, t, o, slots, c), more => d => L.Cut.go(m, more, t, o, slots, d), b, step(j, r, t, o, slots, c, b, ht, x, y, hc), +js => +d => u => v => go(m, js, t, o, slots, d, b, ht, u, v))

# the order does not matter
def all.app(ss: Bl.Slices(), +ts: Bl.Slices(), +b: Bytes(), h: All(ss, b), g: All(ts, b)) -> All(List.append(&2, Ro.Slice<L.Body>, ss, ts), b):
  match ss h:
    case Nil{} _:
      g
    case Con{Ro.Slice{_, _, L.Body{_, _}}, +r} Tuple{x, y}:
      Tuple{x, all.app(r, ts, b, y, g)}

def all.rev(ss: Bl.Slices(), +ts: Bl.Slices(), +b: Bytes(), h: All(ss, b), g: All(ts, b)) -> All(List.reverse.go(&2, Ro.Slice<L.Body>, ss, ts), b):
  match ss h:
    case Nil{} _:
      g
    case Con{Ro.Slice{+c, +ks, L.Body{+n, +size}}, +r} Tuple{x, y}:
      all.rev(r, Con{Ro.Slice{c, ks, L.Body{n, size}}, ts}, b, y, Tuple{x, g})

# the sizes in a link
type Sz is Data:
  Sz{l: L.Link, h: I.Ranks(), b: Bytes()}

def sizes.know(q: Sz) -> Data:
  match q:
    case Sz{l, h, b}:
      K.P2(Ev.Every(n => Re.Node.of(Re.seen(l), Re.users(l, n), Re.Held{h, Nil{}}, n)), Weighs(h, b))

def sizes.goal(q: Sz, +n: U32) -> Data:
  match q:
    case Sz{l, _, +b}:
      Fits.at(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), b, n)

def fits.of(m: Maybe<&2, L.Shape>, +b: Bytes(), +h: I.Ranks(), +n: U32, -u: Nat, +hw: Weighs(h, b), k: W.Node.is(m, Tr.Tree.get(~Nat, h, n), u)) -> Fits.at(m, b, n):
  match m k:
    case None{} _:
      Unit{}
    case Some{+y} Tuple{_, e}:
      sized(b, h, n, W.Shape.size(y), hw, e)

def node.fst(-l: L.Link, +h: I.Ranks(), +n: U32, k: Re.Node.of(Re.seen(l), Re.users(l, n), Re.Held{h, Nil{}}, n)) -> W.Node.is(Re.shape(Re.seen(l), n), Tr.Tree.get(~Nat, h, n), Re.others(Re.seen(l), Re.owed(Re.Held{h, Nil{}}, Re.users(l, n), n), n)):
  match k:
    case Tuple{a, _}:
      a

def sizes.each(+q: Sz, +k: sizes.know(q), +n: U32) -> sizes.goal(q, n):
  match q k:
    case Sz{+l, +h, +b} Tuple{+a, +w}:
      fits.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), b, h, n, Re.others(Re.seen(l), Re.owed(Re.Held{h, Nil{}}, Re.users(l, n), n), n), w, node.fst(l, h, n, Ev.out(j => Re.Node.of(Re.seen(l), Re.users(l, j), Re.Held{h, Nil{}}, j), a, n)))

def sizes(+l: L.Link, +h: I.Ranks(), +b: Bytes(), -p: Nat, -o: Nat, r: Rs.Rest(l, Re.Held{h, Nil{}}, p, o), +w: Weighs(h, b)) -> Fits(L.Link.shapes(l), b):
  match r:
    case Tuple{Tuple{_, Tuple{+a, _}}, _}:
      Ev.in(~Sz, ~sizes.know, ~sizes.goal, ~sizes.each, Sz{l, h, b}, Tuple{a, w})

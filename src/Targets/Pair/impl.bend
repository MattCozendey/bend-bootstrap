import Base
import ../../Shared/shared.bend as Sd
import ../../Shared/bittree.bend as Bt
import ../../Shared/leaf.bend as Lf
import ../../Shared/tree.bend as Tr
import ../../Shared/tree_nat.bend as Tn
import ../shared/reach.bend as R
import ./Model/host.bend as H
import ./Model/impl.bend as F
import ../shared/target.bend as T

def Key() -> Data:
  Word(64n)

def Key.of(n: Nat) -> Key():
  Sd.Word.from_nat(64n, n)

def Key.n(k: Key()) -> Nat:
  Word.to_nat(64n, k)

def Index.get(~V: Data, t: Bt.BitTree<V>, k: Key()) -> Maybe<&2, V>:
  Bt.BitTree.get(V, 64n, k, t)

def Index.set(~V: Data, t: Bt.BitTree<V>, k: Key(), v: V) -> Bt.BitTree<V>:
  Bt.BitTree.set(V, 64n, k, v, t)

def Index.del(~V: Data, t: Bt.BitTree<V>, k: Key()) -> Bt.BitTree<V>:
  Bt.BitTree.del(V, 64n, k, t)

# Header on a published node. Only these bounded child references are followed
# by the transfer layer. The remainder is private to the value protocol.
type Edges is Data:
  Edges.none{}
  Edges.one{a: Key()}
  Edges.two{a: Key(), b: Key()}

type Tree is Data:
  Tree.empty{}
  Tree.node{k: Key(), version: Nat, site: H.Range, a: Tree, b: Tree}

type Part is Data:
  Part{k: Key(), dirty: Bool, version: Nat, site: H.Range, edges: Edges, sealed: Tree}

type Publication is Data:
  Publication{blocks: Bt.MonTree<Nat, Part>, clock: Nat, epoch: Nat}

def Graph() -> Data:
  Publication

def Graph.new() -> Graph():
  Publication{Bt.MonTree.none{}, 0n, 0n}

def Part.dirty(p: Part) -> Nat:
  match p:
    case Part{_, b, _, _, _, _}:
      Bool.pick(Nat, b, 1n, 0n)

def Graph.count(t: Graph()) -> Nat:
  match t:
    case Publication{blocks, _, _}:
      Bt.MonTree.measure(~Nat, ~Part, ~0n, ~Part.dirty, blocks)

def Graph.changed(t: Graph()) -> Bool:
  Nat.is_lt(0n, Graph.count(t))

def Graph.at(t: Graph(), k: Key()) -> Maybe<&2, Part>:
  match t:
    case Publication{blocks, _, _}:
      Bt.MonTree.get(Nat, Part, 64n, k, blocks)

# A physical range can change without reusing this publication's version.
def Graph.version(old: Maybe<&2, Part>, epoch: Nat) -> Nat:
  match old:
    case None{}:
      epoch
    case Some{Part{_, _, v, _, _, _}}:
      1n+v

def Graph.replace(t: Graph(), k: Key(), x: Part) -> Graph():
  match t:
    case Publication{blocks, clock, epoch}:
      Publication{Bt.MonTree.set(~Nat, ~Part, ~0n, ~Part.dirty, ~Nat.add, 64n, k, x, blocks), clock, epoch}

# A zero-sized range retires the key. Reuse starts above every earlier version.
def Graph.edit(t: Graph(), +k: Key(), site: H.Range, edges: Edges, old: Maybe<&2, Part>) -> Graph():
  match t site:
    case Publication{blocks, +clock, _} H.Range{_, _, _, 0n}:
      Publication{Bt.MonTree.del(~Nat, ~Part, ~0n, ~Part.dirty, ~Nat.add, 64n, k, blocks), clock, clock}
    case Publication{blocks, clock, +epoch} here:
      Graph.replace(Publication{blocks, 1n+clock, epoch}, k,
        Part{k, True{}, Graph.version(old, epoch), here, edges, Tree.empty{}})

def Graph.write(+g: Graph(), +k: Key(), site: H.Range, edges: Edges) -> Graph():
  Graph.edit(g, k, site, edges, Graph.at(g, k))

type Update is Data:
  Update{k: Key(), site: H.Range, edges: Edges}

def Updates() -> Data:
  List<&2, Update>

# New records carry only a key and up to two child keys in their headers.
# A retirement carries just the key. Field.read rejects non-canonical encodings.
type KeyTail is Data:
  KeyTail{key: Key(), tail: T.Bytes()}

def Key.checked(+k: Key(), n: Nat, tail: T.Bytes()) -> Maybe<&2, KeyTail>:
  Bool.pick(Maybe<&2, KeyTail>, Nat.is_eq(Key.n(k), n), Some{KeyTail{k, tail}}, None{})

def Key.read(f: Maybe<&2, F.Field>) -> Maybe<&2, KeyTail>:
  match f:
    case Some{F.Field{+n, more}}:
      Key.checked(Key.of(n), n, more)
    case None{}:
      None{}

def Edges.put(e: Edges, tail: T.Bytes()) -> T.Bytes():
  match e:
    case Edges.none{}:
      F.Field.put(0n, tail)
    case Edges.one{a}:
      F.Field.put(1n, F.Field.put(Key.n(a), tail))
    case Edges.two{a, b}:
      F.Field.put(2n, F.Field.put(Key.n(a), F.Field.put(Key.n(b), tail)))

def Edges.second(a: Key(), f: Maybe<&2, KeyTail>) -> Maybe<&2, Edges>:
  match f:
    case Some{KeyTail{b, Nil{}}}:
      Some{Edges.two{a, b}}
    case _:
      None{}

def Edges.first(two: Bool, f: Maybe<&2, KeyTail>) -> Maybe<&2, Edges>:
  match two f:
    case False{} Some{KeyTail{a, Nil{}}}:
      Some{Edges.one{a}}
    case True{} Some{KeyTail{a, rest}}:
      Edges.second(a, Key.read(F.Field.read(rest)))
    case _ _:
      None{}

def Edges.of(f: Maybe<&2, F.Field>) -> Maybe<&2, Edges>:
  match f:
    case Some{F.Field{0n, Nil{}}}:
      Some{Edges.none{}}
    case Some{F.Field{1n, rest}}:
      Edges.first(False{}, Key.read(F.Field.read(rest)))
    case Some{F.Field{2n, rest}}:
      Edges.first(True{}, Key.read(F.Field.read(rest)))
    case _:
      None{}

def Update.read(+site: H.Range, f: Maybe<&2, KeyTail>) -> Maybe<&2, Update>:
  match site f:
    case H.Range{_, _, _, 0n} Some{KeyTail{k, Nil{}}}:
      Some{Update{k, site, Edges.none{}}}
    case H.Range{_, _, _, 1n+_} Some{KeyTail{k, rest}}:
      Maybe.map(&2, Edges, Update, e => Update{k, site, e}, Edges.of(F.Field.read(rest)))
    case _ _:
      None{}

def Updates.cons(head: Maybe<&2, Update>, tail: Maybe<&2, Updates()>) -> Maybe<&2, Updates()>:
  match head tail:
    case Some{x} Some{xs}:
      Some{Con{x, xs}}
    case _ _:
      None{}

def Updates.read(parts: List<&2, H.Part>) -> Maybe<&2, Updates()>:
  match parts:
    case Nil{}:
      Some{Nil{}}
    case Con{H.Part{site, header}, rest}:
      Updates.cons(Update.read(site, Key.read(F.Field.read(header))), Updates.read(rest))

# Keep the site once. The graph owns the reference until first publication.
# After that the pool releases it when the last reference disappears.
def Change.drop(old: Maybe<&2, Part>, drops: List<&2, H.Range>) -> List<&2, H.Range>:
  match old:
    case Some{Part{_, True{}, _, site, _, _}}:
      Con{site, drops}
    case _:
      drops

def Change.update(site: H.Range, old: Maybe<&2, Part>, change: H.Change) -> H.Change:
  match site change:
    case H.Range{_, _, _, 0n} H.Change{keep, drop}:
      H.Change{keep, Change.drop(old, drop)}
    case here H.Change{keep, drop}:
      H.Change{Con{here, keep}, Change.drop(old, drop)}

type Applied is Data:
  Applied{graph: Graph(), change: H.Change}

def Updates.batch(us: Updates(), +g: Graph(), change: H.Change) -> Applied:
  match us:
    case Nil{}:
      Applied{g, change}
    case Con{Update{+k, +site, e}, rest}:
      +old = Graph.at(g, k)
      Updates.batch(rest, Graph.edit(g, k, site, e, old), Change.update(site, old, change))

def Applied.graph(result: Applied) -> Graph():
  match result:
    case Applied{t, _}:
      t

def Updates.apply(us: Updates(), g: Graph()) -> Graph():
  Applied.graph(Updates.batch(us, g, H.Change{Nil{}, Nil{}}))

# On shutdown only unpublished sites still belong to the graph.
def Graph.pending(blocks: Bt.MonTree<Nat, Part>, tail: List<&2, H.Range>) -> List<&2, H.Range>:
  match blocks:
    case Bt.MonTree.leaf{p}:
      Change.drop(Some{p}, tail)
    case Bt.MonTree.node{1n+_, lo, hi}:
      Graph.pending(hi, Graph.pending(lo, tail))
    case _:
      tail

def Graph.end(g: Graph(), change: H.Change) -> H.Change:
  match g change:
    case Publication{blocks, _, _} H.Change{keep, drop}:
      H.Change{keep, Graph.pending(blocks, drop)}

def Updates.empty(us: Updates()) -> Bool:
  match us:
    case Nil{}:
      True{}
    case Con{Update{_, H.Range{_, _, _, 0n}, _}, rest}:
      Updates.empty(rest)
    case _:
      False{}

type Chunk is Data:
  Chunk{cell: Nat, key: Key(), version: Nat, site: H.Range}

def Delta() -> Data:
  Maybe<&2, Lf.Leaf<Chunk>>

def Delta.plus(a: Delta(), b: Delta()) -> Delta():
  match a b:
    case None{} y:
      y
    case x None{}:
      x
    case Some{x} Some{y}:
      Some{Lf.Leaf.two{x, y}}

def Graph.tree(m: Maybe<&2, Part>) -> Tree:
  match m:
    case Some{Part{_, False{}, _, _, _, t}}:
      t
    case _:
      Tree.empty{}

def Graph.public(g: Graph(), k: Key()) -> Tree:
  Graph.tree(Graph.at(g, k))

def Graph.seal(+g: Graph(), k: Key(), v: Nat, site: H.Range, e: Edges) -> Tree:
  match e:
    case Edges.one{a}:
      Tree.node{k, v, site, Graph.public(g, a), Tree.empty{}}
    case Edges.two{a, b}:
      Tree.node{k, v, site, Graph.public(g, a), Graph.public(g, b)}
    case _:
      Tree.node{k, v, site, Tree.empty{}, Tree.empty{}}

def Graph.children(send: Key() -> Graph() -> Graph(), second: Key() -> Graph() -> Graph(), e: Edges, g: Graph()) -> Graph():
  match e:
    case Edges.one{a}:
      send(a, g)
    case Edges.two{a, b}:
      second(b, send(a, g))
    case _:
      g

def Graph.publish(+k: Key(), +v: Nat, +site: H.Range, +e: Edges, +g: Graph()) -> Graph():
  Graph.replace(g, k, Part{k, False{}, v, site, e, Graph.seal(g, k, v, site, e)})

def Graph.read(g: Graph(), +k: Key(), m: Maybe<&2, Part>, send: Key() -> Graph() -> Graph(), second: Key() -> Graph() -> Graph()) -> Graph():
  match m:
    case Some{Part{_, True{}, +v, +site, +e, _}}:
      clean = Graph.replace(g, k, Part{k, False{}, v, site, e, Tree.empty{}})
      Graph.publish(k, v, site, e, Graph.children(send, second, e, clean))
    case _:
      g

# Mark each dirty node clean before visiting children, then retain its sealed children.
def Graph.send(left: Nat, +k: Key(), +g: Graph()) -> Graph():
  match left:
    case 0n:
      g
    case 1n++n:
      Graph.read(g, k, Graph.at(g, k), a => t => Graph.send(n, a, t), b => t => Graph.send(n, b, t))

def Graph.give(k: Key(), +t: Graph()) -> Graph():
  Graph.send(Graph.count(t), k, t)

type Root is Data:
  Root{at: Key(), graph: Graph(), access: R.Reach}

def Root.give(owner: H.Side, l: R.Links, +k: Key(), graph: Graph()) -> Root:
  Root{k, Graph.give(k, graph), H.Reach.from(l, owner)}

def Root.graph(h: Root) -> Graph():
  match h:
    case Root{_, t, _}:
      t

def Root.at(h: Root) -> Key():
  match h:
    case Root{k, _, _}:
      k

def Root.access(h: Root) -> R.Reach:
  match h:
    case Root{_, _, r}:
      r
# Every immutable reply version has a local cache cell. These labels
# follow only the published DAG. They carry no payload or address.
type CacheTag is Data:
  CacheTag.none{}
  CacheTag.at{slot: Nat, version: Nat, first: CacheTag, second: CacheTag}

def CacheTag.slot(t: CacheTag, k: Key()) -> Nat:
  match t:
    case CacheTag.at{slot, _, _, _}:
      slot
    case CacheTag.none{}:
      Key.n(k)

def CacheTag.first(t: CacheTag) -> CacheTag:
  match t:
    case CacheTag.at{_, _, a, _}:
      a
    case CacheTag.none{}:
      CacheTag.none{}

def CacheTag.second(t: CacheTag) -> CacheTag:
  match t:
    case CacheTag.at{_, _, _, b}:
      b
    case CacheTag.none{}:
      CacheTag.none{}

# An incoming reference comes from a ready ticket, an immutable
# parent edge, or the current publication of this key.
type Eviction is Data:
  Eviction{slot: Nat, key: Key(), generation: Nat, site: H.Range}

def Eviction.of(old: Maybe<&2, Chunk>, tail: List<&2, Eviction>) -> List<&2, Eviction>:
  match old:
    case Some{Chunk{i, k, v, site}}:
      Con{Eviction{i, k, v, site}, tail}
    case None{}:
      tail

type Pool is Data:
  Pool{current: Bt.BitTree<CacheTag>, refs: Tr.Tree<Nat>, next: Nat, free: List<&2, Nat>, sites: Tr.Tree<Maybe<&2, Chunk>>, pending: List<&2, Eviction>}

def Pool.new() -> Pool:
  Pool{Bt.BitTree.none{}, Tr.Tree.none{}, 0n, Nil{}, Tr.Tree.none{}, Nil{}}

def Pool.peek(p: Pool, k: Key()) -> CacheTag:
  match p:
    case Pool{current, _, _, _, _, _}:
      Maybe.default(&2, CacheTag, Index.get(~CacheTag, current, k), CacheTag.none{})

def Pool.count(p: Pool, i: Nat) -> Nat:
  match p:
    case Pool{_, refs, _, _, _, _}:
      Tn.Tree.nat.at(~Nat, ~0n, refs, i)

def Pool.set(p: Pool, i: Nat, count: Nat) -> Pool:
  match p:
    case Pool{current, refs, n, free, sites, pending}:
      Pool{current, Tn.Tree.nat.set(~Nat, ~0n, refs, i, count), n, free, sites, pending}

def Pool.free(p: Pool, +i: Nat) -> Pool:
  match p:
    case Pool{current, refs, n, free, +sites, pending}:
      Pool{current, Tn.Tree.nat.set(~Nat, ~0n, refs, i, 0n), n, Con{i, free},
        Tn.Tree.nat.set(~Maybe<&2, Chunk>, ~None{}, sites, i, None{}), Eviction.of(Tn.Tree.nat.get(~Chunk, sites, i), pending)}

def Pool.drop(s: Pool, i: Nat, count: Nat, last: Pool -> Pool) -> Pool:
  match count:
    case 1n:
      last(Pool.free(s, i))
    case 2n+m:
      Pool.set(s, i, 1n+m)
    case _:
      s

def Pool.release(tag: CacheTag, +s: Pool) -> Pool:
  match tag:
    case CacheTag.none{}:
      s
    case CacheTag.at{+i, _, a, b}:
      Pool.drop(s, i, Pool.count(s, i), rest => Pool.release(b, Pool.release(a, rest)))

def Pool.expire(p: Pool, +k: Key()) -> Pool:
  match p:
    case Pool{+current, refs, n, free, sites, pending}:
      Pool.release(Maybe.default(&2, CacheTag, Index.get(~CacheTag, current, k), CacheTag.none{}),
        Pool{Index.del(~CacheTag, current, k), refs, n, free, sites, pending})

def Pool.retire(us: Updates(), p: Pool) -> Pool:
  match us:
    case Nil{}:
      p
    case Con{Update{k, _, _}, rest}:
      Pool.retire(rest, Pool.expire(p, k))

def Pool.end(map: Bt.BitTree<CacheTag>, s: Pool) -> Pool:
  match map:
    case Bt.BitTree.none{}:
      s
    case Bt.BitTree.leaf{tag}:
      Pool.release(tag, s)
    case Bt.BitTree.node{a, b}:
      Pool.end(b, Pool.end(a, s))

def Pool.unpublish(s: Pool) -> Pool:
  match s:
    case Pool{current, refs, n, free, sites, pending}:
      Pool.end(current, Pool{Bt.BitTree.none{}, refs, n, free, sites, pending})

# The host must see every drop, even when a receiver never saw that cache slot.
def Eviction.drops(es: List<&2, Eviction>, tail: List<&2, H.Range>) -> List<&2, H.Range>:
  match es:
    case Nil{}:
      tail
    case Con{Eviction{_, _, _, site}, rest}:
      Eviction.drops(rest, Con{site, tail})

type Released is Data:
  Released{pool: Pool, notes: List<&2, Eviction>, change: H.Change}

def Pool.take(s: Pool, change: H.Change) -> Released:
  match s change:
    case Pool{current, refs, n, free, sites, +notes} H.Change{keep, drop}:
      Released{Pool{current, refs, n, free, sites, Nil{}}, notes, H.Change{keep, Eviction.drops(notes, drop)}}

type Pinned is Data:
  Pinned{pool: Pool, tag: CacheTag}

def Pool.install(current: Bt.BitTree<CacheTag>, refs: Tr.Tree<Nat>, n: Nat, free: List<&2, Nat>, +k: Key(), +i: Nat, +tag: CacheTag,
  sites: Tr.Tree<Maybe<&2, Chunk>>, pending: List<&2, Eviction>, v: Nat, site: H.Range) -> Pinned:
  Pinned{Pool{Index.set(~CacheTag, current, k, tag), Tn.Tree.nat.set(~Nat, ~0n, refs, i, 2n), n, free,
    Tn.Tree.nat.add(~Chunk, sites, i, Chunk{i, k, v, site}), pending}, tag}

def Pool.claim(k: Key(), +v: Nat, site: H.Range, a: CacheTag, right: Pinned) -> Pinned:
  match right:
    case Pinned{Pool{current, refs, +n, Nil{}, sites, pending}, b}:
      Pool.install(current, refs, 1n+n, Nil{}, k, n, CacheTag.at{n, v, a, b}, sites, pending, v, site)
    case Pinned{Pool{current, refs, n, Con{+i, rest}, sites, pending}, b}:
      Pool.install(current, refs, n, rest, k, i, CacheTag.at{i, v, a, b}, sites, pending, v, site)

def Pool.next(k: Key(), v: Nat, site: H.Range, left: Pinned, right: Pool -> Pinned) -> Pinned:
  match left:
    case Pinned{s, a}:
      Pool.claim(k, v, site, a, right(s))

def Pool.hit(old: CacheTag, v: Nat) -> Bool:
  match old:
    case CacheTag.none{}:
      False{}
    case CacheTag.at{_, u, _, _}:
      Nat.is_eq(u, v)

def Pool.enter(+s: Pool, +old: CacheTag, hit: Bool, fresh: Pool -> Pinned) -> Pinned:
  match old hit:
    case CacheTag.at{+i, _, _, _} True{}:
      Pinned{Pool.set(s, i, 1n+Pool.count(s, i)), old}
    case _ _:
      fresh(Pool.release(old, s))

def Pool.pin(t: Tree, +s: Pool) -> Pinned:
  match t:
    case Tree.empty{}:
      Pinned{s, CacheTag.none{}}
    case Tree.node{+k, +v, site, a, b}:
      +old = Pool.peek(s, k)
      Pool.enter(s, old, Pool.hit(old, v), fresh =>
        Pool.next(k, v, site, Pool.pin(a, fresh), tail => Pool.pin(b, tail)))

# Physical slots of the incremental program
# =========================================
#
# The source calls a function by name. Before linking, substitute the stable
# name of its slot. A move changes the words of its callers, never the price
# of a call. The machine still sees direct addresses.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/bittree.bend as Bt
import ../../../Shared/ctrl.bend as Ct
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../shared/backend.bend as Be
import ../../shared/homes.bend as Hm
import ../Code/impl.bend as Cd
import ../Build/impl.bend as Bui
import ./impl.bend as Lk

# A function owns a range of consecutive pieces. Each reference has one
# piece, between two runs of other words. A call can thus be repaired without
# even reading the rest of its caller. Width and pieces stay fixed on reuse.
type Cell is Data:
  Cell{index: Nat, width: Nat, pieces: Nat, body: Maybe<&2, Cd.Body>}

type Size is Data:
  Size{gap: Nat, total: Nat, live: Nat, top: Nat}

def Table() -> Data:
  Bt.MonTree<Size, Cell>

def Cell.size(c: Cell) -> Size:
  match c:
    case Cell{_, +n, _, None{}}:
      Size{n, n, 0n, 8n}
    case Cell{_, n, _, Some{Cd.Body{_, k, m, _}}}:
      Size{0n, n, U32.to_nat(m), Nat.max(k, 8n)}

def Size.join(l: Size, r: Size) -> Size:
  match l r:
    case Size{a, b, c, d} Size{e, f, g, h}:
      Size{Nat.max(a, e), Nat.add(b, f), Nat.add(c, g), Nat.max(d, h)}

def Table.size(t: Table()) -> Size:
  Bt.MonTree.measure(~Size, ~Cell, ~Size{0n, 0n, 0n, 8n}, ~Cell.size, t)

def Table.set.u32(t: Table(), i: U32, c: Cell) -> Table():
  match i:
    case U32{w}:
      Bt.MonTree.set(~Size, ~Cell, ~Size{0n, 0n, 0n, 8n}, ~Cell.size, ~Size.join, 32n, w, c, t)

def Table.get.u32(t: Table(), i: U32) -> Maybe<&2, Cell>:
  match i:
    case U32{w}:
      Bt.MonTree.get(Size, Cell, 32n, w, t)

def Size.room(s: Size, n: Nat) -> Bool:
  match s:
    case Size{gap, _, _, _}:
      Nat.is_le(Nat.max(1n, n), gap)

# A free range can lack piece indices even when its words fit. Inspect one
# candidate only. An unsuccessful search appends without walking all holes.
def Table.find(t: Table(), +n: Nat, +pieces: Nat) -> Maybe<&2, Cell>:
  match t:
    case Bt.MonTree.node{_, +l, r}:
      Ct.If(~Maybe<&2, Cell>, Size.room(Table.size(l), n), u => Table.find(l, n, pieces), u => Table.find(r, n, pieces))
    case Bt.MonTree.leaf{Cell{j, w, +p, None{}}}:
      Bool.pick(Maybe<&2, Cell>, Nat.is_le(pieces, p), Some{Cell{j, w, p, None{}}}, None{})
    case _:
      None{}

# Pending writes and reverse edges
# --------------------------------
#
# The prefix sums count the entire reservation at its first piece. Only a
# first piece is a valid destination. Repartitioning inside an allocation
# cannot change the address of a later function.

type Fragment is Data:
  Fragment{index: Nat, reserved: Nat, top: Nat, words: List<&2, Cd.Word32>}

def Changes() -> Data:
  Bt.BitTree<Fragment>

def Callers() -> Data:
  Nm.Trie<Changes()>

def Callers.get(cs: Callers(), k: List<&2, Word(8n)>) -> Changes():
  Maybe.default(&2, Changes(), Nm.Trie.get(Changes(), k, cs), Bt.BitTree.none{})

def Changes.keep(t: Changes()) -> Maybe<&2, Changes()>:
  match t:
    case Bt.BitTree.none{}:
      None{}
    case t0:
      Some{t0}

def Changes.del(i: U32, t: Changes()) -> Maybe<&2, Changes()>:
  match i:
    case U32{w}:
      Changes.keep(Bt.BitTree.del(Fragment, 32n, w, t))

def Callers.drop(ws: List<&2, Cd.Word32>, +j: Nat, +cs: Callers()) -> Callers():
  match ws:
    case Nil{}:
      cs
    case Con{Cd.Word32.fn{f}, rest}:
      +k = Lk.Fn.key(f)
      Callers.drop(rest, 1n+1n+j, Nm.Trie.set(Changes(), k, Changes.del(U32.from_nat(1n+j), Callers.get(cs, k)), cs))
    case Con{_, rest}:
      Callers.drop(rest, j, cs)

def Pieces.count(ws: List<&2, Cd.Word32>, n: Nat) -> Nat:
  match ws:
    case Nil{}:
      n
    case Con{Cd.Word32.fn{_}, rest}:
      Pieces.count(rest, 1n+1n+n)
    case Con{_, rest}:
      Pieces.count(rest, n)

def Changes.set(t: Changes(), +i: Nat, n: Nat, top: Nat, ws: List<&2, Cd.Word32>) -> Changes():
  Bt.BitTree.set32(Fragment, t, U32.from_nat(i), Fragment{i, n, top, ws})

def Changes.clear(n: Nat, +i: Nat, t: Changes()) -> Changes():
  match n:
    case 0n:
      t
    case 1n+p:
      Changes.clear(p, 1n+i, Changes.set(t, i, 0n, 0n, Nil{}))

def Changes.pad(n: Nat) -> List<&2, Cd.Word32>:
  List.replicate(Cd.Word32, n, Cd.Word32.k{0})

type Writes is Data:
  Writes{callers: Callers(), changes: Changes()}

def Writes.site(+j: Nat, +f: Nt.Fn, +cs: Callers(), t: Changes()) -> Writes:
  +k = Lk.Fn.key(f)
  +site : Fragment = Fragment{j, 0n, 0n, [Cd.Word32.fn{f}]}
  +i = U32.from_nat(j)
  +next = Bt.BitTree.set32(Fragment, Callers.get(cs, k), i, site)
  Writes{Nm.Trie.set(Changes(), k, Some{next}, cs), Bt.BitTree.set32(Fragment, t, i, site)}

# rev contains the literal run in reverse order. Padding follows all words,
# including the constant pool. Empty pieces clear stale tails on reuse.
def Writes.words(ws: List<&2, Cd.Word32>, rev: List<&2, Cd.Word32>, +j: Nat, width: Nat, top: Nat, padding: Nat, unused: Nat, out: Writes) -> Writes:
  match ws out:
    case Nil{} Writes{cs, t}:
      +last = List.reverse.go(&2, Cd.Word32, rev, Changes.pad(padding))
      Writes{cs, Changes.clear(unused, 1n+j, Changes.set(t, j, width, top, last))}
    case Con{Cd.Word32.fn{f}, rest} Writes{cs, t}:
      +run = Changes.set(t, j, width, top, List.reverse(&2, Cd.Word32, rev))
      Writes.words(rest, Nil{}, 1n+1n+j, 0n, 0n, padding, unused, Writes.site(1n+j, f, cs, run))
    case Con{w, rest} next:
      Writes.words(rest, Con{w, rev}, j, width, top, padding, unused, next)

type Store is Data:
  Store{names: Nm.Trie<Nat>, callers: Callers(), table: Table(), count: Nat}

def Store.none() -> Store:
  Store{Nm.Trie.empty{}, Nm.Trie.empty{}, Bt.MonTree.none{}, 0n}

def Store.find.at(i: Maybe<&2, Nat>, t: Table()) -> Maybe<&2, Cell>:
  match i:
    case None{}:
      None{}
    case Some{j}:
      Table.get.u32(t, U32.from_nat(j))

def Store.find(s: Store, k: List<&2, Word(8n)>) -> Maybe<&2, Cell>:
  match s:
    case Store{names, _, t, _}:
      Store.find.at(Nm.Trie.get(Nat, k, names), t)

type Relocation is Data:
  Relocation{store: Store, dirty: Changes()}
  Relocation.duplicate{}

# On a move, the new address dirties the sites. On a deletion they need
# repair here, since no new address follows.
def Relocation.free(c: Maybe<&2, Cell>, removed: Bool, d: Relocation) -> Relocation:
  match c d:
    case Some{Cell{+j, +n, +p, Some{Cd.Body{f, _, _, ws}}}} Relocation{Store{names, cs, t, count}, +js}:
      +k = Lk.Fn.key(f)
      +rest = Callers.drop(ws, j, cs)
      +dirty = Ct.If(~Changes(), removed, u => Bt.BitTree.merge(~Fragment, ~(x => y => x), js, Callers.get(rest, k)), u => js)
      +slot = Table.set.u32(t, U32.from_nat(j), Cell{j, n, p, None{}})
      +cleared = Changes.set(dirty, j, n, 0n, Changes.pad(n))
      Relocation{Store{Nm.Trie.set(Nat, k, None{}, names), rest, slot, count}, Changes.clear(Nat.sub(p, 1n), 1n+j, cleared)}
    case _ d0:
      d0

def Relocation.drop(bs: List<&2, Cd.Body>, d: Relocation) -> Relocation:
  match bs d:
    case Nil{} d0:
      d0
    case Con{b, rest} Relocation{+s, js}:
      Relocation.drop(rest, Relocation.free(Store.find(s, Lk.Body.key(b)), True{}, Relocation{s, js}))
    case _ Relocation.duplicate{}:
      Relocation.duplicate{}

def Relocation.written(names: Nm.Trie<Nat>, t: Table(), count: Nat, w: Writes) -> Relocation:
  match w:
    case Writes{cs, js}:
      Relocation{Store{names, cs, t, count}, js}

def Relocation.write(+j: Nat, +width: Nat, +pieces: Nat, b: Cd.Body, used: Nat, names: Nm.Trie<Nat>, cs: Callers(), t: Table(), count: Nat, js: Changes()) -> Relocation:
  match b:
    case Cd.Body{+f, +k, +n, +ws}:
      +slot : Cell = Cell{j, width, pieces, Some{Cd.Body{f, k, n, ws}}}
      Relocation.written(Nm.Trie.set(Nat, Lk.Fn.key(f), Some{j}, names), Table.set.u32(t, U32.from_nat(j), slot), count,
        Writes.words(ws, Nil{}, j, width, k, Nat.sub(width, U32.to_nat(n)), Nat.sub(pieces, used), Writes{cs, js}))

def Relocation.place(c: Maybe<&2, Cell>, b: Cd.Body, n: Nat, +p: Nat, s: Store, js: Changes()) -> Relocation:
  match c s:
    case Some{Cell{j, width, pieces, _}} Store{names, cs, t, count}:
      Relocation.write(j, width, pieces, b, p, names, cs, t, count, js)
    case None{} Store{names, cs, t, +count}:
      Relocation.write(count, n, p, b, p, names, cs, t, Nat.add(count, p), js)

# Keep incoming edges even when their source name was missing. A later edit
# may define the destination and must then repair its former zero words.
def Relocation.new(+b: Cd.Body, +p: Nat, d: Relocation) -> Relocation:
  match d:
    case Relocation.duplicate{}:
      Relocation.duplicate{}
    case Relocation{Store{+names, +cs, +t, count}, js}:
      +n = U32.to_nat(Lk.Body.size(b))
      +k = Lk.Body.key(b)
      +hole = Ct.If(~Maybe<&2, Cell>, Size.room(Table.size(t), n), u => Table.find(t, n, p), u => None{})
      Ct.If(~Relocation, Maybe.is_none(&2, Nat, Nm.Trie.get(Nat, k, names)),
        u => Relocation.place(hole, b, n, p, Store{names, cs, t, count},
          Bt.BitTree.merge(~Fragment, ~(x => y => x), js, Callers.get(cs, k))),
        u => Relocation.duplicate{})

def Relocation.put.at(c: Maybe<&2, Cell>, +b: Cd.Body, +p: Nat, d: Relocation) -> Relocation:
  match c d:
    case Some{Cell{+j, +width, +pieces, Some{Cd.Body{+f, +k, +m, +ws}}}} Relocation{Store{+names, +cs, +t, +count}, +js}:
      +old : Cell = Cell{j, width, pieces, Some{Cd.Body{f, k, m, ws}}}
      Ct.If(~Relocation, Nat.is_le(U32.to_nat(Lk.Body.size(b)), width) && Nat.is_le(p, pieces),
        u => Relocation.write(j, width, pieces, b, p, names, Callers.drop(ws, j, cs), t, count, js),
        u => Relocation.new(b, p, Relocation.free(Some{old}, False{}, Relocation{Store{names, cs, t, count}, js})))
    case _ d0:
      Relocation.new(b, p, d0)

def Body.pieces(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, _, _, ws}:
      Pieces.count(ws, 1n)

def Relocation.news(bs: List<&2, Cd.Body>, d: Relocation) -> Relocation:
  match bs:
    case Nil{}:
      d
    case Con{+b, rest}:
      Relocation.news(rest, Relocation.new(b, Body.pieces(b), d))

# A changed interface can make selection run again on a side whose
# symbolic code stays the same. Keep that side and its incoming edges.
def Word32.is_eq(x: Cd.Word32, y: Cd.Word32) -> Bool:
  match x y:
    case Cd.Word32.k{a} Cd.Word32.k{b}:
      U32.is_eq(a, b)
    case Cd.Word32.label{i} Cd.Word32.label{j}:
      Sd.Name.is_eq(i, j)
    case Cd.Word32.high{i, a} Cd.Word32.high{j, b}:
      U32.is_eq(a, b) && Sd.Name.is_eq(i, j)
    case Cd.Word32.fn{f} Cd.Word32.fn{g}:
      Nt.Fn.is_eq(f, g)
    case _ _:
      False{}

def Words.same(xs: List<&2, Cd.Word32>, ys: List<&2, Cd.Word32>, same: Bool) -> Bool:
  match xs ys same:
    case Nil{} Nil{} True{}:
      True{}
    case Con{x, as} Con{y, bs} True{}:
      Words.same(as, bs, Word32.is_eq(x, y))
    case _ _ _:
      False{}

def Relocation.replace(old: List<&2, Cd.Body>, new: List<&2, Cd.Body>, d: Relocation) -> Relocation:
  match old new d:
    case _ _ Relocation.duplicate{}:
      Relocation.duplicate{}
    case Nil{} Nil{} d0:
      d0
    case Nil{} Con{b, rest} d0:
      Relocation.news(Con{b, rest}, d0)
    case Con{b, rest} Nil{} d0:
      Relocation.drop(Con{b, rest}, d0)
    case Con{Cd.Body{+f, +a, +m, +ws}, +xs} Con{Cd.Body{+g, +k, +n, +vs}, +ys} Relocation{+s, +js}:
      +b : Cd.Body = Cd.Body{g, k, n, vs}
      +next : Relocation = Relocation{s, js}
      Ct.If(~Relocation, Nt.Fn.is_eq(f, g),
        u => Relocation.replace(xs, ys, Ct.If(~Relocation, Words.same(ws, vs, U32.is_eq(m, n) && Nat.is_eq(a, k)),
          v => next, v => Relocation.put.at(Store.find(s, Lk.Fn.key(f)), b, Body.pieces(b), next))),
        u => Relocation.news(Con{b, ys}, Relocation.drop(Con{Cd.Body{f, a, m, ws}, xs}, next)))

# Emission
# --------
#
# New ranges must reach Places.add in allocation order. Old pieces can be
# visited in either order. Duplicate writes to a site have already coalesced.

def Changes.old(t: Changes(), +limit: Nat, +r: List<&2, Fragment>) -> List<&2, Fragment>:
  match t:
    case Bt.BitTree.none{}:
      r
    case Bt.BitTree.leaf{Fragment{+i, n, top, ws}}:
      Ct.If(~List<&2, Fragment>, Nat.is_lt(i, limit), u => Con{Fragment{i, n, top, ws}, r}, u => r)
    case Bt.BitTree.node{l, h}:
      Changes.old(l, limit, Changes.old(h, limit, r))

def Changes.cons(c: Maybe<&2, Fragment>, r: List<&2, Fragment>) -> List<&2, Fragment>:
  match c:
    case Some{x}:
      Con{x, r}
    case None{}:
      r

def Changes.new(n: Nat, +i: Nat, +t: Changes()) -> List<&2, Fragment>:
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Changes.cons(Bt.BitTree.get32(Fragment, t, U32.from_nat(i)), Changes.new(m, 1n+i, t))

def Changes.list(+limit: Nat, count: Nat, +t: Changes()) -> List<&2, Fragment>:
  +news = Changes.new(Nat.sub(count, limit), limit, t)
  Ct.If(~List<&2, Fragment>, Nat.is_eq(limit, 0n), u => news, u => Changes.old(t, limit, news))

# The source and piece namespaces never mix. The full U32 index goes in
# the name because Fn.key stores only three bytes of a function number.
def Fragment.fn(i: Nat) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, Bui.U32.bytes(U32.from_nat(i), Nil{}), 0n}

def Fragment.target(slot: Maybe<&2, Nat>) -> Cd.Word32:
  match slot:
    case Some{i}:
      Cd.Word32.fn{Fragment.fn(i)}
    case None{}:
      Cd.Word32.k{Lk.Found(None{})}

def Fragment.words(ws: List<&2, Cd.Word32>, names: Nm.Trie<Nat>) -> List<&2, Cd.Word32>:
  match ws:
    case Con{Cd.Word32.fn{f}, Nil{}}:
      [Fragment.target(Nm.Trie.get(Nat, Lk.Fn.key(f), names))]
    case ordinary:
      ordinary

# Objects and compaction
# ----------------------

def Objects() -> Data:
  Hm.Homes<List<&2, Cd.Body>>

def Objects.edit(es: List<&2, Be.Edit<List<&2, Cd.Body>>>, hs: Objects()) -> Objects():
  match es:
    case Nil{}:
      hs
    case Con{Be.Edit{h, _, next}, rest}:
      Objects.edit(rest, Hm.Homes.set(List<&2, Cd.Body>, h, next, hs))

# the homes that the words ws call, the last one first, then r
def Words.calls(ws: List<&2, Cd.Word32>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match ws:
    case Nil{}:
      r
    case Con{Cd.Word32.fn{Nt.Fn.def{s, k, _}}, rest}:
      Words.calls(rest, Con{Nt.Home.def{s, k}, r})
    case Con{_, rest}:
      Words.calls(rest, r)

def Bodies.calls(bs: List<&2, Cd.Body>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match bs:
    case Nil{}:
      r
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Bodies.calls(rest, Words.calls(ws, r))

# A walk takes each object out of hs when it comes to it. So hs itself says what is still to come, and nothing can come twice.
type Rest is Data:
  Rest{ns: List<&2, Nt.Home>, hs: Objects(), bs: List<&2, Cd.Body>}

def Rest.take(o: Maybe<&2, List<&2, Cd.Body>>, h: Nt.Home, w: Rest) -> Rest:
  match o w:
    case Some{+os} Rest{ns, hs, bs}:
      Rest{Bodies.calls(os, ns), Hm.Homes.set(List<&2, Cd.Body>, h, None{}, hs), List.append(&2, Cd.Body, os, bs)}
    case None{} w0:
      w0

def Rest.round(js: List<&2, Nt.Home>, w: Rest) -> Rest:
  match js w:
    case Nil{} w0:
      w0
    case Con{+h, rest} Rest{ns, +hs, bs}:
      Rest.round(rest, Rest.take(Hm.Homes.get(List<&2, Cd.Body>, h, hs), h, Rest{ns, hs, bs}))

def Rest.go(n: Nat, w: Rest) -> Rest:
  match n w:
    case 1n+m Rest{Con{h, ns}, hs, bs}:
      Rest.go(m, Rest.round(Con{h, ns}, Rest{Nil{}, hs, bs}))
    case _ w0:
      w0

def Objects.trie(t: Nm.Trie<List<&2, Cd.Body>>, r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, _, o, lo, hi}:
      List.append(&2, Cd.Body, Maybe.default(&2, List<&2, Cd.Body>, o, Nil{}), Objects.trie(lo, Objects.trie(hi, r)))

# all functions of hs, then r
def Objects.all(hs: Objects(), r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match hs:
    case Hm.Homes{cs, vs, ts}:
      Objects.trie(cs, Objects.trie(vs, Objects.trie(ts, r)))

def Rest.all(w: Rest) -> List<&2, Cd.Body>:
  match w:
    case Rest{_, hs, bs}:
      Objects.all(hs, bs)

# All functions of hs, then r, in the order of a fresh walk: a round before the last reaches at least one new nonempty object.
# What no walk reaches comes first. So a pack never loses an object, whatever the walk does.
def Objects.pack(hs: Objects(), count: Nat, +r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  Rest.all(Rest.go(1n+count, Rest{Bodies.calls(r, Nil{}), hs, r}))

# Edits.new visits a fresh walk in reverse. Prepending each object restores
# its original order and puts the runtime and the start at the end.
def Objects.first(es: List<&2, Be.Edit<List<&2, Cd.Body>>>, r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match es:
    case Nil{}:
      r
    case Con{Be.Edit{_, _, Some{bs}}, rest}:
      Objects.first(rest, List.append(&2, Cd.Body, bs, r))
    case Con{_, rest}:
      Objects.first(rest, r)

def Relocation.edits(es: List<&2, Be.Edit<List<&2, Cd.Body>>>, d: Relocation) -> Relocation:
  match es:
    case Nil{}:
      d
    case Con{Be.Edit{_, o, n}, rest}:
      Relocation.edits(rest, Relocation.replace(Maybe.default(&2, List<&2, Cd.Body>, o, Nil{}),
        Maybe.default(&2, List<&2, Cd.Body>, n, Nil{}), d))

type Plan is Data:
  Plan{start: List<&2, Cd.Body>, objects: Objects(), store: Store}

def Plan.empty() -> Plan:
  Plan{Nil{}, Hm.Homes.none(List<&2, Cd.Body>), Store.none()}

type Update is Data:
  Update{plan: Plan, packed: Bool, writes: List<&2, Fragment>}
  Update.duplicate{}

def Update.of(d: Relocation, start: List<&2, Cd.Body>, hs: Objects(), packed: Bool, old: Nat) -> Update:
  match d:
    case Relocation.duplicate{}:
      Update.duplicate{}
    case Relocation{Store{names, cs, t, +count}, js}:
      # The count itself goes over the wire. Test the original Nat even
      # after packing, before looking up writes by their U32 positions.
      Ct.If(~Update, Nt.Nat.fits(count),
        u => Update{Plan{start, hs, Store{names, cs, t, count}}, packed, Changes.list(old, count, js)},
        u => Update.duplicate{})

def Boot.body(b: Lk.Box, top: Nat) -> Cd.Body:
  Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(b), Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n)

def Turn.body() -> Cd.Body:
  Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)

def Bodies.width(bs: List<&2, Cd.Body>, n: Nat) -> Nat:
  match bs:
    case Nil{}:
      n
    case Con{b, rest}:
      Bodies.width(rest, Nat.add(n, U32.to_nat(Lk.Body.size(b))))

# Boot starts immediately after the five-word header. A second control
# page adds the only optional request. Reserve it unless that alone would
# prevent the fresh program from fitting.
def Update.pack(+b: Lk.Box, start: List<&2, Cd.Body>, hs: Objects(), bs: List<&2, Cd.Body>) -> Update:
  +tail : List<&2, Cd.Body> = Con{Turn.body(), bs}
  +boot = Boot.body(b, Lk.Bodies.top(tail, 8n))
  +max_boot = Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(b), 2), Lk.Fn.boot(), 0n)
  +max_width = U32.to_nat(Lk.Body.size(max_boot))
  +room = Nat.is_le(Bodies.width(tail, Nat.add(5n, max_width)), U32.to_nat(Lk.Box.limit(b)))
  +width = Bool.pick(Nat, room, max_width, U32.to_nat(Lk.Body.size(boot)))
  +p = Body.pieces(boot)
  +d = Relocation.write(0n, width, p, boot, p, Nm.Trie.empty{}, Nm.Trie.empty{}, Bt.MonTree.none{}, p, Bt.BitTree.none{})
  Update.of(Relocation.news(tail, d), start, hs, True{}, 0n)

def Size.pack(s: Size, b: Lk.Box, count: Nat) -> Bool:
  match s:
    case Size{_, +total, +live, _}:
      +gap = Nat.sub(total, live)
      Nat.is_lt(live, Nat.add(gap, gap)) ||
        Nat.is_lt(U32.to_nat(Lk.Box.limit(b)), Nat.add(5n, total)) || Bool.not(Nt.Nat.fits(count))

def Size.top(s: Size) -> Nat:
  match s:
    case Size{_, _, _, top}:
      top

def Update.finish(d: Relocation, +b: Lk.Box, +start: List<&2, Cd.Body>, +hs: Objects(), old: Nat, rt: List<&2, Cd.Body>) -> Update:
  match d:
    case Relocation.duplicate{}:
      Update.duplicate{}
    case Relocation{Store{+names, cs, +t, +count}, js}:
      +pack = Size.pack(Table.size(t), b, count) ||
        Bool.not(Nat.is_eq(Maybe.default(&2, Nat, Nm.Trie.get(Nat, Lk.Fn.key(Lk.Fn.boot()), names), 1n), 0n))
      Ct.If(~Update, pack,
        u => Update.pack(b, start, hs, Objects.pack(hs, count, List.append(&2, Cd.Body, rt, start))),
        u => Update.of(Relocation{Store{names, cs, t, count}, js}, start, hs, False{}, old))

def Update.boot(d: Relocation, +b: Lk.Box, start: List<&2, Cd.Body>, hs: Objects(), old: Nat, rt: List<&2, Cd.Body>, +top: Nat) -> Update:
  match d:
    case Relocation.duplicate{}:
      Update.duplicate{}
    case Relocation{Store{names, cs, +t, count}, js}:
      +next = Size.top(Table.size(t))
      +before : Relocation = Relocation{Store{names, cs, t, count}, js}
      Update.finish(Ct.If(~Relocation, Nat.is_eq(next, top), u => before,
        u => Relocation.replace([Boot.body(b, top)], [Boot.body(b, next)], before)), b, start, hs, old, rt)

def Update.step(plan: Plan, empty: Bool, b: Lk.Box, top: Nat, rt: List<&2, Cd.Body>, +start: List<&2, Cd.Body>,
  +es: List<&2, Be.Edit<List<&2, Cd.Body>>>) -> Update:
  match plan empty:
    case Plan{_, hs, _} True{}:
      Update.pack(b, start, Objects.edit(es, hs), Objects.first(es, List.append(&2, Cd.Body, rt, start)))
    case Plan{old, hs, Store{names, cs, t, +count}} False{}:
      +d : Relocation = Relocation{Store{names, cs, t, count}, Bt.BitTree.none{}}
      Update.boot(Relocation.edits(es, Relocation.replace(old, start, d)), b, start, Objects.edit(es, hs), count, rt, top)

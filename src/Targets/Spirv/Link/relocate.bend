# Physical slots of the incremental program
# =========================================
#
# The source calls a function by name. Before linking, substitute the stable
# name of its slot. A move changes the words of its callers, never the price
# of a call. The machine still sees direct addresses.

import Base
import ../../../Shared/bittree.bend as Bt
import ../../../Shared/ctrl.bend as Ct
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../shared/backend.bend as Be
import ../../shared/homes.bend as Hm
import ../../shared/walk.bend as Wk
import ../Code/impl.bend as Cd
import ../Build/impl.bend as Bui
import ./impl.bend as Lk

# The unrelocated body lets us repair a caller even after its old callee's
# slot has been reused. A gap still occupies its full width in the host.
type Cell is Data:
  Cell{index: Nat, width: Nat, body: Maybe<&2, Cd.Body>}

type Size is Data:
  Size{gap: Nat, total: Nat, live: Nat, top: Nat}

def Table() -> Data:
  Bt.MonTree<Size, Cell>

def Cell.size(c: Cell) -> Size:
  match c:
    case Cell{_, +n, None{}}:
      Size{n, n, 0n, 8n}
    case Cell{_, n, Some{Cd.Body{_, k, m, _}}}:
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

# Follow only one path. Each branch says if either of its leaves can fit.
def Table.find(t: Table(), +n: Nat) -> Maybe<&2, Cell>:
  match t:
    case Bt.MonTree.node{_, +l, r}:
      Ct.If(~Maybe<&2, Cell>, Size.room(Table.size(l), n), u => Table.find(l, n), u => Table.find(r, n))
    case Bt.MonTree.leaf{c}:
      Some{c}
    case Bt.MonTree.none{}:
      None{}

# Callers of each source function
# -------------------------------

def Indices() -> Data:
  Bt.BitTree<Nat>

def Callers() -> Data:
  Nm.Trie<Indices()>

def Callers.get(cs: Callers(), k: List<&2, Word(8n)>) -> Indices():
  Maybe.default(&2, Indices(), Nm.Trie.get(Indices(), k, cs), Bt.BitTree.none{})

def Indices.keep(t: Indices()) -> Maybe<&2, Indices()>:
  match t:
    case Bt.BitTree.none{}:
      None{}
    case t0:
      Some{t0}

def Indices.change(t: Indices(), i: U32, j: Nat, add: Bool) -> Maybe<&2, Indices()>:
  match i add:
    case U32{w} True{}:
      Some{Bt.BitTree.set(Nat, 32n, w, j, t)}
    case U32{w} False{}:
      Indices.keep(Bt.BitTree.del(Nat, 32n, w, t))

def Callers.words(ws: List<&2, Cd.Word32>, +j: Nat, +add: Bool, +cs: Callers()) -> Callers():
  match ws:
    case Nil{}:
      cs
    case Con{Cd.Word32.fn{f}, rest}:
      +k = Lk.Fn.key(f)
      +edge = Indices.change(Callers.get(cs, k), U32.from_nat(j), j, add)
      Callers.words(rest, j, add, Nm.Trie.set(Indices(), k, edge, cs))
    case Con{_, rest}:
      Callers.words(rest, j, add, cs)

type Store is Data:
  Store{names: Nm.Trie<Nat>, callers: Callers(), table: Table(), count: Nat}

def Store.none() -> Store:
  Store{Nm.Trie.empty{}, Nm.Trie.empty{}, Bt.MonTree.none{}, 0n}

# Only old slots need to be collected. New slots are emitted in allocation
# order after all local edits, once forward references have been resolved.
type Relocation is Data:
  Relocation{store: Store, dirty: Indices()}

def Relocation.free(c: Maybe<&2, Cell>, d: Relocation) -> Relocation:
  match c d:
    case Some{Cell{+j, n, Some{Cd.Body{f, _, _, ws}}}} Relocation{Store{names, cs, t, count}, js}:
      +k = Lk.Fn.key(f)
      +rest = Callers.words(ws, j, False{}, cs)
      +dirty = Bt.BitTree.merge(~Nat, ~(x => y => x), js, Callers.get(rest, k))
      +i = U32.from_nat(j)
      +next : Store = Store{Nm.Trie.set(Nat, k, None{}, names), rest, Table.set.u32(t, i, Cell{j, n, None{}}), count}
      Relocation{next, Bt.BitTree.set32(Nat, dirty, i, j)}
    case _ d0:
      d0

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

def Relocation.drop(bs: List<&2, Cd.Body>, d: Relocation) -> Relocation:
  match bs d:
    case Nil{} d0:
      d0
    case Con{b, rest} Relocation{+s, js}:
      Relocation.drop(rest, Relocation.free(Store.find(s, Lk.Body.key(b)), Relocation{s, js}))

def Store.put(s: Store, +j: Nat, n: Nat, b: Cd.Body, count: Nat) -> Store:
  match s b:
    case Store{names, cs, t, _} Cd.Body{+f, k, m, +ws}:
      +c : Cell = Cell{j, n, Some{Cd.Body{f, k, m, ws}}}
      Store{Nm.Trie.set(Nat, Lk.Fn.key(f), Some{j}, names), Callers.words(ws, j, True{}, cs),
        Table.set.u32(t, U32.from_nat(j), c), count}

def Relocation.place(c: Maybe<&2, Cell>, b: Cd.Body, n: Nat, s: Store, +count: Nat, js: Indices()) -> Relocation:
  match c:
    case Some{Cell{+j, width, _}}:
      Relocation{Store.put(s, j, width, b, count), Bt.BitTree.set32(Nat, js, U32.from_nat(j), j)}
    case None{}:
      Relocation{Store.put(s, count, n, b, 1n+count), js}

def Relocation.add(+b: Cd.Body, d: Relocation) -> Relocation:
  match d:
    case Relocation{Store{names, cs, +t, +count}, js}:
      +n = U32.to_nat(Lk.Body.size(b))
      +hole = Ct.If(~Maybe<&2, Cell>, Size.room(Table.size(t), n), u => Table.find(t, n), u => None{})
      Relocation.place(hole, b, n, Store{names, cs, t, count}, count, js)

def Relocation.put.at(c: Maybe<&2, Cell>, +b: Cd.Body, d: Relocation) -> Relocation:
  match c d:
    case Some{Cell{+j, +width, Some{Cd.Body{+f, +k, +m, +ws}}}} Relocation{Store{+names, +cs, +t, +count}, +js}:
      +old : Cell = Cell{j, width, Some{Cd.Body{f, k, m, ws}}}
      Ct.If(~Relocation, Nat.is_le(U32.to_nat(Lk.Body.size(b)), width),
        u => Relocation{Store.put(Store{names, Callers.words(ws, j, False{}, cs), t, count}, j, width, b, count),
          Bt.BitTree.set32(Nat, js, U32.from_nat(j), j)},
        u => Relocation.add(b, Relocation.free(Some{old}, Relocation{Store{names, cs, t, count}, js})))
    case _ d0:
      Relocation.add(b, d0)

def Relocation.put(+b: Cd.Body, d: Relocation) -> Relocation:
  match d:
    case Relocation{+s, js}:
      Relocation.put.at(Store.find(s, Lk.Body.key(b)), b, Relocation{s, js})

def Relocation.puts(bs: List<&2, Cd.Body>, d: Relocation) -> Relocation:
  match bs:
    case Nil{}:
      d
    case Con{b, rest}:
      Relocation.puts(rest, Relocation.put(b, d))

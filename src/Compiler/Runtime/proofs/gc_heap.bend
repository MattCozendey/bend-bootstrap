# collector: the heap between two collections
# ===========================================
#
# For the proofs on the code of a program, which makes cells, loads from them,
# writes past them, and asks for room. gc_spec.bend says what trees, cells and
# states are. A state is given by its parts here: the memory m, the registers r
# and the engine g (State.of), so that the registers need no rewriting.

import Base
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp

# some x of A, and a fact on it
def Ex(-A: Data, -B: @-x: A -> Data) -> Data:
  Sigma<&2, &2, A, B>

# States
# ------

# the pages of a memory, the most that it may have, and the engine's answers to
# grows
type Eng is Data:
  Eng{pages: Nat, max: Nat, oks: List<&2, Bool>}

def Eng.pages(g: Eng) -> Nat:
  match g:
    case Eng{pages, _, _}:
      pages

def Eng.max(g: Eng) -> Nat:
  match g:
    case Eng{_, max, _}:
      max

def Eng.oks(g: Eng) -> List<&2, Bool>:
  match g:
    case Eng{_, _, oks}:
      oks

def State.of(m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Eng) -> Nt.State:
  Nt.State{m, Sp.Regs.words(r), Eng.pages(g), Eng.max(g), Eng.oks(g)}

# r with hp at the address a
def Regs.at(r: Sp.Regs, a: Nat) -> Sp.Regs:
  match r:
    case Sp.Regs{_, lim, from, to, top, full, end, next}:
      Sp.Regs{a, lim, from, to, top, full, end, next}

# r with the word w in Reg.next
def Regs.keep(r: Sp.Regs, w: Nt.Wd) -> Sp.Regs:
  match r:
    case Sp.Regs{hp, lim, from, to, top, full, end, _}:
      Sp.Regs{hp, lim, from, to, top, full, end, w}

# r with the end of the memory at the address a
def Regs.ended(r: Sp.Regs, a: Nat) -> Sp.Regs:
  match r:
    case Sp.Regs{hp, lim, from, to, top, full, _, next}:
      Sp.Regs{hp, lim, from, to, top, full, a, next}

def Regs.lim(r: Sp.Regs) -> Nat:
  match r:
    case Sp.Regs{_, lim, _, _, _, _, _, _}:
      lim

# the address that hp never passes: there are some words past the room for cells
def Regs.most(+y: Rt.Layout, r: Sp.Regs) -> Nat:
  Nat.add(Rt.Layout.spare(y), Regs.lim(r))

# whether q says nothing of the memory: then a run may end for want of it
def Lim.is_none(q: Sp.Lim) -> Bool:
  match q:
    case Sp.Lim.none{}:
      True{}
    case Sp.Lim.most{_, _}:
      False{}

# the invariant of a run on at most max pages, whose collections are as q says:
# the state of any memory, r and g has the cells new and old
def Live(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>) -> Data:
  Sp.And(Sp.Heap(y, State.of(Nil{}, r, g), r, new, old), Sp.And(Sp.Lim.fits(y, q, State.of(Nil{}, r, g), r), {Eng.max(g) == max : Nat}))

# Memory
# ------

# n words of the memory m from the address a on
def Mem.words(n: Nat, +m: List<&2, Nt.Wd>, +a: Nat) -> List<&2, Nt.Wd>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Nt.Mem.get(m, a), Mem.words(p, m, 1n+a)}

# the cells ps have the same words in the memories m and n
def Spots.same(ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +k}, rest}:
      Sp.And({Mem.words(k, n, a) == Mem.words(k, m, a) : List<&2, Nt.Wd>}, Spots.same(rest, m, n))

# none of the n words from the address a on is in a cell of ps
def Spots.apart(ps: List<&2, Sp.Spot>, +a: Nat, +n: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+b, +k}, rest}:
      Sp.And(Sp.Alt(Sp.Le(Nat.add(n, a), b), Sp.Le(Nat.add(k, b), a)), Spots.apart(rest, a, n))

# qs is some cells, then ps
def Spots.more(+ps: List<&2, Sp.Spot>, +qs: List<&2, Sp.Spot>) -> Data:
  Ex(List<&2, Sp.Spot>, ks => {qs == List.append(&2, Sp.Spot, ks, ps) : List<&2, Sp.Spot>})

# all that a word holds in the memory m with the cells new and old, it holds in
# the memory n with the cells new2 and old2 (law keep)
def Keeps(+m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>) -> Data:
  Sp.And(Spots.same(new, m, n), Sp.And(Spots.same(old, m, n), Sp.And(Spots.more(new, new2), Sp.And(Spots.more(old, old2),
    {Mem.words(2n, n, Rt.Bottom.frame()) == Mem.words(2n, m, Rt.Bottom.frame()) : List<&2, Nt.Wd>}))))

# the item i of the list xs
def Tree.at(xs: Sp.Tree, i: Nat) -> Maybe<&2, Sp.Tree>:
  match xs i:
    case Sp.Tree.con{x, _} 0n:
      Some{x}
    case Sp.Tree.con{_, rest} 1n+p:
      Tree.at(rest, p)
    case _ _:
      None{}

# whether new cells go to the nursery
def Regs.is_small(+y: Rt.Layout, r: Sp.Regs) -> Bool:
  Nat.is_eq(Regs.lim(r), Rt.Layout.lim(y))

# the cells of the nursery, and those of the old space, after a new cell p,
# which goes to the nursery (small) or not
def New.add(small: Bool, p: Sp.Spot, new: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  match small:
    case True{}:
      Con{p, new}
    case False{}:
      new

def Old.add(small: Bool, p: Sp.Spot, old: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  match small:
    case True{}:
      old
    case False{}:
      Con{p, old}

# Laws: what a word holds
# -----------------------

law keep:
  for +x: Sp.Tree
  for +m: List<&2, Nt.Wd>
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +n: List<&2, Nt.Wd>
  for +new2: List<&2, Sp.Spot>
  for +old2: List<&2, Sp.Spot>
  for +keeps: Keeps(m, new, old, n, new2, old2)
  for +w: Nt.Wd
  for +holds: Sp.Holds(x, m, new, old, w)
  Sp.Holds(x, n, new2, old2, w)

# LAW: the same for a list, when its own words are the same too
law keep.list:
  for +xs: Sp.Tree
  for +m: List<&2, Nt.Wd>
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +n: List<&2, Nt.Wd>
  for +new2: List<&2, Sp.Spot>
  for +old2: List<&2, Sp.Spot>
  for +keeps: Keeps(m, new, old, n, new2, old2)
  for +a: Nat
  for +same: {Mem.words(Sp.Tree.count(xs), n, a) == Mem.words(Sp.Tree.count(xs), m, a) : List<&2, Nt.Wd>}
  for +holds: Sp.Holds.list(xs, m, new, old, a)
  Sp.Holds.list(xs, n, new2, old2, a)

law keep.all:
  for +xs: Sp.Tree
  for +m: List<&2, Nt.Wd>
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +n: List<&2, Nt.Wd>
  for +new2: List<&2, Sp.Spot>
  for +old2: List<&2, Sp.Spot>
  for +keeps: Keeps(m, new, old, n, new2, old2)
  for +ws: List<&2, Nt.Wd>
  for +holds: Sp.Holds.all(xs, m, new, old, ws)
  Sp.Holds.all(xs, n, new2, old2, ws)

law keeps.refl:
  for +m: List<&2, Nt.Wd>
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  Keeps(m, new, old, m, new, old)

law keeps.trans:
  for +m: List<&2, Nt.Wd>
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +n: List<&2, Nt.Wd>
  for +new2: List<&2, Sp.Spot>
  for +old2: List<&2, Sp.Spot>
  for +o: List<&2, Nt.Wd>
  for +new3: List<&2, Sp.Spot>
  for +old3: List<&2, Sp.Spot>
  for +a: Keeps(m, new, old, n, new2, old2)
  for +b: Keeps(n, new2, old2, o, new3, old3)
  Keeps(m, new, old, o, new3, old3)

# LAW: a word that holds a cell is a pointer
law pointer:
  for +t: Nt.Cell
  for +d: Bool
  for +xs: Sp.Tree
  for +m: List<&2, Nt.Wd>
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +w: Nt.Wd
  for +holds: Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w)
  exs a: Nat
  {w == Nt.Wd.ptr{t, d, a} : Nt.Wd}

# LAW: the word i of a cell is in the memory, and holds the tree i. Only the
# bottom frame has words that are no values
law load:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +t: Nt.Cell
  for +d: Bool
  for +xs: Sp.Tree
  for +w: Nt.Wd
  for +holds: Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w)
  for +i: Nat
  for +x: Sp.Tree
  for +at: {Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}
  exs v: Nt.Wd
  Sp.And({Nt.Mem.load(m, Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>},
    Sp.Alt(Sp.Holds(x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree})))

# LAW: the same for a list of words at an address
law load.at:
  for +xs: Sp.Tree
  for +m: List<&2, Nt.Wd>
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +a: Nat
  for +holds: Sp.Holds.list(xs, m, new, old, a)
  for +i: Nat
  for +x: Sp.Tree
  for +at: {Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}
  Sp.Holds(x, m, new, old, Nt.Mem.get(m, Nat.add(i, a)))

# LAWS: words hold a list when they do at their address
law holds.words:
  for +xs: Sp.Tree
  for +m: List<&2, Nt.Wd>
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +a: Nat
  for +holds: Sp.Holds.all(xs, m, new, old, Mem.words(Sp.Tree.count(xs), m, a))
  Sp.Holds.list(xs, m, new, old, a)

law words.hold:
  for +xs: Sp.Tree
  for +m: List<&2, Nt.Wd>
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +a: Nat
  for +holds: Sp.Holds.list(xs, m, new, old, a)
  Sp.Holds.all(xs, m, new, old, Mem.words(Sp.Tree.count(xs), m, a))

law holds.count:
  for +xs: Sp.Tree
  for +m: List<&2, Nt.Wd>
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +ws: List<&2, Nt.Wd>
  for +holds: Sp.Holds.all(xs, m, new, old, ws)
  {List.length(&2, Nt.Wd, ws) == Sp.Tree.count(xs) : Nat}

# Laws: writes
# ------------

# LAW: words that no cell has may change. A store is Nt.Mem.put([w], m, a)
law put:
  for +m: List<&2, Nt.Wd>
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +vs: List<&2, Nt.Wd>
  for +a: Nat
  for +low: Sp.Le(Nat.add(2n, Rt.Bottom.frame()), a)
  for +n: Spots.apart(new, a, List.length(&2, Nt.Wd, vs))
  for +o: Spots.apart(old, a, List.length(&2, Nt.Wd, vs))
  Keeps(m, new, old, Nt.Mem.put(vs, m, a), new, old)

law put.words:
  for +vs: List<&2, Nt.Wd>
  for +m: List<&2, Nt.Wd>
  for +a: Nat
  {Mem.words(List.length(&2, Nt.Wd, vs), Nt.Mem.put(vs, m, a), a) == vs : List<&2, Nt.Wd>}

# LAWS: what is below or above some cells is apart from them
law apart.below:
  for +ps: List<&2, Sp.Spot>
  for +lo: Nat
  for +hi: Nat
  for +fit: Sp.Spots.fit(ps, lo, hi)
  for +a: Nat
  for +n: Nat
  for +le: Sp.Le(Nat.add(n, a), lo)
  Spots.apart(ps, a, n)

law apart.above:
  for +ps: List<&2, Sp.Spot>
  for +lo: Nat
  for +hi: Nat
  for +fit: Sp.Spots.fit(ps, lo, hi)
  for +a: Nat
  for +n: Nat
  for +le: Sp.Le(hi, a)
  Spots.apart(ps, a, n)

# LAW: words past hp are in no cell, in the nursery or, when new cells go to a
# room, anywhere
law apart.hp:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +r: Sp.Regs
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +fit: Sp.Regs.fit(y, r, new, old)
  for +a: Nat
  for +n: Nat
  for +past: Sp.Le(Sp.Regs.hp(r), a)
  for +room: Sp.Alt(Sp.Le(Nat.add(n, a), Regs.most(y, r)), {Regs.is_small(y, r) == False{} : Bool})
  Sp.And(Sp.Le(Nat.add(2n, Rt.Bottom.frame()), a), Sp.And(Spots.apart(new, a, n), Spots.apart(old, a, n)))

# where Rt.done puts the bytes of the program (Rt.Exp.free)
def Regs.free(+y: Rt.Layout, +r: Sp.Regs) -> Nat:
  match r:
    case Sp.Regs{+hp, +lim, _, _, +top, _, _, _}:
      Bool.pick(Nat, Nat.is_eq(lim, Rt.Layout.lim(y)), top, Nat.add(Rt.Layout.spare(y), hp))

# LAWS: this address, what is in no cell from there on, and that a run within the
# bounds of Lim.most has the memory for l words there, with a grow to spare
law free:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +ls: List<&2, Nt.Wd>
  {Nt.State.exp(State.of(m, r, g), Rt.Exp.free(y), ls) == Some{Nt.Wd.adr{Regs.free(y, r)}} : Maybe<&2, Nt.Wd>}

law apart.free:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +r: Sp.Regs
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +fit: Sp.Regs.fit(y, r, new, old)
  for +a: Nat
  for +n: Nat
  for +past: Sp.Le(Regs.free(y, r), a)
  Sp.And(Sp.Le(Nat.add(2n, Rt.Bottom.frame()), a), Sp.And(Spots.apart(new, a, n), Spots.apart(old, a, n)))

law free.le:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +l: Nat
  for +k: Nat
  for +max: Nat
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, Sp.Lim.most{l, k}, max, r, g, new, old)
  Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(l, Regs.free(y, r))), Nat.mul(max, Nt.Page.words()))

# LAW: a store of a word below the end of the memory, not in the word for the memory of arrays
law store:
  for +y: Rt.Layout
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +a: Nat
  for +w: Nt.Wd
  for +le: Sp.Lt(a, Sp.Regs.end(r))
  for +no: {Nat.is_eq(a, Nt.Flat.at()) == False{} : Bool}
  {Nt.State.store(State.of(m, r, g), a, w) == Some{State.of(Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}

# Laws: registers
# ---------------

# LAWS: hp moves up to a, past n words that are a new cell, or past none
law up:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +q: Sp.Lim
  for +max: Nat
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +a: Nat
  for +past: Sp.Le(Sp.Regs.hp(r), a)
  for +room: Sp.Le(a, Regs.most(y, r))
  Live(y, q, max, Regs.at(r, a), g, new, old)

law up.cell:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +q: Sp.Lim
  for +max: Nat
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +n: Nat
  for +some: Sp.Le(1n, n)
  for +a: Nat
  for +past: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), a)
  for +room: Sp.Le(a, Regs.most(y, r))
  Live(y, q, max, Regs.at(r, a), g, New.add(Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, new), Old.add(Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, old))

# LAW: a pointer to the words at hp holds them, once hp is past them
law up.holds:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +t: Nt.Cell
  for +d: Bool
  for +xs: Sp.Tree
  for +holds: Sp.Holds.list(xs, m, new, old, Sp.Regs.hp(r))
  for +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}
  for +some: Sp.Le(1n, Sp.Tree.count(xs))
  Sp.Holds(Sp.Tree.cell{t, d, xs}, m, New.add(Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new),
    Old.add(Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r)})

law set.hp:
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: Eng
  for +a: Nat
  {Nt.State.set(State.of(m, r, g), Nt.Reg.hp(), Nt.Wd.adr{a}) == State.of(m, Regs.at(r, a), g) : Nt.State}

# LAWS: Rt.done puts the function that takes the next input in Reg.next, which no
# code of a turn but Rt.turn reads
law set.next:
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: Eng
  for +w: Nt.Wd
  {Nt.State.set(State.of(m, r, g), Nt.Reg.next(), w) == State.of(m, Regs.keep(r, w), g) : Nt.State}

law next:
  for +y: Rt.Layout
  for +q: Sp.Lim
  for +max: Nat
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +w: Nt.Wd
  Live(y, q, max, Regs.keep(r, w), g, new, old)

# LAW: a state of gc_spec.bend, by its parts
law state:
  for +y: Rt.Layout
  for +q: Sp.Lim
  for +s: Nt.State
  for +r: Sp.Regs
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +heap: Sp.Heap(y, s, r, new, old)
  for +fits: Sp.Lim.fits(y, q, s, r)
  exs g: Eng
  Sp.And({s == State.of(Sp.State.mem(s), r, g) : Nt.State}, Live(y, q, Sp.State.max(s), r, g, new, old))

# Laws: cells
# -----------

# the first of the words ws counts them
def Head.shape(ws: List<&2, Nt.Wd>) -> Data:
  match ws:
    case Con{Nt.Wd.hdr{+m, _}, +rest}:
      Sp.And({m == 1n+List.length(&2, Nt.Wd, rest) : Nat}, Sp.And(Sp.Le(2n, m), Sp.Le(m, Nt.Cell.limit())))
    case _:
      Empty

# the words ws are as many as a cell of the kind t has
def Cell.shape(t: Nt.Cell, +ws: List<&2, Nt.Wd>) -> Data:
  match t:
    case Nt.Cell.ctor{_, m}:
      +n = List.length(&2, Nt.Wd, ws)
      Sp.And({m == n : Nat}, Sp.And(Sp.Le(1n, n), Sp.Le(n, 15n)))
    case Nt.Cell.pair{_}:
      {List.length(&2, Nt.Wd, ws) == 2n : Nat}
    case Nt.Cell.con{}:
      {List.length(&2, Nt.Wd, ws) == 2n : Nat}
    case Nt.Cell.fun{}:
      Head.shape(ws)
    case Nt.Cell.exp{}:
      Head.shape(ws)
    case Nt.Cell.frame{}:
      Head.shape(ws)

# the new cell of the kind t with the words ws, which hold the trees xs
def Cell.made(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree) -> Data:
  +a = Sp.Regs.hp(r)
  +n = List.length(&2, Nt.Wd, ws)
  +small = Regs.is_small(y, r)
  +new2 = New.add(small, Sp.Spot{a, n}, new)
  +old2 = Old.add(small, Sp.Spot{a, n}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +r2 = Regs.at(r, Nat.add(n, a))
  +d = Nt.Cell.is_data(t, ws)
  Sp.And({Nt.State.cell(State.of(m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a}, State.of(m2, r2, g)} : Nt.Made},
    Sp.And(Live(y, q, max, r2, g, new2, old2), Sp.And(Keeps(m, new, old, m2, new2, old2),
      Sp.Holds(Sp.Tree.cell{t, d, xs}, m2, new2, old2, Nt.Wd.ptr{t, d, a}))))

law cell:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +t: Nt.Cell
  for +ws: List<&2, Nt.Wd>
  for +xs: Sp.Tree
  for +holds: Sp.Holds.all(xs, m, new, old, ws)
  for +shape: Cell.shape(t, ws)
  for +room: Sp.Le(Nat.add(List.length(&2, Nt.Wd, ws), Sp.Regs.hp(r)), Regs.most(y, r))
  Cell.made(y, q, max, m, r, g, new, old, t, ws, xs)

# Laws: calls of the runtime
# --------------------------

# how a call ends that can need more memory
type Turned is Data:
  # with the words ws, in the state of m, r and g, which has the cells new and old
  Turned.goes{ws: List<&2, Nt.Wd>, m: List<&2, Nt.Wd>, r: Sp.Regs, g: Eng, new: List<&2, Sp.Spot>, old: List<&2, Sp.Spot>}
  # with no more memory
  Turned.full{s: Nt.State}

# the function f of n words and of the code c goes on: its words hold the trees xs,
# and there is room for a words. fl is the memory of arrays
def Turned.is(+y: Rt.Layout, q: Sp.Lim, +max: Nat, +fl: Nt.Wd, +xs: Sp.Tree, +n: Nat, +a: Nat, e: Turned) -> Data:
  match e:
    case Turned.goes{+ws, +m, +r, +g, +new, +old}:
      Sp.And(Live(y, q, max, r, g, new, old), Sp.And(Sp.Holds.all(xs, m, new, old, ws),
        Sp.And({List.length(&2, Nt.Wd, ws) == n : Nat}, Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sp.Regs.room(r, a)))))
    case Turned.full{_}:
      {Lim.is_none(q) == True{} : Bool}

def Turned.code(e: Turned, p: Nat, c: Nt.Ins, fs: List<&2, Nt.Fun>) -> Nt.Res:
  match e:
    case Turned.goes{ws, m, r, g, _, _}:
      Nt.Ins.run(p, c, ws, State.of(m, r, g), fs)
    case Turned.full{s}:
      Nt.Res.ret{Nt.Status.memory(), s}

# LAW: a function that takes 1 + a words for cells runs its code c with room for them,
# at once or after a collection, which takes k <= 2 steps for the calls
law enter:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +fs: List<&2, Nt.Fun>
  for +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +f: Nt.Fn
  for +n: Nat
  for +few: Sp.Le(n, Sp.Roots.most())
  for +a: Nat
  for +small: Sp.Le(1n+a, U32.to_nat(Sp.Ask.most()))
  for +c: Nt.Ins
  for +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n, c)} : Maybe<&2, Nt.Fun>}
  for +ws: List<&2, Nt.Wd>
  for +all: {List.length(&2, Nt.Wd, ws) == n : Nat}
  for +xs: Sp.Tree
  for +holds: Sp.Holds.all(xs, m, new, old, ws)
  for +asks: Sp.Lim.asks(q, xs, 1n+a)
  exs e: Turned
  exs k: Nat
  Turned.is(y, q, max, Nt.Mem.get(m, Nt.Flat.at()), xs, n, 1n+a, e) & Sp.Le(k, 2n) &
    (@+p: Nat -> Sp.Runs(p, max, Sp.Fn.run(Nat.add(k, p), f, ws, State.of(m, r, g), fs), Turned.code(e, p, c, fs))) &
    (@+p: Nat -> Sp.Lt(p, k) -> {Sp.Fn.run(p, f, ws, State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res})

# LAW: Rt.ensure makes the memory reach the address e, and changes nothing else; or it
# gives none, which does not happen when the engine grants each grow and has the room
law ensure:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +fs: List<&2, Nt.Fun>
  for +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +e: Nat
  for +room: Sp.Alt({Lim.is_none(q) == True{} : Bool}, Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(max, Nt.Page.words())))
  exs h: Eng
  exs ok: Bool
  exs end: Nat
  Sp.And(Live(y, q, max, Regs.ended(r, end), h, new, old), Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, {Lim.is_none(q) == True{} : Bool}))) &
    (@+p: Nat -> Sp.Runs(p, max, Sp.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], State.of(m, r, g), fs),
      Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), State.of(m, Regs.ended(r, end), h)}))

# the state of m, r and g has the input bs of the host at the address a, below the next
# new cell and past the bottom frame, room for the cells of the list of its bytes, and x in
# Reg.next. fl is the memory of arrays
def Input.is(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +fl: Nt.Wd, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +a: Nat, e: Turned) -> Data:
  match e:
    case Turned.goes{ws, +m, +r, +g, +new, +old}:
      +b = List.length(&2, Word(8n), bs)
      Sp.And(Live(y, q, max, r, g, new, old), Sp.And(Sp.Holds(x, m, new, old, Sp.Regs.next(r)), Sp.And({ws == [Nt.Wd.adr{a}] : List<&2, Nt.Wd>},
        Sp.And({Mem.words(Nt.Byte.words(b), m, a) == Nt.Bytes.words(bs) : List<&2, Nt.Wd>}, Sp.And(Sp.Regs.room(r, Nat.add(b, b)), Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), a), Sp.Regs.hp(r)), Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sp.Le(Nat.add(2n, Rt.Bottom.frame()), a))))))))
    case Turned.full{_}:
      {Lim.is_none(q) == True{} : Bool}

# how Rt.alloc ends, and what the host then does with its input
def Input.run(e: Turned, +bs: List<&2, Word(8n)>, +a: Nat, +t: Nt.State) -> Data:
  match e:
    case Turned.goes{_, m, r, g, _, _}:
      {Nt.State.write(t, a, bs) == Some{State.of(m, r, g)} : Maybe<&2, Nt.State>}
    case Turned.full{s}:
      {t == s : Nt.State}

def Input.word(e: Turned, a: Nat) -> Nt.Wd:
  match e:
    case Turned.goes{_, _, _, _, _, _}:
      Nt.Wd.adr{a}
    case Turned.full{_}:
      Nt.Wd.none{}

# LAW: a turn starts with the host's input: Rt.alloc gives an address a and the state t,
# and the host writes its bytes bs there; or Rt.alloc gives none
law input:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +fs: List<&2, Nt.Fun>
  for +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +x: Sp.Tree
  for +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r))
  for +bs: List<&2, Word(8n)>
  for +fits: {Nt.Nat.fits(List.length(&2, Word(8n), bs)) == True{} : Bool}
  for +asks: Sp.Lim.asks(q, x, Sp.Alloc.words(List.length(&2, Word(8n), bs)))
  exs e: Turned
  exs a: Nat
  exs t: Nt.State
  Input.is(y, q, max, Nt.Mem.get(m, Nt.Flat.at()), x, bs, a, e) & Input.run(e, bs, a, t) &
    (@+p: Nat -> Sp.Runs(p, max, Sp.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), bs)}], State.of(m, r, g), fs),
      Nt.Res.ret{Input.word(e, a), t}))

# Laws: runs
# ----------

# LAW: more steps do not change how a run ends
law more:
  for +n: Nat
  for +k: Nat
  for +c: Nt.Ins
  for +ls: List<&2, Nt.Wd>
  for +s: Nt.State
  for +fs: List<&2, Nt.Fun>
  Sp.Alt({Nt.Ins.run(n, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Nt.Ins.run(Nat.add(k, n), c, ls, s, fs) == Nt.Ins.run(n, c, ls, s, fs) : Nt.Res})

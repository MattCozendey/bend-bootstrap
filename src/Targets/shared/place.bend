import Base
import ../../Shared/ctrl.bend as Ct
import ../../Compiler/Names/impl.bend as Nm

# Places
# ======
#
# Where each part of a program is, when the parts come one after the other. A tree has the sizes of the parts, and each
# node how many parts are below it and the sum of their sizes. So the place of a part, and a new size of one, take a walk
# of one path, and no other part has to change.

type Sums is Data:
  Sums.none{}
  Sums.leaf{n: U32}
  # c: how many sizes there are below; n: their sum
  Sums.node{c: Nat, n: U32, lo: Sums, hi: Sums}

def Sums.count(t: Sums) -> Nat:
  match t:
    case Sums.none{}:
      0n
    case Sums.leaf{_}:
      1n
    case Sums.node{c, _, _, _}:
      c

def Sums.total(t: Sums) -> U32:
  match t:
    case Sums.none{}:
      0
    case Sums.leaf{n}:
      n
    case Sums.node{_, n, _, _}:
      n

def Sums.join(+lo: Sums, +hi: Sums) -> Sums:
  Sums.node{Nat.add(Sums.count(lo), Sums.count(hi)), U32.add(Sums.total(lo), Sums.total(hi)), lo, hi}

def Sums.is_full(t: Sums) -> Bool:
  match t:
    case Sums.node{_, _, lo, hi}:
      Nat.is_eq(Sums.count(lo), Sums.count(hi))
    case _:
      False{}

def Sums.add.go(t: Sums, full: Bool, +n: U32) -> Sums:
  match t:
    case Sums.none{}:
      Sums.leaf{n}
    case Sums.leaf{m}:
      Sums.join(Sums.leaf{m}, Sums.leaf{n})
    case Sums.node{c, m, lo, +hi}:
      match full:
        case True{}:
          Sums.join(Sums.node{c, m, lo, hi}, Sums.leaf{n})
        case False{}:
          Sums.join(lo, Sums.add.go(hi, Sums.is_full(hi), n))

# t, then a part of the size n. The first side of a node is full, so a tree of c parts is no deeper than the bits of c
def Sums.add(+t: Sums, +n: U32) -> Sums:
  Sums.add.go(t, Sums.is_full(t), n)

def Sums.go_lo(t: Sums, i: Nat) -> Bool:
  match t:
    case Sums.node{_, _, lo, _}:
      Nat.is_lt(i, Sums.count(lo))
    case _:
      False{}

def Sums.at.go(t: Sums, in_lo: Bool, +i: Nat) -> U32:
  match t:
    case Sums.none{}:
      0
    case Sums.leaf{n}:
      match i:
        case 0n:
          0
        case 1n+_:
          n
    case Sums.node{_, _, +lo, +hi}:
      match in_lo:
        case True{}:
          Sums.at.go(lo, Sums.go_lo(lo, i), i)
        case False{}:
          +j = Nat.sub(i, Sums.count(lo))
          U32.add(Sums.total(lo), Sums.at.go(hi, Sums.go_lo(hi, j), j))

# the sum of the sizes of the first i parts
def Sums.at(+t: Sums, +i: Nat) -> U32:
  Sums.at.go(t, Sums.go_lo(t, i), i)

def Sums.set.go(t: Sums, in_lo: Bool, +i: Nat, +n: U32) -> Sums:
  match t:
    case Sums.none{}:
      Sums.none{}
    case Sums.leaf{m}:
      Sums.leaf{Bool.pick(U32, Nat.is_eq(i, 0n), n, m)}
    case Sums.node{_, _, +lo, +hi}:
      match in_lo:
        case True{}:
          Sums.join(Sums.set.go(lo, Sums.go_lo(lo, i), i, n), hi)
        case False{}:
          +j = Nat.sub(i, Sums.count(lo))
          Sums.join(lo, Sums.set.go(hi, Sums.go_lo(hi, j), j, n))

# t, where the part i has the size n
def Sums.set(+t: Sums, +i: Nat, +n: U32) -> Sums:
  Sums.set.go(t, Sums.go_lo(t, i), i, n)

# Names
# -----

# which part each name is, and the sizes. The part of a name does not change with the sizes
type Places is Data:
  Places{ks: Nm.Trie<Nat>, sums: Sums}

def Places.none() -> Places:
  Places{Nm.Trie.empty{}, Sums.none{}}

# p, then the part k of the size n
def Places.add(p: Places, k: List<&2, Word(8n)>, n: U32) -> Places:
  match p:
    case Places{ks, +t}:
      Places{Nm.Trie.set(Nat, k, Some{Sums.count(t)}, ks), Sums.add(t, n)}

# a part: its name and its size
type Part is Data:
  Part{k: List<&2, Word(8n)>, n: U32}

# p, then the parts ps
def Places.adds(ps: List<&2, Part>, p: Places) -> Places:
  match ps:
    case Nil{}:
      p
    case Con{Part{k, n}, rest}:
      Places.adds(rest, Places.add(p, k, n))

# A membership check needs only the slot. Resolve its offset when emitting a reference.
def Places.slot(p: Places, k: List<&2, Word(8n)>) -> Maybe<&2, Nat>:
  match p:
    case Places{ks, _}:
      Nm.Trie.get(Nat, k, ks)

# Place named objects directly in input order. The slot table doubles as the
# set of names seen so far, so duplicates need no second table or later pass.
def Places.unique(~A: Data, ~key: A -> List<&2, Word(8n)>, ~size: A -> U32, xs: List<&2, A>, +p: Places) -> Maybe<&2, Places>:
  match xs:
    case Nil{}:
      Some{p}
    case Con{+x, rest}:
      +k = key(x)
      Ct.If(~Maybe<&2, Places>, Maybe.is_none(&2, Nat, Places.slot(p, k)),
        u => Places.unique(~A, ~key, ~size, rest, Places.add(p, k, size(x))),
        u => None{})

def Places.place(i: Maybe<&2, Nat>, at: U32, t: Sums) -> Maybe<&2, U32>:
  match i:
    case None{}:
      None{}
    case Some{j}:
      Some{U32.add(at, Sums.at(t, j))}

# the place of the part k, when the first one is at the place at
def Places.get(p: Places, k: List<&2, Word(8n)>, at: U32) -> Maybe<&2, U32>:
  match p:
    case Places{ks, t}:
      Places.place(Nm.Trie.get(Nat, k, ks), at, t)

def Places.sized(i: Maybe<&2, Nat>, ks: Nm.Trie<Nat>, t: Sums, n: U32) -> Places:
  match i:
    case None{}:
      Places{ks, t}
    case Some{j}:
      Places{ks, Sums.set(t, j, n)}

# p, where the part k has the size n
def Places.set(p: Places, k: List<&2, Word(8n)>, n: U32) -> Places:
  match p:
    case Places{+ks, t}:
      Places.sized(Nm.Trie.get(Nat, k, ks), ks, t, n)

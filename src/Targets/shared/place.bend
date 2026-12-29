import Base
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

def Sums.if(-A: Data, lo: Bool, x: Unit -> A, y: Unit -> A) -> A:
  match lo:
    case True{}:
      x(Unit{})
    case False{}:
      y(Unit{})

# t, then a part of the size n. The first side of a node is full, so a tree of c parts is no deeper than the bits of c
def Sums.add(t: Sums, +n: U32) -> Sums:
  match t:
    case Sums.none{}:
      Sums.leaf{n}
    case Sums.leaf{m}:
      Sums.join(Sums.leaf{m}, Sums.leaf{n})
    case Sums.node{+c, +m, +lo, +hi}:
      Sums.if(Sums, Nat.is_eq(Sums.count(lo), Sums.count(hi)), u => Sums.join(Sums.node{c, m, lo, hi}, Sums.leaf{n}), u => Sums.join(lo, Sums.add(hi, n)))

# the sum of the sizes of the first i parts
def Sums.at(t: Sums, +i: Nat) -> U32:
  match t:
    case Sums.none{}:
      0
    case Sums.leaf{n}:
      Sums.if(U32, Nat.is_eq(i, 0n), u => 0, u => n)
    case Sums.node{_, _, +lo, hi}:
      Sums.if(U32, Nat.is_lt(i, Sums.count(lo)), u => Sums.at(lo, i), u => U32.add(Sums.total(lo), Sums.at(hi, Nat.sub(i, Sums.count(lo)))))

# t, where the part i has the size n
def Sums.set(t: Sums, +i: Nat, +n: U32) -> Sums:
  match t:
    case Sums.none{}:
      Sums.none{}
    case Sums.leaf{m}:
      Sums.leaf{Sums.if(U32, Nat.is_eq(i, 0n), u => n, u => m)}
    case Sums.node{_, _, +lo, +hi}:
      Sums.if(Sums, Nat.is_lt(i, Sums.count(lo)), u => Sums.join(Sums.set(lo, i, n), hi), u => Sums.join(lo, Sums.set(hi, Nat.sub(i, Sums.count(lo)), n)))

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

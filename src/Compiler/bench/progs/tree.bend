# 8 maps over a tree of the bytes, whose results all stay alive: much live data for a collector
import Base

type Tree is Data:
  Leaf{x: Word(8n)}
  Node{l: Tree, r: Tree}

def leaves(xs: List<&2, Word(8n)>) -> List<&2, Tree>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Leaf{x}, leaves(rest)}

def pairs(ts: List<&2, Tree>) -> List<&2, Tree>:
  match ts:
    case Con{a, Con{b, rest}}:
      Con{Node{a, b}, pairs(rest)}
    case Con{a, Nil{}}:
      Con{a, Nil{}}
    case Nil{}:
      Nil{}

# the tree of the leaves ts, in at most fuel rounds of pairs
def grow(fuel: Nat, ts: List<&2, Tree>) -> Tree:
  match fuel ts:
    case 1n+f Con{a, Con{b, rest}}:
      grow(f, pairs(Con{a, Con{b, rest}}))
    case _ Con{a, _}:
      a
    case _ Nil{}:
      Leaf{Word.zero(8n)}

def flip(t: Tree) -> Tree:
  match t:
    case Leaf{x}:
      Leaf{x}
    case Node{l, r}:
      Node{flip(r), flip(l)}

def incs(t: Tree) -> Tree:
  match t:
    case Leaf{x}:
      Leaf{Word.inc(8n, x)}
    case Node{l, r}:
      Node{incs(l), incs(r)}

def maps(n: Nat, +t: Tree, kept: List<&2, Tree>) -> List<&2, Tree>:
  match n:
    case 0n:
      Con{t, kept}
    case 1n+p:
      maps(p, incs(flip(t)), Con{t, kept})

def flat(t: Tree, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Leaf{x}:
      Con{x, acc}
    case Node{l, r}:
      flat(l, flat(r, acc))

def flats(ts: List<&2, Tree>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ts:
    case Nil{}:
      acc
    case Con{t, rest}:
      flats(rest, flat(t, acc))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  flats(maps(8n, grow(32n, leaves(i)), Nil{}), Nil{})

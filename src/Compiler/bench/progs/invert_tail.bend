# a tree turned inside out: a tail loop down its long left spine that mirrors each right subtree
import Base

type Tree is Data:
  Leaf{}
  Node{l: Tree, x: Word(8n), r: Tree}

def plant(xs: List<&2, Word(8n)>, t: Tree) -> Tree:
  match xs:
    case Nil{}:
      t
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      plant(rest, Node{t, a, Node{Node{Leaf{}, b, Leaf{}}, c, Node{Leaf{}, d, Leaf{}}}})
    case Con{a, rest}:
      plant(rest, Node{t, a, Leaf{}})

def mirror(t: Tree) -> Tree:
  match t:
    case Leaf{}:
      Leaf{}
    case Node{l, x, r}:
      Node{mirror(r), x, mirror(l)}

def invert(t: Tree, acc: Tree) -> Tree:
  match t:
    case Leaf{}:
      acc
    case Node{l, x, r}:
      invert(l, Node{mirror(r), x, acc})

def flat(t: Tree, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Leaf{}:
      acc
    case Node{l, x, r}:
      flat(r, Con{x, flat(l, acc)})

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  flat(invert(plant(i, Leaf{}), Leaf{}), Nil{})

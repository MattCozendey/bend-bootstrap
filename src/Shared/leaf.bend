import Base

# Leaf trees
# ==========
#
# Binary leaf tree: parallel form of a non-empty list. Associative joins build
# balanced trees without forcing left-to-right order.

type Leaf<-A: Data> is Data:
  Leaf.one{x: A}
  Leaf.two{lo: Leaf<A>, hi: Leaf<A>}

def Leaf.map(~A: Data, ~B: Data, ~C: Data, ~f: C -> A -> B, +c: C, t: Leaf<A>) -> Leaf<B>:
  match t:
    case Leaf.one{x}:
      Leaf.one{f(c, x)}
    case Leaf.two{lo, hi}:
      Leaf.two{Leaf.map(~A, ~B, ~C, ~f, c, lo), Leaf.map(~A, ~B, ~C, ~f, c, hi)}

def Leaf.fold(~A: Data, ~B: Data, ~one: A -> B, ~two: B -> B -> B, t: Leaf<A>) -> B:
  match t:
    case Leaf.one{x}:
      one(x)
    case Leaf.two{lo, hi}:
      two(Leaf.fold(~A, ~B, ~one, ~two, lo), Leaf.fold(~A, ~B, ~one, ~two, hi))

def Leaf.to_list.go(~A: Data, t: Leaf<A>, acc: List<&2, A>) -> List<&2, A>:
  match t:
    case Leaf.one{x}:
      Con{x, acc}
    case Leaf.two{lo, hi}:
      Leaf.to_list.go(~A, lo, Leaf.to_list.go(~A, hi, acc))

def Leaf.to_list(~A: Data, t: Leaf<A>) -> List<&2, A>:
  Leaf.to_list.go(~A, t, Nil{})

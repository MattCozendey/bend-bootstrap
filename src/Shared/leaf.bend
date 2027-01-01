import Base

# Leaf trees
# ==========
#
# Binary leaf tree: parallel form of a non-empty list. Associative joins build
# balanced trees without forcing left-to-right order.

type Leaf<-A: Data> is Data:
  Leaf.one{x: A}
  Leaf.two{lo: Leaf<A>, hi: Leaf<A>}

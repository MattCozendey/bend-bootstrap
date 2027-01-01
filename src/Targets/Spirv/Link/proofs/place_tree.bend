import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/place_names.bend as Pn
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk

# The places of the functions, from the tree of their sizes
# =========================================================

# reference sequential placement (used by proofs to reason about Bodies.places via tree.is)
def Places.of(bs: List<&2, Cd.Body>, +at: U32, t: Nm.Trie<U32>) -> Nm.Trie<U32>:
  match bs:
    case Nil{}:
      t
    case Con{Cd.Body{f, _, n, _}, rest}:
      Places.of(rest, U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t))

def run.same(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>) -> {Pn.Run(Lk.Bodies.parts(bs), at, t) == Places.of(bs, at, t) : Nm.Trie<U32>}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, _, +n, _}, +rest}:
      run.same(rest, U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t))

# LAW: the tree gives each function the place that sequential placement gives it
def tree.is(+bs: List<&2, Cd.Body>, +at: U32, +k: List<&2, Word(8n)>) ->
  {Pl.Places.get(Lk.Bodies.places(bs), k, at) == Nm.Trie.get(U32, k, Places.of(bs, at, Nm.Trie.empty{})) : Maybe<&2, U32>}:
  %run.same(bs, at, Nm.Trie.empty{}) : {Pl.Places.get(Lk.Bodies.places(bs), k, at) == Nm.Trie.get(U32, k, _) : Maybe<&2, U32>}
  Pn.run.is(Lk.Bodies.parts(bs), at, k)


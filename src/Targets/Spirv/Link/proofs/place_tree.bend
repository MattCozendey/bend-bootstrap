import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/place_names.bend as Pn
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk

# The places of the functions, from the tree of their sizes
# =========================================================

def run.same(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>) -> {Pn.Run(Lk.Bodies.parts(bs), at, t) == Lk.Places.of(bs, at, t) : Nm.Trie<U32>}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, _, +n, _}, +rest}:
      run.same(rest, U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t))

# LAW: the tree gives each function the place that the linker gives it
def tree.is(+bs: List<&2, Cd.Body>, +at: U32, +k: List<&2, Word(8n)>) ->
  {Pl.Places.get(Pl.Places.adds(Lk.Bodies.parts(bs), Pl.Places.none()), k, at) == Nm.Trie.get(U32, k, Lk.Places.of(bs, at, Nm.Trie.empty{})) : Maybe<&2, U32>}:
  %run.same(bs, at, Nm.Trie.empty{}) : {Pl.Places.get(Pl.Places.adds(Lk.Bodies.parts(bs), Pl.Places.none()), k, at) == Nm.Trie.get(U32, k, _) : Maybe<&2, U32>}
  Pn.run.is(Lk.Bodies.parts(bs), at, k)

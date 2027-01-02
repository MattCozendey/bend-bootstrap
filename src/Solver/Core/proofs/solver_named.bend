import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../rest.bend as Y
import ../solver.bend as V
import ./solver_check.bend as Ck

# The names of a book
# ===================
#
# V.Names.of(ks) has the names ks and no other.

def name_put(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +x: Bool, +s: Nm.Trie<Bool>, -r: Bool, ih: {Y.Marks.has(k, s) == r : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{x}, s)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Y.Marks.has(_, Nm.Trie.set(Bool, j, Some{x}, s)) == b : Bool}
      %Np.get.same(Bool, j, Some{x}, s) : {Ck.is_marked(Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, Some{x}, s))) == Ck.is_marked(_) : Bool}
      {==}
    case False{}:
      %ih : {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{x}, s)) == _ : Bool}
      %Np.get.other(Bool, k, j, Some{x}, s, Np.name.sym(j, k, e)) : {Ck.is_marked(Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{x}, s))) == Ck.is_marked(_) : Bool}
      {==}

def named(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> {Y.Marks.has(k, V.Names.of(ks)) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      Ck.marks_empty(k)
    case Con{+j, +rest}:
      name_put(Sd.Name.is_eq(j, k), j, k, Y.Marks.has(j, V.Names.of(rest)), V.Names.of(rest), Th.Names.has(rest, k), named(rest, k), {==})

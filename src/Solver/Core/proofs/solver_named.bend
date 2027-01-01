import Base
import ../../../Shared/shared.bend as Sd
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../rest.bend as Y
import ../solver.bend as V
import ./solver_check.bend as Ck
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx

# The names of a book
# ===================
#
# V.Names.of(ks) has the names ks and no other.

def name_put(b: Bool, +j: Ctx.Name(), +k: Ctx.Name(), +x: Bool, +s: Ctx.Marks(), -r: Bool, ih: {Y.Marks.has(k, s) == r : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{x}, s)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : Bo.True(Y.Marks.has(_, Nm.Trie.set(Bool, j, Some{x}, s)))
      Equal.cong(Maybe<&2, Bool>, Bool, m => Ck.is_marked(m), Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, Some{x}, s)), Some{x}, Np.get.same(Bool, j, Some{x}, s))
    case False{}:
      Equal.trans(Bool, Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{x}, s)), Y.Marks.has(k, s), r,
        Equal.cong(Maybe<&2, Bool>, Bool, m => Ck.is_marked(m), Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{x}, s)), Nm.Trie.get(Bool, k, s),
          Np.get.other(Bool, k, j, Some{x}, s, Np.name.sym(j, k, e))), ih)

def named(ks: Ctx.Names(), +k: Ctx.Name()) -> {Y.Marks.has(k, V.Names.of(ks)) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      Ck.marks_empty(k)
    case Con{+j, +rest}:
      name_put(Sd.Name.is_eq(j, k), j, k, Y.Marks.has(j, V.Names.of(rest)), V.Names.of(rest), Th.Names.has(rest, k), named(rest, k), {==})

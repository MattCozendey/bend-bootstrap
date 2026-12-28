import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Fx

def and.both(a: Bool, b: Bool) -> {Fx.And.then(b, u => a) == Bool.and(a, b) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def book.found_whole.eq(+k: Nat, +ds: List<&2, Bk.Def>) -> {Fx.Book.is_found_whole(k, ds) == Bool.and(Fx.Book.is_found(k, ds), Fx.Book.is_whole(ds)) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +q = Fx.Links.question(Fx.Trie.links(Fx.Defs.of(ds)))
      and.both(Fx.Question.is_found(U32.from_nat(1n+p), q), Fx.Question.whole(q))

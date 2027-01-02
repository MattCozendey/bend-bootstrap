import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Fx
import ../../../Shared/shared.bend as Sd

def book.found_whole.eq(+k: Nat, +ds: List<&2, Bk.Def>) -> {Fx.Book.is_found_whole(k, ds) == Bool.and(Fx.Book.is_found(k, ds), Fx.Book.is_whole(ds)) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +q = Fx.Links.question(Fx.Trie.links(Fx.Defs.of(ds)))
      {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> {Sd.Bool.then(b2, u => a2) == Bool.and(a2, b2) : Bool}}(Fx.Question.is_found(U32.from_nat(1n+p), q), Fx.Question.whole(q))

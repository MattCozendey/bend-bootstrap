# Facts: what the answer True says
# ================================
#
# The answer True for the defs of t: main has a def, the walk from it came to its end, and the
# book that the solver got is typed and live, with each name once. The law of the solver
# (Law.Book of src/Solver/Core/laws.bend) is an argument.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Solver/spec.bend as D
import ../../Solver/Core/laws.bend as La
import ../Names/impl.bend as Nm
import ../shared/wasm/kit.bend as K
import ./impl.bend as F
import ./proofs/ask.bend as As

def Good(+ds: List<&2, Bk.Def>) -> Type:
  Sigma<D.Defs.Good(ds, 0n, ds), _ => La.Defs.Distinct(ds)>

# n: the room of the walk
type Used<-t: Nm.Trie<Bk.Def>, -n: Nat> is Type:
  Used{
    k: List<&2, Word(8n)>,
    T: Bk.Term,
    v: Bk.Term,
    o: Bool,
    seen: Nm.Trie<Unit>,
    out: List<&2, Bk.Def>,
    more: List<&2, List<&2, Word(8n)>>,
    main: {Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
    walk: {F.Used.walk(n, t) == F.Walk{seen, out, more, True{}} : F.Walk},
    good: Good(F.Used.book(T, out))}

def walk.good(w: F.Walk, +k: U32, +n: Nat, +t: Nm.Trie<Bk.Def>, +j: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  em: {Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t) == Some{Bk.Def{j, T, v, o}} : Maybe<&2, Bk.Def>}, ew: {F.Used.walk(n, t) == w : F.Walk}, h: {F.Walk.is_found(k, T, w) == True{} : Bool}, book: La.Law.Book()) -> Used<t, n>:
  match w:
    case F.Walk{+seen, +out, +more, True{}}:
      Used{j, T, v, o, seen, out, more, em, ew, As.found.good(F.Used.book(T, out), k, h, book)}
    case F.Walk{_, _, _, False{}}:
      K.ff(Used<t, n>, h)

def main.good(m: Maybe<&2, Bk.Def>, +k: U32, +n: Nat, +t: Nm.Trie<Bk.Def>, em: {Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t) == m : Maybe<&2, Bk.Def>}, en: {F.Walk.room() == n : Nat}, h: {F.Main.is_found(k, m, t) == True{} : Bool}, book: La.Law.Book()) -> Used<t, n>:
  match m:
    case None{}:
      K.ff(Used<t, n>, h)
    case Some{Bk.Def{+j, +T, +v, +o}}:
      walk.good(F.Used.walk(n, t), k, n, t, j, T, v, o, em, {==},
        (%en : {F.Walk.is_found(k, T, F.Used.walk(_, t)) == True{} : Bool}; h : {F.Walk.is_found(k, T, F.Used.walk(n, t)) == True{} : Bool}), book)

def if.good(k: Nat, +t: Nm.Trie<Bk.Def>, +n: Nat, en: {F.Walk.room() == n : Nat}, h: {F.Found.if(k, u => t) == True{} : Bool}, book: La.Law.Book()) -> Used<t, n>:
  match k:
    case 0n:
      K.ff(Used<t, n>, h)
    case 1n++p:
      main.good(Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t), U32.from_nat(1n+p), n, t, {==}, en, h, book)

# FACT: when our solver finds the defs of t, the book that main uses is typed and live
def found.good(+t: Nm.Trie<Bk.Def>, +n: Nat, en: {F.Walk.room() == n : Nat}, h: {F.Trie.found(t) == True{} : Bool}, book: La.Law.Book()) -> Used<t, n>:
  if.good(F.Trie.steps(t), t, n, en, h, book)

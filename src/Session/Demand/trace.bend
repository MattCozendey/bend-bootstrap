import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../../Compiler/Names/impl.bend as Nm
import ../../Program/impl.bend as Pg
import ../../Front/Text/impl.bend as X
import ../../Front/Gate/impl.bend as G
import ../../Front/Gate/part.bend as P

# Why is this definition in the module? Use the same type and body
# references as Book.part. Each name enters the queue at most once.
type Visit is Data:
  Visit{k: X.Bytes, parents: P.Names()}

type Queue is Data:
  Queue{front: List<&2, Visit>, back: List<&2, Visit>, seen: Nm.Trie<Bool>}

def Queue.push(ks: P.Names(), +path: P.Names(), back: List<&2, Visit>) -> List<&2, Visit>:
  match ks:
    case Nil{}:
      back
    case Con{k, r}:
      Queue.push(r, path, Con{Visit{k, path}, back})

def Queue.next(front: List<&2, Visit>, back: List<&2, Visit>, seen: Nm.Trie<Bool>) -> Queue:
  match front:
    case Nil{}:
      Queue{List.reverse(&2, Visit, back), Nil{}, seen}
    case Con{v, r}:
      Queue{Con{v, r}, back, seen}

def Queue.add(m: P.Met, path: P.Names(), front: List<&2, Visit>, back: List<&2, Visit>) -> Queue:
  match m:
    case P.Met{ks, seen}:
      Queue.next(front, Queue.push(ks, path, back), seen)

def Path.show(ks: P.Names(), out: X.Bytes) -> X.Bytes:
  match ks:
    case Nil{}:
      out
    case Con{k, r}:
      Path.show(r, X.Bytes.cat(k, X.Bytes.cat(X.Bytes.of(" -> "), out)))

def Path.step(hit: Bool, +k: X.Bytes, +parents: P.Names(), next: Unit -> X.Bytes) -> X.Bytes:
  match hit:
    case True{}:
      Path.show(parents, k)
    case False{}:
      next(Unit{})

def Path.walk(n: Nat, q: Queue, +t: Nm.Trie<Bk.Def>, +goal: X.Bytes) -> X.Bytes:
  match n q:
    case 1n+p Queue{Con{Visit{+k, +parents}, rest}, back, seen}:
      Path.step(Sd.Name.is_eq(k, goal), k, parents, u =>
        Path.walk(p, Queue.add(P.Met.def(Nm.Trie.get(Bk.Def, k, t), P.Met{Nil{}, seen}),
          Con{k, parents}, rest, back), t, goal))
    case _ Queue{Nil{}, _, _}:
      X.Bytes.of("outside main's reach")
    case _ _:
      G.Error.of(X.Bytes.of("incomplete reach"))

def Path.start(main: Maybe<&2, Bk.Def>, t: Nm.Trie<Bk.Def>, goal: X.Bytes, n: Nat) -> X.Bytes:
  match main:
    case Some{_}:
      +k = Pg.Program.name.main()
      Path.walk(n, Queue.add(P.Met.names([k], P.Met{Nil{}, Nm.Trie.empty{}}), Nil{}, Nil{}, Nil{}), t, goal)
    case None{}:
      G.Error.of(X.Bytes.of("missing main"))

def Path.of(w: G.Written, goal: X.Bytes) -> X.Bytes:
  match w:
    case G.Written.book{+ds}:
      +t = P.Defs.index(ds, Nm.Trie.empty{})
      Path.start(Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t), t, goal, 1n+List.length(&2, Bk.Def, ds))
    case G.Written.refused{why}:
      G.Error.of(why)
    case G.Written.short{_}:
      G.Error.of(X.Bytes.of("expected a full book"))

# How many other definitions depend on a given name? Invert the same
# edges once, then walk from that name. Neither cycles nor diamonds
# add a definition twice. A hub query covers the whole checking book.
def Users.add(ks: P.Names(), +user: X.Bytes, +index: Nm.Trie<P.Names()>) -> Nm.Trie<P.Names()>:
  match ks:
    case Nil{}:
      index
    case Con{+k, rest}:
      +old = Maybe.default(&2, P.Names(), Nm.Trie.get(P.Names(), k, index), Nil{})
      Users.add(rest, user, Nm.Trie.set(P.Names(), k, Some{Con{user, old}}, index))

def Users.def(m: P.Met, k: X.Bytes, index: Nm.Trie<P.Names()>) -> Nm.Trie<P.Names()>:
  match m:
    case P.Met{ks, _}:
      Users.add(ks, k, index)

def Users.of(ds: List<&2, Bk.Def>, index: Nm.Trie<P.Names()>) -> Nm.Trie<P.Names()>:
  match ds:
    case Nil{}:
      index
    case Con{Bk.Def{+k, ty, v, o}, rest}:
      +m = P.Met.def(Some{Bk.Def{k, ty, v, o}}, P.Met{Nil{}, Nm.Trie.empty{}})
      Users.of(rest, Users.def(m, k, index))

def Users.count(n: Nat, m: P.Met, +index: Nm.Trie<P.Names()>, total: U32) -> X.Bytes:
  match n m:
    case _ P.Met{Nil{}, _}:
      X.Bytes.cat(X.Bytes.num(U32.sub(total, 1)), X.Bytes.of(" other definitions"))
    case 1n+p P.Met{Con{k, ks}, seen}:
      +users = Maybe.default(&2, P.Names(), Nm.Trie.get(P.Names(), k, index), Nil{})
      Users.count(p, P.Met.names(users, P.Met{ks, seen}), index, U32.add(total, 1))
    case _ _:
      G.Error.of(X.Bytes.of("incomplete reach"))

def Users.start(d: Maybe<&2, Bk.Def>, +ds: List<&2, Bk.Def>, goal: X.Bytes) -> X.Bytes:
  match d:
    case Some{_}:
      Users.count(List.length(&2, Bk.Def, ds), P.Met.names([goal], P.Met{Nil{}, Nm.Trie.empty{}}), Users.of(ds, Nm.Trie.empty{}), 0)
    case None{}:
      G.Error.of(X.Bytes.of("unknown declaration"))

def Users.book(w: G.Written, +goal: X.Bytes) -> X.Bytes:
  match w:
    case G.Written.book{+ds}:
      Users.start(Nm.Trie.get(Bk.Def, goal, P.Defs.index(ds, Nm.Trie.empty{})), ds, goal)
    case G.Written.refused{why}:
      G.Error.of(why)
    case G.Written.short{_}:
      G.Error.of(X.Bytes.of("expected a full book"))

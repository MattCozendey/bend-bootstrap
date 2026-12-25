import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../impl.bend as S

# Search
# ======
#
# What the solver tries next. Nothing here is trusted: solver.bend checks each try, and no law reads this file.

# bodies for the holes, and which defs to check as a book of their own: those of the names, or all
type Try is Data:
  Try{world: List<&2, Bk.Term>, part: Maybe<&2, List<&2, List<&2, Word(8n)>>>}

# the def at the index i of the book that was checked has the byte b, and not 1 (impl.bend)
type Bad is Data:
  Bad{i: Nat, b: Maybe<&2, Word(8n)>}

# what is tried next: the book as it is; or, when defs of it are bad, all defs that name none of them, and no
# def that is left out for that. out: the names of the defs that are left out
type State is Data:
  State.book{ds: List<&2, Bk.Def>}
  State.rest{ds: List<&2, Bk.Def>, out: Nm.Trie<Bool>}

type Next is Data:
  Next.none{}
  Next.try{t: Try, p: State}

# The names that a term names, before acc
def Term.names(t: Bk.Term, acc: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Ref{k}:
      Con{k, acc}
    case Bk.Term.Ann{x, T}:
      Term.names(x, Term.names(T, acc))
    case Bk.Term.Let{_, v, f}:
      Term.names(v, Term.names(f, acc))
    case Bk.Term.Typ{q}:
      Term.names(q, acc)
    case Bk.Term.Min{a, b}:
      Term.names(a, Term.names(b, acc))
    case Bk.Term.All{_, A, B}:
      Term.names(A, Term.names(B, acc))
    case Bk.Term.Lam{_, f}:
      Term.names(f, acc)
    case Bk.Term.App{_, f, x}:
      Term.names(f, Term.names(x, acc))
    case Bk.Term.Sig{_, A, B}:
      Term.names(A, Term.names(B, acc))
    case Bk.Term.Tup{_, a, b}:
      Term.names(a, Term.names(b, acc))
    case Bk.Term.Prj{h}:
      Term.names(h, acc)
    case Bk.Term.Mat{_, h, m}:
      Term.names(h, Term.names(m, acc))
    case Bk.Term.Eql{a, b, T}:
      Term.names(a, Term.names(b, Term.names(T, acc)))
    case Bk.Term.Rwt{e, P, f}:
      Term.names(e, Term.names(P, Term.names(f, acc)))
    case _:
      acc

def Marks.has(+k: List<&2, Word(8n)>, s: Nm.Trie<Bool>) -> Bool:
  Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, k, s))

def Marks.any(ks: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{k, rest}:
      Bool.pick(Bool, Marks.has(k, s), True{}, Marks.any(rest, s))

# the defs that are left. ks: their names, the last one first
type Left is Data:
  Left{ks: List<&2, List<&2, Word(8n)>>, out: Nm.Trie<Bool>}

# whether the def at the index i is the first one of bad
def Bad.is(bad: List<&2, Bad>, i: Nat) -> Bool:
  match bad:
    case Nil{}:
      False{}
    case Con{Bad{j, _}, _}:
      Nat.is_eq(j, i)

def Bad.rest(is_bad: Bool, bad: List<&2, Bad>) -> List<&2, Bad>:
  match is_bad bad:
    case True{} Con{_, rest}:
      rest
    case _ bad:
      bad

def Left.put(is_out: Bool, k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, out: Nm.Trie<Bool>) -> Left:
  match is_out:
    case True{}:
      Left{ks, Nm.Trie.set(Bool, k, Some{True{}}, out)}
    case False{}:
      Left{Con{k, ks}, out}

# i: the index that the next def had in the book that was checked, where the defs of out were not
def Left.go(ds: List<&2, Bk.Def>, +bad: List<&2, Bad>, +i: Nat, l: Left) -> Left:
  match ds l:
    case Nil{} l:
      l
    case Con{Bk.Def{+k, T, v, _}, rest} Left{ks, +out}:
      +was = Marks.has(k, out)
      +is_bad = Bool.and(Bool.not(was), Bad.is(bad, i))
      Left.go(
        rest,
        Bad.rest(is_bad, bad),
        Bool.pick(Nat, was, i, 1n+i),
        Left.put(Bool.or(Bool.or(was, is_bad), Marks.any(Term.names(T, Term.names(v, Nil{})), out)), k, ks, out))

def Next.left(ds: List<&2, Bk.Def>, l: Left) -> Next:
  match l:
    case Left{ks, out}:
      Next.try{Try{Nil{}, Some{ks}}, State.rest{ds, out}}

def State.first(i: S.Instance) -> State:
  match i:
    case S.Instance{ds, _}:
      State.book{ds}

# bad: the bad defs of the last try, in their order
def State.next(p: State, bad: List<&2, Bad>) -> Next:
  match p bad:
    case State.book{+ds} _:
      Next.try{Try{Nil{}, None{}}, State.rest{ds, Nm.Trie.empty{}}}
    case State.rest{_, _} Nil{}:
      Next.none{}
    case State.rest{+ds, out} Con{b, rest}:
      Next.left(ds, Left.go(ds, Con{b, rest}, 0n, Left{Nil{}, out}))

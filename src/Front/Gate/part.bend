import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Program/impl.bend as Pg
import ../../Solver/Core/rest.bend as Y
import ../../Solver/Core/solver.bend as V

# The part that runs
# ==================
#
# The solver has checked each def. The program needs only those that main reaches: most of our own source is proofs. So
# the compiler gets the book without the others. Which ones those are is a guess that Book.part checks.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# The guess
# ---------

def Defs.index(ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  match ds:
    case Nil{}:
      t
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Defs.index(rest, Nm.Trie.set(Bk.Def, k, Some{Bk.Def{k, T, v, o}}, t))

# s: the names that were met. ks: those of them that are new
type Met is Data:
  Met{ks: Names(), s: Nm.Trie<Bool>}

def Met.add(is_old: Bool, +k: List<&2, Word(8n)>, m: Met) -> Met:
  match is_old m:
    case True{} m:
      m
    case False{} Met{ks, s}:
      Met{Con{k, ks}, Y.Marks.put(k, s)}

def Met.has(m: Met, k: List<&2, Word(8n)>) -> Bool:
  match m:
    case Met{_, s}:
      Y.Marks.has(k, s)

def Met.names(js: Names(), +m: Met) -> Met:
  match js:
    case Nil{}:
      m
    case Con{+j, rest}:
      Met.names(rest, Met.add(Met.has(m, j), j, m))

def Met.def(d: Maybe<&2, Bk.Def>, m: Met) -> Met:
  match d:
    case Some{Bk.Def{_, T, v, _}}:
      Met.names(Y.Seen.ks(Y.Term.seen(v, Y.Term.seen(T, Y.Seen{Nil{}, Nm.Trie.empty{}}))), m)
    case None{}:
      m

# the names that those of m reach. n: at least how many names there are
def Met.all(n: Nat, m: Met, +t: Nm.Trie<Bk.Def>) -> Nm.Trie<Bool>:
  match n m:
    case _ Met{Nil{}, s}:
      s
    case 0n Met{Con{_, _}, s}:
      s
    case 1n+p Met{Con{k, ks}, s}:
      Met.all(p, Met.def(Nm.Trie.get(Bk.Def, k, t), Met{ks, s}), t)

# the names of ds that are not in s
def Defs.rest(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> Names():
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Bool.pick(Names() -> Names(), Y.Marks.has(k, s), r => r, r => Con{k, r})(Defs.rest(rest, s))

# names of ds that the def root does not reach. t: the defs of ds by name
def Book.spare.from(+root: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>) -> Names():
  Defs.rest(ds, Met.all(1n+List.length(&2, Bk.Def, ds), Met.names([root], Met{Nil{}, Nm.Trie.empty{}}), t))

# names of ds that main does not reach
def Book.spare(+ds: List<&2, Bk.Def>) -> Names():
  Book.spare.from(Pg.Program.name.main(), ds, Defs.index(ds, Nm.Trie.empty{}))

# The check
# ---------

# the defs of ds with no name in s
def Defs.out(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Bool.pick(List<&2, Bk.Def> -> List<&2, Bk.Def>, Y.Marks.has(k, s), r => r, r => Con{Bk.Def{k, T, v, o}, r})(Defs.out(rest, s))

# whether t names nothing in s
def Term.clear(t: Bk.Term, +s: Nm.Trie<Bool>) -> Bool:
  match t:
    case Bk.Term.Ref{k}:
      Bool.not(Y.Marks.has(k, s))
    case Bk.Term.Ann{x, T}:
      Bool.and(Term.clear(x, s), Term.clear(T, s))
    case Bk.Term.Let{_, v, f}:
      Bool.and(Term.clear(v, s), Term.clear(f, s))
    case Bk.Term.Typ{q}:
      Term.clear(q, s)
    case Bk.Term.Min{a, b}:
      Bool.and(Term.clear(a, s), Term.clear(b, s))
    case Bk.Term.All{_, A, B}:
      Bool.and(Term.clear(A, s), Term.clear(B, s))
    case Bk.Term.Lam{_, f}:
      Term.clear(f, s)
    case Bk.Term.App{_, f, x}:
      Bool.and(Term.clear(f, s), Term.clear(x, s))
    case Bk.Term.Sig{_, A, B}:
      Bool.and(Term.clear(A, s), Term.clear(B, s))
    case Bk.Term.Tup{_, a, b}:
      Bool.and(Term.clear(a, s), Term.clear(b, s))
    case Bk.Term.Prj{h}:
      Term.clear(h, s)
    case Bk.Term.Mat{_, h, m}:
      Bool.and(Term.clear(h, s), Term.clear(m, s))
    case Bk.Term.Eql{a, b, T}:
      Bool.and(Term.clear(a, s), Bool.and(Term.clear(b, s), Term.clear(T, s)))
    case Bk.Term.Rwt{e, P, f}:
      Bool.and(Term.clear(e, s), Bool.and(Term.clear(P, s), Term.clear(f, s)))
    case _:
      True{}

def Defs.clear(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{_, T, v, _}, rest}:
      Bool.and(Bool.and(Term.clear(T, s), Term.clear(v, s)), Defs.clear(rest, s))

# whether the defs ds do without the names in s, and main is not one of them
def Part.is_whole(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> Bool:
  Bool.and(Bool.not(Y.Marks.has(Pg.Program.name.main(), s)), Defs.clear(ds, s))

def Part.if(is_whole: Bool, part: List<&2, Bk.Def>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match is_whole:
    case True{}:
      part
    case False{}:
      ds

def Part.of(+part: List<&2, Bk.Def>, +s: Nm.Trie<Bool>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Part.if(Part.is_whole(part, s), part, ds)

def Part.on(+s: Nm.Trie<Bool>, +ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Part.of(Defs.out(ds, s), s, ds)

# the defs of ds that main reaches, or all of them if the guess was wrong
def Book.part(+ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Part.on(V.Marks.of(Book.spare(ds)), ds)

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm

# Terms
# =====
#
# The solver's own form of a book: a def is its index, so that a reference to a def needs no
# lookup, and a label has its hash, so that two labels that differ are told apart in one
# comparison. Tm.of gives the term of a term of the book, and Dfs.of the defs of its defs.

# Types
# -----

# a label, and the hash of its name
type Label is Data:
  Label{h: U32, k: List<&2, Word(8n)>}

type Tm is Data:
  Tm.Var{i: Nat}
  # the def at the index d of the book
  Tm.Ref{d: Nat}
  # the name of no def of the book
  Tm.Out{k: List<&2, Word(8n)>}
  Tm.Ann{x: Tm, T: Tm}
  Tm.Let{q: Bk.Quan, v: Tm, f: Tm}
  Tm.Typ{q: Tm}
  Tm.Min{a: Tm, b: Tm}
  Tm.All{q: Bk.Quan, A: Tm, B: Tm}
  Tm.Lam{q: Bk.Quan, f: Tm}
  Tm.App{q: Bk.Quan, f: Tm, x: Tm}
  Tm.Sig{q: Bk.Quan, A: Tm, B: Tm}
  Tm.Tup{q: Bk.Quan, a: Tm, b: Tm}
  Tm.Prj{h: Tm}
  Tm.Enu{ks: List<&2, Label>}
  Tm.Lab{k: Label}
  Tm.Mat{k: Label, h: Tm, m: Tm}
  Tm.Efq{}
  Tm.Eql{a: Tm, b: Tm, T: Tm}
  Tm.Rfl{}
  Tm.Rwt{e: Tm, P: Tm, f: Tm}

# a def of the book: its name, its type, its body, and whether it is opaque
type Df is Data:
  Df{k: List<&2, Word(8n)>, T: Tm, v: Tm, o: Bool}

# Labels
# ------

def Label.of(+k: List<&2, Word(8n)>) -> Label:
  Label{Nm.Name.hash(k), k}

# two labels have one name
def Label.is_eq(a: Label, b: Label) -> Bool:
  match a b:
    case Label{h, j} Label{i, k}:
      Nm.Node.has(h, j, i, k)

def Labels.of(ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Label>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Label.of(k), Labels.of(rest)}

# Names
# -----

# the index of the first def of each name, from the index i on
def Names.of(ds: List<&2, Bk.Def>, +i: Nat) -> Nm.Trie<Nat>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{Bk.Def{k, _, _, _}, rest}:
      Nm.Trie.set(Nat, k, Some{i}, Names.of(rest, 1n+i))

def Tm.ref(d: Maybe<&2, Nat>, k: List<&2, Word(8n)>) -> Tm:
  match d:
    case Some{i}:
      Tm.Ref{i}
    case None{}:
      Tm.Out{k}

# Terms
# -----

# the term t of the book, with each name of a def as the def's index
def Tm.of(t: Bk.Term, +names: Nm.Trie<Nat>) -> Tm:
  match t:
    case Bk.Term.Var{i}:
      Tm.Var{i}
    case Bk.Term.Ref{+k}:
      Tm.ref(Nm.Trie.get(Nat, k, names), k)
    case Bk.Term.Ann{x, T}:
      Tm.Ann{Tm.of(x, names), Tm.of(T, names)}
    case Bk.Term.Let{q, v, f}:
      Tm.Let{q, Tm.of(v, names), Tm.of(f, names)}
    case Bk.Term.Typ{q}:
      Tm.Typ{Tm.of(q, names)}
    case Bk.Term.Min{a, b}:
      Tm.Min{Tm.of(a, names), Tm.of(b, names)}
    case Bk.Term.All{q, A, B}:
      Tm.All{q, Tm.of(A, names), Tm.of(B, names)}
    case Bk.Term.Lam{q, f}:
      Tm.Lam{q, Tm.of(f, names)}
    case Bk.Term.App{q, f, x}:
      Tm.App{q, Tm.of(f, names), Tm.of(x, names)}
    case Bk.Term.Sig{q, A, B}:
      Tm.Sig{q, Tm.of(A, names), Tm.of(B, names)}
    case Bk.Term.Tup{q, a, b}:
      Tm.Tup{q, Tm.of(a, names), Tm.of(b, names)}
    case Bk.Term.Prj{h}:
      Tm.Prj{Tm.of(h, names)}
    case Bk.Term.Enu{ks}:
      Tm.Enu{Labels.of(ks)}
    case Bk.Term.Lab{k}:
      Tm.Lab{Label.of(k)}
    case Bk.Term.Mat{k, h, m}:
      Tm.Mat{Label.of(k), Tm.of(h, names), Tm.of(m, names)}
    case Bk.Term.Efq{}:
      Tm.Efq{}
    case Bk.Term.Eql{a, b, T}:
      Tm.Eql{Tm.of(a, names), Tm.of(b, names), Tm.of(T, names)}
    case Bk.Term.Rfl{}:
      Tm.Rfl{}
    case Bk.Term.Rwt{e, P, f}:
      Tm.Rwt{Tm.of(e, names), Tm.of(P, names), Tm.of(f, names)}

# the defs of the book, in their order
def Dfs.go(ds: List<&2, Bk.Def>, +names: Nm.Trie<Nat>) -> List<&2, Df>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, T, v, o}, rest}:
      Con{Df{k, Tm.of(T, names), Tm.of(v, names), o}, Dfs.go(rest, names)}

def Dfs.of(+ds: List<&2, Bk.Def>) -> List<&2, Df>:
  Dfs.go(ds, Names.of(ds, 0n))

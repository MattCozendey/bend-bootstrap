import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm

# Terms
# =====
#
# The solver's own form of a book: a def is its index, so that a reference to a def needs no
# lookup, and a label is a number, so that two labels are compared as two numbers and a term
# holds no name of a label. Tm.of gives the term of a term of the book, and Dfs.of the defs of its defs.

# Types
# -----

# a label: the number of its name in the book. Q0, Q1 and Q2 are 0, 1 and 2
type Label is Data:
  Label{i: Nat}

# the numbers of the names of the labels, the names, the last number first, and how many
# there are
type Labels is Data:
  Labels{numbers: Nm.Trie<Nat>, names: List<&2, List<&2, Word(8n)>>, count: Nat}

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

# the label of a quantity
def Label.quan(q: Bk.Quan) -> Label:
  match q:
    case Bk.Quan.Q0{}:
      Label{0n}
    case Bk.Quan.Q1{}:
      Label{1n}
    case Bk.Quan.Q2{}:
      Label{2n}

# two labels have one name
def Label.is_eq(a: Label, b: Label) -> Bool:
  match a b:
    case Label{i} Label{j}:
      Nat.is_eq(i, j)

def Name.q0() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(81), Sd.Byte.from_u32(48)]

def Name.q1() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(81), Sd.Byte.from_u32(49)]

def Name.q2() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(81), Sd.Byte.from_u32(50)]

# the labels of the quantities alone
def Labels.new() -> Labels:
  Labels{
    Nm.Trie.set(Nat, Name.q2(), Some{2n}, Nm.Trie.set(Nat, Name.q1(), Some{1n}, Nm.Trie.set(Nat, Name.q0(), Some{0n}, Nm.Trie.empty{}))),
    [Name.q2(), Name.q1(), Name.q0()],
    3n
  }

def Labels.put(old: Maybe<&2, Nat>, +k: List<&2, Word(8n)>, +numbers: Nm.Trie<Nat>, names: List<&2, List<&2, Word(8n)>>, +count: Nat) -> Labels:
  match old:
    case Some{_}:
      Labels{numbers, names, count}
    case None{}:
      Labels{Nm.Trie.set(Nat, k, Some{count}, numbers), Con{k, names}, 1n+count}

# the labels, with the name k
def Labels.add(ls: Labels, +k: List<&2, Word(8n)>) -> Labels:
  match ls:
    case Labels{+numbers, names, count}:
      Labels.put(Nm.Trie.get(Nat, k, numbers), k, numbers, names, count)

def Labels.names(ks: List<&2, List<&2, Word(8n)>>, ls: Labels) -> Labels:
  match ks:
    case Nil{}:
      ls
    case Con{k, rest}:
      Labels.names(rest, Labels.add(ls, k))

# the labels, with each name of a label of the term
def Labels.term(t: Bk.Term, ls: Labels) -> Labels:
  match t:
    case Bk.Term.Ann{x, A}:
      Labels.term(A, Labels.term(x, ls))
    case Bk.Term.Let{_, v, f}:
      Labels.term(f, Labels.term(v, ls))
    case Bk.Term.Typ{q}:
      Labels.term(q, ls)
    case Bk.Term.Min{a, b}:
      Labels.term(b, Labels.term(a, ls))
    case Bk.Term.All{_, A, B}:
      Labels.term(B, Labels.term(A, ls))
    case Bk.Term.Lam{_, f}:
      Labels.term(f, ls)
    case Bk.Term.App{_, f, x}:
      Labels.term(x, Labels.term(f, ls))
    case Bk.Term.Sig{_, A, B}:
      Labels.term(B, Labels.term(A, ls))
    case Bk.Term.Tup{_, a, b}:
      Labels.term(b, Labels.term(a, ls))
    case Bk.Term.Prj{h}:
      Labels.term(h, ls)
    case Bk.Term.Enu{ks}:
      Labels.names(ks, ls)
    case Bk.Term.Lab{k}:
      Labels.add(ls, k)
    case Bk.Term.Mat{k, h, m}:
      Labels.term(m, Labels.term(h, Labels.add(ls, k)))
    case Bk.Term.Eql{a, b, A}:
      Labels.term(A, Labels.term(b, Labels.term(a, ls)))
    case Bk.Term.Rwt{e, P, f}:
      Labels.term(f, Labels.term(P, Labels.term(e, ls)))
    case _:
      ls

# the labels, with each name of a label of the defs
def Labels.defs(ds: List<&2, Bk.Def>, ls: Labels) -> Labels:
  match ds:
    case Nil{}:
      ls
    case Con{Bk.Def{_, A, v, _}, rest}:
      Labels.defs(rest, Labels.term(v, Labels.term(A, ls)))

def Label.at(i: Maybe<&2, Nat>) -> Label:
  match i:
    case Some{n}:
      Label{n}
    case None{}:
      Label{0n}

# the label of the name k, which the labels have
def Label.of(k: List<&2, Word(8n)>, numbers: Nm.Trie<Nat>) -> Label:
  Label.at(Nm.Trie.get(Nat, k, numbers))

def Labels.of(ks: List<&2, List<&2, Word(8n)>>, +numbers: Nm.Trie<Nat>) -> List<&2, Label>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Label.of(k, numbers), Labels.of(rest, numbers)}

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

# the term t of the book, with each name of a def as the def's index, and each name of a
# label as its number
def Tm.of(t: Bk.Term, +names: Nm.Trie<Nat>, +ls: Nm.Trie<Nat>) -> Tm:
  match t:
    case Bk.Term.Var{i}:
      Tm.Var{i}
    case Bk.Term.Ref{+k}:
      Tm.ref(Nm.Trie.get(Nat, k, names), k)
    case Bk.Term.Ann{x, T}:
      Tm.Ann{Tm.of(x, names, ls), Tm.of(T, names, ls)}
    case Bk.Term.Let{q, v, f}:
      Tm.Let{q, Tm.of(v, names, ls), Tm.of(f, names, ls)}
    case Bk.Term.Typ{q}:
      Tm.Typ{Tm.of(q, names, ls)}
    case Bk.Term.Min{a, b}:
      Tm.Min{Tm.of(a, names, ls), Tm.of(b, names, ls)}
    case Bk.Term.All{q, A, B}:
      Tm.All{q, Tm.of(A, names, ls), Tm.of(B, names, ls)}
    case Bk.Term.Lam{q, f}:
      Tm.Lam{q, Tm.of(f, names, ls)}
    case Bk.Term.App{q, f, x}:
      Tm.App{q, Tm.of(f, names, ls), Tm.of(x, names, ls)}
    case Bk.Term.Sig{q, A, B}:
      Tm.Sig{q, Tm.of(A, names, ls), Tm.of(B, names, ls)}
    case Bk.Term.Tup{q, a, b}:
      Tm.Tup{q, Tm.of(a, names, ls), Tm.of(b, names, ls)}
    case Bk.Term.Prj{h}:
      Tm.Prj{Tm.of(h, names, ls)}
    case Bk.Term.Enu{ks}:
      Tm.Enu{Labels.of(ks, ls)}
    case Bk.Term.Lab{k}:
      Tm.Lab{Label.of(k, ls)}
    case Bk.Term.Mat{k, h, m}:
      Tm.Mat{Label.of(k, ls), Tm.of(h, names, ls), Tm.of(m, names, ls)}
    case Bk.Term.Efq{}:
      Tm.Efq{}
    case Bk.Term.Eql{a, b, T}:
      Tm.Eql{Tm.of(a, names, ls), Tm.of(b, names, ls), Tm.of(T, names, ls)}
    case Bk.Term.Rfl{}:
      Tm.Rfl{}
    case Bk.Term.Rwt{e, P, f}:
      Tm.Rwt{Tm.of(e, names, ls), Tm.of(P, names, ls), Tm.of(f, names, ls)}

# the defs of the book, in their order
def Dfs.go(ds: List<&2, Bk.Def>, +names: Nm.Trie<Nat>, +ls: Nm.Trie<Nat>) -> List<&2, Df>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, T, v, o}, rest}:
      Con{Df{k, Tm.of(T, names, ls), Tm.of(v, names, ls), o}, Dfs.go(rest, names, ls)}

def Labels.numbers(ls: Labels) -> Nm.Trie<Nat>:
  match ls:
    case Labels{numbers, _, _}:
      numbers

def Dfs.of(+ds: List<&2, Bk.Def>) -> List<&2, Df>:
  Dfs.go(ds, Names.of(ds, 0n), Labels.numbers(Labels.defs(ds, Labels.new())))

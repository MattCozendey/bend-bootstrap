import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm

# What defs rest on
# =================
#
# Which defs a proof may rest on. Nothing here is trusted: the core checks each part that solver.bend makes from
# it, and no law reads this file.

# Sets of names
# -------------

def Marks.has(+k: List<&2, Word(8n)>, s: Nm.Trie<Bool>) -> Bool:
  Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, k, s))

def Marks.put(+k: List<&2, Word(8n)>, s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  Nm.Trie.set(Bool, k, Some{True{}}, s)

# s, and each name that the term names
def Term.mark(t: Bk.Term, s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match t:
    case Bk.Term.Ref{k}:
      Marks.put(k, s)
    case Bk.Term.Ann{x, T}:
      Term.mark(x, Term.mark(T, s))
    case Bk.Term.Let{_, v, f}:
      Term.mark(v, Term.mark(f, s))
    case Bk.Term.Typ{q}:
      Term.mark(q, s)
    case Bk.Term.Min{a, b}:
      Term.mark(a, Term.mark(b, s))
    case Bk.Term.All{_, A, B}:
      Term.mark(A, Term.mark(B, s))
    case Bk.Term.Lam{_, f}:
      Term.mark(f, s)
    case Bk.Term.App{_, f, x}:
      Term.mark(f, Term.mark(x, s))
    case Bk.Term.Sig{_, A, B}:
      Term.mark(A, Term.mark(B, s))
    case Bk.Term.Tup{_, a, b}:
      Term.mark(a, Term.mark(b, s))
    case Bk.Term.Prj{h}:
      Term.mark(h, s)
    case Bk.Term.Mat{_, h, m}:
      Term.mark(h, Term.mark(m, s))
    case Bk.Term.Eql{a, b, T}:
      Term.mark(a, Term.mark(b, Term.mark(T, s)))
    case Bk.Term.Rwt{e, P, f}:
      Term.mark(e, Term.mark(P, Term.mark(f, s)))
    case _:
      s

def Rest.if(-R: Type, is_in: Bool, k: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, s: Nm.Trie<Bool>, ks: List<&2, List<&2, Word(8n)>>,
  go: Nm.Trie<Bool> -> List<&2, List<&2, Word(8n)>> -> R) -> R:
  match is_in:
    case True{}:
      go(Term.mark(T, Term.mark(v, s)), Con{k, ks})
    case False{}:
      go(s, ks)

# the names of the defs of ds that the names s rest on, before ks. ds: the last def first, since a def names
# only defs before it
def Rest.go(ds: List<&2, Bk.Def>, s: Nm.Trie<Bool>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      ks
    case Con{Bk.Def{+k, T, v, _}, rest}:
      +marks = s
      Rest.if(List<&2, List<&2, Word(8n)>>, Marks.has(k, marks), k, T, v, marks, ks, t => js => Rest.go(rest, t, js))

def Rest.names(ds: List<&2, Bk.Def>, s: Nm.Trie<Bool>) -> List<&2, List<&2, Word(8n)>>:
  Rest.go(List.reverse(&2, Bk.Def, ds), s, Nil{})

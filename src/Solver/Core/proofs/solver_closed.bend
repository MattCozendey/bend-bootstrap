import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../rest.bend as Y

# Defs that name only what a set has
# ==================================
#
# s is a set of names, and names has the ones of all defs. A name is closed when s has it, or when no def has it.

def Name.is_closed(+k: List<&2, Word(8n)>, s: Nm.Trie<Bool>, names: Nm.Trie<Bool>) -> Bool:
  Bool.or(Y.Marks.has(k, s), Bool.not(Y.Marks.has(k, names)))

def Term.closed(t: Bk.Term, +s: Nm.Trie<Bool>, +names: Nm.Trie<Bool>) -> Bool:
  match t:
    case Bk.Term.Ref{k}:
      Name.is_closed(k, s, names)
    case Bk.Term.Ann{x, T}:
      Bool.and(Term.closed(x, s, names), Term.closed(T, s, names))
    case Bk.Term.Let{_, v, f}:
      Bool.and(Term.closed(v, s, names), Term.closed(f, s, names))
    case Bk.Term.Typ{q}:
      Term.closed(q, s, names)
    case Bk.Term.Min{a, b}:
      Bool.and(Term.closed(a, s, names), Term.closed(b, s, names))
    case Bk.Term.All{_, A, B}:
      Bool.and(Term.closed(A, s, names), Term.closed(B, s, names))
    case Bk.Term.Lam{_, f}:
      Term.closed(f, s, names)
    case Bk.Term.App{_, f, x}:
      Bool.and(Term.closed(f, s, names), Term.closed(x, s, names))
    case Bk.Term.Sig{_, A, B}:
      Bool.and(Term.closed(A, s, names), Term.closed(B, s, names))
    case Bk.Term.Tup{_, a, b}:
      Bool.and(Term.closed(a, s, names), Term.closed(b, s, names))
    case Bk.Term.Prj{h}:
      Term.closed(h, s, names)
    case Bk.Term.Mat{_, h, m}:
      Bool.and(Term.closed(h, s, names), Term.closed(m, s, names))
    case Bk.Term.Eql{a, b, T}:
      Bool.and(Term.closed(a, s, names), Bool.and(Term.closed(b, s, names), Term.closed(T, s, names)))
    case Bk.Term.Rwt{e, P, f}:
      Bool.and(Term.closed(e, s, names), Bool.and(Term.closed(P, s, names), Term.closed(f, s, names)))
    case _:
      True{}

def Defs.closed(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>, +names: Nm.Trie<Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{_, T, v, _}, rest}:
      Bool.and(Term.closed(T, s, names), Bool.and(Term.closed(v, s, names), Defs.closed(rest, s, names)))

def and.closed(v: Bk.Term, +ca: Nm.Trie<Bool>, +kn: Nm.Trie<Bool>, rest: List<&2, Bk.Def>) -> Bool:
  Bool.and(Term.closed(v, ca, kn), Defs.closed(rest, ca, kn))


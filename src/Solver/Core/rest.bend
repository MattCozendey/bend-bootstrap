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

# What some defs rest on
# ----------------------

# ks: the names of the defs that were seen. s: these, and all names that they name
type Rest is Data:
  Rest{ks: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>}

def Rest.if(is_in: Bool, k: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, r: Rest) -> Rest:
  match is_in r:
    case True{} Rest{ks, s}:
      Rest{Con{k, ks}, Term.mark(T, Term.mark(v, s))}
    case False{} r:
      r

def Rest.has(+k: List<&2, Word(8n)>, r: Rest) -> Bool:
  match r:
    case Rest{_, s}:
      Marks.has(k, s)

# ds: the last def first, since most defs name only defs before them
def Rest.go(ds: List<&2, Bk.Def>, +r: Rest) -> Rest:
  match ds:
    case Nil{}:
      r
    case Con{Bk.Def{+k, T, v, _}, rest}:
      Rest.go(rest, Rest.if(Rest.has(k, r), k, T, v, r))

def Rest.then(done: Bool, ks: List<&2, List<&2, Word(8n)>>, go: Unit -> List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match done:
    case True{}:
      ks
    case False{}:
      go(Unit{})

# m: how many defs the last pass saw. n: how many passes there can be
def Rest.more(n: Nat, m: Nat, +ds: List<&2, Bk.Def>, r: Rest) -> List<&2, List<&2, Word(8n)>>:
  match n r:
    case 0n Rest{ks, _}:
      ks
    case 1n+p Rest{+ks, s}:
      +l = List.length(&2, List<&2, Word(8n)>, ks)
      Rest.then(Nat.is_eq(l, m), ks, u => Rest.more(p, l, ds, Rest.go(ds, Rest{Nil{}, s})))

def Rest.rev(+ds: List<&2, Bk.Def>, s: Nm.Trie<Bool>) -> List<&2, List<&2, Word(8n)>>:
  Rest.more(List.length(&2, Bk.Def, ds), 0n, ds, Rest.go(ds, Rest{Nil{}, s}))

# the names of the defs of ds that the names s rest on, in the order of ds
def Rest.names(ds: List<&2, Bk.Def>, s: Nm.Trie<Bool>) -> List<&2, List<&2, Word(8n)>>:
  Rest.rev(List.reverse(&2, Bk.Def, ds), s)

# flat: how many words the code of a term asks for
# ================================================
#
# Cost.of bounds the room of the plain code of a naive code, and Term.words bounds the cost
# of the code of a term. Most of it is simple: each instruction pays for its cells, and each
# node of the term has some words. Two things need care.
#
# 1. A split asks for 32 words, and a Prj has only 16. But when the next code takes the first
#    component as a pair (is_front), Flat takes a stored pair apart, which asks for none.
#    So Cost.of looks at this shape of code (near: right after a cut of three values).
# 2. The code of a term depends on the arguments that wait: the next one can be a pair in
#    one entry (Pend.two), and the code that takes it apart is not that of the Prj that
#    made it. So such an argument brings words with it (Pend.words).

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/nums.bend as Nu

# Codes
# -----

# the pairs in the constant v
def Val.pairs(v: Cd.Val) -> Nat:
  match v:
    case Cd.Val.tup{_, a, b}:
      1n+Nat.add(Val.pairs(a), Val.pairs(b))
    case _:
      0n

def Atom.is_loc(a: Cd.Atom, i: Nat) -> Bool:
  match a:
    case Cd.Atom.loc{j}:
      Nat.is_eq(j, i)
    case _:
      False{}

# c takes its value 3 as a pair
def Code.takes(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.split{_, a, _}:
      Atom.is_loc(a, 3n)
    case Cd.Code.unpair{a, _}:
      Atom.is_loc(a, 3n)
    case Cd.Code.case{a, _, _, _, _}:
      Atom.is_loc(a, 3n)
    case Cd.Code.stuck{}:
      True{}
    case _:
      False{}

# c, after a cut of three values, takes the head of the value 1 as a pair
def Code.is_front(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.open{a, d}:
      Atom.is_loc(a, 1n) && Code.takes(d)
    case Cd.Code.stuck{}:
      True{}
    case _:
      False{}

# a split and three lists: the split is free when it takes a stored pair apart
def Twin.cost(stored: Bool) -> Nat:
  match stored:
    case True{}:
      6n
    case False{}:
      Nu.n38()

def Code.cost(c: Cd.Code, near: Bool) -> Nat:
  match c near:
    case Cd.Code.open{a1, Cd.Code.split{_, a3, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{a5, _, Cd.Code.cut{Con{_, Con{a9, Con{_, Nil{}}}}, +d}}}}}} True{}:
      Nat.add(Twin.cost(Atom.is_loc(a1, 1n) && Atom.is_loc(a3, 3n) && Atom.is_loc(a5, 5n) && Atom.is_loc(a9, 9n) && Code.is_front(d)), Code.cost(d, True{}))
    case Cd.Code.open{_, d} _:
      Code.cost(d, False{})
    case Cd.Code.lit{v} _:
      Nat.double(Val.pairs(v))
    case Cd.Code.call{_, as} _:
      Nat.double(List.length(&2, Cd.Atom, as))
    case Cd.Code.push{_, as, d} _:
      Nat.add(2n+List.length(&2, Cd.Atom, as), Code.cost(d, False{}))
    case Cd.Code.clo{_, _, as, d} _:
      Nat.add(1n+List.length(&2, Cd.Atom, as), Code.cost(d, False{}))
    case Cd.Code.exp{_, as, d} _:
      Nat.add(1n+List.length(&2, Cd.Atom, as), Code.cost(d, False{}))
    case Cd.Code.tup{_, _, _, d} _:
      2n+Code.cost(d, False{})
    case Cd.Code.con{_, _, d} _:
      2n+Code.cost(d, False{})
    case Cd.Code.pap{_, _, _, d} _:
      2n+Code.cost(d, False{})
    case Cd.Code.split{_, _, d} _:
      Nat.add(Nu.n32(), Code.cost(d, False{}))
    case Cd.Code.unpair{_, d} _:
      Nat.add(Nu.n32(), Code.cost(d, False{}))
    case Cd.Code.data{_, d} _:
      Code.cost(d, False{})
    case Cd.Code.rfl{_, d} _:
      Code.cost(d, False{})
    case Cd.Code.mat{_, _, h, m} _:
      Nat.max(Code.cost(h, False{}), Code.cost(m, False{}))
    case Cd.Code.more{_, h, m} _:
      Nat.max(Code.cost(h, False{}), Code.cost(m, False{}))
    case Cd.Code.case{_, k, r, h, m} _:
      Nat.add(Nu.n24(), Nat.max(Nat.add(Fl.Arm.room(k, r), Code.cost(h, False{})), Code.cost(m, False{})))
    case Cd.Code.cut{Con{_, Con{_, Con{_, Nil{}}}}, d} _:
      Code.cost(d, True{})
    case Cd.Code.cut{_, d} _:
      Code.cost(d, False{})
    case _ _:
      0n

# Terms
# -----

# what a term that starts with a Lam, maybe under projections, leaves of the 4 words for each of
# its nodes: a case whose code takes fields needs these words for Code.norm
def Lam.spare(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Lam{_, _}:
      8n
    case Bk.Term.Prj{h}:
      Lam.spare(h)
    case _:
      0n

# the words of the term t: at most 4 for each of its nodes in the data form
def Term.words(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Var{i}:
      Nat.add(Nu.n28(), Nat.mul(8n, i))
    case Bk.Term.Ann{x, _}:
      Nat.add(Nu.n16(), Term.words(x))
    case Bk.Term.Let{_, v, f}:
      Nat.add(Nu.n16(), Nat.add(Term.words(v), Term.words(f)))
    case Bk.Term.Min{a, b}:
      Nat.add(Nu.n16(), Nat.add(Term.words(a), Term.words(b)))
    case Bk.Term.Lam{_, f}:
      Nat.add(Nu.n24(), Term.words(f))
    case Bk.Term.App{_, f, x}:
      Nat.add(Nu.n28(), Nat.add(Term.words(f), Term.words(x)))
    case Bk.Term.Tup{_, a, b}:
      Nat.add(Nu.n16(), Nat.add(Term.words(a), Term.words(b)))
    case Bk.Term.Prj{h}:
      Nat.add(Nu.n16(), Term.words(h))
    case Bk.Term.Mat{_, +h, m}:
      Nat.add(Nu.n30(), Nat.add(Nat.add(Lam.spare(h), Term.words(h)), Term.words(m)))
    case Bk.Term.Rwt{e, _, f}:
      Nat.add(Nu.n16(), Nat.add(Term.words(e), Term.words(f)))
    case _:
      8n

# what the arguments that wait bring
def Pend.words(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>) -> Nat:
  match ds me:
    case Con{Nv.Pend.two{_}, _} _:
      Nu.n43()
    case Con{_, _} _:
      Nu.n27()
    case Nil{} Some{_}:
      Nu.n27()
    case Nil{} None{}:
      0n

# whether the code has the three values e, p and all
def Pend.near(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>) -> Bool:
  match ds me:
    case Nil{} None{}:
      False{}
    case _ _:
      True{}

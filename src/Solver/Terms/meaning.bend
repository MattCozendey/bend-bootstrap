import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ./impl.bend as T
import ./show.bend as Sh

# Meaning
# =======
#
# What a term of the solver means: the term of the book that it stands for, when ns gives the
# name of a def by its index and the name of a label by its number. A proof that a function of
# the solver is sound says what it does to this term.

# Labels
# ------

# the name of a label. The labels 0, 1 and 2 are the quantities with any ns, as T.Label.quan
# makes them
def Label.back(ns: Sh.Names, l: T.Label) -> List<&2, Word(8n)>:
  match l:
    case T.Label{0n}:
      Ev.Quan.name(Bk.Quan.Q0{})
    case T.Label{1n}:
      Ev.Quan.name(Bk.Quan.Q1{})
    case T.Label{2n}:
      Ev.Quan.name(Bk.Quan.Q2{})
    case T.Label{3n+i}:
      Sh.Names.label(ns, T.Label{3n+i})

def Labels.back(+ns: Sh.Names, ks: List<&2, T.Label>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Label.back(ns, k), Labels.back(ns, rest)}

# Terms
# -----

# the term of the book that t stands for
def Tm.back(+ns: Sh.Names, t: T.Tm) -> Bk.Term:
  match t:
    case T.Tm.Var{i}:
      Bk.Term.Var{i}
    case T.Tm.Ref{d}:
      Bk.Term.Ref{Sh.Names.def(ns, d)}
    case T.Tm.Out{k}:
      Bk.Term.Ref{k}
    case T.Tm.Ann{x, A}:
      Bk.Term.Ann{Tm.back(ns, x), Tm.back(ns, A)}
    case T.Tm.Let{q, v, f}:
      Bk.Term.Let{q, Tm.back(ns, v), Tm.back(ns, f)}
    case T.Tm.Typ{q}:
      Bk.Term.Typ{Tm.back(ns, q)}
    case T.Tm.Min{a, b}:
      Bk.Term.Min{Tm.back(ns, a), Tm.back(ns, b)}
    case T.Tm.All{q, A, B}:
      Bk.Term.All{q, Tm.back(ns, A), Tm.back(ns, B)}
    case T.Tm.Lam{q, f}:
      Bk.Term.Lam{q, Tm.back(ns, f)}
    case T.Tm.App{q, f, x}:
      Bk.Term.App{q, Tm.back(ns, f), Tm.back(ns, x)}
    case T.Tm.Sig{q, A, B}:
      Bk.Term.Sig{q, Tm.back(ns, A), Tm.back(ns, B)}
    case T.Tm.Tup{q, a, b}:
      Bk.Term.Tup{q, Tm.back(ns, a), Tm.back(ns, b)}
    case T.Tm.Prj{h}:
      Bk.Term.Prj{Tm.back(ns, h)}
    case T.Tm.Enu{ks}:
      Bk.Term.Enu{Labels.back(ns, ks)}
    case T.Tm.Lab{k}:
      Bk.Term.Lab{Label.back(ns, k)}
    case T.Tm.Mat{k, h, m}:
      Bk.Term.Mat{Label.back(ns, k), Tm.back(ns, h), Tm.back(ns, m)}
    case T.Tm.Efq{}:
      Bk.Term.Efq{}
    case T.Tm.Eql{a, b, A}:
      Bk.Term.Eql{Tm.back(ns, a), Tm.back(ns, b), Tm.back(ns, A)}
    case T.Tm.Rfl{}:
      Bk.Term.Rfl{}
    case T.Tm.Rwt{e, P, f}:
      Bk.Term.Rwt{Tm.back(ns, e), Tm.back(ns, P), Tm.back(ns, f)}

# the terms of the book that the terms of e stand for
def Env.back(+ns: Sh.Names, e: List<&2, T.Tm>) -> List<&2, Bk.Term>:
  match e:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Tm.back(ns, x), Env.back(ns, rest)}

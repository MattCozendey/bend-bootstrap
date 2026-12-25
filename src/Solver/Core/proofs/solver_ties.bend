import Base
import ../../../Book/impl.bend as Bk
import ../../../solver_contract/spec.bend as Contract
import ../../../solver_contract/proofs/vacuous.bend as Vac
import ../../impl.bend as S
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl

# What the laws of the solver force is true
# =========================================
#
# Law.Finds forces a found, and Law.Meets wants it to be true. So what the core accepts must be proven, which is
# Law.Book. And no law is met by silence: the vacuous solver of the contract breaks Law.Answers.

def fst(-A: Type, -B: Type, p: Sigma<A, _ => B>) -> A:
  (a, _) = p
  a

# an accepted def is a proven one
def proven(book: L.Law.Book(), +ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, a: Sl.Accepted.Def<ds, k>) -> D.Proven<ds, k>:
  match a:
    case Sl.Accepted.Def{+ks, d, has, all}:
      D.Proven{ks, d, has, fst(D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks)), L.Defs.Distinct(D.Defs.keep(ds, ks)), book(D.Defs.keep(ds, ks), all))}

# silence
# -------

def Silent() -> Sl.Solver():
  Vac.Vacuous(D.domain())

def Ask() -> S.Question:
  S.Question{Nil{}, Contract.Ignore{}}

def silent_page(p: Either<Contract.Answered(D.domain(), Silent(), Unit{}, 0n), Empty>) -> Empty:
  match p:
    case Inl{a}:
      Vac.no_answer(D.domain(), 0n, a)
    case Inr{e}:
      e

def silent_all(p: Either<Either<Contract.Answered(D.domain(), Silent(), Unit{}, 0n), Empty>, Empty>) -> Empty:
  match p:
    case Inl{a}:
      silent_page(a)
    case Inr{e}:
      e

# the vacuous solver, which meets the contract, breaks Law.Answers
def silence_is_no_answer(l: Sl.Law.Answers(Silent())) -> Empty:
  silent_all(l(S.Instance{Nil{}, Nil{}}, Unit{}, Unit{}, [Ask()], Contract.ImpliedVerdict.Nothing{}, 0, Contract.Limits{1, 1, 1, 1}, {==}, 0n, Ask(), {==}))

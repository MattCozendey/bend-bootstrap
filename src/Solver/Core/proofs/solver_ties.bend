import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../solver_contract/proofs/vacuous.bend as Vac
import ../../impl.bend as S
import ../../spec.bend as D
import ../solver_laws.bend as Sl

# The laws of the solver are not met by silence
# =============================================
#
# The vacuous solver of the contract breaks Law.Answers.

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

def Implied.none(v: Contract.ImpliedVerdict) -> Type:
  match v:
    case Contract.ImpliedVerdict.None{}:
      Empty
    case _:
      Unit

def silent_said(p: Sl.Silence.True(S.Instance{Nil{}, Nil{}}, Ask(), Contract.ImpliedVerdict.Nothing{})) -> Empty:
  match p:
    case Tuple{e, _}:
      %e : Implied.none(_)
      Unit{}

def silent_all(p: Either<Either<Contract.Answered(D.domain(), Silent(), Unit{}, 0n), Empty>, Sl.Silence.True(S.Instance{Nil{}, Nil{}}, Ask(), Contract.ImpliedVerdict.Nothing{})>) -> Empty:
  match p:
    case Inl{a}:
      silent_page(a)
    case Inr{e}:
      silent_said(e)

# the vacuous solver, which meets the contract, breaks Law.Answers
def silence_is_no_answer(l: Sl.Law.Answers(Silent())) -> Empty:
  silent_all(l(S.Instance{Nil{}, Nil{}}, Unit{}, Unit{}, [Ask()], Contract.ImpliedVerdict.Nothing{}, 0, Contract.Limits{1, 1, 1, 1}, {==}, 0n, Ask(), {==}))

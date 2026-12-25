import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../solver_contract/proofs/nums.bend as Nums
import ../../../solver_contract/proofs/vacuous.bend as Vac
import ../../impl.bend as S
import ../../spec.bend as D
import ../../../Theory/impl.bend as Th
import ../solver_laws.bend as Sl

# The laws of the solver are not met by silence
# =============================================
#
# The vacuous solver of the contract breaks Law.Answers, and a lazy one breaks Law.Checks.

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

# laziness
# --------
#
# A solver that looks at nothing: each page says unknown of one question, and gives no fuel back.

type Turn is Data:
  Turn{i: S.Instance, batch: List<&2, S.Question>, at: Nat}

def Turn.page(s: Turn) -> Contract.Solved<Turn, Turn>:
  match s:
    case Turn{+i, +batch, +at}:
      Contract.Solved{Turn{i, batch, at}, Turn{i, batch, 1n+at}, 0, False{}}

def Turn.end(s: Turn) -> S.Instance & List<&2, S.Question>:
  match s:
    case Turn{i, batch, _}:
      (i, batch)

def Turn.gives(p: Turn, at: Nat, v: Contract.Verdict) -> Type:
  match p:
    case Turn{_, batch, n}:
      Sigma<{v == Contract.Verdict.Unknown{} : Contract.Verdict}, _ => Sigma<{n == at : Nat}, _ => Contract.Asked(D.domain(), batch, at, _ => Unit)>>

def Turn.serves(s: Turn, i: S.Instance, batch: List<&2, S.Question>) -> Type:
  match s:
    case Turn{j, b, _}:
      Sigma<{j == i : S.Instance}, _ => {b == batch : List<&2, S.Question>}>

def Lazy() -> Sl.Solver():
  Contract.Solver{
    S.Instance, Turn, Turn, Unit,
    c => i => {c == i : S.Instance}, s => i => b => _ => Turn.serves(s, i, b), s => _ => Empty,
    Turn.gives, p => _ => w => Empty, p => _ => c => Empty, c => _ => Empty,
    i => fuel => (i, fuel), c => b => _ => Turn{c, b, 0n}, s => _ => l => Turn.page(s), Turn.end}

def Verdict.unknown(v: Contract.Verdict) -> Type:
  match v:
    case Contract.Verdict.Found{}:
      Unit
    case _:
      Empty

def lazy_page(p: Turn, g: Turn.gives(p, 0n, Contract.Verdict.Found{})) -> Empty:
  match p g:
    case Turn{_, _, _} Tuple{e, _}:
      %e : Verdict.unknown(_)
      Unit{}

def lazy_pages(n: Nat, t: Turn, -fuel: U32, -l: Contract.Limits, p: Sl.Pages.Say(n, Lazy(), t, fuel, l, x => Turn.gives(x, 0n, Contract.Verdict.Found{}))) -> Empty:
  match n t p:
    case 0n _ e:
      e
    case 1n+m Turn{i, b, at} Inl{g}:
      lazy_page(Turn{i, b, at}, g)
    case 1n+m Turn{i, b, at} Inr{r}:
      lazy_pages(m, Turn{i, b, 1n+at}, fuel, l, r)

def lazy_never(p: Sigma<Nat, n => Sigma<U32, least => @fuel: U32 -> {U32.is_le(least, fuel) == True{} : Bool} ->
  Sl.Pages.Say(n, Lazy(), Turn{S.Instance{Nil{}, Nil{}}, [Ask()], 0n}, fuel, Contract.Limits{1, 1, 1, 1}, x => Turn.gives(x, 0n, Contract.Verdict.Found{}))>>) -> Empty:
  match p:
    case Tuple{n, Tuple{+least, f}}:
      lazy_pages(n, Turn{S.Instance{Nil{}, Nil{}}, [Ask()], 0n}, least, Contract.Limits{1, 1, 1, 1}, f(least, Nums.u32_le_refl(least)))

def Empty.part(js: List<&2, List<&2, Word(8n)>>, h: Sl.Holds(S.Instance{Nil{}, Nil{}}, Ask(), js)) -> {Th.Names.within(Nil{}, js) == True{} : Bool}:
  {==}

def lazy_none(
  -rows: Turn -> List<&2, Sl.Row>,
  p: Sigma<List<&2, List<&2, Word(8n)>>, js => Sigma<Sl.Holds.more(S.Instance{Nil{}, Nil{}}, Nil{}, js), _ => Sigma<Sl.Sizes, n => Sigma<
    Sl.Sizes.Fit(n, Nil{}, Nil{}),
    _ => Sigma<
      Sl.Comes.found(Lazy(), S.Instance{Nil{}, Nil{}}, Ask(), n, Nil{}, Nil{}),
      _ => Sl.Comes.refused(Lazy(), rows, S.Instance{Nil{}, Nil{}}, Ask(), n, Nil{}, Nil{})>>>>>
) -> Empty:
  match p:
    case Tuple{js, Tuple{_, Tuple{n, Tuple{_, Tuple{f, _}}}}}:
      lazy_never(f(Unit{}, Contract.Limits{1, 1, 1, 1}, {==}))

# it breaks Law.Checks with the empty book
def laziness_is_no_check(-rows: Turn -> List<&2, Sl.Row>, l: Sl.Law.Checks(Lazy(), rows)) -> Empty:
  lazy_none(
    rows,
    l(S.Instance{Nil{}, Nil{}}, S.Instance{Nil{}, Nil{}}, {==}, Ask(), Nil{}, Tuple{{==}, Tuple{Tuple{{==}, {==}}, Tuple{Empty.part, {==}}}})
  )

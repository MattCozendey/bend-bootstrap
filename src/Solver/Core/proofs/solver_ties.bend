import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../solver_contract/proofs/vacuous.bend as Vac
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

def Ask() -> D.Question:
  D.Question{Nil{}, Contract.Ignore{}}

def Implied.none(v: Contract.ImpliedVerdict) -> Type:
  match v:
    case Contract.ImpliedVerdict.None{}:
      Empty
    case _:
      Unit

# the vacuous solver, which meets the contract, breaks Law.Answers
def silence_is_no_answer(l: Sl.Law.Answers(Silent())) -> Empty:
  {\{Inl: \{Inl: a2 => Vac.no_answer(D.domain(), 0n, a2); \{Inr: e2 => e2; \{}}}; \{Inr: \{Tuple: e3 => _ => (%e3 : Implied.none(_); Unit{}); \{}}; \{}}} : @p2: Either<Either<Contract.Answered(D.domain(), Silent(), Unit{}, 0n), Empty>, Sl.Silence.True(D.Instance{Nil{}, Nil{}}, Ask(), Contract.ImpliedVerdict.Nothing{})> -> Empty}(l(D.Instance{Nil{}, Nil{}}, Unit{}, Unit{}, [Ask()], Contract.ImpliedVerdict.Nothing{}, 0, Contract.Limits{1, 1, 1, 1}, {==}, 0n, Ask(), {==}))

# laziness
# --------
#
# A solver that looks at nothing: each page says unknown of one question, and gives no fuel back.

type Turn is Data:
  Turn{i: D.Instance, batch: List<&2, D.Question>, at: Nat}

def Turn.end(s: Turn) -> D.Instance & List<&2, D.Question>:
  match s:
    case Turn{i, batch, _}:
      (i, batch)

def Turn.gives(p: Turn, at: Nat, v: Contract.Verdict) -> Type:
  match p:
    case Turn{_, batch, n}:
      Sigma<{v == Contract.Verdict.Unknown{} : Contract.Verdict}, _ => Sigma<{n == at : Nat}, _ => Contract.Asked(D.domain(), batch, at, _ => Unit)>>

def Turn.serves(s: Turn, i: D.Instance, batch: List<&2, D.Question>) -> Type:
  match s:
    case Turn{j, b, _}:
      Sigma<{j == i : D.Instance}, _ => {b == batch : List<&2, D.Question>}>

def Lazy() -> Sl.Solver():
  Contract.Solver{
    D.Instance, Turn, Turn, Unit,
    c => i => {c == i : D.Instance}, s => i => b => _ => Turn.serves(s, i, b), s => _ => Empty,
    Turn.gives, p => _ => w => Empty, p => _ => c => Empty, c => _ => Empty,
    i => fuel => (i, fuel), c => b => _ => Turn{c, b, 0n}, s => _ => l => {\{Turn: +i2 => +batch => +at => Contract.Solved{Turn{i2, batch, at}, Turn{i2, batch, 1n+at}, 0, False{}}; \{}} : @s2: Turn -> Contract.Solved<Turn, Turn>}(s), Turn.end}

def Verdict.unknown(v: Contract.Verdict) -> Type:
  match v:
    case Contract.Verdict.Found{}:
      Unit
    case _:
      Empty

def lazy_pages(n: Nat, t: Turn, -fuel: U32, -l: Contract.Limits, p: Sl.Pages.Say(n, Lazy(), t, fuel, l, x => Turn.gives(x, 0n, Contract.Verdict.Found{}))) -> Empty:
  match n t p:
    case 0n _ e:
      e
    case 1n+m Turn{_, _, _} Inl{g}:
      {\{Turn: _ => _ => _ => \{Tuple: e2 => _ => (%e2 : Verdict.unknown(_); Unit{}); \{}}; \{}} : @p2: Turn -> @g2: Turn.gives(p2, 0n, Contract.Verdict.Found{}) -> Empty}(t, g)
    case 1n+m Turn{i, b, at} Inr{r}:
      lazy_pages(m, Turn{i, b, 1n+at}, fuel, l, r)

def Empty.part(js: List<&2, List<&2, Word(8n)>>, h: Sl.Holds(D.Instance{Nil{}, Nil{}}, Ask(), js)) -> {Th.Names.within(Nil{}, js) == True{} : Bool}:
  {==}

# it breaks Law.Checks with the empty book
def laziness_is_no_check(-rows: Turn -> List<&2, Sl.Row>, l: Sl.Law.Checks(Lazy(), rows)) -> Empty:
  {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: f => _ => lazy_pages(3n, Turn{D.Instance{Nil{}, Nil{}}, [Ask()], 0n}, 4294967295, Contract.Limits{1, 1, 1, 1}, f(Unit{}, Contract.Limits{1, 1, 1, 1}, {==})); \{}}; \{}}; \{}}; \{}}; \{}} : @p2: Sigma<List<&2, List<&2, Word(8n)>>, js => Sigma<Sl.Holds.more(D.Instance{Nil{}, Nil{}}, Nil{}, js), _2 => Sigma<Sl.Sizes, n => Sigma< Sl.Sizes.Fit(n, Nil{}, Nil{}), _2 => Sigma< Sl.Comes.found(Lazy(), D.Instance{Nil{}, Nil{}}, Ask(), 4294967295, n, Nil{}, Nil{}), _2 => Sl.Comes.refused(Lazy(), rows, D.Instance{Nil{}, Nil{}}, Ask(), 4294967295, n, Nil{}, Nil{})>>>>> -> Empty}(l(D.Instance{Nil{}, Nil{}}, D.Instance{Nil{}, Nil{}}, {==}, Ask(), Nil{}, Tuple{{==}, Tuple{Tuple{{==}, {==}}, Tuple{Empty.part, {==}}}}, 4294967295, Inr{{==}}))

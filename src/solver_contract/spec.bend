import Base

# bend-lint: expect-file bend-lint-rules/performance/unused_result@information -- relations: the checker reads them, nothing runs them

# The Solver Contract of README.md: a Domain is its D, a Solver is its S, and
# Meets(domain, solver) is its properties by solver law.

# what a question asks of one constraint
type Tag is Data:
  Obey{}
  Break{}
  Ignore{}

# the most that a page may say
type Limits is Data:
  Limits{
    max_answers_per_page: U32,
    max_witnesses_per_answer: U32,
    max_cores_per_answer: U32,
    max_constraint_keys_per_core: U32
  }

# what a page says of one question
type Verdict is Data:
  Verdict.Found{}
  Verdict.None{}
  Verdict.Unknown{}

# the verdict that silence implies when done is yes (so a session may leave it out of its pages)
type ImpliedVerdict is Data:
  ImpliedVerdict.Found{}
  ImpliedVerdict.None{}
  ImpliedVerdict.Nothing{}

# what a get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits call returns
type Solved<-Page: Type, -Session: Type> is Type:
  Solved{page: Page, session: Session, fuel: U32, done: Bool}

def Limits.max_answers_per_page(limits: Limits) -> U32:
  match limits:
    case Limits{max_answers_per_page, _, _, _}:
      max_answers_per_page

def Limits.max_witnesses_per_answer(limits: Limits) -> U32:
  match limits:
    case Limits{_, max_witnesses_per_answer, _, _}:
      max_witnesses_per_answer

def Limits.max_cores_per_answer(limits: Limits) -> U32:
  match limits:
    case Limits{_, _, max_cores_per_answer, _}:
      max_cores_per_answer

def Limits.max_constraint_keys_per_core(limits: Limits) -> U32:
  match limits:
    case Limits{_, _, _, max_constraint_keys_per_core}:
      max_constraint_keys_per_core

# what a solver reasons about. A position is a name: one type names the
# constraints of an instance, the other the questions of a question batch.
type Domain is Type:
  Domain{
    World: Type,
    Constraint: Type,
    Instance: Type,
    Question: Type,
    QuestionBatch: Type,
    Witness: Type,
    ConstraintPosition: Data,
    QuestionPosition: Data,
    Holds: Constraint -> World -> Type,
    constraint_at: Instance -> ConstraintPosition -> Maybe<&1, Constraint>,
    tag: Question -> ConstraintPosition -> Tag,
    question_at: QuestionBatch -> QuestionPosition -> Maybe<&1, Question>,
    Permits: Witness -> World -> Type
  }

def Domain.World(d: Domain) -> Type:
  match d:
    case Domain{World, _, _, _, _, _, _, _, _, _, _, _, _}:
      World

def Domain.Constraint(d: Domain) -> Type:
  match d:
    case Domain{_, Constraint, _, _, _, _, _, _, _, _, _, _, _}:
      Constraint

def Domain.Instance(d: Domain) -> Type:
  match d:
    case Domain{_, _, Instance, _, _, _, _, _, _, _, _, _, _}:
      Instance

def Domain.Question(d: Domain) -> Type:
  match d:
    case Domain{_, _, _, Question, _, _, _, _, _, _, _, _, _}:
      Question

def Domain.QuestionBatch(d: Domain) -> Type:
  match d:
    case Domain{_, _, _, _, QuestionBatch, _, _, _, _, _, _, _, _}:
      QuestionBatch

def Domain.Witness(d: Domain) -> Type:
  match d:
    case Domain{_, _, _, _, _, Witness, _, _, _, _, _, _, _}:
      Witness

def Domain.ConstraintPosition(d: Domain) -> Data:
  match d:
    case Domain{_, _, _, _, _, _, ConstraintPosition, _, _, _, _, _, _}:
      ConstraintPosition

def Domain.QuestionPosition(d: Domain) -> Data:
  match d:
    case Domain{_, _, _, _, _, _, _, QuestionPosition, _, _, _, _, _}:
      QuestionPosition

def Domain.Holds(d: Domain, constraint: Domain.Constraint(d), world: Domain.World(d)) -> Type:
  match d:
    case Domain{_, _, _, _, _, _, _, _, Holds, _, _, _, _}:
      Holds(constraint, world)

def Domain.constraint_at(
  d: Domain,
  instance: Domain.Instance(d),
  position: Domain.ConstraintPosition(d)
) -> Maybe<&1, Domain.Constraint(d)>:
  match d:
    case Domain{_, _, _, _, _, _, _, _, _, constraint_at, _, _, _}:
      constraint_at(instance, position)

def Domain.tag(
  d: Domain,
  question: Domain.Question(d),
  position: Domain.ConstraintPosition(d)
) -> Tag:
  match d:
    case Domain{_, _, _, _, _, _, _, _, _, _, tag, _, _}:
      tag(question, position)

def Domain.question_at(
  d: Domain,
  question_batch: Domain.QuestionBatch(d),
  position: Domain.QuestionPosition(d)
) -> Maybe<&1, Domain.Question(d)>:
  match d:
    case Domain{_, _, _, _, _, _, _, _, _, _, _, question_at, _}:
      question_at(question_batch, position)

def Domain.Permits(d: Domain, witness: Domain.Witness(d), world: Domain.World(d)) -> Type:
  match d:
    case Domain{_, _, _, _, _, _, _, _, _, _, _, _, Permits}:
      Permits(witness, world)

# what a solver computes. CompiledInstance, Session, Page and Core are its own types:
# the contract reads them only through the relations below.
type Solver<-d: Domain> is Type:
  Solver{
    CompiledInstance: Type,
    Session: Type,
    Page: Type,
    Core: Type,
    Represents: CompiledInstance -> Domain.Instance(d) -> Type,
    Serves: Session -> Domain.Instance(d) -> Domain.QuestionBatch(d) -> ImpliedVerdict -> Type,
    Covers: Session -> Domain.QuestionPosition(d) -> Type,
    Gives: Page -> Domain.QuestionPosition(d) -> Verdict -> Type,
    Witnesses: Page -> Domain.QuestionPosition(d) -> Domain.Witness(d) -> Type,
    Cores: Page -> Domain.QuestionPosition(d) -> Core -> Type,
    Has: Core -> Domain.ConstraintPosition(d) -> Type,
    get_compiled_instance_and_remaining_fuel_from_instance_and_fuel: Domain.Instance(
      d
    ) -> U32 -> CompiledInstance
      & U32,
    get_session_from_compiled_instance_and_question_batch_and_implied_verdict: CompiledInstance -> Domain.QuestionBatch(
      d
    ) -> ImpliedVerdict -> Session,
    get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits: Session -> U32 -> Limits -> Solved<
      Page,
      Session>,
    get_compiled_instance_and_question_batch_from_session: Session -> CompiledInstance
      & Domain.QuestionBatch(d)
  }

def Solver.CompiledInstance(-d: Domain, s: Solver<d>) -> Type:
  match s:
    case Solver{CompiledInstance, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      CompiledInstance

def Solver.Session(-d: Domain, s: Solver<d>) -> Type:
  match s:
    case Solver{_, Session, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Session

def Solver.Page(-d: Domain, s: Solver<d>) -> Type:
  match s:
    case Solver{_, _, Page, _, _, _, _, _, _, _, _, _, _, _, _}:
      Page

def Solver.Core(-d: Domain, s: Solver<d>) -> Type:
  match s:
    case Solver{_, _, _, Core, _, _, _, _, _, _, _, _, _, _, _}:
      Core

def Solver.Represents(
  -d: Domain,
  s: Solver<d>,
  compiled: Solver.CompiledInstance(d, s),
  instance: Domain.Instance(d)
) -> Type:
  match s:
    case Solver{_, _, _, _, Represents, _, _, _, _, _, _, _, _, _, _}:
      Represents(compiled, instance)

def Solver.Serves(
  -d: Domain,
  s: Solver<d>,
  session: Solver.Session(d, s),
  instance: Domain.Instance(d),
  question_batch: Domain.QuestionBatch(d),
  implied_verdict: ImpliedVerdict
) -> Type:
  match s:
    case Solver{_, _, _, _, _, Serves, _, _, _, _, _, _, _, _, _}:
      Serves(session, instance, question_batch, implied_verdict)

def Solver.Covers(
  -d: Domain,
  s: Solver<d>,
  session: Solver.Session(d, s),
  position: Domain.QuestionPosition(d)
) -> Type:
  match s:
    case Solver{_, _, _, _, _, _, Covers, _, _, _, _, _, _, _, _}:
      Covers(session, position)

# the page gives the verdict for the question at the position
def Solver.Gives(
  -d: Domain,
  s: Solver<d>,
  page: Solver.Page(d, s),
  position: Domain.QuestionPosition(d),
  verdict: Verdict
) -> Type:
  match s:
    case Solver{_, _, _, _, _, _, _, Gives, _, _, _, _, _, _, _}:
      Gives(page, position, verdict)

# the page lists the witness for the question at the position
def Solver.Witnesses(
  -d: Domain,
  s: Solver<d>,
  page: Solver.Page(d, s),
  position: Domain.QuestionPosition(d),
  witness: Domain.Witness(d)
) -> Type:
  match s:
    case Solver{_, _, _, _, _, _, _, _, Witnesses, _, _, _, _, _, _}:
      Witnesses(page, position, witness)

# the page lists the core for the question at the position
def Solver.Cores(
  -d: Domain,
  s: Solver<d>,
  page: Solver.Page(d, s),
  position: Domain.QuestionPosition(d),
  core: Solver.Core(d, s)
) -> Type:
  match s:
    case Solver{_, _, _, _, _, _, _, _, _, Cores, _, _, _, _, _}:
      Cores(page, position, core)

# the core has the constraint position
def Solver.Has(
  -d: Domain,
  s: Solver<d>,
  core: Solver.Core(d, s),
  position: Domain.ConstraintPosition(d)
) -> Type:
  match s:
    case Solver{_, _, _, _, _, _, _, _, _, _, Has, _, _, _, _}:
      Has(core, position)

def Solver.get_compiled_instance_and_remaining_fuel_from_instance_and_fuel(
  -d: Domain,
  s: Solver<d>,
  instance: Domain.Instance(d),
  fuel: U32
) -> Solver.CompiledInstance(d, s)
  & U32:
  match s:
    case Solver{
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      get_compiled_instance_and_remaining_fuel_from_instance_and_fuel,
      _,
      _,
      _
    }:
      get_compiled_instance_and_remaining_fuel_from_instance_and_fuel(instance, fuel)

def Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
  -d: Domain,
  s: Solver<d>,
  compiled: Solver.CompiledInstance(d, s),
  question_batch: Domain.QuestionBatch(d),
  implied_verdict: ImpliedVerdict
) -> Solver.Session(d, s):
  match s:
    case Solver{
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      get_session_from_compiled_instance_and_question_batch_and_implied_verdict,
      _,
      _
    }:
      get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
        compiled,
        question_batch,
        implied_verdict
      )

def Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
  -d: Domain,
  s: Solver<d>,
  session: Solver.Session(d, s),
  fuel: U32,
  limits: Limits
) -> Solved<Solver.Page(d, s), Solver.Session(d, s)>:
  match s:
    case Solver{
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits,
      _
    }:
      get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
        session,
        fuel,
        limits
      )

def Solver.get_compiled_instance_and_question_batch_from_session(
  -d: Domain,
  s: Solver<d>,
  session: Solver.Session(d, s)
) -> Solver.CompiledInstance(d, s)
  & Domain.QuestionBatch(d):
  match s:
    case Solver{
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      _,
      get_compiled_instance_and_question_batch_from_session
    }:
      get_compiled_instance_and_question_batch_from_session(session)

# P holds of every item of xs
def Every(a, -A: Kind(a), P: A -> Type, xs: List<a, A>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{h, t}:
      Sigma<P(h), _ => Every(a, A, P, t)>

# xs has at most max items
def Within(a, -A: Kind(a), xs: List<a, A>, max: U32) -> Type:
  {Nat.is_le(List.length(a, A, xs), U32.to_nat(max)) == True{}: Bool}

# xs has an item equal to x
def In(-A: Type, xs: List<&1, A>, x: A) -> Type:
  match xs:
    case Nil{}:
      Empty
    case Con{h, t}:
      Either<{h == x: A}, In(A, t, x)>

# at most max values satisfy P: a list of at most max items has each of them
def AtMost(-A: Type, P: A -> Type, max: U32) -> Type:
  Sigma<List<&1, A>, xs => Sigma<Within(&1, A, xs, max), _ => @x: A -> P(x) -> In(A, xs, x)>>

# a constraint that is true exactly when P is does what the tag asks
def Agrees(t: Tag, P: Type) -> Type:
  match t:
    case Obey{}:
      P
    case Break{}:
      P -> Empty
    case Ignore{}:
      Unit

# the tag asks something
def Tag.Active(t: Tag) -> Type:
  match t:
    case Obey{}:
      Unit
    case Break{}:
      Unit
    case Ignore{}:
      Empty

# in the world, a constraint at the position does what the question asks of it
def Matches.At(
  d: Domain,
  instance: Domain.Instance(d),
  question: Domain.Question(d),
  world: Domain.World(d),
  position: Domain.ConstraintPosition(d)
) -> Type:
  @constraint: Domain.Constraint(
    d
  ) -> {
    Domain.constraint_at(d, instance, position) == Some{constraint}: Maybe<&1, Domain.Constraint(d)>
  } -> Agrees(Domain.tag(d, question, position), Domain.Holds(d, constraint, world))

# in the world, every constraint of the instance does what the question asks of
# it. A proof may call a function once, so one call takes every position that
# its caller needs.
def Matches(
  d: Domain,
  instance: Domain.Instance(d),
  question: Domain.Question(d),
  world: Domain.World(d)
) -> Type:
  @positions: List<
    &2,
    Domain.ConstraintPosition(
      d
    )> -> Every(
    &2,
    Domain.ConstraintPosition(d),
    position => Matches.At(d, instance, question, world, position),
    positions
  )

# some world matches the question
def Found(d: Domain, instance: Domain.Instance(d), question: Domain.Question(d)) -> Type:
  Sigma<Domain.World(d), world => Matches(d, instance, question, world)>

# no world matches the question
def Refuted(d: Domain, instance: Domain.Instance(d), question: Domain.Question(d)) -> Type:
  @world: Domain.World(d) -> Matches(d, instance, question, world) -> Empty

# the witness permits a world, and every world it permits matches the question
def Witness.Valid(
  d: Domain,
  instance: Domain.Instance(d),
  question: Domain.Question(d),
  witness: Domain.Witness(d)
) -> Type:
  Sigma<
    Sigma<Domain.World(d), world => Domain.Permits(d, witness, world)>,
    _ => @world: Domain.World(
      d
    ) -> Domain.Permits(d, witness, world) -> Matches(d, instance, question, world)>

# the position names a constraint, and the question asks something of it
def Core.Named(
  d: Domain,
  instance: Domain.Instance(d),
  question: Domain.Question(d),
  position: Domain.ConstraintPosition(d)
) -> Type:
  Sigma<
    {
      Maybe.is_some(
        &1,
        Domain.Constraint(d),
        Domain.constraint_at(d, instance, position)
      )
        == True{}: Bool
    },
    _ => Tag.Active(Domain.tag(d, question, position))>

# the core has at most max_size positions, each names a constraint that the
# question asks something of, and no world does at all of them what it asks.
# As in Matches, one call takes every position that its caller needs.
def Core.Valid(
  d: Domain,
  s: Solver<d>,
  instance: Domain.Instance(d),
  question: Domain.Question(d),
  max_size: U32,
  core: Solver.Core(d, s)
) -> Type:
  Sigma<
    AtMost(Domain.ConstraintPosition(d), position => Solver.Has(d, s, core, position), max_size),
    _ => Sigma<
      @position: Domain.ConstraintPosition(
        d
      ) -> Solver.Has(d, s, core, position) -> Core.Named(d, instance, question, position),
      _ => @world: Domain.World(
        d
      ) -> (
        @positions: List<
          &2,
          Domain.ConstraintPosition(
            d
          )> -> Every(
          &2,
          Domain.ConstraintPosition(d),
          position => Solver.Has(
            d,
            s,
            core,
            position
          ) -> Matches.At(d, instance, question, world, position),
          positions
        )
      ) -> Empty>>

# found: some world matches the question. none: no world matches it. unknown:
# nothing.
def Verdict.True(
  d: Domain,
  instance: Domain.Instance(d),
  question: Domain.Question(d),
  verdict: Verdict
) -> Type:
  match verdict:
    case Verdict.Found{}:
      Found(d, instance, question)
    case Verdict.None{}:
      Refuted(d, instance, question)
    case Verdict.Unknown{}:
      Unit

# the question batch gives a question at the position, and P holds of it
def Asked(
  -d: Domain,
  -question_batch: Domain.QuestionBatch(d),
  -position: Domain.QuestionPosition(d),
  P: Domain.Question(d) -> Type
) -> Type:
  Sigma<
    Domain.Question(d),
    question => Sigma<
      {
        Domain.question_at(
          d,
          question_batch,
          position
        )
          == Some{question}: Maybe<&1, Domain.Question(d)>
      },
      _ => P(question)>>

# the implied verdict is true of the question
def ImpliedVerdict.True(
  d: Domain,
  instance: Domain.Instance(d),
  question: Domain.Question(d),
  implied_verdict: ImpliedVerdict
) -> Type:
  match implied_verdict:
    case ImpliedVerdict.Found{}:
      Found(d, instance, question)
    case ImpliedVerdict.None{}:
      Refuted(d, instance, question)
    case ImpliedVerdict.Nothing{}:
      Empty

# the page has an answer for the question at the position
def Answered(
  -d: Domain,
  s: Solver<d>,
  page: Solver.Page(d, s),
  position: Domain.QuestionPosition(d)
) -> Type:
  Sigma<Verdict, verdict => Solver.Gives(d, s, page, position, verdict)>

# what a page owes: answers within the limit, each for a question of the question batch
# and true of it; witnesses and cores within the limits; a witness only where
# the page gives found, and valid; a core only where the page gives none, and
# valid
def Page.Sound(
  d: Domain,
  s: Solver<d>,
  instance: Domain.Instance(d),
  question_batch: Domain.QuestionBatch(d),
  limits: Limits,
  page: Solver.Page(d, s)
) -> Type:
  Sigma<
    AtMost(
      Domain.QuestionPosition(d),
      position => Answered(d, s, page, position),
      Limits.max_answers_per_page(limits)
    ),
    _ => Sigma<
      @position: Domain.QuestionPosition(
        d
      ) -> @verdict: Verdict -> Solver.Gives(
        d,
        s,
        page,
        position,
        verdict
      ) -> Asked(
        d,
        question_batch,
        position,
        question => Verdict.True(d, instance, question, verdict)
      ),
      _ => Sigma<
        @position: Domain.QuestionPosition(
          d
        ) -> Sigma<
          AtMost(
            Domain.Witness(d),
            witness => Solver.Witnesses(d, s, page, position, witness),
            Limits.max_witnesses_per_answer(limits)
          ),
          _ => AtMost(
            Solver.Core(d, s),
            core => Solver.Cores(d, s, page, position, core),
            Limits.max_cores_per_answer(limits)
          )>,
        _ => Sigma<
          @position: Domain.QuestionPosition(
            d
          ) -> @witness: Domain.Witness(
            d
          ) -> Solver.Witnesses(
            d,
            s,
            page,
            position,
            witness
          ) -> Sigma<
            Solver.Gives(d, s, page, position, Verdict.Found{}),
            _ => Asked(
              d,
              question_batch,
              position,
              question => Witness.Valid(d, instance, question, witness)
            )>,
          _ => @position: Domain.QuestionPosition(
            d
          ) -> @core: Solver.Core(
            d,
            s
          ) -> Solver.Cores(
            d,
            s,
            page,
            position,
            core
          ) -> Sigma<
            Solver.Gives(d, s, page, position, Verdict.None{}),
            _ => Asked(
              d,
              question_batch,
              position,
              question => Core.Valid(
                d,
                s,
                instance,
                question,
                Limits.max_constraint_keys_per_core(limits),
                core
              )
            )>>>>>

# every position that the session covers is one that Seen holds of, or has a
# question of the question batch that the implied verdict is true of
def Accounted(
  d: Domain,
  s: Solver<d>,
  instance: Domain.Instance(d),
  question_batch: Domain.QuestionBatch(d),
  implied_verdict: ImpliedVerdict,
  session: Solver.Session(d, s),
  Seen: Domain.QuestionPosition(d) -> Type
) -> Type:
  @position: Domain.QuestionPosition(
    d
  ) -> Solver.Covers(
    d,
    s,
    session,
    position
  ) -> Either<
    Seen(position),
    Asked(
      d,
      question_batch,
      position,
      question => ImpliedVerdict.True(d, instance, question, implied_verdict)
    )>

# Seen holds of the position of every question of the question batch, or the implied verdict
# is true of the question
def Settled(
  d: Domain,
  instance: Domain.Instance(d),
  question_batch: Domain.QuestionBatch(d),
  implied_verdict: ImpliedVerdict,
  Seen: Domain.QuestionPosition(d) -> Type
) -> Type:
  @position: Domain.QuestionPosition(
    d
  ) -> {
    Maybe.is_some(
      &1,
      Domain.Question(d),
      Domain.question_at(d, question_batch, position)
    )
      == True{}: Bool
  } -> Either<
    Seen(position),
    Asked(
      d,
      question_batch,
      position,
      question => ImpliedVerdict.True(d, instance, question, implied_verdict)
    )>

# what a get_compiled_instance_and_remaining_fuel_from_instance_and_fuel call owes: no more fuel than it got, and a compiled instance
# that represents the instance
def GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound.Of(
  d: Domain,
  s: Solver<d>,
  instance: Domain.Instance(d),
  fuel: U32,
  out: Solver.CompiledInstance(d, s) & U32
) -> Type:
  (compiled, next_fuel) = out
  Sigma<
    {U32.is_le(next_fuel, fuel) == True{}: Bool},
    _ => Solver.Represents(d, s, compiled, instance)>

# every get_compiled_instance_and_remaining_fuel_from_instance_and_fuel call is sound
def GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound(d: Domain, s: Solver<d>) -> Type:
  @instance: Domain.Instance(
    d
  ) -> @fuel: U32 -> GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound.Of(
    d,
    s,
    instance,
    fuel,
    Solver.get_compiled_instance_and_remaining_fuel_from_instance_and_fuel(d, s, instance, fuel)
  )

# what a get_session_from_compiled_instance_and_question_batch_and_implied_verdict call owes: a session that serves the instance, the question batch and the
# implied verdict, and that covers no position
def GetSessionFromCompiledInstanceAndQuestionBatchAndImpliedVerdict.Sound.Of(
  d: Domain,
  s: Solver<d>,
  instance: Domain.Instance(d),
  question_batch: Domain.QuestionBatch(d),
  implied_verdict: ImpliedVerdict,
  session: Solver.Session(d, s)
) -> Type:
  Sigma<
    Solver.Serves(d, s, session, instance, question_batch, implied_verdict),
    _ => @position: Domain.QuestionPosition(d) -> Solver.Covers(d, s, session, position) -> Empty>

# every get_session_from_compiled_instance_and_question_batch_and_implied_verdict call is sound for every instance that its compiled input
# represents, whatever the question batch and the implied verdict
def GetSessionFromCompiledInstanceAndQuestionBatchAndImpliedVerdict.Sound(
  d: Domain,
  s: Solver<d>
) -> Type:
  @instance: Domain.Instance(
    d
  ) -> @compiled: Solver.CompiledInstance(
    d,
    s
  ) -> Solver.Represents(
    d,
    s,
    compiled,
    instance
  ) -> @question_batch: Domain.QuestionBatch(
    d
  ) -> @implied_verdict: ImpliedVerdict -> GetSessionFromCompiledInstanceAndQuestionBatchAndImpliedVerdict.Sound.Of(
    d,
    s,
    instance,
    question_batch,
    implied_verdict,
    Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
      d,
      s,
      compiled,
      question_batch,
      implied_verdict
    )
  )

# what a get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits call owes for an instance, a question batch and an implied verdict that its
# session serves: no more fuel than it got; a session that still serves them; a
# sound page; for every position that the returned session covers and the given
# session did not, an answer or a true implied verdict; and, when it says done, a
# session that covers every question of the question batch
def GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound.Of(
  d: Domain,
  s: Solver<d>,
  instance: Domain.Instance(d),
  question_batch: Domain.QuestionBatch(d),
  implied_verdict: ImpliedVerdict,
  session: Solver.Session(d, s),
  fuel: U32,
  limits: Limits,
  solved: Solved<Solver.Page(d, s), Solver.Session(d, s)>
) -> Type:
  match solved:
    case Solved{page, next_session, next_fuel, done}:
      Sigma<
        {U32.is_le(next_fuel, fuel) == True{}: Bool},
        _ => Sigma<
          Solver.Serves(d, s, next_session, instance, question_batch, implied_verdict),
          _ => Sigma<
            Page.Sound(d, s, instance, question_batch, limits, page),
            _ => Sigma<
              @position: Domain.QuestionPosition(
                d
              ) -> Solver.Covers(
                d,
                s,
                next_session,
                position
              ) -> Either<
                Solver.Covers(d, s, session, position),
                Either<
                  Answered(d, s, page, position),
                  Asked(
                    d,
                    question_batch,
                    position,
                    question => ImpliedVerdict.True(d, instance, question, implied_verdict)
                  )>>,
              _ => {
                done == True{}: Bool
              } -> @position: Domain.QuestionPosition(
                d
              ) -> {
                Maybe.is_some(
                  &1,
                  Domain.Question(d),
                  Domain.question_at(d, question_batch, position)
                )
                  == True{}: Bool
              } -> Solver.Covers(d, s, next_session, position)>>>>

# every get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits call is sound for every instance, question batch and implied verdict that
# its session serves, whatever the fuel and the limits
def GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound(
  d: Domain,
  s: Solver<d>
) -> Type:
  @instance: Domain.Instance(
    d
  ) -> @question_batch: Domain.QuestionBatch(
    d
  ) -> @implied_verdict: ImpliedVerdict -> @session: Solver.Session(
    d,
    s
  ) -> Solver.Serves(
    d,
    s,
    session,
    instance,
    question_batch,
    implied_verdict
  ) -> @fuel: U32 -> @limits: Limits -> GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound.Of(
    d,
    s,
    instance,
    question_batch,
    implied_verdict,
    session,
    fuel,
    limits,
    Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
      d,
      s,
      session,
      fuel,
      limits
    )
  )

# what a get_compiled_instance_and_question_batch_from_session call owes: a compiled instance that represents the instance, and
# a question batch that gives the questions of the session's question batch
def GetCompiledInstanceAndQuestionBatchFromSession.Sound.Of(
  d: Domain,
  s: Solver<d>,
  instance: Domain.Instance(d),
  question_batch: Domain.QuestionBatch(d),
  out: Solver.CompiledInstance(d, s) & Domain.QuestionBatch(d)
) -> Type:
  (compiled, next_question_batch) = out
  Sigma<
    Solver.Represents(d, s, compiled, instance),
    _ => @position: Domain.QuestionPosition(
      d
    ) -> {
      Domain.question_at(
        d,
        next_question_batch,
        position
      )
        == Domain.question_at(d, question_batch, position): Maybe<&1, Domain.Question(d)>
    }>

# every get_compiled_instance_and_question_batch_from_session call is sound for every instance, question batch and implied verdict that
# its session serves
def GetCompiledInstanceAndQuestionBatchFromSession.Sound(d: Domain, s: Solver<d>) -> Type:
  @instance: Domain.Instance(
    d
  ) -> @question_batch: Domain.QuestionBatch(
    d
  ) -> @implied_verdict: ImpliedVerdict -> @session: Solver.Session(
    d,
    s
  ) -> Solver.Serves(
    d,
    s,
    session,
    instance,
    question_batch,
    implied_verdict
  ) -> GetCompiledInstanceAndQuestionBatchFromSession.Sound.Of(
    d,
    s,
    instance,
    question_batch,
    Solver.get_compiled_instance_and_question_batch_from_session(d, s, session)
  )

# the solver meets the contract
def Meets(d: Domain, s: Solver<d>) -> Type:
  Sigma<
    GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound(d, s),
    _ => Sigma<
      GetSessionFromCompiledInstanceAndQuestionBatchAndImpliedVerdict.Sound(d, s),
      _ => Sigma<
        GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound(d, s),
        _ => GetCompiledInstanceAndQuestionBatchFromSession.Sound(d, s)>>>

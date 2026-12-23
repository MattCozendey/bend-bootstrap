import Base
import ../spec.bend as Contract

# a position that the given session accounts for is still accounted for when a
# page follows
def seen_before(
  -d: Contract.Domain,
  -s: Contract.Solver<d>,
  -instance: Contract.Domain.Instance(d),
  -question_batch: Contract.Domain.QuestionBatch(d),
  -implied_verdict: Contract.ImpliedVerdict,
  -Seen: Contract.Domain.QuestionPosition(d) -> Type,
  -page: Contract.Solver.Page(d, s),
  -position: Contract.Domain.QuestionPosition(d),
  earlier: Either<
    Seen(position),
    Contract.Asked(d, question_batch, position, question => Contract.ImpliedVerdict.True(d, instance, question, implied_verdict))>
) -> Either<
  Either<Seen(position), Contract.Answered(d, s, page, position)>,
  Contract.Asked(d, question_batch, position, question => Contract.ImpliedVerdict.True(d, instance, question, implied_verdict))>:
  match earlier:
    case Inl{seen}:
      Inl{Inl{seen}}
    case Inr{asked}:
      Inr{asked}

# a position that the given session covers, or that a page answers, or that has
# a question of the question batch that the implied verdict is true of, is accounted for
# by what the given session accounts for and the page
def accounted_at(
  -d: Contract.Domain,
  -s: Contract.Solver<d>,
  -instance: Contract.Domain.Instance(d),
  -question_batch: Contract.Domain.QuestionBatch(d),
  -implied_verdict: Contract.ImpliedVerdict,
  -session: Contract.Solver.Session(d, s),
  -Seen: Contract.Domain.QuestionPosition(d) -> Type,
  -page: Contract.Solver.Page(d, s),
  position: Contract.Domain.QuestionPosition(d),
  accounted: Contract.Accounted(d, s, instance, question_batch, implied_verdict, session, Seen),
  choice: Either<
    Contract.Solver.Covers(d, s, session, position),
    Either<
      Contract.Answered(d, s, page, position),
      Contract.Asked(d, question_batch, position, question => Contract.ImpliedVerdict.True(d, instance, question, implied_verdict))>>
) -> Either<
  Either<Seen(position), Contract.Answered(d, s, page, position)>,
  Contract.Asked(d, question_batch, position, question => Contract.ImpliedVerdict.True(d, instance, question, implied_verdict))>:
  match choice:
    case Inl{covered}:
      seen_before(d, s, instance, question_batch, implied_verdict, Seen, page, position, accounted(position, covered))
    case Inr{fresh}:
      match fresh:
        case Inl{answered}:
          Inl{Inr{answered}}
        case Inr{asked}:
          Inr{asked}

# a session that a get_session_from_compiled_instance_and_question_batch_and_implied_verdict call returned covers no position, so nothing need
# account for it
def get_session_from_compiled_instance_and_question_batch_and_implied_verdict_session_is_accounted(
  -d: Contract.Domain,
  -s: Contract.Solver<d>,
  -instance: Contract.Domain.Instance(d),
  -question_batch: Contract.Domain.QuestionBatch(d),
  -implied_verdict: Contract.ImpliedVerdict,
  -session: Contract.Solver.Session(d, s),
  opened: Contract.GetSessionFromCompiledInstanceAndQuestionBatchAndImpliedVerdict.Sound.Of(d, s, instance, question_batch, implied_verdict, session)
) -> Contract.Accounted(d, s, instance, question_batch, implied_verdict, session, position => Empty):
  match opened:
    case Tuple{serves, uncovered}:
      position => covered => Empty.absurd(
        Either<
          Empty,
          Contract.Asked(d, question_batch, position, question => Contract.ImpliedVerdict.True(d, instance, question, implied_verdict))>,
        uncovered(position, covered)
      )

# a session that a sound get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits call returned is accounted for by what the given
# session is accounted for by, or the page's answers
def get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits_keeps_accounted(
  -d: Contract.Domain,
  -s: Contract.Solver<d>,
  -instance: Contract.Domain.Instance(d),
  -question_batch: Contract.Domain.QuestionBatch(d),
  -implied_verdict: Contract.ImpliedVerdict,
  -session: Contract.Solver.Session(d, s),
  -Seen: Contract.Domain.QuestionPosition(d) -> Type,
  -fuel: U32,
  -limits: Contract.Limits,
  -page: Contract.Solver.Page(d, s),
  -next_session: Contract.Solver.Session(d, s),
  -next_fuel: U32,
  -done: Bool,
  accounted: Contract.Accounted(d, s, instance, question_batch, implied_verdict, session, Seen),
  sound: Contract.GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound.Of(
    d,
    s,
    instance,
    question_batch,
    implied_verdict,
    session,
    fuel,
    limits,
    Contract.Solved{page, next_session, next_fuel, done}
  )
) -> Contract.Accounted(
  d,
  s,
  instance,
  question_batch,
  implied_verdict,
  next_session,
  position => Either<Seen(position), Contract.Answered(d, s, page, position)>
):
  match sound:
    case Tuple{spent, after_spent}:
      match after_spent:
        case Tuple{serves, after_serves}:
          match after_serves:
            case Tuple{page_sound, after_page}:
              match after_page:
                case Tuple{fresh, complete}:
                  +position => covered => accounted_at(
                    d,
                    s,
                    instance,
                    question_batch,
                    implied_verdict,
                    session,
                    Seen,
                    page,
                    position,
                    accounted,
                    fresh(position, covered)
                  )

# when a sound get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits call says done, every question of the question batch is accounted
# for by what the given session is accounted for by, or the page's answers, or
# the implied verdict is true of it
def done_session_is_settled(
  -d: Contract.Domain,
  -s: Contract.Solver<d>,
  -instance: Contract.Domain.Instance(d),
  -question_batch: Contract.Domain.QuestionBatch(d),
  -implied_verdict: Contract.ImpliedVerdict,
  -session: Contract.Solver.Session(d, s),
  -Seen: Contract.Domain.QuestionPosition(d) -> Type,
  -fuel: U32,
  -limits: Contract.Limits,
  -page: Contract.Solver.Page(d, s),
  -next_session: Contract.Solver.Session(d, s),
  -next_fuel: U32,
  -done: Bool,
  accounted: Contract.Accounted(d, s, instance, question_batch, implied_verdict, session, Seen),
  sound: Contract.GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound.Of(
    d,
    s,
    instance,
    question_batch,
    implied_verdict,
    session,
    fuel,
    limits,
    Contract.Solved{page, next_session, next_fuel, done}
  ),
  finished: {done == True{}: Bool}
) -> Contract.Settled(
  d,
  instance,
  question_batch,
  implied_verdict,
  position => Either<Seen(position), Contract.Answered(d, s, page, position)>
):
  match sound:
    case Tuple{spent, after_spent}:
      match after_spent:
        case Tuple{serves, after_serves}:
          match after_serves:
            case Tuple{page_sound, after_page}:
              match after_page:
                case Tuple{fresh, complete}:
                  +position => asked => accounted_at(
                    d,
                    s,
                    instance,
                    question_batch,
                    implied_verdict,
                    session,
                    Seen,
                    page,
                    position,
                    accounted,
                    fresh(position, complete(finished, position, asked))
                  )

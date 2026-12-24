import Base
import ../spec.bend as Contract
import ./nums.bend as Nums

# the solver that keeps nothing of an instance, keeps only the question batch in its
# session, and whose pages give no verdict and list no witness and no core
def Vacuous(d: Contract.Domain) -> Contract.Solver<d>:
  Contract.Solver{
    Unit,
    Contract.Domain.QuestionBatch(d),
    Unit,
    Unit,
    compiled => instance => Unit,
    session => instance => question_batch => implied_verdict => {session == question_batch: Contract.Domain.QuestionBatch(d)},
    session => position => Empty,
    page => position => verdict => Empty,
    page => position => witness => Empty,
    page => position => core => Empty,
    core => position => Empty,
    instance => fuel => (Unit{}, fuel),
    compiled => question_batch => implied_verdict => question_batch,
    session => fuel => limits => Contract.Solved{Unit{}, session, fuel, False{}},
    session => (Unit{}, session)
  }

# no value satisfies P, so at most any number of values do
def nothing_is_at_most(
  -A: Type,
  -P: A -> Type,
  max: U32,
  none: @x: A -> P(x) -> Empty
) -> Contract.AtMost(A, P, max):
  Tuple{
    Nil{},
    Tuple{Nums.zero_le(U32.to_nat(max)), x => holds => Empty.absurd(Contract.In(A, Nil{}, x), none(x, holds))}
  }

# a page of the vacuous solver answers no position
def no_answer(
  -d: Contract.Domain,
  -position: Contract.Domain.QuestionPosition(d),
  answered: Contract.Answered(d, Vacuous(d), Unit{}, position)
) -> Empty:
  match answered:
    case Tuple{verdict, gives}:
      gives

# the vacuous solver meets the contract in every domain
def vacuous_solver_meets_contract(d: Contract.Domain) -> Contract.Meets(d, Vacuous(d)):
  Tuple{
    instance => fuel => Tuple{Nums.u32_le_refl(fuel), Unit{}},
    Tuple{
      instance => compiled => represents => question_batch => implied_verdict =>
        Tuple{{==}, position => covered => covered},
      Tuple{
        instance => question_batch => implied_verdict => session => serves => fuel => +limits =>
          Tuple{
            Nums.u32_le_refl(fuel),
            Tuple{
              serves,
              Tuple{
                Tuple{
                  nothing_is_at_most(
                    Contract.Domain.QuestionPosition(d),
                    position => Contract.Answered(d, Vacuous(d), Unit{}, position),
                    Contract.Limits.max_answers_per_page(limits),
                    position => answered => no_answer(d, position, answered)
                  ),
                  Tuple{
                    position => verdict => gives => Empty.absurd(
                      Contract.Asked(
                        d,
                        question_batch,
                        position,
                        question => Contract.Verdict.True(d, instance, question, verdict)
                      ),
                      gives
                    ),
                    Tuple{
                      position => Tuple{
                        nothing_is_at_most(
                          Contract.Domain.Witness(d),
                          witness => Empty,
                          Contract.Limits.max_witnesses_per_answer(limits),
                          witness => listed => listed
                        ),
                        nothing_is_at_most(
                          Unit,
                          core => Empty,
                          Contract.Limits.max_cores_per_answer(limits),
                          core => listed => listed
                        )
                      },
                      Tuple{
                        position => witness => listed => Empty.absurd(
                          Sigma<
                            Contract.Solver.Gives(d, Vacuous(d), Unit{}, position, Contract.Verdict.Found{}),
                            _ => Contract.Asked(
                              d,
                              question_batch,
                              position,
                              question => Contract.Witness.Valid(d, instance, question, witness)
                            )>,
                          listed
                        ),
                        position => core => listed => Empty.absurd(
                          Sigma<
                            Contract.Solver.Gives(d, Vacuous(d), Unit{}, position, Contract.Verdict.None{}),
                            _ => Contract.Asked(
                              d,
                              question_batch,
                              position,
                              question => Contract.Core.Valid(
                                d,
                                Vacuous(d),
                                instance,
                                question,
                                Contract.Limits.max_constraint_keys_per_core(limits),
                                core
                              )
                            )>,
                          listed
                        )
                      }
                    }
                  }
                },
                Tuple{
                  position => covered => Empty.absurd(
                    Either<
                      Contract.Solver.Covers(d, Vacuous(d), session, position),
                      Either<
                        Contract.Answered(d, Vacuous(d), Unit{}, position),
                        Contract.Asked(
                          d,
                          question_batch,
                          position,
                          question => Contract.ImpliedVerdict.True(d, instance, question, implied_verdict)
                        )>>,
                    covered
                  ),
                  finished => position => asked => Nums.no(
                    Contract.Solver.Covers(d, Vacuous(d), session, position),
                    finished
                  )
                }
              }
            }
          },
        instance => question_batch => implied_verdict => session => serves =>
          Tuple{
            Unit{},
            position => (
              %serves: {
                Contract.Domain.question_at(d, session, position)
                  == Contract.Domain.question_at(d, _, position): Maybe<&1, Contract.Domain.Question(d)>
              }
              {==})
          }
      }
    }
  }

import Base
import ../spec.bend as Contract

# what holds at every position of a list still holds there under any premise
def every_under(
  -A: Data,
  -P: A -> Type,
  -Q: A -> Type,
  positions: List<&2, A>,
  every: Contract.Every(&2, A, P, positions)
) -> Contract.Every(&2, A, position => Q(position) -> P(position), positions):
  match positions:
    case Nil{}:
      Unit{}
    case Con{position, rest}:
      match every:
        case Tuple{here, later}:
          Tuple{premise => here, every_under(A, P, Q, rest, later)}

# a valid core of a solver shows that no world matches the question, so the
# none that it backs is true
def refuted_by_valid_core(
  -d: Contract.Domain,
  -s: Contract.Solver<d>,
  -instance: Contract.Domain.Instance(d),
  -question: Contract.Domain.Question(d),
  -max_size: U32,
  -core: Contract.Solver.Core(d, s),
  valid: Contract.Core.Valid(d, s, instance, question, max_size, core)
) -> Contract.Refuted(d, instance, question):
  match valid:
    case Tuple{bounded, rest}:
      match rest:
        case Tuple{named, none}:
          world => matches => none(
            world,
            +positions => every_under(
              Contract.Domain.ConstraintPosition(d),
              position => Contract.Matches.At(d, instance, question, world, position),
              position => Contract.Solver.Has(d, s, core, position),
              positions,
              matches(positions)
            )
          )

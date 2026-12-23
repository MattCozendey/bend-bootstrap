import Base
import ../Book/impl.bend as Bk
import ../solver_contract/spec.bend as Contract

# Solver
# ======
#
# The solver of defs (TODO.md, the Parser and the Solver), under the Solver Contract
# (src/solver_contract/README.md). This file has what a caller writes: an instance, a
# question and a position. spec.bend says what they mean.

# Types
# -----

# what a question may ask of a def: that it is proven, or that its type, read as a statement,
# is true
type Claim is Data:
  Claim.Proven{}
  Claim.True{}

# a constraint position: a def's name and a claim on it
type Position is Data:
  Position{k: List<&2, Word(8n)>, claim: Claim}

# a book, and the names of its open defs: a world gives their bodies, and the bodies that the
# book has for them say nothing
type Instance is Data:
  Instance{ds: List<&2, Bk.Def>, open: List<&2, List<&2, Word(8n)>>}

# the tag of a position that a question names
type Asked is Data:
  Asked{at: Position, tag: Contract.Tag}

# a question: the tags of the positions that it names, the first one of a position first,
# and the tag of every other position
type Question is Data:
  Question{asked: List<&2, Asked>, rest: Contract.Tag}

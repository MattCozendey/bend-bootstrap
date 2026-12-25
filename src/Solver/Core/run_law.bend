import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../spec.bend as D
import ./laws.bend as L

# The law of one run
# ==================
#
# What the solver's own program owes: the def that takes the bytes of one question and gives the bytes of
# one answer. The program is not written yet, so the law is a type that takes it (run). Lean uses a proof of
# it, about the program that is compiled, for found_def and found_book (../scripts/Lean/Verdict.lean).
#
#   question  the byte Q, then a book as the Lean writer writes it. Its first def holds the names of the open
#             defs (its type, an enum) and the names of the goals (its body, an enum); the others are the book
#   answer    the byte 1 for found, then a book with one def for each open one, whose body is the body found.
#             Any other answer says nothing
#
# So a found for some goals owes a proof of each of them, and a found for no goal owes the whole book: each
# def typed and live, and no name twice. A proof by Law.Book gives both: for the goals, on the defs that they
# reach, as a book of its own.

def Tagged.book.if(is_tag: Bool, bs: List<&2, Word(8n)>) -> Maybe<List<&2, Bk.Def>>:
  match is_tag:
    case True{}:
      Bk.Book.read(bs)
    case False{}:
      None{}

# the book after the first byte, when that byte is the tag
def Tagged.book(bs: List<&2, Word(8n)>, tag: U32) -> Maybe<List<&2, Bk.Def>>:
  match bs:
    case Nil{}:
      None{}
    case Con{b, rest}:
      Tagged.book.if(Sd.Byte.is_eq(b, Sd.Byte.from_u32(tag)), rest)

def Defs.bodies(ds: List<&2, Bk.Def>) -> List<&2, Bk.Term>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{_, _, v, _}, rest}:
      Con{v, Defs.bodies(rest)}

# each of the goals is proven in the book ds
def Goals.Proven(+ds: List<&2, Bk.Def>, goals: List<&2, List<&2, Word(8n)>>) -> Type:
  match goals:
    case Nil{}:
      Unit
    case Con{g, rest}:
      Sigma<D.Proven<ds, g>, _ => Goals.Proven(ds, rest)>

# what found says of the filled book ds
def Found.Claim(+ds: List<&2, Bk.Def>, goals: List<&2, List<&2, Word(8n)>>) -> Type:
  match goals:
    case Nil{}:
      Sigma<D.Defs.Good(ds, 0n, ds), _ => L.Defs.Distinct(ds)>
    case Con{g, rest}:
      Goals.Proven(ds, Con{g, rest})

# what the book of an answer owes for the book of a question
def Answer.Claim(answer: Maybe<List<&2, Bk.Def>>, question: Maybe<List<&2, Bk.Def>>) -> Type:
  match answer question:
    case Some{bodies} Some{Con{Bk.Def{_, Bk.Term.Enu{open}, Bk.Term.Enu{goals}, _}, ds}}:
      Found.Claim(D.Defs.fill(ds, open, Defs.bodies(bodies)), goals)
    case _ _:
      Unit

def Law.Run(run: @+i: List<&2, Word(8n)> -> List<&2, Word(8n)>) -> Type:
  @+i: List<&2, Word(8n)> -> Answer.Claim(Tagged.book(run(i), 49), Tagged.book(i, 81))

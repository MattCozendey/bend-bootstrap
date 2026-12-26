import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../spec.bend as D
import ./laws.bend as L
import ./serve.bend as Sv

# The law of one run
# ==================
#
# What the solver's own program owes: the def that takes the bytes of one question and gives the bytes of
# one answer. The program is not written yet, so the law is a type that takes it (run). Lean uses a proof of
# it, about the program that is compiled, for found_def and found_book (../Verdict.lean).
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

# The law of a session
# ====================
#
# What the program with commands owes (serve.bend): the host sent the book ds in any commands, and then asked for
# some defs. When the reply has the byte 1 for a def, this def is typed in ds and live, and is the first of its
# name. So a book is whole when each of its defs has a 1, from any number of sessions. n: how many requests a
# session takes at most. The law holds for each n: nothing can walk through the number that main gives.

def Live.said(x: Sv.Live) -> List<&2, Word(8n)>:
  match x:
    case Sv.Do{r, _}:
      r
    case Sv.End{}:
      Nil{}

# the reply to the command a, after the commands cs, of the session x, which waits for the first of them
def Live.reply(cs: List<&2, List<&2, Word(8n)>>, x: Sv.Live, a: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match cs x:
    case _ Sv.End{}:
      Nil{}
    case Nil{} Sv.Do{_, k}:
      Live.said(k(a))
    case Con{q, rest} Sv.Do{_, k}:
      Live.reply(rest, k(q), a)

# the same for the session that begins with its first command, as k says
def Session.reply(cs: List<&2, List<&2, Word(8n)>>, a: List<&2, Word(8n)>, k: @i: List<&2, Word(8n)> -> Sv.Live) -> List<&2, Word(8n)>:
  match cs:
    case Nil{}:
      Live.said(k(a))
    case Con{q, rest}:
      Live.reply(rest, k(q), a)

def Law.Session(start: @n: Nat -> @i: List<&2, Word(8n)> -> Sv.Live) -> Type:
  @+n: Nat -> @+ds: List<&2, Bk.Def> -> @+cs: List<&2, List<&2, Word(8n)>> -> @+from: U32 -> @+count: U32 -> @+j: Nat ->
    {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>} ->
    {L.Bytes.at(Session.reply(cs, L.Command.ask(from, count), start(n)), Nat.add(12n, j)) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>} ->
      L.Good<ds, U32.to_nat(U32.add(from, U32.from_nat(j)))>

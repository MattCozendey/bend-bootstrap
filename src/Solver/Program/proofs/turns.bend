import Base
import ../../../Book/impl.bend as Bk
import ../../spec.bend as D
import ../protocol.bend as P
import ../main.bend as Mn
import ../compact.bend as Cp

# The program for its laws
# ========================
#
# What a reader of the book owes, and the reply of the program, of which spec.bend speaks.

# The reader of the book
# ----------------------

# the reader after the pieces ps, the last one first
def Fed(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ps: List<&2, P.Bytes()>) -> A:
  match ps:
    case Nil{}:
      start
    case Con{p, before}:
      take(Fed(~A, ~start, ~take, before), p)

# the bytes of the pieces ps, the last one first
def Joined(ps: List<&2, P.Bytes()>) -> P.Bytes():
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, before}:
      List.append(&2, Word(8n), Joined(before), p)

# after any pieces a reader has the book of the compact bytes of all of them
def Law.Reader(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>) -> Type:
  @+ps: List<&2, P.Bytes()> -> {done(Fed(~A, ~start, ~take, ps)) == Cp.Unpack.read(Joined(ps)) : Maybe<List<&2, Bk.Def>>}

# The program
# -----------

def Live.said(x: Mn.Live) -> P.Bytes():
  match x:
    case Mn.Do{r, _}:
      r
    case Mn.End{}:
      Nil{}

# the reply to the command a, after the commands cs, of the session x, which waits for the first of them
def Live.reply(cs: List<&2, P.Bytes()>, x: Mn.Live, a: P.Bytes()) -> P.Bytes():
  match cs x:
    case _ Mn.End{}:
      Nil{}
    case Nil{} Mn.Do{_, k}:
      Live.said(k(a))
    case Con{q, rest} Mn.Do{_, k}:
      Live.reply(rest, k(q), a)

# the same for the session that begins with its first command, as k says
def Session.reply(cs: List<&2, P.Bytes()>, a: P.Bytes(), k: P.Bytes() -> Mn.Live) -> P.Bytes():
  match cs:
    case Nil{}:
      Live.said(k(a))
    case Con{q, rest}:
      Live.reply(rest, k(q), a)

def reply(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), n: Nat, cs: List<&2, P.Bytes()>, a: P.Bytes()) -> P.Bytes():
  Session.reply(cs, a, i => Mn.Live.start(~A, ~start, ~take, ~done, ~write, n, i))

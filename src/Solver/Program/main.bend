import Base
import ../../Book/impl.bend as Bk
import ../spec.bend as D
import ./protocol.bend as P
import ./reply.bend as Rp
import ./impl.bend as G
import ./reader.bend as R

# solver: the program
# ===================
#
# A session of commands (protocol.bend), with its reader of the book and its writer of the replies. proofs/main.bend
# proves the laws of spec.bend of Solver.start.

# A session asks its host with a constructor whose name is Do (src/Session/impl.bend). In the book of this program only
# the names of this file have no path before them. So its type is here
type Live is Type:
  Do{r: P.Bytes(), k: P.Bytes() -> Live}
  End{}

def Live.turn(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), n: Nat, t: G.Told<A>) -> Live:
  match n t:
    case 0n _:
      End{}
    case 1n+p G.Told{x, r}:
      Do{r, i => Live.turn(~A, ~start, ~take, ~done, ~write, p, G.State.next(~A, ~start, ~take, ~done, ~write, x, P.Cmd.read(i)))}

# a session of at most n commands, whose first one is i
def Live.start(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~write: D.Instance -> P.Reply -> P.Bytes(), n: Nat, i: P.Bytes()) -> Live:
  Live.turn(~A, ~start, ~take, ~done, ~write, n, G.State.next(~A, ~start, ~take, ~done, ~write, G.State.bytes{start}, P.Cmd.read(i)))

def Reply.bytes(i: D.Instance, r: P.Reply) -> P.Bytes():
  Rp.Reply.write(i, Some{r})

# a session of at most n commands, whose first one is i
def Solver.start(n: Nat, i: P.Bytes()) -> Live:
  Live.start(~R.Reader, ~R.Reader.start(), ~R.Reader.take, ~R.Reader.done, ~Reply.bytes, n, i)

def main(i: P.Bytes()) -> Live:
  Solver.start(U32.to_nat(4294967295), i)

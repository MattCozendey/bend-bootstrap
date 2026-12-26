import Base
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

def Reply.bytes(i: D.Instance, r: P.Reply) -> P.Bytes():
  Rp.Reply.write(i, Some{r})

# a session of at most n commands, whose first one is i
def Solver.start(n: Nat, i: P.Bytes()) -> G.Live:
  G.Live.start(~R.Reader, ~R.Reader.start(), ~R.Reader.take, ~R.Reader.done, ~Reply.bytes, n, i)

def main(i: P.Bytes()) -> G.Live:
  Solver.start(U32.to_nat(4294967295), i)

# core: the check of a book as a session (README 1.3)
# ===================================================
#
# The program that Lean speaks of in found_sessions (../Sessions.lean): a host gives it the book in as many pieces as it
# likes and asks for the byte of each def. The commands are those of ./impl.bend. run_law.bend says what a 1 owes
# (Law.Session), and proofs/serve.bend proves it of Live.start.

import Base
import ./impl.bend as C

# A session asks its host with a constructor whose name is Do (Session/impl.bend)
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

def Live.turn(n: Nat, r: C.Reply) -> Live:
  match n r:
    case 0n _:
      End{}
    case 1n+p C.Reply{bs, c}:
      Do{bs, i => Live.turn(p, C.Core.run(i, c))}

# a session of at most n requests, whose first one is i
def Live.start(n: Nat, i: List<&2, Word(8n)>) -> Live:
  Live.turn(n, C.Core.run(i, C.Core.first()))

def main(i: List<&2, Word(8n)>) -> Live:
  Live.start(U32.to_nat(4294967295), i)

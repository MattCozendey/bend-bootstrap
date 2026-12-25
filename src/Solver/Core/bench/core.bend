# The check of the core as a session (README 1.3), to compare it with the kernel: bench/run.ts is its
# host. The commands are those of ../impl.bend.

import Base
import ../impl.bend as C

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

# the first command makes the store: this one is small
def main(i: List<&2, Word(8n)>) -> Live:
  Live.turn(U32.to_nat(4294967295), C.Core.run(i, C.Core.new(4n, 4n, 4n)))

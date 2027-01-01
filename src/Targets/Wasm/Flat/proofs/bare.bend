# flat: the code of a function without a loop
# ===========================================
#
# Emit puts the code of a function that starts itself again in a loop, which plain code never
# does (bare_once.bend). So the laws on its bytes (bytes_spec.bend) count this simpler code.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Build/proofs/status_code.bend as Sc

def put(f: Nt.Fun) -> Em.Body:
  match f:
    case Nt.Fun{_, +n, +c}:
      Em.Fun.body(Em.Ins.seen(c, U32.from_nat(n), Em.Seen{0, False{}}), Em.Type.words(n), U32.from_nat(n), c)

# what a new function takes: its code, 2 bytes for its size and 5 for the linker
def Block.load(b: Fl.Block) -> Nat:
  7n+Sc.Fun.size(put(Sl.Block.fun(b)))

def Load(bs: List<&2, Fl.Block>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(Block.load(b), Load(rest))

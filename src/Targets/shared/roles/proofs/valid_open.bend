# roles: the law on the functions of blocks that is still open
# ===========================================================
#
# Our own solver takes no file that imports an open law. So it is apart from valid_spec.bend until it is proven.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../names.bend as Nm
import ../block.bend as Bl
import ./names_spec.bend as Ns

# the functions of the runtime from the number u on have the bounds xs in ds (Nt.Fn.depth)
def Depths.at(xs: List<&2, Nat>, +u: Nat, +ds: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And({Nt.Fn.depth(Nt.Fn.rt{u}, ds) == x : Nat}, Depths.at(rest, 1n+u, ds))

def ones(ks: List<&2, Nm.Name()>) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      Con{1n, ones(rest)}

# next, push, last, name, read, ctor, bits, and then those that look for a label: at most one for each
def Block.depths(ns: Nm.Names) -> List<&2, Nat>:
  Con{2n, Con{2n, Con{2n, Con{1n, Con{2n, Con{2n, Con{2n, ones(Ns.Names.keys(ns))}}}}}}}

law block.valid:
  for +b: Nat
  for +ns: Nm.Names
  for +some: Gc.Le(1n, Ns.Names.count(ns))
  for +fs: List<&2, Nt.Fun>
  for +ds: List<&2, Nat>
  for +linked: Gc.Funs.in(Bl.Block.funs(b, ns), fs)
  for +depths: Depths.at(Block.depths(ns), b, ds)
  {Nt.Fun.all_valid(Bl.Block.funs(b, ns), fs, ds) == True{} : Bool}

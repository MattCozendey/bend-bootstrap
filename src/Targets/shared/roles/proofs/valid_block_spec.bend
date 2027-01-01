# roles: the functions that write and read blocks are valid code
# =============================================================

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

def ones(gs: List<&2, Nt.Fun>) -> List<&2, Nat>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      Con{1n, ones(rest)}

# next, push, last, name, read, ctor, bits, and then those that look for a label. No more: other functions can follow, with larger bounds
def Block.depths(ns: Nm.Names, +b: Nat) -> List<&2, Nat>:
  match ns:
    case Nm.Names{+ls, +gs, +ks, +us}:
      Con{2n, Con{2n, Con{2n, Con{1n, Con{2n, Con{2n, Con{2n, ones(Bl.Label.all(ks, Nm.Names{ls, gs, ks, us}, Bl.Code.label(b)))}}}}}}}

# LAW: they are valid when the code o for the word of an offer is, in its place in the reader, which has bound 7 locals
law block.valid:
  for +b: Nat
  for +ns: Nm.Names
  for +o: Nt.Ins
  for +some: Gc.Le(1n, Ns.Names.count(ns))
  for +fs: List<&2, Nt.Fun>
  for +ds: List<&2, Nat>
  for +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs)
  for +depths: Depths.at(Block.depths(ns, b), b, ds)
  for +offer: {Nt.Ins.is_valid(o, 7n, fs, ds, Nt.Fn.depth(Nt.Fn.rt{Bl.Code.read(b)}, ds)) == True{} : Bool}
  {Nt.Fun.all_valid(Bl.Block.funs(b, ns, o), fs, ds) == True{} : Bool}

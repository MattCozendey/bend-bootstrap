import Base
import ../../Book/impl.bend as Bk
import ../../Supercompiler/impl.bend as Opt
import ../Lower/flat_bump.bend as FBump

# Backend.Native
# ==============
#
# The new compiler, on a book of defs. Its public operations are the ones that
# the laws of spec.bend name:
#   - Native.optimized(fuel, ds): the book that the optimizer makes of ds, each
#     def at its place in ds; with fuel 0, ds itself
#   - Native.log(fuel, ds): the rewrites that it made, in order
#   - Native.compile(fuel, ds): the bytes of the WASM module of ds, or None{}
#     for a book that the backend does not handle yet

# one rewrite: one step of Eval, at a place in the value of a def
type Native.Event is Data:
  # at: the def's position in the book. path: from the def's value down to the
  # term that steps, which child to take at each node (Trace.child of spec.bend)
  Native.Event{at: Nat, path: List<&2, Nat>}

# the optimizer's book; a book of fuel 0 is not optimized
def Native.optimized.if(off: Bool, fuel: U32, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match off:
    case True{}:
      ds
    case False{}:
      Opt.Opt.book_tier1(fuel, ds)

def Native.optimized(+fuel: U32, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Native.optimized.if(U32.is_eq(fuel, 0), fuel, ds)

def Native.compile(fuel: U32, ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  FBump.FBump.compile_slice2(Native.optimized(fuel, ds))

# Build: the functions that a code names
# ======================================
#
# Whether a code of Native, or of Emit, names a function of the home def{s, k}. Of Native
# this says True{} only for names that Emit writes (walk_put.bend): the second word of an
# operation, and all of its words, do not count.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../Build/proofs/fun_names.bend as Fun
import ../../../../Shared/proofs/kit.bend as K
import ./terms.bend as Te

def Is() -> Data:
  List<&2, Em.Instr>

# the instructions of Emit
def Code.has(xs: List<&2, Em.Instr>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Em.Instr.ref{_, t, j, _}, rest}:
      Bool.or(Te.is_eq.def(t, j, s, k), Code.has(rest, s, k))
    case Con{Em.Instr.jump{f}, rest}:
      Bool.or(Fun.Fn.is(f, s, k), Code.has(rest, s, k))
    case Con{Em.Instr.loop{a}, rest}:
      Bool.or(Code.has(a, s, k), Code.has(rest, s, k))
    case Con{Em.Instr.if{a, b}, rest}:
      Bool.or(Code.has(a, s, k), Bool.or(Code.has(b, s, k), Code.has(rest, s, k)))
    case Con{_, rest}:
      Code.has(rest, s, k)

def Has(-xs: List<&2, Em.Instr>, -s: Nt.Side, -k: Fun.Name()) -> Data:
  K.Yes(Code.has(xs, s, k))

# Facts about Wasm: what a code may cost
# ======================================
#
# Cost(xs, z) is a bound for the steps of a run from the start of the code xs to its end,
# when each call in it takes at most z steps.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ./code.bend as C

def Cost(xs: List<&2, C.As>, +z: Nat) -> Nat:
  match xs:
    case Nil{}:
      # the end of a block or of a function
      1n
    case Con{C.As.call{_}, rest}:
      1n+Nat.add(z, Cost(rest, z))
    case Con{C.As.tail{_, _}, rest}:
      1n+Nat.add(z, Cost(rest, z))
    case Con{C.As.goto{_}, rest}:
      1n+Nat.add(z, Cost(rest, z))
    case Con{C.As.if{a, b}, rest}:
      1n+Nat.add(Cost(a, z), Nat.add(Cost(b, z), Cost(rest, z)))
    case Con{C.As.when{a}, rest}:
      1n+Nat.add(Cost(a, z), Cost(rest, z))
    case Con{C.As.loop{a}, rest}:
      1n+Nat.add(Cost(a, z), Cost(rest, z))
    case Con{C.As.br{_}, rest}:
      1n+Nat.add(z, Cost(rest, z))
    case Con{C.As.flo{_, _}, rest}:
      18n+Cost(rest, z)
    case Con{_, rest}:
      1n+Cost(rest, z)

def add.r(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  %K.add.comm(b, a) : {Nat.is_le(b, _) == True{} : Bool}
  K.le.add(b, a)

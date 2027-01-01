# Link: the labels of a code
# ==========================
#
# Knows(xs, n): the program of the numbers n uses each label that the code xs names.

import Base
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ./nums.bend as Nu

def Knows(xs: List<&2, Em.Instr>, +n: Nu.Nums) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Em.Instr.ctor{+k, _, _}, rest}:
      K.P2(Nu.Used(n, k), Knows(rest, n))
    case Con{Em.Instr.kind{+k}, rest}:
      K.P2(Nu.Used(n, k), Knows(rest, n))
    case Con{Em.Instr.lab{+k}, rest}:
      K.P2(Nu.Used(n, k), Knows(rest, n))
    case Con{Em.Instr.if{a, b}, rest}:
      K.P2(Knows(a, n), K.P2(Knows(b, n), Knows(rest, n)))
    case Con{Em.Instr.when{a}, rest}:
      K.P2(Knows(a, n), Knows(rest, n))
    case Con{Em.Instr.loop{a}, rest}:
      K.P2(Knows(a, n), Knows(rest, n))
    case Con{_, rest}:
      Knows(rest, n)

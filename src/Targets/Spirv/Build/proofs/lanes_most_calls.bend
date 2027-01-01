# X2: how many turns a call of the program takes at most, as one number
# =====================================================================
#
# Most of ./lanes_most_turns.bend, for a number of words t that no buffer exceeds. t and its proof are a variable (h), which is Tn.big() in the laws: that number is far too long to be written out, and the solver does write it out when it is asked whether two closed terms with it are the same.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_most_turns.bend as Tn

def Big() -> Data:
  Hp.Ex(Nat, t => Tn.Big(t))

def Words.of(h: Big()) -> Nat:
  match h:
    case (+t, _):
      t

def Calls(+h: Big()) -> Nat:
  Tn.Most(Words.of(h))

# FACT: it is a bound, as Bounds of ./lanes_lane.bend wants it
def bounds(+h: Big()) -> Hp.Ex(Nat, t => Gc.And(Tn.Big(t), {Calls(h) == Tn.Most(t) : Nat})):
  match h:
    case (+t, +b):
      (t, (b, {==}))

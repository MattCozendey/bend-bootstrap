# selection: the bytes of the input
# =================================
#
# Rt.input reads them from the last to the first, so its list has them in order.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_ops.bend as O
import ./sim_spec.bend as Ss

# Lists
# -----

# the bytes rs from the last to the first, and then the bytes xs
def Back(rs: List<&2, Word(8n)>, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match rs:
    case Nil{}:
      xs
    case Con{x, rest}:
      Back(rest, Con{x, xs})

def len(xs: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), xs)

def at(xs: List<&2, Word(8n)>, i: Nat) -> Maybe<&2, Word(8n)>:
  List.get(&2, Word(8n), xs, i)

def back.back(xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>) -> {Back(Back(xs, ys), zs) == Back(ys, List.append(&2, Word(8n), xs, zs)) : List<&2, Word(8n)>}:
  ?TODO

def back.len(rs: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>) -> {len(Back(rs, xs)) == Nat.add(len(rs), len(xs)) : Nat}:
  ?TODO

# past the bytes rs come the bytes xs
def back.at(rs: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +i: Nat) -> {at(Back(rs, xs), Nat.add(len(rs), i)) == at(xs, i) : Maybe<&2, Word(8n)>}:
  ?TODO

# the first k bytes
def Take(k: Nat, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match k xs:
    case 1n+p Con{x, rest}:
      Con{x, Take(p, rest)}
    case _ _:
      Nil{}

def take.at(k: Nat, xs: List<&2, Word(8n)>, i: Nat, lt: Gc.Lt(i, k)) -> {at(Take(k, xs), i) == at(xs, i) : Maybe<&2, Word(8n)>}:
  ?TODO

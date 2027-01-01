# The engine: the numbers of a home
# =================================
#
# The key of the function u in the numbers of a home is u in 32 bits. So for any u, however large, there is a small one
# with the same key.

import Base
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/nat.bend as T
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/nums.bend as Nu

def Key(u: Nat) -> U32:
  U32.from_nat(u)

# the small number with the key of u
def Low(u: Nat) -> Nat:
  U32.to_nat(Key(u))

def low.fits(+u: Nat) -> {N.fits(Nu.n32(), Low(u)) == True{} : Bool}:
  T.to.fits(Key(u))

# FACT
def low.key(+u: Nat) -> {Key(Low(u)) == Key(u) : U32}:
  T.from.to(Key(u))

# FACT: two homes with the same numbers for all small u have the same ones for each u
def agree(+f: Tr.Tree<U32>, +g: Tr.Tree<U32>, +u: Nat, h: @+w: Nat -> {N.fits(Nu.n32(), w) == True{} : Bool} -> {Ob.Fns.at(f, w) == Ob.Fns.at(g, w) : U32}) -> {Ob.Fns.at(f, u) == Ob.Fns.at(g, u) : U32}:
  %low.key(u) : {Tr.Tree.at(~U32, ~0, f, _) == Tr.Tree.at(~U32, ~0, g, _) : U32}
  h(Low(u), low.fits(u))

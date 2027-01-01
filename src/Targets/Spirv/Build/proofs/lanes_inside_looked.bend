# The frame that a lane watches, by the walk of its task
# ======================================================
#
# What the state has to say besides (handover/gaps/SITE.txt): the variable Watch of a lane that works is the low half of the last frame that its task watches, as it was when the walk began. A collection at work moves these words, but not
# the variable, and behind it a new walk begins (N.Back)

import Base
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_now.bend as N
import ./lanes_state.bend as S

# lo is the low half of the last one of n frames and of the forks ys that the lane noted since the call. u: the slice at the call
def Low(ys: N.Halfs(), n: Nat, +s: S.Space, +u: Mm.Buffers, +lo: U32) -> Data:
  match ys n:
    case Con{N.Half{+a, _}, Nil{}} _:
      {lo == a : U32}
    case Con{_, rest} +n:
      Low(rest, n, s, u, lo)
    case Nil{} 0n:
      {lo == 4294967295 : U32}
    case Nil{} 1n+p:
      {Me.Read(u, 1, Ls.At(S.Space.watch(s, p))) == Some{lo} : Maybe<&2, U32>}

# N.Far with the lane whose variable it is: k is this lane, lo its variable, and far the number of the first lane
type Far is Data:
  Far.seen{k: Nat, lo: U32, far: N.Far}
  Far.only{far: N.Far}

def Looked.at(b: Bool, +n: Nat, +ys: N.Halfs(), +s: S.Space, +u: Mm.Buffers, +lo: U32) -> Data:
  match b:
    case True{}:
      Low(ys, n, s, u, lo)
    case False{}:
      Unit

# the clause for N.Lane.goes.far, beside N.Asked
def Looked(i: Maybe<&2, Far>, l: Nat, +n: Nat, +ys: N.Halfs(), +s: S.Space, +u: Mm.Buffers) -> Data:
  match i l:
    case Some{Far.seen{+k, +lo, _}} +l:
      Looked.at(Nat.is_eq(k, l), n, ys, s, u, lo)
    case _ _:
      Unit

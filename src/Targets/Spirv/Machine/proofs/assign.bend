import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr

# Who gets which offer
# ====================
#
# xs: the word that each lane shows on its board, from lane 0 on, and 0 for a lane that does not count. The bit 0 says that the lane is free, and the
# bits 2 to 4 how many offers it has. The offers in the order of the lanes go to the free lanes in their order: the free lane with r free ones
# before it takes the offer with r ones before it. No lane is asked and none answers: all find this from the same words.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Word.bit(n: Nat, k: Nat, w: Word(n)) -> Bool:
  match n k w:
    case 0n _ WNil{}:
      False{}
    case 1n+p 0n WCon{b, _}:
      b
    case 1n+p 1n+q WCon{_, t}:
      Word.bit(p, q, t)

def Bit(k: Nat, w: U32) -> Bool:
  match w:
    case U32{x}:
      Word.bit(32n, k, x)

def One(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

def Free(w: U32) -> Bool:
  Bit(0n, w)

# how many offers the lane has
def Open(+w: U32) -> Nat:
  Nat.add(One(Bit(2n, w)), Nat.add(Nat.double(One(Bit(3n, w))), Nat.double(Nat.double(One(Bit(4n, w))))))

def Frees(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      Nat.add(One(Free(x)), Frees(rest))

def Opens(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      Nat.add(Open(x), Opens(rest))

# the first l of them
def First(l: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match l xs:
    case 0n _:
      Nil{}
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{x, rest}:
      Con{x, First(p, rest)}

# the lane l takes the offer k of the lane j
def Takes(+xs: List<&2, U32>, +l: Nat, +j: Nat, +k: Nat) -> Data:
  K.P2(Yes(Free(Gr.Nth(l, xs))), K.P2({Nat.add(Opens(First(j, xs)), k) == Frees(First(l, xs)) : Nat}, Yes(Nat.is_lt(k, Open(Gr.Nth(j, xs))))))

# how many of its offers the lane j gives: the first ones of them
def Gives(+xs: List<&2, U32>, +j: Nat) -> Nat:
  Nat.min(Open(Gr.Nth(j, xs)), Nat.sub(Frees(xs), Opens(First(j, xs))))

# What is to be proven of it
# --------------------------

# an offer goes to one lane at most
def One.lane() -> Type:
  @+xs: List<&2, U32> -> @+l: Nat -> @+m: Nat -> @+j: Nat -> @+k: Nat -> Takes(xs, l, j, k) -> Takes(xs, m, j, k) -> {l == m : Nat}

# and a lane takes one at most
def One.offer() -> Type:
  @+xs: List<&2, U32> -> @+l: Nat -> @+i: Nat -> @+h: Nat -> @+j: Nat -> @+k: Nat -> Takes(xs, l, i, h) -> Takes(xs, l, j, k) -> K.P2({i == j : Nat}, {h == k : Nat})

# who gives knows it: an offer that a lane takes is one that the other lane gives, and the other way round
def Taken.given() -> Type:
  @+xs: List<&2, U32> -> @+l: Nat -> @+j: Nat -> @+k: Nat -> Takes(xs, l, j, k) -> Yes(Nat.is_lt(k, Gives(xs, j)))

def Given.taken() -> Type:
  @+xs: List<&2, U32> -> @+j: Nat -> @+k: Nat -> Yes(Nat.is_lt(k, Gives(xs, j))) -> Sigma<Nat, l => Takes(xs, l, j, k)>

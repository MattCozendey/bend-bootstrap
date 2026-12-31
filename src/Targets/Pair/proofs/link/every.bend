# A property of each number, as Data
# ==================================
#
# A function from each number to a proof can be used once. Here it is a table of all 2^32 proofs, which nobody ever
# computes. So it can be used as often as one likes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu

def Bits() -> Data:
  List<&2, Bool>

# the number with these bits, the lowest one first
def of(n: Nat, bs: Bits()) -> Word(n):
  match n bs:
    case 0n _:
      WNil{}
    case 1n+m Nil{}:
      WCon{False{}, of(m, Nil{})}
    case 1n+m Con{b, rest}:
      WCon{b, of(m, rest)}

def onto(n: Nat, xs: Bits(), bs: Bits()) -> Bits():
  match n xs:
    case 0n _:
      bs
    case 1n+m Nil{}:
      onto(m, Nil{}, Con{False{}, bs})
    case 1n+m Con{x, rest}:
      onto(m, rest, Con{x, bs})

# bs: the higher bits, that are chosen
def All(n: Nat, -P: U32 -> Data, +bs: Bits()) -> Data:
  match n:
    case 0n:
      K.P2(P(U32{of(Nu.n32(), bs)}), Unit)
    case 1n+(+m):
      K.P2(All(m, P, Con{False{}, bs}), All(m, P, Con{True{}, bs}))

# A type of its own, so that two of them are compared by their properties. Without it a checker looks at all 2^32 proofs
type Table<-P: U32 -> Data> is Data:
  Table{all: All(Nu.n32(), P, Nil{})}

def Every(-P: U32 -> Data) -> Data:
  Table<P>

def all.out(n: Nat, -P: U32 -> Data, xs: Bits(), +bs: Bits(), h: All(n, P, bs)) -> P(U32{of(Nu.n32(), onto(n, xs, bs))}):
  match n xs h:
    case 0n _ Tuple{x, _}:
      x
    case 1n+(+m) Nil{} Tuple{x, _}:
      all.out(m, P, Nil{}, Con{False{}, bs}, x)
    case 1n+(+m) Con{False{}, rest} Tuple{x, _}:
      all.out(m, P, rest, Con{False{}, bs}, x)
    case 1n+(+m) Con{True{}, rest} Tuple{_, y}:
      all.out(m, P, rest, Con{True{}, bs}, y)

# the property of one number
def out(-P: U32 -> Data, h: Every(P), k: U32) -> P(k):
  match h k:
    case Table{+h} U32{WCon{+h0, WCon{+h1, WCon{+h2, WCon{+h3, WCon{+h4, WCon{+h5, WCon{+h6, WCon{+h7, WCon{+h8, WCon{+h9, WCon{+h10, WCon{+h11, WCon{+h12, WCon{+h13, WCon{+h14, WCon{+h15, WCon{+h16, WCon{+h17, WCon{+h18, WCon{+h19, WCon{+h20, WCon{+h21, WCon{+h22, WCon{+h23, WCon{+h24, WCon{+h25, WCon{+h26, WCon{+h27, WCon{+h28, WCon{+h29, WCon{+h30, WCon{+h31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      all.out(Nu.n32(), P, [h31, h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0], Nil{}, h)

# c: all that the proof f needs, and h: what it knows of it
def all.in(~C: Data, ~H: C -> Data, ~P: C -> U32 -> Data, ~f: @+c: C -> @+h: H(c) -> @+k: U32 -> P(c)(k), n: Nat, +c: C, +h: H(c), +bs: Bits()) -> All(n, P(c), bs):
  match n:
    case 0n:
      Tuple{f(c)(h)(U32{of(Nu.n32(), bs)}), Unit{}}
    case 1n+(+m):
      Tuple{all.in(~C, ~H, ~P, ~f, m, c, h, Con{False{}, bs}), all.in(~C, ~H, ~P, ~f, m, c, h, Con{True{}, bs})}

def in(~C: Data, ~H: C -> Data, ~P: C -> U32 -> Data, ~f: @+c: C -> @+h: H(c) -> @+k: U32 -> P(c)(k), +c: C, +h: H(c)) -> Every(P(c)):
  Table{all.in(~C, ~H, ~P, ~f, Nu.n32(), c, h, Nil{})}

# A use with real arguments
def real.at(+c: U32, +h: Unit, +k: U32) -> {U32.is_eq(c, k) == U32.is_eq(c, k) : Bool}:
  {==}

def real(+c: U32, +j: U32) -> {U32.is_eq(c, j) == U32.is_eq(c, j) : Bool}:
  out(k => {U32.is_eq(c, k) == U32.is_eq(c, k) : Bool}, in(~U32, ~c => Unit, ~c => k => {U32.is_eq(c, k) == U32.is_eq(c, k) : Bool}, ~real.at, c, Unit{}), j)

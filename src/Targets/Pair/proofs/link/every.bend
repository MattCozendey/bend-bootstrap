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

# A type of its own, so that two of them are compared by their properties. Without it a checker looks at all 2^32
# proofs. n is 32, but a variable where a table is made and opened, since the same P can be written in two ways there
type Table<-n: Nat, -P: U32 -> Data> is Data:
  Table{all: All(n, P, Nil{})}

def Every(-P: U32 -> Data) -> Data:
  Table<Nu.n32(), P>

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

# The bits of a word, the highest one first and then r; and the lowest one first and then bs
def high(n: Nat, w: Word(n), r: Bits()) -> Bits():
  match n w:
    case 0n _:
      r
    case 1n+m WCon{b, rest}:
      high(m, rest, Con{b, r})

def low(n: Nat, w: Word(n), bs: Bits()) -> Bits():
  match n w:
    case 0n _:
      bs
    case 1n+m WCon{b, rest}:
      Con{b, low(m, rest, bs)}

def onto.high(n: Nat, w: Word(n), +k: Nat, +r: Bits(), +bs: Bits()) -> {onto(Nat.add(n, k), high(n, w, r), bs) == onto(k, r, low(n, w, bs)) : Bits()}:
  match n w:
    case 0n _:
      {==}
    case 1n+(+m) WCon{+b, +rest}:
      %K.add.succ(m, k) : {onto(_, high(m, rest, Con{b, r}), bs) == onto(k, r, Con{b, low(m, rest, bs)}) : Bits()}
      onto.high(m, rest, 1n+k, Con{b, r}, bs)

def of.low(n: Nat, w: Word(n)) -> {of(n, low(n, w, Nil{})) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+m) WCon{+b, +rest}:
      Equal.cong(Word(m), Word(1n+m), x => WCon{b, x}, of(m, low(m, rest, Nil{})), rest, of.low(m, rest))

def of.high(+n: Nat, +w: Word(n)) -> {of(n, onto(n, high(n, w, Nil{}), Nil{})) == w : Word(n)}:
  %of.low(n, w) : {of(n, onto(n, high(n, w, Nil{}), Nil{})) == _ : Word(n)}
  Equal.cong(Bits(), Word(n), x => of(n, x), onto(n, high(n, w, Nil{}), Nil{}), low(n, w, Nil{}),
    (%K.add.zero(n) : {onto(_, high(n, w, Nil{}), Nil{}) == low(n, w, Nil{}) : Bits()}; onto.high(n, w, 0n, Nil{}, Nil{})))

def table.out(+n: Nat, -P: U32 -> Data, t: Table<n, P>, +xs: Bits()) -> P(U32{of(Nu.n32(), onto(n, xs, Nil{}))}):
  match t:
    case Table{h}:
      all.out(n, P, xs, Nil{}, h)

# the property of one number. The bits are taken one by one: a checker writes out a pattern of 32 bits again in each of its types
def out(-P: U32 -> Data, h: Every(P), k: U32) -> P(k):
  match k:
    case U32{+w}:
      %of.high(Nu.n32(), w) : P(U32{_})
      table.out(Nu.n32(), P, h, high(Nu.n32(), w, Nil{}))

# c: all that the proof f needs, and h: what it knows of it
def all.in(~C: Data, ~H: C -> Data, ~P: C -> U32 -> Data, ~f: @+c: C -> @+h: H(c) -> @+k: U32 -> P(c)(k), n: Nat, +c: C, +h: H(c), +bs: Bits()) -> All(n, P(c), bs):
  match n:
    case 0n:
      Tuple{f(c)(h)(U32{of(Nu.n32(), bs)}), Unit{}}
    case 1n+(+m):
      Tuple{all.in(~C, ~H, ~P, ~f, m, c, h, Con{False{}, bs}), all.in(~C, ~H, ~P, ~f, m, c, h, Con{True{}, bs})}

def table.in(~C: Data, ~H: C -> Data, ~P: C -> U32 -> Data, ~f: @+c: C -> @+h: H(c) -> @+k: U32 -> P(c)(k), +n: Nat, +c: C, +h: H(c)) -> Table<n, P(c)>:
  Table{all.in(~C, ~H, ~P, ~f, n, c, h, Nil{})}

def in(~C: Data, ~H: C -> Data, ~P: C -> U32 -> Data, ~f: @+c: C -> @+h: H(c) -> @+k: U32 -> P(c)(k), +c: C, +h: H(c)) -> Every(P(c)):
  table.in(~C, ~H, ~P, ~f, Nu.n32(), c, h)

# A use with real arguments
def real.at(+c: U32, +h: Unit, +k: U32) -> {U32.is_eq(c, k) == U32.is_eq(c, k) : Bool}:
  {==}

def real(+c: U32, +j: U32) -> {U32.is_eq(c, j) == U32.is_eq(c, j) : Bool}:
  out(k => {U32.is_eq(c, k) == U32.is_eq(c, k) : Bool}, in(~U32, ~c => Unit, ~c => k => {U32.is_eq(c, k) == U32.is_eq(c, k) : Bool}, ~real.at, c, Unit{}), j)

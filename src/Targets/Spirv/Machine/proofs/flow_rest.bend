import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ./together.bend as T
import ./control.bend as C
import ./control_own.bend as Co
import ./control_sites.bend as Cs
import ./flow_places.bend as Pl

# The three kinds of words of control that ./flow.bend leaves open
# ================================================================
#
# The board of another lane, the count of a lane behind the slices, and the parity of the lanes that are not there. Each is in the zones when the lane number, or the number of lanes, is
# right. The machine works these numbers out, so a proof that has them uses the laws here.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Bit(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

# Boards
# ------

# the word i of the board in the bank b, among the links
def Board(+b: Bool, +i: Nat) -> Nat:
  Nat.add(109n, Nat.add(Nat.mul(5n, Bit(b)), i))

def board.like(k: Nat, b: Bool, i: Nat, h: Yes(Nat.is_lt(i, 5n))) -> Yes(Pl.Unowned(Pl.Like(k), b, Board(b, i))):
  match k b i:
    case 0n False{} 0n:
      {==}
    case 0n False{} 1n:
      {==}
    case 0n False{} 2n:
      {==}
    case 0n False{} 3n:
      {==}
    case 0n False{} 4n:
      {==}
    case 0n False{} 5n++r:
      K.lt.zero(Yes(Pl.Unowned(Pl.Like(0n), False{}, Board(False{}, 5n+r))), r, h)
    case 0n True{} 0n:
      {==}
    case 0n True{} 1n:
      {==}
    case 0n True{} 2n:
      {==}
    case 0n True{} 3n:
      {==}
    case 0n True{} 4n:
      {==}
    case 0n True{} 5n++r:
      K.lt.zero(Yes(Pl.Unowned(Pl.Like(0n), True{}, Board(True{}, 5n+r))), r, h)
    case 1n+p False{} 0n:
      {==}
    case 1n+p False{} 1n:
      {==}
    case 1n+p False{} 2n:
      {==}
    case 1n+p False{} 3n:
      {==}
    case 1n+p False{} 4n:
      {==}
    case 1n++p False{} 5n++r:
      K.lt.zero(Yes(Pl.Unowned(Pl.Like(1n+p), False{}, Board(False{}, 5n+r))), r, h)
    case 1n+p True{} 0n:
      {==}
    case 1n+p True{} 1n:
      {==}
    case 1n+p True{} 2n:
      {==}
    case 1n+p True{} 3n:
      {==}
    case 1n+p True{} 4n:
      {==}
    case 1n++p True{} 5n++r:
      K.lt.zero(Yes(Pl.Unowned(Pl.Like(1n+p), True{}, Board(True{}, 5n+r))), r, h)

# LAW: nobody writes the board of the lane m in the bank that the dispatch reads
def board(+m: Nat, +b: Bool, +w: U32, +i: Nat, +h: Yes(Nat.is_lt(i, 5n))) -> Co.Has(C.Links(m, b, w), Board(b, i), 0n):
  Pl.unowned(m, b, w, Board(b, i), board.like(m, b, i, h))

# Counts
# ------

def slices.len(k: Nat, +l: Nat, +two: Nat, +b: Bool, +w: U32) -> {C.Len(C.Slices(k, l, two, b, w)) == Nat.mul(k, C.Size(two)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, C.Len(C.And(C.Slice(l, two, b, w), C.Slices(p, 1n+l, two, b, w))), Nat.add(C.Len(C.Slice(l, two, b, w)), C.Len(C.Slices(p, 1n+l, two, b, w))), Nat.add(C.Size(two), Nat.mul(p, C.Size(two))),
        Co.and.len(C.Slice(l, two, b, w), C.Slices(p, 1n+l, two, b, w)),
        K.cong2(Nat, Nat, Nat, x => y => Nat.add(x, y), C.Len(C.Slice(l, two, b, w)), C.Size(two), C.Len(C.Slices(p, 1n+l, two, b, w)), Nat.mul(p, C.Size(two)), Co.slice.len(l, two, b, w), slices.len(p, 1n+l, two, b, w)))

def counts(k: Nat, +l: Nat, i: Nat, h: Yes(Nat.is_lt(i, k))) -> Co.Has(C.Counts(k, l), i, 1n+Nat.add(i, l)):
  match k i:
    case 0n +i:
      K.lt.zero(Co.Has(Nil{}, i, 1n+Nat.add(i, l)), i, h)
    case 1n+p 0n:
      {==}
    case 1n++p 1n++j:
      %Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, K.lt.none(j)) : {Bool.pick(Maybe<&2, Nat>, _, Some{1n+l}, C.Who(C.Counts(p, 1n+l), Nat.sub(j, 0n))) == Some{2n+Nat.add(j, l)} : Maybe<&2, Nat>}
      %Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : {C.Who(C.Counts(p, 1n+l), _) == Some{2n+Nat.add(j, l)} : Maybe<&2, Nat>}
      %K.add.succ(j, l) : {C.Who(C.Counts(p, 1n+l), j) == Some{1n+_} : Maybe<&2, Nat>}
      counts(p, 1n+l, j, h)

# LAW: the word l behind the slices is of the lane l
def count(+l: Nat, +two: Nat, +b: Bool, +w: U32, +h: Yes(Nat.is_lt(l, 64n))) -> Co.Has(C.Control(two, b, w), Nat.add(Nat.mul(64n, C.Size(two)), l), 1n+l):
  +ss = C.Slices(64n, 0n, two, b, w)
  %slices.len(64n, 0n, two, b, w) : Co.Has(C.Control(two, b, w), Nat.add(_, l), 1n+l)
  %Equal.sym(Maybe<&2, Nat>, C.Who(C.Control(two, b, w), Nat.add(C.Len(ss), l)), C.Who(C.Counts(64n, 0n), l), C.behind(ss, C.Counts(64n, 0n), l)) : {_ == Some{1n+l} : Maybe<&2, Nat>}
  %K.add.zero(l) : Co.Has(C.Counts(64n, 0n), l, 1n+_)
  counts(64n, 0n, l, h)

def count.zoned(+l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.mul(64n, C.Size(two)), l) : Nat}, +h: Yes(Nat.is_lt(l, 64n))) -> Cs.Zoned(l, two, b, w, T.Touch{v, 0, j}):
  C.word(C.Control(two, b, w), 0, 0n, Nat.add(Nat.mul(64n, C.Size(two)), l), l, v, j, e, Co.may(C.Who(C.Control(two, b, w), Nat.add(Nat.mul(64n, C.Size(two)), l)), l, v, count(l, two, b, w, h)))

# Parities
# --------

# LAW: the parity of the lanes from 2^c on is read by all when there are such lanes, and else it is of the first lane
def parity(b: Bool, c: Nat, +w: U32, +h: Yes(Nat.is_lt(c, 6n))) -> Co.Has(C.Links(0n, b, w), Nat.add(90n, c), Bool.pick(Nat, U32.is_lt(U32.shln(1, c), w), 0n, 1n)):
  match b c:
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n++r:
      K.lt.zero(Co.Has(C.Links(0n, False{}, w), Nat.add(90n, 6n+r), Bool.pick(Nat, U32.is_lt(U32.shln(1, 6n+r), w), 0n, 1n)), r, h)
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n++r:
      K.lt.zero(Co.Has(C.Links(0n, True{}, w), Nat.add(90n, 6n+r), Bool.pick(Nat, U32.is_lt(U32.shln(1, 6n+r), w), 0n, 1n)), r, h)

# LAW: nobody writes the word 1, which says what module the host runs next. A write that ./flow.bend knows is in the zones of its lane, so it is another word; the open ones have a place that a variable says
def module(+two: Nat, +b: Bool, +w: U32) -> Co.Has(C.Control(two, b, w), 1n, 0n):
  {==}

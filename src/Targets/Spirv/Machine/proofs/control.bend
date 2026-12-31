import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/numop.bend as Np
import ./together.bend as T
import ./zones.bend as Zo
import ./deals.bend as D

# Who has each word of control in a dispatch of the lane machine
# ==============================================================
#
# A row lays runs of words end to end, so they are always apart. Control is one row: for each of the 64 lanes the words of one machine, then its 128 links, and behind the slices one
# count for each lane. The links have the banks: what a dispatch reads of all lanes nobody writes in it (../group.bend).

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# n words. who: as in a deal
type Part is Data:
  Part{n: Nat, who: Nat}

def Parts() -> Data:
  List<&2, Part>

def Len(ps: Parts()) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Part{n, _}, rest}:
      Nat.add(n, Len(rest))

# the runs of the buffer b from the word a on
def Row(ps: Parts(), +b: U32, +a: Nat) -> D.Deals():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Part{+n, +who}, +rest}:
      Con{D.Deal{b, a, n, who}, Row(rest, b, Nat.add(a, n))}

# who has the word j of a row
def Who(ps: Parts(), +j: Nat) -> Maybe<&2, Nat>:
  match ps:
    case Nil{}:
      None{}
    case Con{Part{+n, who}, rest}:
      Bool.pick(Maybe<&2, Nat>, Nat.is_lt(j, n), Some{who}, Who(rest, Nat.sub(j, n)))

# Control
# -------

# two banks of n words. b: whether this dispatch reads the second one
def Banks(b: Bool, +n: Nat, +who: Nat) -> Parts():
  match b:
    case False{}:
      [Part{n, 0n}, Part{n, who}]
    case True{}:
      [Part{n, who}, Part{n, 0n}]

# the parity for the lanes from 2^c to 2^(c + 1) - 1: they read it, and the first lane counts for them when they are not there. w: how many lanes there are
def Away(k: Nat, +c: Nat, +w: U32) -> Parts():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Part{1n, Bool.pick(Nat, U32.is_lt(U32.shln(1, c), w), 0n, 1n)}, Away(p, 1n+c, w)}

def And(xs: Parts(), ys: Parts()) -> Parts():
  List.append(&2, Part, xs, ys)

# the links of the lane l
def Links(l: Nat, +b: Bool, w: U32) -> Parts():
  match l:
    case 0n:
      Con{Part{50n, 1n}, And(Banks(b, 1n, 1n), And(Banks(b, 1n, 1n), Con{Part{28n, 1n}, And(Banks(b, 1n, 1n), Con{Part{6n, 1n}, And(Away(6n, 0n, w), Con{Part{11n, 1n}, And(Banks(b, 1n, 1n), And(Banks(b, 5n, 1n), [Part{9n, 1n}]))})})}))}
    case 1n++p:
      Con{Part{109n, 2n+p}, And(Banks(b, 5n, 2n+p), [Part{9n, 2n+p}])}

# the words 1 and 2 of the first lane
def Common(+j: Nat) -> Bool:
  Nat.is_eq(j, 1n) || Nat.is_eq(j, 2n)

# the words of one machine. The word 2 of the first lane has the turns, which all read. The word 1 says which module the host runs next: no lane writes it
def Regs(l: Nat, +two: Nat) -> Parts():
  match l:
    case 0n:
      [Part{1n, 1n}, Part{2n, 0n}, Part{Nat.add(125n, Nat.mul(32n, two)), 1n}]
    case 1n+p:
      [Part{Nat.add(128n, Nat.mul(32n, two)), 2n+p}]

def Slice(+l: Nat, +two: Nat, +b: Bool, +w: U32) -> Parts():
  And(Regs(l, two), Links(l, b, w))

def Slices(k: Nat, +l: Nat, +two: Nat, +b: Bool, +w: U32) -> Parts():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      And(Slice(l, two, b, w), Slices(p, 1n+l, two, b, w))

def Counts(k: Nat, +l: Nat) -> Parts():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Part{1n, 1n+l}, Counts(p, 1n+l)}

def Control(+two: Nat, +b: Bool, +w: U32) -> Parts():
  And(Slices(64n, 0n, two, b, w), Counts(64n, 0n))

# A row is apart
# --------------

def past(+b: U32, +a: Nat, +n: Nat, +who: Nat, ps: Parts(), +c: Nat, +h: Yes(Nat.is_le(Nat.add(a, n), c))) -> Yes(D.Deal.miss(D.Deal{b, a, n, who}, Row(ps, b, c))):
  match ps:
    case Nil{}:
      {==}
    case Con{Part{+k, +p}, +rest}:
      K.and.i(Zo.Zone.is_apart(Zo.Zone{True{}, b, a, n}, Zo.Zone{True{}, b, c, k}), D.Deal.miss(D.Deal{b, a, n, who}, Row(rest, b, Nat.add(c, k))),
        Bo.or.r(Bool.not(U32.is_eq(b, b)), Nat.is_le(Nat.add(a, n), c) || Nat.is_le(Nat.add(c, k), a), Bo.or.l(Nat.is_le(Nat.add(a, n), c), Nat.is_le(Nat.add(c, k), a), h)),
        past(b, a, n, who, rest, Nat.add(c, k), K.le.trans(Nat.add(a, n), c, Nat.add(c, k), h, K.le.add(c, k))))

# A ROW IS APART, whoever has its runs
def row(ps: Parts(), +b: U32, +a: Nat) -> Yes(D.Deals.fine(Row(ps, b, a))):
  match ps:
    case Nil{}:
      {==}
    case Con{Part{+n, +who}, +rest}:
      K.and.i(D.Deal.miss(D.Deal{b, a, n, who}, Row(rest, b, Nat.add(a, n))), D.Deals.fine(Row(rest, b, Nat.add(a, n))), past(b, a, n, who, rest, Nat.add(a, n), K.le.refl(Nat.add(a, n))), row(rest, b, Nat.add(a, n)))

# CONTROL IS APART for each size of the program, each bank, and each number of lanes
def control(+two: Nat, +b: Bool, +w: U32) -> Yes(D.Deals.fine(Row(Control(two, b, w), 0, 0n))):
  row(Control(two, b, w), 0, 0n)

# each slice has 256 + 32 * two words
def slice(b: Bool) -> K.P2({Len(Links(0n, b, 1)) == 128n : Nat}, {Len(Links(1n, b, 1)) == 128n : Nat}):
  match b:
    case False{}:
      ({==}, {==})
    case True{}:
      ({==}, {==})

# The words that ../group.bend reads of the first lane, and those that it writes in the other bank, with 4 lanes: 50 the epoch, 52 the pieces, 82 the width, 90 to 95 the parity,
# 107 the free lanes, 109 to 113 the board
def Asks(+ps: Parts(), js: List<&2, Nat>) -> List<&2, Maybe<&2, Nat>>:
  match js:
    case Nil{}:
      Nil{}
    case Con{j, rest}:
      Con{Who(ps, j), Asks(ps, rest)}

def reads() -> {Asks(Links(0n, False{}, 4), [50n, 51n, 52n, 53n, 82n, 83n, 90n, 91n, 92n, 95n, 107n, 108n, 109n, 113n, 114n, 118n]) ==
  [Some{0n}, Some{1n}, Some{0n}, Some{1n}, Some{0n}, Some{1n}, Some{0n}, Some{0n}, Some{1n}, Some{1n}, Some{0n}, Some{1n}, Some{0n}, Some{0n}, Some{1n}, Some{1n}] : List<&2, Maybe<&2, Nat>>}:
  {==}

# A word with an owner is in the zones of its owner
# -------------------------------------------------

def give(m: Bool, f: Bool, +d: D.Deal, +xs: Zo.Zones(), +t: T.Touch, +h: Yes(Zo.Zones.have(xs, t))) -> Yes(Zo.Zones.have(D.Give(m, f, d, xs), t)):
  match m f:
    case True{} _:
      Bo.or.r(Zo.Zone.has(D.Deal.zone(d, True{}), t), Zo.Zones.have(xs, t), h)
    case False{} True{}:
      Bo.or.r(Zo.Zone.has(D.Deal.zone(d, False{}), t), Zo.Zones.have(xs, t), h)
    case False{} False{}:
      h

# whether the lane l may do that to a word with this owner
def May(+who: Nat, +l: Nat, +w: Bool) -> Bool:
  Nat.is_eq(who, 1n+l) || (Nat.is_eq(who, 0n) && Bool.not(w))

def Maybe.may(m: Maybe<&2, Nat>, +l: Nat, +w: Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{who}:
      May(who, l, w)

def lt.both(a: Nat, +j: Nat, +n: Nat, h: Yes(Nat.is_lt(j, n))) -> Yes(Nat.is_lt(Nat.add(a, j), Nat.add(a, n))):
  match a:
    case 0n:
      h
    case 1n+p:
      lt.both(p, j, n, h)

def in(+b: U32, +a: Nat, +n: Nat, +j: Nat, +v: Bool, +w: Bool, +i: U32, e: {U32.to_nat(i) == Nat.add(a, j) : Nat}, +o: Yes(Bool.not(w) || v), +h: Yes(Nat.is_lt(j, n))) -> Yes(Zo.Zone.has(Zo.Zone{v, b, a, n}, T.Touch{w, b, i})):
  %Equal.sym(Nat, U32.to_nat(i), Nat.add(a, j), e) : Yes(U32.is_eq(b, b) && ((Bool.not(w) || v) && (Nat.is_le(a, _) && Nat.is_lt(_, Nat.add(a, n)))))
  K.and.i(U32.is_eq(b, b), (Bool.not(w) || v) && (Nat.is_le(a, Nat.add(a, j)) && Nat.is_lt(Nat.add(a, j), Nat.add(a, n))), Np.eq.same(b),
    K.and.i(Bool.not(w) || v, Nat.is_le(a, Nat.add(a, j)) && Nat.is_lt(Nat.add(a, j), Nat.add(a, n)), o, K.and.i(Nat.is_le(a, Nat.add(a, j)), Nat.is_lt(Nat.add(a, j), Nat.add(a, n)), K.le.add(a, j), lt.both(a, j, n, h))))

def hit(m: Bool, f: Bool, +b: U32, +a: Nat, +n: Nat, +who: Nat, +xs: Zo.Zones(), +j: Nat, +w: Bool, +i: U32, +e: {U32.to_nat(i) == Nat.add(a, j) : Nat}, +h: Yes(Nat.is_lt(j, n)), o: Yes(m || (f && Bool.not(w)))) ->
  Yes(Zo.Zones.have(D.Give(m, f, D.Deal{b, a, n, who}, xs), T.Touch{w, b, i})):
  match m f:
    case True{} _:
      Bo.or.l(Zo.Zone.has(Zo.Zone{True{}, b, a, n}, T.Touch{w, b, i}), Zo.Zones.have(xs, T.Touch{w, b, i}), in(b, a, n, j, True{}, w, i, e, Bo.or.r(Bool.not(w), True{}, {==}), h))
    case False{} True{}:
      Bo.or.l(Zo.Zone.has(Zo.Zone{False{}, b, a, n}, T.Touch{w, b, i}), Zo.Zones.have(xs, T.Touch{w, b, i}), in(b, a, n, j, False{}, w, i, e, Bo.or.l(Bool.not(w), False{}, o), h))
    case False{} False{}:
      K.ff(Yes(Zo.Zones.have(xs, T.Touch{w, b, i})), o)

def far(+a: Nat, +n: Nat, +j: Nat, +v: Nat, e: {v == Nat.add(a, j) : Nat}, h: {Nat.is_lt(j, n) == False{} : Bool}) -> {v == Nat.add(Nat.add(a, n), Nat.sub(j, n)) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, n), Nat.sub(j, n)), Nat.add(a, Nat.add(n, Nat.sub(j, n))), K.add.assoc(a, n, Nat.sub(j, n))) : {v == _ : Nat}
  %Equal.sym(Nat, Nat.add(n, Nat.sub(j, n)), j, K.le.sub(n, j, K.lt.not(j, n, h))) : {v == Nat.add(a, _) : Nat}
  e

def word.of(x: Bool, +j: Nat, +n: Nat, ex: {Nat.is_lt(j, n) == x : Bool}, +b: U32, +a: Nat, +who: Nat, +rest: Parts(), +l: Nat, +w: Bool, +i: U32, +e: {U32.to_nat(i) == Nat.add(a, j) : Nat},
  h: Yes(Maybe.may(Bool.pick(Maybe<&2, Nat>, x, Some{who}, Who(rest, Nat.sub(j, n))), l, w)),
  go: @r: {Nat.is_lt(j, n) == False{} : Bool} -> @g: Yes(Maybe.may(Who(rest, Nat.sub(j, n)), l, w)) -> Yes(Zo.Zones.have(D.Zones(l, Row(rest, b, Nat.add(a, n))), T.Touch{w, b, i}))) ->
  Yes(Zo.Zones.have(D.Give(Nat.is_eq(who, 1n+l), Nat.is_eq(who, 0n), D.Deal{b, a, n, who}, D.Zones(l, Row(rest, b, Nat.add(a, n)))), T.Touch{w, b, i})):
  match x:
    case True{}:
      hit(Nat.is_eq(who, 1n+l), Nat.is_eq(who, 0n), b, a, n, who, D.Zones(l, Row(rest, b, Nat.add(a, n))), j, w, i, e, ex, h)
    case False{}:
      give(Nat.is_eq(who, 1n+l), Nat.is_eq(who, 0n), D.Deal{b, a, n, who}, D.Zones(l, Row(rest, b, Nat.add(a, n))), T.Touch{w, b, i}, go(ex)(h))

# A WORD THAT THE ROW GIVES TO A LANE, or to nobody when the lane only reads it, is in the zones of the lane
def word(ps: Parts(), +b: U32, +a: Nat, +j: Nat, +l: Nat, +w: Bool, +i: U32, +e: {U32.to_nat(i) == Nat.add(a, j) : Nat}, +h: Yes(Maybe.may(Who(ps, j), l, w))) -> Yes(Zo.Zones.have(D.Zones(l, Row(ps, b, a)), T.Touch{w, b, i})):
  match ps:
    case Nil{}:
      K.ff(Yes(Zo.Zones.have(Nil{}, T.Touch{w, b, i})), h)
    case Con{Part{+n, +who}, +rest}:
      word.of(Nat.is_lt(j, n), j, n, {==}, b, a, who, rest, l, w, i, e, h, r => g => word(rest, b, Nat.add(a, n), Nat.sub(j, n), l, w, i, far(a, n, j, U32.to_nat(i), e, r), g))

# Words of the slices
# -------------------

def not.less(n: Nat, +j: Nat) -> {Nat.is_lt(Nat.add(n, j), n) == False{} : Bool}:
  match n:
    case 0n:
      K.lt.none(j)
    case 1n+p:
      not.less(p, j)

def within.of(x: Bool, +p: Nat, +who: Nat, +a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>, h: {Bool.pick(Maybe<&2, Nat>, x, Some{p}, a) == Some{who} : Maybe<&2, Nat>}, go: @g: {a == Some{who} : Maybe<&2, Nat>} -> {b == Some{who} : Maybe<&2, Nat>}) ->
  {Bool.pick(Maybe<&2, Nat>, x, Some{p}, b) == Some{who} : Maybe<&2, Nat>}:
  match x:
    case True{}:
      h
    case False{}:
      go(h)

# behind some runs
def behind(xs: Parts(), +ys: Parts(), +j: Nat) -> {Who(And(xs, ys), Nat.add(Len(xs), j)) == Who(ys, j) : Maybe<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Part{+n, +who}, +rest}:
      %Equal.sym(Nat, Nat.add(Nat.add(n, Len(rest)), j), Nat.add(n, Nat.add(Len(rest), j)), K.add.assoc(n, Len(rest), j)) : {Bool.pick(Maybe<&2, Nat>, Nat.is_lt(_, n), Some{who}, Who(And(rest, ys), Nat.sub(_, n))) == Who(ys, j) : Maybe<&2, Nat>}
      %Equal.sym(Bool, Nat.is_lt(Nat.add(n, Nat.add(Len(rest), j)), n), False{}, not.less(n, Nat.add(Len(rest), j))) : {Bool.pick(Maybe<&2, Nat>, _, Some{who}, Who(And(rest, ys), Nat.sub(Nat.add(n, Nat.add(Len(rest), j)), n))) == Who(ys, j) : Maybe<&2, Nat>}
      %Equal.sym(Nat, Nat.sub(Nat.add(n, Nat.add(Len(rest), j)), n), Nat.add(Len(rest), j), K.sub.add(n, Nat.add(Len(rest), j))) : {Who(And(rest, ys), _) == Who(ys, j) : Maybe<&2, Nat>}
      behind(rest, ys, j)

# in the runs in front
def within(xs: Parts(), +ys: Parts(), +j: Nat, +who: Nat, +h: {Who(xs, j) == Some{who} : Maybe<&2, Nat>}) -> {Who(And(xs, ys), j) == Some{who} : Maybe<&2, Nat>}:
  match xs:
    case Nil{}:
      K.none.some(Nat, {Who(ys, j) == Some{who} : Maybe<&2, Nat>}, who, h)
    case Con{Part{+n, +p}, +rest}:
      within.of(Nat.is_lt(j, n), p, who, Who(rest, Nat.sub(j, n)), Who(And(rest, ys), Nat.sub(j, n)), h, g => within(rest, ys, Nat.sub(j, n), who, g))

def Size(+two: Nat) -> Nat:
  Nat.add(256n, Nat.mul(32n, two))

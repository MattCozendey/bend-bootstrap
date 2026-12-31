import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./assign.bend as A
import ./board_text.bend as Bt
import ./banks_text.bend as T

# The banks are kept by a dispatch with any number of lanes
# =========================================================

# Parities
# --------

def bit.swap(a: Bool, b: Bool, c: Bool) -> K.P2({Bool.xor(Bool.xor(a, c), b) == Bool.xor(Bool.xor(a, b), c) : Bool}, {Bool.xor(a, Bool.xor(b, c)) == Bool.xor(Bool.xor(a, b), c) : Bool}):
  match a b c:
    case True{} True{} True{}:
      ({==}, {==})
    case True{} True{} False{}:
      ({==}, {==})
    case True{} False{} True{}:
      ({==}, {==})
    case True{} False{} False{}:
      ({==}, {==})
    case False{} True{} True{}:
      ({==}, {==})
    case False{} True{} False{}:
      ({==}, {==})
    case False{} False{} True{}:
      ({==}, {==})
    case False{} False{} False{}:
      ({==}, {==})

def word.swap(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.xor(n, Word.xor(n, a, c), b) == Word.xor(n, Word.xor(n, a, b), c) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +a} WCon{+y, +b} WCon{+z, +c}:
      Wd.con2.eq(p, Bool.xor(Bool.xor(x, z), y), Bool.xor(Bool.xor(x, y), z), Word.xor(p, Word.xor(p, a, c), b), Word.xor(p, Word.xor(p, a, b), c),
        K.p2.fst({Bool.xor(Bool.xor(x, z), y) == Bool.xor(Bool.xor(x, y), z) : Bool}, {Bool.xor(x, Bool.xor(y, z)) == Bool.xor(Bool.xor(x, y), z) : Bool}, bit.swap(x, y, z)), word.swap(p, a, b, c))

def word.assoc(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.xor(n, a, Word.xor(n, b, c)) == Word.xor(n, Word.xor(n, a, b), c) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +a} WCon{+y, +b} WCon{+z, +c}:
      Wd.con2.eq(p, Bool.xor(x, Bool.xor(y, z)), Bool.xor(Bool.xor(x, y), z), Word.xor(p, a, Word.xor(p, b, c)), Word.xor(p, Word.xor(p, a, b), c),
        K.p2.snd({Bool.xor(Bool.xor(x, z), y) == Bool.xor(Bool.xor(x, y), z) : Bool}, {Bool.xor(x, Bool.xor(y, z)) == Bool.xor(Bool.xor(x, y), z) : Bool}, bit.swap(x, y, z)), word.assoc(p, a, b, c))

def swap(x: U32, y: U32, z: U32) -> {U32.xor(U32.xor(x, z), y) == U32.xor(U32.xor(x, y), z) : U32}:
  match x y z:
    case U32{+a} U32{+b} U32{+c}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.xor(Nu.n32(), Word.xor(Nu.n32(), a, c), b), Word.xor(Nu.n32(), Word.xor(Nu.n32(), a, b), c), word.swap(Nu.n32(), a, b, c))

def assoc(x: U32, y: U32, z: U32) -> {U32.xor(x, U32.xor(y, z)) == U32.xor(U32.xor(x, y), z) : U32}:
  match x y z:
    case U32{+a} U32{+b} U32{+c}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.xor(Nu.n32(), a, Word.xor(Nu.n32(), b, c)), Word.xor(Nu.n32(), Word.xor(Nu.n32(), a, b), c), word.assoc(Nu.n32(), a, b, c))

def other(b: Bool) -> {U32.xor(Me.Bit(b), 1) == Me.Bit(Bool.not(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# one of the two parities turns, so the bank does
def turn.own(+x: U32, +y: U32, +b: Bool, +h: {U32.xor(x, y) == Me.Bit(b) : U32}) -> {U32.xor(U32.xor(x, 1), y) == Me.Bit(Bool.not(b)) : U32}:
  Equal.trans(U32, U32.xor(U32.xor(x, 1), y), U32.xor(U32.xor(x, y), 1), Me.Bit(Bool.not(b)), swap(x, y, 1), (%Equal.sym(U32, U32.xor(x, y), Me.Bit(b), h) : {U32.xor(_, 1) == Me.Bit(Bool.not(b)) : U32}; other(b)))

def turn.class(+x: U32, +y: U32, +b: Bool, +h: {U32.xor(x, y) == Me.Bit(b) : U32}) -> {U32.xor(x, U32.xor(y, 1)) == Me.Bit(Bool.not(b)) : U32}:
  Equal.trans(U32, U32.xor(x, U32.xor(y, 1)), U32.xor(U32.xor(x, y), 1), Me.Bit(Bool.not(b)), assoc(x, y, 1), (%Equal.sym(U32, U32.xor(x, y), Me.Bit(b), h) : {U32.xor(_, 1) == Me.Bit(Bool.not(b)) : U32}; other(b)))

# Exactly one of them turns
# -------------------------

def Both.same(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

# the lane l is in a dispatch of w lanes exactly when its class is not all away; and there are 6 classes
def Right(+w: Nat, +l: Nat) -> Bool:
  Both.same(Nat.is_le(w, T.Pow(T.Class(l))), Bool.not(Nat.is_lt(l, w))) && Nat.is_lt(T.Class(l), 6n)

# the lanes from 1 to k
def Rights(k: Nat, +w: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+(+p):
      Right(w, 1n+p) && Rights(p, w)

def rights(c: Nat, h: Li.Le(c, 6n)) -> {Rights(63n, T.Pow(c)) == True{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n+(+p):
      K.ff({Rights(63n, T.Pow(7n+p)) == True{} : Bool}, h)

def bool.same(a: Bool, b: Bool, h: {Both.same(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

# The words after the dispatch
# ----------------------------

def turned.yes(+m: Maybe<&2, U32>, +n: Maybe<&2, U32>, +x: U32, +h: {m == Some{x} : Maybe<&2, U32>}, t: {n == Maybe.map(&2, U32, U32, y => U32.xor(y, 1), m) : Maybe<&2, U32>}) -> {n == Some{U32.xor(x, 1)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, n, Maybe.map(&2, U32, U32, y => U32.xor(y, 1), m), Some{U32.xor(x, 1)}, t, (%Equal.sym(Maybe<&2, U32>, m, Some{x}, h) : {Maybe.map(&2, U32, U32, y => U32.xor(y, 1), _) == Some{U32.xor(x, 1)} : Maybe<&2, U32>}; {==}))

def lane.if(b: Bool, +p: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat, +e: {Nat.is_eq(l, p) == b : Bool}, a: T.Turned(Nat.is_lt(p, w), bs, cs, two, p, 48n), h: Li.Le(1n+l, 1n+p), next: Li.Le(1n+l, p) -> T.Turned(Nat.is_lt(l, w), bs, cs, two, l, 48n)) -> T.Turned(Nat.is_lt(l, w), bs, cs, two, l, 48n):
  match b:
    case True{}:
      %Equal.sym(Nat, l, p, K.eq.nat(l, p, e)) : T.Turned(Nat.is_lt(_, w), bs, cs, two, _, 48n)
      a
    case False{}:
      next(K.lt.le(l, p, K.lt.before(l, p, K.le.lt(l, 1n+p, h), e)))

def lane.at(k: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat, t: T.Lanes.turned(k, bs, cs, two, w), h: Li.Le(1n+l, k)) -> T.Turned(Nat.is_lt(l, w), bs, cs, two, l, 48n):
  match k t:
    case 0n _:
      K.ff(T.Turned(Nat.is_lt(l, w), bs, cs, two, l, 48n), h)
    case 1n+(+p) Tuple{a, +more}:
      lane.if(Nat.is_eq(l, p), p, l, bs, cs, two, w, {==}, a, h, g => lane.at(p, l, bs, cs, two, w, more, g))

def class.if(b: Bool, +p: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat, +e: {Nat.is_eq(l, p) == b : Bool}, a: T.Turned(Nat.is_le(w, T.Pow(p)), bs, cs, two, 0n, Nat.add(90n, p)), h: Li.Le(1n+l, 1n+p), next: Li.Le(1n+l, p) -> T.Turned(Nat.is_le(w, T.Pow(l)), bs, cs, two, 0n, Nat.add(90n, l))) -> T.Turned(Nat.is_le(w, T.Pow(l)), bs, cs, two, 0n, Nat.add(90n, l)):
  match b:
    case True{}:
      %Equal.sym(Nat, l, p, K.eq.nat(l, p, e)) : T.Turned(Nat.is_le(w, T.Pow(_)), bs, cs, two, 0n, Nat.add(90n, _))
      a
    case False{}:
      next(K.lt.le(l, p, K.lt.before(l, p, K.le.lt(l, 1n+p, h), e)))

def class.at(k: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat, t: T.Classes.turned(k, bs, cs, two, w), h: Li.Le(1n+l, k)) -> T.Turned(Nat.is_le(w, T.Pow(l)), bs, cs, two, 0n, Nat.add(90n, l)):
  match k t:
    case 0n _:
      K.ff(T.Turned(Nat.is_le(w, T.Pow(l)), bs, cs, two, 0n, Nat.add(90n, l)), h)
    case 1n+(+p) Tuple{a, +more}:
      class.if(Nat.is_eq(l, p), p, l, bs, cs, two, w, {==}, a, h, g => class.at(p, l, bs, cs, two, w, more, g))

# the lane l was there: its own parity turned
def kept.if(q: Bool, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: Bool, +x: U32, +y: U32, +sx: Bt.Slot.is(bs, two, l, 48n, x), +sy: Bt.Slot.is(bs, two, 0n, Nat.add(90n, T.Class(l)), y), +e: {U32.xor(x, y) == Me.Bit(b) : U32},
    tl: T.Turned(q, bs, cs, two, l, 48n), tc: T.Turned(Bool.not(q), bs, cs, two, 0n, Nat.add(90n, T.Class(l)))) -> T.Bank.of(cs, two, Bool.not(b), l):
  match q:
    case True{}:
      (U32.xor(x, 1), (y, (turned.yes(Bt.Slot(bs, two, l, 48n), Bt.Slot(cs, two, l, 48n), x, sx, tl),
        (Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, Nat.add(90n, T.Class(l))), Bt.Slot(bs, two, 0n, Nat.add(90n, T.Class(l))), Some{y}, tc, sy), turn.own(x, y, b, e)))))
    case False{}:
      (x, (U32.xor(y, 1), (Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, l, 48n), Bt.Slot(bs, two, l, 48n), Some{x}, tl, sx),
        (turned.yes(Bt.Slot(bs, two, 0n, Nat.add(90n, T.Class(l))), Bt.Slot(cs, two, 0n, Nat.add(90n, T.Class(l))), y, sy, tc), turn.class(x, y, b, e)))))

def kept.one(+l: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: Bool, +r: {Right(w, l) == True{} : Bool}, +hl: Li.Le(1n+l, 64n), +ls: T.Lanes.turned(64n, bs, cs, two, w), +ks: T.Classes.turned(6n, bs, cs, two, w), o: T.Bank.of(bs, two, b, l)) -> T.Bank.of(cs, two, Bool.not(b), l):
  match o:
    case (+x, (+y, (sx, (sy, e)))):
      +c = T.Class(l)
      +p = Both.same(Nat.is_le(w, T.Pow(c)), Bool.not(Nat.is_lt(l, w)))
      +n = bool.same(Nat.is_le(w, T.Pow(c)), Bool.not(Nat.is_lt(l, w)), K.and.l(p, Nat.is_lt(c, 6n), r))
      kept.if(Nat.is_lt(l, w), l, bs, cs, two, b, x, y, sx, sy, e, lane.at(64n, l, bs, cs, two, w, ls, hl), (%n : T.Turned(_, bs, cs, two, 0n, Nat.add(90n, c)); class.at(6n, c, bs, cs, two, w, ks, K.lt.le(c, 6n, K.and.r(p, Nat.is_lt(c, 6n), r)))))

def kept.all(k: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: Bool, +r: {Rights(k, w) == True{} : Bool}, +hk: Li.Le(1n+k, 64n), +ls: T.Lanes.turned(64n, bs, cs, two, w), +ks: T.Classes.turned(6n, bs, cs, two, w), o: T.Banks.of(k, bs, two, b)) -> T.Banks.of(k, cs, two, Bool.not(b)):
  match k o:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, more}:
      (kept.one(1n+p, w, bs, cs, two, b, K.and.l(Right(w, 1n+p), Rights(p, w), r), hk, ls, ks, a), kept.all(p, w, bs, cs, two, b, K.and.r(Right(w, 1n+p), Rights(p, w), r), K.le.trans(1n+p, 2n+p, 64n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hk), ls, ks, more))

def pow.twice(n: Nat, h: {Nat.is_lt(0n, n) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.double(n)) == True{} : Bool}:
  match n:
    case 0n:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+_:
      {==}

def one.lane(c: Nat) -> {Nat.is_lt(0n, T.Pow(c)) == True{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+(+p):
      pow.twice(T.Pow(p), one.lane(p))

def first.turned(+q: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: Bool, +e: {q == True{} : Bool}, +s: Bt.Slot.is(bs, two, 0n, 48n, Me.Bit(b)), t: T.Turned(q, bs, cs, two, 0n, 48n)) -> Bt.Slot.is(cs, two, 0n, 48n, Me.Bit(Bool.not(b))):
  %other(b) : Bt.Slot.is(cs, two, 0n, 48n, _)
  turned.yes(Bt.Slot(bs, two, 0n, 48n), Bt.Slot(cs, two, 0n, 48n), Me.Bit(b), s, (%e : T.Turned(_, bs, cs, two, 0n, 48n); t))

def kept.of(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +c: Nat, +b: Bool, +e: U32, +h: Li.Le(c, 6n), f: T.Banks.fine(bs, two, b), d: T.Dispatched(bs, cs, two, T.Pow(c), b, e)) -> T.Banks.fine(cs, two, Bool.not(b)):
  match f d:
    case Tuple{+s, os} Tuple{+ls, (+ks, _)}:
      (first.turned(Nat.is_lt(0n, T.Pow(c)), bs, cs, two, b, one.lane(c), s, lane.at(64n, 0n, bs, cs, two, T.Pow(c), ls, {==})), kept.all(63n, T.Pow(c), bs, cs, two, b, rights(c, h), {==}, ls, ks, os))

def kept() -> T.Banks.kept():
  +bs => +cs => +two => +c => +b => +e => h => f => d => kept.of(bs, cs, two, c, b, e, h, f, d)

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../Core/proofs/places.bend as P
import ../../Core/proofs/top_nums.bend as Tn
import ../reader.bend as J
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/word.bend as W

# The table of ../reader.bend
# ===========================
#
# The item that was put at a number is there, and each other number keeps its item.

# One step
# --------

def pick_with(w: Nat, -x: J.Table, t: J.Table) -> {J.Table.pick(w, J.Table.with(w, x, t)) == x : J.Table}:
  match w t:
    case 0n J.Table.none{}:
      {==}
    case 0n J.Table.leaf{_}:
      {==}
    case 0n J.Table.node{_, _, _, _}:
      {==}
    case 1n J.Table.none{}:
      {==}
    case 1n J.Table.leaf{_}:
      {==}
    case 1n J.Table.node{_, _, _, _}:
      {==}
    case 2n J.Table.none{}:
      {==}
    case 2n J.Table.leaf{_}:
      {==}
    case 2n J.Table.node{_, _, _, _}:
      {==}
    case 3n+_ J.Table.none{}:
      {==}
    case 3n+_ J.Table.leaf{_}:
      {==}
    case 3n+_ J.Table.node{_, _, _, _}:
      {==}

def pick_other(t: J.Table, w: Nat, v: Nat, -x: J.Table, lw: K.Yes(Nat.is_lt(w, 4n)), lv: K.Yes(Nat.is_lt(v, 4n)), ne: K.No(Nat.is_eq(w, v))) -> {J.Table.pick(v, J.Table.with(w, x, t)) == J.Table.pick(v, t) : J.Table}:
  match t w v:
    case _ 0n 0n:
      K.ff({J.Table.pick(0n, J.Table.with(0n, x, t)) == J.Table.pick(0n, t) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.none{} 0n 1n:
      {==}
    case _ 0n 2n:
      {==}
    case _ 0n 3n:
      {==}
    case _ 0n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(0n, x, t)) == J.Table.pick(4n+v, t) : J.Table}, v, lv)
    case _ 1n 0n:
      {==}
    case _ 1n 1n:
      K.ff({J.Table.pick(1n, J.Table.with(1n, x, t)) == J.Table.pick(1n, t) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case _ 1n 2n:
      {==}
    case _ 1n 3n:
      {==}
    case _ 1n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(1n, x, t)) == J.Table.pick(4n+v, t) : J.Table}, v, lv)
    case _ 2n 0n:
      {==}
    case _ 2n 1n:
      {==}
    case _ 2n 2n:
      K.ff({J.Table.pick(2n, J.Table.with(2n, x, t)) == J.Table.pick(2n, t) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case _ 2n 3n:
      {==}
    case _ 2n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(2n, x, t)) == J.Table.pick(4n+v, t) : J.Table}, v, lv)
    case _ 3n 0n:
      {==}
    case _ 3n 1n:
      {==}
    case _ 3n 2n:
      {==}
    case _ 3n 3n:
      K.ff({J.Table.pick(3n, J.Table.with(3n, x, t)) == J.Table.pick(3n, t) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case _ 3n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(3n, x, t)) == J.Table.pick(4n+v, t) : J.Table}, v, lv)
    case _ 4n+w v:
      K.lt.zero({J.Table.pick(v, J.Table.with(4n+w, x, t)) == J.Table.pick(v, t) : J.Table}, w, lw)
    case J.Table.leaf{_} 0n 1n:
      {==}
    case J.Table.node{_, _, _, _} 0n 1n:
      {==}
# The way of a number
# -------------------

# the two lowest bits
def Low(x: U32) -> Nat:
  match x:
    case U32{WCon{a, WCon{b, _}}}:
      Q.bit(a, Q.bit(b, 0n))

def low_bits(a: Bool, b: Bool) -> {Word.to_nat(32n, WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), Word.zero(30n)}}) == Q.bit(a, Q.bit(b, 0n)) : Nat}:
  match a b:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
def low_is(x: U32) -> {U32.to_nat(U32.and(x, 3)) == Low(x) : Nat}:
  match x:
    case U32{WCon{+a, WCon{+b, +r}}}:
      %Equal.sym(Word(30n), Word.and(30n, r, Word.zero(30n)), Word.zero(30n), W.and.zero(30n, r)) : {Word.to_nat(32n, WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), _}}) == Q.bit(a, Q.bit(b, 0n)) : Nat}
      low_bits(a, b)

def low_lt(x: U32) -> K.Yes(Nat.is_lt(Low(x), 4n)):
  match x:
    case U32{WCon{True{}, WCon{True{}, _}}}:
      {==}
    case U32{WCon{True{}, WCon{False{}, _}}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, _}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, _}}}:
      {==}

def way_lt(+m: Nat, +i: U32) -> K.Yes(Nat.is_lt(J.Table.way(m, i), 4n)):
  +x = U32.shrn(i, Nat.add(m, m))
  %Equal.sym(Nat, U32.to_nat(U32.and(x, 3)), Low(x), low_is(x)) : K.Yes(Nat.is_lt(_, 4n))
  low_lt(x)

# A number is its ways
# --------------------

def Unpad(n: Nat, w: Word(1n+n)) -> Word(n):
  match n w:
    case 0n _:
      WNil{}
    case 1n+p WCon{b, t}:
      WCon{b, Unpad(p, t)}

def unpad(n: Nat, w: Word(n)) -> {Unpad(n, Word.shr.pad(n, w)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      %unpad(p, t) : {WCon{b, Unpad(p, Word.shr.pad(p, t))} == WCon{b, _} : Word(1n+p)}
      {==}

# x without its two lowest bits, from two steps to the right
def Rest(x: U32) -> Word(30n):
  match x:
    case U32{w}:
      Unpad(30n, Unpad(31n, w))

def rest(-a: Bool, -b: Bool, +r: Word(30n)) -> {Rest(U32.shr(U32.shr(U32{WCon{a, WCon{b, r}}}))) == r : Word(30n)}:
  %Equal.sym(Word(31n), Unpad(31n, Word.shr.pad(31n, Word.shr.pad(30n, r))), Word.shr.pad(30n, r), unpad(31n, Word.shr.pad(30n, r))) : {Unpad(30n, _) == r : Word(30n)}
  unpad(30n, r)

def First(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n:
      True{}
    case 2n:
      False{}
    case _:
      True{}

def Second(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n:
      False{}
    case _:
      True{}

def first(a: Bool, b: Bool) -> {First(Q.bit(a, Q.bit(b, 0n))) == a : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
def second(a: Bool, b: Bool) -> {Second(Q.bit(a, Q.bit(b, 0n))) == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
def same_word(x: U32, y: U32, +e: {U32.shr(U32.shr(x)) == U32.shr(U32.shr(y)) : U32}, +l: {Low(x) == Low(y) : Nat}) -> {x == y : U32}:
  match x y:
    case U32{WCon{+a, WCon{+b, +r}}} U32{WCon{+c, WCon{+d, +s}}}:
      +m = Q.bit(a, Q.bit(b, 0n))
      +n = Q.bit(c, Q.bit(d, 0n))
      +u = U32.shr(U32.shr(x))
      +v = U32.shr(U32.shr(y))
      %K.across(Bool, a, First(m), First(n), c, first(a, b), (%l : {First(m) == First(_) : Bool}; {==}), first(c, d)) : {x == U32{WCon{_, WCon{d, s}}} : U32}
      %K.across(Bool, b, Second(m), Second(n), d, second(a, b), (%l : {Second(m) == Second(_) : Bool}; {==}), second(c, d)) : {x == U32{WCon{a, WCon{_, s}}} : U32}
      %K.across(Word(30n), r, Rest(u), Rest(v), s, rest(a, b, r), (%e : {Rest(u) == Rest(_) : Word(30n)}; {==}), rest(c, d, s)) : {x == U32{WCon{a, WCon{b, _}}} : U32}
      {==}

# i and j go the same way at each of the last n steps
def Same(n: Nat, +i: U32, +j: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++m:
      Bool.and(Nat.is_eq(J.Table.way(m, i), J.Table.way(m, j)), Same(m, i, j))

def same(n: Nat, +i: U32, +j: U32, top: {U32.shrn(i, Nat.add(n, n)) == U32.shrn(j, Nat.add(n, n)) : U32}, +s: K.Yes(Same(n, i, j))) -> {i == j : U32}:
  match n:
    case 0n:
      top
    case 1n++m:
      +x = U32.shrn(i, Nat.add(m, m))
      +y = U32.shrn(j, Nat.add(m, m))
      +we = K.eq.nat(J.Table.way(m, i), J.Table.way(m, j), K.and.l(Nat.is_eq(J.Table.way(m, i), J.Table.way(m, j)), Same(m, i, j), s))
      same(m, i, j,
        same_word(x, y, (%K.add.succ(m, m) : {U32.shr(U32.shrn(i, _)) == U32.shr(U32.shrn(j, _)) : U32}; top : {U32.shr(U32.shr(x)) == U32.shr(U32.shr(y)) : U32}),
          K.across(Nat, Low(x), U32.to_nat(U32.and(x, 3)), U32.to_nat(U32.and(y, 3)), Low(y), low_is(x), we, low_is(y))),
        K.and.r(Nat.is_eq(J.Table.way(m, i), J.Table.way(m, j)), Same(m, i, j), s))

# Get and put
# -----------

def get_same(n: Nat, +i: U32, +x: Bk.Item, +t: J.Table) -> {J.Table.get(n, i, J.Table.put(n, i, x, t)) == x : Bk.Item}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      +w = J.Table.way(m, i)
      +u = J.Table.pick(w, t)
      -t1 = J.Table.put(m, i, x, u)
      %Equal.sym(J.Table, J.Table.pick(w, J.Table.with(w, t1, t)), t1, pick_with(w, t1, t)) : {J.Table.get(m, i, _) == x : Bk.Item}
      get_same(m, i, x, u)

# the number j keeps its item when i goes another way
def get_other(n: Nat, +i: U32, +j: U32, +x: Bk.Item, +t: J.Table, s: K.No(Same(n, i, j))) -> {J.Table.get(n, j, J.Table.put(n, i, x, t)) == J.Table.get(n, j, t) : Bk.Item}:
  match n:
    case 0n:
      K.ff({J.Table.get(0n, j, J.Table.put(0n, i, x, t)) == J.Table.get(0n, j, t) : Bk.Item}, Equal.sym(Bool, True{}, False{}, s))
    case 1n++m:
      By.bool.of(Nat.is_eq(J.Table.way(m, i), J.Table.way(m, j)), b => @s2: K.No(Bool.and(b, Same(m, i, j))) -> {J.Table.get(1n+m, j, J.Table.put(1n+m, i, x, t)) == J.Table.get(1n+m, j, t) : Bk.Item}, +e => s2 => (+w = J.Table.way(m, i); +u2 = J.Table.pick(w, t); -t1 = J.Table.put(m, i, x, u2); %K.eq.nat(w, J.Table.way(m, j), e) : {J.Table.get(m, j, J.Table.pick(_, J.Table.with(w, t1, t))) == J.Table.get(m, j, J.Table.pick(_, t)) : Bk.Item}; %Equal.sym(J.Table, J.Table.pick(w, J.Table.with(w, t1, t)), t1, pick_with(w, t1, t)) : {J.Table.get(m, j, _) == J.Table.get(m, j, u2) : Bk.Item}; get_other(m, i, j, x, u2, s2)), e => s2 => (+w = J.Table.way(m, i); -t2 = J.Table.put(m, i, x, J.Table.pick(w, t)); +v = J.Table.way(m, j); (%pick_other(t, w, v, t2, way_lt(m, i), way_lt(m, j), e) : {J.Table.get(m, j, J.Table.pick(v, J.Table.with(w, t2, t))) == J.Table.get(m, j, _) : Bk.Item}; {==})))(s)

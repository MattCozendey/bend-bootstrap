import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./zones.bend as Zo

# The zones of two lanes, from the spots of the state
# ===================================================
#
# ../../Build/proofs/lanes_state.bend gives each word of the memory one lane that may write it, or nobody writes it: its spots are apart. From that alone the zones of two lanes are
# apart: each has a slice of control, spots of the memory and of the arrays that it alone may write, and all of them read the program and the spots that nobody writes.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Spots() -> Data:
  List<&2, Gc.Spot>

# As in the state: two spots with no word in both. This file does not import the state, whose book is large; lane_state_zones.bend shows that both say the same
def Spot.is_apart(a: Gc.Spot, b: Gc.Spot) -> Bool:
  match a b:
    case Gc.Spot{+x, +n} Gc.Spot{+y, +k}:
      Nat.is_le(Nat.add(x, n), y) || Nat.is_le(Nat.add(y, k), x)

def Spots.miss(xs: Spots(), +a: Gc.Spot) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Spot.is_apart(a, x) && Spots.miss(rest, a)

def Spots.are_apart(xs: Spots()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, +rest}:
      Spots.miss(rest, x) && Spots.are_apart(rest)

# a spot of the memory, which counts in words of 64 bits, in words of 32 bits
def Words(xs: Spots()) -> Spots():
  match xs:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{a, n}, rest}:
      Con{Gc.Spot{Nat.double(a), Nat.double(n)}, Words(rest)}

def Zone.of(w: Bool, b: U32, x: Gc.Spot) -> Zo.Zone:
  match x:
    case Gc.Spot{a, n}:
      Zo.Zone{w, b, a, n}

def Zones.of(+w: Bool, +b: U32, xs: Spots()) -> Zo.Zones():
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Zone.of(w, b, x), Zones.of(w, b, rest)}

# no spot of xs meets one of ys
def Apart(xs: Spots(), +ys: Spots()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Spots.miss(ys, x) && Apart(rest, ys)

# what one lane has: its slice, and what it alone may write of the memory and of the arrays, all in words of 32 bits
type Own is Data:
  Own{slice: Gc.Spot, mem: Spots(), arr: Spots()}

# shown: what nobody writes in this dispatch. code: how many words the program has
def Zones(o: Own, shown: Spots(), code: Nat) -> Zo.Zones():
  match o:
    case Own{slice, mem, arr}:
      Con{Zone.of(True{}, 0, slice), Con{Zo.Zone{False{}, 3, 0n, code}, List.append(&2, Zo.Zone, Zones.of(True{}, 1, mem), List.append(&2, Zo.Zone, Zones.of(True{}, 2, arr), Zones.of(False{}, 1, shown)))}}

def Two.apart(a: Own, b: Own, +shown: Spots()) -> Data:
  match a b:
    case Own{s, +m, x} Own{t, +n, +y}:
      K.P2(Yes(Spot.is_apart(s, t)), K.P2(Yes(Apart(m, n)), K.P2(Yes(Apart(x, y)), K.P2(Yes(Apart(m, shown)), Yes(Apart(shown, n))))))

# TO PROVE: Two.apart(a, b, shown) gives Zo.Zones.are_apart(Zones(a, shown, code), Zones(b, shown, code)), and Spots.are_apart of all spots gives its parts for the memory

# Lists of zones
# --------------

def left(xs: Zo.Zones(), +ys: Zo.Zones(), +zs: Zo.Zones(), +h: Yes(Zo.Zones.are_apart(xs, zs)), +g: Yes(Zo.Zones.are_apart(ys, zs))) -> Yes(Zo.Zones.are_apart(List.append(&2, Zo.Zone, xs, ys), zs)):
  match xs:
    case Nil{}:
      g
    case Con{+x, +rest}:
      K.and.i(Zo.Zone.are_apart(x, zs), Zo.Zones.are_apart(List.append(&2, Zo.Zone, rest, ys), zs), K.and.l(Zo.Zone.are_apart(x, zs), Zo.Zones.are_apart(rest, zs), h),
        left(rest, ys, zs, K.and.r(Zo.Zone.are_apart(x, zs), Zo.Zones.are_apart(rest, zs), h), g))

def right.one(ys: Zo.Zones(), +zs: Zo.Zones(), +x: Zo.Zone, +h: Yes(Zo.Zone.are_apart(x, ys)), +g: Yes(Zo.Zone.are_apart(x, zs))) -> Yes(Zo.Zone.are_apart(x, List.append(&2, Zo.Zone, ys, zs))):
  match ys:
    case Nil{}:
      g
    case Con{+y, +rest}:
      K.and.i(Zo.Zone.is_apart(x, y), Zo.Zone.are_apart(x, List.append(&2, Zo.Zone, rest, zs)), K.and.l(Zo.Zone.is_apart(x, y), Zo.Zone.are_apart(x, rest), h), right.one(rest, zs, x, K.and.r(Zo.Zone.is_apart(x, y), Zo.Zone.are_apart(x, rest), h), g))

def right(xs: Zo.Zones(), +ys: Zo.Zones(), +zs: Zo.Zones(), +h: Yes(Zo.Zones.are_apart(xs, ys)), +g: Yes(Zo.Zones.are_apart(xs, zs))) -> Yes(Zo.Zones.are_apart(xs, List.append(&2, Zo.Zone, ys, zs))):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Zo.Zone.are_apart(x, List.append(&2, Zo.Zone, ys, zs)), Zo.Zones.are_apart(rest, List.append(&2, Zo.Zone, ys, zs)),
        right.one(ys, zs, x, K.and.l(Zo.Zone.are_apart(x, ys), Zo.Zones.are_apart(rest, ys), h), K.and.l(Zo.Zone.are_apart(x, zs), Zo.Zones.are_apart(rest, zs), g)),
        right(rest, ys, zs, K.and.r(Zo.Zone.are_apart(x, ys), Zo.Zones.are_apart(rest, ys), h), K.and.r(Zo.Zone.are_apart(x, zs), Zo.Zones.are_apart(rest, zs), g)))

# Spots
# -----

def spot(x: Gc.Spot, y: Gc.Spot, +v: Bool, +w: Bool, +b: U32, h: Yes(Spot.is_apart(x, y))) -> Yes(Zo.Zone.is_apart(Zone.of(v, b, x), Zone.of(w, b, y))):
  match x y:
    case Gc.Spot{+a, +n} Gc.Spot{+d, +k}:
      Bo.or.r(Bool.not(U32.is_eq(b, b)), (Bool.not(v) && Bool.not(w)) || (Nat.is_le(Nat.add(a, n), d) || Nat.is_le(Nat.add(d, k), a)),
        Bo.or.r(Bool.not(v) && Bool.not(w), Nat.is_le(Nat.add(a, n), d) || Nat.is_le(Nat.add(d, k), a), h))

def spots.one(ys: Spots(), +x: Gc.Spot, +v: Bool, +w: Bool, +b: U32, +h: Yes(Spots.miss(ys, x))) -> Yes(Zo.Zone.are_apart(Zone.of(v, b, x), Zones.of(w, b, ys))):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      K.and.i(Zo.Zone.is_apart(Zone.of(v, b, x), Zone.of(w, b, y)), Zo.Zone.are_apart(Zone.of(v, b, x), Zones.of(w, b, rest)), spot(x, y, v, w, b, K.and.l(Spot.is_apart(x, y), Spots.miss(rest, x), h)),
        spots.one(rest, x, v, w, b, K.and.r(Spot.is_apart(x, y), Spots.miss(rest, x), h)))

# in one buffer
def spots(xs: Spots(), +ys: Spots(), +v: Bool, +w: Bool, +b: U32, +h: Yes(Apart(xs, ys))) -> Yes(Zo.Zones.are_apart(Zones.of(v, b, xs), Zones.of(w, b, ys))):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Zo.Zone.are_apart(Zone.of(v, b, x), Zones.of(w, b, ys)), Zo.Zones.are_apart(Zones.of(v, b, rest), Zones.of(w, b, ys)), spots.one(ys, x, v, w, b, K.and.l(Spots.miss(ys, x), Apart(rest, ys), h)),
        spots(rest, ys, v, w, b, K.and.r(Spots.miss(ys, x), Apart(rest, ys), h)))

# in two buffers, or when both only read
def Free(v: Bool, w: Bool, b: U32, c: U32) -> Bool:
  Bool.not(U32.is_eq(b, c)) || (Bool.not(v) && Bool.not(w))

def free(x: Gc.Spot, y: Gc.Spot, +v: Bool, +w: Bool, +b: U32, +c: U32, h: Yes(Free(v, w, b, c))) -> Yes(Zo.Zone.is_apart(Zone.of(v, b, x), Zone.of(w, c, y))):
  match x y:
    case Gc.Spot{+a, +n} Gc.Spot{+d, +k}:
      Bo.or.map.r(Bool.not(U32.is_eq(b, c)), Bool.not(v) && Bool.not(w), (Bool.not(v) && Bool.not(w)) || (Nat.is_le(Nat.add(a, n), d) || Nat.is_le(Nat.add(d, k), a)), h,
        g => Bo.or.l(Bool.not(v) && Bool.not(w), Nat.is_le(Nat.add(a, n), d) || Nat.is_le(Nat.add(d, k), a), g))

def frees.one(ys: Spots(), +x: Gc.Spot, +v: Bool, +w: Bool, +b: U32, +c: U32, +h: Yes(Free(v, w, b, c))) -> Yes(Zo.Zone.are_apart(Zone.of(v, b, x), Zones.of(w, c, ys))):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      K.and.i(Zo.Zone.is_apart(Zone.of(v, b, x), Zone.of(w, c, y)), Zo.Zone.are_apart(Zone.of(v, b, x), Zones.of(w, c, rest)), free(x, y, v, w, b, c, h), frees.one(rest, x, v, w, b, c, h))

def frees(xs: Spots(), +ys: Spots(), +v: Bool, +w: Bool, +b: U32, +c: U32, +h: Yes(Free(v, w, b, c))) -> Yes(Zo.Zones.are_apart(Zones.of(v, b, xs), Zones.of(w, c, ys))):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Zo.Zone.are_apart(Zone.of(v, b, x), Zones.of(w, c, ys)), Zo.Zones.are_apart(Zones.of(v, b, rest), Zones.of(w, c, ys)), frees.one(ys, x, v, w, b, c, h), frees(rest, ys, v, w, b, c, h))

# All zones of two lanes
# ----------------------

def Piece(+x: Gc.Spot) -> Spots():
  Con{x, Nil{}}

# a list of zones is apart from the zones of a lane when it is from each part of them
def row(+xs: Zo.Zones(), +s: Gc.Spot, +mem: Spots(), +arr: Spots(), +shown: Spots(), +code: Nat, +h0: Yes(Zo.Zones.are_apart(xs, Zones.of(True{}, 0, Piece(s)))), +h3: Yes(Zo.Zones.are_apart(xs, Zones.of(False{}, 3, Piece(Gc.Spot{0n, code})))),
  +h1: Yes(Zo.Zones.are_apart(xs, Zones.of(True{}, 1, mem))), +h2: Yes(Zo.Zones.are_apart(xs, Zones.of(True{}, 2, arr))), +hs: Yes(Zo.Zones.are_apart(xs, Zones.of(False{}, 1, shown)))) -> Yes(Zo.Zones.are_apart(xs, Zones(Own{s, mem, arr}, shown, code))):
  right(xs, Zones.of(True{}, 0, Piece(s)), Con{Zo.Zone{False{}, 3, 0n, code}, List.append(&2, Zo.Zone, Zones.of(True{}, 1, mem), List.append(&2, Zo.Zone, Zones.of(True{}, 2, arr), Zones.of(False{}, 1, shown)))}, h0,
    right(xs, Zones.of(False{}, 3, Piece(Gc.Spot{0n, code})), List.append(&2, Zo.Zone, Zones.of(True{}, 1, mem), List.append(&2, Zo.Zone, Zones.of(True{}, 2, arr), Zones.of(False{}, 1, shown))), h3,
      right(xs, Zones.of(True{}, 1, mem), List.append(&2, Zo.Zone, Zones.of(True{}, 2, arr), Zones.of(False{}, 1, shown)), h1, right(xs, Zones.of(True{}, 2, arr), Zones.of(False{}, 1, shown), h2, hs))))

def column(+zs: Zo.Zones(), +s: Gc.Spot, +mem: Spots(), +arr: Spots(), +shown: Spots(), +code: Nat, +h0: Yes(Zo.Zones.are_apart(Zones.of(True{}, 0, Piece(s)), zs)), +h3: Yes(Zo.Zones.are_apart(Zones.of(False{}, 3, Piece(Gc.Spot{0n, code})), zs)),
  +h1: Yes(Zo.Zones.are_apart(Zones.of(True{}, 1, mem), zs)), +h2: Yes(Zo.Zones.are_apart(Zones.of(True{}, 2, arr), zs)), +hs: Yes(Zo.Zones.are_apart(Zones.of(False{}, 1, shown), zs))) -> Yes(Zo.Zones.are_apart(Zones(Own{s, mem, arr}, shown, code), zs)):
  left(Zones.of(True{}, 0, Piece(s)), Con{Zo.Zone{False{}, 3, 0n, code}, List.append(&2, Zo.Zone, Zones.of(True{}, 1, mem), List.append(&2, Zo.Zone, Zones.of(True{}, 2, arr), Zones.of(False{}, 1, shown)))}, zs, h0,
    left(Zones.of(False{}, 3, Piece(Gc.Spot{0n, code})), List.append(&2, Zo.Zone, Zones.of(True{}, 1, mem), List.append(&2, Zo.Zone, Zones.of(True{}, 2, arr), Zones.of(False{}, 1, shown))), zs, h3,
      left(Zones.of(True{}, 1, mem), List.append(&2, Zo.Zone, Zones.of(True{}, 2, arr), Zones.of(False{}, 1, shown)), zs, h1, left(Zones.of(True{}, 2, arr), Zones.of(False{}, 1, shown), zs, h2, hs))))

# WHAT IS APART FOR TWO LANES gives zones that are apart
def two(a: Own, b: Own, +shown: Spots(), +code: Nat, h: Two.apart(a, b, shown)) -> Yes(Zo.Zones.are_apart(Zones(a, shown, code), Zones(b, shown, code))):
  match a b h:
    case Own{+s, +m, +x} Own{+t, +n, +y} Tuple{+hs, Tuple{+hm, Tuple{+hx, Tuple{+hr, +hl}}}}:
      column(Zones(Own{t, n, y}, shown, code), s, m, x, shown, code,
        row(Zones.of(True{}, 0, Piece(s)), t, n, y, shown, code, spots(Piece(s), Piece(t), True{}, True{}, 0, K.and.i(Spots.miss(Piece(t), s), True{}, K.and.i(Spot.is_apart(s, t), True{}, hs, {==}), {==})), frees(Piece(s), Piece(Gc.Spot{0n, code}), True{}, False{}, 0, 3, {==}), frees(Piece(s), n, True{}, True{}, 0, 1, {==}), frees(Piece(s), y, True{}, True{}, 0, 2, {==}), frees(Piece(s), shown, True{}, False{}, 0, 1, {==})),
        row(Zones.of(False{}, 3, Piece(Gc.Spot{0n, code})), t, n, y, shown, code, frees(Piece(Gc.Spot{0n, code}), Piece(t), False{}, True{}, 3, 0, {==}), frees(Piece(Gc.Spot{0n, code}), Piece(Gc.Spot{0n, code}), False{}, False{}, 3, 3, {==}), frees(Piece(Gc.Spot{0n, code}), n, False{}, True{}, 3, 1, {==}), frees(Piece(Gc.Spot{0n, code}), y, False{}, True{}, 3, 2, {==}), frees(Piece(Gc.Spot{0n, code}), shown, False{}, False{}, 3, 1, {==})),
        row(Zones.of(True{}, 1, m), t, n, y, shown, code, frees(m, Piece(t), True{}, True{}, 1, 0, {==}), frees(m, Piece(Gc.Spot{0n, code}), True{}, False{}, 1, 3, {==}), spots(m, n, True{}, True{}, 1, hm), frees(m, y, True{}, True{}, 1, 2, {==}), spots(m, shown, True{}, False{}, 1, hr)),
        row(Zones.of(True{}, 2, x), t, n, y, shown, code, frees(x, Piece(t), True{}, True{}, 2, 0, {==}), frees(x, Piece(Gc.Spot{0n, code}), True{}, False{}, 2, 3, {==}), frees(x, n, True{}, True{}, 2, 1, {==}), spots(x, y, True{}, True{}, 2, hx), frees(x, shown, True{}, False{}, 2, 1, {==})),
        row(Zones.of(False{}, 1, shown), t, n, y, shown, code, frees(shown, Piece(t), False{}, True{}, 1, 0, {==}), frees(shown, Piece(Gc.Spot{0n, code}), False{}, False{}, 1, 3, {==}), spots(shown, n, False{}, True{}, 1, hl), frees(shown, y, False{}, True{}, 1, 2, {==}), frees(shown, shown, False{}, False{}, 1, 1, {==})))

# From the list of all spots
# --------------------------

def flip(x: Gc.Spot, y: Gc.Spot, h: Yes(Spot.is_apart(x, y))) -> Yes(Spot.is_apart(y, x)):
  match x y:
    case Gc.Spot{+a, +n} Gc.Spot{+d, +k}:
      %Bo.or.comm(Nat.is_le(Nat.add(a, n), d), Nat.is_le(Nat.add(d, k), a)) : Yes(_)
      h

def miss.l(xs: Spots(), +ys: Spots(), +a: Gc.Spot, +h: Yes(Spots.miss(List.append(&2, Gc.Spot, xs, ys), a))) -> Yes(Spots.miss(xs, a)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Spot.is_apart(a, x), Spots.miss(rest, a), K.and.l(Spot.is_apart(a, x), Spots.miss(List.append(&2, Gc.Spot, rest, ys), a), h), miss.l(rest, ys, a, K.and.r(Spot.is_apart(a, x), Spots.miss(List.append(&2, Gc.Spot, rest, ys), a), h)))

def miss.r(xs: Spots(), +ys: Spots(), +a: Gc.Spot, +h: Yes(Spots.miss(List.append(&2, Gc.Spot, xs, ys), a))) -> Yes(Spots.miss(ys, a)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      miss.r(rest, ys, a, K.and.r(Spot.is_apart(a, x), Spots.miss(List.append(&2, Gc.Spot, rest, ys), a), h))

# the spots of a front part miss those of the rest, and each part is apart in itself
def cut(xs: Spots(), +ys: Spots(), +h: Yes(Spots.are_apart(List.append(&2, Gc.Spot, xs, ys)))) -> Yes(Apart(xs, ys)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +m = K.and.l(Spots.miss(List.append(&2, Gc.Spot, rest, ys), x), Spots.are_apart(List.append(&2, Gc.Spot, rest, ys)), h)
      K.and.i(Spots.miss(ys, x), Apart(rest, ys), miss.r(rest, ys, x, m), cut(rest, ys, K.and.r(Spots.miss(List.append(&2, Gc.Spot, rest, ys), x), Spots.are_apart(List.append(&2, Gc.Spot, rest, ys)), h)))

def cut.r(xs: Spots(), +ys: Spots(), +h: Yes(Spots.are_apart(List.append(&2, Gc.Spot, xs, ys)))) -> Yes(Spots.are_apart(ys)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      cut.r(rest, ys, K.and.r(Spots.miss(List.append(&2, Gc.Spot, rest, ys), x), Spots.are_apart(List.append(&2, Gc.Spot, rest, ys)), h))

def apart.l(xs: Spots(), +ys: Spots(), +zs: Spots(), +h: Yes(Apart(xs, List.append(&2, Gc.Spot, ys, zs)))) -> Yes(Apart(xs, ys)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Spots.miss(ys, x), Apart(rest, ys), miss.l(ys, zs, x, K.and.l(Spots.miss(List.append(&2, Gc.Spot, ys, zs), x), Apart(rest, List.append(&2, Gc.Spot, ys, zs)), h)),
        apart.l(rest, ys, zs, K.and.r(Spots.miss(List.append(&2, Gc.Spot, ys, zs), x), Apart(rest, List.append(&2, Gc.Spot, ys, zs)), h)))

def apart.r(xs: Spots(), +ys: Spots(), +zs: Spots(), +h: Yes(Apart(xs, List.append(&2, Gc.Spot, ys, zs)))) -> Yes(Apart(xs, zs)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Spots.miss(zs, x), Apart(rest, zs), miss.r(ys, zs, x, K.and.l(Spots.miss(List.append(&2, Gc.Spot, ys, zs), x), Apart(rest, List.append(&2, Gc.Spot, ys, zs)), h)),
        apart.r(rest, ys, zs, K.and.r(Spots.miss(List.append(&2, Gc.Spot, ys, zs), x), Apart(rest, List.append(&2, Gc.Spot, ys, zs)), h)))

def apart.nil(xs: Spots()) -> Yes(Apart(xs, Nil{})):
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      apart.nil(rest)

def add.one(ys: Spots(), +x: Gc.Spot, +xs: Spots(), +h: Yes(Spots.miss(ys, x)), +g: Yes(Apart(ys, xs))) -> Yes(Apart(ys, Con{x, xs})):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      K.and.i(Spot.is_apart(y, x) && Spots.miss(xs, y), Apart(rest, Con{x, xs}),
        K.and.i(Spot.is_apart(y, x), Spots.miss(xs, y), flip(x, y, K.and.l(Spot.is_apart(x, y), Spots.miss(rest, x), h)), K.and.l(Spots.miss(xs, y), Apart(rest, xs), g)),
        add.one(rest, x, xs, K.and.r(Spot.is_apart(x, y), Spots.miss(rest, x), h), K.and.r(Spots.miss(xs, y), Apart(rest, xs), g)))

def turned(xs: Spots(), +ys: Spots(), +h: Yes(Apart(xs, ys))) -> Yes(Apart(ys, xs)):
  match xs:
    case Nil{}:
      apart.nil(ys)
    case Con{+x, +rest}:
      add.one(ys, x, rest, K.and.l(Spots.miss(ys, x), Apart(rest, ys), h), turned(rest, ys, K.and.r(Spots.miss(ys, x), Apart(rest, ys), h)))

# Words of 32 bits
# ----------------

def twice.le(+a: Nat, +n: Nat, +d: Nat, h: Yes(Nat.is_le(Nat.add(a, n), d))) -> Yes(Nat.is_le(Nat.add(Nat.double(a), Nat.double(n)), Nat.double(d))):
  %Db.double.add(a, n) : Yes(Nat.is_le(_, Nat.double(d)))
  K.double.le(Nat.add(a, n), d, h)

def Word.of(x: Gc.Spot) -> Gc.Spot:
  match x:
    case Gc.Spot{a, n}:
      Gc.Spot{Nat.double(a), Nat.double(n)}

def twice(x: Gc.Spot, y: Gc.Spot, h: Yes(Spot.is_apart(x, y))) -> Yes(Spot.is_apart(Word.of(x), Word.of(y))):
  match x y:
    case Gc.Spot{+a, +n} Gc.Spot{+d, +k}:
      Bo.or.map(Nat.is_le(Nat.add(a, n), d), Nat.is_le(Nat.add(d, k), a), Nat.is_le(Nat.add(Nat.double(a), Nat.double(n)), Nat.double(d)), Nat.is_le(Nat.add(Nat.double(d), Nat.double(k)), Nat.double(a)), h,
        g => twice.le(a, n, d, g), g => twice.le(d, k, a, g))

def words.miss(ys: Spots(), +x: Gc.Spot, +h: Yes(Spots.miss(ys, x))) -> Yes(Spots.miss(Words(ys), Word.of(x))):
  match ys:
    case Nil{}:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest}:
      K.and.i(Spot.is_apart(Word.of(x), Word.of(Gc.Spot{a, n})), Spots.miss(Words(rest), Word.of(x)), twice(x, Gc.Spot{a, n}, K.and.l(Spot.is_apart(x, Gc.Spot{a, n}), Spots.miss(rest, x), h)),
        words.miss(rest, x, K.and.r(Spot.is_apart(x, Gc.Spot{a, n}), Spots.miss(rest, x), h)))

def words(xs: Spots(), +ys: Spots(), +h: Yes(Apart(xs, ys))) -> Yes(Apart(Words(xs), Words(ys))):
  match xs:
    case Nil{}:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest}:
      K.and.i(Spots.miss(Words(ys), Word.of(Gc.Spot{a, n})), Apart(Words(rest), Words(ys)), words.miss(ys, Gc.Spot{a, n}, K.and.l(Spots.miss(ys, Gc.Spot{a, n}), Apart(rest, ys), h)), words(rest, ys, K.and.r(Spots.miss(ys, Gc.Spot{a, n}), Apart(rest, ys), h)))

# ALL LANES
# ---------
#
# The lane at the place l has a slice of size words from a on, and what it may write of the memory: xs in words of 64 bits. Only the first lane has arrays.

def Flat(xss: List<&2, Spots()>) -> Spots():
  match xss:
    case Nil{}:
      Nil{}
    case Con{xs, rest}:
      List.append(&2, Gc.Spot, xs, Flat(rest))

def Rest(xss: List<&2, Spots()>, +a: Nat, +size: Nat) -> List<&2, Own>:
  match xss:
    case Nil{}:
      Nil{}
    case Con{xs, rest}:
      Con{Own{Gc.Spot{a, size}, Words(xs), Nil{}}, Rest(rest, Nat.add(a, size), size)}

# arr: the arrays
def Owns(xss: List<&2, Spots()>, +arr: Spots(), +size: Nat) -> List<&2, Own>:
  match xss:
    case Nil{}:
      Nil{}
    case Con{xs, rest}:
      Con{Own{Gc.Spot{0n, size}, Words(xs), arr}, Rest(rest, size, size)}

def Zoned(os: List<&2, Own>, +shown: Spots(), +code: Nat) -> List<&2, Zo.Zones()>:
  match os:
    case Nil{}:
      Nil{}
    case Con{o, rest}:
      Con{Zones(o, shown, code), Zoned(rest, shown, code)}

def one.rest(xss: List<&2, Spots()>, +b: Nat, +size: Nat, +a: Nat, +xs: Spots(), +arr: Spots(), +shown: Spots(), +code: Nat, +le: Yes(Nat.is_le(Nat.add(a, size), b)), +h: Yes(Apart(xs, Flat(xss))), +g: Yes(Apart(shown, xs)), +s: Yes(Apart(shown, Flat(xss)))) ->
  Zo.All.apart.from(Zones(Own{Gc.Spot{a, size}, Words(xs), arr}, Words(shown), code), Zoned(Rest(xss, b, size), Words(shown), code)):
  match xss:
    case Nil{}:
      Unit{}
    case Con{+ys, +rest}:
      (two(Own{Gc.Spot{a, size}, Words(xs), arr}, Own{Gc.Spot{b, size}, Words(ys), Nil{}}, Words(shown), code,
        (Bo.or.l(Nat.is_le(Nat.add(a, size), b), Nat.is_le(Nat.add(b, size), a), le), (words(xs, ys, apart.l(xs, ys, Flat(rest), h)), (apart.nil(arr), (words(xs, shown, turned(shown, xs, g)), words(shown, ys, apart.l(shown, ys, Flat(rest), s))))))),
       one.rest(rest, Nat.add(b, size), size, a, xs, arr, shown, code, K.le.trans(Nat.add(a, size), b, Nat.add(b, size), le, K.le.add(b, size)), apart.r(xs, ys, Flat(rest), h), g, apart.r(shown, ys, Flat(rest), s)))

def rest(xss: List<&2, Spots()>, +a: Nat, +size: Nat, +shown: Spots(), +code: Nat, +h: Yes(Spots.are_apart(Flat(xss))), +s: Yes(Apart(shown, Flat(xss)))) -> Zo.All.apart(Zoned(Rest(xss, a, size), Words(shown), code)):
  match xss:
    case Nil{}:
      Unit{}
    case Con{+xs, +more}:
      (one.rest(more, Nat.add(a, size), size, a, xs, Nil{}, shown, code, K.le.refl(Nat.add(a, size)), cut(xs, Flat(more), h), apart.l(shown, xs, Flat(more), s), apart.r(shown, xs, Flat(more), s)),
       rest(more, Nat.add(a, size), size, shown, code, cut.r(xs, Flat(more), h), apart.r(shown, xs, Flat(more), s)))

# WHEN THE SPOTS OF THE STATE ARE APART, SO ARE THE ZONES OF ALL LANES
def all.lanes(xss: List<&2, Spots()>, +arr: Spots(), +size: Nat, +shown: Spots(), +code: Nat, +h: Yes(Spots.are_apart(List.append(&2, Gc.Spot, shown, Flat(xss))))) -> Zo.All.apart(Zoned(Owns(xss, arr, size), Words(shown), code)):
  match xss:
    case Nil{}:
      Unit{}
    case Con{+xs, +more}:
      +s = cut(shown, Flat(Con{xs, more}), h)
      +t = cut.r(shown, Flat(Con{xs, more}), h)
      (one.rest(more, size, size, 0n, xs, arr, shown, code, K.le.refl(size), cut(xs, Flat(more), t), apart.l(shown, xs, Flat(more), s), apart.r(shown, xs, Flat(more), s)),
       rest(more, size, size, shown, code, cut.r(xs, Flat(more), t), apart.r(shown, xs, Flat(more), s)))

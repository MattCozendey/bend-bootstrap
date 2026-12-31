import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/numop.bend as Np
import ./together.bend as T
import ./together_order.bend as Or
import ./zones.bend as Zo

# One deal of the words of all buffers among the lanes
# ====================================================
#
# A dispatch deals out runs of words: each run has one lane that may read and write it, or nobody writes it and all may read it. When the runs are apart, no two lanes race. A deal
# holds the slices, the words of the first slice that the others read, the program, the memory and the arrays.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# n words of the buffer b from the word a on. who: 0 when nobody writes them, 1+l when only the lane l touches them
type Deal is Data:
  Deal{b: U32, a: Nat, n: Nat, who: Nat}

def Deals() -> Data:
  List<&2, Deal>

def Deal.zone(d: Deal, w: Bool) -> Zo.Zone:
  match d:
    case Deal{b, a, n, _}:
      Zo.Zone{w, b, a, n}

def Deal.miss(+d: Deal, ds: Deals()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Zo.Zone.is_apart(Deal.zone(d, True{}), Deal.zone(e, True{})) && Deal.miss(d, rest)

# no word is in two runs
def Deals.fine(ds: Deals()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{+d, +rest}:
      Deal.miss(d, rest) && Deals.fine(rest)

def Give(mine: Bool, free: Bool, d: Deal, xs: Zo.Zones()) -> Zo.Zones():
  match mine free:
    case True{} _:
      Con{Deal.zone(d, True{}), xs}
    case False{} True{}:
      Con{Deal.zone(d, False{}), xs}
    case False{} False{}:
      xs

def Deal.who(d: Deal) -> Nat:
  match d:
    case Deal{_, _, _, who}:
      who

# the zones of the lane l
def Zones(+l: Nat, ds: Deals()) -> Zo.Zones():
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      Give(Nat.is_eq(Deal.who(d), 1n+l), Nat.is_eq(Deal.who(d), 0n), d, Zones(l, rest))

# those of w lanes from the lane l on
def Lanes(w: Nat, +l: Nat, +ds: Deals()) -> List<&2, Zo.Zones()>:
  match w:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Zones(l, ds), Lanes(p, 1n+l, ds)}

# Two lanes
# ---------

# runs that are apart are apart for each use
def weaker(d: Deal, e: Deal, +v: Bool, +w: Bool, h: Yes(Zo.Zone.is_apart(Deal.zone(d, True{}), Deal.zone(e, True{})))) -> Yes(Zo.Zone.is_apart(Deal.zone(d, v), Deal.zone(e, w))):
  match d e:
    case Deal{+b, +a, +n, _} Deal{+c, +x, +k, _}:
      Bo.or.map.r(Bool.not(U32.is_eq(b, c)), Nat.is_le(Nat.add(a, n), x) || Nat.is_le(Nat.add(x, k), a), (Bool.not(v) && Bool.not(w)) || (Nat.is_le(Nat.add(a, n), x) || Nat.is_le(Nat.add(x, k), a)), h,
        g => Bo.or.r(Bool.not(v) && Bool.not(w), Nat.is_le(Nat.add(a, n), x) || Nat.is_le(Nat.add(x, k), a), g))

# the same for the other order
def turned(d: Deal, e: Deal, +v: Bool, +w: Bool, h: Yes(Zo.Zone.is_apart(Deal.zone(d, True{}), Deal.zone(e, True{})))) -> Yes(Zo.Zone.is_apart(Deal.zone(e, v), Deal.zone(d, w))):
  match d e:
    case Deal{+b, +a, +n, +p} Deal{+c, +x, +k, +q}:
      weaker(Deal{c, x, k, q}, Deal{b, a, n, p}, v, w,
        (%Equal.sym(Bool, U32.is_eq(c, b), U32.is_eq(b, c), Np.eq.sym(b, c, U32.is_eq(b, c), {==})) : Yes(Bool.not(_) || (Nat.is_le(Nat.add(x, k), a) || Nat.is_le(Nat.add(a, n), x)));
          (%Bo.or.comm(Nat.is_le(Nat.add(a, n), x), Nat.is_le(Nat.add(x, k), a)) : Yes(Bool.not(U32.is_eq(b, c)) || _); h)))

# a run that only is read, with itself
def shared(d: Deal) -> Yes(Zo.Zone.is_apart(Deal.zone(d, False{}), Deal.zone(d, False{}))):
  match d:
    case Deal{+b, +a, +n, _}:
      Bo.or.r(Bool.not(U32.is_eq(b, b)), True{}, {==})

# one run and what a lane has of the others
def one.give(m: Bool, f: Bool, +d: Deal, +e: Deal, +v: Bool, +xs: Zo.Zones(), +h: Yes(Zo.Zone.is_apart(Deal.zone(d, True{}), Deal.zone(e, True{}))), +g: Yes(Zo.Zone.are_apart(Deal.zone(d, v), xs))) -> Yes(Zo.Zone.are_apart(Deal.zone(d, v), Give(m, f, e, xs))):
  match m f:
    case True{} _:
      K.and.i(Zo.Zone.is_apart(Deal.zone(d, v), Deal.zone(e, True{})), Zo.Zone.are_apart(Deal.zone(d, v), xs), weaker(d, e, v, True{}, h), g)
    case False{} True{}:
      K.and.i(Zo.Zone.is_apart(Deal.zone(d, v), Deal.zone(e, False{})), Zo.Zone.are_apart(Deal.zone(d, v), xs), weaker(d, e, v, False{}, h), g)
    case False{} False{}:
      g

def one(ds: Deals(), +l: Nat, +d: Deal, +v: Bool, +h: Yes(Deal.miss(d, ds))) -> Yes(Zo.Zone.are_apart(Deal.zone(d, v), Zones(l, ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      one.give(Nat.is_eq(Deal.who(e), 1n+l), Nat.is_eq(Deal.who(e), 0n), d, e, v, Zones(l, rest), K.and.l(Zo.Zone.is_apart(Deal.zone(d, True{}), Deal.zone(e, True{})), Deal.miss(d, rest), h),
        one(rest, l, d, v, K.and.r(Zo.Zone.is_apart(Deal.zone(d, True{}), Deal.zone(e, True{})), Deal.miss(d, rest), h)))

# zones with one more on the right
def add(xs: Zo.Zones(), +z: Zo.Zone, +ys: Zo.Zones(), +h: Yes(Zo.Zones.are_apart(xs, Con{z, Nil{}})), +g: Yes(Zo.Zones.are_apart(xs, ys))) -> Yes(Zo.Zones.are_apart(xs, Con{z, ys})):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hx = K.and.l(Zo.Zone.are_apart(x, Con{z, Nil{}}), Zo.Zones.are_apart(rest, Con{z, Nil{}}), h)
      K.and.i(Zo.Zone.are_apart(x, Con{z, ys}), Zo.Zones.are_apart(rest, Con{z, ys}),
        K.and.i(Zo.Zone.is_apart(x, z), Zo.Zone.are_apart(x, ys), K.and.l(Zo.Zone.is_apart(x, z), True{}, hx), K.and.l(Zo.Zone.are_apart(x, ys), Zo.Zones.are_apart(rest, ys), g)),
        add(rest, z, ys, K.and.r(Zo.Zone.are_apart(x, Con{z, Nil{}}), Zo.Zones.are_apart(rest, Con{z, Nil{}}), h), K.and.r(Zo.Zone.are_apart(x, ys), Zo.Zones.are_apart(rest, ys), g)))

def back.give(m: Bool, f: Bool, +d: Deal, +e: Deal, +v: Bool, +xs: Zo.Zones(), +h: Yes(Zo.Zone.is_apart(Deal.zone(d, True{}), Deal.zone(e, True{}))), +g: Yes(Zo.Zones.are_apart(xs, Con{Deal.zone(d, v), Nil{}}))) -> Yes(Zo.Zones.are_apart(Give(m, f, e, xs), Con{Deal.zone(d, v), Nil{}})):
  match m f:
    case True{} _:
      K.and.i(Zo.Zone.is_apart(Deal.zone(e, True{}), Deal.zone(d, v)) && True{}, Zo.Zones.are_apart(xs, Con{Deal.zone(d, v), Nil{}}), K.and.i(Zo.Zone.is_apart(Deal.zone(e, True{}), Deal.zone(d, v)), True{}, turned(d, e, True{}, v, h), {==}), g)
    case False{} True{}:
      K.and.i(Zo.Zone.is_apart(Deal.zone(e, False{}), Deal.zone(d, v)) && True{}, Zo.Zones.are_apart(xs, Con{Deal.zone(d, v), Nil{}}), K.and.i(Zo.Zone.is_apart(Deal.zone(e, False{}), Deal.zone(d, v)), True{}, turned(d, e, False{}, v, h), {==}), g)
    case False{} False{}:
      g

def back(ds: Deals(), +l: Nat, +d: Deal, +v: Bool, +h: Yes(Deal.miss(d, ds))) -> Yes(Zo.Zones.are_apart(Zones(l, ds), Con{Deal.zone(d, v), Nil{}})):
  match ds:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      back.give(Nat.is_eq(Deal.who(e), 1n+l), Nat.is_eq(Deal.who(e), 0n), d, e, v, Zones(l, rest), K.and.l(Zo.Zone.is_apart(Deal.zone(d, True{}), Deal.zone(e, True{})), Deal.miss(d, rest), h),
        back(rest, l, d, v, K.and.r(Zo.Zone.is_apart(Deal.zone(d, True{}), Deal.zone(e, True{})), Deal.miss(d, rest), h)))

# nobody and a lane, or two lanes, are not one
def split(who: Nat, +j: Nat, h: Yes(Nat.is_eq(who, 1n+j)), g: Yes(Nat.is_eq(who, 0n))) -> {False{} == True{} : Bool}:
  match who:
    case 0n:
      h
    case 1n+_:
      g

# the zone z of the first run, put before what each of the two lanes has
def front(+z: Zo.Zone, +w: Zo.Zone, +xs: Zo.Zones(), +ys: Zo.Zones(), +o: Yes(Zo.Zone.is_apart(z, w)), +hx: Yes(Zo.Zones.are_apart(xs, Con{w, Nil{}})), +hy: Yes(Zo.Zone.are_apart(z, ys)), +g: Yes(Zo.Zones.are_apart(xs, ys))) ->
  Yes(Zo.Zones.are_apart(Con{z, xs}, Con{w, ys})):
  K.and.i(Zo.Zone.is_apart(z, w) && Zo.Zone.are_apart(z, ys), Zo.Zones.are_apart(xs, Con{w, ys}), K.and.i(Zo.Zone.is_apart(z, w), Zo.Zone.are_apart(z, ys), o, hy), add(xs, w, ys, hx, g))

def pair(a: Bool, b: Bool, f: Bool, +d: Deal, +rest: Deals(), +j: Nat, +k: Nat, +ea: {Nat.is_eq(Deal.who(d), 1n+j) == a : Bool}, +eb: {Nat.is_eq(Deal.who(d), 1n+k) == b : Bool}, +ef: {Nat.is_eq(Deal.who(d), 0n) == f : Bool},
  +ne: {Nat.is_eq(j, k) == False{} : Bool}, +h: Yes(Deal.miss(d, rest)), +g: Yes(Zo.Zones.are_apart(Zones(j, rest), Zones(k, rest)))) -> Yes(Zo.Zones.are_apart(Give(a, f, d, Zones(j, rest)), Give(b, f, d, Zones(k, rest)))):
  match a b f:
    case True{} True{} _:
      +e = K.eq.nat(Deal.who(d), 1n+j, ea)
      K.ft(Yes(Zo.Zones.are_apart(Con{Deal.zone(d, True{}), Zones(j, rest)}, Con{Deal.zone(d, True{}), Zones(k, rest)})),
        Equal.trans(Bool, True{}, Nat.is_eq(j, k), False{}, Equal.sym(Bool, Nat.is_eq(j, k), True{}, (%e : {Nat.is_eq(_, 1n+k) == True{} : Bool}; eb)), ne))
    case True{} False{} True{}:
      K.ff(Yes(Zo.Zones.are_apart(Con{Deal.zone(d, True{}), Zones(j, rest)}, Con{Deal.zone(d, False{}), Zones(k, rest)})), split(Deal.who(d), j, ea, ef))
    case False{} True{} True{}:
      K.ff(Yes(Zo.Zones.are_apart(Con{Deal.zone(d, False{}), Zones(j, rest)}, Con{Deal.zone(d, True{}), Zones(k, rest)})), split(Deal.who(d), k, eb, ef))
    case True{} False{} False{}:
      K.and.i(Zo.Zone.are_apart(Deal.zone(d, True{}), Zones(k, rest)), Zo.Zones.are_apart(Zones(j, rest), Zones(k, rest)), one(rest, k, d, True{}, h), g)
    case False{} True{} False{}:
      add(Zones(j, rest), Deal.zone(d, True{}), Zones(k, rest), back(rest, j, d, True{}, h), g)
    case False{} False{} True{}:
      front(Deal.zone(d, False{}), Deal.zone(d, False{}), Zones(j, rest), Zones(k, rest), shared(d), back(rest, j, d, False{}, h), one(rest, k, d, False{}, h), g)
    case False{} False{} False{}:
      g

# WHAT TWO LANES HAVE IS APART when the runs are
def two(ds: Deals(), +j: Nat, +k: Nat, +ne: {Nat.is_eq(j, k) == False{} : Bool}, +h: Yes(Deals.fine(ds))) -> Yes(Zo.Zones.are_apart(Zones(j, ds), Zones(k, ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      pair(Nat.is_eq(Deal.who(d), 1n+j), Nat.is_eq(Deal.who(d), 1n+k), Nat.is_eq(Deal.who(d), 0n), d, rest, j, k, {==}, {==}, {==}, ne, K.and.l(Deal.miss(d, rest), Deals.fine(rest), h), two(rest, j, k, ne, K.and.r(Deal.miss(d, rest), Deals.fine(rest), h)))

# All lanes
# ---------

def later(p: Nat, +q: Nat, +l: Nat, +ds: Deals(), +less: Yes(Nat.is_lt(l, q)), +h: Yes(Deals.fine(ds))) -> Zo.All.apart.from(Zones(l, ds), Lanes(p, q, ds)):
  match p:
    case 0n:
      Unit{}
    case 1n++p:
      (two(ds, l, q, K.lt.ne(l, q, less), h), later(p, 1n+q, l, ds, K.lt.succ(l, q, less), h))

def lanes(w: Nat, +l: Nat, +ds: Deals(), +h: Yes(Deals.fine(ds))) -> Zo.All.apart(Lanes(w, l, ds)):
  match w:
    case 0n:
      Unit{}
    case 1n++p:
      (later(p, 1n+l, l, ds, K.lt.next(l), h), lanes(p, 1n+l, ds, h))

# LANES THAT STAY IN WHAT IS THEIRS NEVER RACE
def apart(+tss: List<&2, T.Touches()>, +w: Nat, +ds: Deals(), +h: Yes(Deals.fine(ds)), in: Zo.All.inside(tss, Lanes(w, 0n, ds))) -> Or.Apart(tss):
  Zo.apart(tss, Lanes(w, 0n, ds), in, lanes(w, 0n, ds, h))

# From rough zones to finer ones
# ------------------------------

# all words of x are in y, and y may be written when x may
def Zone.is_in(x: Zo.Zone, y: Zo.Zone) -> Bool:
  match x y:
    case Zo.Zone{v, b, +a, n} Zo.Zone{w, c, +d, k}:
      U32.is_eq(b, c) && ((Bool.not(v) || w) && (Nat.is_le(d, a) && Nat.is_le(Nat.add(a, n), Nat.add(d, k))))

def Zone.any(ys: Zo.Zones(), +x: Zo.Zone) -> Bool:
  match ys:
    case Nil{}:
      False{}
    case Con{y, rest}:
      Zone.is_in(x, y) || Zone.any(rest, x)

def Zones.are_in(xs: Zo.Zones(), +ys: Zo.Zones()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Zone.any(ys, x) && Zones.are_in(rest, ys)

def writes(u: Bool, v: Bool, w: Bool, h: Yes(Bool.not(u) || v), g: Yes(Bool.not(v) || w)) -> Yes(Bool.not(u) || w):
  match u v:
    case False{} _:
      {==}
    case True{} True{}:
      g
    case True{} False{}:
      K.ff(Yes(Bool.not(True{}) || w), h)

def has(x: Zo.Zone, y: Zo.Zone, t: T.Touch, h: Yes(Zone.is_in(x, y)), g: Yes(Zo.Zone.has(x, t))) -> Yes(Zo.Zone.has(y, t)):
  match x y t h g:
    case Zo.Zone{+v, +b, +a, +n} Zo.Zone{+w, +c, +d, +k} T.Touch{+u, +e, +i} +h +g:
      +j = U32.to_nat(i)
      +h2 = K.and.r(U32.is_eq(b, c), (Bool.not(v) || w) && (Nat.is_le(d, a) && Nat.is_le(Nat.add(a, n), Nat.add(d, k))), h)
      +h3 = K.and.r(Bool.not(v) || w, Nat.is_le(d, a) && Nat.is_le(Nat.add(a, n), Nat.add(d, k)), h2)
      +g2 = K.and.r(U32.is_eq(e, b), (Bool.not(u) || v) && (Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n))), g)
      +g3 = K.and.r(Bool.not(u) || v, Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n)), g2)
      K.and.i(U32.is_eq(e, c), (Bool.not(u) || w) && (Nat.is_le(d, j) && Nat.is_lt(j, Nat.add(d, k))),
        (%Np.eq.of(b, c, K.and.l(U32.is_eq(b, c), (Bool.not(v) || w) && (Nat.is_le(d, a) && Nat.is_le(Nat.add(a, n), Nat.add(d, k))), h)) : Yes(U32.is_eq(e, _)); K.and.l(U32.is_eq(e, b), (Bool.not(u) || v) && (Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n))), g)),
        K.and.i(Bool.not(u) || w, Nat.is_le(d, j) && Nat.is_lt(j, Nat.add(d, k)), writes(u, v, w, K.and.l(Bool.not(u) || v, Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n)), g2), K.and.l(Bool.not(v) || w, Nat.is_le(d, a) && Nat.is_le(Nat.add(a, n), Nat.add(d, k)), h2)),
          K.and.i(Nat.is_le(d, j), Nat.is_lt(j, Nat.add(d, k)), K.le.trans(d, a, j, K.and.l(Nat.is_le(d, a), Nat.is_le(Nat.add(a, n), Nat.add(d, k)), h3), K.and.l(Nat.is_le(a, j), Nat.is_lt(j, Nat.add(a, n)), g3)),
            K.lt.le.lt(j, Nat.add(a, n), Nat.add(d, k), K.and.r(Nat.is_le(a, j), Nat.is_lt(j, Nat.add(a, n)), g3), K.and.r(Nat.is_le(d, a), Nat.is_le(Nat.add(a, n), Nat.add(d, k)), h3)))))

def any.has(ys: Zo.Zones(), +x: Zo.Zone, +t: T.Touch, h: Yes(Zone.any(ys, x)), +g: Yes(Zo.Zone.has(x, t))) -> Yes(Zo.Zones.have(ys, t)):
  match ys:
    case Nil{}:
      h
    case Con{+y, +rest}:
      Bo.or.map(Zone.is_in(x, y), Zone.any(rest, x), Zo.Zone.has(y, t), Zo.Zones.have(rest, t), h, e => has(x, y, t, e, g), e => any.has(rest, x, t, e, g))

def have(xs: Zo.Zones(), +ys: Zo.Zones(), +t: T.Touch, +h: Yes(Zones.are_in(xs, ys)), g: Yes(Zo.Zones.have(xs, t))) -> Yes(Zo.Zones.have(ys, t)):
  match xs:
    case Nil{}:
      K.ff(Yes(Zo.Zones.have(ys, t)), g)
    case Con{+x, +rest}:
      Bo.or.case(Zo.Zone.has(x, t), Zo.Zones.have(rest, t), Yes(Zo.Zones.have(ys, t)), g, e => any.has(ys, x, t, K.and.l(Zone.any(ys, x), Zones.are_in(rest, ys), h), e), e => have(rest, ys, t, K.and.r(Zone.any(ys, x), Zones.are_in(rest, ys), h), e))

# WHAT IS INSIDE SOME ZONES is inside each list of zones that holds them
def finer(ts: T.Touches(), +xs: Zo.Zones(), +ys: Zo.Zones(), +h: Yes(Zones.are_in(xs, ys)), g: Zo.Inside(ts, xs)) -> Zo.Inside(ts, ys):
  match ts g:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Tuple{e, more}:
      (have(xs, ys, t, h, e), finer(rest, xs, ys, h, more))

# The runs of a real dispatch of two lanes, with slices of 100 words: words 40 to 50 of the first slice are read by both, the program has 9 words, and the memory and the arrays are dealt
def Try() -> Deals():
  [Deal{0, 0n, 40n, 1n}, Deal{0, 40n, 10n, 0n}, Deal{0, 50n, 50n, 1n}, Deal{0, 100n, 100n, 2n}, Deal{3, 0n, 9n, 0n}, Deal{1, 6n, 2n, 1n}, Deal{1, 8n, 10n, 0n}, Deal{1, 18n, 14n, 2n}, Deal{2, 0n, 64n, 1n}]

def holds() -> K.P2(Yes(Deals.fine(Try())), {Zones(1n, Try()) == [Zo.Zone{False{}, 0, 40n, 10n}, Zo.Zone{True{}, 0, 100n, 100n}, Zo.Zone{False{}, 3, 0n, 9n}, Zo.Zone{False{}, 1, 8n, 10n}, Zo.Zone{True{}, 1, 18n, 14n}] : Zo.Zones()}):
  ({==}, {==})

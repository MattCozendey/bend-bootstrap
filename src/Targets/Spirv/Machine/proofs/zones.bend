import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/u32.bend as U
import ../../Model/shared/proofs/alone.bend as Al
import ./together.bend as T
import ./together_order.bend as Or

# Lanes with zones of their own
# =============================
#
# A zone is a run of words of a buffer. When all that each lane touches is in its zones, and no zone in which a lane writes meets a zone of another
# lane, the lanes are apart (Apart of ./together_order.bend).

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# n words from the word a of the buffer b on. w: whether its lanes may write them
type Zone is Data:
  Zone{w: Bool, b: U32, a: Nat, n: Nat}

def Zones() -> Data:
  List<&2, Zone>

def Zone.has(z: Zone, t: T.Touch) -> Bool:
  match z t:
    case Zone{w, b, +a, n} T.Touch{v, c, i}:
      +j = U32.to_nat(i)
      U32.is_eq(c, b) && ((Bool.not(v) || w) && (Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n))))

def Zones.have(zs: Zones(), +t: T.Touch) -> Bool:
  match zs:
    case Nil{}:
      False{}
    case Con{z, rest}:
      Zone.has(z, t) || Zones.have(rest, t)

# each touch of ts is in one of the zones
def Inside(ts: T.Touches(), +zs: Zones()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Yes(Zones.have(zs, t)), Inside(rest, zs))

# two zones of two lanes that never race: of two buffers, or both only read, or one ends before the other
def Zone.is_apart(x: Zone, y: Zone) -> Bool:
  match x y:
    case Zone{v, b, +a, n} Zone{w, c, +d, k}:
      Bool.not(U32.is_eq(b, c)) || ((Bool.not(v) && Bool.not(w)) || (Nat.is_le(Nat.add(a, n), d) || Nat.is_le(Nat.add(d, k), a)))

def Zone.are_apart(+x: Zone, ys: Zones()) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{y, rest}:
      Zone.is_apart(x, y) && Zone.are_apart(x, rest)

def Zones.are_apart(xs: Zones(), +ys: Zones()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Zone.are_apart(x, ys) && Zones.are_apart(rest, ys)

# the zones of each lane, from the first one on
def All.apart.from(+xs: Zones(), yss: List<&2, Zones()>) -> Data:
  match yss:
    case Nil{}:
      Unit
    case Con{ys, rest}:
      K.P2(Yes(Zones.are_apart(xs, ys)), All.apart.from(xs, rest))

def All.apart(xss: List<&2, Zones()>) -> Data:
  match xss:
    case Nil{}:
      Unit
    case Con{+xs, +rest}:
      K.P2(All.apart.from(xs, rest), All.apart(rest))

def All.inside(tss: List<&2, T.Touches()>, xss: List<&2, Zones()>) -> Data:
  match tss xss:
    case Nil{} Nil{}:
      Unit
    case Con{ts, rest} Con{xs, more}:
      K.P2(Inside(ts, xs), All.inside(rest, more))
    case _ _:
      Empty

# Two touches
# -----------

def reads(v2: Bool, w2: Bool, v: Bool, w: Bool, a: Yes(Bool.not(v2) || v), b: Yes(Bool.not(w2) || w), h: Yes(Bool.not(v) && Bool.not(w))) -> Yes(Bool.not(v2) && Bool.not(w2)):
  match v2 w2 v w:
    case True{} True{} True{} True{}:
      h
    case True{} True{} True{} False{}:
      b
    case True{} True{} False{} True{}:
      a
    case True{} True{} False{} False{}:
      a
    case True{} False{} True{} True{}:
      h
    case True{} False{} True{} False{}:
      h
    case True{} False{} False{} True{}:
      a
    case True{} False{} False{} False{}:
      a
    case False{} True{} True{} True{}:
      h
    case False{} True{} True{} False{}:
      b
    case False{} True{} False{} True{}:
      h
    case False{} True{} False{} False{}:
      b
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

# a word that is before the word q and not before it
def never(+j: Nat, +q: Nat, h: Yes(Nat.is_lt(j, q)), g: Yes(Nat.is_le(q, j))) -> {False{} == True{} : Bool}:
  K.ft({False{} == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(j, j), False{}, Equal.sym(Bool, Nat.is_eq(j, j), True{}, K.eq.refl(j)), K.lt.ne(j, j, K.lt.le.lt(j, q, j, h, g))))

def touch.go(p: Bool, q: Bool, +v2: Bool, +w2: Bool, +i: U32, +j: U32, +v: Bool, +w: Bool, +a: Nat, +n: Nat, +d: Nat, +k: Nat, +e: {U32.is_eq(i, j) == q : Bool},
  +v3: Yes(Bool.not(v2) || v), +a1: Yes(Nat.is_le(a, U32.to_nat(i))), +a2: Yes(Nat.is_lt(U32.to_nat(i), Nat.add(a, n))), +w3: Yes(Bool.not(w2) || w), +d1: Yes(Nat.is_le(d, U32.to_nat(j))), +d2: Yes(Nat.is_lt(U32.to_nat(j), Nat.add(d, k))),
  h: Yes(Bool.not(p) || ((Bool.not(v) && Bool.not(w)) || (Nat.is_le(Nat.add(a, n), d) || Nat.is_le(Nat.add(d, k), a))))) -> Yes(Bool.not(p) || Bool.not(q) || (Bool.not(v2) && Bool.not(w2))):
  match p q:
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      +ij = U.u32.eq(i, j, e)
      Bo.or.case(Bool.not(v) && Bool.not(w), Nat.is_le(Nat.add(a, n), d) || Nat.is_le(Nat.add(d, k), a), Yes(Bool.not(v2) && Bool.not(w2)), h, x => reads(v2, w2, v, w, v3, w3, x),
        x => Bo.or.case(Nat.is_le(Nat.add(a, n), d), Nat.is_le(Nat.add(d, k), a), Yes(Bool.not(v2) && Bool.not(w2)), x,
          y => K.ff(Yes(Bool.not(v2) && Bool.not(w2)), never(U32.to_nat(i), Nat.add(a, n), a2, K.le.trans(Nat.add(a, n), d, U32.to_nat(i), y, (%Equal.sym(U32, i, j, ij) : Yes(Nat.is_le(d, U32.to_nat(_))); d1)))),
          y => K.ff(Yes(Bool.not(v2) && Bool.not(w2)), never(U32.to_nat(j), Nat.add(d, k), d2, K.le.trans(Nat.add(d, k), a, U32.to_nat(j), y, (%ij : Yes(Nat.is_le(a, U32.to_nat(_))); a1))))))

def touch(z: Zone, y: Zone, s: T.Touch, t: T.Touch, h: Yes(Zone.has(z, s)), g: Yes(Zone.has(y, t)), o: Yes(Zone.is_apart(z, y))) -> Yes(T.Touch.is_apart(s, t)):
  match z y s t h g:
    case Zone{+v, +b, +a, +n} Zone{+w, +c, +d, +k} T.Touch{+v2, +b2, +i} T.Touch{+w2, +c2, +j} +h +g:
      +x1 = U32.is_eq(b2, b)
      +x2 = Bool.not(v2) || v
      +x3 = Nat.is_le(a, U32.to_nat(i))
      +x4 = Nat.is_lt(U32.to_nat(i), Nat.add(a, n))
      +y1 = U32.is_eq(c2, c)
      +y2 = Bool.not(w2) || w
      +y3 = Nat.is_le(d, U32.to_nat(j))
      +y4 = Nat.is_lt(U32.to_nat(j), Nat.add(d, k))
      +hr = K.and.r(x1, x2 && (x3 && x4), h)
      +hs = K.and.r(x2, x3 && x4, hr)
      +gr = K.and.r(y1, y2 && (y3 && y4), g)
      +gs = K.and.r(y2, y3 && y4, gr)
      %Equal.sym(U32, b2, b, U.u32.eq(b2, b, K.and.l(x1, x2 && (x3 && x4), h))) : Yes(Bool.not(U32.is_eq(_, c2)) || Bool.not(U32.is_eq(i, j)) || (Bool.not(v2) && Bool.not(w2)))
      %Equal.sym(U32, c2, c, U.u32.eq(c2, c, K.and.l(y1, y2 && (y3 && y4), g))) : Yes(Bool.not(U32.is_eq(b, _)) || Bool.not(U32.is_eq(i, j)) || (Bool.not(v2) && Bool.not(w2)))
      touch.go(U32.is_eq(b, c), U32.is_eq(i, j), v2, w2, i, j, v, w, a, n, d, k, {==}, K.and.l(x2, x3 && x4, hr), K.and.l(x3, x4, hs), K.and.r(x3, x4, hs), K.and.l(y2, y3 && y4, gr), K.and.l(y3, y4, gs), K.and.r(y3, y4, gs), o)

# All of them
# -----------

def one.zones(ys: Zones(), +z: Zone, +s: T.Touch, +t: T.Touch, +h: Yes(Zone.has(z, s)), g: Yes(Zones.have(ys, t)), +o: Yes(Zone.are_apart(z, ys))) -> Yes(T.Touch.is_apart(s, t)):
  match ys:
    case Nil{}:
      K.ff(Yes(T.Touch.is_apart(s, t)), g)
    case Con{+y, +rest}:
      Bo.or.case(Zone.has(y, t), Zones.have(rest, t), Yes(T.Touch.is_apart(s, t)), g, x => touch(z, y, s, t, h, x, K.and.l(Zone.is_apart(z, y), Zone.are_apart(z, rest), o)),
        x => one.zones(rest, z, s, t, h, x, K.and.r(Zone.is_apart(z, y), Zone.are_apart(z, rest), o)))

def zones(xs: Zones(), +ys: Zones(), +s: T.Touch, +t: T.Touch, h: Yes(Zones.have(xs, s)), +g: Yes(Zones.have(ys, t)), +o: Yes(Zones.are_apart(xs, ys))) -> Yes(T.Touch.is_apart(s, t)):
  match xs:
    case Nil{}:
      K.ff(Yes(T.Touch.is_apart(s, t)), h)
    case Con{+z, +rest}:
      Bo.or.case(Zone.has(z, s), Zones.have(rest, s), Yes(T.Touch.is_apart(s, t)), h, x => one.zones(ys, z, s, t, x, g, K.and.l(Zone.are_apart(z, ys), Zones.are_apart(rest, ys), o)),
        x => zones(rest, ys, s, t, x, g, K.and.r(Zone.are_apart(z, ys), Zones.are_apart(rest, ys), o)))

def one.touch(us: T.Touches(), +s: T.Touch, +xs: Zones(), +ys: Zones(), +h: Yes(Zones.have(xs, s)), g: Inside(us, ys), +o: Yes(Zones.are_apart(xs, ys))) -> T.Touches.are_apart(s, us):
  match us g:
    case Nil{} _:
      Unit{}
    case Con{+t, rest} Tuple{a, b}:
      (zones(xs, ys, s, t, h, a, o), one.touch(rest, s, xs, ys, h, b, o))

# LAW: two lanes whose zones are apart are apart
def two(ts: T.Touches(), +us: T.Touches(), +xs: Zones(), +ys: Zones(), h: Inside(ts, xs), +g: Inside(us, ys), +o: Yes(Zones.are_apart(xs, ys))) -> T.Touches.apart(ts, us):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+s, rest} Tuple{a, b}:
      (one.touch(us, s, xs, ys, a, g, o), two(rest, us, xs, ys, b, g, o))

def from(tss: List<&2, T.Touches()>, xss: List<&2, Zones()>, +ts: T.Touches(), +xs: Zones(), +h: Inside(ts, xs), g: All.inside(tss, xss), o: All.apart.from(xs, xss)) -> Or.From(ts, tss):
  match tss xss g o:
    case Nil{} Nil{} _ _:
      Unit{}
    case Nil{} Con{_, _} _ _:
      Unit{}
    case Con{+us, rest} Nil{} z _:
      Empty.absurd(Or.From(ts, Con{us, rest}), z)
    case Con{+us, rest} Con{+ys, more} Tuple{a, b} Tuple{c, d}:
      (two(ts, us, xs, ys, h, a, c), from(rest, more, ts, xs, h, b, d))

# LAW: lanes with zones of their own are apart
def apart(tss: List<&2, T.Touches()>, xss: List<&2, Zones()>, g: All.inside(tss, xss), o: All.apart(xss)) -> Or.Apart(tss):
  match tss xss g o:
    case Nil{} Nil{} _ _:
      Unit{}
    case Nil{} Con{_, _} _ _:
      Unit{}
    case Con{+us, +rest} Nil{} z _:
      Empty.absurd(Or.Apart(Con{us, rest}), z)
    case Con{+us, +rest} Con{+ys, +more} Tuple{a, +b} Tuple{c, d}:
      (from(rest, more, us, ys, a, b, c), apart(rest, more, b, d))

# Link: the numbers of the functions of a home
# ============================================
#
# A new number for the function u is there for u (at.same), and changes no other one
# (at.other). The functions are fewer than 2^32 - 1.

import Base
import ../../Names/impl.bend as Nm
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../impl.bend as Lk
import ./num_order.bend as O
import ./num_nat.bend as T
import ./num_edit.bend as E

# Bits
# ----

def and.zero(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.and(p, t, Word.zero(p)), Word.zero(p), and.zero(p, t))
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.and(p, t, Word.zero(p)), Word.zero(p), and.zero(p, t))

# whether the lowest bit is 0
def zero.is(b: Bool, +t: Word(31n)) -> {Nm.Bit.is_zero(U32{WCon{b, t}}) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), and.zero(31n, t)) : {U32.is_zero(U32{WCon{True{}, _}}) == False{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), and.zero(31n, t)) : {U32.is_zero(U32{WCon{False{}, _}}) == True{} : Bool}
      {==}

# a word without the highest bit
def Drop(n: Nat, w: Word(1n+n)) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n++p:
      match w:
        case WCon{b, t}:
          WCon{b, Drop(p, t)}

def drop.pad(n: Nat, w: Word(n)) -> {Drop(n, Word.shr.pad(n, w)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{b, v}, Drop(p, Word.shr.pad(p, t)), t, drop.pad(p, t))

def not.inj(a: Bool, b: Bool, h: {Bool.not(a) == Bool.not(b) : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Equal.sym(Bool, False{}, True{}, h)
    case False{} True{}:
      Equal.sym(Bool, True{}, False{}, h)
    case False{} False{}:
      {==}

def Bits(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def shr.bits(v: Word(32n), w: Word(32n), z: {Nm.Bit.is_zero(U32{v}) == Nm.Bit.is_zero(U32{w}) : Bool}, h: {U32.shr(U32{v}) == U32.shr(U32{w}) : U32}) -> {U32{v} == U32{w} : U32}:
  match v w:
    case WCon{+a, +s} WCon{+b, +t}:
      +ab = not.inj(a, b, Equal.trans(Bool, Bool.not(a), Nm.Bit.is_zero(U32{WCon{a, s}}), Bool.not(b), Equal.sym(Bool, Nm.Bit.is_zero(U32{WCon{a, s}}), Bool.not(a), zero.is(a, s)),
              Equal.trans(Bool, Nm.Bit.is_zero(U32{WCon{a, s}}), Nm.Bit.is_zero(U32{WCon{b, t}}), Bool.not(b), z, zero.is(b, t))))
      +st = Equal.trans(Word(31n), s, Drop(31n, Word.shr.pad(31n, s)), t, Equal.sym(Word(31n), Drop(31n, Word.shr.pad(31n, s)), s, drop.pad(31n, s)),
              Equal.trans(Word(31n), Drop(31n, Word.shr.pad(31n, s)), Drop(31n, Word.shr.pad(31n, t)), t, Equal.cong(U32, Word(31n), u => Drop(31n, Bits(u)), U32.shr(U32{WCon{a, s}}), U32.shr(U32{WCon{b, t}}), h), drop.pad(31n, t)))
      %ab : {U32{WCon{a, s}} == U32{WCon{_, t}} : U32}
      %st : {U32{WCon{a, s}} == U32{WCon{a, _}} : U32}
      {==}

# FACT: a word is its lowest bit and the rest
def shr.inj(x: U32, y: U32, z: {Nm.Bit.is_zero(x) == Nm.Bit.is_zero(y) : Bool}, h: {U32.shr(x) == U32.shr(y) : U32}) -> {x == y : U32}:
  match x y:
    case U32{+v} U32{+w}:
      shr.bits(v, w, z, h)

# Ways
# ----

def ne.eq(+x: U32, +y: U32, +h: {U32.is_eq(x, y) == False{} : Bool}, z: {Nm.Bit.is_zero(x) == Nm.Bit.is_zero(y) : Bool}) -> {U32.is_eq(U32.shr(x), U32.shr(y)) == False{} : Bool}:
  E.not.by(U32.is_eq(U32.shr(x), U32.shr(y)), e => (%Q.eq.same(x) : {_ == False{} : Bool};
    (%Equal.sym(U32, x, y, shr.inj(x, y, z, Q.eq.of(U32.shr(x), U32.shr(y), e))) : {U32.is_eq(x, _) == False{} : Bool}; h) : {True{} == False{} : Bool}))

# the number at a way: one: it ends here; zero: it goes to the first side; s: the rest of it
def Go.if(one: Bool, zero: Bool, +s: U32, t: Ob.Fns) -> U32:
  match t:
    case Ob.Fns.none{}:
      0
    case Ob.Fns.node{n, lo, hi}:
      Ob.Fns.if(one, zero, n, u => Ob.Fns.go(lo, s), u => Ob.Fns.go(hi, s))

def put.other.if(xo: Bool, xz: Bool, yo: Bool, yz: Bool, t: Ob.Fns, +n: U32, +s: U32, go: Ob.Fns -> Ob.Fns, one: {xo == True{} : Bool} -> {yo == False{} : Bool}, ih: @+a: Ob.Fns -> {xz == yz : Bool} -> {Ob.Fns.go(go(a), s) == Ob.Fns.go(a, s) : U32}) ->
  {Go.if(yo, yz, s, Lk.Fns.put.if(xo, xz, n, t, go)) == Go.if(yo, yz, s, t) : U32}:
  match xo xz yo yz t:
    case True{} _ True{} _ _:
      K.ft({Go.if(True{}, yz, s, Lk.Fns.put.if(True{}, xz, n, t, go)) == Go.if(True{}, yz, s, t) : U32}, one({==}))
    case True{} _ False{} True{} Ob.Fns.node{_, _, _}:
      {==}
    case True{} _ False{} False{} Ob.Fns.node{_, _, _}:
      {==}
    case True{} _ False{} True{} Ob.Fns.none{}:
      {==}
    case True{} _ False{} False{} Ob.Fns.none{}:
      {==}
    case False{} True{} True{} _ Ob.Fns.node{_, _, _}:
      {==}
    case False{} True{} True{} _ Ob.Fns.none{}:
      {==}
    case False{} False{} True{} _ Ob.Fns.node{_, _, _}:
      {==}
    case False{} False{} True{} _ Ob.Fns.none{}:
      {==}
    case False{} True{} False{} True{} Ob.Fns.node{_, +a, _}:
      ih(a, {==})
    case False{} True{} False{} True{} Ob.Fns.none{}:
      ih(Ob.Fns.none{}, {==})
    case False{} True{} False{} False{} Ob.Fns.node{_, _, _}:
      {==}
    case False{} True{} False{} False{} Ob.Fns.none{}:
      {==}
    case False{} False{} False{} True{} Ob.Fns.node{_, _, _}:
      {==}
    case False{} False{} False{} True{} Ob.Fns.none{}:
      {==}
    case False{} False{} False{} False{} Ob.Fns.node{_, _, +b}:
      ih(b, {==})
    case False{} False{} False{} False{} Ob.Fns.none{}:
      ih(Ob.Fns.none{}, {==})

def go.is(t: Ob.Fns, +y: U32) -> {Ob.Fns.go(t, y) == Go.if(U32.is_eq(y, 1), Nm.Bit.is_zero(y), U32.shr(y), t) : U32}:
  match t:
    case Ob.Fns.none{}:
      {==}
    case Ob.Fns.node{_, _, _}:
      {==}

def one.ne(+x: U32, +y: U32, h: {U32.is_eq(x, y) == False{} : Bool}, e: {U32.is_eq(x, 1) == True{} : Bool}) -> {U32.is_eq(y, 1) == False{} : Bool}:
  E.not.by(U32.is_eq(y, 1), g => (%Q.eq.same(1) : {_ == False{} : Bool};
    (%Q.eq.of(x, 1, e) : {U32.is_eq(_, 1) == False{} : Bool}; (%Q.eq.of(y, 1, g) : {U32.is_eq(x, _) == False{} : Bool}; h)) : {U32.is_eq(1, 1) == False{} : Bool}))

# FACT: a number at the way x changes nothing at another way
def put.other(d: Nat, +t: Ob.Fns, +x: U32, +y: U32, +n: U32, +h: {U32.is_eq(x, y) == False{} : Bool}) -> {Ob.Fns.go(Lk.Fns.put(d, t, x, n), y) == Ob.Fns.go(t, y) : U32}:
  match d:
    case 0n:
      {==}
    case 1n++e:
      %Equal.sym(U32, Ob.Fns.go(Lk.Fns.put(1n+e, t, x, n), y), Go.if(U32.is_eq(y, 1), Nm.Bit.is_zero(y), U32.shr(y), Lk.Fns.put(1n+e, t, x, n)), go.is(Lk.Fns.put(1n+e, t, x, n), y)) : {_ == Ob.Fns.go(t, y) : U32}
      %Equal.sym(U32, Ob.Fns.go(t, y), Go.if(U32.is_eq(y, 1), Nm.Bit.is_zero(y), U32.shr(y), t), go.is(t, y)) : {Go.if(U32.is_eq(y, 1), Nm.Bit.is_zero(y), U32.shr(y), Lk.Fns.put(1n+e, t, x, n)) == _ : U32}
      put.other.if(U32.is_eq(x, 1), Nm.Bit.is_zero(x), U32.is_eq(y, 1), Nm.Bit.is_zero(y), t, n, U32.shr(y), a => Lk.Fns.put(e, a, U32.shr(x), n),
        g => one.ne(x, y, h, g), +a => z => put.other(e, a, U32.shr(x), U32.shr(y), n, ne.eq(x, y, h, z)))

# The number that was put
# -----------------------

def shr.half(+n: Nat, +h: {N.fits(32n, n) == True{} : Bool}) -> {U32.shr(U32.from_nat(n)) == U32.from_nat(Q.half(n)) : U32}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.shr(_) == U32.from_nat(Q.half(n)) : U32}
  %Equal.sym(U32, U32.from_nat(Q.half(n)), U32{N.from(32n, Q.half(n))}, N.u32.from(Q.half(n))) : {U32.shr(U32{N.from(32n, n)}) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.shr(32n, N.from(32n, n)), N.from(32n, Q.half(n)), Q.shr.one(n, 31n, h))

def put.same.if(xo: Bool, xz: Bool, t: Ob.Fns, +n: U32, +s: U32, go: Ob.Fns -> Ob.Fns, ih: {xo == False{} : Bool} -> @+a: Ob.Fns -> {Ob.Fns.go(go(a), s) == n : U32}) -> {Go.if(xo, xz, s, Lk.Fns.put.if(xo, xz, n, t, go)) == n : U32}:
  match xo xz t:
    case True{} _ Ob.Fns.node{_, _, _}:
      {==}
    case True{} _ Ob.Fns.none{}:
      {==}
    case False{} True{} Ob.Fns.node{_, +a, _}:
      ih({==}, a)
    case False{} True{} Ob.Fns.none{}:
      ih({==}, Ob.Fns.none{})
    case False{} False{} Ob.Fns.node{_, _, +b}:
      ih({==}, b)
    case False{} False{} Ob.Fns.none{}:
      ih({==}, Ob.Fns.none{})

def two.up(n: Nat, h: {Nat.is_le(1n, n) == True{} : Bool}, g: {n == 1n : Nat} -> {True{} == False{} : Bool}) -> {Nat.is_le(1n, Q.half(n)) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+0n:
      K.ft({False{} == True{} : Bool}, g({==}))
    case 1n+(1n++m):
      K.le.of_zero(Q.half(m))

def none.fits(n: Nat, -G: Type, h: {Nat.is_le(1n, n) == True{} : Bool}, g: {N.fits(0n, n) == True{} : Bool}) -> G:
  match n:
    case 0n:
      K.ff(G, h)
    case 1n+_:
      K.ff(G, g)

def half.small(n: Nat) -> {Nat.is_le(Q.half(n), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+0n:
      {==}
    case 1n+(1n++m):
      K.le.succ(Q.half(m), m, half.small(m))

# FACT: it is there. n: the way as a number
def put.same(d: Nat, +t: Ob.Fns, +n: Nat, +i: U32, +h1: {Nat.is_le(1n, n) == True{} : Bool}, +hd: {N.fits(d, n) == True{} : Bool}, +h: {N.fits(32n, n) == True{} : Bool}) -> {Ob.Fns.go(Lk.Fns.put(d, t, U32.from_nat(n), i), U32.from_nat(n)) == i : U32}:
  match d:
    case 0n:
      none.fits(n, {Ob.Fns.go(t, U32.from_nat(n)) == i : U32}, h1, hd)
    case 1n++e:
      +x = U32.from_nat(n)
      %Equal.sym(U32, Ob.Fns.go(Lk.Fns.put(1n+e, t, x, i), x), Go.if(U32.is_eq(x, 1), Nm.Bit.is_zero(x), U32.shr(x), Lk.Fns.put(1n+e, t, x, i)), go.is(Lk.Fns.put(1n+e, t, x, i), x)) : {_ == i : U32}
      put.same.if(U32.is_eq(x, 1), Nm.Bit.is_zero(x), t, i, U32.shr(x), a => Lk.Fns.put(e, a, U32.shr(x), i),
        g => +a => (%Equal.sym(U32, U32.shr(x), U32.from_nat(Q.half(n)), shr.half(n, h)) : {Ob.Fns.go(Lk.Fns.put(e, a, _, i), _) == i : U32};
          put.same(e, a, Q.half(n), i, two.up(n, h1, k => (%g : {True{} == _ : Bool}; (%Equal.sym(Nat, n, 1n, k) : {True{} == U32.is_eq(U32.from_nat(_), 1) : Bool}; {==}))), Q.fits.half(n, e, hd), N.fits.le(32n, Q.half(n), n, half.small(n), h))))

# Functions
# ---------

def Key(u: Nat) -> U32:
  U32.inc(U32.from_nat(u))

# FACT: the function u has its new number
def set.same(+t: Ob.Fns, +u: Nat, +i: U32, +h: {N.fits(32n, 1n+u) == True{} : Bool}) -> {Ob.Fns.at(Lk.Fns.set(t, u, i), u) == i : U32}:
  put.same(32n, t, 1n+u, i, K.le.of_zero(u), h, h)

# FACT: and no other one has
def set.other(+t: Ob.Fns, +u: Nat, +v: Nat, +i: U32, h: {U32.is_eq(Key(u), Key(v)) == False{} : Bool}) -> {Ob.Fns.at(Lk.Fns.set(t, u, i), v) == Ob.Fns.at(t, v) : U32}:
  put.other(32n, t, Key(u), Key(v), i, h)

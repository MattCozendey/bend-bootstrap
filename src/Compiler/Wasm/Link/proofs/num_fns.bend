# Link: the numbers of the functions of a home
# ============================================
#
# A new number for the function u is there for u (at.same), and changes no other one
# (at.other). The functions are fewer than 2^32 - 1.

import Base
import ../../../Names/impl.bend as Nm
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ./num_edit.bend as E
import ../../../../Shared/proofs/word.bend as W

# Bits
# ----

# whether the lowest bit is 0
def zero.is(b: Bool, +t: Word(31n)) -> {Nm.Bit.is_zero(U32{WCon{b, t}}) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), W.and.zero(31n, t)) : K.No(U32.is_zero(U32{WCon{b, _}}))
      {==}
    case False{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), W.and.zero(31n, t)) : K.Yes(U32.is_zero(U32{WCon{b, _}}))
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
      %drop.pad(p, t) : {WCon{b, Drop(p, Word.shr.pad(p, t))} == WCon{b, _} : Word(1n+p)}
      {==}

def shr.bits(v: Word(32n), w: Word(32n), z: {Nm.Bit.is_zero(U32{v}) == Nm.Bit.is_zero(U32{w}) : Bool}, h: {U32.shr(U32{v}) == U32.shr(U32{w}) : U32}) -> {U32{v} == U32{w} : U32}:
  match v w:
    case WCon{+a, +s} WCon{+b, +t}:
      -t1 = Drop(31n, Word.shr.pad(31n, s))
      +ab = {\{True: \{True: h2 => {==}; \{False: h2 => Equal.sym(Bool, False{}, True{}, h2); \{}}}; \{False: \{True: h2 => Equal.sym(Bool, True{}, False{}, h2); \{False: h2 => {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @h2: {Bool.not(a2) == Bool.not(b2) : Bool} -> {a2 == b2 : Bool}}(a, b, (%zero.is(a, s) : {_ == Bool.not(b) : Bool}; %zero.is(b, t) : {Nm.Bit.is_zero(U32{v}) == _ : Bool}; z))
      +st = Equal.trans(Word(31n), s, t1, t, Equal.sym(Word(31n), t1, s, drop.pad(31n, s)),
              (%drop.pad(31n, t) : {t1 == _ : Word(31n)}; Equal.cong(U32, Word(31n), u => Drop(31n, {\{U32: w2 => w2; \{}} : @u2: U32 -> Word(32n)}(u)), U32.shr(U32{v}), U32.shr(U32{w}), h)))
      %ab : {U32{v} == U32{WCon{_, t}} : U32}
      %st : {U32{v} == U32{WCon{a, _}} : U32}
      {==}

# the number at a way: one: it ends here; zero: it goes to the first side; s: the rest of it
def Go.if(one: Bool, zero: Bool, +s: U32, t: Ob.Fns) -> U32:
  match t:
    case Ob.Fns.none{}:
      0
    case Ob.Fns.node{n, lo, hi}:
      Ob.Fns.if(one, zero, n, u => Ob.Fns.go(lo, s), u => Ob.Fns.go(hi, s))

def put.other.if(xo: Bool, xz: Bool, yo: Bool, yz: Bool, t: Ob.Fns, +n: U32, +s: U32, go: Ob.Fns -> Ob.Fns, one: K.Yes(xo) -> K.No(yo), ih: @+a: Ob.Fns -> {xz == yz : Bool} -> {Ob.Fns.go(go(a), s) == Ob.Fns.go(a, s) : U32}) ->
  {Go.if(yo, yz, s, Lk.Fns.put.if(xo, xz, n, t, go)) == Go.if(yo, yz, s, t) : U32}:
  match xo xz yo yz t:
    case True{} _ True{} _ _:
      K.ft({Go.if(xo, yz, s, Lk.Fns.put.if(xo, xz, n, t, go)) == Go.if(xo, yz, s, t) : U32}, one({==}))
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
      ih(t, {==})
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
      ih(t, {==})

def go.is(t: Ob.Fns, +y: U32) -> {Ob.Fns.go(t, y) == Go.if(U32.is_eq(y, 1), Nm.Bit.is_zero(y), U32.shr(y), t) : U32}:
  match t:
    case Ob.Fns.none{}:
      {==}
    case Ob.Fns.node{_, _, _}:
      {==}

# FACT: a number at the way x changes nothing at another way
def put.other(d: Nat, +t: Ob.Fns, +x: U32, +y: U32, +n: U32, +h: K.No(U32.is_eq(x, y))) -> {Ob.Fns.go(Lk.Fns.put(d, t, x, n), y) == Ob.Fns.go(t, y) : U32}:
  match d:
    case 0n:
      {==}
    case 1n++e:
      +t2 = Lk.Fns.put(1n+e, t, x, n)
      -t1 = Go.if(U32.is_eq(y, 1), Nm.Bit.is_zero(y), U32.shr(y), t2)
      %Equal.sym(U32, Ob.Fns.go(t2, y), t1, go.is(t2, y)) : {_ == Ob.Fns.go(t, y) : U32}
      %Equal.sym(U32, Ob.Fns.go(t, y), Go.if(U32.is_eq(y, 1), Nm.Bit.is_zero(y), U32.shr(y), t), go.is(t, y)) : {t1 == _ : U32}
      put.other.if(U32.is_eq(x, 1), Nm.Bit.is_zero(x), U32.is_eq(y, 1), Nm.Bit.is_zero(y), t, n, U32.shr(y), a => Lk.Fns.put(e, a, U32.shr(x), n),
        g => E.not.by(U32.is_eq(y, 1), g2 => (%Q.eq.same(1) : K.No(_); (%Q.eq.of(x, 1, g) : K.No(U32.is_eq(_, 1)); (%Q.eq.of(y, 1, g2) : K.No(U32.is_eq(x, _)); h)) : K.No(U32.is_eq(1, 1)))), a => z => put.other(e, a, U32.shr(x), U32.shr(y), n, E.not.by(U32.is_eq(U32.shr(x), U32.shr(y)), e2 => (%Q.eq.same(x) : K.No(_); (%Equal.sym(U32, x, y, {\{U32: v => \{U32: w => z2 => h2 => shr.bits(v, w, z2, h2); \{}}; \{}} : @x2: U32 -> @y2: U32 -> @z2: {Nm.Bit.is_zero(x2) == Nm.Bit.is_zero(y2) : Bool} -> @h2: {U32.shr(x2) == U32.shr(y2) : U32} -> {x2 == y2 : U32}}(x, y, z, Q.eq.of(U32.shr(x), U32.shr(y), e2))) : K.No(U32.is_eq(x, _)); h) : K.No(True{})))))

def two.up(n: Nat, h: K.Yes(Nat.is_le(1n, n)), g: {n == 1n : Nat} -> K.No(True{})) -> K.Yes(Nat.is_le(1n, Q.half(n))):
  match n:
    case 0n:
      h
    case 1n+0n:
      K.ft(K.Yes(False{}), g({==}))
    case 1n+(1n++m):
      K.le.of_zero(Q.half(m))

def none.fits(n: Nat, -G: Type, h: K.Yes(Nat.is_le(1n, n)), g: K.Yes(N.fits(0n, n))) -> G:
  match n:
    case 0n:
      K.ff(G, h)
    case 1n+_:
      K.ff(G, g)

# FACT: it is there. n: the way as a number
def put.same(d: Nat, +t: Ob.Fns, +n: Nat, +i: U32, +h1: K.Yes(Nat.is_le(1n, n)), +hd: K.Yes(N.fits(d, n)), +h: K.Yes(N.fits(32n, n))) -> {Ob.Fns.go(Lk.Fns.put(d, t, U32.from_nat(n), i), U32.from_nat(n)) == i : U32}:
  match d:
    case 0n:
      none.fits(n, {Ob.Fns.go(t, U32.from_nat(n)) == i : U32}, h1, hd)
    case 1n++e:
      -t3 = U32.from_nat(Q.half(n))
      +x = U32.from_nat(n)
      +t1 = Lk.Fns.put(1n+e, t, x, i)
      %Equal.sym(U32, Ob.Fns.go(t1, x), Go.if(U32.is_eq(x, 1), Nm.Bit.is_zero(x), U32.shr(x), t1), go.is(t1, x)) : {_ == i : U32}
      {\{True: _ => \{Ob.Fns.node: _ => _ => _ => ih2 => {==}; \{Ob.Fns.none: ih2 => {==}; \{}}}; \{False: \{True: \{Ob.Fns.node: _ => a2 => _ => ih2 => ih2({==}, a2); \{Ob.Fns.none: ih2 => ih2({==}, Ob.Fns.none{}); \{}}}; \{False: \{Ob.Fns.node: _ => _ => b => ih2 => ih2({==}, b); \{Ob.Fns.none: ih2 => ih2({==}, Ob.Fns.none{}); \{}}}; \{}}}; \{}}} : @xo2: Bool -> @xz2: Bool -> @t2: Ob.Fns -> @ih2: (K.No(xo2) -> @+a3: Ob.Fns -> {Ob.Fns.go(Lk.Fns.put(e, a3, U32.shr(x), i), U32.shr(x)) == i : U32}) -> {Go.if(xo2, xz2, U32.shr(x), Lk.Fns.put.if(xo2, xz2, i, t2, a => Lk.Fns.put(e, a, U32.shr(x), i))) == i : U32}}(U32.is_eq(x, 1), Nm.Bit.is_zero(x), t, g => +a => (%Equal.sym(U32, U32.shr(x), t3, (%Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.shr(_) == t3 : U32}; %Equal.sym(U32, t3, U32{N.from(32n, Q.half(n))}, N.u32.from(Q.half(n))) : {U32.shr(U32{N.from(32n, n)}) == _ : U32}; (%Q.shr.one(n, 31n, h) : {U32{Word.shr(32n, N.from(32n, n))} == U32{_} : U32}; {==}))) : {Ob.Fns.go(Lk.Fns.put(e, a, _, i), _) == i : U32}; put.same(e, a, Q.half(n), i, two.up(n, h1, k => (%g : {True{} == _ : Bool}; (%Equal.sym(Nat, n, 1n, k) : {True{} == U32.is_eq(U32.from_nat(_), 1) : Bool}; {==}))), Q.fits.half(n, e, hd), N.fits.le(32n, Q.half(n), n, Q.half.le(n), h))))

# Functions
# ---------

def Key(u: Nat) -> U32:
  U32.inc(U32.from_nat(u))

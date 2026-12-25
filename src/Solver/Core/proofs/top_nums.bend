import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/half.bend as H
import ../../../Compiler/shared/wasm/word.bend as W
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/host.bend as Ho
import ../../../Compiler/shared/wasm/access.bend as A
import ../../../Compiler/shared/wasm/index.bend as Ix
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St

# Numbers of 32 bits as naturals, for the top of the proof
# ========================================================

def u_nat(x: U32) -> {U.U(U32.to_nat(x)) == x : U32}:
  match x:
    case U32{+w}:
      Equal.trans(U32, U.U(N.to(32n, w)), U32{N.from(32n, N.to(32n, w))}, U32{w}, N.u32.from(N.to(32n, w)),
        Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w)))

def nat_u(+n: Nat, +h: {N.fits(32n, n) == True{} : Bool}) -> {U32.to_nat(U.U(n)) == n : Nat}:
  Ix.to.from(n, h)

def to_inj(+x: U32, +y: U32, h: {U32.to_nat(x) == U32.to_nat(y) : Nat}) -> {x == y : U32}:
  Equal.trans(U32, x, U.U(U32.to_nat(x)), y, Equal.sym(U32, U.U(U32.to_nat(x)), x, u_nat(x)),
    (%Equal.sym(Nat, U32.to_nat(x), U32.to_nat(y), h) : {U.U(_) == y : U32}; u_nat(y)))

def not_f(a: Bool, h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

# a sum with no carry
def add_nat(+x: U32, +y: U32, h: {H.carry(x, y) == False{} : Bool}) -> K.P2({N.fits(32n, Nat.add(U32.to_nat(x), U32.to_nat(y))) == True{} : Bool}, {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}):
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  +f = not_f(N.fits(32n, Nat.add(a, b)),
    (%U.carry(a, b, A.fits.u32(x), A.fits.u32(y)) : {_ == False{} : Bool};
     %Equal.sym(U32, U.U(a), x, u_nat(x)) : {H.carry(_, U.U(b)) == False{} : Bool};
     %Equal.sym(U32, U.U(b), y, u_nat(y)) : {H.carry(x, _) == False{} : Bool};
     h : {Bool.not(N.fits(32n, Nat.add(a, b))) == False{} : Bool}))
  (f,
   (%u_nat(x) : {U32.to_nat(U32.add(_, y)) == Nat.add(a, b) : Nat};
    %u_nat(y) : {U32.to_nat(U32.add(U.U(a), _)) == Nat.add(a, b) : Nat};
    %Equal.sym(U32, U32.add(U.U(a), U.U(b)), U.U(Nat.add(a, b)), U.add(a, b)) : {U32.to_nat(_) == Nat.add(a, b) : Nat};
    nat_u(Nat.add(a, b), f) : {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}))

def add_fits(+x: U32, +y: U32, h: {H.carry(x, y) == False{} : Bool}) -> {N.fits(32n, Nat.add(U32.to_nat(x), U32.to_nat(y))) == True{} : Bool}:
  K.p2.fst({N.fits(32n, Nat.add(U32.to_nat(x), U32.to_nat(y))) == True{} : Bool}, {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}, add_nat(x, y, h))

def add_is(+x: U32, +y: U32, h: {H.carry(x, y) == False{} : Bool}) -> {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  K.p2.snd({N.fits(32n, Nat.add(U32.to_nat(x), U32.to_nat(y))) == True{} : Bool}, {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}, add_nat(x, y, h))

# x + k = z, for numbers whose sum has no carry
def sum_is(+x: U32, +k: U32, +z: U32, h: {H.carry(x, k) == False{} : Bool}, e: {U32.add(x, k) == z : U32}) -> {U32.to_nat(z) == Nat.add(U32.to_nat(x), U32.to_nat(k)) : Nat}:
  %e : {U32.to_nat(_) == Nat.add(U32.to_nat(x), U32.to_nat(k)) : Nat}
  add_is(x, k, h)

def lt_add(a: Nat, b: Nat, +k: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(k, a), Nat.add(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      lt_add(a, b, p, h)

def le_lt(a: Nat, b: Nat, c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case a b 0n:
      K.ff({Nat.is_lt(a, 0n) == True{} : Bool}, (%g : {False{} == _ : Bool}; K.lt.zero({False{} == Nat.is_lt(b, 0n) : Bool}, b, g)))
    case 0n _ 1n+_:
      {==}
    case 1n+a 0n 1n+c:
      K.ff({Nat.is_lt(1n+a, 1n+c) == True{} : Bool}, h)
    case 1n+a 1n+b 1n+c:
      le_lt(a, b, c, h, g)

# Stamps
# ------

# the next even number after n + 1
def Even2(+n: Nat) -> Nat:
  2n+Nat.double(Q.half(n))

def even_and(+n: Nat) -> {U32.and(U.U(n), 4294967294) == U.U(Nat.double(Q.half(n))) : U32}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.and(_, 4294967294) == U.U(Nat.double(Q.half(n))) : U32}
  %Equal.sym(U32, U.U(Nat.double(Q.half(n))), U32{N.from(32n, Nat.double(Q.half(n)))}, N.u32.from(Nat.double(Q.half(n)))) : {U32.and(U32{N.from(32n, n)}, 4294967294) == _ : U32}
  %Equal.sym(Word(32n), N.from(32n, n), WCon{Q.odd(n), N.from(31n, Q.half(n))}, Q.from.half(n, 31n)) : {U32.and(U32{_}, 4294967294) == U32{N.from(32n, Nat.double(Q.half(n)))} : U32}
  %Equal.sym(Word(32n), N.from(32n, Nat.double(Q.half(n))), WCon{False{}, N.from(31n, Q.half(n))}, Q.from.double(Q.half(n), 31n)) : {U32.and(U32{WCon{Q.odd(n), N.from(31n, Q.half(n))}}, 4294967294) == U32{_} : U32}
  %Equal.sym(Bool, Bool.and(Q.odd(n), False{}), False{}, K.and.f(Q.odd(n))) : {U32{WCon{_, Word.and(31n, N.from(31n, Q.half(n)), W.ones(31n))}} == U32{WCon{False{}, N.from(31n, Q.half(n))}} : U32}
  Equal.cong(Word(31n), U32, t => U32{WCon{False{}, t}}, Word.and(31n, N.from(31n, Q.half(n)), W.ones(31n)), N.from(31n, Q.half(n)), W.and.ones(31n, N.from(31n, Q.half(n))))

def lt_even(n: Nat) -> {Nat.is_lt(n, Even2(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++p:
      lt_even(p)

def even_le(n: Nat) -> {Nat.is_le(Nat.double(Q.half(n)), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++p:
      even_le(p)

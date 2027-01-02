# The engine: the numbers of a home
# =================================
#
# The key of the function u in the numbers of a home is 1 + u in 32 bits. So for any u, however
# large, there is a small one with the same key, or the key is 0 and there is nothing (key).

import Base
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/nat.bend as T
import ../../../Shared/proofs/split.bend as By

def Key(u: Nat) -> U32:
  U32.inc(U32.from_nat(u))

# a small number with the key x, or x is 0
def Small(+x: U32) -> Data:
  Either<&2, &2, {x == 0 : U32}, Sigma<&2, &2, Nat, w => K.P2({Key(w) == x : U32}, {N.fits(32n, 1n+w) == True{} : Bool})>>

def go.zero(f: Ob.Fns) -> {Ob.Fns.go(f, 0) == 0 : U32}:
  match f:
    case Ob.Fns.none{}:
      {==}
    case Ob.Fns.node{_, +lo, _}:
      go.zero(lo)

# FACT
def small(+x: U32) -> Small(x):
  By.nat.of(U32.to_nat(x), n => Small(x), +e => Inl{Equal.trans(U32, x, U32.from_nat(U32.to_nat(x)), 0, Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, T.from.to(x)), Equal.cong(Nat, U32, m => U32.from_nat(m), U32.to_nat(x), 0n, e))}, +w => +e => Inr{(w, (Equal.trans(U32, U32.from_nat(1n+w), U32.from_nat(U32.to_nat(x)), x, Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32.from_nat(1n+w), Equal.cong(Nat, U32, m => U32.from_nat(m), U32.to_nat(x), 1n+w, e)), T.from.to(x)), (%e : {N.fits(32n, _) == True{} : Bool}; T.to.fits(x))))})

# FACT: two homes with the same numbers for all small u have the same ones for each u
def agree(+f: Ob.Fns, +g: Ob.Fns, +u: Nat, h: @+w: Nat -> {N.fits(32n, 1n+w) == True{} : Bool} -> {Ob.Fns.at(f, w) == Ob.Fns.at(g, w) : U32}) -> {Ob.Fns.at(f, u) == Ob.Fns.at(g, u) : U32}:
  {\{Inl: e => (%Equal.sym(U32, Key(u), 0, e) : {Ob.Fns.go(f, _) == Ob.Fns.go(g, _) : U32}; Equal.trans(U32, Ob.Fns.go(f, 0), 0, Ob.Fns.go(g, 0), go.zero(f), Equal.sym(U32, Ob.Fns.go(g, 0), 0, go.zero(g)))); \{Inr: \{Tuple: +w2 => \{Tuple: e => k => (%e : {Ob.Fns.go(f, _) == Ob.Fns.go(g, _) : U32}; h(w2, k)); \{}}; \{}}; \{}}} : @s2: Small(Key(u)) -> {Ob.Fns.go(f, Key(u)) == Ob.Fns.go(g, Key(u)) : U32}}(small(Key(u)))

# Link: the numbers that the host looks at
# ========================================
#
# length: the host counts the bytes of the input, up to 2^32. no_address: the word of an
# address is not the one that says that there is no memory.

import Base
import ../../../../Wasm/impl.bend as Wm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ./rel.bend as Re
import ../../../../Shared/proofs/split.bend as By

# The largest number
# ------------------

# The length of the input
# -----------------------

def Len(xs: Re.Bs()) -> Nat:
  List.length(&2, Word(8n), xs)

# n in 32 bits, when it fits
def Number(ok: Bool, n: Nat) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      Some{U.U(n)}
    case False{}:
      None{}

def go(xs: Re.Bs(), +c: Nat, +h: {N.fits(32n, c) == True{} : Bool}) -> {Wm.Wasm.length32.go(xs, U.U(c)) == Number(N.fits(32n, Nat.add(Len(xs), c)), Nat.add(Len(xs), c)) : Maybe<&2, U32>}:
  match xs:
    case Nil{}:
      %Equal.sym(Bool, N.fits(32n, c), True{}, h) : {Some{U.U(c)} == Number(_, c) : Maybe<&2, U32>}
      {==}
    case Con{_, +rest}:
      %K.add.succ(Len(rest), c) : {Wm.Wasm.length32.if(U32.is_eq(U.U(c), 4294967295), u => Wm.Wasm.length32.go(rest, U.U(1n+c))) == Number(N.fits(32n, _), _) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_eq(U.U(c), 4294967295), Bool.not(N.fits(32n, 1n+c)), By.bool(U32.is_eq(U.U(c), 4294967295), a => @h2: {Bool.not(a) == N.fits(32n, 1n+c) : Bool} -> {a == Bool.not(N.fits(32n, 1n+c)) : Bool}, h2 => (%h2 : {True{} == Bool.not(_) : Bool}; {==}), h2 => (%h2 : {False{} == Bool.not(_) : Bool}; {==}))((+f = N.full(32n, N.from(32n, c)); %Equal.sym(U32, U.U(c), U32{N.from(32n, c)}, N.u32.from(c)) : {Bool.not(U32.is_eq(_, 4294967295)) == N.fits(32n, 1n+c) : Bool}; %Equal.sym(Cmp, Word.cmp(32n, N.from(32n, c), W.ones(32n)), Bool.pick(Cmp, f, EQ{}, LT{}), Q.lt.ones(32n, N.from(32n, c))) : {Bool.not(Cmp.is_eq(_)) == N.fits(32n, 1n+c) : Bool}; %Equal.sym(Bool, Cmp.is_eq(Bool.pick(Cmp, f, EQ{}, LT{})), f, By.bool(f, b4 => {Cmp.is_eq(Bool.pick(Cmp, b4, EQ{}, LT{})) == b4 : Bool}, {==}, {==})) : {Bool.not(_) == N.fits(32n, 1n+c) : Bool}; Q.full.next(f, c, 32n, h, {==})))) :
        {Wm.Wasm.length32.if(_, u => Wm.Wasm.length32.go(rest, U.U(1n+c))) == Number(N.fits(32n, Nat.add(Len(rest), 1n+c)), Nat.add(Len(rest), 1n+c)) : Maybe<&2, U32>}
      By.bool.of(N.fits(32n, 1n+c), b => {Wm.Wasm.length32.if(Bool.not(b), u2 => Wm.Wasm.length32.go(rest, U.U(1n+c))) == Number(N.fits(32n, Nat.add(Len(rest), 1n+c)), Nat.add(Len(rest), 1n+c)) : Maybe<&2, U32>}, +e4 => go(rest, 1n+c, e4), +e4 => (+m = Nat.add(Len(rest), 1n+c); By.bool.of(N.fits(32n, m), b2 => {None{} == Number(b2, m) : Maybe<&2, U32>}, +e2 => K.ft({None{} == Number(True{}, m) : Maybe<&2, U32>}, Equal.trans(Bool, True{}, N.fits(32n, m), False{}, Equal.sym(Bool, N.fits(32n, m), True{}, e2), By.bool(N.fits(32n, m), b3 => @+e3: {N.fits(32n, Nat.add(Len(rest), 1n+c)) == b3 : Bool} -> {b3 == False{} : Bool}, +e3 => Equal.trans(Bool, True{}, N.fits(32n, 1n+c), False{}, Equal.sym(Bool, N.fits(32n, 1n+c), True{}, N.fits.part(Len(rest), 32n, 1n+c, e3)), e4), +e3 => {==})({==}))), +e2 => {==})))

def length(+xs: Re.Bs()) -> {Wm.Wasm.length32(xs) == Number(N.fits(32n, Len(xs)), Len(xs)) : Maybe<&2, U32>}:
  %K.add.zero(Len(xs)) : {Wm.Wasm.length32(xs) == Number(N.fits(32n, _), _) : Maybe<&2, U32>}
  go(xs, 0n, {==})

# No address
# ----------

def bit0(x: U32) -> Bool:
  match x:
    case U32{WCon{b, _}}:
      b

def even(x: U32) -> {bit0(U32.shln(x, 3n)) == False{} : Bool}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# 8 x is not 2^32 - 1
def no_address(+x: U32) -> {U32.is_eq(U32.shln(x, 3n), 4294967295) == False{} : Bool}:
  By.bool.of(U32.is_eq(U32.shln(x, 3n), 4294967295), b => {b == False{} : Bool}, e => K.ft({True{} == False{} : Bool}, (%Q.eq.of(U32.shln(x, 3n), 4294967295, e) : {bit0(_) == False{} : Bool}; even(x) : {bit0(4294967295) == False{} : Bool})), e => {==})

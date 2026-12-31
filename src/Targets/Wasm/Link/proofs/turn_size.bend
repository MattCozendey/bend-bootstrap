# Link: the numbers that the host looks at
# ========================================
#
# length: the host counts the bytes of the input, up to 2^32. no_address: the word of an
# address is not the one that says that there is no memory.

import Base
import ../../Model/impl.bend as Wm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ./rel.bend as Re
import ../../../../Shared/proofs/nums.bend as Nu

# The largest number
# ------------------

def full.eq(b: Bool) -> {Cmp.is_eq(Bool.pick(Cmp, b, EQ{}, LT{})) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def top.eq(+n: Nat, +h: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {Bool.not(U32.is_eq(U.U(n), 4294967295)) == N.fits(Nu.n32(), 1n+n) : Bool}:
  +f = N.full(Nu.n32(), N.from(Nu.n32(), n))
  %Equal.sym(U32, U.U(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {Bool.not(U32.is_eq(_, 4294967295)) == N.fits(Nu.n32(), 1n+n) : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), N.from(Nu.n32(), n), W.ones(Nu.n32())), Bool.pick(Cmp, f, EQ{}, LT{}), Q.lt.ones(Nu.n32(), N.from(Nu.n32(), n))) : {Bool.not(Cmp.is_eq(_)) == N.fits(Nu.n32(), 1n+n) : Bool}
  %Equal.sym(Bool, Cmp.is_eq(Bool.pick(Cmp, f, EQ{}, LT{})), f, full.eq(f)) : {Bool.not(_) == N.fits(Nu.n32(), 1n+n) : Bool}
  Q.full.next(f, n, Nu.n32(), h, {==})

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

def number.no(b: Bool, -n: Nat, +m: Nat, +e: {N.fits(Nu.n32(), m) == b : Bool}, h: {N.fits(Nu.n32(), m) == False{} : Bool}) -> {None{} == Number(b, n) : Maybe<&2, U32>}:
  match b:
    case True{}:
      K.ft({None{} == Number(True{}, n) : Maybe<&2, U32>}, Equal.trans(Bool, True{}, N.fits(Nu.n32(), m), False{}, Equal.sym(Bool, N.fits(Nu.n32(), m), True{}, e), h))
    case False{}:
      {==}

def past.no(b: Bool, +d: Nat, +n: Nat, h: {N.fits(Nu.n32(), n) == False{} : Bool}, +e: {N.fits(Nu.n32(), Nat.add(d, n)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, N.fits(Nu.n32(), n), False{}, Equal.sym(Bool, N.fits(Nu.n32(), n), True{}, N.fits.part(d, Nu.n32(), n, e)), h)

def not.of(a: Bool, -b: Bool, h: {Bool.not(a) == b : Bool}) -> {a == Bool.not(b) : Bool}:
  match a:
    case True{}:
      %h : {True{} == Bool.not(_) : Bool}
      {==}
    case False{}:
      %h : {False{} == Bool.not(_) : Bool}
      {==}

# one more byte. b: whether the count of it fits
def go.if(b: Bool, +rest: Re.Bs(), +c: Nat, +e: {N.fits(Nu.n32(), 1n+c) == b : Bool}, ih: {N.fits(Nu.n32(), 1n+c) == True{} : Bool} -> {Wm.Wasm.length32.go(rest, U.U(1n+c)) == Number(N.fits(Nu.n32(), Nat.add(Len(rest), 1n+c)), Nat.add(Len(rest), 1n+c)) : Maybe<&2, U32>}) ->
  {Wm.Wasm.length32.if(Bool.not(b), u => Wm.Wasm.length32.go(rest, U.U(1n+c))) == Number(N.fits(Nu.n32(), Nat.add(Len(rest), 1n+c)), Nat.add(Len(rest), 1n+c)) : Maybe<&2, U32>}:
  match b:
    case True{}:
      ih(e)
    case False{}:
      +m = Nat.add(Len(rest), 1n+c)
      number.no(N.fits(Nu.n32(), m), m, m, {==}, past.no(N.fits(Nu.n32(), m), Len(rest), 1n+c, e, {==}))

def go(xs: Re.Bs(), +c: Nat, +h: {N.fits(Nu.n32(), c) == True{} : Bool}) -> {Wm.Wasm.length32.go(xs, U.U(c)) == Number(N.fits(Nu.n32(), Nat.add(Len(xs), c)), Nat.add(Len(xs), c)) : Maybe<&2, U32>}:
  match xs:
    case Nil{}:
      %Equal.sym(Bool, N.fits(Nu.n32(), c), True{}, h) : {Some{U.U(c)} == Number(_, c) : Maybe<&2, U32>}
      {==}
    case Con{_, +rest}:
      %K.add.succ(Len(rest), c) : {Wm.Wasm.length32.if(U32.is_eq(U.U(c), 4294967295), u => Wm.Wasm.length32.go(rest, U.U(1n+c))) == Number(N.fits(Nu.n32(), _), _) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_eq(U.U(c), 4294967295), Bool.not(N.fits(Nu.n32(), 1n+c)), not.of(U32.is_eq(U.U(c), 4294967295), N.fits(Nu.n32(), 1n+c), top.eq(c, h))) :
        {Wm.Wasm.length32.if(_, u => Wm.Wasm.length32.go(rest, U.U(1n+c))) == Number(N.fits(Nu.n32(), Nat.add(Len(rest), 1n+c)), Nat.add(Len(rest), 1n+c)) : Maybe<&2, U32>}
      go.if(N.fits(Nu.n32(), 1n+c), rest, c, {==}, e => go(rest, 1n+c, e))

def length(+xs: Re.Bs()) -> {Wm.Wasm.length32(xs) == Number(N.fits(Nu.n32(), Len(xs)), Len(xs)) : Maybe<&2, U32>}:
  %K.add.zero(Len(xs)) : {Wm.Wasm.length32(xs) == Number(N.fits(Nu.n32(), _), _) : Maybe<&2, U32>}
  go(xs, 0n, {==})

# No address
# ----------

def bit0(x: U32) -> Bool:
  match x:
    case U32{WCon{b, _}}:
      b

def even(x: U32) -> {bit0(U32.shln(x, 3n)) == False{} : Bool}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def no_address.of(b: Bool, +x: U32, e: {U32.is_eq(U32.shln(x, 3n), 4294967295) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, (%Q.eq.of(U32.shln(x, 3n), 4294967295, e) : {bit0(_) == False{} : Bool}; even(x) : {bit0(4294967295) == False{} : Bool}))

# 8 x is not 2^32 - 1
def no_address(+x: U32) -> {U32.is_eq(U32.shln(x, 3n), 4294967295) == False{} : Bool}:
  no_address.of(U32.is_eq(U32.shln(x, 3n), 4294967295), x, {==})

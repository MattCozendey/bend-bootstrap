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
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/u32.bend as U3
import ./equal.bend as Sequal

# The largest number
# ------------------

# The length of the input
# -----------------------

# n in 32 bits, when it fits
def Number(ok: Bool, n: Nat) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      Some{U.U(n)}
    case False{}:
      None{}

def go(xs: Re.Bs(), +c: Nat, +h: K.Yes(N.fits(32n, c))) -> {Wm.Wasm.length32.go(xs, U.U(c)) == Number(N.fits(32n, Nat.add(Sd.Name.len(xs), c)), Nat.add(Sd.Name.len(xs), c)) : Maybe<&2, U32>}:
  match xs:
    case Nil{}:
      %Equal.sym(Bool, N.fits(32n, c), True{}, h) : {Some{U.U(c)} == Number(_, c) : Maybe<&2, U32>}
      {==}
    case Con{_, +rest}:
      -t3 = Wm.Wasm.length32.go(rest, U.U(1n+c))
      -t2 = N.fits(32n, Nat.add(Sd.Name.len(rest), 1n+c))
      -t4 = Number(t2, Nat.add(Sd.Name.len(rest), 1n+c))
      +t1 = N.fits(32n, 1n+c)
      %K.add.succ(Sd.Name.len(rest), c) : {Wm.Wasm.length32.if(U32.is_eq(U.U(c), 4294967295), u => t3) == Number(N.fits(32n, _), _) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_eq(U.U(c), 4294967295), Bool.not(t1), By.bool(U32.is_eq(U.U(c), 4294967295), a => @h2: {Bool.not(a) == t1 : Bool} -> {a == Bool.not(t1) : Bool}, h2 => (%h2 : {True{} == Bool.not(_) : Bool}; {==}), h2 => (%h2 : {False{} == Bool.not(_) : Bool}; {==}))((+f = N.full(32n, N.from(32n, c)); %Equal.sym(U32, U.U(c), U32{N.from(32n, c)}, N.u32.from(c)) : {Bool.not(U32.is_eq(_, 4294967295)) == t1 : Bool}; %Equal.sym(Cmp, Word.cmp(32n, N.from(32n, c), W.ones(32n)), Bool.pick(Cmp, f, EQ{}, LT{}), Q.lt.ones(32n, N.from(32n, c))) : {Bool.not(Cmp.is_eq(_)) == t1 : Bool}; %Equal.sym(Bool, Cmp.is_eq(Bool.pick(Cmp, f, EQ{}, LT{})), f, By.bool(f, b4 => {Cmp.is_eq(Bool.pick(Cmp, b4, EQ{}, LT{})) == b4 : Bool}, {==}, {==})) : {Bool.not(_) == t1 : Bool}; Q.full.next(f, c, 32n, h, {==})))) :
        {Wm.Wasm.length32.if(_, u => t3) == t4 : Maybe<&2, U32>}
      By.bool.of(t1, b => {Wm.Wasm.length32.if(Bool.not(b), u2 => t3) == t4 : Maybe<&2, U32>}, +e4 => go(rest, 1n+c, e4), e4 => (+m = Nat.add(Sd.Name.len(rest), 1n+c); By.bool.of(N.fits(32n, m), b2 => {None{} == Number(b2, m) : Maybe<&2, U32>}, +e2 => K.ft({None{} == Number(True{}, m) : Maybe<&2, U32>}, (%e2 : {_ == False{} : Bool}; By.bool(N.fits(32n, m), b3 => @+e3: {t2 == b3 : Bool} -> K.No(b3), +e3 => (%N.fits.part(Sd.Name.len(rest), 32n, 1n+c, e3) : {_ == False{} : Bool}; e4), e3 => {==})({==}))), e2 => {==})))

# Link: the code of arithmetic
# ============================
#
# A number is in the low half of its word, and the high half says its kind. The operations
# on Nats give none{} when 32 bits do not hold the result.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/num/int.bend as In
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/amount.bend as Am
import ../../../../Shared/proofs/limits.bend as Lm
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./place.bend as Pc
import ./sim_op.bend as Op
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../Spirv/Link/proofs/terms.bend as Te

# Nats
# ----

# the halves of the Nat m, or of none{}
def Nh(b: Bool) -> U32:
  Bool.pick(U32, b, 2064, 4294967295)

def Nl(b: Bool, m: Nat) -> U32:
  Bool.pick(U32, b, U32.from_nat(m), 4294967295)

def Sum.hi(+a: Nat, +y: U32) -> U32:
  +k = H.carry(U32.from_nat(a), y)
  Bool.pick(U32, U32.is_eq(H.plus(2064, 0, k), 2064), H.plus(2064, 0, k), 4294967295)

def Sum.lo(+a: Nat, +y: U32) -> U32:
  Bool.pick(U32, U32.is_eq(H.plus(2064, 0, H.carry(U32.from_nat(a), y)), 2064), U32.add(U32.from_nat(a), y), 4294967295)

def sum.of(+a: Nat, +c: Nat, +y: U32, +ey: {y == U32.from_nat(c) : U32}, +fa: K.Yes(N.fits(32n, a)), +fc: K.Yes(N.fits(32n, c))) ->
  K.P2({Sum.hi(a, y) == Nh(Nt.Nat.fits(Nat.add(a, c))) : U32}, {Sum.lo(a, y) == Nl(Nt.Nat.fits(Nat.add(a, c)), Nat.add(a, c)) : U32}):
  +t3 = H.carry(U.U(a), U.U(c))
  -t2 = Sum.lo(a, U.U(c))
  -t1 = Sum.hi(a, U.U(c))
  +m = Nat.add(a, c)
  %Equal.sym(U32, y, U.U(c), ey) : K.P2({Sum.hi(a, _) == Nh(Nt.Nat.fits(m)) : U32}, {Sum.lo(a, _) == Nl(Nt.Nat.fits(m), m) : U32})
  %Equal.sym(Bool, Nt.Nat.fits(m), N.fits(32n, m), Lm.fits.eq(m)) : K.P2({t1 == Nh(_) : U32}, {t2 == Nl(_, m) : U32})
  %U.not.not(N.fits(32n, m)) : K.P2({t1 == Nh(_) : U32}, {t2 == Nl(_, m) : U32})
  %U.carry(a, c, fa, fc) : K.P2({t1 == Nh(Bool.not(_)) : U32}, {t2 == Nl(Bool.not(_), m) : U32})
  %U.add(a, c) : K.P2({t1 == Nh(Bool.not(t3)) : U32}, {t2 == Bool.pick(U32, Bool.not(t3), _, 4294967295) : U32})
  By.bool(t3, k => K.P2({Bool.pick(U32, U32.is_eq(H.plus(2064, 0, k), 2064), H.plus(2064, 0, k), 4294967295) == Nh(Bool.not(k)) : U32}, {Bool.pick(U32, U32.is_eq(H.plus(2064, 0, k), 2064), U32.add(U.U(a), U.U(c)), 4294967295) == Bool.pick(U32, Bool.not(k), U32.add(U.U(a), U.U(c)), 4294967295) : U32}), ({==}, {==}), ({==}, {==}))

def nat_pred(+p: Pc.Pl, +ps: Pc.Is(), +a: Nat, +f: K.Yes(N.fits(32n, 1n+a)), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(1n+a)}, st}, h, l, ps, 2064, U32.from_nat(a), st):
  -t2 = Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps)
  +t1 = H.minus(2064, 0, U32.is_ge(U32.from_nat(1n+a), 1))
  Op.as(p, t2, Con{Fg.El.w{2064, U32.from_nat(1n+a)}, st}, h, l, ps, st, t1, U32.sub(U32.from_nat(1n+a), 1), 2064, U32.from_nat(a), (%Equal.sym(Bool, U32.is_ge(U.U(1n+a), 1), True{}, (%Equal.sym(Cmp, U32.cmp(U.U(1n+a), U.U(1n)), Nat.cmp(1n+a, 1n), U.cmp(1n+a, 1n, f, {==})) : K.Yes(Cmp.is_ge(_)); By.nat(a, a2 => K.Yes(Cmp.is_ge(Nat.cmp(a2, 0n))), {==}, _ => {==}))) : {H.minus(2064, 0, _) == 2064 : U32}; {==} : {t1 == 2064 : U32}), U321.succ.pred(a),
    Pc.frag(p, t2, ps, [Fg.Fr.as{C.As.i64{0, 1}}, Fg.as.sub()], Con{Fg.El.w{2064, U32.from_nat(1n+a)}, st}, h, l, Con{Fg.El.w{t1, U32.sub(U32.from_nat(1n+a), 1)}, st}, h, l, r, {==}, {==}))

# a - c, or 0
def Diff.hi(+a: Nat, +c: Nat) -> U32:
  U32.or(Bool.pick(U32, In.Int.is_ge_s(64n, H.W64(H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))), Te.sub.of2(a, c)), H.W64(0, 0)), H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))), 0), 2064)

def Diff.lo(+a: Nat, +c: Nat) -> U32:
  U32.or(Bool.pick(U32, In.Int.is_ge_s(64n, H.W64(H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(c))), Te.sub.of2(a, c)), H.W64(0, 0)), Te.sub.of2(a, c), 0), 0)

# a product of 64 bits, or none{}
def Prod(x: U32, y: U32) -> Word(64n):
  Word.mul(64n, H.W64(0, x), H.W64(0, y))

def low.mid(+p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Put.low(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, 0, lx, st):
  Op.as(p, Em.Put.low(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, U32.and(hx, 0), U32.and(lx, 4294967295), 0, lx, H.u32.and.zero(hx), H.u32.and.ones(lx),
    Pc.frag(p, Em.Put.low(ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.as.and()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{U32.and(hx, 0), U32.and(lx, 4294967295)}, st}, h, l, r, {==}, {==}))

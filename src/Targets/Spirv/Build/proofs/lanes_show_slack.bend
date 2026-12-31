# lanes: both halves of the place where an old space moves
# ========================================================
#
# Freeze of ../../Machine/group.bend writes for the registers to and full the end o of the old space and the slack behind it, as 64 bits: the low half is the sum, and the high half says whether the sum passed 2^32. So the registers have the exact place, also when the memory ends near 2^32.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/eight.bend as Ei
import ../../../../Shared/proofs/bools.bend as Bs
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../shared/proofs/word.bend as Wp
import ../../Code/impl.bend as Cd
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/boot.bend as Bo
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp

# the high half, as the code asks it. o: the end of the old space in bytes
def Carry(+o: U32) -> U32:
  Me.Bit(U32.is_lt(U32.add(o, Cc.Slack8()), Cc.Slack8()))

# the place in words
def Place(+o: Nat) -> Nat:
  Nat.add(U32.to_nat(G.Slack()), o)

def k.is() -> {U32.to_nat(G.Slack()) == Mn.T(16n, 1n) : Nat}:
  Bo.u32.to_nat.pow2(16n, {==})

def k.bytes() -> {Gr.U(Mn.T(3n, U32.to_nat(G.Slack()))) == Cc.Slack8() : U32}:
  %Equal.sym(Nat, U32.to_nat(G.Slack()), Mn.T(16n, 1n), k.is()) : {Gr.U(Mn.T(3n, _)) == Cc.Slack8() : U32}
  %Mn.left(3n, Mn.T(16n, 1n)) : {_ == Cc.Slack8() : U32}
  %Mn.left(16n, 1n) : {O.Left(_, 3n) == Cc.Slack8() : U32}
  {==}

def k.fits() -> {N.fits(31n, U32.to_nat(G.Slack())) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(G.Slack()), Mn.T(16n, 1n), k.is()) : {N.fits(31n, _) == True{} : Bool}
  Dou.fits.times2(16n, 15n, 1n, {==})

def k.fits8() -> {N.fits(32n, Mn.T(3n, U32.to_nat(G.Slack()))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(G.Slack()), Mn.T(16n, 1n), k.is()) : {N.fits(32n, Mn.T(3n, _)) == True{} : Bool}
  Dou.fits.times2(3n, 29n, Mn.T(16n, 1n), Dou.fits.times2(16n, 13n, 1n, {==}))

def o.fits(+o: Nat, +h: Mn.Near(o)) -> {N.fits(31n, o) == True{} : Bool}:
  Q.fits.unbit(False{}, o, 31n, N.fits.le(32n, Nat.double(o), Mn.T(2n, Nat.double(o)), Ei.up(2n, Nat.double(o)), Mp.fits8(o, h)))

def place.fits(+o: Nat, +h: Mn.Near(o)) -> {N.fits(32n, Place(o)) == True{} : Bool}:
  Su.fits.sum(U32.to_nat(G.Slack()), o, 31n, k.fits(), o.fits(o, h))

def bit(c: Bool) -> {H.plus(0, 0, c) == Me.Bit(c) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def asked(+a: U32, +b: U32) -> {U32.is_lt(U32.add(a, b), b) == H.carry(a, b) : Bool}:
  +c = H.carry(a, b)
  +g = U32.is_ge(U32.add(a, b), b)
  Equal.trans(Bool, U32.is_lt(U32.add(a, b), b), Bool.not(g), c, H.lt.ge(U32.cmp(U32.add(a, b), b)), (%Equal.sym(Bool, g, Bool.not(c), Su.over(a, b)) : {Bool.not(_) == c : Bool}; Bs.not.not(c)))

def top(+x: U32, +y: U32, +hi: U32, +lo: U32, +n: Nat, +m: Nat, +e: {n == m : Nat}, +w: {H.W64(x, y) == N.from(64n, n) : Word(64n)}, +v: {H.W64(hi, lo) == N.from(64n, m) : Word(64n)}) -> {x == hi : U32}:
  %H.hi.of(x, y) : {_ == hi : U32}
  %Equal.sym(Word(64n), H.W64(x, y), N.from(64n, n), w) : {H.hi(_) == hi : U32}
  %Equal.sym(Nat, n, m, e) : {H.hi(N.from(64n, _)) == hi : U32}
  %v : {H.hi(_) == hi : U32}
  H.hi.of(hi, lo)

def bits.of(+c: Bool, +x: U32, +y: U32, +lo: U32, +n: Nat, +m: Nat, +e: {n == m : Nat}, +w: {H.W64(x, y) == N.from(64n, n) : Word(64n)}, +v: {H.W64(H.plus(0, 0, c), lo) == N.from(64n, m) : Word(64n)}) -> {x == Me.Bit(c) : U32}:
  Equal.trans(U32, x, H.plus(0, 0, c), Me.Bit(c), top(x, y, H.plus(0, 0, c), lo, n, m, e, w, v), bit(c))

def bits.as(+c: Bool, +d: Bool, +x: U32, +e: {d == c : Bool}, h: {x == Me.Bit(c) : U32}) -> {x == Me.Bit(d) : U32}:
  %Equal.sym(Bool, d, c, e) : {x == Me.Bit(_) : U32}
  h

# x, y: the two halves of 8 t, and a, b: the bytes
def halves(+x: U32, +y: U32, +n8: Nat, +a: Nat, +b: Nat, +ua: U32, +ub: U32, +ea: {Su.U(a) == ua : U32}, +eb: {Su.U(b) == ub : U32}, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}, +e8: {n8 == Nat.add(a, b) : Nat}, +w: {H.W64(x, y) == N.from(64n, n8) : Word(64n)}) -> {x == Me.Bit(U32.is_lt(U32.add(ua, ub), ub)) : U32}:
  %ea : {x == Me.Bit(U32.is_lt(U32.add(_, ub), ub)) : U32}
  %eb : {x == Me.Bit(U32.is_lt(U32.add(Su.U(a), _), _)) : U32}
  bits.as(H.carry(Su.U(a), Su.U(b)), U32.is_lt(U32.add(Su.U(a), Su.U(b)), Su.U(b)), x, asked(Su.U(a), Su.U(b)), bits.of(H.carry(Su.U(a), Su.U(b)), x, y, U32.add(Su.U(a), Su.U(b)), n8, Nat.add(a, b), e8, w, Su.sum64(a, b, ha, hb)))

def eights(+k: Nat, +o: Nat) -> {Mn.T(3n, Nat.add(k, o)) == Nat.add(Mn.T(3n, o), Mn.T(3n, k)) : Nat}:
  Equal.trans(Nat, Mn.T(3n, Nat.add(k, o)), Nat.add(Mn.T(3n, k), Mn.T(3n, o)), Nat.add(Mn.T(3n, o), Mn.T(3n, k)), Ex.times2.add(3n, k, o), K.add.comm(Mn.T(3n, k), Mn.T(3n, o)))

def same.u(+n: Nat, +x: U32, h: {Gr.U(n) == x : U32}) -> {Su.U(n) == x : U32}:
  Equal.trans(U32, Su.U(n), Gr.U(n), x, N.u32.from(n), h)

# LEMMA
def high.of(+k: Nat, +s8: U32, +o: Nat, +h: Mn.Near(o), +ft: {N.fits(32n, Nat.add(k, o)) == True{} : Bool}, +fk: {N.fits(32n, Mn.T(3n, k)) == True{} : Bool}, +ek: {Gr.U(Mn.T(3n, k)) == s8 : U32}) -> {U32.shrn(Su.U(Nat.add(k, o)), Nu.n29()) == Me.Bit(U32.is_lt(U32.add(S.Bytes(o), s8), s8)) : U32}:
  halves(U32.shrn(Su.U(Nat.add(k, o)), Nu.n29()), U32.shln(Su.U(Nat.add(k, o)), 3n), Mn.T(3n, Nat.add(k, o)), Mn.T(3n, o), Mn.T(3n, k), S.Bytes(o), s8, same.u(Mn.T(3n, o), S.Bytes(o), Equal.sym(U32, S.Bytes(o), Gr.U(Mn.T(3n, o)), Mn.bytes(o))), same.u(Mn.T(3n, k), s8, ek), Mp.fits8(o, h), fk, eights(k, o), Ei.word(Nat.add(k, o), ft))

def high(+o: Nat, +h: Mn.Near(o)) -> {U32.shrn(Su.U(Place(o)), Nu.n29()) == Carry(S.Bytes(o)) : U32}:
  high.of(U32.to_nat(G.Slack()), Cc.Slack8(), o, h, place.fits(o, h), k.fits8(), k.bytes())

def is.of(n: Lr.Nums, +a: Nat, +lo: U32, +hi: U32, efit: {Nt.Nat.fits(a) == True{} : Bool}, el: {lo == Cd.Low8(a) : U32}, eh: {hi == U32.shrn(Su.U(a), Nu.n29()) : U32}) -> Lr.Is(n, Nt.Wd.adr{a}, lo, hi):
  match n:
    case Lr.Nums{_, _, _}:
      ((Equal.cong(Bool, Maybe<&2, Nt.Wd>, b => Nt.Op.fit(b, Nt.Wd.adr{a}), Nt.Nat.fits(a), True{}, efit), Unit{}), (el, eh))

# LAW: the two halves are the place
def adr(+n: Lr.Nums, +o: Nat, +h: Mn.Near(o)) -> Lr.Is(n, Nt.Wd.adr{Place(o)}, U32.add(S.Bytes(o), Cc.Slack8()), Carry(S.Bytes(o))):
  +t = Place(o)
  is.of(n, t, U32.add(S.Bytes(o), Cc.Slack8()), Carry(S.Bytes(o)), Equal.trans(Bool, Nt.Nat.fits(t), N.fits(32n, t), True{}, Wp.nat.fits.eq(t), place.fits(o, h)),
    Equal.trans(U32, U32.add(S.Bytes(o), Cc.Slack8()), S.Bytes(t), Cd.Low8(t), Mn.grows(o), Equal.sym(U32, Cd.Low8(t), S.Bytes(t), Mp.low8(t))), Equal.sym(U32, U32.shrn(Su.U(t), Nu.n29()), Carry(S.Bytes(o)), high(o, h)))

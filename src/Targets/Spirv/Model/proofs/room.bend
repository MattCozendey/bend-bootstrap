# When some bytes have room in a buffer
# =====================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/word.bend as W
import ../impl.bend as S
import ../shared/lane.bend as Ln
import ../shared/memory.bend as Mm
import ./up.bend as Up

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The word of a byte
# ------------------

def quarter.fits(+n: Nat, +h: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {N.fits(Nu.n32(), Q.half(Q.half(n))) == True{} : Bool}:
  Q.half.fits(Q.half(n), Nu.n31(), Q.half.fits(n, Nu.n31(), h))

def quarter.of(+w: Word(Nu.n32()), +n: Nat, +e: {N.from(Nu.n32(), n) == w : Word(Nu.n32())}, +h: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {N.to(Nu.n32(), Sd.Word.shr_by(Nu.n32(), 2n, w)) == Q.half(Q.half(n)) : Nat}:
  %e : {N.to(Nu.n32(), Sd.Word.shr_by(Nu.n32(), 2n, _)) == Q.half(Q.half(n)) : Nat}
  %Equal.sym(Word(Nu.n32()), Sd.Word.shr_by(Nu.n32(), 2n, N.from(Nu.n32(), n)), N.from(Nu.n32(), Q.halved(2n, n)), Q.shr(2n, n, Nu.n31(), h)) : {N.to(Nu.n32(), _) == Q.half(Q.half(n)) : Nat}
  N.fits.eq(Nu.n32(), Q.half(Q.half(n)), quarter.fits(n, h))

def quarter(a: U32) -> {U32.to_nat(Ln.U32.div4(a)) == Q.half(Q.half(U32.to_nat(a))) : Nat}:
  match a:
    case U32{+w}:
      quarter.of(w, N.to(Nu.n32(), w), Q.inc.to(Nu.n32(), w), Na.to.fits(U32{w}))

def four(+x: Nat) -> {Nat.double(Nat.double(x)) == Nat.mul(4n, x) : Nat}:
  %Equal.sym(Nat, Nat.mul(4n, x), Nat.double(Nat.mul(2n, x)), Su.mul.even(2n, x)) : {Nat.double(Nat.double(x)) == _ : Nat}
  %Equal.sym(Nat, Nat.mul(2n, x), Nat.double(Nat.mul(1n, x)), Su.mul.even(1n, x)) : {Nat.double(Nat.double(x)) == Nat.double(_) : Nat}
  %Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x)) : {Nat.double(Nat.double(x)) == Nat.double(Nat.double(_)) : Nat}
  {==}

# the number of a word whose two low bits are not set
def even(+x: Nat, +n: Nat, +e: {n == Nat.double(Nat.double(x)) : Nat}) -> {n == Nat.mul(4n, Q.half(Q.half(n))) : Nat}:
  %Equal.sym(Nat, n, Nat.double(Nat.double(x)), e) : {_ == Nat.mul(4n, Q.half(Q.half(_))) : Nat}
  %Equal.sym(Nat, Q.half(Nat.double(Nat.double(x))), Nat.double(x), Q.bit.half(False{}, Nat.double(x))) : {Nat.double(Nat.double(x)) == Nat.mul(4n, Q.half(_)) : Nat}
  %Equal.sym(Nat, Q.half(Nat.double(x)), x, Q.bit.half(False{}, x)) : {Nat.double(Nat.double(x)) == Nat.mul(4n, _) : Nat}
  four(x)

def low.zero(b: Bool, c: Bool, +t: Word(Nu.n30()), h: Yes(U32.is_eq(U32{WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), Word.zero(Nu.n30())}}}, 0))) ->
  {U32.to_nat(U32{WCon{b, WCon{c, t}}}) == Nat.double(Nat.double(N.to(Nu.n30(), t))) : Nat}:
  match b c:
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({U32.to_nat(U32{WCon{True{}, WCon{False{}, t}}}) == Nat.double(Nat.double(N.to(Nu.n30(), t))) : Nat}, h)
    case False{} True{}:
      K.ff({U32.to_nat(U32{WCon{False{}, WCon{True{}, t}}}) == Nat.double(Nat.double(N.to(Nu.n30(), t))) : Nat}, h)
    case True{} True{}:
      K.ff({U32.to_nat(U32{WCon{True{}, WCon{True{}, t}}}) == Nat.double(Nat.double(N.to(Nu.n30(), t))) : Nat}, h)

def aligned.nat(a: U32, h: Yes(Ln.U32.fits(a, 3))) -> {U32.to_nat(a) == Nat.mul(4n, Q.half(Q.half(U32.to_nat(a)))) : Nat}:
  match a:
    case U32{WCon{+b, WCon{+c, +t}}}:
      even(N.to(Nu.n30(), t), U32.to_nat(U32{WCon{b, WCon{c, t}}}),
        low.zero(b, c, t, (%W.and.zero(Nu.n30(), t) : Yes(U32.is_eq(U32{WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), _}}}, 0)); h)))

# LEMMA: the address of a word
def aligned(+a: U32, h: Yes(Ln.U32.fits(a, 3))) -> {U32.to_nat(a) == Nat.mul(4n, U32.to_nat(Ln.U32.div4(a))) : Nat}:
  %Equal.sym(Nat, U32.to_nat(Ln.U32.div4(a)), Q.half(Q.half(U32.to_nat(a))), quarter(a)) : {U32.to_nat(a) == Nat.mul(4n, _) : Nat}
  aligned.nat(a, h)

# Room
# ----

def cells.le(xs: Up.Bs(), d: Nat, h: Yes(Nat.is_le(List.length(&2, Word(8n), xs), Nat.mul(d, 4n)))) -> Yes(Nat.is_le(Up.Cells(xs), d)):
  match xs d:
    case Nil{} +d:
      K.le.of_zero(d)
    case Con{+x, +r} 0n:
      K.ff(Yes(Nat.is_le(Up.Cells(Con{x, r}), 0n)), h)
    case Con{_, Nil{}} 1n+p:
      K.le.of_zero(p)
    case Con{_, Con{_, Nil{}}} 1n+p:
      K.le.of_zero(p)
    case Con{_, Con{_, Con{_, Nil{}}}} 1n+p:
      K.le.of_zero(p)
    case Con{_, Con{_, Con{_, Con{_, rest}}}} 1n+p:
      cells.le(rest, p, h)

def sub.fits(+z: Nat, +w: Nat, +le: Yes(Nat.is_le(w, z)), +hz: Yes(N.fits(Nu.n32(), z))) -> Yes(N.fits(Nu.n32(), Nat.sub(z, w))):
  N.fits.part(w, Nu.n32(), Nat.sub(z, w), (%Equal.sym(Nat, Nat.add(w, Nat.sub(z, w)), z, K.le.sub(w, z, le)) : Yes(N.fits(Nu.n32(), _)); hz))

# the bytes from the word w up to the end z
def bytes.of(+z: Nat, +w: Nat, +le: Yes(Nat.is_le(w, z)), +hz: Yes(N.fits(Nu.n32(), z))) -> {U32.mul(U32.sub(Su.U(z), Su.U(w)), 4) == Su.U(Nat.mul(Nat.sub(z, w), 4n)) : U32}:
  %Equal.sym(U32, U32.sub(Su.U(z), Su.U(w)), Su.U(Nat.sub(z, w)), Su.sub(z, w, le)) : {U32.mul(_, 4) == Su.U(Nat.mul(Nat.sub(z, w), 4n)) : U32}
  %Equal.sym(U32, Su.U(Nat.sub(z, w)), U32{N.from(Nu.n32(), Nat.sub(z, w))}, N.u32.from(Nat.sub(z, w))) : {U32.mul(_, 4) == Su.U(Nat.mul(Nat.sub(z, w), 4n)) : U32}
  %Equal.sym(U32, Su.U(Nat.mul(Nat.sub(z, w), 4n)), U32{N.from(Nu.n32(), Nat.mul(Nat.sub(z, w), 4n))}, N.u32.from(Nat.mul(Nat.sub(z, w), 4n))) : {U32.mul(U32{N.from(Nu.n32(), Nat.sub(z, w))}, 4) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.mul(Nu.n32(), N.from(Nu.n32(), Nat.sub(z, w)), N.from(Nu.n32(), 4n)), N.from(Nu.n32(), Nat.mul(Nat.sub(z, w), 4n)),
    Su.mul(Nu.n32(), Nat.sub(z, w), 4n, sub.fits(z, w, le, hz)))

def bytes.le(+s: U32, +w: U32, +le: Yes(Nat.is_le(U32.to_nat(w), U32.to_nat(s)))) -> Yes(Nat.is_le(U32.to_nat(U32.mul(U32.sub(s, w), 4)), Nat.mul(Nat.sub(U32.to_nat(s), U32.to_nat(w)), 4n))):
  +z = U32.to_nat(s)
  +v = U32.to_nat(w)
  %Na.from.to(s) : Yes(Nat.is_le(U32.to_nat(U32.mul(U32.sub(_, w), 4)), Nat.mul(Nat.sub(z, v), 4n)))
  %Na.from.to(w) : Yes(Nat.is_le(U32.to_nat(U32.mul(U32.sub(Su.U(z), _), 4)), Nat.mul(Nat.sub(z, v), 4n)))
  %Equal.sym(U32, U32.mul(U32.sub(Su.U(z), Su.U(v)), 4), Su.U(Nat.mul(Nat.sub(z, v), 4n)), bytes.of(z, v, le, Na.to.fits(s))) : Yes(Nat.is_le(U32.to_nat(_), Nat.mul(Nat.sub(z, v), 4n)))
  Na.bits.le(Nat.mul(Nat.sub(z, v), 4n))

def not.lt(+a: U32, +b: U32, h: Yes(Bool.not(U32.is_lt(a, b)))) -> Yes(Nat.is_le(U32.to_nat(b), U32.to_nat(a))):
  K.lt.not(U32.to_nat(a), U32.to_nat(b), (%Na.lt.to(a, b) : {_ == False{} : Bool}; K.not.t(U32.is_lt(a, b), h)))

# LEMMA: bytes that have room do not go past 2^32
def fits(+b: Mm.Buffer, +a: U32, +k: U32, +xs: Up.Bs(), +ek: {U32.to_nat(k) == List.length(&2, Word(8n), xs) : Nat}, +h: Yes(S.Spirv.has(b, a, k))) ->
  Yes(N.fits(Nu.n32(), Nat.add(U32.to_nat(Ln.U32.div4(a)), Up.Cells(xs)))):
  +s = Mm.Buffer.size(b)
  +w = Ln.U32.div4(a)
  +z = U32.to_nat(s)
  +v = U32.to_nat(w)
  +one = Bool.not(U32.is_lt(s, w))
  +two = Bool.not(U32.is_lt(U32.mul(U32.sub(s, w), 4), k))
  +al = Ln.U32.fits(a, 3)
  +le = not.lt(s, w, K.and.r(al, one, K.and.l(Bool.and(al, one), two, h)))
  +ge = not.lt(U32.mul(U32.sub(s, w), 4), k, K.and.r(Bool.and(al, one), two, h))
  +c = cells.le(xs, Nat.sub(z, v), (%ek : Yes(Nat.is_le(_, Nat.mul(Nat.sub(z, v), 4n)));
    K.le.trans(U32.to_nat(k), U32.to_nat(U32.mul(U32.sub(s, w), 4)), Nat.mul(Nat.sub(z, v), 4n), ge, bytes.le(s, w, le))))
  N.fits.le(Nu.n32(), Nat.add(v, Up.Cells(xs)), z,
    (%K.le.sub(v, z, le) : Yes(Nat.is_le(Nat.add(v, Up.Cells(xs)), _)); K.le.mono(v, Up.Cells(xs), Nat.sub(z, v), c)), Na.to.fits(s))

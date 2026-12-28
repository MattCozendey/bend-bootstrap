import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as S
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/bits.bend as B
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../../../../Spirv/shared/lane.bend as Ln

# The byte of a word
# ==================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def no(-G: Type, h: Yes(False{})) -> G:
  T.clash(G, Equal.sym(Bool, False{}, True{}, h))

# the word with these 30 bits, and two that are 0
def Low(w: Word(30n)) -> U32:
  U32{W.cat(30n, 2n, w, Word.zero(2n))}

def Is.low(i: U32) -> Data:
  Sigma<&2, &2, Word(30n), w => {i == Low(w) : U32}>

def low.no(-G: Type, c: Cmp, h: Yes(Cmp.is_lt(c)), g: Yes(Cmp.is_ge(c))) -> G:
  match c:
    case LT{}:
      no(G, g)
    case EQ{}:
      no(G, h)
    case GT{}:
      no(G, h)

def low.of(+w: Word(30n), h: Word(2n), g: Yes(Cmp.is_lt(W.seq(Word.cmp(2n, h, WCon{True{}, WCon{False{}, WNil{}}}), Word.cmp(30n, w, Word.zero(30n)))))) ->
  Is.low(U32{W.cat(30n, 2n, w, h)}):
  match h:
    case WCon{False{}, WCon{False{}, WNil{}}}:
      (w, {==})
    case WCon{True{}, WCon{False{}, WNil{}}}:
      low.no(Is.low(U32{W.cat(30n, 2n, w, WCon{True{}, WCon{False{}, WNil{}}})}), Word.cmp(30n, w, Word.zero(30n)), g, U.ge.zero(30n, w))
    case WCon{False{}, WCon{True{}, WNil{}}}:
      no(Is.low(U32{W.cat(30n, 2n, w, WCon{False{}, WCon{True{}, WNil{}}})}), g)
    case WCon{True{}, WCon{True{}, WNil{}}}:
      no(Is.low(U32{W.cat(30n, 2n, w, WCon{True{}, WCon{True{}, WNil{}}})}), g)

def low(i: U32, h: Yes(U32.is_lt(i, 1073741824))) -> Is.low(i):
  match i:
    case U32{+v}:
      +a = Sd.Word.low(30n, 2n, v)
      +b = Sd.Word.high(30n, 2n, v)
      %W.cat.eta(30n, 2n, v) : Is.low(U32{_})
      low.of(a, b, (%W.cmp.cat(30n, 2n, a, Word.zero(30n), b, WCon{True{}, WCon{False{}, WNil{}}}) : Yes(Cmp.is_lt(_));
        (%Equal.sym(Word(32n), W.cat(30n, 2n, a, b), v, W.cat.eta(30n, 2n, v)) : Yes(Cmp.is_lt(Word.cmp(32n, _, W.cat(30n, 2n, Word.zero(30n), WCon{True{}, WCon{False{}, WNil{}}})))); h)))

# Times 4
# -------

def Four(i: U32) -> U32:
  Ln.U32.times4(i)

def mul.four(+k: Nat) -> {Nat.mul(k, 4n) == Q.times2(2n, k) : Nat}:
  %Equal.sym(Nat, Nat.mul(k, 4n), Nat.double(Nat.mul(k, 2n)), Dou.mul.double(k, 2n)) : {_ == Q.times2(2n, k) : Nat}
  %Equal.sym(Nat, Nat.mul(k, 2n), Nat.double(Nat.mul(k, 1n)), Dou.mul.double(k, 1n)) : {Nat.double(_) == Q.times2(2n, k) : Nat}
  %Equal.sym(Nat, Nat.mul(k, 1n), k, B.mul.one(k)) : {Nat.double(Nat.double(_)) == Q.times2(2n, k) : Nat}
  {==}

def four.of(+k: Nat) -> {Four(U32{N.from(32n, k)}) == U32{N.from(32n, Q.times2(2n, k))} : U32}:
  Equal.cong(Word(32n), U32, x => U32{x}, Sd.Word.shl_by(32n, 2n, N.from(32n, k)), N.from(32n, Q.times2(2n, k)), Q.shl(2n, 32n, k))

# the place of a number below 2^30
def place(+q: Nat, +h: Yes(N.fits(32n, q))) ->
  {Bool.pick(Maybe<&2, U32>, Sd.Word.is_zero(32n, Sd.Word.high(32n, 32n, N.from(64n, q))), Some{U32{Sd.Word.low(32n, 32n, N.from(64n, q))}}, None{})
    == Some{U32{N.from(32n, q)}} : Maybe<&2, U32>}:
  %Q.wide(q, h) : {Bool.pick(Maybe<&2, U32>, Sd.Word.is_zero(32n, Sd.Word.high(32n, 32n, _)), Some{U32{Sd.Word.low(32n, 32n, _)}}, None{}) == Some{U32{N.from(32n, q)}} : Maybe<&2, U32>}
  %Equal.sym(U32, H.hi(H.W64(0, U32.from_nat(q))), 0, H.hi.of(0, U32.from_nat(q))) :
    {Bool.pick(Maybe<&2, U32>, Sd.Word.is_zero(32n, H.bits(_)), Some{H.lo(H.W64(0, U32.from_nat(q)))}, None{}) == Some{U32{N.from(32n, q)}} : Maybe<&2, U32>}
  %Equal.sym(U32, H.lo(H.W64(0, U32.from_nat(q))), U32.from_nat(q), H.lo.of(0, U32.from_nat(q))) : {Some{_} == Some{U32{N.from(32n, q)}} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.from_nat(q), U32{N.from(32n, q)}, N.u32.from(q))

# the numbers below 2^30, as naturals
def low.nat(+w: Word(30n)) -> {W.cat(30n, 2n, w, Word.zero(2n)) == N.from(32n, N.to(30n, w)) : Word(32n)}:
  %W.pad.cat(30n, 2n, w) : {_ == N.from(32n, N.to(30n, w)) : Word(32n)}
  %N.to.pad(30n, 2n, w) : {Sd.Word.pad(30n, 2n, w) == N.from(32n, _) : Word(32n)}
  Equal.sym(Word(32n), N.from(32n, N.to(32n, Sd.Word.pad(30n, 2n, w))), Sd.Word.pad(30n, 2n, w), Q.inc.to(32n, Sd.Word.pad(30n, 2n, w)))

def spot.nat(+k: Nat, +f: Yes(N.fits(30n, k))) -> {Ln.U32.spot(U32{N.from(32n, k)}, 4, 0) == Some{Four(U32{N.from(32n, k)})} : Maybe<&2, U32>}:
  +h = N.fits.more(30n, 2n, k, f)
  +q = Q.times2(2n, k)
  +r = Word.add(64n, Word.mul(64n, Sd.Word.pad(32n, 32n, N.from(32n, k)), N.from(64n, 4n)), Word.zero(64n))
  %Equal.sym(U32, Four(U32{N.from(32n, k)}), U32{N.from(32n, q)}, four.of(k)) : {Ln.U32.spot(U32{N.from(32n, k)}, 4, 0) == Some{_} : Maybe<&2, U32>}
  %Equal.sym(Word(64n), r, N.from(64n, q),
    Equal.trans(Word(64n), r, Word.mul(64n, Sd.Word.pad(32n, 32n, N.from(32n, k)), N.from(64n, 4n)), N.from(64n, q),
      W.adc.zero(64n, Word.mul(64n, Sd.Word.pad(32n, 32n, N.from(32n, k)), N.from(64n, 4n))),
      (%Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, N.from(32n, k)), N.from(64n, k), N.pad(k, 32n, 32n, h)) : {Word.mul(64n, _, N.from(64n, 4n)) == N.from(64n, q) : Word(64n)};
        %mul.four(k) : {Word.mul(64n, N.from(64n, k), N.from(64n, 4n)) == N.from(64n, _) : Word(64n)};
          S.mul(64n, k, 4n, N.fits.more(32n, 32n, k, h))))) :
    {Bool.pick(Maybe<&2, U32>, Sd.Word.is_zero(32n, Sd.Word.high(32n, 32n, _)), Some{U32{Sd.Word.low(32n, 32n, _)}}, None{}) == Some{U32{N.from(32n, q)}} : Maybe<&2, U32>}
  place(q, Dou.fits.times2(2n, 30n, k, f))

def spot.of(+i: U32, w: Is.low(i)) -> {Ln.U32.spot(i, 4, 0) == Some{Four(i)} : Maybe<&2, U32>}:
  match w:
    case (+v, e):
      %Equal.sym(U32, i, Low(v), e) : {Ln.U32.spot(_, 4, 0) == Some{Four(_)} : Maybe<&2, U32>}
      %Equal.sym(Word(32n), W.cat(30n, 2n, v, Word.zero(2n)), N.from(32n, N.to(30n, v)), low.nat(v)) : {Ln.U32.spot(U32{_}, 4, 0) == Some{Four(U32{_})} : Maybe<&2, U32>}
      spot.nat(N.to(30n, v), Dou.fits.to(30n, v))

def spot(+i: U32, h: Yes(U32.is_lt(i, 1073741824))) -> {Ln.U32.spot(i, 4, 0) == Some{Four(i)} : Maybe<&2, U32>}:
  spot.of(i, low(i, h))

def back.nat(+k: Nat, +f: Yes(N.fits(30n, k))) -> {Ln.U32.div4(Four(U32{N.from(32n, k)})) == U32{N.from(32n, k)} : U32}:
  %Equal.sym(U32, Four(U32{N.from(32n, k)}), U32{N.from(32n, Q.times2(2n, k))}, four.of(k)) : {Ln.U32.div4(_) == U32{N.from(32n, k)} : U32}
  %Equal.sym(Word(32n), Sd.Word.shr_by(32n, 2n, N.from(32n, Q.times2(2n, k))), N.from(32n, Q.halved(2n, Q.times2(2n, k))),
    Q.shr(2n, Q.times2(2n, k), 31n, Dou.fits.times2(2n, 30n, k, f))) : {U32{_} == U32{N.from(32n, k)} : U32}
  %Equal.sym(Nat, Q.half(Nat.double(Nat.double(k))), Nat.double(k), Q.bit.half(False{}, Nat.double(k))) : {U32{N.from(32n, Q.half(_))} == U32{N.from(32n, k)} : U32}
  %Equal.sym(Nat, Q.half(Nat.double(k)), k, Q.bit.half(False{}, k)) : {U32{N.from(32n, _)} == U32{N.from(32n, k)} : U32}
  {==}

def back.of(+i: U32, w: Is.low(i)) -> {Ln.U32.div4(Four(i)) == i : U32}:
  match w:
    case (+v, e):
      %Equal.sym(U32, i, Low(v), e) : {Ln.U32.div4(Four(_)) == _ : U32}
      %Equal.sym(Word(32n), W.cat(30n, 2n, v, Word.zero(2n)), N.from(32n, N.to(30n, v)), low.nat(v)) : {Ln.U32.div4(Four(U32{_})) == U32{_} : U32}
      back.nat(N.to(30n, v), Dou.fits.to(30n, v))

def back(+i: U32, h: Yes(U32.is_lt(i, 1073741824))) -> {Ln.U32.div4(Four(i)) == i : U32}:
  back.of(i, low(i, h))

def fits(i: U32) -> Yes(Ln.U32.fits(Four(i), 3)):
  match i:
    case U32{WCon{+b, WCon{+c, +t}}}:
      %Equal.sym(Word(30n), Word.and(30n, Word.shl.put(30n, b, Word.shl.put(30n, c, t)), Word.zero(30n)), Word.zero(30n), W.and.zero(30n, Word.shl.put(30n, b, Word.shl.put(30n, c, t)))) :
        Yes(U32.is_eq(U32{WCon{False{}, WCon{False{}, _}}}, 0))
      {==}

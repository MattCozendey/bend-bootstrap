import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as S
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/shared/shared/proofs/tree.bend as T
import ../../Model/shared/lane.bend as Ln
import ../../../../Shared/proofs/nums.bend as Nu

# The byte of a word
# ==================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def no(-G: Type, h: Yes(False{})) -> G:
  T.clash(G, Equal.sym(Bool, False{}, True{}, h))

# the word with these 30 bits, and two that are 0
def Low(w: Word(Nu.n30())) -> U32:
  U32{W.cat(Nu.n30(), 2n, w, Word.zero(2n))}

def Is.low(i: U32) -> Data:
  Sigma<&2, &2, Word(Nu.n30()), w => {i == Low(w) : U32}>

def low.no(-G: Type, c: Cmp, h: Yes(Cmp.is_lt(c)), g: Yes(Cmp.is_ge(c))) -> G:
  match c:
    case LT{}:
      no(G, g)
    case EQ{}:
      no(G, h)
    case GT{}:
      no(G, h)

def low.of(+w: Word(Nu.n30()), h: Word(2n), g: Yes(Cmp.is_lt(W.seq(Word.cmp(2n, h, WCon{True{}, WCon{False{}, WNil{}}}), Word.cmp(Nu.n30(), w, Word.zero(Nu.n30())))))) ->
  Is.low(U32{W.cat(Nu.n30(), 2n, w, h)}):
  match h:
    case WCon{False{}, WCon{False{}, WNil{}}}:
      (w, {==})
    case WCon{True{}, WCon{False{}, WNil{}}}:
      low.no(Is.low(U32{W.cat(Nu.n30(), 2n, w, WCon{True{}, WCon{False{}, WNil{}}})}), Word.cmp(Nu.n30(), w, Word.zero(Nu.n30())), g, U.ge.zero(Nu.n30(), w))
    case WCon{False{}, WCon{True{}, WNil{}}}:
      no(Is.low(U32{W.cat(Nu.n30(), 2n, w, WCon{False{}, WCon{True{}, WNil{}}})}), g)
    case WCon{True{}, WCon{True{}, WNil{}}}:
      no(Is.low(U32{W.cat(Nu.n30(), 2n, w, WCon{True{}, WCon{True{}, WNil{}}})}), g)

def low(i: U32, h: Yes(U32.is_lt(i, 1073741824))) -> Is.low(i):
  match i:
    case U32{+v}:
      +a = Sd.Word.low(Nu.n30(), 2n, v)
      +b = Sd.Word.high(Nu.n30(), 2n, v)
      %W.cat.eta(Nu.n30(), 2n, v) : Is.low(U32{_})
      low.of(a, b, (%W.cmp.cat(Nu.n30(), 2n, a, Word.zero(Nu.n30()), b, WCon{True{}, WCon{False{}, WNil{}}}) : Yes(Cmp.is_lt(_));
        (%Equal.sym(Word(Nu.n32()), W.cat(Nu.n30(), 2n, a, b), v, W.cat.eta(Nu.n30(), 2n, v)) : Yes(Cmp.is_lt(Word.cmp(Nu.n32(), _, W.cat(Nu.n30(), 2n, Word.zero(Nu.n30()), WCon{True{}, WCon{False{}, WNil{}}})))); h)))

# Times 4
# -------

def Four(i: U32) -> U32:
  Ln.U32.times4(i)

def mul.four(+k: Nat) -> {Nat.mul(k, 4n) == Q.times2(2n, k) : Nat}:
  %Equal.sym(Nat, Nat.mul(k, 4n), Nat.double(Nat.mul(k, 2n)), Dou.mul.double(k, 2n)) : {_ == Q.times2(2n, k) : Nat}
  %Equal.sym(Nat, Nat.mul(k, 2n), Nat.double(Nat.mul(k, 1n)), Dou.mul.double(k, 1n)) : {Nat.double(_) == Q.times2(2n, k) : Nat}
  %Equal.sym(Nat, Nat.mul(k, 1n), k, Li.mul.one(k)) : {Nat.double(Nat.double(_)) == Q.times2(2n, k) : Nat}
  {==}

def four.of(+k: Nat) -> {Four(U32{N.from(Nu.n32(), k)}) == U32{N.from(Nu.n32(), Q.times2(2n, k))} : U32}:
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Sd.Word.shl_by(Nu.n32(), 2n, N.from(Nu.n32(), k)), N.from(Nu.n32(), Q.times2(2n, k)), Q.shl(2n, Nu.n32(), k))

# the place of a number below 2^30
def place(+q: Nat, +h: Yes(N.fits(Nu.n32(), q))) ->
  {Bool.pick(Maybe<&2, U32>, Sd.Word.is_zero(Nu.n32(), Sd.Word.high(Nu.n32(), Nu.n32(), N.from(Nu.n64(), q))), Some{U32{Sd.Word.low(Nu.n32(), Nu.n32(), N.from(Nu.n64(), q))}}, None{})
    == Some{U32{N.from(Nu.n32(), q)}} : Maybe<&2, U32>}:
  %Q.wide(q, h) : {Bool.pick(Maybe<&2, U32>, Sd.Word.is_zero(Nu.n32(), Sd.Word.high(Nu.n32(), Nu.n32(), _)), Some{U32{Sd.Word.low(Nu.n32(), Nu.n32(), _)}}, None{}) == Some{U32{N.from(Nu.n32(), q)}} : Maybe<&2, U32>}
  %Equal.sym(U32, H.hi(H.W64(0, U32.from_nat(q))), 0, H.hi.of(0, U32.from_nat(q))) :
    {Bool.pick(Maybe<&2, U32>, Sd.Word.is_zero(Nu.n32(), H.bits(_)), Some{H.lo(H.W64(0, U32.from_nat(q)))}, None{}) == Some{U32{N.from(Nu.n32(), q)}} : Maybe<&2, U32>}
  %Equal.sym(U32, H.lo(H.W64(0, U32.from_nat(q))), U32.from_nat(q), H.lo.of(0, U32.from_nat(q))) : {Some{_} == Some{U32{N.from(Nu.n32(), q)}} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.from_nat(q), U32{N.from(Nu.n32(), q)}, N.u32.from(q))

# the numbers below 2^30, as naturals
def low.nat(+w: Word(Nu.n30())) -> {W.cat(Nu.n30(), 2n, w, Word.zero(2n)) == N.from(Nu.n32(), N.to(Nu.n30(), w)) : Word(Nu.n32())}:
  %W.pad.cat(Nu.n30(), 2n, w) : {_ == N.from(Nu.n32(), N.to(Nu.n30(), w)) : Word(Nu.n32())}
  %N.to.pad(Nu.n30(), 2n, w) : {Sd.Word.pad(Nu.n30(), 2n, w) == N.from(Nu.n32(), _) : Word(Nu.n32())}
  Equal.sym(Word(Nu.n32()), N.from(Nu.n32(), N.to(Nu.n32(), Sd.Word.pad(Nu.n30(), 2n, w))), Sd.Word.pad(Nu.n30(), 2n, w), Q.inc.to(Nu.n32(), Sd.Word.pad(Nu.n30(), 2n, w)))

def spot.nat(+k: Nat, +f: Yes(N.fits(Nu.n30(), k))) -> {Ln.U32.spot(U32{N.from(Nu.n32(), k)}, 4, 0) == Some{Four(U32{N.from(Nu.n32(), k)})} : Maybe<&2, U32>}:
  +h = N.fits.more(Nu.n30(), 2n, k, f)
  +q = Q.times2(2n, k)
  +r = Word.add(Nu.n64(), Word.mul(Nu.n64(), Sd.Word.pad(Nu.n32(), Nu.n32(), N.from(Nu.n32(), k)), N.from(Nu.n64(), 4n)), Word.zero(Nu.n64()))
  %Equal.sym(U32, Four(U32{N.from(Nu.n32(), k)}), U32{N.from(Nu.n32(), q)}, four.of(k)) : {Ln.U32.spot(U32{N.from(Nu.n32(), k)}, 4, 0) == Some{_} : Maybe<&2, U32>}
  %Equal.sym(Word(Nu.n64()), r, N.from(Nu.n64(), q),
    Equal.trans(Word(Nu.n64()), r, Word.mul(Nu.n64(), Sd.Word.pad(Nu.n32(), Nu.n32(), N.from(Nu.n32(), k)), N.from(Nu.n64(), 4n)), N.from(Nu.n64(), q),
      W.adc.zero(Nu.n64(), Word.mul(Nu.n64(), Sd.Word.pad(Nu.n32(), Nu.n32(), N.from(Nu.n32(), k)), N.from(Nu.n64(), 4n))),
      (%Equal.sym(Word(Nu.n64()), Sd.Word.pad(Nu.n32(), Nu.n32(), N.from(Nu.n32(), k)), N.from(Nu.n64(), k), N.pad(k, Nu.n32(), Nu.n32(), h)) : {Word.mul(Nu.n64(), _, N.from(Nu.n64(), 4n)) == N.from(Nu.n64(), q) : Word(Nu.n64())};
        %mul.four(k) : {Word.mul(Nu.n64(), N.from(Nu.n64(), k), N.from(Nu.n64(), 4n)) == N.from(Nu.n64(), _) : Word(Nu.n64())};
          S.mul(Nu.n64(), k, 4n, N.fits.more(Nu.n32(), Nu.n32(), k, h))))) :
    {Bool.pick(Maybe<&2, U32>, Sd.Word.is_zero(Nu.n32(), Sd.Word.high(Nu.n32(), Nu.n32(), _)), Some{U32{Sd.Word.low(Nu.n32(), Nu.n32(), _)}}, None{}) == Some{U32{N.from(Nu.n32(), q)}} : Maybe<&2, U32>}
  place(q, Dou.fits.times2(2n, Nu.n30(), k, f))

def spot.of(+i: U32, w: Is.low(i)) -> {Ln.U32.spot(i, 4, 0) == Some{Four(i)} : Maybe<&2, U32>}:
  match w:
    case (+v, e):
      %Equal.sym(U32, i, Low(v), e) : {Ln.U32.spot(_, 4, 0) == Some{Four(_)} : Maybe<&2, U32>}
      %Equal.sym(Word(Nu.n32()), W.cat(Nu.n30(), 2n, v, Word.zero(2n)), N.from(Nu.n32(), N.to(Nu.n30(), v)), low.nat(v)) : {Ln.U32.spot(U32{_}, 4, 0) == Some{Four(U32{_})} : Maybe<&2, U32>}
      spot.nat(N.to(Nu.n30(), v), Dou.fits.to(Nu.n30(), v))

def spot(+i: U32, h: Yes(U32.is_lt(i, 1073741824))) -> {Ln.U32.spot(i, 4, 0) == Some{Four(i)} : Maybe<&2, U32>}:
  spot.of(i, low(i, h))

def back.nat(+k: Nat, +f: Yes(N.fits(Nu.n30(), k))) -> {Ln.U32.div4(Four(U32{N.from(Nu.n32(), k)})) == U32{N.from(Nu.n32(), k)} : U32}:
  %Equal.sym(U32, Four(U32{N.from(Nu.n32(), k)}), U32{N.from(Nu.n32(), Q.times2(2n, k))}, four.of(k)) : {Ln.U32.div4(_) == U32{N.from(Nu.n32(), k)} : U32}
  %Equal.sym(Word(Nu.n32()), Sd.Word.shr_by(Nu.n32(), 2n, N.from(Nu.n32(), Q.times2(2n, k))), N.from(Nu.n32(), Q.halved(2n, Q.times2(2n, k))),
    Q.shr(2n, Q.times2(2n, k), Nu.n31(), Dou.fits.times2(2n, Nu.n30(), k, f))) : {U32{_} == U32{N.from(Nu.n32(), k)} : U32}
  %Equal.sym(Nat, Q.half(Nat.double(Nat.double(k))), Nat.double(k), Q.bit.half(False{}, Nat.double(k))) : {U32{N.from(Nu.n32(), Q.half(_))} == U32{N.from(Nu.n32(), k)} : U32}
  %Equal.sym(Nat, Q.half(Nat.double(k)), k, Q.bit.half(False{}, k)) : {U32{N.from(Nu.n32(), _)} == U32{N.from(Nu.n32(), k)} : U32}
  {==}

def back.of(+i: U32, w: Is.low(i)) -> {Ln.U32.div4(Four(i)) == i : U32}:
  match w:
    case (+v, e):
      %Equal.sym(U32, i, Low(v), e) : {Ln.U32.div4(Four(_)) == _ : U32}
      %Equal.sym(Word(Nu.n32()), W.cat(Nu.n30(), 2n, v, Word.zero(2n)), N.from(Nu.n32(), N.to(Nu.n30(), v)), low.nat(v)) : {Ln.U32.div4(Four(U32{_})) == U32{_} : U32}
      back.nat(N.to(Nu.n30(), v), Dou.fits.to(Nu.n30(), v))

def back(+i: U32, h: Yes(U32.is_lt(i, 1073741824))) -> {Ln.U32.div4(Four(i)) == i : U32}:
  back.of(i, low(i, h))

def fits(i: U32) -> Yes(Ln.U32.fits(Four(i), 3)):
  match i:
    case U32{WCon{+b, WCon{+c, +t}}}:
      %Equal.sym(Word(Nu.n30()), Word.and(Nu.n30(), Word.shl.put(Nu.n30(), b, Word.shl.put(Nu.n30(), c, t)), Word.zero(Nu.n30())), Word.zero(Nu.n30()), W.and.zero(Nu.n30(), Word.shl.put(Nu.n30(), b, Word.shl.put(Nu.n30(), c, t)))) :
        Yes(U32.is_eq(U32{WCon{False{}, WCon{False{}, _}}}, 0))
      {==}

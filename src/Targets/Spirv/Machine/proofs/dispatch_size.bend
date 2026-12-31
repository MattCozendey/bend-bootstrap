import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/num/int.bend as I
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/half.bend as Ha
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/double.bend as Do
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/proofs/meaning.bend as Me
import ./together_start.bend as Sa
import ./words.bend as Wo
import ./writes.bend as W

# How many words control has, as a lane reads it
# ==============================================
#
# The model gives the length of an array in a buffer as its bytes over 4, in 32 bits. So this is the number of its words when that is less than 2^30.

def four(n: Nat) -> {Q.times2(2n, n) == Nat.add(Nat.mul(n, 4n), 0n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 4n+x, Q.times2(2n, p), Nat.add(Nat.mul(p, 4n), 0n), four(p))

# what a buffer with z words gives
def Length(z: U32) -> Maybe<&2, U32>:
  Ln.U32.over(U32.sub(Ln.U32.times4(z), 0), 4)

def over.eq(+a: U32, +b: U32) -> {Ln.U32.over(a, b) == Me.Of(I.Int.div_u(Nu.n32(), Me.Word.of(a), Me.Word.of(b))) : Maybe<&2, U32>}:
  match a b:
    case U32{x} U32{y}:
      {==}

def length.nat(+n: Nat, +f: {N.fits(30n, n) == True{} : Bool}) -> {Length(U32{N.from(Nu.n32(), n)}) == Some{U32.from_nat(n)} : Maybe<&2, U32>}:
  +m = Q.times2(2n, n)
  +w = N.from(Nu.n32(), m)
  +fm : {N.fits(Nu.n32(), m) == True{} : Bool} = Do.fits.times2(2n, 30n, n, f)
  %Equal.sym(U32, U32.sub(Ln.U32.times4(U32{N.from(Nu.n32(), n)}), 0), Ln.U32.times4(U32{N.from(Nu.n32(), n)}), Ha.u32.sub.zero(Ln.U32.times4(U32{N.from(Nu.n32(), n)}))) : {Ln.U32.over(_, 4) == Some{U32.from_nat(n)} : Maybe<&2, U32>}
  %Equal.sym(Word(Nu.n32()), Sd.Word.shl_by(Nu.n32(), 2n, N.from(Nu.n32(), n)), w, Q.shl(2n, Nu.n32(), n)) : {Ln.U32.over(U32{_}, 4) == Some{U32.from_nat(n)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Ln.U32.over(U32{w}, 4), Me.Of(I.Int.div_u(Nu.n32(), w, Me.Word.of(4))), over.eq(U32{w}, 4)) : {_ == Some{U32.from_nat(n)} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Of(I.Int.div_u(Nu.n32(), w, Me.Word.of(4))), Some{U32.div(U32{w}, 4)}, Some{U32.from_nat(n)}, Wo.quot.of(w, Me.Word.of(4), {==}),
    (%N.u32.from(m) : {Some{U32.div(_, 4)} == Some{U32.from_nat(n)} : Maybe<&2, U32>};
      Equal.trans(Maybe<&2, U32>, Some{U32.div(U.U(m), U.U(4n))}, Some{U.U(Nat.div(m, 4n))}, Some{U32.from_nat(n)}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.div(U.U(m), U.U(4n)), U.U(Nat.div(m, 4n)), Dv.u32.div(m, 4n, fm, {==})),
        Equal.cong(Nat, Maybe<&2, U32>, x => Some{U32.from_nat(x)}, Nat.div(m, 4n), n, K.p2.fst({Nat.div(m, 4n) == n : Nat}, {Nat.mod(m, 4n) == 0n : Nat}, Dv.divmod.of(m, n, 3n, 0n, (four(n), {==})))))))

def length(+z: U32, +f: {N.fits(30n, U32.to_nat(z)) == True{} : Bool}) -> {Length(z) == Some{z} : Maybe<&2, U32>}:
  +n = U32.to_nat(z)
  +e : {U32.from_nat(n) == z : U32} = Nt.from.to(z)
  +e2 = Equal.trans(U32, U32{N.from(Nu.n32(), n)}, U32.from_nat(n), z, Equal.sym(U32, U32.from_nat(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)), e)
  K.trans3(Maybe<&2, U32>, Length(z), Length(U32{N.from(Nu.n32(), n)}), Some{U32.from_nat(n)}, Some{z}, Equal.cong(U32, Maybe<&2, U32>, x => Length(x), z, U32{N.from(Nu.n32(), n)}, Equal.sym(U32, U32{N.from(Nu.n32(), n)}, z, e2)),
    length.nat(n, f), Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.from_nat(n), z, e))

def size.of(b: Maybe<&2, Mm.Buffer>, +z: U32, +f: {N.fits(30n, U32.to_nat(z)) == True{} : Bool}, s: {W.Size.of(b) == Some{z} : Maybe<&2, U32>}) -> {Maybe.bind(&2, Mm.Buffer, U32, b, c => Length(Mm.Buffer.size(c))) == Some{z} : Maybe<&2, U32>}:
  match b:
    case None{}:
      K.none.some(U32, {None{} == Some{z} : Maybe<&2, U32>}, z, s)
    case Some{+c}:
      %Equal.sym(U32, Mm.Buffer.size(c), z, K.some.inj(U32, Mm.Buffer.size(c), z, s)) : {Length(_) == Some{z} : Maybe<&2, U32>}
      length(z, f)

# LEMMA: a lane reads how many words control has
def size(+bs: Mm.Buffers, +z: U32, +f: {N.fits(30n, U32.to_nat(z)) == True{} : Bool}, +s: {W.Size(bs, 0) == Some{z} : Maybe<&2, U32>}) -> {Ln.Pointer.length(Sa.Control(), bs) == Some{z} : Maybe<&2, U32>}:
  size.of(Mm.Buffers.at(bs, 0), z, f, s)

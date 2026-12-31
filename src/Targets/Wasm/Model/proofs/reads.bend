# The reader of a WASM machine sees the bytes that a slice kept
# =============================================================
#
# LEMMA slice.keeps: if m2 is m after writes to safe bytes and grows (Kept of keep.bend), then a range of m whose bytes are not safe to write reads the same in m2.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../shared/proofs/access.bend as A
import ../../../Pair/Model/host.bend as H
import ../shared/shared/memory.bend as Mm
import ../impl.bend as W
import ../host.bend as Wh
import ./keep.bend as Kp

def Bs() -> Data:
  List<&2, Word(8n)>

def MB() -> Data:
  Maybe<&2, Bs()>

# The end of the memory
# ---------------------

def min.le(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+x 0n:
      K.le.of_zero(1n+x)
    case 1n+x 1n+y:
      min.le(x, y)

def le.min(x: Nat, a: Nat, b: Nat, ha: {Nat.is_le(x, a) == True{} : Bool}, hb: {Nat.is_le(x, b) == True{} : Bool}) -> {Nat.is_le(x, Nat.min(a, b)) == True{} : Bool}:
  match x a b:
    case 0n +a2 +b2:
      K.le.of_zero(Nat.min(a2, b2))
    case 1n++y 0n _:
      K.ff({Nat.is_le(1n+y, 0n) == True{} : Bool}, ha)
    case 1n++y 1n++c 0n:
      K.ff({Nat.is_le(1n+y, 0n) == True{} : Bool}, hb)
    case 1n+y 1n+c 1n+d:
      le.min(y, c, d, ha, hb)

# k is a variable that equals Bits(w): a checker that knows it counts to 2^48
def most.of(+w: Bool, +k: Nat, +r: Nat, +e: {k == Kp.Bits(w) : Nat}, +f: {N.fits(r, 1n) == True{} : Bool}, +p: Word(64n), +hp: Kp.Capped(Kp.Bits(w), p), +lim: Word(Nat.add(k, r)), +el: {lim == Sd.Word.cat(k, r, Word.zero(k), N.from(r, 1n)) : Word(Nat.add(k, r))},
  +m: Nat, +em: {m == Q.times2(16n, 1n) : Nat}) -> {Nat.is_le(Kp.Size(p), Nat.mul(m, N.to(Nat.add(k, r), lim))) == True{} : Bool}:
  +back = Equal.sym(Nat, k, Kp.Bits(w), e)
  %Equal.sym(Word(Nat.add(k, r)), lim, Sd.Word.cat(k, r, Word.zero(k), N.from(r, 1n)), el) : {Nat.is_le(Kp.Size(p), Nat.mul(m, N.to(Nat.add(k, r), _))) == True{} : Bool}
  %Equal.sym(Word(Nat.add(k, r)), Sd.Word.cat(k, r, Word.zero(k), N.from(r, 1n)), N.from(Nat.add(k, r), Q.times2(k, 1n)), A.zeros(k, r, 1n)) : {Nat.is_le(Kp.Size(p), Nat.mul(m, N.to(Nat.add(k, r), _))) == True{} : Bool}
  %Equal.sym(Nat, N.to(Nat.add(k, r), N.from(Nat.add(k, r), Q.times2(k, 1n))), Q.times2(k, 1n), N.fits.eq(Nat.add(k, r), Q.times2(k, 1n), Dou.fits.times2(k, r, 1n, f))) : {Nat.is_le(Kp.Size(p), Nat.mul(m, _)) == True{} : Bool}
  %Equal.sym(Nat, Nat.mul(m, Q.times2(k, 1n)), Q.times2(k, m), A.mul.times2(k, m)) : {Nat.is_le(Kp.Size(p), _) == True{} : Bool}
  %Equal.sym(Nat, m, Q.times2(16n, 1n), em) : {Nat.is_le(Kp.Size(p), Q.times2(k, _)) == True{} : Bool}
  %A.times2.twice(16n, k, 1n) : {Nat.is_le(Kp.Size(p), _) == True{} : Bool}
  %K.add.comm(k, 16n) : {Nat.is_le(Kp.Size(p), Q.times2(_, 1n)) == True{} : Bool}
  %Equal.sym(Nat, Q.times2(Nat.add(k, 16n), 1n), Q.times2(16n, Q.times2(k, 1n)), A.times2.twice(k, 16n, 1n)) : {Nat.is_le(Kp.Size(p), _) == True{} : Bool}
  Dou.times2.le(16n, N.to(64n, p), Q.times2(k, 1n), (%back : {Nat.is_le(N.to(64n, p), Q.times2(_, 1n)) == True{} : Bool}; hp))

def number() -> {65536n == Q.times2(16n, 1n) : Nat}:
  Equal.trans(Nat, 65536n, U32.to_nat(65536), Q.times2(16n, 1n), Equal.sym(Nat, U32.to_nat(65536), 65536n, K.most.number()), A.most())

# the size of a memory is under the bound of the reader
def most(w: Bool, +p: Word(64n), +hp: Kp.Capped(Kp.Bits(w), p)) -> {Nat.is_le(Kp.Size(p), Nat.mul(65536n, Word.to_nat(80n, Mm.Wasm.Mem.grow.limit(w)))) == True{} : Bool}:
  match w:
    case True{}:
      most.of(True{}, 48n, 32n, {==}, {==}, p, hp, Mm.Wasm.Mem.grow.limit(True{}), {==}, 65536n, number())
    case False{}:
      most.of(False{}, 16n, 64n, {==}, {==}, p, hp, Mm.Wasm.Mem.grow.limit(False{}), {==}, 65536n, number())

def End(+w: Bool, +p: Word(64n)) -> Nat:
  Nat.min(Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(p)), Nat.mul(65536n, Word.to_nat(80n, Mm.Wasm.Mem.grow.limit(w))))

def end.in(+w: Bool, +p: Word(64n), +x: Nat, h: {Nat.is_le(x, End(w, p)) == True{} : Bool}) -> {Nat.is_le(x, Kp.Size(p)) == True{} : Bool}:
  %Kp.size.word(p) : {Nat.is_le(x, _) == True{} : Bool}
  K.le.trans(x, End(w, p), Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(p)), h, min.le(Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(p)), Nat.mul(65536n, Word.to_nat(80n, Mm.Wasm.Mem.grow.limit(w)))))

def in.end(+w: Bool, +p: Word(64n), +x: Nat, +hp: Kp.Capped(Kp.Bits(w), p), +h: {Nat.is_le(x, Kp.Size(p)) == True{} : Bool}) -> {Nat.is_le(x, End(w, p)) == True{} : Bool}:
  le.min(x, Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(p)), Nat.mul(65536n, Word.to_nat(80n, Mm.Wasm.Mem.grow.limit(w))),
    (%Equal.sym(Nat, Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(p)), Kp.Size(p), Kp.size.word(p)) : {Nat.is_le(x, _) == True{} : Bool}; h),
    K.le.trans(x, Kp.Size(p), Nat.mul(65536n, Word.to_nat(80n, Mm.Wasm.Mem.grow.limit(w))), h, most(w, p, hp)))

# The bytes
# ---------

# no byte of the n from a is safe to write
def Fixed(+live: H.Live, +a: Nat, +n: Nat) -> Type:
  @+j: Nat -> {Nat.is_lt(j, n) == True{} : Bool} -> {H.Live.safe(live, Nat.add(a, j), 1n) == False{} : Bool}

# the bytes from a + i on: each is read from Same, so the function is used once for each byte
def get.same(+live: H.Live, +w: Bool, +p: Word(64n), +b: Mm.Wasm.Bytes(), +b2: Mm.Wasm.Bytes(), +t: Nat, h: Kp.Same(live, w, p, b, b2), +ht: {Nat.is_lt(t, Kp.Size(p)) == True{} : Bool}, +no: {H.Live.safe(live, t, 1n) == False{} : Bool}) ->
  {Mm.Wasm.Bytes.get(w, N.from(64n, t), b2) == Mm.Wasm.Bytes.get(w, N.from(64n, t), b) : Word(8n)}:
  h(t)(ht)(no)

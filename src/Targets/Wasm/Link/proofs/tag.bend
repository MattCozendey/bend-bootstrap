# Link: kinds and flags in the high half of a word
# ================================================
#
# Em.Hi(k, f) is 128 k + f, for a kind k below 2^25 and flags f below 128. The bits of f and
# those of k are apart, so a shift or a mask gives one of them back.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/fixed.bend as Fx
import ../../../../Shared/proofs/u32.bend as U321
import ../../../shared/proofs/word.bend as WoP
import ../../../../Shared/proofs/nums.bend as Nu

# A table of equalities for the finite ranges of widths and flag values.
# For concrete n the checker reduces one entry for each index below n.
def Cases(n: Nat, -A: Data, -x: @+i: Nat -> A, -y: @+i: Nat -> A) -> Data:
  match n:
    case 0n: {True{} == True{} : Bool}
    case 1n+p: K.P2({x(0n) == y(0n) : A}, Cases(p, A, +i => x(1n+i), +i => y(1n+i)))

def same(n: Nat, -A: Data, -x: @+i: Nat -> A) -> Cases(n, A, x, x):
  match n:
    case 0n: {==}
    case 1n+p: ({==}, same(p, A, +i => x(1n+i)))

def at(n: Nat, i: Nat, -A: Data, -x: @+j: Nat -> A, -y: @+j: Nat -> A,
    bound: {Nat.is_le(1n+i, n) == True{} : Bool}, cs: Cases(n, A, x, y)) -> {x(i) == y(i) : A}:
  match n i:
    case 0n +j: K.ff({x(j) == y(j) : A}, bound)
    case 1n+p 0n:
      (first, _) = cs
      first
    case 1n+p 1n+j:
      (_, rest) = cs
      at(p, j, A, +k => x(1n+k), +k => y(1n+k), bound, rest)

def at.lt(+n: Nat, +i: Nat, -A: Data, -x: @+j: Nat -> A, -y: @+j: Nat -> A,
    bound: {Nat.is_lt(i, n) == True{} : Bool}, cs: Cases(n, A, x, y)) -> {x(i) == y(i) : A}:
  at(n, i, A, x, y, K.lt.le(i, n, bound), cs)

# Bits
# ----

# a number below 2^n has n bits
def above(+n: Nat, +p: Nat, +a: Word(n), +b: Word(1n+p), h: {Cmp.is_lt(Word.cmp(Nat.add(n, 1n+p), W.cat(n, 1n+p, a, b), W.cat(n, 1n+p, Word.zero(n), L.one(1n+p)))) == True{} : Bool}) -> {b == Word.zero(1n+p) : Word(1n+p)}:
  L.lt.one(p, b, L.seq.lt.ge(Word.cmp(1n+p, b, L.one(1n+p)), Word.cmp(n, a, Word.zero(n)), U321.ge.zero(n, a),
    (%W.cmp.cat(n, 1n+p, a, Word.zero(n), b, L.one(1n+p)) : {Cmp.is_lt(_) == True{} : Bool}; h : {Cmp.is_lt(W.seq(Word.cmp(1n+p, b, L.one(1n+p)), Word.cmp(n, a, Word.zero(n)))) == True{} : Bool})))

# a kind of 25 bits; flags of 7 bits; and both
def Kd(a: Word(Nu.n25())) -> U32:
  U32{WoP.Pad25(a)}

def Fl(f: Word(7n)) -> U32:
  U32{WoP.Pad7(f)}

def Tag(a: Word(Nu.n25()), f: Word(7n)) -> U32:
  U32{WoP.Cat7(f, a)}

def Few(k: U32) -> Data:
  WoP.Few(k)

def Seven(f: U32) -> Data:
  WoP.Seven(f)

def kd.of(+k: U32, h: Few(k)) -> Sigma<&2, &2, Word(Nu.n25()), a => {k == Kd(a) : U32}>:
  (Sd.Word.low(Nu.n25(), 7n, H.bits(k)), WoP.few.pad(k, h))

def kd.shl(a: Word(Nu.n25())) -> {U32.shln(Kd(a), 7n) == Tag(a, Word.zero(7n)) : U32}:
  WoP.shl7.pad25(a)

def kd.cut(a: Word(Nu.n25())) -> {Fx.Cut(Kd(a)) == Kd(a) : U32}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# the linker writes all of it as the low half of a word
def few.cut(+k: U32, h: Few(k)) -> {Fx.Cut(k) == k : U32}:
  %Equal.sym(U32, k, Kd(Sd.Word.low(Nu.n25(), 7n, H.bits(k))), WoP.few.pad(k, h)) : {Fx.Cut(_) == _ : U32}
  kd.cut(Sd.Word.low(Nu.n25(), 7n, H.bits(k)))

# Parts
# -----

def kind(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U32.shrn(Em.Hi(k, f), 7n) == k : U32}:
  WoP.high.shrn7(k, f, WoP.few.to.fits25(k, hk), WoP.seven.to.fits7(f, hf))

def data(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U321.Bit(U32.shrn(Em.Hi(k, f), 4n)) == U321.Bit(U32.shrn(f, 4n)) : Bool}:
  WoP.high.bit4(k, f, WoP.few.to.fits25(k, hk), WoP.seven.to.fits7(f, hf))

def ptr(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U321.Bit(U32.shrn(Em.Hi(k, f), 5n)) == U321.Bit(U32.shrn(f, 5n)) : Bool}:
  WoP.high.bit5(k, f, WoP.few.to.fits25(k, hk), WoP.seven.to.fits7(f, hf))

def unique(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U321.Bit(U32.shrn(Em.Hi(k, f), 6n)) == U321.Bit(U32.shrn(f, 6n)) : Bool}:
  WoP.high.bit6(k, f, WoP.few.to.fits25(k, hk), WoP.seven.to.fits7(f, hf))

def ones.or(n: Nat, a: Word(n)) -> {Word.or(n, a, W.ones(n)) == W.ones(n) : Word(n)}:
  WoP.word.or.ones(n, a)

def orm(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U32.or(Em.Hi(k, f), 4294967231) == U32.or(f, 4294967231) : U32}:
  WoP.high.or.no_u(k, f, WoP.few.to.fits25(k, hk), WoP.seven.to.fits7(f, hf))

def mask(+k: U32, +f: U32, +m: U32, hk: Few(k), hf: Seven(f), hm: Seven(m)) -> {U32.and(Em.Hi(k, f), m) == U32.and(f, m) : U32}:
  WoP.high.and.flags(k, f, m, WoP.few.to.fits25(k, hk), WoP.seven.to.fits7(f, hf), WoP.seven.to.fits7(m, hm))

def tag.or(+a: Word(Nu.n25()), +f: Word(7n), +g: Word(7n)) -> {U32.or(Tag(a, f), Fl(g)) == Tag(a, Word.or(7n, f, g)) : U32}:
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(7n, Nu.n25(), f, a), W.cat(7n, Nu.n25(), g, Word.zero(Nu.n25()))), W.cat(7n, Nu.n25(), Word.or(7n, f, g), Word.or(Nu.n25(), a, Word.zero(Nu.n25()))), W.or.cat(7n, Nu.n25(), f, g, a, Word.zero(Nu.n25()))) : {U32{_} == Tag(a, Word.or(7n, f, g)) : U32}
  Equal.cong(Word(Nu.n25()), U32, x => U32{W.cat(7n, Nu.n25(), Word.or(7n, f, g), x)}, Word.or(Nu.n25(), a, Word.zero(Nu.n25())), a, W.or.zero(Nu.n25(), a))

def or(+k: U32, +f: U32, +m: U32, hk: Few(k), hf: Seven(f), hm: Seven(m)) -> {U32.or(Em.Hi(k, f), m) == Em.Hi(k, U32.or(f, m)) : U32}:
  WoP.high.or.flags(k, f, m, WoP.few.to.fits25(k, hk), WoP.seven.to.fits7(f, hf), WoP.seven.to.fits7(m, hm))

# Comparisons
# -----------

def eq(+k: U32, +f: U32, +j: U32, +g: U32, hk: Few(k), hf: Seven(f), hj: Few(j), hg: Seven(g)) -> {U32.is_eq(Em.Hi(k, f), Em.Hi(j, g)) == Bool.and(U32.is_eq(k, j), U32.is_eq(f, g)) : Bool}:
  WoP.high.eq(k, f, j, g, WoP.few.to.fits25(k, hk), WoP.seven.to.fits7(f, hf), WoP.few.to.fits25(j, hj), WoP.seven.to.fits7(g, hg))

def ge.lt(c: Cmp, h: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}: K.ff({Cmp.is_lt(LT{}) == False{} : Bool}, h)
    case EQ{}: {==}
    case GT{}: {==}

def lt(+k: U32, +f: U32, +j: U32, hk: Few(k), hf: Seven(f), hj: Few(j)) -> {U32.is_lt(Em.Hi(k, f), Em.Hi(j, 0)) == U32.is_lt(k, j) : Bool}:
  WoP.high.lt(k, f, j, WoP.few.to.fits25(k, hk), WoP.seven.to.fits7(f, hf), WoP.few.to.fits25(j, hj))

# Flags of a pointer
# ------------------

def all.go(~P: @+m: Nat -> Bool, k: Nat, +i: Nat) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p: P(i) && all.go(~P, p, 1n+i)

def all.at(~P: @+m: Nat -> Bool, k: Nat, +i: Nat, m: Nat, h: {Nat.is_lt(m, k) == True{} : Bool}, ok: {all.go(~P, k, i) == True{} : Bool}) -> {P(Nat.add(m, i)) == True{} : Bool}:
  match k m:
    case 0n +m0: K.lt.zero({P(Nat.add(m0, i)) == True{} : Bool}, m0, h)
    case 1n+p 0n: K.and.l(P(i), all.go(~P, p, 1n+i), ok)
    case 1n+p 1n++q:
      %K.add.succ(q, i) : {P(_) == True{} : Bool}
      all.at(~P, p, 1n+i, q, h, K.and.r(P(i), all.go(~P, p, 1n+i), ok))

def all.lt(~P: @+m: Nat -> Bool, +k: Nat, +m: Nat, h: {Nat.is_lt(m, k) == True{} : Bool}, ok: {all.go(~P, k, 0n) == True{} : Bool}) -> {P(m) == True{} : Bool}:
  %K.add.zero(m) : {P(_) == True{} : Bool}
  all.at(~P, k, 0n, m, h, ok)

def beq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}: True{}
    case False{} False{}: True{}
    case _ _: False{}

def beq.eq(a: Bool, b: Bool, h: {beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}: {==}
    case False{} False{}: {==}
    case True{} False{}: K.ff({True{} == False{} : Bool}, h)
    case False{} True{}: K.ff({False{} == True{} : Bool}, h)

def all.bm(~P: @+d: Bool -> @+m: Nat -> Bool, d: Bool, +m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool},
  ok: {all.go(~(+k => P(True{}, k)), Nu.n16(), 0n) && all.go(~(+k => P(False{}, k)), Nu.n16(), 0n) == True{} : Bool}) -> {P(d, m) == True{} : Bool}:
  match d:
    case True{}: all.lt(~(+k => P(True{}, k)), Nu.n16(), m, h, K.and.l(all.go(~(+k => P(True{}, k)), Nu.n16(), 0n), all.go(~(+k => P(False{}, k)), Nu.n16(), 0n), ok))
    case False{}: all.lt(~(+k => P(False{}, k)), Nu.n16(), m, h, K.and.r(all.go(~(+k => P(True{}, k)), Nu.n16(), 0n), all.go(~(+k => P(False{}, k)), Nu.n16(), 0n), ok))

def all.bbm(~P: @+u: Bool -> @+d: Bool -> @+m: Nat -> Bool, u: Bool, d: Bool, +m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool},
  ok: {(all.go(~(+k => P(True{}, True{}, k)), Nu.n16(), 0n) && all.go(~(+k => P(True{}, False{}, k)), Nu.n16(), 0n)) && (all.go(~(+k => P(False{}, True{}, k)), Nu.n16(), 0n) && all.go(~(+k => P(False{}, False{}, k)), Nu.n16(), 0n)) == True{} : Bool}) -> {P(u, d, m) == True{} : Bool}:
  match u:
    case True{}: all.bm(~(+d0 => +k => P(True{}, d0, k)), d, m, h, K.and.l(all.go(~(+k => P(True{}, True{}, k)), Nu.n16(), 0n) && all.go(~(+k => P(True{}, False{}, k)), Nu.n16(), 0n), all.go(~(+k => P(False{}, True{}, k)), Nu.n16(), 0n) && all.go(~(+k => P(False{}, False{}, k)), Nu.n16(), 0n), ok))
    case False{}: all.bm(~(+d0 => +k => P(False{}, d0, k)), d, m, h, K.and.r(all.go(~(+k => P(True{}, True{}, k)), Nu.n16(), 0n) && all.go(~(+k => P(True{}, False{}, k)), Nu.n16(), 0n), all.go(~(+k => P(False{}, True{}, k)), Nu.n16(), 0n) && all.go(~(+k => P(False{}, False{}, k)), Nu.n16(), 0n), ok))

def Owned(u: Bool, f: U32) -> U32:
  WoP.Owned(u, f)

def owned.seven(+u: Bool, +d: Bool, +m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> Seven(Owned(u, Em.Wd.ptr.flags(d, m))):
  WoP.fits7.to.seven(Owned(u, Em.Wd.ptr.flags(d, m)), WoP.owned.fits7(u, d, m, h))

def owned.data(+u: Bool, +d: Bool, +m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U321.Bit(U32.shrn(Owned(u, Em.Wd.ptr.flags(d, m)), 4n)) == d : Bool}:
  WoP.owned.bit4(u, d, m, h)

def owned.ptr(+u: Bool, +d: Bool, +m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U321.Bit(U32.shrn(Owned(u, Em.Wd.ptr.flags(d, m)), 5n)) == True{} : Bool}:
  WoP.owned.bit5(u, d, m, h)

def owned.count(+u: Bool, +d: Bool, +m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U32.and(Owned(u, Em.Wd.ptr.flags(d, m)), 47) == U32.or(Em.Flag.ptr(), U32.from_nat(m)) : U32}:
  WoP.owned.and47(u, d, m, h)

def owned.words(+u: Bool, +d: Bool, +m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U32.and(Owned(u, Em.Wd.ptr.flags(d, m)), 15) == U32.from_nat(m) : U32}:
  WoP.owned.and15(u, d, m, h)

def owned.no_cell(+u: Bool, +d: Bool, +m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U32.is_eq(U32.and(Owned(u, Em.Wd.ptr.flags(d, m)), 63), 16) == False{} : Bool}:
  WoP.owned.and63.ne16(u, d, m, h)

def owned.more(+u: Bool, +d: Bool, +m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U32.or(Owned(u, Em.Wd.ptr.flags(d, m)), 16) == Owned(u, Em.Wd.ptr.flags(True{}, m)) : U32}:
  WoP.owned.or16(u, d, m, h)

def owned.unique(+u: Bool, +d: Bool, +m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U321.Bit(U32.shrn(Owned(u, Em.Wd.ptr.flags(d, m)), 6n)) == u : Bool}:
  WoP.owned.bit6(u, d, m, h)

# Clearing Data and unique flags
# ------------------------------

def and.six(+f: U32, h: Seven(f)) -> Seven(U32.and(f, 47)):
  WoP.fits7.to.seven(U32.and(f, 47), WoP.fits7.and(f, 47, WoP.seven.to.fits7(f, h), {==}))

def clear(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U32.and(Em.Hi(k, f), 4294967215) == Em.Hi(k, U32.and(f, 47)) : U32}:
  WoP.high.clear.data(k, f, WoP.few.to.fits25(k, hk), WoP.seven.to.fits7(f, hf))

def no_u(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U32.and(Em.Hi(k, f), 4294967231) == Em.Hi(k, U32.and(f, 63)) : U32}:
  WoP.high.clear.unique(k, f, WoP.few.to.fits25(k, hk), WoP.seven.to.fits7(f, hf))

# Counts
# ------

def Count(m: Nat) -> U32:
  U32.or(Em.Flag.ptr(), U32.from_nat(m))

def count.six(+m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> Seven(Count(m)):
  all.lt(~(+k => U32.is_lt(Count(k), 128)), Nu.n16(), m, h, {==})

def count.some(+m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U32.is_eq(0, Count(m)) == False{} : Bool}:
  beq.eq(U32.is_eq(0, Count(m)), False{}, all.lt(~(+k => beq(U32.is_eq(0, Count(k)), False{})), Nu.n16(), m, h, {==}))

def count.sum(+m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {Count(m) == U.U(32n+m) : U32}:
  U321.u32.eq(Count(m), U.U(32n+m), all.lt(~(+k => U32.is_eq(Count(k), U.U(32n+k))), Nu.n16(), m, h, {==}))

def count.eq(+m: Nat, +n: Nat, +h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}, +g: {Nat.is_lt(n, Nu.n16()) == True{} : Bool}) -> {U32.is_eq(Count(m), Count(n)) == Nat.is_eq(m, n) : Bool}:
  %Equal.sym(U32, Count(m), U.U(32n+m), count.sum(m, h)) : {U32.is_eq(_, Count(n)) == Nat.is_eq(m, n) : Bool}
  %Equal.sym(U32, Count(n), U.U(32n+n), count.sum(n, g)) : {U32.is_eq(U.U(32n+m), _) == Nat.is_eq(m, n) : Bool}
  %Equal.sym(Cmp, U32.cmp(U.U(32n+m), U.U(32n+n)), Nat.cmp(32n+m, 32n+n), U.cmp(32n+m, 32n+n, N.fits.le(Nu.n32(), 32n+m, Nu.n48(), K.lt.weak(m, Nu.n16(), h), {==}), N.fits.le(Nu.n32(), 32n+n, Nu.n48(), K.lt.weak(n, Nu.n16(), g), {==}))) : {Cmp.is_eq(_) == Nat.is_eq(m, n) : Bool}
  {==}

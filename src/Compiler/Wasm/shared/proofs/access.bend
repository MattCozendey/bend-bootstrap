# Facts about Wasm: loads and stores
# ==================================
#
# Mem.word(j, m) is the word of the index j, a natural, in the memory m. A load
# or a store at the byte address 8x with the offset 8i is at the word x + i.
# Q.times2(3n, x) is 8x, and Q.times2(16n, p) the bytes of p pages.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ./mem.bend as M
import ./memw.bend as Mw
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/digits.bend as Dg
import ../../Link/proofs/terms.bend as Te

# Doubles
# -------

# Pages
# -----

# the words of p pages
def add.times2(x: Nat, i: Nat) -> Word(64n):
  Word.add(64n, N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i)))

def Pages.words(p: Nat) -> Nat:
  Nat.mul(p, 8192n)

# the memory of p pages has the word j
def Has(p: Nat, j: Nat) -> Data:
  K.Yes(Nat.is_lt(j, Pages.words(p)))

# p is no more than the most pages that a memory may have
def Few(p: Nat) -> Data:
  K.Yes(Nat.is_le(p, U32.to_nat(65536)))

def pages.words(+p: Nat) -> {Pages.words(p) == Q.times2(13n, p) : Nat}:
  Dou.mul.times2(13n, p)

# as many pages as a memory may have
def pages.fit(+p: Nat, +h: Few(p)) -> K.Yes(N.fits(32n, p)):
  N.fits.le(32n, p, U32.to_nat(65536), Bo.to(True{}, Te.is_le.of2(p), Equal.sym(Bool, Te.is_le.of2(p), True{}, h), {==}), Dou.fits.u32(65536))

# In bounds
# ---------

# k bytes from the address x + y on are in the memory of p pages
def inside(+p: Nat, +x: Nat, +y: Nat, +k: Nat, +hp: K.Yes(N.fits(64n, p)), +hx: K.Yes(N.fits(64n, x)), +hy: K.Yes(N.fits(64n, y)), +hk: K.Yes(N.fits(64n, k)),
  +h: K.Yes(Nat.is_le(Nat.add(Nat.add(x, y), k), Q.times2(16n, p)))) ->
  K.Yes(Mm.Wasm.Mem.fits(N.from(64n, p), Word.add(80n, Mm.Wasm.Mem.wide(N.from(64n, x)), Mm.Wasm.Mem.wide(N.from(64n, y))), N.from(64n, k))):
  -t4 = Word.add(80n, N.from(80n, x), N.from(80n, y))
  -t3 = Mm.Wasm.Mem.wide(N.from(64n, k))
  -t2 = N.from(80n, Nat.add(Nat.add(x, y), k))
  -t1 = Mm.Wasm.Mem.size_bytes(N.from(64n, p))
  +fb = Dou.fits.times2(16n, 64n, p, hp)
  %Equal.sym(Word(80n), Mm.Wasm.Mem.wide(N.from(64n, x)), N.from(80n, x), N.pad(x, 64n, 16n, hx)) :
    K.Yes(Cmp.is_le(Word.cmp(80n, Word.add(80n, Word.add(80n, _, Mm.Wasm.Mem.wide(N.from(64n, y))), t3), t1)))
  %Equal.sym(Word(80n), Mm.Wasm.Mem.wide(N.from(64n, y)), N.from(80n, y), N.pad(y, 64n, 16n, hy)) :
    K.Yes(Cmp.is_le(Word.cmp(80n, Word.add(80n, Word.add(80n, N.from(80n, x), _), t3), t1)))
  %Equal.sym(Word(80n), t3, N.from(80n, k), N.pad(k, 64n, 16n, hk)) :
    K.Yes(Cmp.is_le(Word.cmp(80n, Word.add(80n, t4, _), t1)))
  %Equal.sym(Word(80n), t4, N.from(80n, Nat.add(x, y)), N.add(x, y, 80n)) :
    K.Yes(Cmp.is_le(Word.cmp(80n, Word.add(80n, _, N.from(80n, k)), t1)))
  %Equal.sym(Word(80n), Word.add(80n, N.from(80n, Nat.add(x, y)), N.from(80n, k)), t2, N.add(Nat.add(x, y), k, 80n)) :
    K.Yes(Cmp.is_le(Word.cmp(80n, _, t1)))
  %Equal.sym(Word(80n), t1, N.from(80n, Q.times2(16n, p)), Dg.zeros(16n, 64n, p)) :
    K.Yes(Cmp.is_le(Word.cmp(80n, t2, _)))
  %Equal.sym(Cmp, Word.cmp(80n, t2, N.from(80n, Q.times2(16n, p))), Nat.cmp(Nat.add(Nat.add(x, y), k), Q.times2(16n, p)),
    Q.cmp(80n, Nat.add(Nat.add(x, y), k), Q.times2(16n, p), N.fits.le(80n, Nat.add(Nat.add(x, y), k), Q.times2(16n, p), h, fb), fb)) :
    K.Yes(Cmp.is_le(_))
  h

# Words
# -----

def Mem.word(j: Nat, +m: Mm.Wasm.Bytes) -> Word(64n):
  Mw.Mem.at(N.from(29n, j), m)

def Mem.set(j: Nat, m: Mm.Wasm.Bytes, v: Word(64n)) -> Mm.Wasm.Bytes:
  Mw.Mem.put(N.from(29n, j), m, v)

# the address of the byte b0 + 2 b1 + 4 b2 of the word j
def Addr(b0: Bool, b1: Bool, b2: Bool, j: Nat) -> Nat:
  Q.bit(b0, Q.bit(b1, Q.bit(b2, j)))

def addr.bits(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat) -> {Sd.Word.low(32n, 32n, N.from(64n, Addr(b0, b1, b2, j))) == Mw.addr(b0, b1, b2, N.from(29n, j)) : Word(32n)}:
  -t1 = Mw.addr(b0, b1, b2, N.from(29n, j))
  %Equal.sym(Word(32n), Sd.Word.low(32n, 32n, N.from(64n, Addr(b0, b1, b2, j))), N.from(32n, Addr(b0, b1, b2, j)), N.low(Addr(b0, b1, b2, j), 32n, 32n)) : {_ == t1 : Word(32n)}
  %Equal.sym(Word(32n), N.from(32n, Addr(b0, b1, b2, j)), WCon{b0, N.from(31n, Q.bit(b1, Q.bit(b2, j)))}, Q.from.bit(b0, Q.bit(b1, Q.bit(b2, j)), 31n)) : {_ == t1 : Word(32n)}
  %Equal.sym(Word(31n), N.from(31n, Q.bit(b1, Q.bit(b2, j))), WCon{b1, N.from(30n, Q.bit(b2, j))}, Q.from.bit(b1, Q.bit(b2, j), 30n)) : {WCon{b0, _} == t1 : Word(32n)}
  %Equal.sym(Word(30n), N.from(30n, Q.bit(b2, j)), WCon{b2, N.from(29n, j)}, Q.from.bit(b2, j, 29n)) : {WCon{b0, WCon{b1, _}} == t1 : Word(32n)}
  {==}

# 8x + 8i is 8(x + i)
def sum(+x: Nat, +i: Nat) -> {add.times2(x, i) == N.from(64n, Q.times2(3n, Nat.add(x, i))) : Word(64n)}:
  %Equal.sym(Nat, Q.times2(3n, Nat.add(x, i)), Nat.add(Q.times2(3n, x), Q.times2(3n, i)), Dou.times2.sum(3n, x, i)) :
    {add.times2(x, i) == N.from(64n, _) : Word(64n)}
  N.add(Q.times2(3n, x), Q.times2(3n, i), 64n)

# the words of p pages end before their last byte
def bound.up(+j: Nat, +p: Nat, h: Has(p, j)) -> K.Yes(Nat.is_le(Q.times2(3n, 1n+j), Q.times2(16n, p))):
  %Equal.sym(Nat, Q.times2(16n, p), Q.times2.times2(p), Dou.times2.add(13n, 3n, p)) : K.Yes(Nat.is_le(Q.times2(3n, 1n+j), _))
  Dou.times2.le(3n, 1n+j, Q.times2(13n, p), (%pages.words(p) : K.Yes(Nat.is_le(1n+j, _)); K.lt.le(j, Pages.words(p), Bo.to(True{}, Cmp.is_lt(Nat.cmp(j, Pages.words(p))), Equal.sym(Bool, Cmp.is_lt(Nat.cmp(j, Pages.words(p))), True{}, h), {==})) : K.Yes(Nat.is_le(1n+j, Q.times2(13n, p)))))

def bound.word(+x: Nat, +i: Nat, +p: Nat, h: Has(p, Nat.add(x, i))) ->
  K.Yes(Nat.is_le(Nat.add(Nat.add(Q.times2(3n, x), Q.times2(3n, i)), 8n), Q.times2(16n, p))):
  %Dou.times2.sum(3n, x, i) : K.Yes(Nat.is_le(Nat.add(_, 8n), Q.times2(16n, p)))
  %Dou.times2.sum(3n, Nat.add(x, i), 1n) : K.Yes(Nat.is_le(_, Q.times2(16n, p)))
  %K.add.comm(1n, Nat.add(x, i)) : K.Yes(Nat.is_le(Q.times2(3n, _), Q.times2(16n, p)))
  bound.up(Nat.add(x, i), p, h)

# a memory of p pages
def Pages(p: Nat, m: Mm.Wasm.Bytes) -> Mm.Wasm.Mem:
  Mm.Wasm.Mem{False{}, N.from(64n, p), None{}, m}

def load.word(+x: Nat, +i: Nat, +p: Nat, +m: Mm.Wasm.Bytes, +hp: K.Yes(N.fits(64n, p)), +hx: K.Yes(N.fits(64n, Q.times2(3n, x))), +hi: K.Yes(N.fits(64n, Q.times2(3n, i))),
  +h: Has(p, Nat.add(x, i))) ->
  {Mm.Wasm.Mem.load(8n, Pages(p, m), N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i))) == Some{Mem.word(Nat.add(x, i), m)} : Maybe<&2, Word(64n)>}:
  +j = Nat.add(x, i)
  +a = N.from(64n, Q.times2(3n, j))
  -t1 = M.Tree.read(8n, Sd.Word.low(32n, 32n, a), m)
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(N.from(64n, p), Word.add(80n, Mm.Wasm.Mem.wide(N.from(64n, Q.times2(3n, x))), Mm.Wasm.Mem.wide(N.from(64n, Q.times2(3n, i)))), N.from(64n, 8n)), True{},
    inside(p, Q.times2(3n, x), Q.times2(3n, i), 8n, hp, hx, hi, {==}, bound.word(x, i, p, h))) :
    {Mm.Wasm.Mem.load.if(_, 8n, False{}, m, add.times2(x, i)) == Some{Mem.word(j, m)} : Maybe<&2, Word(64n)>}
  %Equal.sym(Word(64n), add.times2(x, i), a, sum(x, i)) : {Some{Mm.Wasm.Bytes.read(8n, False{}, m, _)} == Some{Mem.word(j, m)} : Maybe<&2, Word(64n)>}
  %Equal.sym(Word(64n), Mm.Wasm.Bytes.read(8n, False{}, m, a), t1, M.read.eq(8n, a, m)) : {Some{_} == Some{Mem.word(j, m)} : Maybe<&2, Word(64n)>}
  %addr.bits(False{}, False{}, False{}, j) : {Some{t1} == Some{M.Tree.read(8n, _, m)} : Maybe<&2, Word(64n)>}
  {==}

def store.word(+x: Nat, +i: Nat, +p: Nat, +m: Mm.Wasm.Bytes, +v: Word(64n), +hp: K.Yes(N.fits(64n, p)), +hx: K.Yes(N.fits(64n, Q.times2(3n, x))), +hi: K.Yes(N.fits(64n, Q.times2(3n, i))),
  +h: Has(p, Nat.add(x, i))) ->
  {Mm.Wasm.Mem.store(8n, Pages(p, m), N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i)), v) == Some{Pages(p, Mem.set(Nat.add(x, i), m, v))} : Maybe<&2, Mm.Wasm.Mem>}:
  +j = Nat.add(x, i)
  -t1 = Pages(p, Mem.set(j, m, v))
  +a = N.from(64n, Q.times2(3n, j))
  -t2 = M.Tree.write(8n, Sd.Word.low(32n, 32n, a), m, v)
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(N.from(64n, p), Word.add(80n, Mm.Wasm.Mem.wide(N.from(64n, Q.times2(3n, x))), Mm.Wasm.Mem.wide(N.from(64n, Q.times2(3n, i)))), N.from(64n, 8n)), True{},
    inside(p, Q.times2(3n, x), Q.times2(3n, i), 8n, hp, hx, hi, {==}, bound.word(x, i, p, h))) :
    {Mm.Wasm.Mem.store.if(_, 8n, False{}, N.from(64n, p), None{}, m, add.times2(x, i), v) == Some{t1} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Word(64n), add.times2(x, i), a, sum(x, i)) : {Some{Pages(p, Mm.Wasm.Bytes.write(8n, False{}, _, m, v))} == Some{t1} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.write(8n, False{}, a, m, v), t2, M.write.eq(8n, a, m, v)) : {Some{Pages(p, _)} == Some{t1} : Maybe<&2, Mm.Wasm.Mem>}
  %addr.bits(False{}, False{}, False{}, j) : {Some{Pages(p, t2)} == Some{Pages(p, M.Tree.write(8n, _, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  {==}

# Bytes
# -----

# the byte b0 + 2 b1 + 4 b2 of the word j
def Mem.byte(b0: Bool, b1: Bool, b2: Bool, j: Nat, +m: Mm.Wasm.Bytes) -> Word(8n):
  Mw.nth(Mw.place(b0, b1, b2), 8n, Mem.word(j, m))

def Mem.byte.set(b0: Bool, b1: Bool, b2: Bool, j: Nat, +m: Mm.Wasm.Bytes, b: Word(8n)) -> Mm.Wasm.Bytes:
  Mw.Mem.byte(b0, b1, b2, N.from(29n, j), m, b)

def bit.up(b: Bool, +n: Nat, +k: Nat, +h: K.Yes(Nat.is_le(1n+n, k))) -> K.Yes(Nat.is_le(1n+Q.bit(b, n), Nat.double(k))):
  match b:
    case False{}:
      K.le.trans(1n+Nat.double(n), 2n+Nat.double(n), Nat.double(k), K.le.succ(Nat.double(n), Nat.double(n), K.le.refl(Nat.double(n))), Dou.times2.le(1n, 1n+n, k, h))
    case True{}:
      Dou.times2.le(1n, 1n+n, k, h)

def bound.byte(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +p: Nat, h: Has(p, j)) ->
  K.Yes(Nat.is_le(Nat.add(Nat.add(Addr(b0, b1, b2, j), 0n), 1n), Q.times2(16n, p))):
  %Equal.sym(Nat, Nat.add(Addr(b0, b1, b2, j), 0n), Addr(b0, b1, b2, j), K.add.zero(Addr(b0, b1, b2, j))) : K.Yes(Nat.is_le(Nat.add(_, 1n), Q.times2(16n, p)))
  %K.add.comm(1n, Addr(b0, b1, b2, j)) : K.Yes(Nat.is_le(_, Q.times2(16n, p)))
  K.le.trans(1n+Addr(b0, b1, b2, j), Q.times2(3n, 1n+j), Q.times2(16n, p),
    bit.up(b0, Q.bit(b1, Q.bit(b2, j)), Nat.double(Nat.double(1n+j)), bit.up(b1, Q.bit(b2, j), Nat.double(1n+j), bit.up(b2, j, 1n+j, K.le.refl(j)))), bound.up(j, p, h))

def alone(b: Word(8n)) -> {Sd.Word.cat(8n, 0n, b, WNil{}) == b : Word(8n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def alone.low(b: Word(8n)) -> {Sd.Word.low(8n, 0n, b) == b : Word(8n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def sum.zero(+n: Nat) -> {Word.add(64n, N.from(64n, n), N.from(64n, 0n)) == N.from(64n, n) : Word(64n)}:
  W.adc.zero(64n, N.from(64n, n))

def fits.lt(w: Nat, +n: Nat, +h: K.Yes(Nat.is_lt(n, Q.times2(w, 1n)))) -> K.Yes(N.fits(w, n)):
  match w:
    case 0n:
      %Equal.sym(Nat, n, 0n, K.lt.one(n, h)) : K.Yes(N.fits(0n, _))
      {==}
    case 1n++p:
      -t1 = Nat.double(Q.times2(p, 1n))
      %Q.halves(n) : K.Yes(N.fits(1n+p, _))
      Q.fits.bit(Q.odd(n), Q.half(n), p, fits.lt(p, Q.half(n), Dou.lt.unbit(Q.odd(n), Q.half(n), Q.times2(p, 1n),
        (%Equal.sym(Nat, Q.bit(Q.odd(n), Q.half(n)), n, Q.halves(n)) : K.Yes(Nat.is_lt(_, t1));
         %Equal.sym(Nat, t1, Q.times2(1n+p, 1n), Q.times2.out(p, 1n)) : K.Yes(Nat.is_lt(n, _));
         h
         : K.Yes(Nat.is_lt(Q.bit(Q.odd(n), Q.half(n)), t1))))))

# the most pages of a memory
def most() -> {U32.to_nat(65536) == Q.times2(16n, 1n) : Nat}:
  %N.fits.eq(32n, Q.times2(16n, 1n), Dou.fits.times2(16n, 16n, 1n, {==})) : {U32.to_nat(65536) == _ : Nat}
  %Equal.trans(Word(32n), H.bits(65536), Sd.Word.cat(16n, 16n, Word.zero(16n), N.from(16n, 1n)), N.from(32n, Q.times2(16n, 1n)), {==}, Dg.zeros(16n, 16n, 1n)) : {U32.to_nat(65536) == U32.to_nat(U32{_}) : Nat}
  {==}

# the index of a word of a memory has 29 bits
def index.fits(+j: Nat, +p: Nat, +h: Has(p, j), +l: Few(p)) -> K.Yes(N.fits(29n, j)):
  fits.lt(Nat.add(16n, 13n), j, K.lt.le.lt(j, Pages.words(p), Q.times2(Nat.add(16n, 13n), 1n), Bo.to(True{}, Cmp.is_lt(Nat.cmp(j, Pages.words(p))), Equal.sym(Bool, Cmp.is_lt(Nat.cmp(j, Pages.words(p))), True{}, h), {==}), (%Equal.sym(Nat, Pages.words(p), Q.times2(13n, p), pages.words(p)) : K.Yes(Nat.is_le(_, Q.times2(Nat.add(16n, 13n), 1n))); %Equal.sym(Nat, Q.times2(Nat.add(16n, 13n), 1n), Q.times2(13n, Q.times2(16n, 1n)), Dou.times2.add(16n, 13n, 1n)) : K.Yes(Nat.is_le(Q.times2(13n, p), _)); Dou.times2.le(13n, p, Q.times2(16n, 1n), (%most() : K.Yes(Nat.is_le(p, _)); Bo.to(True{}, Te.is_le.of2(p), Equal.sym(Bool, Te.is_le.of2(p), True{}, l), {==}) : K.Yes(Nat.is_le(p, Q.times2(16n, 1n))))) : K.Yes(Nat.is_le(Pages.words(p), Q.times2(Nat.add(16n, 13n), 1n))))))

# two indices, two words
def other(+i: Nat, +j: Nat, +hi: K.Yes(N.fits(29n, i)), +hj: K.Yes(N.fits(29n, j)), h: K.No(Nat.is_eq(j, i))) -> M.Other(29n, N.from(29n, j), N.from(29n, i)):
  %Equal.sym(Cmp, Word.cmp(29n, N.from(29n, j), N.from(29n, i)), Nat.cmp(j, i), Q.cmp(29n, j, i, hj, hi)) : K.No(Cmp.is_eq(_))
  h

def word.set(+j: Nat, +m: Mm.Wasm.Bytes, +v: Word(64n)) -> {Mem.word(j, Mem.set(j, m, v)) == v : Word(64n)}:
  Mw.at.put(N.from(29n, j), m, v)

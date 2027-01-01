# Facts about Wasm: loads and stores
# ==================================
#
# Mem.word(j, m) is the word of the index j, a natural, in the memory m. A load
# or a store at the byte address 8x with the offset 8i is at the word x + i.
# Q.times2(3n, x) is 8x, and Q.times2(16n, p) the bytes of p pages.

import Base
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/memory.bend as Mm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ./mem.bend as M
import ./memw.bend as Mw
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/nums.bend as Nu

# Doubles
# -------

def times2.add(k: Nat, +a: Nat, +b: Nat) -> {Q.times2(k, Nat.add(a, b)) == Nat.add(Q.times2(k, a), Q.times2(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Dou.double.add(a, b)) : {Q.times2(p, _) == Nat.add(Q.times2(p, Nat.double(a)), Q.times2(p, Nat.double(b))) : Nat}
      times2.add(p, Nat.double(a), Nat.double(b))

def times2.twice(j: Nat, +k: Nat, +n: Nat) -> {Q.times2(Nat.add(j, k), n) == Q.times2(k, Q.times2(j, n)) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      times2.twice(p, k, Nat.double(n))

def mul.times2(k: Nat, +p: Nat) -> {Nat.mul(p, Q.times2(k, 1n)) == Q.times2(k, p) : Nat}:
  match k:
    case 0n:
      Li.mul.one(p)
    case 1n++j:
      %Q.times2.out(j, 1n) : {Nat.mul(p, _) == Q.times2(1n+j, p) : Nat}
      %Q.times2.out(j, p) : {Nat.mul(p, Nat.double(Q.times2(j, 1n))) == _ : Nat}
      Equal.trans(Nat, Nat.mul(p, Nat.double(Q.times2(j, 1n))), Nat.double(Nat.mul(p, Q.times2(j, 1n))), Nat.double(Q.times2(j, p)),
        Dou.mul.double(p, Q.times2(j, 1n)), Equal.cong(Nat, Nat, n => Nat.double(n), Nat.mul(p, Q.times2(j, 1n)), Q.times2(j, p), mul.times2(j, p)))

# Pages
# -----

# the words of p pages
def Pages.words(p: Nat) -> Nat:
  Nat.mul(p, Nu.n8192())

# the memory of p pages has the word j
def Has(p: Nat, j: Nat) -> Data:
  {Nat.is_lt(j, Pages.words(p)) == True{} : Bool}

def has.lt(-p: Nat, -j: Nat, h: Has(p, j)) -> {Nat.is_lt(j, Pages.words(p)) == True{} : Bool}:
  h

# p is no more than the most pages that a memory may have
def Few(p: Nat) -> Data:
  {Nat.is_le(p, U32.to_nat(65536)) == True{} : Bool}

# Few opens to its text here, and Bend counts up to no number
def few.le(+p: Nat, h: Few(p)) -> {Nat.is_le(p, U32.to_nat(65536)) == True{} : Bool}:
  %h : {Nat.is_le(p, U32.to_nat(65536)) == _ : Bool}
  {==}

# the other way Bend counts, so the count is here only
def few.in(+p: Nat, h: {Nat.is_le(p, U32.to_nat(65536)) == True{} : Bool}) -> Few(p):
  h

def pages.words(+p: Nat) -> {Pages.words(p) == Q.times2(13n, p) : Nat}:
  mul.times2(13n, p)

# as many pages as a memory may have
def pages.fit(+p: Nat, +h: Few(p)) -> {N.fits(Nu.n32(), p) == True{} : Bool}:
  N.fits.le(Nu.n32(), p, U32.to_nat(65536), few.le(p, h), Dou.fits.u32(65536))

# In bounds
# ---------

def zeros(k: Nat, +w: Nat, +n: Nat) -> {Sd.Word.cat(k, w, Word.zero(k), N.from(w, n)) == N.from(Nat.add(k, w), Q.times2(k, n)) : Word(Nat.add(k, w))}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, n) : {Sd.Word.cat(1n+p, w, Word.zero(1n+p), N.from(w, n)) == N.from(1n+Nat.add(p, w), _) : Word(1n+Nat.add(p, w))}
      %Equal.sym(Word(1n+Nat.add(p, w)), N.from(1n+Nat.add(p, w), Nat.double(Q.times2(p, n))), WCon{False{}, N.from(Nat.add(p, w), Q.times2(p, n))}, Q.from.double(Q.times2(p, n), Nat.add(p, w))) :
        {Sd.Word.cat(1n+p, w, Word.zero(1n+p), N.from(w, n)) == _ : Word(1n+Nat.add(p, w))}
      W.con.eq(Nat.add(p, w), False{}, Sd.Word.cat(p, w, Word.zero(p), N.from(w, n)), N.from(Nat.add(p, w), Q.times2(p, n)), zeros(p, w, n))

# k bytes from the address x + y on are in the memory of p pages
def inside(+p: Nat, +x: Nat, +y: Nat, +k: Nat, +hp: {N.fits(Nu.n64(), p) == True{} : Bool}, +hx: {N.fits(Nu.n64(), x) == True{} : Bool}, +hy: {N.fits(Nu.n64(), y) == True{} : Bool}, +hk: {N.fits(Nu.n64(), k) == True{} : Bool},
  +h: {Nat.is_le(Nat.add(Nat.add(x, y), k), Q.times2(Nu.n16(), p)) == True{} : Bool}) ->
  {Mm.Wasm.Mem.fits(N.from(Nu.n64(), p), Word.add(Nu.n80(), Mm.Wasm.Mem.wide(N.from(Nu.n64(), x)), Mm.Wasm.Mem.wide(N.from(Nu.n64(), y))), N.from(Nu.n64(), k)) == True{} : Bool}:
  +fb = Dou.fits.times2(Nu.n16(), Nu.n64(), p, hp)
  %Equal.sym(Word(Nu.n80()), Mm.Wasm.Mem.wide(N.from(Nu.n64(), x)), N.from(Nu.n80(), x), N.pad(x, Nu.n64(), Nu.n16(), hx)) :
    {Cmp.is_le(Word.cmp(Nu.n80(), Word.add(Nu.n80(), Word.add(Nu.n80(), _, Mm.Wasm.Mem.wide(N.from(Nu.n64(), y))), Mm.Wasm.Mem.wide(N.from(Nu.n64(), k))), Mm.Wasm.Mem.size_bytes(N.from(Nu.n64(), p)))) == True{} : Bool}
  %Equal.sym(Word(Nu.n80()), Mm.Wasm.Mem.wide(N.from(Nu.n64(), y)), N.from(Nu.n80(), y), N.pad(y, Nu.n64(), Nu.n16(), hy)) :
    {Cmp.is_le(Word.cmp(Nu.n80(), Word.add(Nu.n80(), Word.add(Nu.n80(), N.from(Nu.n80(), x), _), Mm.Wasm.Mem.wide(N.from(Nu.n64(), k))), Mm.Wasm.Mem.size_bytes(N.from(Nu.n64(), p)))) == True{} : Bool}
  %Equal.sym(Word(Nu.n80()), Mm.Wasm.Mem.wide(N.from(Nu.n64(), k)), N.from(Nu.n80(), k), N.pad(k, Nu.n64(), Nu.n16(), hk)) :
    {Cmp.is_le(Word.cmp(Nu.n80(), Word.add(Nu.n80(), Word.add(Nu.n80(), N.from(Nu.n80(), x), N.from(Nu.n80(), y)), _), Mm.Wasm.Mem.size_bytes(N.from(Nu.n64(), p)))) == True{} : Bool}
  %Equal.sym(Word(Nu.n80()), Word.add(Nu.n80(), N.from(Nu.n80(), x), N.from(Nu.n80(), y)), N.from(Nu.n80(), Nat.add(x, y)), N.add(x, y, Nu.n80())) :
    {Cmp.is_le(Word.cmp(Nu.n80(), Word.add(Nu.n80(), _, N.from(Nu.n80(), k)), Mm.Wasm.Mem.size_bytes(N.from(Nu.n64(), p)))) == True{} : Bool}
  %Equal.sym(Word(Nu.n80()), Word.add(Nu.n80(), N.from(Nu.n80(), Nat.add(x, y)), N.from(Nu.n80(), k)), N.from(Nu.n80(), Nat.add(Nat.add(x, y), k)), N.add(Nat.add(x, y), k, Nu.n80())) :
    {Cmp.is_le(Word.cmp(Nu.n80(), _, Mm.Wasm.Mem.size_bytes(N.from(Nu.n64(), p)))) == True{} : Bool}
  %Equal.sym(Word(Nu.n80()), Mm.Wasm.Mem.size_bytes(N.from(Nu.n64(), p)), N.from(Nu.n80(), Q.times2(Nu.n16(), p)), zeros(Nu.n16(), Nu.n64(), p)) :
    {Cmp.is_le(Word.cmp(Nu.n80(), N.from(Nu.n80(), Nat.add(Nat.add(x, y), k)), _)) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n80(), N.from(Nu.n80(), Nat.add(Nat.add(x, y), k)), N.from(Nu.n80(), Q.times2(Nu.n16(), p))), Nat.cmp(Nat.add(Nat.add(x, y), k), Q.times2(Nu.n16(), p)),
    Q.cmp(Nu.n80(), Nat.add(Nat.add(x, y), k), Q.times2(Nu.n16(), p), N.fits.le(Nu.n80(), Nat.add(Nat.add(x, y), k), Q.times2(Nu.n16(), p), h, fb), fb)) :
    {Cmp.is_le(_) == True{} : Bool}
  h

# Words
# -----

def Mem.word(j: Nat, +m: Mm.Wasm.Bytes()) -> Word(Nu.n64()):
  Mw.Mem.at(N.from(Nu.n29(), j), m)

def Mem.set(j: Nat, m: Mm.Wasm.Bytes(), v: Word(Nu.n64())) -> Mm.Wasm.Bytes():
  Mw.Mem.put(N.from(Nu.n29(), j), m, v)

# the address of the byte b0 + 2 b1 + 4 b2 of the word j
def Addr(b0: Bool, b1: Bool, b2: Bool, j: Nat) -> Nat:
  Q.bit(b0, Q.bit(b1, Q.bit(b2, j)))

def addr.bits(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat) -> {Sd.Word.low(Nu.n32(), Nu.n32(), N.from(Nu.n64(), Addr(b0, b1, b2, j))) == Mw.addr(b0, b1, b2, N.from(Nu.n29(), j)) : Word(Nu.n32())}:
  %Equal.sym(Word(Nu.n32()), Sd.Word.low(Nu.n32(), Nu.n32(), N.from(Nu.n64(), Addr(b0, b1, b2, j))), N.from(Nu.n32(), Addr(b0, b1, b2, j)), N.low(Addr(b0, b1, b2, j), Nu.n32(), Nu.n32())) : {_ == Mw.addr(b0, b1, b2, N.from(Nu.n29(), j)) : Word(Nu.n32())}
  %Equal.sym(Word(Nu.n32()), N.from(Nu.n32(), Addr(b0, b1, b2, j)), WCon{b0, N.from(Nu.n31(), Q.bit(b1, Q.bit(b2, j)))}, Q.from.bit(b0, Q.bit(b1, Q.bit(b2, j)), Nu.n31())) : {_ == Mw.addr(b0, b1, b2, N.from(Nu.n29(), j)) : Word(Nu.n32())}
  %Equal.sym(Word(Nu.n31()), N.from(Nu.n31(), Q.bit(b1, Q.bit(b2, j))), WCon{b1, N.from(Nu.n30(), Q.bit(b2, j))}, Q.from.bit(b1, Q.bit(b2, j), Nu.n30())) : {WCon{b0, _} == Mw.addr(b0, b1, b2, N.from(Nu.n29(), j)) : Word(Nu.n32())}
  %Equal.sym(Word(Nu.n30()), N.from(Nu.n30(), Q.bit(b2, j)), WCon{b2, N.from(Nu.n29(), j)}, Q.from.bit(b2, j, Nu.n29())) : {WCon{b0, WCon{b1, _}} == Mw.addr(b0, b1, b2, N.from(Nu.n29(), j)) : Word(Nu.n32())}
  {==}

# 8x + 8i is 8(x + i)
def sum(+x: Nat, +i: Nat) -> {Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), Q.times2(3n, i))) == N.from(Nu.n64(), Q.times2(3n, Nat.add(x, i))) : Word(Nu.n64())}:
  %Equal.sym(Nat, Q.times2(3n, Nat.add(x, i)), Nat.add(Q.times2(3n, x), Q.times2(3n, i)), times2.add(3n, x, i)) :
    {Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), Q.times2(3n, i))) == N.from(Nu.n64(), _) : Word(Nu.n64())}
  N.add(Q.times2(3n, x), Q.times2(3n, i), Nu.n64())

# the words of p pages end before their last byte
def bound.up(+j: Nat, +p: Nat, h: Has(p, j)) -> {Nat.is_le(Q.times2(3n, 1n+j), Q.times2(Nu.n16(), p)) == True{} : Bool}:
  %Equal.sym(Nat, Q.times2(Nu.n16(), p), Q.times2(3n, Q.times2(13n, p)), times2.twice(13n, 3n, p)) : {Nat.is_le(Q.times2(3n, 1n+j), _) == True{} : Bool}
  Dou.times2.le(3n, 1n+j, Q.times2(13n, p), (%pages.words(p) : {Nat.is_le(1n+j, _) == True{} : Bool}; K.lt.le(j, Pages.words(p), has.lt(p, j, h)) : {Nat.is_le(1n+j, Q.times2(13n, p)) == True{} : Bool}))

def bound.word(+x: Nat, +i: Nat, +p: Nat, h: Has(p, Nat.add(x, i))) ->
  {Nat.is_le(Nat.add(Nat.add(Q.times2(3n, x), Q.times2(3n, i)), 8n), Q.times2(Nu.n16(), p)) == True{} : Bool}:
  %times2.add(3n, x, i) : {Nat.is_le(Nat.add(_, 8n), Q.times2(Nu.n16(), p)) == True{} : Bool}
  %times2.add(3n, Nat.add(x, i), 1n) : {Nat.is_le(_, Q.times2(Nu.n16(), p)) == True{} : Bool}
  %K.add.comm(1n, Nat.add(x, i)) : {Nat.is_le(Q.times2(3n, _), Q.times2(Nu.n16(), p)) == True{} : Bool}
  bound.up(Nat.add(x, i), p, h)

# a memory of p pages
def Pages(p: Nat, m: Mm.Wasm.Bytes()) -> Mm.Wasm.Mem:
  Mm.Wasm.Mem{False{}, N.from(Nu.n64(), p), None{}, m}

def load.word(+x: Nat, +i: Nat, +p: Nat, +m: Mm.Wasm.Bytes(), +hp: {N.fits(Nu.n64(), p) == True{} : Bool}, +hx: {N.fits(Nu.n64(), Q.times2(3n, x)) == True{} : Bool}, +hi: {N.fits(Nu.n64(), Q.times2(3n, i)) == True{} : Bool},
  +h: Has(p, Nat.add(x, i))) ->
  {Mm.Wasm.Mem.load(8n, Pages(p, m), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), Q.times2(3n, i))) == Some{Mem.word(Nat.add(x, i), m)} : Maybe<&2, Word(Nu.n64())>}:
  +j = Nat.add(x, i)
  +a = N.from(Nu.n64(), Q.times2(3n, j))
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(N.from(Nu.n64(), p), Word.add(Nu.n80(), Mm.Wasm.Mem.wide(N.from(Nu.n64(), Q.times2(3n, x))), Mm.Wasm.Mem.wide(N.from(Nu.n64(), Q.times2(3n, i)))), N.from(Nu.n64(), 8n)), True{},
    inside(p, Q.times2(3n, x), Q.times2(3n, i), 8n, hp, hx, hi, {==}, bound.word(x, i, p, h))) :
    {Mm.Wasm.Mem.load.if(_, 8n, False{}, m, Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), Q.times2(3n, i)))) == Some{Mem.word(j, m)} : Maybe<&2, Word(Nu.n64())>}
  %Equal.sym(Word(Nu.n64()), Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), Q.times2(3n, i))), a, sum(x, i)) : {Some{Mm.Wasm.Bytes.read(8n, False{}, m, _)} == Some{Mem.word(j, m)} : Maybe<&2, Word(Nu.n64())>}
  %Equal.sym(Word(Nu.n64()), Mm.Wasm.Bytes.read(8n, False{}, m, a), M.Tree.read(8n, Sd.Word.low(Nu.n32(), Nu.n32(), a), m), M.read.eq(8n, a, m)) : {Some{_} == Some{Mem.word(j, m)} : Maybe<&2, Word(Nu.n64())>}
  Equal.cong(Word(Nu.n32()), Maybe<&2, Word(Nu.n64())>, w => Some{M.Tree.read(8n, w, m)}, Sd.Word.low(Nu.n32(), Nu.n32(), a), Mw.addr(False{}, False{}, False{}, N.from(Nu.n29(), j)), addr.bits(False{}, False{}, False{}, j))

def store.word(+x: Nat, +i: Nat, +p: Nat, +m: Mm.Wasm.Bytes(), +v: Word(Nu.n64()), +hp: {N.fits(Nu.n64(), p) == True{} : Bool}, +hx: {N.fits(Nu.n64(), Q.times2(3n, x)) == True{} : Bool}, +hi: {N.fits(Nu.n64(), Q.times2(3n, i)) == True{} : Bool},
  +h: Has(p, Nat.add(x, i))) ->
  {Mm.Wasm.Mem.store(8n, Pages(p, m), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), Q.times2(3n, i)), v) == Some{Pages(p, Mem.set(Nat.add(x, i), m, v))} : Maybe<&2, Mm.Wasm.Mem>}:
  +j = Nat.add(x, i)
  +a = N.from(Nu.n64(), Q.times2(3n, j))
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(N.from(Nu.n64(), p), Word.add(Nu.n80(), Mm.Wasm.Mem.wide(N.from(Nu.n64(), Q.times2(3n, x))), Mm.Wasm.Mem.wide(N.from(Nu.n64(), Q.times2(3n, i)))), N.from(Nu.n64(), 8n)), True{},
    inside(p, Q.times2(3n, x), Q.times2(3n, i), 8n, hp, hx, hi, {==}, bound.word(x, i, p, h))) :
    {Mm.Wasm.Mem.store.if(_, 8n, False{}, N.from(Nu.n64(), p), None{}, m, Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), Q.times2(3n, i))), v) == Some{Pages(p, Mem.set(j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Word(Nu.n64()), Word.add(Nu.n64(), N.from(Nu.n64(), Q.times2(3n, x)), N.from(Nu.n64(), Q.times2(3n, i))), a, sum(x, i)) : {Some{Pages(p, Mm.Wasm.Bytes.write(8n, False{}, _, m, v))} == Some{Pages(p, Mem.set(j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Mm.Wasm.Bytes(), Mm.Wasm.Bytes.write(8n, False{}, a, m, v), M.Tree.write(8n, Sd.Word.low(Nu.n32(), Nu.n32(), a), m, v), M.write.eq(8n, a, m, v)) : {Some{Pages(p, _)} == Some{Pages(p, Mem.set(j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  Equal.cong(Word(Nu.n32()), Maybe<&2, Mm.Wasm.Mem>, w => Some{Pages(p, M.Tree.write(8n, w, m, v))}, Sd.Word.low(Nu.n32(), Nu.n32(), a), Mw.addr(False{}, False{}, False{}, N.from(Nu.n29(), j)), addr.bits(False{}, False{}, False{}, j))

# Bytes
# -----

# the byte b0 + 2 b1 + 4 b2 of the word j
def Mem.byte(b0: Bool, b1: Bool, b2: Bool, j: Nat, +m: Mm.Wasm.Bytes()) -> Word(8n):
  Mw.nth(Mw.place(b0, b1, b2), 8n, Mem.word(j, m))

def Mem.byte.set(b0: Bool, b1: Bool, b2: Bool, j: Nat, +m: Mm.Wasm.Bytes(), b: Word(8n)) -> Mm.Wasm.Bytes():
  Mw.Mem.byte(b0, b1, b2, N.from(Nu.n29(), j), m, b)

def bit.up(b: Bool, +n: Nat, +k: Nat, +h: {Nat.is_le(1n+n, k) == True{} : Bool}) -> {Nat.is_le(1n+Q.bit(b, n), Nat.double(k)) == True{} : Bool}:
  match b:
    case False{}:
      K.le.trans(1n+Nat.double(n), 2n+Nat.double(n), Nat.double(k), K.le.succ(Nat.double(n), Nat.double(n), K.le.refl(Nat.double(n))), Dou.times2.le(1n, 1n+n, k, h))
    case True{}:
      Dou.times2.le(1n, 1n+n, k, h)

def bound.byte(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +p: Nat, h: Has(p, j)) ->
  {Nat.is_le(Nat.add(Nat.add(Addr(b0, b1, b2, j), 0n), 1n), Q.times2(Nu.n16(), p)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Addr(b0, b1, b2, j), 0n), Addr(b0, b1, b2, j), K.add.zero(Addr(b0, b1, b2, j))) : {Nat.is_le(Nat.add(_, 1n), Q.times2(Nu.n16(), p)) == True{} : Bool}
  %K.add.comm(1n, Addr(b0, b1, b2, j)) : {Nat.is_le(_, Q.times2(Nu.n16(), p)) == True{} : Bool}
  K.le.trans(1n+Addr(b0, b1, b2, j), Q.times2(3n, 1n+j), Q.times2(Nu.n16(), p),
    bit.up(b0, Q.bit(b1, Q.bit(b2, j)), Nat.double(Nat.double(1n+j)), bit.up(b1, Q.bit(b2, j), Nat.double(1n+j), bit.up(b2, j, 1n+j, K.le.refl(j)))), bound.up(j, p, h))

def alone(b: Word(8n)) -> {Sd.Word.cat(8n, 0n, b, WNil{}) == b : Word(8n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def alone.low(b: Word(8n)) -> {Sd.Word.low(8n, 0n, b) == b : Word(8n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def sum.zero(+n: Nat) -> {Word.add(Nu.n64(), N.from(Nu.n64(), n), N.from(Nu.n64(), 0n)) == N.from(Nu.n64(), n) : Word(Nu.n64())}:
  W.adc.zero(Nu.n64(), N.from(Nu.n64(), n))

def load.byte(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +p: Nat, +m: Mm.Wasm.Bytes(), +hp: {N.fits(Nu.n64(), p) == True{} : Bool}, +hx: {N.fits(Nu.n64(), Addr(b0, b1, b2, j)) == True{} : Bool},
  +h: Has(p, j)) ->
  {Mm.Wasm.Mem.load(1n, Pages(p, m), N.from(Nu.n64(), Addr(b0, b1, b2, j)), N.from(Nu.n64(), 0n)) == Some{Mem.byte(b0, b1, b2, j, m)} : Maybe<&2, Word(8n)>}:
  +a = N.from(Nu.n64(), Addr(b0, b1, b2, j))
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(N.from(Nu.n64(), p), Word.add(Nu.n80(), Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.wide(N.from(Nu.n64(), 0n))), N.from(Nu.n64(), 1n)), True{},
    inside(p, Addr(b0, b1, b2, j), 0n, 1n, hp, hx, {==}, {==}, bound.byte(b0, b1, b2, j, p, h))) :
    {Mm.Wasm.Mem.load.if(_, 1n, False{}, m, Word.add(Nu.n64(), a, N.from(Nu.n64(), 0n))) == Some{Mem.byte(b0, b1, b2, j, m)} : Maybe<&2, Word(8n)>}
  %Equal.sym(Word(Nu.n64()), Word.add(Nu.n64(), a, N.from(Nu.n64(), 0n)), a, sum.zero(Addr(b0, b1, b2, j))) : {Some{Mm.Wasm.Bytes.read(1n, False{}, m, _)} == Some{Mem.byte(b0, b1, b2, j, m)} : Maybe<&2, Word(8n)>}
  %Equal.sym(Word(8n), Mem.byte(b0, b1, b2, j, m), M.Tree.get(Nu.n32(), Mw.addr(b0, b1, b2, N.from(Nu.n29(), j)), m), Mw.get.nth(b0, b1, b2, N.from(Nu.n29(), j), m)) : {Some{Mm.Wasm.Bytes.read(1n, False{}, m, a)} == Some{_} : Maybe<&2, Word(8n)>}
  %addr.bits(b0, b1, b2, j) : {Some{Mm.Wasm.Bytes.read(1n, False{}, m, a)} == Some{M.Tree.get(Nu.n32(), _, m)} : Maybe<&2, Word(8n)>}
  %M.get.eq(Nu.n32(), Nu.n32(), a, m) : {Some{Mm.Wasm.Bytes.read(1n, False{}, m, a)} == Some{_} : Maybe<&2, Word(8n)>}
  Equal.cong(Word(8n), Maybe<&2, Word(8n)>, w => Some{w}, Sd.Word.cat(8n, 0n, Mm.Wasm.Bytes.get.go(Nu.n32(), Nu.n32(), a, m), WNil{}), Mm.Wasm.Bytes.get.go(Nu.n32(), Nu.n32(), a, m), alone(Mm.Wasm.Bytes.get.go(Nu.n32(), Nu.n32(), a, m)))

def store.byte(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +p: Nat, +m: Mm.Wasm.Bytes(), +v: Word(8n), +hp: {N.fits(Nu.n64(), p) == True{} : Bool}, +hx: {N.fits(Nu.n64(), Addr(b0, b1, b2, j)) == True{} : Bool},
  +h: Has(p, j)) ->
  {Mm.Wasm.Mem.store(1n, Pages(p, m), N.from(Nu.n64(), Addr(b0, b1, b2, j)), N.from(Nu.n64(), 0n), v) == Some{Pages(p, Mem.byte.set(b0, b1, b2, j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}:
  +a = N.from(Nu.n64(), Addr(b0, b1, b2, j))
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(N.from(Nu.n64(), p), Word.add(Nu.n80(), Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.wide(N.from(Nu.n64(), 0n))), N.from(Nu.n64(), 1n)), True{},
    inside(p, Addr(b0, b1, b2, j), 0n, 1n, hp, hx, {==}, {==}, bound.byte(b0, b1, b2, j, p, h))) :
    {Mm.Wasm.Mem.store.if(_, 1n, False{}, N.from(Nu.n64(), p), None{}, m, Word.add(Nu.n64(), a, N.from(Nu.n64(), 0n)), v) == Some{Pages(p, Mem.byte.set(b0, b1, b2, j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Word(Nu.n64()), Word.add(Nu.n64(), a, N.from(Nu.n64(), 0n)), a, sum.zero(Addr(b0, b1, b2, j))) : {Some{Pages(p, Mm.Wasm.Bytes.write(1n, False{}, _, m, v))} == Some{Pages(p, Mem.byte.set(b0, b1, b2, j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Mm.Wasm.Bytes(), Mm.Wasm.Bytes.write(1n, False{}, a, m, v), M.Tree.write(1n, Sd.Word.low(Nu.n32(), Nu.n32(), a), m, v), M.write.eq(1n, a, m, v)) : {Some{Pages(p, _)} == Some{Pages(p, Mem.byte.set(b0, b1, b2, j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Word(8n), Sd.Word.low(8n, 0n, v), v, alone.low(v)) : {Some{Pages(p, M.Tree.set(Nu.n32(), Sd.Word.low(Nu.n32(), Nu.n32(), a), m, _))} == Some{Pages(p, Mem.byte.set(b0, b1, b2, j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  Equal.cong(Word(Nu.n32()), Maybe<&2, Mm.Wasm.Mem>, w => Some{Pages(p, M.Tree.set(Nu.n32(), w, m, v))}, Sd.Word.low(Nu.n32(), Nu.n32(), a), Mw.addr(b0, b1, b2, N.from(Nu.n29(), j)), addr.bits(b0, b1, b2, j))

def fits.lt(w: Nat, +n: Nat, +h: {Nat.is_lt(n, Q.times2(w, 1n)) == True{} : Bool}) -> {N.fits(w, n) == True{} : Bool}:
  match w:
    case 0n:
      %Equal.sym(Nat, n, 0n, K.lt.one(n, h)) : {N.fits(0n, _) == True{} : Bool}
      {==}
    case 1n++p:
      %Q.halves(n) : {N.fits(1n+p, _) == True{} : Bool}
      Q.fits.bit(Q.odd(n), Q.half(n), p, fits.lt(p, Q.half(n), Dou.lt.unbit(Q.odd(n), Q.half(n), Q.times2(p, 1n),
        (%Equal.sym(Nat, Q.bit(Q.odd(n), Q.half(n)), n, Q.halves(n)) : {Nat.is_lt(_, Nat.double(Q.times2(p, 1n))) == True{} : Bool};
         %Equal.sym(Nat, Nat.double(Q.times2(p, 1n)), Q.times2(1n+p, 1n), Q.times2.out(p, 1n)) : {Nat.is_lt(n, _) == True{} : Bool};
         h
         : {Nat.is_lt(Q.bit(Q.odd(n), Q.half(n)), Nat.double(Q.times2(p, 1n))) == True{} : Bool}))))

def index.of(+k: Nat, +j: Nat, +p: Nat, +h: Has(p, j), +l: {Nat.is_le(p, Q.times2(k, 1n)) == True{} : Bool}) -> {N.fits(Nat.add(k, 13n), j) == True{} : Bool}:
  fits.lt(Nat.add(k, 13n), j, K.lt.le.lt(j, Pages.words(p), Q.times2(Nat.add(k, 13n), 1n), has.lt(p, j, h),
    (%Equal.sym(Nat, Pages.words(p), Q.times2(13n, p), pages.words(p)) : {Nat.is_le(_, Q.times2(Nat.add(k, 13n), 1n)) == True{} : Bool};
     %Equal.sym(Nat, Q.times2(Nat.add(k, 13n), 1n), Q.times2(13n, Q.times2(k, 1n)), times2.twice(k, 13n, 1n)) : {Nat.is_le(Q.times2(13n, p), _) == True{} : Bool};
     Dou.times2.le(13n, p, Q.times2(k, 1n), l)
     : {Nat.is_le(Pages.words(p), Q.times2(Nat.add(k, 13n), 1n)) == True{} : Bool})))

# 2^16 n, for any n: the checker never counts to it
def shifted(+n: Nat, -c: Word(Nu.n32()), e: {c == Sd.Word.cat(Nu.n16(), Nu.n16(), Word.zero(Nu.n16()), N.from(Nu.n16(), n)) : Word(Nu.n32())}) -> {c == N.from(Nu.n32(), Q.times2(Nu.n16(), n)) : Word(Nu.n32())}:
  Equal.trans(Word(Nu.n32()), c, Sd.Word.cat(Nu.n16(), Nu.n16(), Word.zero(Nu.n16()), N.from(Nu.n16(), n)), N.from(Nu.n32(), Q.times2(Nu.n16(), n)), e, zeros(Nu.n16(), Nu.n16(), n))

def shifted.fits(+n: Nat, h: {N.fits(Nu.n16(), n) == True{} : Bool}) -> {N.fits(Nu.n32(), Q.times2(Nu.n16(), n)) == True{} : Bool}:
  Dou.fits.times2(Nu.n16(), Nu.n16(), n, h)

def most.word(+n: Nat, e: {H.bits(65536) == N.from(Nu.n32(), n) : Word(Nu.n32())}) -> {65536 == U32{N.from(Nu.n32(), n)} : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, H.bits(65536), N.from(Nu.n32(), n), e)

# the most pages of a memory
def most() -> {U32.to_nat(65536) == Q.times2(Nu.n16(), 1n) : Nat}:
  Equal.trans(Nat, U32.to_nat(65536), U32.to_nat(U32{N.from(Nu.n32(), Q.times2(Nu.n16(), 1n))}), Q.times2(Nu.n16(), 1n),
    Equal.cong(U32, Nat, u => U32.to_nat(u), 65536, U32{N.from(Nu.n32(), Q.times2(Nu.n16(), 1n))}, most.word(Q.times2(Nu.n16(), 1n), shifted(1n, H.bits(65536), {==}))),
    Dou.u32.number(Q.times2(Nu.n16(), 1n), shifted.fits(1n, {==})))

# the index of a word of a memory has 29 bits
def index.fits(+j: Nat, +p: Nat, +h: Has(p, j), +l: Few(p)) -> {N.fits(Nu.n29(), j) == True{} : Bool}:
  index.of(Nu.n16(), j, p, h, (%most() : {Nat.is_le(p, _) == True{} : Bool}; few.le(p, l) : {Nat.is_le(p, Q.times2(Nu.n16(), 1n)) == True{} : Bool}))

# two indices, two words
def other(+i: Nat, +j: Nat, +hi: {N.fits(Nu.n29(), i) == True{} : Bool}, +hj: {N.fits(Nu.n29(), j) == True{} : Bool}, h: {Nat.is_eq(j, i) == False{} : Bool}) -> M.Other(Nu.n29(), N.from(Nu.n29(), j), N.from(Nu.n29(), i)):
  %Equal.sym(Cmp, Word.cmp(Nu.n29(), N.from(Nu.n29(), j), N.from(Nu.n29(), i)), Nat.cmp(j, i), Q.cmp(Nu.n29(), j, i, hj, hi)) : {Cmp.is_eq(_) == False{} : Bool}
  h

def word.set(+j: Nat, +m: Mm.Wasm.Bytes(), +v: Word(Nu.n64())) -> {Mem.word(j, Mem.set(j, m, v)) == v : Word(Nu.n64())}:
  Mw.at.put(N.from(Nu.n29(), j), m, v)

def word.other(+i: Nat, +j: Nat, +m: Mm.Wasm.Bytes(), +v: Word(Nu.n64()), +hi: {N.fits(Nu.n29(), i) == True{} : Bool}, +hj: {N.fits(Nu.n29(), j) == True{} : Bool}, h: {Nat.is_eq(j, i) == False{} : Bool}) ->
  {Mem.word(i, Mem.set(j, m, v)) == Mem.word(i, m) : Word(Nu.n64())}:
  Mw.at.other(N.from(Nu.n29(), i), N.from(Nu.n29(), j), m, v, other(i, j, hi, hj, h))

def word.byte(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +m: Mm.Wasm.Bytes(), +b: Word(8n)) ->
  {Mem.word(j, Mem.byte.set(b0, b1, b2, j, m, b)) == Mw.nth.put(Mw.place(b0, b1, b2), 8n, Mem.word(j, m), b) : Word(Nu.n64())}:
  Mw.at.byte(b0, b1, b2, N.from(Nu.n29(), j), m, b)

def word.byte.other(+b0: Bool, +b1: Bool, +b2: Bool, +i: Nat, +j: Nat, +m: Mm.Wasm.Bytes(), +b: Word(8n), +hi: {N.fits(Nu.n29(), i) == True{} : Bool}, +hj: {N.fits(Nu.n29(), j) == True{} : Bool}, h: {Nat.is_eq(j, i) == False{} : Bool}) ->
  {Mem.word(i, Mem.byte.set(b0, b1, b2, j, m, b)) == Mem.word(i, m) : Word(Nu.n64())}:
  Mw.at.byte.other(b0, b1, b2, N.from(Nu.n29(), i), N.from(Nu.n29(), j), m, b, other(i, j, hi, hj, h))

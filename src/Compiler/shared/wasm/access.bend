# Facts about Wasm: loads and stores
# ==================================
#
# Mem.word(j, m) is the word of the index j, a natural, in the memory m. A load
# or a store at the byte address 8x with the offset 8i is at the word x + i.
# Q.times2(3n, x) is 8x, and Q.times2(16n, p) the bytes of p pages.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/memory.bend as Mm
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./num.bend as N
import ./numop.bend as Q
import ./mem.bend as M
import ./memw.bend as Mw

# Doubles
# -------

def double.add(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, n => 2n+n, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), double.add(p, b))

def times2.add(k: Nat, +a: Nat, +b: Nat) -> {Q.times2(k, Nat.add(a, b)) == Nat.add(Q.times2(k, a), Q.times2(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), double.add(a, b)) : {Q.times2(p, _) == Nat.add(Q.times2(p, Nat.double(a)), Q.times2(p, Nat.double(b))) : Nat}
      times2.add(p, Nat.double(a), Nat.double(b))

def times2.twice(j: Nat, +k: Nat, +n: Nat) -> {Q.times2(Nat.add(j, k), n) == Q.times2(k, Q.times2(j, n)) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      times2.twice(p, k, Nat.double(n))

def times2.le(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Q.times2(k, a), Q.times2(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      times2.le(p, Nat.double(a), Nat.double(b), (%Equal.sym(Cmp, Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), Q.cmp.even(a, b)) : {Cmp.is_le(_) == True{} : Bool}; h : {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}))

def fits.times2(k: Nat, +w: Nat, +n: Nat, +h: {N.fits(w, n) == True{} : Bool}) -> {N.fits(Nat.add(k, w), Q.times2(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      %K.add.succ(p, w) : {N.fits(_, Q.times2(p, Nat.double(n))) == True{} : Bool}
      fits.times2(p, 1n+w, Nat.double(n), Q.fits.double(n, w, h))

def mul.double(p: Nat, +x: Nat) -> {Nat.mul(p, Nat.double(x)) == Nat.double(Nat.mul(p, x)) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      Equal.trans(Nat, Nat.add(Nat.double(x), Nat.mul(q, Nat.double(x))), Nat.add(Nat.double(x), Nat.double(Nat.mul(q, x))), Nat.double(Nat.add(x, Nat.mul(q, x))),
        Equal.cong(Nat, Nat, n => Nat.add(Nat.double(x), n), Nat.mul(q, Nat.double(x)), Nat.double(Nat.mul(q, x)), mul.double(q, x)),
        Equal.sym(Nat, Nat.double(Nat.add(x, Nat.mul(q, x))), Nat.add(Nat.double(x), Nat.double(Nat.mul(q, x))), double.add(x, Nat.mul(q, x))))

def mul.one(p: Nat) -> {Nat.mul(p, 1n) == p : Nat}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.mul(q, 1n), q, mul.one(q))

def mul.times2(k: Nat, +p: Nat) -> {Nat.mul(p, Q.times2(k, 1n)) == Q.times2(k, p) : Nat}:
  match k:
    case 0n:
      mul.one(p)
    case 1n++j:
      %Q.times2.out(j, 1n) : {Nat.mul(p, _) == Q.times2(1n+j, p) : Nat}
      %Q.times2.out(j, p) : {Nat.mul(p, Nat.double(Q.times2(j, 1n))) == _ : Nat}
      Equal.trans(Nat, Nat.mul(p, Nat.double(Q.times2(j, 1n))), Nat.double(Nat.mul(p, Q.times2(j, 1n))), Nat.double(Q.times2(j, p)),
        mul.double(p, Q.times2(j, 1n)), Equal.cong(Nat, Nat, n => Nat.double(n), Nat.mul(p, Q.times2(j, 1n)), Q.times2(j, p), mul.times2(j, p)))

# Pages
# -----

# the words of p pages
def Pages.words(p: Nat) -> Nat:
  Nat.mul(p, 8192n)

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

# the number of a word is a number
def fits.to(+w: Nat, +x: Word(w)) -> {N.fits(w, N.to(w, x)) == True{} : Bool}:
  N.eq.fits(w, N.to(w, x), Equal.cong(Word(w), Nat, y => N.to(w, y), N.from(w, N.to(w, x)), x, Q.inc.to(w, x)))

def fits.u32(u: U32) -> {N.fits(32n, U32.to_nat(u)) == True{} : Bool}:
  match u:
    case U32{+w}:
      fits.to(32n, w)

# as many pages as a memory may have
def pages.fit(+p: Nat, +h: Few(p)) -> {N.fits(32n, p) == True{} : Bool}:
  N.fits.le(32n, p, U32.to_nat(65536), few.le(p, h), fits.u32(65536))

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
def inside(+p: Nat, +x: Nat, +y: Nat, +k: Nat, +hp: {N.fits(64n, p) == True{} : Bool}, +hx: {N.fits(64n, x) == True{} : Bool}, +hy: {N.fits(64n, y) == True{} : Bool}, +hk: {N.fits(64n, k) == True{} : Bool},
  +h: {Nat.is_le(Nat.add(Nat.add(x, y), k), Q.times2(16n, p)) == True{} : Bool}) ->
  {Mm.Wasm.Mem.fits(N.from(64n, p), Word.add(80n, Mm.Wasm.Mem.wide(N.from(64n, x)), Mm.Wasm.Mem.wide(N.from(64n, y))), N.from(64n, k)) == True{} : Bool}:
  +fb = fits.times2(16n, 64n, p, hp)
  %Equal.sym(Word(80n), Mm.Wasm.Mem.wide(N.from(64n, x)), N.from(80n, x), N.pad(x, 64n, 16n, hx)) :
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Word.add(80n, _, Mm.Wasm.Mem.wide(N.from(64n, y))), Mm.Wasm.Mem.wide(N.from(64n, k))), Mm.Wasm.Mem.size_bytes(N.from(64n, p)))) == True{} : Bool}
  %Equal.sym(Word(80n), Mm.Wasm.Mem.wide(N.from(64n, y)), N.from(80n, y), N.pad(y, 64n, 16n, hy)) :
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Word.add(80n, N.from(80n, x), _), Mm.Wasm.Mem.wide(N.from(64n, k))), Mm.Wasm.Mem.size_bytes(N.from(64n, p)))) == True{} : Bool}
  %Equal.sym(Word(80n), Mm.Wasm.Mem.wide(N.from(64n, k)), N.from(80n, k), N.pad(k, 64n, 16n, hk)) :
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Word.add(80n, N.from(80n, x), N.from(80n, y)), _), Mm.Wasm.Mem.size_bytes(N.from(64n, p)))) == True{} : Bool}
  %Equal.sym(Word(80n), Word.add(80n, N.from(80n, x), N.from(80n, y)), N.from(80n, Nat.add(x, y)), N.add(x, y, 80n)) :
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, _, N.from(80n, k)), Mm.Wasm.Mem.size_bytes(N.from(64n, p)))) == True{} : Bool}
  %Equal.sym(Word(80n), Word.add(80n, N.from(80n, Nat.add(x, y)), N.from(80n, k)), N.from(80n, Nat.add(Nat.add(x, y), k)), N.add(Nat.add(x, y), k, 80n)) :
    {Cmp.is_le(Word.cmp(80n, _, Mm.Wasm.Mem.size_bytes(N.from(64n, p)))) == True{} : Bool}
  %Equal.sym(Word(80n), Mm.Wasm.Mem.size_bytes(N.from(64n, p)), N.from(80n, Q.times2(16n, p)), zeros(16n, 64n, p)) :
    {Cmp.is_le(Word.cmp(80n, N.from(80n, Nat.add(Nat.add(x, y), k)), _)) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(80n, N.from(80n, Nat.add(Nat.add(x, y), k)), N.from(80n, Q.times2(16n, p))), Nat.cmp(Nat.add(Nat.add(x, y), k), Q.times2(16n, p)),
    Q.cmp(80n, Nat.add(Nat.add(x, y), k), Q.times2(16n, p), N.fits.le(80n, Nat.add(Nat.add(x, y), k), Q.times2(16n, p), h, fb), fb)) :
    {Cmp.is_le(_) == True{} : Bool}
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
  %Equal.sym(Word(32n), Sd.Word.low(32n, 32n, N.from(64n, Addr(b0, b1, b2, j))), N.from(32n, Addr(b0, b1, b2, j)), N.low(Addr(b0, b1, b2, j), 32n, 32n)) : {_ == Mw.addr(b0, b1, b2, N.from(29n, j)) : Word(32n)}
  %Equal.sym(Word(32n), N.from(32n, Addr(b0, b1, b2, j)), WCon{b0, N.from(31n, Q.bit(b1, Q.bit(b2, j)))}, Q.from.bit(b0, Q.bit(b1, Q.bit(b2, j)), 31n)) : {_ == Mw.addr(b0, b1, b2, N.from(29n, j)) : Word(32n)}
  %Equal.sym(Word(31n), N.from(31n, Q.bit(b1, Q.bit(b2, j))), WCon{b1, N.from(30n, Q.bit(b2, j))}, Q.from.bit(b1, Q.bit(b2, j), 30n)) : {WCon{b0, _} == Mw.addr(b0, b1, b2, N.from(29n, j)) : Word(32n)}
  %Equal.sym(Word(30n), N.from(30n, Q.bit(b2, j)), WCon{b2, N.from(29n, j)}, Q.from.bit(b2, j, 29n)) : {WCon{b0, WCon{b1, _}} == Mw.addr(b0, b1, b2, N.from(29n, j)) : Word(32n)}
  {==}

# 8x + 8i is 8(x + i)
def sum(+x: Nat, +i: Nat) -> {Word.add(64n, N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i))) == N.from(64n, Q.times2(3n, Nat.add(x, i))) : Word(64n)}:
  %Equal.sym(Nat, Q.times2(3n, Nat.add(x, i)), Nat.add(Q.times2(3n, x), Q.times2(3n, i)), times2.add(3n, x, i)) :
    {Word.add(64n, N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i))) == N.from(64n, _) : Word(64n)}
  N.add(Q.times2(3n, x), Q.times2(3n, i), 64n)

# the words of p pages end before their last byte
def bound.up(+j: Nat, +p: Nat, h: Has(p, j)) -> {Nat.is_le(Q.times2(3n, 1n+j), Q.times2(16n, p)) == True{} : Bool}:
  %Equal.sym(Nat, Q.times2(16n, p), Q.times2(3n, Q.times2(13n, p)), times2.twice(13n, 3n, p)) : {Nat.is_le(Q.times2(3n, 1n+j), _) == True{} : Bool}
  times2.le(3n, 1n+j, Q.times2(13n, p), (%pages.words(p) : {Nat.is_le(1n+j, _) == True{} : Bool}; K.lt.le(j, Pages.words(p), has.lt(p, j, h)) : {Nat.is_le(1n+j, Q.times2(13n, p)) == True{} : Bool}))

def bound.word(+x: Nat, +i: Nat, +p: Nat, h: Has(p, Nat.add(x, i))) ->
  {Nat.is_le(Nat.add(Nat.add(Q.times2(3n, x), Q.times2(3n, i)), 8n), Q.times2(16n, p)) == True{} : Bool}:
  %times2.add(3n, x, i) : {Nat.is_le(Nat.add(_, 8n), Q.times2(16n, p)) == True{} : Bool}
  %times2.add(3n, Nat.add(x, i), 1n) : {Nat.is_le(_, Q.times2(16n, p)) == True{} : Bool}
  %K.add.comm(1n, Nat.add(x, i)) : {Nat.is_le(Q.times2(3n, _), Q.times2(16n, p)) == True{} : Bool}
  bound.up(Nat.add(x, i), p, h)

# a memory of p pages
def Pages(p: Nat, m: Mm.Wasm.Bytes) -> Mm.Wasm.Mem:
  Mm.Wasm.Mem{False{}, N.from(64n, p), None{}, m}

def load.word(+x: Nat, +i: Nat, +p: Nat, +m: Mm.Wasm.Bytes, +hp: {N.fits(64n, p) == True{} : Bool}, +hx: {N.fits(64n, Q.times2(3n, x)) == True{} : Bool}, +hi: {N.fits(64n, Q.times2(3n, i)) == True{} : Bool},
  +h: Has(p, Nat.add(x, i))) ->
  {Mm.Wasm.Mem.load(8n, Pages(p, m), N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i))) == Some{Mem.word(Nat.add(x, i), m)} : Maybe<&2, Word(64n)>}:
  +j = Nat.add(x, i)
  +a = N.from(64n, Q.times2(3n, j))
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(N.from(64n, p), Word.add(80n, Mm.Wasm.Mem.wide(N.from(64n, Q.times2(3n, x))), Mm.Wasm.Mem.wide(N.from(64n, Q.times2(3n, i)))), N.from(64n, 8n)), True{},
    inside(p, Q.times2(3n, x), Q.times2(3n, i), 8n, hp, hx, hi, {==}, bound.word(x, i, p, h))) :
    {Mm.Wasm.Mem.load.if(_, 8n, False{}, m, Word.add(64n, N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i)))) == Some{Mem.word(j, m)} : Maybe<&2, Word(64n)>}
  %Equal.sym(Word(64n), Word.add(64n, N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i))), a, sum(x, i)) : {Some{Mm.Wasm.Bytes.read(8n, False{}, m, _)} == Some{Mem.word(j, m)} : Maybe<&2, Word(64n)>}
  %Equal.sym(Word(64n), Mm.Wasm.Bytes.read(8n, False{}, m, a), M.Tree.read(8n, Sd.Word.low(32n, 32n, a), m), M.read.eq(8n, a, m)) : {Some{_} == Some{Mem.word(j, m)} : Maybe<&2, Word(64n)>}
  Equal.cong(Word(32n), Maybe<&2, Word(64n)>, w => Some{M.Tree.read(8n, w, m)}, Sd.Word.low(32n, 32n, a), Mw.addr(False{}, False{}, False{}, N.from(29n, j)), addr.bits(False{}, False{}, False{}, j))

def store.word(+x: Nat, +i: Nat, +p: Nat, +m: Mm.Wasm.Bytes, +v: Word(64n), +hp: {N.fits(64n, p) == True{} : Bool}, +hx: {N.fits(64n, Q.times2(3n, x)) == True{} : Bool}, +hi: {N.fits(64n, Q.times2(3n, i)) == True{} : Bool},
  +h: Has(p, Nat.add(x, i))) ->
  {Mm.Wasm.Mem.store(8n, Pages(p, m), N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i)), v) == Some{Pages(p, Mem.set(Nat.add(x, i), m, v))} : Maybe<&2, Mm.Wasm.Mem>}:
  +j = Nat.add(x, i)
  +a = N.from(64n, Q.times2(3n, j))
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(N.from(64n, p), Word.add(80n, Mm.Wasm.Mem.wide(N.from(64n, Q.times2(3n, x))), Mm.Wasm.Mem.wide(N.from(64n, Q.times2(3n, i)))), N.from(64n, 8n)), True{},
    inside(p, Q.times2(3n, x), Q.times2(3n, i), 8n, hp, hx, hi, {==}, bound.word(x, i, p, h))) :
    {Mm.Wasm.Mem.store.if(_, 8n, False{}, N.from(64n, p), None{}, m, Word.add(64n, N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i))), v) == Some{Pages(p, Mem.set(j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Word(64n), Word.add(64n, N.from(64n, Q.times2(3n, x)), N.from(64n, Q.times2(3n, i))), a, sum(x, i)) : {Some{Pages(p, Mm.Wasm.Bytes.write(8n, False{}, _, m, v))} == Some{Pages(p, Mem.set(j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.write(8n, False{}, a, m, v), M.Tree.write(8n, Sd.Word.low(32n, 32n, a), m, v), M.write.eq(8n, a, m, v)) : {Some{Pages(p, _)} == Some{Pages(p, Mem.set(j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  Equal.cong(Word(32n), Maybe<&2, Mm.Wasm.Mem>, w => Some{Pages(p, M.Tree.write(8n, w, m, v))}, Sd.Word.low(32n, 32n, a), Mw.addr(False{}, False{}, False{}, N.from(29n, j)), addr.bits(False{}, False{}, False{}, j))

# Bytes
# -----

# the byte b0 + 2 b1 + 4 b2 of the word j
def Mem.byte(b0: Bool, b1: Bool, b2: Bool, j: Nat, +m: Mm.Wasm.Bytes) -> Word(8n):
  Mw.nth(Mw.place(b0, b1, b2), 8n, Mem.word(j, m))

def Mem.byte.set(b0: Bool, b1: Bool, b2: Bool, j: Nat, +m: Mm.Wasm.Bytes, b: Word(8n)) -> Mm.Wasm.Bytes:
  Mw.Mem.byte(b0, b1, b2, N.from(29n, j), m, b)

def bit.up(b: Bool, +n: Nat, +k: Nat, +h: {Nat.is_le(1n+n, k) == True{} : Bool}) -> {Nat.is_le(1n+Q.bit(b, n), Nat.double(k)) == True{} : Bool}:
  match b:
    case False{}:
      K.le.trans(1n+Nat.double(n), 2n+Nat.double(n), Nat.double(k), K.le.succ(Nat.double(n), Nat.double(n), K.le.refl(Nat.double(n))), times2.le(1n, 1n+n, k, h))
    case True{}:
      times2.le(1n, 1n+n, k, h)

def bound.byte(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +p: Nat, h: Has(p, j)) ->
  {Nat.is_le(Nat.add(Nat.add(Addr(b0, b1, b2, j), 0n), 1n), Q.times2(16n, p)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Addr(b0, b1, b2, j), 0n), Addr(b0, b1, b2, j), K.add.zero(Addr(b0, b1, b2, j))) : {Nat.is_le(Nat.add(_, 1n), Q.times2(16n, p)) == True{} : Bool}
  %K.add.comm(1n, Addr(b0, b1, b2, j)) : {Nat.is_le(_, Q.times2(16n, p)) == True{} : Bool}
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

def load.byte(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +p: Nat, +m: Mm.Wasm.Bytes, +hp: {N.fits(64n, p) == True{} : Bool}, +hx: {N.fits(64n, Addr(b0, b1, b2, j)) == True{} : Bool},
  +h: Has(p, j)) ->
  {Mm.Wasm.Mem.load(1n, Pages(p, m), N.from(64n, Addr(b0, b1, b2, j)), N.from(64n, 0n)) == Some{Mem.byte(b0, b1, b2, j, m)} : Maybe<&2, Word(8n)>}:
  +a = N.from(64n, Addr(b0, b1, b2, j))
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(N.from(64n, p), Word.add(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.wide(N.from(64n, 0n))), N.from(64n, 1n)), True{},
    inside(p, Addr(b0, b1, b2, j), 0n, 1n, hp, hx, {==}, {==}, bound.byte(b0, b1, b2, j, p, h))) :
    {Mm.Wasm.Mem.load.if(_, 1n, False{}, m, Word.add(64n, a, N.from(64n, 0n))) == Some{Mem.byte(b0, b1, b2, j, m)} : Maybe<&2, Word(8n)>}
  %Equal.sym(Word(64n), Word.add(64n, a, N.from(64n, 0n)), a, sum.zero(Addr(b0, b1, b2, j))) : {Some{Mm.Wasm.Bytes.read(1n, False{}, m, _)} == Some{Mem.byte(b0, b1, b2, j, m)} : Maybe<&2, Word(8n)>}
  %Equal.sym(Word(8n), Mem.byte(b0, b1, b2, j, m), M.Tree.get(32n, Mw.addr(b0, b1, b2, N.from(29n, j)), m), Mw.get.nth(b0, b1, b2, N.from(29n, j), m)) : {Some{Mm.Wasm.Bytes.read(1n, False{}, m, a)} == Some{_} : Maybe<&2, Word(8n)>}
  %addr.bits(b0, b1, b2, j) : {Some{Mm.Wasm.Bytes.read(1n, False{}, m, a)} == Some{M.Tree.get(32n, _, m)} : Maybe<&2, Word(8n)>}
  %M.get.eq(32n, 32n, a, m) : {Some{Mm.Wasm.Bytes.read(1n, False{}, m, a)} == Some{_} : Maybe<&2, Word(8n)>}
  Equal.cong(Word(8n), Maybe<&2, Word(8n)>, w => Some{w}, Sd.Word.cat(8n, 0n, Mm.Wasm.Bytes.get.go(32n, 32n, a, m), WNil{}), Mm.Wasm.Bytes.get.go(32n, 32n, a, m), alone(Mm.Wasm.Bytes.get.go(32n, 32n, a, m)))

def store.byte(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +p: Nat, +m: Mm.Wasm.Bytes, +v: Word(8n), +hp: {N.fits(64n, p) == True{} : Bool}, +hx: {N.fits(64n, Addr(b0, b1, b2, j)) == True{} : Bool},
  +h: Has(p, j)) ->
  {Mm.Wasm.Mem.store(1n, Pages(p, m), N.from(64n, Addr(b0, b1, b2, j)), N.from(64n, 0n), v) == Some{Pages(p, Mem.byte.set(b0, b1, b2, j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}:
  +a = N.from(64n, Addr(b0, b1, b2, j))
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(N.from(64n, p), Word.add(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.wide(N.from(64n, 0n))), N.from(64n, 1n)), True{},
    inside(p, Addr(b0, b1, b2, j), 0n, 1n, hp, hx, {==}, {==}, bound.byte(b0, b1, b2, j, p, h))) :
    {Mm.Wasm.Mem.store.if(_, 1n, False{}, N.from(64n, p), None{}, m, Word.add(64n, a, N.from(64n, 0n)), v) == Some{Pages(p, Mem.byte.set(b0, b1, b2, j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Word(64n), Word.add(64n, a, N.from(64n, 0n)), a, sum.zero(Addr(b0, b1, b2, j))) : {Some{Pages(p, Mm.Wasm.Bytes.write(1n, False{}, _, m, v))} == Some{Pages(p, Mem.byte.set(b0, b1, b2, j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.write(1n, False{}, a, m, v), M.Tree.write(1n, Sd.Word.low(32n, 32n, a), m, v), M.write.eq(1n, a, m, v)) : {Some{Pages(p, _)} == Some{Pages(p, Mem.byte.set(b0, b1, b2, j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  %Equal.sym(Word(8n), Sd.Word.low(8n, 0n, v), v, alone.low(v)) : {Some{Pages(p, M.Tree.set(32n, Sd.Word.low(32n, 32n, a), m, _))} == Some{Pages(p, Mem.byte.set(b0, b1, b2, j, m, v))} : Maybe<&2, Mm.Wasm.Mem>}
  Equal.cong(Word(32n), Maybe<&2, Mm.Wasm.Mem>, w => Some{Pages(p, M.Tree.set(32n, w, m, v))}, Sd.Word.low(32n, 32n, a), Mw.addr(b0, b1, b2, N.from(29n, j)), addr.bits(b0, b1, b2, j))

# What a memory holds
# -------------------

# n is below 2^w: it fits
def lt.double(a: Nat, b: Nat, h: {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+p 1n+q:
      lt.double(p, q, h)

def lt.odd(a: Nat, b: Nat, h: {Nat.is_lt(1n+Nat.double(a), Nat.double(b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+p 1n+q:
      lt.odd(p, q, h)

def lt.unbit(b: Bool, +n: Nat, +k: Nat, h: {Nat.is_lt(Q.bit(b, n), Nat.double(k)) == True{} : Bool}) -> {Nat.is_lt(n, k) == True{} : Bool}:
  match b:
    case False{}:
      lt.double(n, k, h)
    case True{}:
      lt.odd(n, k, h)

def fits.lt(w: Nat, +n: Nat, +h: {Nat.is_lt(n, Q.times2(w, 1n)) == True{} : Bool}) -> {N.fits(w, n) == True{} : Bool}:
  match w:
    case 0n:
      %Equal.sym(Nat, n, 0n, K.lt.one(n, h)) : {N.fits(0n, _) == True{} : Bool}
      {==}
    case 1n++p:
      %Q.halves(n) : {N.fits(1n+p, _) == True{} : Bool}
      Q.fits.bit(Q.odd(n), Q.half(n), p, fits.lt(p, Q.half(n), lt.unbit(Q.odd(n), Q.half(n), Q.times2(p, 1n),
        (%Equal.sym(Nat, Q.bit(Q.odd(n), Q.half(n)), n, Q.halves(n)) : {Nat.is_lt(_, Nat.double(Q.times2(p, 1n))) == True{} : Bool};
         %Equal.sym(Nat, Nat.double(Q.times2(p, 1n)), Q.times2(1n+p, 1n), Q.times2.out(p, 1n)) : {Nat.is_lt(n, _) == True{} : Bool};
         h
         : {Nat.is_lt(Q.bit(Q.odd(n), Q.half(n)), Nat.double(Q.times2(p, 1n))) == True{} : Bool}))))

def index.of(+k: Nat, +j: Nat, +p: Nat, +h: Has(p, j), +l: {Nat.is_le(p, Q.times2(k, 1n)) == True{} : Bool}) -> {N.fits(Nat.add(k, 13n), j) == True{} : Bool}:
  fits.lt(Nat.add(k, 13n), j, K.lt.le.lt(j, Pages.words(p), Q.times2(Nat.add(k, 13n), 1n), has.lt(p, j, h),
    (%Equal.sym(Nat, Pages.words(p), Q.times2(13n, p), pages.words(p)) : {Nat.is_le(_, Q.times2(Nat.add(k, 13n), 1n)) == True{} : Bool};
     %Equal.sym(Nat, Q.times2(Nat.add(k, 13n), 1n), Q.times2(13n, Q.times2(k, 1n)), times2.twice(k, 13n, 1n)) : {Nat.is_le(Q.times2(13n, p), _) == True{} : Bool};
     times2.le(13n, p, Q.times2(k, 1n), l)
     : {Nat.is_le(Pages.words(p), Q.times2(Nat.add(k, 13n), 1n)) == True{} : Bool})))

def u32.number(+n: Nat, h: {N.fits(32n, n) == True{} : Bool}) -> {U32.to_nat(U32{N.from(32n, n)}) == n : Nat}:
  N.fits.eq(32n, n, h)

# 2^16 n, for any n: the checker never counts to it
def shifted(+n: Nat, -c: Word(32n), e: {c == Sd.Word.cat(16n, 16n, Word.zero(16n), N.from(16n, n)) : Word(32n)}) -> {c == N.from(32n, Q.times2(16n, n)) : Word(32n)}:
  Equal.trans(Word(32n), c, Sd.Word.cat(16n, 16n, Word.zero(16n), N.from(16n, n)), N.from(32n, Q.times2(16n, n)), e, zeros(16n, 16n, n))

def shifted.fits(+n: Nat, h: {N.fits(16n, n) == True{} : Bool}) -> {N.fits(32n, Q.times2(16n, n)) == True{} : Bool}:
  fits.times2(16n, 16n, n, h)

def most.word(+n: Nat, e: {H.bits(65536) == N.from(32n, n) : Word(32n)}) -> {65536 == U32{N.from(32n, n)} : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, H.bits(65536), N.from(32n, n), e)

# the most pages of a memory
def most() -> {U32.to_nat(65536) == Q.times2(16n, 1n) : Nat}:
  Equal.trans(Nat, U32.to_nat(65536), U32.to_nat(U32{N.from(32n, Q.times2(16n, 1n))}), Q.times2(16n, 1n),
    Equal.cong(U32, Nat, u => U32.to_nat(u), 65536, U32{N.from(32n, Q.times2(16n, 1n))}, most.word(Q.times2(16n, 1n), shifted(1n, H.bits(65536), {==}))),
    u32.number(Q.times2(16n, 1n), shifted.fits(1n, {==})))

# the index of a word of a memory has 29 bits
def index.fits(+j: Nat, +p: Nat, +h: Has(p, j), +l: Few(p)) -> {N.fits(29n, j) == True{} : Bool}:
  index.of(16n, j, p, h, (%most() : {Nat.is_le(p, _) == True{} : Bool}; few.le(p, l) : {Nat.is_le(p, Q.times2(16n, 1n)) == True{} : Bool}))

# two indices, two words
def other(+i: Nat, +j: Nat, +hi: {N.fits(29n, i) == True{} : Bool}, +hj: {N.fits(29n, j) == True{} : Bool}, h: {Nat.is_eq(j, i) == False{} : Bool}) -> M.Other(29n, N.from(29n, j), N.from(29n, i)):
  %Equal.sym(Cmp, Word.cmp(29n, N.from(29n, j), N.from(29n, i)), Nat.cmp(j, i), Q.cmp(29n, j, i, hj, hi)) : {Cmp.is_eq(_) == False{} : Bool}
  h

def word.set(+j: Nat, +m: Mm.Wasm.Bytes, +v: Word(64n)) -> {Mem.word(j, Mem.set(j, m, v)) == v : Word(64n)}:
  Mw.at.put(N.from(29n, j), m, v)

def word.other(+i: Nat, +j: Nat, +m: Mm.Wasm.Bytes, +v: Word(64n), +hi: {N.fits(29n, i) == True{} : Bool}, +hj: {N.fits(29n, j) == True{} : Bool}, h: {Nat.is_eq(j, i) == False{} : Bool}) ->
  {Mem.word(i, Mem.set(j, m, v)) == Mem.word(i, m) : Word(64n)}:
  Mw.at.other(N.from(29n, i), N.from(29n, j), m, v, other(i, j, hi, hj, h))

def word.byte(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +m: Mm.Wasm.Bytes, +b: Word(8n)) ->
  {Mem.word(j, Mem.byte.set(b0, b1, b2, j, m, b)) == Mw.nth.put(Mw.place(b0, b1, b2), 8n, Mem.word(j, m), b) : Word(64n)}:
  Mw.at.byte(b0, b1, b2, N.from(29n, j), m, b)

def word.byte.other(+b0: Bool, +b1: Bool, +b2: Bool, +i: Nat, +j: Nat, +m: Mm.Wasm.Bytes, +b: Word(8n), +hi: {N.fits(29n, i) == True{} : Bool}, +hj: {N.fits(29n, j) == True{} : Bool}, h: {Nat.is_eq(j, i) == False{} : Bool}) ->
  {Mem.word(i, Mem.byte.set(b0, b1, b2, j, m, b)) == Mem.word(i, m) : Word(64n)}:
  Mw.at.byte.other(b0, b1, b2, N.from(29n, i), N.from(29n, j), m, b, other(i, j, hi, hj, h))

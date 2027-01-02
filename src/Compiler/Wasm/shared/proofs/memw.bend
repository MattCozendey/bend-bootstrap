# Facts about Wasm: a memory as words
# ===================================
#
# Mem.at(j, m) is the word j of the memory m, Mem.put(j, m, v) is m with the
# word v there. A byte has the number k < 8 in its word, nth(k, 8n, w).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/numop.bend as Q
import ./mem.bend as M
import ./terms.bend as Te
import ../../../Native/impl.bend as Im

# Words
# -----

# the address of the byte b0 + 2 b1 + 4 b2 of the word j
def get.hi5(i: Word(29n), m: Mm.Wasm.Bytes) -> Word(8n):
  M.Tree.get(29n, i, M.hi(M.hi(M.hi(m))))

def get.hi4(i: Word(29n), m: Mm.Wasm.Bytes) -> Word(8n):
  M.Tree.get(29n, i, M.hi(M.hi(M.lo(m))))

def get.hi3(i: Word(29n), m: Mm.Wasm.Bytes) -> Word(8n):
  M.Tree.get(29n, i, M.hi(M.lo(M.hi(m))))

def get.hi2(i: Word(29n), m: Mm.Wasm.Bytes) -> Word(8n):
  M.Tree.get(29n, i, M.hi(M.lo(M.lo(m))))

def get.lo3(i: Word(29n), m: Mm.Wasm.Bytes) -> Word(8n):
  M.Tree.get(29n, i, M.lo(M.hi(M.hi(m))))

def get.lo2(i: Word(29n), m: Mm.Wasm.Bytes) -> Word(8n):
  M.Tree.get(29n, i, M.lo(M.hi(M.lo(m))))

def get.hi(i: Word(29n), m: Mm.Wasm.Bytes) -> Word(8n):
  M.Tree.get(29n, i, M.lo(M.lo(M.hi(m))))

def get.lo(i: Word(29n), m: Mm.Wasm.Bytes) -> Word(8n):
  M.Tree.get(29n, i, M.lo(M.lo(M.lo(m))))

def high.high2(v: Word(Nat.add(8n, 56n))) -> Word(( 48n)):
  Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))

def high.high(v: Word(Nat.add(8n, 56n))) -> Word(( 32n)):
  Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))

def high.high3(v: Word(Nat.add(8n, 56n))) -> Word(( 16n)):
  Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, high.high(v)))

def addr(b0: Bool, b1: Bool, b2: Bool, j: Word(29n)) -> Word(32n):
  WCon{b0, WCon{b1, WCon{b2, j}}}

def Mem.at(+j: Word(29n), +m: Mm.Wasm.Bytes) -> Word(64n):
  M.Tree.read(8n, addr(False{}, False{}, False{}, j), m)

def Mem.put(+j: Word(29n), m: Mm.Wasm.Bytes, +v: Word(64n)) -> Mm.Wasm.Bytes:
  M.Tree.write(8n, addr(False{}, False{}, False{}, j), m, v)

# 8 bytes, the first lowest
def Join(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n), e: Word(8n), f: Word(8n), g: Word(8n), h: Word(8n)) -> Word(64n):
  Sd.Word.cat(8n, 56n, a, Sd.Word.cat(8n, 48n, b, Sd.Word.cat(8n, 40n, c, Sd.Word.cat(8n, 32n, d, Sd.Word.cat(8n, 24n, e, Sd.Word.cat(8n, 16n, f, Sd.Word.cat(8n, 8n, g, Sd.Word.cat(8n, 0n, h, WNil{}))))))))

def join.eq(-a: Word(8n), -a1: Word(8n), -b: Word(8n), -b1: Word(8n), -c: Word(8n), -c1: Word(8n), -d: Word(8n), -d1: Word(8n), -e: Word(8n), -e1: Word(8n), -f: Word(8n), -f1: Word(8n), -g: Word(8n), -g1: Word(8n), -h: Word(8n), -h1: Word(8n),
  ea: {a == a1 : Word(8n)}, eb: {b == b1 : Word(8n)}, ec: {c == c1 : Word(8n)}, ed: {d == d1 : Word(8n)}, ee: {e == e1 : Word(8n)}, ef: {f == f1 : Word(8n)}, eg: {g == g1 : Word(8n)}, eh: {h == h1 : Word(8n)}) ->
  {Join(a, b, c, d, e, f, g, h) == Join(a1, b1, c1, d1, e1, f1, g1, h1) : Word(64n)}:
  -t1 = Join(a, b, c, d, e, f, g, h)
  %ea : {t1 == Join(_, b1, c1, d1, e1, f1, g1, h1) : Word(64n)}
  %eb : {t1 == Join(a, _, c1, d1, e1, f1, g1, h1) : Word(64n)}
  %ec : {t1 == Join(a, b, _, d1, e1, f1, g1, h1) : Word(64n)}
  %ed : {t1 == Join(a, b, c, _, e1, f1, g1, h1) : Word(64n)}
  %ee : {t1 == Join(a, b, c, d, _, f1, g1, h1) : Word(64n)}
  %ef : {t1 == Join(a, b, c, d, e, _, g1, h1) : Word(64n)}
  %eg : {t1 == Join(a, b, c, d, e, f, _, h1) : Word(64n)}
  %eh : {t1 == Join(a, b, c, d, e, f, g, _) : Word(64n)}
  {==}

# a word, from its bytes
def rebuild(k: Nat, +v: Word(Mm.Wasm.Bytes.bits(k))) -> Word(Mm.Wasm.Bytes.bits(k)):
  match k:
    case 0n:
      WNil{}
    case 1n++p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), v), rebuild(p, Te.high.bits(p, v)))

def rebuilt(k: Nat, +v: Word(Mm.Wasm.Bytes.bits(k))) -> {rebuild(k, v) == v : Word(Mm.Wasm.Bytes.bits(k))}:
  match k:
    case 0n:
      match v:
        case WNil{}:
          {==}
    case 1n++p:
      %W.cat.eta(8n, Mm.Wasm.Bytes.bits(p), v) : {rebuild(1n+p, v) == _ : Word(Mm.Wasm.Bytes.bits(1n+p))}
      %rebuilt(p, Te.high.bits(p, v)) : {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), v), rebuild(p, Te.high.bits(p, v))) == Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), v), _) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      {==}

# the byte k of the n bytes w
def nth(k: Nat, n: Nat, w: Word(Mm.Wasm.Bytes.bits(n))) -> Word(8n):
  match k n:
    case _ 0n:
      Word.zero(8n)
    case 0n 1n+p:
      Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), w)
    case 1n+j 1n++p:
      nth(j, p, Te.high.bits(p, w))

def word.nth(i: Nat, v: Word(Mm.Wasm.Bytes.bits(8n))) -> Im.Wd:
  Im.Wd.word{8n, nth(i, 8n, v)}


# w with the byte b in the place k
def nth.put(k: Nat, n: Nat, +w: Word(Mm.Wasm.Bytes.bits(n)), b: Word(8n)) -> Word(Mm.Wasm.Bytes.bits(n)):
  match k n:
    case _ 0n:
      WNil{}
    case 0n 1n+p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), b, Te.high.bits(p, w))
    case 1n+j 1n++p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), w), nth.put(j, p, Te.high.bits(p, w), b))

# After a store of a word
# -----------------------

def at.put(+j: Word(29n), +m: Mm.Wasm.Bytes, +v: Word(64n)) -> {Mem.at(j, Mem.put(j, m, v)) == v : Word(64n)}:
  +t8 = Sd.Word.low(8n, 56n, v)
  +t7 = Sd.Word.low(8n, 8n, high.high3(v))
  +t6 = Sd.Word.low(8n, 24n, high.high(v))
  +t5 = Sd.Word.low(8n, 40n, high.high2(v))
  +t4 = Sd.Word.low(8n, 48n, Sd.Word.high(8n, 56n, v))
  +t3 = Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, high.high3(v)))
  +t2 = Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, high.high(v)))
  +t1 = Sd.Word.low(8n, 32n, Sd.Word.high(8n, 40n, high.high2(v)))
  %rebuilt(8n, v) : {Mem.at(j, Mem.put(j, m, v)) == _ : Word(64n)}
  join.eq(M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.lo(M.lo(m))), t8)), t8,
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.lo(M.hi(m))), t4)), t4,
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.hi(M.lo(m))), t5)), t5,
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.hi(M.hi(m))), t1)), t1,
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.lo(M.lo(m))), t6)), t6,
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.lo(M.hi(m))), t2)), t2,
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.hi(M.lo(m))), t7)), t7,
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.hi(M.hi(m))), t3)), t3,
      M.get.set(29n, j, M.lo(M.lo(M.lo(m))), t8),
      M.get.set(29n, j, M.lo(M.lo(M.hi(m))), t4),
      M.get.set(29n, j, M.lo(M.hi(M.lo(m))), t5),
      M.get.set(29n, j, M.lo(M.hi(M.hi(m))), t1),
      M.get.set(29n, j, M.hi(M.lo(M.lo(m))), t6),
      M.get.set(29n, j, M.hi(M.lo(M.hi(m))), t2),
      M.get.set(29n, j, M.hi(M.hi(M.lo(m))), t7),
      M.get.set(29n, j, M.hi(M.hi(M.hi(m))), t3))

def at.other(+i: Word(29n), +j: Word(29n), +m: Mm.Wasm.Bytes, +v: Word(64n), +h: M.Other(29n, j, i)) -> {Mem.at(i, Mem.put(j, m, v)) == Mem.at(i, m) : Word(64n)}:
  +t4 = Sd.Word.low(8n, 48n, Sd.Word.high(8n, 56n, v))
  +t3 = Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, high.high3(v)))
  +t2 = Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, high.high(v)))
  +t1 = Sd.Word.low(8n, 32n, Sd.Word.high(8n, 40n, high.high2(v)))
  join.eq(M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.lo(M.lo(m))), Sd.Word.low(8n, 56n, v))), get.lo(i, m),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.lo(M.hi(m))), t4)), get.hi(i, m),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.hi(M.lo(m))), Sd.Word.low(8n, 40n, high.high2(v)))), get.lo2(i, m),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.hi(M.hi(m))), t1)), get.lo3(i, m),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.lo(M.lo(m))), Sd.Word.low(8n, 24n, high.high(v)))), get.hi2(i, m),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.lo(M.hi(m))), t2)), get.hi3(i, m),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.hi(M.lo(m))), Sd.Word.low(8n, 8n, high.high3(v)))), get.hi4(i, m),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.hi(M.hi(m))), t3)), get.hi5(i, m),
    M.get.other(29n, j, i, M.lo(M.lo(M.lo(m))), Sd.Word.low(8n, 56n, v), h),
    M.get.other(29n, j, i, M.lo(M.lo(M.hi(m))), t4, h),
    M.get.other(29n, j, i, M.lo(M.hi(M.lo(m))), Sd.Word.low(8n, 40n, high.high2(v)), h),
    M.get.other(29n, j, i, M.lo(M.hi(M.hi(m))), t1, h),
    M.get.other(29n, j, i, M.hi(M.lo(M.lo(m))), Sd.Word.low(8n, 24n, high.high(v)), h),
    M.get.other(29n, j, i, M.hi(M.lo(M.hi(m))), t2, h),
    M.get.other(29n, j, i, M.hi(M.hi(M.lo(m))), Sd.Word.low(8n, 8n, high.high3(v)), h),
    M.get.other(29n, j, i, M.hi(M.hi(M.hi(m))), t3, h))

# Single bytes
# ------------

# the number of the byte b0 + 2 b1 + 4 b2 of a word
def place(b0: Bool, b1: Bool, b2: Bool) -> Nat:
  Q.bit(b0, Q.bit(b1, Q.bit(b2, 0n)))

# the address k bytes past w
def past(k: Nat, w: Word(32n)) -> Word(32n):
  match k:
    case 0n:
      w
    case 1n+j:
      past(j, Word.inc(32n, w))

def nth.read(k: Nat, n: Nat, +w: Word(32n), +m: Mm.Wasm.Bytes, h: K.Yes(Nat.is_lt(k, n))) -> {nth(k, n, M.Tree.read(n, w, m)) == M.Tree.get(32n, past(k, w), m) : Word(8n)}:
  match k n:
    case 0n 0n:
      K.ff({nth(0n, 0n, M.Tree.read(0n, w, m)) == M.Tree.get(32n, w, m) : Word(8n)}, h)
    case 1n++j 0n:
      K.ff({nth(1n+j, 0n, M.Tree.read(0n, w, m)) == M.Tree.get(32n, past(1n+j, w), m) : Word(8n)}, h)
    case 0n 1n++p:
      W.low.cat(8n, Mm.Wasm.Bytes.bits(p), M.Tree.get(32n, w, m), M.Tree.read(p, Word.inc(32n, w), m))
    case 1n++j 1n++p:
      %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), M.Tree.read(1n+p, w, m)), M.Tree.read(p, Word.inc(32n, w), m), W.high.cat(8n, Mm.Wasm.Bytes.bits(p), M.Tree.get(32n, w, m), M.Tree.read(p, Word.inc(32n, w), m))) :
        {nth(j, p, _) == M.Tree.get(32n, past(j, Word.inc(32n, w)), m) : Word(8n)}
      nth.read(j, p, Word.inc(32n, w), m, h)

# the byte at an address is a byte of its word
def get.nth(b0: Bool, b1: Bool, b2: Bool, +j: Word(29n), +m: Mm.Wasm.Bytes) -> {nth(place(b0, b1, b2), 8n, Mem.at(j, m)) == M.Tree.get(32n, addr(b0, b1, b2, j), m) : Word(8n)}:
  match b0 b1 b2:
    case False{} False{} False{}:
      nth.read(0n, 8n, addr(b0, b0, b0, j), m, {==})
    case True{} False{} False{}:
      nth.read(1n, 8n, addr(b1, b1, b1, j), m, {==})
    case False{} True{} False{}:
      nth.read(2n, 8n, addr(b0, b0, b0, j), m, {==})
    case True{} True{} False{}:
      nth.read(3n, 8n, addr(b2, b2, b2, j), m, {==})
    case False{} False{} True{}:
      nth.read(4n, 8n, addr(b0, b0, b0, j), m, {==})
    case True{} False{} True{}:
      nth.read(5n, 8n, addr(b1, b1, b1, j), m, {==})
    case False{} True{} True{}:
      nth.read(6n, 8n, addr(b0, b0, b0, j), m, {==})
    case True{} True{} True{}:
      nth.read(7n, 8n, addr(False{}, False{}, False{}, j), m, {==})

# the n bytes from w on, with b in the place k
def with(k: Nat, n: Nat, +w: Word(32n), +m: Mm.Wasm.Bytes, b: Word(8n)) -> Word(Mm.Wasm.Bytes.bits(n)):
  match k n:
    case _ 0n:
      WNil{}
    case 0n 1n++p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), b, M.Tree.read(p, Word.inc(32n, w), m))
    case 1n+j 1n++p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), M.Tree.get(32n, w, m), with(j, p, Word.inc(32n, w), m, b))

def with.eq(k: Nat, n: Nat, +w: Word(32n), +m: Mm.Wasm.Bytes, +b: Word(8n)) -> {with(k, n, w, m, b) == nth.put(k, n, M.Tree.read(n, w, m), b) : Word(Mm.Wasm.Bytes.bits(n))}:
  match k n:
    case _ 0n:
      {==}
    case 0n 1n++p:
      -t1 = M.Tree.read(p, Word.inc(32n, w), m)
      %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), M.Tree.read(1n+p, w, m)), t1, W.high.cat(8n, Mm.Wasm.Bytes.bits(p), M.Tree.get(32n, w, m), t1)) :
        {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), b, t1) == Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), b, _) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      {==}
    case 1n++j 1n++p:
      -t3 = Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), M.Tree.read(1n+p, w, m))
      +g = M.Tree.get(32n, w, m)
      -t2 = Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), g, with(j, p, Word.inc(32n, w), m, b))
      +r = M.Tree.read(p, Word.inc(32n, w), m)
      %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), M.Tree.read(1n+p, w, m)), r, W.high.cat(8n, Mm.Wasm.Bytes.bits(p), g, r)) :
        {t2 == Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), t3, nth.put(j, p, _, b)) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      %Equal.sym(Word(8n), t3, g, W.low.cat(8n, Mm.Wasm.Bytes.bits(p), g, r)) :
        {t2 == Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), _, nth.put(j, p, r, b)) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      %with.eq(j, p, Word.inc(32n, w), m, b) : {t2 == Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), g, _) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      {==}

# m with the byte b at an address
def Mem.byte(b0: Bool, b1: Bool, b2: Bool, j: Word(29n), +m: Mm.Wasm.Bytes, b: Word(8n)) -> Mm.Wasm.Bytes:
  M.Tree.set(32n, addr(b0, b1, b2, j), m, b)

# after a store of a byte: its word, and any other
def at.byte(b0: Bool, b1: Bool, b2: Bool, +j: Word(29n), +m: Mm.Wasm.Bytes, +b: Word(8n)) -> {Mem.at(j, Mem.byte(b0, b1, b2, j, m, b)) == nth.put(place(b0, b1, b2), 8n, Mem.at(j, m), b) : Word(64n)}:
  match b0 b1 b2:
    case False{} False{} False{}:
      %with.eq(0n, 8n, addr(b0, b0, b0, j), m, b) : {Mem.at(j, Mem.byte(b0, b0, b0, j, m, b)) == _ : Word(64n)}
      join.eq(M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.lo(M.lo(m))), b)), b, get.hi(j, m), get.hi(j, m), get.lo2(j, m), get.lo2(j, m), get.lo3(j, m), get.lo3(j, m), get.hi2(j, m), get.hi2(j, m), get.hi3(j, m), get.hi3(j, m), get.hi4(j, m), get.hi4(j, m), get.hi5(j, m), get.hi5(j, m),
          M.get.set(29n, j, M.lo(M.lo(M.lo(m))), b), {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case True{} False{} False{}:
      %with.eq(1n, 8n, addr(b1, b1, b1, j), m, b) : {Mem.at(j, Mem.byte(b0, b1, b1, j, m, b)) == _ : Word(64n)}
      join.eq(get.lo(j, m), get.lo(j, m), M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.lo(M.hi(m))), b)), b, get.lo2(j, m), get.lo2(j, m), get.lo3(j, m), get.lo3(j, m), get.hi2(j, m), get.hi2(j, m), get.hi3(j, m), get.hi3(j, m), get.hi4(j, m), get.hi4(j, m), get.hi5(j, m), get.hi5(j, m),
          {==}, M.get.set(29n, j, M.lo(M.lo(M.hi(m))), b), {==}, {==}, {==}, {==}, {==}, {==})
    case False{} True{} False{}:
      %with.eq(2n, 8n, addr(b0, b0, b0, j), m, b) : {Mem.at(j, Mem.byte(b0, b1, b0, j, m, b)) == _ : Word(64n)}
      join.eq(get.lo(j, m), get.lo(j, m), get.hi(j, m), get.hi(j, m), M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.hi(M.lo(m))), b)), b, get.lo3(j, m), get.lo3(j, m), get.hi2(j, m), get.hi2(j, m), get.hi3(j, m), get.hi3(j, m), get.hi4(j, m), get.hi4(j, m), get.hi5(j, m), get.hi5(j, m),
          {==}, {==}, M.get.set(29n, j, M.lo(M.hi(M.lo(m))), b), {==}, {==}, {==}, {==}, {==})
    case True{} True{} False{}:
      %with.eq(3n, 8n, addr(b2, b2, b2, j), m, b) : {Mem.at(j, Mem.byte(b0, b0, b2, j, m, b)) == _ : Word(64n)}
      join.eq(get.lo(j, m), get.lo(j, m), get.hi(j, m), get.hi(j, m), get.lo2(j, m), get.lo2(j, m), M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.hi(M.hi(m))), b)), b, get.hi2(j, m), get.hi2(j, m), get.hi3(j, m), get.hi3(j, m), get.hi4(j, m), get.hi4(j, m), get.hi5(j, m), get.hi5(j, m),
          {==}, {==}, {==}, M.get.set(29n, j, M.lo(M.hi(M.hi(m))), b), {==}, {==}, {==}, {==})
    case False{} False{} True{}:
      %with.eq(4n, 8n, addr(b0, b0, b0, j), m, b) : {Mem.at(j, Mem.byte(b0, b0, b2, j, m, b)) == _ : Word(64n)}
      join.eq(get.lo(j, m), get.lo(j, m), get.hi(j, m), get.hi(j, m), get.lo2(j, m), get.lo2(j, m), get.lo3(j, m), get.lo3(j, m), M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.lo(M.lo(m))), b)), b, get.hi3(j, m), get.hi3(j, m), get.hi4(j, m), get.hi4(j, m), get.hi5(j, m), get.hi5(j, m),
          {==}, {==}, {==}, {==}, M.get.set(29n, j, M.hi(M.lo(M.lo(m))), b), {==}, {==}, {==})
    case True{} False{} True{}:
      %with.eq(5n, 8n, addr(b1, b1, b1, j), m, b) : {Mem.at(j, Mem.byte(b0, b1, b0, j, m, b)) == _ : Word(64n)}
      join.eq(get.lo(j, m), get.lo(j, m), get.hi(j, m), get.hi(j, m), get.lo2(j, m), get.lo2(j, m), get.lo3(j, m), get.lo3(j, m), get.hi2(j, m), get.hi2(j, m), M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.lo(M.hi(m))), b)), b, get.hi4(j, m), get.hi4(j, m), get.hi5(j, m), get.hi5(j, m),
          {==}, {==}, {==}, {==}, {==}, M.get.set(29n, j, M.hi(M.lo(M.hi(m))), b), {==}, {==})
    case False{} True{} True{}:
      %with.eq(6n, 8n, addr(b0, b0, b0, j), m, b) : {Mem.at(j, Mem.byte(b0, b1, b1, j, m, b)) == _ : Word(64n)}
      join.eq(get.lo(j, m), get.lo(j, m), get.hi(j, m), get.hi(j, m), get.lo2(j, m), get.lo2(j, m), get.lo3(j, m), get.lo3(j, m), get.hi2(j, m), get.hi2(j, m), get.hi3(j, m), get.hi3(j, m), M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.hi(M.lo(m))), b)), b, get.hi5(j, m), get.hi5(j, m),
          {==}, {==}, {==}, {==}, {==}, {==}, M.get.set(29n, j, M.hi(M.hi(M.lo(m))), b), {==})
    case True{} True{} True{}:
      %with.eq(7n, 8n, addr(False{}, False{}, False{}, j), m, b) : {Mem.at(j, Mem.byte(b0, b0, b0, j, m, b)) == _ : Word(64n)}
      join.eq(get.lo(j, m), get.lo(j, m), get.hi(j, m), get.hi(j, m), get.lo2(j, m), get.lo2(j, m), get.lo3(j, m), get.lo3(j, m), get.hi2(j, m), get.hi2(j, m), get.hi3(j, m), get.hi3(j, m), get.hi4(j, m), get.hi4(j, m), M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.hi(M.hi(m))), b)), b,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, M.get.set(29n, j, M.hi(M.hi(M.hi(m))), b))

def at.byte.other(b0: Bool, b1: Bool, b2: Bool, +i: Word(29n), +j: Word(29n), +m: Mm.Wasm.Bytes, +b: Word(8n), +h: M.Other(29n, j, i)) -> {Mem.at(i, Mem.byte(b0, b1, b2, j, m, b)) == Mem.at(i, m) : Word(64n)}:
  match b0 b1 b2:
    case False{} False{} False{}:
      join.eq(M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.lo(M.lo(m))), b)), get.lo(i, m), get.hi(i, m), get.hi(i, m), get.lo2(i, m), get.lo2(i, m), get.lo3(i, m), get.lo3(i, m), get.hi2(i, m), get.hi2(i, m), get.hi3(i, m), get.hi3(i, m), get.hi4(i, m), get.hi4(i, m), get.hi5(i, m), get.hi5(i, m),
        M.get.other(29n, j, i, M.lo(M.lo(M.lo(m))), b, h), {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case True{} False{} False{}:
      join.eq(get.lo(i, m), get.lo(i, m), M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.lo(M.hi(m))), b)), get.hi(i, m), get.lo2(i, m), get.lo2(i, m), get.lo3(i, m), get.lo3(i, m), get.hi2(i, m), get.hi2(i, m), get.hi3(i, m), get.hi3(i, m), get.hi4(i, m), get.hi4(i, m), get.hi5(i, m), get.hi5(i, m),
        {==}, M.get.other(29n, j, i, M.lo(M.lo(M.hi(m))), b, h), {==}, {==}, {==}, {==}, {==}, {==})
    case False{} True{} False{}:
      join.eq(get.lo(i, m), get.lo(i, m), get.hi(i, m), get.hi(i, m), M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.hi(M.lo(m))), b)), get.lo2(i, m), get.lo3(i, m), get.lo3(i, m), get.hi2(i, m), get.hi2(i, m), get.hi3(i, m), get.hi3(i, m), get.hi4(i, m), get.hi4(i, m), get.hi5(i, m), get.hi5(i, m),
        {==}, {==}, M.get.other(29n, j, i, M.lo(M.hi(M.lo(m))), b, h), {==}, {==}, {==}, {==}, {==})
    case True{} True{} False{}:
      join.eq(get.lo(i, m), get.lo(i, m), get.hi(i, m), get.hi(i, m), get.lo2(i, m), get.lo2(i, m), M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.hi(M.hi(m))), b)), get.lo3(i, m), get.hi2(i, m), get.hi2(i, m), get.hi3(i, m), get.hi3(i, m), get.hi4(i, m), get.hi4(i, m), get.hi5(i, m), get.hi5(i, m),
        {==}, {==}, {==}, M.get.other(29n, j, i, M.lo(M.hi(M.hi(m))), b, h), {==}, {==}, {==}, {==})
    case False{} False{} True{}:
      join.eq(get.lo(i, m), get.lo(i, m), get.hi(i, m), get.hi(i, m), get.lo2(i, m), get.lo2(i, m), get.lo3(i, m), get.lo3(i, m), M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.lo(M.lo(m))), b)), get.hi2(i, m), get.hi3(i, m), get.hi3(i, m), get.hi4(i, m), get.hi4(i, m), get.hi5(i, m), get.hi5(i, m),
        {==}, {==}, {==}, {==}, M.get.other(29n, j, i, M.hi(M.lo(M.lo(m))), b, h), {==}, {==}, {==})
    case True{} False{} True{}:
      join.eq(get.lo(i, m), get.lo(i, m), get.hi(i, m), get.hi(i, m), get.lo2(i, m), get.lo2(i, m), get.lo3(i, m), get.lo3(i, m), get.hi2(i, m), get.hi2(i, m), M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.lo(M.hi(m))), b)), get.hi3(i, m), get.hi4(i, m), get.hi4(i, m), get.hi5(i, m), get.hi5(i, m),
        {==}, {==}, {==}, {==}, {==}, M.get.other(29n, j, i, M.hi(M.lo(M.hi(m))), b, h), {==}, {==})
    case False{} True{} True{}:
      join.eq(get.lo(i, m), get.lo(i, m), get.hi(i, m), get.hi(i, m), get.lo2(i, m), get.lo2(i, m), get.lo3(i, m), get.lo3(i, m), get.hi2(i, m), get.hi2(i, m), get.hi3(i, m), get.hi3(i, m), M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.hi(M.lo(m))), b)), get.hi4(i, m), get.hi5(i, m), get.hi5(i, m),
        {==}, {==}, {==}, {==}, {==}, {==}, M.get.other(29n, j, i, M.hi(M.hi(M.lo(m))), b, h), {==})
    case True{} True{} True{}:
      join.eq(get.lo(i, m), get.lo(i, m), get.hi(i, m), get.hi(i, m), get.lo2(i, m), get.lo2(i, m), get.lo3(i, m), get.lo3(i, m), get.hi2(i, m), get.hi2(i, m), get.hi3(i, m), get.hi3(i, m), get.hi4(i, m), get.hi4(i, m), M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.hi(M.hi(m))), b)), get.hi5(i, m),
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, M.get.other(29n, j, i, M.hi(M.hi(M.hi(m))), b, h))

# the byte that was put in a word, and any other byte
def nth.same(k: Nat, n: Nat, +w: Word(Mm.Wasm.Bytes.bits(n)), +b: Word(8n), h: K.Yes(Nat.is_lt(k, n))) -> {nth(k, n, nth.put(k, n, w, b)) == b : Word(8n)}:
  match k n:
    case 0n 0n:
      K.ff({nth(0n, 0n, nth.put(0n, 0n, w, b)) == b : Word(8n)}, h)
    case 1n++j 0n:
      K.ff({nth(1n+j, 0n, nth.put(1n+j, 0n, w, b)) == b : Word(8n)}, h)
    case 0n 1n++p:
      W.low.cat(8n, Mm.Wasm.Bytes.bits(p), b, Te.high.bits(p, w))
    case 1n++j 1n++p:
      %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), nth.put(1n+j, 1n+p, w, b)), nth.put(j, p, Te.high.bits(p, w), b),
        W.high.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), w), nth.put(j, p, Te.high.bits(p, w), b))) :
        {nth(j, p, _) == b : Word(8n)}
      nth.same(j, p, Te.high.bits(p, w), b, h)

def nth.other(k: Nat, i: Nat, n: Nat, +w: Word(Mm.Wasm.Bytes.bits(n)), +b: Word(8n), h: K.No(Nat.is_eq(k, i))) -> {nth(i, n, nth.put(k, n, w, b)) == nth(i, n, w) : Word(8n)}:
  match k i n:
    case _ 0n 0n:
      {==}
    case _ 1n+_ 0n:
      {==}
    case 0n 0n 1n++p:
      K.ft({nth(0n, 1n+p, nth.put(0n, 1n+p, w, b)) == nth(0n, 1n+p, w) : Word(8n)}, h)
    case 0n 1n++i0 1n++p:
      %W.high.cat(8n, Mm.Wasm.Bytes.bits(p), b, Te.high.bits(p, w)) : {nth(i0, p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), nth.put(0n, 1n+p, w, b))) == nth(i0, p, _) : Word(8n)}
      {==}
    case 1n++j 0n 1n++p:
      W.low.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), w), nth.put(j, p, Te.high.bits(p, w), b))
    case 1n++j 1n++i0 1n++p:
      +t1 = Te.high.bits(p, w)
      %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), nth.put(1n+j, 1n+p, w, b)), nth.put(j, p, t1, b),
        W.high.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), w), nth.put(j, p, t1, b))) :
        {nth(i0, p, _) == nth(i0, p, t1) : Word(8n)}
      nth.other(j, i0, p, t1, b, h)

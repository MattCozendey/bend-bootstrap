# Facts about Wasm: a memory as words
# ===================================
#
# Mem.at(j, m) is the word j of the memory m, Mem.put(j, m, v) is m with the
# word v there. A byte has the number k < 8 in its word, nth(k, 8n, w).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/memory.bend as Mm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/numop.bend as Q
import ./mem.bend as M
import ../../../../Shared/proofs/nums.bend as Nu

# Words
# -----

# the address of the byte b0 + 2 b1 + 4 b2 of the word j
def addr(b0: Bool, b1: Bool, b2: Bool, j: Word(Nu.n29())) -> Word(Nu.n32()):
  WCon{b0, WCon{b1, WCon{b2, j}}}

def Mem.at(+j: Word(Nu.n29()), +m: Mm.Wasm.Bytes()) -> Word(Nu.n64()):
  M.Tree.read(8n, addr(False{}, False{}, False{}, j), m)

def Mem.put(+j: Word(Nu.n29()), m: Mm.Wasm.Bytes(), +v: Word(Nu.n64())) -> Mm.Wasm.Bytes():
  M.Tree.write(8n, addr(False{}, False{}, False{}, j), m, v)

# 8 bytes, the first lowest
def Join(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n), e: Word(8n), f: Word(8n), g: Word(8n), h: Word(8n)) -> Word(Nu.n64()):
  Sd.Word.cat(8n, Nu.n56(), a, Sd.Word.cat(8n, Nu.n48(), b, Sd.Word.cat(8n, Nu.n40(), c, Sd.Word.cat(8n, Nu.n32(), d, Sd.Word.cat(8n, Nu.n24(), e, Sd.Word.cat(8n, Nu.n16(), f, Sd.Word.cat(8n, 8n, g, Sd.Word.cat(8n, 0n, h, WNil{}))))))))

def join.eq(-a: Word(8n), -a1: Word(8n), -b: Word(8n), -b1: Word(8n), -c: Word(8n), -c1: Word(8n), -d: Word(8n), -d1: Word(8n), -e: Word(8n), -e1: Word(8n), -f: Word(8n), -f1: Word(8n), -g: Word(8n), -g1: Word(8n), -h: Word(8n), -h1: Word(8n),
  ea: {a == a1 : Word(8n)}, eb: {b == b1 : Word(8n)}, ec: {c == c1 : Word(8n)}, ed: {d == d1 : Word(8n)}, ee: {e == e1 : Word(8n)}, ef: {f == f1 : Word(8n)}, eg: {g == g1 : Word(8n)}, eh: {h == h1 : Word(8n)}) ->
  {Join(a, b, c, d, e, f, g, h) == Join(a1, b1, c1, d1, e1, f1, g1, h1) : Word(Nu.n64())}:
  %ea : {Join(a, b, c, d, e, f, g, h) == Join(_, b1, c1, d1, e1, f1, g1, h1) : Word(Nu.n64())}
  %eb : {Join(a, b, c, d, e, f, g, h) == Join(a, _, c1, d1, e1, f1, g1, h1) : Word(Nu.n64())}
  %ec : {Join(a, b, c, d, e, f, g, h) == Join(a, b, _, d1, e1, f1, g1, h1) : Word(Nu.n64())}
  %ed : {Join(a, b, c, d, e, f, g, h) == Join(a, b, c, _, e1, f1, g1, h1) : Word(Nu.n64())}
  %ee : {Join(a, b, c, d, e, f, g, h) == Join(a, b, c, d, _, f1, g1, h1) : Word(Nu.n64())}
  %ef : {Join(a, b, c, d, e, f, g, h) == Join(a, b, c, d, e, _, g1, h1) : Word(Nu.n64())}
  %eg : {Join(a, b, c, d, e, f, g, h) == Join(a, b, c, d, e, f, _, h1) : Word(Nu.n64())}
  %eh : {Join(a, b, c, d, e, f, g, h) == Join(a, b, c, d, e, f, g, _) : Word(Nu.n64())}
  {==}

# a word, from its bytes
def rebuild(k: Nat, +v: Word(Mm.Wasm.Bytes.bits(k))) -> Word(Mm.Wasm.Bytes.bits(k)):
  match k:
    case 0n:
      WNil{}
    case 1n++p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), v), rebuild(p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), v)))

def rebuilt(k: Nat, +v: Word(Mm.Wasm.Bytes.bits(k))) -> {rebuild(k, v) == v : Word(Mm.Wasm.Bytes.bits(k))}:
  match k:
    case 0n:
      match v:
        case WNil{}:
          {==}
    case 1n++p:
      Equal.trans(Word(Mm.Wasm.Bytes.bits(1n+p)), rebuild(1n+p, v), Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), v), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), v)), v,
        Equal.cong(Word(Mm.Wasm.Bytes.bits(p)), Word(Mm.Wasm.Bytes.bits(1n+p)), x => Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), v), x),
          rebuild(p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), v)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), v), rebuilt(p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), v))),
        W.cat.eta(8n, Mm.Wasm.Bytes.bits(p), v))

# the byte k of the n bytes w
def nth(k: Nat, n: Nat, w: Word(Mm.Wasm.Bytes.bits(n))) -> Word(8n):
  match k n:
    case _ 0n:
      Word.zero(8n)
    case 0n 1n+p:
      Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), w)
    case 1n+j 1n++p:
      nth(j, p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w))

# w with the byte b in the place k
def nth.put(k: Nat, n: Nat, +w: Word(Mm.Wasm.Bytes.bits(n)), b: Word(8n)) -> Word(Mm.Wasm.Bytes.bits(n)):
  match k n:
    case _ 0n:
      WNil{}
    case 0n 1n+p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), b, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w))
    case 1n+j 1n++p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), w), nth.put(j, p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w), b))

# After a store of a word
# -----------------------

def at.put(+j: Word(Nu.n29()), +m: Mm.Wasm.Bytes(), +v: Word(Nu.n64())) -> {Mem.at(j, Mem.put(j, m, v)) == v : Word(Nu.n64())}:
  Equal.trans(Word(Nu.n64()), Mem.at(j, Mem.put(j, m, v)), rebuild(8n, v), v,
    join.eq(M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.lo(M.lo(M.lo(m))), Sd.Word.low(8n, Nu.n56(), v))), Sd.Word.low(8n, Nu.n56(), v),
      M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.lo(M.lo(M.hi(m))), Sd.Word.low(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))), Sd.Word.low(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)),
      M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.lo(M.hi(M.lo(m))), Sd.Word.low(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))), Sd.Word.low(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))),
      M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.lo(M.hi(M.hi(m))), Sd.Word.low(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))), Sd.Word.low(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))),
      M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.hi(M.lo(M.lo(m))), Sd.Word.low(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))))), Sd.Word.low(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))),
      M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.hi(M.lo(M.hi(m))), Sd.Word.low(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))))), Sd.Word.low(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))),
      M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.hi(M.hi(M.lo(m))), Sd.Word.low(8n, 8n, Sd.Word.high(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))))))), Sd.Word.low(8n, 8n, Sd.Word.high(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))))),
      M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.hi(M.hi(M.hi(m))), Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, Sd.Word.high(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))))))), Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, Sd.Word.high(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))))),
      M.get.set(Nu.n29(), j, M.lo(M.lo(M.lo(m))), Sd.Word.low(8n, Nu.n56(), v)),
      M.get.set(Nu.n29(), j, M.lo(M.lo(M.hi(m))), Sd.Word.low(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))),
      M.get.set(Nu.n29(), j, M.lo(M.hi(M.lo(m))), Sd.Word.low(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))),
      M.get.set(Nu.n29(), j, M.lo(M.hi(M.hi(m))), Sd.Word.low(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))),
      M.get.set(Nu.n29(), j, M.hi(M.lo(M.lo(m))), Sd.Word.low(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))),
      M.get.set(Nu.n29(), j, M.hi(M.lo(M.hi(m))), Sd.Word.low(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))))),
      M.get.set(Nu.n29(), j, M.hi(M.hi(M.lo(m))), Sd.Word.low(8n, 8n, Sd.Word.high(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))))),
      M.get.set(Nu.n29(), j, M.hi(M.hi(M.hi(m))), Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, Sd.Word.high(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))))))),
    rebuilt(8n, v))

def at.other(+i: Word(Nu.n29()), +j: Word(Nu.n29()), +m: Mm.Wasm.Bytes(), +v: Word(Nu.n64()), +h: M.Other(Nu.n29(), j, i)) -> {Mem.at(i, Mem.put(j, m, v)) == Mem.at(i, m) : Word(Nu.n64())}:
  join.eq(M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.lo(M.lo(M.lo(m))), Sd.Word.low(8n, Nu.n56(), v))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))),
    M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.lo(M.lo(M.hi(m))), Sd.Word.low(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))),
    M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.lo(M.hi(M.lo(m))), Sd.Word.low(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))),
    M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.lo(M.hi(M.hi(m))), Sd.Word.low(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))),
    M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.hi(M.lo(M.lo(m))), Sd.Word.low(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))),
    M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.hi(M.lo(M.hi(m))), Sd.Word.low(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))),
    M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.hi(M.hi(M.lo(m))), Sd.Word.low(8n, 8n, Sd.Word.high(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))))))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))),
    M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.hi(M.hi(M.hi(m))), Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, Sd.Word.high(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))))))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))),
    M.get.other(Nu.n29(), j, i, M.lo(M.lo(M.lo(m))), Sd.Word.low(8n, Nu.n56(), v), h),
    M.get.other(Nu.n29(), j, i, M.lo(M.lo(M.hi(m))), Sd.Word.low(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)), h),
    M.get.other(Nu.n29(), j, i, M.lo(M.hi(M.lo(m))), Sd.Word.low(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))), h),
    M.get.other(Nu.n29(), j, i, M.lo(M.hi(M.hi(m))), Sd.Word.low(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))), h),
    M.get.other(Nu.n29(), j, i, M.hi(M.lo(M.lo(m))), Sd.Word.low(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))), h),
    M.get.other(Nu.n29(), j, i, M.hi(M.lo(M.hi(m))), Sd.Word.low(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))), h),
    M.get.other(Nu.n29(), j, i, M.hi(M.hi(M.lo(m))), Sd.Word.low(8n, 8n, Sd.Word.high(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v))))))), h),
    M.get.other(Nu.n29(), j, i, M.hi(M.hi(M.hi(m))), Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, Sd.Word.high(8n, Nu.n16(), Sd.Word.high(8n, Nu.n24(), Sd.Word.high(8n, Nu.n32(), Sd.Word.high(8n, Nu.n40(), Sd.Word.high(8n, Nu.n48(), Sd.Word.high(8n, Nu.n56(), v)))))))), h))

# Single bytes
# ------------

# the number of the byte b0 + 2 b1 + 4 b2 of a word
def place(b0: Bool, b1: Bool, b2: Bool) -> Nat:
  Q.bit(b0, Q.bit(b1, Q.bit(b2, 0n)))

# the address k bytes past w
def past(k: Nat, w: Word(Nu.n32())) -> Word(Nu.n32()):
  match k:
    case 0n:
      w
    case 1n+j:
      past(j, Word.inc(Nu.n32(), w))

def nth.read(k: Nat, n: Nat, +w: Word(Nu.n32()), +m: Mm.Wasm.Bytes(), h: {Nat.is_lt(k, n) == True{} : Bool}) -> {nth(k, n, M.Tree.read(n, w, m)) == M.Tree.get(Nu.n32(), past(k, w), m) : Word(8n)}:
  match k n:
    case 0n 0n:
      K.ff({nth(0n, 0n, M.Tree.read(0n, w, m)) == M.Tree.get(Nu.n32(), w, m) : Word(8n)}, h)
    case 1n++j 0n:
      K.ff({nth(1n+j, 0n, M.Tree.read(0n, w, m)) == M.Tree.get(Nu.n32(), past(1n+j, w), m) : Word(8n)}, h)
    case 0n 1n++p:
      W.low.cat(8n, Mm.Wasm.Bytes.bits(p), M.Tree.get(Nu.n32(), w, m), M.Tree.read(p, Word.inc(Nu.n32(), w), m))
    case 1n++j 1n++p:
      %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), M.Tree.read(1n+p, w, m)), M.Tree.read(p, Word.inc(Nu.n32(), w), m), W.high.cat(8n, Mm.Wasm.Bytes.bits(p), M.Tree.get(Nu.n32(), w, m), M.Tree.read(p, Word.inc(Nu.n32(), w), m))) :
        {nth(j, p, _) == M.Tree.get(Nu.n32(), past(j, Word.inc(Nu.n32(), w)), m) : Word(8n)}
      nth.read(j, p, Word.inc(Nu.n32(), w), m, h)

# the byte at an address is a byte of its word
def get.nth(b0: Bool, b1: Bool, b2: Bool, +j: Word(Nu.n29()), +m: Mm.Wasm.Bytes()) -> {nth(place(b0, b1, b2), 8n, Mem.at(j, m)) == M.Tree.get(Nu.n32(), addr(b0, b1, b2, j), m) : Word(8n)}:
  match b0 b1 b2:
    case False{} False{} False{}:
      nth.read(0n, 8n, addr(False{}, False{}, False{}, j), m, {==})
    case True{} False{} False{}:
      nth.read(1n, 8n, addr(False{}, False{}, False{}, j), m, {==})
    case False{} True{} False{}:
      nth.read(2n, 8n, addr(False{}, False{}, False{}, j), m, {==})
    case True{} True{} False{}:
      nth.read(3n, 8n, addr(False{}, False{}, False{}, j), m, {==})
    case False{} False{} True{}:
      nth.read(4n, 8n, addr(False{}, False{}, False{}, j), m, {==})
    case True{} False{} True{}:
      nth.read(5n, 8n, addr(False{}, False{}, False{}, j), m, {==})
    case False{} True{} True{}:
      nth.read(6n, 8n, addr(False{}, False{}, False{}, j), m, {==})
    case True{} True{} True{}:
      nth.read(7n, 8n, addr(False{}, False{}, False{}, j), m, {==})

# the n bytes from w on, with b in the place k
def with(k: Nat, n: Nat, +w: Word(Nu.n32()), +m: Mm.Wasm.Bytes(), b: Word(8n)) -> Word(Mm.Wasm.Bytes.bits(n)):
  match k n:
    case _ 0n:
      WNil{}
    case 0n 1n++p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), b, M.Tree.read(p, Word.inc(Nu.n32(), w), m))
    case 1n+j 1n++p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), M.Tree.get(Nu.n32(), w, m), with(j, p, Word.inc(Nu.n32(), w), m, b))

def with.eq(k: Nat, n: Nat, +w: Word(Nu.n32()), +m: Mm.Wasm.Bytes(), +b: Word(8n)) -> {with(k, n, w, m, b) == nth.put(k, n, M.Tree.read(n, w, m), b) : Word(Mm.Wasm.Bytes.bits(n))}:
  match k n:
    case 0n 0n:
      {==}
    case 1n+_ 0n:
      {==}
    case 0n 1n++p:
      %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), M.Tree.read(1n+p, w, m)), M.Tree.read(p, Word.inc(Nu.n32(), w), m), W.high.cat(8n, Mm.Wasm.Bytes.bits(p), M.Tree.get(Nu.n32(), w, m), M.Tree.read(p, Word.inc(Nu.n32(), w), m))) :
        {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), b, M.Tree.read(p, Word.inc(Nu.n32(), w), m)) == Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), b, _) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      {==}
    case 1n++j 1n++p:
      +g = M.Tree.get(Nu.n32(), w, m)
      +r = M.Tree.read(p, Word.inc(Nu.n32(), w), m)
      %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), M.Tree.read(1n+p, w, m)), r, W.high.cat(8n, Mm.Wasm.Bytes.bits(p), g, r)) :
        {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), g, with(j, p, Word.inc(Nu.n32(), w), m, b)) == Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), M.Tree.read(1n+p, w, m)), nth.put(j, p, _, b)) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      %Equal.sym(Word(8n), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), M.Tree.read(1n+p, w, m)), g, W.low.cat(8n, Mm.Wasm.Bytes.bits(p), g, r)) :
        {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), g, with(j, p, Word.inc(Nu.n32(), w), m, b)) == Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), _, nth.put(j, p, r, b)) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      Equal.cong(Word(Mm.Wasm.Bytes.bits(p)), Word(Mm.Wasm.Bytes.bits(1n+p)), x => Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), g, x), with(j, p, Word.inc(Nu.n32(), w), m, b), nth.put(j, p, r, b), with.eq(j, p, Word.inc(Nu.n32(), w), m, b))

# m with the byte b at an address
def Mem.byte(b0: Bool, b1: Bool, b2: Bool, j: Word(Nu.n29()), +m: Mm.Wasm.Bytes(), b: Word(8n)) -> Mm.Wasm.Bytes():
  M.Tree.set(Nu.n32(), addr(b0, b1, b2, j), m, b)

# after a store of a byte: its word, and any other
def at.byte(b0: Bool, b1: Bool, b2: Bool, +j: Word(Nu.n29()), +m: Mm.Wasm.Bytes(), +b: Word(8n)) -> {Mem.at(j, Mem.byte(b0, b1, b2, j, m, b)) == nth.put(place(b0, b1, b2), 8n, Mem.at(j, m), b) : Word(Nu.n64())}:
  match b0 b1 b2:
    case False{} False{} False{}:
      Equal.trans(Word(Nu.n64()), Mem.at(j, Mem.byte(False{}, False{}, False{}, j, m, b)), with(0n, 8n, addr(False{}, False{}, False{}, j), m, b), nth.put(0n, 8n, Mem.at(j, m), b),
        join.eq(M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.lo(M.lo(M.lo(m))), b)), b, M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))),
          M.get.set(Nu.n29(), j, M.lo(M.lo(M.lo(m))), b), {==}, {==}, {==}, {==}, {==}, {==}, {==}),
        with.eq(0n, 8n, addr(False{}, False{}, False{}, j), m, b))
    case True{} False{} False{}:
      Equal.trans(Word(Nu.n64()), Mem.at(j, Mem.byte(True{}, False{}, False{}, j, m, b)), with(1n, 8n, addr(False{}, False{}, False{}, j), m, b), nth.put(1n, 8n, Mem.at(j, m), b),
        join.eq(M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.lo(M.lo(M.hi(m))), b)), b, M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))),
          {==}, M.get.set(Nu.n29(), j, M.lo(M.lo(M.hi(m))), b), {==}, {==}, {==}, {==}, {==}, {==}),
        with.eq(1n, 8n, addr(False{}, False{}, False{}, j), m, b))
    case False{} True{} False{}:
      Equal.trans(Word(Nu.n64()), Mem.at(j, Mem.byte(False{}, True{}, False{}, j, m, b)), with(2n, 8n, addr(False{}, False{}, False{}, j), m, b), nth.put(2n, 8n, Mem.at(j, m), b),
        join.eq(M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.lo(M.hi(M.lo(m))), b)), b, M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))),
          {==}, {==}, M.get.set(Nu.n29(), j, M.lo(M.hi(M.lo(m))), b), {==}, {==}, {==}, {==}, {==}),
        with.eq(2n, 8n, addr(False{}, False{}, False{}, j), m, b))
    case True{} True{} False{}:
      Equal.trans(Word(Nu.n64()), Mem.at(j, Mem.byte(True{}, True{}, False{}, j, m, b)), with(3n, 8n, addr(False{}, False{}, False{}, j), m, b), nth.put(3n, 8n, Mem.at(j, m), b),
        join.eq(M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.lo(M.hi(M.hi(m))), b)), b, M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))),
          {==}, {==}, {==}, M.get.set(Nu.n29(), j, M.lo(M.hi(M.hi(m))), b), {==}, {==}, {==}, {==}),
        with.eq(3n, 8n, addr(False{}, False{}, False{}, j), m, b))
    case False{} False{} True{}:
      Equal.trans(Word(Nu.n64()), Mem.at(j, Mem.byte(False{}, False{}, True{}, j, m, b)), with(4n, 8n, addr(False{}, False{}, False{}, j), m, b), nth.put(4n, 8n, Mem.at(j, m), b),
        join.eq(M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.hi(M.lo(M.lo(m))), b)), b, M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))),
          {==}, {==}, {==}, {==}, M.get.set(Nu.n29(), j, M.hi(M.lo(M.lo(m))), b), {==}, {==}, {==}),
        with.eq(4n, 8n, addr(False{}, False{}, False{}, j), m, b))
    case True{} False{} True{}:
      Equal.trans(Word(Nu.n64()), Mem.at(j, Mem.byte(True{}, False{}, True{}, j, m, b)), with(5n, 8n, addr(False{}, False{}, False{}, j), m, b), nth.put(5n, 8n, Mem.at(j, m), b),
        join.eq(M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.hi(M.lo(M.hi(m))), b)), b, M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))),
          {==}, {==}, {==}, {==}, {==}, M.get.set(Nu.n29(), j, M.hi(M.lo(M.hi(m))), b), {==}, {==}),
        with.eq(5n, 8n, addr(False{}, False{}, False{}, j), m, b))
    case False{} True{} True{}:
      Equal.trans(Word(Nu.n64()), Mem.at(j, Mem.byte(False{}, True{}, True{}, j, m, b)), with(6n, 8n, addr(False{}, False{}, False{}, j), m, b), nth.put(6n, 8n, Mem.at(j, m), b),
        join.eq(M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.hi(M.hi(M.lo(m))), b)), b, M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.hi(m)))),
          {==}, {==}, {==}, {==}, {==}, {==}, M.get.set(Nu.n29(), j, M.hi(M.hi(M.lo(m))), b), {==}),
        with.eq(6n, 8n, addr(False{}, False{}, False{}, j), m, b))
    case True{} True{} True{}:
      Equal.trans(Word(Nu.n64()), Mem.at(j, Mem.byte(True{}, True{}, True{}, j, m, b)), with(7n, 8n, addr(False{}, False{}, False{}, j), m, b), nth.put(7n, 8n, Mem.at(j, m), b),
        join.eq(M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), j, M.Tree.set(Nu.n29(), j, M.hi(M.hi(M.hi(m))), b)), b,
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, M.get.set(Nu.n29(), j, M.hi(M.hi(M.hi(m))), b)),
        with.eq(7n, 8n, addr(False{}, False{}, False{}, j), m, b))

def at.byte.other(b0: Bool, b1: Bool, b2: Bool, +i: Word(Nu.n29()), +j: Word(Nu.n29()), +m: Mm.Wasm.Bytes(), +b: Word(8n), +h: M.Other(Nu.n29(), j, i)) -> {Mem.at(i, Mem.byte(b0, b1, b2, j, m, b)) == Mem.at(i, m) : Word(Nu.n64())}:
  match b0 b1 b2:
    case False{} False{} False{}:
      join.eq(M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.lo(M.lo(M.lo(m))), b)), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))),
        M.get.other(Nu.n29(), j, i, M.lo(M.lo(M.lo(m))), b, h), {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case True{} False{} False{}:
      join.eq(M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.lo(M.lo(M.hi(m))), b)), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))),
        {==}, M.get.other(Nu.n29(), j, i, M.lo(M.lo(M.hi(m))), b, h), {==}, {==}, {==}, {==}, {==}, {==})
    case False{} True{} False{}:
      join.eq(M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.lo(M.hi(M.lo(m))), b)), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))),
        {==}, {==}, M.get.other(Nu.n29(), j, i, M.lo(M.hi(M.lo(m))), b, h), {==}, {==}, {==}, {==}, {==})
    case True{} True{} False{}:
      join.eq(M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.lo(M.hi(M.hi(m))), b)), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))),
        {==}, {==}, {==}, M.get.other(Nu.n29(), j, i, M.lo(M.hi(M.hi(m))), b, h), {==}, {==}, {==}, {==})
    case False{} False{} True{}:
      join.eq(M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.hi(M.lo(M.lo(m))), b)), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))),
        {==}, {==}, {==}, {==}, M.get.other(Nu.n29(), j, i, M.hi(M.lo(M.lo(m))), b, h), {==}, {==}, {==})
    case True{} False{} True{}:
      join.eq(M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.hi(M.lo(M.hi(m))), b)), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))),
        {==}, {==}, {==}, {==}, {==}, M.get.other(Nu.n29(), j, i, M.hi(M.lo(M.hi(m))), b, h), {==}, {==})
    case False{} True{} True{}:
      join.eq(M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.hi(M.hi(M.lo(m))), b)), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))),
        {==}, {==}, {==}, {==}, {==}, {==}, M.get.other(Nu.n29(), j, i, M.hi(M.hi(M.lo(m))), b, h), {==})
    case True{} True{} True{}:
      join.eq(M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.lo(M.hi(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.lo(M.hi(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.lo(m)))), M.Tree.get(Nu.n29(), i, M.Tree.set(Nu.n29(), j, M.hi(M.hi(M.hi(m))), b)), M.Tree.get(Nu.n29(), i, M.hi(M.hi(M.hi(m)))),
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, M.get.other(Nu.n29(), j, i, M.hi(M.hi(M.hi(m))), b, h))

# the byte that was put in a word, and any other byte
def nth.same(k: Nat, n: Nat, +w: Word(Mm.Wasm.Bytes.bits(n)), +b: Word(8n), h: {Nat.is_lt(k, n) == True{} : Bool}) -> {nth(k, n, nth.put(k, n, w, b)) == b : Word(8n)}:
  match k n:
    case 0n 0n:
      K.ff({nth(0n, 0n, nth.put(0n, 0n, w, b)) == b : Word(8n)}, h)
    case 1n++j 0n:
      K.ff({nth(1n+j, 0n, nth.put(1n+j, 0n, w, b)) == b : Word(8n)}, h)
    case 0n 1n++p:
      W.low.cat(8n, Mm.Wasm.Bytes.bits(p), b, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w))
    case 1n++j 1n++p:
      %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), nth.put(1n+j, 1n+p, w, b)), nth.put(j, p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w), b),
        W.high.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), w), nth.put(j, p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w), b))) :
        {nth(j, p, _) == b : Word(8n)}
      nth.same(j, p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w), b, h)

def nth.other(k: Nat, i: Nat, n: Nat, +w: Word(Mm.Wasm.Bytes.bits(n)), +b: Word(8n), h: {Nat.is_eq(k, i) == False{} : Bool}) -> {nth(i, n, nth.put(k, n, w, b)) == nth(i, n, w) : Word(8n)}:
  match k i n:
    case 0n 0n 0n:
      {==}
    case 0n 1n+_ 0n:
      {==}
    case 1n+_ 0n 0n:
      {==}
    case 1n+_ 1n+_ 0n:
      {==}
    case 0n 0n 1n++p:
      K.ft({nth(0n, 1n+p, nth.put(0n, 1n+p, w, b)) == nth(0n, 1n+p, w) : Word(8n)}, h)
    case 0n 1n++i0 1n++p:
      Equal.cong(Word(Mm.Wasm.Bytes.bits(p)), Word(8n), x => nth(i0, p, x), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), nth.put(0n, 1n+p, w, b)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w),
        W.high.cat(8n, Mm.Wasm.Bytes.bits(p), b, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w)))
    case 1n++j 0n 1n++p:
      W.low.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), w), nth.put(j, p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w), b))
    case 1n++j 1n++i0 1n++p:
      %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), nth.put(1n+j, 1n+p, w, b)), nth.put(j, p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w), b),
        W.high.cat(8n, Mm.Wasm.Bytes.bits(p), Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), w), nth.put(j, p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w), b))) :
        {nth(i0, p, _) == nth(i0, p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w)) : Word(8n)}
      nth.other(j, i0, p, Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), w), b, h)

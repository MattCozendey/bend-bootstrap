# Facts about Wasm: a memory as words
# ===================================
#
# Mem.at(j, m) is the word j of the memory m, Mem.put(j, m, v) is m with the
# word v there. A byte has the number k < 8 in its word, nth(k, 8n, w).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/memory.bend as Mm
import ./kit.bend as K
import ./word.bend as W
import ./num.bend as N
import ./numop.bend as Q
import ./mem.bend as M

# Words
# -----

# the address of the byte b0 + 2 b1 + 4 b2 of the word j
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
  %ea : {Join(a, b, c, d, e, f, g, h) == Join(_, b1, c1, d1, e1, f1, g1, h1) : Word(64n)}
  %eb : {Join(a, b, c, d, e, f, g, h) == Join(a, _, c1, d1, e1, f1, g1, h1) : Word(64n)}
  %ec : {Join(a, b, c, d, e, f, g, h) == Join(a, b, _, d1, e1, f1, g1, h1) : Word(64n)}
  %ed : {Join(a, b, c, d, e, f, g, h) == Join(a, b, c, _, e1, f1, g1, h1) : Word(64n)}
  %ee : {Join(a, b, c, d, e, f, g, h) == Join(a, b, c, d, _, f1, g1, h1) : Word(64n)}
  %ef : {Join(a, b, c, d, e, f, g, h) == Join(a, b, c, d, e, _, g1, h1) : Word(64n)}
  %eg : {Join(a, b, c, d, e, f, g, h) == Join(a, b, c, d, e, f, _, h1) : Word(64n)}
  %eh : {Join(a, b, c, d, e, f, g, h) == Join(a, b, c, d, e, f, g, _) : Word(64n)}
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
    case 1n+j 1n+p:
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

def at.put(+j: Word(29n), +m: Mm.Wasm.Bytes, +v: Word(64n)) -> {Mem.at(j, Mem.put(j, m, v)) == v : Word(64n)}:
  Equal.trans(Word(64n), Mem.at(j, Mem.put(j, m, v)), rebuild(8n, v), v,
    join.eq(M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.lo(M.lo(m))), Sd.Word.low(8n, 56n, v))), Sd.Word.low(8n, 56n, v),
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.lo(M.hi(m))), Sd.Word.low(8n, 48n, Sd.Word.high(8n, 56n, v)))), Sd.Word.low(8n, 48n, Sd.Word.high(8n, 56n, v)),
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.hi(M.lo(m))), Sd.Word.low(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))), Sd.Word.low(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))),
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.lo(M.hi(M.hi(m))), Sd.Word.low(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))), Sd.Word.low(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))),
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.lo(M.lo(m))), Sd.Word.low(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))))), Sd.Word.low(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))),
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.lo(M.hi(m))), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))))), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))),
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.hi(M.lo(m))), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))))))), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))))),
      M.Tree.get(29n, j, M.Tree.set(29n, j, M.hi(M.hi(M.hi(m))), Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))))))), Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))))),
      M.get.set(29n, j, M.lo(M.lo(M.lo(m))), Sd.Word.low(8n, 56n, v)),
      M.get.set(29n, j, M.lo(M.lo(M.hi(m))), Sd.Word.low(8n, 48n, Sd.Word.high(8n, 56n, v))),
      M.get.set(29n, j, M.lo(M.hi(M.lo(m))), Sd.Word.low(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))),
      M.get.set(29n, j, M.lo(M.hi(M.hi(m))), Sd.Word.low(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))),
      M.get.set(29n, j, M.hi(M.lo(M.lo(m))), Sd.Word.low(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))),
      M.get.set(29n, j, M.hi(M.lo(M.hi(m))), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))))),
      M.get.set(29n, j, M.hi(M.hi(M.lo(m))), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))))),
      M.get.set(29n, j, M.hi(M.hi(M.hi(m))), Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))))))),
    rebuilt(8n, v))

def at.other(+i: Word(29n), +j: Word(29n), +m: Mm.Wasm.Bytes, +v: Word(64n), +h: M.Other(29n, j, i)) -> {Mem.at(i, Mem.put(j, m, v)) == Mem.at(i, m) : Word(64n)}:
  join.eq(M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.lo(M.lo(m))), Sd.Word.low(8n, 56n, v))), M.Tree.get(29n, i, M.lo(M.lo(M.lo(m)))),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.lo(M.hi(m))), Sd.Word.low(8n, 48n, Sd.Word.high(8n, 56n, v)))), M.Tree.get(29n, i, M.lo(M.lo(M.hi(m)))),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.hi(M.lo(m))), Sd.Word.low(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))), M.Tree.get(29n, i, M.lo(M.hi(M.lo(m)))),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.lo(M.hi(M.hi(m))), Sd.Word.low(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))), M.Tree.get(29n, i, M.lo(M.hi(M.hi(m)))),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.lo(M.lo(m))), Sd.Word.low(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))))), M.Tree.get(29n, i, M.hi(M.lo(M.lo(m)))),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.lo(M.hi(m))), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))))), M.Tree.get(29n, i, M.hi(M.lo(M.hi(m)))),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.hi(M.lo(m))), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))))))), M.Tree.get(29n, i, M.hi(M.hi(M.lo(m)))),
    M.Tree.get(29n, i, M.Tree.set(29n, j, M.hi(M.hi(M.hi(m))), Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))))))), M.Tree.get(29n, i, M.hi(M.hi(M.hi(m)))),
    M.get.other(29n, j, i, M.lo(M.lo(M.lo(m))), Sd.Word.low(8n, 56n, v), h),
    M.get.other(29n, j, i, M.lo(M.lo(M.hi(m))), Sd.Word.low(8n, 48n, Sd.Word.high(8n, 56n, v)), h),
    M.get.other(29n, j, i, M.lo(M.hi(M.lo(m))), Sd.Word.low(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))), h),
    M.get.other(29n, j, i, M.lo(M.hi(M.hi(m))), Sd.Word.low(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))), h),
    M.get.other(29n, j, i, M.hi(M.lo(M.lo(m))), Sd.Word.low(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))), h),
    M.get.other(29n, j, i, M.hi(M.lo(M.hi(m))), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))), h),
    M.get.other(29n, j, i, M.hi(M.hi(M.lo(m))), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v))))))), h),
    M.get.other(29n, j, i, M.hi(M.hi(M.hi(m))), Sd.Word.low(8n, 0n, Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, Sd.Word.high(8n, 32n, Sd.Word.high(8n, 40n, Sd.Word.high(8n, 48n, Sd.Word.high(8n, 56n, v)))))))), h))

# a memory of zeros
def at.zero(+j: Word(29n)) -> {Mem.at(j, Mm.Wasm.Bytes.zero{}) == Word.zero(64n) : Word(64n)}:
  join.eq(M.Tree.get(29n, j, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.Tree.get(29n, j, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.Tree.get(29n, j, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.Tree.get(29n, j, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.Tree.get(29n, j, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.Tree.get(29n, j, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.Tree.get(29n, j, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.Tree.get(29n, j, Mm.Wasm.Bytes.zero{}), Word.zero(8n),
    M.get.zero(29n, j), M.get.zero(29n, j), M.get.zero(29n, j), M.get.zero(29n, j), M.get.zero(29n, j), M.get.zero(29n, j), M.get.zero(29n, j), M.get.zero(29n, j))

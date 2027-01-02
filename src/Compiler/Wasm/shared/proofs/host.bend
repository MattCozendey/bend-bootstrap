# Facts about Wasm: the host and the memory
# =========================================
#
# The host writes the input and reads the output byte by byte, with functions of
# its own on addresses of 32 bits. At(a, m) is the byte at the address a; the byte
# b0 + 2 b1 + 4 b2 of the word j is at A.Addr(b0, b1, b2, j).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/pack.bend as Pk
import ./mem.bend as M
import ./memw.bend as Mw
import ./access.bend as A
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/bools.bend as Bo
import ../../Link/proofs/terms.bend as Te

# The tree
# --------

def set.tree(n: Nat, w: Word(n), m: Mm.Wasm.Bytes, +b: Word(8n)) -> {Ex.Wasm.Bytes.set(n, w, m, b) == M.Tree.set(n, w, m, b) : Mm.Wasm.Bytes}:
  match n w m:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.node{+l, +h}:
      M.node.eq(Ex.Wasm.Bytes.set(p, t, l, b), M.Tree.set(p, t, l, b), h, set.tree(p, t, l, b))
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.zero{}:
      M.node.eq(Ex.Wasm.Bytes.set(p, t, m, b), M.Tree.set(p, t, m, b), m, set.tree(p, t, m, b))
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.byte{_}:
      M.node.eq(Ex.Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b), M.Tree.set(p, t, Mm.Wasm.Bytes.zero{}, b), Mm.Wasm.Bytes.zero{}, set.tree(p, t, Mm.Wasm.Bytes.zero{}, b))
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.node{+l, +h}:
      M.node.eq.r(Ex.Wasm.Bytes.set(p, t, h, b), M.Tree.set(p, t, h, b), l, set.tree(p, t, h, b))
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.zero{}:
      M.node.eq.r(Ex.Wasm.Bytes.set(p, t, m, b), M.Tree.set(p, t, m, b), m, set.tree(p, t, m, b))
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.byte{_}:
      M.node.eq.r(Ex.Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b), M.Tree.set(p, t, Mm.Wasm.Bytes.zero{}, b), Mm.Wasm.Bytes.zero{}, set.tree(p, t, Mm.Wasm.Bytes.zero{}, b))

def Seen(b: Word(8n), m: Mm.Wasm.Bytes) -> Ex.Wasm.Peek<Word(8n)>:
  Ex.Wasm.Peek{b, m}

def seen.eq(-a: Word(8n), -b: Word(8n), -m: Mm.Wasm.Bytes, h: {a == b : Word(8n)}) -> {Seen(a, m) == Seen(b, m) : Ex.Wasm.Peek<Word(8n)>}:
  %h : {Seen(a, m) == Seen(_, m) : Ex.Wasm.Peek<Word(8n)>}
  {==}

def peek.tree(n: Nat, w: Word(n), m: Mm.Wasm.Bytes) -> {Ex.Wasm.Bytes.peek(n, w, m) == Seen(M.Tree.get(n, w, m), m) : Ex.Wasm.Peek<Word(8n)>}:
  match n w m:
    case 0n WNil{} Mm.Wasm.Bytes.byte{_}:
      {==}
    case 0n WNil{} Mm.Wasm.Bytes.zero{}:
      {==}
    case 0n WNil{} Mm.Wasm.Bytes.node{_, _}:
      {==}
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.node{+l, +h}:
      %peek.tree(p, t, l) : {Ex.Wasm.Bytes.peek.lo(Ex.Wasm.Bytes.peek(p, t, l), h) == Ex.Wasm.Bytes.peek.lo(_, h) : Ex.Wasm.Peek<Word(8n)>}
      {==}
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.node{+l, +h}:
      %peek.tree(p, t, h) : {Ex.Wasm.Bytes.peek.hi(l, Ex.Wasm.Bytes.peek(p, t, h)) == Ex.Wasm.Bytes.peek.hi(l, _) : Ex.Wasm.Peek<Word(8n)>}
      {==}
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.zero{}:
      seen.eq(Word.zero(8n), M.Tree.get(p, t, m), m, Equal.sym(Word(8n), M.Tree.get(p, t, m), Word.zero(8n), M.get.zero(p, t)))
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.zero{}:
      seen.eq(Word.zero(8n), M.Tree.get(p, t, m), m, Equal.sym(Word(8n), M.Tree.get(p, t, m), Word.zero(8n), M.get.zero(p, t)))
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.byte{+b}:
      seen.eq(Word.zero(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), m, Equal.sym(Word(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.get.zero(p, t)))
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.byte{+b}:
      seen.eq(Word.zero(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), m, Equal.sym(Word(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.get.zero(p, t)))

# Bytes
# -----

def At(a: Nat, m: Mm.Wasm.Bytes) -> Word(8n):
  M.Tree.get(32n, N.from(32n, a), m)

# m with the byte b at the address a
def Put(a: Nat, m: Mm.Wasm.Bytes, b: Word(8n)) -> Mm.Wasm.Bytes:
  M.Tree.set(32n, N.from(32n, a), m, b)

def read8(+a: Nat, +m: Mm.Wasm.Bytes) -> {Ex.Wasm.read8(m, U.U(a)) == Seen(At(a, m), m) : Ex.Wasm.Peek<Word(8n)>}:
  %Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {Ex.Wasm.read8(m, _) == Seen(At(a, m), m) : Ex.Wasm.Peek<Word(8n)>}
  peek.tree(32n, N.from(32n, a), m)

# Lists of bytes
# --------------

# the n bytes from the address a on
def Read(n: Nat, +a: Nat, +m: Mm.Wasm.Bytes) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{At(a, m), Read(p, 1n+a, m)}

# m with the bytes xs from the address a on
def Write(xs: List<&2, Word(8n)>, +a: Nat, m: Mm.Wasm.Bytes) -> Mm.Wasm.Bytes:
  match xs:
    case Nil{}:
      m
    case Con{x, rest}:
      Write(rest, 1n+a, Put(a, m, x))

def read(n: Nat, +a: Nat, +m: Mm.Wasm.Bytes) -> {Ex.Wasm.read.bytes(n, m, U.U(a)) == Read(n, a, m) : List<&2, Word(8n)>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U.U(a)), Seen(At(a, m), m), read8(a, m)) :
        {Ex.Wasm.read.bytes.of(_, m2 => Ex.Wasm.read.bytes(p, m2, U.U(1n+a))) == Con{At(a, m), Read(p, 1n+a, m)} : List<&2, Word(8n)>}
      %read(p, 1n+a, m) : {Con{At(a, m), Ex.Wasm.read.bytes(p, m, U.U(1n+a))} == Con{At(a, m), _} : List<&2, Word(8n)>}
      {==}

def write(xs: List<&2, Word(8n)>, +a: Nat, +m: Mm.Wasm.Bytes) -> {Ex.Wasm.write.bytes(xs, U.U(a), m) == Write(xs, a, m) : Mm.Wasm.Bytes}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Mm.Wasm.Bytes, Ex.Wasm.write8(m, U.U(a), x), Put(a, m, x), (%Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {Ex.Wasm.write8(m, _, x) == Put(a, m, x) : Mm.Wasm.Bytes}; set.tree(32n, N.from(32n, a), m, x))) : {Ex.Wasm.write.bytes(rest, U.U(1n+a), _) == Write(rest, 1n+a, Put(a, m, x)) : Mm.Wasm.Bytes}
      write(rest, 1n+a, Put(a, m, x))

# Bytes of words
# --------------

def addr(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat) -> {N.from(32n, A.Addr(b0, b1, b2, j)) == Mw.addr(b0, b1, b2, N.from(29n, j)) : Word(32n)}:
  -t1 = Mw.addr(b0, b1, b2, N.from(29n, j))
  %Equal.sym(Word(32n), N.from(32n, A.Addr(b0, b1, b2, j)), WCon{b0, N.from(31n, Q.bit(b1, Q.bit(b2, j)))}, Q.from.bit(b0, Q.bit(b1, Q.bit(b2, j)), 31n)) : {_ == t1 : Word(32n)}
  %Equal.sym(Word(31n), N.from(31n, Q.bit(b1, Q.bit(b2, j))), WCon{b1, N.from(30n, Q.bit(b2, j))}, Q.from.bit(b1, Q.bit(b2, j), 30n)) : {WCon{b0, _} == t1 : Word(32n)}
  %Equal.sym(Word(30n), N.from(30n, Q.bit(b2, j)), WCon{b2, N.from(29n, j)}, Q.from.bit(b2, j, 29n)) : {WCon{b0, WCon{b1, _}} == t1 : Word(32n)}
  {==}

def at.word(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +m: Mm.Wasm.Bytes) -> {At(A.Addr(b0, b1, b2, j), m) == A.Mem.byte(b0, b1, b2, j, m) : Word(8n)}:
  %Equal.sym(Word(32n), N.from(32n, A.Addr(b0, b1, b2, j)), Mw.addr(b0, b1, b2, N.from(29n, j)), addr(b0, b1, b2, j)) : {M.Tree.get(32n, _, m) == A.Mem.byte(b0, b1, b2, j, m) : Word(8n)}
  Equal.sym(Word(8n), A.Mem.byte(b0, b1, b2, j, m), M.Tree.get(32n, Mw.addr(b0, b1, b2, N.from(29n, j)), m), Mw.get.nth(b0, b1, b2, N.from(29n, j), m))

# Numbers of 32 bits
# ------------------

def value(b: Word(8n)) -> {Sd.Byte.to_u32(b) == Pk.Of(b, Pk.Z(), Pk.Z(), Pk.Z()) : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

# four bytes, as read32 puts them together
def Quad(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32.or(U32.or(U32.or(Sd.Byte.to_u32(a), U32.shln(Sd.Byte.to_u32(b), 8n)), U32.shln(Sd.Byte.to_u32(c), 16n)), U32.shln(Sd.Byte.to_u32(d), 24n))

def or.last(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +a1: Word(8n), +b1: Word(8n), +c1: Word(8n), +d1: Word(8n), +a2: Word(8n), +b2: Word(8n), +c2: Word(8n), +d2: Word(8n),
  ea: {Word.or(8n, a, a1) == a2 : Word(8n)}, eb: {Word.or(8n, b, b1) == b2 : Word(8n)}, ec: {Word.or(8n, c, c1) == c2 : Word(8n)}, ed: {Word.or(8n, d, d1) == d2 : Word(8n)}) ->
  {U32.or(Pk.Of(a, b, c, d), Pk.Of(a1, b1, c1, d1)) == Pk.Of(a2, b2, c2, d2) : U32}:
  -t1 = U32.or(Pk.Of(a, b, c, d), Pk.Of(a1, b1, c1, d1))
  %ea : {t1 == Pk.Of(_, b2, c2, d2) : U32}
  %eb : {t1 == Pk.Of(Word.or(8n, a, a1), _, c2, d2) : U32}
  %ec : {t1 == Pk.Of(Word.or(8n, a, a1), Word.or(8n, b, b1), _, d2) : U32}
  %ed : {t1 == Pk.Of(Word.or(8n, a, a1), Word.or(8n, b, b1), Word.or(8n, c, c1), _) : U32}
  Pk.or.of(a, b, c, d, a1, b1, c1, d1)

def next.u32(+a: Nat, +k: Nat) -> {U32.add(U.U(a), U.U(k)) == U.U(Nat.add(k, a)) : U32}:
  %K.add.comm(a, k) : {U32.add(U.U(a), U.U(k)) == U.U(_) : U32}
  U.add(a, k)

def Seen32(v: U32, m: Mm.Wasm.Bytes) -> Ex.Wasm.Peek<U32>:
  Ex.Wasm.Peek{v, m}

def read32.of(+a: Nat, +m: Mm.Wasm.Bytes) -> {Ex.Wasm.read32(m, U.U(a)) == Seen32(Quad(At(a, m), At(1n+a, m), At(2n+a, m), At(3n+a, m)), m) : Ex.Wasm.Peek<U32>}:
  +b0 = At(a, m)
  +b1 = At(1n+a, m)
  -t2 = U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n))
  +b2 = At(2n+a, m)
  -t3 = U32.or(t2, U32.shln(Sd.Byte.to_u32(b2), 16n))
  +b3 = At(3n+a, m)
  -t1 = Seen32(Quad(b0, b1, b2, b3), m)
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U.U(a)), Seen(b0, m), read8(a, m)) : {Ex.Wasm.read32.b0(_, U.U(a)) == t1 : Ex.Wasm.Peek<U32>}
  %Equal.sym(U32, U32.add(U.U(a), 1), U.U(1n+a), next.u32(a, 1n)) : {Ex.Wasm.read32.b1(Sd.Byte.to_u32(b0), Ex.Wasm.read8(m, _), U.U(a)) == t1 : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U.U(1n+a)), Seen(b1, m), read8(1n+a, m)) : {Ex.Wasm.read32.b1(Sd.Byte.to_u32(b0), _, U.U(a)) == t1 : Ex.Wasm.Peek<U32>}
  %Equal.sym(U32, U32.add(U.U(a), 2), U.U(2n+a), next.u32(a, 2n)) : {Ex.Wasm.read32.b2(t2, Ex.Wasm.read8(m, _), U.U(a)) == t1 : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U.U(2n+a)), Seen(b2, m), read8(2n+a, m)) : {Ex.Wasm.read32.b2(t2, _, U.U(a)) == t1 : Ex.Wasm.Peek<U32>}
  %Equal.sym(U32, U32.add(U.U(a), 3), U.U(3n+a), next.u32(a, 3n)) :
    {Ex.Wasm.read32.b3(t3, Ex.Wasm.read8(m, _)) == t1 : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U.U(3n+a)), Seen(b3, m), read8(3n+a, m)) :
    {Ex.Wasm.read32.b3(t3, _) == t1 : Ex.Wasm.Peek<U32>}
  {==}

def halves(w: Word(64n)) -> K.P2({Pk.Of(Mw.nth(0n, 8n, w), Mw.nth(1n, 8n, w), Mw.nth(2n, 8n, w), Mw.nth(3n, 8n, w)) == H.lo(w) : U32}, {Pk.Of(Mw.nth(4n, 8n, w), Mw.nth(5n, 8n, w), Mw.nth(6n, 8n, w), Mw.nth(7n, 8n, w)) == H.hi(w) : U32}):
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      ({==}, {==})

def of.eq(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +a1: Word(8n), +b1: Word(8n), +c1: Word(8n), +d1: Word(8n), ea: {a == a1 : Word(8n)}, eb: {b == b1 : Word(8n)}, ec: {c == c1 : Word(8n)}, ed: {d == d1 : Word(8n)}) ->
  {Quad(a, b, c, d) == Pk.Of(a1, b1, c1, d1) : U32}:
  -t9 = Quad(a, b, c, d)
  -t3 = U32.shln(Sd.Byte.to_u32(d), 24n)
  -t1 = Pk.Of(a, b, c, d)
  %ea : {t9 == Pk.Of(_, b1, c1, d1) : U32}
  %eb : {t9 == Pk.Of(a, _, c1, d1) : U32}
  %ec : {t9 == Pk.Of(a, b, _, d1) : U32}
  %ed : {t9 == Pk.Of(a, b, c, _) : U32}
  +z = Pk.Z()
  -t8 = Pk.Of(z, z, c, z)
  -t6 = U32.shln(Pk.Of(b, z, z, z), 8n)
  -t5 = U32.shln(Pk.Of(c, z, z, z), 16n)
  -t4 = Pk.Of(d, z, z, z)
  -t2 = Pk.Of(a, z, z, z)
  -t7 = U32.or(t2, Pk.Of(z, b, z, z))
  %Equal.sym(U32, Sd.Byte.to_u32(a), t2, value(a)) : {U32.or(U32.or(U32.or(_, U32.shln(Sd.Byte.to_u32(b), 8n)), U32.shln(Sd.Byte.to_u32(c), 16n)), t3) == t1 : U32}
  %Equal.sym(U32, Sd.Byte.to_u32(b), Pk.Of(b, z, z, z), value(b)) : {U32.or(U32.or(U32.or(t2, U32.shln(_, 8n)), U32.shln(Sd.Byte.to_u32(c), 16n)), t3) == t1 : U32}
  %Equal.sym(U32, Sd.Byte.to_u32(c), Pk.Of(c, z, z, z), value(c)) : {U32.or(U32.or(U32.or(t2, t6), U32.shln(_, 16n)), t3) == t1 : U32}
  %Equal.sym(U32, Sd.Byte.to_u32(d), t4, value(d)) : {U32.or(U32.or(U32.or(t2, t6), t5), U32.shln(_, 24n)) == t1 : U32}
  %Equal.sym(U32, t6, Pk.Of(z, b, z, z), Pk.up8(b, z, z, z)) : {U32.or(U32.or(U32.or(t2, _), t5), U32.shln(t4, 24n)) == t1 : U32}
  %Equal.sym(U32, t5, t8, Pk.up16(c, z, z, z)) : {U32.or(U32.or(t7, _), U32.shln(t4, 24n)) == t1 : U32}
  %Equal.sym(U32, U32.shln(t4, 24n), Pk.Of(z, z, z, d), (%Equal.sym(U32, U32.shln(t4, 8n), Pk.Of(Pk.Z(), d, z, z), Pk.up8(d, z, z, z)) : {U32.shln(_, 16n) == Pk.Of(Pk.Z(), Pk.Z(), Pk.Z(), d) : U32}; Pk.up16(Pk.Z(), d, z, z))) : {U32.or(U32.or(t7, t8), _) == t1 : U32}
  %Equal.sym(U32, t7, Pk.Of(a, b, z, z), or.last(a, z, z, z, z, b, z, z, a, b, z, z, W.or.zero(8n, a), W.zero.or(8n, b), {==}, {==})) : {U32.or(U32.or(_, t8), Pk.Of(z, z, z, d)) == t1 : U32}
  %Equal.sym(U32, U32.or(Pk.Of(a, b, z, z), t8), Pk.Of(a, b, c, z), or.last(a, b, z, z, z, z, c, z, a, b, c, z, W.or.zero(8n, a), W.or.zero(8n, b), W.zero.or(8n, c), {==})) : {U32.or(_, Pk.Of(z, z, z, d)) == t1 : U32}
  or.last(a, b, c, z, z, z, z, d, a, b, c, d, W.or.zero(8n, a), W.or.zero(8n, b), W.or.zero(8n, c), W.zero.or(8n, d))

def le.anti(a: Nat, b: Nat, h: K.Yes(Nat.is_le(a, b)), g: K.Yes(Nat.is_le(b, a))) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      K.ff({0n == 1n+q : Nat}, g)
    case 1n++p 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n++p 1n++q:
      %le.anti(p, q, h, g) : {1n+p == 1n+_ : Nat}
      {==}

def times2.cmp(k: Nat, +a: Nat, +b: Nat) -> {Nat.cmp(Q.times2(k, a), Q.times2(k, b)) == Nat.cmp(a, b) : Cmp}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      %Q.cmp.even(a, b) : {Nat.cmp(Q.times2(j, Nat.double(a)), Q.times2(j, Nat.double(b))) == _ : Cmp}
      times2.cmp(j, Nat.double(a), Nat.double(b))

# 2^(k + 16): the checker never counts to it
def Top(k: Nat) -> Nat:
  Q.times2(Nat.add(k, 16n), 1n)

def top(+k: Nat) -> {Top(k) == Q.times2(16n, Q.times2(k, 1n)) : Nat}:
  Dou.times2.add(k, 16n, 1n)

def to.bits(u: U32) -> {N.to(32n, H.bits(u)) == U32.to_nat(u) : Nat}:
  match u:
    case U32{_}:
      {==}

# the bytes end at 2^32
def at_top(+k: Nat, +a: Nat, +n: Nat, +p: Nat, +hp: K.Yes(N.fits(32n, p)), +ha: K.Yes(N.fits(32n, a)), +hn: K.Yes(N.fits(32n, n)), +g: K.No(N.fits(32n, Nat.add(a, n))),
  hz: {Sd.Word.shl_by(32n, Nat.add(k, 16n), N.from(32n, 1n)) == Word.zero(32n) : Word(32n)}, hm: {U32.to_nat(65536) == Q.times2(k, 1n) : Nat}, r: K.P2({Nat.add(a, n) == Top(k) : Nat}, K.Yes(Nat.is_le(Q.times2(k, 1n), p)))) ->
  K.Yes(Ex.Wasm.fits.end(U32.is_lt(U.U(Nat.add(a, n)), U.U(a)), U.U(p), U.U(Nat.add(a, n)))):
  (e, l) = r
  +t1 = N.from(32n, p)
  %Equal.sym(U32, U.U(Nat.add(a, n)), 0, (%{(%hz : {U.U(Top(k)) == U32{_} : U32}; %Equal.sym(Word(32n), Sd.Word.shl_by(32n, Nat.add(k, 16n), N.from(32n, 1n)), N.from(32n, Top(k)), Q.shl(Nat.add(k, 16n), 32n, 1n)) : {U.U(Top(k)) == U32{_} : U32}; N.u32.from(Top(k))) : {U.U(Top(k)) == 0 : U32}} : {U.U(Nat.add(a, n)) == _ : U32}; %e : {U.U(Nat.add(a, n)) == U.U(_) : U32}; {==})) :
    K.Yes(Ex.Wasm.fits.end(U32.is_lt(_, U.U(a)), U.U(p), _))
  %Equal.sym(Bool, U32.is_lt(0, U.U(a)), True{}, By.nat(a, a2 => @+ha2: K.Yes(N.fits(32n, a2)) -> @+g2: K.No(N.fits(32n, Nat.add(a2, n))) -> K.Yes(U32.is_lt(0, U.U(a2))), +ha2 => +g2 => K.ft(K.Yes(U32.is_lt(0, U.U(0n))), (%hn : {_ == False{} : Bool}; g2)), +x2 => ha2 => g2 => Equal.trans(Bool, U32.is_lt(U.U(0n), U.U(1n+x2)), Nat.is_lt(0n, 1n+x2), True{}, U321.lt.nat(0n, 1n+x2, {==}, ha2), {==}))(ha)(g)) : K.Yes(Ex.Wasm.fits.end(_, U.U(p), 0))
  %H.bits.eta(65536) : K.Yes(U32.is_le(_, U.U(p)))
  %Equal.sym(U32, U.U(p), U32{t1}, N.u32.from(p)) : K.Yes(U32.is_le(U32{H.bits(65536)}, _))
  %Equal.sym(Cmp, Word.cmp(32n, H.bits(65536), t1), Nat.cmp(N.to(32n, H.bits(65536)), N.to(32n, t1)), Q.cmp.to(32n, H.bits(65536), t1)) : K.Yes(Cmp.is_le(_))
  %Equal.sym(Nat, N.to(32n, t1), p, N.fits.eq(32n, p, hp)) : K.Yes(Nat.is_le(N.to(32n, H.bits(65536)), _))
  %Equal.sym(Nat, N.to(32n, H.bits(65536)), U32.to_nat(65536), to.bits(65536)) : K.Yes(Nat.is_le(_, p))
  (%Equal.sym(Nat, U32.to_nat(65536), Q.times2(k, 1n), hm) : K.Yes(Nat.is_le(_, p)); l : K.Yes(Nat.is_le(U32.to_nat(65536), p)))

# as the host asks it, when the memory has p pages
def fits(+p: Nat, +a: Nat, +n: Nat, +hp: A.Few(p), +ha: K.Yes(N.fits(32n, a)), +hn: K.Yes(N.fits(32n, n)), +h: K.Yes(Nat.is_le(Nat.add(a, n), Q.times2(16n, p)))) ->
  K.Yes(Ex.Wasm.fits(U.U(p), U.U(a), U.U(n))):
  -t3 = N.fits(32n, Nat.add(a, n))
  -t2 = U.U(Nat.add(a, n))
  -t4 = U32.is_lt(t2, U.U(a))
  +t1 = N.fits(Nat.add(16n, 16n), Nat.add(a, n))
  %Equal.sym(U32, U32.add(U.U(a), U.U(n)), t2, U.add(a, n)) : K.Yes(Ex.Wasm.fits.end(U32.is_lt(_, U.U(a)), U.U(p), _))
  +g32 = Equal.trans(Bool, t3, t1, t1, (%Equal.sym(Nat, Nat.add(16n, 16n), 32n, {==}) : {t3 == N.fits(_, Nat.add(a, n)) : Bool}; {==}), {==})
  By.bool(t1, b2 => @+g2: {t1 == b2 : Bool} -> @+g322: {t3 == b2 : Bool} -> K.Yes(Ex.Wasm.fits.end(t4, U.U(p), t2)), +g2 => +g322 => (%Equal.sym(Bool, t4, False{}, (%K.nlt(Nat.add(a, n), a, K.le.add(a, n)) : {t4 == _ : Bool}; U321.lt.nat(Nat.add(a, n), a, g322, ha))) : K.Yes(Ex.Wasm.fits.end(_, U.U(p), t2)); By.nat(Nat.add(a, n), e => @+he: K.Yes(N.fits(32n, e)) -> @+h2: K.Yes(Nat.is_le(e, Q.times2(16n, p))) -> K.Yes(Ex.Wasm.fits.end(False{}, U.U(p), U.U(e))), +he => +h2 => {==}, +x => +he => h2 => (+hx = N.fits.pred(32n, x, he); +l = U321.halved.lt(16n, x, p, K.le.lt(x, Q.times2(16n, p), h2)); %Equal.sym(Bool, U32.is_zero(U.U(1n+x)), False{}, U321.succ.zero(x, he)) : K.Yes(Bool.or(_, U32.is_lt(U32.shrn(U32.sub(U.U(1n+x), 1), 16n), U.U(p)))); %Equal.sym(U32, U32.sub(U.U(1n+x), 1), U.U(x), U321.succ.pred(x)) : K.Yes(U32.is_lt(U32.shrn(_, 16n), U.U(p))); %Equal.sym(U32, U32.shrn(U.U(x), 16n), U.U(Q.halved(16n, x)), U321.shrn(16n, x, hx)) : K.Yes(U32.is_lt(_, U.U(p))); %Equal.sym(Bool, U32.is_lt(U.U(Q.halved(16n, x)), U.U(p)), Nat.is_lt(Q.halved(16n, x), p), U321.lt.nat(Q.halved(16n, x), p, N.fits.le(32n, Q.halved(16n, x), p, K.lt.weak(Q.halved(16n, x), p, l), A.pages.fit(p, hp)), A.pages.fit(p, hp))) : K.Yes(_); l))(g322)(h)), g2 => g322 => at_top(16n, a, n, p, A.pages.fit(p, hp), ha, hn, g322, {==}, A.most(), (+up = K.le.trans(Nat.add(a, n), Q.times2(16n, p), Top(16n), h, (%Equal.sym(Nat, Top(16n), Q.times2(16n, Q.times2(16n, 1n)), top(16n)) : K.Yes(Nat.is_le(Q.times2(16n, p), _)); Dou.times2.le(16n, p, Q.times2(16n, 1n), (%A.most() : K.Yes(Nat.is_le(p, _)); Bo.to(True{}, Te.is_le.of2(p), Equal.sym(Bool, Te.is_le.of2(p), True{}, hp), {==}) : K.Yes(Nat.is_le(p, Q.times2(16n, 1n))))) : K.Yes(Nat.is_le(Q.times2(16n, p), Top(16n))))); +dn = K.lt.not(Nat.add(a, n), Top(16n), By.bool.of(Nat.is_lt(Nat.add(a, n), Top(16n)), c => K.No(c), +q => (%A.fits.lt(Nat.add(16n, 16n), Nat.add(a, n), q) : {_ == False{} : Bool}; g2), q => {==})); (le.anti(Nat.add(a, n), Top(16n), up, dn), (%times2.cmp(16n, Q.times2(16n, 1n), p) : K.Yes(Cmp.is_le(_)); %top(16n) : K.Yes(Nat.is_le(_, Q.times2(16n, p))); K.le.trans(Top(16n), Nat.add(a, n), Q.times2(16n, p), dn, h) : K.Yes(Nat.is_le(Q.times2(16n, 1n), p)))))))({==})(g32)

# Facts about Wasm: the host and the memory
# =========================================
#
# The host writes the input and reads the output byte by byte, with functions of
# its own on addresses of 32 bits. At(a, m) is the byte at the address a; the byte
# b0 + 2 b1 + 4 b2 of the word j is at A.Addr(b0, b1, b2, j).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./shift.bend as Sh
import ./num.bend as N
import ./numop.bend as Q
import ./index.bend as I
import ./pack.bend as Pk
import ./mem.bend as M
import ./memw.bend as Mw
import ./access.bend as A
import ./sums.bend as U

# The tree
# --------

def set.tree(n: Nat, w: Word(n), m: Mm.Wasm.Bytes, +b: Word(8n)) -> {Ex.Wasm.Bytes.set(n, w, m, b) == M.Tree.set(n, w, m, b) : Mm.Wasm.Bytes}:
  match n w m:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.node{+l, +h}:
      M.node.eq(Ex.Wasm.Bytes.set(p, t, l, b), M.Tree.set(p, t, l, b), h, set.tree(p, t, l, b))
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.zero{}:
      M.node.eq(Ex.Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b), M.Tree.set(p, t, Mm.Wasm.Bytes.zero{}, b), Mm.Wasm.Bytes.zero{}, set.tree(p, t, Mm.Wasm.Bytes.zero{}, b))
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.byte{_}:
      M.node.eq(Ex.Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b), M.Tree.set(p, t, Mm.Wasm.Bytes.zero{}, b), Mm.Wasm.Bytes.zero{}, set.tree(p, t, Mm.Wasm.Bytes.zero{}, b))
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.node{+l, +h}:
      M.node.eq.r(Ex.Wasm.Bytes.set(p, t, h, b), M.Tree.set(p, t, h, b), l, set.tree(p, t, h, b))
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.zero{}:
      M.node.eq.r(Ex.Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b), M.Tree.set(p, t, Mm.Wasm.Bytes.zero{}, b), Mm.Wasm.Bytes.zero{}, set.tree(p, t, Mm.Wasm.Bytes.zero{}, b))
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.byte{_}:
      M.node.eq.r(Ex.Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b), M.Tree.set(p, t, Mm.Wasm.Bytes.zero{}, b), Mm.Wasm.Bytes.zero{}, set.tree(p, t, Mm.Wasm.Bytes.zero{}, b))

def Seen(b: Word(8n), m: Mm.Wasm.Bytes) -> Ex.Wasm.Peek<Word(8n)>:
  Ex.Wasm.Peek{b, m}

def seen.eq(-a: Word(8n), -b: Word(8n), -m: Mm.Wasm.Bytes, h: {a == b : Word(8n)}) -> {Seen(a, m) == Seen(b, m) : Ex.Wasm.Peek<Word(8n)>}:
  Equal.cong(Word(8n), Ex.Wasm.Peek<Word(8n)>, x => Seen(x, m), a, b, h)

def peek.tree(n: Nat, w: Word(n), m: Mm.Wasm.Bytes) -> {Ex.Wasm.Bytes.peek(n, w, m) == Seen(M.Tree.get(n, w, m), m) : Ex.Wasm.Peek<Word(8n)>}:
  match n w m:
    case 0n WNil{} Mm.Wasm.Bytes.byte{_}:
      {==}
    case 0n WNil{} Mm.Wasm.Bytes.zero{}:
      {==}
    case 0n WNil{} Mm.Wasm.Bytes.node{_, _}:
      {==}
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.node{+l, +h}:
      Equal.cong(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.Peek<Word(8n)>, r => Ex.Wasm.Bytes.peek.lo(r, h), Ex.Wasm.Bytes.peek(p, t, l), Seen(M.Tree.get(p, t, l), l), peek.tree(p, t, l))
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.node{+l, +h}:
      Equal.cong(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.Peek<Word(8n)>, r => Ex.Wasm.Bytes.peek.hi(l, r), Ex.Wasm.Bytes.peek(p, t, h), Seen(M.Tree.get(p, t, h), h), peek.tree(p, t, h))
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.zero{}:
      seen.eq(Word.zero(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), Mm.Wasm.Bytes.zero{}, Equal.sym(Word(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.get.zero(p, t)))
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.zero{}:
      seen.eq(Word.zero(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), Mm.Wasm.Bytes.zero{}, Equal.sym(Word(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.get.zero(p, t)))
    case 1n++p WCon{False{}, +t} Mm.Wasm.Bytes.byte{+b}:
      seen.eq(Word.zero(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), Mm.Wasm.Bytes.byte{b}, Equal.sym(Word(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.get.zero(p, t)))
    case 1n++p WCon{True{}, +t} Mm.Wasm.Bytes.byte{+b}:
      seen.eq(Word.zero(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), Mm.Wasm.Bytes.byte{b}, Equal.sym(Word(8n), M.Tree.get(p, t, Mm.Wasm.Bytes.zero{}), Word.zero(8n), M.get.zero(p, t)))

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

def write8(+a: Nat, +m: Mm.Wasm.Bytes, +b: Word(8n)) -> {Ex.Wasm.write8(m, U.U(a), b) == Put(a, m, b) : Mm.Wasm.Bytes}:
  %Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {Ex.Wasm.write8(m, _, b) == Put(a, m, b) : Mm.Wasm.Bytes}
  set.tree(32n, N.from(32n, a), m, b)

def at.set(+a: Nat, +m: Mm.Wasm.Bytes, +b: Word(8n)) -> {At(a, Put(a, m, b)) == b : Word(8n)}:
  M.get.set(32n, N.from(32n, a), m, b)

def at.other(+i: Nat, +a: Nat, +m: Mm.Wasm.Bytes, +b: Word(8n), +hi: {N.fits(32n, i) == True{} : Bool}, +ha: {N.fits(32n, a) == True{} : Bool}, h: {Nat.is_eq(a, i) == False{} : Bool}) -> {At(i, Put(a, m, b)) == At(i, m) : Word(8n)}:
  M.get.other(32n, N.from(32n, a), N.from(32n, i), m, b,
    (%Equal.sym(Cmp, Word.cmp(32n, N.from(32n, a), N.from(32n, i)), Nat.cmp(a, i), Q.cmp(32n, a, i, ha, hi)) : {Cmp.is_eq(_) == False{} : Bool}; h : M.Other(32n, N.from(32n, a), N.from(32n, i))))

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
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, l => Con{At(a, m), l}, Ex.Wasm.read.bytes(p, m, U.U(1n+a)), Read(p, 1n+a, m), read(p, 1n+a, m))

def write(xs: List<&2, Word(8n)>, +a: Nat, +m: Mm.Wasm.Bytes) -> {Ex.Wasm.write.bytes(xs, U.U(a), m) == Write(xs, a, m) : Mm.Wasm.Bytes}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Mm.Wasm.Bytes, Ex.Wasm.write8(m, U.U(a), x), Put(a, m, x), write8(a, m, x)) : {Ex.Wasm.write.bytes(rest, U.U(1n+a), _) == Write(rest, 1n+a, Put(a, m, x)) : Mm.Wasm.Bytes}
      write(rest, 1n+a, Put(a, m, x))

def Len(xs: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), xs)

def end.next(+n: Nat, +a: Nat, h: {N.fits(32n, 1n+Nat.add(n, a)) == True{} : Bool}) -> {N.fits(32n, Nat.add(n, 1n+a)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(n, 1n+a), 1n+Nat.add(n, a), K.add.succ(n, a)) : {N.fits(32n, _) == True{} : Bool}
  h

def next(a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      next(p)

def up(+n: Nat, +a: Nat) -> {Nat.is_le(1n+a, 1n+Nat.add(n, a)) == True{} : Bool}:
  %K.add.comm(a, n) : {Nat.is_le(1n+a, 1n+_) == True{} : Bool}
  K.le.add(a, n)

def ne.sym(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      ne.sym(p, q, h)

# what is before a stays
def write.before(xs: List<&2, Word(8n)>, +a: Nat, +m: Mm.Wasm.Bytes, +i: Nat, +h: {N.fits(32n, Nat.add(Len(xs), a)) == True{} : Bool}, +l: {Nat.is_lt(i, a) == True{} : Bool}) -> {At(i, Write(xs, a, m)) == At(i, m) : Word(8n)}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +ha = N.fits.part(1n+Len(rest), 32n, a, h)
      Equal.trans(Word(8n), At(i, Write(rest, 1n+a, Put(a, m, x))), At(i, Put(a, m, x)), At(i, m),
        write.before(rest, 1n+a, Put(a, m, x), i, end.next(Len(rest), a, h), K.lt.succ(i, a, l)),
        at.other(i, a, m, x, N.fits.le(32n, i, a, K.lt.weak(i, a, l), ha), ha, ne.sym(i, a, K.lt.ne(i, a, l))))

# what is after them stays
def write.after(xs: List<&2, Word(8n)>, +a: Nat, +m: Mm.Wasm.Bytes, +i: Nat, +hi: {N.fits(32n, i) == True{} : Bool}, +l: {Nat.is_le(Nat.add(Len(xs), a), i) == True{} : Bool}) -> {At(i, Write(xs, a, m)) == At(i, m) : Word(8n)}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +la = K.le.trans(1n+a, 1n+Nat.add(Len(rest), a), i, up(Len(rest), a), l)
      Equal.trans(Word(8n), At(i, Write(rest, 1n+a, Put(a, m, x))), At(i, Put(a, m, x)), At(i, m),
        write.after(rest, 1n+a, Put(a, m, x), i, hi, (%Equal.sym(Nat, Nat.add(Len(rest), 1n+a), 1n+Nat.add(Len(rest), a), K.add.succ(Len(rest), a)) : {Nat.is_le(_, i) == True{} : Bool}; l : {Nat.is_le(Nat.add(Len(rest), 1n+a), i) == True{} : Bool})),
        at.other(i, a, m, x, hi, N.fits.le(32n, a, i, K.le.trans(a, 1n+a, i, K.le.succ(a, a, K.le.refl(a)), la), hi), K.lt.ne(a, i, K.le.lt(a, i, la))))

# the bytes that were written
def written(xs: List<&2, Word(8n)>, +a: Nat, +m: Mm.Wasm.Bytes, +h: {N.fits(32n, Nat.add(Len(xs), a)) == True{} : Bool}) -> {Read(Len(xs), a, Write(xs, a, m)) == xs : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +m1 = Put(a, m, x)
      %Equal.sym(Word(8n), At(a, Write(rest, 1n+a, m1)), x, Equal.trans(Word(8n), At(a, Write(rest, 1n+a, m1)), At(a, m1), x, write.before(rest, 1n+a, m1, a, end.next(Len(rest), a, h), next(a)), at.set(a, m, x))) :
        {Con{_, Read(Len(rest), 1n+a, Write(rest, 1n+a, m1))} == Con{x, rest} : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, l => Con{x, l}, Read(Len(rest), 1n+a, Write(rest, 1n+a, m1)), rest, written(rest, 1n+a, m1, end.next(Len(rest), a, h)))

# Bytes of words
# --------------

def addr(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat) -> {N.from(32n, A.Addr(b0, b1, b2, j)) == Mw.addr(b0, b1, b2, N.from(29n, j)) : Word(32n)}:
  %Equal.sym(Word(32n), N.from(32n, A.Addr(b0, b1, b2, j)), WCon{b0, N.from(31n, Q.bit(b1, Q.bit(b2, j)))}, Q.from.bit(b0, Q.bit(b1, Q.bit(b2, j)), 31n)) : {_ == Mw.addr(b0, b1, b2, N.from(29n, j)) : Word(32n)}
  %Equal.sym(Word(31n), N.from(31n, Q.bit(b1, Q.bit(b2, j))), WCon{b1, N.from(30n, Q.bit(b2, j))}, Q.from.bit(b1, Q.bit(b2, j), 30n)) : {WCon{b0, _} == Mw.addr(b0, b1, b2, N.from(29n, j)) : Word(32n)}
  %Equal.sym(Word(30n), N.from(30n, Q.bit(b2, j)), WCon{b2, N.from(29n, j)}, Q.from.bit(b2, j, 29n)) : {WCon{b0, WCon{b1, _}} == Mw.addr(b0, b1, b2, N.from(29n, j)) : Word(32n)}
  {==}

def at.word(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +m: Mm.Wasm.Bytes) -> {At(A.Addr(b0, b1, b2, j), m) == A.Mem.byte(b0, b1, b2, j, m) : Word(8n)}:
  %Equal.sym(Word(32n), N.from(32n, A.Addr(b0, b1, b2, j)), Mw.addr(b0, b1, b2, N.from(29n, j)), addr(b0, b1, b2, j)) : {M.Tree.get(32n, _, m) == A.Mem.byte(b0, b1, b2, j, m) : Word(8n)}
  Equal.sym(Word(8n), A.Mem.byte(b0, b1, b2, j, m), M.Tree.get(32n, Mw.addr(b0, b1, b2, N.from(29n, j)), m), Mw.get.nth(b0, b1, b2, N.from(29n, j), m))

def put.word(+b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +m: Mm.Wasm.Bytes, +b: Word(8n)) -> {Put(A.Addr(b0, b1, b2, j), m, b) == A.Mem.byte.set(b0, b1, b2, j, m, b) : Mm.Wasm.Bytes}:
  Equal.cong(Word(32n), Mm.Wasm.Bytes, w => M.Tree.set(32n, w, m, b), N.from(32n, A.Addr(b0, b1, b2, j)), Mw.addr(b0, b1, b2, N.from(29n, j)), addr(b0, b1, b2, j))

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
  %ea : {U32.or(Pk.Of(a, b, c, d), Pk.Of(a1, b1, c1, d1)) == Pk.Of(_, b2, c2, d2) : U32}
  %eb : {U32.or(Pk.Of(a, b, c, d), Pk.Of(a1, b1, c1, d1)) == Pk.Of(Word.or(8n, a, a1), _, c2, d2) : U32}
  %ec : {U32.or(Pk.Of(a, b, c, d), Pk.Of(a1, b1, c1, d1)) == Pk.Of(Word.or(8n, a, a1), Word.or(8n, b, b1), _, d2) : U32}
  %ed : {U32.or(Pk.Of(a, b, c, d), Pk.Of(a1, b1, c1, d1)) == Pk.Of(Word.or(8n, a, a1), Word.or(8n, b, b1), Word.or(8n, c, c1), _) : U32}
  Pk.or.of(a, b, c, d, a1, b1, c1, d1)

def quad(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) -> {Quad(a, b, c, d) == Pk.Of(a, b, c, d) : U32}:
  +z = Pk.Z()
  %Equal.sym(U32, Sd.Byte.to_u32(a), Pk.Of(a, z, z, z), value(a)) : {U32.or(U32.or(U32.or(_, U32.shln(Sd.Byte.to_u32(b), 8n)), U32.shln(Sd.Byte.to_u32(c), 16n)), U32.shln(Sd.Byte.to_u32(d), 24n)) == Pk.Of(a, b, c, d) : U32}
  %Equal.sym(U32, Sd.Byte.to_u32(b), Pk.Of(b, z, z, z), value(b)) : {U32.or(U32.or(U32.or(Pk.Of(a, z, z, z), U32.shln(_, 8n)), U32.shln(Sd.Byte.to_u32(c), 16n)), U32.shln(Sd.Byte.to_u32(d), 24n)) == Pk.Of(a, b, c, d) : U32}
  %Equal.sym(U32, Sd.Byte.to_u32(c), Pk.Of(c, z, z, z), value(c)) : {U32.or(U32.or(U32.or(Pk.Of(a, z, z, z), U32.shln(Pk.Of(b, z, z, z), 8n)), U32.shln(_, 16n)), U32.shln(Sd.Byte.to_u32(d), 24n)) == Pk.Of(a, b, c, d) : U32}
  %Equal.sym(U32, Sd.Byte.to_u32(d), Pk.Of(d, z, z, z), value(d)) : {U32.or(U32.or(U32.or(Pk.Of(a, z, z, z), U32.shln(Pk.Of(b, z, z, z), 8n)), U32.shln(Pk.Of(c, z, z, z), 16n)), U32.shln(_, 24n)) == Pk.Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.shln(Pk.Of(b, z, z, z), 8n), Pk.Of(z, b, z, z), Pk.up8(b, z, z, z)) : {U32.or(U32.or(U32.or(Pk.Of(a, z, z, z), _), U32.shln(Pk.Of(c, z, z, z), 16n)), U32.shln(Pk.Of(d, z, z, z), 24n)) == Pk.Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.shln(Pk.Of(c, z, z, z), 16n), Pk.Of(z, z, c, z), Pk.up16(c, z, z, z)) : {U32.or(U32.or(U32.or(Pk.Of(a, z, z, z), Pk.Of(z, b, z, z)), _), U32.shln(Pk.Of(d, z, z, z), 24n)) == Pk.Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.shln(Pk.Of(d, z, z, z), 24n), Pk.Of(z, z, z, d), Pk.up24(d, z, z, z)) : {U32.or(U32.or(U32.or(Pk.Of(a, z, z, z), Pk.Of(z, b, z, z)), Pk.Of(z, z, c, z)), _) == Pk.Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.or(Pk.Of(a, z, z, z), Pk.Of(z, b, z, z)), Pk.Of(a, b, z, z), or.last(a, z, z, z, z, b, z, z, a, b, z, z, W.or.zero(8n, a), W.zero.or(8n, b), {==}, {==})) :
    {U32.or(U32.or(_, Pk.Of(z, z, c, z)), Pk.Of(z, z, z, d)) == Pk.Of(a, b, c, d) : U32}
  %Equal.sym(U32, U32.or(Pk.Of(a, b, z, z), Pk.Of(z, z, c, z)), Pk.Of(a, b, c, z), or.last(a, b, z, z, z, z, c, z, a, b, c, z, W.or.zero(8n, a), W.or.zero(8n, b), W.zero.or(8n, c), {==})) :
    {U32.or(_, Pk.Of(z, z, z, d)) == Pk.Of(a, b, c, d) : U32}
  or.last(a, b, c, z, z, z, z, d, a, b, c, d, W.or.zero(8n, a), W.or.zero(8n, b), W.or.zero(8n, c), W.zero.or(8n, d))

def next.u32(+a: Nat, +k: Nat) -> {U32.add(U.U(a), U.U(k)) == U.U(Nat.add(k, a)) : U32}:
  %K.add.comm(a, k) : {U32.add(U.U(a), U.U(k)) == U.U(_) : U32}
  U.add(a, k)

def Seen32(v: U32, m: Mm.Wasm.Bytes) -> Ex.Wasm.Peek<U32>:
  Ex.Wasm.Peek{v, m}

def read32.of(+a: Nat, +m: Mm.Wasm.Bytes) -> {Ex.Wasm.read32(m, U.U(a)) == Seen32(Quad(At(a, m), At(1n+a, m), At(2n+a, m), At(3n+a, m)), m) : Ex.Wasm.Peek<U32>}:
  +b0 = At(a, m)
  +b1 = At(1n+a, m)
  +b2 = At(2n+a, m)
  +b3 = At(3n+a, m)
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U.U(a)), Seen(b0, m), read8(a, m)) : {Ex.Wasm.read32.b0(_, U.U(a)) == Seen32(Quad(b0, b1, b2, b3), m) : Ex.Wasm.Peek<U32>}
  %Equal.sym(U32, U32.add(U.U(a), 1), U.U(1n+a), next.u32(a, 1n)) : {Ex.Wasm.read32.b1(Sd.Byte.to_u32(b0), Ex.Wasm.read8(m, _), U.U(a)) == Seen32(Quad(b0, b1, b2, b3), m) : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U.U(1n+a)), Seen(b1, m), read8(1n+a, m)) : {Ex.Wasm.read32.b1(Sd.Byte.to_u32(b0), _, U.U(a)) == Seen32(Quad(b0, b1, b2, b3), m) : Ex.Wasm.Peek<U32>}
  %Equal.sym(U32, U32.add(U.U(a), 2), U.U(2n+a), next.u32(a, 2n)) : {Ex.Wasm.read32.b2(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)), Ex.Wasm.read8(m, _), U.U(a)) == Seen32(Quad(b0, b1, b2, b3), m) : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U.U(2n+a)), Seen(b2, m), read8(2n+a, m)) : {Ex.Wasm.read32.b2(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)), _, U.U(a)) == Seen32(Quad(b0, b1, b2, b3), m) : Ex.Wasm.Peek<U32>}
  %Equal.sym(U32, U32.add(U.U(a), 3), U.U(3n+a), next.u32(a, 3n)) :
    {Ex.Wasm.read32.b3(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)), U32.shln(Sd.Byte.to_u32(b2), 16n)), Ex.Wasm.read8(m, _)) == Seen32(Quad(b0, b1, b2, b3), m) : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U.U(3n+a)), Seen(b3, m), read8(3n+a, m)) :
    {Ex.Wasm.read32.b3(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)), U32.shln(Sd.Byte.to_u32(b2), 16n)), _) == Seen32(Quad(b0, b1, b2, b3), m) : Ex.Wasm.Peek<U32>}
  {==}

def halves(w: Word(64n)) -> K.P2({Pk.Of(Mw.nth(0n, 8n, w), Mw.nth(1n, 8n, w), Mw.nth(2n, 8n, w), Mw.nth(3n, 8n, w)) == H.lo(w) : U32}, {Pk.Of(Mw.nth(4n, 8n, w), Mw.nth(5n, 8n, w), Mw.nth(6n, 8n, w), Mw.nth(7n, 8n, w)) == H.hi(w) : U32}):
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      ({==}, {==})

def of.eq(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +a1: Word(8n), +b1: Word(8n), +c1: Word(8n), +d1: Word(8n), ea: {a == a1 : Word(8n)}, eb: {b == b1 : Word(8n)}, ec: {c == c1 : Word(8n)}, ed: {d == d1 : Word(8n)}) ->
  {Quad(a, b, c, d) == Pk.Of(a1, b1, c1, d1) : U32}:
  %ea : {Quad(a, b, c, d) == Pk.Of(_, b1, c1, d1) : U32}
  %eb : {Quad(a, b, c, d) == Pk.Of(a, _, c1, d1) : U32}
  %ec : {Quad(a, b, c, d) == Pk.Of(a, b, _, d1) : U32}
  %ed : {Quad(a, b, c, d) == Pk.Of(a, b, c, _) : U32}
  quad(a, b, c, d)

# the low half of the word j, and its high half
def read32.lo(+j: Nat, +m: Mm.Wasm.Bytes) -> {Ex.Wasm.read32(m, U.U(Q.times2(3n, j))) == Seen32(H.lo(A.Mem.word(j, m)), m) : Ex.Wasm.Peek<U32>}:
  +a = {Q.times2(3n, j) : Nat}
  +w = A.Mem.word(j, m)
  Equal.trans(Ex.Wasm.Peek<U32>, Ex.Wasm.read32(m, U.U(a)), Seen32(Quad(At(a, m), At(1n+a, m), At(2n+a, m), At(3n+a, m)), m), Seen32(H.lo(w), m), read32.of(a, m),
    Equal.cong(U32, Ex.Wasm.Peek<U32>, v => Seen32(v, m), Quad(At(a, m), At(1n+a, m), At(2n+a, m), At(3n+a, m)), H.lo(w),
      Equal.trans(U32, Quad(At(a, m), At(1n+a, m), At(2n+a, m), At(3n+a, m)), Pk.Of(Mw.nth(0n, 8n, w), Mw.nth(1n, 8n, w), Mw.nth(2n, 8n, w), Mw.nth(3n, 8n, w)), H.lo(w),
        of.eq(At(a, m), At(1n+a, m), At(2n+a, m), At(3n+a, m), Mw.nth(0n, 8n, w), Mw.nth(1n, 8n, w), Mw.nth(2n, 8n, w), Mw.nth(3n, 8n, w),
          at.word(False{}, False{}, False{}, j, m), at.word(True{}, False{}, False{}, j, m), at.word(False{}, True{}, False{}, j, m), at.word(True{}, True{}, False{}, j, m)),
        K.p2.fst({Pk.Of(Mw.nth(0n, 8n, w), Mw.nth(1n, 8n, w), Mw.nth(2n, 8n, w), Mw.nth(3n, 8n, w)) == H.lo(w) : U32}, {Pk.Of(Mw.nth(4n, 8n, w), Mw.nth(5n, 8n, w), Mw.nth(6n, 8n, w), Mw.nth(7n, 8n, w)) == H.hi(w) : U32}, halves(w)))))

def read32.hi(+j: Nat, +m: Mm.Wasm.Bytes) -> {Ex.Wasm.read32(m, U.U(4n+Q.times2(3n, j))) == Seen32(H.hi(A.Mem.word(j, m)), m) : Ex.Wasm.Peek<U32>}:
  +a = {4n+Q.times2(3n, j) : Nat}
  +w = A.Mem.word(j, m)
  Equal.trans(Ex.Wasm.Peek<U32>, Ex.Wasm.read32(m, U.U(a)), Seen32(Quad(At(a, m), At(1n+a, m), At(2n+a, m), At(3n+a, m)), m), Seen32(H.hi(w), m), read32.of(a, m),
    Equal.cong(U32, Ex.Wasm.Peek<U32>, v => Seen32(v, m), Quad(At(a, m), At(1n+a, m), At(2n+a, m), At(3n+a, m)), H.hi(w),
      Equal.trans(U32, Quad(At(a, m), At(1n+a, m), At(2n+a, m), At(3n+a, m)), Pk.Of(Mw.nth(4n, 8n, w), Mw.nth(5n, 8n, w), Mw.nth(6n, 8n, w), Mw.nth(7n, 8n, w)), H.hi(w),
        of.eq(At(a, m), At(1n+a, m), At(2n+a, m), At(3n+a, m), Mw.nth(4n, 8n, w), Mw.nth(5n, 8n, w), Mw.nth(6n, 8n, w), Mw.nth(7n, 8n, w),
          at.word(False{}, False{}, True{}, j, m), at.word(True{}, False{}, True{}, j, m), at.word(False{}, True{}, True{}, j, m), at.word(True{}, True{}, True{}, j, m)),
        K.p2.snd({Pk.Of(Mw.nth(0n, 8n, w), Mw.nth(1n, 8n, w), Mw.nth(2n, 8n, w), Mw.nth(3n, 8n, w)) == H.lo(w) : U32}, {Pk.Of(Mw.nth(4n, 8n, w), Mw.nth(5n, 8n, w), Mw.nth(6n, 8n, w), Mw.nth(7n, 8n, w)) == H.hi(w) : U32}, halves(w)))))

# In bounds
# ---------
#
# The host asks whether the n bytes from a on are inside p pages, on numbers of
# 32 bits; a + n may be 2^32.

def lt.no(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      K.ff({Nat.is_lt(0n, 1n+q) == False{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      lt.no(p, q, h)

def le.anti(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_le(b, a) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      K.ff({0n == 1n+q : Nat}, g)
    case 1n++p 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, n => 1n+n, p, q, le.anti(p, q, h, g))

def shr.half(+n: Nat, +h: {N.fits(32n, n) == True{} : Bool}) -> {U32.shr(U.U(n)) == U.U(Q.half(n)) : U32}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.shr(_) == U.U(Q.half(n)) : U32}
  %Equal.sym(U32, U.U(Q.half(n)), U32{N.from(32n, Q.half(n))}, N.u32.from(Q.half(n))) : {U32.shr(U32{N.from(32n, n)}) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.shr(32n, N.from(32n, n)), N.from(32n, Q.half(n)), Q.shr.one(n, 31n, h))

# a number shifted right by k bits
def shrn(k: Nat, +n: Nat, +h: {N.fits(32n, n) == True{} : Bool}) -> {U32.shrn(U.U(n), k) == U.U(Q.halved(k, n)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Sh.shrn.shr(p, U.U(n)) : {_ == U.U(Q.halved(p, Q.half(n))) : U32}
      %Equal.sym(U32, U32.shr(U.U(n)), U.U(Q.half(n)), shr.half(n, h)) : {U32.shrn(_, p) == U.U(Q.halved(p, Q.half(n))) : U32}
      shrn(p, Q.half(n), Q.half.fits(n, 31n, h))

# x < 2^k p
def halved.lt(k: Nat, +x: Nat, +p: Nat, +h: {Nat.is_lt(x, Q.times2(k, p)) == True{} : Bool}) -> {Nat.is_lt(Q.halved(k, x), p) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++j:
      halved.lt(j, Q.half(x), p, A.lt.unbit(Q.odd(x), Q.half(x), Q.times2(j, p),
        (%Equal.sym(Nat, Q.bit(Q.odd(x), Q.half(x)), x, Q.halves(x)) : {Nat.is_lt(_, Nat.double(Q.times2(j, p))) == True{} : Bool};
         %Equal.sym(Nat, Nat.double(Q.times2(j, p)), Q.times2(1n+j, p), Q.times2.out(j, p)) : {Nat.is_lt(x, _) == True{} : Bool};
         h
         : {Nat.is_lt(Q.bit(Q.odd(x), Q.half(x)), Nat.double(Q.times2(j, p))) == True{} : Bool})))

def lt.nat(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) -> {U32.is_lt(U.U(a), U.U(b)) == Nat.is_lt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(U.U(a), U.U(b)), Nat.cmp(a, b), U.cmp(a, b, ha, hb))

# the bytes end before 2^32
def below(e: Nat, +p: Nat, +hp: {N.fits(32n, p) == True{} : Bool}, +he: {N.fits(32n, e) == True{} : Bool}, +h: {Nat.is_le(e, Q.times2(16n, p)) == True{} : Bool}) -> {Ex.Wasm.fits.end(False{}, U.U(p), U.U(e)) == True{} : Bool}:
  match e:
    case 0n:
      {==}
    case 1n++x:
      +hx = N.fits.pred(32n, x, he)
      +l = halved.lt(16n, x, p, K.le.lt(x, Q.times2(16n, p), h))
      %Equal.sym(Bool, U32.is_zero(U.U(1n+x)), False{}, I.succ.zero(x, he)) : {Bool.or(_, U32.is_lt(U32.shrn(U32.sub(U.U(1n+x), 1), 16n), U.U(p))) == True{} : Bool}
      %Equal.sym(U32, U32.sub(U.U(1n+x), 1), U.U(x), I.succ.pred(x)) : {U32.is_lt(U32.shrn(_, 16n), U.U(p)) == True{} : Bool}
      %Equal.sym(U32, U32.shrn(U.U(x), 16n), U.U(Q.halved(16n, x)), shrn(16n, x, hx)) : {U32.is_lt(_, U.U(p)) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(U.U(Q.halved(16n, x)), U.U(p)), Nat.is_lt(Q.halved(16n, x), p), lt.nat(Q.halved(16n, x), p, N.fits.le(32n, Q.halved(16n, x), p, K.lt.weak(Q.halved(16n, x), p, l), hp), hp)) : {_ == True{} : Bool}
      l

def times2.cmp(k: Nat, +a: Nat, +b: Nat) -> {Nat.cmp(Q.times2(k, a), Q.times2(k, b)) == Nat.cmp(a, b) : Cmp}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      Equal.trans(Cmp, Nat.cmp(Q.times2(j, Nat.double(a)), Q.times2(j, Nat.double(b))), Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), times2.cmp(j, Nat.double(a), Nat.double(b)), Q.cmp.even(a, b))

# 2^(k + 16): the checker never counts to it
def Top(k: Nat) -> Nat:
  Q.times2(Nat.add(k, 16n), 1n)

def top(+k: Nat) -> {Top(k) == Q.times2(16n, Q.times2(k, 1n)) : Nat}:
  A.times2.twice(k, 16n, 1n)

def top.not(+k: Nat, +e: Nat, +g: {N.fits(Nat.add(k, 16n), e) == False{} : Bool}, c: Bool, +q: {Nat.is_lt(e, Top(k)) == c : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, N.fits(Nat.add(k, 16n), e), False{}, Equal.sym(Bool, N.fits(Nat.add(k, 16n), e), True{}, A.fits.lt(Nat.add(k, 16n), e, q)), g)

# e has more than k + 16 bits and is at most 2^16 p, for p <= 2^k: it is 2^(k + 16), and p is 2^k
def edge(+k: Nat, +e: Nat, +p: Nat, +hp: {Nat.is_le(p, Q.times2(k, 1n)) == True{} : Bool}, +h: {Nat.is_le(e, Q.times2(16n, p)) == True{} : Bool}, +g: {N.fits(Nat.add(k, 16n), e) == False{} : Bool}) ->
  K.P2({e == Top(k) : Nat}, {Nat.is_le(Q.times2(k, 1n), p) == True{} : Bool}):
  +up = K.le.trans(e, Q.times2(16n, p), Top(k), h, (%Equal.sym(Nat, Top(k), Q.times2(16n, Q.times2(k, 1n)), top(k)) : {Nat.is_le(Q.times2(16n, p), _) == True{} : Bool}; A.times2.le(16n, p, Q.times2(k, 1n), hp) : {Nat.is_le(Q.times2(16n, p), Top(k)) == True{} : Bool}))
  +dn = K.lt.not(e, Top(k), top.not(k, e, g, Nat.is_lt(e, Top(k)), {==}))
  (le.anti(e, Top(k), up, dn),
    (%times2.cmp(16n, Q.times2(k, 1n), p) : {Cmp.is_le(_) == True{} : Bool};
     %top(k) : {Nat.is_le(_, Q.times2(16n, p)) == True{} : Bool};
     K.le.trans(Top(k), e, Q.times2(16n, p), dn, h)
     : {Nat.is_le(Q.times2(k, 1n), p) == True{} : Bool}))

def top.zero(+k: Nat, h: {Sd.Word.shl_by(32n, Nat.add(k, 16n), N.from(32n, 1n)) == Word.zero(32n) : Word(32n)}) -> {U.U(Top(k)) == 0 : U32}:
  Equal.trans(U32, U.U(Top(k)), U32{N.from(32n, Top(k))}, 0, N.u32.from(Top(k)),
    Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Top(k)), Word.zero(32n),
      Equal.trans(Word(32n), N.from(32n, Top(k)), Sd.Word.shl_by(32n, Nat.add(k, 16n), N.from(32n, 1n)), Word.zero(32n),
        Equal.sym(Word(32n), Sd.Word.shl_by(32n, Nat.add(k, 16n), N.from(32n, 1n)), N.from(32n, Top(k)), Q.shl(Nat.add(k, 16n), 32n, 1n)), h)))

def to.bits(u: U32) -> {N.to(32n, H.bits(u)) == U32.to_nat(u) : Nat}:
  match u:
    case U32{_}:
      {==}

# u is at most p
def le.nat(+u: U32, +p: Nat, +hp: {N.fits(32n, p) == True{} : Bool}, h: {Nat.is_le(U32.to_nat(u), p) == True{} : Bool}) -> {U32.is_le(u, U.U(p)) == True{} : Bool}:
  %H.bits.eta(u) : {U32.is_le(_, U.U(p)) == True{} : Bool}
  %Equal.sym(U32, U.U(p), U32{N.from(32n, p)}, N.u32.from(p)) : {U32.is_le(U32{H.bits(u)}, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, H.bits(u), N.from(32n, p)), Nat.cmp(N.to(32n, H.bits(u)), N.to(32n, N.from(32n, p))), Q.cmp.to(32n, H.bits(u), N.from(32n, p))) : {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, N.from(32n, p)), p, N.fits.eq(32n, p, hp)) : {Nat.is_le(N.to(32n, H.bits(u)), _) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, H.bits(u)), U32.to_nat(u), to.bits(u)) : {Nat.is_le(_, p) == True{} : Bool}
  h

def not.zero(a: Nat, +n: Nat, +hn: {N.fits(32n, n) == True{} : Bool}, +ha: {N.fits(32n, a) == True{} : Bool}, +g: {N.fits(32n, Nat.add(a, n)) == False{} : Bool}) -> {U32.is_lt(0, U.U(a)) == True{} : Bool}:
  match a:
    case 0n:
      K.ft({U32.is_lt(0, U.U(0n)) == True{} : Bool}, Equal.trans(Bool, True{}, N.fits(32n, n), False{}, Equal.sym(Bool, N.fits(32n, n), True{}, hn), g))
    case 1n++x:
      Equal.trans(Bool, U32.is_lt(U.U(0n), U.U(1n+x)), Nat.is_lt(0n, 1n+x), True{}, lt.nat(0n, 1n+x, {==}, ha), {==})

# the bytes end at 2^32
def at_top(+k: Nat, +a: Nat, +n: Nat, +p: Nat, +hp: {N.fits(32n, p) == True{} : Bool}, +ha: {N.fits(32n, a) == True{} : Bool}, +hn: {N.fits(32n, n) == True{} : Bool}, +g: {N.fits(32n, Nat.add(a, n)) == False{} : Bool},
  hz: {Sd.Word.shl_by(32n, Nat.add(k, 16n), N.from(32n, 1n)) == Word.zero(32n) : Word(32n)}, hm: {U32.to_nat(65536) == Q.times2(k, 1n) : Nat}, r: K.P2({Nat.add(a, n) == Top(k) : Nat}, {Nat.is_le(Q.times2(k, 1n), p) == True{} : Bool})) ->
  {Ex.Wasm.fits.end(U32.is_lt(U.U(Nat.add(a, n)), U.U(a)), U.U(p), U.U(Nat.add(a, n))) == True{} : Bool}:
  (e, l) = r
  %Equal.sym(U32, U.U(Nat.add(a, n)), 0, Equal.trans(U32, U.U(Nat.add(a, n)), U.U(Top(k)), 0, Equal.cong(Nat, U32, x => U.U(x), Nat.add(a, n), Top(k), e), top.zero(k, hz))) :
    {Ex.Wasm.fits.end(U32.is_lt(_, U.U(a)), U.U(p), _) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(0, U.U(a)), True{}, not.zero(a, n, hn, ha, g)) : {Ex.Wasm.fits.end(_, U.U(p), 0) == True{} : Bool}
  le.nat(65536, p, hp, (%Equal.sym(Nat, U32.to_nat(65536), Q.times2(k, 1n), hm) : {Nat.is_le(_, p) == True{} : Bool}; l : {Nat.is_le(U32.to_nat(65536), p) == True{} : Bool}))

def fits.if(b: Bool, +k: Nat, +p: Nat, +a: Nat, +n: Nat, +hp: {N.fits(32n, p) == True{} : Bool}, +ha: {N.fits(32n, a) == True{} : Bool}, +hn: {N.fits(32n, n) == True{} : Bool}, +h: {Nat.is_le(Nat.add(a, n), Q.times2(16n, p)) == True{} : Bool},
  +g: {N.fits(Nat.add(k, 16n), Nat.add(a, n)) == b : Bool}, +g32: {N.fits(32n, Nat.add(a, n)) == b : Bool}, hz: {Sd.Word.shl_by(32n, Nat.add(k, 16n), N.from(32n, 1n)) == Word.zero(32n) : Word(32n)}, +hm: {U32.to_nat(65536) == Q.times2(k, 1n) : Nat},
  +hl: {Nat.is_le(p, Q.times2(k, 1n)) == True{} : Bool}) ->
  {Ex.Wasm.fits.end(U32.is_lt(U.U(Nat.add(a, n)), U.U(a)), U.U(p), U.U(Nat.add(a, n))) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(U.U(Nat.add(a, n)), U.U(a)), False{}, Equal.trans(Bool, U32.is_lt(U.U(Nat.add(a, n)), U.U(a)), Nat.is_lt(Nat.add(a, n), a), False{}, lt.nat(Nat.add(a, n), a, g32, ha), lt.no(Nat.add(a, n), a, K.le.add(a, n)))) :
        {Ex.Wasm.fits.end(_, U.U(p), U.U(Nat.add(a, n))) == True{} : Bool}
      below(Nat.add(a, n), p, hp, g32, h)
    case False{}:
      at_top(k, a, n, p, hp, ha, hn, g32, hz, hm, edge(k, Nat.add(a, n), p, hl, h, g))

def fits.of(+b: Bool, +k: Nat, +p: Nat, +a: Nat, +n: Nat, +hp: {N.fits(32n, p) == True{} : Bool}, +ha: {N.fits(32n, a) == True{} : Bool}, +hn: {N.fits(32n, n) == True{} : Bool}, +h: {Nat.is_le(Nat.add(a, n), Q.times2(16n, p)) == True{} : Bool},
  +g: {N.fits(Nat.add(k, 16n), Nat.add(a, n)) == b : Bool}, hw: {Nat.add(k, 16n) == 32n : Nat}, hz: {Sd.Word.shl_by(32n, Nat.add(k, 16n), N.from(32n, 1n)) == Word.zero(32n) : Word(32n)}, +hm: {U32.to_nat(65536) == Q.times2(k, 1n) : Nat},
  +hl: {Nat.is_le(p, Q.times2(k, 1n)) == True{} : Bool}) ->
  {Ex.Wasm.fits.end(U32.is_lt(U.U(Nat.add(a, n)), U.U(a)), U.U(p), U.U(Nat.add(a, n))) == True{} : Bool}:
  +g32 = Equal.trans(Bool, N.fits(32n, Nat.add(a, n)), N.fits(Nat.add(k, 16n), Nat.add(a, n)), b, Equal.cong(Nat, Bool, w => N.fits(w, Nat.add(a, n)), 32n, Nat.add(k, 16n), Equal.sym(Nat, Nat.add(k, 16n), 32n, hw)), g)
  fits.if(b, k, p, a, n, hp, ha, hn, h, g, g32, hz, hm, hl)

# as the host asks it, when the memory has p pages
def fits(+p: Nat, +a: Nat, +n: Nat, +hp: A.Few(p), +ha: {N.fits(32n, a) == True{} : Bool}, +hn: {N.fits(32n, n) == True{} : Bool}, +h: {Nat.is_le(Nat.add(a, n), Q.times2(16n, p)) == True{} : Bool}) ->
  {Ex.Wasm.fits(U.U(p), U.U(a), U.U(n)) == True{} : Bool}:
  %Equal.sym(U32, U32.add(U.U(a), U.U(n)), U.U(Nat.add(a, n)), U.add(a, n)) : {Ex.Wasm.fits.end(U32.is_lt(_, U.U(a)), U.U(p), _) == True{} : Bool}
  fits.of(N.fits(Nat.add(16n, 16n), Nat.add(a, n)), 16n, p, a, n, A.pages.fit(p, hp), ha, hn, h, {==}, {==}, {==}, A.most(), (%A.most() : {Nat.is_le(p, _) == True{} : Bool}; A.few.le(p, hp) : {Nat.is_le(p, Q.times2(16n, 1n)) == True{} : Bool}))

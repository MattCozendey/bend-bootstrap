# Facts about Wasm: the bytes of a memory
# =======================================
#
# The model's memory is a tree over the bits of an address, the lowest first.
# Mem.at(j, m) is the word of 64 bits of the index j in it, whose bytes are the
# 8 ones from the address 8j on. These facts say what is there after a store
# of a word or of a byte.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N

# The tree
# --------

def lo(m: Mm.Wasm.Bytes) -> Mm.Wasm.Bytes:
  match m:
    case Mm.Wasm.Bytes.node{a, _}:
      a
    case _:
      Mm.Wasm.Bytes.zero{}

def hi(m: Mm.Wasm.Bytes) -> Mm.Wasm.Bytes:
  match m:
    case Mm.Wasm.Bytes.node{_, b}:
      b
    case _:
      Mm.Wasm.Bytes.zero{}

def leaf(m: Mm.Wasm.Bytes) -> Word(8n):
  match m:
    case Mm.Wasm.Bytes.byte{b}:
      b
    case _:
      Word.zero(8n)

# the byte at the address w
def Tree.get(n: Nat, w: Word(n), m: Mm.Wasm.Bytes) -> Word(8n):
  match n w:
    case 0n WNil{}:
      leaf(m)
    case 1n+p WCon{False{}, t}:
      Tree.get(p, t, lo(m))
    case 1n+p WCon{True{}, t}:
      Tree.get(p, t, hi(m))

# m with the byte b at the address w
def Tree.set(n: Nat, w: Word(n), +m: Mm.Wasm.Bytes, b: Word(8n)) -> Mm.Wasm.Bytes:
  match n w:
    case 0n WNil{}:
      Mm.Wasm.Bytes.byte{b}
    case 1n+p WCon{False{}, t}:
      Mm.Wasm.Bytes.node{Tree.set(p, t, lo(m), b), hi(m)}
    case 1n+p WCon{True{}, t}:
      Mm.Wasm.Bytes.node{lo(m), Tree.set(p, t, hi(m), b)}

def get.zero(n: Nat, w: Word(n)) -> {Tree.get(n, w, Mm.Wasm.Bytes.zero{}) == Word.zero(8n) : Word(8n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      get.zero(p, t)
    case 1n+p WCon{True{}, t}:
      get.zero(p, t)

# the model's own get and set
def get.eq(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: Mm.Wasm.Bytes) -> {Mm.Wasm.Bytes.get.go(d, k, w, m) == Tree.get(d, Sd.Word.low(d, k, w), m) : Word(8n)}:
  match d:
    case 0n:
      match m:
        case Mm.Wasm.Bytes.zero{}:
          {==}
        case Mm.Wasm.Bytes.byte{_}:
          {==}
        case Mm.Wasm.Bytes.node{_, _}:
          {==}
    case 1n++p:
      match w m:
        case WCon{False{}, +t} Mm.Wasm.Bytes.zero{}:
          Equal.sym(Word(8n), Tree.get(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}), Word.zero(8n), get.zero(p, Sd.Word.low(p, k, t)))
        case WCon{True{}, +t} Mm.Wasm.Bytes.zero{}:
          Equal.sym(Word(8n), Tree.get(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}), Word.zero(8n), get.zero(p, Sd.Word.low(p, k, t)))
        case WCon{False{}, +t} Mm.Wasm.Bytes.byte{_}:
          Equal.sym(Word(8n), Tree.get(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}), Word.zero(8n), get.zero(p, Sd.Word.low(p, k, t)))
        case WCon{True{}, +t} Mm.Wasm.Bytes.byte{_}:
          Equal.sym(Word(8n), Tree.get(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}), Word.zero(8n), get.zero(p, Sd.Word.low(p, k, t)))
        case WCon{False{}, +t} Mm.Wasm.Bytes.node{a, _}:
          get.eq(p, k, t, a)
        case WCon{True{}, +t} Mm.Wasm.Bytes.node{_, b}:
          get.eq(p, k, t, b)

def node.eq(-a: Mm.Wasm.Bytes, -b: Mm.Wasm.Bytes, -c: Mm.Wasm.Bytes, h: {a == b : Mm.Wasm.Bytes}) -> {Mm.Wasm.Bytes.node{a, c} == Mm.Wasm.Bytes.node{b, c} : Mm.Wasm.Bytes}:
  Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{x, c}, a, b, h)

def node.eq.r(-a: Mm.Wasm.Bytes, -b: Mm.Wasm.Bytes, -c: Mm.Wasm.Bytes, h: {a == b : Mm.Wasm.Bytes}) -> {Mm.Wasm.Bytes.node{c, a} == Mm.Wasm.Bytes.node{c, b} : Mm.Wasm.Bytes}:
  Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{c, x}, a, b, h)

def set.eq(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: Mm.Wasm.Bytes, +b: Word(8n)) -> {Mm.Wasm.Bytes.set.go(d, k, w, m, b) == Tree.set(d, Sd.Word.low(d, k, w), m, b) : Mm.Wasm.Bytes}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      match w m:
        case WCon{False{}, +t} Mm.Wasm.Bytes.zero{}:
          node.eq(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Tree.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b), Mm.Wasm.Bytes.zero{}, set.eq(p, k, t, Mm.Wasm.Bytes.zero{}, b))
        case WCon{True{}, +t} Mm.Wasm.Bytes.zero{}:
          node.eq.r(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Tree.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b), Mm.Wasm.Bytes.zero{}, set.eq(p, k, t, Mm.Wasm.Bytes.zero{}, b))
        case WCon{False{}, +t} Mm.Wasm.Bytes.byte{_}:
          node.eq(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Tree.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b), Mm.Wasm.Bytes.zero{}, set.eq(p, k, t, Mm.Wasm.Bytes.zero{}, b))
        case WCon{True{}, +t} Mm.Wasm.Bytes.byte{_}:
          node.eq.r(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Tree.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b), Mm.Wasm.Bytes.zero{}, set.eq(p, k, t, Mm.Wasm.Bytes.zero{}, b))
        case WCon{False{}, +t} Mm.Wasm.Bytes.node{+a, +c}:
          node.eq(Mm.Wasm.Bytes.set.go(p, k, t, a, b), Tree.set(p, Sd.Word.low(p, k, t), a, b), c, set.eq(p, k, t, a, b))
        case WCon{True{}, +t} Mm.Wasm.Bytes.node{+a, +c}:
          node.eq.r(Mm.Wasm.Bytes.set.go(p, k, t, c, b), Tree.set(p, Sd.Word.low(p, k, t), c, b), a, set.eq(p, k, t, c, b))

# the byte that was set, and any other
def get.set(n: Nat, w: Word(n), +m: Mm.Wasm.Bytes, +b: Word(8n)) -> {Tree.get(n, w, Tree.set(n, w, m, b)) == b : Word(8n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      get.set(p, t, lo(m), b)
    case 1n+p WCon{True{}, t}:
      get.set(p, t, hi(m), b)

# w and v are two addresses
def Other(-n: Nat, -w: Word(n), -v: Word(n)) -> Data:
  {Cmp.is_eq(Word.cmp(n, w, v)) == False{} : Bool}

def other.next(x: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(x, x, c)) == False{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match x c:
    case _ LT{}:
      {==}
    case _ GT{}:
      {==}
    case False{} EQ{}:
      h
    case True{} EQ{}:
      h

def get.other(n: Nat, w: Word(n), v: Word(n), +m: Mm.Wasm.Bytes, +b: Word(8n), h: Other(n, w, v)) -> {Tree.get(n, v, Tree.set(n, w, m, b)) == Tree.get(n, v, m) : Word(8n)}:
  match n w v:
    case 0n WNil{} WNil{}:
      K.ft({Tree.get(0n, WNil{}, Tree.set(0n, WNil{}, m, b)) == Tree.get(0n, WNil{}, m) : Word(8n)}, h)
    case 1n+_ WCon{False{}, _} WCon{True{}, _}:
      {==}
    case 1n+_ WCon{True{}, _} WCon{False{}, _}:
      {==}
    case 1n++p WCon{False{}, +t} WCon{False{}, +u}:
      get.other(p, t, u, lo(m), b, other.next(False{}, Word.cmp(p, t, u), h))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u}:
      get.other(p, t, u, hi(m), b, other.next(True{}, Word.cmp(p, t, u), h))

# Reads and writes
# ----------------

# the k bytes from the address w on
def Tree.read(k: Nat, +w: Word(32n), +m: Mm.Wasm.Bytes) -> Word(Mm.Wasm.Bytes.bits(k)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Tree.get(32n, w, m), Tree.read(p, Word.inc(32n, w), m))

# m with the k bytes of v from the address w on
def Tree.write(k: Nat, +w: Word(32n), m: Mm.Wasm.Bytes, +v: Word(Mm.Wasm.Bytes.bits(k))) -> Mm.Wasm.Bytes:
  match k:
    case 0n:
      m
    case 1n++p:
      Tree.write(p, Word.inc(32n, w), Tree.set(32n, w, m, Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), v)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), v))

def read.eq(k: Nat, +a: Word(64n), +m: Mm.Wasm.Bytes) -> {Mm.Wasm.Bytes.read(k, False{}, m, a) == Tree.read(k, Sd.Word.low(32n, 32n, a), m) : Word(Mm.Wasm.Bytes.bits(k))}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %N.low.inc(32n, 32n, a) : {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Mm.Wasm.Bytes.get.go(32n, 32n, a, m), Mm.Wasm.Bytes.read(p, False{}, m, Word.inc(64n, a))) ==
        Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Tree.get(32n, Sd.Word.low(32n, 32n, a), m), Tree.read(p, _, m)) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      %get.eq(32n, 32n, a, m) : {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Mm.Wasm.Bytes.get.go(32n, 32n, a, m), Mm.Wasm.Bytes.read(p, False{}, m, Word.inc(64n, a))) ==
        Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), _, Tree.read(p, Sd.Word.low(32n, 32n, Word.inc(64n, a)), m)) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      Equal.cong(Word(Mm.Wasm.Bytes.bits(p)), Word(Mm.Wasm.Bytes.bits(1n+p)), x => Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Mm.Wasm.Bytes.get.go(32n, 32n, a, m), x),
        Mm.Wasm.Bytes.read(p, False{}, m, Word.inc(64n, a)), Tree.read(p, Sd.Word.low(32n, 32n, Word.inc(64n, a)), m), read.eq(p, Word.inc(64n, a), m))

def write.eq(k: Nat, +a: Word(64n), +m: Mm.Wasm.Bytes, v: Word(Mm.Wasm.Bytes.bits(k))) -> {Mm.Wasm.Bytes.write(k, False{}, a, m, v) == Tree.write(k, Sd.Word.low(32n, 32n, a), m, v) : Mm.Wasm.Bytes}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      match v:
        case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, +r}}}}}}}}:
          +b = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
          %N.low.inc(32n, 32n, a) : {Mm.Wasm.Bytes.write(p, False{}, Word.inc(64n, a), Mm.Wasm.Bytes.set.go(32n, 32n, a, m, b), r) == Tree.write(p, _, Tree.set(32n, Sd.Word.low(32n, 32n, a), m, b), r) : Mm.Wasm.Bytes}
          %set.eq(32n, 32n, a, m, b) : {Mm.Wasm.Bytes.write(p, False{}, Word.inc(64n, a), Mm.Wasm.Bytes.set.go(32n, 32n, a, m, b), r) == Tree.write(p, Sd.Word.low(32n, 32n, Word.inc(64n, a)), _, r) : Mm.Wasm.Bytes}
          write.eq(p, Word.inc(64n, a), Mm.Wasm.Bytes.set.go(32n, 32n, a, m, b), r)

# Facts about Wasm: the bytes of a memory
# =======================================
#
# The model's memory is a tree over the bits of an address, the lowest first.
# Mem.at(j, m) is the word of 64 bits of the index j in it, whose bytes are the
# 8 ones from the address 8j on. These facts say what is there after a store
# of a word or of a byte.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/bittree.bend as Bt
import ../../Model/shared/shared/memory.bend as Mm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/bittree.bend as BtP
import ../../../../Shared/proofs/nums.bend as Nu

# The tree
# --------

def lo(m: Mm.Wasm.Bytes()) -> Mm.Wasm.Bytes():
  match m:
    case Bt.BitTree.node{a, _}: a
    case _: Bt.BitTree.none{}

def hi(m: Mm.Wasm.Bytes()) -> Mm.Wasm.Bytes():
  match m:
    case Bt.BitTree.node{_, b}: b
    case _: Bt.BitTree.none{}

def leaf(m: Mm.Wasm.Bytes()) -> Word(8n):
  match m:
    case Bt.BitTree.leaf{b}: b
    case _: Word.zero(8n)

# the byte at the address w
def Tree.get(n: Nat, w: Word(n), m: Mm.Wasm.Bytes()) -> Word(8n):
  match n w:
    case 0n WNil{}: leaf(m)
    case 1n+p WCon{False{}, t}: Tree.get(p, t, lo(m))
    case 1n+p WCon{True{}, t}: Tree.get(p, t, hi(m))

# m with the byte b at the address w
def Tree.set(n: Nat, w: Word(n), +m: Mm.Wasm.Bytes(), b: Word(8n)) -> Mm.Wasm.Bytes():
  match n w:
    case 0n WNil{}: Bt.BitTree.leaf{b}
    case 1n+p WCon{False{}, t}: Bt.BitTree.node{Tree.set(p, t, lo(m), b), hi(m)}
    case 1n+p WCon{True{}, t}: Bt.BitTree.node{lo(m), Tree.set(p, t, hi(m), b)}

def get.zero(n: Nat, w: Word(n)) -> {Tree.get(n, w, Mm.Wasm.Bytes.zero()) == Word.zero(8n) : Word(8n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}: get.zero(p, t)
    case 1n+p WCon{True{}, t}: get.zero(p, t)

def node.eq(-a: Mm.Wasm.Bytes(), -b: Mm.Wasm.Bytes(), -c: Mm.Wasm.Bytes(), h: {a == b : Mm.Wasm.Bytes()}) -> {Bt.BitTree.node{a, c} == Bt.BitTree.node{b, c} : Mm.Wasm.Bytes()}:
  BtP.node.eq.l(Word(8n), a, b, c, h)

def node.eq.r(-a: Mm.Wasm.Bytes(), -b: Mm.Wasm.Bytes(), -c: Mm.Wasm.Bytes(), h: {a == b : Mm.Wasm.Bytes()}) -> {Bt.BitTree.node{c, a} == Bt.BitTree.node{c, b} : Mm.Wasm.Bytes()}:
  BtP.node.eq.r(Word(8n), a, b, c, h)

# the model's own get and set
def get.eq(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: Mm.Wasm.Bytes()) -> {Mm.Wasm.Bytes.get.go(d, k, w, m) == Tree.get(d, Sd.Word.low(d, k, w), m) : Word(8n)}:
  match d:
    case 0n:
      match m:
        case Bt.BitTree.none{}: {==}
        case Bt.BitTree.leaf{_}: {==}
        case Bt.BitTree.node{_, _}: {==}
    case 1n++p:
      match w m:
        case WCon{False{}, +t} Bt.BitTree.none{}: Equal.sym(Word(8n), Tree.get(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero()), Word.zero(8n), get.zero(p, Sd.Word.low(p, k, t)))
        case WCon{True{}, +t} Bt.BitTree.none{}: Equal.sym(Word(8n), Tree.get(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero()), Word.zero(8n), get.zero(p, Sd.Word.low(p, k, t)))
        case WCon{False{}, +t} Bt.BitTree.leaf{_}: Equal.sym(Word(8n), Tree.get(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero()), Word.zero(8n), get.zero(p, Sd.Word.low(p, k, t)))
        case WCon{True{}, +t} Bt.BitTree.leaf{_}: Equal.sym(Word(8n), Tree.get(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero()), Word.zero(8n), get.zero(p, Sd.Word.low(p, k, t)))
        case WCon{False{}, +t} Bt.BitTree.node{a, _}: get.eq(p, k, t, a)
        case WCon{True{}, +t} Bt.BitTree.node{_, b}: get.eq(p, k, t, b)

def set.eq(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: Mm.Wasm.Bytes(), +b: Word(8n)) -> {Mm.Wasm.Bytes.set.go(d, k, w, m, b) == Tree.set(d, Sd.Word.low(d, k, w), m, b) : Mm.Wasm.Bytes()}:
  match d:
    case 0n: {==}
    case 1n++p:
      match w m:
        case WCon{False{}, +t} Bt.BitTree.none{}: node.eq(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero(), b), Tree.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero(), b), Mm.Wasm.Bytes.zero(), set.eq(p, k, t, Mm.Wasm.Bytes.zero(), b))
        case WCon{True{}, +t} Bt.BitTree.none{}: node.eq.r(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero(), b), Tree.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero(), b), Mm.Wasm.Bytes.zero(), set.eq(p, k, t, Mm.Wasm.Bytes.zero(), b))
        case WCon{False{}, +t} Bt.BitTree.leaf{_}: node.eq(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero(), b), Tree.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero(), b), Mm.Wasm.Bytes.zero(), set.eq(p, k, t, Mm.Wasm.Bytes.zero(), b))
        case WCon{True{}, +t} Bt.BitTree.leaf{_}: node.eq.r(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero(), b), Tree.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero(), b), Mm.Wasm.Bytes.zero(), set.eq(p, k, t, Mm.Wasm.Bytes.zero(), b))
        case WCon{False{}, +t} Bt.BitTree.node{+a, +c}: node.eq(Mm.Wasm.Bytes.set.go(p, k, t, a, b), Tree.set(p, Sd.Word.low(p, k, t), a, b), c, set.eq(p, k, t, a, b))
        case WCon{True{}, +t} Bt.BitTree.node{+a, +c}: node.eq.r(Mm.Wasm.Bytes.set.go(p, k, t, c, b), Tree.set(p, Sd.Word.low(p, k, t), c, b), a, set.eq(p, k, t, c, b))

# the byte that was set, and any other
def get.set(n: Nat, w: Word(n), +m: Mm.Wasm.Bytes(), +b: Word(8n)) -> {Tree.get(n, w, Tree.set(n, w, m, b)) == b : Word(8n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}: get.set(p, t, lo(m), b)
    case 1n+p WCon{True{}, t}: get.set(p, t, hi(m), b)

# w and v are two addresses
def Other(-n: Nat, -w: Word(n), -v: Word(n)) -> Data:
  {Cmp.is_eq(Word.cmp(n, w, v)) == False{} : Bool}

def get.other(n: Nat, w: Word(n), v: Word(n), +m: Mm.Wasm.Bytes(), +b: Word(8n), h: Other(n, w, v)) -> {Tree.get(n, v, Tree.set(n, w, m, b)) == Tree.get(n, v, m) : Word(8n)}:
  match n w v:
    case 0n WNil{} WNil{}: K.ft({Tree.get(0n, WNil{}, Tree.set(0n, WNil{}, m, b)) == Tree.get(0n, WNil{}, m) : Word(8n)}, h)
    case 1n+_ WCon{False{}, _} WCon{True{}, _}: {==}
    case 1n+_ WCon{True{}, _} WCon{False{}, _}: {==}
    case 1n++p WCon{False{}, +t} WCon{False{}, +u}: get.other(p, t, u, lo(m), b, BtP.cmp.rest(False{}, Word.cmp(p, t, u), h))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u}: get.other(p, t, u, hi(m), b, BtP.cmp.rest(True{}, Word.cmp(p, t, u), h))

# Reads and writes
# ----------------

# the k bytes from the address w on
def Tree.read(k: Nat, +w: Word(Nu.n32()), +m: Mm.Wasm.Bytes()) -> Word(Mm.Wasm.Bytes.bits(k)):
  match k:
    case 0n: WNil{}
    case 1n+p: Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Tree.get(Nu.n32(), w, m), Tree.read(p, Word.inc(Nu.n32(), w), m))

# m with the k bytes of v from the address w on
def Tree.write(k: Nat, +w: Word(Nu.n32()), m: Mm.Wasm.Bytes(), +v: Word(Mm.Wasm.Bytes.bits(k))) -> Mm.Wasm.Bytes():
  match k:
    case 0n: m
    case 1n++p: Tree.write(p, Word.inc(Nu.n32(), w), Tree.set(Nu.n32(), w, m, Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), v)), Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), v))

def read.eq(k: Nat, +a: Word(Nu.n64()), +m: Mm.Wasm.Bytes()) -> {Mm.Wasm.Bytes.read(k, False{}, m, a) == Tree.read(k, Sd.Word.low(Nu.n32(), Nu.n32(), a), m) : Word(Mm.Wasm.Bytes.bits(k))}:
  match k:
    case 0n: {==}
    case 1n++p:
      %N.low.inc(Nu.n32(), Nu.n32(), a) : {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Mm.Wasm.Bytes.get.go(Nu.n32(), Nu.n32(), a, m), Mm.Wasm.Bytes.read(p, False{}, m, Word.inc(Nu.n64(), a))) ==
        Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Tree.get(Nu.n32(), Sd.Word.low(Nu.n32(), Nu.n32(), a), m), Tree.read(p, _, m)) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      %get.eq(Nu.n32(), Nu.n32(), a, m) : {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Mm.Wasm.Bytes.get.go(Nu.n32(), Nu.n32(), a, m), Mm.Wasm.Bytes.read(p, False{}, m, Word.inc(Nu.n64(), a))) ==
        Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), _, Tree.read(p, Sd.Word.low(Nu.n32(), Nu.n32(), Word.inc(Nu.n64(), a)), m)) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      Equal.cong(Word(Mm.Wasm.Bytes.bits(p)), Word(Mm.Wasm.Bytes.bits(1n+p)), x => Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Mm.Wasm.Bytes.get.go(Nu.n32(), Nu.n32(), a, m), x),
        Mm.Wasm.Bytes.read(p, False{}, m, Word.inc(Nu.n64(), a)), Tree.read(p, Sd.Word.low(Nu.n32(), Nu.n32(), Word.inc(Nu.n64(), a)), m), read.eq(p, Word.inc(Nu.n64(), a), m))

def write.eq(k: Nat, +a: Word(Nu.n64()), +m: Mm.Wasm.Bytes(), v: Word(Mm.Wasm.Bytes.bits(k))) -> {Mm.Wasm.Bytes.write(k, False{}, a, m, v) == Tree.write(k, Sd.Word.low(Nu.n32(), Nu.n32(), a), m, v) : Mm.Wasm.Bytes()}:
  match k:
    case 0n: {==}
    case 1n++p:
      match v:
        case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, +r}}}}}}}}:
          +b = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
          %N.low.inc(Nu.n32(), Nu.n32(), a) : {Mm.Wasm.Bytes.write(p, False{}, Word.inc(Nu.n64(), a), Mm.Wasm.Bytes.set.go(Nu.n32(), Nu.n32(), a, m, b), r) == Tree.write(p, _, Tree.set(Nu.n32(), Sd.Word.low(Nu.n32(), Nu.n32(), a), m, b), r) : Mm.Wasm.Bytes()}
          %set.eq(Nu.n32(), Nu.n32(), a, m, b) : {Mm.Wasm.Bytes.write(p, False{}, Word.inc(Nu.n64(), a), Mm.Wasm.Bytes.set.go(Nu.n32(), Nu.n32(), a, m, b), r) == Tree.write(p, Sd.Word.low(Nu.n32(), Nu.n32(), Word.inc(Nu.n64(), a)), _, r) : Mm.Wasm.Bytes()}
          write.eq(p, Word.inc(Nu.n64(), a), Mm.Wasm.Bytes.set.go(Nu.n32(), Nu.n32(), a, m, b), r)

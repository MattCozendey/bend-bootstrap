# Facts about Wasm: shifts of 64 bits
# ===================================
#
# A shift by 32 bits or more moves one half into the other.

import Base
import ../shared.bend as Sd
import ./half.bend as H

# By 32 bits: the words are taken apart into their bits
# -----------------------------------------------------

def shl32(h: U32, l: U32) -> {Sd.Word.shl_by(64n, 32n, H.W64(h, l)) == H.W64(l, 0) : Word(64n)}:
  match h l:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr32(h: U32, l: U32) -> {Sd.Word.shr_by(64n, 32n, H.W64(h, l)) == H.W64(0, h) : Word(64n)}:
  match h l:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# by one bit, of a word with one half
def shl1(l: U32) -> {Word.shl(64n, H.W64(l, 0)) == H.W64(U32.shl(l), 0) : Word(64n)}:
  match l:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr1(l: U32) -> {Word.shr(64n, H.W64(0, l)) == H.W64(0, U32.shr(l)) : Word(64n)}:
  match l:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# By any number of bits
# ---------------------

def shln.shl(k: Nat, +a: U32) -> {U32.shln(U32.shl(a), k) == U32.shln(a, 1n+k) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(U32, U32, x => U32.shl(x), U32.shln(U32.shl(a), p), U32.shl(U32.shln(a, p)), shln.shl(p, a))

def shrn.shr(k: Nat, +a: U32) -> {U32.shrn(U32.shr(a), k) == U32.shrn(a, 1n+k) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(U32, U32, x => U32.shr(x), U32.shrn(U32.shr(a), p), U32.shr(U32.shrn(a, p)), shrn.shr(p, a))

def shl.hi(k: Nat, +l: U32) -> {Sd.Word.shl_by(64n, k, H.W64(l, 0)) == H.W64(U32.shln(l, k), 0) : Word(64n)}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %shln.shl(p, l) : {Sd.Word.shl_by(64n, 1n+p, H.W64(l, 0)) == H.W64(_, 0) : Word(64n)}
      %Equal.sym(Word(64n), Word.shl(64n, H.W64(l, 0)), H.W64(U32.shl(l), 0), shl1(l)) : {Sd.Word.shl_by(64n, p, _) == H.W64(U32.shln(U32.shl(l), p), 0) : Word(64n)}
      shl.hi(p, U32.shl(l))

def shr.lo(k: Nat, +l: U32) -> {Sd.Word.shr_by(64n, k, H.W64(0, l)) == H.W64(0, U32.shrn(l, k)) : Word(64n)}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %shrn.shr(p, l) : {Sd.Word.shr_by(64n, 1n+p, H.W64(0, l)) == H.W64(0, _) : Word(64n)}
      %Equal.sym(Word(64n), Word.shr(64n, H.W64(0, l)), H.W64(0, U32.shr(l)), shr1(l)) : {Sd.Word.shr_by(64n, p, _) == H.W64(0, U32.shrn(U32.shr(l), p)) : Word(64n)}
      shr.lo(p, U32.shr(l))

def shl_by.add(k: Nat, +j: Nat, +w: Word(64n)) -> {Sd.Word.shl_by(64n, Nat.add(k, j), w) == Sd.Word.shl_by(64n, j, Sd.Word.shl_by(64n, k, w)) : Word(64n)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      shl_by.add(p, j, Word.shl(64n, w))

def shr_by.add(k: Nat, +j: Nat, +w: Word(64n)) -> {Sd.Word.shr_by(64n, Nat.add(k, j), w) == Sd.Word.shr_by(64n, j, Sd.Word.shr_by(64n, k, w)) : Word(64n)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      shr_by.add(p, j, Word.shr(64n, w))

# left by 32 bits and k more: the high half goes
def shl(+k: Nat, +h: U32, +l: U32) -> {Sd.Word.shl_by(64n, Nat.add(32n, k), H.W64(h, l)) == H.W64(U32.shln(l, k), 0) : Word(64n)}:
  Equal.trans(Word(64n), Sd.Word.shl_by(64n, Nat.add(32n, k), H.W64(h, l)), Sd.Word.shl_by(64n, k, Sd.Word.shl_by(64n, 32n, H.W64(h, l))), H.W64(U32.shln(l, k), 0),
    shl_by.add(32n, k, H.W64(h, l)),
    (%Equal.sym(Word(64n), Sd.Word.shl_by(64n, 32n, H.W64(h, l)), H.W64(l, 0), shl32(h, l)) : {Sd.Word.shl_by(64n, k, _) == H.W64(U32.shln(l, k), 0) : Word(64n)};
     shl.hi(k, l) : {Sd.Word.shl_by(64n, k, Sd.Word.shl_by(64n, 32n, H.W64(h, l))) == H.W64(U32.shln(l, k), 0) : Word(64n)}))

# right by 32 bits and k more: the low half goes
def shr(+k: Nat, +h: U32, +l: U32) -> {Sd.Word.shr_by(64n, Nat.add(32n, k), H.W64(h, l)) == H.W64(0, U32.shrn(h, k)) : Word(64n)}:
  Equal.trans(Word(64n), Sd.Word.shr_by(64n, Nat.add(32n, k), H.W64(h, l)), Sd.Word.shr_by(64n, k, Sd.Word.shr_by(64n, 32n, H.W64(h, l))), H.W64(0, U32.shrn(h, k)),
    shr_by.add(32n, k, H.W64(h, l)),
    (%Equal.sym(Word(64n), Sd.Word.shr_by(64n, 32n, H.W64(h, l)), H.W64(0, h), shr32(h, l)) : {Sd.Word.shr_by(64n, k, _) == H.W64(0, U32.shrn(h, k)) : Word(64n)};
     shr.lo(k, h) : {Sd.Word.shr_by(64n, k, Sd.Word.shr_by(64n, 32n, H.W64(h, l))) == H.W64(0, U32.shrn(h, k)) : Word(64n)}))

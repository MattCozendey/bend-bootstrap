# Shifts of 64-bit words
# ======================
#
# A shift by 32 bits or more moves one half into the other.

import Base
import ../shared.bend as Sd
import ./half.bend as H
import ./nums.bend as Nu

# By 32 bits: the words are taken apart into their bits
# -----------------------------------------------------

def shl32(h: U32, l: U32) -> {Sd.Word.shl_by(Nu.n64(), Nu.n32(), H.W64(h, l)) == H.W64(l, 0) : Word(Nu.n64())}:
  match h l:
    case U32{WCon{+h0, WCon{+h1, WCon{+h2, WCon{+h3, WCon{+h4, WCon{+h5, WCon{+h6, WCon{+h7, WCon{+h8, WCon{+h9, WCon{+h10, WCon{+h11, WCon{+h12, WCon{+h13, WCon{+h14, WCon{+h15, WCon{+h16, WCon{+h17, WCon{+h18, WCon{+h19, WCon{+h20, WCon{+h21, WCon{+h22, WCon{+h23, WCon{+h24, WCon{+h25, WCon{+h26, WCon{+h27, WCon{+h28, WCon{+h29, WCon{+h30, WCon{+h31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WCon{+l4, WCon{+l5, WCon{+l6, WCon{+l7, WCon{+l8, WCon{+l9, WCon{+l10, WCon{+l11, WCon{+l12, WCon{+l13, WCon{+l14, WCon{+l15, WCon{+l16, WCon{+l17, WCon{+l18, WCon{+l19, WCon{+l20, WCon{+l21, WCon{+l22, WCon{+l23, WCon{+l24, WCon{+l25, WCon{+l26, WCon{+l27, WCon{+l28, WCon{+l29, WCon{+l30, WCon{+l31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr32(h: U32, l: U32) -> {Sd.Word.shr_by(Nu.n64(), Nu.n32(), H.W64(h, l)) == H.W64(0, h) : Word(Nu.n64())}:
  match h l:
    case U32{WCon{+h0, WCon{+h1, WCon{+h2, WCon{+h3, WCon{+h4, WCon{+h5, WCon{+h6, WCon{+h7, WCon{+h8, WCon{+h9, WCon{+h10, WCon{+h11, WCon{+h12, WCon{+h13, WCon{+h14, WCon{+h15, WCon{+h16, WCon{+h17, WCon{+h18, WCon{+h19, WCon{+h20, WCon{+h21, WCon{+h22, WCon{+h23, WCon{+h24, WCon{+h25, WCon{+h26, WCon{+h27, WCon{+h28, WCon{+h29, WCon{+h30, WCon{+h31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WCon{+l4, WCon{+l5, WCon{+l6, WCon{+l7, WCon{+l8, WCon{+l9, WCon{+l10, WCon{+l11, WCon{+l12, WCon{+l13, WCon{+l14, WCon{+l15, WCon{+l16, WCon{+l17, WCon{+l18, WCon{+l19, WCon{+l20, WCon{+l21, WCon{+l22, WCon{+l23, WCon{+l24, WCon{+l25, WCon{+l26, WCon{+l27, WCon{+l28, WCon{+l29, WCon{+l30, WCon{+l31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# by one bit, of a word with one half
def shl1(l: U32) -> {Word.shl(Nu.n64(), H.W64(l, 0)) == H.W64(U32.shl(l), 0) : Word(Nu.n64())}:
  match l:
    case U32{WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WCon{+l4, WCon{+l5, WCon{+l6, WCon{+l7, WCon{+l8, WCon{+l9, WCon{+l10, WCon{+l11, WCon{+l12, WCon{+l13, WCon{+l14, WCon{+l15, WCon{+l16, WCon{+l17, WCon{+l18, WCon{+l19, WCon{+l20, WCon{+l21, WCon{+l22, WCon{+l23, WCon{+l24, WCon{+l25, WCon{+l26, WCon{+l27, WCon{+l28, WCon{+l29, WCon{+l30, WCon{+l31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr1(l: U32) -> {Word.shr(Nu.n64(), H.W64(0, l)) == H.W64(0, U32.shr(l)) : Word(Nu.n64())}:
  match l:
    case U32{WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WCon{+l4, WCon{+l5, WCon{+l6, WCon{+l7, WCon{+l8, WCon{+l9, WCon{+l10, WCon{+l11, WCon{+l12, WCon{+l13, WCon{+l14, WCon{+l15, WCon{+l16, WCon{+l17, WCon{+l18, WCon{+l19, WCon{+l20, WCon{+l21, WCon{+l22, WCon{+l23, WCon{+l24, WCon{+l25, WCon{+l26, WCon{+l27, WCon{+l28, WCon{+l29, WCon{+l30, WCon{+l31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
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

def shl.hi(k: Nat, +l: U32) -> {Sd.Word.shl_by(Nu.n64(), k, H.W64(l, 0)) == H.W64(U32.shln(l, k), 0) : Word(Nu.n64())}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %shln.shl(p, l) : {Sd.Word.shl_by(Nu.n64(), 1n+p, H.W64(l, 0)) == H.W64(_, 0) : Word(Nu.n64())}
      %Equal.sym(Word(Nu.n64()), Word.shl(Nu.n64(), H.W64(l, 0)), H.W64(U32.shl(l), 0), shl1(l)) : {Sd.Word.shl_by(Nu.n64(), p, _) == H.W64(U32.shln(U32.shl(l), p), 0) : Word(Nu.n64())}
      shl.hi(p, U32.shl(l))

def shr.lo(k: Nat, +l: U32) -> {Sd.Word.shr_by(Nu.n64(), k, H.W64(0, l)) == H.W64(0, U32.shrn(l, k)) : Word(Nu.n64())}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %shrn.shr(p, l) : {Sd.Word.shr_by(Nu.n64(), 1n+p, H.W64(0, l)) == H.W64(0, _) : Word(Nu.n64())}
      %Equal.sym(Word(Nu.n64()), Word.shr(Nu.n64(), H.W64(0, l)), H.W64(0, U32.shr(l)), shr1(l)) : {Sd.Word.shr_by(Nu.n64(), p, _) == H.W64(0, U32.shrn(U32.shr(l), p)) : Word(Nu.n64())}
      shr.lo(p, U32.shr(l))

def shl_by.add(k: Nat, +j: Nat, +w: Word(Nu.n64())) -> {Sd.Word.shl_by(Nu.n64(), Nat.add(k, j), w) == Sd.Word.shl_by(Nu.n64(), j, Sd.Word.shl_by(Nu.n64(), k, w)) : Word(Nu.n64())}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      shl_by.add(p, j, Word.shl(Nu.n64(), w))

def shr_by.add(k: Nat, +j: Nat, +w: Word(Nu.n64())) -> {Sd.Word.shr_by(Nu.n64(), Nat.add(k, j), w) == Sd.Word.shr_by(Nu.n64(), j, Sd.Word.shr_by(Nu.n64(), k, w)) : Word(Nu.n64())}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      shr_by.add(p, j, Word.shr(Nu.n64(), w))

# left by 32 bits and k more: the high half goes
def shl(+k: Nat, +h: U32, +l: U32) -> {Sd.Word.shl_by(Nu.n64(), Nat.add(Nu.n32(), k), H.W64(h, l)) == H.W64(U32.shln(l, k), 0) : Word(Nu.n64())}:
  %Equal.sym(Word(Nu.n64()), Sd.Word.shl_by(Nu.n64(), Nat.add(Nu.n32(), k), H.W64(h, l)), Sd.Word.shl_by(Nu.n64(), k, Sd.Word.shl_by(Nu.n64(), Nu.n32(), H.W64(h, l))), shl_by.add(Nu.n32(), k, H.W64(h, l))) : {_ == H.W64(U32.shln(l, k), 0) : Word(Nu.n64())}
  %Equal.sym(Word(Nu.n64()), Sd.Word.shl_by(Nu.n64(), Nu.n32(), H.W64(h, l)), H.W64(l, 0), shl32(h, l)) : {Sd.Word.shl_by(Nu.n64(), k, _) == H.W64(U32.shln(l, k), 0) : Word(Nu.n64())}
  shl.hi(k, l)

# right by 32 bits and k more: the low half goes
def shr(+k: Nat, +h: U32, +l: U32) -> {Sd.Word.shr_by(Nu.n64(), Nat.add(Nu.n32(), k), H.W64(h, l)) == H.W64(0, U32.shrn(h, k)) : Word(Nu.n64())}:
  %Equal.sym(Word(Nu.n64()), Sd.Word.shr_by(Nu.n64(), Nat.add(Nu.n32(), k), H.W64(h, l)), Sd.Word.shr_by(Nu.n64(), k, Sd.Word.shr_by(Nu.n64(), Nu.n32(), H.W64(h, l))), shr_by.add(Nu.n32(), k, H.W64(h, l))) : {_ == H.W64(0, U32.shrn(h, k)) : Word(Nu.n64())}
  %Equal.sym(Word(Nu.n64()), Sd.Word.shr_by(Nu.n64(), Nu.n32(), H.W64(h, l)), H.W64(0, h), shr32(h, l)) : {Sd.Word.shr_by(Nu.n64(), k, _) == H.W64(0, U32.shrn(h, k)) : Word(Nu.n64())}
  shr.lo(k, h)

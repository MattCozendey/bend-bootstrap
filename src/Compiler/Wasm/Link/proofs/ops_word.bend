# Link: operations on Words and sizes
# ===================================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ./tag.bend as Tg
import ./good.bend as Go

# A Bool and a Word
# -----------------

# The U32 of a Word
# -----------------

# The size of a cell
# ------------------

def some(c: Nat, h: K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool})) -> {U32.is_zero(U32.from_nat(c)) == False{} : Bool}:
  match c:
    case 0n:
      (h1, _) = h
      K.ff({U32.is_zero(U32.from_nat(0n)) == False{} : Bool}, h1)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n++j:
      (_, h2) = h
      K.lt.zero({U32.is_zero(U32.from_nat(16n+j)) == False{} : Bool}, j, h2)

def hdr.bits(a: Word(18n)) -> {U32.shrn(U32.shln(U32.or(15, U32.shln(U32{W.cat(18n, 14n, a, Word.zero(14n))}, 6n)), 7n), 13n) == U32{W.cat(18n, 14n, a, Word.zero(14n))} : U32}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}:
      {==}

# the first word of a cell counts its words
def hdr.size(+c: Nat, +h: {N.fits(18n, c) == True{} : Bool}) -> {U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n) == U32.from_nat(c) : U32}:
  %Equal.sym(U32, Em.Hi(Em.Kind.hdr(c), 0), U32.shln(Em.Kind.hdr(c), 7n), H.u32.or.zero(U32.shln(Em.Kind.hdr(c), 7n))) : {U32.shrn(_, 13n) == U32.from_nat(c) : U32}
  %Equal.sym(U32, U32.from_nat(c), U32{N.from(32n, c)}, N.u32.from(c)) : {U32.shrn(U32.shln(U32.or(15, U32.shln(_, 6n)), 7n), 13n) == _ : U32}
  %N.pad(c, 18n, 14n, h) : {U32.shrn(U32.shln(U32.or(15, U32.shln(U32{_}, 6n)), 7n), 13n) == U32{_} : U32}
  %Equal.sym(Word(32n), Sd.Word.pad(18n, 14n, N.from(18n, c)), W.cat(18n, 14n, N.from(18n, c), Word.zero(14n)), W.pad.cat(18n, 14n, N.from(18n, c))) : {U32.shrn(U32.shln(U32.or(15, U32.shln(U32{_}, 6n)), 7n), 13n) == U32{_} : U32}
  hdr.bits(N.from(18n, c))

# the flags of cells with two words, and of cells whose first word counts them
def two(q: Bk.Quan, d: Bool, u: Bool) -> {U32.and(Em.Hi(Em.Kind.pair(q), Tg.Owned(u, Em.Wd.ptr.flags(d, 2n))), 15) == U32.from_nat(2n) : U32}:
  match q d u:
    case Bk.Quan.Q0{} True{} True{}:
      {==}
    case Bk.Quan.Q0{} True{} False{}:
      {==}
    case Bk.Quan.Q0{} False{} True{}:
      {==}
    case Bk.Quan.Q0{} False{} False{}:
      {==}
    case Bk.Quan.Q1{} True{} True{}:
      {==}
    case Bk.Quan.Q1{} True{} False{}:
      {==}
    case Bk.Quan.Q1{} False{} True{}:
      {==}
    case Bk.Quan.Q1{} False{} False{}:
      {==}
    case Bk.Quan.Q2{} True{} True{}:
      {==}
    case Bk.Quan.Q2{} True{} False{}:
      {==}
    case Bk.Quan.Q2{} False{} True{}:
      {==}
    case Bk.Quan.Q2{} False{} False{}:
      {==}

def list(d: Bool, u: Bool) -> {U32.and(Em.Hi(9, Tg.Owned(u, Em.Wd.ptr.flags(d, 2n))), 15) == U32.from_nat(2n) : U32}:
  match d u:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def none.fun(d: Bool, u: Bool) -> {U32.and(Em.Hi(10, Tg.Owned(u, Em.Wd.ptr.flags(d, 0n))), 15) == 0 : U32}:
  match d u:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def none.exp(d: Bool, u: Bool) -> {U32.and(Em.Hi(11, Tg.Owned(u, Em.Wd.ptr.flags(d, 0n))), 15) == 0 : U32}:
  match d u:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def none.frame(d: Bool, u: Bool) -> {U32.and(Em.Hi(12, Tg.Owned(u, Em.Wd.ptr.flags(d, 0n))), 15) == 0 : U32}:
  match d u:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

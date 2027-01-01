import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/word.bend as W
import ../../../shared/word.bend as Wo
import ../../../shared/proofs/word.bend as Wp
import ../group.bend as Gb

# The header of a frame has the form that gets the flags
# ======================================================
#
# ../group.bend puts the flags into a constant whose high half looks like a header (High.is_frame). LEMMA frame: that of a cell of m words does, when m is not 0 and below 2^18.

# the first 13 bits are 1 on the left, and those of 1920 on the right: the bits behind them say which one is less
def Over(c: Cmp) -> Cmp:
  Word.cmp.fin(True{}, False{}, Word.cmp.fin(True{}, False{}, Word.cmp.fin(True{}, False{}, Word.cmp.fin(True{}, False{}, Word.cmp.fin(True{}, False{}, Word.cmp.fin(True{}, False{}, Word.cmp.fin(True{}, False{},
    Word.cmp.fin(True{}, True{}, Word.cmp.fin(True{}, True{}, Word.cmp.fin(True{}, True{}, Word.cmp.fin(True{}, True{}, Word.cmp.fin(True{}, False{}, Word.cmp.fin(True{}, False{}, c)))))))))))))

def over(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_lt(Over(c)) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.ft({Cmp.is_lt(Over(EQ{})) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, h))
    case GT{}:
      K.ft({Cmp.is_lt(Over(GT{})) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, h))

def Pad(+w: Word(Nu.n18())) -> U32:
  U32{W.cat(Nu.n18(), 14n, w, Word.zero(14n))}

def and.w(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.and(p, t, Word.zero(p)), Word.zero(p), and.w(p, t))
    case 1n+(+p) WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.and(p, t, Word.zero(p)), Word.zero(p), and.w(p, t))

# the 13 bits of 1920, and others behind them
def Low(+w: Word(19n)) -> U32:
  U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, w}}}}}}}}}}}}}}

def frame.w(w: Word(Nu.n18()), h: {U32.is_lt(0, Pad(w)) == True{} : Bool}) -> {Gb.High.is_frame(U32.shln(U32.or(15, U32.shln(Pad(w), 6n)), 7n)) == True{} : Bool}:
  match w:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WNil{}}}}}}}}}}}}}}}}}}}:
      +t : Word(19n) = WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}
      K.and.i(U32.is_eq(U32.and(Low(t), 8191), 1920), U32.is_lt(8191, Low(t)), (%Equal.sym(Word(19n), Word.and(19n, t, Word.zero(19n)), Word.zero(19n), and.w(19n, t)) : {U32.is_eq(Low(_), 1920) == True{} : Bool}; {==}), over(Word.cmp(19n, Word.zero(19n), t), h))

def or.w(n: Nat, w: Word(n)) -> {Word.or(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{True{}, v}, Word.or(p, t, Word.zero(p)), t, or.w(p, t))
    case 1n+(+p) WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.or(p, t, Word.zero(p)), t, or.w(p, t))

def or.zero(x: U32) -> {U32.or(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, w, Word.zero(32n)), w, or.w(32n, w))

# LEMMA
def frame(+m: Nat, +hm: {N.fits(Nu.n18(), m) == True{} : Bool}, +lt: {U32.is_lt(0, U.U(m)) == True{} : Bool}) -> {Gb.High.is_frame(Wo.High.hdr(m)) == True{} : Bool}:
  +e = {Equal.trans(U32, U.U(m), U32{N.from(Nu.n32(), m)}, Pad(N.from(Nu.n18(), m)), N.u32.from(m), Equal.cong(Word(Nu.n32()), U32, v => U32{v}, N.from(Nu.n32(), m), W.cat(Nu.n18(), 14n, N.from(Nu.n18(), m), Word.zero(14n)), Wp.from.pad(Nu.n18(), 14n, m, hm))) : {U.U(m) == Pad(N.from(Nu.n18(), m)) : U32}}
  %Equal.sym(U32, U32.or(U32.shln(Wo.Kind.hdr(m), 7n), 0), U32.shln(Wo.Kind.hdr(m), 7n), or.zero(U32.shln(Wo.Kind.hdr(m), 7n))) : {Gb.High.is_frame(_) == True{} : Bool}
  %Equal.sym(U32, U.U(m), Pad(N.from(Nu.n18(), m)), e) : {Gb.High.is_frame(U32.shln(U32.or(15, U32.shln(_, 6n)), 7n)) == True{} : Bool}
  frame.w(N.from(Nu.n18(), m), (%e : {U32.is_lt(0, _) == True{} : Bool}; lt))

# Link: tests of two values that are numbers
# ==========================================
#
# Two Nats, two U32s or two Words of one size have the same high half, and their low halves
# are the numbers.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ./nums.bend as Nu
import ./rel.bend as Re
import ./kinds.bend as Kd
import ./compare.bend as Cm
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By

# Low halves
# ----------

def low.cmp(+c: Nat, +x: Word(c), +j: Nat, +y: Word(j), +h: {Nat.is_le(c, 32n) == True{} : Bool}, +g: {Nat.is_le(j, 32n) == True{} : Bool}) -> {U32.cmp(U32{Sd.Word.resize(c, 32n, x)}, U32{Sd.Word.resize(j, 32n, y)}) == Nat.cmp(Word.to_nat(c, x), Word.to_nat(j, y)) : Cmp}:
  %Equal.sym(Cmp, Word.cmp(32n, Sd.Word.resize(c, 32n, x), Sd.Word.resize(j, 32n, y)), Nat.cmp(N.to(32n, Sd.Word.resize(c, 32n, x)), N.to(32n, Sd.Word.resize(j, 32n, y))), Q.cmp.to(32n, Sd.Word.resize(c, 32n, x), Sd.Word.resize(j, 32n, y))) : {_ == Nat.cmp(Word.to_nat(c, x), Word.to_nat(j, y)) : Cmp}
  %Equal.sym(Nat, N.to(32n, Sd.Word.resize(c, 32n, x)), N.to(c, x), Q.resize(c, 32n, x, h)) : {Nat.cmp(_, N.to(32n, Sd.Word.resize(j, 32n, y))) == Nat.cmp(Word.to_nat(c, x), Word.to_nat(j, y)) : Cmp}
  %Equal.sym(Nat, N.to(32n, Sd.Word.resize(j, 32n, y)), N.to(j, y), Q.resize(j, 32n, y, g)) : {Nat.cmp(N.to(c, x), _) == Nat.cmp(Word.to_nat(c, x), Word.to_nat(j, y)) : Cmp}
  {==}

def Hw(c: Nat) -> U32:
  Em.Hi(Em.Kind.word(c), 16)

def same.lt(+h: U32, -l: U32, -r: U32) -> {U321.Lt(h, l, h, r) == U32.is_lt(l, r) : Bool}:
  %Equal.sym(Bool, U32.is_eq(h, h), True{}, Q.eq.same(h)) : {Bool.or(U32.is_lt(h, h), Bool.and(_, U32.is_lt(l, r))) == U32.is_lt(l, r) : Bool}
  %Equal.sym(Bool, U32.is_lt(h, h), False{}, {\{U32: +x => (%Equal.sym(Cmp, Word.cmp(32n, x, x), EQ{}, W.cmp.same(32n, x)) : {Cmp.is_lt(_) == False{} : Bool}; {==}); \{}} : @h2: U32 -> {U32.is_lt(h2, h2) == False{} : Bool}}(h)) : {Bool.or(_, U32.is_lt(l, r)) == U32.is_lt(l, r) : Bool}
  {==}

# two numbers of one kind are the same
def eq(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.odd{_}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.lab{_}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nat{+c}:
      match y:
        case Nt.Wd.ptr{_, _, _, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.odd{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.lab{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.rfl{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.opq{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.nil{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.nat{+c2}:
          (kx, px) = rx
          (h1, l1) = px
          (ky, py) = ry
          (h2, l2) = py
          %Equal.sym(U32, hx, Re.Hi(n, Nt.Wd.nat{c}), h1) : {Bool.and(U32.is_eq(_, hy), U32.is_eq(lx, ly)) == b : Bool}
          %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.nat{c}), l1) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nat{c}), hy), U32.is_eq(_, ly)) == b : Bool}
          %Equal.sym(U32, hy, Re.Hi(n, y), h2) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nat{c}), _), U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), ly)) == b : Bool}
          %Equal.sym(U32, ly, Re.Lw(n, y), l2) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nat{c}), Re.Hi(n, y)), U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), _)) == b : Bool}
          Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nat{c}), Re.Hi(n, y)), U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), Re.Lw(n, y))), Nat.is_eq(c, c2), b, Equal.cong(Cmp, Bool, q => Cmp.is_eq(q), U32.cmp(U.U(c), U.U(c2)), Nat.cmp(c, c2), U.cmp(c, c2, Cm.nat.fits(c, n, kx), Cm.nat.fits(c2, n, ky))), K.some.inj(Bool, Nat.is_eq(c, c2), b, e))
        case Nt.Wd.word{_, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.u32{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.fun{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.exp{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.none{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.hdr{_, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.fwd{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.adr{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.num{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.raw{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.word{+c, +x0}:
      match y:
        case Nt.Wd.ptr{_, _, _, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.odd{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.lab{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.rfl{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.opq{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.nil{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.nat{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.word{+c22, +x1}:
          (kx2, px2) = rx
          (h12, l12) = px2
          (ky2, py2) = ry
          (h22, l22) = py2
          %Equal.sym(U32, hx, Re.Hi(n, Nt.Wd.word{c, x0}), h12) : {Bool.and(U32.is_eq(_, hy), U32.is_eq(lx, ly)) == b : Bool}
          %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.word{c, x0}), l12) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.word{c, x0}), hy), U32.is_eq(_, ly)) == b : Bool}
          %Equal.sym(U32, hy, Re.Hi(n, y), h22) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.word{c, x0}), _), U32.is_eq(Re.Lw(n, Nt.Wd.word{c, x0}), ly)) == b : Bool}
          %Equal.sym(U32, ly, Re.Lw(n, y), l22) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.word{c, x0}), Re.Hi(n, y)), U32.is_eq(Re.Lw(n, Nt.Wd.word{c, x0}), _)) == b : Bool}
          By.bool.of(Nat.is_eq(c, c22), s => @e2: {Nt.Rel.word(s, Nt.Rel.eq{}, Word.to_nat(c, x0), Word.to_nat(c22, x1)) == Some{b} : Maybe<&2, Bool>} -> {Bool.and(U32.is_eq(Hw(c), Hw(c22)), U32.is_eq(U32{Sd.Word.resize(c, 32n, x0)}, U32{Sd.Word.resize(c22, 32n, x1)})) == b : Bool}, +es => e2 => (%Equal.sym(Bool, U32.is_eq(Hw(c), Hw(c22)), True{}, (%K.eq.nat(c, c22, es) : {U32.is_eq(Hw(c), Hw(_)) == True{} : Bool}; Q.eq.same(Hw(c)))) : {Bool.and(_, U32.is_eq(U32{Sd.Word.resize(c, 32n, x0)}, U32{Sd.Word.resize(c22, 32n, x1)})) == b : Bool}; %Equal.sym(Cmp, U32.cmp(U32{Sd.Word.resize(c, 32n, x0)}, U32{Sd.Word.resize(c22, 32n, x1)}), Nat.cmp(Word.to_nat(c, x0), Word.to_nat(c22, x1)), low.cmp(c, x0, c22, x1, Kd.size(n, c, x0, kx2), Kd.size(n, c22, x1, ky2))) : {Cmp.is_eq(_) == b : Bool}; K.some.inj(Bool, Nat.is_eq(Word.to_nat(c, x0), Word.to_nat(c22, x1)), b, e2)), +es => e2 => K.none.some(Bool, {Bool.and(U32.is_eq(Hw(c), Hw(c22)), U32.is_eq(U32{Sd.Word.resize(c, 32n, x0)}, U32{Sd.Word.resize(c22, 32n, x1)})) == b : Bool}, b, e2))(e)
        case Nt.Wd.u32{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.fun{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.exp{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.none{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.hdr{_, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.fwd{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.adr{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.num{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.raw{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      match y:
        case Nt.Wd.ptr{_, _, _, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.odd{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.lab{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.rfl{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.opq{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.nil{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.nat{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.u32{+x12}:
          (kx3, px3) = rx
          (h13, l13) = px3
          (ky3, py3) = ry
          (h23, l23) = py3
          %Equal.sym(U32, hx, Re.Hi(n, Nt.Wd.u32{x0}), h13) : {Bool.and(U32.is_eq(_, hy), U32.is_eq(lx, ly)) == b : Bool}
          %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.u32{x0}), l13) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.u32{x0}), hy), U32.is_eq(_, ly)) == b : Bool}
          %Equal.sym(U32, hy, Re.Hi(n, y), h23) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.u32{x0}), _), U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), ly)) == b : Bool}
          %Equal.sym(U32, ly, Re.Lw(n, y), l23) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.u32{x0}), Re.Hi(n, y)), U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), _)) == b : Bool}
          K.some.inj(Bool, U32.is_eq(U32{x0}, U32{x12}), b, e)
        case Nt.Wd.fun{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.exp{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.none{}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.hdr{_, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.fwd{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.adr{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.num{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.raw{_}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fun{_}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.exp{_}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)

# of two numbers of one kind, the first one is less
def lt(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.odd{_}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.lab{_}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.nat{+c}:
      match y:
        case Nt.Wd.ptr{_, _, _, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.odd{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.lab{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.rfl{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.opq{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.nil{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.nat{+c2}:
          (kx, px) = rx
          (h1, l1) = px
          (ky, py) = ry
          (h2, l2) = py
          %Equal.sym(U32, hx, Re.Hi(n, Nt.Wd.nat{c}), h1) : {U321.Lt(_, lx, hy, ly) == b : Bool}
          %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.nat{c}), l1) : {U321.Lt(Re.Hi(n, Nt.Wd.nat{c}), _, hy, ly) == b : Bool}
          %Equal.sym(U32, hy, Re.Hi(n, y), h2) : {U321.Lt(Re.Hi(n, Nt.Wd.nat{c}), Re.Lw(n, Nt.Wd.nat{c}), _, ly) == b : Bool}
          %Equal.sym(U32, ly, Re.Lw(n, y), l2) : {U321.Lt(Re.Hi(n, Nt.Wd.nat{c}), Re.Lw(n, Nt.Wd.nat{c}), Re.Hi(n, y), _) == b : Bool}
          Equal.trans(Bool, U321.Lt(Re.Hi(n, Nt.Wd.nat{c}), Re.Lw(n, Nt.Wd.nat{c}), Re.Hi(n, y), Re.Lw(n, y)), Nat.is_lt(c, c2), b, Equal.cong(Cmp, Bool, q => Cmp.is_lt(q), U32.cmp(U.U(c), U.U(c2)), Nat.cmp(c, c2), U.cmp(c, c2, Cm.nat.fits(c, n, kx), Cm.nat.fits(c2, n, ky))), K.some.inj(Bool, Nat.is_lt(c, c2), b, e))
        case Nt.Wd.word{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.u32{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.fun{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.exp{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.none{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.hdr{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.fwd{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.adr{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.num{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.raw{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.word{+c, +x0}:
      match y:
        case Nt.Wd.ptr{_, _, _, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.odd{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.lab{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.rfl{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.opq{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.nil{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.nat{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.word{+c22, +x1}:
          (kx2, px2) = rx
          (h12, l12) = px2
          (ky2, py2) = ry
          (h22, l22) = py2
          %Equal.sym(U32, hx, Re.Hi(n, Nt.Wd.word{c, x0}), h12) : {U321.Lt(_, lx, hy, ly) == b : Bool}
          %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.word{c, x0}), l12) : {U321.Lt(Re.Hi(n, Nt.Wd.word{c, x0}), _, hy, ly) == b : Bool}
          %Equal.sym(U32, hy, Re.Hi(n, y), h22) : {U321.Lt(Re.Hi(n, Nt.Wd.word{c, x0}), Re.Lw(n, Nt.Wd.word{c, x0}), _, ly) == b : Bool}
          %Equal.sym(U32, ly, Re.Lw(n, y), l22) : {U321.Lt(Re.Hi(n, Nt.Wd.word{c, x0}), Re.Lw(n, Nt.Wd.word{c, x0}), Re.Hi(n, y), _) == b : Bool}
          By.bool.of(Nat.is_eq(c, c22), s => @e2: {Nt.Rel.word(s, Nt.Rel.lt{}, Word.to_nat(c, x0), Word.to_nat(c22, x1)) == Some{b} : Maybe<&2, Bool>} -> {U321.Lt(Hw(c), U32{Sd.Word.resize(c, 32n, x0)}, Hw(c22), U32{Sd.Word.resize(c22, 32n, x1)}) == b : Bool}, +es => e2 => (%K.eq.nat(c, c22, es) : {U321.Lt(Hw(c), U32{Sd.Word.resize(c, 32n, x0)}, Hw(_), U32{Sd.Word.resize(c22, 32n, x1)}) == b : Bool}; %Equal.sym(Bool, U321.Lt(Hw(c), U32{Sd.Word.resize(c, 32n, x0)}, Hw(c), U32{Sd.Word.resize(c22, 32n, x1)}), U32.is_lt(U32{Sd.Word.resize(c, 32n, x0)}, U32{Sd.Word.resize(c22, 32n, x1)}), same.lt(Hw(c), U32{Sd.Word.resize(c, 32n, x0)}, U32{Sd.Word.resize(c22, 32n, x1)})) : {_ == b : Bool}; %Equal.sym(Cmp, U32.cmp(U32{Sd.Word.resize(c, 32n, x0)}, U32{Sd.Word.resize(c22, 32n, x1)}), Nat.cmp(Word.to_nat(c, x0), Word.to_nat(c22, x1)), low.cmp(c, x0, c22, x1, Kd.size(n, c, x0, kx2), Kd.size(n, c22, x1, ky2))) : {Cmp.is_lt(_) == b : Bool}; K.some.inj(Bool, Nat.is_lt(Word.to_nat(c, x0), Word.to_nat(c22, x1)), b, e2)), +es => e2 => K.none.some(Bool, {U321.Lt(Hw(c), U32{Sd.Word.resize(c, 32n, x0)}, Hw(c22), U32{Sd.Word.resize(c22, 32n, x1)}) == b : Bool}, b, e2))(e)
        case Nt.Wd.u32{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.fun{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.exp{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.none{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.hdr{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.fwd{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.adr{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.num{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.raw{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      match y:
        case Nt.Wd.ptr{_, _, _, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.odd{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.lab{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.rfl{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.opq{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.nil{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.nat{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.u32{+x12}:
          (kx3, px3) = rx
          (h13, l13) = px3
          (ky3, py3) = ry
          (h23, l23) = py3
          %Equal.sym(U32, hx, Re.Hi(n, Nt.Wd.u32{x0}), h13) : {U321.Lt(_, lx, hy, ly) == b : Bool}
          %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.u32{x0}), l13) : {U321.Lt(Re.Hi(n, Nt.Wd.u32{x0}), _, hy, ly) == b : Bool}
          %Equal.sym(U32, hy, Re.Hi(n, y), h23) : {U321.Lt(Re.Hi(n, Nt.Wd.u32{x0}), Re.Lw(n, Nt.Wd.u32{x0}), _, ly) == b : Bool}
          %Equal.sym(U32, ly, Re.Lw(n, y), l23) : {U321.Lt(Re.Hi(n, Nt.Wd.u32{x0}), Re.Lw(n, Nt.Wd.u32{x0}), Re.Hi(n, y), _) == b : Bool}
          K.some.inj(Bool, U32.is_lt(U32{x0}, U32{x12}), b, e)
        case Nt.Wd.fun{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.exp{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.none{}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.hdr{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.fwd{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.adr{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.num{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.raw{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.fun{_}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.exp{_}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)

# the first bit of a Word is set
def bit(x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, -y: Nt.Wd, -b: Bool, rx: Re.Is(n, x, hx, lx), e: {Nt.Test.run(Nt.Test.rel{Nt.Rel.bit{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.odd{_}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.lab{_}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      (kx, px) = rx
      (_, l1) = px
      %Equal.sym(U32, H.lo(H.W64(hx, lx)), lx, H.lo.of(hx, lx)) : {U321.Bit(_) == b : Bool}
      %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.word{1n+c, WCon{b0, x0}}), l1) : {U321.Bit(_) == b : Bool}
      K.some.inj(Bool, b0, b, e)
    case Nt.Wd.u32{_}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.fun{_}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.exp{_}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)

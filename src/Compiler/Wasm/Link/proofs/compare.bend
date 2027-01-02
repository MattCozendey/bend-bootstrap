# Link: tests of numbers and of two words
# =======================================
#
# Two addresses, two numbers or two labels: the test compares the whole words.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/fixed.bend as Fx
import ../../../../Shared/proofs/limits.bend as Lm
import ../../shared/proofs/host.bend as Ho
import ../../../../Shared/proofs/eight.bend as Ei
import ./table.bend as Tb
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./kinds.bend as Kd
import ./equal.bend as Eq
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as Spl
import ./terms.bend as Te

# A Nat that is not the largest one
# ---------------------------------


def is_lt.of2(n: Nu.Nums, w: Nt.Wd) -> Bool:
  U32.is_lt(Re.Lw(n, w), 4294967295)

def and.Lw(+n: Nu.Nums, +w: Nt.Wd) -> Bool:
  Bool.and(U32.is_eq(U32.sub(Re.Hi(n, w), 2064), 0), U32.is_lt(Re.Lw(n, w), 4294967295))

def small.no(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), t: K.Yes(Lk.Wd.is_tagged(x)), -c: Bool, k: K.No(Lk.is_eq.of4(n, x))) -> K.No(Bool.and(U32.is_eq(U32.sub(Re.Hi(n, x), 2064), 0), c)):
  %Equal.sym(Bool, U32.is_eq(U32.sub(Re.Hi(n, x), 2064), 0), False{}, Q.sub.ne(Re.Hi(n, x), 2064, Eq.hi.ne(x, n, 16, 16, m, o, t, {==}, {==}, k))) : K.No(Bool.and(_, c))
  {==}

def small(+w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.small{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {and.Lw(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw488}:
      (_, h) = o
      (u, _) = h
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw489}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw490}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw491}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw492}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw493}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw494}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw495}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), Re.lab.ne(n, k, 16, m, u, {==}))
    case Nt.Wd.lab{+k}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.rfl{}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.opq{}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.nil{}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.nat{+c}:
      (+e1, _) = o
      +t3 = Nt.Nat.fits(1n+c)
      -t2 = U32.is_lt(U32.from_nat(c), 4294967295)
      -t1 = Bool.not(t3)
      %K.some.inj(Bool, Bool.not(Nt.Nat.is_top(c)), b, e) : {and.Lw(n, w) == _ : Bool}
      (%Equal.sym(Bool, Nt.Nat.is_top(c), t1, Spl.bool(Nt.Nat.fits(c), a => @h2: K.Yes(a) -> {Bool.and(a, t1) == t1 : Bool}, h2 => {==}, h2 => K.ff({Bool.and(False{}, t1) == t1 : Bool}, h2))(Re.fit.if(Nt.Nat.fits(c), w, w, e1))) : {t2 == Bool.not(_) : Bool}; %Equal.sym(Bool, Bool.not(t1), t3, U.not.not(t3)) : {t2 == _ : Bool}; %Equal.sym(Bool, t3, N.fits(32n, 1n+c), Lm.fits.eq(1n+c)) : {t2 == _ : Bool}; Q.below.top(c, Lm.fits(c, Re.fit.if(Nt.Nat.fits(c), w, w, e1))))
    case Nt.Wd.word{+c, +x0}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), Kd.word.ne(c, 16, Kd.size(n, c, x0, o), {==}))
    case Nt.Wd.u32{+x0}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.fun{+f}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.exp{+f}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), {==})
    case Nt.Wd.none{}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw496}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      small.no(w, n, m, o, {==}, is_lt.of2(n, w), Re.arr.ne(n, a, s, k, uw496, 16, o, {==}))

# Two words
# ---------

# an address or a number of a run has 32 bits
def adr.fits(+a: Nat, -n: Nu.Nums, k: Re.Ok(n, Nt.Wd.adr{a})) -> K.Yes(N.fits(32n, a)):
  (e, _) = k
  Lm.fits(a, Re.fit.if(Nt.Nat.fits(a), Nt.Wd.adr{a}, Nt.Wd.adr{a}, e))

def num.fits(+a: Nat, -n: Nu.Nums, k: Re.Ok(n, Nt.Wd.num{a})) -> K.Yes(N.fits(32n, a)):
  (e, _) = k
  Lm.fits(a, Re.fit.if(Nt.Nat.fits(a), Nt.Wd.num{a}, Nt.Wd.num{a}, e))

def nat.fits(+a: Nat, -n: Nu.Nums, k: Re.Ok(n, Nt.Wd.nat{a})) -> K.Yes(N.fits(32n, a)):
  (e, _) = k
  Lm.fits(a, Re.fit.if(Nt.Nat.fits(a), Nt.Wd.nat{a}, Nt.Wd.nat{a}, e))

# two addresses or two numbers are the same
def eq(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.eq{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Te.and.of2(hx, hy, lx, ly) == b : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.odd{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.lab{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.nat{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.u32{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.fun{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.exp{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      match y:
        case Nt.Wd.ptr{_, _, _, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.odd{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.lab{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.rfl{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.opq{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.nil{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.nat{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.u32{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.fun{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.exp{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.none{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.hdr{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.fwd{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.adr{+a2}:
          (kx, px) = rx
          (h1, l1) = px
          (ky, py) = ry
          (h2, l2) = py
          -t3 = Re.Lw(n, Nt.Wd.adr{a})
          -t2 = Re.Hi(n, Nt.Wd.adr{a})
          -t1 = Bool.and(U32.is_eq(t2, Re.Hi(n, y)), U32.is_eq(t3, Re.Lw(n, y)))
          %Equal.sym(U32, hx, t2, h1) : {Bool.and(U32.is_eq(_, hy), U32.is_eq(lx, ly)) == b : Bool}
          %Equal.sym(U32, lx, t3, l1) : {Bool.and(U32.is_eq(t2, hy), U32.is_eq(_, ly)) == b : Bool}
          %Equal.sym(U32, hy, Re.Hi(n, y), h2) : {Bool.and(U32.is_eq(t2, _), U32.is_eq(t3, ly)) == b : Bool}
          %Equal.sym(U32, ly, Re.Lw(n, y), l2) : {Bool.and(U32.is_eq(t2, Re.Hi(n, y)), U32.is_eq(t3, _)) == b : Bool}
          %K.some.inj(Bool, Nat.is_eq(a, a2), b, e) : {t1 == _ : Bool}
          %Ho.times2.cmp(3n, a, a2) : {t1 == Cmp.is_eq(_) : Bool}
          Ei.eq(U32.shrn(U.U(a), 29n), U32.shln(U.U(a), 3n), Q.times2(3n, a), U32.shrn(U.U(a2), 29n), U32.shln(U.U(a2), 3n), Q.times2(3n, a2), Ei.eight(a, adr.fits(a, n, kx)), Ei.eight(a2, adr.fits(a2, n, ky)))
        case Nt.Wd.num{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.raw{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      match y:
        case Nt.Wd.ptr{_, _, _, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.odd{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.lab{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.rfl{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.opq{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.nil{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.nat{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.u32{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.fun{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.exp{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.none{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.hdr{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.fwd{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.adr{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.num{+c22}:
          (kx2, px2) = rx
          (h12, l12) = px2
          (ky2, py2) = ry
          (h22, l22) = py2
          -t5 = Re.Lw(n, Nt.Wd.num{c})
          -t4 = Re.Hi(n, Nt.Wd.num{c})
          %Equal.sym(U32, hx, t4, h12) : {Bool.and(U32.is_eq(_, hy), U32.is_eq(lx, ly)) == b : Bool}
          %Equal.sym(U32, lx, t5, l12) : {Bool.and(U32.is_eq(t4, hy), U32.is_eq(_, ly)) == b : Bool}
          %Equal.sym(U32, hy, Re.Hi(n, y), h22) : {Bool.and(U32.is_eq(t4, _), U32.is_eq(t5, ly)) == b : Bool}
          %Equal.sym(U32, ly, Re.Lw(n, y), l22) : {Bool.and(U32.is_eq(t4, Re.Hi(n, y)), U32.is_eq(t5, _)) == b : Bool}
          %K.some.inj(Bool, Nat.is_eq(c, c22), b, e) : {Bool.and(U32.is_eq(t4, Re.Hi(n, y)), U32.is_eq(t5, Re.Lw(n, y))) == _ : Bool}
          Ei.eq(0, U.U(c), c, 0, U.U(c22), c22, Ei.low(c, num.fits(c, n, kx2)), Ei.low(c22, num.fits(c22, n, ky2)))
        case Nt.Wd.slot{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.raw{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)

# the first one is less
def lt(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.lt{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}:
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
    case Nt.Wd.nat{_}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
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
    case Nt.Wd.adr{+a}:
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
        case Nt.Wd.adr{+a2}:
          (kx, px) = rx
          (h1, l1) = px
          (ky, py) = ry
          (h2, l2) = py
          -t2 = Re.Lw(n, Nt.Wd.adr{a})
          -t1 = Re.Hi(n, Nt.Wd.adr{a})
          -t3 = U321.Lt(t1, t2, Re.Hi(n, y), Re.Lw(n, y))
          %Equal.sym(U32, hx, t1, h1) : {U321.Lt(_, lx, hy, ly) == b : Bool}
          %Equal.sym(U32, lx, t2, l1) : {U321.Lt(t1, _, hy, ly) == b : Bool}
          %Equal.sym(U32, hy, Re.Hi(n, y), h2) : {U321.Lt(t1, t2, _, ly) == b : Bool}
          %Equal.sym(U32, ly, Re.Lw(n, y), l2) : {U321.Lt(t1, t2, Re.Hi(n, y), _) == b : Bool}
          %K.some.inj(Bool, Nat.is_lt(a, a2), b, e) : {t3 == _ : Bool}
          %Ho.times2.cmp(3n, a, a2) : {t3 == Cmp.is_lt(_) : Bool}
          Ei.lt(U32.shrn(U.U(a), 29n), U32.shln(U.U(a), 3n), Q.times2(3n, a), U32.shrn(U.U(a2), 29n), U32.shln(U.U(a2), 3n), Q.times2(3n, a2), Ei.eight(a, adr.fits(a, n, kx)), Ei.eight(a2, adr.fits(a2, n, ky)))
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
    case Nt.Wd.num{+c}:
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
        case Nt.Wd.num{+c22}:
          (kx2, px2) = rx
          (h12, l12) = px2
          (ky2, py2) = ry
          (h22, l22) = py2
          -t5 = Re.Lw(n, Nt.Wd.num{c})
          -t4 = Re.Hi(n, Nt.Wd.num{c})
          %Equal.sym(U32, hx, t4, h12) : {U321.Lt(_, lx, hy, ly) == b : Bool}
          %Equal.sym(U32, lx, t5, l12) : {U321.Lt(t4, _, hy, ly) == b : Bool}
          %Equal.sym(U32, hy, Re.Hi(n, y), h22) : {U321.Lt(t4, t5, _, ly) == b : Bool}
          %Equal.sym(U32, ly, Re.Lw(n, y), l22) : {U321.Lt(t4, t5, Re.Hi(n, y), _) == b : Bool}
          %K.some.inj(Bool, Nat.is_lt(c, c22), b, e) : {U321.Lt(t4, t5, Re.Hi(n, y), Re.Lw(n, y)) == _ : Bool}
          Ei.lt(0, U.U(c), c, 0, U.U(c22), c22, Ei.low(c, num.fits(c, n, kx2)), Ei.low(c22, num.fits(c22, n, ky2)))
        case Nt.Wd.slot{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.raw{_}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)

# two labels are the same
def same(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.same{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Te.and.of2(hx, hy, lx, ly) == b : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.odd{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.lab{+k}:
      match y:
        case Nt.Wd.ptr{_, _, _, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.odd{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.lab{+k2}:
          (kx, px) = rx
          (_, ux) = kx
          (h1, l1) = px
          (ky, py) = ry
          (_, uy) = ky
          (h2, l2) = py
          -t1 = Re.Hi(n, Nt.Wd.lab{k})
          %Equal.sym(U32, hx, t1, h1) : {Bool.and(U32.is_eq(_, hy), U32.is_eq(lx, ly)) == b : Bool}
          %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.lab{k}), l1) : {Bool.and(U32.is_eq(t1, hy), U32.is_eq(_, ly)) == b : Bool}
          %Equal.sym(U32, hy, Re.Hi(n, y), h2) : {Bool.and(U32.is_eq(t1, _), U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), ly)) == b : Bool}
          %Equal.sym(U32, ly, Re.Lw(n, y), l2) : {Bool.and(U32.is_eq(t1, Re.Hi(n, y)), U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), _)) == b : Bool}
          %Equal.sym(U32, Fx.Cut(Nu.Lab(n, k)), Nu.Lab(n, k), Tg.few.cut(Nu.Lab(n, k), Re.few(n, k, m))) : {U32.is_eq(_, Fx.Cut(Nu.Lab(n, k2))) == b : Bool}
          %Equal.sym(U32, Fx.Cut(Nu.Lab(n, k2)), Nu.Lab(n, k2), Tg.few.cut(Nu.Lab(n, k2), Re.few(n, k2, m))) : {U32.is_eq(Nu.Lab(n, k), _) == b : Bool}
          %K.some.inj(Bool, Sd.Name.is_eq(k, k2), b, e) : {U32.is_eq(Nu.Lab(n, k), Nu.Lab(n, k2)) == _ : Bool}
          Re.lab.eq(n, k, k2, m, ux, uy)
        case Nt.Wd.rfl{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.opq{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.nil{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.nat{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.u32{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.fun{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.exp{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.none{}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.hdr{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.fwd{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.adr{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.num{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.raw{_}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.nat{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.u32{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.fun{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.exp{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {Te.and.of2(hx, hy, lx, ly) == b : Bool}, b, e)

# Link: tests of numbers and of two words
# =======================================
#
# Two addresses, two numbers or two labels: the test compares the whole words.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/fixed.bend as Fx
import ../../../../Compiler/Native/proofs/limits.bend as Lm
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

# A Nat that is not the largest one
# ---------------------------------

def small.of(+hx: U32, +lx: U32) -> {U321.Lt(H.minus(hx, 2064, U32.is_ge(lx, 0)), U32.sub(lx, 0), 0, 4294967295) == Bool.and(U32.is_eq(U32.sub(hx, 2064), 0), U32.is_lt(lx, 4294967295)) : Bool}:
  +s = U32.sub(hx, 2064)
  +r = Bool.and(U32.is_eq(s, 0), U32.is_lt(lx, 4294967295))
  %Equal.sym(Bool, U32.is_ge(lx, 0), True{}, H.ge.zero(lx)) : {U321.Lt(H.minus(hx, 2064, _), U32.sub(lx, 0), 0, 4294967295) == r : Bool}
  %Equal.sym(U32, H.minus(hx, 2064, True{}), s, H.minus.t(hx, 2064)) : {U321.Lt(_, U32.sub(lx, 0), 0, 4294967295) == r : Bool}
  %Equal.sym(U32, U32.sub(lx, 0), lx, H.u32.sub.zero(lx)) : {U321.Lt(s, _, 0, 4294967295) == r : Bool}
  %Equal.sym(Bool, U32.is_lt(s, 0), False{}, Tg.ge.lt(U32.cmp(s, 0), H.ge.zero(s))) : {Bool.or(_, r) == r : Bool}
  {==}

def small.no(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), t: {Lk.Wd.is_tagged(x) == True{} : Bool}, -c: Bool, k: {U32.is_eq(Lk.Wd.kind(n, x), 16) == False{} : Bool}) -> {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, x), 2064), 0), c) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.sub(Re.Hi(n, x), 2064), 0), False{}, Q.sub.ne(Re.Hi(n, x), 2064, Eq.hi.ne(x, n, 16, 16, m, o, t, {==}, {==}, k))) : {Bool.and(_, c) == False{} : Bool}
  {==}

def small.nat(+c: Nat, +f: {Nt.Nat.fits(c) == True{} : Bool}) -> {U32.is_lt(U32.from_nat(c), 4294967295) == Bool.not(Nt.Nat.is_top(c)) : Bool}:
  %Equal.sym(Bool, Nt.Nat.is_top(c), Bool.not(Nt.Nat.fits(1n+c)), Lm.top(c, f)) : {U32.is_lt(U32.from_nat(c), 4294967295) == Bool.not(_) : Bool}
  %Equal.sym(Bool, Bool.not(Bool.not(Nt.Nat.fits(1n+c))), Nt.Nat.fits(1n+c), U.not.not(Nt.Nat.fits(1n+c))) : {U32.is_lt(U32.from_nat(c), 4294967295) == _ : Bool}
  %Equal.sym(Bool, Nt.Nat.fits(1n+c), N.fits(32n, 1n+c), Lm.fits.eq(1n+c)) : {U32.is_lt(U32.from_nat(c), 4294967295) == _ : Bool}
  Q.below.top(c, Lm.fits(c, f))

def small(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.small{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, w), 2064), 0), U32.is_lt(Re.Lw(n, w), 4294967295)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw488}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw488}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw488}), 4294967295)), False{}, b, small.no(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw488}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw488}), 4294967295), Re.lab.ne(n, k, 16, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw489}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw489}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw489}), 4294967295)), False{}, b, small.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw489}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw489}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw490}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw490}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw490}), 4294967295)), False{}, b, small.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw490}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw490}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw491}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw491}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw491}), 4294967295)), False{}, b, small.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw491}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw491}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw492}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw492}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw492}), 4294967295)), False{}, b, small.no(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw492}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw492}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw493}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw493}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw493}), 4294967295)), False{}, b, small.no(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw493}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw493}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw494}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw494}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw494}), 4294967295)), False{}, b, small.no(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw494}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw494}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw495}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw495}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw495}), 4294967295)), False{}, b, small.no(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw495}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw495}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.ctor{k}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.ctor{k}), 4294967295)), False{}, b, small.no(Nt.Wd.ctor{k}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.ctor{k}), 4294967295), Re.lab.ne(n, k, 16, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.odd{k}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.odd{k}), 4294967295)), False{}, b, small.no(Nt.Wd.odd{k}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.odd{k}), 4294967295), Re.lab.ne(n, k, 16, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.lab{k}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.lab{k}), 4294967295)), False{}, b, small.no(Nt.Wd.lab{k}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.lab{k}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.rfl{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.rfl{}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.rfl{}), 4294967295)), False{}, b, small.no(Nt.Wd.rfl{}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.rfl{}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.opq{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.opq{}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.opq{}), 4294967295)), False{}, b, small.no(Nt.Wd.opq{}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.opq{}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nil{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.nil{}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.nil{}), 4294967295)), False{}, b, small.no(Nt.Wd.nil{}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.nil{}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nat{+c}:
      (e1, _) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.nat{c}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.nat{c}), 4294967295)), Bool.not(Nt.Nat.is_top(c)), b, small.nat(c, Re.fit.if(Nt.Nat.fits(c), Nt.Wd.nat{c}, Nt.Wd.nat{c}, e1)), K.some.inj(Bool, Bool.not(Nt.Nat.is_top(c)), b, e))
    case Nt.Wd.word{+c, +x0}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.word{c, x0}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.word{c, x0}), 4294967295)), False{}, b, small.no(Nt.Wd.word{c, x0}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.word{c, x0}), 4294967295), Kd.word.ne(c, 16, Kd.size(n, c, x0, o), {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.u32{x0}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.u32{x0}), 4294967295)), False{}, b, small.no(Nt.Wd.u32{x0}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.u32{x0}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.fun{+f}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.fun{f}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.fun{f}), 4294967295)), False{}, b, small.no(Nt.Wd.fun{f}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.fun{f}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.exp{+f}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.exp{f}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.exp{f}), 4294967295)), False{}, b, small.no(Nt.Wd.exp{f}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.exp{f}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.none{}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.none{}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.hdr{c, f}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.hdr{c, f}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.fwd{a}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.fwd{a}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.adr{a}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.adr{a}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.num{c}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.num{c}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.slot{a, c}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.slot{a, c}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.raw{bs}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.raw{bs}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.flat{ws, pg}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.flat{ws, pg}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw496}:
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.arr{a, s, k, uw496}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.arr{a, s, k, uw496}), 4294967295)), False{}, b, small.no(Nt.Wd.arr{a, s, k, uw496}, n, m, o, {==}, U32.is_lt(Re.Lw(n, Nt.Wd.arr{a, s, k, uw496}), 4294967295), Re.arr.ne(n, a, s, k, uw496, 16, o, {==})), K.some.inj(Bool, False{}, b, e))

# Two words
# ---------

# an address or a number of a run has 32 bits
def adr.fits(+a: Nat, -n: Nu.Nums, k: Re.Ok(n, Nt.Wd.adr{a})) -> {N.fits(32n, a) == True{} : Bool}:
  (e, _) = k
  Lm.fits(a, Re.fit.if(Nt.Nat.fits(a), Nt.Wd.adr{a}, Nt.Wd.adr{a}, e))

def num.fits(+a: Nat, -n: Nu.Nums, k: Re.Ok(n, Nt.Wd.num{a})) -> {N.fits(32n, a) == True{} : Bool}:
  (e, _) = k
  Lm.fits(a, Re.fit.if(Nt.Nat.fits(a), Nt.Wd.num{a}, Nt.Wd.num{a}, e))

def nat.fits(+a: Nat, -n: Nu.Nums, k: Re.Ok(n, Nt.Wd.nat{a})) -> {N.fits(32n, a) == True{} : Bool}:
  (e, _) = k
  Lm.fits(a, Re.fit.if(Nt.Nat.fits(a), Nt.Wd.nat{a}, Nt.Wd.nat{a}, e))

def eq.adr(y: Nt.Wd, +a: Nat, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, Nt.Wd.adr{a}, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.eq{}, Nt.Wd.adr{a}, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}:
  match y:
    case Nt.Wd.ptr{+t, +d, +a2, +uw497}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.odd{+k2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.lab{+k2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nat{+c2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.word{+c2, +x0}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c2, +f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a2}:
      (kx, px) = rx
      (h1, l1) = px
      (ky, py) = ry
      (h2, l2) = py
      %Equal.sym(U32, hx, Re.Hi(n, Nt.Wd.adr{a}), h1) : {Bool.and(U32.is_eq(_, hy), U32.is_eq(lx, ly)) == b : Bool}
      %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.adr{a}), l1) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), hy), U32.is_eq(_, ly)) == b : Bool}
      %Equal.sym(U32, hy, Re.Hi(n, Nt.Wd.adr{a2}), h2) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), _), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), ly)) == b : Bool}
      %Equal.sym(U32, ly, Re.Lw(n, Nt.Wd.adr{a2}), l2) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), Re.Hi(n, Nt.Wd.adr{a2})), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), _)) == b : Bool}
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), Re.Hi(n, Nt.Wd.adr{a2})), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), Re.Lw(n, Nt.Wd.adr{a2}))), Nat.is_eq(Q.times2(3n, a), Q.times2(3n, a2)), b, Ei.eq(U32.shrn(U.U(a), 29n), U32.shln(U.U(a), 3n), Q.times2(3n, a), U32.shrn(U.U(a2), 29n), U32.shln(U.U(a2), 3n), Q.times2(3n, a2), Ei.eight(a, adr.fits(a, n, kx)), Ei.eight(a2, adr.fits(a2, n, ky))),
        Equal.trans(Bool, Nat.is_eq(Q.times2(3n, a), Q.times2(3n, a2)), Nat.is_eq(a, a2), b, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(Q.times2(3n, a), Q.times2(3n, a2)), Nat.cmp(a, a2), Ho.times2.cmp(3n, a, a2)), K.some.inj(Bool, Nat.is_eq(a, a2), b, e)))
    case Nt.Wd.num{+c2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a2, +c2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)

def eq.num(y: Nt.Wd, +c: Nat, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, Nt.Wd.num{c}, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.eq{}, Nt.Wd.num{c}, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}:
  match y:
    case Nt.Wd.ptr{+t, +d, +a2, +uw498}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.odd{+k2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.lab{+k2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nat{+c2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.word{+c2, +x0}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c2, +f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.num{+c2}:
      (kx, px) = rx
      (h1, l1) = px
      (ky, py) = ry
      (h2, l2) = py
      %Equal.sym(U32, hx, Re.Hi(n, Nt.Wd.num{c}), h1) : {Bool.and(U32.is_eq(_, hy), U32.is_eq(lx, ly)) == b : Bool}
      %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.num{c}), l1) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), hy), U32.is_eq(_, ly)) == b : Bool}
      %Equal.sym(U32, hy, Re.Hi(n, Nt.Wd.num{c2}), h2) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), _), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), ly)) == b : Bool}
      %Equal.sym(U32, ly, Re.Lw(n, Nt.Wd.num{c2}), l2) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), Re.Hi(n, Nt.Wd.num{c2})), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), _)) == b : Bool}
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), Re.Hi(n, Nt.Wd.num{c2})), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), Re.Lw(n, Nt.Wd.num{c2}))), Nat.is_eq(c, c2), b, Ei.eq(0, U.U(c), c, 0, U.U(c2), c2, Ei.low(c, num.fits(c, n, kx)), Ei.low(c2, num.fits(c2, n, ky))), K.some.inj(Bool, Nat.is_eq(c, c2), b, e))
    case Nt.Wd.slot{+a2, +c2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)

# two addresses or two numbers are the same
def eq(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.eq{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +uw499}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.odd{+k}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nat{+c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      eq.adr(y, a, n, hx, lx, hy, ly, b, m, rx, ry, e)
    case Nt.Wd.num{+c}:
      eq.num(y, c, n, hx, lx, hy, ly, b, m, rx, ry, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw500}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)

def lt.adr(y: Nt.Wd, +a: Nat, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, Nt.Wd.adr{a}, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{a}, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}:
  match y:
    case Nt.Wd.ptr{+t, +d, +a2, +uw501}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.odd{+k2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.lab{+k2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.nat{+c2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.word{+c2, +x0}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c2, +f}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.adr{+a2}:
      (kx, px) = rx
      (h1, l1) = px
      (ky, py) = ry
      (h2, l2) = py
      %Equal.sym(U32, hx, Re.Hi(n, Nt.Wd.adr{a}), h1) : {U321.Lt(_, lx, hy, ly) == b : Bool}
      %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.adr{a}), l1) : {U321.Lt(Re.Hi(n, Nt.Wd.adr{a}), _, hy, ly) == b : Bool}
      %Equal.sym(U32, hy, Re.Hi(n, Nt.Wd.adr{a2}), h2) : {U321.Lt(Re.Hi(n, Nt.Wd.adr{a}), Re.Lw(n, Nt.Wd.adr{a}), _, ly) == b : Bool}
      %Equal.sym(U32, ly, Re.Lw(n, Nt.Wd.adr{a2}), l2) : {U321.Lt(Re.Hi(n, Nt.Wd.adr{a}), Re.Lw(n, Nt.Wd.adr{a}), Re.Hi(n, Nt.Wd.adr{a2}), _) == b : Bool}
      Equal.trans(Bool, U321.Lt(Re.Hi(n, Nt.Wd.adr{a}), Re.Lw(n, Nt.Wd.adr{a}), Re.Hi(n, Nt.Wd.adr{a2}), Re.Lw(n, Nt.Wd.adr{a2})), Nat.is_lt(Q.times2(3n, a), Q.times2(3n, a2)), b, Ei.lt(U32.shrn(U.U(a), 29n), U32.shln(U.U(a), 3n), Q.times2(3n, a), U32.shrn(U.U(a2), 29n), U32.shln(U.U(a2), 3n), Q.times2(3n, a2), Ei.eight(a, adr.fits(a, n, kx)), Ei.eight(a2, adr.fits(a2, n, ky))),
        Equal.trans(Bool, Nat.is_lt(Q.times2(3n, a), Q.times2(3n, a2)), Nat.is_lt(a, a2), b, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Q.times2(3n, a), Q.times2(3n, a2)), Nat.cmp(a, a2), Ho.times2.cmp(3n, a, a2)), K.some.inj(Bool, Nat.is_lt(a, a2), b, e)))
    case Nt.Wd.num{+c2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.slot{+a2, +c2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)

def lt.num(y: Nt.Wd, +c: Nat, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, Nt.Wd.num{c}, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{c}, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}:
  match y:
    case Nt.Wd.ptr{+t, +d, +a2, +uw502}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.odd{+k2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.lab{+k2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.nat{+c2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.word{+c2, +x0}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c2, +f}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.adr{+a2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.num{+c2}:
      (kx, px) = rx
      (h1, l1) = px
      (ky, py) = ry
      (h2, l2) = py
      %Equal.sym(U32, hx, Re.Hi(n, Nt.Wd.num{c}), h1) : {U321.Lt(_, lx, hy, ly) == b : Bool}
      %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.num{c}), l1) : {U321.Lt(Re.Hi(n, Nt.Wd.num{c}), _, hy, ly) == b : Bool}
      %Equal.sym(U32, hy, Re.Hi(n, Nt.Wd.num{c2}), h2) : {U321.Lt(Re.Hi(n, Nt.Wd.num{c}), Re.Lw(n, Nt.Wd.num{c}), _, ly) == b : Bool}
      %Equal.sym(U32, ly, Re.Lw(n, Nt.Wd.num{c2}), l2) : {U321.Lt(Re.Hi(n, Nt.Wd.num{c}), Re.Lw(n, Nt.Wd.num{c}), Re.Hi(n, Nt.Wd.num{c2}), _) == b : Bool}
      Equal.trans(Bool, U321.Lt(Re.Hi(n, Nt.Wd.num{c}), Re.Lw(n, Nt.Wd.num{c}), Re.Hi(n, Nt.Wd.num{c2}), Re.Lw(n, Nt.Wd.num{c2})), Nat.is_lt(c, c2), b, Ei.lt(0, U.U(c), c, 0, U.U(c2), c2, Ei.low(c, num.fits(c, n, kx)), Ei.low(c2, num.fits(c2, n, ky))), K.some.inj(Bool, Nat.is_lt(c, c2), b, e))
    case Nt.Wd.slot{+a2, +c2}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)

# the first one is less
def lt(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.lt{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +uw503}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.odd{+k}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.nat{+c}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      lt.adr(y, a, n, hx, lx, hy, ly, b, m, rx, ry, e)
    case Nt.Wd.num{+c}:
      lt.num(y, c, n, hx, lx, hy, ly, b, m, rx, ry, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw504}:
      K.none.some(Bool, {U321.Lt(hx, lx, hy, ly) == b : Bool}, b, e)

def same.lab(y: Nt.Wd, +k: Tb.Key(), +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, Nt.Wd.lab{k}, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.same{}, Nt.Wd.lab{k}, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}:
  match y:
    case Nt.Wd.ptr{+t, +d, +a2, +uw505}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.odd{+k2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.lab{+k2}:
      (kx, px) = rx
      (_, ux) = kx
      (h1, l1) = px
      (ky, py) = ry
      (_, uy) = ky
      (h2, l2) = py
      %Equal.sym(U32, hx, Re.Hi(n, Nt.Wd.lab{k}), h1) : {Bool.and(U32.is_eq(_, hy), U32.is_eq(lx, ly)) == b : Bool}
      %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.lab{k}), l1) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.lab{k}), hy), U32.is_eq(_, ly)) == b : Bool}
      %Equal.sym(U32, hy, Re.Hi(n, Nt.Wd.lab{k2}), h2) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.lab{k}), _), U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), ly)) == b : Bool}
      %Equal.sym(U32, ly, Re.Lw(n, Nt.Wd.lab{k2}), l2) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.lab{k}), Re.Hi(n, Nt.Wd.lab{k2})), U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), _)) == b : Bool}
      %Equal.sym(U32, Fx.Cut(Nu.Lab(n, k)), Nu.Lab(n, k), Tg.few.cut(Nu.Lab(n, k), Re.few(n, k, m))) : {U32.is_eq(_, Fx.Cut(Nu.Lab(n, k2))) == b : Bool}
      %Equal.sym(U32, Fx.Cut(Nu.Lab(n, k2)), Nu.Lab(n, k2), Tg.few.cut(Nu.Lab(n, k2), Re.few(n, k2, m))) : {U32.is_eq(Nu.Lab(n, k), _) == b : Bool}
      Equal.trans(Bool, U32.is_eq(Nu.Lab(n, k), Nu.Lab(n, k2)), Sd.Name.is_eq(k, k2), b, Re.lab.eq(n, k, k2, m, ux, uy), K.some.inj(Bool, Sd.Name.is_eq(k, k2), b, e))
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nat{+c2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.word{+c2, +x0}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c2, +f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.num{+c2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a2, +c2}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)

# two labels are the same
def same(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.same{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +uw506}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.odd{+k}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.lab{+k}:
      same.lab(y, k, n, hx, lx, hy, ly, b, m, rx, ry, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.nat{+c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw507}:
      K.none.some(Bool, {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, b, e)

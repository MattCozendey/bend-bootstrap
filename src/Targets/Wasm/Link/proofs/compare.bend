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
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../shared/proofs/host.bend as Ho
import ../../../../Shared/proofs/eight.bend as Ei
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./kinds.bend as Kd
import ./equal.bend as Eq
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../shared/proofs/fit.bend as Fit
import ../../../../Shared/proofs/nums.bend as Nms

# Generic single- and double-hit Nt.Wd dispatchers for Maybe Bool
# ---------------------------------------------------------------

def wd.some(+idx: Nat, y: Nt.Wd, -f: Nt.Wd -> Maybe<&2, Bool>, -b: Bool, -G: Nt.Wd -> Type,
  e: {f(y) == Some{b} : Maybe<&2, Bool>},
  em: {Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.mask_f(idx, Maybe<&2, Bool>, f, _ => None{})) == Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.def_f(Maybe<&2, Bool>, _ => None{})) : Nt.Wd -> Maybe<&2, Bool> -> Type},
  hit: Nv.Wd.HitF(idx, Maybe<&2, Bool>, f, u => r => {r == Some{b} : Maybe<&2, Bool>} -> G(u))) -> G(y):
  Nv.wd.at.f(idx, Maybe<&2, Bool>, y, f, _ => None{}, u => r => {r == Some{b} : Maybe<&2, Bool>} -> G(u),
    u => h => K.none.some(Bool, G(u), b, h), em, hit)(e)

def wd.some2(+i0: Nat, +i1: Nat, y: Nt.Wd, -f: Nt.Wd -> Maybe<&2, Bool>, -b: Bool, -G: Nt.Wd -> Type,
  e: {f(y) == Some{b} : Maybe<&2, Bool>},
  em: {Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.mask_f2(i0, i1, Maybe<&2, Bool>, f, _ => None{})) == Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.def_f(Maybe<&2, Bool>, _ => None{})) : Nt.Wd -> Maybe<&2, Bool> -> Type},
  h0: Nv.Wd.HitF(i0, Maybe<&2, Bool>, f, u => r => {r == Some{b} : Maybe<&2, Bool>} -> G(u)),
  h1: Nv.Wd.HitF(i1, Maybe<&2, Bool>, f, u => r => {r == Some{b} : Maybe<&2, Bool>} -> G(u))) -> G(y):
  Nv.wd.at.f2(i0, i1, Maybe<&2, Bool>, y, f, _ => None{}, u => r => {r == Some{b} : Maybe<&2, Bool>} -> G(u),
    u => h => K.none.some(Bool, G(u), b, h), em, h0, h1)(e)

def on.is(-n: Nu.Nums, -x: Nt.Wd, -y: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32,
  -G: U32 -> U32 -> U32 -> U32 -> Type,
  rx: Re.Whole(n, x, hx, lx), ry: Re.Whole(n, y, hy, ly),
  body: Re.Ok(n, x) -> Re.Ok(n, y) -> G(Re.Hi(n, x), Re.Lw(n, x), Re.Hi(n, y), Re.Lw(n, y))) -> G(hx, lx, hy, ly):
  (kx, (h1, l1)) = rx
  (ky, (h2, l2)) = ry
  %Equal.sym(U32, hx, Re.Hi(n, x), h1) : G(_, lx, hy, ly)
  %Equal.sym(U32, lx, Re.Lw(n, x), l1) : G(Re.Hi(n, x), _, hy, ly)
  %Equal.sym(U32, hy, Re.Hi(n, y), h2) : G(Re.Hi(n, x), Re.Lw(n, x), _, ly)
  %Equal.sym(U32, ly, Re.Lw(n, y), l2) : G(Re.Hi(n, x), Re.Lw(n, x), Re.Hi(n, y), _)
  body(kx, ky)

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

def small.no(+x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Ok(n, x), t: {Lk.Wd.is_tagged(x) == True{} : Bool}, -b: Bool, k: {U32.is_eq(Lk.Wd.kind(n, x), 16) == False{} : Bool}, e: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) ->
  {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, x), 2064), 0), U32.is_lt(Re.Lw(n, x), 4294967295)) == b : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.sub(Re.Hi(n, x), 2064), 0), False{}, Q.sub.ne(Re.Hi(n, x), 2064, Eq.hi.ne(x, n, 16, 16, m, o, t, {==}, {==}, k))) : {Bool.and(_, U32.is_lt(Re.Lw(n, x), 4294967295)) == b : Bool}
  K.some.inj(Bool, False{}, b, e)

def small.nat(+c: Nat, +f: {Nt.Nat.fits(c) == True{} : Bool}) -> {U32.is_lt(U32.from_nat(c), 4294967295) == Bool.not(Nt.Nat.is_top(c)) : Bool}:
  %Equal.sym(Bool, Nt.Nat.is_top(c), Bool.not(Nt.Nat.fits(1n+c)), Lm.top(c, f)) : {U32.is_lt(U32.from_nat(c), 4294967295) == Bool.not(_) : Bool}
  %Equal.sym(Bool, Bool.not(Bool.not(Nt.Nat.fits(1n+c))), Nt.Nat.fits(1n+c), Bo.not.not(Nt.Nat.fits(1n+c))) : {U32.is_lt(U32.from_nat(c), 4294967295) == _ : Bool}
  %Equal.sym(Bool, Nt.Nat.fits(1n+c), N.fits(Nms.n32(), 1n+c), Lm.fits.eq(1n+c)) : {U32.is_lt(U32.from_nat(c), 4294967295) == _ : Bool}
  Q.below.top(c, Lm.fits(c, f))

def small.ptr(t: Nt.Cell, +d: Bool, +a: Nat, +uw: Bool, +n: Nu.Nums, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, Nt.Wd.ptr{t, d, a, uw}), e: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) ->
  {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.ptr{t, d, a, uw}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.ptr{t, d, a, uw}), 4294967295)) == b : Bool}:
  match t:
    case Nt.Cell.ctor{+k, +c}:
      (_, (u, _)) = o
      small.no(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw}, n, m, o, {==}, b, Re.lab.ne(n, k, 16, m, u, {==}), e)
    case Nt.Cell.pair{Bk.Quan.Q0{}}: small.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw}, n, m, o, {==}, b, {==}, e)
    case Nt.Cell.pair{Bk.Quan.Q1{}}: small.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw}, n, m, o, {==}, b, {==}, e)
    case Nt.Cell.pair{Bk.Quan.Q2{}}: small.no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw}, n, m, o, {==}, b, {==}, e)
    case Nt.Cell.con{}: small.no(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw}, n, m, o, {==}, b, {==}, e)
    case Nt.Cell.fun{}: small.no(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw}, n, m, o, {==}, b, {==}, e)
    case Nt.Cell.exp{}: small.no(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw}, n, m, o, {==}, b, {==}, e)
    case Nt.Cell.frame{}: small.no(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw}, n, m, o, {==}, b, {==}, e)

def small(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.small{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, w), 2064), 0), U32.is_lt(Re.Lw(n, w), 4294967295)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{t, +d, +a, +uw}: small.ptr(t, d, a, uw, n, b, m, o, e)
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      small.no(Nt.Wd.ctor{k}, n, m, o, {==}, b, Re.lab.ne(n, k, 16, m, u, {==}), e)
    case Nt.Wd.odd{+k}:
      (_, u) = o
      small.no(Nt.Wd.odd{k}, n, m, o, {==}, b, Re.lab.ne(n, k, 16, m, u, {==}), e)
    case Nt.Wd.lab{+k}: small.no(Nt.Wd.lab{k}, n, m, o, {==}, b, {==}, e)
    case Nt.Wd.rfl{}: small.no(Nt.Wd.rfl{}, n, m, o, {==}, b, {==}, e)
    case Nt.Wd.opq{}: small.no(Nt.Wd.opq{}, n, m, o, {==}, b, {==}, e)
    case Nt.Wd.nil{}: small.no(Nt.Wd.nil{}, n, m, o, {==}, b, {==}, e)
    case Nt.Wd.nat{+c}:
      (e1, _) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.nat{c}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.nat{c}), 4294967295)), Bool.not(Nt.Nat.is_top(c)), b, small.nat(c, Fit.cond(Nt.Nat.fits(c), Nt.Wd.nat{c}, Nt.Wd.nat{c}, e1)), K.some.inj(Bool, Bool.not(Nt.Nat.is_top(c)), b, e))
    case Nt.Wd.word{+c, +x0}: small.no(Nt.Wd.word{c, x0}, n, m, o, {==}, b, Kd.word.ne(c, 16, Kd.size(n, c, x0, o), {==}), e)
    case Nt.Wd.u32{+x0}: small.no(Nt.Wd.u32{x0}, n, m, o, {==}, b, {==}, e)
    case Nt.Wd.fun{+f}: small.no(Nt.Wd.fun{f}, n, m, o, {==}, b, {==}, e)
    case Nt.Wd.exp{+f}: small.no(Nt.Wd.exp{f}, n, m, o, {==}, b, {==}, e)
    case Nt.Wd.arr{+a, +s, +k, +uw}: small.no(Nt.Wd.arr{a, s, k, uw}, n, m, o, {==}, b, Re.arr.ne(n, a, s, k, uw, 16, o, {==}), e)
    case Nt.Wd.none{}: K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.none{}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.none{}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}: K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.hdr{c, f}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.hdr{c, f}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}: K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.fwd{a}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.fwd{a}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}: K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.adr{a}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.adr{a}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}: K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.num{c}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.num{c}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}: K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.slot{a, c}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.slot{a, c}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}: K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.raw{bs}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.raw{bs}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}: K.none.some(Bool, {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, Nt.Wd.flat{ws, pg}), 2064), 0), U32.is_lt(Re.Lw(n, Nt.Wd.flat{ws, pg}), 4294967295)) == b : Bool}, b, e)

# Two words
# ---------

def adr.fits(+a: Nat, -n: Nu.Nums, k: Re.Ok(n, Nt.Wd.adr{a})) -> {N.fits(Nms.n32(), a) == True{} : Bool}:
  (e, _) = k
  Lm.fits(a, Fit.cond(Nt.Nat.fits(a), Nt.Wd.adr{a}, Nt.Wd.adr{a}, e))

def num.fits(+a: Nat, -n: Nu.Nums, k: Re.Ok(n, Nt.Wd.num{a})) -> {N.fits(Nms.n32(), a) == True{} : Bool}:
  (e, _) = k
  Lm.fits(a, Fit.cond(Nt.Nat.fits(a), Nt.Wd.num{a}, Nt.Wd.num{a}, e))

def nat.fits(+a: Nat, -n: Nu.Nums, k: Re.Ok(n, Nt.Wd.nat{a})) -> {N.fits(Nms.n32(), a) == True{} : Bool}:
  (e, _) = k
  Lm.fits(a, Fit.cond(Nt.Nat.fits(a), Nt.Wd.nat{a}, Nt.Wd.nat{a}, e))

def eq(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.eq{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}:
  wd.some2(15n, Nms.n16(), x, u => Nt.Test.run(Nt.Test.eq{}, u, y), b, u => Re.Is(n, u, hx, lx) -> Re.Is(n, y, hy, ly) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, e, {==},
    +a => e1 => rx1 => ry1 => wd.some(15n, y, v => Nt.Test.run(Nt.Test.eq{}, Nt.Wd.adr{a}, v), b, v => Re.Is(n, v, hy, ly) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, e1, {==},
      +a2 => e2 => ry2 => on.is(n, Nt.Wd.adr{a}, Nt.Wd.adr{a2}, hx, lx, hy, ly, u1 => v1 => u2 => v2 => {Bool.and(U32.is_eq(u1, u2), U32.is_eq(v1, v2)) == b : Bool}, rx1, ry2,
        kx => ky => K.trans3(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), Re.Hi(n, Nt.Wd.adr{a2})), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), Re.Lw(n, Nt.Wd.adr{a2}))), Nat.is_eq(Q.times2(3n, a), Q.times2(3n, a2)), Nat.is_eq(a, a2), b,
          Ei.eq(U32.shrn(U.U(a), Nms.n29()), U32.shln(U.U(a), 3n), Q.times2(3n, a), U32.shrn(U.U(a2), Nms.n29()), U32.shln(U.U(a2), 3n), Q.times2(3n, a2), Ei.eight(a, adr.fits(a, n, kx)), Ei.eight(a2, adr.fits(a2, n, ky))),
          Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(Q.times2(3n, a), Q.times2(3n, a2)), Nat.cmp(a, a2), Ho.times2.cmp(3n, a, a2)), K.some.inj(Bool, Nat.is_eq(a, a2), b, e2))))(ry1),
    +c => e1 => rx1 => ry1 => wd.some(Nms.n16(), y, v => Nt.Test.run(Nt.Test.eq{}, Nt.Wd.num{c}, v), b, v => Re.Is(n, v, hy, ly) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, e1, {==},
      +c2 => e2 => ry2 => on.is(n, Nt.Wd.num{c}, Nt.Wd.num{c2}, hx, lx, hy, ly, u1 => v1 => u2 => v2 => {Bool.and(U32.is_eq(u1, u2), U32.is_eq(v1, v2)) == b : Bool}, rx1, ry2,
        kx => ky => Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), Re.Hi(n, Nt.Wd.num{c2})), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), Re.Lw(n, Nt.Wd.num{c2}))), Nat.is_eq(c, c2), b,
          Ei.eq(0, U.U(c), c, 0, U.U(c2), c2, Ei.low(c, num.fits(c, n, kx)), Ei.low(c2, num.fits(c2, n, ky))), K.some.inj(Bool, Nat.is_eq(c, c2), b, e2))))(ry1))(rx, ry)

def lt(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.lt{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}:
  wd.some2(15n, Nms.n16(), x, u => Nt.Test.run(Nt.Test.lt{}, u, y), b, u => Re.Is(n, u, hx, lx) -> Re.Is(n, y, hy, ly) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}, e, {==},
    +a => e1 => rx1 => ry1 => wd.some(15n, y, v => Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{a}, v), b, v => Re.Is(n, v, hy, ly) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}, e1, {==},
      +a2 => e2 => ry2 => on.is(n, Nt.Wd.adr{a}, Nt.Wd.adr{a2}, hx, lx, hy, ly, u1 => v1 => u2 => v2 => {U321.Lt(u1, v1, u2, v2) == b : Bool}, rx1, ry2,
        kx => ky => K.trans3(Bool, U321.Lt(Re.Hi(n, Nt.Wd.adr{a}), Re.Lw(n, Nt.Wd.adr{a}), Re.Hi(n, Nt.Wd.adr{a2}), Re.Lw(n, Nt.Wd.adr{a2})), Nat.is_lt(Q.times2(3n, a), Q.times2(3n, a2)), Nat.is_lt(a, a2), b,
          Ei.lt(U32.shrn(U.U(a), Nms.n29()), U32.shln(U.U(a), 3n), Q.times2(3n, a), U32.shrn(U.U(a2), Nms.n29()), U32.shln(U.U(a2), 3n), Q.times2(3n, a2), Ei.eight(a, adr.fits(a, n, kx)), Ei.eight(a2, adr.fits(a2, n, ky))),
          Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Q.times2(3n, a), Q.times2(3n, a2)), Nat.cmp(a, a2), Ho.times2.cmp(3n, a, a2)), K.some.inj(Bool, Nat.is_lt(a, a2), b, e2))))(ry1),
    +c => e1 => rx1 => ry1 => wd.some(Nms.n16(), y, v => Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{c}, v), b, v => Re.Is(n, v, hy, ly) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}, e1, {==},
      +c2 => e2 => ry2 => on.is(n, Nt.Wd.num{c}, Nt.Wd.num{c2}, hx, lx, hy, ly, u1 => v1 => u2 => v2 => {U321.Lt(u1, v1, u2, v2) == b : Bool}, rx1, ry2,
        kx => ky => Equal.trans(Bool, U321.Lt(Re.Hi(n, Nt.Wd.num{c}), Re.Lw(n, Nt.Wd.num{c}), Re.Hi(n, Nt.Wd.num{c2}), Re.Lw(n, Nt.Wd.num{c2})), Nat.is_lt(c, c2), b,
          Ei.lt(0, U.U(c), c, 0, U.U(c2), c2, Ei.low(c, num.fits(c, n, kx)), Ei.low(c2, num.fits(c2, n, ky))), K.some.inj(Bool, Nat.is_lt(c, c2), b, e2))))(ry1))(rx, ry)

def lab.used(-n: Nu.Nums, -k: List<&2, Word(8n)>, ok: Re.Ok(n, Nt.Wd.lab{k})) -> Nu.Used(n, k):
  (_, u) = ok
  u

def same(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, +m: Nu.Made(n), rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.same{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}:
  wd.some(3n, x, u => Nt.Test.run(Nt.Test.same{}, u, y), b, u => Re.Is(n, u, hx, lx) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, e, {==},
    +k => e1 => rx1 => wd.some(3n, y, v => Nt.Test.run(Nt.Test.same{}, Nt.Wd.lab{k}, v), b, v => Re.Is(n, v, hy, ly) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, e1, {==},
      +k2 => e2 => ry2 => on.is(n, Nt.Wd.lab{k}, Nt.Wd.lab{k2}, hx, lx, hy, ly, u1 => v1 => u2 => v2 => {Bool.and(U32.is_eq(u1, u2), U32.is_eq(v1, v2)) == b : Bool}, rx1, ry2,
        kx => ky =>
          %Equal.sym(U32, Fx.Cut(Nu.Lab(n, k)), Nu.Lab(n, k), Tg.few.cut(Nu.Lab(n, k), Re.few(n, k, m))) : {U32.is_eq(_, Fx.Cut(Nu.Lab(n, k2))) == b : Bool}
          %Equal.sym(U32, Fx.Cut(Nu.Lab(n, k2)), Nu.Lab(n, k2), Tg.few.cut(Nu.Lab(n, k2), Re.few(n, k2, m))) : {U32.is_eq(Nu.Lab(n, k), _) == b : Bool}
          Equal.trans(Bool, U32.is_eq(Nu.Lab(n, k), Nu.Lab(n, k2)), Sd.Name.is_eq(k, k2), b, Re.lab.eq(n, k, k2, m, lab.used(n, k, kx), lab.used(n, k2, ky)), K.some.inj(Bool, Sd.Name.is_eq(k, k2), b, e2))))(ry))(rx)

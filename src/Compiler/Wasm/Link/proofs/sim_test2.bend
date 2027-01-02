# Link: the code of a test does what the test says, for all tests
# ================================================================
#
# The code of a test comes in two parts, after the word x (mid) and after the word y (fin).
# mid leaves something of x on the stack (Mid), and fin the Bool that Native gives.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./look.bend as Lk
import ./range.bend as Ra
import ./kinds.bend as Kd
import ./equal.bend as Eq
import ./compare.bend as Cm
import ./rels.bend as Rl
import ./ctors.bend as Ct
import ./finds.bend as Fi
import ./place.bend as Pc
import ./short.bend as Sh
import ./seen.bend as Se
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# Whole words
# -----------

# Two words
# ---------


def and.of2(x: Nt.Wd) -> Bool:
  Bool.and(Te.is_some.of2(x), False{})

def bits.of(y: Nt.Wd, +x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +b: Bool, +hy: U32, +ly: U32, +ry: Re.Is(n, y, hy, ly), +e: {Nt.Test.calc(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ra.and.Range(x, hy) == b : Bool}:
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw1683}:
      (o, _) = ry
      (_, h0) = o
      (u, _) = h0
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 18, 32), False{}, Ra.lab(n, k, 18n, 32n, m, u, {==}, {==}, r => {==})) : {Bool.and(Te.is_some.of2(x), _) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw1684}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw1685}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw1686}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw1687}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw1688}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw1689}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw1690}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.ctor{+k}:
      (o, _) = ry
      (_, u) = o
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 18, 32), False{}, Ra.lab(n, k, 18n, 32n, m, u, {==}, {==}, r => {==})) : {Bool.and(Te.is_some.of2(x), _) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.odd{+k}:
      (o, _) = ry
      (_, u) = o
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 18, 32), False{}, Ra.lab(n, k, 18n, 32n, m, u, {==}, {==}, r => {==})) : {Bool.and(Te.is_some.of2(x), _) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.lab{+k}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.rfl{}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.opq{}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.nil{}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.nat{+c}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Em.Kind.word(c), 18, 32), Nat.is_lt(c, 32n), Kd.same(Ra.Range(Em.Kind.word(c), 18, 32), Nat.is_lt(c, 32n), K.each(~Kd.Room.is.one, 32n, c, {==}, Kd.size(n, c, x0, Se.Whole.ok(n, y, hy, ly, ry))))) : {Bool.and(Te.is_some.of2(x), _) == b : Bool}
      K.some.inj(Bool, Bool.and(Te.is_some.of2(x), Nat.is_lt(c, 32n)), b, e)
    case Nt.Wd.u32{+x0}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.fun{+f}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.exp{+f}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ra.and.Range(x, hy) == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {Ra.and.Range(x, hy) == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {Ra.and.Range(x, hy) == b : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {Ra.and.Range(x, hy) == b : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {Ra.and.Range(x, hy) == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {Ra.and.Range(x, hy) == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {Ra.and.Range(x, hy) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {Ra.and.Range(x, hy) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1691}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, y), Se.kind(n, y, hy, ly, m, ry, {==})) : {Bool.and(Te.is_some.of2(x), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Em.Flat.kind(sx, kx), 18, 32), False{}, Ra.past(Em.Flat.kind(sx, kx), 18n, 32n, Re.arr.big(n, ax, sx, kx, uw1691, Se.Whole.ok(n, y, hy, ly, ry)), {==}, {==}, r => {==})) : {Bool.and(Te.is_some.of2(x), _) == b : Bool}
      %K.inj.of2(b, e) : {and.of2(x) == _ : Bool}
      K.and.f(Te.is_some.of2(x))

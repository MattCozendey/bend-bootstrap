# A word of a scan and its halves
# ===============================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/word.bend as Wo
import ../../../shared/proofs/word.bend as Wp
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ./tests.bend as Te
import ./ops_tag.bend as Ot
import ./head.bend as Hd
import ./cells.bend as Ce
import ./slide_word.bend as Sw

# The size of a cell
# ------------------

def SizeOf(+yh: U32, +xh: U32, +k: Nat) -> Data:
  {Me.Pick(U32.and(yh, 15), U32.and(yh, 15), O.Right(xh, 13n)) == U32.from_nat(k) : U32}

def known(+xh: U32, +yh: U32, +m: Nat, +k: U32, +d: Bool, +u: Bool, +hk25: {N.fits(Nms.n25(), U32.to_nat(k)) == True{} : Bool}, +hgt: {Nat.is_lt(0n, m) == True{} : Bool}, +hlt: {Nat.is_lt(m, Nms.n16()) == True{} : Bool}, +eyh: {yh == Wo.High(k, Cd.Ptr.flags(d, u, m)) : U32}) -> SizeOf(yh, xh, m):
  %Equal.sym(U32, yh, Wo.High(k, Cd.Ptr.flags(d, u, m)), eyh) : SizeOf(_, xh, m)
  %Equal.sym(U32, U32.and(Wo.High(k, Cd.Ptr.flags(d, u, m)), 15), U32.from_nat(m), Ot.high.and15(k, d, u, m, hk25, hlt)) : {Me.Pick(_, _, O.Right(xh, 13n)) == U32.from_nat(m) : U32}
  Ot.pick.nz(m, O.Right(xh, 13n), hgt, hlt)

def of.shape(+xh: U32, +yh: U32, +m: Nat, +k: U32, +d: Bool, +u: Bool, h: Hd.Shape(m, xh), +hk25: {N.fits(Nms.n25(), U32.to_nat(k)) == True{} : Bool}, +eyh: {yh == Wo.High(k, Cd.Ptr.flags(d, u, 0n)) : U32}) -> SizeOf(yh, xh, m):
  match h:
    case Tuple{+g, Tuple{+hm, Tuple{+sh, _}}}:
      %Equal.sym(U32, yh, Wo.High(k, Cd.Ptr.flags(d, u, 0n)), eyh) : SizeOf(_, xh, m)
      %Equal.sym(U32, U32.and(Wo.High(k, Cd.Ptr.flags(d, u, 0n)), 15), 0, Ot.high.and15(k, d, u, 0n, hk25, {==})) : {Me.Pick(_, _, O.Right(xh, 13n)) == U32.from_nat(m) : U32}
      Ot.shape.shr13(m, xh, g, hm, sh)

# a header has flags too, by the body that wrote it
def of.header(+n: Re.Nums, +xl: U32, +xh: U32, +yh: U32, +m: Nat, +f: Nt.Fn, +k: U32, +d: Bool, +u: Bool, hx: Re.Header(n, m, f, xl, xh), +hk25: {N.fits(Nms.n25(), U32.to_nat(k)) == True{} : Bool}, +eyh: {yh == Wo.High(k, Cd.Ptr.flags(d, u, 0n)) : U32}) -> SizeOf(yh, xh, m):
  of.shape(xh, yh, m, k, d, u, Hd.shape(n, m, f, xl, xh, hx), hk25, eyh)

def Has.size(+yh: U32, +xh: U32, w: Nt.Wd) -> Data:
  match w:
    case Nt.Wd.num{+k}:
      SizeOf(yh, xh, k)
    case _:
      Unit

def size.fun(+n: Re.Nums, w: Nt.Wd, +xl: U32, +xh: U32, +yh: U32, +d: Bool, +u: Bool, +m: Nat, hx: Re.Is(n, w, xl, xh), +eyh: {yh == Wo.High(Wo.Kind.fun(), Cd.Ptr.flags(d, u, 0n)) : U32}, ec: {Nt.Op.size.of(Nt.Cell.fun{}, w) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}) -> SizeOf(yh, xh, m):
  match w:
    case Nt.Wd.ptr{+v0, +v1, +v2, +v3}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.ctor{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.odd{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.lab{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.nat{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.word{+v0, +v1}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.u32{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.fun{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.exp{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.hdr{+v0, +v1}:
      %K.some.inj(Nt.Wd, Nt.Wd.num{v0}, Nt.Wd.num{m}, ec) : Has.size(yh, xh, _)
      of.header(n, xl, xh, yh, v0, v1, Wo.Kind.fun(), d, u, hx, {==}, eyh)
    case Nt.Wd.fwd{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.adr{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.num{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.arr{+v0, +v1, +v2, +v3}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.slot{+v0, +v1}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.raw{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.flat{+v0, +v1}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)

def size.exp(+n: Re.Nums, w: Nt.Wd, +xl: U32, +xh: U32, +yh: U32, +d: Bool, +u: Bool, +m: Nat, hx: Re.Is(n, w, xl, xh), +eyh: {yh == Wo.High(Wo.Kind.exp(), Cd.Ptr.flags(d, u, 0n)) : U32}, ec: {Nt.Op.size.of(Nt.Cell.exp{}, w) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}) -> SizeOf(yh, xh, m):
  match w:
    case Nt.Wd.ptr{+v0, +v1, +v2, +v3}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.ctor{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.odd{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.lab{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.nat{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.word{+v0, +v1}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.u32{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.fun{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.exp{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.hdr{+v0, +v1}:
      %K.some.inj(Nt.Wd, Nt.Wd.num{v0}, Nt.Wd.num{m}, ec) : Has.size(yh, xh, _)
      of.header(n, xl, xh, yh, v0, v1, Wo.Kind.exp(), d, u, hx, {==}, eyh)
    case Nt.Wd.fwd{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.adr{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.num{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.arr{+v0, +v1, +v2, +v3}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.slot{+v0, +v1}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.raw{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.flat{+v0, +v1}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)

def size.frame(+n: Re.Nums, w: Nt.Wd, +xl: U32, +xh: U32, +yh: U32, +d: Bool, +u: Bool, +m: Nat, hx: Re.Is(n, w, xl, xh), +eyh: {yh == Wo.High(Wo.Kind.frame(), Cd.Ptr.flags(d, u, 0n)) : U32}, ec: {Nt.Op.size.of(Nt.Cell.frame{}, w) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}) -> SizeOf(yh, xh, m):
  match w:
    case Nt.Wd.ptr{+v0, +v1, +v2, +v3}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.ctor{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.odd{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.lab{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.nat{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.word{+v0, +v1}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.u32{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.fun{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.exp{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.hdr{+v0, +v1}:
      %K.some.inj(Nt.Wd, Nt.Wd.num{v0}, Nt.Wd.num{m}, ec) : Has.size(yh, xh, _)
      of.header(n, xl, xh, yh, v0, v1, Wo.Kind.frame(), d, u, hx, {==}, eyh)
    case Nt.Wd.fwd{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.adr{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.num{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.arr{+v0, +v1, +v2, +v3}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.slot{+v0, +v1}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.raw{+v0}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)
    case Nt.Wd.flat{+v0, +v1}:
      K.none.some(Nt.Wd, SizeOf(yh, xh, m), Nt.Wd.num{m}, ec)

def ctor.size(n: Re.Nums, +k: Re.Bs(), +c: Nat, +d: Bool, +a: Nat, +u: Bool, +yl: U32, +yh: U32, +xh: U32, hy: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}, yl, yh)) -> SizeOf(yh, xh, c):
  match n hy:
    case Re.Nums{+ps, +ls, +ms} Tuple{Tuple{_, Tuple{+lab, Tuple{+hgt, +hlt}}}, Tuple{_, +eyh}}:
      +x0 = Ot.lab.x0(ps, ls, ms, k, lab)
      known(xh, yh, c, x0, d, u, Ot.lab.fits25(ps, ls, ms, k, lab), hgt, hlt, Equal.trans(U32, yh, Wo.High(Lk.Label.of(k, ls), Cd.Ptr.flags(d, u, c)), Wo.High(x0, Cd.Ptr.flags(d, u, c)), eyh,
        Equal.cong(U32, U32, v => Wo.High(v, Cd.Ptr.flags(d, u, c)), Lk.Label.of(k, ls), x0, Ot.lab.found(ps, ls, ms, k, lab))))

# w: the first word of the cell
def size.is(+n: Re.Nums, t: Nt.Cell, +w: Nt.Wd, +d: Bool, +a: Nat, +u: Bool, +m: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +hx: Re.Is(n, w, xl, xh), +hy: Re.Whole(n, Nt.Wd.ptr{t, d, a, u}, yl, yh), +ec: {Nt.Op.size.of(t, w) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}) ->
  {B.Two.size(B.Two{yl, yh}, B.Two{xl, xh}) == U32.from_nat(m) : U32}:
  match t:
    case Nt.Cell.ctor{+k, +c}:
      %K.some.inj(Nt.Wd, Nt.Wd.num{c}, Nt.Wd.num{m}, (%Ot.size.of.const(Nt.Cell.ctor{k, c}, c, w, {==}, _ => _ => _ => _ => {==}) : {_ == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}; ec)) : Has.size(yh, xh, _)
      ctor.size(n, k, c, d, a, u, yl, yh, xh, hy)
    case Nt.Cell.pair{+q}:
      %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, Nt.Wd.num{m}, (%Ot.size.of.const(Nt.Cell.pair{q}, 2n, w, {==}, _ => _ => _ => _ => {==}) : {_ == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}; ec)) : Has.size(yh, xh, _)
      known(xh, yh, 2n, Wo.Kind.pair(q), d, u, Wp.kind.pair.fits(q), {==}, {==}, Te.whole.hi.eq(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, yl, yh, Wo.High(Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n)), hy, {==}))
    case Nt.Cell.con{}:
      %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, Nt.Wd.num{m}, (%Ot.size.of.const(Nt.Cell.con{}, 2n, w, {==}, _ => _ => _ => _ => {==}) : {_ == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}; ec)) : Has.size(yh, xh, _)
      known(xh, yh, 2n, Wo.Kind.con(), d, u, {==}, {==}, {==}, Te.whole.hi.eq(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, yl, yh, Wo.High(Wo.Kind.con(), Cd.Ptr.flags(d, u, 2n)), hy, {==}))
    case Nt.Cell.fun{}:
      size.fun(n, w, xl, xh, yh, d, u, m, hx, Te.whole.hi.eq(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, yl, yh, Wo.High(Wo.Kind.fun(), Cd.Ptr.flags(d, u, 0n)), hy, {==}), ec)
    case Nt.Cell.exp{}:
      size.exp(n, w, xl, xh, yh, d, u, m, hx, Te.whole.hi.eq(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, yl, yh, Wo.High(Wo.Kind.exp(), Cd.Ptr.flags(d, u, 0n)), hy, {==}), ec)
    case Nt.Cell.frame{}:
      size.frame(n, w, xl, xh, yh, d, u, m, hx, Te.whole.hi.eq(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, yl, yh, Wo.High(Wo.Kind.frame(), Cd.Ptr.flags(d, u, 0n)), hy, {==}), ec)

# The mark of a cell that has moved
# ---------------------------------

def mark(+n: Re.Nums, +w: Nt.Wd, +l: U32, +h: U32, +b: Bool, hx: Re.Is(n, w, l, h), +run: {Nt.Test.run(Nt.Test.fwd{}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) -> {B.Two.is_fwd(B.Two{l, h}) == b : Bool}:
  Equal.trans(Bool, U32.is_eq(O.Right(h, 7n), 13), U32.is_lt(U32.sub(O.Right(h, 7n), 13), 1), b, Equal.sym(Bool, U32.is_lt(U32.sub(O.Right(h, 7n), 13), 1), U32.is_eq(O.Right(h, 7n), 13), Wp.sub.lt.one(O.Right(h, 7n), 13)),
    Te.sound.fwd(n, w, Nt.Wd.none{}, l, h, b, hx, run))

def fwd.lo(+n: Re.Nums, +c: Nat, +l: U32, +h: U32, hx: Re.Whole(n, Nt.Wd.fwd{c}, l, h)) -> {l == Cd.Low8(c) : U32}:
  Te.whole.lo.eq(n, Nt.Wd.fwd{c}, l, h, Cd.Low8(c), hx, {==})

def fwd.whole(+n: Re.Nums, +a: Nat, +f: Sw.Fit(a)) -> Re.Whole(n, Nt.Wd.fwd{a}, Cd.Low8(a), Wo.High(Wo.Kind.fwd(), 0)):
  (((%Equal.sym(Bool, Nt.Nat.fits8(a), True{}, Ce.fits.to.fits8(a, f)) : {Nt.Op.fit(_, Nt.Wd.fwd{a}) == Some{Nt.Wd.fwd{a}} : Maybe<&2, Nt.Wd>}; {==}), Unit{}),
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), Te.num.k(n, Cd.Low8(a))), Equal.sym(U32, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.fwd(), 0)}), Wo.High(Wo.Kind.fwd(), 0), Te.num.k(n, Wo.High(Wo.Kind.fwd(), 0)))))

# The range of a pointer
# ----------------------

def within.no(+l: U32, +h: U32, +lo: U32, +hi: U32, fl: {U32.is_ne(U32.and(h, 32), 0) == False{} : Bool}) -> {B.Two.within(B.Two{l, h}, lo, hi) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_ne(U32.and(h, 32), 0), False{}, fl) : {Bool.and(_, Bool.and(U32.is_ge(l, lo), U32.is_lt(l, hi))) == False{} : Bool}
  {==}

def within.ptr(+l: U32, +h: U32, +b: Nat, +lo: Nat, +hi: Nat, +fl: {U32.is_ne(U32.and(h, 32), 0) == True{} : Bool}, +el: {l == Cd.Low8(b) : U32}, +fb: Sw.Fit(b), +fo: Sw.Fit(lo), +fh: Sw.Fit(hi)) ->
  {B.Two.within(B.Two{l, h}, Cd.Low8(lo), Cd.Low8(hi)) == Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)) : Bool}:
  %Equal.sym(Bool, U32.is_ne(U32.and(h, 32), 0), True{}, fl) : {Bool.and(_, Bool.and(U32.is_ge(l, Cd.Low8(lo)), U32.is_lt(l, Cd.Low8(hi)))) == Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)) : Bool}
  %Equal.sym(U32, l, Cd.Low8(b), el) : {Bool.and(U32.is_ge(_, Cd.Low8(lo)), U32.is_lt(_, Cd.Low8(hi))) == Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)) : Bool}
  %Equal.sym(Bool, U32.is_ge(Cd.Low8(b), Cd.Low8(lo)), Bool.not(Nat.is_lt(b, lo)), Sw.low8.ge(b, lo, fb, fo)) : {Bool.and(_, U32.is_lt(Cd.Low8(b), Cd.Low8(hi))) == Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)) : Bool}
  %Equal.sym(Bool, U32.is_lt(Cd.Low8(b), Cd.Low8(hi)), Nat.is_lt(b, hi), Sw.low8.lt(b, hi, fb, fh)) : {Bool.and(Bool.not(Nat.is_lt(b, lo)), _) == Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)) : Bool}
  {==}

# the address of the words behind k words from top on
def grown(+k: Nat, +top: Nat) -> {U32.add(Cd.Low8(top), O.Left(U32.from_nat(k), 3n)) == Cd.Low8(Nat.add(k, top)) : U32}:
  %Equal.sym(U32, O.Left(U32.from_nat(k), 3n), Cd.Low8(k), Equal.trans(U32, O.Left(U32.from_nat(k), 3n), Gr.U(Q.times2(3n, k)), Cd.Low8(k),
    (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {O.Left(_, 3n) == Gr.U(Q.times2(3n, k)) : U32}; Nu.left(3n, k)), Equal.sym(U32, Cd.Low8(k), Gr.U(Q.times2(3n, k)), Ce.low8.u(k)))) : {U32.add(Cd.Low8(top), _) == Cd.Low8(Nat.add(k, top)) : U32}
  Ce.low8.add(top, k)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ruled_keep.bend as Kq
import ../../Link/proofs/ruled_lead.bend as Ldq
import ./lanes_bulk_scan.bend as Bsc
import ./lanes_mark_chosen.bend as Cho
import ./lanes_steps.bend as Stp
import ./lanes_scan_fit.bend as Sf
import ../../../../Shared/proofs/double.bend as Dou

# A slice is long enough for a scan when the rule finds no cell half moved in it
# ==============================================================================

def read.of(x: Maybe<&2, U32>, h: {Kq.Some.is(x) == True{} : Bool}) -> Sigma<&2, &2, U32, y => {x == Some{y} : Maybe<&2, U32>}>:
  match x h:
    case Some{+y} _:
      (y, {==})
    case None{} e:
      K.ff(Sigma<&2, &2, U32, y => {None{} == Some{y} : Maybe<&2, U32>}>, e)

def num(+top: Nat, +m: Mm.Buffers, hr: Fr.Room(m, top)) -> {U32.to_nat(U32.from_nat(Nat.double(top))) == Nat.double(top) : Nat}:
  ((+z, (_, (+f, +l))), _) = hr
  +t = Nat.double(top)
  +l2 = {(%Cho.links(top) : Li.Le(_, z); l) : Li.Le(Sl.Slice.links(t), z)}
  Us.to.from(t, Nm.fits.more(Nms.n30(), 2n, t, Nm.fits.le(Nms.n30(), t, z, K.le.trans(t, Sl.Slice.links(t), z, Li.le([t, Nat.mul(32n, t)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (Fr.mul.le.l(1n, 32n, t, {==}), Unit{}), {==}), l2), f)))

def less.in(+a: Nat, +y: U32, +n: U32, +e: {y == n : U32}, h: {U32.is_lt(Gu.U(a), n) == True{} : Bool}) -> {U32.is_lt(Gu.U(a), y) == True{} : Bool}:
  %Equal.sym(U32, y, n, e) : {U32.is_lt(Gu.U(a), _) == True{} : Bool}
  h

def less.nat(+a: Nat, +z: Nat, +fa: {Nm.fits(Nms.n32(), a) == True{} : Bool}, +fz: {Nm.fits(Nms.n32(), z) == True{} : Bool}, h: {U32.is_lt(Gu.U(a), Gu.U(z)) == True{} : Bool}) -> {Nat.is_lt(a, z) == True{} : Bool}:
  %Us.lt.nat(a, z, fa, fz) : {_ == True{} : Bool}
  %Equal.sym(U32, U32.from_nat(a), Gu.U(a), Nm.u32.from(a)) : {U32.is_lt(_, U32.from_nat(z)) == True{} : Bool}
  %Equal.sym(U32, U32.from_nat(z), Gu.U(z), Nm.u32.from(z)) : {U32.is_lt(Gu.U(a), _) == True{} : Bool}
  h

def below(+a: Nat, +z: Nat, +n: U32, +e1: {Some{Gu.U(z)} == Some{n} : Maybe<&2, U32>}, +fa: {Nm.fits(Nms.n32(), a) == True{} : Bool}, +fz: {Nm.fits(Nms.n32(), z) == True{} : Bool}, h: {U32.is_lt(Gu.U(a), n) == True{} : Bool}) -> Li.Le(1n+a, z):
  K.lt.le(a, z, less.nat(a, z, fa, fz, less.in(a, Gu.U(z), n, K.some.inj(U32, Gu.U(z), n, e1), h)))

def size.of(+m: Mm.Buffers, +z: Nat, +a: Nat, +ez: {W.Size(m, 0) == Some{Gu.U(z)} : Maybe<&2, U32>}, +fa: {Nm.fits(Nms.n32(), a) == True{} : Bool}, +fz: {Nm.fits(Nms.n32(), z) == True{} : Bool}, h: W.In(m, 0, Gu.U(a))) -> Li.Le(1n+a, z):
  (+n, (+e, +x)) = h
  below(a, z, n, Equal.trans(Maybe<&2, U32>, Some{Gu.U(z)}, W.Size(m, 0), Some{n}, Equal.sym(Maybe<&2, U32>, W.Size(m, 0), Some{Gu.U(z)}, ez), e), fa, fz, K.and.r(U32.is_lt(Gu.U(a), 1073741824), U32.is_lt(Gu.U(a), n), x))

def in.of(+m: Mm.Buffers, +i: U32, h: Sigma<&2, &2, U32, y => {Me.Read(m, 0, i) == Some{y} : Maybe<&2, U32>}>) -> W.In(m, 0, i):
  (+y, +e) = h
  Stp.in.read(m, 0, i, y, e)

def fits99(+k: Nat, +z: Nat, +l: Li.Le(k, z), +b: Li.Le(128n, k), +f: {Nm.fits(Nms.n30(), z) == True{} : Bool}) -> {Nm.fits(Nms.n32(), Nat.add(99n, k)) == True{} : Bool}:
  Nm.fits.le(Nms.n32(), Nat.add(99n, k), Nat.double(z), Li.le([k, z], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.k{128n}, Li.E.v{1n}}], Li.E.a{Li.E.k{99n}, Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}, (l, (K.le.trans(128n, k, z, b, l), Unit{})), {==}), Nm.fits.more(Nms.n31(), 1n, Nat.double(z), Dou.fits.times2(1n, Nms.n30(), z, f)))

def in99(+top: Nat, +m: Mm.Buffers, +lg: {Kq.Long(U32.from_nat(Nat.double(top)), m) == True{} : Bool}, +en: {U32.to_nat(U32.from_nat(Nat.double(top))) == Nat.double(top) : Nat}) -> W.In(m, 0, U32.add(Gu.U(Sl.Slice.links(Nat.double(top))), 99)):
  +two = U32.from_nat(Nat.double(top))
  %en : W.In(m, 0, U32.add(Gu.U(Sl.Slice.links(_)), 99))
  in.of(m, Kq.At(two, 99), read.of(Me.Read(m, 0, Kq.At(two, 99)), K.and.r(Kq.Some.is(Me.Read(m, 0, Kq.At(two, 98))), Kq.Some.is(Me.Read(m, 0, Kq.At(two, 99))), lg)))

def in.nat(+k: Nat, +m: Mm.Buffers, h: W.In(m, 0, U32.add(Gu.U(k), 99))) -> W.In(m, 0, Gu.U(Nat.add(99n, k))):
  %Equal.sym(U32, Gu.U(Nat.add(99n, k)), U32.add(Gu.U(k), Gu.U(99n)), Sf.link(k, 99n)) : W.In(m, 0, _)
  h

def held.of(+top: Nat, +m: Mm.Buffers, hr: Fr.Room(m, top), +lg: {Kq.Long(U32.from_nat(Nat.double(top)), m) == True{} : Bool}, +en: {U32.to_nat(U32.from_nat(Nat.double(top))) == Nat.double(top) : Nat}) -> Bsc.Held(top, m):
  ((+z, (+ez, (+f, +l))), _) = hr
  +k = Sl.Slice.links(Nat.double(top))
  +l2 = {(%Cho.links(top) : Li.Le(_, z); l) : Li.Le(k, z)}
  +x = {size.of(m, z, Nat.add(99n, k), ez, fits99(k, z, l2, K.le.add(128n, Nat.mul(32n, Nat.double(top))), f), Nm.fits.more(Nms.n30(), 2n, z, f), in.nat(k, m, in99(top, m, lg, en))) : Li.Le(Nat.add(100n, k), z)}
  (z, (ez, (f, (%K.add.comm(100n, k) : Li.Le(_, z); x))))

# LEMMA
def held(+top: Nat, +m: Mm.Buffers, +hr: Fr.Room(m, top), +hd: Kq.Done(m)) -> Bsc.Held(top, m):
  (_, +r4) = hr
  held.of(top, m, hr, Ldq.long.of(U32.from_nat(Nat.double(top)), m, top, r4, hr, hd), num(top, m, hr))

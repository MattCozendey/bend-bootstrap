# What a place keeps
# ==================
#
# Common and the registers of ./lanes_boot_steps.bend after the writes of a turn.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/writes.bend as W
import ./lanes_boot_puts.bend as Pu
import ./lanes_boot_steps.bend as Bs
import ./lanes_control_zero.bend as Ze
import ./lanes_boots_act.bend as A
import ./lanes_solo.bend as So
import ./lanes_state.bend as S
import ./lanes_x2.bend as X
import ./lanes_x2_one.bend as O
import ./lanes_x2_word.bend as Wo

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# The buffers that nobody has written
# -----------------------------------

def read.of(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(w, b) : MB()}) -> {Me.Read(v, b, i) == Me.Read(w, b, i) : Mu()}:
  Equal.cong(MB(), Mu(), m => W.Read.at(m, i), Mm.Buffers.at(v, b), Mm.Buffers.at(w, b), e)

def size.of(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(w, b) : MB()}) -> {W.Size(v, b) == W.Size(w, b) : Mu()}:
  Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(v, b), Mm.Buffers.at(w, b), e)

def blank.words(n: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(w, b) : MB()}, h: Bs.Blank.words(n, v, b)) -> Bs.Blank.words(n, w, b):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, r}:
      ((%read.of(v, w, b, U32.from_nat(p), e) : {_ == Some{0} : Mu()}; x), blank.words(p, v, w, b, e, r))

def blank(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(w, b) : MB()}, h: Bs.Blank(v, b)) -> Bs.Blank(w, b):
  (g, (+n, (z, r))) = h
  ((%e : Ze.Whole(_); g), (n, ((%size.of(v, w, b, e) : {_ == Some{n} : Mu()}; z), blank.words(U32.to_nat(n), v, w, b, e, r))))

# Common
# ------

def link.fits(+two: Nat, +i: Nat, +le: Gc.Le(i, 128n), +f: A.Fits(two)) -> S.Yes(Nm.fits(Nu.n32(), Nat.add(Sl.Slice.links(two), i))):
  +o = Sl.Slice.links(two)
  Nm.fits.le(Nu.n32(), Nat.add(o, i), Sl.Slice.size(two), (%K.add.comm(o, 128n) : Gc.Le(Nat.add(o, i), _); K.le.mono(o, i, 128n, le)), A.size.fits(two, f))

def nought(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +i: U32, e: {S.Link(v, two, i) == S.Link(w, two, i) : Mu()}, h: Bs.Nought(S.Link(v, two, i))) -> Bs.Nought(S.Link(w, two, i)):
  %e : Bs.Nought(_)
  h

def clear(+js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +f: A.Fits(two), +p: Pu.Puts(js, v, w), h: Bs.Clear(two, v)) -> Bs.Clear(two, w):
  (a, (b, c)) = h
  (nought(v, w, two, 49, Pu.link(js, v, w, two, 49n, link.fits(two, 49n, {==}, f), p), a), (nought(v, w, two, 96, Pu.link(js, v, w, two, 96n, link.fits(two, 96n, {==}, f), p), b),
    nought(v, w, two, 97, Pu.link(js, v, w, two, 97n, link.fits(two, 97n, {==}, f), p), c)))

def says(+js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +a: S.Yes(Pu.Away(js, i)), +p: Pu.Puts(js, v, w), h: S.Control.is(v, i, x)) -> S.Control.is(w, i, x):
  %Pu.word(js, v, w, i, p, a) : {_ == Some{x} : Mu()}
  h

def big(+js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +p: Pu.Puts(js, v, w), h: Lo.Big(v)) -> Lo.Big(w):
  (+n, (e, l)) = h
  (n, ((%Pu.size(js, v, w, 0, p) : {_ == Some{n} : Mu()}; e), l))

# the status and the count come from the turn itself
def common(+z: X.Fixed, +q: U32, +q2: U32, +js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +fine: X.Fixed.fine(z), +p: Pu.Puts(js, v, w), +a1: S.Yes(Pu.Away(js, 1)), +a5: S.Yes(Pu.Away(js, 5)), st: S.Control.is(w, 0, q2), co: So.Early.count(w), h: Bs.Common(z, q, v)) -> Bs.Common(z, q2, w):
  ((_, (one, five)), ((prog, (b1, b2)), ((cl, (ze, bi)), _))) = h
  +x1 = {Pu.beside(js, v, w, 1, {==}, p) : {Mm.Buffers.at(v, 1) == Mm.Buffers.at(w, 1) : MB()}}
  +x2 = {Pu.beside(js, v, w, 2, {==}, p) : {Mm.Buffers.at(v, 2) == Mm.Buffers.at(w, 2) : MB()}}
  ((st, (says(js, v, w, 1, 0, a1, p, one), says(js, v, w, 5, 0, a5, p, five))), (((%Pu.beside(js, v, w, 3, {==}, p) : {_ == Mm.Buffers.at(Sv.Spirv.first(O.Fixed.code(z)), 3) : MB()}; prog), (blank(v, w, 1, x1, b1), blank(v, w, 2, x2, b2))),
    ((clear(js, v, w, Bs.Two(z), Wo.fits(z, fine), p, cl), (Pu.zeros(js, v, w, p, ze), big(js, v, w, p, bi))), co)))

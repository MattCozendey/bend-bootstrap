import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/frames.bend as Fr
import ./group.bend as Sl
import ./slice.bend as Sc
import ./slice_view.bend as Sv
import ./writes.bend as W
import ./places.bend as P
import ./board_text.bend as Bt
import ./width.bend as Wi

# The words of a slice, and what its lane sees
# ============================================
#
# Slot(bs, two, l, i) of ./board_text.bend is the word i behind the machine of the lane l. In a view of the lane it is the word i behind the start of the links.

def At(+l: Nat, +two: Nat) -> U32:
  Gr.U(Nat.mul(l, Sl.Slice.size(two)))

# how many words a slice has: 32 bits hold them, and 30
def Small(+two: Nat) -> Data:
  K.P2(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))))

# the lane l sees v, and there the word i behind the machine: as in ../../Build/proofs/lanes_state.bend
def View.of(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers) -> Data:
  Sc.View(v, bs, At(l, two), Sl.Slice.size(two))

def Link.is(+v: Mm.Buffers, +two: Nat, +i: U32, +x: U32) -> Data:
  {Me.Read(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), i)) == Some{x} : Maybe<&2, U32>}

# One word
# --------

# A LINK OF A VIEW IS A SLOT
def link.slot(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +i: Nat, +x: U32, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), vw: View.of(bs, l, two, v), h: Link.is(v, two, Gr.U(i), x)) -> Bt.Slot.is(bs, two, l, i, x):
  %P.own(l, two, i) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  Sc.read.zero(v, bs, At(l, two), Sl.Slice.size(two), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), x, f, vw, h)

def in.slice(+two: Nat, +i: Nat, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +hi: Li.Le(1n+i, 128n)) -> {U32.is_lt(U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.U(Sl.Slice.size(two))) == True{} : Bool}:
  +a = Nat.add(Sl.Slice.links(two), i)
  +z = Sl.Slice.size(two)
  +g = {Sl.link.word(two, i, hi) : Li.Le(1n+a, z)}
  %Gr.nat(Sl.Slice.links(two), i) : {U32.is_lt(_, Gr.U(z)) == True{} : Bool}
  Equal.trans(Bool, U32.is_lt(Gr.U(a), Gr.U(z)), Nat.is_lt(a, z), True{}, Wi.lt.word(a, z, Nu.fits.le(Nm.n32(), a, z, K.le.trans(a, 1n+a, z, K.le.succ(a, a, K.le.refl(a)), g), f), f), K.le.lt(a, z, g))

# AND A SLOT IS A LINK OF EACH VIEW
def slot.link(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +i: Nat, +x: U32, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +hi: Li.Le(1n+i, 128n), vw: View.of(bs, l, two, v), h: Bt.Slot.is(bs, two, l, i, x)) -> Link.is(v, two, Gr.U(i), x):
  match vw:
    case (w, _):
      +j = U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i))
      Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, j), Me.Read(bs, 0, U32.add(At(l, two), j)), Some{x}, Sc.word.at(v, bs, At(l, two), Sl.Slice.size(two), j, f, in.slice(two, i, f, hi), w),
        (%Equal.sym(U32, U32.add(At(l, two), j), P.At(l, two, i), P.own(l, two, i)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; h))

# the first lane sees its slice also without a view
def first.link(+bs: Mm.Buffers, +two: Nat, +i: Nat, +x: U32, h: Bt.Slot.is(bs, two, 0n, i, x)) -> Link.is(bs, two, Gr.U(i), x):
  %Gr.nat(Sl.Slice.links(two), i) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  h

def first.slot(+bs: Mm.Buffers, +two: Nat, +i: Nat, +x: U32, h: Link.is(bs, two, Gr.U(i), x)) -> Bt.Slot.is(bs, two, 0n, i, x):
  %Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), i)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.nat(Sl.Slice.links(two), i)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  h

# A view after some writes
# ------------------------

def has.there(m: Maybe<&2, Mm.Buffer>, +i: U32, +n: U32, e: {W.Size.of(m) == Some{n} : Maybe<&2, U32>}, h: {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, n)) == True{} : Bool}) -> Sigma<&2, &2, U32, x => {W.Read.at(m, i) == Some{x} : Maybe<&2, U32>}>:
  match m:
    case None{}:
      K.none.some(U32, (Sigma<&2, &2, U32, x => {W.Read.at(None{}, i) == Some{x} : Maybe<&2, U32>}>), n, e)
    case Some{+d}:
      (U32{Mm.Buffer.word(d, i)}, (%Equal.sym(Bool, Me.Has(d, i), True{}, (%Equal.sym(U32, Mm.Buffer.size(d), n, K.some.inj(U32, Mm.Buffer.size(d), n, e)) : {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, _)) == True{} : Bool}; h)) :
        {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{U32{Mm.Buffer.word(d, i)}} : Maybe<&2, U32>}; {==}))

def still.of(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +x: U32, +e: {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, d: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(bs, 0) == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>) -> Sigma<&2, &2, U32, y => {Me.Read(cs, 0, i) == Some{y} : Maybe<&2, U32>}>:
  match d:
    case (+d, (a, b)):
      has.there(Mm.Buffers.at(cs, 0), i, Mm.Buffer.size(d), Equal.trans(Maybe<&2, U32>, W.Size(cs, 0), W.Size(bs, 0), Some{Mm.Buffer.size(d)}, e, (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, 0), Some{d}, a) : {W.Size.of(_) == Some{Mm.Buffer.size(d)} : Maybe<&2, U32>}; {==})), b)

# a word that can be read is still there when the buffer has as many words
def still(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +x: U32, h: {Me.Read(bs, 0, i) == Some{x} : Maybe<&2, U32>}, +e: {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}) -> Sigma<&2, &2, U32, y => {Me.Read(cs, 0, i) == Some{y} : Maybe<&2, U32>}>:
  still.of(bs, cs, i, x, e, Sc.read.has(Mm.Buffers.at(bs, 0), i, x, h))

def there.read(+v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +start: U32, +size: Nat, +p: Nat, +h: {Nat.is_lt(p, size) == True{} : Bool}, +w: Sc.Words.same(size, v, bs, start), +e: {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, r: Sigma<&2, &2, U32, x => {Me.Read(v, 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}>) ->
    Sigma<&2, &2, U32, x => {Me.Read(cs, 0, U32.add(start, Gr.U(p))) == Some{x} : Maybe<&2, U32>}>:
  match r:
    case (+x, a):
      still(bs, cs, U32.add(start, Gr.U(p)), x, (%Sc.words.at(size, v, bs, start, p, h, w) : {_ == Some{x} : Maybe<&2, U32>}; a), e)

def there.word(+v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +start: U32, +size: Nat, +p: Nat, +f: Sc.Yes(Nu.fits(Nm.n32(), size)), +g: Sc.Yes(Nu.fits(Nm.n30(), size)), +h: {Nat.is_lt(p, size) == True{} : Bool}, +w: Sc.Words.same(size, v, bs, start), +s: {W.Size(v, 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, +e: {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}) ->
    Sigma<&2, &2, U32, x => {Me.Read(cs, 0, U32.add(start, Gr.U(p))) == Some{x} : Maybe<&2, U32>}>:
  +fp = {Nu.fits.le(Nm.n32(), p, size, K.lt.weak(p, size, h), f) : Sc.Yes(Nu.fits(Nm.n32(), p))}
  +a = Fr.lt.pow30(p, Nu.fits.le(Nm.n30(), p, size, K.lt.weak(p, size, h), g))
  there.read(v, bs, cs, start, size, p, h, w, e, has.there(Mm.Buffers.at(v, 0), Gr.U(p), Gr.U(size), s, K.and.i(U32.is_lt(Gr.U(p), 1073741824), U32.is_lt(Gr.U(p), Gr.U(size)), a, Sv.u.lt(p, size, fp, f, h))))

def there.all(n: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +start: U32, +size: Nat, +f: Sc.Yes(Nu.fits(Nm.n32(), size)), +g: Sc.Yes(Nu.fits(Nm.n30(), size)), +h: Li.Le(n, size), +w: Sc.Words.same(size, v, bs, start), +s: {W.Size(v, 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, +e: {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}) -> Sv.Words.there(n, cs, start):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (there.word(v, bs, cs, start, size, p, f, g, K.le.lt(p, size, h), w, s, e), there.all(p, v, bs, cs, start, size, f, g, K.le.trans(p, 1n+p, size, K.le.succ(p, p, K.le.refl(p)), h), w, s, e))

# when the lane l has a view of bs, it has one of cs
def view.move(+l: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Small(two), vw: View.of(bs, l, two, v), +e: {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}) -> Sigma<&2, &2, Mm.Buffers, u => View.of(cs, l, two, u)>:
  match sm vw:
    case Tuple{+f, +g} Tuple{+w, (+s, _)}:
      +z = Sl.Slice.size(two)
      (Sv.Of(cs, At(l, two), z), Sv.view(cs, At(l, two), z, f, g, there.all(z, v, bs, cs, At(l, two), z, f, g, K.le.refl(z), w, s, e)))

# What the host puts there is enough
# ----------------------------------

def half.double(n: Nat) -> {No.half(Nat.double(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, No.half(Nat.double(p)), p, half.double(p))

def less.half(+w: Nat, +n: Nat, h: {Nu.fits(1n+w, Nat.double(n)) == True{} : Bool}) -> {Nu.fits(w, n) == True{} : Bool}:
  %half.double(n) : {Nu.fits(w, _) == True{} : Bool}
  No.fits.half(Nat.double(n), w, h)

def small(+two: Nat, +size: U32, +h: Li.Le(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(size))) -> Small(two):
  +z = Sl.Slice.size(two)
  +a = Nat.double(Nat.double(z))
  +ex = {Li.E.d{Li.E.d{Li.E.v{0n}}} : Li.E}
  +le = {(%Li.ev.ex(ex, [z]) : Li.Le(_, U32.to_nat(size)); K.le.trans(Li.ev(Li.E.ex(ex), [z]), Nat.add(Nat.mul(64n, z), 64n), U32.to_nat(size), Li.lin([z], [], Li.E.ex(ex), Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.k{64n}}, {==}, {==}), h)) : Li.Le(a, U32.to_nat(size))}
  +f4 = {Nu.fits.le(Nm.n32(), a, U32.to_nat(size), le, Nt.to.fits(size)) : {Nu.fits(Nm.n32(), a) == True{} : Bool}}
  +f1 = {less.half(Nm.n30(), z, less.half(Nm.n31(), Nat.double(z), f4)) : {Nu.fits(Nm.n30(), z) == True{} : Bool}}
  (Nu.fits.more(Nm.n30(), 2n, z, f1), f1)

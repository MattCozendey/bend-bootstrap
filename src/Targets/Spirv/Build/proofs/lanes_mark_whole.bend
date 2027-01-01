import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ruled_keep.bend as Kq
import ../../Link/proofs/ruled_lead.bend as Ldq
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/turn_next.bend as Tn
import ./lanes_now.bend as N
import ./lanes_bulk_scan.bend as Bsc

# No cell is half moved: in the buffers of a lane, and as the rule says it
# ========================================================================

def nought(x: Maybe<&2, U32>, h: {Mk.Nought(x) == True{} : Bool}) -> {x == Some{0} : Maybe<&2, U32>}:
  match x h:
    case Some{+y} e:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, 0, Q.eq.of(y, 0, e))
    case None{} e:
      K.ff({None{} == Some{0} : Maybe<&2, U32>}, e)

# LEMMA
def none(+v: Mm.Buffers, +two: Nat, +h: {Mk.Whole(v, two) == True{} : Bool}) -> N.Scan.none(v, two):
  (nought(Mk.Link(v, two, 96), K.and.l(Mk.Nought(Mk.Link(v, two, 96)), Mk.Nought(Mk.Link(v, two, 97)), h)), nought(Mk.Link(v, two, 97), K.and.r(Mk.Nought(Mk.Link(v, two, 96)), Mk.Nought(Mk.Link(v, two, 97)), h)))

def is.nought(-x: Maybe<&2, U32>, e: {x == Some{0} : Maybe<&2, U32>}) -> {Mk.Nought(x) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, x, Some{0}, e) : {Mk.Nought(_) == True{} : Bool}
  {==}

# LEMMA
def whole(+v: Mm.Buffers, +two: Nat, h: N.Scan.none(v, two)) -> {Mk.Whole(v, two) == True{} : Bool}:
  (a, b) = h
  K.and.i(Mk.Nought(Mk.Link(v, two, 96)), Mk.Nought(Mk.Link(v, two, 97)), is.nought(Mk.Link(v, two, 96), a), is.nought(Mk.Link(v, two, 97), b))

# the number of the frame is the one that the code says
def num(+top: Nat, +v: Mm.Buffers, h: Bsc.Held(top, v)) -> {U32.to_nat(U32.from_nat(Nat.double(top))) == Nat.double(top) : Nat}:
  (+z, (_, (+f, +l))) = h
  +t = Nat.double(top)
  +q = Nat.mul(32n, t)
  +lt = {Li.le([t, q, z], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.k{100n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (Fr.mul.le.l(1n, 32n, t, {==}), (l, Unit{})), {==}) : Li.Le(t, z)}
  Us.to.from(t, Nm.fits.more(Nms.n30(), 2n, t, Nm.fits.le(Nms.n30(), t, z, lt, f)))

def some(-x: Maybe<&2, U32>, h: Sigma<&2, &2, U32, y => {x == Some{y} : Maybe<&2, U32>}>) -> {Kq.Some.is(x) == True{} : Bool}:
  (+y, e) = h
  %Equal.sym(Maybe<&2, U32>, x, Some{y}, e) : {Kq.Some.is(_) == True{} : Bool}
  {==}

def long(+top: Nat, +v: Mm.Buffers, +h: Bsc.Held(top, v)) -> {Kq.Long(U32.from_nat(Nat.double(top)), v) == True{} : Bool}:
  +w = U32.from_nat(Nat.double(top))
  K.and.i(Kq.Some.is(Me.Read(v, 0, Kq.At(w, 98))), Kq.Some.is(Me.Read(v, 0, Kq.At(w, 99))),
    some(Me.Read(v, 0, Kq.At(w, 98)), (%Equal.sym(Nat, U32.to_nat(w), Nat.double(top), num(top, v, h)) : Tn.There(v, U32.add(Gu.U(Sl.Slice.links(_)), 98)); Bsc.link.there(top, v, 98n, h, {==}))),
    some(Me.Read(v, 0, Kq.At(w, 99)), (%Equal.sym(Nat, U32.to_nat(w), Nat.double(top), num(top, v, h)) : Tn.There(v, U32.add(Gu.U(Sl.Slice.links(_)), 99)); Bsc.link.there(top, v, 99n, h, {==}))))

def at.if(b: Bool, +x: Bool, h: {x == True{} : Bool}) -> {Bool.pick(Bool, b, x, True{}) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

# LEMMA
def done(+top: Nat, +v: Mm.Buffers, hr: Fr.Room(v, top), +h: Bsc.Held(top, v), +no: N.Scan.none(v, Nat.double(top))) -> Kq.Done(v):
  (_, rt) = hr
  +w = U32.from_nat(Nat.double(top))
  %Equal.sym(U32, Kq.Two(v), w, Kq.two.is(v, w, rt)) : {Kq.Whole.at(_, v) == True{} : Bool}
  at.if(Kq.Far(w), Mk.Whole(v, U32.to_nat(w)) && Kq.Long(w, v), K.and.i(Mk.Whole(v, U32.to_nat(w)), Kq.Long(w, v), (%Equal.sym(Nat, U32.to_nat(w), Nat.double(top), num(top, v, h)) : {Mk.Whole(v, _) == True{} : Bool}; whole(v, Nat.double(top), no)), long(top, v, h)))

# LEMMA: two states with the same code where no cell is half moved
def same(+m: Mm.Buffers, +v: Mm.Buffers, +s: Bl.Same3(m, v), +a: Kq.Done(m), +b: Kq.Done(v)) -> Kq.Same3(m, v):
  (s, Equal.trans(Bool, Kq.Whole(v), True{}, Kq.Whole(m), b, Equal.sym(Bool, Kq.Whole(m), True{}, a)))

def or.r(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def sure(+v: Mm.Buffers, +two: Nat, +pc: U32, +h: {Mk.Whole(v, two) == True{} : Bool}) -> {Mk.Sure(v, two, pc) == True{} : Bool}:
  or.r(Mk.Bare(Me.Read(v, 3, pc)), Mk.Whole(v, two), h)

# The frame of a slide lies in the slice of the lane
# ==================================================
#
# lanes_slides.bend asks with Fit that the words of a slide are different words of the slice, and that the host leaves them alone. Here is that for the slot J of any frame, as lanes_scan_fit.bend has it for a scan.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/group.bend as G
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/group.bend as Sl
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn_next.bend as Tn
import ../../Link/proofs/turn_spec.bend as Ts
import ./lanes_scans.bend as Sc
import ./lanes_scan_fit.bend as Sf
import ./lanes_slides.bend as Sd

# the two words that it writes. d: twice the slot
def Two(+d: Nat) -> Sf.Nats():
  [d, 2n+d]

def one.at(+J: Nat) -> {Ls.At(1n+J) == B.Local(U32.from_nat(J), 1) : U32}:
  %Ls.at.place(J, 1n) : {Ls.At(1n+J) == _ : U32}
  %K.add.comm(1n, J) : {Ls.At(1n+J) == Ls.At(_) : U32}
  {==}

def local.two(+J: Nat) -> {Gu.U(2n+Nat.double(J)) == B.Local(U32.from_nat(J), 1) : U32}:
  %one.at(J) : {Gu.U(2n+Nat.double(J)) == _ : U32}
  Equal.sym(U32, Ls.At(1n+J), Gu.U(Nat.double(1n+J)), Ls.at.u(1n+J))

def local.three(+J: Nat) -> {Gu.U(3n+Nat.double(J)) == U32.add(B.Local(U32.from_nat(J), 1), 1) : U32}:
  %one.at(J) : {Gu.U(3n+Nat.double(J)) == U32.add(_, 1) : U32}
  Equal.sym(U32, U32.add(Ls.At(1n+J), 1), Gu.U(1n+Nat.double(1n+J)), Ls.at.next.u(1n+J))

def writes(+J: Nat) -> {Sf.Us(Two(Nat.double(J))) == Sd.Writes(U32.from_nat(J)) : Sc.Vs()}:
  %Sf.local(J) : {Sf.Us(Two(Nat.double(J))) == [_, B.Local(U32.from_nat(J), 1)] : Sc.Vs()}
  %local.two(J) : {Sf.Us(Two(Nat.double(J))) == [Gu.U(Nat.double(J)), _] : Sc.Vs()}
  {==}

def fits.two(+d: Nat, +l: Nat, +g: Li.Le(128n, d), +h: Li.Le(2n+d, l), +f: Nu.Fits(99n+l)) -> Sf.Fits(Two(d)):
  (Nm.fits.le(Nms.n32(), d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), (Nm.fits.le(Nms.n32(), 2n+d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Unit{}))

# a word that is none of the two
def off(+J: Nat, +p: Nat, +fp: Nu.Fits(p), +fs: Sf.Fits(Two(Nat.double(J))), +a: {Nat.is_eq(p, Nat.double(J)) == False{} : Bool}, +b: {Nat.is_eq(p, 2n+Nat.double(J)) == False{} : Bool}) -> Sd.Not(U32.from_nat(J), Gu.U(p)):
  %writes(J) : {Ts.Among(_, Gu.U(p)) == False{} : Bool}
  Sf.among(Two(Nat.double(J)), p, fp, fs, (a, (b, Unit{})))

def low(+c: Nat, +k: Nat, +d: Nat, +g: Li.Le(128n, d), +l: Li.Le(c, 127n)) -> Li.Le(1n+c, Nat.add(k, d)):
  Li.le([c, k, d], [Li.Two{Li.E.k{128n}, Li.E.v{2n}}, Li.Two{Li.E.v{0n}, Li.E.k{127n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (g, (l, Unit{})), {==})

def eq.no(+p: Nat, +c: Nat, +fp: Nu.Fits(p), +fc: Nu.Fits(c), +l: Li.Le(1n+c, p)) -> {U32.is_eq(Gu.U(p), Gu.U(c)) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(Gu.U(p), Gu.U(c)), Nat.is_eq(p, c), False{}, Nu.eq(p, c, fp, fc), Gm.ne.gt(p, c, l))

# the word p is no register of the collector
def free(+p: Nat, +fp: Nu.Fits(p), +a: Li.Le(21n, p), +b: Li.Le(23n, p), +c: Li.Le(25n, p)) -> {Bool.not(Bool.or(U32.is_eq(Gu.U(p), 20), Bool.or(U32.is_eq(Gu.U(p), 22), U32.is_eq(Gu.U(p), 24)))) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(Gu.U(p), 20), False{}, eq.no(p, 20n, fp, {==}, a)) : {Bool.not(Bool.or(_, Bool.or(U32.is_eq(Gu.U(p), 22), U32.is_eq(Gu.U(p), 24)))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gu.U(p), 22), False{}, eq.no(p, 22n, fp, {==}, b)) : {Bool.not(Bool.or(_, U32.is_eq(Gu.U(p), 24))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gu.U(p), 24), False{}, eq.no(p, 24n, fp, {==}, c)) : {Bool.not(_) == True{} : Bool}
  {==}

def both(+a: Bool, +b: Bool, +x: {a == True{} : Bool}, +y: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, x) : {Bool.and(_, b) == True{} : Bool}
  y

def le.of(+c: Nat, +d: Nat, +g: Li.Le(128n, d), +l: Li.Le(c, 128n)) -> Li.Le(c, d):
  K.le.trans(c, 128n, d, l, g)

def le.two(+c: Nat, +d: Nat, +g: Li.Le(128n, d), +l: Li.Le(c, 128n)) -> Li.Le(c, 2n+d):
  K.le.trans(c, d, 2n+d, le.of(c, d, g, l), K.le.right(2n, d))

# LAW fit
def fit.of(+two: Nat, +J: Nat, +g: Li.Le(128n, Nat.double(J)), +h: Li.Le(2n+Nat.double(J), Sl.Slice.links(two)), +f: Nu.Fits(99n+Sl.Slice.links(two)), +fs: Sf.Fits(Two(Nat.double(J))), +f0: Nu.Fits(Nat.double(J)), +f1: Nu.Fits(1n+Nat.double(J)), +f2: Nu.Fits(2n+Nat.double(J)), +f3: Nu.Fits(3n+Nat.double(J))) -> Sd.Fit(two, U32.from_nat(J)):
  +d = Nat.double(J)
  ((both(B.Local.is_free(U32.from_nat(J), 0), B.Local.is_free(U32.from_nat(J), 1),
      (%Sf.local(J) : {Bool.not(Bool.or(U32.is_eq(_, 20), Bool.or(U32.is_eq(_, 22), U32.is_eq(_, 24)))) == True{} : Bool}; free(d, f0, le.of(21n, d, g, {==}), le.of(23n, d, g, {==}), le.of(25n, d, g, {==}))),
      (%local.two(J) : {Bool.not(Bool.or(U32.is_eq(_, 20), Bool.or(U32.is_eq(_, 22), U32.is_eq(_, 24)))) == True{} : Bool}; free(2n+d, f2, le.two(21n, d, g, {==}), le.two(23n, d, g, {==}), le.two(25n, d, g, {==})))),
    ((%Sf.local(J) : {U32.is_eq(_, B.Local(U32.from_nat(J), 1)) == False{} : Bool}; %local.two(J) : {U32.is_eq(Gu.U(Nat.double(J)), _) == False{} : Bool};
        Equal.trans(Bool, U32.is_eq(Gu.U(d), Gu.U(2n+d)), Nat.is_eq(d, 2n+d), False{}, Nu.eq(d, 2n+d, f0, f2), Gm.ne.lt(d, 2n+d, K.le.right(1n, 1n+d)))),
     ((%Sf.local.next(J) : Sd.Not(U32.from_nat(J), _); off(J, 1n+d, f1, fs, Gm.ne.gt(1n+d, d, K.le.refl(1n+d)), Gm.ne.lt(1n+d, 2n+d, K.le.refl(2n+d)))),
      ((%local.three(J) : Sd.Not(U32.from_nat(J), _); off(J, 3n+d, f3, fs, Gm.ne.gt(3n+d, d, K.le.right(2n, 1n+d)), Gm.ne.gt(3n+d, 2n+d, K.le.refl(3n+d)))),
       ((%writes(J) : {Ts.Among(_, 22) == False{} : Bool}; Sf.among(Two(Nat.double(J)), 22n, {==}, fs, (Gm.ne.lt(22n, Nat.double(J), le.of(23n, Nat.double(J), g, {==})), (Gm.ne.lt(22n, 2n+Nat.double(J), le.two(23n, Nat.double(J), g, {==})), Unit{})))),
        ((%writes(J) : {Ts.Among(_, 24) == False{} : Bool}; Sf.among(Two(Nat.double(J)), 24n, {==}, fs, (Gm.ne.lt(24n, Nat.double(J), le.of(25n, Nat.double(J), g, {==})), (Gm.ne.lt(24n, 2n+Nat.double(J), le.two(25n, Nat.double(J), g, {==})), Unit{})))), (%writes(J) : {Ts.Among(_, 0) == False{} : Bool}; Sf.among(Two(Nat.double(J)), 0n, {==}, fs, (Gm.ne.lt(0n, Nat.double(J), le.of(1n, Nat.double(J), g, {==})), (Gm.ne.lt(0n, 2n+Nat.double(J), le.two(1n, Nat.double(J), g, {==})), Unit{})))))))))),
   (Inl{({==}, {==})}, (Inl{({==}, {==})}, ((%Sf.local(J) : Sc.Stays(two, _); Sf.stays(two, Nat.double(J), Nm.fits.le(Nms.n32(), Nat.double(J), 99n+Sl.Slice.links(two), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{39n}, Li.E.v{0n}, (g, Unit{}), {==}), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (h, Unit{}), {==}))),
     ((%Sf.local.next(J) : Sc.Stays(two, _); Sf.stays(two, 1n+Nat.double(J), Nm.fits.le(Nms.n32(), 1n+Nat.double(J), 99n+Sl.Slice.links(two), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{39n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, (g, Unit{}), {==}), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (h, Unit{}), {==}))),
     ((%local.two(J) : Sc.Stays(two, _); Sf.stays(two, 2n+Nat.double(J), Nm.fits.le(Nms.n32(), 2n+Nat.double(J), 99n+Sl.Slice.links(two), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{39n}, Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, (g, Unit{}), {==}), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{3n}, Li.E.v{0n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (h, Unit{}), {==}))),
     ((%local.three(J) : Sc.Stays(two, _); Sf.stays(two, 3n+Nat.double(J), Nm.fits.le(Nms.n32(), 3n+Nat.double(J), 99n+Sl.Slice.links(two), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{3n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{39n}, Li.E.a{Li.E.k{3n}, Li.E.v{0n}}, (g, Unit{}), {==}), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (h, Unit{}), {==}))), Unit{})))))))

def fit(+two: Nat, +J: Nat, +g: Li.Le(128n, Nat.double(J)), +h: Li.Le(2n+Nat.double(J), Sl.Slice.links(two)), +f: Nu.Fits(99n+Sl.Slice.links(two))) -> Sd.Fit(two, U32.from_nat(J)):
  fit.of(two, J, g, h, f, fits.two(Nat.double(J), Sl.Slice.links(two), g, h, f), Nm.fits.le(Nms.n32(), Nat.double(J), 99n+Sl.Slice.links(two), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Nm.fits.le(Nms.n32(), 1n+Nat.double(J), 99n+Sl.Slice.links(two), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Nm.fits.le(Nms.n32(), 2n+Nat.double(J), 99n+Sl.Slice.links(two), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Nm.fits.le(Nms.n32(), 3n+Nat.double(J), 99n+Sl.Slice.links(two), Li.le([Nat.double(J), Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{3n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f))

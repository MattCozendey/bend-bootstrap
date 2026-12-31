# The frame of a scan lies in the slice of the lane
# =================================================
#
# lanes_scans.bend asks with Fit that the words of a scan are different words of the slice, and that the host leaves them alone. Here is that for the slot J of any frame: it is behind the first 64, and the links come after all frames.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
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

def Nats() -> Data:
  List<&2, Nat>

def Us(ns: Nats()) -> Sc.Vs():
  match ns:
    case Nil{}:
      Nil{}
    case Con{n, rest}:
      Con{Gu.U(n), Us(rest)}

def Offs(ns: Nats(), +p: Nat) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{+n, rest}:
      K.P2({Nat.is_eq(p, n) == False{} : Bool}, Offs(rest, p))

def Fits(ns: Nats()) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{+n, rest}:
      K.P2(Nu.Fits(n), Fits(rest))

def Pairs(ns: Nats()) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{+n, +rest}:
      K.P2(Offs(rest, n), Pairs(rest))

def among(ns: Nats(), +p: Nat, +fp: Nu.Fits(p), f: Fits(ns), h: Offs(ns, p)) -> {Ts.Among(Us(ns), Gu.U(p)) == False{} : Bool}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      (+fn, fr) = f
      (+a, b) = h
      %Equal.sym(Bool, U32.is_eq(Gu.U(p), Gu.U(n)), False{}, Equal.trans(Bool, U32.is_eq(Gu.U(p), Gu.U(n)), Nat.is_eq(p, n), False{}, Nu.eq(p, n, fp, fn), a)) : {Bool.or(_, Ts.Among(Us(rest), Gu.U(p))) == False{} : Bool}
      among(rest, p, fp, fr, b)

def differ(ns: Nats(), f: Fits(ns), h: Pairs(ns)) -> {Ts.Differ(Us(ns)) == True{} : Bool}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      (+fn, +fr) = f
      (+a, b) = h
      %Equal.sym(Bool, Ts.Among(Us(rest), Gu.U(n)), False{}, among(rest, n, fn, fr, a)) : {Bool.and(Bool.not(_), Ts.Differ(Us(rest))) == True{} : Bool}
      differ(rest, fr, b)

# d: twice the slot; l: where the links start
def Six(+d: Nat, +l: Nat) -> Nats():
  [d, 24n, 96n+l, 97n+l, 98n+l, 99n+l]

def fits.six(+d: Nat, +l: Nat, +g: Li.Le(128n, d), +h: Li.Le(2n+d, l), +f: Nu.Fits(99n+l)) -> Fits(Six(d, l)):
  (N.fits.le(Nms.n32(), d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f),
    (N.fits.le(Nms.n32(), 24n, 99n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{24n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (g, (h, Unit{})), {==}), f),
    (N.fits.le(Nms.n32(), 96n+l, 99n+l, Li.le([d, l], [], Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Unit{}, {==}), f),
    (N.fits.le(Nms.n32(), 97n+l, 99n+l, Li.le([d, l], [], Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Unit{}, {==}), f),
    (N.fits.le(Nms.n32(), 98n+l, 99n+l, Li.le([d, l], [], Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Unit{}, {==}), f),
    (N.fits.le(Nms.n32(), 99n+l, 99n+l, Li.le([d, l], [], Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Unit{}, {==}), f),
    Unit{}))))))

def differ.six(+d: Nat, +l: Nat, +g: Li.Le(128n, d), +h: Li.Le(2n+d, l), +f: Nu.Fits(99n+l)) -> {Ts.Differ(Us(Con{20n, Con{22n, Six(d, l)}})) == True{} : Bool}:
  differ(Con{20n, Con{22n, Six(d, l)}}, ({==}, ({==}, fits.six(d, l, g, h, f))),
    ((Gm.ne.lt(20n, 22n, Li.le([d, l], [], Li.E.k{21n}, Li.E.k{22n}, Unit{}, {==})),
        (Gm.ne.lt(20n, d, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{21n}, Li.E.v{0n}, (g, Unit{}), {==})),
        (Gm.ne.lt(20n, 24n, Li.le([d, l], [], Li.E.k{21n}, Li.E.k{24n}, Unit{}, {==})),
        (Gm.ne.lt(20n, 96n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{21n}, Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(20n, 97n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{21n}, Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(20n, 98n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{21n}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(20n, 99n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{21n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        Unit{}))))))),
      ((Gm.ne.lt(22n, d, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{23n}, Li.E.v{0n}, (g, Unit{}), {==})),
        (Gm.ne.lt(22n, 24n, Li.le([d, l], [], Li.E.k{23n}, Li.E.k{24n}, Unit{}, {==})),
        (Gm.ne.lt(22n, 96n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{23n}, Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(22n, 97n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{23n}, Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(22n, 98n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{23n}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(22n, 99n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{23n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        Unit{})))))),
      ((Gm.ne.gt(d, 24n, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{25n}, Li.E.v{0n}, (g, Unit{}), {==})),
        (Gm.ne.lt(d, 96n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(d, 97n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(d, 98n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        Unit{}))))),
      ((Gm.ne.lt(24n, 96n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{25n}, Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(24n, 97n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{25n}, Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(24n, 98n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{25n}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(24n, 99n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{25n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        Unit{})))),
      ((Gm.ne.lt(96n+l, 97n+l, Li.le([d, l], [], Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, Unit{}, {==})),
        (Gm.ne.lt(96n+l, 98n+l, Li.le([d, l], [], Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, Unit{}, {==})),
        (Gm.ne.lt(96n+l, 99n+l, Li.le([d, l], [], Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Unit{}, {==})),
        Unit{}))),
      ((Gm.ne.lt(97n+l, 98n+l, Li.le([d, l], [], Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, Unit{}, {==})),
        (Gm.ne.lt(97n+l, 99n+l, Li.le([d, l], [], Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Unit{}, {==})),
        Unit{})),
      ((Gm.ne.lt(98n+l, 99n+l, Li.le([d, l], [], Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Unit{}, {==})),
        Unit{}),
      (Unit{},
      Unit{})))))))))

def off.zero(+d: Nat, +l: Nat, +g: Li.Le(128n, d), +h: Li.Le(2n+d, l), +f: Nu.Fits(99n+l)) -> {Ts.Among(Us(Six(d, l)), Gu.U(0n)) == False{} : Bool}:
  among(Six(d, l), 0n, N.fits.le(Nms.n32(), 0n, 99n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{0n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (g, (h, Unit{})), {==}), f), fits.six(d, l, g, h, f),
    (Gm.ne.lt(0n, d, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (g, Unit{}), {==})),
        (Gm.ne.lt(0n, 24n, Li.le([d, l], [], Li.E.k{1n}, Li.E.k{24n}, Unit{}, {==})),
        (Gm.ne.lt(0n, 96n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(0n, 97n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(0n, 98n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        (Gm.ne.lt(0n, 99n+l, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (g, (h, Unit{})), {==})),
        Unit{})))))))

def off.one(+d: Nat, +l: Nat, +g: Li.Le(128n, d), +h: Li.Le(2n+d, l), +f: Nu.Fits(99n+l)) -> {Ts.Among(Us(Six(d, l)), Gu.U(1n+d)) == False{} : Bool}:
  among(Six(d, l), 1n+d, N.fits.le(Nms.n32(), 1n+d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), fits.six(d, l, g, h, f),
    (Gm.ne.gt(1n+d, d, Li.le([d, l], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==})),
        (Gm.ne.gt(1n+d, 24n, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{25n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, (g, Unit{}), {==})),
        (Gm.ne.lt(1n+d, 96n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(1n+d, 97n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(1n+d, 98n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(1n+d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        Unit{})))))))

def off.four(+d: Nat, +l: Nat, +g: Li.Le(128n, d), +h: Li.Le(2n+d, l), +f: Nu.Fits(99n+l)) -> {Ts.Among(Us(Six(d, l)), Gu.U(4n+d)) == False{} : Bool}:
  among(Six(d, l), 4n+d, N.fits.le(Nms.n32(), 4n+d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), fits.six(d, l, g, h, f),
    (Gm.ne.gt(4n+d, d, Li.le([d, l], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, Unit{}, {==})),
        (Gm.ne.gt(4n+d, 24n, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{25n}, Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, (g, Unit{}), {==})),
        (Gm.ne.lt(4n+d, 96n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{5n}, Li.E.v{0n}}, Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(4n+d, 97n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{5n}, Li.E.v{0n}}, Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(4n+d, 98n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{5n}, Li.E.v{0n}}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(4n+d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{5n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        Unit{})))))))

def off.five(+d: Nat, +l: Nat, +g: Li.Le(128n, d), +h: Li.Le(2n+d, l), +f: Nu.Fits(99n+l)) -> {Ts.Among(Us(Six(d, l)), Gu.U(5n+d)) == False{} : Bool}:
  among(Six(d, l), 5n+d, N.fits.le(Nms.n32(), 5n+d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{5n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), fits.six(d, l, g, h, f),
    (Gm.ne.gt(5n+d, d, Li.le([d, l], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{5n}, Li.E.v{0n}}, Unit{}, {==})),
        (Gm.ne.gt(5n+d, 24n, Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{25n}, Li.E.a{Li.E.k{5n}, Li.E.v{0n}}, (g, Unit{}), {==})),
        (Gm.ne.lt(5n+d, 96n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(5n+d, 97n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(5n+d, 98n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        (Gm.ne.lt(5n+d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==})),
        Unit{})))))))

# The words
# ---------

def local(+J: Nat) -> {Gu.U(Nat.double(J)) == B.Local(U32.from_nat(J), 0) : U32}:
  %Ls.at.place(J, 0n) : {Gu.U(Nat.double(J)) == _ : U32}
  %Equal.sym(Nat, Nat.add(J, 0n), J, K.add.zero(J)) : {Gu.U(Nat.double(J)) == Ls.At(_) : U32}
  Equal.sym(U32, Ls.At(J), Gu.U(Nat.double(J)), Ls.at.u(J))

def local.next(+J: Nat) -> {Gu.U(1n+Nat.double(J)) == U32.add(B.Local(U32.from_nat(J), 0), 1) : U32}:
  %local(J) : {Gu.U(1n+Nat.double(J)) == U32.add(_, 1) : U32}
  %Ls.at.u(J) : {Gu.U(1n+Nat.double(J)) == U32.add(_, 1) : U32}
  Equal.sym(U32, U32.add(Ls.At(J), 1), Gu.U(1n+Nat.double(J)), Ls.at.next.u(J))

def two.at(+J: Nat) -> {Ls.At(2n+J) == B.Local(U32.from_nat(J), 2) : U32}:
  %Ls.at.place(J, 2n) : {Ls.At(2n+J) == _ : U32}
  %K.add.comm(2n, J) : {Ls.At(2n+J) == Ls.At(_) : U32}
  {==}

def local.two(+J: Nat) -> {Gu.U(4n+Nat.double(J)) == B.Local(U32.from_nat(J), 2) : U32}:
  %two.at(J) : {Gu.U(4n+Nat.double(J)) == _ : U32}
  Equal.sym(U32, Ls.At(2n+J), Gu.U(Nat.double(2n+J)), Ls.at.u(2n+J))

def local.three(+J: Nat) -> {Gu.U(5n+Nat.double(J)) == U32.add(B.Local(U32.from_nat(J), 2), 1) : U32}:
  %two.at(J) : {Gu.U(5n+Nat.double(J)) == U32.add(_, 1) : U32}
  Equal.sym(U32, U32.add(Ls.At(2n+J), 1), Gu.U(1n+Nat.double(2n+J)), Ls.at.next.u(2n+J))

def link(+l: Nat, +c: Nat) -> {Gu.U(Nat.add(c, l)) == U32.add(Gu.U(l), Gu.U(c)) : U32}:
  %K.add.comm(l, c) : {Gu.U(_) == U32.add(Gu.U(l), Gu.U(c)) : U32}
  Gu.nat(l, c)

def writes(+J: Nat, +two: Nat) -> {Us(Six(Nat.double(J), Sl.Slice.links(two))) == Ts.Writes(U32.from_nat(J), Sc.Rel(two)) : Sc.Vs()}:
  +l = Sl.Slice.links(two)
  %local(J) : {Us(Six(Nat.double(J), l)) == [_, 24, Ts.Follow(Sc.Rel(two)), Ts.Many(Sc.Rel(two)), Ts.From(Sc.Rel(two)), Ts.Into(Sc.Rel(two))] : Sc.Vs()}
  %link(l, 96n) : {Us(Six(Nat.double(J), l)) == [Gu.U(Nat.double(J)), 24, _, Ts.Many(Sc.Rel(two)), Ts.From(Sc.Rel(two)), Ts.Into(Sc.Rel(two))] : Sc.Vs()}
  %link(l, 97n) : {Us(Six(Nat.double(J), l)) == [Gu.U(Nat.double(J)), 24, Gu.U(96n+l), _, Ts.From(Sc.Rel(two)), Ts.Into(Sc.Rel(two))] : Sc.Vs()}
  %link(l, 98n) : {Us(Six(Nat.double(J), l)) == [Gu.U(Nat.double(J)), 24, Gu.U(96n+l), Gu.U(97n+l), _, Ts.Into(Sc.Rel(two))] : Sc.Vs()}
  %link(l, 99n) : {Us(Six(Nat.double(J), l)) == [Gu.U(Nat.double(J)), 24, Gu.U(96n+l), Gu.U(97n+l), Gu.U(98n+l), _] : Sc.Vs()}
  {==}

# a word of the slice from 39 on is one that the host leaves alone
def stays(+two: Nat, +p: Nat, +f: Nu.Fits(p), +a: Li.Le(39n, p), +b: Li.Le(1n+p, Sl.Slice.size(two))) -> Sc.Stays(two, Gu.U(p)):
  Inr{((%Equal.sym(Nat, U32.to_nat(Gu.U(p)), p, Nu.to(p, f)) : Li.Le(39n, _); a), (%Equal.sym(Nat, U32.to_nat(Gu.U(p)), p, Nu.to(p, f)) : Gc.Lt(_, Sl.Slice.size(two)); K.le.lt(p, Sl.Slice.size(two), b)))}

# LAW fit
def fit(+two: Nat, +J: Nat, +g: Li.Le(128n, Nat.double(J)), +h: Li.Le(2n+Nat.double(J), Sl.Slice.links(two)), +f: Nu.Fits(99n+Sl.Slice.links(two))) -> Sc.Fit(two, U32.from_nat(J)):
  +l = Sl.Slice.links(two)
  +d = Nat.double(J)
  +w = writes(J, two)
  (((%w : {Ts.Differ(Con{20, Con{22, _}}) == True{} : Bool}; differ.six(d, l, g, h, f)),
      ((%w : {Ts.Among(_, B.Local(U32.from_nat(J), 2)) == False{} : Bool}; %local.two(J) : {Ts.Among(Us(Six(d, l)), _) == False{} : Bool}; off.four(d, l, g, h, f)),
       ((%w : {Ts.Among(_, U32.add(B.Local(U32.from_nat(J), 2), 1)) == False{} : Bool}; %local.three(J) : {Ts.Among(Us(Six(d, l)), _) == False{} : Bool}; off.five(d, l, g, h, f)),
        (%w : {Ts.Among(_, U32.add(B.Local(U32.from_nat(J), 0), 1)) == False{} : Bool}; %local.next(J) : {Ts.Among(Us(Six(d, l)), _) == False{} : Bool}; off.one(d, l, g, h, f))))),
    ((Inl{({==}, {==})}, (Inl{({==}, {==})}, (Inl{({==}, {==})},
      ((%local(J) : Sc.Stays(two, _); stays(two, d, N.fits.le(Nms.n32(), d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{39n}, Li.E.v{0n}, (g, Unit{}), {==}), Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (h, Unit{}), {==}))),
      ((%local.next(J) : Sc.Stays(two, _); stays(two, 1n+d, N.fits.le(Nms.n32(), 1n+d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{39n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, (g, Unit{}), {==}), Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (h, Unit{}), {==}))),
      ((%local.two(J) : Sc.Stays(two, _); stays(two, 4n+d, N.fits.le(Nms.n32(), 4n+d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{39n}, Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, (g, Unit{}), {==}), Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{5n}, Li.E.v{0n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (h, Unit{}), {==}))),
      ((%local.three(J) : Sc.Stays(two, _); stays(two, 5n+d, N.fits.le(Nms.n32(), 5n+d, 99n+l, Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{5n}, Li.E.v{0n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (h, Unit{}), {==}), f), Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}], Li.E.k{39n}, Li.E.a{Li.E.k{5n}, Li.E.v{0n}}, (g, Unit{}), {==}), Li.le([d, l], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (h, Unit{}), {==}))),
      ((%link(l, 96n) : Sc.Stays(two, _); stays(two, 96n+l, N.fits.le(Nms.n32(), 96n+l, 99n+l, Li.le([d, l], [], Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Unit{}, {==}), f), Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{39n}, Li.E.a{Li.E.k{96n}, Li.E.v{1n}}, (g, (h, Unit{})), {==}), Li.le([d, l], [], Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Unit{}, {==}))),
      ((%link(l, 97n) : Sc.Stays(two, _); stays(two, 97n+l, N.fits.le(Nms.n32(), 97n+l, 99n+l, Li.le([d, l], [], Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Unit{}, {==}), f), Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{39n}, Li.E.a{Li.E.k{97n}, Li.E.v{1n}}, (g, (h, Unit{})), {==}), Li.le([d, l], [], Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Unit{}, {==}))),
      ((%link(l, 98n) : Sc.Stays(two, _); stays(two, 98n+l, N.fits.le(Nms.n32(), 98n+l, 99n+l, Li.le([d, l], [], Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Unit{}, {==}), f), Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{39n}, Li.E.a{Li.E.k{98n}, Li.E.v{1n}}, (g, (h, Unit{})), {==}), Li.le([d, l], [], Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Unit{}, {==}))),
      ((%link(l, 99n) : Sc.Stays(two, _); stays(two, 99n+l, N.fits.le(Nms.n32(), 99n+l, 99n+l, Li.le([d, l], [], Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, Unit{}, {==}), f), Li.le([d, l], [Li.Two{Li.E.k{128n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{39n}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (g, (h, Unit{})), {==}), Li.le([d, l], [], Li.E.a{Li.E.k{100n}, Li.E.v{1n}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Unit{}, {==}))),
       Unit{}))))))))))),
     (%w : {Ts.Among(_, 0) == False{} : Bool}; off.zero(d, l, g, h, f))))

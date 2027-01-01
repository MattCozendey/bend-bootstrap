# The words that a lane reads before it says a word again
# =======================================================
#
# For ./lanes_touch_start.bend. The own links of a lane, and the epoch that the first lane told: they are in the zones of the lane, and the start of a dispatch (N.Started) does not change them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/board_zoned.bend as Bz
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/writes.bend as W
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_words.bend as Wd
import ./lanes_now.bend as N
import ./lanes_open_now.bend as On
import ./lanes_echo_touched.bend as Et
import ./lanes_touch_say.bend as Ts
import ./lanes_touch_opens.bend as To

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def At(+l: Nat, +two: Nat, +i: Nat) -> Nat:
  Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))

def at.fits(+l: Nat, +two: Nat, +i: Nat, +f30: Wd.Fits(two), +lt: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n)) -> Yes(Nu.fits(Nm.n32(), At(l, two, i))):
  +m = Nat.mul(64n, Sl.Slice.size(two))
  +j = At(l, two, i)
  Nu.fits.le(Nm.n32(), j, m, K.le.trans(j, 1n+j, m, K.le.succ(j, j, K.le.refl(j)), Ls.inside(l, two, Nat.add(Sl.Slice.links(two), i), lt, Wd.links.in(two, i, hi))), Nu.fits.more(Nm.n30(), 2n, m, f30))

def at.nat(+l: Nat, +two: Nat, +i: Nat, +f30: Wd.Fits(two), +lt: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n)) -> {U32.to_nat(Gr.U(At(l, two, i))) == At(l, two, i) : Nat}:
  Et.number(At(l, two, i), at.fits(l, two, i, f30, lt, hi))

def at.high(+l: Nat, +two: Nat, +i: Nat) -> Gc.Le(128n, At(l, two, i)):
  +r = Nat.add(Sl.Slice.links(two), i)
  K.le.trans(128n, r, At(l, two, i), K.le.add(128n, Nat.add(Nat.mul(32n, two), i)), K.le.right(Nat.mul(l, Sl.Slice.size(two)), r))

# The start of the dispatch
# -------------------------

def not.low(b: Bool, +x: U32, +c: U32, +n: Nat, +e: {U32.is_eq(x, c) == b : Bool}, +xn: {U32.to_nat(x) == n : Nat}, +h: Gc.Le(1n+U32.to_nat(c), n)) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +q = {(%Q.eq.of(x, c, e) : {U32.to_nat(_) == n : Nat}; xn) : {U32.to_nat(c) == n : Nat}}
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_eq(n, n), True{}, Equal.sym(Bool, Nat.is_eq(n, n), False{}, (%q : {Nat.is_eq(_, n) == False{} : Bool}; K.lt.ne(U32.to_nat(c), n, K.le.lt(U32.to_nat(c), n, h)))), K.eq.refl(n)))

def apart(+x: U32, +c: U32, +n: Nat, +xn: {U32.to_nat(x) == n : Nat}, +h: Gc.Le(1n+U32.to_nat(c), n)) -> {W.Apart(0, c, 0, x) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x, c), False{}, not.low(U32.is_eq(x, c), x, c, n, {==}, xn, h)) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}
  {==}

def started(+two: Nat, +bs: Mm.Buffers, +l: Nat, +i: Nat, +f30: Wd.Fits(two), +lt: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n)) -> {Bt.Slot(N.Started(two, bs), two, l, i) == Bt.Slot(bs, two, l, i) : Mu()}:
  +n = At(l, two, i)
  +xn = {at.nat(l, two, i, f30, lt, hi) : {U32.to_nat(Gr.U(n)) == n : Nat}}
  +h = {at.high(l, two, i) : Gc.Le(128n, n)}
  On.other(two, bs, 0, Gr.U(n), apart(Gr.U(n), 34, n, xn, K.le.trans(35n, 128n, n, {==}, h)), apart(Gr.U(n), 38, n, xn, K.le.trans(39n, 128n, n, {==}, h)))

# Their zones
# -----------

def own(+l: Nat, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +i: Nat, +v: Bool, +f30: Wd.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +hi: Li.Le(1n+i, 128n), +h: Yes(Co.Four(i))) -> Yes(Zo.Zones.have(Bz.Zs(two, l, b, w, code, arr, xs), T.Touch{v, 0, Gr.U(At(l, two, i))})):
  Dd.control(l, two, b, w, code, arr, xs, T.Touch{v, 0, Gr.U(At(l, two, i))}, Co.links(l, two, b, w, i, v, Gr.U(At(l, two, i)), at.nat(l, two, i, f30, K.lt.le(l, 64n, o), hi), o, h))

def told.free(b: Bool, +w: U32) -> Co.Has(C.Links(0n, b, w), To.One(b), 0n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def told(+l: Nat, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +f30: Wd.Fits(two)) -> Yes(Zo.Zones.have(Bz.Zs(two, l, b, w, code, arr, xs), T.Touch{False{}, 0, Gr.U(At(0n, two, To.One(b)))})):
  +i = To.One(b)
  Dd.control(l, two, b, w, code, arr, xs, T.Touch{False{}, 0, Gr.U(At(0n, two, i))}, Co.said(0n, l, two, b, w, i, Gr.U(At(0n, two, i)), at.nat(0n, two, i, f30, {==}, To.one.low(b)), {==}, told.free(b, w)))

# what the lane reads: its echo, the epoch that it knows, and the epoch that the first lane told
def Reads(+l: Nat, +two: Nat, +b: Bool) -> T.Touches():
  [T.Touch{False{}, 0, Gr.U(At(l, two, 104n))}, T.Touch{False{}, 0, Gr.U(At(l, two, 47n))}, T.Touch{False{}, 0, Gr.U(At(0n, two, To.One(b)))}]

def reads(+l: Nat, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +f30: Wd.Fits(two), +o: Yes(Nat.is_lt(l, 64n))) -> Zo.Inside(Reads(l, two, b), Bz.Zs(two, l, b, w, code, arr, xs)):
  (own(l, two, b, w, code, arr, xs, 104n, False{}, f30, o, {==}, {==}), (own(l, two, b, w, code, arr, xs, 47n, False{}, f30, o, {==}, {==}), (told(l, two, b, w, code, arr, xs, f30), Unit{})))

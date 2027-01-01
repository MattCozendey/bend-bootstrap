# lanes: the words before and after the way back, in the slice of the first lane
# ==============================================================================
#
# Turn.law of lanes_home_turn.bend speaks of words that it names. Here they are the words that are there, and what each word of the slice and of the memory is when the lane has saved its words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/stores.bend as Sx
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/back_text.bend as Y
import ../../Machine/proofs/back_flat_text.bend as Hf
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../Link/proofs/frames.bend as Fr
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_lane.bend as La
import ./lanes_home_turn.bend as H
import ./lanes_home_turn_proof.bend as Hq

# The words that are there
# ------------------------

def val(+bs: Mm.Buffers, +b: U32, +i: U32) -> U32:
  Maybe.default(&2, U32, Me.Read(bs, b, i), 0)

def Is(+bs: Mm.Buffers, +b: U32, +i: U32) -> Data:
  {Me.Read(bs, b, i) == Some{val(bs, b, i)} : Maybe<&2, U32>}

def is.of(m: Maybe<&2, U32>, +x: U32, e: {m == Some{x} : Maybe<&2, U32>}) -> {m == Some{Maybe.default(&2, U32, m, 0)} : Maybe<&2, U32>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(U32, ({None{} == Some{0} : Maybe<&2, U32>}), x, e)

def there.is(+bs: Mm.Buffers, +b: U32, +i: U32, h: Hp.Ex(U32, x => {Me.Read(bs, b, i) == Some{x} : Maybe<&2, U32>})) -> Is(bs, b, i):
  match h:
    case (+x, e):
      is.of(Me.Read(bs, b, i), x, e)

# a word that is said is this one
def val.eq(+bs: Mm.Buffers, +b: U32, +i: U32, +x: U32, e: {Me.Read(bs, b, i) == Some{x} : Maybe<&2, U32>}) -> {val(bs, b, i) == x : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Me.Read(bs, b, i), Some{x}, e)

def ctl(+bs: Mm.Buffers, +i: U32) -> U32:
  val(bs, 0, i)

def link(+bs: Mm.Buffers, +two: Nat, +i: U32) -> U32:
  val(bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), i))

# the word i of the frame of the call
def frm(+bs: Mm.Buffers, +two: Nat, +i: U32) -> U32:
  val(bs, 0, A.Addr(H.Areas(Ln.Halves(two), two), 0, 2n, i))

def Olds.of(+bs: Mm.Buffers, +two: Nat) -> H.Olds:
  H.Olds{link(bs, two, G.At.short()), link(bs, two, G.At.last()), link(bs, two, G.At.park()), link(bs, two, G.At.solo()), link(bs, two, 17), link(bs, two, G.At.epoch()), link(bs, two, G.At.mode()), link(bs, two, G.At.ground()), link(bs, two, G.At.hole()), link(bs, two, G.At.echo()), link(bs, two, G.At.used()), link(bs, two, U32.inc(G.At.used())), link(bs, two, G.At.away.now()), link(bs, two, G.At.back()), link(bs, two, U32.add(G.At.back(), 1)), link(bs, two, U32.add(G.At.back(), 2)), link(bs, two, U32.add(G.At.back(), 3)), link(bs, two, U32.add(G.At.back(), 4)), link(bs, two, U32.add(G.At.back(), 5)), ctl(bs, G.Host.stops()), ctl(bs, G.Reg.start()), ctl(bs, G.Reg.lim()), ctl(bs, 16), ctl(bs, 18), ctl(bs, G.Reg.slide()), ctl(bs, G.Reg.old()), ctl(bs, G.Reg.gaps()), ctl(bs, 20), ctl(bs, 22), ctl(bs, 23), ctl(bs, 24), ctl(bs, 26), ctl(bs, 27), frm(bs, two, 0), frm(bs, two, 1), frm(bs, two, 2), frm(bs, two, 3)}

def Saves.of(+bs: Mm.Buffers, +two: Nat) -> H.Saves:
  H.Saves{A.Num{ctl(bs, 6)}, A.Num{ctl(bs, 7)}, A.Num{ctl(bs, 8)}, A.Num{ctl(bs, 9)}, A.Num{ctl(bs, 10)}, A.Num{link(bs, two, 20)}, A.Num{link(bs, two, 21)}, A.Num{link(bs, two, 22)}, A.Num{link(bs, two, 44)}, A.Num{link(bs, two, 45)}, A.Num{link(bs, two, G.At.ready())}, A.Num{val(bs, 1, 128)}, A.Num{val(bs, 1, 2046)}}

# They can be read
# ----------------

# control has 64 slices
def Long(+two: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Gc.And({Wr.Size(bs, 0) == Some{n} : Maybe<&2, U32>}, Gc.And({Nu.fits(Nm.n30(), U32.to_nat(n)) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(n)))))

def small(+two: Nat, +bs: Mm.Buffers, h: Long(two, bs)) -> Sw.Small(two):
  match h:
    case (+n, (_, (_, c))):
      Sw.small(two, n, c)

def one.of(+z: Nat) -> Gc.Le(z, Nat.add(Nat.mul(64n, z), 64n)):
  Li.lin([z], [], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.k{64n}}, {==}, {==})

def there(+two: Nat, +bs: Mm.Buffers, +q: Nat, +hp: Gc.Le(1n+q, Sl.Slice.size(two)), h: Long(two, bs)) -> Is(bs, 0, Gr.U(q)):
  match h:
    case (+n, (+a, (+b, +c))):
      +z = Sl.Slice.size(two)
      +k = {U32.to_nat(n) : Nat}
      +lt = {K.le.trans(1n+q, z, k, hp, K.le.trans(z, Nat.add(Nat.mul(64n, z), 64n), k, one.of(z), c)) : Gc.Le(1n+q, k)}
      +le = {K.le.trans(q, 1n+q, k, K.le.succ(q, q, K.le.refl(q)), lt) : Gc.Le(q, k)}
      there.is(bs, 0, Gr.U(q), Sw.has.there(Mm.Buffers.at(bs, 0), Gr.U(q), n, a, K.and.i(U32.is_lt(Gr.U(q), 1073741824), U32.is_lt(Gr.U(q), n), Fr.lt.pow30(q, Nu.fits.le(Nm.n30(), q, k, le, b)),
        (%Equal.sym(U32, n, Gr.U(k), Fn.of(n)) : {U32.is_lt(Gr.U(q), _) == True{} : Bool}; Sv.u.lt(q, k, Nu.fits.le(Nm.n32(), q, k, le, Nt.to.fits(n)), Nt.to.fits(n), K.le.lt(q, k, lt))))))

# the areas of Turn.law are those of the first slice
def addr.link(+two: Nat, +i: U32) -> {A.Addr(H.Areas(Ln.Halves(two), two), 0, 1n, i) == U32.add(Gr.U(Sl.Slice.links(two)), i) : U32}:
  %Ln.halves(two) : {A.Addr(H.Areas(Ln.Halves(two), two), 0, 1n, i) == U32.add(Gr.U(_), i) : U32}
  Gr.zero.l(U32.add(Gr.U(Nat.double(Ln.Halves(two))), i))

def link.is(+two: Nat, +bs: Mm.Buffers, +q: Nat, +hq: Gc.Le(1n+q, 128n), +h: Long(two, bs)) -> Is(bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q))):
  %Gr.nat(Sl.Slice.links(two), q) : Is(bs, 0, _)
  there(two, bs, Nat.add(Sl.Slice.links(two), q), Sl.link.word(two, q, hq), h)

def link.at(+two: Nat, +bs: Mm.Buffers, +q: Nat, +hq: Gc.Le(1n+q, 128n), +h: Long(two, bs)) -> {Me.Read(bs, 0, A.Addr(H.Areas(Ln.Halves(two), two), 0, 1n, Gr.U(q))) == Some{link(bs, two, Gr.U(q))} : Maybe<&2, U32>}:
  %Equal.sym(U32, A.Addr(H.Areas(Ln.Halves(two), two), 0, 1n, Gr.U(q)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), addr.link(two, Gr.U(q))) : {Me.Read(bs, 0, _) == Some{link(bs, two, Gr.U(q))} : Maybe<&2, U32>}
  link.is(two, bs, q, hq, h)

def ctl.at(+two: Nat, +bs: Mm.Buffers, +q: Nat, +hq: Gc.Le(1n+q, 128n), +h: Long(two, bs)) -> Is(bs, 0, Gr.U(q)):
  there(two, bs, q, K.le.trans(1n+q, 128n, Sl.Slice.size(two), hq, {==}), h)

def frm.le(+two: Nat) -> Gc.Le(Nat.add(Nat.double(Nat.add(64n, two)), 4n), Nat.add(4n, Sl.Slice.links(two))):
  %Li.twice(two) : Gc.Le(Nat.add(Nat.add(128n, _), 4n), Nat.add(4n, Sl.Slice.links(two)))
  Li.lin([two], [], Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==})

def frm.in(+two: Nat, +i: Nat, +l: Gc.Le(1n+i, 4n)) -> Gc.Le(1n+Nat.add(Nat.double(Nat.add(64n, two)), i), Sl.Slice.size(two)):
  Li.lin([Nat.double(Nat.add(64n, two)), i, Sl.Slice.links(two)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{2n}}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, {==}, (l, (frm.le(two), {==})))

def frm.at(+two: Nat, +bs: Mm.Buffers, +i: Nat, +l: Gc.Le(1n+i, 4n), +h: Long(two, bs)) -> Is(bs, 0, A.Addr(H.Areas(Ln.Halves(two), two), 0, 2n, Gr.U(i))):
  %Equal.sym(U32, A.Addr(H.Areas(Ln.Halves(two), two), 0, 2n, Gr.U(i)), U32.add(Gr.U(Nat.double(Nat.add(64n, two))), Gr.U(i)), Gr.zero.l(U32.add(Gr.U(Nat.double(Nat.add(64n, two))), Gr.U(i)))) : Is(bs, 0, _)
  %Gr.nat(Nat.double(Nat.add(64n, two)), i) : Is(bs, 0, _)
  there(two, bs, Nat.add(Nat.double(Nat.add(64n, two)), i), frm.in(two, i, l), h)

# a word that has at most 4 times as many as the slice
def fits.of(+two: Nat, +bs: Mm.Buffers, +x: Nat, +le: Gc.Le(x, Sl.Slice.size(two)), h: Long(two, bs)) -> {Nu.fits(Nm.n32(), Nat.double(Nat.double(x))) == True{} : Bool}:
  match h:
    case (+n, (_, (_, +c))):
      +z = Sl.Slice.size(two)
      Nu.fits.le(Nm.n32(), Nat.double(Nat.double(x)), U32.to_nat(n), K.le.trans(Nat.double(Nat.double(x)), Nat.add(Nat.mul(64n, z), 64n), U32.to_nat(n),
        (%Li.ev.ex(Li.E.d{Li.E.d{Li.E.v{0n}}}, [x]) : Gc.Le(_, Nat.add(Nat.mul(64n, z), 64n)); Li.lin([x, z], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.E.ex(Li.E.d{Li.E.d{Li.E.v{0n}}}), Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{64n}}, {==}, (le, {==}))), c), Nt.to.fits(n))

def links.end(+two: Nat) -> Gc.Le(A.End(Ln.Halves(two), 128), Sl.Slice.size(two)):
  %Equal.sym(Nat, Nat.double(Ln.Halves(two)), Sl.Slice.links(two), Ln.halves(two)) : Gc.Le(Nat.add(_, 128n), Sl.Slice.size(two))
  %K.add.comm(128n, Sl.Slice.links(two)) : Gc.Le(_, Sl.Slice.size(two))
  K.le.refl(Sl.Slice.size(two))

def frm.end(+two: Nat) -> Gc.Le(A.End(Nat.add(64n, two), 4), Sl.Slice.size(two)):
  K.le.trans(Nat.add(Nat.double(Nat.add(64n, two)), 4n), Nat.add(4n, Sl.Slice.links(two)), Sl.Slice.size(two), frm.le(two), Li.lin([Sl.Slice.links(two)], [], Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, {==}, {==}))

# the frame ends before the links, when a frame has 2 words or more
def frm.links(+two: Nat, +t: Gc.Le(2n, two)) -> Gc.Le(A.End(Nat.add(64n, two), 4), Nat.double(Ln.Halves(two))):
  %Equal.sym(Nat, Nat.double(Ln.Halves(two)), Sl.Slice.links(two), Ln.halves(two)) : Gc.Le(A.End(Nat.add(64n, two), 4), _)
  %Li.twice(two) : Gc.Le(Nat.add(Nat.add(128n, _), 4n), Sl.Slice.links(two))
  Li.lin([two], [Li.Hy{2n, Li.Ex.k{2n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, {==}, (t, {==}))

def or.r(+a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  %Equal.sym(Bool, b, True{}, h) : {(a || _) == True{} : Bool}
  K.or.t(a)

def or.l(+a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {(_ || b) == True{} : Bool}
  {==}

def M() -> A.Area:
  A.Area{True{}, 0n, 128}

def Lk(+two: Nat) -> A.Area:
  A.Area{True{}, Ln.Halves(two), 128}

def Fm(+two: Nat) -> A.Area:
  A.Area{True{}, Nat.add(64n, two), 4}

def Wt() -> A.Area:
  A.Area{False{}, 64n, 1920}

def f0() -> A.Area.fits(M()):
  ({==}, {==})

def f1(+two: Nat, +bs: Mm.Buffers, +h: Long(two, bs)) -> A.Area.fits(Lk(two)):
  (fits.of(two, bs, A.End(Ln.Halves(two), 128), links.end(two), h), {==})

def f2(+two: Nat, +bs: Mm.Buffers, +h: Long(two, bs)) -> A.Area.fits(Fm(two)):
  (fits.of(two, bs, A.End(Nat.add(64n, two), 4), frm.end(two), h), {==})

def f3() -> A.Area.fits(Wt()):
  ({==}, {==})

def a01(+two: Nat) -> {A.Area.apart(M(), Lk(two)) == True{} : Bool}:
  or.l(Nat.is_le(128n, Nat.double(Ln.Halves(two))), Nat.is_le(Nat.add(Nat.double(Ln.Halves(two)), 128n), 0n), K.le.add(128n, Nat.double(Nat.mul(16n, two))))

def a02(+two: Nat) -> {A.Area.apart(M(), Fm(two)) == True{} : Bool}:
  or.l(Nat.is_le(128n, Nat.double(Nat.add(64n, two))), Nat.is_le(Nat.add(Nat.double(Nat.add(64n, two)), 4n), 0n), K.le.add(128n, Nat.double(two)))

def a03() -> {A.Area.apart(M(), Wt()) == True{} : Bool}:
  {==}

def a12(+two: Nat, +t: Gc.Le(2n, two)) -> {A.Area.apart(Lk(two), Fm(two)) == True{} : Bool}:
  or.r(Nat.is_le(A.End(Ln.Halves(two), 128), Nat.double(Nat.add(64n, two))), Nat.is_le(A.End(Nat.add(64n, two), 4), Nat.double(Ln.Halves(two))), frm.links(two, t))

def a13(+two: Nat) -> {A.Area.apart(Lk(two), Wt()) == True{} : Bool}:
  {==}

def a23(+two: Nat) -> {A.Area.apart(Fm(two), Wt()) == True{} : Bool}:
  {==}

# LEMMA
def fine(+two: Nat, +bs: Mm.Buffers, +t: Gc.Le(2n, two), +h: Long(two, bs)) -> A.Areas.fine(H.Areas(Ln.Halves(two), two)):
  (f0(), ((a01(two), (a02(two), (a03(), Unit{}))), (f1(two, bs, h), ((a12(two, t), (a13(two), Unit{})), (f2(two, bs, h), ((a23(two), Unit{}), (f3(), (Unit{}, Unit{}))))))))

# LEMMA all: these are all words that Turn.law asks for
def all(+two: Nat, +bs: Mm.Buffers, +h: Long(two, bs), +s0: {Me.Read(bs, 0, 0) == Some{0} : Maybe<&2, U32>}, +r54: {Me.Read(bs, 0, 54) == Some{8192} : Maybe<&2, U32>}, +w0: Is(bs, 1, 128), +w1: Is(bs, 1, 2046)) -> V.All(H.All(Saves.of(bs, two), H.Words(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 0, bs):
  ((s0, {==}), ((r54, {==}), ((ctl.at(two, bs, 6n, {==}, h), {==}), ((ctl.at(two, bs, 7n, {==}, h), {==}), ((ctl.at(two, bs, 8n, {==}, h), {==}), ((ctl.at(two, bs, 9n, {==}, h), {==}), ((ctl.at(two, bs, 10n, {==}, h), {==}), ((link.at(two, bs, 20n, {==}, h), {==}), ((link.at(two, bs, 21n, {==}, h), {==}), ((link.at(two, bs, 22n, {==}, h), {==}), ((link.at(two, bs, 44n, {==}, h), {==}), ((link.at(two, bs, 45n, {==}, h), {==}), ((link.at(two, bs, 103n, {==}, h), {==}), ((w0, {==}), ((w1, {==}), ((link.at(two, bs, 89n, {==}, h), {==}), ((link.at(two, bs, 127n, {==}, h), {==}), ((link.at(two, bs, 119n, {==}, h), {==}), ((link.at(two, bs, 122n, {==}, h), {==}), ((link.at(two, bs, 17n, {==}, h), {==}), ((link.at(two, bs, 47n, {==}, h), {==}), ((link.at(two, bs, 49n, {==}, h), {==}), ((link.at(two, bs, 124n, {==}, h), {==}), ((link.at(two, bs, 125n, {==}, h), {==}), ((link.at(two, bs, 104n, {==}, h), {==}), ((link.at(two, bs, 80n, {==}, h), {==}), ((link.at(two, bs, 81n, {==}, h), {==}), ((link.at(two, bs, 84n, {==}, h), {==}), ((link.at(two, bs, 58n, {==}, h), {==}), ((link.at(two, bs, 59n, {==}, h), {==}), ((link.at(two, bs, 60n, {==}, h), {==}), ((link.at(two, bs, 61n, {==}, h), {==}), ((link.at(two, bs, 62n, {==}, h), {==}), ((link.at(two, bs, 63n, {==}, h), {==}), ((ctl.at(two, bs, 12n, {==}, h), {==}), ((ctl.at(two, bs, 40n, {==}, h), {==}), ((ctl.at(two, bs, 50n, {==}, h), {==}), ((ctl.at(two, bs, 16n, {==}, h), {==}), ((ctl.at(two, bs, 18n, {==}, h), {==}), ((ctl.at(two, bs, 56n, {==}, h), {==}), ((ctl.at(two, bs, 42n, {==}, h), {==}), ((ctl.at(two, bs, 44n, {==}, h), {==}), ((ctl.at(two, bs, 20n, {==}, h), {==}), ((ctl.at(two, bs, 22n, {==}, h), {==}), ((ctl.at(two, bs, 23n, {==}, h), {==}), ((ctl.at(two, bs, 24n, {==}, h), {==}), ((ctl.at(two, bs, 26n, {==}, h), {==}), ((ctl.at(two, bs, 27n, {==}, h), {==}), ((frm.at(two, bs, 0n, {==}, h), {==}), ((frm.at(two, bs, 1n, {==}, h), {==}), ((frm.at(two, bs, 2n, {==}, h), {==}), ((frm.at(two, bs, 3n, {==}, h), {==}), Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))

# The turn, and the lane saves
# ----------------------------

# what is asked of the words before it. tb, k, z: the words of the code that lead to the function of the call. The memory starts at the byte 8192
def Ready(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32) -> Data:
  Gc.And(H.Place(bs, link(bs, two, U32.add(G.At.back(), 1)), tb, k, z), Gc.And(H.Arrays(flat, bs, 5, 0), Gc.And(Gc.Le(2n, two), Gc.And(Long(two, bs), Gc.And(L.Room(vs), Gc.And(L.Has.all(V.Un(H.Facts(flat, 0, two, le), H.Areas(Ln.Halves(two), two)), vs), Gc.And({Me.Read(bs, 0, 0) == Some{0} : Maybe<&2, U32>}, Gc.And({Me.Read(bs, 0, 54) == Some{8192} : Maybe<&2, U32>}, Gc.And(Is(bs, 1, 128), Is(bs, 1, 2046))))))))))

# cs: after the turn. ds: and after Save.code of lanes_lane.bend
def Runs(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Gc.And({T.Code(H.Turn.code(), n, vs, bs) == Some{Me.St{H.Vars(flat, Ln.Halves(two), two, z, link(bs, two, U32.add(G.At.back(), 1)), le, vs), cs}} : Maybe<&2, Me.St>}, {T.Code(La.Save.code(), n, H.Vars(flat, Ln.Halves(two), two, z, link(bs, two, U32.add(G.At.back(), 1)), le, vs), cs) == Some{Me.St{H.Vars(flat, Ln.Halves(two), two, z, link(bs, two, U32.add(G.At.back(), 1)), le, vs), ds}} : Maybe<&2, Me.St>})

def turn(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +i: U32, +j: U32, +ar: H.Arrays(flat, bs, i, j), +mi: R.Miss(H.All(Saves.of(bs, two), H.Words(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 0, i, j), h: Ready(flat, vs, bs, two, n, tb, k, z, le)) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => H.After(flat, vs, bs, Ln.Halves(two), two, 0, n, z, Olds.of(bs, two), Saves.of(bs, two), le, i, j, cs, ds))):
  match h:
    case (+pl, (_, (+t, (+lg, (+r, (+hf, (+s0, (+r54, (+w0, +w1))))))))):
      Hq.turn()(flat)(vs)(bs)(Ln.Halves(two))(two)(0)(n)(tb)(k)(z)(Olds.of(bs, two))(Saves.of(bs, two))(le)(i)(j)(pl)(ar)(fine(two, bs, t, lg))(r)(hf)(all(two, bs, lg, s0, r54, w0, w1))(mi)

# the word 0 of a buffer that is not there
def none(+bs: Mm.Buffers, +two: Nat) -> R.Miss(H.All(Saves.of(bs, two), H.Words(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 0, 5, 0):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))

# what holds of these two, whatever word i, j it was that Turn.law got
def Done(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Gc.And(Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), Gc.And(V.All(H.All(H.Saves.end(two, z), H.Words.back(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 0, ds), Gc.And(H.Clean(flat, bs, cs), Gc.And({Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}))))

def done.of(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +i: U32, +j: U32, h: Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => H.After(flat, vs, bs, Ln.Halves(two), two, 0, n, z, Olds.of(bs, two), Saves.of(bs, two), le, i, j, cs, ds)))) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Done(flat, vs, bs, two, n, tb, k, z, le, cs, ds))):
  match h:
    case (+cs, (+ds, (r1, (r2, (_, (al, (_, ((cl, a2), (b3, a3))))))))):
      (cs, (ds, ((r1, r2), (al, (cl, (a2, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 3), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), a3, b3)))))))

def ready.arrays(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, h: Ready(flat, vs, bs, two, n, tb, k, z, le)) -> H.Arrays(flat, bs, 5, 0):
  match h:
    case (_, (a, _)):
      a

def ready.fine(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, h: Ready(flat, vs, bs, two, n, tb, k, z, le)) -> A.Areas.fine(H.Areas(Ln.Halves(two), two)):
  match h:
    case (_, (_, (+t, (+lg, _)))):
      fine(two, bs, t, lg)

# LEMMA done
def done(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +h: Ready(flat, vs, bs, two, n, tb, k, z, le)) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Done(flat, vs, bs, two, n, tb, k, z, le, cs, ds))):
  done.of(flat, vs, bs, two, n, tb, k, z, le, 5, 0, turn(flat, vs, bs, two, n, tb, k, z, le, 5, 0, ready.arrays(flat, vs, bs, two, n, tb, k, z, le, h), none(bs, two), h))

# Another word stays
# ------------------

def kept.of(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +i: U32, +j: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, r: Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), h: Hp.Ex(Mm.Buffers, c2 => Hp.Ex(Mm.Buffers, d2 => H.After(flat, vs, bs, Ln.Halves(two), two, 0, n, z, Olds.of(bs, two), Saves.of(bs, two), le, i, j, c2, d2)))) -> C.Kept(bs, ds, i, j):
  match r h:
    case Tuple{+r1, +r2} Tuple{+c2, Tuple{+d2, Tuple{+q1, Tuple{+q2, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{k1, z1}, Tuple{k2, z2}}, _}}}}}}}:
      +ec = {Hq.one(T.Code(H.Turn.code(), n, vs, bs), H.Vars(flat, Ln.Halves(two), two, z, link(bs, two, U32.add(G.At.back(), 1)), le, vs), c2, cs, q1, r1) : {c2 == cs : Mm.Buffers}}
      %Hq.one(T.Code(La.Save.code(), n, H.Vars(flat, Ln.Halves(two), two, z, link(bs, two, U32.add(G.At.back(), 1)), le, vs), cs), H.Vars(flat, Ln.Halves(two), two, z, link(bs, two, U32.add(G.At.back(), 1)), le, vs), d2, ds, (%ec : {T.Code(La.Save.code(), n, H.Vars(flat, Ln.Halves(two), two, z, link(bs, two, U32.add(G.At.back(), 1)), le, vs), _) == Some{Me.St{H.Vars(flat, Ln.Halves(two), two, z, link(bs, two, U32.add(G.At.back(), 1)), le, vs), d2}} : Maybe<&2, Me.St>}; q2), r2) : C.Kept(bs, _, i, j)
      (Equal.trans(Maybe<&2, U32>, Me.Read(d2, i, j), Me.Read(c2, i, j), Me.Read(bs, i, j), k2, k1), Equal.trans(Maybe<&2, U32>, Wr.Size(d2, i), Wr.Size(c2, i), Wr.Size(bs, i), z2, z1))

# LEMMA kept
def kept(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +i: U32, +j: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nz: {Sx.Not(Hf.Zeros(), i, j) == True{} : Bool}, +mi: R.Miss(H.All(Saves.of(bs, two), H.Words(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 0, i, j), +h: Ready(flat, vs, bs, two, n, tb, k, z, le), r: Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds)) -> C.Kept(bs, ds, i, j):
  kept.of(flat, vs, bs, two, n, tb, k, z, le, i, j, cs, ds, r, turn(flat, vs, bs, two, n, tb, k, z, le, i, j, Hq.arrays.at(flat, bs, 5, 0, i, j, nz, ready.arrays(flat, vs, bs, two, n, tb, k, z, le, h)), mi, h))

# a word of the machine, or of the links
def kept.ctl(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +q: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +g: {Hq.Clear(H.All(Saves.of(bs, two), H.Words(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 0n, q) == True{} : Bool}, +hq: {A.Has(H.Areas(Ln.Halves(two), two), 0n, q) == True{} : Bool}, +nz: {Sx.Not(Hf.Zeros(), 0, A.Addr(H.Areas(Ln.Halves(two), two), 0, 0n, q)) == True{} : Bool}, +h: Ready(flat, vs, bs, two, n, tb, k, z, le), r: Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds)) -> C.Kept(bs, ds, 0, A.Addr(H.Areas(Ln.Halves(two), two), 0, 0n, q)):
  kept(flat, vs, bs, two, n, tb, k, z, le, 0, A.Addr(H.Areas(Ln.Halves(two), two), 0, 0n, q), cs, ds, nz, Hq.missed(H.All(Saves.of(bs, two), H.Words(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 0, 0n, q, ready.fine(flat, vs, bs, two, n, tb, k, z, le, h), hq, g), h, r)

def kept.link(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +q: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +g: {Hq.Clear(H.All(Saves.of(bs, two), H.Words(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 1n, q) == True{} : Bool}, +hq: {A.Has(H.Areas(Ln.Halves(two), two), 1n, q) == True{} : Bool}, +nz: {Sx.Not(Hf.Zeros(), 0, A.Addr(H.Areas(Ln.Halves(two), two), 0, 1n, q)) == True{} : Bool}, +h: Ready(flat, vs, bs, two, n, tb, k, z, le), r: Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds)) -> C.Kept(bs, ds, 0, U32.add(Gr.U(Sl.Slice.links(two)), q)):
  %addr.link(two, q) : C.Kept(bs, ds, 0, _)
  kept(flat, vs, bs, two, n, tb, k, z, le, 0, A.Addr(H.Areas(Ln.Halves(two), two), 0, 1n, q), cs, ds, nz, Hq.missed(H.All(Saves.of(bs, two), H.Words(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 0, 1n, q, ready.fine(flat, vs, bs, two, n, tb, k, z, le, h), hq, g), h, r)

def miss.cell(+bs: Mm.Buffers, +two: Nat, +j: U32, +h128: {U32.is_eq(j, 128) == False{} : Bool}, +h2046: {U32.is_eq(j, 2046) == False{} : Bool}) -> R.Miss(H.All(Saves.of(bs, two), H.Words(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 0, 1, j):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ((%Equal.sym(Bool, U32.is_eq(j, 128), False{}, h128) : {Bool.not(_) == True{} : Bool}; {==}), ((%Equal.sym(Bool, U32.is_eq(j, 2046), False{}, h2046) : {Bool.not(_) == True{} : Bool}; {==}), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))

# a word of the memory
def kept.cell(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +j: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +h128: {U32.is_eq(j, 128) == False{} : Bool}, +h2046: {U32.is_eq(j, 2046) == False{} : Bool}, +h: Ready(flat, vs, bs, two, n, tb, k, z, le), r: Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds)) -> C.Kept(bs, ds, 1, j):
  kept(flat, vs, bs, two, n, tb, k, z, le, 1, j, cs, ds, {==}, miss.cell(bs, two, j, h128, h2046), h, r)

# A word that is known
# --------------------

# LEMMA got
def got(+bs: Mm.Buffers, +two: Nat, +z: U32, +ds: Mm.Buffers, +r: Nat, +q: U32, +v: A.Val, +f: {V.Find(H.All(H.Saves.end(two, z), H.Words.back(Olds.of(bs, two))), r, q) == Some{v} : Maybe<&2, A.Val>}, al: V.All(H.All(H.Saves.end(two, z), H.Words.back(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 0, ds)) -> {Me.Read(ds, A.Buf(H.Areas(Ln.Halves(two), two), r), A.Addr(H.Areas(Ln.Halves(two), two), 0, r, q)) == Some{A.Real(v, H.Areas(Ln.Halves(two), two))} : Maybe<&2, U32>}:
  K.p2.fst({Me.Read(ds, A.Buf(H.Areas(Ln.Halves(two), two), r), A.Addr(H.Areas(Ln.Halves(two), two), 0, r, q)) == Some{A.Real(v, H.Areas(Ln.Halves(two), two))} : Maybe<&2, U32>}, {A.Has(H.Areas(Ln.Halves(two), two), r, q) == True{} : Bool}, V.find(H.All(H.Saves.end(two, z), H.Words.back(Olds.of(bs, two))), r, q, v, H.Areas(Ln.Halves(two), two), 0, ds, al, f))

def got.link(+bs: Mm.Buffers, +two: Nat, +z: U32, +ds: Mm.Buffers, +q: U32, +x: U32, +f: {V.Find(H.All(H.Saves.end(two, z), H.Words.back(Olds.of(bs, two))), 1n, q) == Some{A.Num{x}} : Maybe<&2, A.Val>}, al: V.All(H.All(H.Saves.end(two, z), H.Words.back(Olds.of(bs, two))), H.Areas(Ln.Halves(two), two), 0, ds)) -> S.Link.is(ds, two, q, x):
  %addr.link(two, q) : {Me.Read(ds, 0, _) == Some{x} : Maybe<&2, U32>}
  got(bs, two, z, ds, 1n, q, A.Num{x}, f, al)

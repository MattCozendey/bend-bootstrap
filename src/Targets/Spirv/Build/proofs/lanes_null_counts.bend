# The count words behind the slices
# =================================
#
# A lane that ends where it is, in a run that nobody makes, leaves the count words behind the slices as they were: here they are put back (./lanes_patch.bend). No word of a slice is one of them, so all that the state says of the slices holds still.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_step.bend as St
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nat.bend as Nt
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together_step.bend as Ts
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er
import ./lanes_end_skip.bend as Es
import ./lanes_end_there.bend as Et
import ./lanes_end_own.bend as Eo
import ./lanes_end_move.bend as Em
import ./lanes_end_run.bend as Ru
import ./lanes_end_told.bend as Tl
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/owner.bend as Ow
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/assign.bend as A
import ./lanes_owner.bend as Ob
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_end_vars.bend as Va
import ./lanes_end_lanes.bend as La
import ./lanes_end_shown.bend as Shn
import ./lanes_end_first.bend as Fw
import ./lanes_end_near.bend as Ne
import ./lanes_end_count.bend as Co
import ./lanes_end_code.bend as Cc
import ./lanes_end_banks.bend as Ba
import ./lanes_end_one.bend as On
import ./lanes_end_says.bend as Sa
import ./lanes_still_state.bend as As
import ../../Machine/proofs/banks_steps_text.bend as X
import ./lanes_end_host.bend as Ho
import ./lanes_end_ids.bend as Id
import ./lanes_end_stay.bend as Stay
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Link/proofs/frames.bend as Fr
import ./lanes_end_pages.bend as Pg
import ./lanes_now.bend as N
import ./lanes_bridge.bend as Br
import ../../Machine/proofs/banks.bend as Bk
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_end_from.bend as Fm
import ./lanes_end_few.bend as Few
import ./lanes_end_helper.bend as He
import ./lanes_end_other.bend as Ot
import ./lanes_boots.bend as Boots
import ./lanes_still_task.bend as Ta
import ./lanes_patch.bend as Pt
import ./lanes_end_join.bend as J
import ./lanes_end_joins.bend as J1
import ./lanes_end_root.bend as Root

def Mu() -> Data:
  Maybe<&2, U32>

def Nats() -> Data:
  List<&2, Nat>

# the words m to m + k - 1
def Words(k: Nat, +m: Nat) -> Nats():
  match k:
    case 0n:
      Nil{}
    case 1n++p:
      Con{Nat.add(m, p), Words(p, m)}

def Base(+two: Nat) -> Nat:
  Nat.mul(64n, Sl.Slice.size(two))

def Counts(+two: Nat) -> Nats():
  Words(64n, Base(two))

def Wide(+two: Nat) -> Data:
  S.Yes(Nu.fits(Nm.n32(), Nat.add(Base(two), 64n)))

def wide(+two: Nat, +bs: Mm.Buffers, h: Et.Longs(two, bs)) -> Wide(two):
  match h:
    case (+n, (_, (_, c))):
      Nu.fits.le(Nm.n32(), Nat.add(Base(two), 64n), U32.to_nat(n), c, Nt.to.fits(n))

# No word below is one of them
# ----------------------------

def less.no(n: Nat, m: Nat, +p: Nat, h: Gc.Le(1n+n, m)) -> {Nat.is_eq(n, Nat.add(m, p)) == False{} : Bool}:
  match n m h:
    case 0n 0n h:
      K.ff({Nat.is_eq(0n, p) == False{} : Bool}, h)
    case 1n+n 0n h:
      K.ff({Nat.is_eq(1n+n, p) == False{} : Bool}, h)
    case 0n 1n++m _:
      {==}
    case 1n++n 1n++m h:
      less.no(n, m, p, h)

def far(k: Nat, +m: Nat, +n: Nat, +hk: Gc.Le(k, 64n), +f: S.Yes(Nu.fits(Nm.n32(), Nat.add(m, 64n))), +h: Gc.Le(1n+n, m)) -> Pt.Misses(Words(k, m), Gr.U(n)):
  match k hk:
    case 0n _:
      Unit{}
    case 1n++p +hk:
      (Pt.ne(n, Nat.add(m, p), Nu.fits.le(Nm.n32(), n, Nat.add(m, 64n), K.le.trans(n, m, Nat.add(m, 64n), K.le.trans(n, 1n+n, m, K.le.succ(n, n, K.le.refl(n)), h), K.le.add(m, 64n)), f), Nu.fits.le(Nm.n32(), Nat.add(m, p), Nat.add(m, 64n), K.le.mono(m, p, 64n, K.le.trans(p, 1n+p, 64n, K.le.succ(p, p, K.le.refl(p)), hk)), f), less.no(n, m, p, h)),
        far(p, m, n, K.le.trans(p, 1n+p, 64n, K.le.succ(p, p, K.le.refl(p)), hk), f, h))

def slot(+i: Nat, +two: Nat, +p: Nat, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +f: Wide(two)) -> Pt.Misses(Counts(two), Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), p))):
  far(64n, Base(two), Nat.add(Nat.mul(i, Sl.Slice.size(two)), p), {==}, f, Ew.under(i, Sl.Slice.size(two), p, hi, hp))

# They are there
# --------------

def held(+two: Nat, +bs: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, 64n), h: Et.Longs(two, bs)) -> Pt.Held(bs, Gr.U(Nat.add(Base(two), p))):
  match h:
    case (+n, (+a, (+b, +c))):
      +m = {Base(two) : Nat}
      +q = {Nat.add(m, p) : Nat}
      +k = {U32.to_nat(n) : Nat}
      +lt = {K.le.trans(1n+q, Nat.add(m, 64n), k, (%K.add.succ(m, p) : Gc.Le(_, Nat.add(m, 64n)); K.le.mono(m, 1n+p, 64n, hp)), c) : Gc.Le(1n+q, k)}
      +le = {K.le.trans(q, 1n+q, k, K.le.succ(q, q, K.le.refl(q)), lt) : Gc.Le(q, k)}
      Sw.has.there(Mm.Buffers.at(bs, 0), Gr.U(q), n, a, K.and.i(U32.is_lt(Gr.U(q), 1073741824), U32.is_lt(Gr.U(q), n), Fr.lt.pow30(q, Nu.fits.le(Nm.n30(), q, k, le, b)),
        (%Equal.sym(U32, n, Gr.U(k), Fn.of(n)) : {U32.is_lt(Gr.U(q), _) == True{} : Bool}; Sv.u.lt(q, k, Nu.fits.le(Nm.n32(), q, k, le, Nt.to.fits(n)), Nt.to.fits(n), K.le.lt(q, k, lt)))))

def helds(k: Nat, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +hk: Gc.Le(k, 64n), +g: Et.Longs(two, yb), +h: Et.Longs(two, z)) -> Pt.Helds(Words(k, Base(two)), yb, z):
  match k hk:
    case 0n _:
      Unit{}
    case 1n++p +hk:
      ((held(two, yb, p, hk, g), held(two, z, p, hk, h)), helds(p, two, yb, z, K.le.trans(p, 1n+p, 64n, K.le.succ(p, p, K.le.refl(p)), hk), g, h))

def Y(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers) -> Mm.Buffers:
  Pt.Back(Counts(two), yb, z)

# LEMMA
def hits(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +g: Et.Longs(two, yb), +h: Et.Longs(two, z)) -> Pt.Hits(Counts(two), yb, Y(two, yb, z)):
  Pt.hits(Counts(two), yb, z, helds(64n, two, yb, z, {==}, g, h))

# The words of the slices
# -----------------------

def word(+i: Nat, +two: Nat, +p: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +f: Wide(two)) -> {Me.Read(Y(two, yb, z), 0, Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), p))) == Me.Read(z, 0, Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), p))) : Mu()}:
  Pt.miss(Counts(two), yb, z, Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), p)), slot(i, two, p, hi, hp, f))

def link(+i: Nat, +two: Nat, +q: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +hi: Gc.Le(1n+i, 64n), +hq: Gc.Le(1n+q, 128n), +f: Wide(two)) -> {Bt.Slot(Y(two, yb, z), two, i, q) == Bt.Slot(z, two, i, q) : Mu()}:
  word(i, two, Nat.add(Sl.Slice.links(two), q), yb, z, hi, Sl.link.word(two, q, hq), f)

def raw(n: Nat, +b: Bool, +r: Bool, +links: Nat, +start: U32, +js: Nats(), +yb: Mm.Buffers, +z: Mm.Buffers, h: Q.Raw.sim(n, b, r, links, start, yb, z)) -> Q.Raw.sim(n, b, r, links, start, yb, Pt.Back(js, yb, z)):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Inl{e}, t}:
      (Inl{e}, raw(p, b, r, links, start, js, yb, z, t))
    case 1n++p Tuple{Inr{e}, t}:
      (Inr{Pt.keep(js, yb, z, U32.add(start, Gr.U(p)), e)}, raw(p, b, r, links, start, js, yb, z, t))

def both(n: Nat, +js: Nats(), +at: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, h: S.Words.both(n, z, 0, at, yb, 0, at)) -> S.Words.both(n, Pt.Back(js, yb, z), 0, at, yb, 0, at):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{e, t}:
      (Pt.keep(js, yb, z, Gr.U(Nat.add(at, p)), e), both(p, js, at, yb, z, t))

def zero(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +f: Wide(two)) -> {Me.Read(Y(two, yb, z), 0, 0) == Me.Read(z, 0, 0) : Mu()}:
  word(0n, two, 0n, yb, z, {==}, {==}, f)

def status(i: Nat, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +f: Wide(two), h: Q.Status.of(i, yb, z, Nat.mul(i, Sl.Slice.size(two)))) -> Q.Status.of(i, yb, Y(two, yb, z), Nat.mul(i, Sl.Slice.size(two))):
  match i h:
    case 0n Inl{h}:
      Inl{both(5n, Counts(two), 0n, yb, z, h)}
    case 0n Inr{Tuple{a, Inl{b}}}:
      Inr{(a, Inl{Equal.trans(Mu(), Me.Read(Y(two, yb, z), 0, 0), Me.Read(z, 0, 0), Some{0}, zero(two, yb, z, f), b)})}
    case 0n Inr{Tuple{a, Inr{b}}}:
      Inr{(a, Inr{Equal.trans(Mu(), Me.Read(Y(two, yb, z), 0, 0), Me.Read(z, 0, 0), Some{4}, zero(two, yb, z, f), b)})}
    case 1n++i h:
      both(5n, Counts(two), Nat.mul(1n+i, Sl.Slice.size(two)), yb, z, h)

def slices(k: Nat, +l: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +f: Wide(two), h: Q.Slices.sim(k, l, r, two, yb, z)) -> Q.Slices.sim(k, l, r, two, yb, Y(two, yb, z)):
  match k h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{Tuple{a, s}, t}:
      ((raw(Sl.Slice.size(two), Nat.is_eq(i, l), r, Sl.Slice.links(two), Sw.At(i, two), Counts(two), yb, z, a), status(i, two, yb, z, f, s)), slices(i, l, r, two, yb, z, f, t))

def wish(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +f: Wide(two), h: Q.Wish(two, yb, z)) -> Q.Wish(two, yb, Y(two, yb, z)):
  match h:
    case Inl{e}:
      Inl{Equal.trans(Mu(), S.Link(Y(two, yb, z), two, G.At.short()), S.Link(z, two, G.At.short()), S.Link(yb, two, G.At.short()), (%Gr.nat(Sl.Slice.links(two), 89n) : {Me.Read(Y(two, yb, z), 0, _) == Me.Read(z, 0, _) : Mu()}; link(0n, two, 89n, yb, z, {==}, {==}, f)), e)}
    case Inr{e}:
      Inr{e}

# LEMMA
def ended(+l: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +f: Wide(two), h: As.Ended(l, r, two, yb, z)) -> As.Ended(l, r, two, yb, Y(two, yb, z)):
  match h:
    case (+sm, (e, ((s1, (s2, s3)), (w, o)))):
      +js = {Counts(two) : Nats()}
      +y = {Y(two, yb, z) : Mm.Buffers}
      (sm, (Equal.trans(Mu(), W.Size(y, 0), W.Size(z, 0), W.Size(yb, 0), Pt.size(js, yb, z, 0), e),
        ((Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(y, 1), Mm.Buffers.at(z, 1), Mm.Buffers.at(yb, 1), Pt.other(js, yb, z, 1, {==}), s1), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(y, 2), Mm.Buffers.at(z, 2), Mm.Buffers.at(yb, 2), Pt.other(js, yb, z, 2, {==}), s2), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(y, 3), Mm.Buffers.at(z, 3), Mm.Buffers.at(yb, 3), Pt.other(js, yb, z, 3, {==}), s3))),
          (slices(64n, l, r, two, yb, z, f, w), wish(two, yb, z, f, o)))))

# The banks
# ---------

def turned(q: Bool, +two: Nat, +l: Nat, +i: Nat, +bs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +hi: Gc.Le(1n+i, 128n), +f: Wide(two), h: Bn.Turned(q, bs, z, two, l, i)) -> Bn.Turned(q, bs, Y(two, yb, z), two, l, i):
  match q:
    case True{}:
      Equal.trans(Mu(), Bt.Slot(Y(two, yb, z), two, l, i), Bt.Slot(z, two, l, i), Maybe.map(&2, U32, U32, x => U32.xor(x, 1), Bt.Slot(bs, two, l, i)), link(l, two, i, yb, z, hl, hi, f), h)
    case False{}:
      Equal.trans(Mu(), Bt.Slot(Y(two, yb, z), two, l, i), Bt.Slot(z, two, l, i), Bt.Slot(bs, two, l, i), link(l, two, i, yb, z, hl, hi, f), h)

def own(k: Nat, +two: Nat, +o: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +hk: Gc.Le(k, 64n), +f: Wide(two), h: X.Own.turned(k, yb, z, two, o)) -> X.Own.turned(k, yb, Y(two, yb, z), two, o):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, t}:
      (turned(Nat.is_eq(p, o), two, p, 48n, yb, yb, z, hk, {==}, f, a), own(p, two, o, yb, z, K.le.trans(p, 1n+p, 64n, K.le.succ(p, p, K.le.refl(p)), hk), f, t))

def classes(k: Nat, +two: Nat, +o: Nat, +w: Nat, +bs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers, +hk: Gc.Le(k, 6n), +f: Wide(two), h: X.Classes.turned(k, bs, z, two, o, w)) -> X.Classes.turned(k, bs, Y(two, yb, z), two, o, w):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, t}:
      (turned(Nat.is_eq(o, 0n) && Nat.is_le(w, Bn.Pow(p)), two, 0n, Nat.add(90n, p), bs, yb, z, {==}, K.le.trans(1n+Nat.add(90n, p), 96n, 128n, hk, {==}), f, a), classes(p, two, o, w, bs, yb, z, K.le.trans(p, 1n+p, 6n, K.le.succ(p, p, K.le.refl(p)), hk), f, t))

# LEMMA
def took(+two: Nat, +o: Nat, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +f: Wide(two), h: X.Took(yb, z, two, o, w)) -> X.Took(yb, Y(two, yb, z), two, o, w):
  match h:
    case (a, b):
      (own(64n, two, o, yb, z, {==}, f, a), classes(6n, two, o, w, yb, yb, z, {==}, f, b))

def threes(+l: Nat, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, h: As.Threes(l, two, yb, z)) -> As.Threes(l, two, yb, Y(two, yb, z)):
  match h:
    case ((a, (b, c)), d):
      +js = {Counts(two) : Nats()}
      ((Pt.keep(js, yb, z, U32.add(Sw.At(l, two), Gr.U(5n)), a), (Pt.keep(js, yb, z, U32.add(Sw.At(l, two), Gr.U(4n)), b), Pt.keep(js, yb, z, U32.add(Sw.At(l, two), Gr.U(3n)), c))), Pt.keep(js, yb, z, U32.add(Sw.At(l, two), Gr.U(0n)), d))

# What the others read
# --------------------

def five(k: Nat, +l: Nat, +two: Nat, +c: Bool, +cs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +hk: Gc.Le(k, 5n), +f: Wide(two), h: Cc.Five(k, l, two, c, cs, z)) -> Cc.Five(k, l, two, c, cs, Y(two, yb, z)):
  match k h:
    case 0n _:
      Unit{}
    case 1n++j Tuple{e, t}:
      +n = {Nat.add(Sl.Slice.links(two), Bt.Place(c, j)) : Nat}
      (Equal.trans(Mu(), Me.Read(Y(two, yb, z), 0, Em.At.word(l, two, n)), Me.Read(z, 0, Em.At.word(l, two, n)), Me.Read(cs, 0, Em.At.word(l, two, n)), (%Gr.nat(Nat.mul(l, Sl.Slice.size(two)), n) : {Me.Read(Y(two, yb, z), 0, _) == Me.Read(z, 0, _) : Mu()}; link(l, two, Bt.Place(c, j), yb, z, hl, Cc.low(c, j, hk), f)), e),
        five(j, l, two, c, cs, yb, z, hl, K.le.trans(j, 1n+j, 5n, K.le.succ(j, j, K.le.refl(j)), hk), f, t))

# LEMMA
def knows(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +f: Wide(two), h: He.Knows(q, en, jo, rd, i, two, r, yb, cs, z)) -> He.Knows(q, en, jo, rd, i, two, r, yb, cs, Y(two, yb, z)):
  match h:
    case ((+sm, (+hi, a)), (b, (c, (e, (v, u))))):
      ((sm, (hi, a)), (b, (c, (Equal.trans(Mu(), W.Size(Y(two, yb, z), 0), W.Size(z, 0), W.Size(cs, 0), Pt.size(Counts(two), yb, z, 0), e), (five(5n, 1n+i, two, Bool.not(Bool.not(r)), cs, yb, z, hi, {==}, f, v), u)))))

# The first lane
# --------------

def link.move(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Nat, +x: U32, +f: Wide(two), +hq: Gc.Le(1n+q, 128n), h: S.Link.is(z, two, Gr.U(q), x)) -> S.Link.is(Y(two, yb, z), two, Gr.U(q), x):
  Equal.trans(Mu(), S.Link(Y(two, yb, z), two, Gr.U(q)), S.Link(z, two, Gr.U(q)), Some{x}, (%Gr.nat(Sl.Slice.links(two), q) : {Me.Read(Y(two, yb, z), 0, _) == Me.Read(z, 0, _) : Mu()}; link(0n, two, q, yb, z, {==}, hq, f)), h)

def firsts(r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +e: U32, +w: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +sm: Wide(two), h: N.Firsts(z, two, Me.Bit(r), e, w, m, p, k, c)) -> N.Firsts(Y(two, yb, z), two, Me.Bit(r), e, w, m, p, k, c):
  match r h:
    case True{} Tuple{a1, Tuple{Inl{Tuple{a2, Tuple{+x, Tuple{a3, a4}}}}, a5}}:
      (link.move(two, yb, z, 51n, e, sm, {==}, a1), (Inl{(a2, (x, (link.move(two, yb, z, 83n, x, sm, {==}, a3), a4)))}, link.move(two, yb, z, 53n, N.Pieces.word(m, p, k, c), sm, {==}, a5)))
    case True{} Tuple{a1, Tuple{Inr{a3}, a5}}:
      (link.move(two, yb, z, 51n, e, sm, {==}, a1), (Inr{link.move(two, yb, z, 83n, Gr.U(w), sm, {==}, a3)}, link.move(two, yb, z, 53n, N.Pieces.word(m, p, k, c), sm, {==}, a5)))
    case False{} Tuple{a1, Tuple{Inl{Tuple{a2, Tuple{+x, Tuple{a3, a4}}}}, a5}}:
      (link.move(two, yb, z, 50n, e, sm, {==}, a1), (Inl{(a2, (x, (link.move(two, yb, z, 82n, x, sm, {==}, a3), a4)))}, link.move(two, yb, z, 52n, N.Pieces.word(m, p, k, c), sm, {==}, a5)))
    case False{} Tuple{a1, Tuple{Inr{a3}, a5}}:
      (link.move(two, yb, z, 50n, e, sm, {==}, a1), (Inr{link.move(two, yb, z, 82n, Gr.U(w), sm, {==}, a3)}, link.move(two, yb, z, 52n, N.Pieces.word(m, p, k, c), sm, {==}, a5)))

def control(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +p: Nat, +x: U32, +f: Wide(two), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), h: S.Control.is(z, Gr.U(p), x)) -> S.Control.is(Y(two, yb, z), Gr.U(p), x):
  Equal.trans(Mu(), Me.Read(Y(two, yb, z), 0, Gr.U(p)), Me.Read(z, 0, Gr.U(p)), Some{x}, word(0n, two, p, yb, z, {==}, hp, f), h)

def host(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +f: Wide(two), h: Ob.Host(z, st, a3, a4, of, tu)) -> Ob.Host(Y(two, yb, z), st, a3, a4, of, tu):
  match h:
    case (a, (b, (c, (d, e)))):
      (control(two, yb, z, 0n, st, f, {==}, a), (control(two, yb, z, 3n, a3, f, {==}, b), (control(two, yb, z, 4n, a4, f, {==}, c), (control(two, yb, z, U32.to_nat(G.Host.offer()), of, f, {==}, d), control(two, yb, z, U32.to_nat(G.Host.turns()), tu, f, {==}, e)))))

def kept(+two: Nat, +cs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers, h: C.Kept(cs, z, 2, 0)) -> C.Kept(cs, Y(two, yb, z), 2, 0):
  match h:
    case (a, b):
      +js = {Counts(two) : Nats()}
      (Equal.trans(Mu(), Me.Read(Y(two, yb, z), 2, 0), Me.Read(z, 2, 0), Me.Read(cs, 2, 0), Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), d => Maybe.bind(&2, Mm.Buffer, U32, d, c => Me.Read.of(c, 0)), Mm.Buffers.at(Y(two, yb, z), 2), Mm.Buffers.at(z, 2), Pt.other(js, yb, z, 2, {==})), a), Equal.trans(Mu(), W.Size(Y(two, yb, z), 2), W.Size(z, 2), W.Size(cs, 2), Pt.size(js, yb, z, 2), b))

def owner(w: Fw.Words, v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +cs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers, +f: Wide(two), h: Fw.Ended(w, v, two, b, c, cs, z, 2, 0)) -> Fw.Ended(w, v, two, b, c, cs, Y(two, yb, z), 2, 0):
  match w v h:
    case Fw.Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Fw.Vals{+m, +tn, +lf, +ag, +en} Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, Tuple{h5, h6}}}}}:
      (firsts(Bool.not(b), two, yb, z, e, Bn.Pow(c), m, pg, k, cl, f, h1), (classes(6n, two, 0n, Bn.Pow(c), cs, yb, z, {==}, f, h2), (link.move(two, yb, z, U32.to_nat(G.At.epoch()), e, f, {==}, h3),
        (host(two, yb, z, Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 4, st), Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 1, a3), Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), O.Right(G.Spare.pages(), U32.to_nat(U32.and(cl, 31))), a4),
          Tx.Offer(Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 4, st), m, ag, en, ls, of), U32.add(tu, U32.sub(tn, lf)), f, h4),
          (link.move(two, yb, z, 89n, Bool.pick(U32, U32.is_eq(q, 1) && U32.is_eq(st, 0), 2, q), f, {==}, h5), kept(two, cs, yb, z, h6))))))

def tells(+w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +cs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers, +f: Wide(two), h: Ho.Tells(w, v, two, b, c, yb, cs, z)) -> Ho.Tells(w, v, two, b, c, yb, cs, Y(two, yb, z)):
  match h:
    case (a, (e, d)):
      (a, (owner(w, v, two, b, c, cs, yb, z, f, e), d))

def stay(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Nat, h: Ho.Stays(two, yb, z, q)) -> Ho.Stays(two, yb, Y(two, yb, z), q):
  Pt.keep(Counts(two), yb, z, Em.At.word(0n, two, Nat.add(Sl.Slice.links(two), q)), h)

# LEMMA
def hosts(+two: Nat, +r: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +w: Fw.Words, +v: Fw.Vals, +z: Mm.Buffers, +f: Wide(two), h: J1.Hosts(two, r, c, yb, cs, w, v, z)) -> J1.Hosts(two, r, c, yb, cs, w, v, Y(two, yb, z)):
  match h:
    case (a, (b, (d, e))):
      (tells(w, v, two, Bool.not(r), c, cs, yb, z, f, a), (stay(two, yb, z, 123n, b), (stay(two, yb, z, 49n, d), stay(two, yb, z, 20n, e))))

def root(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +f: Wide(two), h: Root.Knows(q, en, jo, rd, two, r, yb, cs, z)) -> Root.Knows(q, en, jo, rd, two, r, yb, cs, Y(two, yb, z)):
  match h:
    case (a, (b, (c, (e, (v, u))))):
      (a, (b, (c, (Equal.trans(Mu(), W.Size(Y(two, yb, z), 0), W.Size(z, 0), W.Size(cs, 0), Pt.size(Counts(two), yb, z, 0), e), (five(5n, 0n, two, Bool.not(Bool.not(r)), cs, yb, z, {==}, {==}, f, v), u)))))

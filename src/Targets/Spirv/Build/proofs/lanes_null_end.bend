# The first lane ends without a turn
# ==================================
#
# When an answer waits, and the first lane took no turn, its end writes over it. So no run of the lane has the state after it. But the state is there: it is what the lane leaves, with the words 0, 3, 4 and 5 and At.short as the lane saved them (./lanes_patch.bend).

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
import ./lanes_end_ran.bend as Ra
import ./lanes_end_host.bend as Ho
import ./lanes_end_ids.bend as Id
import ./lanes_end_stay.bend as Stay
import ../../Machine/proofs/slice_view.bend as Sv
import ./lanes_end_rests.bend as Re
import ./lanes_end_pages.bend as Pg
import ./lanes_now.bend as N
import ./lanes_exact_word.bend as Xw
import ./lanes_bridge.bend as Br
import ../../Machine/proofs/banks.bend as Bk
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_end_from.bend as Fm
import ./lanes_end_few.bend as Few
import ./lanes_end_helper.bend as He
import ./lanes_end_root.bend as Root
import ./lanes_still_end.bend as E
import ./lanes_end_other.bend as Ot
import ./lanes_boots.bend as Boots
import ./lanes_end_join.bend as J
import ./lanes_end_joins.bend as J1
import ./lanes_went_still.bend as Ws
import ./lanes_open.bend as Lo
import ./lanes_rests_went.bend as Rw
import ./lanes_still_task.bend as Ta
import ./lanes_went.bend as We
import ./lanes_end_law.bend as El
import ./lanes_patch.bend as Pt
import ./lanes_null_counts.bend as Nc

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Js(+two: Nat) -> List<&2, Nat>:
  Con{0n, Con{3n, Con{4n, Con{5n, Con{Nat.add(Sl.Slice.links(two), 89n), Nc.Counts(two)}}}}}

def Fit(+two: Nat) -> Data:
  Gc.And(Sw.Small(two), Nc.Wide(two))

def small(+two: Nat, h: Fit(two)) -> Sw.Small(two):
  K.p2.fst(Sw.Small(two), Nc.Wide(two), h)

def fitting(+two: Nat, +bs: Mm.Buffers, +g: Et.Longs(two, bs)) -> Fit(two):
  (Et.small(two, bs, g), Nc.wide(two, bs, g))

def Z(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers) -> Mm.Buffers:
  Pt.Back(Js(two), yb, z)

# Words that stay
# ---------------

def held(+two: Nat, +bs: Mm.Buffers, +p: Nat, h: Et.There(0n, two, bs, p)) -> Pt.Held(bs, Gr.U(p)):
  match h:
    case (+x, a):
      (x, (%Gr.zero.l(Gr.U(p)) : {Me.Read(bs, 0, _) == Some{x} : Mu()}; a))

def held.low(+two: Nat, +bs: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, 128n), +g: Et.Longs(two, bs)) -> Pt.Held(bs, Gr.U(p)):
  held(two, bs, p, Et.there(0n, two, bs, p, {==}, K.le.trans(1n+p, 128n, Sl.Slice.size(two), hp, {==}), g))

def held.short(+two: Nat, +bs: Mm.Buffers, +g: Et.Longs(two, bs)) -> Pt.Held(bs, Gr.U(Nat.add(Sl.Slice.links(two), 89n))):
  held(two, bs, Nat.add(Sl.Slice.links(two), 89n), Et.there(0n, two, bs, Nat.add(Sl.Slice.links(two), 89n), {==}, Sl.link.word(two, 89n, {==}), g))

def hits(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +g: Et.Longs(two, yb), +k: Et.Longs(two, z)) -> Pt.Hits(Js(two), yb, Z(two, yb, z)):
  Pt.hits(Js(two), yb, z, ((held.low(two, yb, 0n, {==}, g), held.low(two, z, 0n, {==}, k)), ((held.low(two, yb, 3n, {==}, g), held.low(two, z, 3n, {==}, k)), ((held.low(two, yb, 4n, {==}, g), held.low(two, z, 4n, {==}, k)), ((held.low(two, yb, 5n, {==}, g), held.low(two, z, 5n, {==}, k)), ((held.short(two, yb, g), held.short(two, z, k)), Nc.helds(64n, two, yb, z, {==}, g, k)))))))

def add.eq(z: Nat, +a: Nat, +b: Nat, +e: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(Nat.add(z, a), Nat.add(z, b)) == False{} : Bool}:
  match z:
    case 0n:
      e
    case 1n++z:
      add.eq(z, a, b, e)

def link.fits(+two: Nat, +q: Nat, +sm: Fit(two), +hq: Gc.Le(1n+q, 128n)) -> S.Yes(Nu.fits(Nm.n32(), Nat.add(Sl.Slice.links(two), q))):
  +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
  Nu.fits.le(Nm.n32(), n, Sl.Slice.size(two), K.le.trans(n, 1n+n, Sl.Slice.size(two), K.le.succ(n, n, K.le.refl(n)), Sl.link.word(two, q, hq)), Ln.fits(two, small(two, sm)))

# a link that is not At.short
def misses(+two: Nat, +q: Nat, +sm: Fit(two), +hq: Gc.Le(1n+q, 128n), +ne: {Nat.is_eq(q, 89n) == False{} : Bool}) -> Pt.Misses(Js(two), Gr.U(Nat.add(Sl.Slice.links(two), q))):
  +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
  +f = {link.fits(two, q, sm, hq) : S.Yes(Nu.fits(Nm.n32(), n))}
  (Pt.ne(n, 0n, f, {==}, {==}), (Pt.ne(n, 3n, f, {==}, {==}), (Pt.ne(n, 4n, f, {==}, {==}), (Pt.ne(n, 5n, f, {==}, {==}), (Pt.ne(n, Nat.add(Sl.Slice.links(two), 89n), f, link.fits(two, 89n, sm, {==}), add.eq(Sl.Slice.links(two), q, 89n, ne)), Nc.slot(0n, two, n, {==}, Sl.link.word(two, q, hq), K.p2.snd(Sw.Small(two), Nc.Wide(two), sm)))))))

def link.same(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Nat, +sm: Fit(two), +hq: Gc.Le(1n+q, 128n), +ne: {Nat.is_eq(q, 89n) == False{} : Bool}) -> {Me.Read(Z(two, yb, z), 0, Gr.U(Nat.add(Sl.Slice.links(two), q))) == Me.Read(z, 0, Gr.U(Nat.add(Sl.Slice.links(two), q))) : Mu()}:
  Pt.miss(Js(two), yb, z, Gr.U(Nat.add(Sl.Slice.links(two), q)), misses(two, q, sm, hq, ne))

def link.move(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Nat, +x: U32, +sm: Fit(two), +hq: Gc.Le(1n+q, 128n), +ne: {Nat.is_eq(q, 89n) == False{} : Bool}, h: S.Link.is(z, two, Gr.U(q), x)) -> S.Link.is(Z(two, yb, z), two, Gr.U(q), x):
  +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
  %Gr.nat(Sl.Slice.links(two), q) : {Me.Read(Z(two, yb, z), 0, _) == Some{x} : Mu()}
  Equal.trans(Mu(), Me.Read(Z(two, yb, z), 0, Gr.U(n)), Me.Read(z, 0, Gr.U(n)), Some{x}, link.same(two, yb, z, q, sm, hq, ne), (%Equal.sym(U32, Gr.U(n), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), Gr.nat(Sl.Slice.links(two), q)) : {Me.Read(z, 0, _) == Some{x} : Mu()}; h))

# What the end may change
# -----------------------

def raw(n: Nat, +js: List<&2, Nat>, +b: Bool, +r: Bool, +links: Nat, +start: U32, +yb: Mm.Buffers, +z: Mm.Buffers, h: Q.Raw.sim(n, b, r, links, start, yb, z)) -> Q.Raw.sim(n, b, r, links, start, yb, Pt.Back(js, yb, z)):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Inl{e}, t}:
      (Inl{e}, raw(p, js, b, r, links, start, yb, z, t))
    case 1n++p Tuple{Inr{e}, t}:
      (Inr{Pt.keep(js, yb, z, U32.add(start, Gr.U(p)), e)}, raw(p, js, b, r, links, start, yb, z, t))

def both(n: Nat, +js: List<&2, Nat>, +at: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, h: S.Words.both(n, z, 0, at, yb, 0, at)) -> S.Words.both(n, Pt.Back(js, yb, z), 0, at, yb, 0, at):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{e, t}:
      (Pt.keep(js, yb, z, Gr.U(Nat.add(at, p)), e), both(p, js, at, yb, z, t))

def status(i: Nat, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +s0: Q.Status(yb, Z(two, yb, z), 0n), h: Q.Status.of(i, yb, z, Nat.mul(i, Sl.Slice.size(two)))) -> Q.Status.of(i, yb, Z(two, yb, z), Nat.mul(i, Sl.Slice.size(two))):
  match i h:
    case 0n _:
      s0
    case 1n++i h:
      both(5n, Js(two), Nat.mul(1n+i, Sl.Slice.size(two)), yb, z, h)

def slices(k: Nat, +r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +s0: Q.Status(yb, Z(two, yb, z), 0n), h: Q.Slices.sim(k, 0n, r, two, yb, z)) -> Q.Slices.sim(k, 0n, r, two, yb, Z(two, yb, z)):
  match k h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{Tuple{a, s}, t}:
      ((raw(Sl.Slice.size(two), Js(two), Nat.is_eq(i, 0n), r, Sl.Slice.links(two), Sw.At(i, two), yb, z, a), status(i, two, yb, z, s0, s)), slices(i, r, two, yb, z, s0, t))

def low.no(r: Bool, +two: Nat) -> Gc.And({Q.Is.loose(r, Sl.Slice.links(two), 1n) == False{} : Bool}, {Q.Is.loose(r, Sl.Slice.links(two), 2n) == False{} : Bool}):
  match r:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def status.first(+r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +m: Q.Sim(True{}, r, two, yb, z), no: Gc.And({Q.Is.loose(r, Sl.Slice.links(two), 1n) == False{} : Bool}, {Q.Is.loose(r, Sl.Slice.links(two), 2n) == False{} : Bool}), h: Pt.Hits(Js(two), yb, Z(two, yb, z))) -> Q.Status(yb, Z(two, yb, z), 0n):
  match no h:
    case Tuple{n1, n2} Tuple{h0, Tuple{h3, Tuple{h4, _}}}:
      Inl{(h4, (h3, (Pt.keep(Js(two), yb, z, 2, Q.same(True{}, r, two, yb, z, 2n, Q.first.lt(two, 2n, {==}), n2, m)), (Pt.keep(Js(two), yb, z, 1, Q.same(True{}, r, two, yb, z, 1n, Q.first.lt(two, 1n, {==}), n1, m)), (h0, Unit{})))))}

def short(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, h: Pt.Hits(Js(two), yb, Z(two, yb, z))) -> {S.Link(Z(two, yb, z), two, G.At.short()) == S.Link(yb, two, G.At.short()) : Mu()}:
  match h:
    case (_, (_, (_, (_, (e, _))))):
      %Gr.nat(Sl.Slice.links(two), 89n) : {Me.Read(Z(two, yb, z), 0, _) == Me.Read(yb, 0, _) : Mu()}
      e

def ended.of(+r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +h: Pt.Hits(Js(two), yb, Z(two, yb, z)), +m: Q.Sim(True{}, r, two, yb, z), an: As.Ended(0n, r, two, yb, z)) -> As.Ended(0n, r, two, yb, Z(two, yb, z)):
  match an:
    case (+sm, (e, ((s1, (s2, s3)), (w, _)))):
      +js = {Js(two) : List<&2, Nat>}
      +y = {Z(two, yb, z) : Mm.Buffers}
      (sm, (Equal.trans(Mu(), W.Size(y, 0), W.Size(z, 0), W.Size(yb, 0), Pt.size(js, yb, z, 0), e),
        ((Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(y, 1), Mm.Buffers.at(z, 1), Mm.Buffers.at(yb, 1), Pt.other(js, yb, z, 1, {==}), s1), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(y, 2), Mm.Buffers.at(z, 2), Mm.Buffers.at(yb, 2), Pt.other(js, yb, z, 2, {==}), s2), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(y, 3), Mm.Buffers.at(z, 3), Mm.Buffers.at(yb, 3), Pt.other(js, yb, z, 3, {==}), s3))),
          (slices(64n, r, two, yb, z, status.first(r, two, yb, z, m, low.no(r, two), h), w), Inl{short(two, yb, z, h)}))))

# LEMMA
def ended(+r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +h: Pt.Hits(Js(two), yb, Z(two, yb, z)), +an: As.Ended(0n, r, two, yb, z)) -> As.Ended(0n, r, two, yb, Z(two, yb, z)):
  ended.of(r, two, yb, z, h, As.first(0n, r, two, yb, z, an), an)

# What the others read
# --------------------

def place.no(c: Bool, j: Nat, h: Gc.Le(1n+j, 5n)) -> Gc.And(Gc.Le(1n+Bt.Place(c, j), 128n), {Nat.is_eq(Bt.Place(c, j), 89n) == False{} : Bool}):
  match c j h:
    case True{} 0n _:
      ({==}, {==})
    case True{} 1n _:
      ({==}, {==})
    case True{} 2n _:
      ({==}, {==})
    case True{} 3n _:
      ({==}, {==})
    case True{} 4n _:
      ({==}, {==})
    case True{} 5n+(+j) h:
      K.ff(Gc.And(Gc.Le(1n+Bt.Place(True{}, 5n+j), 128n), {Nat.is_eq(Bt.Place(True{}, 5n+j), 89n) == False{} : Bool}), h)
    case False{} 0n _:
      ({==}, {==})
    case False{} 1n _:
      ({==}, {==})
    case False{} 2n _:
      ({==}, {==})
    case False{} 3n _:
      ({==}, {==})
    case False{} 4n _:
      ({==}, {==})
    case False{} 5n+(+j) h:
      K.ff(Gc.And(Gc.Le(1n+Bt.Place(False{}, 5n+j), 128n), {Nat.is_eq(Bt.Place(False{}, 5n+j), 89n) == False{} : Bool}), h)

def same.to(+two: Nat, +cs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Nat, +sm: Fit(two), h: Em.Same(0n, two, Nat.add(Sl.Slice.links(two), q), cs, z), no: Gc.And(Gc.Le(1n+q, 128n), {Nat.is_eq(q, 89n) == False{} : Bool})) -> Em.Same(0n, two, Nat.add(Sl.Slice.links(two), q), cs, Z(two, yb, z)):
  match no:
    case (+hq, +ne):
      +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
      Equal.trans(Mu(), Me.Read(Z(two, yb, z), 0, Em.At.word(0n, two, n)), Me.Read(z, 0, Em.At.word(0n, two, n)), Me.Read(cs, 0, Em.At.word(0n, two, n)), (%Equal.sym(U32, Em.At.word(0n, two, n), Gr.U(n), Gr.zero.l(Gr.U(n))) : {Me.Read(Z(two, yb, z), 0, _) == Me.Read(z, 0, _) : Mu()}; link.same(two, yb, z, q, sm, hq, ne)), h)

def five(k: Nat, +two: Nat, +c: Bool, +cs: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers, +sm: Fit(two), +hk: Gc.Le(k, 5n), h: Cc.Five(k, 0n, two, c, cs, z)) -> Cc.Five(k, 0n, two, c, cs, Z(two, yb, z)):
  match k h:
    case 0n _:
      Unit{}
    case 1n++j Tuple{e, t}:
      (same.to(two, cs, yb, z, Bt.Place(c, j), sm, e, place.no(c, j, hk)), five(j, two, c, cs, yb, z, sm, K.le.trans(j, 1n+j, 5n, K.le.succ(j, j, K.le.refl(j)), hk), t))

def knows(+q: Er.Rep, +en: U32, +jo: U32, +rd: U32, +two: Nat, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ft: Fit(two), h: Root.Knows(q, en, jo, rd, two, r, yb, cs, z)) -> Root.Knows(q, en, jo, rd, two, r, yb, cs, Z(two, yb, z)):
  match h:
    case ((+sm, a), (b, (c, (e, (f, v))))):
      ((sm, a), (b, (c, (Equal.trans(Mu(), W.Size(Z(two, yb, z), 0), W.Size(z, 0), W.Size(cs, 0), Pt.size(Js(two), yb, z, 0), e), (five(5n, two, Bool.not(Bool.not(r)), cs, yb, z, ft, {==}, f), v)))))

def firsts(r: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +e: U32, +w: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +sm: Fit(two), h: N.Firsts(z, two, Me.Bit(r), e, w, m, p, k, c)) -> N.Firsts(Z(two, yb, z), two, Me.Bit(r), e, w, m, p, k, c):
  match r h:
    case True{} Tuple{a1, Tuple{Inl{Tuple{a2, Tuple{+x, Tuple{a3, a4}}}}, a5}}:
      (link.move(two, yb, z, 51n, e, sm, {==}, {==}, a1), (Inl{(a2, (x, (link.move(two, yb, z, 83n, x, sm, {==}, {==}, a3), a4)))}, link.move(two, yb, z, 53n, N.Pieces.word(m, p, k, c), sm, {==}, {==}, a5)))
    case True{} Tuple{a1, Tuple{Inr{a3}, a5}}:
      (link.move(two, yb, z, 51n, e, sm, {==}, {==}, a1), (Inr{link.move(two, yb, z, 83n, Gr.U(w), sm, {==}, {==}, a3)}, link.move(two, yb, z, 53n, N.Pieces.word(m, p, k, c), sm, {==}, {==}, a5)))
    case False{} Tuple{a1, Tuple{Inl{Tuple{a2, Tuple{+x, Tuple{a3, a4}}}}, a5}}:
      (link.move(two, yb, z, 50n, e, sm, {==}, {==}, a1), (Inl{(a2, (x, (link.move(two, yb, z, 82n, x, sm, {==}, {==}, a3), a4)))}, link.move(two, yb, z, 52n, N.Pieces.word(m, p, k, c), sm, {==}, {==}, a5)))
    case False{} Tuple{a1, Tuple{Inr{a3}, a5}}:
      (link.move(two, yb, z, 50n, e, sm, {==}, {==}, a1), (Inr{link.move(two, yb, z, 82n, Gr.U(w), sm, {==}, {==}, a3)}, link.move(two, yb, z, 52n, N.Pieces.word(m, p, k, c), sm, {==}, {==}, a5)))

# The banks
# ---------

def turned.first(q: Bool, +two: Nat, +i: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +sm: Fit(two), +hi: Gc.Le(1n+i, 128n), +ne: {Nat.is_eq(i, 89n) == False{} : Bool}, h: Bn.Turned(q, yb, z, two, 0n, i)) -> Bn.Turned(q, yb, Z(two, yb, z), two, 0n, i):
  match q:
    case True{}:
      Equal.trans(Mu(), Bt.Slot(Z(two, yb, z), two, 0n, i), Bt.Slot(z, two, 0n, i), Maybe.map(&2, U32, U32, x => U32.xor(x, 1), Bt.Slot(yb, two, 0n, i)), link.same(two, yb, z, i, sm, hi, ne), h)
    case False{}:
      Equal.trans(Mu(), Bt.Slot(Z(two, yb, z), two, 0n, i), Bt.Slot(z, two, 0n, i), Bt.Slot(yb, two, 0n, i), link.same(two, yb, z, i, sm, hi, ne), h)

def own.one(p: Nat, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +sm: Fit(two), h: Bn.Turned(Nat.is_eq(p, 0n), yb, z, two, p, 48n)) -> Bn.Turned(Nat.is_eq(p, 0n), yb, Z(two, yb, z), two, p, 48n):
  match p h:
    case 0n h:
      turned.first(True{}, two, 48n, yb, z, sm, {==}, {==}, h)
    case 1n++i h:
      Pt.keep(Js(two), yb, z, Gr.U(Nat.add(Nat.mul(1n+i, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 48n))), h)

def own(k: Nat, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +sm: Fit(two), h: X.Own.turned(k, yb, z, two, 0n)) -> X.Own.turned(k, yb, Z(two, yb, z), two, 0n):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, t}:
      (own.one(p, two, yb, z, sm, a), own(p, two, yb, z, sm, t))

def class.at(p: Nat, h: Gc.Le(1n+p, 6n)) -> Gc.And(Gc.Le(1n+Nat.add(90n, p), 128n), {Nat.is_eq(Nat.add(90n, p), 89n) == False{} : Bool}):
  (K.le.trans(1n+Nat.add(90n, p), 96n, 128n, h, {==}), {==})

def class.one(q: Bool, +two: Nat, +i: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +sm: Fit(two), no: Gc.And(Gc.Le(1n+i, 128n), {Nat.is_eq(i, 89n) == False{} : Bool}), h: Bn.Turned(q, yb, z, two, 0n, i)) -> Bn.Turned(q, yb, Z(two, yb, z), two, 0n, i):
  match no:
    case (a, b):
      turned.first(q, two, i, yb, z, sm, a, b, h)

def classes(k: Nat, +two: Nat, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +sm: Fit(two), +hk: Gc.Le(k, 6n), h: X.Classes.turned(k, yb, z, two, 0n, w)) -> X.Classes.turned(k, yb, Z(two, yb, z), two, 0n, w):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, t}:
      (class.one(Nat.is_eq(0n, 0n) && Nat.is_le(w, Bn.Pow(p)), two, Nat.add(90n, p), yb, z, sm, class.at(p, hk), a), classes(p, two, w, yb, z, sm, K.le.trans(p, 1n+p, 6n, K.le.succ(p, p, K.le.refl(p)), hk), t))

def took(+two: Nat, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +sm: Fit(two), h: X.Took(yb, z, two, 0n, w)) -> X.Took(yb, Z(two, yb, z), two, 0n, w):
  match h:
    case (a, b):
      (own(64n, two, yb, z, sm, a), classes(6n, two, w, yb, z, sm, {==}, b))

# What the host reads
# -------------------

def link.stay(+two: Nat, +q: Nat, +x: U32, +yb: Mm.Buffers, +z: Mm.Buffers, e: Ho.Stays(two, yb, z, q), h: S.Link.is(yb, two, Gr.U(q), x)) -> S.Link.is(Z(two, yb, z), two, Gr.U(q), x):
  Ho.stay(two, yb, Z(two, yb, z), q, x, Pt.keep(Js(two), yb, z, Em.At.word(0n, two, Nat.add(Sl.Slice.links(two), q)), e), h)

def word.stay(+i: U32, +x: U32, +yb: Mm.Buffers, +y: Mm.Buffers, e: {Me.Read(y, 0, i) == Me.Read(yb, 0, i) : Mu()}, h: S.Control.is(yb, i, x)) -> S.Control.is(y, i, x):
  Equal.trans(Mu(), Me.Read(y, 0, i), Me.Read(yb, 0, i), Some{x}, e, h)

def question.of(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +hz: S.Control.is(yb, 0, 0), +sh: {S.Link(Z(two, yb, z), two, G.At.short()) == S.Link(yb, two, G.At.short()) : Mu()}, o: Lane.Question.open(yb, two), f: @+q: U32 -> S.Control.is(yb, 34, q) -> S.Control.is(Z(two, yb, z), 34, q), +sz: {W.Size(Z(two, yb, z), 1) == W.Size(yb, 1) : Mu()}, k1: Ho.Stays(two, yb, z, 123n), k2: Ho.Stays(two, yb, z, 49n), h: Pt.Hits(Js(two), yb, Z(two, yb, z))) -> N.Question.now(Z(two, yb, z), two):
  match o h:
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{+hs, Tuple{hx, Tuple{ha, Tuple{hp, hm}}}}, Tuple{Tuple{+n2, wa}, Tuple{_, pg}}}}}}}} Tuple{h0, Tuple{h3, _}}:
      +y = {Z(two, yb, z) : Mm.Buffers}
      +e = {Ho.ctl.one(yb, 0, s, 0, hs, hz) : {s == 0 : U32}}
      (s, (x, (a, (p, (m, ((word.stay(0, s, yb, y, h0, hs), (word.stay(3, x, yb, y, h3, hx), (link.stay(two, 123n, a, yb, z, k1, ha), (Equal.trans(Mu(), S.Link(y, two, G.At.short()), S.Link(yb, two, G.At.short()), Some{p}, sh, hp), link.stay(two, 49n, m, yb, z, k2, hm))))),
        (Ho.asks.no(s, x, a, p, m, (n2, wa)), (Inl{e}, (Inl{e}, Xw.over(yb, y, p, m, n2, f, sz, pg))))))))))

def fit(-p: Data, +two: Nat, +a: S.All, +yb: Mm.Buffers, +z: Mm.Buffers, k2: Ho.Stays(two, yb, z, 49n), h: Pt.Hits(Js(two), yb, Z(two, yb, z)), f: N.Asks.fit(p, two, a, yb)) -> N.Asks.fit(p, two, a, Z(two, yb, z)):
  match h f:
    case Tuple{h0, _} Inl{Tuple{+s, Tuple{hs, g}}}:
      Inl{(s, (word.stay(0, s, yb, Z(two, yb, z), h0, hs), g))}
    case _ Inr{Tuple{x, Tuple{+y, Tuple{d, e}}}}:
      Inr{(x, (y, (link.stay(two, 49n, y, yb, z, k2, d), e)))}

def counts(+two: Nat, +yb: Mm.Buffers, +y: Mm.Buffers, h: Pt.Hits(Js(two), yb, y)) -> Pt.Hits(Nc.Counts(two), yb, y):
  match h:
    case (_, (_, (_, (_, (_, c))))):
      c

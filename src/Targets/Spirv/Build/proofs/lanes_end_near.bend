# What the last code of a lane leaves is what the state allows
# ============================================================
#
# The steps of ./lanes_end_told.bend, ./lanes_end_count.bend and ./lanes_end_first.bend say which words they write. Here they are Near of ./lanes_still.bend, from the words that the lane saved (yb) to the last ones (z).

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
import ./lanes_end_first.bend as Fw
import ./lanes_still_lane.bend as L0
import ./lanes_still_state.bend as As

# the words of the board and of the bank
def Two(b: Bool) -> Ew.Nats():
  Con{48n, Er.Board(b)}

def Allowed(xs: Ew.Nats(), +r: Bool) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Q.Is.link(r, x) && Allowed(rest, r)

def allowed(b: Bool) -> S.Yes(Allowed(Two(b), Bool.not(b))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def may.if(q: Bool, +n: Nat, +x: Nat, +rest: Ew.Nats(), +r: Bool, +e: {Nat.is_eq(n, x) == q : Bool}, h: S.Yes(q || Q.Has(rest, n)), +a: S.Yes(Q.Is.link(r, x) && Allowed(rest, r)), next: S.Yes(Q.Has(rest, n)) -> S.Yes(Q.Is.link(r, n))) -> S.Yes(Q.Is.link(r, n)):
  match q:
    case True{}:
      %Equal.sym(Nat, n, x, K.eq.nat(n, x, e)) : S.Yes(Q.Is.link(r, _))
      K.and.l(Q.Is.link(r, x), Allowed(rest, r), a)
    case False{}:
      next(h)

def may(xs: Ew.Nats(), +n: Nat, +r: Bool, h: S.Yes(Q.Has(xs, n)), +a: S.Yes(Allowed(xs, r))) -> S.Yes(Q.Is.link(r, n)):
  match xs:
    case Nil{}:
      K.ff(S.Yes(Q.Is.link(r, n)), h)
    case Con{+x, +rest}:
      may.if(Nat.is_eq(n, x), n, x, rest, r, {==}, h, a, g => may(rest, n, r, g, K.and.r(Q.Is.link(r, x), Allowed(rest, r), a)))

def loose(b: Bool, +xs: Ew.Nats(), +r: Bool, +links: Nat, +p: Nat, h: S.Yes(b && Q.Has(xs, Nat.sub(p, links))), +a: S.Yes(Allowed(xs, r))) -> S.Yes(b && Q.Is.loose(r, links, p)):
  match b:
    case True{}:
      %Equal.sym(Bool, Q.Is.link(r, Nat.sub(p, links)), True{}, may(xs, Nat.sub(p, links), r, h, a)) : S.Yes(Q.Is.host(p) || _)
      K.or.t(Q.Is.host(p))
    case False{}:
      h

# One slice
# ---------

def sim(n: Nat, +b: Bool, +xs: Ew.Nats(), +r: Bool, +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +a: S.Yes(Allowed(xs, r)), h: Ew.Slice.but(n, b, xs, links, start, bs, cs)) -> Q.Raw.sim(n, b, r, links, start, bs, cs):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Inl{e}, more}:
      (Inl{loose(b, xs, r, links, p, e, a)}, sim(p, b, xs, r, links, start, bs, cs, a, more))
    case 1n++p Tuple{Inr{e}, more}:
      (Inr{e}, sim(p, b, xs, r, links, start, bs, cs, a, more))

# first the words xs, then any that may change
def sim.join(n: Nat, +b: Bool, +xs: Ew.Nats(), +r: Bool, +links: Nat, +start: U32, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +a: S.Yes(Allowed(xs, r)), h: Ew.Slice.but(n, b, xs, links, start, as, bs), g: Q.Raw.sim(n, b, r, links, start, bs, cs)) -> Q.Raw.sim(n, b, r, links, start, as, cs):
  match n h g:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{Inl{e}, more} Tuple{_, rest}:
      (Inl{loose(b, xs, r, links, p, e, a)}, sim.join(p, b, xs, r, links, start, as, bs, cs, a, more, rest))
    case 1n++p Tuple{Inr{_}, more} Tuple{Inl{f}, rest}:
      (Inl{f}, sim.join(p, b, xs, r, links, start, as, bs, cs, a, more, rest))
    case 1n++p Tuple{Inr{e}, more} Tuple{Inr{f}, rest}:
      +j = {U32.add(start, Gr.U(p)) : U32}
      (Inr{Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Me.Read(bs, 0, j), Me.Read(as, 0, j), f, e)}, sim.join(p, b, xs, r, links, start, as, bs, cs, a, more, rest))

# the first words of a slice, that no step writes but the last one of the first lane
def heads(n: Nat, +i: Nat, +l: Nat, +xs: Ew.Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hi: Gc.Le(1n+i, 64n), +hn: Gc.Le(n, 128n), +z: {Q.Has(xs, 0n) == False{} : Bool}, +h: Ew.But(l, xs, two, bs, cs)) -> S.Words.both(n, cs, 0, Nat.mul(i, Sl.Slice.size(two)), bs, 0, Nat.mul(i, Sl.Slice.size(two))):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +m = {Nat.mul(i, Sl.Slice.size(two)) : Nat}
      +lp = {K.le.trans(p, 1n+p, 128n, K.le.succ(p, p, K.le.refl(p)), hn) : Gc.Le(p, 128n)}
      ((%Equal.sym(U32, Gr.U(Nat.add(m, p)), U32.add(Sw.At(i, two), Gr.U(p)), Gr.nat(m, p)) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>};
        Ew.same(i, l, xs, two, bs, cs, p, K.le.lt(i, 64n, hi), K.le.lt(p, Sl.Slice.size(two), K.le.trans(1n+p, 128n, Sl.Slice.size(two), hn, {==})), Q.loose.no(Nat.is_eq(i, l), Q.Has(xs, Nat.sub(p, Sl.Slice.links(two))), (%Equal.sym(Nat, Nat.sub(p, Sl.Slice.links(two)), 0n, Em.sub.word(two, p, lp)) : {Q.Has(xs, _) == False{} : Bool}; z)), h)),
        heads(p, i, l, xs, two, bs, cs, hi, lp, z, h))

def two.zero(b: Bool) -> {Q.Has(Two(b), 0n) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# Another lane than the first one
# -------------------------------

def one(+i: Nat, +l: Nat, +b: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +hi: Gc.Le(1n+i, 64n), +h: Ew.But(l, Two(b), two, yb, z)) -> Q.One.sim(i, l, Bool.not(b), two, yb, z):
  (sim(Sl.Slice.size(two), Nat.is_eq(i, l), Two(b), Bool.not(b), Sl.Slice.links(two), Sw.At(i, two), yb, z, allowed(b), Ew.slices.at(64n, i, l, Two(b), two, yb, z, K.le.lt(i, 64n, hi), h)), Q.status.of(i, yb, z, Nat.mul(i, Sl.Slice.size(two)), heads(5n, i, l, Two(b), two, yb, z, hi, {==}, two.zero(b), h)))

def all(k: Nat, +l: Nat, +b: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +hk: Gc.Le(k, 64n), +h: Ew.But(l, Two(b), two, yb, z)) -> Q.Slices.sim(k, l, Bool.not(b), two, yb, z):
  match k:
    case 0n:
      Unit{}
    case 1n++i:
      (one(i, l, b, two, yb, z, hk, h), all(i, l, b, two, yb, z, K.le.trans(i, 1n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), h))

# the word At.short is none of xs
def short.same(+l: Nat, +xs: Ew.Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +z: {Q.Has(xs, 89n) == False{} : Bool}, +h: Ew.But(l, xs, two, bs, cs)) -> {S.Link(cs, two, G.At.short()) == S.Link(bs, two, G.At.short()) : Maybe<&2, U32>}:
  +k = Sl.Slice.links(two)
  +p = {Nat.add(k, 89n) : Nat}
  +e = {Equal.trans(U32, U32.add(Sw.At(0n, two), Gr.U(p)), Gr.U(p), U32.add(Gr.U(k), 89), Gr.zero.l(Gr.U(p)), Gr.nat(k, 89n)) : {U32.add(Sw.At(0n, two), Gr.U(p)) == U32.add(Gr.U(k), 89) : U32}}
  %e : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  Ew.same(0n, l, xs, two, bs, cs, p, {==}, K.le.lt(p, Sl.Slice.size(two), Sl.link.word(two, 89n, {==})), Q.loose.no(Nat.is_eq(0n, l), Q.Has(xs, Nat.sub(p, k)), (%Equal.sym(Nat, Nat.sub(p, k), 89n, K.sub.add(k, 89n)) : {Q.Has(xs, _) == False{} : Bool}; z)), h)

def two.short(b: Bool) -> {Q.Has(Two(b), 89n) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LEMMA. The words that a lane from 1 on leaves
def other(+l: Nat, +b: Bool, +two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +sm: Sw.Small(two), +e: {W.Size(z, 0) == W.Size(yb, 0) : Maybe<&2, U32>}, +sh: Sc.Shared.same(z, yb), +h: Ew.But(l, Two(b), two, yb, z)) -> As.Ended(l, Bool.not(b), two, yb, z):
  (sm, (e, (sh, (all(64n, l, b, two, yb, z, {==}, h), Inl{short.same(l, Two(b), two, yb, z, two.short(b), h)}))))

# The first lane
# --------------

def word.same(+p: Nat, +b: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hp: Gc.Le(1n+p, 128n), +nl: {Q.Is.loose(Bool.not(b), Sl.Slice.links(two), p) == False{} : Bool}, +h: Q.Raw.sim(Sl.Slice.size(two), True{}, Bool.not(b), Sl.Slice.links(two), Sw.At(0n, two), bs, cs)) -> {Me.Read(cs, 0, Gr.U(p)) == Me.Read(bs, 0, Gr.U(p)) : Maybe<&2, U32>}:
  %Gr.zero.l(Gr.U(p)) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  Q.raw.word(True{}, Bool.not(b), Sl.Slice.links(two), 0, bs, cs, p, nl, Q.raws(Sl.Slice.size(two), p, True{}, Bool.not(b), Sl.Slice.links(two), 0, bs, cs, K.le.lt(p, Sl.Slice.size(two), K.le.trans(1n+p, 128n, Sl.Slice.size(two), hp, {==})), h))

def to.both(+i: U32, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, a: S.Control.is(bs, i, x), c: S.Control.is(cs, i, x)) -> {Me.Read(cs, 0, i) == Me.Read(bs, 0, i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, i), Some{x}, Me.Read(bs, 0, i), c, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, i), Some{x}, a))

# the status and the words of a question after its end. ask: whether it asks for memory now
def status.if(ask: Bool, +st: U32, +a3: U32, +a4: U32, +x4: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, zero: {ask == True{} : Bool} -> {st == 0 : U32}, b0: S.Control.is(bs, 0, st), b3: S.Control.is(bs, 3, a3), b4: S.Control.is(bs, 4, a4),
  c0: S.Control.is(cs, 0, Bool.pick(U32, ask, 4, st)), c3: S.Control.is(cs, 3, Bool.pick(U32, ask, 1, a3)), c4: S.Control.is(cs, 4, Bool.pick(U32, ask, x4, a4)), w1: {Me.Read(cs, 0, 1) == Me.Read(bs, 0, 1) : Maybe<&2, U32>}, w2: {Me.Read(cs, 0, 2) == Me.Read(bs, 0, 2) : Maybe<&2, U32>}) -> Q.Status(bs, cs, 0n):
  match ask:
    case True{}:
      Inr{((%zero({==}) : S.Control.is(bs, 0, _); b0), Inr{c0})}
    case False{}:
      Inl{(to.both(4, a4, bs, cs, b4, c4), (to.both(3, a3, bs, cs, b3, c3), (w2, (w1, (to.both(0, st, bs, cs, b0, c0), Unit{})))))}

# what Owner.end leaves in the words that the host reads
def status.host(w: Fw.Words, v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +u1: {Me.Read(cs, 0, 1) == Me.Read(bs, 0, 1) : Maybe<&2, U32>}, +u2: {Me.Read(cs, 0, 2) == Me.Read(bs, 0, 2) : Maybe<&2, U32>}, al: C.All(Fw.Cells(w), 0, Fw.Links(two), bs), h: Fw.Ended(w, v, two, b, c, bs, cs, 2, 0)) -> Q.Status(bs, cs, 0n):
  match w v al h:
    case Fw.Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Fw.Vals{+m, +tn, +lf, +ag, +en} Tuple{Tuple{a0, _}, Tuple{Tuple{a3x, _}, Tuple{Tuple{a4x, _}, _}}} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{c0, Tuple{c3, Tuple{c4, _}}}, _}}}}:
      status.if(U32.is_eq(q, 1) && U32.is_eq(st, 0), st, a3, a4, O.Right(G.Spare.pages(), U32.to_nat(U32.and(cl, 31))), bs, cs, ee => No.eq.of(st, 0, K.and.r(U32.is_eq(q, 1), U32.is_eq(st, 0), ee)), a0, a3x, a4x, c0, c3, c4, u1, u2)

def zero.no(r: Bool) -> {Q.Is.link(r, 0n) == False{} : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      {==}

def not.loose(+p: Nat, +two: Nat, +b: Bool, +hp: Gc.Le(p, 128n), +h: {Q.Is.host(p) == False{} : Bool}) -> {Q.Is.loose(Bool.not(b), Sl.Slice.links(two), p) == False{} : Bool}:
  %Equal.sym(Nat, Nat.sub(p, Sl.Slice.links(two)), 0n, Em.sub.word(two, p, hp)) : {Q.Is.host(p) || Q.Is.link(Bool.not(b), _) == False{} : Bool}
  %Equal.sym(Bool, Q.Is.host(p), False{}, h) : {_ || Q.Is.link(Bool.not(b), 0n) == False{} : Bool}
  zero.no(Bool.not(b))

def status.first(+w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +al: C.All(Fw.Cells(w), 0, Fw.Links(two), bs), +h: Q.Raw.sim(Sl.Slice.size(two), True{}, Bool.not(b), Sl.Slice.links(two), Sw.At(0n, two), bs, cs), +g: Fw.Ended(w, v, two, b, c, bs, cs, 2, 0)) -> Q.Status(bs, cs, 0n):
  status.host(w, v, two, b, c, bs, cs, word.same(1n, b, two, bs, cs, {==}, not.loose(1n, two, b, {==}, {==}), h), word.same(2n, b, two, bs, cs, {==}, not.loose(2n, two, b, {==}, {==}), h), al, g)

def tr(+at: Nat, +p: Nat, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, a: {Me.Read(bs, 0, Gr.U(Nat.add(at, p))) == Me.Read(as, 0, Gr.U(Nat.add(at, p))) : Maybe<&2, U32>}, c: {Me.Read(cs, 0, Gr.U(Nat.add(at, p))) == Me.Read(bs, 0, Gr.U(Nat.add(at, p))) : Maybe<&2, U32>}) -> {Me.Read(cs, 0, Gr.U(Nat.add(at, p))) == Me.Read(as, 0, Gr.U(Nat.add(at, p))) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Gr.U(Nat.add(at, p))), Me.Read(bs, 0, Gr.U(Nat.add(at, p))), Me.Read(as, 0, Gr.U(Nat.add(at, p))), c, a)

# both steps
def status.join(+at: Nat, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, a: S.Words.both(5n, bs, 0, at, as, 0, at), h: Q.Status(bs, cs, at)) -> Q.Status(as, cs, at):
  match a h:
    case Tuple{+a4, Tuple{+a3, Tuple{+a2, Tuple{+a1, Tuple{+a0, _}}}}} Inl{Tuple{c4, Tuple{c3, Tuple{c2, Tuple{c1, Tuple{c0, _}}}}}}:
      Inl{(tr(at, 4n, as, bs, cs, a4, c4), (tr(at, 3n, as, bs, cs, a3, c3), (tr(at, 2n, as, bs, cs, a2, c2), (tr(at, 1n, as, bs, cs, a1, c1), (tr(at, 0n, as, bs, cs, a0, c0), Unit{})))))}
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a0, _}}}}} Inr{Tuple{z, more}}:
      Inr{(Equal.trans(Maybe<&2, U32>, Me.Read(as, 0, Gr.U(at)), Me.Read(bs, 0, Gr.U(at)), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, Gr.U(at)), Me.Read(as, 0, Gr.U(at)), (%K.add.zero(at) : {Me.Read(bs, 0, Gr.U(_)) == Me.Read(as, 0, Gr.U(_)) : Maybe<&2, U32>}; a0)), z), more)}

def status.joins(i: Nat, +at: Nat, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, a: S.Words.both(5n, bs, 0, at, as, 0, at), h: Q.Status.of(i, bs, cs, at)) -> Q.Status.of(i, as, cs, at):
  match i a h:
    case 0n a h:
      status.join(at, as, bs, cs, a, h)
    case 1n++_ Tuple{a4, Tuple{a3, Tuple{a2, Tuple{a1, Tuple{a0, _}}}}} Tuple{c4, Tuple{c3, Tuple{c2, Tuple{c1, Tuple{c0, _}}}}}:
      (tr(at, 4n, as, bs, cs, a4, c4), (tr(at, 3n, as, bs, cs, a3, c3), (tr(at, 2n, as, bs, cs, a2, c2), (tr(at, 1n, as, bs, cs, a1, c1), (tr(at, 0n, as, bs, cs, a0, c0), Unit{})))))

# another slice stays as it was
def still(n: Nat, +i: Nat, +b: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hn: Gc.Le(n, 128n), +h: Q.Raw.sim(Sl.Slice.size(two), False{}, Bool.not(b), Sl.Slice.links(two), Sw.At(i, two), bs, cs)) -> S.Words.both(n, cs, 0, Nat.mul(i, Sl.Slice.size(two)), bs, 0, Nat.mul(i, Sl.Slice.size(two))):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +m = {Nat.mul(i, Sl.Slice.size(two)) : Nat}
      ((%Equal.sym(U32, Gr.U(Nat.add(m, p)), U32.add(Sw.At(i, two), Gr.U(p)), Gr.nat(m, p)) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>};
        Q.raw.word(False{}, Bool.not(b), Sl.Slice.links(two), Sw.At(i, two), bs, cs, p, {==}, Q.raws(Sl.Slice.size(two), p, False{}, Bool.not(b), Sl.Slice.links(two), Sw.At(i, two), bs, cs, K.le.lt(p, Sl.Slice.size(two), K.le.trans(1n+p, 128n, Sl.Slice.size(two), hn, {==})), h))),
        still(p, i, b, two, bs, cs, K.le.trans(p, 1n+p, 128n, K.le.succ(p, p, K.le.refl(p)), hn), h))

def later(i: Nat, +w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +cs: Mm.Buffers, +z: Mm.Buffers, +al: C.All(Fw.Cells(w), 0, Fw.Links(two), cs), +g: Fw.Ended(w, v, two, b, c, cs, z, 2, 0), +h: Q.Raw.sim(Sl.Slice.size(two), Nat.is_eq(i, 0n), Bool.not(b), Sl.Slice.links(two), Sw.At(i, two), cs, z)) -> Q.Status.of(i, cs, z, Nat.mul(i, Sl.Slice.size(two))):
  match i:
    case 0n:
      status.first(w, v, two, b, c, cs, z, al, h, g)
    case 1n++i:
      still(5n, 1n+i, b, two, cs, z, {==}, h)

def Steps(+w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +vs: List<&2, U32>, +cs: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Gc.Le(c, 6n), Gc.And(L.Room(vs), Gc.And(Et.Longs(two, cs), Gc.And(L.Has.all(Fw.Facts(v, two, b, c), vs), Gc.And(C.All(Fw.Cells(w), 0, Fw.Links(two), cs), Fw.Ran(w, v, two, b, c, vs, cs, z))))))

def first.one(+i: Nat, +w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +vs: List<&2, U32>, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +hi: Gc.Le(1n+i, 64n), +h: Ew.But(0n, Two(b), two, yb, cs), s: Steps(w, v, two, b, c, vs, cs, z)) -> Q.One.sim(i, 0n, Bool.not(b), two, yb, z):
  match s:
    case (+hc, (+rm, (+g, (+ha, (+al, (+run, (+af, +en))))))):
      +r = {Fw.but(w, v, i, two, b, c, vs, cs, z, hc, rm, g, ha, al, hi, (run, (af, en))) : Q.Raw.sim(Sl.Slice.size(two), Nat.is_eq(i, 0n), Bool.not(b), Sl.Slice.links(two), Sw.At(i, two), cs, z)}
      (sim.join(Sl.Slice.size(two), Nat.is_eq(i, 0n), Two(b), Bool.not(b), Sl.Slice.links(two), Sw.At(i, two), yb, cs, z, allowed(b), Ew.slices.at(64n, i, 0n, Two(b), two, yb, cs, K.le.lt(i, 64n, hi), h), r),
        status.joins(i, Nat.mul(i, Sl.Slice.size(two)), yb, cs, z, heads(5n, i, 0n, Two(b), two, yb, cs, hi, {==}, two.zero(b), h), later(i, w, v, two, b, c, cs, z, al, en, r)))

def first.all(k: Nat, +w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +vs: List<&2, U32>, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +hk: Gc.Le(k, 64n), +h: Ew.But(0n, Two(b), two, yb, cs), +s: Steps(w, v, two, b, c, vs, cs, z)) -> Q.Slices.sim(k, 0n, Bool.not(b), two, yb, z):
  match k:
    case 0n:
      Unit{}
    case 1n++i:
      (first.one(i, w, v, two, b, c, vs, yb, cs, z, hk, h, s), first.all(i, w, v, two, b, c, vs, yb, cs, z, K.le.trans(i, 1n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), h, s))

# the wish: with it, and with the status 0, the lane asks
def wish.if(ask: Bool, +q: U32, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, one: {ask == True{} : Bool} -> {q == 1 : U32}, a: S.Link.is(bs, two, G.At.short(), q), h: S.Link.is(cs, two, G.At.short(), Bool.pick(U32, ask, 2, q))) -> Q.Wish(two, bs, cs):
  match ask:
    case True{}:
      Inr{(%one({==}) : S.Link.is(bs, two, G.At.short(), _); a)}
    case False{}:
      Inl{Equal.trans(Maybe<&2, U32>, S.Link(cs, two, G.At.short()), Some{q}, S.Link(bs, two, G.At.short()), h, Equal.sym(Maybe<&2, U32>, S.Link(bs, two, G.At.short()), Some{q}, a))}

def wish.host(w: Fw.Words, v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, al: C.All(Fw.Cells(w), 0, Fw.Links(two), bs), h: Fw.Ended(w, v, two, b, c, bs, cs, 2, 0)) -> Q.Wish(two, bs, cs):
  match w v al h:
    case Fw.Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Fw.Vals{+m2, +tn, +lf, +ag, +en} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{l89, _}}}}}}}}}}}}}}}}}}}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{h89, _}}}}}:
      wish.if(U32.is_eq(q, 1) && U32.is_eq(st, 0), q, two, bs, cs, ee => No.eq.of(q, 1, K.and.l(U32.is_eq(q, 1), U32.is_eq(st, 0), ee)), Ob.link(bs, two, G.At.short(), q, l89), h89)

def wish.join(+two: Nat, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +a: {S.Link(bs, two, G.At.short()) == S.Link(as, two, G.At.short()) : Maybe<&2, U32>}, h: Q.Wish(two, bs, cs)) -> Q.Wish(two, as, cs):
  match h:
    case Inl{e}:
      Inl{Equal.trans(Maybe<&2, U32>, S.Link(cs, two, G.At.short()), S.Link(bs, two, G.At.short()), S.Link(as, two, G.At.short()), e, a)}
    case Inr{o}:
      Inr{Equal.trans(Maybe<&2, U32>, S.Link(as, two, G.At.short()), S.Link(bs, two, G.At.short()), Some{1}, Equal.sym(Maybe<&2, U32>, S.Link(bs, two, G.At.short()), S.Link(as, two, G.At.short()), a), o)}

def wish.first(+w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +vs: List<&2, U32>, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +h: Ew.But(0n, Two(b), two, yb, cs), s: Steps(w, v, two, b, c, vs, cs, z)) -> Q.Wish(two, yb, z):
  match s:
    case (_, (_, (_, (_, (al, (_, (_, en))))))):
      wish.join(two, yb, cs, z, short.same(0n, Two(b), two, yb, cs, two.short(b), h), wish.host(w, v, two, b, c, cs, z, al, en))

# LEMMA. The words that the first lane leaves
def first(+w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +vs: List<&2, U32>, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +sm: Sw.Small(two), +e: {W.Size(z, 0) == W.Size(yb, 0) : Maybe<&2, U32>}, +sh: Sc.Shared.same(z, yb), +h: Ew.But(0n, Two(b), two, yb, cs), +s: Steps(w, v, two, b, c, vs, cs, z)) -> As.Ended(0n, Bool.not(b), two, yb, z):
  (sm, (e, (sh, (first.all(64n, w, v, two, b, c, vs, yb, cs, z, {==}, h, s), wish.first(w, v, two, b, c, vs, yb, cs, z, h, s)))))

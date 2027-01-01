# The state stays, when a lane without work begins an epoch
# =========================================================
#
# The clauses of lanes_now.bend on all tasks, all records and all lanes, on top of lanes_renew_lane.bend and lanes_renew_task.bend. The number o of the lanes that are done is not changed here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice_view.bend as Sv
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_renew.bend as Q
import ./lanes_renew_lane.bend as L
import ./lanes_renew_task.bend as T
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_fresh_code.bend as Fc
import ./lanes_links.bend as Ln
import ./lanes_clean_code.bend as Cc
import ./lanes_sole_law.bend as Ol
import ./lanes_sole_words.bend as Os

def Nats() -> Data:
  List<&2, Nat>

def Word32s() -> Data:
  List<&2, U32>

# a lane ended, and there are 64 at most
def Ended(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Sw.Small(two), Q.Near(l, r, two, bs, cs))

def lanes.small(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, n: Ended(l, r, two, bs, cs)) -> Sw.Small(two):
  match n:
    case (a, _):
      a

def near(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ended(l, r, two, bs, cs)) -> Q.Near(l, r, two, bs, cs):
  match h:
    case (_, n):
      n

def memory.of(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, n: Q.Near(l, r, two, bs, cs)) -> L.Memory.same(bs, cs):
  match n:
    case (_, ((e, _), _)):
      e

def memory(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Ended(l, r, two, bs, cs)) -> L.Memory.same(bs, cs):
  memory.of(l, r, two, bs, cs, near(l, r, two, bs, cs, h))

def seen(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ended(l, r, two, bs, cs), +i: Nat, +v: Mm.Buffers, +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +vw: S.View.of(bs, i, two, v)) -> Q.Seen(Nat.is_eq(i, l), r, i, two, v, cs):
  match h:
    case (+sm, +n):
      Q.seen(l, r, i, two, v, bs, cs, hi, sm, n, vw)

def first(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Ended(l, r, two, bs, cs)) -> Q.Sim(Nat.is_eq(0n, l), r, two, bs, cs):
  Q.first(l, r, two, bs, cs, near(l, r, two, bs, cs, h))

# Where an answer of the host stands
# ----------------------------------

def Kept.word(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat) -> Data:
  {Me.Read(cs, 0, U32.add(Sw.At(l, two), Gr.U(p))) == Me.Read(bs, 0, U32.add(Sw.At(l, two), Gr.U(p))) : Maybe<&2, U32>}

# the words 3 to 5 of the lane that ended, and its status
def Threes(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Kept.word(l, two, bs, cs, 5n), Gc.And(Kept.word(l, two, bs, cs, 4n), Kept.word(l, two, bs, cs, 3n))), Kept.word(l, two, bs, cs, 0n))

# they stay, or no answer waits there. And what the end leaves of the status
def Answer(+ix: Maybe<&2, N.Far>, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.Alt(Threes(l, two, bs, cs), T.Fresh(ix, l)), T.Own(l, two, bs, cs))

def three.other(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u)) -> T.Reads(v, u):
  ((Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 5), Me.Read(v, 0, 5), Q.same(False{}, r, two, v, u, 5n, Q.first.lt(two, 5n, {==}), {==}, m)), (Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 4), Me.Read(v, 0, 4), Q.same(False{}, r, two, v, u, 4n, Q.first.lt(two, 4n, {==}), {==}, m)),
    (Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 3), Me.Read(v, 0, 3), Q.same(False{}, r, two, v, u, 3n, Q.first.lt(two, 3n, {==}), {==}, m)), Unit{}))), Q.same(False{}, r, two, v, u, 0n, Q.first.lt(two, 0n, {==}), {==}, m))

def view.word(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +p: Nat, +sm: Sw.Small(two), +hp: {U32.is_lt(Gr.U(p), Gr.U(Sl.Slice.size(two))) == True{} : Bool}, vw: S.View.of(bs, l, two, v)) -> {Me.Read(v, 0, Gr.U(p)) == Me.Read(bs, 0, U32.add(Sw.At(l, two), Gr.U(p))) : Maybe<&2, U32>}:
  match vw:
    case (w, _):
      Sc.word.at(v, bs, Sw.At(l, two), Sl.Slice.size(two), Gr.U(p), Ln.fits(two, sm), hp, w)

def view.lt(+two: Nat, +p: Nat, +sm: Sw.Small(two), +hp: Gc.Le(1n+p, 128n)) -> {U32.is_lt(Gr.U(p), Gr.U(Sl.Slice.size(two))) == True{} : Bool}:
  +z = Sl.Slice.size(two)
  +hz = {K.le.trans(1n+p, 128n, z, hp, {==}) : Gc.Le(1n+p, z)}
  Sv.u.lt(p, z, Nu.fits.le(Nm.n32(), p, z, K.le.trans(p, 1n+p, z, K.le.succ(p, p, K.le.refl(p)), hz), Ln.fits(two, sm)), Ln.fits(two, sm), K.le.lt(p, z, hz))

def three.word(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +sm: Sw.Small(two), +hp: Gc.Le(1n+p, 128n), +vw: S.View.of(bs, l, two, v), +uw: S.View.of(cs, l, two, u), h: Kept.word(l, two, bs, cs, p)) -> {Me.Read(v, 0, Gr.U(p)) == Me.Read(u, 0, Gr.U(p)) : Maybe<&2, U32>}:
  +j = {U32.add(Sw.At(l, two), Gr.U(p)) : U32}
  +lt = {view.lt(two, p, sm, hp) : {U32.is_lt(Gr.U(p), Gr.U(Sl.Slice.size(two))) == True{} : Bool}}
  Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, j), Me.Read(u, 0, Gr.U(p)), view.word(bs, l, two, v, p, sm, lt, vw), Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(bs, 0, j), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(cs, 0, j), Me.Read(bs, 0, j), view.word(cs, l, two, u, p, sm, lt, uw), h)))

def three.own(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +uw: S.View.of(cs, l, two, u), h: Threes(l, two, bs, cs)) -> T.Reads(v, u):
  match h:
    case ((a, (b, c)), d):
      ((three.word(l, two, bs, cs, v, u, 5n, sm, {==}, vw, uw, a), (three.word(l, two, bs, cs, v, u, 4n, sm, {==}, vw, uw, b), (three.word(l, two, bs, cs, v, u, 3n, sm, {==}, vw, uw, c), Unit{}))),
        Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 0), Me.Read(u, 0, 0), three.word(l, two, bs, cs, v, u, 0n, sm, {==}, vw, uw, d)))

def link.view(+two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), h: S.Link.is(bs, two, G.At.asks(), x)) -> S.Link.is(v, two, G.At.asks(), x):
  Sw.slot.link(bs, 0n, two, v, 123n, x, Ln.fits(two, sm), {==}, vw, Sw.first.slot(bs, two, 123n, x, h))

def own.view(l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +uw: S.View.of(cs, l, two, u), h: T.Own(l, two, bs, cs)) -> T.Own(l, two, v, u):
  match l vw uw h:
    case 1n+_ _ _ _:
      Unit{}
    case 0n +vw +uw Inl{e}:
      Inl{Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 0), Me.Read(u, 0, 0), three.word(0n, two, bs, cs, v, u, 0n, sm, {==}, vw, uw, e))}
    case 0n +vw _ Inr{Inl{a}}:
      Inr{Inl{Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 0), Me.Read(bs, 0, 0), Some{4}, view.word(bs, 0n, two, v, 0n, sm, view.lt(two, 0n, sm, {==}), vw), a)}}
    case 0n +vw _ Inr{Inr{a}}:
      Inr{Inr{link.view(two, bs, v, 0, sm, vw, a)}}

def answer.own(+ix: Maybe<&2, N.Far>, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +uw: S.View.of(cs, l, two, u), h: Answer(ix, l, two, bs, cs)) -> T.Answer(ix, l, two, v, u):
  match h:
    case Tuple{Inl{a}, o}:
      (Inl{three.own(l, two, bs, cs, v, u, sm, vw, uw, a)}, own.view(l, two, bs, cs, v, u, sm, vw, uw, o))
    case Tuple{Inr{a}, o}:
      (Inr{a}, own.view(l, two, bs, cs, v, u, sm, vw, uw, o))

def answer.if(q: Bool, +ix: Maybe<&2, N.Far>, +l: Nat, +i: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +e: {Nat.is_eq(i, l) == q : Bool}, +vw: S.View.of(bs, i, two, v), +uw: S.View.of(cs, i, two, u), +an: Answer(ix, l, two, bs, cs), +m: Q.Sim(q, r, two, v, u)) -> T.Answer(ix, i, two, v, u):
  match q:
    case True{}:
      answer.own(ix, i, two, bs, cs, v, u, sm, vw, uw, (%Equal.sym(Nat, i, l, K.eq.nat(i, l, e)) : Answer(ix, _, two, bs, cs); an))
    case False{}:
      (Inl{three.other(r, two, v, u, m)}, T.own.same(i, two, v, u, Q.same(False{}, r, two, v, u, 0n, Q.first.lt(two, 0n, {==}), {==}, m)))

# LEMMA. What the end of the lane l leaves of the answer of the lane i
def answer(+ix: Maybe<&2, N.Far>, +l: Nat, +i: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(bs, i, two, v), +uw: S.View.of(cs, i, two, u), +an: Answer(ix, l, two, bs, cs), +m: Q.Sim(Nat.is_eq(i, l), r, two, v, u), n: Ended(l, r, two, bs, cs)) -> T.Answer(ix, i, two, v, u):
  match n:
    case (+sm, _):
      answer.if(Nat.is_eq(i, l), ix, l, i, r, two, bs, cs, v, u, sm, {==}, vw, uw, an, m)

# What the boards of the other bank show
# --------------------------------------

def other.bank(r: Bool) -> {U32.is_eq(N.Other(Me.Bit(r)), 1) == Bool.not(r) : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      {==}

def other.word(r: Bool) -> {Q.Is.link(r, Bt.Place(Bool.not(r), 0n)) == False{} : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      {==}

def place.low(c: Bool) -> Gc.Le(1n+Bt.Place(c, 0n), 128n):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def shown(xs: Word32s(), +j: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: Ended(l, r, two, bs, cs), +hj: Gc.Le(Nat.add(j, List.length(&2, U32, xs)), 64n), h: Bt.Shown(xs, j, bs, two, Bool.not(r), e)) -> Bt.Shown(xs, j, cs, two, Bool.not(r), e):
  match xs hj h:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} +hj Tuple{Tuple{+w, Tuple{a, c}}, more}:
      +hk = {(%K.add.succ(j, List.length(&2, U32, rest)) : Gc.Le(_, 64n); hj) : Gc.Le(1n+Nat.add(j, List.length(&2, U32, rest)), 64n)}
      ((w, (Q.slot(l, r, two, bs, cs, j, Bt.Place(Bool.not(r), 0n), w, near(l, r, two, bs, cs, n), K.le.lt(j, 64n, K.le.trans(1n+j, 1n+Nat.add(j, List.length(&2, U32, rest)), 64n, K.le.add(j, List.length(&2, U32, rest)), hk)), place.low(Bool.not(r)),
          Q.loose.no(Nat.is_eq(j, l), Q.Is.link(r, Bt.Place(Bool.not(r), 0n)), other.word(r)), a), c)),
        shown(rest, 1n+j, l, r, two, bs, cs, e, n, hk, more))

def shows(+xs: Word32s(), +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: Ended(l, r, two, bs, cs), +hj: Gc.Le(List.length(&2, U32, xs), 64n), h: N.Shows(xs, bs, two, N.Other(Me.Bit(r)), e)) -> N.Shows(xs, cs, two, N.Other(Me.Bit(r)), e):
  %Equal.sym(Bool, U32.is_eq(N.Other(Me.Bit(r)), 1), Bool.not(r), other.bank(r)) : Bt.Shown(xs, 0n, cs, two, _, e)
  shown(xs, 0n, l, r, two, bs, cs, e, n, hj, (%other.bank(r) : Bt.Shown(xs, 0n, bs, two, _, e); h))

# An offer on a board
# -------------------

def record.word(r: Bool, k: Nat, h: Gc.Le(1n+k, 4n)) -> {Q.Is.link(r, Bt.Place(Bool.not(r), 1n+k)) == False{} : Bool}:
  match r k h:
    case True{} 0n _:
      {==}
    case True{} 1n _:
      {==}
    case True{} 2n _:
      {==}
    case True{} 3n _:
      {==}
    case False{} 0n _:
      {==}
    case False{} 1n _:
      {==}
    case False{} 2n _:
      {==}
    case False{} 3n _:
      {==}
    case +r 4n+k h:
      K.ff(({Q.Is.link(r, Bt.Place(Bool.not(r), 5n+k)) == False{} : Bool}), h)

def record.low(c: Bool, +k: Nat, +h: Gc.Le(1n+k, 8n)) -> Gc.Le(1n+Bt.Place(c, 1n+k), 128n):
  match c:
    case True{}:
      K.le.trans(1n+k, 8n, 13n, h, {==})
    case False{}:
      K.le.trans(1n+k, 8n, 18n, h, {==})

def few(a: Bool, b: Bool, c: Bool) -> Gc.Le(Nat.add(As.One(a), Nat.add(Nat.double(As.One(b)), Nat.double(Nat.double(As.One(c))))), 7n):
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def few.word(+x: U32, +k: Nat, h: S.Yes(Nat.is_lt(k, As.Open(x)))) -> Gc.Le(1n+k, 8n):
  K.le.trans(1n+k, As.Open(x), 8n, K.lt.le(k, As.Open(x), h), K.le.trans(As.Open(x), 7n, 8n, few(As.Bit(2n, x), As.Bit(3n, x), As.Bit(4n, x)), {==}))

# a lane that shows an offer is one of xs
def shows.low(j: Nat, xs: Word32s(), +k: Nat, h: S.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs))))) -> Gc.Le(1n+j, List.length(&2, U32, xs)):
  match j xs:
    case 0n Nil{}:
      K.lt.zero((Gc.Le(1n, 0n)), k, h)
    case 1n+j Nil{}:
      K.lt.zero((Gc.Le(2n+j, 0n)), k, h)
    case 0n Con{_, rest}:
      K.le.of_zero(List.length(&2, U32, rest))
    case 1n+j Con{_, rest}:
      shows.low(j, rest, k, h)

def takes.last(+xs: Word32s(), +m: Nat, +j: Nat, +k: Nat, h: As.Takes(xs, m, j, k)) -> S.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs)))):
  match h:
    case (_, (_, a)):
      a

def takes.lane(+xs: Word32s(), +m: Nat, +j: Nat, +k: Nat, +hx: Gc.Le(List.length(&2, U32, xs), 64n), h: As.Takes(xs, m, j, k)) -> {Nat.is_lt(j, 64n) == True{} : Bool}:
  K.le.lt(j, 64n, K.le.trans(1n+j, List.length(&2, U32, xs), 64n, shows.low(j, xs, k, takes.last(xs, m, j, k, h)), hx))

def record(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: Nat, +k: Nat, +x: U32, +n: Ended(l, r, two, bs, cs), +hj: {Nat.is_lt(j, 64n) == True{} : Bool}, +hk: Gc.Le(1n+k, 8n), +nl: {Nat.is_eq(j, l) && Q.Is.link(r, Bt.Place(Bool.not(r), 1n+k)) == False{} : Bool}, h: Bt.Slot.is(bs, two, j, Bt.Place(U32.is_eq(N.Other(Me.Bit(r)), 1), 1n+k), x)) ->
  Bt.Slot.is(cs, two, j, Bt.Place(U32.is_eq(N.Other(Me.Bit(r)), 1), 1n+k), x):
  %Equal.sym(Bool, U32.is_eq(N.Other(Me.Bit(r)), 1), Bool.not(r), other.bank(r)) : Bt.Slot.is(cs, two, j, Bt.Place(_, 1n+k), x)
  Q.slot(l, r, two, bs, cs, j, Bt.Place(Bool.not(r), 1n+k), x, near(l, r, two, bs, cs, n), hj, record.low(Bool.not(r), k, hk), nl, (%other.bank(r) : Bt.Slot.is(bs, two, j, Bt.Place(_, 1n+k), x); h))

def later.of(l: Nat, j: Nat, h: Gc.Le(1n+l, j)) -> {Nat.is_eq(j, l) == False{} : Bool}:
  match l j h:
    case 0n 0n h:
      K.ff(({Nat.is_eq(0n, 0n) == False{} : Bool}), h)
    case 0n 1n+_ _:
      {==}
    case 1n+l 0n h:
      K.ff(({Nat.is_eq(0n, 1n+l) == False{} : Bool}), h)
    case 1n+l 1n+j h:
      later.of(l, j, h)

def wide.word(r: Bool, +two: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +x: U32, +m: Q.Sim(b, r, two, bs, cs), h: S.Link.is(bs, two, U32.add(G.At.width(), N.Other(Me.Bit(r))), x)) -> S.Link.is(cs, two, U32.add(G.At.width(), N.Other(Me.Bit(r))), x):
  match r m:
    case True{} +m:
      Q.link(b, True{}, two, bs, cs, 82n, x, m, {==}, {==}, h)
    case False{} +m:
      Q.link(b, False{}, two, bs, cs, 83n, x, m, {==}, {==}, h)

def wide(+xs: Word32s(), +l: Nat, +r: Bool, +two: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, two, bs, cs), h: N.Read.wide(xs, bs, two, N.Other(Me.Bit(r)), w)) -> N.Read.wide(xs, cs, two, N.Other(Me.Bit(r)), w):
  match h:
    case (a, (+x, (b, c))):
      (a, (x, (wide.word(r, two, Nat.is_eq(0n, l), bs, cs, x, first(l, r, two, bs, cs, n), b), c)))

def wide.low(+xs: Word32s(), +bs: Mm.Buffers, +two: Nat, +b: U32, +w: Nat, h: N.Read.wide(xs, bs, two, b, w)) -> Gc.Le(List.length(&2, U32, xs), w):
  match h:
    case (a, _):
      a

# no word of a board is the clock
def place.no(b: Bool, +r: Bool, +k: Nat) -> {Q.Is.link(r, Bt.Place(b, k)) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def taken(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +id: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), h: N.Taken(N.Turn{g, q, s, Me.Bit(r), e, w}, o, bs, id)) -> N.Taken(N.Turn{g, q, s, Me.Bit(r), e, w}, o, cs, id):
  match h:
    case Tuple{+xs, Tuple{+m, Tuple{+j, Tuple{+k, Tuple{Tuple{+a1, a2}, Tuple{a3, Tuple{+a4, Tuple{+a5, a6}}}}}}}}:
      +hx = {K.le.trans(List.length(&2, U32, xs), w, 64n, wide.low(xs, bs, N.Prog.two(g), N.Other(Me.Bit(r)), w, a4), hw) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (xs, (m, (j, (k, ((a1, a2), (shows(xs, l, r, N.Prog.two(g), bs, cs, e, n, hx, a3), (wide(xs, l, r, N.Prog.two(g), w, bs, cs, n, a4), (a5, record(l, r, N.Prog.two(g), bs, cs, j, k, S.Bytes(id), n, takes.lane(xs, m, j, k, hx, a5), few.word(Gr.Nth(j, xs), k, takes.last(xs, m, j, k, a5)),
        Q.loose.no(Nat.is_eq(j, l), Q.Is.link(r, Bt.Place(Bool.not(r), 1n+k)), place.no(Bool.not(r), r, 1n+k)), a6)))))))))

def none(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u), h: N.Offers.none(two, v)) -> N.Offers.none(two, u):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{a, Tuple{c, d}}}}:
      (x, (y, (Q.link.at(False{}, r, two, v, u, 44n, x, m, {==}, {==}, a), (Q.link.at(False{}, r, two, v, u, 45n, y, m, {==}, {==}, c), d))))

# A lane that waits for its turn
# ------------------------------

def offers(l: Nat, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u), h: N.Still.offers(l, v, two)) -> N.Still.offers(l, u, two):
  match l h:
    case 0n h:
      none(False{}, r, two, v, u, m, h)
    case 1n+_ Tuple{a, c}:
      (Q.link.at(False{}, r, two, v, u, 44n, 0, m, {==}, {==}, a), Q.link.at(False{}, r, two, v, u, 45n, 0, m, {==}, {==}, c))

def blank.low(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: K.P2(Cc.Read(v, 17, 0), K.P2(Cc.Read(v, 19, 0), K.P2(Cc.Read(v, 21, 0), K.P2(Cc.Read(v, 23, 0), K.P2(Cc.Read(v, 25, 0), Cc.Read(v, 27, 0))))))) -> K.P2(Cc.Read(u, 17, 0), K.P2(Cc.Read(u, 19, 0), K.P2(Cc.Read(u, 21, 0), K.P2(Cc.Read(u, 23, 0), K.P2(Cc.Read(u, 25, 0), Cc.Read(u, 27, 0)))))):
  match h:
    case (a1, (a2, (a3, (a4, (a5, a6))))):
      (Q.control(b, r, two, v, u, 17n, 0, m, {==}, {==}, a1), (Q.control(b, r, two, v, u, 19n, 0, m, {==}, {==}, a2), (Q.control(b, r, two, v, u, 21n, 0, m, {==}, {==}, a3), (Q.control(b, r, two, v, u, 23n, 0, m, {==}, {==}, a4), (Q.control(b, r, two, v, u, 25n, 0, m, {==}, {==}, a5), Q.control(b, r, two, v, u, 27n, 0, m, {==}, {==}, a6))))))

def blank.high(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: K.P2(Cc.Read(v, 29, 0), K.P2(Cc.Read(v, 41, 0), K.P2(Cc.Read(v, 43, 0), K.P2(Cc.Read(v, 51, 0), Cc.Read(v, 55, 0)))))) -> K.P2(Cc.Read(u, 29, 0), K.P2(Cc.Read(u, 41, 0), K.P2(Cc.Read(u, 43, 0), K.P2(Cc.Read(u, 51, 0), Cc.Read(u, 55, 0))))):
  match h:
    case (a1, (a2, (a3, (a4, a5)))):
      (Q.control(b, r, two, v, u, 29n, 0, m, {==}, {==}, a1), (Q.control(b, r, two, v, u, 41n, 0, m, {==}, {==}, a2), (Q.control(b, r, two, v, u, 43n, 0, m, {==}, {==}, a3), (Q.control(b, r, two, v, u, 51n, 0, m, {==}, {==}, a4), Q.control(b, r, two, v, u, 55n, 0, m, {==}, {==}, a5)))))

def blank(+k: Lr.Nums, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +w: Nt.Wd, +m: Q.Sim(b, r, two, v, u), h: Fc.Blank(k, v, w)) -> Fc.Blank(k, u, w):
  match h:
    case (h1, (h2, (h3, h4))):
      (L.has(k, w, b, r, two, v, u, 15n, 30n, {==}, {==}, m, {==}, {==}, {==}, h1), (L.has(k, Nt.Wd.num{0n}, b, r, two, v, u, 22n, 44n, {==}, {==}, m, {==}, {==}, {==}, h2), (blank.low(b, r, two, v, u, m, h3), blank.high(b, r, two, v, u, m, h4))))

def helper(+k: Lr.Nums, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: Fc.Helper(k, v)) -> Fc.Helper(k, u):
  (b0, (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10))))))))))) = h
  (blank(k, b, r, two, v, u, Nt.Wd.raw{Nil{}}, m, b0), (Q.control(b, r, two, v, u, 57n, 0, m, {==}, {==}, k0), (Q.control(b, r, two, v, u, 64n, 0, m, {==}, {==}, k1), (Q.control(b, r, two, v, u, 65n, 0, m, {==}, {==}, k2), (Q.control(b, r, two, v, u, 32n, 0, m, {==}, {==}, k3), (Q.control(b, r, two, v, u, 33n, 0, m, {==}, {==}, k4), (Q.control(b, r, two, v, u, 34n, 0, m, {==}, {==}, k5), (Q.control(b, r, two, v, u, 35n, 0, m, {==}, {==}, k6), (Q.control(b, r, two, v, u, 36n, 0, m, {==}, {==}, k7), (Q.control(b, r, two, v, u, 37n, 0, m, {==}, {==}, k8), (Q.control(b, r, two, v, u, 38n, 0, m, {==}, {==}, k9), Q.control(b, r, two, v, u, 39n, 0, m, {==}, {==}, k10))))))))))))

def room(+k: Lr.Nums, +b: Bool, +r: Bool, +two: Nat, +e: U32, +l: Nat, +ks: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: N.Room.idle(k, two, e, l, ks, v)) -> N.Room.idle(k, two, e, l, ks, u):
  match h:
    case Inl{Tuple{a, c}}:
      Inl{(L.made(b, r, two, v, u, e, m, a), blank(k, b, r, two, v, u, Nt.Wd.raw{Nil{}}, m, c))}
    case Inr{Tuple{+x, Tuple{a, c}}}:
      Inr{(x, (a, T.rests(k, ks, b, r, two, v, u, x, m, c)))}

def room.seen(+k: Lr.Nums, +b: Bool, +r: Bool, +two: Nat, +e: U32, +l: Nat, +ks: S.Cells, +v: Mm.Buffers, +cs: Mm.Buffers, h: N.Room.idle(k, two, e, l, ks, v), z: Q.Seen(b, r, l, two, v, cs)) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), N.Room.idle(k, two, e, l, ks, u))):
  match z:
    case (+u, (vw, +m)):
      (u, (vw, room(k, b, r, two, e, l, ks, v, u, m, h)))

def room.at(i: Nat, +l: Nat, +r: Bool, +k: Lr.Nums, +two: Nat, +e: U32, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, two, bs, cs), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, h: N.Room.at(i, k, two, e, ks, bs)) -> N.Room.at(i, k, two, e, ks, cs):
  match i hi h:
    case 0n _ h:
      room(k, Nat.is_eq(0n, l), r, two, e, 0n, ks, bs, cs, first(l, r, two, bs, cs, n), h)
    case 1n++p +hi Tuple{+v, Tuple{+vw, a}}:
      room.seen(k, Nat.is_eq(1n+p, l), r, two, e, 1n+p, ks, v, cs, a, seen(l, r, two, bs, cs, n, 1n+p, v, hi, vw))

def pieces.read(r: Bool, +two: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +x: U32, +m: Q.Sim(b, r, two, bs, cs), h: S.Link.is(bs, two, U32.add(G.At.pieces(), N.Other(Me.Bit(r))), x)) -> S.Link.is(cs, two, U32.add(G.At.pieces(), N.Other(Me.Bit(r))), x):
  match r m:
    case True{} +m:
      Q.link(b, True{}, two, bs, cs, 52n, x, m, {==}, {==}, h)
    case False{} +m:
      Q.link(b, False{}, two, bs, cs, 53n, x, m, {==}, {==}, h)

def due.piece(i: Nat, +l: Nat, +r: Bool, +y: Rt.Layout, +two: Nat, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, two, bs, cs), h: N.Due.piece(i, y, two, N.Other(Me.Bit(r)), ks, bs)) -> N.Due.piece(i, y, two, N.Other(Me.Bit(r)), ks, cs):
  match i h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+q, Tuple{+k, Tuple{+c, Tuple{a, more}}}}:
      (q, (k, (c, (pieces.read(r, two, Nat.is_eq(0n, l), bs, cs, N.Pieces.word(G.Mode.many(), q, k, c), first(l, r, two, bs, cs, n), a), more))))

# the lane that wrote is still
def still.new(i: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32, c: Q.Old(two, v, u, e)) -> N.Lane.still(i, u, two):
  match i c:
    case 0n Tuple{Tuple{_, Tuple{a, Tuple{b, d}}}, _}:
      (a, (0, (0, (b, (d, ({==}, {==}))))))
    case 1n+_ Tuple{Tuple{_, Tuple{a, Tuple{b, d}}}, _}:
      (a, (b, d))

def still.at(b: Bool, +i: Nat, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32, +m: Q.Sim(b, r, two, v, u), c: Q.Case(b, two, v, u, e), h: N.Lane.still(i, v, two)) -> N.Lane.still(i, u, two):
  match b m c h:
    case True{} _ c _:
      still.new(i, two, v, u, e, c)
    case False{} +m _ Tuple{a, d}:
      (Q.link.at(False{}, r, two, v, u, 17n, 0, m, {==}, {==}, a), offers(i, False{}, r, two, v, u, m, d))

def still.seen(+i: Nat, +l: Nat, +r: Bool, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +vw: S.View.of(bs, i, two, v), h: N.Lane.still(i, v, two), z: Q.Seen(Nat.is_eq(i, l), r, i, two, v, cs)) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, two, u), N.Lane.still(i, u, two))):
  match z:
    case (+u, (+uw, +m)):
      (u, (uw, still.at(Nat.is_eq(i, l), i, r, two, v, u, e, m, Q.case.at(i, l, two, bs, cs, e, v, u, lanes.small(l, r, two, bs, cs, n), vw, uw, nw), h)))

def waits(+l: Nat, +r: Bool, +k: Lr.Nums, +y: Rt.Layout, +two: Nat, +e: U32, +i: Nat, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, h: N.Lane.waits(k, y, two, N.Other(Me.Bit(r)), e, i, ks, bs)) -> N.Lane.waits(k, y, two, N.Other(Me.Bit(r)), e, i, ks, cs):
  match h:
    case ((+v, (+vw, a)), (c, d)):
      (still.seen(i, l, r, two, v, bs, cs, e, n, nw, vw, a, seen(l, r, two, bs, cs, n, i, v, hi, vw)), (room.at(i, l, r, k, two, e, ks, bs, cs, n, hi, c), due.piece(i, l, r, y, two, ks, bs, cs, n, d)))

def due(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +hw: Gc.Le(w, 64n), h: N.Task.due(N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, bs, u)) -> N.Task.due(N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, cs, u):
  match u h:
    case S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{+m}, +p, +es} Tuple{Tuple{Tuple{+o1, +o2}, a1}, Tuple{a2, Tuple{a3, Tuple{+xs, Tuple{+j, Tuple{+k, Tuple{+a4, Tuple{a5, Tuple{+a6, Tuple{+a7, a8}}}}}}}}}}:
      +hx = {K.le.trans(List.length(&2, U32, xs), w, 64n, wide.low(xs, bs, N.Prog.two(g), N.Other(Me.Bit(r)), w, a6), hw) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (((o1, o2), waits(l, r, N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), e, m, ks, bs, cs, n, nw, K.le.lt(m, 64n, K.le.trans(1n+m, w, 64n, o2, hw)), a1)), (a2, (a3, (xs, (j, (k, (a4, (shows(xs, l, r, N.Prog.two(g), bs, cs, e, n, hx, a5), (wide(xs, l, r, N.Prog.two(g), w, bs, cs, n, a6), (a7, record(l, r, N.Prog.two(g), bs, cs, j, k, S.Bytes(id), n, takes.lane(xs, m, j, k, hx, a7), K.le.trans(1n+k, 4n, 8n, a4, {==}),
        Q.loose.no(Nat.is_eq(j, l), Q.Is.link(r, Bt.Place(Bool.not(r), 1n+k)), record.word(r, k, a4)), a8)))))))))))
    case S.Task{None{}, _, _, _} h:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} h:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} h:
      h

def opens(ids: Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +owns: Nats(), +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), h: N.Opens.now(ids, N.Turn{g, q, s, Me.Bit(r), e, w}, o, owns, bs)) ->
  N.Opens.now(ids, N.Turn{g, q, s, Me.Bit(r), e, w}, o, owns, cs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{Inl{a}, more}:
      (Inl{a}, opens(rest, g, q, s, e, w, o, l, r, owns, bs, cs, n, hw, more))
    case Con{+id, rest} Tuple{Inr{a}, more}:
      (Inr{taken(g, q, s, e, w, o, l, r, bs, cs, id, n, hw, a)}, opens(rest, g, q, s, e, w, o, l, r, owns, bs, cs, n, hw, more))

def takers(k: Nat, +m: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +xs: Word32s(), +ts: List<&2, S.Task>, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +hw: Gc.Le(w, 64n), h: N.Takers.now(k, m, N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, bs, xs, ts)) ->
  N.Takers.now(k, m, N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, cs, xs, ts):
  match k h:
    case 0n _:
      Unit{}
    case 1n+k Tuple{Inl{a}, more}:
      (Inl{a}, takers(k, 1n+m, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, nw, hw, more))
    case 1n+k Tuple{Inr{Inl{a}}, more}:
      (Inr{Inl{a}}, takers(k, 1n+m, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, nw, hw, more))
    case 1n+k Tuple{Inr{Inr{Tuple{+u, Tuple{a, Tuple{b, d}}}}}, more}:
      (Inr{Inr{(u, (a, (b, due(g, q, s, e, w, o, l, r, ks, bs, cs, u, n, nw, hw, d))))}}, takers(k, 1n+m, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, nw, hw, more))

def min.left(a: Nat, b: Nat) -> Gc.Le(Nat.min(a, b), a):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+a 1n+b:
      min.left(a, b)

def min.low(+w: Nat, +w0: Nat, +hw: Gc.Le(w, 64n)) -> Gc.Le(Nat.min(w, w0), 64n):
  K.le.trans(Nat.min(w, w0), w, 64n, min.left(w, w0), hw)

def deal(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +w0: Nat, +ts: List<&2, S.Task>, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +hw: Gc.Le(w, 64n), h: N.Deal.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, w0, ts, ks, bs)) -> N.Deal.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, w0, ts, ks, cs):
  match h:
    case Tuple{+xs, Tuple{a, Tuple{+b, c}}}:
      (xs, (shows(xs, l, r, N.Prog.two(g), bs, cs, e, n, (%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(w, w0), b) : Gc.Le(_, 64n); min.low(w, w0, hw)), a), (b, takers(Nat.sub(w, o), o, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, nw, hw, c))))

# The words of a lane
# -------------------

def Tasks() -> Data:
  List<&2, S.Task>

# what the lane has to say is the same: it is not the one that wrote, or that one kept it
def Says(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt(Q.Sim(False{}, r, two, v, u), Q.Same(two, v, u, 104))

def says(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +x: U32, z: Says(r, two, v, u), h: S.Link.is(v, two, 104, x)) -> S.Link.is(u, two, 104, x):
  match z:
    case Inl{+m}:
      Q.link.at(False{}, r, two, v, u, 104n, x, m, {==}, {==}, h)
    case Inr{c}:
      Q.same.to(two, v, u, 104, x, c, h)

def echo(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: Tasks(), +said: Nats(), +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +m: Q.Sim(b, r, N.Prog.two(g), v, u),
  +z: Says(r, N.Prog.two(g), v, u), h: N.Echo.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, N.Prog.two(g), v, bs, notes, ts, said)) -> N.Echo.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, N.Prog.two(g), u, cs, notes, ts, said):
  match h:
    case Inl{a}:
      Inl{says(r, N.Prog.two(g), v, u, 0, z, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, b3}, Tuple{a4, Tuple{a5, Inl{Tuple{a6, Inl{a7}}}}}}}}}}}}:
      Inr{(id, (i, (x, (says(r, N.Prog.two(g), v, u, U32.add(S.Bytes(id), U32.shln(i, 2n)), z, a1), (Q.link(b, r, N.Prog.two(g), v, u, 105n, x, m, {==}, {==}, a2), ((a3, L.note(bs, cs, id, U32.sub(5, i), x, memory(l, r, N.Prog.two(g), bs, cs, n), b3)), (a4, (a5, Inl{(a6, Inl{a7})}))))))))}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, b3}, Tuple{a4, Tuple{a5, Inl{Tuple{a6, Inr{a7}}}}}}}}}}}}:
      Inr{(id, (i, (x, (says(r, N.Prog.two(g), v, u, U32.add(S.Bytes(id), U32.shln(i, 2n)), z, a1), (Q.link(b, r, N.Prog.two(g), v, u, 105n, x, m, {==}, {==}, a2), ((a3, L.note(bs, cs, id, U32.sub(5, i), x, memory(l, r, N.Prog.two(g), bs, cs, n), b3)), (a4, (a5, Inl{(a6, Inr{taken(g, q, s, e, w, o, l, r, bs, cs, id, n, hw, a7)})}))))))))}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, b3}, Tuple{a4, Tuple{a5, Inr{a6}}}}}}}}}}:
      Inr{(id, (i, (x, (says(r, N.Prog.two(g), v, u, U32.add(S.Bytes(id), U32.shln(i, 2n)), z, a1), (Q.link(b, r, N.Prog.two(g), v, u, 105n, x, m, {==}, {==}, a2), ((a3, L.note(bs, cs, id, U32.sub(5, i), x, memory(l, r, N.Prog.two(g), bs, cs, n), b3)), (a4, (a5, Inr{a6}))))))))}

# the two words of the entry k
def entry.first(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +x: U32, +m: Q.Sim(b, r, two, v, u), +hk: Gc.Le(1n+k, 8n), h: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(k))), x)) -> S.Link.is(u, two, Gr.U(Nat.add(64n, Nat.double(k))), x):
  L.entry(b, r, two, v, u, Nat.double(k), x, m, L.entry.first(Nat.double(k), L.half.fit(k, hk)), h)

def entry.second(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +x: U32, +m: Q.Sim(b, r, two, v, u), +hk: Gc.Le(1n+k, 8n), h: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(k))), x)) -> S.Link.is(u, two, Gr.U(Nat.add(65n, Nat.double(k))), x):
  L.entry(b, r, two, v, u, 1n+Nat.double(k), x, m, L.entry.second(Nat.double(k), L.half.fit(k, hk)), h)

def noted.one(+i: Nat, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +notes: List<&2, Gc.Spot>, +m: Q.Sim(b, r, two, v, u), +hi: Gc.Le(1n+i, 8n), h: Gc.Alt(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(i))), 0), Gc.Alt(S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(i))), 3), Hp.Ex(Nat, id => Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(i))), S.Bytes(id)), Gc.Spots.has(notes, id, S.Record.words())))))) ->
  Gc.Alt(S.Link.is(u, two, Gr.U(Nat.add(64n, Nat.double(i))), 0), Gc.Alt(S.Link.is(u, two, Gr.U(Nat.add(65n, Nat.double(i))), 3), Hp.Ex(Nat, id => Gc.And(S.Link.is(u, two, Gr.U(Nat.add(64n, Nat.double(i))), S.Bytes(id)), Gc.Spots.has(notes, id, S.Record.words()))))):
  match h:
    case Inl{a}:
      Inl{entry.first(b, r, two, v, u, i, 0, m, hi, a)}
    case Inr{Inl{a}}:
      Inr{Inl{entry.second(b, r, two, v, u, i, 3, m, hi, a)}}
    case Inr{Inr{Tuple{+id, Tuple{a, c}}}}:
      Inr{Inr{(id, (entry.first(b, r, two, v, u, i, S.Bytes(id), m, hi, a), c))}}

def flag(+bs: Mm.Buffers, +cs: Mm.Buffers, +id: Nat, +i: U32, +e: L.Memory.same(bs, cs), h: N.Flag.right(bs, id, i)) -> N.Flag.right(cs, id, i):
  match h:
    case Inl{a}:
      Inl{L.note(bs, cs, id, i, 0, e, a)}
    case Inr{a}:
      Inr{L.note(bs, cs, id, i, 1, e, a)}

def noted(k: Nat, +i: Nat, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +notes: List<&2, Gc.Spot>, +m: Q.Sim(b, r, two, v, u), +hk: Gc.Le(Nat.add(k, i), 8n), h: N.Entries.noted(k, i, v, two, notes)) -> N.Entries.noted(k, i, u, two, notes):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++p +hk Tuple{a, more}:
      +hi = {K.le.trans(1n+i, 1n+Nat.add(p, i), 8n, K.le.right(p, i), hk) : Gc.Le(1n+i, 8n)}
      (noted.one(i, b, r, two, v, u, notes, m, hi, a), noted(p, 1n+i, b, r, two, v, u, notes, m, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : Gc.Le(_, 8n); hk), more))

def free(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +owns: Nats(), +wants: Nats(), +said: Nats(), +e: L.Memory.same(bs, cs), +m: Q.Sim(False{}, r, two, v, u), h: N.Lane.free(two, v, bs, notes, owns, wants, said)) -> N.Lane.free(two, u, cs, notes, owns, wants, said):
  match h:
    case Inl{Tuple{a, Tuple{c, d}}}:
      Inl{(Q.link.at(False{}, r, two, v, u, 17n, 0, m, {==}, {==}, a), (Q.link.at(False{}, r, two, v, u, 44n, 0, m, {==}, {==}, c), Q.link.at(False{}, r, two, v, u, 45n, 0, m, {==}, {==}, d)))}
    case Inr{Tuple{a, Tuple{+no, Tuple{+id, Tuple{+k, Tuple{+a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{Tuple{a7, a8}, Tuple{c1, Tuple{Tuple{c2, c3}, Tuple{Tuple{c4, c5}, c6}}}}}}}}}}}}}}}:
      Inr{(Q.link.at(False{}, r, two, v, u, 17n, 4, m, {==}, {==}, a), (none(False{}, r, two, v, u, m, no), (id, (k, (a1, (Q.link.at(False{}, r, two, v, u, 20n, Gr.U(1n+k), m, {==}, {==}, a2), (entry.first(False{}, r, two, v, u, k, S.Bytes(id), m, a1, a3), (a4, (a5, (a6,
        ((L.note(bs, cs, id, 2, 0, e, a7), L.note(bs, cs, id, 3, 0, e, a8)), (c1, ((flag(bs, cs, id, 6, e, c2), flag(bs, cs, id, 7, e, c3)), ((Q.link.at(False{}, r, two, v, u, 44n, Gr.U(1n+k), m, {==}, {==}, c4), entry.second(False{}, r, two, v, u, k, 5, m, a1, c5)),
          noted(1n+k, 0n, False{}, r, two, v, u, notes, m, (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Gc.Le(1n+_, 8n); a1), c6)))))))))))))))}

def piece(+g: N.Prog, +e: U32, +i: Nat, ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +busy: Bool, +m: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Piece.now(g, e, i, ks, bs, v, p, k, c, busy)) -> N.Piece.now(g, e, i, ks, cs, u, p, k, c, busy):
  match ks h:
    case S.Cells{+s1, +s2, +s3, +s4} Inl{Tuple{Tuple{a, l}, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a4, o4}, Inl{a3}}}}}}}:
      Inl{((Q.link(b, r, N.Prog.two(g), v, u, 86n, U32.inc(e), m, {==}, {==}, a), l), (x, (a1, (a2, ((Q.control(b, r, N.Prog.two(g), v, u, 42n, S.Bytes(N.Space.old(x)), m, {==}, {==}, a4), o4), Inl{a3})))))}
    case S.Cells{+s1, +s2, +s3, +s4} Inl{Tuple{Tuple{a, l}, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a4, o4}, Inr{a3}}}}}}}:
      Inl{((Q.link(b, r, N.Prog.two(g), v, u, 86n, U32.inc(e), m, {==}, {==}, a), l), (x, (a1, (a2, ((Q.control(b, r, N.Prog.two(g), v, u, 42n, S.Bytes(N.Space.old(x)), m, {==}, {==}, a4), o4), Inr{T.rests(N.Prog.nums(g), S.Cells{s1, s2, s3, s4}, b, r, N.Prog.two(g), v, u, x, m, a3)})))))}
    case S.Cells{_, _, _, _} Inr{Tuple{a, a1}}:
      Inr{(L.made(b, r, N.Prog.two(g), v, u, e, m, a), a1)}

def has.free(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +owns: Nats(), +wants: Nats(), +said: Nats(), -X: Data, +e: L.Memory.same(bs, cs), +m: Q.Sim(False{}, r, two, v, u), h: Gc.Alt(X, N.Lane.free(two, v, bs, notes, owns, wants, said))) -> Gc.Alt(X, N.Lane.free(two, u, cs, notes, owns, wants, said)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{free(False{}, r, two, v, u, bs, cs, notes, owns, wants, said, e, m, a)}

def full.far(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u), h: N.Full.right(two, v)) -> N.Full.right(two, u):
  match h:
    case Inl{a}:
      Inl{Q.link.at(False{}, r, two, v, u, 87n, 0, m, {==}, {==}, a)}
    case Inr{a}:
      Inr{Q.link.at(False{}, r, two, v, u, 87n, 1, m, {==}, {==}, a)}

def full.same(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, c: Q.Same(two, v, u, 87), h: N.Full.right(two, v)) -> N.Full.right(two, u):
  match h:
    case Inl{a}:
      Inl{Q.same.to(two, v, u, 87, 0, c, a)}
    case Inr{a}:
      Inr{Q.same.to(two, v, u, 87, 1, c, a)}

def has(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +i: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +m: Q.Sim(False{}, r, N.Prog.two(g), v, u),
  h: N.Lane.has(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, bs, v, p, k, c, i)) -> N.Lane.has(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, cs, u, p, k, c, i):
  match h:
    case (a0, (a1, (a2, a3))):
      (full.far(r, N.Prog.two(g), v, u, m, a0), (echo(g, q, s, e, w, o, l, r, False{}, v, u, bs, cs, N.Cells.notes(ks), ts, said, n, hw, m, Inl{m}, a1), (has.free(False{}, r, N.Prog.two(g), v, u, bs, cs, N.Cells.notes(ks), S.Tasks.owns(ts), S.Tasks.wants(ts), said, S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+i)), memory(l, r, N.Prog.two(g), bs, cs, n), m, a2),
        piece(g, e, i, ks, bs, cs, False{}, r, v, u, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+i), m, a3))))

# the status of a lane that is not the first one stays 0
def right(+v: Mm.Buffers, +u: Mm.Buffers, m: S.Words.both(5n, u, 0, 0n, v, 0, 0n), h: N.Status.right(v)) -> N.Status.right(u):
  match m:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}:
      Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{0}, x, h)

# whether the lane knows the epoch
def Knows(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat) -> Data:
  Gc.Alt(Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(i, ks, p, k, c))), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(t, g, e, o, ts, said, ks, bs, v, p, k, c, i)))

def knows(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +i: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +m: Q.Sim(False{}, r, N.Prog.two(g), v, u),
  h: Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, bs, v, p, k, c, i)) -> Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, cs, u, p, k, c, i):
  match h:
    case Inl{Tuple{Tuple{+x, Tuple{a, a1}}, Tuple{a2, a3}}}:
      Inl{((x, (Q.link.at(False{}, r, N.Prog.two(g), v, u, 47n, x, m, {==}, {==}, a), a1)), (L.made(False{}, r, N.Prog.two(g), v, u, e, m, a2), a3))}
    case Inr{Tuple{a, a1}}:
      Inr{(Q.link.at(False{}, r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a), has(g, q, s, e, w, o, l, r, False{}, v, u, bs, cs, ts, said, ks, p, k, c, i, n, hw, m, a1))}

# it knew an older epoch: now it has nothing
def knows.old(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +v: Mm.Buffers, +cs: Mm.Buffers, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat, +x: U32, +a: S.Link.is(v, N.Prog.two(g), 47, x), +lt: S.Yes(U32.is_lt(x, e)), z: Q.Old(N.Prog.two(g), v, u, e), f: Gc.And(S.Link.is(u, N.Prog.two(g), 17, 0), Gc.And(S.Link.is(u, N.Prog.two(g), 44, 0), S.Link.is(u, N.Prog.two(g), 45, 0))),
  y: N.Piece.now(g, e, i, ks, cs, u, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+i))) -> N.Lane.has(t, g, e, o, ts, said, ks, cs, u, p, k, c, i):
  match z:
    case Tuple{_, Inl{Tuple{_, Tuple{b, d}}}}:
      (Inl{d}, (Inl{b}, (Inr{Inl{f}}, y)))
    case Tuple{_, Inr{Tuple{+b, _}}}:
      K.ff((N.Lane.has(t, g, e, o, ts, said, ks, cs, u, p, k, c, i)), Q.older({False{} == True{} : Bool}, N.Prog.two(g), v, e, x, a, No.lt.ne(x, e, lt), b))

# the lane that wrote: what it knew, and what it has to say
def knows.says(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Gc.And(Q.Same(two, v, u, 104), Q.Same(two, v, u, 87))) -> Q.Same(two, v, u, 87):
  match h:
    case (_, a):
      a

def piece.new(+g: N.Prog, +e: U32, +i: Nat, ks: S.Cells, +cs: Mm.Buffers, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +busy: Bool, a: N.Made.before(u, N.Prog.two(g), e), h: N.Piece.free(i, ks, p, k, c)) -> N.Piece.now(g, e, i, ks, cs, u, p, k, c, busy):
  match ks h:
    case S.Cells{_, _, _, _} h:
      Inr{(a, h)}

def knows.new(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +i: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +m: Q.Sim(True{}, r, N.Prog.two(g), v, u),
  +z: Q.Old(N.Prog.two(g), v, u, e), +f: Gc.And(S.Link.is(u, N.Prog.two(g), 47, e), Gc.And(S.Link.is(u, N.Prog.two(g), 17, 0), Gc.And(S.Link.is(u, N.Prog.two(g), 44, 0), S.Link.is(u, N.Prog.two(g), 45, 0)))), h: Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, bs, v, p, k, c, i)) -> Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, cs, u, p, k, c, i):
  match f h:
    case Tuple{f1, f2} Inl{Tuple{Tuple{+x, Tuple{a, a1}}, Tuple{a2, a3}}}:
      Inr{(f1, knows.old(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, v, cs, u, p, k, c, i, x, a, a1, z, f2, piece.new(g, e, i, ks, cs, u, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+i), L.made(True{}, r, N.Prog.two(g), v, u, e, m, a2), a3)))}
    case Tuple{f1, f2} Inr{Tuple{+a, Tuple{b0, Tuple{b1, Tuple{b2, b3}}}}}:
      +y = Q.says.old(N.Prog.two(g), v, u, e, z, a)
      Inr{(f1, (full.same(N.Prog.two(g), v, u, knows.says(N.Prog.two(g), v, u, y), b0), (echo(g, q, s, e, w, o, l, r, True{}, v, u, bs, cs, N.Cells.notes(ks), ts, said, n, hw, m, Inr{Q.says.fst(N.Prog.two(g), v, u, y)}, b1), (Inr{Inl{f2}}, piece(g, e, i, ks, bs, cs, True{}, r, v, u, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+i), m, b3)))))}

def knows.at(b: Bool, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +i: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +m: Q.Sim(b, r, N.Prog.two(g), v, u), +z: Q.Case(b, N.Prog.two(g), v, u, e), h: Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, bs, v, p, k, c, i)) -> Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, cs, u, p, k, c, i):
  match b m z:
    case True{} +m +z:
      knows.new(g, q, s, e, w, o, l, r, v, u, bs, cs, ts, said, ks, p, k, c, i, n, hw, m, z, Q.new.fst(N.Prog.two(g), v, u, e, z), h)
    case False{} +m _:
      knows(g, q, s, e, w, o, l, r, False{}, v, u, bs, cs, ts, said, ks, p, k, c, i, n, hw, m, h)

def lane(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +i: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +hw: Gc.Le(w, 64n), +hi: {Nat.is_lt(1n+i, 64n) == True{} : Bool}, +vv: S.View.of(bs, 1n+i, N.Prog.two(g), v), +x: N.Status.right(v), +bk: Fc.Helper(N.Prog.nums(g), v),
  h: Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, bs, v, p, k, c, i), z: Q.Seen(Nat.is_eq(1n+i, l), r, 1n+i, N.Prog.two(g), v, cs)) -> Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(S.View.of(cs, 1n+i, N.Prog.two(g), u), Gc.And(N.Status.right(u), Fc.Helper(N.Prog.nums(g), u))), Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, cs, u, p, k, c, i))):
  match z:
    case (+u, (+vw, +m)):
      (u, ((vw, (right(v, u, Q.stays(l, r, i, N.Prog.two(g), v, u, bs, cs, hi, near(l, r, N.Prog.two(g), bs, cs, n), vv, vw), x), helper(N.Prog.nums(g), Nat.is_eq(1n+i, l), r, N.Prog.two(g), v, u, m, bk))), knows.at(Nat.is_eq(1n+i, l), g, q, s, e, w, o, l, r, v, u, bs, cs, ts, said, ks, p, k, c, i, n, hw, m, Q.case.at(1n+i, l, N.Prog.two(g), bs, cs, e, v, u, lanes.small(l, r, N.Prog.two(g), bs, cs, n), vv, vw, nw), h)))

def lanes(j: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +hw: Gc.Le(w, 64n), +hj: Gc.Le(1n+j, 64n), h: N.Lanes.now(j, N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, bs, p, k, c)) ->
  N.Lanes.now(j, N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, cs, p, k, c):
  match j hj h:
    case 0n _ _:
      Unit{}
    case 1n++i +hj Tuple{Tuple{+v, Tuple{Tuple{+vw, Tuple{+x, +bk}}, a}}, more}:
      +hi = {K.le.trans(1n+i, 2n+i, 64n, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hj) : Gc.Le(1n+i, 64n)}
      (lane(g, q, s, e, w, o, l, r, v, bs, cs, ts, said, ks, p, k, c, i, n, nw, hw, K.le.lt(1n+i, 64n, hj), vw, x, bk, a, seen(l, r, N.Prog.two(g), bs, cs, n, 1n+i, v, K.le.lt(1n+i, 64n, hj), vw)), lanes(i, g, q, s, e, w, o, l, r, bs, cs, ts, said, ks, p, k, c, n, nw, hw, hi, more))

# The records
# -----------

def linked(+b: Bool, +r: Bool, +two: Nat, +i: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, +q: Nat, +x: U32, +hq: Gc.Le(1n+q, 128n), +nl: {b && Q.Is.link(r, q) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x), z: Q.Seen(b, r, i, two, v, cs)) -> N.Lane.link(cs, two, i, Gr.U(q), x):
  match z:
    case (+u, (vw, +m)):
      (u, (vw, Q.link.at(b, r, two, v, u, q, x, m, hq, nl, h)))

def lane.link(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, +q: Nat, +x: U32, +n: Ended(l, r, two, bs, cs), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +hq: Gc.Le(1n+q, 128n), +nl: {Nat.is_eq(i, l) && Q.Is.link(r, q) == False{} : Bool}, h: N.Lane.link(bs, two, i, Gr.U(q), x)) -> N.Lane.link(cs, two, i, Gr.U(q), x):
  match h:
    case (+v, (+vw, a)):
      linked(Nat.is_eq(i, l), r, two, i, v, cs, q, x, hq, nl, a, seen(l, r, two, bs, cs, n, i, v, hi, vw))

def knew.seen(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +i: Nat, +v: Mm.Buffers, +n: Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +vw: S.View.of(bs, i, two, v), a: S.Link.is(v, two, 47, e), z: Q.Seen(Nat.is_eq(i, l), r, i, two, v, cs)) -> N.Lane.link(cs, two, i, 47, e):
  match z:
    case (+u, (+uw, +m)):
      (u, (uw, Q.knew(Nat.is_eq(i, l), r, two, v, u, e, m, Q.case.at(i, l, two, bs, cs, e, v, u, lanes.small(l, r, two, bs, cs, n), vw, uw, nw), a)))

def knew(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +i: Nat, +n: Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, h: N.Lane.link(bs, two, i, 47, e)) -> N.Lane.link(cs, two, i, 47, e):
  match h:
    case (+v, (+vw, a)):
      knew.seen(l, r, two, bs, cs, e, i, v, n, nw, vw, a, seen(l, r, two, bs, cs, n, i, v, hi, vw))

def saying.seen(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +i: Nat, +x: U32, +v: Mm.Buffers, +n: Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +vw: S.View.of(bs, i, two, v), k: S.Link.is(v, two, 47, e), a: S.Link.is(v, two, 104, x), z: Q.Seen(Nat.is_eq(i, l), r, i, two, v, cs)) -> N.Lane.link(cs, two, i, 104, x):
  match z:
    case (+u, (+uw, +m)):
      (u, (uw, Q.says(Nat.is_eq(i, l), r, two, v, u, e, x, m, Q.case.at(i, l, two, bs, cs, e, v, u, lanes.small(l, r, two, bs, cs, n), vw, uw, nw), k, a)))

def saying(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +i: Nat, +x: U32, +n: Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, k: N.Lane.link(bs, two, i, 47, e), h: N.Lane.link(bs, two, i, 104, x)) -> N.Lane.link(cs, two, i, 104, x):
  match k h:
    case Tuple{+v0, Tuple{+v1, b}} Tuple{+v, Tuple{+vw, a}}:
      saying.seen(l, r, two, bs, cs, e, i, x, v, n, nw, vw, Q.link.view(i, two, bs, v0, v, 47n, e, lanes.small(l, r, two, bs, cs, n), {==}, v1, vw, b), a, seen(l, r, two, bs, cs, n, i, v, hi, vw))

def echo.waits(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +o: Nat, +id: Nat, +i: U32, +x: U32, +n: Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), h: N.Echo.waits(bs, two, e, o, id, i, x)) -> N.Echo.waits(cs, two, e, o, id, i, x):
  match h:
    case Tuple{+m, Tuple{a1, Tuple{+a2, Tuple{+a3, Tuple{a4, a5}}}}}:
      +hm = {K.le.lt(m, 64n, a2) : {Nat.is_lt(m, 64n) == True{} : Bool}}
      (m, (a1, (a2, (knew(l, r, two, bs, cs, e, m, n, nw, hm, a3), (saying(l, r, two, bs, cs, e, m, U32.add(S.Bytes(id), U32.shln(i, 2n)), n, nw, hm, a3, a4),
        lane.link(l, r, two, bs, cs, m, 105n, x, n, hm, {==}, Q.loose.no(Nat.is_eq(m, l), Q.Is.link(r, 105n), {==}), a5))))))

def word(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +o: Nat, +id: Nat, +i: U32, +x: U32, +n: Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), h: N.Word.comes(bs, two, e, o, id, i, x)) -> N.Word.comes(cs, two, e, o, id, i, x):
  match h:
    case Inl{a}:
      Inl{L.note(bs, cs, id, i, x, memory(l, r, two, bs, cs, n), a)}
    case Inr{Tuple{Tuple{+y, Tuple{b1, b2}}, a}}:
      Inr{((y, (L.note(bs, cs, id, i, y, memory(l, r, two, bs, cs, n), b1), b2)), echo.waits(l, r, two, bs, cs, e, o, id, i, x, n, nw, a))}

# the words 2 and 3 of the offers
def fresh.one(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +owns: Nats(), +bs: Mm.Buffers, +cs: Mm.Buffers, +id: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +hw: Gc.Le(w, 64n), h: N.Fresh.one(N.Turn{g, q, s, Me.Bit(r), e, w}, o, owns, bs, id)) -> N.Fresh.one(N.Turn{g, q, s, Me.Bit(r), e, w}, o, owns, cs, id):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(L.note(bs, cs, id, 2, 0, memory(l, r, N.Prog.two(g), bs, cs, n), a), L.note(bs, cs, id, 3, 0, memory(l, r, N.Prog.two(g), bs, cs, n), b))}
    case Inr{Inl{Tuple{a, b}}}:
      Inr{Inl{(a, taken(g, q, s, e, w, o, l, r, bs, cs, id, n, hw, b))}}
    case Inr{Inr{Tuple{+i, Tuple{+y, Tuple{a, b}}}}}:
      Inr{Inr{(i, (y, (a, echo.waits(l, r, N.Prog.two(g), bs, cs, e, 0n, id, i, y, n, nw, b))))}}

def fresh(ids: Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +owns: Nats(), +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +hw: Gc.Le(w, 64n), h: N.Fresh.now(ids, N.Turn{g, q, s, Me.Bit(r), e, w}, o, owns, bs)) -> N.Fresh.now(ids, N.Turn{g, q, s, Me.Bit(r), e, w}, o, owns, cs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{a, more}:
      (fresh.one(g, q, s, e, w, o, l, r, owns, bs, cs, id, n, nw, hw, a), fresh(rest, g, q, s, e, w, o, l, r, owns, bs, cs, n, nw, hw, more))

def said(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, x: S.Said, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), h: N.Said.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, bs, x)) -> N.Said.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, cs, x):
  match ks x h:
    case S.Cells{_, _, _, _} S.Said{+id, _, _} Tuple{a1, Tuple{a2, a3}}:
      (word(l, r, N.Prog.two(g), bs, cs, e, o, id, U32.add(2, Me.Bit(r)), 2, n, nw, a1), (word(l, r, N.Prog.two(g), bs, cs, e, 0n, id, U32.add(2, N.Other(Me.Bit(r))), 2, n, nw, a2), a3))

# no lane says anything else of what it owes
def slot.same(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, +q: Nat, n: Q.Near(l, r, two, bs, cs), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +hq: Gc.Le(1n+q, 128n), +nl: {Nat.is_eq(i, l) && Q.Is.link(r, q) == False{} : Bool}) -> {Bt.Slot(cs, two, i, q) == Bt.Slot(bs, two, i, q) : Maybe<&2, U32>}:
  match n:
    case (_, (_, (w, _))):
      +p = {Nat.add(Sl.Slice.links(two), q) : Nat}
      +e = {Gr.nat(Nat.mul(i, Sl.Slice.size(two)), p) : {Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), p)) == U32.add(Sw.At(i, two), Gr.U(p)) : U32}}
      %Equal.sym(U32, Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), p)), U32.add(Sw.At(i, two), Gr.U(p)), e) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
      Q.one.word(i, l, r, two, bs, cs, p, K.le.lt(p, Sl.Slice.size(two), Sl.link.word(two, q, hq)), Q.link.loose(Nat.is_eq(i, l), r, two, q, nl), Q.all(64n, i, l, r, two, bs, cs, hi, w))

# the lane that renews knew an older epoch and owes nothing now, or it owes what it did
def turned(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +sm: Sw.Small(two), h: Q.New(l, two, bs, cs, e)) -> Ol.Turned(bs, cs, two, e, 64n, 0n, l):
  match h:
    case Tuple{_, Tuple{+v, Tuple{+vw, Tuple{+u, Tuple{+uw, Tuple{_, Inl{Tuple{_, Tuple{a, _}}}}}}}}}:
      Inr{Inl{Os.free(cs, two, e, l, Sw.link.slot(cs, l, two, u, 104n, 0, Ln.fits(two, sm), uw, a))}}
    case Tuple{_, Tuple{+v, Tuple{+vw, Tuple{+u, Tuple{+uw, Tuple{Tuple{b, _}, Inr{Tuple{a, Tuple{_, Tuple{Tuple{+y, Tuple{c, d}}, _}}}}}}}}}}:
      Inl{Os.like(bs, cs, two, l, Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, l, 47n), Some{e}, Bt.Slot(bs, two, l, 47n), Sw.link.slot(cs, l, two, u, 47n, e, Ln.fits(two, sm), uw, b), Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, 47n), Some{e}, Sw.link.slot(bs, l, two, v, 47n, e, Ln.fits(two, sm), vw, a))),
        Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, l, 104n), Some{y}, Bt.Slot(bs, two, l, 104n), Sw.link.slot(cs, l, two, u, 104n, y, Ln.fits(two, sm), uw, d), Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, 104n), Some{y}, Sw.link.slot(bs, l, two, v, 104n, y, Ln.fits(two, sm), vw, c))))}

def turned.if(b: Bool, +m: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +eb: {Nat.is_eq(m, l) == b : Bool}, +sm: Sw.Small(two), +n: Q.Near(l, r, two, bs, cs), +lt: {Nat.is_lt(m, 64n) == True{} : Bool}, h: Q.New(l, two, bs, cs, e)) -> Ol.Turned(bs, cs, two, e, 64n, 0n, m):
  match b:
    case True{}:
      %Equal.sym(Nat, m, l, K.eq.nat(m, l, eb)) : Ol.Turned(bs, cs, two, e, 64n, 0n, _)
      turned(l, two, bs, cs, e, sm, h)
    case False{}:
      Inl{Os.like(bs, cs, two, m, slot.same(l, r, two, bs, cs, m, 47n, n, lt, {==}, (%Equal.sym(Bool, Nat.is_eq(m, l), False{}, eb) : {_ && Q.Is.link(r, 47n) == False{} : Bool}; {==})), slot.same(l, r, two, bs, cs, m, 104n, n, lt, {==}, (%Equal.sym(Bool, Nat.is_eq(m, l), False{}, eb) : {_ && Q.Is.link(r, 104n) == False{} : Bool}; {==})))}

def turns(n: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +sm: Sw.Small(two), +h: Q.Near(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +le: Gc.Le(n, 64n)) -> Ol.Turns(n, bs, cs, two, e, 64n, 0n):
  match n le:
    case 0n _:
      Unit{}
    case 1n++(+m) +le:
      (turned.if(Nat.is_eq(m, l), m, l, r, two, bs, cs, e, {==}, sm, h, K.le.lt(m, 64n, le), nw), turns(m, l, r, two, bs, cs, e, sm, h, nw, K.le.trans(m, 1n+m, 64n, K.le.succ(m, m, K.le.refl(m)), le)))

def small(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ended(l, r, two, bs, cs)) -> Sw.Small(two):
  match h:
    case (a, _):
      a

def saids.each(ss: List<&2, S.Said>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), h: N.Saids.each(ss, N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, bs)) -> N.Saids.each(ss, N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, cs):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{x, rest} Tuple{a, more}:
      (said(g, q, s, e, w, o, l, r, ks, bs, cs, x, n, nw, a), saids.each(rest, g, q, s, e, w, o, l, r, ks, bs, cs, n, nw, more))

def saids(+ss: List<&2, S.Said>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), h: N.Saids.now(ss, N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, bs)) -> N.Saids.now(ss, N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, cs):
  match h:
    case (a, b):
      (Ol.once(bs, cs, N.Prog.two(g), e, 64n, 0n, turns(64n, l, r, N.Prog.two(g), bs, cs, e, small(l, r, N.Prog.two(g), bs, cs, n), near(l, r, N.Prog.two(g), bs, cs, n), nw, {==}), Inr{{==}}, a), saids.each(ss, g, q, s, e, w, o, l, r, ks, bs, cs, n, nw, b))

# The tasks
# ---------

# each lane that has a place is one of the 64
def low.if(b: Bool, +k: Nat, +l: Nat, +p: S.Space, +z: S.Space, +rest: List<&2, S.Lane>, +e: {Nat.is_eq(k, l) == b : Bool}, +a: Gc.Le(1n+k, 64n), h: {Bool.pick(Maybe<&2, S.Space>, b, Some{z}, S.Spaces.of(rest, l)) == Some{p} : Maybe<&2, S.Space>}, next: {S.Spaces.of(rest, l) == Some{p} : Maybe<&2, S.Space>} -> {Nat.is_lt(l, 64n) == True{} : Bool}) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match b:
    case True{}:
      %K.eq.nat(k, l, e) : {Nat.is_lt(_, 64n) == True{} : Bool}
      K.le.lt(k, 64n, a)
    case False{}:
      next(h)

def low(ss: List<&2, S.Lane>, +l: Nat, +p: S.Space, h: N.Spaces.few(ss), e: {S.Spaces.of(ss, l) == Some{p} : Maybe<&2, S.Space>}) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, ({Nat.is_lt(l, 64n) == True{} : Bool}), p, e)
    case Con{S.Lane{+k, +z}, +rest} Tuple{+a, +more}:
      low.if(Nat.is_eq(k, l), k, l, p, z, rest, {==}, a, e, f => low(rest, l, p, more, f))

# THE TASK IS NOT A TASK OF THE PROGRAM IN THE LANE l
def Clear(u: S.Task, +l: Nat) -> Data:
  match u:
    case S.Task{None{}, S.Hand.runs{m}, _, _}:
      {Nat.is_eq(m, l) == False{} : Bool}
    case _:
      Unit

def Clears(us: Tasks(), +l: Nat) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{u, rest}:
      Gc.And(Clear(u, l), Clears(rest, l))

# what the lane has that goes on with the call c
def At.goes(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, N.Prog.two(g)), N.Ready.of(v, N.Prog.two(g), own, es, said))),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), l) == Some{s} : Maybe<&2, S.Space>}, Gc.Alt(N.Lane.goes.far(ix, g, l, own, c, es, ks, s, v), Gc.Alt(N.Lane.comes.far(ix, g, l, own, c, es, ks, s, v), N.Lane.gathers.far(ix, g, l, own, c, es, ks, s, v)))))))

def goes.lane(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +v: Mm.Buffers, +ord: N.Spaces.few(N.Cells.lanes(ks)), h: At.goes(ix, g, e, said, ks, l, own, c, es, v)) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match h:
    case (_, (_, (+p, (+a, _)))):
      low(N.Cells.lanes(ks), l, p, ord, a)

def goes.view(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, N.Prog.two(g), v, u), an: T.Answer(ix, i, N.Prog.two(g), v, u), +wi: Q.Wish.lane(i, N.Prog.two(g), v, u), h: At.goes(ix, g, e, said, ks, i, own, c, es, v)) -> At.goes(ix, g, e, said, ks, i, own, c, es, u):
  match h:
    case Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+p, Tuple{a5, Inl{a6}}}}}:
      (Q.link.at(False{}, r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((Q.link.at(False{}, r, N.Prog.two(g), v, u, 17n, S.Doing(i, own), m, {==}, {==}, a2), (L.place(own, False{}, r, N.Prog.two(g), v, u, m, a3), L.ready(False{}, r, N.Prog.two(g), v, u, own, es, said, m, a4))), (p, (a5, Inl{T.goes(g, ix, i, own, c, es, ks, p, False{}, r, v, u, m, an, a6)}))))
    case Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+p, Tuple{a5, Inr{Inl{a6}}}}}}:
      (Q.link.at(False{}, r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((Q.link.at(False{}, r, N.Prog.two(g), v, u, 17n, S.Doing(i, own), m, {==}, {==}, a2), (L.place(own, False{}, r, N.Prog.two(g), v, u, m, a3), L.ready(False{}, r, N.Prog.two(g), v, u, own, es, said, m, a4))), (p, (a5, Inr{Inl{T.comes(g, ix, i, own, c, es, ks, p, False{}, r, v, u, m, wi, a6)}}))))
    case Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+p, Tuple{a5, Inr{Inr{a6}}}}}}:
      (Q.link.at(False{}, r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((Q.link.at(False{}, r, N.Prog.two(g), v, u, 17n, S.Doing(i, own), m, {==}, {==}, a2), (L.place(own, False{}, r, N.Prog.two(g), v, u, m, a3), L.ready(False{}, r, N.Prog.two(g), v, u, own, es, said, m, a4))), (p, (a5, Inr{Inr{T.gathers(g, ix, i, own, c, es, ks, p, False{}, r, v, u, m, an, a6)}}))))

# only the work of others is told apart from no work
def Worker(own: Maybe<&2, S.Own>, +i: Nat, +l: Nat) -> Data:
  match own:
    case None{}:
      {Nat.is_eq(i, l) == False{} : Bool}
    case Some{_}:
      Unit

def busy(own: Maybe<&2, S.Own>, -A: Data, +i: Nat, +l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32, +eb: {Nat.is_eq(i, l) == True{} : Bool}, z: Q.Old(two, v, u, e), cl: Worker(own, i, l), a: S.Link.is(v, two, 47, e), b: S.Link.is(v, two, 17, S.Doing(i, own))) -> A:
  match own cl b:
    case None{} cl _:
      K.ft(A, Equal.trans(Bool, True{}, Nat.is_eq(i, l), False{}, Equal.sym(Bool, Nat.is_eq(i, l), True{}, eb), cl))
    case Some{_} _ b:
      Q.work.no(A, two, v, u, e, 1, z, a, b, {==})

def goes.busy(-A: Data, +ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +v: Mm.Buffers, +u: Mm.Buffers, +eb: {Nat.is_eq(i, l) == True{} : Bool}, z: Q.Old(N.Prog.two(g), v, u, e), cl: Worker(own, i, l), h: At.goes(ix, g, e, said, ks, i, own, c, es, v)) -> A:
  match h:
    case (a, ((b, _), _)):
      busy(own, A, i, l, N.Prog.two(g), v, u, e, eb, z, cl, a, b)

def goes.at(b: Bool, +ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +eb: {Nat.is_eq(i, l) == b : Bool}, +cl: Worker(own, i, l), +m: Q.Sim(b, r, N.Prog.two(g), v, u), z: Q.Case(b, N.Prog.two(g), v, u, e), an: T.Answer(ix, i, N.Prog.two(g), v, u), +wi: Q.Wish.lane(i, N.Prog.two(g), v, u), h: At.goes(ix, g, e, said, ks, i, own, c, es, v)) -> At.goes(ix, g, e, said, ks, i, own, c, es, u):
  match b eb m z:
    case True{} +eb _ z:
      goes.busy(At.goes(ix, g, e, said, ks, i, own, c, es, u), ix, g, e, said, ks, i, l, own, c, es, v, u, eb, z, cl, h)
    case False{} _ +m _:
      goes.view(ix, g, e, said, ks, i, own, c, es, False{}, r, v, u, m, an, wi, h)

def goes.seen(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +l: Nat, +r: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +vw: S.View.of(bs, i, N.Prog.two(g), v), +an: Answer(ix, l, N.Prog.two(g), bs, cs), +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +cl: Worker(own, i, l), h: At.goes(ix, g, e, said, ks, i, own, c, es, v), z: Q.Seen(Nat.is_eq(i, l), r, i, N.Prog.two(g), v, cs)) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, N.Prog.two(g), u), At.goes(ix, g, e, said, ks, i, own, c, es, u))):
  match z:
    case (+u, (+uw, +m)):
      (u, (uw, goes.at(Nat.is_eq(i, l), ix, g, e, said, ks, i, l, own, c, es, r, v, u, {==}, cl, m, Q.case.at(i, l, N.Prog.two(g), bs, cs, e, v, u, lanes.small(l, r, N.Prog.two(g), bs, cs, n), vw, uw, nw), answer(ix, l, i, r, N.Prog.two(g), bs, cs, v, u, vw, uw, an, m, n), Q.wish.view(i, l, r, N.Prog.two(g), bs, cs, v, u, vw, uw, near(l, r, N.Prog.two(g), bs, cs, n)), h)))

def worker(own: Maybe<&2, S.Own>, +i: Nat, +l: Nat, +p: S.Point, +es: L.Entries(), h: Clear(S.Task{own, S.Hand.runs{i}, p, es}, l)) -> Worker(own, i, l):
  match own h:
    case None{} h:
      h
    case Some{_} _:
      Unit{}

def goes(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +an: Answer(ix, l, N.Prog.two(g), bs, cs), cl: Clear(u, l), +ord: N.Spaces.few(N.Cells.lanes(ks)), h: N.Task.goes.far(ix, g, e, said, ks, bs, u)) -> N.Task.goes.far(ix, g, e, said, ks, cs, u):
  match u cl h:
    case S.Task{+own, S.Hand.runs{+i}, S.Point.call{+c}, +es} cl Tuple{a, Tuple{+v, Tuple{+vw, +x}}}:
      (a, goes.seen(ix, g, e, said, ks, i, own, c, es, l, r, bs, v, cs, vw, an, n, nw, worker(own, i, l, S.Point.call{c}, es, cl), x, seen(l, r, N.Prog.two(g), bs, cs, n, i, v, goes.lane(ix, g, e, said, ks, i, own, c, es, v, ord, x), vw)))
    case S.Task{_, S.Hand.runs{_}, S.Point.waits{_, _, _, _}, _} _ h:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} _ h:
      h
    case S.Task{_, S.Hand.left{}, _, _} _ h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} _ h:
      h

def At.leaves(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Ready.of(v, N.Prog.two(g), own, es, said)), Gc.And(Gc.And(N.Left.at(ks, v, c, S.Task{own, S.Hand.leaves{l}, S.Point.waits{id, o, q, fs}, es}), S.Note.is(v, id, U32.add(6, N.Other(c)), 0)),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), l) == Some{s} : Maybe<&2, S.Space>}, N.Lane.leaves(g, l, own, es, q, fs, id, ks, s, v)))))

def leaves.lane(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +v: Mm.Buffers, +ord: N.Spaces.few(N.Cells.lanes(ks)), h: At.leaves(g, c, e, said, ks, l, own, id, o, q, fs, es, v)) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match h:
    case (_, (_, (+p, (+a, _)))):
      low(N.Cells.lanes(ks), l, p, ord, a)

def leaves.at(b: Bool, +g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, N.Prog.two(g), v, u), z: Q.Case(b, N.Prog.two(g), v, u, e), +wi: Q.Wish.lane(i, N.Prog.two(g), v, u), h: At.leaves(g, c, e, said, ks, i, own, id, o, q, fs, es, v)) -> At.leaves(g, c, e, said, ks, i, own, id, o, q, fs, es, u):
  match b m z h:
    case True{} _ z Tuple{Tuple{a1, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{b1, _}, _}}}}}}}}}}}}}:
      Q.work.no(At.leaves(g, c, e, said, ks, i, own, id, o, q, fs, es, u), N.Prog.two(g), v, u, e, 4, z, a1, b1, {==})
    case False{} +m _ Tuple{Tuple{a1, a2}, Tuple{Tuple{a3, a4}, Tuple{+p, Tuple{a5, a6}}}}:
      +two = {N.Prog.two(g) : Nat}
      +x = Q.memory(False{}, r, two, v, u, m)
      ((Q.link.at(False{}, r, two, v, u, 47n, e, m, {==}, {==}, a1), L.ready(False{}, r, two, v, u, own, es, said, m, a2)), ((L.left.at(ks, v, u, c, S.Task{own, S.Hand.leaves{i}, S.Point.waits{id, o, q, fs}, es}, x, a3), L.note(v, u, id, U32.add(6, N.Other(c)), 0, x, a4)),
        (p, (a5, T.leaves(g, i, own, es, q, fs, id, ks, p, False{}, r, v, u, m, wi, a6)))))

def leaves.seen(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +l: Nat, +r: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +x0: S.View.of(bs, i, N.Prog.two(g), v), +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), h: At.leaves(g, c, e, said, ks, i, own, id, o, q, fs, es, v), z: Q.Seen(Nat.is_eq(i, l), r, i, N.Prog.two(g), v, cs)) ->
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, N.Prog.two(g), u), At.leaves(g, c, e, said, ks, i, own, id, o, q, fs, es, u))):
  match z:
    case (+u, (+uw, +m)):
      (u, (uw, leaves.at(Nat.is_eq(i, l), g, c, e, said, ks, i, own, id, o, q, fs, es, r, v, u, m, Q.case.at(i, l, N.Prog.two(g), bs, cs, e, v, u, lanes.small(l, r, N.Prog.two(g), bs, cs, n), x0, uw, nw), Q.wish.view(i, l, r, N.Prog.two(g), bs, cs, v, u, x0, uw, near(l, r, N.Prog.two(g), bs, cs, n)), h)))

def leaves(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +ord: N.Spaces.few(N.Cells.lanes(ks)), h: N.Task.leaves(g, c, e, said, ks, bs, u)) -> N.Task.leaves(g, c, e, said, ks, cs, u):
  match u h:
    case S.Task{+own, S.Hand.leaves{+i}, S.Point.waits{+id, +o, +q, +fs}, +es} Tuple{a, Tuple{a1, Tuple{+v, Tuple{+vw, +x}}}}:
      (a, (a1, leaves.seen(g, c, e, said, ks, i, own, id, o, q, fs, es, l, r, bs, v, cs, vw, n, nw, x, seen(l, r, N.Prog.two(g), bs, cs, n, i, v, leaves.lane(g, c, e, said, ks, i, own, id, o, q, fs, es, v, ord, x), vw))))
    case S.Task{_, S.Hand.leaves{_}, S.Point.call{_}, _} h:
      h
    case S.Task{_, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{_, S.Hand.left{}, _, _} h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} h:
      h

def left(+c: U32, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +e: L.Memory.same(bs, cs), h: N.Task.left(c, ks, bs, u)) -> N.Task.left(c, ks, cs, u):
  match u h:
    case S.Task{+own, S.Hand.left{}, S.Point.waits{+id, +o, +q, +fs}, +es} Tuple{a, Tuple{a1, a2}}:
      (a, (a1, L.left.at(ks, bs, cs, c, S.Task{own, S.Hand.left{}, S.Point.waits{id, o, q, fs}, es}, e, a2)))
    case S.Task{_, S.Hand.left{}, S.Point.call{_}, _} h:
      h
    case S.Task{_, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} h:
      h

def parks.seen(+g: N.Prog, +said: Nats(), +ks: S.Cells, +id: Nat, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +b: Bool, +r: Bool, +v: Mm.Buffers, +cs: Mm.Buffers, h: Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 0n) == Some{s} : Maybe<&2, S.Space>}, N.Root.parks(g, es, q, fs, id, said, ks, s, v))), z: Q.Seen(b, r, 0n, N.Prog.two(g), v, cs)) ->
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, 0n, N.Prog.two(g), u), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 0n) == Some{s} : Maybe<&2, S.Space>}, N.Root.parks(g, es, q, fs, id, said, ks, s, u))))):
  match h z:
    case Tuple{+p, Tuple{a, c}} Tuple{+u, Tuple{vw, +m}}:
      (u, (vw, (p, (a, T.parks(g, es, q, fs, id, said, ks, p, b, r, v, u, m, c)))))

def parks(+g: N.Prog, +said: Nats(), +ks: S.Cells, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), h: N.Task.parks(g, said, ks, bs, u)) -> N.Task.parks(g, said, ks, cs, u):
  match u h:
    case S.Task{None{}, S.Hand.parks{}, S.Point.waits{+id, _, +q, +fs}, +es} Tuple{a, Tuple{a1, Tuple{+v, Tuple{+vw, x}}}}:
      (a, (a1, parks.seen(g, said, ks, id, q, fs, es, Nat.is_eq(0n, l), r, v, cs, x, seen(l, r, N.Prog.two(g), bs, cs, n, 0n, v, {==}, vw))))
    case S.Task{None{}, S.Hand.parks{}, S.Point.call{_}, _} h:
      h
    case S.Task{None{}, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{None{}, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{None{}, S.Hand.left{}, _, _} h:
      h
    case S.Task{Some{_}, _, _, _} h:
      h

def task(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +said: Nats(), +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +an: Answer(ix, l, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), cl: Clear(u, l), +ord: N.Spaces.few(N.Cells.lanes(ks)), h: N.Task.now.far(ix, N.Turn{g, q, s, Me.Bit(r), e, w}, o, said, ks, bs, u)) -> N.Task.now.far(ix, N.Turn{g, q, s, Me.Bit(r), e, w}, o, said, ks, cs, u):
  match h:
    case Inl{a}:
      Inl{goes(ix, g, e, said, ks, l, r, bs, cs, u, n, nw, an, cl, ord, a)}
    case Inr{Inl{a}}:
      Inr{Inl{due(g, q, s, e, w, o, l, r, ks, bs, cs, u, n, nw, hw, a)}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{leaves(g, Me.Bit(r), e, said, ks, l, r, bs, cs, u, n, nw, ord, a)}}}
    case Inr{Inr{Inr{Inl{a}}}}:
      Inr{Inr{Inr{Inl{leaves(g, N.Other(Me.Bit(r)), e, said, ks, l, r, bs, cs, u, n, nw, ord, a)}}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{a, c}}}}}}:
      Inr{Inr{Inr{Inr{Inl{(left(Me.Bit(r), ks, bs, cs, u, memory(l, r, N.Prog.two(g), bs, cs, n), a), left(N.Other(Me.Bit(r)), ks, bs, cs, u, memory(l, r, N.Prog.two(g), bs, cs, n), c))}}}}}
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Inr{Inr{Inr{Inr{Inr{parks(g, said, ks, l, r, bs, cs, u, n, a)}}}}}

def tasks(ts: Tasks(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +said: Nats(), +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +an: Answer(ix, l, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), cl: Clears(ts, l), +ord: N.Spaces.few(N.Cells.lanes(ks)), h: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, Me.Bit(r), e, w}, o, said, ks, bs)) ->
  N.Tasks.now.far(ix, ts, N.Turn{g, q, s, Me.Bit(r), e, w}, o, said, ks, cs):
  match ts cl h:
    case Nil{} _ _:
      Unit{}
    case Con{+u, rest} Tuple{b, d} Tuple{a, more}:
      (task(ix, g, q, s, e, w, o, l, r, said, ks, bs, cs, u, n, nw, an, hw, b, ord, a), tasks(rest, ix, g, q, s, e, w, o, l, r, said, ks, bs, cs, n, nw, an, hw, d, ord, more))

def real(+y: Rt.Layout, ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: L.Memory.same(bs, cs), h: N.Cells.real(y, bs, ks)) -> N.Cells.real(y, cs, ks):
  match ks h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{+x, Tuple{a1, a2}}}:
      (a, (x, (Equal.trans(Maybe<&2, U32>, W.Size(cs, 1), W.Size(bs, 1), Some{x}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(cs, 1), Mm.Buffers.at(bs, 1), e), a1), a2)))

# WHAT THE TASKS, THE VALUES AND THE OTHER LANES HAVE STAYS. l: the lane that ended is one of the first o
def others(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +a: S.All, +us: Tasks(), +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +n: Ended(l, r, N.Prog.two(g), bs, cs), +nw: Q.New(l, N.Prog.two(g), bs, cs, e), +an: Answer(ix, l, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +cl: Clears(us, l),
  h: N.Others.now.far(ix, N.Turn{g, q, s, Me.Bit(r), e, w}, o, a, us, ks, bs, p, k, c)) -> N.Others.now.far(ix, N.Turn{g, q, s, Me.Bit(r), e, w}, o, a, us, ks, cs, p, k, c):
  match h:
    case (((a1, (a2, a0)), ((a3, +w3), a4)), (a5, (a6, (((a7, nt), (a8, (a9, af))), (b1, b2))))):
      +two = {N.Prog.two(g) : Nat}
      +x = memory(l, r, two, bs, cs, n)
      +vs = {S.Said.ids(N.All.said(a)) : Nats()}
      +ts = {N.All.tasks(a) : Tasks()}
      +f0 = Q.first.far(l, r, two, bs, cs, Q.first.no(l, two, bs, cs, e, nw), first(l, r, two, bs, cs, n))
      (((a1, (real(N.Prog.layout(g), ks, bs, cs, x, a2), Se.cells.same(N.Prog.nums(g), N.Prog.marks(g), bs, cs, ks, L.back(bs, cs, 1, x), a0))), ((a3, w3), a4)), (tasks(us, ix, g, q, s, e, w, o, l, r, vs, ks, bs, cs, n, nw, an, hw, cl, w3, a5), (saids(N.All.said(a), g, q, s, e, w, o, l, r, ks, bs, cs, n, nw, a6),
        (((L.quiets(S.Tasks.wants(ts), vs, bs, cs, x, a7), nt), (opens(N.Tasks.open(ts), g, q, s, e, w, o, l, r, List.append(&2, Nat, S.Tasks.owns(ts), vs), bs, cs, n, hw, a8), (L.flags(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), N.Tasks.lefts(ts), bs, cs, x, a9), fresh(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), g, q, s, e, w, o, l, r, S.Tasks.owns(ts), bs, cs, n, nw, hw, af)))),
          (echo(g, q, s, e, w, o, l, r, False{}, bs, cs, bs, cs, N.Cells.notes(ks), ts, vs, n, hw, f0, Inl{f0}, b1), lanes(63n, g, q, s, e, w, o, l, r, bs, cs, ts, vs, ks, p, k, c, n, nw, hw, {==}, b2))))))

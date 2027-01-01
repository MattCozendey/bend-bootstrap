# The bank of a lane turns at its end
# ==================================
#
# N.Banks.now of ./lanes_now.bend for one lane more, from the words that the lane leaves (./lanes_end_near.bend).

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
import ./lanes_end_near.bend as Ne
import ../../Machine/proofs/banks_steps_text.bend as X
import ./lanes_bridge.bend as Br
import ./lanes_now.bend as N

# How many lanes
# --------------

def big(j: Nat) -> Gc.Le(64n, Nat.pow(2n, 6n+j)):
  match j:
    case 0n:
      {==}
    case 1n++j:
      +x = Nat.pow(2n, 6n+j)
      K.le.trans(64n, x, Nat.pow(2n, 7n+j), big(j), K.le.add(x, Nat.mul(1n, x)))

def least(a: Nat, b: Nat, h: Gc.Le(a, b)) -> {Nat.min(a, b) == a : Nat}:
  match a b h:
    case 0n _ _:
      {==}
    case 1n+a 0n h:
      K.ff({Nat.min(1n+a, 0n) == 1n+a : Nat}, h)
    case 1n++a 1n++b h:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.min(a, b), a, least(a, b, h))

def Pow2(+w: Nat) -> Data:
  Hp.Ex(Nat, c => Gc.And(Gc.Le(c, 6n), {Bn.Pow(c) == w : Nat}))

# a power of two, at most 64
def width(k: Nat) -> Pow2(Nat.min(64n, Nat.pow(2n, k))):
  match k:
    case 0n:
      (0n, ({==}, {==}))
    case 1n:
      (1n, ({==}, {==}))
    case 2n:
      (2n, ({==}, {==}))
    case 3n:
      (3n, ({==}, {==}))
    case 4n:
      (4n, ({==}, {==}))
    case 5n:
      (5n, ({==}, {==}))
    case 6n++j:
      (6n, ({==}, Equal.sym(Nat, Nat.min(64n, Nat.pow(2n, 6n+j)), 64n, least(64n, Nat.pow(2n, 6n+j), big(j)))))

# The words of the banks
# ----------------------

def slot(+cs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat) -> {Bt.Slot(cs, two, l, i) == Me.Read(cs, 0, U32.add(Sw.At(l, two), Gr.U(Nat.add(Sl.Slice.links(two), i)))) : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, x => Me.Read(cs, 0, x), Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))), U32.add(Sw.At(l, two), Gr.U(Nat.add(Sl.Slice.links(two), i))), Gr.nat(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)))

def slot.of(+p: Nat, +l: Nat, +r: Bool, +two: Nat, +i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hi: Gc.Le(1n+i, 128n), +ne: {Nat.is_eq(p, l) == False{} : Bool}, o: Q.One.sim(p, l, r, two, bs, cs)) -> {Bt.Slot(cs, two, p, i) == Bt.Slot(bs, two, p, i) : Maybe<&2, U32>}:
  match o:
    case (+w, _):
      +q = {Nat.add(Sl.Slice.links(two), i) : Nat}
      +j = {U32.add(Sw.At(p, two), Gr.U(q)) : U32}
      Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, p, i), Me.Read(cs, 0, j), Bt.Slot(bs, two, p, i), slot(cs, two, p, i), Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Me.Read(bs, 0, j), Bt.Slot(bs, two, p, i),
        Q.raw.word(Nat.is_eq(p, l), r, Sl.Slice.links(two), Sw.At(p, two), bs, cs, q, (%Equal.sym(Bool, Nat.is_eq(p, l), False{}, ne) : {_ && Q.Is.loose(r, Sl.Slice.links(two), q) == False{} : Bool}; {==}), Q.raws(Sl.Slice.size(two), q, Nat.is_eq(p, l), r, Sl.Slice.links(two), Sw.At(p, two), bs, cs, K.le.lt(q, Sl.Slice.size(two), Sl.link.word(two, i, hi)), w)), Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, p, i), Me.Read(bs, 0, j), slot(bs, two, p, i))))

# a word of another lane stays
def slot.other(+p: Nat, +l: Nat, +r: Bool, +two: Nat, +i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hp: {Nat.is_lt(p, 64n) == True{} : Bool}, +hi: Gc.Le(1n+i, 128n), +ne: {Nat.is_eq(p, l) == False{} : Bool}, n: As.Ended(l, r, two, bs, cs)) -> {Bt.Slot(cs, two, p, i) == Bt.Slot(bs, two, p, i) : Maybe<&2, U32>}:
  match n:
    case (_, (_, (_, (+w, _)))):
      +q = {Nat.add(Sl.Slice.links(two), i) : Nat}
      +j = {U32.add(Sw.At(p, two), Gr.U(q)) : U32}
      slot.of(p, l, r, two, i, bs, cs, hi, ne, Q.all(64n, p, l, r, two, bs, cs, hp, w))

def turns(+two: Nat, +l: Nat, +i: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, a: Bt.Slot.is(bs, two, l, i, x), c: Bt.Slot.is(cs, two, l, i, U32.xor(x, 1))) -> {Bt.Slot(cs, two, l, i) == Maybe.map(&2, U32, U32, x => U32.xor(x, 1), Bt.Slot(bs, two, l, i)) : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, i), Some{x}, a) : {Bt.Slot(cs, two, l, i) == Maybe.map(&2, U32, U32, x => U32.xor(x, 1), _) : Maybe<&2, U32>}
  c

def own.if(q: Bool, +p: Nat, +l: Nat, +r: Bool, +two: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +hp: {Nat.is_lt(p, 64n) == True{} : Bool}, +e: {Nat.is_eq(p, l) == q : Bool}, +n: As.Ended(l, r, two, bs, cs), +a: Bt.Slot.is(bs, two, l, 48n, x), +c: Bt.Slot.is(cs, two, l, 48n, U32.xor(x, 1))) -> Bn.Turned(q, bs, cs, two, p, 48n):
  match q:
    case True{}:
      %Equal.sym(Nat, p, l, K.eq.nat(p, l, e)) : Bn.Turned(True{}, bs, cs, two, _, 48n)
      turns(two, l, 48n, x, bs, cs, a, c)
    case False{}:
      slot.other(p, l, r, two, 48n, bs, cs, hp, {==}, e, n)

def own(k: Nat, +l: Nat, +r: Bool, +two: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +hk: Gc.Le(k, 64n), +n: As.Ended(l, r, two, bs, cs), +a: Bt.Slot.is(bs, two, l, 48n, x), +c: Bt.Slot.is(cs, two, l, 48n, U32.xor(x, 1))) -> X.Own.turned(k, bs, cs, two, l):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (own.if(Nat.is_eq(p, l), p, l, r, two, x, bs, cs, K.le.lt(p, 64n, hk), {==}, n, a, c), own(p, l, r, two, x, bs, cs, K.le.trans(p, 1n+p, 64n, K.le.succ(p, p, K.le.refl(p)), hk), n, a, c))

# the classes of the lanes that are away: another lane leaves them
def classes(k: Nat, +l: Nat, +r: Bool, +two: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hk: Gc.Le(k, 6n), +n: As.Ended(1n+l, r, two, bs, cs)) -> X.Classes.turned(k, bs, cs, two, 1n+l, w):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (slot.other(0n, 1n+l, r, two, Nat.add(90n, p), bs, cs, {==}, K.le.trans(1n+Nat.add(90n, p), Nat.add(90n, 6n), 128n, (%K.add.succ(90n, p) : Gc.Le(_, 96n); K.le.mono(90n, 1n+p, 6n, hk)), {==}), {==}, n),
        classes(p, l, r, two, w, bs, cs, K.le.trans(p, 1n+p, 6n, K.le.succ(p, p, K.le.refl(p)), hk), n))

# the first lane turns them, after it wrote its board
def class.from(q: Bool, +two: Nat, +i: Nat, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {Bt.Slot(bs, two, 0n, i) == Bt.Slot(as, two, 0n, i) : Maybe<&2, U32>}, h: Bn.Turned(q, bs, cs, two, 0n, i)) -> Bn.Turned(q, as, cs, two, 0n, i):
  match q:
    case True{}:
      %e : {Bt.Slot(cs, two, 0n, i) == Maybe.map(&2, U32, U32, x => U32.xor(x, 1), _) : Maybe<&2, U32>}
      h
    case False{}:
      Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, i), Bt.Slot(bs, two, 0n, i), Bt.Slot(as, two, 0n, i), h, e)

def two.class(b: Bool, +p: Nat, h: Gc.Le(1n+p, 6n)) -> {Q.Has(Ne.Two(b), Nat.add(90n, p)) == False{} : Bool}:
  match b p h:
    case True{} 0n _:
      {==}
    case True{} 1n _:
      {==}
    case True{} 2n _:
      {==}
    case True{} 3n _:
      {==}
    case True{} 4n _:
      {==}
    case True{} 5n _:
      {==}
    case True{} 6n+(+j) h:
      K.ff({Q.Has(Ne.Two(True{}), Nat.add(90n, 6n+j)) == False{} : Bool}, h)
    case False{} 0n _:
      {==}
    case False{} 1n _:
      {==}
    case False{} 2n _:
      {==}
    case False{} 3n _:
      {==}
    case False{} 4n _:
      {==}
    case False{} 5n _:
      {==}
    case False{} 6n+(+j) h:
      K.ff({Q.Has(Ne.Two(False{}), Nat.add(90n, 6n+j)) == False{} : Bool}, h)

def class.slot(+b: Bool, +two: Nat, +p: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +hp: Gc.Le(1n+p, 6n), +h: Ew.But(0n, Ne.Two(b), two, yb, cs)) -> {Bt.Slot(cs, two, 0n, Nat.add(90n, p)) == Bt.Slot(yb, two, 0n, Nat.add(90n, p)) : Maybe<&2, U32>}:
  +i = {Nat.add(90n, p) : Nat}
  +q = {Nat.add(Sl.Slice.links(two), i) : Nat}
  +hi = {K.le.trans(1n+i, 96n, 128n, (%K.add.succ(90n, p) : Gc.Le(_, 96n); K.le.mono(90n, 1n+p, 6n, hp)), {==}) : Gc.Le(1n+i, 128n)}
  Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, i), Me.Read(cs, 0, Em.At.word(0n, two, q)), Bt.Slot(yb, two, 0n, i), slot(cs, two, 0n, i), Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Em.At.word(0n, two, q)), Me.Read(yb, 0, Em.At.word(0n, two, q)), Bt.Slot(yb, two, 0n, i),
    Em.same(0n, Ne.Two(b), two, yb, cs, q, {==}, Sl.link.word(two, i, hi), Em.sub.link(two, i, Ne.Two(b), two.class(b, p, hp)), h), Equal.sym(Maybe<&2, U32>, Bt.Slot(yb, two, 0n, i), Me.Read(yb, 0, Em.At.word(0n, two, q)), slot(yb, two, 0n, i))))

def classes.first(k: Nat, +b: Bool, +two: Nat, +w: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +hk: Gc.Le(k, 6n), +h: Ew.But(0n, Ne.Two(b), two, yb, cs), t: X.Classes.turned(k, cs, z, two, 0n, w)) -> X.Classes.turned(k, yb, z, two, 0n, w):
  match k t:
    case 0n _:
      Unit{}
    case 1n++p Tuple{t1, t2}:
      (class.from(Nat.is_eq(0n, 0n) && Nat.is_le(w, Bn.Pow(p)), two, Nat.add(90n, p), yb, cs, z, class.slot(b, two, p, yb, cs, hk, h), t1), classes.first(p, b, two, w, yb, cs, z, K.le.trans(p, 1n+p, 6n, K.le.succ(p, p, K.le.refl(p)), hk), h, t2))

# THE BANKS, for one lane more
def banks(+l: Nat, +r: Bool, +r1: U32, +two: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hl: Gc.Le(1n+l, w), p: Pow2(w), n: As.Ended(l, r, two, bs, cs), h: N.Banks.now(bs, two, r1, l, w), t: X.Took(bs, cs, two, l, w)) -> N.Banks.now(cs, two, r1, 1n+l, w):
  match p n:
    case Tuple{+c, Tuple{+hc, +e}} Tuple{sm, Tuple{sz, _}}:
      %e : N.Banks.now(cs, two, r1, 1n+l, _)
      Br.banks.step()(bs)(cs)(two)(c)(r1)(l)(sm)(sz)(hc)(K.le.lt(l, Bn.Pow(c), (%Equal.sym(Nat, Bn.Pow(c), w, e) : Gc.Le(1n+l, _); hl)))((%Equal.sym(Nat, Bn.Pow(c), w, e) : N.Banks.now(bs, two, r1, l, _); h))((%Equal.sym(Nat, Bn.Pow(c), w, e) : X.Took(bs, cs, two, l, _); t))

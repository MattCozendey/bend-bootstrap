# The board that a lane leaves, in the words of the state
# ======================================================
#
# Report.law of ./lanes_report.bend says it right after Report. The later pieces do not write its five words (Five of ./lanes_end_code.bend), so it is the same at the end.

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
import ./lanes_end_vars.bend as Va
import ./lanes_end_banks.bend as Ba
import ./lanes_end_count.bend as Co
import ./lanes_end_code.bend as Cc
import ./lanes_boards.bend as Bo
import ./lanes_report.bend as Lr
import ./lanes_still_first.bend as F

# A link of the last words
# ------------------------

def slot.is(+cs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, h: Bt.Slot.is(cs, two, l, i, x)) -> {Me.Read(cs, 0, Em.At.word(l, two, Nat.add(Sl.Slice.links(two), i))) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Em.At.word(l, two, Nat.add(Sl.Slice.links(two), i))), Bt.Slot(cs, two, l, i), Some{x}, Equal.sym(Maybe<&2, U32>, Bt.Slot(cs, two, l, i), Me.Read(cs, 0, Em.At.word(l, two, Nat.add(Sl.Slice.links(two), i))), Ba.slot(cs, two, l, i)), h)

def link(+l: Nat, +two: Nat, +i: Nat, +x: U32, +cs: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +hi: Gc.Le(1n+i, 128n), +vw: S.View.of(cs, l, two, v), +uw: S.View.of(z, l, two, u), +e: Em.Same(l, two, Nat.add(Sl.Slice.links(two), i), cs, z), h: S.Link.is(v, two, Gr.U(i), x)) -> S.Link.is(u, two, Gr.U(i), x):
  +j = {Em.At.word(l, two, Nat.add(Sl.Slice.links(two), i)) : U32}
  Sw.slot.link(z, l, two, u, i, x, Ln.fits(two, sm), hi, uw, Equal.trans(Maybe<&2, U32>, Bt.Slot(z, two, l, i), Me.Read(z, 0, j), Some{x}, Ba.slot(z, two, l, i), Equal.trans(Maybe<&2, U32>, Me.Read(z, 0, j), Me.Read(cs, 0, j), Some{x}, e, slot.is(cs, two, l, i, x, Sw.link.slot(cs, l, two, v, i, x, Ln.fits(two, sm), vw, h)))))

def five.if(q: Bool, +n: Nat, +j: Nat, +l: Nat, +two: Nat, +c: Bool, +cs: Mm.Buffers, +z: Mm.Buffers, +e: {Nat.is_eq(j, n) == q : Bool}, +h: {Nat.is_lt(j, 1n+n) == True{} : Bool}, +x: Em.Same(l, two, Nat.add(Sl.Slice.links(two), Bt.Place(c, n)), cs, z), next: {Nat.is_lt(j, n) == True{} : Bool} -> Em.Same(l, two, Nat.add(Sl.Slice.links(two), Bt.Place(c, j)), cs, z)) -> Em.Same(l, two, Nat.add(Sl.Slice.links(two), Bt.Place(c, j)), cs, z):
  match q:
    case True{}:
      %Equal.sym(Nat, j, n, K.eq.nat(j, n, e)) : Em.Same(l, two, Nat.add(Sl.Slice.links(two), Bt.Place(c, _)), cs, z)
      x
    case False{}:
      next(K.lt.before(j, n, h, e))

def five.at(k: Nat, +j: Nat, +l: Nat, +two: Nat, +c: Bool, +cs: Mm.Buffers, +z: Mm.Buffers, +h: {Nat.is_lt(j, k) == True{} : Bool}, m: Cc.Five(k, l, two, c, cs, z)) -> Em.Same(l, two, Nat.add(Sl.Slice.links(two), Bt.Place(c, j)), cs, z):
  match k m:
    case 0n _:
      K.lt.zero((Em.Same(l, two, Nat.add(Sl.Slice.links(two), Bt.Place(c, j)), cs, z)), j, h)
    case 1n++n Tuple{+x, +rest}:
      five.if(Nat.is_eq(j, n), n, j, l, two, c, cs, z, {==}, h, x, g => five.at(n, j, l, two, c, cs, z, g, rest))

def word(+l: Nat, +two: Nat, +c: Bool, +j: Nat, +x: U32, +cs: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +hj: Gc.Le(1n+j, 5n), +vw: S.View.of(cs, l, two, v), +uw: S.View.of(z, l, two, u), +m: Cc.Five(5n, l, two, c, cs, z), h: S.Link.is(v, two, Gr.U(Bt.Place(c, j)), x)) -> S.Link.is(u, two, Gr.U(Bt.Place(c, j)), x):
  link(l, two, Bt.Place(c, j), x, cs, z, v, u, sm, Cc.low(c, j, hj), vw, uw, five.at(5n, j, l, two, c, cs, z, K.le.lt(j, 5n, hj), m), h)

def head(+l: Nat, +two: Nat, +c: Bool, +x: U32, +cs: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), +uw: S.View.of(z, l, two, u), +m: Cc.Five(5n, l, two, c, cs, z), h: S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(c))), x)) -> S.Link.is(u, two, U32.add(109, U32.mul(5, Me.Bit(c))), x):
  +e = Bo.place.zero(c)
  %Equal.sym(U32, U32.add(109, U32.mul(5, Me.Bit(c))), Gr.U(Bt.Place(c, 0n)), e) : S.Link.is(u, two, _, x)
  word(l, two, c, 0n, x, cs, z, v, u, sm, {==}, vw, uw, m, (%e : S.Link.is(v, two, _, x); h))

def records(ids: List<&2, Nat>, +j: Nat, +l: Nat, +two: Nat, +c: Bool, +cs: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), +uw: S.View.of(z, l, two, u), +m: Cc.Five(5n, l, two, c, cs, z), +hj: Gc.Le(Nat.add(j, List.length(&2, Nat, ids)), 4n), h: S.Board.records(ids, v, two, Gr.U(Bt.Place(c, 1n+j)))) -> S.Board.records(ids, u, two, Gr.U(Bt.Place(c, 1n+j))):
  match ids hj h:
    case Nil{} _ _:
      Unit{}
    case Con{+id, +rest} +hj Tuple{a, more}:
      +n = {List.length(&2, Nat, rest) : Nat}
      +hk = {(%K.add.succ(j, n) : Gc.Le(_, 4n); hj) : Gc.Le(1n+Nat.add(j, n), 4n)}
      (word(l, two, c, 1n+j, S.Bytes(id), cs, z, v, u, sm, K.le.trans(1n+j, 1n+Nat.add(j, n), 4n, K.le.add(j, n), hk), vw, uw, m, a),
        (%Equal.sym(U32, U32.inc(Gr.U(Bt.Place(c, 1n+j))), Gr.U(Bt.Place(c, 2n+j)), F.inc(c, j)) : S.Board.records(rest, u, two, _); records(rest, 1n+j, l, two, c, cs, z, v, u, sm, vw, uw, m, hk, (%F.inc(c, j) : S.Board.records(rest, v, two, _); more))))

def records.one(+ids: List<&2, Nat>, +l: Nat, +two: Nat, +c: Bool, +cs: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), +uw: S.View.of(z, l, two, u), +m: Cc.Five(5n, l, two, c, cs, z), +hj: Gc.Le(List.length(&2, Nat, ids), 4n), h: S.Board.records(ids, v, two, U32.add(110, U32.mul(5, Me.Bit(c))))) -> S.Board.records(ids, u, two, U32.add(110, U32.mul(5, Me.Bit(c)))):
  +e = Bo.place.one(c)
  %Equal.sym(U32, U32.add(110, U32.mul(5, Me.Bit(c))), Gr.U(Bt.Place(c, 1n)), e) : S.Board.records(ids, u, two, _)
  records(ids, 0n, l, two, c, cs, z, v, u, sm, vw, uw, m, hj, (%e : S.Board.records(ids, v, two, _); h))

def board.of(+l: Nat, +two: Nat, +c: Bool, +e: U32, +ts: As.Tasks(), +cs: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), +uw: S.View.of(z, l, two, u), +m: Cc.Five(5n, l, two, c, cs, z), h: F.Board(two, c, e, ts, l, v)) -> F.Board(two, c, e, ts, l, u):
  match h:
    case Tuple{+w, Tuple{a, Inl{a1}}}:
      (w, (head(l, two, c, w, cs, z, v, u, sm, vw, uw, m, a), Inl{a1}))
    case Tuple{+w, Tuple{a, Inr{Tuple{a1, Tuple{+x, Tuple{a2, Tuple{Tuple{+a3, a4}, a5}}}}}}}:
      (w, (head(l, two, c, w, cs, z, v, u, sm, vw, uw, m, a), Inr{(a1, (x, (a2, ((a3, a4), records.one(S.Board.offers(x), l, two, c, cs, z, v, u, sm, vw, uw, m, Bo.ids.few(x, ts, l, a3), a5)))))}))

def board.seen(+l: Nat, +two: Nat, +c: Bool, +e: U32, +ts: As.Tasks(), +cs: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), +m: Cc.Five(5n, l, two, c, cs, z), h: F.Board(two, c, e, ts, l, v), x: Sigma<&2, &2, Mm.Buffers, u => S.View.of(z, l, two, u)>) -> N.Board.now(z, two, Me.Bit(c), e, ts, l):
  match x:
    case (+u, +uw):
      (u, (uw, board.of(l, two, c, e, ts, cs, z, v, u, sm, vw, uw, m, h)))

# LEMMA. The board of the lane stays
def board(+l: Nat, +two: Nat, +c: Bool, +e: U32, +ts: As.Tasks(), +cs: Mm.Buffers, +z: Mm.Buffers, +sm: Sw.Small(two), +sz: {W.Size(z, 0) == W.Size(cs, 0) : Maybe<&2, U32>}, +m: Cc.Five(5n, l, two, c, cs, z), h: N.Board.now(cs, two, Me.Bit(c), e, ts, l)) -> N.Board.now(z, two, Me.Bit(c), e, ts, l):
  match h:
    case (+v, (+vw, a)):
      board.seen(l, two, c, e, ts, cs, z, v, sm, vw, m, a, Sw.view.move(l, two, v, cs, z, sm, vw, sz))

# only its first word, whatever that is
def first.seen(+l: Nat, +two: Nat, +c: Bool, +x: U32, +cs: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), +m: Cc.Five(5n, l, two, c, cs, z), h: S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(c))), x), s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(z, l, two, u)>) -> N.Lane.link(z, two, l, U32.add(109, U32.mul(5, Me.Bit(c))), x):
  match s:
    case (+u, +uw):
      (u, (uw, head(l, two, c, x, cs, z, v, u, sm, vw, uw, m, h)))

def first(+l: Nat, +two: Nat, +c: Bool, +x: U32, +cs: Mm.Buffers, +z: Mm.Buffers, +sm: Sw.Small(two), +sz: {W.Size(z, 0) == W.Size(cs, 0) : Maybe<&2, U32>}, +m: Cc.Five(5n, l, two, c, cs, z), h: N.Lane.link(cs, two, l, U32.add(109, U32.mul(5, Me.Bit(c))), x)) -> N.Lane.link(z, two, l, U32.add(109, U32.mul(5, Me.Bit(c))), x):
  match h:
    case (+v, (+vw, a)):
      first.seen(l, two, c, x, cs, z, v, sm, vw, m, a, Sw.view.move(l, two, v, cs, z, sm, vw, sz))

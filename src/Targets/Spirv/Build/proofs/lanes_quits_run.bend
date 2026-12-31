# The save of a lane that has just failed at an offer
# ===================================================
#
# Fail is 1, the lane works for an offer, and the machine did not end wrong. Then the save takes the lane's place: it closes its own record and marks those of its offers (./lanes_saves_writes.bend), and it writes no word of the control.
# Here all that this asks comes from what the lane sees and from the notes of the state.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_fails.bend as F
import ./lanes_failed.bend as Fd
import ./lanes_gives_back.bend as B
import ./lanes_saves.bend as Sv
import ./lanes_saves_writes.bend as Sw2
import ./lanes_first_saves.bend as Fs
import ./lanes_quits_notes.bend as Qn

def Vs() -> Data:
  List<&2, U32>

def size(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, h: S.View.of(bs, l, two, v)) -> {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{s, _}}:
      s

def low(+two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}) -> Sv.Low.room(v):
  (Fs.low.in(two, v, 6n, 6, {==}, {==}, sm, s), (Fs.low.in(two, v, 7n, 7, {==}, {==}, sm, s), (Fs.low.in(two, v, 8n, 8, {==}, {==}, sm, s), (Fs.low.in(two, v, 9n, 9, {==}, {==}, sm, s), Fs.low.in(two, v, 10n, 10, {==}, {==}, sm, s)))))

def up(+two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}) -> Sv.Up.room(Fd.Rl(two), v):
  (Fs.up.in(two, v, 45n, 45, {==}, {==}, sm, s), (Fs.up.in(two, v, 20n, 20, {==}, {==}, sm, s), (Fs.up.in(two, v, 21n, 21, {==}, {==}, sm, s), (Fs.up.in(two, v, 22n, 22, {==}, {==}, sm, s), (Fs.up.in(two, v, 44n, 44, {==}, {==}, sm, s), Fs.up.in(two, v, 103n, G.At.ready(), {==}, {==}, sm, s))))))

def no(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the machine did not end wrong
def right(+me: U32, +aside: U32, +end: U32, +h: {U32.is_eq(end, 6) == False{} : Bool}) -> {B.Is.wrong(me, aside, end) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(end, 6), False{}, h) : {Bool.and(U32.is_ne(U32.or(me, aside), 0), _) == False{} : Bool}
  no(U32.is_ne(U32.or(me, aside), 0))

def gives(+me: U32, +aside: U32, +end: U32, +h: {U32.is_eq(end, 6) == False{} : Bool}, +nz: {U32.is_ne(U32.or(me, aside), 0) == True{} : Bool}) -> {U32.is_ne(F.Fails(B.Fail(B.Is.wrong(me, aside, end), 1), me, aside), 0) == True{} : Bool}:
  %Equal.sym(Bool, B.Is.wrong(me, aside, end), False{}, right(me, aside, end, h)) : {U32.is_ne(U32.and(B.Fail(_, 1), Me.Bit(U32.is_ne(U32.or(me, aside), 0))), 0) == True{} : Bool}
  %Equal.sym(Bool, U32.is_ne(U32.or(me, aside), 0), True{}, nz) : {U32.is_ne(U32.and(1, Me.Bit(_)), 0) == True{} : Bool}
  {==}

# LEMMA
def run(+vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: List<&2, S.Entry>, +k: Nat, +b: U32, +ready: U32, +me: U32, +aside: U32, +end: U32, +nz: {U32.is_ne(U32.or(me, aside), 0) == True{} : Bool}, +sm: Sw.Small(two), +rm: Le.Room(vs),
  +kn: F.Known(vs, Fd.Rl(two), b, Gr.U(k), ready, 1, me, aside), +vw: S.View.of(bs, l, two, v), +c0: S.Control.is(v, 0, end), +ne: {U32.is_eq(end, 6) == False{} : Bool}, +ow: S.Own.at(Some{S.Own{id, o, fs}}, v, two), +of: S.Offers.at(es, v, two, Gr.U(66n)), +le: Gc.Le(1n+List.length(&2, S.Entry, es), 8n), +lk: Gc.Le(k, 1n+List.length(&2, S.Entry, es)),
  has: Qn.Has(v, id, es, b)) -> Sw2.Ends(Sw2.Calm(two), L.Save.code(), vs, v, Le.Puts(F.Vars(), B.Vars(B.Is.wrong(me, aside, end), vs)), v, two, id, es, b):
  match has:
    case Tuple{r, Tuple{f, i}}:
      +s = size(bs, l, two, v, vw)
      Sw2.saves.law(True{})(vs)(bs)(v)(two)(l)(id)(o)(fs)(es)(k)(b)(ready)(1)(me)(aside)(end)(gives(me, aside, end, ne, nz))(sm)(rm)(kn)(vw)(c0)(ow)(of)(le)(lk)(r)(f)(i)(low(two, v, sm, s))(up(two, v, sm, s))(right(me, aside, end, ne))

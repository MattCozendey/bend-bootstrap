# What a turn of the lane leaves for the next start of a function
# ===============================================================
#
# For ./lanes_hops_walk.bend. The walk carries Inv: what every start of a function asks of the lane (Clean of ./lanes_hops_begin.bend), and Knows of ./lanes_hops_kept.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Su
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_ways.bend as Wy
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_follow_any.bend as Fa
import ./lanes_follow_keeps.bend as Kp
import ./lanes_follow_marks.bend as Fm
import ./lanes_follow_paged.bend as Pd
import ./lanes_solo_turn.bend as Sts
import ./lanes_hops_begin.bend as Hb
import ./lanes_hops_kept.bend as Hk

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The word 34 over a turn
# -----------------------

# the turn of the lane writes the word 34 only when the model has as many pages
def word(waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +bg: Lo.Big(m), +rv: {Me.Code.run(Ma.Turn(), 0, 0, 0, F.Full(us, most), v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>},
  +te: {F.Turn.touches(F.Full(us, most), v) == F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)) : T.Touches()}, may: Kp.May(waits, F.Full(us, most), F.Sees(us, m, r, most)), h: Hk.Late(waits, m, v)) -> Gc.Alt(F.Word.same(v, u, 34), Hk.Even(m, v)):
  match waits may h:
    case False{} s _:
      Inl{Kp.spare.of(F.Full(us, most), v, ws, u, rv, (%Equal.sym(T.Touches(), F.Turn.touches(F.Full(us, most), v), F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)), te) : Yes(Sp.Spares(_, 0, 34)); s))}
    case True{} _ Inl{e}:
      Inr{e}
    case True{} s Inr{e}:
      Inl{Kp.spare.of(F.Full(us, most), v, ws, u, rv, (%Equal.sym(T.Touches(), F.Turn.touches(F.Full(us, most), v), F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)), te) : Yes(Sp.Spares(_, 0, 34));
        Kp.untold(F.Full(us, most), F.Sees(us, m, r, most), Equal.trans(Mu(), Me.Read(F.Sees(us, m, r, most), 0, 38), Me.Read(m, 0, 38), Some{65536}, Fa.sees.word(F.Full(us, most), m, r, most, 38, bg, {==}, {==}), e), s)))}

def either(+m: Mm.Buffers, +v: Mm.Buffers, +m1: Mm.Buffers, +u: Mm.Buffers, +v0: S.Control.is(v, 0, 0), +e: F.Size.same(v, u, 1), +g: Hk.Grows(m, m1), +l: F.Pages.like(True{}, m1, u), a: Gc.Alt(F.Word.same(v, u, 34), Hk.Even(m, v)), h: Hk.Said(m, v)) -> Hk.Said(m1, u):
  match a:
    case Inl{w}:
      Hk.said.to(m, v, m1, u, v0, w, e, g, l, h)
    case Inr{w}:
      Hk.Is.even(m1, u, Hk.even.to(m, v, m1, u, e, g, l, w))

def turn(host: Bool, +waits: Bool, +two: Nat, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +m1: Mm.Buffers, +bg: Lo.Big(m), tv: N.Turned(two, F.Full(us, most), v, ws, u),
  +te: {F.Turn.touches(F.Full(us, most), v) == F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)) : T.Touches()}, +may: Kp.May(waits, F.Full(us, most), F.Sees(us, m, r, most)), g: Gc.Alt({host == False{} : Bool}, Hk.Grows(m, m1)), l: F.Pages.like(host, m1, u), h: Hk.Knows(host, waits, m, v)) -> Hk.Knows(host, False{}, m1, u):
  match host tv g l h:
    case False{} _ _ _ _:
      Unit{}
    case True{} _ Inl{e} _ _:
      K.ft(Hk.Knows(True{}, False{}, m1, u), e)
    case True{} Tuple{Tuple{+v0, _}, +rv} Inr{g0} l0 Tuple{s, t}:
      (either(m, v, m1, u, v0, Kp.run.size(F.Full(us, most), v, ws, u, rv, 1), g0, l0, word(waits, us, m, r, most, v, ws, u, bg, rv, te, may, t), s), Unit{})

# A turn with the cells
# ---------------------

# a turn at a mark touches no word j that a host writes or that says how many pages there are
def miss(z: Bool, c: Bool, +b: U32, +i: U32, +j: U32, +ez: {U32.is_eq(0, b) == z : Bool}, +ec: {U32.is_eq(j, i) == c : Bool}, +no: {(U32.is_le(16, j) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], j))) == False{} : Bool}, h: Yes(Mk.Touch.may(T.Touch{True{}, b, i}))) -> Yes(Bool.or(Bool.not(z), Bool.not(c))):
  match z c:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      K.ft(Yes(False{}), Equal.trans(Bool, True{}, Mk.Touch.may(T.Touch{True{}, 0, j}), False{}, Equal.sym(Bool, Mk.Touch.may(T.Touch{True{}, 0, j}), True{}, (%Equal.sym(U32, 0, b, Q.eq.of(0, b, ez)) : Yes(Mk.Touch.may(T.Touch{True{}, _, j})); %Equal.sym(U32, j, i, Q.eq.of(j, i, ec)) : Yes(Mk.Touch.may(T.Touch{True{}, b, _})); h)), no))

def touch.miss(t: T.Touch, +j: U32, +no: {(U32.is_le(16, j) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], j))) == False{} : Bool}, h: Yes(Mk.Touch.may(t))) -> Yes(Sp.Touch.spares(t, 0, j)):
  match t h:
    case T.Touch{False{}, _, _} _:
      {==}
    case T.Touch{True{}, +b, +i} h0:
      miss(U32.is_eq(0, b), U32.is_eq(j, i), b, i, j, {==}, {==}, no, h0)

def misses(ts: T.Touches(), +j: U32, +no: {(U32.is_le(16, j) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], j))) == False{} : Bool}, +h: Yes(Mk.Touches.may(ts))) -> Yes(Sp.Spares(ts, 0, j)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Sp.Touch.spares(t, 0, j), Sp.Spares(rest, 0, j), touch.miss(t, j, no, K.and.l(Mk.Touch.may(t), Mk.Touches.may(rest), h)), misses(rest, j, no, K.and.r(Mk.Touch.may(t), Mk.Touches.may(rest), h)))

def With(+us: Tr.Vs()) -> Tr.Vs():
  List.append(&2, U32, us, Mk.Owns(Mk.Two(us)))

def bulk.word(+us: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +j: U32, +no: {(U32.is_le(16, j) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], j))) == False{} : Bool}, +run: {Mk.Turn(us, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, +te: {F.Bulk.touches(With(us), v) == F.Bulk.touches(With(us), m) : T.Touches()}, +h: Yes(Mk.Touches.may(Mk.Turn.touches(us, m)))) -> F.Word.same(v, u, j):
  K.p2.fst({Me.Read(u, 0, j) == Me.Read(v, 0, j) : Mu()}, {W.Size(u, 0) == W.Size(v, 0) : Mu()}, Sp.code(G.Group.turn(), 0, 0, 0, With(us), v, Me.St{ws, u}, 0, j, run, misses(F.Bulk.touches(With(us), v), j, no, (%Equal.sym(T.Touches(), F.Bulk.touches(With(us), v), F.Bulk.touches(With(us), m), te) : Yes(Mk.Touches.may(_)); h))))

# the turn with the cells, the jump at the front of a block, and a dispatch that starts again: the word and the size stay
def stays(host: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +m1: Mm.Buffers, +u: Mm.Buffers, +v0: S.Control.is(v, 0, 0), +w: F.Word.same(v, u, 34), +e: F.Size.same(v, u, 1), g: Gc.Alt({host == False{} : Bool}, Hk.Grows(m, m1)), l: F.Pages.like(host, m1, u), h: Hk.Knows(host, waits, m, v)) -> Hk.Knows(host, False{}, m1, u):
  match host g l h:
    case False{} _ _ _:
      Unit{}
    case True{} Inl{e0} _ _:
      K.ft(Hk.Knows(True{}, False{}, m1, u), e0)
    case True{} Inr{g0} l0 Tuple{s, _}:
      (Hk.said.to(m, v, m1, u, v0, w, e, g0, l0, s), Unit{})

# The host
# --------

def asked(host: Bool, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +m1: Mm.Buffers, +u: Mm.Buffers, g: Gc.Alt({host == False{} : Bool}, Hk.Grows(m, m1)), l: F.Pages.like(host, m1, u), a: F.Answers(host, most, v, u), f: Gc.Alt({host == False{} : Bool}, Gc.Alt(Gc.And(S.Control.is(v, 3, 2), F.Untold(m1, 38)), Hk.Even(m1, u))), h: Hk.Knows(host, waits, m, v)) -> Hk.Knows(host, True{}, m1, u):
  match host g l a f h:
    case False{} _ _ _ _ _:
      Unit{}
    case True{} Inl{e} _ _ _ _:
      K.ft(Hk.Knows(True{}, True{}, m1, u), e)
    case True{} Inr{_} _ _ Inl{e} _:
      K.ft(Hk.Knows(True{}, True{}, m1, u), e)
    case True{} Inr{g0} l0 a0 Inr{f0} Tuple{s, _}:
      Hk.fed(most, m, v, m1, u, g0, l0, a0, s, f0)

def rest(host: Bool, +most: U32, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +v0: S.Control.is(v, 0, 0), l: F.Pages.like(host, m, u), a: F.Answers(host, most, v, u), h: Hk.Knows(host, False{}, m, v)) -> Hk.Knows(host, False{}, m, u):
  match host l a h:
    case False{} _ _ _:
      Unit{}
    case True{} +l0 a0 Tuple{s, _}:
      (Hk.answered(most, m, v, m, u, Inl{v0}, Hk.grows.refl(m, u, l0), l0, a0, s), Unit{})

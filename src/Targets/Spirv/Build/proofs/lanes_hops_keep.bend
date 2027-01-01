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
import ../../Model/shared/shared/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/group.bend as Sl
import ../../Link/proofs/lane_start.bend as Ln
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_first.bend as Fi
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

# What each start asks
# --------------------

def slice(+top: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: F.Size.same(v, u, 0), h: Ln.Slice(top, v)) -> Ln.Slice(top, u):
  (a, b) = h
  (Equal.trans(Mu(), W.Size(u, 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(Nat.double(top)))}, e, a), b)

def keep(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +e: F.Word.same(v, u, i), h: S.Control.is(v, i, x)) -> S.Control.is(u, i, x):
  Equal.trans(Mu(), Me.Read(u, 0, i), Me.Read(v, 0, i), Some{x}, e, h)

def clean(+host: Bool, +top: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e0: F.Size.same(v, u, 0), +e2: F.Size.same(v, u, 2), +w1: F.Word.same(v, u, 1), +w5: F.Word.same(v, u, 5), +p: F.Paged(host, Nat.double(top), u), h: Hb.Clean(host, top, v)) -> Hb.Clean(host, top, u):
  (s, ((a1, a5), (_, q))) = h
  (slice(top, v, u, e0, s), ((keep(v, u, 1, 0, w1, a1), keep(v, u, 5, 0, w5, a5)), (p, Pd.pages.on(v, u, e2, q))))

def paged.of(+host: Bool, +top: Nat, +v: Mm.Buffers, h: Hb.Clean(host, top, v)) -> F.Paged(host, Nat.double(top), v):
  (_, (_, (p, _))) = h
  p

def clean.turn(+host: Bool, +top: Nat, +vs: Tr.Vs(), +d: S.Cpu, +v: Mm.Buffers, +ws: Tr.Vs(), +d1: S.Cpu, +u: Mm.Buffers, +f: Tr.From(Nat.double(top), vs, d), +t: S.Vars.cpu(ws, d1), +tv: N.Turned(Nat.double(top), vs, v, ws, u), +two: U32, +l: Yes(Ls.Touches.may(two, F.Turn.touches(vs, v))), +h: Hb.Clean(host, top, v)) -> Hb.Clean(host, top, u):
  (_, +run) = tv
  +l1 = {Fi.loose(F.Turn.touches(vs, v), two, l) : Yes(Fi.Touches.may(two, F.Turn.touches(vs, v)))}
  clean(host, top, v, u, Kp.run.size(vs, v, ws, u, run, 0), Kp.run.size(vs, v, ws, u, run, 2), Sts.kept(two, vs, v, ws, u, run, l1, 1, {==}), Sts.kept(two, vs, v, ws, u, run, l1, 5, {==}),
    Pd.turn(host, Nat.double(top), d, v, d1, u, N.Turn.half(ws, u), paged.of(host, top, v, h), (vs, (ws, (f, (tv, (t, {==})))))), h)

def bulk.size(+us: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +b: U32, +run: {Mk.Turn(us, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}) -> F.Size.same(v, u, b):
  K.trans3(Mu(), W.Size(u, b), Tt.Tree.get(U32, Mz.Sizes(u), b), Tt.Tree.get(U32, Mz.Sizes(v), b), W.Size(v, b), Equal.sym(Mu(), Tt.Tree.get(U32, Mz.Sizes(u), b), W.Size(u, b), Mz.size.at(u, b)),
    Equal.cong(Tt.Tree<U32>, Mu(), y => Tt.Tree.get(U32, y, b), Mz.Sizes(u), Mz.Sizes(v), Th.sizes(G.Group.turn(), 0, 0, 0, With(us), v, Mz.Sizes(v), Me.St{ws, u}, run, {==})), Mz.size.at(v, b))

def clean.bulk(+host: Bool, +top: Nat, +us: Tr.Vs(), +m: Mm.Buffers, +ws: Tr.Vs(), +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +run: {Mk.Turn(us, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, +te: {F.Bulk.touches(With(us), v) == F.Bulk.touches(With(us), m) : T.Touches()}, +h: Yes(Mk.Touches.may(Mk.Turn.touches(us, m))), +s: Tr.Step(Tr.Act.bulk{d1, u}, Nat.double(top), d, v, d1, u, Nil{}), +g: Hb.Clean(host, top, v)) -> Hb.Clean(host, top, u):
  clean(host, top, v, u, bulk.size(us, v, ws, u, 0, run), bulk.size(us, v, ws, u, 2, run), bulk.word(us, m, v, ws, u, 1, {==}, run, te, h), bulk.word(us, m, v, ws, u, 5, {==}, run, te, h), Pd.bulk(host, Nat.double(top), d, v, d1, u, paged.of(host, top, v, g), s), g)

def arrays(host: Bool, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers, h: Hp.Ex(U32, q => F.Pages(v, 2, q)), a: F.Answers(host, most, v, w)) -> Hp.Ex(U32, q => F.Pages(w, 2, q)):
  match host h a:
    case True{} h0 Tuple{a1, Tuple{a2, _}}:
      Pd.arrays(most, v, w, h0, a1, a2)
    case False{} h0 Tuple{_, Tuple{_, Tuple{_, e}}}:
      Pd.pages.on(v, w, e, h0)

def clean.host(+most: U32, +top: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: N.Break.puts(v, w, Nat.double(top)), +p: F.Puts(Md.Has.host(most), most, v, w), +h: Hb.Clean(Md.Has.host(most), top, v)) -> Hb.Clean(Md.Has.host(most), top, w):
  (_, (_, e0)) = b
  (+a, (w1, w5)) = p
  (s, ((v1, _), (g, q))) = h
  (slice(top, v, w, e0, s), ((keep(v, w, 1, 0, w1, v1), w5), (Pd.host(Md.Has.host(most), most, Nat.double(top), v, w, g, b, a), arrays(Md.Has.host(most), most, v, w, q, a))))

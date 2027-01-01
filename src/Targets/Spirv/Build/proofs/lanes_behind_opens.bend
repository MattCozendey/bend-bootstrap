# The whole state is open again at the next call of a jump
# ========================================================
#
# LEMMA opens: Opens of ./lanes_lane_call.bend behind a jump that keeps the entries and writes no cell, from what the other files say of it

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_all.bend as Tl
import ./lanes_ground.bend as E
import ./lanes_rest.bend as Re
import ./lanes_rest_told.bend as Td
import ./lanes_next_call.bend as Nc
import ./lanes_helper_far.bend as Hf
import ./lanes_next_opens.bend as Nx
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Ln
import ./lanes_still_off.bend as So
import ./lanes_inside_rest.bend as Rs
import ./lanes_joins_step.bend as Js
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_parked.bend as Jp
import ./lanes_joins_opens_off.bend as Of
import ./lanes_joins_alike.bend as Ja
import ./lanes_joins_opens_on.bend as On
import ./lanes_apart.bend as Ap
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_joins_opens.bend as Jo
import ./lanes_behind_rest.bend as Br
import ./lanes_turns.bend as Tu
import ./lanes_room.bend as Ro

def Tasks() -> Data:
  List<&2, S.Task>

def Lanes() -> Data:
  List<&2, S.Lane>

# the cells at the next call: the result of `spaces` of ./lanes_behind_spaces.bend
def Cells(+g: N.Prog, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +l: Nat, +s: S.Space, +s2: S.Space, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +w: Mm.Buffers) -> Data:
  Gc.And(Ap.Of(ss, l, s), Gc.And(Js.Shift(g, q, l, ck, s, s2), Gc.And(S.Cells.fine(N.Prog.layout(g), Js.Now(m, shown, notes, ss, l, s2)), Re.Ends.right(l, g, Js.Now(m, shown, notes, ss, l, s2), w))))

def jump(+g: N.Prog, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +l: Nat, +s: S.Space, +s2: S.Space, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +u: Mm.Buffers, +w: Mm.Buffers, k: Jl.Stays(g, l, Nil{}, S.Cells{m, shown, notes, ss}, u, w), h: Cells(g, q, ck, l, s, s2, m, shown, notes, ss, w)) -> Of.Jump(g, q, Nil{}, l, ck, m, shown, notes, ss, s, s2, u, w):
  (of, r) = h
  ((k, of), r)

def room.of(+g: N.Prog, +r: U32, +wd: Nat, +l: Nat, +w0: Nat, +u: Mm.Buffers, h: Of.Bound(g, r, wd, l, w0, u)) -> Re.Room(N.Prog.two(g)):
  (_, (_, (_, (a, _)))) = h
  a

def close(+j: N.Far, +t: N.Turn, +l: Nat, +w0: Nat, +b: S.All, +w: Mm.Buffers, +cs: S.Cells, +z: Me.St, st: Lc.Starts(Some{j}, t, l, b, cs, w, z), h: Gc.And(L.Open.far(Some{j}, t, l, w0, b, w), Nx.Open.with(j, t, l, w0, b, w, cs))) -> Ln.Opens.at(j, t, l, w0, cs, b, w, z):
  (o, x) = h
  (o, (x, st))

# LEMMA
def opens(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +z: Me.St,
  +bd: Of.Bound(g, r, wd, l, w0, u), +wh: Hf.Whole(u), +lay: Gc.Layout.fine(N.Prog.layout(g)), +k: Jl.Stays(g, l, Nil{}, S.Cells{m, shown, notes, ss}, u, w), sp: Cells(g, q, ck, l, s, s2, m, shown, notes, ss, w), +li: Tu.Space.like(s, s2), z0: Ro.First.has(l, S.Control.is(u, 0, 0)), ct: N.Counted(u), +en: Ja.Live(e), nw: On.News(g, l, u, w),
  +sa: Lc.Start.now(g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, l, own, e, es), pl: Lc.Place(g, e, z), op: L.Open.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), u), h: Nx.Open.with(i, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), u, S.Cells{m, shown, notes, ss})) ->
  Ln.Opens.at(Nc.Far.next(l, i), N.Turn{g, q, s0, r, e0, wd}, l, w0, Js.Now(m, shown, notes, ss, l, s2), Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, z):
  +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
  +ds = {Js.Now(m, shown, notes, ss, l, s2) : S.Cells}
  close(Nc.Far.next(l, i), N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, ds, z, (xs, (ys, (own, (e, (es, ({==}, (pl, ((en, Lc.begun(l, i)), sa)))))))),
    Jo.opens(i, g, q, Nil{}, s0, r, e0, wd, l, w0, m, shown, notes, ss, s, s2, u, w, xs, ys, sd, ck, own, c, e, es, bd, wh, lay, Br.up(l, g, cs, u, w, room.of(g, r, wd, l, w0, u, bd), k), jump(g, q, ck, l, s, s2, m, shown, notes, ss, u, w, k, sp), Br.highs(l, g, cs, s, s2, u, w, li, k), en, nw, Br.zero(l, g, cs, u, w, room.of(g, r, wd, l, w0, u, bd), z0, ct, k),
      Lc.start(g, e0, S.Said.ids(sd), ds, w, l, own, e, es, sa), op, h))

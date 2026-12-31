# The task that a failing lane works on, in the open state
# =========================================================
#
# From the word 17 (./lanes_quits_busy.bend) and the open state: the task (LEMMA cut), and the room that the lane still has (LEMMA got, from Room.law of ./lanes_room.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_apart.bend as Ap
import ./lanes_room.bend as Ro2
import ./lanes_room_rest.bend as Rr2
import ./lanes_room_task.bend as Rt
import ./lanes_quits_state.bend as Q
import ./lanes_quits_task.bend as Qt
import ./lanes_quits_turn.bend as Qu

def Tasks() -> Data:
  List<&2, S.Task>

def Nats() -> Data:
  List<&2, Nat>

def Es() -> Data:
  List<&2, S.Entry>

def Cut(+ix: Rt.Far(), +g: N.Prog, +e: U32, +l: Nat, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +ts: Tasks()) -> Data:
  Hp.Ex(S.Task, t => Hp.Ex(Tasks(), xs => Hp.Ex(Tasks(), ys => Hp.Ex(S.Own, o => Hp.Ex(Ss.Call, c => Hp.Ex(Es(), es => Gc.And({ts == Q.Bef(t, xs, Rt.Work(o, l, c, es), ys) : Tasks()}, N.Task.goes.far(ix, g, e, said, cs, u, Rt.Work(o, l, c, es)))))))))

def cut.of(+ix: Rt.Far(), +g: N.Prog, +e: U32, +l: Nat, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +ts: Tasks(), xs: Tasks(), +ys: Tasks(), +o: S.Own, +c: Ss.Call, +es: Es(), ld: S.Tasks.lead(ts), +e0: {ts == List.append(&2, S.Task, xs, Con{Rt.Work(o, l, c, es), ys}) : Tasks()}, go: N.Task.goes.far(ix, g, e, said, cs, u, Rt.Work(o, l, c, es))) -> Cut(ix, g, e, l, said, cs, u, ts):
  match xs e0:
    case Nil{} +e1:
      Empty.absurd(Cut(ix, g, e, l, said, cs, u, ts), (%e1 : S.Tasks.lead(_); ld))
    case Con{+t, +xs2} +e1:
      (t, (xs2, (ys, (o, (c, (es, (e1, go)))))))

# LEMMA
def cut(+ix: Rt.Far(), +g: N.Prog, +e: U32, +l: Nat, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +ts: Tasks(), ld: S.Tasks.lead(ts), h: Rt.Hit(ix, g, e, l, said, cs, u, ts)) -> Cut(ix, g, e, l, said, cs, u, ts):
  match h:
    case Tuple{+xs, Tuple{+ys, Tuple{+o, Tuple{+c, Tuple{+es, Tuple{+e0, go}}}}}}:
      cut.of(ix, g, e, l, said, cs, u, ts, xs, ys, o, c, es, ld, e0, go)

def at(l: Nat, +ix: Rt.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hl: Gc.Le(1n+l, 64n), +sm: Sw.Small(N.Prog.two(g)), +v: Mm.Buffers, vw: S.View.of(u, l, N.Prog.two(g), v), wk: Rt.Works.word(l, N.Prog.two(g), u), ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e)),
  i: N.Root.idle(g, N.All.tasks(a), cs, u), h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, a, N.All.tasks(a), cs, u, p, k, c)) -> Rt.Hit(ix, g, e, l, S.Said.ids(N.All.said(a)), cs, u, N.All.tasks(a)):
  match l hl vw wk ep h:
    case 0n _ +vw0 +wk0 _ h0:
      Rt.root(ix, g, q, s, r, e, w, a, cs, u, p, k, c, v, vw0, sm, wk0, i, h0)
    case 1n+j +hl1 _ +wk1 +ep1 h1:
      Rt.on(ix, g, q, s, r, e, w, j, a, cs, u, p, k, c, hl1, sm, wk1, ep1, h1)

# LEMMA
def hit(+l: Nat, +ix: Rt.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +mo: U32, +p: U32, +k: U32, +c: U32, +hl: Gc.Le(1n+l, 64n), +sm: Sw.Small(N.Prog.two(g)), +v: Mm.Buffers, vw: S.View.of(u, l, N.Prog.two(g), v), wk: Rt.Works.word(l, N.Prog.two(g), u), ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e)),
  h: L.Body.far(ix, N.Turn{g, q, s, r, e, w}, l, a, cs, u, mo, p, k, c)) -> Rt.Hit(ix, g, e, l, S.Said.ids(N.All.said(a)), cs, u, N.All.tasks(a)):
  match h:
    case Tuple{o, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{i, _}}, _}}}}}:
      at(l, ix, g, q, s, r, e, w, a, cs, u, p, k, c, hl, sm, v, vw, wk, ep, i, o)

# LEMMA
def cut.on(+l: Nat, +ix: Rt.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +ts: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +mo: U32, +p: U32, +k: U32, +c: U32, +hl: Gc.Le(1n+l, 64n), +sm: Sw.Small(N.Prog.two(g)), +v: Mm.Buffers, vw: S.View.of(u, l, N.Prog.two(g), v), wk: Rt.Works.word(l, N.Prog.two(g), u), ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e)),
  on: S.All.once(S.All{ts, ss, ck}), h: L.Body.far(ix, N.Turn{g, q, s, r, e, w}, l, S.All{ts, ss, ck}, cs, u, mo, p, k, c)) -> Cut(ix, g, e, l, S.Said.ids(ss), cs, u, ts):
  match on:
    case Tuple{ld, _}:
      cut(ix, g, e, l, S.Said.ids(ss), cs, u, ts, ld, hit(l, ix, g, q, s, r, e, w, S.All{ts, ss, ck}, cs, u, mo, p, k, c, hl, sm, v, vw, wk, ep, h))

# The room
# --------

def Got(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +ep: U32) -> Data:
  Hp.Ex(Mm.Buffers, vu => Hp.Ex(S.Space, s => Hp.Ex(Nat, e => Hp.Ex(Nt.Wd, nx => Qu.Goes(g, l, N.Cells.lanes(cs), s, e, nx, vu, u, ep)))))

def put(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +ep: U32, +vu: Mm.Buffers, +s: S.Space, of: Ap.Of(N.Cells.lanes(cs), l, s), vw: S.View.of(u, l, N.Prog.two(g), vu), ec: S.Link.is(vu, N.Prog.two(g), G.At.echo(), 0), en: S.Link.is(vu, N.Prog.two(g), G.At.epoch(), ep), h: Ro2.Moved(g, l, s, vu)) -> Got(g, l, cs, u, ep):
  match h:
    case Tuple{+e, Tuple{+nx, Tuple{Tuple{a, b}, c}}}:
      (vu, (s, (e, (nx, ((of, (a, b)), (c, (vw, (ec, en))))))))

# LEMMA
def got(room: Ro2.Room.law(), +ix: Rt.Far(), +g: N.Prog, +q: Ss.Fix, +ep: U32, +l: Nat, +o: S.Own, +c: Ss.Call, +es: Es(), +said: Nats(), +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +mo: U32, st: Rr2.Has(g, q, a, cs, u, mo), h: N.Task.goes.far(ix, g, ep, said, cs, u, Rt.Work(o, l, c, es))) -> Got(g, l, cs, u, ep):
  match st h:
    case Tuple{fi, Tuple{re, Tuple{ord, Tuple{_, Tuple{_, Tuple{_, me}}}}}} Tuple{_, Tuple{+v, Tuple{+vw, Tuple{en, Tuple{Tuple{_, Tuple{+ec, _}}, Tuple{+s, Tuple{+of, go}}}}}}}:
      put(g, l, cs, u, ep, v, s, of, vw, ec, en, room(g)(q)(ix)(l)(o)(c)(es)(cs)(s)(u)(v)(mo)(N.All.check(a))(fi)(ord)(re)(me)(vw)(of)(Rt.far(ix, g, l, o, c, es, cs, s, v, go)))

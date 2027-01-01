# A lane that found no result, when the first lane began a new epoch
# ==================================================================
#
# ./lanes_waits_turn.bend for the state "off" (Mid.off.far of ./lanes_now.bend): there the state speaks of the other tasks only, and of the program alone. LEMMA begun: the offers that others take are given. LEMMA closes: the state is whole
# again, from Off.law of ./lanes_rest_off.bend and the lens of ./lanes_joins_off.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_counted.bend as C
import ./lanes_counted_proof.bend as Cp
import ./lanes_decide_counts.bend as Dc
import ./lanes_decide_rests.bend as Dr
import ./lanes_fewer_state.bend as Fs
import ./lanes_give.bend as Gv
import ./lanes_inside_off.bend as Io
import ./lanes_joins_off.bend as Jo
import ./lanes_lane.bend as La
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_reads.bend as Lr
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_off.bend as Of
import ./lanes_rest_off_but.bend as Bu
import ./lanes_rest_others.bend as Ro
import ./lanes_room_rest.bend as Rm
import ./lanes_room_state.bend as Rs
import ./lanes_rests_first.bend as F
import ./lanes_rests_slot.bend as Mw
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_waits_turn.bend as Tu

def Xs() -> Data:
  List<&2, U32>

def Saids() -> Data:
  List<&2, S.Said>

# The program stands as it did
# ----------------------------

def stop(t: S.Task, +l: Nat, +n: Nat) -> {S.Task.stop(t) == S.Task.stop(Gv.Task.give(l, n, t)) : S.Task}:
  match t:
    case S.Task{own, S.Hand.runs{+k}, p, +es}:
      {==}
    case S.Task{own, S.Hand.leaves{+k}, p, +es}:
      {==}
    case S.Task{own, S.Hand.parks{}, p, +es}:
      {==}
    case S.Task{own, S.Hand.left{}, p, +es}:
      {==}

def stood(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: U32, +e: U32, +k: Nat, +n: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, h: N.Root.stood.far(i, g, q, r, e, S.All{Con{t0, ts}, ss, ck}, cs, bs)) -> N.Root.stood.far(i, g, q, r, e, Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}), cs, bs):
  match ck h:
    case None{} Tuple{+b, Tuple{ap, Inl{Tuple{+c, Tuple{+x, y}}}}}:
      (b, (ap, Inl{(c, ((%stop(t0, 1n+k, n) : {S.All{[_], Nil{}, None{}} == N.Alone(c, None{}) : S.All}; x), y))}))
    case None{} Tuple{_, Tuple{_, Inr{Tuple{+d, Tuple{_, Tuple{e1, _}}}}}}:
      K.ft(N.Root.stood.far(i, g, q, r, e, Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, None{}}), cs, bs), Equal.cong(Maybe<&2, Ss.Call>, Bool, x => Maybe.is_none(&2, Ss.Call, x), None{}, Some{d}, e1))
    case Some{+c0} Tuple{+b, Tuple{ap, Inl{Tuple{+c, Tuple{+x, y}}}}}:
      (b, (ap, Inl{(c, ((%stop(t0, 1n+k, n) : {S.All{[_], Nil{}, Some{c0}} == N.Alone(c, Some{c0}) : S.All}; x), y))}))
    case Some{+c0} Tuple{+b, Tuple{ap, Inr{x}}}:
      (b, (ap, Inr{x}))

# The turn begins
# ---------------

# what stays of the first lane
def Root(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +m: U32, +c: U32) -> Data:
  Gc.And(Gc.And(Gc.And(N.Boards.known(Nat.sub(1n+k, 1n), u, N.Prog.two(g), r, e), N.Board.quiet(u, N.Prog.two(g), r, U32.inc(e), 0n)), N.Firsts(u, N.Prog.two(g), r, U32.inc(e), wd, 0, 0, 0, 0)), Gc.And(N.Old.pieces(u, N.Prog.two(g), N.Other(r), p, m, c, cs), Gc.And(N.Root.stood.far(i, g, q, r, e, a, cs, u),
    Gc.And(Gc.And(S.Link.is(u, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(u, N.Prog.two(g))), Gc.And(N.Banks.now(u, N.Prog.two(g), r, 1n+k, wd), Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end()))))))))

def Mid(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +m: U32, +c: U32) -> Data:
  Gc.And(N.Others.now(N.Turn{g, q, s, r, e, wd}, 1n+k, a, S.Tasks.rest(N.All.tasks(a)), cs, u, p, m, c), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, wd}, 1n+k, w0, N.All.tasks(a), u), N.Deal.now(N.Turn{g, q, s, r, e, wd}, 1n+k, w0, N.All.tasks(a), cs, u)), Root(i, g, q, s, r, e, wd, w0, k, a, cs, u, p, m, c)))

def has(+g: N.Prog, +t: N.Turn, +o: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, c1: Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), u, cs))), c2: Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cs))), on: S.All.once(a),
  rc: Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), u), N.Noted(N.Numbers(a), N.Cells.notes(cs))), Gc.And(N.Opens.now(N.Tasks.open(N.All.tasks(a)), t, o, List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), S.Said.ids(N.All.said(a))), u), Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Tasks.lefts(N.All.tasks(a)), u), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), t, o, S.Tasks.owns(N.All.tasks(a)), u))))) -> Io.Has(g, a, cs, u):
  match c1 c2 rc:
    case Tuple{f, Tuple{re, _}} Tuple{o, w} Tuple{Tuple{_, no}, _}:
      ((f, (re, (o, w))), (on, no))

def parts(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +n: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +m: U32, +c: U32, +l64: Gc.Le(2n+k, 64n),
  h: C.Now(None{}, g, q, s, r, e, wd, 2n+k, w0, Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}), C.Less(1n+k, ts), cs, u, p, m, c), x: Root(i, g, q, s, r, e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cs, u, p, m, c)) -> Gc.And(Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+k, w0, Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}), cs, u, p, m, c), Gc.And(Tu.One(g, q, s, r, e, wd, k, Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}), cs, u, p, m, c), Gc.And(S.All.once(Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck})), Io.Has(g, Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}), cs, u)))):
  match h x:
    case Tuple{Tuple{Tuple{+c1, Tuple{+c2, +on}}, Tuple{tk, Tuple{sa, Tuple{+rc, Tuple{ec, +la}}}}}, Tuple{rd, dl}} Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, x5}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +us = {N.All.tasks(Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck})) : Re.Tasks()}
      +ids = {S.Said.ids(ss) : List<&2, Nat>}
      (((c1, c2), (Dc.tasks(ts, None{}, t, 2n+k, 1n+k, n, ids, cs, u, tk), ((sa, rc), ((ec, Ro.forget(Nat.sub(N.Lanes.most(), 1n), 1n+k, t, g, e, 2n+k, us, ids, cs, u, p, m, c, la)), (((rd, (dl, x2)), (x1, (x4, x5))), stood(i, g, q, r, e, k, n, t0, ts, ss, ck, cs, u, x3)))))),
        (Lr.lane.at(Nat.sub(N.Lanes.most(), 1n), k, t, g, e, 2n+k, us, ids, cs, u, p, m, c, la, l64), (on, has(g, t, 2n+k, Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}), cs, u, c1, c2, on, rc))))

def Begun(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +n: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +m: U32, +c: U32) -> Data:
  Gc.And(Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+k, w0, Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}), cs, u, p, m, c), Gc.And(Tu.One(g, q, s, r, e, wd, k, Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}), cs, u, p, m, c), Gc.And(S.All.once(Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck})), Io.Has(g, Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}), cs, u))))

def cells(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +n: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +m: U32, +c: U32, h: Begun(i, g, q, s, r, e, wd, w0, k, n, t0, ts, ss, ck, cs, u, p, m, c)) -> Dr.Cells(g, cs, u):
  match h:
    case Tuple{Tuple{Tuple{Tuple{f, Tuple{re, _}}, x}, _}, _}:
      (f, (re, x))

# LEMMA. xs: the boards
def begun(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +m: U32, +c: U32, +xs: Xs(), +sz: Tu.Sizes(g, r, wd, k, u), +qu: C.Quits(u, N.Prog.two(g), 1n+k, r), +xb: C.Boards(xs, g, r, e, wd, w0, u), h: Mid(i, g, q, s, r, e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cs, u, p, m, c)) ->
  Begun(i, g, q, s, r, e, wd, w0, k, As.Gives(xs, 1n+k), t0, ts, ss, ck, cs, u, p, m, c):
  match h:
    case Tuple{ot, Tuple{Tuple{rd, dl}, x}}:
      parts(i, g, q, s, r, e, wd, w0, k, As.Gives(xs, 1n+k), t0, ts, ss, ck, cs, u, p, m, c, Tu.width(g, r, wd, k, u, sz), Cp.counted()(None{})(g)(q)(s)(r)(e)(wd)(1n+k)(w0)(S.All{Con{t0, ts}, ss, ck})(ts)(cs)(u)(p)(m)(c)(xs)(sz)(qu)(xb)((ot, (rd, dl))), x)

# The state is whole again
# ------------------------

def grew(+j: Nat, +g: N.Prog, +q: Ss.Fix, +cs: S.Cells) -> Bu.Grew(j, g, q, Nil{}, cs, cs):
  (Some{Ss.Call.done{Fl.Val.rfl{}}}, ((Ss.Call.done{Fl.Val.rfl{}}, {==}), (Rs.cover.app(Re.Own.spans(N.Cells.lanes(cs), 1n+j, N.Prog.layout(g)), Nil{}), (Rs.cover.app(Re.Own.room(N.Cells.lanes(cs), 1n+j, N.Prog.layout(g)), Nil{}), Unit{}))))

def off(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +b: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +m: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +wr: Dr.Wrote(g, 1n+k, Nil{}, cs, u, w), +on: S.All.once(b), ha: Io.Has(g, b, cs, u), h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+k, w0, b, cs, u, p, m, c)) -> Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+k, w0, b, cs, w, p, m, c):
  match ha:
    case Tuple{+ce, Tuple{_, +no}}:
      +ids = {Rm.ids(b, cs, no) : Al.Ids.noted(b, cs)}
      Of.off()(i)(g)(q)(s)(r)(e)(wd)(k)(Nil{})(Nil{})(Nil{})(cs)(cs)(u)(w)(b)(w0)(p)(m)(c)(hw)(h0)(hr)(Dr.step(g, 1n+k, Nil{}, cs, u, w, ce, wr))(Unit{})(Inl{({==}, ({==}, {==}))})((Unit{}, ((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{})))))(ids)(ids)(Dr.told(g, cs, w))(grew(k, g, q, cs))(Inl{{==}})(Inl{{==}})(on)(h)

def own.as(ts: Re.Tasks(), +l: Nat, +t: N.Turn, +said: Re.Nats(), +cs: S.Cells, +w: Mm.Buffers, h: Al.Tasks.own(None{}, ts, l, t, said, cs, w)) -> Fs.Tasks.own(ts, None{}, l, t, said, cs, w):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{_, _, _, _}, +rest} Tuple{x, y}:
      (x, own.as(rest, l, t, said, cs, w, y))

# LEMMA
def closes(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +n: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +m: U32, +c: U32, +l64: Gc.Le(2n+k, 64n), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ro: Re.Room(N.Prog.two(g)), +kp: F.Keep(g, k, cs, u, w), +mf: Re.Memory.fits(u),
  +mv: Mw.Moved(N.Prog.two(g), 1n+k, u, w), ow: Al.Tasks.own(None{}, Gv.Tasks.give(1n+k, n, ts), 1n+k, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, w), h: Begun(i, g, q, s, r, e, wd, w0, k, n, t0, ts, ss, ck, cs, u, p, m, c)) -> Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 1n+k, w0, Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}), w, cs):
  match h:
    case Tuple{+bo, Tuple{+la, Tuple{+on, +ha}}}:
      +b = {Gv.All.give(1n+k, n, S.All{Con{t0, ts}, ss, ck}) : S.All}
      +wr = {Tu.wrote(g, k, cs, u, w, l64, ro, kp, mf) : Dr.Wrote(g, 1n+k, Nil{}, cs, u, w)}
      Jo.close(i, g, q, s, r, e, wd, k, w0, Gv.Task.give(1n+k, n, t0), Gv.Tasks.give(1n+k, n, ts), Gv.Tasks.give(1n+k, n, ts), ss, ck, cs, w, p, m, c, Io.less(Gv.Task.give(1n+k, n, t0), Gv.Tasks.give(1n+k, n, ts), ss, ck, k, on), own.as(Gv.Tasks.give(1n+k, n, ts), 1n+k, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, w, ow),
        Mw.slot(g, q, s, r, e, wd, k, cs, u, w, hw, hr, Io.held.of(g, b, cs, u, ha), (kp, (ro, (Unit{}, Unit{}))), N.All.tasks(b), S.Said.ids(ss), p, m, c, mv, la), off(i, g, q, s, r, e, wd, w0, k, b, cs, u, w, p, m, c, hw, h0, hr, wr, on, ha, bo))

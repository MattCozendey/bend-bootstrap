# The state after a lane gave its work up, while the lanes work
# =============================================================
#
# LEMMA on: what ./lanes_decide_counts.bend gives when the dispatch begins, and the turn of the lane that gives its work up (./lanes_gives_ran.bend), give the open state after the turn. Its task is in no hand now (T.Tasks of ./lanes_turned.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ./lanes_decide_counts.bend as Dc
import ./lanes_fewer_state.bend as Fs
import ./lanes_flag_join.bend as Fj
import ./lanes_gives_pass.bend as Gp
import ./lanes_gives_save.bend as Gv
import ./lanes_gives_slot.bend as Gl
import ./lanes_gives_step.bend as St
import ./lanes_gives_two.bend as Gt
import ./lanes_lane.bend as La
import ./lanes_lane_call.bend as Lc
import ./lanes_reads.bend as Lr
import ./lanes_now.bend as N
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_root.bend as Ro
import ./lanes_room_gives.bend as Rg
import ./lanes_room_state.bend as Rs
import ./lanes_saved.bend as Sa
import ./lanes_state.bend as S
import ./lanes_turned.bend as T
import ./lanes_turned_state.bend as Ts

# What the turn wrote
# -------------------

# u: the memory before. ds: with the word of the record. w: after the turn
def Wrote(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.Le(2n+k, 64n), Gc.And(Re.Room(N.Prog.two(g)), Gc.And(Sv.Twin(u, bs), Gc.And(Gc.And(Gt.First(id, b, bs, ds), St.Rest(ds, w)), Gc.And(Sa.Keeps(Re.Zones(g, 1n+k, cl, Gt.Rc(id, b), [17], Nil{}), u, w), St.Has(g, cl, u, id, b, t))))))

def fine() -> Re.Links.fine([17]):
  (({==}, {==}), Unit{})

def step(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, h: Wrote(g, k, id, b, t, cl, u, bs, ds, w)) -> Re.Step(g, 1n+k, Gt.Rc(id, b), [17], Nil{}, cl, St.Told(id, b, cl), u, w):
  match h:
    case Tuple{+hl, Tuple{+ro, Tuple{+tw, Tuple{Tuple{+a, +r}, Tuple{+kp, +hs}}}}}:
      St.step(g, 1n+k, [17], id, b, t, cl, u, bs, ds, w, hl, K.le.add(1n, k), ro, fine(), tw, a, r, kp, hs)

def told(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, h: Wrote(g, k, id, b, t, cl, u, bs, ds, w)) -> Al.Told.new(g, Gt.Rc(id, b), cl, St.Told(id, b, cl), w):
  match h:
    case Tuple{+hl, Tuple{+ro, Tuple{+tw, Tuple{Tuple{+a, +r}, Tuple{+kp, +hs}}}}}:
      St.told(g, id, b, t, cl, u, bs, ds, w, tw, a, r, hs)

def set(+g: N.Prog, +r: U32, +wd: Nat, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), h: Wrote(g, k, id, b, t, cl, u, bs, ds, w)) -> Gl.Given(g, r, wd, k, id, b, t, cl, u, bs, ds, w):
  match h:
    case Tuple{+hl, Tuple{+ro, Tuple{+tw, Tuple{Tuple{+a, +x}, Tuple{+kp, +hs}}}}}:
      ((hw, hr), (ro, (tw, ((a, x), (hs, (kp, (ro, (fine(), ({==}, Unit{})))))))))

# The cells
# ---------

def notes(+id: Nat, +b: Bool, cl: S.Cells) -> {N.Cells.notes(cl) == N.Cells.notes(St.Told(id, b, cl)) : List<&2, Gc.Spot>}:
  match cl:
    case S.Cells{_, _, _, _}:
      {==}

def noted(xs: Re.Nats(), +id: Nat, +b: Bool, +cl: S.Cells, h: Rr.Noted(xs, cl)) -> Rr.Noted(xs, St.Told(id, b, cl)):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, r}:
      ((%notes(id, b, cl) : Gc.Spots.has(_, x, S.Record.words()); a), noted(rest, id, b, cl, r))

def ids(+a: S.All, +id: Nat, +b: Bool, +cl: S.Cells, h: Al.Ids.noted(a, cl)) -> Al.Ids.noted(a, St.Told(id, b, cl)):
  match h:
    case Tuple{x, Tuple{y, z}}:
      +ts = N.All.tasks(a)
      (noted(S.Said.ids(N.All.said(a)), id, b, cl, x), (noted(S.Tasks.wants(ts), id, b, cl, y), noted(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), id, b, cl, z)))

def spans(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, cl: S.Cells, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, h: Hp.Ex(Ss.Call, c => {ck == Some{c} : Maybe<&2, Ss.Call>})) -> Ro.Grows.lane(1n+k, g, q, Nil{}, cl, St.Told(id, b, cl), ck):
  match cl:
    case S.Cells{_, _, _, +ss}:
      (h, (Rs.cover.app(Re.Own.spans(ss, 1n+k, N.Prog.layout(g)), Nil{}), (Rs.cover.app(Re.Own.room(ss, 1n+k, N.Prog.layout(g)), Nil{}), Unit{})))

def pages(+g: N.Prog, +q: Ss.Fix, +id: Nat, +b: Bool, cl: S.Cells, +ck: Maybe<&2, Ss.Call>, h: Gc.And(N.Spaces.pages(N.Cells.lanes(cl), N.Prog.layout(g)), N.Root.limits(N.Cells.lanes(cl), N.Prog.layout(g), q, ck))) -> Gc.And(N.Spaces.pages(N.Cells.lanes(St.Told(id, b, cl)), N.Prog.layout(g)), N.Root.limits(N.Cells.lanes(St.Told(id, b, cl)), N.Prog.layout(g), q, ck)):
  match cl:
    case S.Cells{_, _, _, _}:
      h

# there is a record, so there is a checkpoint
def check(ck: Maybe<&2, Ss.Call>, +g: N.Prog, +q: Ss.Fix, cl: S.Cells, +u: Mm.Buffers, +m: U32, +id: Nat, +ns: Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), h: N.Check.now(g, q, cl, u, m, ck)) -> Hp.Ex(Ss.Call, c => {ck == Some{c} : Maybe<&2, Ss.Call>}):
  match ck cl ns h:
    case Some{+c} _ _ _:
      (c, {==})
    case None{} S.Cells{_, _, +notes, _} ns Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, +e}}, _}}}:
      Empty.absurd(Hp.Ex(Ss.Call, c => {None{} == Some{c} : Maybe<&2, Ss.Call>}), (%e : Gc.Spots.has(_, id, S.Record.words()); ns))

def grows(+g: N.Prog, +q: Ss.Fix, +k: Nat, +id: Nat, +b: Bool, +cl: S.Cells, +u: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>, +ns: Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), h: N.Memory.now(g, q, cl, u, m, ck)) -> Ro.Grows(1n+k, g, q, Nil{}, cl, St.Told(id, b, cl), ck):
  match h:
    case Tuple{+c, x}:
      Inr{(pages(g, q, id, b, cl, ck, x), spans(g, k, id, b, cl, ck, q, check(ck, g, q, cl, u, m, id, ns, c)))}

# The turn
# --------

def out(+ix: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +a: S.All, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +p: U32, +n: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +wr: Wrote(g, k, id, b, t, cl, u, bs, ds, w), +rr: Fj.Right(id, Gp.Later(b), 1n+k, a), +no: Al.Ids.noted(a, cl), +hs: St.Has(g, cl, u, id, b, t),
  +o: Dc.Out(ix, g, q, s, r, e, wd, w0, 1n+k, a, cl, u, G.Mode.many(), p, n, c), h: Dc.Out(ix, g, q, s, r, e, wd, w0, 1n+k, a, cl, u, G.Mode.many(), p, n, c)) -> Fs.But(ix, N.Turn{g, q, s, r, e, wd}, 1n+k, w0, a, St.Told(id, b, cl), w, G.Mode.many(), p, n, c):
  match hs h:
    case Tuple{Tuple{_, +re}, Tuple{_, Tuple{_, Tuple{+ns, _}}}} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+me, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{+cs, _}}}, _}, Tuple{+lm, Tuple{+pa, _}}}}}}}, _}:
      +cl2 = St.Told(id, b, cl)
      Rg.but(ix, g, q, s, r, e, wd, 1n+k, w0, a, cl2, w, G.Mode.many(), p, n, c,
        Fj.both(ix, g, 1n+k, id, Gp.Later(b), [17], Nil{}, cl, cl2, u, w, q, s, r, e, wd, w0, a, G.Mode.many(), p, n, c, step(g, k, id, b, t, cl, u, bs, ds, w, wr), ({==}, Unit{}), hw, h0, hr, Inr{Inr{lm}}, Inl{({==}, ({==}, {==}))}, rr, no, ids(a, id, b, cl, no), told(g, k, id, b, t, cl, u, bs, ds, w, wr),
          grows(g, q, k, id, b, cl, u, G.Mode.many(), N.All.check(a), ns, me), Inl{{==}}, Unit{}, K.p2.fst(Al.Body.but(ix, N.Turn{g, q, s, r, e, wd}, 1n+k, a, cl, u, G.Mode.many(), p, n, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, 1n+k, w0, a, cl, u, G.Mode.many(), p, n, c), o), K.p2.snd(Al.Body.but(ix, N.Turn{g, q, s, r, e, wd}, 1n+k, a, cl, u, G.Mode.many(), p, n, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, 1n+k, w0, a, cl, u, G.Mode.many(), p, n, c), o), (re, (pa, cs))))

# what is known of the lane, with the tasks ts
def Knows(+ix: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +id: Nat, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(T.Only(ts, 1n+k), Gc.And(Ts.Own(ts, ix, 1n+k, N.Turn{g, q, s, r, e, wd}, 2n+k, said, St.Told(id, b, cl), w), Gl.Ready(g, k, cl, v, S.Nats.has(S.Tasks.lanes(ts), 1n+k))))

# what it saw
def Saw(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +u: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(S.View.of(u, 1n+k, N.Prog.two(g), v), Hp.Ex(Mm.Buffers, v1 => Gc.And(Gl.Wrote(N.Prog.two(g), 1n+k, id, b, u, ds, v, v1), Gv.Freed(N.Prog.two(g), 1n+k, v1, w))))

def slot(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +n: U32, +c: U32, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +wr: Wrote(g, k, id, b, t, cl, u, bs, ds, w), +rd: Gl.Ready(g, k, cl, v, S.Nats.has(S.Tasks.lanes(ts), 1n+k)), sw: Saw(g, k, id, b, u, ds, v, w), +one: Lr.One(k, N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cl, u, p, n, c)) ->
  Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, T.Tasks(1n+k, ts), said, St.Told(id, b, cl), w, p, n, c, k):
  match sw:
    case Tuple{+vv, Tuple{+v1, Tuple{+x, +fr}}}:
      Gl.slot(g, q, s, r, e, wd, k, id, b, t, cl, u, bs, ds, w, ts, said, p, n, c, v, v1, set(g, r, wd, k, id, b, t, cl, u, bs, ds, w, hw, hr, wr), vv, x, rd, fr, one)

def has(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, h: Wrote(g, k, id, b, t, cl, u, bs, ds, w)) -> St.Has(g, cl, u, id, b, t):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}}:
      x

# LEMMA
def on(+ix: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +em: {m == G.Mode.many() : U32}, +wr: Wrote(g, k, id, b, t, cl, u, bs, ds, w), +rr: Fj.Right(id, Gp.Later(b), 1n+k, S.All{ts, ss, ck}), +no: Al.Ids.noted(S.All{ts, ss, ck}, cl), +on: S.All.once(S.All{ts, ss, ck}), +sw: Saw(g, k, id, b, u, ds, v, w),
  kn: Knows(ix, g, q, s, r, e, wd, k, ts, S.Said.ids(ss), id, b, cl, v, w), +one: Lr.One(k, N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, S.Said.ids(ss), cl, u, p, n, c), +o: Dc.Out(ix, g, q, s, r, e, wd, w0, 1n+k, S.All{ts, ss, ck}, cl, u, m, p, n, c)) -> Lc.On.with(ix, N.Turn{g, q, s, r, e, wd}, 1n+k, w0, S.All{T.Tasks(1n+k, ts), ss, ck}, w, St.Told(id, b, cl)):
  match kn:
    case Tuple{+ly, Tuple{+ow, +rd}}:
      +cl2 = St.Told(id, b, cl)
      +om = {(%em : Dc.Out(ix, g, q, s, r, e, wd, w0, 1n+k, S.All{ts, ss, ck}, cl, u, _, p, n, c); o) : Dc.Out(ix, g, q, s, r, e, wd, w0, 1n+k, S.All{ts, ss, ck}, cl, u, G.Mode.many(), p, n, c)}
      Ts.turned(ix, g, q, s, r, e, wd, k, w0, ts, ss, ck, cl2, w, p, n, c, on, ly, ow, slot(g, q, s, r, e, wd, k, id, b, t, cl, u, bs, ds, v, w, ts, S.Said.ids(ss), p, n, c, hw, hr, wr, rd, sw, one),
        out(ix, g, q, s, r, e, wd, w0, k, S.All{ts, ss, ck}, id, b, t, cl, u, bs, ds, w, p, n, c, hw, h0, hr, wr, rr, no, has(g, k, id, b, t, cl, u, bs, ds, w, wr), om, om))

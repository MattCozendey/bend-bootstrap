# The state after a lane gave its work up, while the lanes stop
# ============================================================
#
# LEMMA off: as on of ./lanes_gives_on.bend, when the lanes are to stop. t0: the task of the first lane.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ./lanes_apart.bend as Ap
import ./lanes_fewer_state.bend as Fs
import ./lanes_flag_join.bend as Fj
import ./lanes_flag_off.bend as Ff
import ./lanes_gives_on.bend as On
import ./lanes_gives_pass.bend as Gp
import ./lanes_gives_slot.bend as Gl
import ./lanes_gives_step.bend as St
import ./lanes_gives_two.bend as Gt
import ./lanes_lane.bend as La
import ./lanes_lane_call.bend as Lc
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_reads.bend as Lr
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_off_back.bend as Ba
import ./lanes_rest_off_but.bend as Bu
import ./lanes_rest_root.bend as Ro
import ./lanes_state.bend as S
import ./lanes_turned.bend as T
import ./lanes_turned_state.bend as Ts

# The first task is not in the hand of another lane
# -------------------------------------------------

def first(t0: S.Task, +xs: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +k: Nat, h: S.All.once(S.All{Con{t0, xs}, ss, ck})) -> {T.Task(1n+k, t0) == t0 : S.Task}:
  match t0 h:
    case S.Task{None{}, S.Hand.runs{_}, _, _} _:
      {==}
    case S.Task{None{}, S.Hand.parks{}, _, _} _:
      {==}
    case S.Task{None{}, S.Hand.leaves{+j}, +p, +es} Tuple{x, _}:
      Empty.absurd({T.Task(1n+k, S.Task{None{}, S.Hand.leaves{j}, p, es}) == S.Task{None{}, S.Hand.leaves{j}, p, es} : S.Task}, x)
    case S.Task{None{}, S.Hand.left{}, _, _} _:
      {==}
    case S.Task{Some{+o}, +hd, +p, +es} Tuple{x, _}:
      Empty.absurd({T.Task(1n+k, S.Task{Some{o}, hd, p, es}) == S.Task{Some{o}, hd, p, es} : S.Task}, x)

def busy(t0: S.Task, +xs: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +k: Nat, h: S.All.once(S.All{Con{t0, xs}, ss, ck})) -> {S.Nats.has(S.Tasks.lanes(xs), 1n+k) == S.Nats.has(S.Tasks.lanes(Con{t0, xs}), 1n+k) : Bool}:
  match t0 h:
    case S.Task{None{}, S.Hand.runs{+l}, _, _} Tuple{+x, _}:
      %Equal.sym(Nat, l, 0n, x) : {S.Nats.has(S.Tasks.lanes(xs), 1n+k) == Bool.or(Nat.is_eq(1n+k, _), S.Nats.has(S.Tasks.lanes(xs), 1n+k)) : Bool}
      {==}
    case S.Task{None{}, S.Hand.parks{}, _, _} _:
      {==}
    case S.Task{None{}, S.Hand.leaves{+j}, +p, +es} Tuple{x, _}:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(xs), 1n+k) == S.Nats.has(S.Tasks.lanes(Con{S.Task{None{}, S.Hand.leaves{j}, p, es}, xs}), 1n+k) : Bool}, x)
    case S.Task{None{}, S.Hand.left{}, _, _} _:
      {==}
    case S.Task{Some{+o}, +hd, +p, +es} Tuple{x, _}:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(xs), 1n+k) == S.Nats.has(S.Tasks.lanes(Con{S.Task{Some{o}, hd, p, es}, xs}), 1n+k) : Bool}, x)

# The cells
# ---------

def grew(+g: N.Prog, +q: Ss.Fix, +k: Nat, +id: Nat, +b: Bool, +cl: S.Cells) -> Bu.Grew(k, g, q, Nil{}, cl, St.Told(id, b, cl)):
  (Some{Ss.Call.done{Fl.Val.rfl{}}}, On.spans(g, k, id, b, cl, Some{Ss.Call.done{Fl.Val.rfl{}}}, q, (Ss.Call.done{Fl.Val.rfl{}}, {==})))

def cover(+g: N.Prog, +q: Ss.Fix, +k: Nat, +id: Nat, +b: Bool, +cl: S.Cells, h: Bu.Grew(k, g, q, Nil{}, cl, St.Told(id, b, cl))) -> P.Cover(Re.Own.spans(N.Cells.lanes(St.Told(id, b, cl)), 1n+k, N.Prog.layout(g)), Ap.app(Re.Own.spans(N.Cells.lanes(cl), 1n+k, N.Prog.layout(g)), Nil{})):
  match h:
    case Tuple{_, Tuple{_, Tuple{+c, _}}}:
      c

# The turn
# --------

def join(+ix: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +w: Mm.Buffers, +p: U32, +n: U32, +c: U32, x: Bu.Buts(q, s, r, e, wd, g, l, w0, a, cs, w, p, n, c), z: N.Root.stood.far(ix, g, q, r, e, a, cs, w)) -> Fs.But.off(ix, N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, w, p, n, c):
  match x:
    case Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, x5}}}}:
      (x1, (x2, (x3, (x4, (x5, z)))))

def out(+ix: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +a: S.All, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +p: U32, +n: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +wr: On.Wrote(g, k, id, b, t, cl, u, bs, ds, w), +rr: Fj.Right(id, Gp.Later(b), 1n+k, a), +no: Al.Ids.noted(a, cl), +on: S.All.once(a), hs: St.Has(g, cl, u, id, b, t),
  h: Fs.But.off(ix, N.Turn{g, q, s, r, e, wd}, 1n+k, w0, a, cl, u, p, n, c)) -> Fs.But.off(ix, N.Turn{g, q, s, r, e, wd}, 1n+k, w0, a, St.Told(id, b, cl), w, p, n, c):
  match hs h:
    case Tuple{Tuple{_, +re}, _} Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, z}}}}}:
      +cl2 = St.Told(id, b, cl)
      +st = {On.step(g, k, id, b, t, cl, u, bs, ds, w, wr) : Re.Step(g, 1n+k, Gt.Rc(id, b), [17], Nil{}, cl, St.Told(id, b, cl), u, w)}
      join(ix, g, q, s, r, e, wd, 1n+k, w0, a, cl2, w, p, n, c,
        Ff.buts(q, s, r, e, wd, g, k, id, Gp.Later(b), [17], Nil{}, cl, cl2, u, w, w0, a, p, n, c, hw, h0, hr, ((st, ({==}, Unit{})), (Inl{({==}, ({==}, {==}))}, (rr, ((no, On.ids(a, id, b, cl, no)), (On.told(g, k, id, b, t, cl, u, bs, ds, w, wr), ((grew(g, q, k, id, b, cl), Inl{{==}}), (Inl{{==}}, on))))))), (x1, (x2, (x3, (x4, x5))))),
        Ba.program(ix, g, 1n+k, Gt.Rc(id, b), [17], Nil{}, cl, cl2, u, w, q, r, e, a, hr, {==}, {==}, st, ({==}, Unit{}), cover(g, q, k, id, b, cl, grew(g, q, k, id, b, cl)), re, z))

# LEMMA
def off(+ix: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +t0: S.Task, +xs: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +n: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +wr: On.Wrote(g, k, id, b, t, cl, u, bs, ds, w), +rr: Fj.Right(id, Gp.Later(b), 1n+k, S.All{Con{t0, xs}, ss, ck}), +no: Al.Ids.noted(S.All{Con{t0, xs}, ss, ck}, cl), +on: S.All.once(S.All{Con{t0, xs}, ss, ck}), +sw: On.Saw(g, k, id, b, u, ds, v, w),
  kn: On.Knows(None{}, g, q, s, r, e, wd, k, xs, S.Said.ids(ss), id, b, cl, v, w), +one: Lr.One(k, N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, Con{t0, xs}, S.Said.ids(ss), cl, u, p, n, c), +o: Fs.But.off(ix, N.Turn{g, q, s, r, e, wd}, 1n+k, w0, S.All{Con{t0, xs}, ss, ck}, cl, u, p, n, c)) -> Lc.Off.with(ix, N.Turn{g, q, s, r, e, wd}, 1n+k, w0, S.All{T.Tasks(1n+k, Con{t0, xs}), ss, ck}, w, St.Told(id, b, cl)):
  match kn:
    case Tuple{+ly, Tuple{+ow, +rd}}:
      +cl2 = St.Told(id, b, cl)
      +rd2 = {(%busy(t0, xs, ss, ck, k, on) : Gl.Ready(g, k, cl, v, _); rd) : Gl.Ready(g, k, cl, v, S.Nats.has(S.Tasks.lanes(Con{t0, xs}), 1n+k))}
      Ts.turned.off(ix, g, q, s, r, e, wd, k, w0, t0, xs, ss, ck, cl2, w, p, n, c, on, first(t0, xs, ss, ck, k, on), ly, ow, On.slot(g, q, s, r, e, wd, k, id, b, t, cl, u, bs, ds, v, w, Con{t0, xs}, S.Said.ids(ss), p, n, c, hw, hr, wr, rd2, sw, one),
        out(ix, g, q, s, r, e, wd, w0, k, S.All{Con{t0, xs}, ss, ck}, id, b, t, cl, u, bs, ds, w, p, n, c, hw, h0, hr, wr, rr, no, on, On.has(g, k, id, b, t, cl, u, bs, ds, w, wr), o))

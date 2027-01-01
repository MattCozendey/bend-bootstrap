# The state "off" over a turn that stays in its call
# ==================================================
#
# The first lane has begun a new epoch in this dispatch, and the lane 1 + j still works in the old one. As ./lanes_joins_off.bend, but the tasks and the cells stay (./lanes_inside_lens.bend). t0 is the task of the program.
#
#   Still.law   PREMISE: Off.law of ./lanes_rest_off.bend for the same cells. Proven in ./lanes_inside_still.bend
#   off         LEMMA, from it

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_room_rest.bend as Rm
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_lane_call.bend as Lc
import ./lanes_joins_off.bend as Jo
import ./lanes_decide_rests.bend as Dr
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_lens.bend as Le
import ./lanes_inside_on.bend as On
import ./lanes_echo_half.bend as Eh

def Saids() -> Data:
  List<&2, S.Said>

def less(+t0: S.Task, +ts: Re.Tasks(), +sd: Saids(), +ck: Maybe<&2, Ss.Call>, +j: Nat, +on: S.All.once(S.All{Con{t0, ts}, sd, ck})) -> Jo.Less(t0, ts, ts, sd, ck, j):
  (({==}, {==}), ((Fw.self(S.Tasks.owns(Con{t0, ts})), (Fw.self(S.Tasks.wants(Con{t0, ts})), Fw.self(N.Tasks.open(Con{t0, ts})))), (Fw.self(N.Numbers(S.All{Con{t0, ts}, sd, ck})), ({==}, on))))

# LAW
def Still.law() -> Type:
  @+nr: Maybe<&2, N.Far> -> @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+j: Nat -> @+cs: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+a: S.All -> @+w0: Nat -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Gc.Le(wd, 64n) -> Gc.Le(w0, 64n) -> S.Yes(U32.is_lt(r, 2)) ->
    Re.Step(g, 1n+j, Nil{}, Nil{}, Nil{}, cs, cs, u, w) -> Al.Ids.noted(a, cs) -> S.All.once(a) -> Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, cs, u, p, k, c) -> Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, cs, w, p, k, c)

# what the state says of the cells
def Has(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.And(Dr.Cells(g, cs, u), Gc.And(S.All.once(a), N.Noted(N.Numbers(a), N.Cells.notes(cs))))

def held.of(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, h: Has(g, a, cs, u)) -> Eh.Held(g, u, cs):
  match h:
    case Tuple{c, _}:
      Dr.held(g, cs, u, c)

def has(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +cs: S.Cells, h: Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, a, u, cs)) -> Has(g, a, cs, u):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{f, Tuple{re, _}}, Tuple{Tuple{o, w}, on}}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, n}, _}, _}}}}, _}}}}:
      ((f, (re, (o, w))), (on, n))

# all that is not of the lane
def rest(rule: Still.law(), +nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +w0: Nat, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +wr: Le.Wrote(g, 1n+j, cs, u, w), f: Has(g, a, cs, u),
  h: Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, cs, u, p, k, c)) -> Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, cs, w, p, k, c):
  (ce, (on, no)) = f
  rule(nr)(g)(q)(s)(r)(e)(wd)(j)(cs)(u)(w)(a)(w0)(p)(k)(c)(hw)(h0)(hr)(Dr.step(g, 1n+j, Nil{}, cs, u, w, ce, On.dr(g, 1n+j, cs, u, w, wr)))(Rm.ids(a, cs, no))(on)(h)

def Asks(+g: N.Prog, +j: Nat, +ts: Re.Tasks(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Le.Wrote(g, 1n+j, cs, u, w), Gc.And(Is.Steady(1n+j, N.Prog.two(g), u, w), S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+j))))

def join(rule: Still.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +ts: Re.Tasks(), +sd: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +f: Asks(g, j, Con{t0, ts}, cs, u, w),
  ow: Fs.Tasks.own(ts, None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(sd), cs, w), +on: S.All.once(S.All{Con{t0, ts}, sd, ck}), +ha: Has(g, S.All{Con{t0, ts}, sd, ck}, cs, u), h: Jo.Parts(i, N.Turn{g, q, s, r, e, wd}, j, w0, S.All{Con{t0, ts}, sd, ck}, u, cs)) -> Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, w, cs):
  match f h:
    case Tuple{+wr, Tuple{+sy, +bu}} Tuple{+p, Tuple{+k, Tuple{+c, Tuple{b, la}}}}:
      +a = {S.All{Con{t0, ts}, sd, ck} : S.All}
      Jo.close(i, g, q, s, r, e, wd, j, w0, t0, ts, ts, sd, ck, cs, w, p, k, c, less(t0, ts, sd, ck, j, on), ow, Le.lane(g, j, cs, u, w, q, s, r, e, wd, hw, hr, held.of(g, S.All{Con{t0, ts}, sd, ck}, cs, u, ha), wr, sy, Con{t0, ts}, S.Said.ids(sd), p, k, c, bu, la), rest(rule, i, g, q, s, r, e, wd, j, a, cs, u, w, w0, p, k, c, hw, h0, hr, wr, ha, b))

def once(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, h: Has(g, a, cs, u)) -> S.All.once(a):
  (_, (o, _)) = h
  o

def near(+g: N.Prog, +j: Nat, +ts: Re.Tasks(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Asks(g, j, ts, cs, u, w)) -> Gc.Le(2n+j, 64n):
  (((a, _), _), _) = h
  a

# LEMMA
def off(rule: Still.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +ts: Re.Tasks(), +sd: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +f: Asks(g, j, Con{t0, ts}, cs, u, w),
  ow: Fs.Tasks.own(ts, None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(sd), cs, w), +h: Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, u, cs)) -> Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, w, cs):
  +a = {S.All{Con{t0, ts}, sd, ck} : S.All}
  +ha = {has(i, g, q, s, r, e, wd, 1n+j, w0, a, u, cs, h) : Has(g, a, cs, u)}
  join(rule, i, g, q, s, r, e, wd, j, w0, t0, ts, sd, ck, cs, u, w, hw, h0, hr, f, ow, once(g, a, cs, u, ha), ha, Jo.parts(i, g, q, s, r, e, wd, j, w0, a, u, cs, near(g, j, Con{t0, ts}, cs, u, w, f), h))

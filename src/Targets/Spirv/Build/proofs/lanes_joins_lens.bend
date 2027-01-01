# The slice of the lane behind a jump, and the state with the same entries
# ========================================================================
#
#   slot     LEMMA: the words of its slice that the state names, for the tasks of b: those of a without some numbers (Few). The jump writes no link that another lane reads (Stays of ./lanes_joins_lane.bend, with the places ps of the memory)
#   on       LEMMA: the lane goes on at the call e with the entries that it had, so the state holds, in each mode

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Lo
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_all.bend as Tl
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_whole.bend as Wh
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_next_call.bend as Nc
import ./lanes_lane_call.bend as Lc
import ./lanes_goes.bend as Go
import ./lanes_joins_step.bend as Js
import ./lanes_joins_far.bend as Jf
import ./lanes_joins_on.bend as Jo
import ./lanes_joins_own.bend as Jw
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_alike.bend as Ja
import ./lanes_reads.bend as Rd

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

def Lanes() -> Data:
  List<&2, S.Lane>

# The slice
# ---------

# In the mode of the first lane alone, the lane that saves must say that it has no entry yet (New.now)
def New.first(l: Nat, +w: Mm.Buffers, +two: Nat, +m: U32) -> Data:
  match l:
    case 0n:
      N.New.now(w, two, m)
    case 1n+_:
      Unit

def kept(+l: Nat, +i: Nat, +e: {l == 1n+i : Nat}, +s: S.Space, +s2: S.Space, sa: Go.Same(s, s2), h: Gc.Alt({l == 0n : Nat}, {N.Space.last(s2) == N.Space.last(s) : Nat})) -> Jl.Kept(s, s2):
  match h:
    case Inl{z}:
      K.ff(Jl.Kept(s, s2), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+i, 0n, Equal.trans(Nat, 1n+i, l, 0n, Equal.sym(Nat, l, 1n+i, e), z)))
    case Inr{a}:
      (sa, a)

# LEMMA
def slot(l: Nat, +nr: Maybe<&2, N.Far>, +g: N.Prog, +ps: H.Spots(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +b: S.All, +mo: U32, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +st: Jl.Stays(g, l, ps, S.Cells{m, shown, notes, ss}, u, w), +sa: {N.All.said(a) == N.All.said(b) : List<&2, S.Said>}, +f: Fw.Few(N.All.tasks(a), N.All.tasks(b)), +bu: S.Yes(S.Nats.has(S.Tasks.lanes(N.All.tasks(b)), l)), +of: Ap.Of(ss, l, s),
  +ke: Go.Same(s, s2), en: Gc.Alt({l == 0n : Nat}, {N.Space.last(s2) == N.Space.last(s) : Nat}), nw: New.first(l, w, N.Prog.two(g), mo), vw: Hp.Ex(Mm.Buffers, x => S.View.of(w, l, N.Prog.two(g), x)), h: L.Body.far(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, S.Cells{m, shown, notes, ss}, u, mo, p, k, c)) ->
    Al.Slot.own(l, N.Turn{g, q, s0, r, e0, wd}, g, e0, b, Js.Now(m, shown, notes, ss, l, s2), w, r, mo, p, k, c):
  match l st bu of en nw vw h:
    case 0n +st +bu +of _ nw _ Tuple{Tuple{Tuple{Tuple{+fn, Tuple{+rl, _}}, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{ec, _}}}}}, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, fi}}, _}}}}}:
      Jl.root(g, ps, S.Cells{m, shown, notes, ss}, Js.Now(m, shown, notes, ss, 0n, s2), u, w, q, s0, r, e0, wd, hw, hr, (rl, fn), ro, st, a, b, mo, p, k, c, nw, {==}, sa, f, bu, ec, fi)
    case 1n++i +st +bu +of en _ Tuple{+x, +y} Tuple{Tuple{Tuple{Tuple{+fn, Tuple{+rl, _}}, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, la}}}}}, _}:
      Jl.lane(g, ps, i, S.Cells{m, shown, notes, ss}, m, s, s2, u, w, q, s0, r, e0, wd, hl, hw, hr, (rl, fn), ro, st, a, b, mo, p, k, c, sa, f, bu, of, kept(1n+i, i, {==}, s, s2, ke, en), x, y,
        Rd.lane.at(Nat.sub(N.Lanes.most(), 1n), i, N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+i, N.All.tasks(a), S.Said.ids(N.All.said(a)), S.Cells{m, shown, notes, ss}, u, p, k, c, la, hl))

# The lane has a task
# -------------------

def or.right(b: Bool, +c: Bool, h: S.Yes(c)) -> S.Yes(Bool.or(b, c)):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def has(xs: Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: Tasks()) -> S.Yes(S.Nats.has(S.Tasks.lanes(Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys)), l)):
  match xs:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : S.Yes(Bool.or(_, S.Nats.has(S.Tasks.lanes(ys), l)))
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest}:
      or.right(Nat.is_eq(l, k), S.Nats.has(S.Tasks.lanes(Tl.Tasks.at(rest, Nc.Runs(l, own, e, es), ys)), l), has(rest, l, own, e, es, ys))
    case Con{S.Task{_, S.Hand.leaves{+k}, _, _}, +rest}:
      or.right(Nat.is_eq(l, k), S.Nats.has(S.Tasks.lanes(Tl.Tasks.at(rest, Nc.Runs(l, own, e, es), ys)), l), has(rest, l, own, e, es, ys))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      has(rest, l, own, e, es, ys)
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest}:
      has(rest, l, own, e, es, ys)

# the buffers that the lane saves show its slice, as its task is there
def view(+i: Maybe<&2, N.Far>, +g: N.Prog, +ep: U32, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, h: N.Task.goes.far(i, g, ep, said, cs, bs, Nc.Runs(l, own, e, es))) -> Hp.Ex(Mm.Buffers, x => S.View.of(bs, l, N.Prog.two(g), x)):
  (_, (+v, (vo, _))) = h
  (v, vo)

# The mode
# --------

def one(xs: Tasks(), +l: Nat, own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, es: List<&2, S.Entry>, ys: Tasks(), h: S.Tasks.are_one(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys))) -> S.Tasks.are_one(Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys)):
  match xs own es ys h:
    case Nil{} None{} Nil{} Nil{} _:
      Unit{}
    case Nil{} None{} Nil{} Con{_, _} h:
      h
    case Nil{} None{} Con{_, _} _ h:
      h
    case Nil{} Some{_} _ _ h:
      h
    case Con{S.Task{None{}, _, _, Nil{}}, Nil{}} _ _ _ h:
      h
    case Con{S.Task{None{}, _, _, Nil{}}, Con{_, _}} _ _ _ h:
      h
    case Con{S.Task{None{}, _, _, Con{_, _}}, _} _ _ _ h:
      h
    case Con{S.Task{Some{_}, _, _, _}, _} _ _ _ h:
      h

def one.mode(+xs: Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: Tasks(), +bs: Mm.Buffers, +two: Nat, +r: U32, +e0: U32, +o: Nat, +m: U32, h: N.Mode.now(bs, two, r, e0, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), o, m)) -> Gc.Alt({m == G.Mode.many() : U32}, S.Tasks.are_one(Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{Tuple{a, _}, _}}:
      Inr{one(xs, l, own, c, e, es, ys, a)}

def holds(l: Nat, +xs: Tasks(), +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: Tasks(), +m: U32, +bs: Mm.Buffers, +two: Nat, +e0: U32) -> Wh.Holds(l, Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys), m, bs, two, e0):
  match l:
    case 0n:
      Inr{Inr{({==}, has(xs, 0n, own, e, es, ys))}}
    case 1n++i:
      Inr{Inl{({==}, Inl{has(xs, 1n+i, own, e, es, ys)})}}

# The state
# ---------

# a and b say the same
def few.eq(+xs: Nats(), +ys: Nats(), +e: {xs == ys : Nats()}) -> Fw.Fewer(ys, xs):
  %e : Fw.Fewer(_, xs)
  Fw.self(xs)

def few(+a: S.All, +b: S.All, +l: Nat, h: Wh.Both(a, b, l)) -> Fw.Few(N.All.tasks(a), N.All.tasks(b)):
  match h:
    case Tuple{Tuple{_, Tuple{o, Tuple{n, w}}}, _}:
      (few.eq(S.Tasks.owns(N.All.tasks(a)), S.Tasks.owns(N.All.tasks(b)), o), (few.eq(S.Tasks.wants(N.All.tasks(a)), S.Tasks.wants(N.All.tasks(b)), w), few.eq(N.Tasks.open(N.All.tasks(a)), N.Tasks.open(N.All.tasks(b)), n)))

def mode(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +mo: U32, +p: U32, +k: U32, +c: U32, h: L.Body.far(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, cs, u, mo, p, k, c)) -> Gc.And(S.All.once(a), N.Mode.now(u, N.Prog.two(g), r, e0, N.All.tasks(a), l, mo)):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{_, on}}, _}, Tuple{_, Tuple{Tuple{mm, _}, _}}}:
      (on, mm)

# what the lane did, apart from its own task
def Slice(+g: N.Prog, +ps: H.Spots(), +l: Nat, +cs: S.Cells, +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Jl.Stays(g, l, ps, cs, u, w), Gc.And(Ap.Of(ss, l, s), Gc.And(Go.Same(s, s2), Gc.Alt({l == 0n : Nat}, {N.Space.last(s2) == N.Space.last(s) : Nat}))))

def on.of(+i: N.Far, +g: N.Prog, +ps: H.Spots(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c0: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +mo: U32, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), sl: Slice(g, ps, l, S.Cells{m, shown, notes, ss}, ss, s, s2, u, w), dm: N.Done.mode(Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys), mo), nw: New.first(l, w, N.Prog.two(g), mo),
  +ow: N.Task.goes.far(Some{Nc.Far.next(l, i)}, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, Nc.Runs(l, own, e, es)), pk: Jw.Parked(l, xs, Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, Nc.With(xs, Nc.Runs(l, own, c0, es), ys, sd, ck), S.Cells{m, shown, notes, ss}, u, mo, p, k, c), x: Gc.And(S.All.once(Nc.With(xs, Nc.Runs(l, own, c0, es), ys, sd, ck)), N.Mode.now(u, N.Prog.two(g), r, e0, Tl.Tasks.at(xs, Nc.Runs(l, own, c0, es), ys), l, mo)),
  h: Gc.And(Al.Body.but(Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, l, Nc.With(xs, Nc.Runs(l, own, c0, es), ys, sd, ck), Js.Now(m, shown, notes, ss, l, s2), w, mo, p, k, c), Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c0, es), ys, sd, ck), Js.Now(m, shown, notes, ss, l, s2), w, mo, p, k, c))) ->
    Lc.On.with(Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, l, s2)):
  match sl x:
    case Tuple{st, Tuple{of, Tuple{ke, en}}} Tuple{on, mm}:
      +t = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +a = {Nc.With(xs, Nc.Runs(l, own, c0, es), ys, sd, ck) : S.All}
      +b = {Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck) : S.All}
      +ds = {Js.Now(m, shown, notes, ss, l, s2) : S.Cells}
      +nx = {Some{Nc.Far.next(l, i)} : Maybe<&2, N.Far>}
      +y = {Wh.both(a, b, l, Ja.alike(xs, ys, sd, ck, l, own, c0, e, es)) : Wh.Both(a, b, l)}
      +o2 = {Ja.once(xs, ys, sd, ck, l, own, c0, e, es, on) : S.All.once(b)}
      Jo.same(nx, g, q, s0, r, e0, wd, l, ds, w, a, b, w0, mo, p, k, c, y, o2, dm, one.mode(xs, l, own, c0, e, es, ys, u, N.Prog.two(g), r, e0, l, mo, mm), holds(l, xs, own, e, es, ys, mo, w, N.Prog.two(g), e0),
        Jw.al(N.All.tasks(b), nx, l, t, S.Said.ids(sd), ds, w, Jw.own(xs, l, ys, sd, ck, own, e, es, nx, t, ds, w, o2, pk, Inl{ow})),
        slot(l, Some{i}, g, ps, q, s0, r, e0, wd, m, shown, notes, ss, s, s2, u, w, a, b, mo, p, k, c, hw, hr, hl, ro, st, {==}, few(a, b, l, y), has(xs, l, own, e, es, ys), of, ke, en, nw, view(nx, g, e0, S.Said.ids(sd), ds, w, l, own, e, es, ow), body), h)

# LEMMA
def on(+i: N.Far, +g: N.Prog, +ps: H.Spots(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c0: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +mo: U32, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), sl: Slice(g, ps, l, S.Cells{m, shown, notes, ss}, ss, s, s2, u, w), dm: N.Done.mode(Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys), mo), nw: New.first(l, w, N.Prog.two(g), mo),
  +ow: N.Task.goes.far(Some{Nc.Far.next(l, i)}, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, Nc.Runs(l, own, e, es)), pk: Jw.Parked(l, xs, Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, Nc.With(xs, Nc.Runs(l, own, c0, es), ys, sd, ck), S.Cells{m, shown, notes, ss}, u, mo, p, k, c),
  h: Gc.And(Al.Body.but(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, Nc.With(xs, Nc.Runs(l, own, c0, es), ys, sd, ck), Js.Now(m, shown, notes, ss, l, s2), w, mo, p, k, c), Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c0, es), ys, sd, ck), Js.Now(m, shown, notes, ss, l, s2), w, mo, p, k, c))) ->
    Lc.On.with(Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, l, s2)):
  (h1, h2) = h
  on.of(i, g, ps, q, s0, r, e0, wd, l, w0, m, shown, notes, ss, s, s2, u, w, xs, ys, sd, ck, own, c0, e, es, mo, p, k, c, hw, hr, hl, ro, sl, dm, nw, ow, pk, body, mode(Some{i}, g, q, s0, r, e0, wd, l, Nc.With(xs, Nc.Runs(l, own, c0, es), ys, sd, ck), S.Cells{m, shown, notes, ss}, u, mo, p, k, c, body),
    (Jf.buts(l, i, N.Turn{g, q, s0, r, e0, wd}, Nc.With(xs, Nc.Runs(l, own, c0, es), ys, sd, ck), Js.Now(m, shown, notes, ss, l, s2), w, mo, p, k, c, h1), h2))

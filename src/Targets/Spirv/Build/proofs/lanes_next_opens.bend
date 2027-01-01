# From the next call to the state behind a jump
# =============================================
#
# For each jump that ends a call, whatever kind it is. The machine is at the call e (Meets.law of ./lanes_meets.bend), and the owner of the kind says what the slice has now of the task (Words). Then the task is at the start of e, as
# Start.now of ./lanes_lane_call.bend says it, and with the part of the state that is of others the state is Opens.
#
#   Now           the cells after the jump: a memory, and the space s of the lane. A jump shows no cell and makes no note before Due.code
#   Words         what the slice has of the task at e. As N.Task.words, but what the watched words hold (S.Watched.at, as J.Tracks has it) is apart from which words they are (Points of ./lanes_next_watch.bend)
#   start         so Start.now
#   take          what the state says of the task that the lane has in its hand, for the cells cs of the state
#   opens         so Opens. PREMISES here: Others.now, the part of the others (./lanes_rest_all.bend), and that the state is one in which the lane has its task among those of the state (No.stop, No.off)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Link/proofs/rel.bend as Lr
import ./lanes_holds.bend as H
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_all.bend as Al
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ./lanes_owners.bend as Ow
import ./lanes_taken.bend as Ta
import ./lanes_far_any.bend as Fa
import ./lanes_tasks_entries.bend as E
import ./lanes_lane.bend as L
import ./lanes_next_call.bend as Nc
import ./lanes_helper_far.bend as Hf
import ./lanes_next_watch.bend as Nw
import ./lanes_lane_call.bend as Lc

# The cells
# ---------

def Now(l: Nat, cs: S.Cells, +m: H.Mem(), +s: S.Space) -> S.Cells:
  match cs:
    case S.Cells{_, shown, notes, ss}:
      S.Cells{m, shown, notes, P.Lanes.put(ss, l, s)}

def put.if(b: Bool, +l: Nat, +k: Nat, +s: S.Space, +s0: S.Space, +rest: List<&2, S.Lane>, +e: {Nat.is_eq(k, l) == b : Bool}, h: {S.Spaces.of(P.Lanes.put(rest, l, s), l) == Some{s} : Maybe<&2, S.Space>}, +r: {Nat.is_eq(l, l) == True{} : Bool}) ->
  {S.Spaces.of(Bool.pick(List<&2, S.Lane>, b, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s)}), l) == Some{s} : Maybe<&2, S.Space>}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, r) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(k, l), False{}, e) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s0}, S.Spaces.of(P.Lanes.put(rest, l, s), l)) == Some{s} : Maybe<&2, S.Space>}
      h

def put.of(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +r: {Nat.is_eq(l, l) == True{} : Bool}) -> {S.Spaces.of(P.Lanes.put(ss, l, s), l) == Some{s} : Maybe<&2, S.Space>}:
  match ss:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, r) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s}, None{}) == Some{s} : Maybe<&2, S.Space>}
      {==}
    case Con{S.Lane{+k, +s0}, +rest}:
      put.if(Nat.is_eq(k, l), l, k, s, s0, rest, {==}, put.of(rest, l, s, r), r)

def eq.refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      eq.refl(p)

def now.space(+l: Nat, cs: S.Cells, +m: H.Mem(), +s: S.Space) -> {S.Spaces.of(N.Cells.lanes(Now(l, cs, m, s)), l) == Some{s} : Maybe<&2, S.Space>}:
  match cs:
    case S.Cells{_, _, _, +ss}:
      put.of(ss, l, s, eq.refl(l))

# The task at the call
# --------------------

def Shown(cs: S.Cells) -> H.Spots():
  Se.Cells.shown(cs)

# the frames that the task watches at e
def Frames(+own: Maybe<&2, S.Own>, +e: Ss.Call, +fs: List<&2, S.Entry>, +xs: List<&2, S.Noted>) -> List<&2, S.Frames()>:
  S.Watched.own(own, S.Call.is_own(own, e), S.Watched.entries(fs, S.Watched.noted(xs)))

# k: the word of the frames of e. v: the slice as the lane saves it, ks: the shown cells
def Words(+own: Maybe<&2, S.Own>, +e: Ss.Call, +k: Nt.Wd, +fs: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +v: Mm.Buffers, +two: Nat, +m: H.Mem(), +ks: H.Spots(), +s: S.Space) -> Data:
  Gc.And(Gc.And(N.Entries.count(v, two, S.Own.count(own), fs), Gc.And(S.Link.is(v, two, 20, Gr.U(N.Task.count(own, fs, xs))), Gc.And(S.Own.at(own, v, two), S.Offers.at(fs, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))))),
    Gc.And(Gc.And(Gc.And(N.Join.now(v, two, e, S.Call.is_own(own, e), Frames(own, e, fs, xs)), N.Join.given(v, two, fs)), N.Room.now(m, s, N.Task.count(own, fs, xs))),
      Gc.And(S.Watched.at(Frames(own, e, fs, xs), m, S.Space.lay(s), ks, S.Space.watch(s, 0n)), Nw.Points(Frames(own, e, fs, xs), m, S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(e))))))

def task.words(+own: Maybe<&2, S.Own>, +e: Ss.Call, +k: Nt.Wd, +fs: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +v: Mm.Buffers, +two: Nat, +m: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: Words(own, e, k, fs, xs, v, two, m, ks, s)) ->
  N.Task.words(own, e, k, fs, xs, Nil{}, v, two, S.Cells{m, ks, ns, ss}, s):
  match h:
    case Tuple{Tuple{a, Tuple{b, Tuple{c, d}}}, Tuple{Tuple{j, r}, Tuple{w, p}}}:
      (a, ((%Equal.sym(Nat, Nat.add(N.Task.count(own, fs, xs), 0n), N.Task.count(own, fs, xs), K.add.zero(N.Task.count(own, fs, xs))) : S.Link.is(v, two, 20, Gr.U(_)); b), (c, (d, (j, (r,
        Nw.both(Frames(own, e, fs, xs), m, S.Space.lay(s), ks, S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(e)), w, p)))))))

# how the slice v that the lane saves is that of the machine x at e, which is u
def Saves(+l: Nat, +two: Nat, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(N.Calls.in(u, two), Gc.And(S.Cpu.stands(x, v), Nc.Seen(l, two, u, v)))

# bs: the buffers when the lane has saved. ep: the epoch, said: the offers with a value
def Slice(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +fs: List<&2, S.Entry>, +v: Mm.Buffers) -> Data:
  Gc.And(S.View.of(bs, l, N.Prog.two(g), v), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), ep), Gc.And(S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, N.Prog.two(g)), N.Ready.of(v, N.Prog.two(g), own, fs, said)))))

def calls.now(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +e: Ss.Call, +k: Nt.Wd, x: S.Cpu, +u: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +rs: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, e, k, x, u, S.Cells{m, ks, ns, ss}, s)) ->
  N.Call.at(n, ms, top, l, e, k, x, u, S.Cells{m, ks, ns, rs}, s):
  match x:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      h

def same.left(ps: H.Spots(), +qs: H.Spots(), +m: H.Mem(), +k: H.Mem(), h: N.Stay(List.append(&2, Gc.Spot, ps, qs), m, k)) -> Hp.Spots.same(ps, k, m):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, t}:
      (x, same.left(rest, qs, m, k, t))

# the memory m that the lane sees has the bottom and the shown cells as m1 has them
def same.shown(+m1: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), h: N.Stay(Se.Open(S.Cells{m1, ks, ns, ss}), m, m1)) -> Hp.Spots.same(Con{Se.Bottom(), ks}, m1, m):
  match h:
    case Tuple{a, b}:
      (a, same.left(ks, ns, m, m1, b))

# m1: the memory of the state. m: the memory that the lane sees
def at.start(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +fs: List<&2, S.Entry>, +xs: List<&2, S.Noted>, cs: S.Cells, +s: S.Space, +m1: H.Mem(), +m: H.Mem(), +k: Nt.Wd, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers,
  c: N.Prog.calls(g, l, e, k, x, u, S.Cells.with(cs, m), s), sv: Saves(l, N.Prog.two(g), x, u, v), cp: Se.Cap.now(l, s, v, N.Prog.two(g)), nf: N.Noted.fine(xs, e, N.Entries.deep(fs, S.Own.depth(own))), w: Words(own, e, k, fs, xs, v, N.Prog.two(g), m, Shown(cs), s), st: N.Stay(Se.Open(Now(l, cs, m1, s)), m, m1)) ->
    Nc.At.start(g, l, own, e, fs, xs, Now(l, cs, m1, s), s, m, Shown(Now(l, cs, m1, s)), k, x, u, v):
  match g cs cp:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} S.Cells{+m0, +ks, +ns, +ss} cp:
      +rs = P.Lanes.put(ss, l, s)
      (sv, (calls.now(n, ms, top, l, e, k, x, u, m, ks, ns, ss, rs, s, c), ((((Nil{}, {==}), same.shown(m1, ks, ns, rs, m, st)), cp), (nf, task.words(own, e, k, fs, xs, v, two, m, ks, ns, rs, s, w)))))

def stay.mem(+l: Nat, cs: S.Cells, +m1: H.Mem(), +s: S.Space, +m: H.Mem(), h: N.Stay(Se.Open(Now(l, cs, m1, s)), m, S.Cells.mem(Now(l, cs, m1, s)))) -> N.Stay(Se.Open(Now(l, cs, m1, s)), m, m1):
  match cs h:
    case S.Cells{_, _, _, _} h:
      h

# LEMMA. c: the machine is at e, as Meets.law gives it (At of ./lanes_meets.bend). m1: the memory of the state
def start(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +fs: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +s: S.Space, +m1: H.Mem(), +m: H.Mem(), +k: Nt.Wd, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers,
  re: S.Records.at(fs, Now(l, cs, m1, s)), +st: N.Stay(Se.Open(Now(l, cs, m1, s)), m, S.Cells.mem(Now(l, cs, m1, s))), sl: Slice(g, ep, said, bs, l, own, fs, v), c: N.Prog.calls(g, l, e, k, x, u, S.Cells.with(cs, m), s), sv: Saves(l, N.Prog.two(g), x, u, v), cp: Se.Cap.now(l, s, v, N.Prog.two(g)), nf: N.Noted.fine(xs, e, N.Entries.deep(fs, S.Own.depth(own))), w: Words(own, e, k, fs, xs, v, N.Prog.two(g), m, Shown(cs), s)) ->
    Lc.Start.now(g, ep, said, Now(l, cs, m1, s), bs, l, own, e, fs):
  match sl:
    case Tuple{a, Tuple{b, Tuple{c1, Tuple{d, f}}}}:
      (re, (v, (a, (b, ((c1, (d, f)), (s, (now.space(l, cs, m1, s), (m, (st, (xs, (k, (x, (u, at.start(g, l, own, e, fs, xs, cs, s, m1, m, k, x, u, v, c, sv, cp, nf, w, stay.mem(l, cs, m1, s, m, st)))))))))))))))

# The state before
# ----------------

# i: the number of the first lane
def Open.with(+i: N.Far, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +cs: S.Cells) -> Data:
  Gc.Alt(Lc.On.with(Some{i}, t, l, w0, a, u, cs), Lc.Off.with(Some{i}, t, l, w0, a, u, cs))

# what the state says of the task t2 that the lane has, for these cells
def Has(+t: N.Turn, +a: S.All, +u: Mm.Buffers, +cs: S.Cells, +t2: S.Task) -> Data:
  Gc.And(S.Cells.fine(N.Prog.layout(Nc.Prog.of(t)), cs), N.Task.goes(Nc.Prog.of(t), L.Turn.e(t), S.Said.ids(N.All.said(a)), cs, u, t2))

# a task that the lane has in its hand after its turn goes on
def goes.due(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +bs: Mm.Buffers, -X: Type, h: N.Task.due(N.Turn{g, q, s, r, e, w}, 1n+l, cs, bs, Nc.Runs(l, own, c, es))) -> X:
  match own h:
    case None{} h:
      Empty.absurd(X, h)
    case Some{S.Own{_, _, _}} Tuple{Tuple{Tuple{a, _}, _}, _}:
      E.no.longer(X, l, a)

def goes.now(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +said: List<&2, Nat>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +bs: Mm.Buffers, h: N.Task.now.far(i, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, bs, Nc.Runs(l, own, c, es))) ->
  N.Task.goes(g, e, said, cs, bs, Nc.Runs(l, own, c, es)):
  match h:
    case Inl{a}:
      Fa.task(i, g, e, said, cs, bs, l, own, c, es, a)
    case Inr{Inl{a}}:
      goes.due(g, q, s, r, e, w, own, l, c, es, cs, bs, N.Task.goes(g, e, said, cs, bs, Nc.Runs(l, own, c, es)), a)
    case Inr{Inr{Inl{a}}}:
      Empty.absurd(N.Task.goes(g, e, said, cs, bs, Nc.Runs(l, own, c, es)), Ta.leaves.none(own, l, S.Point.call{c}, es, g, r, e, said, cs, bs, a))
    case Inr{Inr{Inr{Inl{a}}}}:
      Empty.absurd(N.Task.goes(g, e, said, cs, bs, Nc.Runs(l, own, c, es)), Ta.leaves.none(own, l, S.Point.call{c}, es, g, N.Other(r), e, said, cs, bs, a))
    case Inr{Inr{Inr{Inr{Inl{(a, _)}}}}}:
      Empty.absurd(N.Task.goes(g, e, said, cs, bs, Nc.Runs(l, own, c, es)), Ta.left.none(own, l, S.Point.call{c}, es, r, cs, bs, a))
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(N.Task.goes(g, e, said, cs, bs, Nc.Runs(l, own, c, es)), Ta.parks.none(own, l, S.Point.call{c}, es, g, said, cs, bs, a))

def in.at(xs: List<&2, S.Task>, +u: S.Task, +ys: List<&2, S.Task>) -> Ow.Has(Al.Tasks.at(xs, u, ys), u):
  match xs:
    case Nil{}:
      Inl{{==}}
    case Con{_, +rest}:
      Inr{in.at(rest, u, ys)}

def now.at(+i: Maybe<&2, N.Far>, ts: List<&2, S.Task>, +u: S.Task, +t: N.Turn, +w: Nat, +vs: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, ih: Ow.Has(ts, u), h: N.Tasks.now.far(i, ts, t, w, vs, cs, bs)) -> N.Task.now.far(i, t, w, vs, cs, bs, u):
  match ts ih h:
    case Nil{} z _:
      Empty.absurd(N.Task.now.far(i, t, w, vs, cs, bs, u), z)
    case Con{+x, rest} Inl{+e} Tuple{a, _}:
      %e : N.Task.now.far(i, t, w, vs, cs, bs, _)
      a
    case Con{_, rest} Inr{z} Tuple{_, k}:
      now.at(i, rest, u, t, w, vs, cs, bs, z, k)

def take.others(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +us: List<&2, S.Task>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +cl: U32, ih: Ow.Has(us, Nc.Runs(l, own, c, es)),
  h: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 1n+l, a, us, cs, bs, p, k, cl)) -> Has(N.Turn{g, q, s, r, e, w}, a, bs, cs, Nc.Runs(l, own, c, es)):
  match h:
    case Tuple{Tuple{Tuple{f, _}, _}, Tuple{ts, _}}:
      (f, goes.now(i, g, q, s, r, e, w, S.Said.ids(N.All.said(a)), own, l, c, es, cs, bs, now.at(i, us, Nc.Runs(l, own, c, es), N.Turn{g, q, s, r, e, w}, 1n+l, S.Said.ids(N.All.said(a)), cs, bs, ih, ts)))

def take.on(+i: N.Far, t: N.Turn, +l: Nat, +w0: Nat, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +u: Mm.Buffers, +cs: S.Cells,
  h: Lc.On.with(Some{i}, t, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, ss, ck), u, cs)) -> Has(t, Nc.With(xs, Nc.Runs(l, own, c, es), ys, ss, ck), u, cs, Nc.Runs(l, own, c, es)):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+cl, Tuple{Tuple{o, _}, _}}}}}:
      take.others(Some{i}, g, q, s, r, e, w, Nc.With(xs, Nc.Runs(l, own, c, es), ys, ss, ck), Al.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), own, l, c, es, cs, u, p, k, cl, in.at(xs, Nc.Runs(l, own, c, es), ys), o)

# behind the epoch the task of the program is not among them
def take.off(+i: N.Far, t: N.Turn, +l: Nat, +w0: Nat, xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +u: Mm.Buffers, +cs: S.Cells,
  no: {xs == Nil{} : List<&2, S.Task>} -> Empty, h: Lc.Off.with(Some{i}, t, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, ss, ck), u, cs)) -> Has(t, Nc.With(xs, Nc.Runs(l, own, c, es), ys, ss, ck), u, cs, Nc.Runs(l, own, c, es)):
  match t xs h:
    case t0 Nil{} _:
      Empty.absurd(Has(t0, Nc.With(Nil{}, Nc.Runs(l, own, c, es), ys, ss, ck), u, cs, Nc.Runs(l, own, c, es)), no({==}))
    case N.Turn{+g, +q, +s, +r, +e, +w} Con{+x, +rest} Tuple{+p, Tuple{+k, Tuple{+cl, Tuple{o, _}}}}:
      take.others(None{}, g, q, s, r, e, w, Nc.With(Con{x, rest}, Nc.Runs(l, own, c, es), ys, ss, ck), Al.Tasks.at(rest, Nc.Runs(l, own, c, es), ys), own, l, c, es, cs, u, p, k, cl, in.at(rest, Nc.Runs(l, own, c, es), ys), o)

# The state behind the jump
# -------------------------

# the task of the lane is at the start of the call e in the buffers w, with the entries fs. z: the lane behind the operation. cs: the cells before
def Starts.at(+h: L.Here, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +own: Maybe<&2, S.Own>, +e: Ss.Call, +fs: List<&2, S.Entry>, +w: Mm.Buffers, +z: Me.St) -> Data:
  +g = Nc.Prog.of(L.Here.t(h))
  Hp.Ex(S.Cells, ds => Gc.And(Nc.Cells.next(L.Here.l(h), N.Prog.layout(g), cs, ds), Gc.And(Gc.And(Lc.Live(e), Lc.Place(g, e, z)), Lc.Start.now(g, ep, said, ds, w, L.Here.l(h), own, e, fs))))

# WHAT THE OWNER OF THE KIND SHOWS of its task, by start above. For the cells cs of the state there is a call e: Meets.law gives it for these cells, and other cells may give another one. es: the entries before the jump, fs: after it.
# The call e is what the program does (N.Means)
def Own.now(+h: L.Here, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +u: Mm.Buffers, +w: Mm.Buffers, +z: Me.St) -> Type:
  +g = Nc.Prog.of(L.Here.t(h))
  +ep = L.Turn.e(L.Here.t(h))
  +said = S.Said.ids(ss)
  @+cs: S.Cells -> S.Cells.fine(N.Prog.layout(g), cs) -> N.Task.goes(g, ep, said, cs, u, Nc.Runs(L.Here.l(h), own, c, es)) ->
    Sigma<&2, &1, Ss.Call, e => Sigma<&2, &1, List<&2, S.Entry>, fs => N.Means(L.Here.t(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, fs), ys, ss, ck)) & Starts.at(h, ep, said, cs, own, e, fs, w, z)>>

# THE PART OF THE OTHERS, a premise: a, b are the state before and after, which differ in the task of the lane only. The cells before are cs, and ds after: the state after is said for the very cells in which the owner has shown its task
def Others.at(+i: N.Far, +h: L.Here, +t2: S.Task, +a: S.All, +b: S.All, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  +t = L.Here.t(h)
  +l = L.Here.l(h)
  +w0 = L.Here.w0(h)
  @+cs: S.Cells -> @+ds: S.Cells -> Nc.Cells.next(l, N.Prog.layout(Nc.Prog.of(t)), cs, ds) -> (Hf.Held(N.Prog.layout(Nc.Prog.of(t)), w, ds) -> N.Task.goes(Nc.Prog.of(t), L.Turn.e(t), S.Said.ids(N.All.said(b)), ds, w, t2)) -> L.Open.far(Some{i}, t, l, w0, a, u) -> Open.with(i, t, l, w0, a, u, cs) -> Gc.And(L.Open.far(Some{Nc.Far.next(l, i)}, t, l, w0, b, w), Open.with(Nc.Far.next(l, i), t, l, w0, b, w, ds))

def Others.now(+i: N.Far, +h: L.Here, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  @+e: Ss.Call -> @+fs: List<&2, S.Entry> -> Others.at(i, h, Nc.Runs(L.Here.l(h), own, e, fs), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, fs), ys, ss, ck), u, w)

# PREMISES: the program is not stopped, and the lane that speaks here is not the first one behind the epoch, whose task the state says in another way (L.Root.new). xs: the tasks before that of the lane
def No.stop(+i: N.Far, +h: L.Here, +a: S.All, +u: Mm.Buffers) -> Type:
  L.Open.stop.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u) -> Empty

def No.off(+i: N.Far, +h: L.Here, +xs: List<&2, S.Task>, +a: S.All, +u: Mm.Buffers) -> Type:
  L.Open.off.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u) -> {xs == Nil{} : List<&2, S.Task>} -> Empty

# the state behind the jump, at some call e
def Behind(+i: N.Far, +h: L.Here, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +w: Mm.Buffers, +z: Me.St) -> Type:
  Sigma<&2, &1, Ss.Call, e => Sigma<&2, &1, List<&2, S.Entry>, fs => N.Means(L.Here.t(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, fs), ys, ss, ck)) & Lc.Opens(Some{Nc.Far.next(L.Here.l(h), i)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, fs), ys, ss, ck), w, z)>>

# LAW
def Opens.law() -> Type:
  @+i: N.Far -> @+h: L.Here -> @+z: Me.St -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+xs: List<&2, S.Task> -> @+ys: List<&2, S.Task> -> @+ss: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: List<&2, S.Entry> ->
    Own.now(h, xs, ys, ss, ck, own, c, es, u, w, z) -> Others.now(i, h, xs, ys, ss, ck, own, c, es, u, w) -> No.stop(i, h, Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u) -> No.off(i, h, xs, Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u) -> L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u) -> Behind(i, h, xs, ys, ss, ck, own, w, z)

def starts(+i: N.Far, t: N.Turn, +l: Nat, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +e: Ss.Call, +fs: List<&2, S.Entry>, +ds: S.Cells, +w: Mm.Buffers, +z: Me.St, a: Gc.And(Lc.Live(e), Lc.Place(Nc.Prog.of(t), e, z)),
  b: Lc.Start.now(Nc.Prog.of(t), L.Turn.e(t), S.Said.ids(ss), ds, w, l, own, e, fs)) -> Lc.Starts(Some{Nc.Far.next(l, i)}, t, l, Nc.With(xs, Nc.Runs(l, own, e, fs), ys, ss, ck), ds, w, z):
  match t a:
    case N.Turn{+g, +q, +s, +r, +ep, +wd} Tuple{li, pl}:
      (xs, (ys, (own, (e, (fs, ({==}, (pl, ((li, Lc.begun(l, i)), b))))))))

def close.with(+i: N.Far, +h: L.Here, +z: Me.St, +w: Mm.Buffers, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +e: Ss.Call, +fs: List<&2, S.Entry>, +ds: S.Cells, pl: Gc.And(Lc.Live(e), Lc.Place(Nc.Prog.of(L.Here.t(h)), e, z)),
  st: Lc.Start.now(Nc.Prog.of(L.Here.t(h)), L.Turn.e(L.Here.t(h)), S.Said.ids(ss), ds, w, L.Here.l(h), own, e, fs), k: Gc.And(L.Open.far(Some{Nc.Far.next(L.Here.l(h), i)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, fs), ys, ss, ck), w), Open.with(Nc.Far.next(L.Here.l(h), i), L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, fs), ys, ss, ck), w, ds))) -> Lc.Opens(Some{Nc.Far.next(L.Here.l(h), i)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, fs), ys, ss, ck), w, z):
  (a, b) = k
  (a, (ds, (b, starts(i, L.Here.t(h), L.Here.l(h), xs, ys, ss, ck, own, e, fs, ds, w, z, pl, st))))

def close(+i: N.Far, +h: L.Here, +z: Me.St, +u: Mm.Buffers, +w: Mm.Buffers, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +e: Ss.Call, +fs: List<&2, S.Entry>, +cs: S.Cells, ot: Others.at(i, h, Nc.Runs(L.Here.l(h), own, e, fs), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, fs), ys, ss, ck), u, w), op: L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u), o: Open.with(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u, cs), k: Starts.at(h, L.Turn.e(L.Here.t(h)), S.Said.ids(ss), cs, own, e, fs, w, z)) -> Lc.Opens(Some{Nc.Far.next(L.Here.l(h), i)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, fs), ys, ss, ck), w, z):
  (+ds, (+nx, (+pl, +st))) = k
  +g = Nc.Prog.of(L.Here.t(h))
  close.with(i, h, z, w, xs, ys, ss, ck, own, e, fs, ds, pl, st, ot(cs)(ds)(nx)(re => Nc.goes(g, L.Turn.e(L.Here.t(h)), S.Said.ids(ss), ds, w, L.Here.l(h), own, e, fs, re, Lc.start(g, L.Turn.e(L.Here.t(h)), S.Said.ids(ss), ds, w, L.Here.l(h), own, e, fs, st)))(op)(o))

def found(+i: N.Far, +h: L.Here, +z: Me.St, +u: Mm.Buffers, +w: Mm.Buffers, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, ot: Others.now(i, h, xs, ys, ss, ck, own, c, es, u, w), op: L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u), o: Open.with(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u, cs),
  k: Sigma<&2, &1, Ss.Call, e => Sigma<&2, &1, List<&2, S.Entry>, fs => N.Means(L.Here.t(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, fs), ys, ss, ck)) & Starts.at(h, L.Turn.e(L.Here.t(h)), S.Said.ids(ss), cs, own, e, fs, w, z)>>) -> Behind(i, h, xs, ys, ss, ck, own, w, z):
  (+e, (+fs, (me, st))) = k
  (e, (fs, (me, close(i, h, z, u, w, xs, ys, ss, ck, own, c, es, e, fs, cs, ot(e)(fs), op, o, st))))

def with(+i: N.Far, +h: L.Here, +z: Me.St, +u: Mm.Buffers, +w: Mm.Buffers, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, ow: Own.now(h, xs, ys, ss, ck, own, c, es, u, w, z), ot: Others.now(i, h, xs, ys, ss, ck, own, c, es, u, w), op: L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u), o: Open.with(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u, cs), k: Has(L.Here.t(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u, cs, Nc.Runs(L.Here.l(h), own, c, es))) -> Behind(i, h, xs, ys, ss, ck, own, w, z):
  (f, a) = k
  found(i, h, z, u, w, xs, ys, ss, ck, own, c, es, cs, ot, op, o, ow(cs)(f)(a))

# the cells of the state
def on.cells(+i: N.Far, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, h: L.Open.on.far(Some{i}, t, l, w0, a, u)) -> Hp.Ex(S.Cells, cs => Lc.On.with(Some{i}, t, l, w0, a, u, cs)):
  match t h:
    case N.Turn{_, _, _, _, _, _} h:
      h

def off.cells(+i: N.Far, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, h: L.Open.off.far(Some{i}, t, l, w0, a, u)) -> Hp.Ex(S.Cells, cs => Lc.Off.with(Some{i}, t, l, w0, a, u, cs)):
  match t h:
    case N.Turn{_, _, _, _, _, _} h:
      h

def of.on(+i: N.Far, +h: L.Here, +z: Me.St, +u: Mm.Buffers, +w: Mm.Buffers, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, ow: Own.now(h, xs, ys, ss, ck, own, c, es, u, w, z), ot: Others.now(i, h, xs, ys, ss, ck, own, c, es, u, w), op: L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u), k: Hp.Ex(S.Cells, cs => Lc.On.with(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u, cs))) -> Behind(i, h, xs, ys, ss, ck, own, w, z):
  (+cs, +o) = k
  with(i, h, z, u, w, xs, ys, ss, ck, own, c, es, cs, ow, ot, op, Inl{o}, take.on(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), xs, ys, ss, ck, own, c, es, u, cs, o))

def of.off(+i: N.Far, +h: L.Here, +z: Me.St, +u: Mm.Buffers, +w: Mm.Buffers, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, ow: Own.now(h, xs, ys, ss, ck, own, c, es, u, w, z), ot: Others.now(i, h, xs, ys, ss, ck, own, c, es, u, w), no: {xs == Nil{} : List<&2, S.Task>} -> Empty, op: L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u), k: Hp.Ex(S.Cells, cs => Lc.Off.with(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u, cs))) -> Behind(i, h, xs, ys, ss, ck, own, w, z):
  (+cs, +o) = k
  with(i, h, z, u, w, xs, ys, ss, ck, own, c, es, cs, ow, ot, op, Inr{o}, take.off(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), xs, ys, ss, ck, own, c, es, u, cs, no, o))

def of.all(+i: N.Far, +h: L.Here, +z: Me.St, +u: Mm.Buffers, +w: Mm.Buffers, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, ow: Own.now(h, xs, ys, ss, ck, own, c, es, u, w, z), ot: Others.now(i, h, xs, ys, ss, ck, own, c, es, u, w), ns: No.stop(i, h, Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u), nf: No.off(i, h, xs, Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u), op: L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u), +k: L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u)) -> Behind(i, h, xs, ys, ss, ck, own, w, z):
  match k:
    case Tuple{Tuple{Inl{+a}, _}, _}:
      of.on(i, h, z, u, w, xs, ys, ss, ck, own, c, es, ow, ot, op, on.cells(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u, a))
    case Tuple{Tuple{Inr{Inl{+a}}, _}, _}:
      of.off(i, h, z, u, w, xs, ys, ss, ck, own, c, es, ow, ot, nf(a), op, off.cells(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, ss, ck), u, a))
    case Tuple{Tuple{Inr{Inr{+a}}, _}, _}:
      Empty.absurd(Behind(i, h, xs, ys, ss, ck, own, w, z), ns(a))

# LAW Opens.law
def opens() -> Opens.law():
  +i => +h => +z => +u => +w => +xs => +ys => +ss => +ck => +own => +c => +es => ow => ot => ns => nf => +op => of.all(i, h, z, u, w, xs, ys, ss, ck, own, c, es, ow, ot, ns, nf, op, op)

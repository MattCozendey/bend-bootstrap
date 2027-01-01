# The tasks in the hand of a lane that wrote full or short
# =======================================================
#
# Between the memories u and w the slice of the lane l changed in the words full and short only (Moved; Sim of ./lanes_told_sim.bend). LEMMAS own and rest: then the tasks that l has in its hand are still as the state says, with the same
# number of the first lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc0
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Lo
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_kept_back.bend as Kb
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_all.bend as Tl
import ./lanes_rest_all.bend as Al
import ./lanes_next_call.bend as Nc
import ./lanes_still_state.bend as Sa
import ./lanes_fewer_state.bend as Fs
import ./lanes_joins_own.bend as Jw
import ./lanes_joins_off.bend as Jo
import ./lanes_joins_parked.bend as Pd
import ./lanes_inside_own.bend as Io
import ./lanes_inside_most.bend as Mo
import ./lanes_told_sim.bend as R
import ./lanes_goes_runs.bend as Gs

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

def Far() -> Data:
  Maybe<&2, N.Far>

# What moved
# ----------

def Moved(+two: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Hp.Ex(Mm.Buffers, x => Gc.And(Gc.And(S.View.of(u, l, two, v), S.View.of(w, l, two, x)), R.Sim(two, v, x))))

def Seen(+two: Nat, +l: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, x => Gc.And(S.View.of(w, l, two, x), R.Sim(two, v, x)))

def one(+two: Nat, +l: Nat, +u: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +lt: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +va: S.View.of(u, l, two, a), +vv: S.View.of(u, l, two, v), h: R.One.sim(Sl.Slice.links(two), v, x, p)) -> R.One.sim(Sl.Slice.links(two), a, x, p):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      +m = {Me.Read(u, 0, U32.add(Ln.Start(l, two), Gr.U(p))) : Maybe<&2, U32>}
      Inr{Equal.trans(Maybe<&2, U32>, Me.Read(x, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(a, 0, Gr.U(p)), e,
        Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), m, Me.Read(a, 0, Gr.U(p)), Kb.in.view(v, u, l, two, p, lt, vv), Equal.sym(Maybe<&2, U32>, Me.Read(a, 0, Gr.U(p)), m, Kb.in.view(a, u, l, two, p, lt, va))))}

def words(n: Nat, +two: Nat, +l: Nat, +u: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +hn: Gc.Le(n, Sl.Slice.size(two)), +va: S.View.of(u, l, two, a), +vv: S.View.of(u, l, two, v), h: R.Words(n, Sl.Slice.links(two), v, x)) -> R.Words(n, Sl.Slice.links(two), a, x):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{b, more}:
      (one(two, l, u, a, v, x, p, K.le.lt(p, Sl.Slice.size(two), hn), va, vv, b), words(p, two, l, u, a, v, x, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), va, vv, more))

def shared.of(+two: Nat, +l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: S.View.of(u, l, two, v)) -> Sc.Shared.same(v, u):
  match h:
    case Tuple{_, Tuple{_, e}}:
      e

def buffer(+a: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +b: U32, +ea: Sc.Buffer.same(a, u, b), +ev: Sc.Buffer.same(v, u, b), +ex: Sc.Buffer.same(x, v, b)) -> Sc.Buffer.same(x, a, b):
  Equal.trans(Mb(), Mm.Buffers.at(x, b), Mm.Buffers.at(v, b), Mm.Buffers.at(a, b), ex, Equal.trans(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), Mm.Buffers.at(a, b), ev, Equal.sym(Mb(), Mm.Buffers.at(a, b), Mm.Buffers.at(u, b), ea)))

def shared(+a: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, ea: Sc.Shared.same(a, u), ev: Sc.Shared.same(v, u), ex: Sc.Shared.same(x, v)) -> Sc.Shared.same(x, a):
  match ea ev ex:
    case Tuple{+a1, Tuple{+a2, +a3}} Tuple{+b1, Tuple{+b2, +b3}} Tuple{+c1, Tuple{+c2, +c3}}:
      (buffer(a, v, u, x, 1, a1, b1, c1), (buffer(a, v, u, x, 2, a2, b2, c2), buffer(a, v, u, x, 3, a3, b3, c3)))

# LEMMA. From any view of the slice before
def any(+two: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +a: Mm.Buffers, +va: S.View.of(u, l, two, a), h: Moved(two, l, u, w)) -> Seen(two, l, a, w):
  match h:
    case Tuple{+v, Tuple{+x, Tuple{Tuple{+vv, +vx}, Tuple{+ws, +sh}}}}:
      (x, (vx, ((words(Sl.Slice.size(two), two, l, u, a, v, x, K.le.refl(Sl.Slice.size(two)), va, vv, ws), shared(a, v, u, x, shared.of(two, l, u, a, va), shared.of(two, l, u, v, vv), sh)))))

# The task that runs
# ------------------

# the slice has the mode that the memory has
def many.seen(l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, vo: S.View.of(u, l, two, v), h: R.Many(l, two, u)) -> R.Many(l, two, v):
  match l vo h:
    case 0n vo h:
      Equal.trans(Maybe<&2, U32>, S.Link(v, two, G.At.mode()), S.Link(u, two, G.At.mode()), Some{G.Mode.many()}, Gs.seen(v, u, two, G.At.mode(), {==}, vo), h)
    case 1n+_ _ _:
      Unit{}

def goes.seen(+ix: Far(), +g: N.Prog, +e: U32, +said: Nats(), +cs: S.Cells, +w: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +v: Mm.Buffers, rc: S.Records.at(es, cs), +mo: R.Many(l, N.Prog.two(g), v), h: Sa.At.goes(ix, g, e, said, cs, l, own, c, es, v), z: Seen(N.Prog.two(g), l, v, w)) -> N.Task.goes.far(ix, g, e, said, cs, w, Nc.Runs(l, own, c, es)):
  match z:
    case Tuple{+x, Tuple{vx, +m}}:
      (rc, (x, (vx, R.task.goes(ix, g, e, said, cs, l, own, c, es, v, x, m, mo, h))))

# LEMMA
def goes(+ix: Far(), +g: N.Prog, +e: U32, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, mv: Moved(N.Prog.two(g), l, u, w), mo: R.Many(l, N.Prog.two(g), u), h: N.Task.goes.far(ix, g, e, said, cs, u, Nc.Runs(l, own, c, es))) -> N.Task.goes.far(ix, g, e, said, cs, w, Nc.Runs(l, own, c, es)):
  match h:
    case Tuple{rc, Tuple{+v, Tuple{+vo, a}}}:
      goes.seen(ix, g, e, said, cs, w, l, own, c, es, v, rc, many.seen(l, N.Prog.two(g), u, v, vo, mo), a, any(N.Prog.two(g), l, u, w, v, vo, mv))

# The program that the first lane parked
# --------------------------------------

def parks.seen(+g: N.Prog, +said: Nats(), +cs: S.Cells, +w: Mm.Buffers, +id: Nat, +o: S.Offer, +r: Nc0.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, +v: Mm.Buffers, +s: S.Space, r1: S.Record.at(cs, id, S.Offer.frame(o), fs), r2: S.Records.at(es, cs), of: {S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, h: N.Root.parks(g, es, r, fs, id, said, cs, s, v), z: Seen(N.Prog.two(g), 0n, v, w)) ->
    N.Task.parks(g, said, cs, w, S.Task{None{}, S.Hand.parks{}, S.Point.waits{id, o, r, fs}, es}):
  match z:
    case Tuple{+x, Tuple{vx, +m}}:
      (r1, (r2, (x, (vx, (s, (of, R.parks(g, es, r, fs, id, said, cs, s, v, x, m, h)))))))

def parks(+g: N.Prog, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, own: Maybe<&2, S.Own>, p: S.Point, +es: List<&2, S.Entry>, +mv: Moved(N.Prog.two(g), 0n, u, w), h: N.Task.parks(g, said, cs, u, S.Task{own, S.Hand.parks{}, p, es})) -> N.Task.parks(g, said, cs, w, S.Task{own, S.Hand.parks{}, p, es}):
  match own p h:
    case None{} S.Point.waits{+id, +o, +r, +fs} Tuple{r1, Tuple{r2, Tuple{+v, Tuple{+vo, Tuple{+s, Tuple{of, a}}}}}}:
      parks.seen(g, said, cs, w, id, o, r, fs, es, v, s, r1, r2, of, a, any(N.Prog.two(g), 0n, u, w, v, vo, mv))
    case None{} S.Point.call{+c} h:
      Empty.absurd(N.Task.parks(g, said, cs, w, S.Task{None{}, S.Hand.parks{}, S.Point.call{c}, es}), h)
    case Some{+z} +p h:
      Empty.absurd(N.Task.parks(g, said, cs, w, S.Task{Some{z}, S.Hand.parks{}, p, es}), h)

# All tasks of the lane
# ---------------------

def find(xs: Tasks(), +t: S.Task, +ys: Tasks(), +i: Far(), +n: N.Turn, +o: Nat, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, h: N.Tasks.now.far(i, Tl.Tasks.at(xs, t, ys), n, o, said, cs, u)) -> N.Task.now.far(i, n, o, said, cs, u, t):
  match xs h:
    case Nil{} Tuple{a, _}:
      a
    case Con{_, +rest} Tuple{_, b}:
      find(rest, t, ys, i, n, o, said, cs, u, b)

def none.parks(own: Maybe<&2, S.Own>, +g: N.Prog, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +l: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, -G: Type, x: N.Task.parks(g, said, cs, u, Nc.Runs(l, own, c, es))) -> G:
  match own x:
    case None{} x:
      Empty.absurd(G, x)
    case Some{_} x:
      Empty.absurd(G, x)

def runs(+i: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, h: N.Task.now.far(i, N.Turn{g, q, s, r, e, wd}, 1n+l, said, cs, u, Nc.Runs(l, own, c, es))) -> N.Task.goes.far(i, g, e, said, cs, u, Nc.Runs(l, own, c, es)):
  match own h:
    case +own Inl{a}:
      a
    case None{} Inr{Inl{x}}:
      Empty.absurd(N.Task.goes.far(i, g, e, said, cs, u, Nc.Runs(l, None{}, c, es)), x)
    case Some{S.Own{+id, +f, +fs}} Inr{Inl{Tuple{Tuple{Tuple{a, _}, _}, _}}}:
      Empty.absurd(N.Task.goes.far(i, g, e, said, cs, u, Nc.Runs(l, Some{S.Own{id, f, fs}}, c, es)), Mo.irr(l, a))
    case +own Inr{Inr{Inl{x}}}:
      Empty.absurd(N.Task.goes.far(i, g, e, said, cs, u, Nc.Runs(l, own, c, es)), x)
    case +own Inr{Inr{Inr{Inl{x}}}}:
      Empty.absurd(N.Task.goes.far(i, g, e, said, cs, u, Nc.Runs(l, own, c, es)), x)
    case +own Inr{Inr{Inr{Inr{Inl{Tuple{x, _}}}}}}:
      Empty.absurd(N.Task.goes.far(i, g, e, said, cs, u, Nc.Runs(l, own, c, es)), x)
    case +own Inr{Inr{Inr{Inr{Inr{x}}}}}:
      none.parks(own, g, said, cs, u, l, c, es, N.Task.goes.far(i, g, e, said, cs, u, Nc.Runs(l, own, c, es)), x)

def parked(l: Nat, xs: Tasks(), +t: S.Task, +ys: Tasks(), +i: Far(), +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e: U32, +wd: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +said: Nats(), +mv: Moved(N.Prog.two(g), l, u, w), h: N.Tasks.now.far(i, Tl.Tasks.at(xs, t, ys), N.Turn{g, q, s0, r, e, wd}, 1n+l, said, cs, u)) -> Jw.Parked(l, xs, i, N.Turn{g, q, s0, r, e, wd}, said, cs, w):
  match l xs mv h:
    case +l Nil{} _ _:
      Unit{}
    case 1n+_ Con{_, _} _ _:
      Unit{}
    case 0n Con{S.Task{_, S.Hand.runs{_}, _, _}, _} _ _:
      Unit{}
    case 0n Con{S.Task{_, S.Hand.leaves{_}, _, _}, _} _ _:
      Unit{}
    case 0n Con{S.Task{_, S.Hand.left{}, _, _}, _} _ _:
      Unit{}
    case 0n Con{S.Task{+o1, S.Hand.parks{}, +p, +e1}, _} +mv Tuple{x, _}:
      Inr{Inr{Inr{Inr{Inr{parks(g, said, cs, u, w, o1, p, e1, mv, Pd.only(i, g, q, s0, r, e, wd, 1n, said, cs, u, o1, p, e1, x))}}}}}

# LEMMA, in the state on
def own(+i: Far(), +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +mv: Moved(N.Prog.two(g), l, u, w), +mo: R.Many(l, N.Prog.two(g), u), +o1: S.All.once(Nc.With(xs, Nc.Runs(l, ow, c, es), ys, sd, ck)),
  +ta: N.Tasks.now.far(i, Tl.Tasks.at(xs, Nc.Runs(l, ow, c, es), ys), N.Turn{g, q, s0, r, e, wd}, 1n+l, S.Said.ids(sd), cs, u)) -> Al.Tasks.own(i, Tl.Tasks.at(xs, Nc.Runs(l, ow, c, es), ys), l, N.Turn{g, q, s0, r, e, wd}, S.Said.ids(sd), cs, w):
  +t = {N.Turn{g, q, s0, r, e, wd} : N.Turn}
  +ru = {Nc.Runs(l, ow, c, es) : S.Task}
  Jw.al(Tl.Tasks.at(xs, ru, ys), i, l, t, S.Said.ids(sd), cs, w, Jw.own(xs, l, ys, sd, ck, ow, c, es, i, t, cs, w, o1, parked(l, xs, ru, ys, i, g, q, s0, r, e, wd, cs, u, w, S.Said.ids(sd), mv, ta),
    Inl{goes(i, g, e, S.Said.ids(sd), cs, u, w, l, ow, c, es, mv, mo, runs(i, g, q, s0, r, e, wd, l, S.Said.ids(sd), cs, u, ow, c, es, find(xs, ru, ys, i, t, 1n+l, S.Said.ids(sd), cs, u, ta)))}))

# LEMMA, in the state off: t0 is the program
def rest(+g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +t0: S.Task, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +mv: Moved(N.Prog.two(g), 1n+j, u, w), +o1: S.All.once(Nc.With(Con{t0, xs}, Nc.Runs(1n+j, ow, c, es), ys, sd, ck)),
  ta: N.Tasks.now.far(None{}, Tl.Tasks.at(xs, Nc.Runs(1n+j, ow, c, es), ys), N.Turn{g, q, s0, r, e, wd}, 2n+j, S.Said.ids(sd), cs, u)) -> Fs.Tasks.own(Tl.Tasks.at(xs, Nc.Runs(1n+j, ow, c, es), ys), None{}, 1n+j, N.Turn{g, q, s0, r, e, wd}, S.Said.ids(sd), cs, w):
  Io.rest(g, q, s0, r, e, wd, j, t0, xs, ys, sd, ck, ow, c, es, cs, w, o1, goes(None{}, g, e, S.Said.ids(sd), cs, u, w, 1n+j, ow, c, es, mv, Unit{}, runs(None{}, g, q, s0, r, e, wd, 1n+j, S.Said.ids(sd), cs, u, ow, c, es, find(xs, Nc.Runs(1n+j, ow, c, es), ys, None{}, N.Turn{g, q, s0, r, e, wd}, 2n+j, S.Said.ids(sd), cs, u, ta))))

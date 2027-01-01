# The tasks in the hand of the lane, over a turn that stays in its call
# =====================================================================
#
# LEMMA own: the lane has one task, Runs of ./lanes_next_call.bend, whose clause holds behind the pass. The first lane may have parked the program too, when it works for an offer: its place is as it was, when the pass leaves the arrays and
# the two high words of the list of frames, or 0 is there (Aside). So all tasks in the hand of the lane hold (Tasks.own of ./lanes_rest_all.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc0
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Lo
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/state.bend as Ls
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_all.bend as Tl
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_view.bend as V
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_walk.bend as Rw
import ./lanes_rest_parks.bend as Pk
import ./lanes_goes.bend as Go
import ./lanes_next_call.bend as Nc
import ./lanes_fewer_state.bend as Fs
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_parks.bend as Jp
import ./lanes_joins_own.bend as Jw
import ./lanes_joins_off.bend as Jo
import ./lanes_joins_parked.bend as Pd
import ./lanes_room_rest.bend as Rm
import ./lanes_decide_rests.bend as Dr
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_lens.bend as Le
import ./lanes_inside_on.bend as On

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

# what the pass leaves for the parked program
def Quiet(+cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, Gc.And(Is.Counts(s, u, w), Sc.Buffer.same(w, u, 2))))

def Aside(l: Nat, own: Maybe<&2, S.Own>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match l own:
    case 0n Some{_}:
      Quiet(cs, u, w)
    case _ _:
      Unit

# The parked program
# ------------------

def same(s: S.Space) -> Go.Same(s, s):
  match s:
    case S.Space{_, _, _, _, _, _}:
      ({==}, ({==}, ({==}, {==})))

def links(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +h: Is.Views(g, 0n, cs, u, w, v, x)) -> Jp.Links(N.Prog.two(g), v, x):
  ((Is.link(g, 0n, cs, u, w, v, x, G.At.park(), {==}, {==}, h), (Is.link(g, 0n, cs, u, w, v, x, G.At.wait(), {==}, {==}, h), Is.link(g, 0n, cs, u, w, v, x, G.At.asks(), {==}, {==}, h))), (Is.link(g, 0n, cs, u, w, v, x, G.At.base(), {==}, {==}, h), (Is.link(g, 0n, cs, u, w, v, x, G.At.many(), {==}, {==}, h), Is.link(g, 0n, cs, u, w, v, x, G.At.class(), {==}, {==}, h))))

def wrote(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, k: Le.Wrote(g, 0n, cs, u, w), +a: S.View.of(u, 0n, N.Prog.two(g), v), +b: S.View.of(w, 0n, N.Prog.two(g), x)) -> Is.Views(g, 0n, cs, u, w, v, x):
  ((hl, ro), (kp, _)) = k
  ((hl, ro), (kp, (a, b)))

def keeps(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, k: Le.Wrote(g, 0n, cs, u, w)) -> Sc.Buffer.same(w, u, 3):
  (_, (kp, _)) = k
  V.program(g, 0n, Nil{}, Nil{}, Nil{}, cs, u, w, kp)

def count(+v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers, +i: U32, +a: {Me.Read(v, 1, i) == Me.Read(u, 1, i) : Maybe<&2, U32>}, +b: {Me.Read(x, 1, i) == Me.Read(w, 1, i) : Maybe<&2, U32>}, z: {Me.Read(v, 1, i) == Some{0} : Maybe<&2, U32>}, h: Is.Kept.zero(u, w, i)) -> {Me.Read(x, 1, i) == Some{0} : Maybe<&2, U32>}:
  match h:
    case Inl{e}:
      Equal.trans(Maybe<&2, U32>, Me.Read(x, 1, i), Me.Read(w, 1, i), Some{0}, b, Equal.trans(Maybe<&2, U32>, Me.Read(w, 1, i), Me.Read(u, 1, i), Some{0}, e,
        Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, i), Me.Read(v, 1, i), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 1, i), Me.Read(u, 1, i), a), z)))
    case Inr{e}:
      Equal.trans(Maybe<&2, U32>, Me.Read(x, 1, i), Me.Read(w, 1, i), Some{0}, b, e)

def highs(+s: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers, +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), z: Pk.Highs(s, v), h: Is.Counts(s, u, w)) -> Pk.Highs(s, x):
  (z1, z2) = z
  (h1, h2) = h
  +i = U32.add(Ls.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1)
  +j = U32.add(Ls.At(S.Space.watch(s, 958n)), 1)
  (count(v, u, w, x, i, V.at.read(u, v, 1, i, ev), V.at.read(w, x, 1, i, ex), z1, h1), count(v, u, w, x, j, V.at.read(u, v, 1, j, ev), V.at.read(w, x, 1, j, ex), z2, h2))

def parks.at(+g: N.Prog, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +said: Nats(), +k: Le.Wrote(g, 0n, S.Cells{m, shown, notes, ss}, u, w), +st: Re.Step(g, 0n, Nil{}, Nil{}, Nil{}, S.Cells{m, shown, notes, ss}, S.Cells{m, shown, notes, ss}, u, w), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), +of: {S.Spaces.of(ss, 0n) == Some{s} : Maybe<&2, S.Space>}, +hi: Is.Counts(s, u, w), +ar: Sc.Buffer.same(w, u, 2),
  +x: Mm.Buffers, +y: S.View.of(w, 0n, N.Prog.two(g), x), +id: Nat, +o: S.Offer, +r: Nc0.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, +v: Mm.Buffers, +vo: S.View.of(u, 0n, N.Prog.two(g), v), r1: S.Record.at(S.Cells{m, shown, notes, ss}, id, S.Offer.frame(o), fs), r2: S.Records.at(es, S.Cells{m, shown, notes, ss}), +a: N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, notes, ss}, s, v)) ->
    N.Task.parks(g, said, S.Cells{m, shown, notes, ss}, w, S.Task{None{}, S.Hand.parks{}, S.Point.waits{id, o, r, fs}, es}):
  +two = N.Prog.two(g)
  +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
  +ev = {Hd.one(v, u, Ta.shared(u, 0n, two, v, vo)) : Sc.Buffer.same(v, u, 1)}
  +ex = {Hd.one(x, w, Ta.shared(w, 0n, two, x, y)) : Sc.Buffer.same(x, w, 1)}
  +ab = {Hd.through(u, w, v, x, 2, Hd.two(v, u, Ta.shared(u, 0n, two, v, vo)), ar, Hd.two(x, w, Ta.shared(w, 0n, two, x, y))) : Sc.Buffer.same(v, x, 2)}
  +pg = {Hd.through(u, w, v, x, 3, Hd.three(v, u, Ta.shared(u, 0n, two, v, vo)), keeps(g, cs, u, w, k), Hd.three(x, w, Ta.shared(w, 0n, two, x, y))) : Sc.Buffer.same(v, x, 3)}
  +wo = Ta.world(g, 0n, Nil{}, Nil{}, Nil{}, m, shown, notes, ss, m, shown, notes, ss, u, w, Rw.setting(g, 0n, Nil{}, Nil{}, Nil{}, m, shown, notes, ss, m, shown, notes, ss, u, w, st, re))
  (r1, (r2, (x, (y, (s, (of, Jp.view(g, 0n, Nil{}, Nil{}, Nil{}, m, shown, notes, ss, m, shown, notes, ss, u, w, said, id, r, fs, es, s, s, v, x, wo, ev, ex, ab, pg, links(g, cs, u, w, v, x, wrote(g, cs, u, w, v, x, k, vo, y)), Jp.based(s, s, same(s)), highs(s, v, u, w, x, ev, ex, Pd.highs.of(g, es, r, fs, id, said, cs, s, v, a), hi), a)))))))

def parks(+g: N.Prog, cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +said: Nats(), +k: Le.Wrote(g, 0n, cs, u, w), +st: Re.Step(g, 0n, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), q: Quiet(cs, u, w), vw: Hp.Ex(Mm.Buffers, x => S.View.of(w, 0n, N.Prog.two(g), x)), +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, h: N.Task.parks(g, said, cs, u, S.Task{own, S.Hand.parks{}, p, es})) ->
    N.Task.parks(g, said, cs, w, S.Task{own, S.Hand.parks{}, p, es}):
  match cs k st re q vw own p h:
    case S.Cells{+m, +shown, +notes, +ss} +k +st +re Tuple{+s, Tuple{+of, Tuple{+hi, +ar}}} Tuple{+x, +y} None{} S.Point.waits{+id, +o, +r, +fs} Tuple{r1, Tuple{r2, Tuple{+v, Tuple{+vo, Tuple{+t, Tuple{+ot, a}}}}}}:
      +e = {Jl.some.eq(s, t, S.Spaces.of(ss, 0n), of, ot) : {t == s : S.Space}}
      parks.at(g, m, shown, notes, ss, s, u, w, said, k, st, re, of, hi, ar, x, y, id, o, r, fs, es, v, vo, r1, r2, (%e : N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, notes, ss}, _, v); a))
    case +cs _ _ _ _ _ None{} S.Point.call{+c} h:
      Empty.absurd(N.Task.parks(g, said, cs, w, S.Task{None{}, S.Hand.parks{}, S.Point.call{c}, es}), h)
    case +cs _ _ _ _ _ Some{+z} +p h:
      Empty.absurd(N.Task.parks(g, said, cs, w, S.Task{Some{z}, S.Hand.parks{}, p, es}), h)

# the program is not a helper's task
def no.root(zs: Tasks(), +l: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: Tasks(), -G: Type, h: S.Tasks.help(Tl.Tasks.at(zs, Nc.Runs(l, None{}, c, es), ys))) -> G:
  match zs h:
    case Nil{} h:
      Empty.absurd(G, h)
    case Con{S.Task{Some{_}, S.Hand.runs{_}, _, _}, +rest} h:
      no.root(rest, l, c, es, ys, G, h)
    case Con{S.Task{Some{_}, S.Hand.leaves{_}, _, _}, +rest} h:
      no.root(rest, l, c, es, ys, G, h)
    case Con{S.Task{Some{_}, S.Hand.left{}, _, _}, +rest} h:
      no.root(rest, l, c, es, ys, G, h)
    case Con{S.Task{Some{_}, S.Hand.parks{}, _, _}, _} h:
      Empty.absurd(G, h)
    case Con{S.Task{None{}, _, _, _}, _} h:
      Empty.absurd(G, h)

def parked(l: Nat, xs: Tasks(), +ys: Tasks(), own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +i: Maybe<&2, N.Far>, +j: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e: U32, +wd: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +said: Nats(), +k: Le.Wrote(g, l, cs, u, w), +st: Re.Step(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), as: Aside(l, own, cs, u, w), vw: Hp.Ex(Mm.Buffers, x => S.View.of(w, l, N.Prog.two(g), x)),
  he: S.Tasks.help(S.Tasks.rest(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys))), h: N.Tasks.now.far(i, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), N.Turn{g, q, s0, r, e, wd}, 1n+l, said, cs, u)) -> Jw.Parked(l, xs, j, N.Turn{g, q, s0, r, e, wd}, said, cs, w):
  match l xs own k st as vw he h:
    case +l Nil{} _ _ _ _ _ _ _:
      Unit{}
    case 1n+_ Con{_, _} _ _ _ _ _ _ _:
      Unit{}
    case 0n Con{S.Task{_, S.Hand.runs{_}, _, _}, _} _ _ _ _ _ _ _:
      Unit{}
    case 0n Con{S.Task{_, S.Hand.leaves{_}, _, _}, _} _ _ _ _ _ _ _:
      Unit{}
    case 0n Con{S.Task{_, S.Hand.left{}, _, _}, _} _ _ _ _ _ _ _:
      Unit{}
    case 0n Con{S.Task{+o1, S.Hand.parks{}, +p, +e1}, +zs} None{} _ _ _ _ he _:
      no.root(zs, 0n, c, es, ys, N.Task.now.far(j, N.Turn{g, q, s0, r, e, wd}, 1n, said, cs, w, S.Task{o1, S.Hand.parks{}, p, e1}), he)
    case 0n Con{S.Task{+o1, S.Hand.parks{}, +p, +e1}, _} Some{_} +k +st as vw _ Tuple{x, _}:
      Inr{Inr{Inr{Inr{Inr{parks(g, cs, u, w, said, k, st, re, as, vw, o1, p, e1, Pd.only(i, g, q, s0, r, e, wd, 1n, said, cs, u, o1, p, e1, x))}}}}}

# LEMMA
# -----

def view(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +cs: S.Cells, +w: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, h: N.Task.goes.far(i, g, e, said, cs, w, Nc.Runs(l, own, c, es))) -> Hp.Ex(Mm.Buffers, x => S.View.of(w, l, N.Prog.two(g), x)):
  match h:
    case Tuple{_, Tuple{+v, Tuple{a, _}}}:
      (v, a)

# in the state "on"
def own(+i: Maybe<&2, N.Far>, +j: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +k: Le.Wrote(g, l, cs, u, w), ha: Rm.Has(g, q, Nc.With(xs, Nc.Runs(l, ow, c, es), ys, sd, ck), cs, u, m), as: Aside(l, ow, cs, u, w),
  ta: N.Tasks.now.far(i, Tl.Tasks.at(xs, Nc.Runs(l, ow, c, es), ys), N.Turn{g, q, s0, r, e, wd}, 1n+l, S.Said.ids(sd), cs, u), +go: N.Task.goes.far(j, g, e, S.Said.ids(sd), cs, w, Nc.Runs(l, ow, c, es))) -> Al.Tasks.own(j, Tl.Tasks.at(xs, Nc.Runs(l, ow, c, es), ys), l, N.Turn{g, q, s0, r, e, wd}, S.Said.ids(sd), cs, w):
  (+fi, (+re, (+od, (+fw, (+o1, _))))) = ha
  +a = {Nc.With(xs, Nc.Runs(l, ow, c, es), ys, sd, ck) : S.All}
  +t = {N.Turn{g, q, s0, r, e, wd} : N.Turn}
  +ts = {Tl.Tasks.at(xs, Nc.Runs(l, ow, c, es), ys) : Tasks()}
  +st = {Dr.step(g, l, Nil{}, cs, u, w, (fi, (re, (od, fw))), On.dr(g, l, cs, u, w, k)) : Re.Step(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w)}
  Jw.al(ts, j, l, t, S.Said.ids(sd), cs, w, Jw.own(xs, l, ys, sd, ck, ow, c, es, j, t, cs, w, o1, parked(l, xs, ys, ow, c, es, i, j, g, q, s0, r, e, wd, cs, u, w, S.Said.ids(sd), k, st, re, as, view(j, g, e, S.Said.ids(sd), cs, w, l, ow, c, es, go), Lo.snd(S.Tasks.lead(ts), S.Tasks.help(S.Tasks.rest(ts)), Jw.tops(a, o1)), ta), Inl{go}))

# in the state "off": t0 is the program
def rest(+g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +t0: S.Task, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +w: Mm.Buffers, +o1: S.All.once(Nc.With(Con{t0, xs}, Nc.Runs(1n+j, ow, c, es), ys, sd, ck)), +go: N.Task.goes.far(None{}, g, e, S.Said.ids(sd), cs, w, Nc.Runs(1n+j, ow, c, es))) ->
    Fs.Tasks.own(Tl.Tasks.at(xs, Nc.Runs(1n+j, ow, c, es), ys), None{}, 1n+j, N.Turn{g, q, s0, r, e, wd}, S.Said.ids(sd), cs, w):
  +t = {N.Turn{g, q, s0, r, e, wd} : N.Turn}
  Jo.rest.own(t0, Tl.Tasks.at(xs, Nc.Runs(1n+j, ow, c, es), ys), None{}, 1n+j, t, S.Said.ids(sd), cs, w, Jw.own(Con{t0, xs}, 1n+j, ys, sd, ck, ow, c, es, None{}, t, cs, w, o1, Unit{}, Inl{go}))

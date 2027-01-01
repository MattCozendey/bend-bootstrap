# The parked program behind Show
# ==============================
#
# The first lane works for another task and shows its frames. As ./lanes_joins_parked.bend, where the lane makes no cells: here it makes some, and the links ls change too.
#
#   parked   LEMMA. b2, b3: the arrays and the program stay. hi: the upper halves of the two words of the list of frames stay 0

import Base
import Base
import ./lanes_apart.bend as Ap
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_first_saves.bend as Fsv
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_goes_runs.bend as Gs
import ./lanes_holds.bend as H
import ./lanes_rest_held.bend as Heh
import ./lanes_goes.bend as Hgo
import ./lanes_joins_parked.bend as Hjd
import ./lanes_joins_parks.bend as Hjp
import ./lanes_joins_own.bend as Hjw
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_rest_parks.bend as Hpk
import ./lanes_rest_walk.bend as Hrw
import ./lanes_rest_task.bend as Hta
import ./lanes_joins_lane.bend as Jl
import ./lanes_kept_back.bend as Kb
import ../../Model/shared/memory.bend as Mm
import ./lanes_now.bend as N
import ../../../../Compiler/Native/calls.bend as Nc0
import ./lanes_rest.bend as Rst
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Slv
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_all.bend as Tl
import ./lanes_watch.bend as Wa
import ./lanes_rest_word.bend as Wox

def Mu() -> Data:
  Maybe<&2, U32>

def Tasks() -> Data:
  List<&2, S.Task>

def Nats() -> Data:
  List<&2, Nat>

def Lanes() -> Data:
  List<&2, S.Lane>

def Links() -> Data:
  List<&2, U32>

def some(+two: Nat, +v: Mm.Buffers, +i: U32, h: Kb.In(two, v, i)) -> Hp.Ex(U32, x => S.Link.is(v, two, i, x)):
  Fsv.in.read(v, Kb.At(two, i), h)

def stays.of(+g: N.Prog, +ls: Links(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +i: U32, +hi: {Nat.is_lt(U32.to_nat(i), 128n) == True{} : Bool}, +t: S.Yes(Rst.Told.has(Rst.Told.links(), i)), +st: Rst.Step(g, 0n, Nil{}, ls, Nil{}, cs, cs2, u, w), +mi: Rst.Links.miss(ls), +vo: S.View.of(u, 0n, N.Prog.two(g), v), +xo: S.View.of(w, 0n, N.Prog.two(g), x), h: Hp.Ex(U32, y => S.Link.is(v, N.Prog.two(g), i, y))) -> Hjp.Stays(N.Prog.two(g), v, x, i):
  (+y, +e) = h
  +two = N.Prog.two(g)
  +a = {Gs.seen(v, u, two, i, hi, vo) : {S.Link(v, two, i) == S.Link(u, two, i) : Mu()}}
  +b = {Gs.seen(x, w, two, i, hi, xo) : {S.Link(x, two, i) == S.Link(w, two, i) : Mu()}}
  +eu = {Equal.trans(Mu(), S.Link(u, two, i), S.Link(v, two, i), Some{y}, Equal.sym(Mu(), S.Link(v, two, i), S.Link(u, two, i), a), e) : S.Link.is(u, two, i, y)}
  +ew = {Wox.first(g, 0n, Nil{}, ls, Nil{}, cs, cs2, u, w, st, mi, i, y, t, eu) : S.Link.is(w, two, i, y)}
  Equal.trans(Mu(), S.Link(x, two, i), Some{y}, S.Link(v, two, i), Equal.trans(Mu(), S.Link(x, two, i), S.Link(w, two, i), Some{y}, b, ew), Equal.sym(Mu(), S.Link(v, two, i), Some{y}, e))

def stays(+g: N.Prog, +ls: Links(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +q: Nat, +hq: Gc.Le(1n+q, 128n), +hi: {Nat.is_lt(U32.to_nat(Gr.U(q)), 128n) == True{} : Bool}, +t: S.Yes(Rst.Told.has(Rst.Told.links(), Gr.U(q))), +sm: Slv.Small(N.Prog.two(g)), +st: Rst.Step(g, 0n, Nil{}, ls, Nil{}, cs, cs2, u, w), +mi: Rst.Links.miss(ls), +vo: S.View.of(u, 0n, N.Prog.two(g), v), +xo: S.View.of(w, 0n, N.Prog.two(g), x)) -> Hjp.Stays(N.Prog.two(g), v, x, Gr.U(q)):
  stays.of(g, ls, cs, cs2, u, w, v, x, Gr.U(q), hi, t, st, mi, vo, xo, some(N.Prog.two(g), v, Gr.U(q), Kb.in.link(u, N.Prog.two(g), 0n, v, q, Gr.U(q), hq, sm, vo, {==})))

def links(+g: N.Prog, +ls: Links(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +sm: Slv.Small(N.Prog.two(g)), +st: Rst.Step(g, 0n, Nil{}, ls, Nil{}, cs, cs2, u, w), +mi: Rst.Links.miss(ls), +vo: S.View.of(u, 0n, N.Prog.two(g), v), +xo: S.View.of(w, 0n, N.Prog.two(g), x)) -> Hjp.Links(N.Prog.two(g), v, x):
  ((stays(g, ls, cs, cs2, u, w, v, x, 119n, {==}, {==}, {==}, sm, st, mi, vo, xo), (stays(g, ls, cs, cs2, u, w, v, x, 120n, {==}, {==}, {==}, sm, st, mi, vo, xo), stays(g, ls, cs, cs2, u, w, v, x, 123n, {==}, {==}, {==}, sm, st, mi, vo, xo))),
    (stays(g, ls, cs, cs2, u, w, v, x, 54n, {==}, {==}, {==}, sm, st, mi, vo, xo), (stays(g, ls, cs, cs2, u, w, v, x, 55n, {==}, {==}, {==}, sm, st, mi, vo, xo), stays(g, ls, cs, cs2, u, w, v, x, 100n, {==}, {==}, {==}, sm, st, mi, vo, xo))))

# what the turn did
def Did(+g: N.Prog, +ls: Links(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +k: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Rst.Step(g, 0n, Nil{}, ls, Nil{}, S.Cells{m, shown, notes, ss}, S.Cells{k, shown2, notes2, ss2}, u, w), Gc.And(Rst.Links.miss(ls), N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}))),
    Gc.And(Gc.And(Ap.Of(ss, 0n, s), Gc.And(Ap.Of(ss2, 0n, s2), Hgo.Same(s, s2))), Gc.And(Gc.And(Sc.Buffer.same(w, u, 2), Sc.Buffer.same(w, u, 3)), Gc.And(Slv.Small(N.Prog.two(g)), Hp.Ex(Mm.Buffers, x => S.View.of(w, 0n, N.Prog.two(g), x))))))

def root(+g: N.Prog, +ls: Links(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +k: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +said: Nats(), +id: Nat, +o: S.Offer, +r: Nc0.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, +v: Mm.Buffers, +vo: S.View.of(u, 0n, N.Prog.two(g), v), hi: Hpk.Highs(s, u) -> Hpk.Highs(s2, w), d: Did(g, ls, m, shown, notes, ss, k, shown2, notes2, ss2, s, s2, u, w), r1: S.Record.at(S.Cells{m, shown, notes, ss}, id, S.Offer.frame(o), fs), r2: S.Records.at(es, S.Cells{m, shown, notes, ss}), +a: N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, notes, ss}, s, v)) ->
    N.Task.parks(g, said, S.Cells{k, shown2, notes2, ss2}, w, S.Task{None{}, S.Hand.parks{}, S.Point.waits{id, o, r, fs}, es}):
  ((+st, (+mi, +re)), ((_, (+o2, +sa)), ((+b2, +b3), (+sm, (+x, +y))))) = d
  +two = N.Prog.two(g)
  +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
  +cs2 = {S.Cells{k, shown2, notes2, ss2} : S.Cells}
  +sv = {Hta.shared(u, 0n, two, v, vo) : Sc.Shared.same(v, u)}
  +sx = {Hta.shared(w, 0n, two, x, y) : Sc.Shared.same(x, w)}
  +ev = {Heh.one(v, u, sv) : Sc.Buffer.same(v, u, 1)}
  +ex = {Heh.one(x, w, sx) : Sc.Buffer.same(x, w, 1)}
  +h = {Hrw.setting(g, 0n, Nil{}, ls, Nil{}, m, shown, notes, ss, k, shown2, notes2, ss2, u, w, st, re) : Hta.Setting(g, 0n, Nil{}, ls, Nil{}, m, shown, notes, ss, k, shown2, notes2, ss2, u, w)}
  +wo = Hta.world(g, 0n, Nil{}, ls, Nil{}, m, shown, notes, ss, k, shown2, notes2, ss2, u, w, h)
  +ids = {Con{id, S.Entries.ids(es)} : Nats()}
  +al = {Hrw.in.all(ids) : Hta.In(ids, ids)}
  (Hta.record(g, 0n, Nil{}, ls, Nil{}, m, shown, notes, ss, k, shown2, notes2, ss2, u, w, ids, Unit{}, id, S.Offer.frame(o), fs, h, Wa.fst(S.Yes(S.Nats.has(ids, id)), Hta.In(S.Entries.ids(es), ids), al), r1),
    (Hta.records(es, g, 0n, Nil{}, ls, Nil{}, m, shown, notes, ss, k, shown2, notes2, ss2, u, w, ids, Unit{}, h, Wa.snd(S.Yes(S.Nats.has(ids, id)), Hta.In(S.Entries.ids(es), ids), al), r2), (x, (y, (s2, (o2,
      Hjp.view(g, 0n, Nil{}, ls, Nil{}, m, shown, notes, ss, k, shown2, notes2, ss2, u, w, said, id, r, fs, es, s, s2, v, x, wo, ev, ex, Heh.through(u, w, v, x, 2, Heh.two(v, u, sv), b2, Heh.two(x, w, sx)), Heh.through(u, w, v, x, 3, Heh.three(v, u, sv), b3, Heh.three(x, w, sx)), links(g, ls, cs, cs2, u, w, v, x, sm, st, mi, vo, y), sa,
        Hjd.highs.at(s2, w, x, ex, hi(Hjd.highs.at(s, v, u, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), ev), Hjd.highs.of(g, es, r, fs, id, said, cs, s, v, a)))), a)))))))

def of.did(+g: N.Prog, +ls: Links(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +k: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, d: Did(g, ls, m, shown, notes, ss, k, shown2, notes2, ss2, s, s2, u, w)) -> Ap.Of(ss, 0n, s):
  (_, ((+of, _), _)) = d
  of

def parks(+g: N.Prog, +ls: Links(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +k: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +said: Nats(), hi: Hpk.Highs(s, u) -> Hpk.Highs(s2, w), +d: Did(g, ls, m, shown, notes, ss, k, shown2, notes2, ss2, s, s2, u, w), own: Maybe<&2, S.Own>, p: S.Point, +es: List<&2, S.Entry>, h: N.Task.parks(g, said, S.Cells{m, shown, notes, ss}, u, S.Task{own, S.Hand.parks{}, p, es})) -> N.Task.parks(g, said, S.Cells{k, shown2, notes2, ss2}, w, S.Task{own, S.Hand.parks{}, p, es}):
  match own p h:
    case None{} S.Point.waits{+id, +o, +r, +fs} Tuple{r1, Tuple{r2, Tuple{+v, Tuple{+vo, Tuple{+t, Tuple{+ot, a}}}}}}:
      +q = {Jl.some.eq(s, t, S.Spaces.of(ss, 0n), of.did(g, ls, m, shown, notes, ss, k, shown2, notes2, ss2, s, s2, u, w, d), ot) : {t == s : S.Space}}
      root(g, ls, m, shown, notes, ss, k, shown2, notes2, ss2, s, s2, u, w, said, id, o, r, fs, es, v, vo, hi, d, r1, r2, (%q : N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, notes, ss}, _, v); a))
    case None{} S.Point.call{+c} h:
      Empty.absurd(N.Task.parks(g, said, S.Cells{k, shown2, notes2, ss2}, w, S.Task{None{}, S.Hand.parks{}, S.Point.call{c}, es}), h)
    case Some{+z} +p h:
      Empty.absurd(N.Task.parks(g, said, S.Cells{k, shown2, notes2, ss2}, w, S.Task{Some{z}, S.Hand.parks{}, p, es}), h)

def Done(l: Nat, +g: N.Prog, +ls: Links(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +k: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Did(g, ls, m, shown, notes, ss, k, shown2, notes2, ss2, s, s2, u, w)
    case 1n+_:
      Unit

def High(l: Nat, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  match l:
    case 0n:
      Hpk.Highs(s, u) -> Hpk.Highs(s2, w)
    case 1n+_:
      Unit

# LEMMA
def parked(l: Nat, xs: Tasks(), +t: S.Task, +ys: Tasks(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ssp.Fix, +s0: Fl.Step, +r: U32, +e: U32, +wd: Nat, +ls: Links(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +k: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +said: Nats(), hi: High(l, s, s2, u, w), d: Done(l, g, ls, m, shown, notes, ss, k, shown2, notes2, ss2, s, s2, u, w),
  h: N.Tasks.now.far(i, Tl.Tasks.at(xs, t, ys), N.Turn{g, q, s0, r, e, wd}, 1n+l, said, S.Cells{m, shown, notes, ss}, u)) -> Hjw.Parked(l, xs, i, N.Turn{g, q, s0, r, e, wd}, said, S.Cells{k, shown2, notes2, ss2}, w):
  match l xs hi d h:
    case +l Nil{} _ _ _:
      Unit{}
    case 1n+_ Con{_, _} _ _ _:
      Unit{}
    case 0n Con{S.Task{_, S.Hand.runs{_}, _, _}, _} _ _ _:
      Unit{}
    case 0n Con{S.Task{_, S.Hand.leaves{_}, _, _}, _} _ _ _:
      Unit{}
    case 0n Con{S.Task{_, S.Hand.left{}, _, _}, _} _ _ _:
      Unit{}
    case 0n Con{S.Task{+own, S.Hand.parks{}, +p, +es}, _} hi +d Tuple{x, _}:
      Inr{Inr{Inr{Inr{Inr{parks(g, ls, m, shown, notes, ss, k, shown2, notes2, ss2, s, s2, u, w, said, hi, d, own, p, es, Hjd.only(i, g, q, s0, r, e, wd, 1n, said, S.Cells{m, shown, notes, ss}, u, own, p, es, x))}}}}}

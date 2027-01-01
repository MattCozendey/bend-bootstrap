# The parked program behind a jump of the first lane
# ==================================================
#
# The first lane works for another task, and its place in the program is a note. LEMMA parked: this place is as it was, behind each jump that writes only the places of the lane (Parked of ./lanes_joins_own.bend, from `view` of
# ./lanes_joins_parks.bend). What the owner of the jump must show is that the upper halves of the two words of the list of frames stay 0 (Highs).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc0
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/zones.bend as Zo
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_walk.bend as Rw
import ./lanes_rest_parks.bend as Pk
import ./lanes_enter_first.bend as Ef
import ./lanes_goes.bend as Go
import ./lanes_room_rest.bend as Rr2
import ./lanes_joins_keeps.bend as Jk
import ./lanes_joins_slice.bend as Sl2
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_step.bend as Js
import ./lanes_joins_parks.bend as Jp
import ./lanes_joins_own.bend as Jw

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

def Lanes() -> Data:
  List<&2, S.Lane>

# The views of the first lane
# ---------------------------

def free(+two: Nat, +ps: Re.Spots(), +b: U32, +e: V.No(U32.is_eq(b, 0)), +e1: V.No(U32.is_eq(b, 1))) -> V.Free(Sl2.Zones(Jk.Start(0n, two), two, ps), b):
  V.free.app(Jk.Thin(Jk.Start(0n, two), two), Sa.Spots(ps), b, (e, (e, (e, (e, (e, (e, (e, (e, (e, Unit{}))))))))), V.free.spots(ps, b, e1))

def through(+g: N.Prog, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +b: U32, +e: V.No(U32.is_eq(b, 0)), +e1: V.No(U32.is_eq(b, 1)), +k: {Sc.Buffer.is_known(b) == True{} : Bool}, +kp: Sl2.Keeps(0n, N.Prog.two(g), ps, u, w), a: Sc.Buffer.same(v, u, b), d: Sc.Buffer.same(x, w, b)) -> Sc.Buffer.same(v, x, b):
  Hd.through(u, w, v, x, b, a, V.whole(Sl2.Zones(Jk.Start(0n, N.Prog.two(g)), N.Prog.two(g), ps), u, w, b, free(N.Prog.two(g), ps, b, e, e1), kp, k), d)

def links(+two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +h: Sl2.Views(0n, two, ps, u, w, v, x)) -> Jp.Links(two, v, x):
  ((Sl2.link(0n, two, ps, u, w, v, x, G.At.park(), {==}, {==}, h), (Sl2.link(0n, two, ps, u, w, v, x, G.At.wait(), {==}, {==}, h), Sl2.link(0n, two, ps, u, w, v, x, G.At.asks(), {==}, {==}, h))), (Sl2.link(0n, two, ps, u, w, v, x, G.At.base(), {==}, {==}, h), (Sl2.link(0n, two, ps, u, w, v, x, G.At.many(), {==}, {==}, h), Sl2.link(0n, two, ps, u, w, v, x, G.At.class(), {==}, {==}, h))))

# The two words of the list
# -------------------------

def highs.of(+g: N.Prog, +es: List<&2, S.Entry>, +r: Nc0.Beside, +fs: S.Frames(), +id: Nat, +said: Nats(), +cs: S.Cells, +t: S.Space, +v: Mm.Buffers, h: N.Root.parks(g, es, r, fs, id, said, cs, t, v)) -> Pk.Highs(t, v):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, hg}}}}}, _}}}}}}}}}}}:
      hg

# from one view to another one
def highs.at(+t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 1), h: Pk.Highs(t, v)) -> Pk.Highs(t, x):
  (a, b) = h
  +i = U32.add(Ls.At(Nat.sub(S.Space.watch(t, 0n), 1n)), 1)
  +j = U32.add(Ls.At(S.Space.watch(t, 958n)), 1)
  (Equal.trans(Maybe<&2, U32>, Me.Read(x, 1, i), Me.Read(v, 1, i), Some{0}, V.at.read(v, x, 1, i, e), a), Equal.trans(Maybe<&2, U32>, Me.Read(x, 1, j), Me.Read(v, 1, j), Some{0}, V.at.read(v, x, 1, j, e), b))

# what the owner of the jump shows, for the first lane
def Highs(l: Nat, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  match l:
    case 0n:
      Pk.Highs(s, u) -> Pk.Highs(s2, w)
    case 1n+_:
      Unit

# The place
# ---------

# a record is a note, so it does not look at the spaces
def records(es: List<&2, S.Entry>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s3: Lanes(), h: S.Records.at(es, S.Cells{m, shown, notes, ss})) -> S.Records.at(es, S.Cells{m, shown, notes, s3}):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} h:
      records(rest, m, shown, notes, ss, s3, h)
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{a, b}:
      (a, records(rest, m, shown, notes, ss, s3, b))

def parks.at(+g: N.Prog, +ps: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +said: Nats(), +ro: Re.Room(N.Prog.two(g)), +sy: Jl.Stays(g, 0n, ps, S.Cells{m, shown, notes, ss}, u, w), +st: Re.Step(g, 0n, Nil{}, Nil{}, Nil{}, S.Cells{m, shown, notes, ss}, Js.Now(m, shown, notes, ss, 0n, s2), u, w), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), +sa: Go.Same(s, s2),
  hi: Pk.Highs(s, u) -> Pk.Highs(s2, w), +x: Mm.Buffers, +y: S.View.of(w, 0n, N.Prog.two(g), x), +id: Nat, +o: S.Offer, +r: Nc0.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, +v: Mm.Buffers, +vo: S.View.of(u, 0n, N.Prog.two(g), v), r1: S.Record.at(S.Cells{m, shown, notes, ss}, id, S.Offer.frame(o), fs), r2: S.Records.at(es, S.Cells{m, shown, notes, ss}), +a: N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, notes, ss}, s, v)) ->
    N.Task.parks(g, said, Js.Now(m, shown, notes, ss, 0n, s2), w, S.Task{None{}, S.Hand.parks{}, S.Point.waits{id, o, r, fs}, es}):
  +two = N.Prog.two(g)
  +ss2 = P.Lanes.put(ss, 0n, s2)
  +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
  +ev = {Hd.one(v, u, Ta.shared(u, 0n, two, v, vo)) : Sc.Buffer.same(v, u, 1)}
  +ex = {Hd.one(x, w, Ta.shared(w, 0n, two, x, y)) : Sc.Buffer.same(x, w, 1)}
  +kp = {Jl.stays.thin(g, ps, 0n, cs, u, w, sy) : Sl2.Keeps(0n, two, ps, u, w)}
  +ab = {through(g, ps, u, w, v, x, 2, {==}, {==}, {==}, kp, Hd.two(v, u, Ta.shared(u, 0n, two, v, vo)), Hd.two(x, w, Ta.shared(w, 0n, two, x, y))) : Sc.Buffer.same(v, x, 2)}
  +pg = {through(g, ps, u, w, v, x, 3, {==}, {==}, {==}, kp, Hd.three(v, u, Ta.shared(u, 0n, two, v, vo)), Hd.three(x, w, Ta.shared(w, 0n, two, x, y))) : Sc.Buffer.same(v, x, 3)}
  +wo = Ta.world(g, 0n, Nil{}, Nil{}, Nil{}, m, shown, notes, ss, m, shown, notes, ss2, u, w, Rw.setting(g, 0n, Nil{}, Nil{}, Nil{}, m, shown, notes, ss, m, shown, notes, ss2, u, w, st, re))
  (r1, (records(es, m, shown, notes, ss, ss2, r2), (x, (y, (s2, (Ef.of(ss, 0n, s2), Jp.view(g, 0n, Nil{}, Nil{}, Nil{}, m, shown, notes, ss, m, shown, notes, ss2, u, w, said, id, r, fs, es, s, s2, v, x, wo, ev, ex, ab, pg, links(two, ps, u, w, v, x, (({==}, ro), (kp, (vo, y)))), Jp.based(s, s2, sa),
    highs.at(s2, w, x, ex, hi(highs.at(s, v, u, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), ev), highs.of(g, es, r, fs, id, said, cs, s, v, a)))), a)))))))

def parks.of(+g: N.Prog, +ps: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +said: Nats(), +ro: Re.Room(N.Prog.two(g)), +sy: Jl.Stays(g, 0n, ps, S.Cells{m, shown, notes, ss}, u, w), +st: Re.Step(g, 0n, Nil{}, Nil{}, Nil{}, S.Cells{m, shown, notes, ss}, Js.Now(m, shown, notes, ss, 0n, s2), u, w), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), +of: Ap.Of(ss, 0n, s), +sa: Go.Same(s, s2),
  hi: Pk.Highs(s, u) -> Pk.Highs(s2, w), vw: Hp.Ex(Mm.Buffers, x => S.View.of(w, 0n, N.Prog.two(g), x)), +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, h: N.Task.parks(g, said, S.Cells{m, shown, notes, ss}, u, S.Task{own, S.Hand.parks{}, p, es})) ->
    N.Task.parks(g, said, Js.Now(m, shown, notes, ss, 0n, s2), w, S.Task{own, S.Hand.parks{}, p, es}):
  match vw own p h:
    case Tuple{+x, +y} None{} S.Point.waits{+id, +o, +r, +fs} Tuple{r1, Tuple{r2, Tuple{+v, Tuple{+vo, Tuple{+t, Tuple{+ot, a}}}}}}:
      +q = {Jl.some.eq(s, t, S.Spaces.of(ss, 0n), of, ot) : {t == s : S.Space}}
      parks.at(g, ps, m, shown, notes, ss, s, s2, u, w, said, ro, sy, st, re, sa, hi, x, y, id, o, r, fs, es, v, vo, r1, r2, (%q : N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, notes, ss}, _, v); a))
    case _ None{} S.Point.call{+c} h:
      Empty.absurd(N.Task.parks(g, said, Js.Now(m, shown, notes, ss, 0n, s2), w, S.Task{None{}, S.Hand.parks{}, S.Point.call{c}, es}), h)
    case _ Some{+z} +p h:
      Empty.absurd(N.Task.parks(g, said, Js.Now(m, shown, notes, ss, 0n, s2), w, S.Task{Some{z}, S.Hand.parks{}, p, es}), h)

# a task that is parked can be nothing else
def only(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, own: Maybe<&2, S.Own>, p: S.Point, +es: List<&2, S.Entry>, h: N.Task.now.far(i, N.Turn{g, q, s, r, e, wd}, o, said, cs, bs, S.Task{own, S.Hand.parks{}, p, es})) -> N.Task.parks(g, said, cs, bs, S.Task{own, S.Hand.parks{}, p, es}):
  match own p h:
    case +own +p Inl{x}:
      Empty.absurd(N.Task.parks(g, said, cs, bs, S.Task{own, S.Hand.parks{}, p, es}), x)
    case None{} +p Inr{Inl{x}}:
      Empty.absurd(N.Task.parks(g, said, cs, bs, S.Task{None{}, S.Hand.parks{}, p, es}), x)
    case Some{S.Own{+a, +b, +c}} +p Inr{Inl{x}}:
      Empty.absurd(N.Task.parks(g, said, cs, bs, S.Task{Some{S.Own{a, b, c}}, S.Hand.parks{}, p, es}), x)
    case +own +p Inr{Inr{Inl{x}}}:
      Empty.absurd(N.Task.parks(g, said, cs, bs, S.Task{own, S.Hand.parks{}, p, es}), x)
    case +own +p Inr{Inr{Inr{Inl{x}}}}:
      Empty.absurd(N.Task.parks(g, said, cs, bs, S.Task{own, S.Hand.parks{}, p, es}), x)
    case +own +p Inr{Inr{Inr{Inr{Inl{Tuple{x, _}}}}}}:
      Empty.absurd(N.Task.parks(g, said, cs, bs, S.Task{own, S.Hand.parks{}, p, es}), x)
    case _ _ Inr{Inr{Inr{Inr{Inr{x}}}}}:
      x

# LEMMA
def parked(l: Nat, xs: Tasks(), +rest: Tasks(), +i: Maybe<&2, N.Far>, +j: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e: U32, +wd: Nat, +ps: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +mo: U32, +said: Nats(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +sy: Jl.Stays(g, l, ps, S.Cells{m, shown, notes, ss}, u, w),
  mv: Js.Moves(g, q, l, Nil{}, N.All.check(a), m, shown, notes, ss, s, s2, u, w), hs: Rr2.Has(g, q, a, S.Cells{m, shown, notes, ss}, u, mo), hi: Highs(l, s, s2, u, w), vw: Hp.Ex(Mm.Buffers, x => S.View.of(w, l, N.Prog.two(g), x)),
  h: N.Tasks.now.far(i, List.append(&2, S.Task, xs, rest), N.Turn{g, q, s0, r, e, wd}, 1n+l, said, S.Cells{m, shown, notes, ss}, u)) -> Jw.Parked(l, xs, j, N.Turn{g, q, s0, r, e, wd}, said, Js.Now(m, shown, notes, ss, l, s2), w):
  match l xs hl sy mv hs hi vw h:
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
    case 0n Con{S.Task{+own, S.Hand.parks{}, +p, +es}, _} +hl +sy Tuple{Tuple{+of, Tuple{Tuple{+sa, _}, Tuple{_, +f2}}}, Tuple{Tuple{+kp, _}, Tuple{+en, Tuple{_, Tuple{_, +mf}}}}} Tuple{+f, Tuple{+re, Tuple{+od, Tuple{+fw, _}}}} hi vw Tuple{x, _}:
      Inr{Inr{Inr{Inr{Inr{parks.of(g, ps, m, shown, notes, ss, s, s2, u, w, said, ro, sy, Js.step(g, Nil{}, m, shown, notes, ss, 0n, s, s2, u, w, hl, ro, of, sa, kp, Unit{}, en, mf, f, f2, od, fw), re, of, sa, hi, vw, own, p, es, only(i, g, q, s0, r, e, wd, 1n, said, S.Cells{m, shown, notes, ss}, u, own, p, es, x))}}}}}

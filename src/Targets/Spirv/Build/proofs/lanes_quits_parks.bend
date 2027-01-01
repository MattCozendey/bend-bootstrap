# The parked program, behind the save of the first lane that failed
# ==================================================================
#
# The first lane worked for another task and gives its offer back, so the parked program is the task of the lane again. LEMMA parks: its place is as it was, and the record and the offers that it waits for too.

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
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/group.bend as Sl
import ./lanes_links.bend as Ln
import ./lanes_quits_slice.bend as Qi
import ./lanes_quits_zones.bend as Qz
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_room.bend as Ro2
import ./lanes_told_words.bend as Tw
import ./lanes_turn_keeps.bend as Tk
import ./lanes_rest_told_only.bend as To
import ./lanes_room_state.bend as Rs
import ./lanes_quits_thin.bend as Qh
import ./lanes_rest_word.bend as Wo
import ./lanes_quits_room.bend as Qo
import ./lanes_joins_parked.bend as Jq

def Nats() -> Data:
  List<&2, Nat>

def Mu() -> Data:
  Maybe<&2, U32>

def Lanes() -> Data:
  List<&2, S.Lane>

# What the save leaves
# --------------------

def free.cells(ks: List<&2, U32>, +b: U32, +e: V.No(U32.is_eq(b, 1))) -> V.Free(Qh.Cells(ks), b):
  match ks:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (e, free.cells(rest, b, e))

def free(+two: Nat, +ks: List<&2, U32>, +b: U32, +e: V.No(U32.is_eq(b, 0)), +e1: V.No(U32.is_eq(b, 1))) -> V.Free(Qh.Zones(0n, two, ks), b):
  V.free.app(Jk.Thin(Jk.Start(0n, two), two), List.append(&2, Zo.Zone, Wo.Moved(Qh.Four(), Nat.add(Jk.Start(0n, two), Sl.Slice.links(two))), Qh.Cells(ks)), b, (e, (e, (e, (e, (e, (e, (e, (e, (e, Unit{}))))))))),
    V.free.app(Wo.Moved(Qh.Four(), Nat.add(Jk.Start(0n, two), Sl.Slice.links(two))), Qh.Cells(ks), b, (e, (e, (e, (e, Unit{})))), free.cells(ks, b, e1)))

def through(+two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +b: U32, +e: V.No(U32.is_eq(b, 0)), +e1: V.No(U32.is_eq(b, 1)), +k: {Sc.Buffer.is_known(b) == True{} : Bool}, +kp: Sa.Keeps(Qh.Zones(0n, two, ks), u, w), a: Sc.Buffer.same(v, u, b), d: Sc.Buffer.same(x, w, b)) -> Sc.Buffer.same(v, x, b):
  Hd.through(u, w, v, x, b, a, V.whole(Qh.Zones(0n, two, ks), u, w, b, free(two, ks, b, e, e1), kp, k), d)

def links(+two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +h: Qi.Views(0n, two, ks, u, w, v, x)) -> Jp.Links(two, v, x):
  ((Qi.link(0n, two, ks, u, w, v, x, G.At.park(), {==}, {==}, {==}, h), Qi.link(0n, two, ks, u, w, v, x, G.At.wait(), {==}, {==}, {==}, h)),
    (Qi.link(0n, two, ks, u, w, v, x, G.At.base(), {==}, {==}, {==}, h), (Qi.link(0n, two, ks, u, w, v, x, G.At.many(), {==}, {==}, {==}, h), Qi.link(0n, two, ks, u, w, v, x, G.At.class(), {==}, {==}, {==}, h))))

# the upper half of a word of the watched frames
def upper(+s: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +j: Nat, +lt: Gc.Le(1n+j, 960n), +i: Nat, +e: {i == Nat.add(j, Ro2.First(s)) : Nat}, +f: Qo.Frame(s, v, x), h: {Me.Read(v, 1, U32.add(Ls.At(i), 1)) == Some{0} : Mu()}) -> {Me.Read(x, 1, U32.add(Ls.At(i), 1)) == Some{0} : Mu()}:
  +a = Ro2.First(s)
  +h2 = {(%e : {Me.Read(v, 1, U32.add(Ls.At(_), 1)) == Some{0} : Mu()}; h) : {Me.Read(v, 1, U32.add(Ls.At(Nat.add(j, a)), 1)) == Some{0} : Mu()}}
  %Equal.sym(Nat, i, Nat.add(j, a), e) : {Me.Read(x, 1, U32.add(Ls.At(_), 1)) == Some{0} : Mu()}
  Equal.trans(Mu(), Me.Read(x, 1, U32.add(Ls.At(Nat.add(j, a)), 1)), Me.Read(v, 1, U32.add(Ls.At(Nat.add(j, a)), 1)), Some{0}, Equal.sym(Mu(), Me.Read(v, 1, U32.add(Ls.At(Nat.add(j, a)), 1)), Me.Read(x, 1, U32.add(Ls.At(Nat.add(j, a)), 1)), Tw.other(j, 960n, a, v, x, lt, f)), h2)

def highs(+y: Rt.Layout, +s: S.Space, +e: Nat, +nx: Nt.Wd, +v: Mm.Buffers, +x: Mm.Buffers, +b: Ro2.Based(y, s), +f: Qo.Frame(s, v, x), h: Pk.Highs(s, v)) -> Pk.Highs(Ro2.Grown(s, e, nx), x):
  match h:
    case Tuple{p, q}:
      +t = Ro2.Grown(s, e, nx)
      +sa = {Rs.grown.same(s, e, nx) : Go.Same(s, t)}
      %Equal.sym(Nat, S.Space.watch(t, 0n), S.Space.watch(s, 0n), Jp.watch(s, t, 0n, sa)) : Gc.And({Me.Read(x, 1, U32.add(Ls.At(Nat.sub(_, 1n)), 1)) == Some{0} : Mu()}, {Me.Read(x, 1, U32.add(Ls.At(S.Space.watch(t, 958n)), 1)) == Some{0} : Mu()})
      %Equal.sym(Nat, S.Space.watch(t, 958n), S.Space.watch(s, 958n), Jp.watch(s, t, 958n, sa)) : Gc.And({Me.Read(x, 1, U32.add(Ls.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1)) == Some{0} : Mu()}, {Me.Read(x, 1, U32.add(Ls.At(_), 1)) == Some{0} : Mu()})
      (upper(s, v, x, 0n, {==}, Nat.sub(S.Space.watch(s, 0n), 1n), Ro2.first.is(y, s, b), f, p), upper(s, v, x, 959n, {==}, S.Space.watch(s, 958n), Ro2.second.is(y, s, b), f, q))

# The parked program
# ------------------

# what the turn of the first lane gives, for the lemmas below
def Pass(+g: N.Prog, +rs: Re.Recs(), +ks: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Re.Room(N.Prog.two(g)), Gc.And(Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), Ap.Of(ss, 0n, s))), Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), Gc.And(N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w))),
    Gc.And(Gc.And(Sa.Keeps(Re.Zones(g, 0n, Qo.Bare(m, shown, notes), rs, Qz.Links(), Nil{}), u, w), Sa.Keeps(Qh.Zones(0n, N.Prog.two(g), ks), u, w)), Re.Step(g, 0n, rs, Qz.Links(), Nil{}, S.Cells{m, shown, notes, ss}, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 0n, s, e, nx), u, w))))

def root(+g: N.Prog, +rs: Re.Recs(), +ks: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers, +vx: S.View.of(w, 0n, N.Prog.two(g), x), +ids: Nats(), +hs: Re.Recs.harmless(rs, ids, u), +said: Nats(),
  +id: Nat, +o: S.Offer, +r: Nc0.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, +iz: S.Yes(S.Nats.has(ids, id)), +ie: Ta.In(S.Entries.ids(es), ids), +v: Mm.Buffers, +vv: S.View.of(u, 0n, N.Prog.two(g), v), p: Pass(g, rs, ks, m, shown, notes, ss, s, e, nx, u, w),
  a1: S.Record.at(S.Cells{m, shown, notes, ss}, id, S.Offer.frame(o), fs), a2: S.Records.at(es, S.Cells{m, shown, notes, ss}), +a: N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, notes, ss}, s, v)) -> N.Task.parks(g, said, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 0n, s, e, nx), w, S.Task{None{}, S.Hand.parks{}, S.Point.waits{id, o, r, fs}, es}):
  match p:
    case Tuple{Tuple{+ro, Tuple{+ws, +of}}, Tuple{Tuple{+fine, Tuple{+re, +rn}}, Tuple{Tuple{+kb, +th}, +st}}}:
      +two = N.Prog.two(g)
      +y = N.Prog.layout(g)
      +t = Ro2.Grown(s, e, nx)
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      +k = {S.Puts.on(To.Puts(rs), S.Puts.on(Ro2.Zeros(Ro2.First(s)), m)) : H.Mem()}
      +s2 = P.Lanes.put(ss, 0n, t)
      +sv = {Ta.shared(u, 0n, two, v, vv) : Sc.Shared.same(v, u)}
      +sx = {Ta.shared(w, 0n, two, x, vx) : Sc.Shared.same(x, w)}
      +ev = {Hd.one(v, u, sv) : Sc.Buffer.same(v, u, 1)}
      +ex = {Hd.one(x, w, sx) : Sc.Buffer.same(x, w, 1)}
      +h = {Rw.setting(g, 0n, rs, Qz.Links(), Nil{}, m, shown, notes, ss, k, shown, notes, s2, u, w, st, re) : Ta.Setting(g, 0n, rs, Qz.Links(), Nil{}, m, shown, notes, ss, k, shown, notes, s2, u, w)}
      +wo = Ta.world(g, 0n, rs, Qz.Links(), Nil{}, m, shown, notes, ss, k, shown, notes, s2, u, w, h)
      +fr = {Qo.frame.of(g, 0n, rs, m, shown, notes, ss, s, u, w, of, fine, rn, kb, Hd.parts(g, m, shown, notes, ss, u, fine, re)) : Qo.Frame(s, u, w)}
      +f = {Sn.move(Nat.double(960n), u, w, v, x, 1, Nat.double(Ro2.First(s)), ev, ex, fr) : Qo.Frame(s, v, x)}
      +b = {Ro2.based(y, s, ws, Rr2.space.fit(y, m, shown, notes, ss, 0n, s, of, fine)) : Ro2.Based(y, s)}
      (Ta.record(g, 0n, rs, Qz.Links(), Nil{}, m, shown, notes, ss, k, shown, notes, s2, u, w, ids, hs, id, S.Offer.frame(o), fs, h, iz, a1),
        (Ta.records(es, g, 0n, rs, Qz.Links(), Nil{}, m, shown, notes, ss, k, shown, notes, s2, u, w, ids, hs, h, ie, a2), (x, (vx, (t, (Ef.of(ss, 0n, t),
          Jp.view(g, 0n, rs, Qz.Links(), Nil{}, m, shown, notes, ss, k, shown, notes, s2, u, w, said, id, r, fs, es, s, t, v, x, wo, ev, ex, through(two, ks, u, w, v, x, 2, {==}, {==}, {==}, th, Hd.two(v, u, sv), Hd.two(x, w, sx)), through(two, ks, u, w, v, x, 3, {==}, {==}, {==}, th, Hd.three(v, u, sv), Hd.three(x, w, sx)),
            links(two, ks, u, w, v, x, (({==}, ro), (th, (vv, vx)))), Rs.grown.same(s, e, nx), highs(y, s, e, nx, v, x, b, f, Jq.highs.of(g, es, r, fs, id, said, cs, s, v, a)), a)))))))

# LEMMA
def parks(+g: N.Prog, +rs: Re.Recs(), +ks: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers, +vx: S.View.of(w, 0n, N.Prog.two(g), x), own: Maybe<&2, S.Own>, p: S.Point, +es: List<&2, S.Entry>, +said: Nats(),
  hs: Re.Recs.harmless(rs, S.Tasks.wants([S.Task{own, S.Hand.parks{}, p, es}]), u), +ps: Pass(g, rs, ks, m, shown, notes, ss, s, e, nx, u, w), a: N.Task.parks(g, said, S.Cells{m, shown, notes, ss}, u, S.Task{own, S.Hand.parks{}, p, es})) -> N.Task.parks(g, said, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 0n, s, e, nx), w, S.Task{own, S.Hand.parks{}, p, es}):
  match own p hs ps a:
    case None{} S.Point.waits{+id, +o, +r, +fs} +hs Tuple{Tuple{+ro, Tuple{+ws, +of}}, +more} Tuple{r1, Tuple{r2, Tuple{+v, Tuple{+vo, Tuple{+t, Tuple{+ot, a}}}}}}:
      +more2 = {List.append(&2, Nat, S.Entries.ids(es), Nil{}) : Nats()}
      +ids = {Con{id, more2} : Nats()}
      +al = {Rw.in.all(ids) : Ta.In(ids, ids)}
      +q = {Jl.some.eq(s, t, S.Spaces.of(ss, 0n), of, ot) : {t == s : S.Space}}
      root(g, rs, ks, m, shown, notes, ss, s, e, nx, u, w, x, vx, ids, hs, said, id, o, r, fs, es, K.p2.fst(S.Yes(S.Nats.has(ids, id)), Ta.In(more2, ids), al), K.p2.fst(Ta.In(S.Entries.ids(es), ids), Ta.In(Nil{}, ids), Rw.in.left(S.Entries.ids(es), Nil{}, ids, K.p2.snd(S.Yes(S.Nats.has(ids, id)), Ta.In(more2, ids), al))), v, vo, ((ro, (ws, of)), more), r1, r2, (%q : N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, notes, ss}, _, v); a))
    case None{} S.Point.call{_} _ _ no:
      match no:
    case Some{_} _ _ _ no:
      match no:

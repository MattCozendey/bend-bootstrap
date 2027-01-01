import Base
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/passes.bend as Pa
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_count.bend as Bc
import ./lanes_behind_ends.bend as Be2
import ./lanes_entries_tasked.bend as Et
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Ln
import ./lanes_lane_quiet.bend as Lq
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk

# From the call behind a jump that changes the entries to the end of the pass
# ===========================================================================
#
# As ./lanes_behind_ends.bend, with the entries es and the offers said sd before the jump, and gs and sd2 behind it. LEMMA goes: the rest of the pass may halt the others, get ready or show. LEMMA taken: the jump took a value or another work
# (Taken is 1), so Known.fn of ./lanes_lane_call.bend is False and nothing of this comes: the pass is the quiet end


def Es() -> Data:
  List<&2, S.Entry>

def Ts() -> Data:
  List<&2, S.Task>

def Sds() -> Data:
  List<&2, S.Said>

def Mst() -> Data:
  Maybe<&2, Me.St>

# The cells and the tasks over both parts
# ---------------------------------------

def ends(+h: L.Here, +u: Me.St, +w: Me.St, +y: Me.St, +z2: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Ts(), +ys: Ts(), +sd: Sds(), +sd2: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +sb: Et.Sub(S.Entries.ids(gs), S.Entries.ids(es)), +b2: S.All, +i2: N.Far, +f: Be2.Front(h, cs, ds),
  +o: S.All.once(Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)), k: Sk.Ends(h, Some{ds}, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), w, y, z2, b2, i2)) -> Sk.Ends(h, Some{cs}, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), u, y, z2, b2, i2):
  match k:
    case Tuple{+v, Tuple{Tuple{a, t}, Inl{Tuple{n, tk}}}}:
      (v, ((a, Be2.turned(v, h, C.St.bs(u), C.St.bs(w), cs, ds, f, t)), Inl{(n, Et.tasked(xs, ys, L.Here.l(h), own, c, e, es, gs, sb, cs, ds, N.All.tasks(b2), Be2.front.notes(h, cs, ds, f), Bc.once.of(xs, L.Here.l(h), own, e, gs, ys, sd2, ck, o), tk))}))
    case Tuple{+v, Tuple{Tuple{a, t}, Inr{n}}}:
      (v, ((a, Be2.turned(v, h, C.St.bs(u), C.St.bs(w), cs, ds, f, t)), Inr{n}))

# The rest of the pass may do more
# --------------------------------

def more(+h: L.Here, +z: Me.St, +u: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Ts(), +ys: Ts(), +sd: Sds(), +sd2: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +sb: Et.Sub(S.Entries.ids(gs), S.Entries.ids(es)), +f: Be2.Front(h, cs, ds), +o: S.All.once(Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)),
  g: Ln.After.at(h, z, ds, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), w)) -> Be2.Goes.on(h, z, u, cs, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck)):
  (+y, (+z2, (+b2, (+i2, (me, (+r, +k)))))) = g
  (y, (z2, (b2, (i2, (me, (r, ends(h, u, w, y, z2, cs, ds, xs, ys, sd, sd2, ck, own, c, e, es, gs, sb, b2, i2, f, o, k)))))))

# LEMMA. z: the state behind the operation, w: what the lane would save there, u: what it saves before the pass
def goes(+h: L.Here, +x: Me.St, +u: Me.St, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Ts(), +ys: Ts(), +sd: Sds(), +sd2: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +sb: Et.Sub(S.Entries.ids(gs), S.Entries.ids(es)), +i: N.Far, +bd: Lc.Bound(h), +run: L.Var(x, Ma.Run(), 1),
  +er: {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.After.code(), L.Here.n(h), z) : Mst()}, +on: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +f: Be2.Front(h, cs, ds), +o: S.All.once(Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)), q: Ln.Called.at(Lc.After.code(), h, z, ds, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), i, w),
  kn: M.Knows(L.Here.t(h)), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at()) -> Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  Be2.join(h, x, z, u, cs, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), run, er, more(h, z, u, w, cs, ds, xs, ys, sd, sd2, ck, own, c, e, es, gs, sb, f, o,
    Be2.after(L.Is(G.Due(), L.Here.n(h), z), h, z, w, cs, ds, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), i, bd, f, q, kn, on, {==}, halts, wants, shows)))

# The quiet end
# -------------

def taken.of(+h: L.Here, +x: Me.St, +u: Me.St, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Ts(), +ys: Ts(), +sd: Sds(), +sd2: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +sb: Et.Sub(S.Entries.ids(gs), S.Entries.ids(es)), +i: N.Far, +run: L.Var(x, Ma.Run(), 1),
  +er: {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.Quiet.code(), L.Here.n(h), z) : Mst()}, +f: Be2.Front(h, cs, ds), +o: S.All.once(Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)), me: N.Means(L.Here.t(h), Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)),
  +op: Ln.Called.open(h, z, ds, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), i, w), q: Be2.Quiet(h, z, w)) -> Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  (+y, (+r, (+k, +sv))) = q
  +b = {Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck) : S.All}
  (0n, (y, (w, (b, (i, (me, (Lq.pass.one(L.Here.n(h), x, y, (1, (run, {==})), Equal.trans(Mst(), L.Run(Pa.Pass(), L.Here.n(h), x), L.Does(Lc.Quiet.code(), L.Here.n(h), z), Some{y}, er, r)),
    ends(h, u, w, y, w, cs, ds, xs, ys, sd, sd2, ck, own, c, e, es, gs, sb, b, i, f, o, Be2.quiet.ends(h, z, y, w, ds, b, i, k, sv, op, Be2.self.turned(h, C.St.bs(w), cs, ds, f), Be2.open.with(h, z, ds, b, i, w, op))))))))))

# LEMMA. z: the state where the quiet end begins
def taken(+h: L.Here, +x: Me.St, +u: Me.St, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Ts(), +ys: Ts(), +sd: Sds(), +sd2: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +sb: Et.Sub(S.Entries.ids(gs), S.Entries.ids(es)), +i: N.Far, +bd: Lc.Bound(h), +run: L.Var(x, Ma.Run(), 1),
  +er: {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.Quiet.code(), L.Here.n(h), z) : Mst()}, +f: Be2.Front(h, cs, ds), +o: S.All.once(Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)), q: Ln.Called.at(Lc.Quiet.code(), h, z, ds, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), i, w)) -> Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  (me, (_, (+v, (+r, +op)))) = q
  taken.of(h, x, u, z, w, cs, ds, xs, ys, sd, sd2, ck, own, c, e, es, gs, sb, i, run, er, f, o, me, op, Be2.ready(Lc.Quiet.code(), h, z, w, ds, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), i, bd, v, r, op, {==}))

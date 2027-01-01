import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/passes.bend as Pa
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_count.bend as Bc
import ./lanes_behind_ends.bend as Be2
import ./lanes_boots.bend as Bo
import ./lanes_entries_tasked.bend as Et
import ./lanes_inside_law.bend as I
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Ln
import ./lanes_lane_quiet.bend as Lq
import ./lanes_main.bend as M
import ./lanes_next_opens.bend as Nx
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_taken_quiet.bend as Tq
import ./lanes_went.bend as We

# From the call behind a jump that changes the entries to the end of the pass
# ===========================================================================
#
# As ./lanes_behind_ends.bend, with the entries es and the offers said sd before the jump, and gs and sd2 behind it. LEMMA goes: the rest of the pass may halt the others, get ready or show. LEMMA taken: the jump took a value or another work
# (Taken is 1), so Known.fn of ./lanes_lane_call.bend is False and nothing of this comes: the pass is the quiet end (./lanes_taken_quiet.bend)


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

# the state that the lane saves there, as Called.open of ./lanes_lane_named.bend. It does not say that KF is the function of the next call: this is the one of the frame that got the value
def Opened(+h: L.Here, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St) -> Data:
  Gc.And(Gc.And(L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, C.St.bs(w)), Nx.Open.with(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, C.St.bs(w), ds)), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(w)),
    Gc.And(Bo.Sizes(L.Here.bs(h), C.St.bs(w)), Gc.And(Gc.And(We.Near(L.Here.most(h), i), L.Walked(True{}, L.Here.l(h), i)), L.Went.now(True{}, L.Here.t(h), L.Here.l(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), We.Seen(L.Here.two(h), b, C.St.bs(w)), We.Left(L.Here.most(h), i), C.St.bs(w))))))

def new.on(moved: Bool, +h: L.Here, +y: Me.St, +w: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +k: Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)), +sv: I.Saves(h, y, w), op: Opened(h, ds, b, i, w)) -> I.New(moved, h, y, w, b, i):
  match moved op:
    case True{} Tuple{Tuple{o, _}, Tuple{fi, Tuple{sz, Tuple{nw, wn}}}}:
      (k, (sv, (o, (fi, (sz, (nw, wn))))))
    case False{} Tuple{Tuple{o, _}, Tuple{fi, Tuple{sz, Tuple{Tuple{nr, _}, wn}}}}:
      (k, (sv, (o, (fi, (sz, ((nr, Unit{}), Inl{wn}))))))

def with.of(+h: L.Here, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St, op: Opened(h, ds, b, i, w)) -> Sk.With(Some{ds}, h, i, b, C.St.bs(w)):
  match op:
    case Tuple{Tuple{_, o}, _}:
      o

def ready.of(+h: L.Here, +z: Me.St, +w: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +bd: Lc.Bound(h), +v: Tq.Called.vars(Lc.Quiet.code(), h, z), +r: Ln.Called.runs(h, z, w), op: Opened(h, ds, b, i, w)) -> Tq.Quiet(h, z, w):
  match op:
    case Tuple{Tuple{o, _}, Tuple{fi, _}}:
      Tq.ready(h, z, w, bd, v, r, Lq.open.facts(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, C.St.bs(w), o), fi)

def quiet.ends(+h: L.Here, +y: Me.St, +w: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, r: Lq.Ready(h, y), +sv: I.Saves(h, y, w), +op: Opened(h, ds, b, i, w), +t: Sk.Turned(Some{ds}, Some{ds}, h, C.St.bs(w))) -> Sk.Ends(h, Some{ds}, b, w, y, w, b, i):
  match r:
    case Tuple{+st, Tuple{Tuple{+k, Tuple{+lo, +mo}}, Tuple{+wt, Inl{+run}}}}:
      (Some{ds}, ((with.of(h, ds, b, i, w, op), t), Inl{((Be2.works.on(h, y, st, run, (k, (lo, mo)), wt), new.on(False{}, h, y, w, ds, b, i, (k, lo), sv, op)), Inl{{==}})}))
    case Tuple{_, Tuple{Tuple{+k, Tuple{+lo, _}}, Tuple{_, Inr{+run}}}}:
      (Some{ds}, ((with.of(h, ds, b, i, w, op), t), Inr{(run, new.on(True{}, h, y, w, ds, b, i, (k, lo), sv, op))}))

def taken.of(+h: L.Here, +x: Me.St, +u: Me.St, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Ts(), +ys: Ts(), +sd: Sds(), +sd2: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +sb: Et.Sub(S.Entries.ids(gs), S.Entries.ids(es)), +i: N.Far, +run: L.Var(x, Ma.Run(), 1),
  +er: {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.Quiet.code(), L.Here.n(h), z) : Mst()}, +f: Be2.Front(h, cs, ds), +o: S.All.once(Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)), me: N.Means(L.Here.t(h), Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)),
  +op: Opened(h, ds, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), i, w), q: Tq.Quiet(h, z, w)) -> Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  (+y, (+r, (+k, +sv))) = q
  +b = {Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck) : S.All}
  (0n, (y, (w, (b, (i, (me, (Lq.pass.one(L.Here.n(h), x, y, (1, (run, {==})), Equal.trans(Mst(), L.Run(Pa.Pass(), L.Here.n(h), x), L.Does(Lc.Quiet.code(), L.Here.n(h), z), Some{y}, er, r)),
    ends(h, u, w, y, w, cs, ds, xs, ys, sd, sd2, ck, own, c, e, es, gs, sb, b, i, f, o, quiet.ends(h, y, w, ds, b, i, k, sv, op, Be2.self.turned(h, C.St.bs(w), cs, ds, f))))))))))

# LEMMA. z: the state where the quiet end begins
def taken(+h: L.Here, +x: Me.St, +u: Me.St, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Ts(), +ys: Ts(), +sd: Sds(), +sd2: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +sb: Et.Sub(S.Entries.ids(gs), S.Entries.ids(es)), +i: N.Far, +bd: Lc.Bound(h), +run: L.Var(x, Ma.Run(), 1),
  +er: {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.Quiet.code(), L.Here.n(h), z) : Mst()}, +f: Be2.Front(h, cs, ds), +o: S.All.once(Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)), me: N.Means(L.Here.t(h), Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)),
  +v: Tq.Called.vars(Lc.Quiet.code(), h, z), +r: Ln.Called.runs(h, z, w), +op: Opened(h, ds, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), i, w)) -> Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  taken.of(h, x, u, z, w, cs, ds, xs, ys, sd, sd2, ck, own, c, e, es, gs, sb, i, run, er, f, o, me, op, ready.of(h, z, w, ds, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), i, bd, v, r, op))

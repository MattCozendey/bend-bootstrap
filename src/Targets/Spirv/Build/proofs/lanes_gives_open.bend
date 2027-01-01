# A turn whose jump gives its value itself: the law of the kind
# ============================================================
#
# For the kinds gets and lates of ./lanes_lane.bend: Before takes the value of another lane (Deliver.last of ../../Machine/group.bend), the entries es become gs, and the lane goes on in the call e. LEMMA open: Open.law of ./lanes_behind_ground.bend
# from three open laws of the kind. Head.law: what the code does. Last.law: what the lane saves, the cells, and what the tasks say then. M.Right and N.Means are functions, so only one of the two can have them. Away.law: the kind comes only when the lane is on the way of a call

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/passes.bend as Pa
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_all.bend as Tl
import ./lanes_behind_ends.bend as Be2
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_law.bend as Bl
import ./lanes_entries_ends.bend as Ee
import ./lanes_entries_tasked.bend as Et
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Ln
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_pass_behind.bend as Pb
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_taken_pass.bend as Tp
import ./lanes_taken_quiet.bend as Tq

def Es() -> Data:
  List<&2, S.Entry>

def Sds() -> Data:
  List<&2, S.Said>

# What the kind shows
# -------------------

# z: the state behind Before, w: what the lane saves
def Head(+h: L.Here, +x: Me.St, +z: Me.St, +w: Me.St) -> Data:
  Gc.And(Gc.And(L.Var(x, Ma.Run(), 1), Hp.Ex(Pb.Jump, o => Hp.Ex(Me.St, x1 => Hp.Ex(Me.St, x2 => Tp.Steps(o, L.Here.n(h), x, x1, x2, z))))), Gc.And(Tq.Called.vars(Lc.Quiet.code(), h, z), Ln.Called.runs(h, z, w)))

# the lane is behind its jump, at the call e, with the entries gs, and the cells are ds
def Next(+h: L.Here, +w: Me.St, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +es: Es(), +e: Ss.Call, +gs: Es(), +sd2: Sds(), +ds: S.Cells, +i2: N.Far) -> Data:
  Gc.And(Et.Sub(S.Entries.ids(gs), S.Entries.ids(es)), Gc.And(Be2.Front(h, cs, ds), Ee.Opened(h, ds, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), i2, w)))

# LAW, open, of the kind
def Head.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+sd: Sds() -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space ->
    Lc.Bound(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> Bg.Ground(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), i, cs, xs, ys, own, c, es, s) -> Bf.Goes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)) -> Hp.Ex(Me.St, z => Hp.Ex(Me.St, w => Head(h, x, z, w)))

def End(+h: L.Here, +w: Me.St, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +es: Es()) -> Type:
  Sigma<&2, &1, Ss.Call, e => Sigma<&2, &1, Es(), gs => Sigma<&2, &1, Sds(), sd2 => Sigma<&2, &1, S.Cells, ds => Sigma<&2, &1, N.Far, i2 => N.Means(I.Tn(h), Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)) & Gc.And(S.All.once(Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck)), Next(h, w, cs, xs, ys, ck, own, es, e, gs, sd2, ds, i2))>>>>>

# LAW, open, of the kind
def Last.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+sd: Sds() -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space -> @+z: Me.St -> @+w: Me.St ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck)) -> Lc.Bound(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> Bg.Ground(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), i, cs, xs, ys, own, c, es, s) -> Bf.Goes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)) -> Head(h, x, z, w) -> End(h, w, cs, xs, ys, ck, own, es)

# LAW, open, of the kind: no turn of it comes on the two other ways
def Away.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+sd: Sds() -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space ->
    Lc.Bound(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> Bg.Ground(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), i, cs, xs, ys, own, c, es, s) ->
      Gc.Alt(Bf.Comes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)), Bf.Gathers(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x))) -> Empty

# The law
# -------

def stepped(+n: U32, +x: Me.St, +z: Me.St, h: Hp.Ex(Pb.Jump, o => Hp.Ex(Me.St, x1 => Hp.Ex(Me.St, x2 => Tp.Steps(o, n, x, x1, x2, z))))) -> {L.Run(Pa.Pass(), n, x) == L.Does(Lc.Quiet.code(), n, z) : Pb.End()}:
  match h:
    case Tuple{+o, Tuple{+x1, Tuple{+x2, s}}}:
      Tp.goes.on(o, n, x, x1, x2, z, s)

def last(+h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +sd: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +z: Me.St, +w: Me.St, +bd: Lc.Bound(h), hd: Head(h, x, z, w), y: End(h, w, cs, xs, ys, ck, own, es)) -> Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  match hd y:
    case Tuple{Tuple{+ru, +st}, Tuple{+v, +r}} Tuple{+e, Tuple{+gs, Tuple{+sd2, Tuple{+ds, Tuple{+i2, Tuple{me, Tuple{+o, Tuple{+sb, Tuple{+f, +op}}}}}}}}}:
      Ee.taken(h, x, u, z, w, cs, ds, xs, ys, sd, sd2, ck, own, c, e, es, gs, sb, i2, bd, ru, stepped(L.Here.n(h), x, z, st), f, o, me, v, r, op)

def ends(+q: L.Deed, last0: Last.law(q), +h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +sd: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck)), +bd: Lc.Bound(h), +dq: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +gr: Bg.Ground(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), i, cs, xs, ys, own, c, es, s), +on: Bf.Goes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)), hd: Hp.Ex(Me.St, z => Hp.Ex(Me.St, w => Head(h, x, z, w)))) -> Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  match hd:
    case Tuple{+z, Tuple{+w, +k}}:
      last(h, x, u, i, cs, xs, ys, sd, ck, own, c, es, s, z, w, bd, k, last0(h)(x)(u)(i)(cs)(xs)(ys)(sd)(ck)(own)(c)(es)(s)(z)(w)(ri)(me)(bd)(dq)(gr)(on)(k))

def way(+q: L.Deed, head: Head.law(q), last0: Last.law(q), away: Away.law(q), +h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +sd: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck)), +bd: Lc.Bound(h), +dq: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +gr: Bg.Ground(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), i, cs, xs, ys, own, c, es, s), on: Bf.On(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x))) -> Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  match on:
    case Inl{+on}:
      ends(q, last0, h, x, u, i, cs, xs, ys, sd, ck, own, c, es, s, ri, me, bd, dq, gr, on, head(h)(x)(u)(i)(cs)(xs)(ys)(sd)(ck)(own)(c)(es)(s)(bd)(dq)(gr)(on))
    case Inr{o}:
      Empty.absurd(Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}), away(h)(x)(u)(i)(cs)(xs)(ys)(sd)(ck)(own)(c)(es)(s)(bd)(dq)(gr)(o))

def named(+q: L.Deed, head: Head.law(q), last0: Last.law(q), away: Away.law(q), +ts: St.Ts(), +h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +sd: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +e: {ts == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), S.All{ts, sd, ck}), +bd: Lc.Bound(h), +dq: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +gr: Bg.Ground(h, x, u, S.All{ts, sd, ck}, i, cs, xs, ys, own, c, es, s)) -> Sk.Goes(h, x, u, S.All{ts, sd, ck}, Some{cs}):
  +g2 = {(%e : Bg.Ground(h, x, u, S.All{_, sd, ck}, i, cs, xs, ys, own, c, es, s); gr) : Bg.Ground(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s)}
  %Equal.sym(St.Ts(), ts, Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), e) : Sk.Goes(h, x, u, S.All{_, sd, ck}, Some{cs})
  way(q, head, last0, away, h, x, u, i, cs, xs, ys, sd, ck, own, c, es, s, ri, (%e : N.Means(I.Tn(h), S.All{_, sd, ck}); me), bd, dq, g2, Bl.on.of(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s, g2))

def opened(+q: L.Deed, head: Head.law(q), last0: Last.law(q), away: Away.law(q), +h: L.Here, +x: Me.St, +u: Me.St, a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +bd: Lc.Bound(h), +dq: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Sk.Goes(h, x, u, a, Some{cs}):
  match a me gr:
    case S.All{+ts, +sd, +ck} me +gr:
      named(q, head, last0, away, ts, h, x, u, i, cs, xs, ys, sd, ck, own, c, es, s, Bl.tasks.of(h, x, u, S.All{ts, sd, ck}, i, cs, xs, ys, own, c, es, s, gr), ri, me, bd, dq, gr)

# LEMMA
def open(+q: L.Deed, head: Head.law(q), last0: Last.law(q), away: Away.law(q)) -> Bg.Open.law(q):
  h => x => u => a => i => cs => xs => ys => own => c => es => s => ri => me => bd => _ => dq => gr => opened(q, head, last0, away, h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, dq, gr)

# THE KINDS
def gets(head: Head.law(L.Deed.gets{}), last0: Last.law(L.Deed.gets{}), away: Away.law(L.Deed.gets{})) -> Bg.Open.law(L.Deed.gets{}):
  open(L.Deed.gets{}, head, last0, away)

def lates(head: Head.law(L.Deed.lates{}), last0: Last.law(L.Deed.lates{}), away: Away.law(L.Deed.lates{})) -> Bg.Open.law(L.Deed.lates{}):
  open(L.Deed.lates{}, head, last0, away)

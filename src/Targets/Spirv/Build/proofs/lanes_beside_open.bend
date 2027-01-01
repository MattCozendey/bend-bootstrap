# A turn that changes the entries and then jumps: the law of the kind beside
# =========================================================================
#
# The lane comes to the call beside and runs it itself, or its entry goes away (Beside of ../../Machine/group.bend). Then the jump is done as one lane does it, and the rest of the pass may halt the others, get ready or show.
# LEMMA open: Open.law of ./lanes_behind_ground.bend from three open laws of the kind, as ./lanes_gives_open.bend, and from the laws of what comes behind a known jump (Halts.at, Wants.at, Shows.at of ./lanes_lane_named.bend)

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
import ./lanes_gives_open.bend as Go
import ./lanes_inside_step.bend as St
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Ln
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk

def Es() -> Data:
  List<&2, S.Entry>

def Sds() -> Data:
  List<&2, S.Said>

# What the kind shows
# -------------------

# z: the state behind the jump, w: what the lane would save there
def Head(+h: L.Here, +x: Me.St, +z: Me.St) -> Data:
  Gc.And(L.Var(x, Ma.Run(), 1), Gc.And({L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.After.code(), L.Here.n(h), z) : Maybe<&2, Me.St>}, {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}))

# the lane is at the call e, with the entries gs, and the cells are ds
def End(+h: L.Here, +z: Me.St, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +es: Es()) -> Type:
  Sigma<&2, &1, Ss.Call, e => Sigma<&2, &1, Es(), gs => Sigma<&2, &1, Sds(), sd2 => Sigma<&2, &1, S.Cells, ds => Sigma<&2, &1, N.Far, i2 => Sigma<&2, &1, Me.St, w =>
    Ln.Called.at(Lc.After.code(), h, z, ds, Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck), i2, w) & Gc.And(Et.Sub(S.Entries.ids(gs), S.Entries.ids(es)), Gc.And(Be2.Front(h, cs, ds), S.All.once(Be2.With(xs, L.Here.l(h), own, e, gs, ys, sd2, ck))))>>>>>>

# LAW, open, of the kind
def Head.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+sd: Sds() -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space ->
    Lc.Bound(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> Bg.Ground(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), i, cs, xs, ys, own, c, es, s) -> Bf.Goes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)) -> Hp.Ex(Me.St, z => Head(h, x, z))

# LAW, open, of the kind
def Last.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+sd: Sds() -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space -> @+z: Me.St ->
    N.Means(I.Tn(h), Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck)) -> Lc.Bound(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> Bg.Ground(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), i, cs, xs, ys, own, c, es, s) -> Bf.Goes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)) -> Head(h, x, z) -> End(h, z, cs, xs, ys, ck, own, es)

# The law
# -------

def last(halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +sd: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +z: Me.St, +bd: Lc.Bound(h), kn: M.Knows(L.Here.t(h)), hd: Head(h, x, z), y: End(h, z, cs, xs, ys, ck, own, es)) -> Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  match hd y:
    case Tuple{+ru, Tuple{+er, +on}} Tuple{+e, Tuple{+gs, Tuple{+sd2, Tuple{+ds, Tuple{+i2, Tuple{+w, Tuple{ca, Tuple{+sb, Tuple{+f, +o}}}}}}}}}:
      Ee.goes(h, x, u, z, w, cs, ds, xs, ys, sd, sd2, ck, own, c, e, es, gs, sb, i2, bd, ru, er, on, f, o, ca, kn, halts, wants, shows)

def knows(t: N.Turn, h: M.Right(t)) -> M.Knows(t):
  match t h:
    case N.Turn{+g, +q, +s, _, _, _} Tuple{_, Tuple{_, k}}:
      k

def ends(+q: L.Deed, last0: Last.law(q), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +sd: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck)), +bd: Lc.Bound(h), +dq: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +gr: Bg.Ground(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), i, cs, xs, ys, own, c, es, s), +on: Bf.Goes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)), hd: Hp.Ex(Me.St, z => Head(h, x, z))) -> Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  match hd:
    case Tuple{+z, +k}:
      last(halts, wants, shows, h, x, u, i, cs, xs, ys, sd, ck, own, c, es, s, z, bd, knows(I.Tn(h), ri), k, last0(h)(x)(u)(i)(cs)(xs)(ys)(sd)(ck)(own)(c)(es)(s)(z)(me)(bd)(dq)(gr)(on)(k))

def way(+q: L.Deed, head: Head.law(q), last0: Last.law(q), away: Go.Away.law(q), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +sd: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck)), +bd: Lc.Bound(h), +dq: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +gr: Bg.Ground(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), i, cs, xs, ys, own, c, es, s), on: Bf.On(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x))) -> Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  match on:
    case Inl{+on}:
      ends(q, last0, halts, wants, shows, h, x, u, i, cs, xs, ys, sd, ck, own, c, es, s, ri, me, bd, dq, gr, on, head(h)(x)(u)(i)(cs)(xs)(ys)(sd)(ck)(own)(c)(es)(s)(bd)(dq)(gr)(on))
    case Inr{o}:
      Empty.absurd(Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}), away(h)(x)(u)(i)(cs)(xs)(ys)(sd)(ck)(own)(c)(es)(s)(bd)(dq)(gr)(o))

def named(+q: L.Deed, head: Head.law(q), last0: Last.law(q), away: Go.Away.law(q), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +ts: St.Ts(), +h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +sd: Sds(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +e: {ts == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), S.All{ts, sd, ck}), +bd: Lc.Bound(h), +dq: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +gr: Bg.Ground(h, x, u, S.All{ts, sd, ck}, i, cs, xs, ys, own, c, es, s)) -> Sk.Goes(h, x, u, S.All{ts, sd, ck}, Some{cs}):
  +g2 = {(%e : Bg.Ground(h, x, u, S.All{_, sd, ck}, i, cs, xs, ys, own, c, es, s); gr) : Bg.Ground(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s)}
  %Equal.sym(St.Ts(), ts, Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), e) : Sk.Goes(h, x, u, S.All{_, sd, ck}, Some{cs})
  way(q, head, last0, away, halts, wants, shows, h, x, u, i, cs, xs, ys, sd, ck, own, c, es, s, ri, (%e : N.Means(I.Tn(h), S.All{_, sd, ck}); me), bd, dq, g2, Bl.on.of(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s, g2))

def opened(+q: L.Deed, head: Head.law(q), last0: Last.law(q), away: Go.Away.law(q), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +h: L.Here, +x: Me.St, +u: Me.St, a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +bd: Lc.Bound(h), +dq: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Sk.Goes(h, x, u, a, Some{cs}):
  match a me gr:
    case S.All{+ts, +sd, +ck} me +gr:
      named(q, head, last0, away, halts, wants, shows, ts, h, x, u, i, cs, xs, ys, sd, ck, own, c, es, s, Bl.tasks.of(h, x, u, S.All{ts, sd, ck}, i, cs, xs, ys, own, c, es, s, gr), ri, me, bd, dq, gr)

# LEMMA
def open(+q: L.Deed, head: Head.law(q), last0: Last.law(q), away: Go.Away.law(q), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at()) -> Bg.Open.law(q):
  h => x => u => a => i => cs => xs => ys => own => c => es => s => ri => me => bd => _ => dq => gr => opened(q, head, last0, away, halts, wants, shows, h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, dq, gr)

# THE KIND
def beside(head: Head.law(L.Deed.beside{}), last0: Last.law(L.Deed.beside{}), away: Go.Away.law(L.Deed.beside{}), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at()) -> Bg.Open.law(L.Deed.beside{}):
  open(L.Deed.beside{}, head, last0, away, halts, wants, shows)

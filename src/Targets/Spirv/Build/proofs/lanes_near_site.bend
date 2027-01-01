# Where the walk of a lane is, as data
# ====================================
#
# ./lanes_inside_goes.bend takes the walk of a lane apart into its cases, each with its own goal. Here the same walk gives its place as data, for a turn of any kind, and gives the meaning back.
# LEMMA walk, from Next.law of ./lanes_next_turn.bend: the lane is
#   on the way from its call c (Walk): its last entry is not below c (Deep), or the walk is at one of the places of There behind its last call d
#   or it comes to a call, or it is in a collection (Comes and Gathers of ./lanes_inside_before.bend)

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_bulk.bend as Bk
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_before.bend as Bf
import ./lanes_since_flag.bend as Sf
import ./lanes_here_state.bend as He
import ./lanes_here_thin.bend as Ht
import ./lanes_meets.bend as Mt
import ./lanes_block.bend as Bl
import ./lanes_next_turn.bend as Nx
import ./lanes_next_means.bend as Me2
import ./lanes_kept_rule.bend as Kr
import ./lanes_host_starts.bend as Hs
import ./lanes_behind_here.bend as Be
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_open.bend as Bo
import ./lanes_stands_watch.bend as Wtr
import ./lanes_stands_now.bend as No
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ./lanes_track.bend as Tr
import ./lanes_inside_goes.bend as Go

def Es() -> Data:
  List<&2, S.Entry>

def Spots() -> Data:
  List<&2, Gc.Spot>

# What is said
# ------------

# the last entry, or the own offer, is not below the call
def Deep(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es()) -> Data:
  Gc.Le(1n+List.length(&2, Fl.Frame, Bl.Call.below(c)), N.Entries.deep(es, S.Own.depth(own)))

# d: the last call of the walk, n blocks behind c, and the lane has the places p there
def Behind(+h: L.Here, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, now: Ah.Now, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat) -> Data:
  match now:
    case Ah.Now{+j, +z, +w, +t, +last}:
      Gc.And(Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n), Nx.There(Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), last, St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w))

def Site(+h: L.Here, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now) -> Data:
  Gc.Alt(Deep(own, c, es), Hp.Ex(Nat, pg => Hp.Ex(Mt.Pose, d => Hp.Ex(Bl.Where, p => Hp.Ex(Nat, n => Behind(h, own, c, es, s, k, at, now, pg, d, p, n))))))

def Ready(now: Ah.Now) -> Data:
  match now:
    case Ah.Now{_, _, +w, _, _}:
      S.Control.is(w, 0, 0)

def Walk(+h: L.Here, +x: Me.St, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space) -> Data:
  Hp.Ex(Ah.At, at => Hp.Ex(Ah.Now, now => Hp.Ex(Nt.Wd, k => Gc.And(Gc.And(Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at), Gc.And(Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, Bk.Of.machine(C.St.vs(x)), Bg.V0(h, x)), Ready(now))), Site(h, own, c, es, s, k, at, now)))))

def Where(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space) -> Data:
  Gc.Alt(Walk(h, x, own, c, es, cs, s), Gc.Alt(Bf.Comes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)), Bf.Gathers(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x))))

# The walk
# --------

def last.of(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, me: N.Means(I.Tn(h), a), +he: Go.Begun(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, pg),
  la: Nx.Last(Hs.Word.count(), last, St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), Bo.Pose(own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s), Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s), z, w, hs)) -> N.Means(I.Tn(h), a) & Site(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match la:
    case Tuple{+n, Tuple{+d, Tuple{+bt, Tuple{+sy, Tuple{+zd, Tuple{+vd, Tuple{+q, Tuple{+p, Tuple{+hw, Tuple{+on, +y}}}}}}}}}}:
      (me, Inr{(pg, (d, (p, (n, ((he, (hs, ((bt, sy), (zd, (vd, (q, (hw, on))))))), y)))))})

def found(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +lo: Me2.Low(own, es, Bl.Call.below(c)), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +eb: {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}, +he: Go.Begun(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, pg),
  f: Nx.Found(Hs.Word.count(), last, St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), Bo.Pose(own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s), Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s), z, w, hs)) -> N.Means(I.Tn(h), a) & Site(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match f:
    case Inl{n}:
      Go.near.at(N.Means(I.Tn(h), a) & Site(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), h, a, xs, ys, own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s, pg, eq, eb, lo, right, me, n)
    case Inr{+la}:
      last.of(h, x, u, a, i, cs, xs, ys, own, c, es, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, pg, me, he, la)

def walked(nx: Nx.Next.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +lo: Me2.Low(own, es, Bl.Call.below(c)), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +eb: {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}, +ct: S.Control.is(w, 0, 0),
  sn: Hp.Ex(Tr.Acts(), as => Sf.On(as, False{}, last, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, hs)), f: He.At(St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), c, k, Be.Mem(L.Here.l(h), m), s, Wtr.Trees(No.Kinds(own, c, es, ns)), x0, u0, Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s))) -> N.Means(I.Tn(h), a) & Site(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match sn f:
    case _ Inl{n}:
      Go.near.at(N.Means(I.Tn(h), a) & Site(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), h, a, xs, ys, own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s, pg, eq, eb, lo, right, me, n)
    case Tuple{+as, Tuple{+a1, Tuple{+b1, fl}}} Inr{+he}:
      found(h, x, u, a, i, cs, xs, ys, own, c, es, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, pg, right, me, lo, eq, eb, he, nx(Hs.Word.count())(last)(St.Prog(I.Tn(h)))(Go.Fx(h, pg))(L.Here.l(h))(Bo.Pose(own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s))(x0)(u0)(Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s))(as)(z)(w)(hs)(he)((a1, b1))(fl)(ct))

def split(nx: Nx.Next.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +ct: S.Control.is(w, 0, 0), +si: N.Since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs),
  b: Gc.And(Be.Stands(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), cs, L.Here.l(h), s, c, k, x0, u0, ks, own, es, ns, ms, Bg.Out(h, x), Be.Mem(L.Here.l(h), m)), {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}), d: Gc.Alt(Me2.Low(own, es, Bl.Call.below(c)), Deep(own, c, es))) -> N.Means(I.Tn(h), a) & Site(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match b d:
    case Tuple{Tuple{_, Tuple{+pg, he}}, +eb} Inl{+lo}:
      walked(nx, h, x, u, a, i, cs, xs, ys, own, c, es, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, pg, right, me, lo, eq, eb, ct, Sf.of.since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs, si), he)
    case _ Inr{+no}:
      (me, Inl{no})

# The state
# ---------

def noted(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, Bk.Of.machine(C.St.vs(x)), Bg.V0(h, x)), +ct: Ready(now), o: N.Means(I.Tn(h), a) & Site(h, own, c, es, s, k, at, now)) -> N.Means(I.Tn(h), a) & Where(h, x, u, a, i, cs, xs, ys, own, c, es, s):
  match o:
    case Tuple{me, +y}:
      (me, Inl{(at, (now, (k, ((sr, (go, ct)), y))))})

def begun(nx: Nx.Next.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, right: M.Right(I.Tn(h)), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +sz: Bg.Sized(h, x, u), +ln: Bg.Lane(h, x, u), +st: Bg.State(h, u, a, i, cs, xs, ys, own, c, es), +sa: Ah.Space.is(L.Here.l(h), cs, s),
  +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, Bk.Of.machine(C.St.vs(x)), Bg.V0(h, x)), +wo: Ah.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Bg.Out(h, x)),
  ms0: N.Means(I.Tn(h), a) & S.Call.suits(N.Prog.blocks(St.Prog(I.Tn(h))), c), b: Gc.And(N.Since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs), S.Control.is(w, 0, 0))) -> N.Means(I.Tn(h), a) & Where(h, x, u, a, i, cs, xs, ys, own, c, es, s):
  match ms0 b:
    case Tuple{me, +su} Tuple{+si, +ct}:
      noted(h, x, u, a, i, cs, xs, ys, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, sr, go, ct, split(nx, h, x, u, a, i, cs, xs, ys, own, c, es, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, right, me, eq, ct, si,
        Go.stands(h, x, u, a, i, cs, xs, ys, own, c, es, s, k, x0, u0, m, ks, hs, ns, ms, Ah.Now{j, z, w, t, last}, Bk.Of.machine(C.St.vs(x)), su, sz, ln, st, sa, sr, go, wo), Gm.le.or(N.Entries.deep(es, S.Own.depth(own)), List.length(&2, Fl.Frame, Bl.Call.below(c)))))

def at.of(nx: Nx.Next.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, at: Ah.At, now: Ah.Now, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +sz: Bg.Sized(h, x, u), +ln: Bg.Lane(h, x, u), +st: Bg.State(h, u, a, i, cs, xs, ys, own, c, es), +sa: Ah.Space.is(L.Here.l(h), cs, s),
  +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, Bk.Of.machine(C.St.vs(x)), Bg.V0(h, x)), +wo: Ah.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, at, Bg.Out(h, x))) -> N.Means(I.Tn(h), a) & Where(h, x, u, a, i, cs, xs, ys, own, c, es, s):
  match at now sr go wo:
    case Ah.At{+x0, +u0, +m, +ks, +hs, +ns, +ms} Ah.Now{+j, +z, +w, +t, +last} +sr +go +wo:
      begun(nx, h, x, u, a, i, cs, xs, ys, own, c, es, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, right, eq, sz, ln, st, sa, sr, go, wo, Go.suits(h, a, xs, ys, own, L.Here.l(h), c, es, eq, me),
        Go.way.now(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, Bk.Of.machine(C.St.vs(x)), Bg.V0(h, x), Go.control(L.Here.l(h), Bg.Two(h), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), C.St.bs(u), Go.lane.of(h, x, u, ln)), go))

def on(nx: Nx.Next.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +sz: Bg.Sized(h, x, u), +ln: Bg.Lane(h, x, u), +st: Bg.State(h, u, a, i, cs, xs, ys, own, c, es), +sa: Ah.Space.is(L.Here.l(h), cs, s), o: Bf.On(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x))) -> N.Means(I.Tn(h), a) & Where(h, x, u, a, i, cs, xs, ys, own, c, es, s):
  match o:
    case Inl{Tuple{+at, Tuple{+now, Tuple{+k, Tuple{Tuple{+sr, _}, Tuple{+go, +wo}}}}}}:
      at.of(nx, h, x, u, a, i, cs, xs, ys, own, c, es, s, k, at, now, right, me, eq, sz, ln, st, sa, sr, go, wo)
    case Inr{+y}:
      (me, Inr{y})

# LEMMA
def walk(nx: Nx.Next.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> N.Means(I.Tn(h), a) & Where(h, x, u, a, i, cs, xs, ys, own, c, es, s):
  match gr:
    case Tuple{Tuple{+sz, +ln}, Tuple{Tuple{+ol, Tuple{+op, +eq}}, Tuple{Tuple{Tuple{_, +sa}, _}, +o}}}:
      on(nx, h, x, u, a, i, cs, xs, ys, own, c, es, s, right, me, eq, sz, ln, (ol, (op, eq)), sa, o)

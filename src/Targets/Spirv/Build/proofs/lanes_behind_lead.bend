# The turn of the lane, from its head
# ===================================
#
# ./lanes_behind_open.bend starts from the turn of the lane on its view v. This starts from the head of that turn alone (Lead): it says a jump that is sure. LEMMA led: then the walk has a turn there (`begin` of ./lanes_behind_jump.bend), what this turn touches is the lane's own (./lanes_jump_rest.bend), and so the lane makes the same turn (./lanes_inside_seen.bend). Behind it stands what
# ./lanes_behind_op.bend says. The meaning of the program is given back.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_here.bend as Be
import ./lanes_behind_jump.bend as Ju
import ./lanes_behind_lane.bend as Bn
import ./lanes_behind_op.bend as Op
import ./lanes_behind_open.bend as Bo
import ./lanes_behind_sure.bend as Su
import ./lanes_block.bend as Bl
import ./lanes_follow_jump.bend as Fj
import ./lanes_follow_keeps.bend as Fk
import ./lanes_here_state.bend as He
import ./lanes_here_thin.bend as Ht
import ./lanes_host_starts.bend as Hs
import ./lanes_inside_head.bend as He2
import ./lanes_inside_seen.bend as Is
import ./lanes_jump_rest.bend as Jr
import ./lanes_jump_tasks.bend as J
import ./lanes_kept_rule.bend as Kr
import ./lanes_meets.bend as Mt
import ./lanes_next_means.bend as Me2
import ./lanes_next_turn.bend as Nx
import ./lanes_now.bend as N
import ./lanes_over_run.bend as Ov
import ./lanes_sprung.bend as Sp
import ./lanes_stands_now.bend as No
import ./lanes_stands_watch.bend as Wtr
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_walk_turn.bend as Wt

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Es() -> Data:
  List<&2, S.Entry>

# the head of a turn of the lane, and a jump that is sure: xs are the variables behind the head
def Heads(+v: Mm.Buffers, +vm: Vs(), +xs: Vs(), +x1: U32) -> Data:
  Gc.And(Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v), Gc.And(R.Is(N.Sure(), xs, v, x1), Gc.And({U32.is_ne(x1, 0) == True{} : Bool}, S.Vars.has(vm, Ma.Sp(), 1))))

# the place of the lane, as Turn of ./lanes_behind_open.bend, before its turn
def Lead(+j: Nat, +last: Bool, +g: N.Prog, +l: Nat, +n: Nat, +s: S.Space, +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs()) -> Data:
  Gc.And(Gc.And(N.Since(j, l, g, z, v0, zh, w, last, hh), Gc.And(S.Control.is(w, 0, 0), S.Control.is(v, 0, 0))), Gc.And(Gc.And(Wt.Sees(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), last, w, t, v), {W.Size(v, 0) == W.Size(w, 0) : Mu()}), Gc.And(Tr.From(N.Prog.two(g), vm, zh), Sp.Sprung(zh, v))))

# what comes out
def Led(+vm: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, v2 => Gc.And({Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}, Op.Jumped(ws, v2))))

# the lane makes the whole turn
def Ran(+vm: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, v2 => {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}))

# The word of the instruction
# ---------------------------

def fits(+two: Nat, +d: S.Cpu, +vm: Vs(), +xs: Vs(), +v: Mm.Buffers, fm: Tr.From(two, vm, d), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v)) -> La.Fits(xs):
  (+f, _) = fm
  Ov.fits.full(xs, Fj.head.full(vm, v, xs, v, f, hd))

# The turn
# --------

def done(+vm: Vs(), +v: Mm.Buffers, +xs: Vs(), +x1: U32, +two: Nat, +zh: S.Cpu, +fm: Tr.From(two, vm, zh), +cv: S.Control.is(v, 0, 0), +ws: Vs(), +v2: Mm.Buffers, h: Heads(v, vm, xs, x1), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}) -> Led(vm, v):
  match h:
    case Tuple{+hd, Tuple{+a, Tuple{+n, +sp}}}:
      (ws, (v2, (run, Op.jumped(two, vm, v, xs, ws, v2, x1, fits(two, zh, vm, xs, v, fm, hd), a, n, sp, cv, Equal.sym(Mu(), W.Size(v2, 0), W.Size(v, 0), Fk.run.size(vm, v, ws, v2, run, 0)), hd, run))))

# the head is a part of the turn
def head.of(+vm: Vs(), +v: Mm.Buffers, h: Ran(vm, v)) -> Hp.Ex(Vs(), xs => Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v)):
  match h:
    case Tuple{+ws, Tuple{+v2, +run}}:
      C.ran(Hp.Ex(Vs(), xs => Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v)), R.Run(Ks.Turn.head(), 0, 0, vm, v), xs => ds => R.Run(Ks.Turn.sw(), 0, 0, xs, ds), Me.St{ws, v2},
        Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vm, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vm, v), Some{Me.St{ws, v2}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vm, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vm, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vm, v)), run),
        +xs => +y => +h => _ => (xs, (%He2.still(vm, v, xs, y, h) : Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, _); h)))

def own.seen(+l: Nat, +y: Rt.Layout, +ks: Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +vm: Vs(), +v: Mm.Buffers, +u1: Mm.Buffers, +vs: Vs(), +ws: Vs(), +fm: Tr.From(two, vm, zh), +cv: S.Control.is(v, 0, 0), +hs: Sp.Sprung(zh, v),
  h: Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, v3 => Hp.Ex(Mm.Buffers, t3 => Is.Seen(l, y, ks, ys, n, s, two, w, t, vm, v, u1, vs, ws, us, v3, t3))))) -> Ran(vm, v):
  match h:
    case Tuple{+us, Tuple{+v3, Tuple{_, Tuple{+r, _}}}}:
      (us, (v3, r))

def own.turn(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +a: Mt.Pose, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +cs: S.Cells, +cv: S.Control.is(v, 0, 0), +se: Wt.Sees(l, N.Prog.layout(g), ks, ms, n, Nx.Pose.space(a), N.Prog.two(g), last, w, t, v), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +fm: Tr.From(N.Prog.two(g), vm, zh), +hs: Sp.Sprung(zh, v), +p: Bl.Where, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(),
  ow: Bn.Owned(n9, last, g, x, l, a, cs, zh, w, N.Prog.layout(g), ks, ms, n, Nx.Pose.space(a)), +wh: Bl.Where.is(l, N.Prog.layout(g), cs, Nx.Pose.space(a), p), h: Is.Saids(Kr.Rule(n9, x, p), N.Prog.two(g), last, zh, w, z1, u1, gs)) -> Ran(vm, v):
  match h:
    case Tuple{+vs, Tuple{+ws, Tuple{Tuple{+f, Tuple{+r, _}}, Tuple{_, Tuple{+may, Tuple{+rd, _}}}}}}:
      own.seen(l, N.Prog.layout(g), ks, ms, n, Nx.Pose.space(a), N.Prog.two(g), zh, w, t, vm, v, u1, vs, ws, fm, cv, hs,
        Is.seen(l, N.Prog.layout(g), ks, ms, n, Nx.Pose.space(a), N.Prog.two(g), last, zh, w, t, vm, v, u1, vs, ws, z0, f, fm, r, se, ow(p)(wh)(vs)(f)((Me.St{ws, u1}, r))(may)(rd)))

def led.turn(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +a: Mt.Pose, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +cs: S.Cells, +cv: S.Control.is(v, 0, 0), +se: Wt.Sees(l, N.Prog.layout(g), ks, ms, n, Nx.Pose.space(a), N.Prog.two(g), last, w, t, v), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +fm: Tr.From(N.Prog.two(g), vm, zh), +hs: Sp.Sprung(zh, v),
  ow: Bn.Owned(n9, last, g, x, l, a, cs, zh, w, N.Prog.layout(g), ks, ms, n, Nx.Pose.space(a)), h: Ju.Turn(n9, last, g, x, l, a, cs, zh, w)) -> Ran(vm, v):
  match h:
    case Tuple{+i, Tuple{+d, Tuple{+p, Tuple{+more, Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{Tuple{_, +wh}, Tuple{+st, Tuple{+y, _}}}}}}}}}}:
      own.turn(n9, last, g, x, a, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, vm, cs, cv, se, z0, fm, hs, p, z1, u1, gs, ow, wh, Is.said(Kr.Rule(n9, x, p), N.Prog.two(g), last, more, zh, w, z1, u1, gs, st, y))

def led.begun(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +pg: Nat, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +sp: Fl.Step, +ts: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), +cv: S.Control.is(v, 0, 0), +se: Wt.Sees(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), last, w, t, v), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +fm: Tr.From(N.Prog.two(g), vm, zh), +hs: Sp.Sprung(zh, v),
  ow: Bn.Owned(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, N.Prog.layout(g), ks, ms, n, s), h: Gc.Alt(Ju.Wrong(He.With(x, pg), Bo.Pose(own, c, es, ns, k, m, s)), Ju.Turn(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w))) -> Ran(vm, v) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es):
  match h:
    case Inl{+a}:
      Bo.wrong(Ran(vm, v) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), x, pg, sp, ts, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, a, q)
    case Inr{+b}:
      (led.turn(n9, last, g, He.With(x, pg), Bo.Pose(own, c, es, ns, k, m, s), l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, vm, Ht.Thin(l, m, ks, s), cv, se, z0, fm, hs, ow, b), q)

def led.here(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), +j: Nat, +pg: Nat, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +sp: Fl.Step, +ts: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), fr: Jr.Frees.law(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, ms, n, s), +b: Mt.Here(g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, Ht.Thin(l, m, ks, s)),
  h: Lead(j, last, g, l, n, s, ks, ms, z, v0, zh, w, hh, t, v, vm)) -> Ran(vm, v) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es):
  match h:
    case Tuple{Tuple{+sn, Tuple{+cw, +cv}}, Tuple{Tuple{+se, +z0}, Tuple{+fm, +hs}}}:
      +spr = {Su.sprung.to(zh, v, w, Su.code(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), last, w, t, v, se), hs) : Sp.Sprung(zh, w)}
      led.begun(n9, last, g, x, pg, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, vm, sp, ts, ys, ss, ck, own, c, es, ns, k, lo, q, cv, se, z0, fm, hs, Jr.owned(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, m, ks, zh, w, ms, n, big, spr, b, fr), Ju.begin(n9, nl, j, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, Ht.Thin(l, m, ks, s), zh, w, hh, b, sn, cw, spr))

def led.at(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), +j: Nat, +pg: Nat, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +sp: Fl.Step, +ts: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), fr: Jr.Frees.law(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, ms, n, s),
  ld: Lead(j, last, g, l, n, s, ks, ms, z, v0, zh, w, hh, t, v, vm), h: He.At(g, He.With(x, pg), l, c, k, m, s, Wtr.Trees(No.Kinds(own, c, es, ns)), z, v0, Ht.Thin(l, m, ks, s))) -> Ran(vm, v) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es):
  match h:
    case Inl{+a}:
      Bo.wrong(Ran(vm, v) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), x, pg, sp, ts, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, a, q)
    case Inr{+b}:
      led.here(n9, last, g, x, big, nl, j, pg, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, vm, sp, ts, ys, ss, ck, own, c, es, ns, k, lo, q, fr, b, ld)

# LEMMA: then the whole turn runs
def led(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +big: Gc.Le(Hs.Word.count(), n9), nl: Nx.Next.law(), +j: Nat, +cs: S.Cells, +out: Mm.Buffers, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +sp: Fl.Step, +ts: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), fr: @+pg: Nat -> Jr.Frees.law(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), zh, w, ms, n, s),
  ld: Lead(j, last, g, l, n, s, ks, ms, z, v0, zh, w, hh, t, v, vm), h: Be.Stands(g, x, cs, l, s, c, k, z, v0, ks, own, es, ns, ms, out, m)) -> Ran(vm, v) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es):
  match h:
    case Tuple{_, Tuple{+pg, +a}}:
      led.at(n9, last, g, x, big, nl, j, pg, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, vm, sp, ts, ys, ss, ck, own, c, es, ns, k, lo, q, fr(pg), ld, a)

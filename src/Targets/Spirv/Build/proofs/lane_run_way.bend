# From the input to the first call of the turn, in turns of the machine
# =====================================================================
#
# FACT first: from a lane before the first instruction of Rt.run, with the input in the memory, whatever the host answers, the machine comes to the first call of the turn that Flow comes to, in the heap of the lane; or Flow is stuck
# there, and the machine is before the return of none. From ./lane_first.bend and `way` of ../../Link/proofs/lane_ways.bend.
# coded: the function of this call has a code for its words (FACT coming of ./lane_next.bend, for a program that is never wrong).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/turn_begin.bend as Tb
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../Compiler/Select/proofs/own/deep.bend as Dp
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/last_runs.bend as Lr
import ../../../../Compiler/Select/proofs/own/begin_found.bend as Bf
import ../../../../Compiler/Select/proofs/own/begin_walk.bend as Bw
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/walk.bend as Hw
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/rel.bend as Lr9
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ins_turns.bend as Tu
import ../../Link/proofs/lane_ways.bend as Wa
import ./lane/sim_spec.bend as Ss9Q
import ./lane_open.bend as Lo
import ./lane_next.bend as Nx
import ./lane_first.bend as Lf
import ./lane_done_way.bend as Dw
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_runs.bend as Ru

def Words() -> Data:
  List<&2, Nt.Wd>

def Funs() -> Data:
  List<&2, Nt.Fun>

# the machine comes to the function f with the words ws, in the state s
def There(+a: Dw.Begin, +q: Nat, +f: Nt.Fn, +ws: Words(), +s: Nt.State) -> Data:
  Dw.End(a, Wk.Aim.stop{P.Stop{q, f, ws, s}})

# the first call c of the turn that starts with f and i has a code, for each word list that a lane may give it
def Coded(+x: Ss.Fix, +fs: Funs(), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Type:
  @+c: Ss.Call -> @+o: Ss.Go -> @+ws: Words() -> @+ow: Ow.Own -> @+h: Ss.Here -> {Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step} -> {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o, c)) ->
    SsQ.Here.all(ow, h, Ss.Call.trees(c), ws) -> Nx.Has(fs, Ss.Call.fn(c), ws)

# the lane at its first call, h1: the heap there. Or both are stuck
def First(+T: Dw.Begin, +l: Ls.Lane(), +x: Ss.Fix, +us: Words(), +r: Gc.Regs, +pg: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Data:
  Gc.Alt(Gc.And({Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == Fl.Step.stuck{} : Fl.Step}, Hp.Ex(Nt.State, s => Dw.Last(T, Nt.Status.none(), s))),
    Hp.Ex(Ss.Call, c => Hp.Ex(Nat, q => Hp.Ex(Words(), ws => Hp.Ex(Ss.Here, h => Hp.Ex(Ss.Here, h1 => Gc.And({Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step},
      Gc.And(There(T, q, Ss.Call.fn(c), ws, SsQ.Here.state(Lf.Here.now(l, r, pg, us, h), h1)), Gc.And(Lf.Here.rest(Lr.With(l, r, pg, us), h),
        Gc.And(SsQ.Here.tight(Lf.Here.now(l, r, pg, us, h), x, h1), Gc.And(SsQ.Here.all(Lf.Here.now(l, r, pg, us, h), h1, Ss.Call.trees(c), ws), Ss.T(SgQ.Call.good(Lf.Here.now(l, r, pg, us, h), c)))))))))))))

def now.state(+l: Ls.Lane(), +r: Gc.Regs, +pg: Nat, +us: Words(), h: Ss.Here) -> {SsQ.Here.state(Lr.With(l, r, pg, us), h) == SsQ.Here.state(Lf.Here.now(l, r, pg, us, h), h) : Nt.State}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def stuck.last(+n: Nat, +c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs(), +w: Nt.Wd, +t: Nt.State, e: {Leg.run(n, c, ls, s, fs) == Leg.done(w, t) : Nt.Res}) -> {Nt.Ins.run(n, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}:
  Equal.trans(Nt.Res, Nt.Ins.run(n, c, ls, s, fs), Leg.Last(Leg.run(n, c, ls, s, fs), fs), Nt.Res.ret{w, t}, Leg.last(n, c, ls, s, fs), (%Equal.sym(Nt.Res, Leg.run(n, c, ls, s, fs), Leg.done(w, t), e) : {Leg.Last(_, fs) == Nt.Res.ret{w, t} : Nt.Res}; {==}))

# The run
# -------

def N(+i: List<&2, Word(8n)>) -> Nat:
  Nat.add(Lf.Steps(i), 1n)

# what a run of these steps comes to, the machine comes to
def Goes(+T: Dw.Begin, +i: List<&2, Word(8n)>, +a: Nat, +s: Nt.State, +fs: Funs()) -> Type:
  @+e: Wk.Aim -> Wa.Natural(e, N(i), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(i)), s, fs) -> Dw.End(T, e)

def called(+T: Dw.Begin, +l: Ls.Lane(), +x: Ss.Fix, +us: Words(), +fs: Funs(), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +a: Nat, +w: Nt.Wd, +h: Ss.Here, +rest: Lf.Here.rest(Lr.With(l, r, Hp.Eng.pages(g), us), h), +c: Ss.Call, +step: {Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step},
  +q: Nat, +eq: {1n == 1n+q : Nat}, +o: Ss.Go, +ws: Words(), +h1: Ss.Here, +er: {Leg.run(1n, Ts.Turn.code(), [w], SsQ.Here.state(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h), h), fs) == Ss9Q.Go.leg(q, o, ws, SsQ.Here.state(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h), h1)) : Nt.Res}, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>},
  +tight: SsQ.Here.tight(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h), x, h1), +all: SsQ.Here.all(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h), h1, Ss.Call.trees(c), ws), +good: Ss.T(SgQ.Call.good(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h), c)), has: Nx.Has(fs, Ss.Call.fn(c), ws),
  pass: (@+p: Nat -> @+g2: P.Stop -> P.Passes(p, Ts.Turn.code(), [w], SsQ.Here.state(Lr.With(l, r, Hp.Eng.pages(g), us), h), fs, g2) -> P.Passes(Nat.add(Lf.Steps(i), p), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(i)), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs, g2)),
  go: Goes(T, i, a, Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs)) -> First(T, l, x, us, r, Hp.Eng.pages(g), f, i):
  (+b, code) = has
  +pg = Hp.Eng.pages(g)
  +s = Ow.state(Lr.With(l, r, pg, us), m, r, g)
  +s1 = SsQ.Here.state(Lr.With(l, r, pg, us), h)
  +s2 = SsQ.Here.state(Lf.Here.now(l, r, pg, us, h), h1)
  Inr{(c, (q, (ws, (h, (h1, (step, ((go(Wk.Aim.stop{P.Stop{q, Ss.Call.fn(c), ws, s2}})((%Equal.sym(Nat, 1n, 1n+q, eq) : P.Passes(Nat.add(Lf.Steps(i), _), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(i)), s, fs, P.Stop{q, Ss.Call.fn(c), ws, s2});
    Lf.comes(fs, i, a, w, s, s1, q, o, Ss.Call.fn(c), ws, s2, b, names, code, (%eq : {Leg.run(_, Ts.Turn.code(), [w], s1, fs) == Ss9Q.Go.leg(q, o, ws, s2) : Nt.Res}; (%Equal.sym(Nt.State, s1, SsQ.Here.state(Lf.Here.now(l, r, pg, us, h), h), now.state(l, r, pg, us, h)) : {Leg.run(1n, Ts.Turn.code(), [w], _, fs) == Ss9Q.Go.leg(q, o, ws, s2) : Nt.Res}; er)), pass)))),
      (rest, (tight, (all, good))))))))))}

def stuck(+T: Dw.Begin, +l: Ls.Lane(), +x: Ss.Fix, +us: Words(), +fs: Funs(), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +a: Nat, +w: Nt.Wd, +h: Ss.Here, +step: {Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == Fl.Step.stuck{} : Fl.Step}, +t: Nt.State,
  +er: {Leg.run(1n, Ts.Turn.code(), [w], SsQ.Here.state(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h), h), fs) == Leg.done(Nt.Status.none(), t) : Nt.Res}, +run: {Nt.Ins.run(N(i), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(i)), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs) == Nt.Ins.run(1n, Ts.Turn.code(), [w], SsQ.Here.state(Lr.With(l, r, Hp.Eng.pages(g), us), h), fs) : Nt.Res},
  go: Goes(T, i, a, Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs)) -> First(T, l, x, us, r, Hp.Eng.pages(g), f, i):
  +pg = Hp.Eng.pages(g)
  +s1 = SsQ.Here.state(Lr.With(l, r, pg, us), h)
  Inl{(step, (t, (go(Wk.Aim.last{Nt.Status.none(), t})(Equal.trans(Nt.Res, Nt.Ins.run(N(i), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(i)), Ow.state(Lr.With(l, r, pg, us), m, r, g), fs), Nt.Ins.run(1n, Ts.Turn.code(), [w], s1, fs), Nt.Res.ret{Nt.Status.none(), t}, run,
    stuck.last(1n, Ts.Turn.code(), [w], s1, fs, Nt.Status.none(), t, (%Equal.sym(Nt.State, s1, SsQ.Here.state(Lf.Here.now(l, r, pg, us, h), h), now.state(l, r, pg, us, h)) : {Leg.run(1n, Ts.Turn.code(), [w], _, fs) == Leg.done(Nt.Status.none(), t) : Nt.Res}; er)))))))}

def opens(+T: Dw.Begin, +l: Ls.Lane(), +x: Ss.Fix, +us: Words(), +fs: Funs(), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +a: Nat, coded: Coded(x, fs, f, i), +w: Nt.Wd, +h: Ss.Here, +rest: Lf.Here.rest(Lr.With(l, r, Hp.Eng.pages(g), us), h),
  +run: {Nt.Ins.run(N(i), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(i)), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs) == Nt.Ins.run(1n, Ts.Turn.code(), [w], SsQ.Here.state(Lr.With(l, r, Hp.Eng.pages(g), us), h), fs) : Nt.Res},
  op: Lo.Opens(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h), fs, h, x, f, i, 1n, Leg.run(1n, Ts.Turn.code(), [w], SsQ.Here.state(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h), h), fs)),
  pass: (@+p: Nat -> @+g2: P.Stop -> P.Passes(p, Ts.Turn.code(), [w], SsQ.Here.state(Lr.With(l, r, Hp.Eng.pages(g), us), h), fs, g2) -> P.Passes(Nat.add(Lf.Steps(i), p), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(i)), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs, g2)),
  go: Goes(T, i, a, Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs)) -> First(T, l, x, us, r, Hp.Eng.pages(g), f, i):
  match op:
    case Inl{Tuple{+step, Tuple{+t, +er}}}:
      stuck(T, l, x, us, fs, m, r, g, f, i, a, w, h, step, t, er, run, go)
    case Inr{Tuple{+c, Tuple{+step, Tuple{_, Inl{Tuple{no, _}}}}}}:
      K.ff(First(T, l, x, us, r, Hp.Eng.pages(g), f, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 1n, 0n, no))
    case Inr{Tuple{+c, Tuple{+step, Tuple{_, Inr{Tuple{+q, Tuple{+eq, Tuple{+o, Tuple{+ws, Tuple{+h1, Tuple{+er, Tuple{Tuple{+names, +suits}, Tuple{+tight, Tuple{+all, Tuple{+good, _}}}}}}}}}}}}}}}:
      called(T, l, x, us, fs, m, r, g, f, i, a, w, h, rest, c, step, q, eq, o, ws, h1, er, names, tight, all, good, coded(c)(o)(ws)(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h))(h1)(step)(names)(suits)(all), pass, go)

def first.at(+T: Dw.Begin, +l: Ls.Lane(), +x: Ss.Fix, +us: Words(), +fs: Funs(), +linked: {Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.run()}), 2n) == Some{Tb.Run.code()} : Maybe<&2, Nt.Ins>}, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +a: Nat, coded: Coded(x, fs, f, i),
  go: Goes(T, i, a, Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs), +w: Nt.Wd, +h: Ss.Here, tr: Gc.And(SsQ.Here.tight(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h), x, h), Lf.Here.rest(Lr.With(l, r, Hp.Eng.pages(g), us), h)),
  both: Gc.And({Ts.Turn.run(Nat.add(Lf.Steps(i), 1n), a, Lf.Len(i), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs) == Nt.Ins.run(1n, Ts.Turn.code(), [w], SsQ.Here.state(Lr.With(l, r, Hp.Eng.pages(g), us), h), fs) : Nt.Res},
    Lo.Opens(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h), fs, h, x, f, i, 1n, Leg.run(1n, Ts.Turn.code(), [w], SsQ.Here.state(Lf.Here.now(l, r, Hp.Eng.pages(g), us, h), h), fs))),
  pass: (@+p: Nat -> @+g2: P.Stop -> P.Passes(p, Ts.Turn.code(), [w], SsQ.Here.state(Lr.With(l, r, Hp.Eng.pages(g), us), h), fs, g2) -> P.Passes(Nat.add(Lf.Steps(i), p), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(i)), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs, g2))) ->
  First(T, l, x, us, r, Hp.Eng.pages(g), f, i):
  (_, rest) = tr
  (e, op) = both
  +s = Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g)
  +r1 = Nt.Ins.run(1n, Ts.Turn.code(), [w], SsQ.Here.state(Lr.With(l, r, Hp.Eng.pages(g), us), h), fs)
  +t1 = Ts.Turn.run(N(i), a, Lf.Len(i), s, fs)
  +n1 = Nt.Ins.run(N(i), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(i)), s, fs)
  opens(T, l, x, us, fs, m, r, g, f, i, a, coded, w, h, rest, Equal.trans(Nt.Res, n1, t1, r1, Equal.sym(Nt.Res, t1, n1, Dw.fn.code(N(i), Nt.Fn.rt{Rt.Rt.run()}, Tb.Run.locals(a, Lf.Len(i)), Tb.Run.code(), s, fs, linked)), e), op, pass, go)

def first.of(+T: Dw.Begin, +l: Ls.Lane(), +x: Ss.Fix, +us: Words(), +fs: Funs(), +linked: {Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.run()}), 2n) == Some{Tb.Run.code()} : Maybe<&2, Nt.Ins>}, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +a: Nat, coded: Coded(x, fs, f, i),
  go: Goes(T, i, a, Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs), s: Lf.First(l, x, us, fs, m, r, g, f, i, a)) -> First(T, l, x, us, r, Hp.Eng.pages(g), f, i):
  (+w, (+h, (tr, (both, (_, pass))))) = s
  first.at(T, l, x, us, fs, linked, m, r, g, f, i, a, coded, go, w, h, tr, both(1n), pass)

# with answers oks that fit to those of the host
def Out(+T: Dw.Begin, +l: Ls.Lane(), +x: Ss.Fix, +us: Words(), +r: Gc.Regs, +pg: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Data:
  Hp.Ex(List<&2, Bool>, oks => Gc.And(Dw.Fits(T, oks), First(T, l, x, us, r, pg, f, i)))

def run.code(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: Funs(), +linked: Gc.Funs.in(W.Funs(y), fs)) -> {Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.run()}), 2n) == Some{Tb.Run.code()} : Maybe<&2, Nt.Ins>}:
  Bw.code(fs, Rt.Rt.run(), 2n, Tb.Run.code(), Bf.run(fs, Bf.lane(y, fine, fs, linked)), 2n, {==})

def St(+m: Words(), +r: Gc.Regs, +us: Words(), +pg: Nat) -> I.St:
  I.St{m, Dw.Regs(r, us), pg}

def out.of(+T: Dw.Begin, +l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +em: {max == Md.Max(I.Env.most(Dw.Begin.ev(T))) : Nat}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +us: Words(), +m: Words(), +r: Gc.Regs, +pg: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +linked: Gc.Funs.in(W.Funs(y), I.Env.fs(Dw.Begin.ev(T))), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +a: Nat, +ws: Words(), +input: Dp.Input.is(Ls.at(l, r, pg), y, Lf.No(), max, Op.Next.tree(f), i, a, Hp.Turned.goes{ws, m, r, Dw.Eng(pg, max, Nil{}), new, old}), coded: Coded(Ss.Fix{y, Lf.No(), max, st, ps}, I.Env.fs(Dw.Begin.ev(T)), f, i),
  h: Dw.Follows(T, N(i), Tb.Run.locals(a, Lf.Len(i)), Tb.Run.code(), St(m, r, us, pg))) -> Out(T, l, Ss.Fix{y, Lf.No(), max, st, ps}, us, r, pg, f, i):
  (+oks, (ho, one)) = h
  +g = {Dw.Eng(pg, max, oks) : Hp.Eng}
  +fs = I.Env.fs(Dw.Begin.ev(T))
  +ls = Tb.Run.locals(a, Lf.Len(i))
  (oks, (ho, first.of(T, l, Ss.Fix{y, Lf.No(), max, st, ps}, us, fs, run.code(y, fine, fs, linked), m, r, g, f, i, a, coded,
    +e => n => one(e)((%em : Wa.Natural(e, N(i), Tb.Run.code(), ls, Nt.State{m, Dw.Regs(r, us), pg, _, oks}, fs); n)), Lf.first(l, y, fine, max, st, ps, us, fs, linked, m, r, g, new, old, f, good, i, a, ws, input))))

# FACT first
def first(+ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Lr9.Nums.has_host(I.Env.n(ev)) : Bool}, +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, +vs: Hw.Vs(), +v0: Mm.Buffers, +b: Nat, +ts: Tu.Rounds(), +gs: Tu.Grants(), +l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +em: {max == Md.Max(I.Env.most(ev)) : Nat}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +us: Words(), +m: Words(), +r: Gc.Regs, +pg: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +linked: Gc.Funs.in(W.Funs(y), I.Env.fs(ev)), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +a: Nat, +ws: Words(),
  +input: Dp.Input.is(Ls.at(l, r, pg), y, Lf.No(), max, Op.Next.tree(f), i, a, Hp.Turned.goes{ws, m, r, Dw.Eng(pg, max, Nil{}), new, old}), coded: Coded(Ss.Fix{y, Lf.No(), max, st, ps}, I.Env.fs(ev), f, i), +pe: I.Env.pe(ev, v0),
  h: H.Comes(Nt.Fn.rt{Rt.Rt.run()}, Tb.Run.locals(a, Lf.Len(i)), ev, H.Low(), St(m, r, us, pg), v0, gs, Hw.Start(vs, v0, b, ts, gs, I.Env.qs(ev)))) -> Out(Dw.Begin{ev, vs, v0, b, ts, gs}, l, Ss.Fix{y, Lf.No(), max, st, ps}, us, r, pg, f, i):
  out.of(Dw.Begin{ev, vs, v0, b, ts, gs}, l, y, fine, max, em, st, ps, us, m, r, pg, new, old, linked, f, good, i, a, ws, input, coded,
    Wa.way(N(i), ev, hm, hx, Nt.Fn.rt{Rt.Rt.run()}, Tb.Run.locals(a, Lf.Len(i)), Tb.Run.code(), St(m, r, us, pg), vs, v0, b, ts, gs, pe, run.code(y, fine, I.Env.fs(ev), linked), h))

# FACT first.along: the same along a schedule
def first.along(all: Wy.Ways.law(), +ev: I.Env, +z: S.Cpu, +v0: Mm.Buffers, +as: Tr.Acts(), +l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +em: {max == Md.Max(I.Env.most(ev)) : Nat}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +us: Words(), +m: Words(), +r: Gc.Regs, +pg: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +linked: Gc.Funs.in(W.Funs(y), I.Env.fs(ev)), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +a: Nat, +ws: Words(),
  +input: Dp.Input.is(Ls.at(l, r, pg), y, Lf.No(), max, Op.Next.tree(f), i, a, Hp.Turned.goes{ws, m, r, Dw.Eng(pg, max, Nil{}), new, old}), coded: Coded(Ss.Fix{y, Lf.No(), max, st, ps}, I.Env.fs(ev), f, i),
  made: Ru.Made(N(i), ev, St(m, r, us, pg), Nt.Fn.rt{Rt.Rt.run()}, Tb.Run.locals(a, Lf.Len(i)), Tb.Run.code(), z, v0, as)) -> Out(Dw.Begin.along{ev, z, v0, as}, l, Ss.Fix{y, Lf.No(), max, st, ps}, us, r, pg, f, i):
  out.of(Dw.Begin.along{ev, z, v0, as}, l, y, fine, max, em, st, ps, us, m, r, pg, new, old, linked, f, good, i, a, ws, input, coded, Dw.along(all, ev, z, v0, as, N(i), Nt.Fn.rt{Rt.Rt.run()}, Tb.Run.locals(a, Lf.Len(i)), Tb.Run.code(), St(m, r, us, pg), made))

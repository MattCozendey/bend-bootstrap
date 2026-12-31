# The next call of a role, and of its source program
# ==================================================
#
# The laws of any/ say how a call c of a role ends, for the functions gs of the role: in a stop, or in the next call d. In the
# second case the source program comes to d too (source_call.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/lanes_frames.bend as Fr
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../Compiler/Select/proofs/sim_dispatch.bend as Dp
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../Wasm/tuning.bend as Tune
import ./any/fine.bend as Hv
import ./any/sim_rapply2.bend as Ra
import ./any/sim_rcall.bend as Rl
import ./any/sim_round.bend as Rd9
import ./any/sim_rsplit.bend as Re2
import ./any/sim_spec.bend as Ss9
import ./closed.bend as Cl
import ./joined_call.bend as J
import ./more_run.bend as M
import ./role_call.bend as Rc
import ./source_call.bend as So

# how the call c ends with no next call: the first four cases of Round
def Stops(+x: Ss.Fix, +b: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), Gc.Alt(Ss.Ends.stuck(x, Ss.Call.step(Ss.Fix.bs(x), c), r), Gc.Alt(Ss.Ends.more(b, n, r), Ss.Ends.memory(x, Ss.Call.step(Ss.Fix.bs(x), c), r))))

# the role, which began on the heap h0, makes the call d next, with p of its n steps left, and the source program p0 follows from c on the frames ks
def Goes(+gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +k: Nat, +n: Nat, +r: Nt.Res, +p0: Fs.Prog, +c: Ss.Call, +fs: M.Fs(), +ks: M.Fs()) -> Data:
  J.Ex(Ss.Call, +d => J.Ex(Nat, +p => K.P2(Rd.Fuel(n, k, p), K.P2(Ss9.Is.call(gs, h0, x, d, p, r), So.Then.source(p0, c, d, fs, ks)))))

def Next(+gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +r: Nt.Res, +p0: Fs.Prog, +c: Ss.Call, +fs: M.Fs(), +ks: M.Fs()) -> Data:
  Either<&2, &2, Stops(x, b, n, L.Call.over(c, fs), r), Goes(gs, h0, x, k, n, r, p0, c, fs, ks)>

# LAW: what a round of a role says, with the source program beside it. c: the call without the frames below it, which are fs in the role and ks in the source
def round.follows(~limits: Cfg.Limits, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +r: Nt.Res, +p0: Fs.Prog, +ok: Je.Ok(p0), +has: Rc.Has(Js.New(~limits, p0), Ss.Fix.bs(x)), +c: Ss.Call, +fs: M.Fs(), +ks: M.Fs(), +e: {L.Frames.is_none(ks) == L.Frames.is_none(fs) : Bool},
  h: Rd9.Round(gs, h0, x, b, k, n, L.Call.over(c, fs), r)) -> Next(gs, h0, x, b, k, n, r, p0, c, fs, ks):
  match h:
    case Inl{w}:
      Inl{Inl{w}}
    case Inr{Inl{w}}:
      Inl{Inr{Inl{w}}}
    case Inr{Inr{Inl{w}}}:
      Inl{Inr{Inr{Inl{w}}}}
    case Inr{Inr{Inr{Inl{w}}}}:
      Inl{Inr{Inr{Inr{w}}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{+i, Tuple{+s, Tuple{+d, Tuple{+p, Tuple{a, Tuple{_, Tuple{t, Tuple{_, Tuple{f, m}}}}}}}}}}}}}}:
      Inr{(d, (p, (f, (m, So.the_source_follows(~limits, p0, ok, Ss.Fix.bs(x), has, c, d, fs, ks, e, Inr{(i, (s, (a, t)))})))))}
    case Inr{Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+p, Tuple{_, Tuple{t, Tuple{_, Tuple{_, Tuple{f, m}}}}}}}}}}}}:
      Inr{(d, (p, (f, (m, So.the_source_follows(~limits, p0, ok, Ss.Fix.bs(x), has, c, d, fs, ks, e, Inl{t})))))}

# The three codes of the runtime
# ------------------------------

# whether the source program p0 fits to the role x
def Source.fine(~limits: Cfg.Limits, +x: Ss.Fix, +p0: Fs.Prog, +fs: M.Fs(), +ks: M.Fs()) -> Data:
  So.Fine(~limits, p0, Ss.Fix.bs(x), fs, ks)

def follows.of(~limits: Cfg.Limits, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +r: Nt.Res, +p0: Fs.Prog, +c: Ss.Call, +fs: M.Fs(), +ks: M.Fs(), z: Source.fine(~limits, x, p0, fs, ks), h: Rd9.Round(gs, h0, x, Sn.Code.steps(x), 1n, n, L.Call.over(c, fs), r)) -> Next(gs, h0, x, Sn.Code.steps(x), 1n, n, r, p0, c, fs, ks):
  match z:
    case Tuple{+ok, Tuple{+has, +e}}:
      round.follows(~limits, gs, h0, x, Sn.Code.steps(x), 1n, n, r, p0, ok, has, c, fs, ks, e, h)

# LAW: the code of Rt.call
def call.next(~limits: Cfg.Limits, +gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Bool, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +js: M.Fs(), +fs: M.Fs(), +good: Ss.T(Ss.Call.is_good(Ss.Call.call{t, lb, v, u, Fr.On(js, fs)})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.call{t, lb, v, u, Fr.On(js, fs)}), ws),
  +p0: Fs.Prog, +ks: M.Fs(), z: Source.fine(~limits, x, p0, fs, ks)) -> Next(gs, h, x, Sn.Code.steps(x), 1n, n, Nt.Ins.run(n, Dp.Call.code(t), ws, Ss.Here.state(h), gs), p0, Ss.Call.call{t, lb, v, u, js}, fs, ks):
  follows.of(~limits, gs, h, x, n, Nt.Ins.run(n, Dp.Call.code(t), ws, Ss.Here.state(h), gs), p0, Ss.Call.call{t, lb, v, u, js}, fs, ks, z, Rl.body(gs, t, x, fine, n, lb, v, u, Fr.On(js, fs), good, h, live, room, ws, all))

# LAW: the code of Rt.apply
def apply.next(~limits: Cfg.Limits, +gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Bool, +v: Fl.Val, +u: Fl.Val, +js: M.Fs(), +fs: M.Fs(), +good: Ss.T(Ss.Call.is_good(Ss.Call.apply{t, v, u, Fr.On(js, fs)})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.apply{t, v, u, Fr.On(js, fs)}), ws),
  +p0: Fs.Prog, +ks: M.Fs(), z: Source.fine(~limits, x, p0, fs, ks)) -> Next(gs, h, x, Sn.Code.steps(x), 1n, n, Nt.Ins.run(n, Dp.Apply.code(t), ws, Ss.Here.state(h), gs), p0, Ss.Call.apply{t, v, u, js}, fs, ks):
  follows.of(~limits, gs, h, x, n, Nt.Ins.run(n, Dp.Apply.code(t), ws, Ss.Here.state(h), gs), p0, Ss.Call.apply{t, v, u, js}, fs, ks, z, Ra.body(gs, t, x, fine, n, v, u, Fr.On(js, fs), good, h, live, room, ws, all))

# LAW: the code of Rt.eval
def eval.next(~limits: Cfg.Limits, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +js: M.Fs(), +fs: M.Fs(), +good: Ss.T(Ss.Call.is_good(Ss.Call.eval{v, Fr.On(js, fs)})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.eval{v, Fr.On(js, fs)}), ws),
  +p0: Fs.Prog, +ks: M.Fs(), z: Source.fine(~limits, x, p0, fs, ks)) -> Next(gs, h, x, Sn.Code.steps(x), 1n, n, Nt.Ins.run(n, Dp.Eval.code(), ws, Ss.Here.state(h), gs), p0, Ss.Call.eval{v, js}, fs, ks):
  follows.of(~limits, gs, h, x, n, Nt.Ins.run(n, Dp.Eval.code(), ws, Ss.Here.state(h), gs), p0, Ss.Call.eval{v, js}, fs, ks, z, Re2.body(gs, ag, x, fine, n, v, Fr.On(js, fs), good, h, live, room, ws, all))

# with the limits of a target, so that the solver sees them
def wasm.call(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Bool, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +js: M.Fs(), +fs: M.Fs(), +good: Ss.T(Ss.Call.is_good(Ss.Call.call{t, lb, v, u, Fr.On(js, fs)})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.call{t, lb, v, u, Fr.On(js, fs)}), ws),
  +p0: Fs.Prog, +ks: M.Fs(), z: Source.fine(~Tune.limits(), x, p0, fs, ks)) -> Next(gs, h, x, Sn.Code.steps(x), 1n, n, Nt.Ins.run(n, Dp.Call.code(t), ws, Ss.Here.state(h), gs), p0, Ss.Call.call{t, lb, v, u, js}, fs, ks):
  call.next(~Tune.limits(), gs, x, fine, n, t, lb, v, u, js, fs, good, h, live, room, ws, all, p0, ks, z)

def wasm.apply(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Bool, +v: Fl.Val, +u: Fl.Val, +js: M.Fs(), +fs: M.Fs(), +good: Ss.T(Ss.Call.is_good(Ss.Call.apply{t, v, u, Fr.On(js, fs)})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.apply{t, v, u, Fr.On(js, fs)}), ws),
  +p0: Fs.Prog, +ks: M.Fs(), z: Source.fine(~Tune.limits(), x, p0, fs, ks)) -> Next(gs, h, x, Sn.Code.steps(x), 1n, n, Nt.Ins.run(n, Dp.Apply.code(t), ws, Ss.Here.state(h), gs), p0, Ss.Call.apply{t, v, u, js}, fs, ks):
  apply.next(~Tune.limits(), gs, x, fine, n, t, v, u, js, fs, good, h, live, room, ws, all, p0, ks, z)

def wasm.eval(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +js: M.Fs(), +fs: M.Fs(), +good: Ss.T(Ss.Call.is_good(Ss.Call.eval{v, Fr.On(js, fs)})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.eval{v, Fr.On(js, fs)}), ws),
  +p0: Fs.Prog, +ks: M.Fs(), z: Source.fine(~Tune.limits(), x, p0, fs, ks)) -> Next(gs, h, x, Sn.Code.steps(x), 1n, n, Nt.Ins.run(n, Dp.Eval.code(), ws, Ss.Here.state(h), gs), p0, Ss.Call.eval{v, js}, fs, ks):
  eval.next(~Tune.limits(), gs, ag, x, fine, n, v, js, fs, good, h, live, room, ws, all, p0, ks, z)

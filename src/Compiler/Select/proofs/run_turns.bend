# selection: a whole turn in the low language does what the turn in Flow does
# ===========================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./source.bend as So
import ./sim_spec.bend as Ss
import ./sim_round.bend as Rd
import ./sim_makes.bend as Mk
import ./done_spec.bend as Ds
import ./run_flow.bend as Rf
import ./run_says.bend as Rs
import ./run_goes.bend as Rg
import ./run_calls.bend as Rc
import ./run_open.bend as Op
import ./run_input.bend as Ri
import ./run_turn.bend as Tu
import ../../Runtime/program.bend as Rup
import ../../../Shared/proofs/arith.bend as A

# By the steps of the low language
# --------------------------------

# LAW: what a turn of the low language says, Flow says too
def says(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix.none(y, max, st, ps)), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +h: Ss.Here, ready: Ri.Ready(Ss.Fix.none(y, max, st, ps), h, f)) -> Tu.Turn.says(Ss.Fix.none(y, max, st, ps), f, i, Nt.Program.turn(n, So.program.of(y, st, ps), i, Ss.Here.state(h))):
  -t2 = Nt.Program.turn(n, So.program.of(y, st, ps), i, Ss.Here.state(h))
  +t1 = Ss.Fix.none(y, max, st, ps)
  {\{Inl: \{Tuple: g => _ => Inr{Inl{g}}; \{}}; \{Inr: \{Inl: \{Tuple: g => _ => Inr{Inr{Inl{g}}}; \{}}; \{Inr: \{Tuple: p => \{Tuple: +r => \{Tuple: e => \{Tuple: _ => op => (%Equal.sym(Nt.Turn, t2, Ri.Status(r), e) : Tu.Turn.says(t1, f, i, _); {\{Inl: \{Tuple: e3 => g3 => Inr{Inr{Inr{(1n, (%Equal.sym(Fl.Step, Fl.State.step(Ss.bs.Fix(y, max, st, ps), Fs.Turn.start(f, i)), Fl.Step.stuck{}, e3) : Tu.Turn.is(t1, Fs.Step.turn(_), Ri.Status(r)); Tu.stuck(t1, r, Inl{g3})))}}}; \{}}; \{Inr: \{Tuple: +c => (+t3 = Ss.Call.step(Ss.bs.Fix(y, max, st, ps), c); \{Tuple: e3 => \{Tuple: _ => \{Inl: \{Tuple: _ => g2 => Inr{Inl{Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.more{}, g2)}}; \{}}; \{Inr: \{Tuple: +p2 => \{Tuple: _ => is2 => Tu.call.says(t1, f, i, r, t3, e3, {\{Tuple: +o => \{Tuple: +ws => \{Tuple: +h2 => \{Tuple: e2 => \{Tuple: \{Tuple: names => suits => \{Tuple: live => \{Tuple: all => good => (%Equal.sym(Nt.Res, r, Ss.Go.run(p2, o, ws, Ss.Here.state(h2), Ss.Fix.fs(t1)), e2) : Rs.Says(t1, t3, _); Rc.says(p2, y, max, st, ps, fine, c, good, h2, live, ws, all, o, names, suits, p2, K.le.refl(p2))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @mk2: Ss.Is.call(t1, c, p2, r) -> Rs.Says(t1, t3, r)}(is2)); \{}}; \{}}; \{}}}; \{}}; \{}}); \{}}; \{}}} : @op2: Op.Opens(t1, f, i, p, r) -> Tu.Turn.says(t1, f, i, Ri.Status(r))}(op)); \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @h3: Ri.TurnOpens(t1, f, i, n, t2) -> Tu.Turn.says(t1, f, i, t2)}(Ri.opens(y, Gc.Lim.none{}, max, st, ps, fine, n, f, i, h, ready, Unit{}))

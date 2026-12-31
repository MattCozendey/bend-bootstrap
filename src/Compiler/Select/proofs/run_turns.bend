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
import ../../Runtime/proofs/gc_lin.bend as L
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
import ../../../Shared/proofs/nums.bend as Nu

# By the steps of the low language
# --------------------------------

def call.says(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +c: Ss.Call, +n: Nat, +r: Nt.Res, mk: Ss.Is.call(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, c, n, r)) -> Rs.Says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), c), r):
  match mk:
    case Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{e, Tuple{Tuple{names, suits}, Tuple{live, Tuple{all, good}}}}}}}:
      %Equal.sym(Nt.Res, r, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})), e) : Rs.Says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), c), _)
      Rc.says(n, y, max, st, ps, fine, c, good, h, live, ws, all, o, names, suits, n, K.le.refl(n))

def made.says(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +c: Ss.Call, +n: Nat, +r: Nt.Res, e: {Fl.State.step(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Fs.Turn.start(f, i)) == Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), c) : Fl.Step}, mk: Mk.Makes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, n, c, r)) -> Tu.Turn.says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, f, i, Ri.Status(r)):
  match mk:
    case Inl{Tuple{_, g}}:
      Inr{Inl{Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.more{}, g)}}
    case Inr{Tuple{+p, Tuple{_, is2}}}:
      Tu.call.says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, f, i, r, Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), c), e, call.says(y, max, st, ps, fine, c, p, r, is2))

def open.says(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +n: Nat, +r: Nt.Res, op: Op.Opens(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, f, i, n, r)) -> Tu.Turn.says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, f, i, Ri.Status(r)):
  match op:
    case Inl{Tuple{e, g}}:
      Tu.stuck.says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, f, i, r, e, g)
    case Inr{Tuple{+c, Tuple{e, Tuple{_, mk}}}}:
      made.says(y, max, st, ps, fine, f, i, c, n, r, e, mk)

def turn.says(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +u: Nt.Turn, h: Ri.TurnOpens(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, f, i, n, u)) -> Tu.Turn.says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, f, i, u):
  match h:
    case Inl{Tuple{g, _}}:
      Inr{Inl{g}}
    case Inr{Inl{Tuple{g, _}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Tuple{+p, Tuple{+r, Tuple{e, Tuple{_, op}}}}}}:
      %Equal.sym(Nt.Turn, u, Ri.Status(r), e) : Tu.Turn.says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, f, i, _)
      open.says(y, max, st, ps, fine, f, i, p, r, op)

# LAW: what a turn of the low language says, Flow says too
def says(~memory: Rt.Layout, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +h: Ss.Here, ready: Ri.Ready(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, h, f)) -> Tu.Turn.says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, f, i, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Ss.Here.state(h))):
  turn.says(y, max, st, ps, fine, n, f, i, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Ss.Here.state(h)), Ri.opens(~memory, y, Gc.Lim.none{}, max, st, ps, fine, n, f, i, h, ready, Unit{}))

# By the steps of Flow
# --------------------

# Flow's turn has 1 + j steps, and the first one is the call c
def call.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +c: Ss.Call, +j: Nat, +n: Nat, +r: Nt.Res, +over: {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), c))) == True{} : Bool}, +ww: Gc.Le(Fs.Run.words(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), c)), w), +few: Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), w)), mk: Ss.Is.call(Ss.Fix{y, q, max, st, ps}, c, n, r)) ->
  Rg.Goes(Ss.Fix{y, q, max, st, ps}, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), c)), n, Rg.Need(c, j), r):
  match mk:
    case Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{e, Tuple{Tuple{names, suits}, Tuple{live, Tuple{all, good}}}}}}}:
      %Equal.sym(Nt.Res, r, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), e) : Rg.Goes(Ss.Fix{y, q, max, st, ps}, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), c)), n, Rg.Need(c, j), _)
      Rc.goes(Rg.Need(c, j), Ss.Fix{y, q, max, st, ps}, fine, w, lim, c, j, good, h, live, ws, all, o, names, suits, n, over, ww, few, K.le.refl(Rg.Need(c, j)))

def need.few(+c: Ss.Call, +j: Nat) -> Gc.Le(Rg.Need(c, j), Nat.add(2n, Nat.add(j, Nat.add(j, j)))):
  L.lin([Rd.Call.rank(c), j], L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.V{1n}}}}, L.P{L.C{2n}, L.P{L.V{1n}, L.P{L.V{1n}, L.V{1n}}}}, [L.F{L.V{0n}, L.C{2n}}], (Rg.rank.two(c), Unit{}), {==})

def made.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +i: List<&2, Word(8n)>, +c: Ss.Call, +j: Nat, +n: Nat, +p: Nat, +r: Nt.Res, +le: Gc.Le(n, Nat.add(Ri.Open.steps(max, i), p)), +over: {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), c))) == True{} : Bool}, +ww: Gc.Le(Fs.Run.words(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), c)), w), +few: Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), w)), mk: Mk.Makes(Ss.Fix{y, q, max, st, ps}, p, c, r)) ->
  Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), c)), Ri.Status(r)):
  match mk:
    case Inl{Tuple{p0, g}}:
      Tu.none.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), c)), r, (%p0 : Gc.Le(n, Nat.add(Ri.Open.steps(max, i), _)); le), g)
    case Inr{Tuple{+k, Tuple{pk, is2}}}:
      Tu.call.at(Ss.Fix{y, q, max, st, ps}, i, j, n, k, Rg.Need(c, j), Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), c)), r, (%pk : Gc.Le(n, Nat.add(Ri.Open.steps(max, i), _)); le), need.few(c, j), call.goes(y, q, max, st, ps, fine, w, lim, c, j, k, r, over, ww, few, is2))

# Flow's turn, from its first step on
def step.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +c: Ss.Call, +j: Nat, +n: Nat, +p: Nat, +r: Nt.Res, +le: Gc.Le(n, Nat.add(Ri.Open.steps(max, i), p)), +e: {Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i)) == Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), c) : Fl.Step}, wd: Gc.Le(Rd.Call.words(c), 2n+Fs.State.words(Fs.Turn.start(f, i))), mk: Mk.Makes(Ss.Fix{y, q, max, st, ps}, p, c, r),
  +over: {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i)))) == True{} : Bool}, ws: Gc.Le(Fs.State.words(Fs.Turn.start(f, i)), w), +wr: Gc.Le(Fs.Run.words(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), w)) -> Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), Ri.Status(r)):
  %Equal.sym(Fl.Step, Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i)), Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), c), e) : Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), _), Ri.Status(r))
  made.goes(y, q, max, st, ps, fine, w, lim, i, c, j, n, p, r, le, (%e : {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), _)) == True{} : Bool}; over), (%e : Gc.Le(Fs.Run.words(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), _), w); wr), Rg.few.next(w, c, Fs.State.words(Fs.Turn.start(f, i)), wd, ws), mk)

def stuck.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +n: Nat, +r: Nt.Res, e: {Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i)) == Fl.Step.stuck{} : Fl.Step}, g: Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})) -> Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), Ri.Status(r)):
  %Equal.sym(Fl.Step, Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i)), Fl.Step.stuck{}, e) : Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), _), Ri.Status(r))
  %Equal.sym(Fl.Step, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.Step.stuck{}), Fl.Step.stuck{}, Rf.run.end(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.Step.stuck{}, {==})) : Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, _, Ri.Status(r))
  Inr{Inr{Tu.stuck(Ss.Fix{y, q, max, st, ps}, r, Inl{g})}}

def open.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +n: Nat, +p: Nat, +r: Nt.Res, +le: Gc.Le(n, Nat.add(Ri.Open.steps(max, i), p)), op: Op.Opens(Ss.Fix{y, q, max, st, ps}, f, i, p, r), +over: {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i)))) == True{} : Bool}, ws: Gc.Le(Fs.State.words(Fs.Turn.start(f, i)), w), +wr: Gc.Le(Fs.Run.words(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), w)) ->
  Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), Ri.Status(r)):
  match op:
    case Inl{Tuple{e, g}}:
      stuck.goes(y, q, max, st, ps, f, i, j, n, r, e, g)
    case Inr{Tuple{+c, Tuple{+e, Tuple{wd, mk}}}}:
      step.goes(y, q, max, st, ps, fine, w, lim, f, i, c, j, n, p, r, le, e, wd, mk, over, ws, wr)

def turn.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +n: Nat, +u: Nt.Turn, h: Ri.TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, u), +over: {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i)))) == True{} : Bool}, ws: Gc.Le(Fs.State.words(Fs.Turn.start(f, i)), w), +wr: Gc.Le(Fs.Run.words(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), w)) -> Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), u):
  match h:
    case Inl{Tuple{g, lt}}:
      Tu.open.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), u, g, lt)
    case Inr{Inl{g}}:
      Inr{Inl{g}}
    case Inr{Inr{Tuple{+p, Tuple{+r, Tuple{e, Tuple{+le, op}}}}}}:
      %Equal.sym(Nt.Turn, u, Ri.Status(r), e) : Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), _)
      open.goes(y, q, max, st, ps, fine, w, lim, f, i, j, n, p, r, le, op, over, ws, wr)

# LAW: when Flow's turn says something after 1 + j steps, the turn of the low language says the
# same, once it has Bound steps; or it ends for want of memory, when nothing is known of it
def goes(~memory: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +h: Ss.Here, ready: Ri.Ready(Ss.Fix{y, q, max, st, ps}, h, f), known: Ri.Lim.input(q, f, i), said: {Tu.Turn.is_said(Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i)) == True{} : Bool},
  +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), w)) -> Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Ss.Here.state(h))):
  turn.goes(y, q, max, st, ps, fine, w, lim, f, i, j, n, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Ss.Here.state(h)), Ri.opens(~memory, y, q, max, st, ps, fine, n, f, i, h, ready, known), Tu.over.of(Fl.State.run(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), said),
    K.le.trans(Fs.State.words(Fs.Turn.start(f, i)), Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), w, Rf.max.l(Fs.State.words(Fs.Turn.start(f, i)), Fs.Run.words(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i)))), ww), K.le.trans(Fs.Run.words(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i))), Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), w, Rf.max.r(Fs.State.words(Fs.Turn.start(f, i)), Fs.Run.words(j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.State.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fs.Turn.start(f, i)))), ww))

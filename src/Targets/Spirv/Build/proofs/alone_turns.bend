# A lane alone: a whole turn does what the turn in Flow does
# ==========================================================
#
# As run_turns.bend of ../../../../Compiler/Select/proofs

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/run_says.bend as Rs
import ../../../../Compiler/Select/proofs/run_goes.bend as Rg
import ./alone_calls.bend as Rc
import ../../../../Compiler/Select/proofs/run_input.bend as Ri
import ../../../../Compiler/Select/proofs/run_turn.bend as Tu
import ../../../../Shared/proofs/nums.bend as Nu
import ./alone_says.bend as Rq
import ./alone_goes.bend as Rh
import ./alone_input.bend as Ai
import ./alone_opens.bend as Aop
import ./alone_turn.bend as Tv
import ./lane_funs.bend as Lf
import ./alone_spec.bend as As
import ./alone_ends.bend as Ae
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R

# the functions of the program pr are those of the lane
def Prog.is(pr: Nt.Program, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Data:
  match pr:
    case Nt.Program{+qs, +a, +b, _, _}:
      Gc.And({Nt.Parts.funs(qs) == Lf.Funs(y, st, ps) : List<&2, Nt.Fun>}, Gc.And({a == Rt.Rt.alloc() : Nat}, {b == Rt.Rt.run() : Nat}))

def turn.eq(pr: Nt.Program, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +i: List<&2, Word(8n)>, +s: Nt.State, h: Prog.is(pr, y, st, ps)) -> {Nt.Program.turn(n, pr, i, s) == Ri.Turn.of(n, Lf.Funs(y, st, ps), i, s) : Nt.Turn}:
  match pr h:
    case Nt.Program{+qs, +a, +b, +gs, +pg} Tuple{+e, Tuple{+ea, +eb}}:
      %Equal.sym(Nat, a, Rt.Rt.alloc(), ea) : {Nt.Program.turn(n, Nt.Program{qs, _, b, gs, pg}, i, s) == Ri.Turn.of(n, Lf.Funs(y, st, ps), i, s) : Nt.Turn}
      %Equal.sym(Nat, b, Rt.Rt.run(), eb) : {Nt.Program.turn(n, Nt.Program{qs, Rt.Rt.alloc(), _, gs, pg}, i, s) == Ri.Turn.of(n, Lf.Funs(y, st, ps), i, s) : Nt.Turn}
      %e : {Nt.Program.turn(n, Nt.Program{qs, Rt.Rt.alloc(), Rt.Rt.run(), gs, pg}, i, s) == Ri.Turn.of(n, _, i, s) : Nt.Turn}
      {==}

def opens(+pr: Nt.Program, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), +pe: Prog.is(pr, y, st, ps), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +h: Ss.Here,
  +ready: Ai.Ready(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, h, f), +lim: Ri.Lim.input(q, f, i)) -> Ai.TurnOpens(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, f, i, n, Nt.Program.turn(n, pr, i, As.state(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, h))):
  +z = {As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw} : As.Lone}
  %Equal.sym(Nt.Turn, Nt.Program.turn(n, pr, i, As.state(z, h)), Ri.Turn.of(n, Lf.Funs(y, st, ps), i, As.state(z, h)), turn.eq(pr, y, st, ps, n, i, As.state(z, h), pe)) : Ai.TurnOpens(z, f, i, n, _)
  Ai.turn.opens(z, fine, n, f, i, h, ready, lim)

# By the steps of the low language
# --------------------------------

def call.says(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), +c: Ss.Call, +n: Nat, +r: Nt.Res, mk: As.Is.call(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, c, n, r)) -> Rq.Says(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), c), r):
  match mk:
    case Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{e, Tuple{Tuple{names, suits}, Tuple{live, Tuple{all, good}}}}}}}:
      %Equal.sym(Nt.Res, r, Ss.Go.run(n, o, ws, As.state(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, h), As.fs(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw})), e) : Rq.Says(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), c), _)
      Rc.says(n, y, max, st, ps, pq, pu, pw, fine, c, good, h, live, ws, all, o, names, suits, n, K.le.refl(n))

def made.says(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +c: Ss.Call, +n: Nat, +r: Nt.Res, e: {Fl.State.step(As.bs(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i)) == Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), c) : Fl.Step}, mk: Aop.Makes(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, n, c, r)) -> Tv.Turn.says(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, f, i, Ri.Status(r)):
  match mk:
    case Inl{Tuple{_, g}}:
      Inr{Inl{Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.more{}, g)}}
    case Inr{Tuple{+p, Tuple{_, is2}}}:
      Tv.call.says(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, f, i, r, Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), c), e, call.says(y, max, st, ps, pq, pu, pw, fine, c, p, r, is2))

def open.says(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +n: Nat, +r: Nt.Res, op: Aop.Opens(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, f, i, n, r)) -> Tv.Turn.says(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, f, i, Ri.Status(r)):
  match op:
    case Inl{Tuple{e, g}}:
      Tv.stuck.says(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, f, i, r, e, g)
    case Inr{Tuple{+c, Tuple{e, Tuple{_, mk}}}}:
      made.says(y, max, st, ps, pq, pu, pw, fine, f, i, c, n, r, e, mk)

def turn.says(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +u: Nt.Turn, h: Ai.TurnOpens(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, f, i, n, u)) -> Tv.Turn.says(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, f, i, u):
  match h:
    case Inl{Tuple{g, _}}:
      Inr{Inl{g}}
    case Inr{Inl{Tuple{g, _}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Tuple{+p, Tuple{+r, Tuple{e, Tuple{_, op}}}}}}:
      %Equal.sym(Nt.Turn, u, Ri.Status(r), e) : Tv.Turn.says(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, f, i, _)
      open.says(y, max, st, ps, pq, pu, pw, fine, f, i, p, r, op)

# LAW: what a turn of the low language says, Flow says too
def says(+pr: Nt.Program, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), +pe: Prog.is(pr, y, st, ps), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +h: Ss.Here, ready: Ai.Ready(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, h, f)) -> Tv.Turn.says(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, f, i, Nt.Program.turn(n, pr, i, As.state(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, h))):
  turn.says(y, max, st, ps, pq, pu, pw, fine, n, f, i, Nt.Program.turn(n, pr, i, As.state(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, h)), opens(pr, y, Gc.Lim.none{}, max, st, ps, pq, pu, pw, fine, pe, n, f, i, h, ready, Unit{}))

# By the steps of Flow
# --------------------

# Flow's turn has 1 + j steps, and the first one is the call c
def call.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), +w: Nat, +lim: Rg.Lim.room(As.fixed(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), w), +c: Ss.Call, +j: Nat, +n: Nat, +r: Nt.Res, +over: {Rs.Over.is(Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), c))) == True{} : Bool}, +ww: Gc.Le(Fs.Run.words(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), c)), w), +few: Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), w)), mk: As.Is.call(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, c, n, r)) ->
  Rh.Goes(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), c)), n, Rg.Need(c, j), r):
  match mk:
    case Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{e, Tuple{Tuple{names, suits}, Tuple{live, Tuple{all, good}}}}}}}:
      %Equal.sym(Nt.Res, r, Ss.Go.run(n, o, ws, As.state(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, h), As.fs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw})), e) : Rh.Goes(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), c)), n, Rg.Need(c, j), _)
      Rc.goes(Rg.Need(c, j), As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, fine, w, lim, c, j, good, h, live, ws, all, o, names, suits, n, over, ww, few, K.le.refl(Rg.Need(c, j)))

def need.few(+c: Ss.Call, +j: Nat) -> Gc.Le(Rg.Need(c, j), Nat.add(2n, Nat.add(j, Nat.add(j, j)))):
  L.lin([Rd.Call.rank(c), j], L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.V{1n}}}}, L.P{L.C{2n}, L.P{L.V{1n}, L.P{L.V{1n}, L.V{1n}}}}, [L.F{L.V{0n}, L.C{2n}}], (Rg.rank.two(c), Unit{}), {==})

def made.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), +w: Nat, +lim: Rg.Lim.room(As.fixed(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), w), +i: List<&2, Word(8n)>, +c: Ss.Call, +j: Nat, +n: Nat, +p: Nat, +r: Nt.Res, +le: Gc.Le(n, Nat.add(Ri.Open.steps(max, i), p)), +over: {Rs.Over.is(Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), c))) == True{} : Bool}, +ww: Gc.Le(Fs.Run.words(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), c)), w), +few: Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), w)), mk: Aop.Makes(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, p, c, r)) ->
  Tv.Turn.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), c)), Ri.Status(r)):
  match mk:
    case Inl{Tuple{p0, g}}:
      Tv.none.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), c)), r, (%p0 : Gc.Le(n, Nat.add(Ri.Open.steps(max, i), _)); le), g)
    case Inr{Tuple{+k, Tuple{pk, is2}}}:
      Tv.call.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, j, n, k, Rg.Need(c, j), Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), c)), r, (%pk : Gc.Le(n, Nat.add(Ri.Open.steps(max, i), _)); le), need.few(c, j), call.goes(y, q, max, st, ps, pq, pu, pw, fine, w, lim, c, j, k, r, over, ww, few, is2))

# Flow's turn, from its first step on
def step.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), +w: Nat, +lim: Rg.Lim.room(As.fixed(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), w), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +c: Ss.Call, +j: Nat, +n: Nat, +p: Nat, +r: Nt.Res, +le: Gc.Le(n, Nat.add(Ri.Open.steps(max, i), p)), +e: {Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i)) == Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), c) : Fl.Step}, wd: Gc.Le(Rd.Call.words(c), 2n+Fs.State.words(Fs.Turn.start(f, i))), mk: Aop.Makes(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, p, c, r),
  +over: {Rs.Over.is(Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i)))) == True{} : Bool}, ws: Gc.Le(Fs.State.words(Fs.Turn.start(f, i)), w), +wr: Gc.Le(Fs.Run.words(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), w)) -> Tv.Turn.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), Ri.Status(r)):
  %Equal.sym(Fl.Step, Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i)), Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), c), e) : Tv.Turn.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), _), Ri.Status(r))
  made.goes(y, q, max, st, ps, pq, pu, pw, fine, w, lim, i, c, j, n, p, r, le, (%e : {Rs.Over.is(Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), _)) == True{} : Bool}; over), (%e : Gc.Le(Fs.Run.words(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), _), w); wr), Rg.few.next(w, c, Fs.State.words(Fs.Turn.start(f, i)), wd, ws), mk)

def stuck.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +n: Nat, +r: Nt.Res, e: {Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i)) == Fl.Step.stuck{} : Fl.Step}, g: Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})) -> Tv.Turn.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), Ri.Status(r)):
  %Equal.sym(Fl.Step, Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i)), Fl.Step.stuck{}, e) : Tv.Turn.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), _), Ri.Status(r))
  %Equal.sym(Fl.Step, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.Step.stuck{}), Fl.Step.stuck{}, Rf.run.end(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.Step.stuck{}, {==})) : Tv.Turn.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, _, Ri.Status(r))
  Inr{Inr{Tv.stuck(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, r, Inl{g})}}

def open.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), +w: Nat, +lim: Rg.Lim.room(As.fixed(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), w), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +n: Nat, +p: Nat, +r: Nt.Res, +le: Gc.Le(n, Nat.add(Ri.Open.steps(max, i), p)), op: Aop.Opens(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, f, i, p, r), +over: {Rs.Over.is(Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i)))) == True{} : Bool}, ws: Gc.Le(Fs.State.words(Fs.Turn.start(f, i)), w), +wr: Gc.Le(Fs.Run.words(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), w)) ->
  Tv.Turn.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), Ri.Status(r)):
  match op:
    case Inl{Tuple{e, g}}:
      stuck.goes(y, q, max, st, ps, pq, pu, pw, f, i, j, n, r, e, g)
    case Inr{Tuple{+c, Tuple{+e, Tuple{wd, mk}}}}:
      step.goes(y, q, max, st, ps, pq, pu, pw, fine, w, lim, f, i, c, j, n, p, r, le, e, wd, mk, over, ws, wr)

def turn.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), +w: Nat, +lim: Rg.Lim.room(As.fixed(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), w), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +n: Nat, +u: Nt.Turn, h: Ai.TurnOpens(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, f, i, n, u), +over: {Rs.Over.is(Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i)))) == True{} : Bool}, ws: Gc.Le(Fs.State.words(Fs.Turn.start(f, i)), w), +wr: Gc.Le(Fs.Run.words(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), w)) -> Tv.Turn.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), u):
  match h:
    case Inl{Tuple{g, lt}}:
      Tv.open.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), u, g, lt)
    case Inr{Inl{g}}:
      Inr{Inl{g}}
    case Inr{Inr{Tuple{+p, Tuple{+r, Tuple{e, Tuple{+le, op}}}}}}:
      %Equal.sym(Nt.Turn, u, Ri.Status(r), e) : Tv.Turn.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), _)
      open.goes(y, q, max, st, ps, pq, pu, pw, fine, w, lim, f, i, j, n, p, r, le, op, over, ws, wr)

# LAW: when Flow's turn says something after 1 + j steps, the turn of the low language says the
# same, once it has Bound steps; or it ends for want of memory, when nothing is known of it
def goes(+pr: Nt.Program, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), +pe: Prog.is(pr, y, st, ps), +w: Nat, +lim: Rg.Lim.room(As.fixed(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), w), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +h: Ss.Here, ready: Ai.Ready(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, h, f), known: Ri.Lim.input(q, f, i), said: {Tu.Turn.is_said(Fs.Flow.turn(1n+j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), f, i)) == True{} : Bool},
  +ww: Gc.Le(Fs.Turn.words(1n+j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), f, i), w)) -> Tv.Turn.at(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, i, 1n+j, n, Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), Nt.Program.turn(n, pr, i, As.state(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, h))):
  turn.goes(y, q, max, st, ps, pq, pu, pw, fine, w, lim, f, i, j, n, Nt.Program.turn(n, pr, i, As.state(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}, h)), opens(pr, y, q, max, st, ps, pq, pu, pw, fine, pe, n, f, i, h, ready, known), Tu.over.of(Fl.State.run(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), said),
    K.le.trans(Fs.State.words(Fs.Turn.start(f, i)), Fs.Turn.words(1n+j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), f, i), w, Rf.max.l(Fs.State.words(Fs.Turn.start(f, i)), Fs.Run.words(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i)))), ww), K.le.trans(Fs.Run.words(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i))), Fs.Turn.words(1n+j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), f, i), w, Rf.max.r(Fs.State.words(Fs.Turn.start(f, i)), Fs.Run.words(j, As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fl.State.step(As.bs(As.Lone{Ss.Fix{y, q, max, st, ps}, pq, pu, pw}), Fs.Turn.start(f, i)))), ww))

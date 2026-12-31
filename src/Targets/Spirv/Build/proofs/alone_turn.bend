# A lane alone: a turn in the low language and in Flow
# ====================================================
#
# As run_turn.bend of ../../../../Compiler/Select/proofs

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/run_goes.bend as Rg
import ../../../../Compiler/Select/proofs/run_input.bend as Ri
import ./alone_says.bend as Rq
import ./alone_goes.bend as Rh
import ./alone_input.bend as Ai
import ../../../../Compiler/Select/proofs/run_turn.bend as Tu
import ./alone_spec.bend as As
import ./alone_ends.bend as Ae

# What a turn says
# ----------------

def Turn.is(+x: As.Lone, t: Fs.Turn, +u: Nt.Turn) -> Data:
  match t:
    case Fs.Turn.halt{+out}:
      {u == Nt.Turn.halt{out} : Nt.Turn}
    case Fs.Turn.ask{+req, +k}:
      Hp.Ex(Ss.Here, h => Gc.And({u == Nt.Turn.ask{req, As.state(x, h)} : Nt.Turn}, Ai.Ready(x, h, Some{k})))
    case Fs.Turn.none{}:
      Gc.Alt({u == Nt.Turn.none{} : Nt.Turn}, {u == Nt.Turn.trap{} : Nt.Turn})
    case _:
      Empty

def ended(t: Fs.Turn, +x: As.Lone, +r: Nt.Res, h: Ae.Ended(x, t, r)) -> Turn.is(x, t, Ri.Status(r)):
  match t h:
    case Fs.Turn.halt{+out} Tuple{+s, Tuple{e, g}}:
      Tu.status.ret(r, Nt.Status.ok(), s, Nt.Turn.halt{out}, e, Tu.read.halt(s, out, g))
    case Fs.Turn.ask{+req, +k} Tuple{+h2, Tuple{e, Tuple{g, Tuple{waits, good}}}}:
      (h2, (Tu.status.ret(r, Nt.Status.more(), As.state(x, h2), Nt.Turn.ask{req, As.state(x, h2)}, e, Tu.read.ask(As.state(x, h2), req, g)), (waits, good)))
    case Fs.Turn.none{} Tuple{+s, e}:
      Inl{Tu.status.ret(r, Nt.Status.none(), s, Nt.Turn.none{}, e, {==})}
    case Fs.Turn.wrong{} no:
      Empty.absurd(Turn.is(x, Fs.Turn.wrong{}, Ri.Status(r)), no)
    case Fs.Turn.more{} no:
      Empty.absurd(Turn.is(x, Fs.Turn.more{}, Ri.Status(r)), no)

def stuck(+x: As.Lone, +r: Nt.Res, h: Rq.Final(x, Fl.Step.stuck{}, r)) -> Turn.is(x, Fs.Turn.none{}, Ri.Status(r)):
  match h:
    case Inl{Tuple{+s, e}}:
      Inl{Tu.status.ret(r, Nt.Status.none(), s, Nt.Turn.none{}, e, {==})}
    case Inr{e}:
      Inr{Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.trap{}, e)}

# LAW: a run that ends as Flow does says what Flow says
def final(e: Fl.Step, +x: As.Lone, +r: Nt.Res, h: Rq.Final(x, e, r)) -> Turn.is(x, Fs.Step.turn(e), Ri.Status(r)):
  match e:
    case Fl.Step.next{+s}:
      Empty.absurd(Turn.is(x, Fs.Turn.more{}, Ri.Status(r)), h)
    case Fl.Step.done{+v}:
      ended(Fs.Val.turn(v), x, r, h)
    case Fl.Step.stuck{}:
      stuck(x, r, h)
    case Fl.Step.wrong{}:
      Empty.absurd(Turn.is(x, Fs.Turn.wrong{}, Ri.Status(r)), h)

# By the steps of the low language
# --------------------------------

def Turn.says(+x: As.Lone, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +u: Nt.Turn) -> Data:
  Gc.Alt(Hp.Ex(Nat, m => {Fs.Flow.turn(m, As.bs(x), f, i) == Fs.Turn.wrong{} : Fs.Turn}), Gc.Alt({u == Nt.Turn.more{} : Nt.Turn}, Gc.Alt({u == Nt.Turn.memory{} : Nt.Turn}, Hp.Ex(Nat, m => Turn.is(x, Fs.Flow.turn(m, As.bs(x), f, i), u)))))

# Flow's first step is the call c
def first.step(+x: As.Lone, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +t: Fl.Step, e: {Fl.State.step(As.bs(x), Fs.Turn.start(f, i)) == t : Fl.Step}) -> {Fs.Flow.turn(1n+j, As.bs(x), f, i) == Fs.Step.turn(Fl.State.run(j, As.bs(x), t)) : Fs.Turn}:
  %e : {Fs.Flow.turn(1n+j, As.bs(x), f, i) == Fs.Step.turn(Fl.State.run(j, As.bs(x), _)) : Fs.Turn}
  {==}

def call.says(+x: As.Lone, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +r: Nt.Res, +t: Fl.Step, +e: {Fl.State.step(As.bs(x), Fs.Turn.start(f, i)) == t : Fl.Step}, h: Rq.Says(x, t, r)) -> Turn.says(x, f, i, Ri.Status(r)):
  match h:
    case Inl{Tuple{+j, w}}:
      Inl{(1n+j, Equal.trans(Fs.Turn, Fs.Flow.turn(1n+j, As.bs(x), f, i), Fs.Step.turn(Fl.State.run(j, As.bs(x), t)), Fs.Turn.wrong{}, first.step(x, f, i, j, t, e), Equal.cong(Fl.Step, Fs.Turn, z => Fs.Step.turn(z), Fl.State.run(j, As.bs(x), t), Fl.Step.wrong{}, w)))}
    case Inr{Inl{g}}:
      Inr{Inl{Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.more{}, g)}}
    case Inr{Inr{Inl{Tuple{+s, g}}}}:
      Inr{Inr{Inl{Tu.status.ret(r, Nt.Status.memory(), s, Nt.Turn.memory{}, g, {==})}}}
    case Inr{Inr{Inr{Tuple{+j, g}}}}:
      Inr{Inr{Inr{(1n+j, (%Equal.sym(Fs.Turn, Fs.Flow.turn(1n+j, As.bs(x), f, i), Fs.Step.turn(Fl.State.run(j, As.bs(x), t)), first.step(x, f, i, j, t, e)) : Turn.is(x, _, Ri.Status(r)); final(Fl.State.run(j, As.bs(x), t), x, r, g)))}}}

def stuck.says(+x: As.Lone, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +r: Nt.Res, e: {Fl.State.step(As.bs(x), Fs.Turn.start(f, i)) == Fl.Step.stuck{} : Fl.Step}, h: Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})) -> Turn.says(x, f, i, Ri.Status(r)):
  Inr{Inr{Inr{(1n, (%Equal.sym(Fl.Step, Fl.State.step(As.bs(x), Fs.Turn.start(f, i)), Fl.Step.stuck{}, e) : Turn.is(x, Fs.Step.turn(_), Ri.Status(r)); stuck(x, r, Inl{h})))}}}

# the turn u of n steps ends as in Flow, where the last step is e
def Turn.at(+x: As.Lone, +i: List<&2, Word(8n)>, +m: Nat, +n: Nat, +e: Fl.Step, +u: Nt.Turn) -> Data:
  Gc.Alt(Gc.And({u == Nt.Turn.more{} : Nt.Turn}, Gc.Lt(n, Tu.Bound(As.fixed(x), i, m, e))), Gc.Alt(Gc.And({u == Nt.Turn.memory{} : Nt.Turn}, {Hp.Lim.is_none(As.lq(x)) == True{} : Bool}), Turn.is(x, Fs.Step.turn(e), u)))

def full.at(+x: As.Lone, +i: List<&2, Word(8n)>, +m: Nat, +n: Nat, +e: Fl.Step, +r: Nt.Res, h: Ds.Ends.full(As.fixed(x), r)) -> Turn.at(x, i, m, n, e, Ri.Status(r)):
  match h:
    case Tuple{Tuple{+s, g}, none}:
      Inr{Inl{(Tu.status.ret(r, Nt.Status.memory(), s, Nt.Turn.memory{}, g, {==}), none)}}

# the first call has p steps, and Flow has j steps left there
def call.at(+x: As.Lone, +i: List<&2, Word(8n)>, +j: Nat, +n: Nat, +p: Nat, +w: Nat, +e: Fl.Step, +r: Nt.Res, le: Gc.Le(n, Nat.add(Ri.Open.steps(As.max(x), i), 1n+p)), +few: Gc.Le(w, Nat.add(2n, Nat.add(j, Nat.add(j, j)))), h: Rh.Goes(x, e, p, w, r)) -> Turn.at(x, i, 1n+j, n, e, Ri.Status(r)):
  match h:
    case Inl{Tuple{more, lt}}:
      Inl{(Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.more{}, more), K.le.lt(n, Tu.Bound(As.fixed(x), i, 1n+j, e), L.lin([n, p, w, j, Ri.Open.steps(As.max(x), i), Rg.Last(As.fixed(x), e)], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{4n}, L.P{L.C{1n}, L.P{L.P{L.P{L.C{2n}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.C{1n}, L.V{3n}}}}}, L.P{L.P{L.C{2n}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.C{1n}, L.V{3n}}}}}, L.P{L.C{2n}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.C{1n}, L.V{3n}}}}}}}, L.V{5n}}}},
        [L.F{L.V{0n}, L.P{L.V{4n}, L.P{L.C{1n}, L.V{1n}}}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}, L.V{5n}}}, L.F{L.V{2n}, L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}, L.F{L.V{2n}, L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}, L.F{L.V{2n}, L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}],
        (le, (K.lt.le(p, Rg.Bound(As.fixed(x), w, e), lt), (few, (few, (few, Unit{}))))), {==})))}
    case Inr{Inl{g}}:
      full.at(x, i, 1n+j, n, e, r, g)
    case Inr{Inr{g}}:
      Inr{Inr{final(e, x, r, g)}}

# no call, or no steps for it
def none.at(+x: As.Lone, +i: List<&2, Word(8n)>, +m: Nat, +n: Nat, +e: Fl.Step, +r: Nt.Res, le: Gc.Le(n, Nat.add(Ri.Open.steps(As.max(x), i), 0n)), g: {r == Nt.Res.more{} : Nt.Res}) -> Turn.at(x, i, m, n, e, Ri.Status(r)):
  Inl{(Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.more{}, g), K.le.lt(n, Tu.Bound(As.fixed(x), i, m, e), K.le.trans(1n+n, 1n+Ri.Open.steps(As.max(x), i), Tu.Bound(As.fixed(x), i, m, e), (%K.add.zero(Ri.Open.steps(As.max(x), i)) : Gc.Le(n, _); le), Tu.bound.open(As.fixed(x), i, m, e))))}

def open.at(+x: As.Lone, +i: List<&2, Word(8n)>, +m: Nat, +n: Nat, +e: Fl.Step, +u: Nt.Turn, g: {u == Nt.Turn.more{} : Nt.Turn}, lt: Gc.Lt(n, Ri.Open.steps(As.max(x), i))) -> Turn.at(x, i, m, n, e, u):
  Inl{(g, K.lt.le.lt(n, Ri.Open.steps(As.max(x), i), Tu.Bound(As.fixed(x), i, m, e), lt, K.le.trans(Ri.Open.steps(As.max(x), i), 1n+Ri.Open.steps(As.max(x), i), Tu.Bound(As.fixed(x), i, m, e), K.le.succ(Ri.Open.steps(As.max(x), i), Ri.Open.steps(As.max(x), i), K.le.refl(Ri.Open.steps(As.max(x), i))), Tu.bound.open(As.fixed(x), i, m, e))))}

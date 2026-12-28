# selection: a turn in the low language and in Flow
# =================================================
#
# The two turns agree (Turn.is) when they say the same. After a request the heap is there for
# the next turn (Ready).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_round.bend as Rd
import ./sim_makes.bend as Mk
import ./done_spec.bend as Ds
import ./run_flow.bend as Rf
import ./run_says.bend as Rs
import ./run_goes.bend as Rg
import ./run_open.bend as Op
import ./run_input.bend as Ri

# What a turn says
# ----------------

def Turn.is(+x: Ss.Fix, t: Fs.Turn, +u: Nt.Turn) -> Data:
  match t:
    case Fs.Turn.halt{+out}:
      {u == Nt.Turn.halt{out} : Nt.Turn}
    case Fs.Turn.ask{+req, +k}:
      Hp.Ex(Ss.Here, h => Gc.And({u == Nt.Turn.ask{req, Ss.Here.state(h)} : Nt.Turn}, Ri.Ready(x, h, Some{k})))
    case Fs.Turn.none{}:
      Gc.Alt({u == Nt.Turn.none{} : Nt.Turn}, {u == Nt.Turn.trap{} : Nt.Turn})
    case _:
      Empty

def next.holds(h: Ss.Here, -z: Gc.Tree, a: Ds.Here.next(h, z)) -> Ss.Here.holds(h, z, Op.Here.next(h)):
  match h:
    case Ss.Here{_, _, _, _, _}:
      a

def read.halt(+s: Nt.State, +out: List<&2, Word(8n)>, e: {Nt.State.read(s) == Some{out} : Maybe<&2, List<&2, Word(8n)>>}) -> {Nt.Turn.status(Nt.Status.ok(), s) == Nt.Turn.halt{out} : Nt.Turn}:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nt.State.read(s), Some{out}, e) : {Nt.Turn.read(_, bs => Nt.Turn.halt{bs}) == Nt.Turn.halt{out} : Nt.Turn}
  {==}

def read.ask(+s: Nt.State, +req: List<&2, Word(8n)>, e: {Nt.State.read(s) == Some{req} : Maybe<&2, List<&2, Word(8n)>>}) -> {Nt.Turn.status(Nt.Status.more(), s) == Nt.Turn.ask{req, s} : Nt.Turn}:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nt.State.read(s), Some{req}, e) : {Nt.Turn.read(_, bs => Nt.Turn.ask{bs, s}) == Nt.Turn.ask{req, s} : Nt.Turn}
  {==}

# the status of the run r
def status.ret(-r: Nt.Res, +w: Nt.Wd, +s: Nt.State, +u: Nt.Turn, e: {r == Nt.Res.ret{w, s} : Nt.Res}, g: {Nt.Turn.status(w, s) == u : Nt.Turn}) -> {Ri.Status(r) == u : Nt.Turn}:
  %Equal.sym(Nt.Res, r, Nt.Res.ret{w, s}, e) : {Ri.Status(_) == u : Nt.Turn}
  g

def ended(t: Fs.Turn, +x: Ss.Fix, +r: Nt.Res, h: Ds.Ended(x, t, r)) -> Turn.is(x, t, Ri.Status(r)):
  match t h:
    case Fs.Turn.halt{+out} Tuple{+s, Tuple{e, g}}:
      status.ret(r, Nt.Status.ok(), s, Nt.Turn.halt{out}, e, read.halt(s, out, g))
    case Fs.Turn.ask{+req, +k} Tuple{+h2, Tuple{e, Tuple{g, Tuple{live, Tuple{hn, good}}}}}:
      (h2, (status.ret(r, Nt.Status.more(), Ss.Here.state(h2), Nt.Turn.ask{req, Ss.Here.state(h2)}, e, read.ask(Ss.Here.state(h2), req, g)), (live, (next.holds(h2, Re.Tree.of(k), hn), good))))
    case Fs.Turn.none{} Tuple{+s, e}:
      Inl{status.ret(r, Nt.Status.none(), s, Nt.Turn.none{}, e, {==})}
    case Fs.Turn.wrong{} no:
      Empty.absurd(Turn.is(x, Fs.Turn.wrong{}, Ri.Status(r)), no)
    case Fs.Turn.more{} no:
      Empty.absurd(Turn.is(x, Fs.Turn.more{}, Ri.Status(r)), no)

def stuck(+x: Ss.Fix, +r: Nt.Res, h: Rs.Final(x, Fl.Step.stuck{}, r)) -> Turn.is(x, Fs.Turn.none{}, Ri.Status(r)):
  match h:
    case Inl{Tuple{+s, e}}:
      Inl{status.ret(r, Nt.Status.none(), s, Nt.Turn.none{}, e, {==})}
    case Inr{e}:
      Inr{Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.trap{}, e)}

# LAW: a run that ends as Flow does says what Flow says
def final(e: Fl.Step, +x: Ss.Fix, +r: Nt.Res, h: Rs.Final(x, e, r)) -> Turn.is(x, Fs.Step.turn(e), Ri.Status(r)):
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

def Turn.says(+x: Ss.Fix, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +u: Nt.Turn) -> Data:
  Gc.Alt(Hp.Ex(Nat, m => {Fs.Flow.turn(m, Ss.Fix.bs(x), f, i) == Fs.Turn.wrong{} : Fs.Turn}), Gc.Alt({u == Nt.Turn.more{} : Nt.Turn}, Gc.Alt({u == Nt.Turn.memory{} : Nt.Turn}, Hp.Ex(Nat, m => Turn.is(x, Fs.Flow.turn(m, Ss.Fix.bs(x), f, i), u)))))

# Flow's first step is the call c
def first.step(+x: Ss.Fix, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +t: Fl.Step, e: {Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == t : Fl.Step}) -> {Fs.Flow.turn(1n+j, Ss.Fix.bs(x), f, i) == Fs.Step.turn(Fl.State.run(j, Ss.Fix.bs(x), t)) : Fs.Turn}:
  %e : {Fs.Flow.turn(1n+j, Ss.Fix.bs(x), f, i) == Fs.Step.turn(Fl.State.run(j, Ss.Fix.bs(x), _)) : Fs.Turn}
  {==}

def call.says(+x: Ss.Fix, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +r: Nt.Res, +t: Fl.Step, +e: {Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == t : Fl.Step}, h: Rs.Says(x, t, r)) -> Turn.says(x, f, i, Ri.Status(r)):
  match h:
    case Inl{Tuple{+j, w}}:
      Inl{(1n+j, Equal.trans(Fs.Turn, Fs.Flow.turn(1n+j, Ss.Fix.bs(x), f, i), Fs.Step.turn(Fl.State.run(j, Ss.Fix.bs(x), t)), Fs.Turn.wrong{}, first.step(x, f, i, j, t, e), Equal.cong(Fl.Step, Fs.Turn, z => Fs.Step.turn(z), Fl.State.run(j, Ss.Fix.bs(x), t), Fl.Step.wrong{}, w)))}
    case Inr{Inl{g}}:
      Inr{Inl{Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.more{}, g)}}
    case Inr{Inr{Inl{Tuple{+s, g}}}}:
      Inr{Inr{Inl{status.ret(r, Nt.Status.memory(), s, Nt.Turn.memory{}, g, {==})}}}
    case Inr{Inr{Inr{Tuple{+j, g}}}}:
      Inr{Inr{Inr{(1n+j, (%Equal.sym(Fs.Turn, Fs.Flow.turn(1n+j, Ss.Fix.bs(x), f, i), Fs.Step.turn(Fl.State.run(j, Ss.Fix.bs(x), t)), first.step(x, f, i, j, t, e)) : Turn.is(x, _, Ri.Status(r)); final(Fl.State.run(j, Ss.Fix.bs(x), t), x, r, g)))}}}

def stuck.says(+x: Ss.Fix, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +r: Nt.Res, e: {Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == Fl.Step.stuck{} : Fl.Step}, h: Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})) -> Turn.says(x, f, i, Ri.Status(r)):
  Inr{Inr{Inr{(1n, (%Equal.sym(Fl.Step, Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)), Fl.Step.stuck{}, e) : Turn.is(x, Fs.Step.turn(_), Ri.Status(r)); stuck(x, r, Inl{h})))}}}

# By the steps of Flow
# --------------------

def Turn.is_said(t: Fs.Turn) -> Bool:
  match t:
    case Fs.Turn.wrong{}:
      False{}
    case Fs.Turn.more{}:
      False{}
    case _:
      True{}

def over.of(e: Fl.Step, h: {Turn.is_said(Fs.Step.turn(e)) == True{} : Bool}) -> {Rs.Over.is(e) == True{} : Bool}:
  match e:
    case Fl.Step.next{+s}:
      K.ff({Rs.Over.is(Fl.Step.next{s}) == True{} : Bool}, h)
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      K.ff({Rs.Over.is(Fl.Step.wrong{}) == True{} : Bool}, h)

# enough steps for a turn with the input i that takes m steps in Flow and ends with e there
def Bound(+x: Ss.Fix, +i: List<&2, Word(8n)>, +m: Nat, e: Fl.Step) -> Nat:
  Nat.add(Ri.Open.steps(Ss.Fix.max(x), i), 1n+Rg.Bound(x, Nat.add(2n, Nat.add(m, Nat.add(m, m))), e))

# the turn u of n steps ends as in Flow, where the last step is e
def Turn.at(+x: Ss.Fix, +i: List<&2, Word(8n)>, +m: Nat, +n: Nat, +e: Fl.Step, +u: Nt.Turn) -> Data:
  Gc.Alt(Gc.And({u == Nt.Turn.more{} : Nt.Turn}, Gc.Lt(n, Bound(x, i, m, e))), Gc.Alt(Gc.And({u == Nt.Turn.memory{} : Nt.Turn}, {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}), Turn.is(x, Fs.Step.turn(e), u)))

def bound.open(+x: Ss.Fix, +i: List<&2, Word(8n)>, +m: Nat, +e: Fl.Step) -> Gc.Le(1n+Ri.Open.steps(Ss.Fix.max(x), i), Bound(x, i, m, e)):
  L.lin([Ri.Open.steps(Ss.Fix.max(x), i), Rg.Bound(x, Nat.add(2n, Nat.add(m, Nat.add(m, m))), e)], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, Nil{}, Unit{}, {==})

def full.at(+x: Ss.Fix, +i: List<&2, Word(8n)>, +m: Nat, +n: Nat, +e: Fl.Step, +r: Nt.Res, h: Ds.Ends.full(x, r)) -> Turn.at(x, i, m, n, e, Ri.Status(r)):
  match h:
    case Tuple{Tuple{+s, g}, none}:
      Inr{Inl{(status.ret(r, Nt.Status.memory(), s, Nt.Turn.memory{}, g, {==}), none)}}

# the first call has p steps, and Flow has j steps left there
def call.at(+x: Ss.Fix, +i: List<&2, Word(8n)>, +j: Nat, +n: Nat, +p: Nat, +w: Nat, +e: Fl.Step, +r: Nt.Res, le: Gc.Le(n, Nat.add(Ri.Open.steps(Ss.Fix.max(x), i), 1n+p)), +few: Gc.Le(w, Nat.add(2n, Nat.add(j, Nat.add(j, j)))), h: Rg.Goes(x, e, p, w, r)) -> Turn.at(x, i, 1n+j, n, e, Ri.Status(r)):
  match h:
    case Inl{Tuple{more, lt}}:
      Inl{(Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.more{}, more), K.le.lt(n, Bound(x, i, 1n+j, e), L.lin([n, p, w, j, Ri.Open.steps(Ss.Fix.max(x), i), Rg.Last(x, e)], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{4n}, L.P{L.C{1n}, L.P{L.P{L.P{L.C{2n}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.C{1n}, L.V{3n}}}}}, L.P{L.P{L.C{2n}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.C{1n}, L.V{3n}}}}}, L.P{L.C{2n}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.P{L.C{1n}, L.V{3n}}, L.P{L.C{1n}, L.V{3n}}}}}}}, L.V{5n}}}},
        [L.F{L.V{0n}, L.P{L.V{4n}, L.P{L.C{1n}, L.V{1n}}}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}, L.V{5n}}}, L.F{L.V{2n}, L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}, L.F{L.V{2n}, L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}, L.F{L.V{2n}, L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}],
        (le, (K.lt.le(p, Rg.Bound(x, w, e), lt), (few, (few, (few, Unit{}))))), {==})))}
    case Inr{Inl{g}}:
      full.at(x, i, 1n+j, n, e, r, g)
    case Inr{Inr{g}}:
      Inr{Inr{final(e, x, r, g)}}

# no call, or no steps for it
def none.at(+x: Ss.Fix, +i: List<&2, Word(8n)>, +m: Nat, +n: Nat, +e: Fl.Step, +r: Nt.Res, le: Gc.Le(n, Nat.add(Ri.Open.steps(Ss.Fix.max(x), i), 0n)), g: {r == Nt.Res.more{} : Nt.Res}) -> Turn.at(x, i, m, n, e, Ri.Status(r)):
  Inl{(Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.more{}, g), K.le.lt(n, Bound(x, i, m, e), K.le.trans(1n+n, 1n+Ri.Open.steps(Ss.Fix.max(x), i), Bound(x, i, m, e), (%K.add.zero(Ri.Open.steps(Ss.Fix.max(x), i)) : Gc.Le(n, _); le), bound.open(x, i, m, e))))}

def open.at(+x: Ss.Fix, +i: List<&2, Word(8n)>, +m: Nat, +n: Nat, +e: Fl.Step, +u: Nt.Turn, g: {u == Nt.Turn.more{} : Nt.Turn}, lt: Gc.Lt(n, Ri.Open.steps(Ss.Fix.max(x), i))) -> Turn.at(x, i, m, n, e, u):
  Inl{(g, K.lt.le.lt(n, Ri.Open.steps(Ss.Fix.max(x), i), Bound(x, i, m, e), lt, K.le.trans(Ri.Open.steps(Ss.Fix.max(x), i), 1n+Ri.Open.steps(Ss.Fix.max(x), i), Bound(x, i, m, e), K.le.succ(Ri.Open.steps(Ss.Fix.max(x), i), Ri.Open.steps(Ss.Fix.max(x), i), K.le.refl(Ri.Open.steps(Ss.Fix.max(x), i))), bound.open(x, i, m, e))))}

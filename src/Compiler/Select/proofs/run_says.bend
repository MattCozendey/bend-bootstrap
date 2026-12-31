# selection: what the end of a run says, from one call to the next
# ================================================================
#
# For run_calls.bend. Says: whatever the run in the low language says, Flow says too.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ./sim_spec.bend as Ss
import ./sim_round.bend as Rd
import ./done_spec.bend as Ds
import ./run_flow.bend as Rf

# Ends
# ----

# the run r of a turn whose steps in Flow end with e
def Final(+x: Ss.Fix, e: Fl.Step, +r: Nt.Res) -> Data:
  match e:
    case Fl.Step.done{+v}:
      Ds.Ended(x, Fs.Val.turn(v), r)
    case Fl.Step.stuck{}:
      Gc.Alt(Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res}), {r == Nt.Res.trap{} : Nt.Res})
    case _:
      Empty

# e is one of these two
def Over.is(e: Fl.Step) -> Bool:
  match e:
    case Fl.Step.done{_}:
      True{}
    case Fl.Step.stuck{}:
      True{}
    case _:
      False{}

def Says(+x: Ss.Fix, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nat, i => {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.wrong{} : Fl.Step}), Gc.Alt({r == Nt.Res.more{} : Nt.Res}, Gc.Alt(Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}),
    Hp.Ex(Nat, i => Final(x, Fl.State.run(i, Ss.Fix.bs(x), t), r)))))

# The low language counts
# -----------------------

# what r says from the step u on, it says from t on, which gets there
def says.on(+x: Ss.Fix, +i: Nat, +t: Fl.Step, +s: Fl.State, +u: Fl.Step, +r: Nt.Res, +e: {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.next{s} : Fl.Step}, +g: {Fl.State.step(Ss.Fix.bs(x), s) == u : Fl.Step}, h: Says(x, u, r)) -> Says(x, t, r):
  match h:
    case Inl{Tuple{+j, w}}:
      Inl{(Nat.add(i, 1n+j), Equal.trans(Fl.Step, Fl.State.run(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), Fl.State.run(j, Ss.Fix.bs(x), u), Fl.Step.wrong{}, Rf.run.on(i, j, Ss.Fix.bs(x), t, s, u, e, g), w))}
    case Inr{Inl{more}}:
      Inr{Inl{more}}
    case Inr{Inr{Inl{full}}}:
      Inr{Inr{Inl{full}}}
    case Inr{Inr{Inr{Tuple{+j, f}}}}:
      Inr{Inr{Inr{(Nat.add(i, 1n+j), (%Equal.sym(Fl.Step, Fl.State.run(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), Fl.State.run(j, Ss.Fix.bs(x), u), Rf.run.on(i, j, Ss.Fix.bs(x), t, s, u, e, g)) : Final(x, _, r); f))}}}

def says.same(-x: Ss.Fix, -t: Fl.Step, -u: Fl.Step, -r: Nt.Res, e: {t == u : Fl.Step}, h: Says(x, u, r)) -> Says(x, t, r):
  %Equal.sym(Fl.Step, t, u, e) : Says(x, _, r)
  h

# A turn, by the steps of the low language
# ----------------------------------------

# a call that is made: r is the run of the function
def made(+x: Ss.Fix, +n: Nat, +d: Ss.Call, +p: Nat, +r: Nt.Res, lt: Gc.Lt(p, n), mk: Ss.Is.call(x, d, p, r), ih: @+d: Ss.Call -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(p, n) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), d), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), d), r):
  match mk:
    case Tuple{+o2, Tuple{+ws2, Tuple{+h2, Tuple{e, Tuple{Tuple{names2, suits2}, Tuple{live2, Tuple{all2, good2}}}}}}}:
      %Equal.sym(Nt.Res, r, Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)), e) : Says(x, Ss.Call.step(Ss.Fix.bs(x), d), _)
      ih(d, p, o2, ws2, h2, lt, good2, live2, all2, names2, suits2)

def says.next(+x: Ss.Fix, +n: Nat, +t: Fl.Step, +r: Nt.Res, h: Rd.Round.next(x, 3n, n, t, r), ih: @+d: Ss.Call -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(p, n) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), d), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Says(x, t, r):
  match h:
    case Tuple{+i, Tuple{+s, Tuple{+d, Tuple{+p, Tuple{Tuple{+e, _}, Tuple{+g, Tuple{_, Tuple{_, Tuple{Tuple{lt, _}, mk}}}}}}}}}:
      says.on(x, i, t, s, Ss.Call.step(Ss.Fix.bs(x), d), r, e, g, made(x, n, d, p, r, lt, mk, ih))

def says.pass(+x: Ss.Fix, +n: Nat, +c: Ss.Call, +r: Nt.Res, h: Rd.Round.pass(x, 3n, n, c, r), ih: @+d: Ss.Call -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(p, n) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), d), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), c), r):
  match h:
    case Tuple{+d, Tuple{+p, Tuple{+e, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{lt, _}, mk}}}}}}}:
      says.same(x, Ss.Call.step(Ss.Fix.bs(x), c), Ss.Call.step(Ss.Fix.bs(x), d), r, e, made(x, n, d, p, r, lt, mk, ih))

def stuck.final(+x: Ss.Fix, +t: Fl.Step, +r: Nt.Res, +i: Nat, e: {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.stuck{} : Fl.Step}, h: Final(x, Fl.Step.stuck{}, r)) -> Final(x, Fl.State.run(i, Ss.Fix.bs(x), t), r):
  %Equal.sym(Fl.Step, Fl.State.run(i, Ss.Fix.bs(x), t), Fl.Step.stuck{}, e) : Final(x, _, r)
  h

def says.round(+x: Ss.Fix, +n: Nat, +c: Ss.Call, +r: Nt.Res, h: Rd.Round(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, n, c, r), ih: @+d: Ss.Call -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(p, n) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), d), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), c), r):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{Tuple{+i, e}, g}}}:
      Inr{Inr{Inr{(i, stuck.final(x, Ss.Call.step(Ss.Fix.bs(x), c), r, i, e, g))}}}
    case Inr{Inr{Inl{Tuple{more, _}}}}:
      Inr{Inl{more}}
    case Inr{Inr{Inr{Inl{Tuple{full, _}}}}}:
      Inr{Inr{Inl{full}}}
    case Inr{Inr{Inr{Inr{Inl{g}}}}}:
      says.next(x, n, Ss.Call.step(Ss.Fix.bs(x), c), r, g, ih)
    case Inr{Inr{Inr{Inr{Inr{g}}}}}:
      says.pass(x, n, c, r, g, ih)

# the last call
def says.last(+x: Ss.Fix, +n: Nat, +v: Fl.Val, +r: Nt.Res, h: Gc.Alt(Ss.Ends.more(Ds.Done.steps(Ss.Fix.max(x), v), n, r), Gc.Alt(Ds.Ends.full(x, r), Ds.Ended(x, Fs.Val.turn(v), r)))) -> Says(x, Fl.Step.done{v}, r):
  match h:
    case Inl{Tuple{more, _}}:
      Inr{Inl{more}}
    case Inr{Inl{Tuple{full, _}}}:
      Inr{Inr{Inl{full}}}
    case Inr{Inr{g}}:
      Inr{Inr{Inr{(0n, g)}}}

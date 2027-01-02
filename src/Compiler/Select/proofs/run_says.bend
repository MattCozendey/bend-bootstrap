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
import ../../../Shared/proofs/lin.bend as L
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

# A turn, by the steps of the low language
# ----------------------------------------

# a call that is made: r is the run of the function
def made(+x: Ss.Fix, +n: Nat, +d: Ss.Call, +p: Nat, +r: Nt.Res, lt: Gc.Lt(p, n), mk: Ss.Is.call(x, d, p, r), ih: @+d: Ss.Call -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(p, n) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), d), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), d), r):
  match mk:
    case Tuple{+o2, Tuple{+ws2, Tuple{+h2, Tuple{e, Tuple{Tuple{names2, suits2}, Tuple{live2, Tuple{all2, good2}}}}}}}:
      %Equal.sym(Nt.Res, r, Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)), e) : Says(x, Ss.Call.step(Ss.Fix.bs(x), d), _)
      ih(d, p, o2, ws2, h2, lt, good2, live2, all2, names2, suits2)

def says.round(+x: Ss.Fix, +n: Nat, +c: Ss.Call, +r: Nt.Res, h: Rd.Round(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, n, c, r), ih: @+d: Ss.Call -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(p, n) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), d), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), c), r):
  match h:
    case Inl{_}:
      h
    case Inr{Inl{Tuple{Tuple{+i, e}, g}}}:
      Inr{Inr{Inr{(i, (%Equal.sym(Fl.Step, Fl.State.run(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), Fl.Step.stuck{}, e) : Final(x, _, r); g))}}}
    case Inr{Inr{Inl{Tuple{more, _}}}}:
      Inr{Inl{more}}
    case Inr{Inr{Inr{Inl{Tuple{full, _}}}}}:
      Inr{Inr{Inl{full}}}
    case Inr{Inr{Inr{Inr{Inl{g}}}}}:
      match g:
        case Tuple{+i2, Tuple{+s, Tuple{+d2, Tuple{+p2, Tuple{+e2, Tuple{+g2, Tuple{_, Tuple{Tuple{lt, _}, mk}}}}}}}}:
          {\{Inl: \{Tuple: +j => w => Inl{(Nat.add(i2, 1n+j), Equal.trans(Fl.Step, Fl.State.run(Nat.add(i2, 1n+j), Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d2)), Fl.Step.wrong{}, Rf.run.on(i2, j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s, Ss.Call.step(Ss.Fix.bs(x), d2), e2, g2), w))}; \{}}; \{Inr: \{Inl: +w1640 => Inr{Inl{w1640}}; \{Inr: \{Inl: +w1641 => Inr{Inr{Inl{w1641}}}; \{Inr: \{Tuple: +j => f => Inr{Inr{Inr{(Nat.add(i2, 1n+j), (%Equal.sym(Fl.Step, Fl.State.run(Nat.add(i2, 1n+j), Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d2)), Rf.run.on(i2, j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s, Ss.Call.step(Ss.Fix.bs(x), d2), e2, g2)) : Final(x, _, r); f))}}}; \{}}; \{}}}; \{}}}; \{}}} : @h3: Says(x, Ss.Call.step(Ss.Fix.bs(x), d2), r) -> Says(x, Ss.Call.step(Ss.Fix.bs(x), c), r)}(made(x, n, d2, p2, r, lt, mk, ih))
    case Inr{Inr{Inr{Inr{Inr{g}}}}}:
      match g:
        case Tuple{+d3, Tuple{+p3, Tuple{+e3, Tuple{_, Tuple{_, Tuple{Tuple{lt2, _}, mk2}}}}}}:
          %Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Ss.Call.step(Ss.Fix.bs(x), d3), e3) : Says(x, _, r)
          made(x, n, d3, p3, r, lt2, mk2, ih)

# the last call
def says.last(+x: Ss.Fix, +n: Nat, +v: Fl.Val, +r: Nt.Res, h: Gc.Alt(Ss.Ends.more(Ds.Done.steps(Ss.Fix.max(x), v), n, r), Gc.Alt(Ds.Ends.full(x, r), Ds.Ended(x, Fs.Val.turn(v), r)))) -> Says(x, Fl.Step.done{v}, r):
  match h:
    case Inl{Tuple{more, _}}:
      Inr{Inl{more}}
    case Inr{Inl{Tuple{full, _}}}:
      Inr{Inr{Inl{full}}}
    case Inr{Inr{g}}:
      Inr{Inr{Inr{(0n, g)}}}

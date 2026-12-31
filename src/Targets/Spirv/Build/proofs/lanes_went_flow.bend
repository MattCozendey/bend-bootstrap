# The steps of Flow of a jump, as Went asks for them
# ==================================================
#
# The premise Steps of ./lanes_went_next.bend, from what Jump.law of ./lanes_jump_tasks.bend asks of a jump. FACT runs: the call c goes on by Flow up to the call d (Fr.Far): that is 1 step or more. FACT passes: c goes over into d.
# Both for a task that is fine before the jump and after it, and whose call d is not the enter of its own offer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ./lanes_state.bend as S
import ./lanes_tasks.bend as Ta
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_far.bend as Fr
import ./lanes_went.bend as W
import ./lanes_opens.bend as Op
import ./lanes_went_next.bend as Nx

# Flow comes to u, so the call was not the end
def not.done(s: Fl.Step, i: Nat, +bs: P.Bls(), +gs: P.Fs(), h: Ss.Above(i, bs, s, gs)) -> {W.Step.is_done(s) == False{} : Bool}:
  match s i:
    case Fl.Step.next{_} _:
      {==}
    case Fl.Step.done{+v} 0n:
      Empty.absurd({W.Step.is_done(Fl.Step.done{v}) == False{} : Bool}, h)
    case Fl.Step.done{+v} 1n+_:
      Empty.absurd({W.Step.is_done(Fl.Step.done{v}) == False{} : Bool}, h)
    case Fl.Step.stuck{} _:
      {==}
    case Fl.Step.wrong{} _:
      {==}

def far.done(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call, h: Fr.Far(bs, i, u, s, d)) -> {W.Step.is_done(s) == False{} : Bool}:
  match h:
    case Tuple{Tuple{_, a}, _}:
      not.done(s, i, bs, Ss.Step.frames(s), a)

def far.run(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call, h: Fr.Far(bs, i, u, s, d)) -> {Fl.State.run(1n+i, bs, s) == Ss.Call.step(bs, d) : Fl.Step}:
  match h:
    case Tuple{p, Tuple{e, _}}:
      Equal.trans(Fl.Step, Fl.State.run(1n+i, bs, s), Fl.State.step(bs, u), Ss.Call.step(bs, d), B.next.run(i, bs, s, u, B.path.run(i, bs, s, u, p)), e)

def far.path(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call, h: Fr.Far(bs, i, u, s, d)) -> Ss.Path(i, bs, s, u):
  match h:
    case Tuple{p, _}:
      p

# the point went on by 1 + i steps
def point(own: Maybe<&2, S.Own>, +bs: P.Bls(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, +h: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), o: Fr.Own.on(bs, own, c)) -> W.Point.went(own, bs, S.Point.call{c}, S.Point.call{d}, 1n+i):
  match own:
    case None{}:
      far.run(bs, i, u, Ss.Call.step(bs, c), d, h)
    case Some{S.Own{_, +a, +fs}}:
      +gs = {Nc.Beside.frames(S.Offer.beside(a), fs) : P.Fs()}
      +l = {B.on.over(Ta.Call.rest(bs, c), gs, o) : P.Over(Ta.Call.rest(bs, c), gs)}
      Inr{Inl{(K.le.of_zero(i), (far.run(bs, i, u, Ss.Call.step(bs, c), d, h),
        (%Equal.sym(Nat, Nat.sub(i, 0n), i, B.sub.zero(i)) : Ss.Above(_, bs, Ss.Call.step(bs, c), gs); B.path.down(Ss.Call.step(bs, c), i, bs, u, gs, far.path(bs, i, u, Ss.Call.step(bs, c), d, h), Fr.far.zero(bs, i, u, Ss.Call.step(bs, c), d, gs, h, l)))))}}

# FACT. s: the start of the turn. f: the task is fine at d, as Jump.law gives it
def runs(+bs: P.Bls(), +s: Fl.Step, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +d: Ss.Call, +es: List<&2, S.Entry>, +i: Nat, +u: Fl.State, +h: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), o: Fr.Own.on(bs, own, c), f: S.Task.fine(bs, s, Nx.Runs(l, own, d, es)), +b: W.Point.begun(own, S.Point.call{d}),
  k: Gc.Le(List.length(&2, S.Entry, es), 8n)) -> Nx.Steps(bs, l, own, c, d, es, 1n+i):
  (point(own, bs, i, u, c, d, h, o), Inl{(K.le.of_zero(i), (far.done(bs, i, u, Ss.Call.step(bs, c), d, h), Op.new(bs, s, own, S.Hand.runs{l}, S.Point.call{d}, es, f, b, k)))})

# a call that goes over enters no frame
def begun(own: Maybe<&2, S.Own>, c: Ss.Call, +d: Ss.Call, h: Gc.Le(1n+W.Call.passes(d), W.Call.passes(c))) -> W.Point.begun(own, S.Point.call{c}):
  match own c:
    case None{} _:
      {==}
    case Some{S.Own{_, S.Offer{Fl.Frame{_, _}, _}, _}} Ss.Call.done{_}:
      {==}
    case Some{S.Own{+i, S.Offer{Fl.Frame{+f, +vs}, +r}, +fs}} Ss.Call.block{+g, +w, +ws, +rs}:
      K.ff(W.Point.begun(Some{S.Own{i, S.Offer{Fl.Frame{f, vs}, r}, fs}}, S.Point.call{Ss.Call.block{g, w, ws, rs}}), h)
    case Some{S.Own{_, S.Offer{Fl.Frame{_, _}, _}, _}} Ss.Call.eval{_, _}:
      {==}
    case Some{S.Own{_, S.Offer{Fl.Frame{_, _}, _}, _}} Ss.Call.apply{_, _, _, _}:
      {==}
    case Some{S.Own{_, S.Offer{Fl.Frame{_, _}, _}, _}} Ss.Call.call{_, _, _, _, _}:
      {==}

def run.none(+bl: S.Blocks(), s: Fl.Step) -> {Fl.State.run(0n, bl, s) == s : Fl.Step}:
  match s:
    case Fl.Step.next{_}:
      {==}
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def over(own: Maybe<&2, S.Own>, +bs: P.Bls(), +c: Ss.Call, +d: Ss.Call, +g: Th.Goes.over(c, d), +e: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, b: W.Point.begun(own, S.Point.call{d})) -> W.Point.went(own, bs, S.Point.call{c}, S.Point.call{d}, 0n):
  match own:
    case None{}:
      Equal.trans(Fl.Step, Fl.State.run(0n, bs, Ss.Call.step(bs, c)), Ss.Call.step(bs, c), Ss.Call.step(bs, d), run.none(bs, Ss.Call.step(bs, c)), e)
    case Some{S.Own{+i, +o, +fs}}:
      Inl{({==}, Inr{((begun(Some{S.Own{i, o, fs}}, c, d, Nx.over(c, d, g)), b), e)})}

# FACT
def passes(+bs: P.Bls(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +d: Ss.Call, +es: List<&2, S.Entry>, +g: Th.Goes.over(c, d), +e: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, b: W.Point.begun(own, S.Point.call{d})) -> Nx.Steps(bs, l, own, c, d, es, 0n):
  (over(own, bs, c, d, g, e, b), Inr{({==}, g)})

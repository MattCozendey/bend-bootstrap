# Back.at and Resume.at of lanes_stay_ways.bend ask too much of the tasks
# =======================================================================
#
# Both end in Ki.Goes, and with cells before the pass that asks Ki.Tasked: a lane that works on has the tasks as they were, or it had a task that RUNS on it before (Tasked.on: Has(ts, Runs(l, own, c, es))).
# But before the way back the program is parked (S.Hand.parks), and before the helper goes on its task leaves (S.Hand.leaves). Behind the pass the same task runs on the lane.
#
# COUNTEREXAMPLE, Back.at. The first lane has parked the program [root: own None, hand parks, waits for the offer 1] and is idle: 17 = 0. The lane 1 ended the offer 1 in the dispatch before. So the first lane goes back (Stage 11).
#   before   ts = [Task{None, parks, waits{1, ..}, es}]                   no task runs on the lane 0
#   behind   us = [Task{None, runs{0}, call{e}, es}]                      us is not ts, and Tasked.on has no Runs(0, ..) in ts
# COUNTEREXAMPLE, Resume.at. The lane l >= 1 leaves the task of its offer id and waits for the offer id2, which has its value now.
#   before   ts = [.., Task{Some{id ..}, leaves{l}, waits{id2, ..}, es}]  no task runs on the lane l
#   behind   us = [.., Task{Some{id ..}, runs{l}, call{e}, es}]
#
# LEMMA none: with no task that runs on l before, and one behind, Tasked has no proof.
# The other end of Ends, Stopped, is no way out: both lanes have turns left, and in L.Turns only the first pass may be a turn.
#
# What holds is Tasked of lanes_stay_ways.bend (Handed): there the lane has the task in its hand before in each way (Mine: runs, leaves, parks). LEMMA handed: it holds for both examples.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_stay_kind.bend as Ki
import ./lanes_stay_ways.bend as Wy

def Ts() -> Data:
  List<&2, S.Task>

def runs(+h: S.Hand, +l: Nat) -> Data:
  {h == S.Hand.runs{l} : S.Hand}

# no task of ts runs on the lane l
def Free(ts: Ts(), +l: Nat) -> Type:
  match ts:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      (runs(Tl.Task.hand(x), l) -> Empty) & Free(rest, l)

def free.has(ts: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, f: Free(ts, l), h: Ki.Has(ts, Nc.Runs(l, own, c, es))) -> Empty:
  match ts f h:
    case Nil{} _ h:
      h
    case Con{+x, rest} Tuple{no, _} Inl{e}:
      no(Equal.cong(S.Task, S.Hand, t => Tl.Task.hand(t), x, Nc.Runs(l, own, c, es), e))
    case Con{+x, rest} Tuple{_, f} Inr{h}:
      free.has(rest, l, own, c, es, f, h)

def on(+l: Nat, +cs: S.Cells, +ts: Ts(), +us: Ts(), f: Free(ts, l), t: Ki.Tasked.on(l, cs, ts, us)) -> Empty:
  match t:
    case Tuple{+own, Tuple{+c, Tuple{+es, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{h, _}, _}}}}}}}:
      free.has(ts, l, own, c, es, f, h)

# LEMMA
def none(+l: Nat, +cs: S.Cells, +ts: Ts(), +us: Ts(), +own: Maybe<&2, S.Own>, +e: Ss.Call, +fs: List<&2, S.Entry>, f: Free(ts, l), b: Ki.Has(us, Nc.Runs(l, own, e, fs)), t: Ki.Tasked(Some{cs}, l, ts, us)) -> Empty:
  match t:
    case Inl{q}:
      free.has(ts, l, own, e, fs, f, (%q : Ki.Has(_, Nc.Runs(l, own, e, fs)) ; b))
    case Inr{t}:
      on(l, cs, ts, us, f, t)

# LEMMA
def handed(+cs: S.Cells, +p: S.Point, +e: Ss.Call, +es: List<&2, S.Entry>) -> Wy.Tasked(Some{cs}, 0n, Con{S.Task{None{}, S.Hand.parks{}, p, es}, Nil{}}, Con{Nc.Runs(0n, None{}, e, es), Nil{}}):
  (Inr{Inl{Inl{({==}, ({==}, ({==}, Inl{{==}})))}}}, Unit{})

# LEMMA
def handed.on(+l: Nat, +cs: S.Cells, +own: Maybe<&2, S.Own>, +p: S.Point, +e: Ss.Call, +es: List<&2, S.Entry>) -> Wy.Tasked(Some{cs}, l, Con{S.Task{own, S.Hand.leaves{l}, p, es}, Nil{}}, Con{Nc.Runs(l, own, e, es), Nil{}}):
  (Inr{Inl{Inl{({==}, ({==}, ({==}, Inl{{==}})))}}}, Unit{})

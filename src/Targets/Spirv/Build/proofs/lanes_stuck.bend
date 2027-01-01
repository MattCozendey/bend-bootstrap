# The program is stuck when the call of its own task is
# =====================================================
#
# What N.Goes and N.Asks.fit of lanes_now.bend ask of a turn that leaves the status 6 (J16 of handover/law-changes.txt). Group.end of ../../Machine/group.bend keeps the 6 only for a lane that works for no offer: for an offer, Wrong puts 0
# in its place and the kind is `fails`. A lane that works for no offer has the first task, and Flow comes to the call of this task from the start of the turn. So a jump that is stuck there is the end of Flow. LEMMAS comes, first, means.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# some steps from t lead to no step
def Ends(+bs: S.Blocks(), +t: Fl.Step) -> Data:
  Hp.Ex(Nat, n => {Fl.State.run(n, bs, t) == Fl.Step.stuck{} : Fl.Step})

# LEMMA
def comes(+bs: S.Blocks(), +s: Fl.Step, +t: Fl.Step, c: S.Comes(bs, s, t), h: Ends(bs, t)) -> Ends(bs, s):
  match c h:
    case Tuple{+i, +e} Tuple{+j, f}:
      (Nat.add(i, j), Equal.trans(Fl.Step, Fl.State.run(Nat.add(i, j), bs, s), Fl.State.run(j, bs, Fl.State.run(i, bs, s)), Fl.Step.stuck{}, Rf.run.add(i, j, bs, s), (%Equal.sym(Fl.Step, Fl.State.run(i, bs, s), t, e) : {Fl.State.run(j, bs, _) == Fl.Step.stuck{} : Fl.Step}; f)))

# LEMMA. c: the call at which the task of the program is
def first(+bs: S.Blocks(), +s: Fl.Step, +h: S.Hand, +c: Ss.Call, +es: List<&2, S.Entry>, f: S.Task.fine(bs, s, S.Task{None{}, h, S.Point.call{c}, es}), e: Ends(bs, Ss.Call.step(bs, c))) -> Ends(bs, s):
  match f:
    case Tuple{a, _}:
      comes(bs, s, Ss.Call.step(bs, c), a, e)

# LEMMA. The state before the turn, and the program is stuck
def means(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +h: S.Hand, +c: Ss.Call, +es: List<&2, S.Entry>, +ts: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>,
  m: N.Means(N.Turn{g, q, s, r, e, w}, S.All{Con{S.Task{None{}, h, S.Point.call{c}, es}, ts}, ss, ck}), k: Ends(N.Prog.blocks(g), Ss.Call.step(N.Prog.blocks(g), c))) -> N.Turn.stuck(N.Turn{g, q, s, r, e, w}):
  match m:
    case Tuple{Tuple{Tuple{a, _}, _}, _}:
      first(N.Prog.blocks(g), s, h, c, es, a, k)

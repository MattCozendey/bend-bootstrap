import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as We

# A lane that gives its work back before the offerer has seen that it had it: Went is false there
# ===============================================================================================
#
# The offer 1030 is of a lane j, and the lane l before it got it in this dispatch, so the entry of j is open yet (N.Taken): j writes the phase 1 in its own turn only. The work of l fails in this same dispatch. Its task is
# gone then, and it has no value, so the offer is free again for We.Free, though its record says 3. The lane j did nothing, but its task is asked to have no offer that is free now and was not before; and the offer is a job
# still, so no job fell.

# the task of the lane j
def Offers(+j: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +o: S.Offer, +fs: S.Frames()) -> S.Task:
  S.Task{own, S.Hand.runs{j}, p, [S.Entry{1030n, o, S.Phase.open{}, fs}]}

# before: the root t, the work w of the lane l, and the task of j. After: without w
def Before(+t: S.Task, +w: S.Task, +u: S.Task) -> S.All:
  S.All{[t, w, u], Nil{}, None{}}

def Now(+t: S.Task, +u: S.Task) -> S.All:
  S.All{[t, u], Nil{}, None{}}

def Root(+c: S.Point) -> S.Task:
  S.Task{None{}, S.Hand.runs{0n}, c, Nil{}}

def Work(+l: Nat, +o: S.Offer, +fs: S.Frames(), +q: S.Point) -> S.Task:
  S.Task{Some{S.Own{1030n, o, fs}}, S.Hand.runs{l}, q, Nil{}}

# LEMMA: the task of j, whose lane did no step, did not go from the one state to the other
def not.went(+bl: S.Blocks(), +l: Nat, +j: Nat, +c: S.Point, +q: S.Point, +p: S.Point, +o: S.Offer, +fs: S.Frames(),
  h: We.Task.went(bl, We.Had(Before(Root(c), Work(l, o, fs, q), Offers(j, None{}, p, o, fs))), We.Had(Now(Root(c), Offers(j, None{}, p, o, fs))), Offers(j, None{}, p, o, fs), Offers(j, None{}, p, o, fs), 0n)) -> Empty:
  match h:
    case Tuple{_, Tuple{_, Inl{e}}}:
      K.ff(Empty, e)
    case Tuple{_, Tuple{_, Inr{Tuple{e, _}}}}:
      K.ff(Empty, e)

# LEMMA: and the offer is a job before and after
def still(+l: Nat, +j: Nat, +c: S.Point, +q: S.Point, +p: S.Point, +o: S.Offer, +fs: S.Frames()) ->
  S.Yes(S.Nats.has(We.Jobs.ids(Before(Root(c), Work(l, o, fs, q), Offers(j, None{}, p, o, fs))), 1030n)) & S.Yes(S.Nats.has(We.Jobs.ids(Now(Root(c), Offers(j, None{}, p, o, fs))), 1030n)):
  ({==}, {==})

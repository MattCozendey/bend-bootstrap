# A lane that takes an offer decides
# ==================================
#
# Decide.law(Way.enters{}) of ./lanes_lane.bend, from two premises, as ./lanes_left_law.bend: how the pass runs (Runs.law), and that the state is right after it (After.law). In the pass the lane enters the frame of the offer and has turns
# (Ll.Good), or the offer was dropped before it and the lane rests (Ll.Rest).

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_lane.bend as La
import ./lanes_left_law.bend as Ll
import ./lanes_main.bend as M

def Xs() -> Data:
  List<&2, U32>

# HOW THE PASS RUNS. Open
def Runs.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.enters{} : La.Way} -> Ll.Seen(h, x) -> Gc.Alt(Ll.Good(La.Here.n(h), C.St.vs(x), C.St.bs(x)), Ll.Rest(La.Here.n(h), C.St.vs(x), C.St.bs(x)))

# THE STATE RIGHT AFTER THE PASS. Open. q: the lane has turns
def After.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> M.Right(La.Here.t(h)) -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.enters{} : La.Way} -> La.Decides(h, x) -> @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> La.Saved(Bool.not(q), h, y)

def pick(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, r: Gc.Alt(Ll.Good(La.Here.n(h), vs, bs), Ll.Rest(La.Here.n(h), vs, bs)), after: @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> La.Saved(Bool.not(q), h, y)) -> La.Decided(h, Me.St{vs, bs}):
  match r:
    case Inl{+g}:
      Ll.go.works(h, vs, bs, g, after)
    case Inr{+g}:
      Ll.go.rests(h, vs, bs, g, after)

def go(runs: Runs.law(), after: After.law(), +h: La.Here, x: Me.St, right: M.Right(La.Here.t(h)), +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +e: {La.Way.of(h, x) == La.Way.enters{} : La.Way}, b: Ll.Both(h, x)) -> La.Decided(h, x):
  match x e b:
    case Me.St{+vs, +bs} +e Tuple{s, d}:
      pick(h, vs, bs, runs(h)(Me.St{vs, bs})(le)(e)(s), after(h)(Me.St{vs, bs})(right)(le)(e)(d))

# LEMMA: Decide.law of this way, from how the pass runs and the state after it
def enters(runs: Runs.law(), after: After.law()) -> La.Decide.law(La.Way.enters{}):
  +h => +x => right => +le => +e => d => go(runs, after, h, x, right, le, e, Ll.both(h, x, d))

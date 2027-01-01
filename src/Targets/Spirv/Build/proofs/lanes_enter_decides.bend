# A lane that takes an offer decides
# ==================================
#
# Decide.law(Way.enters{}) of ./lanes_lane.bend, from one premise, that the state is right after it (After.law); how the pass runs is ./lanes_enter_runs.bend. In the pass the lane enters the frame of the offer and has turns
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
import ./lanes_enter_runs.bend as Rn
import ./lanes_enter_fn.bend as Fnp

def Xs() -> Data:
  List<&2, U32>

# THE STATE RIGHT AFTER THE PASS. Open. q: the lane has turns
def After.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> M.Right(La.Here.t(h)) -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.enters{} : La.Way} -> La.Decides(h, x) -> @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Ll.Goes.now(q, h, y)

def saved(+h: La.Here, +y: Me.St, s: Ll.Goes.now(False{}, h, y)) -> La.Saved(True{}, h, y):
  (_, a) = s
  a

def pick(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, r: Gc.Alt(Ll.Good(La.Here.n(h), vs, bs), Ll.Rest(La.Here.n(h), vs, bs)), after: @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Ll.Goes.now(q, h, y)) -> La.Decided(h, Me.St{vs, bs}):
  match r:
    case Inl{+g}:
      Ll.go.on(h, vs, bs, g, after)
    case Inr{+g}:
      Ll.go.rests(h, vs, bs, g, y => e0 => v => saved(h, y, after(y)(e0)(False{})(v)))

def go(place: Rn.Place.law(), after: After.law(), +h: La.Here, x: Me.St, right: M.Right(La.Here.t(h)), +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +e: {La.Way.of(h, x) == La.Way.enters{} : La.Way}, b: Rn.Seen(h, x) & La.Decides(h, x)) -> La.Decided(h, x):
  match x e b:
    case Me.St{+vs, +bs} +e Tuple{s, d}:
      pick(h, vs, bs, Rn.runs(place)(h)(Me.St{vs, bs})(le)(e)(s), after(h)(Me.St{vs, bs})(right)(le)(e)(d))

# LEMMA: Decide.law of this way, from the state after the pass
def enters(after: After.law()) -> La.Decide.law(La.Way.enters{}):
  +h => +x => right => +le => +e => d => go(Fnp.place(), after, h, x, right, le, e, Rn.both(h, x, d))

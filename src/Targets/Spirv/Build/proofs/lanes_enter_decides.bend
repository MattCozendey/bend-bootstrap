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
import ./lanes_after_at.bend as At
import ./lanes_lane.bend as La
import ./lanes_left_law.bend as Ll
import ./lanes_main.bend as M
import ./lanes_enter_runs.bend as Rn
import ./lanes_enter_fn.bend as Fnp
import ./lanes_now.bend as N
import ./lanes_stay_ways.bend as Wz

def Xs() -> Data:
  List<&2, U32>

# THE STATE RIGHT AFTER THE PASS. Open. q: the lane has turns
def After.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> @+u: Me.St -> @+wc: Wz.Cells() -> M.Right(La.Here.t(h)) -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.enters{} : La.Way} -> N.Means(La.Here.t(h), La.Here.a(h)) -> Wz.Decides(wc, h, x, u) -> @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Ll.Goes.now(q, h, y, wc, C.St.bs(u))

def saved(+h: La.Here, +y: Me.St, +wc: Wz.Cells(), +u: Me.St, s: Ll.Goes.now(False{}, h, y, wc, C.St.bs(u))) -> At.Saved(True{}, h, wc, C.St.bs(u), y):
  (_, a) = s
  a

def pick(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), r: Gc.Alt(Ll.Good(La.Here.n(h), vs, bs), Ll.Rest(La.Here.n(h), vs, bs)), after: @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Ll.Goes.now(q, h, y, wc, C.St.bs(u))) -> Wz.Decided(h, Me.St{vs, bs}, u, wc):
  match r:
    case Inl{+g}:
      Ll.go.on(h, vs, bs, u, wc, g, after)
    case Inr{+g}:
      Ll.go.rests(h, vs, bs, u, wc, g, y => e0 => v => saved(h, y, wc, u, after(y)(e0)(False{})(v)))

def seen(+h: La.Here, +x: Me.St, +rr: Rn.Real(La.Here.t(h), La.Here.a(h)), s: Ll.Seen(h, x)) -> Rn.Seen(h, x):
  match s:
    case Tuple{a, b}:
      (a, (rr, b))

# the meaning is asked twice
def go(place: Rn.Place.law(), after: After.law(), +h: La.Here, x: Me.St, +u: Me.St, +wc: Wz.Cells(), right: M.Right(La.Here.t(h)), +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +e: {La.Way.of(h, x) == La.Way.enters{} : La.Way}, m: Rn.Real(La.Here.t(h), La.Here.a(h)) & N.Means(La.Here.t(h), La.Here.a(h)), +d: Wz.Decides(wc, h, x, u)) -> Wz.Decided(h, x, u, wc):
  match x e m d:
    case Me.St{+vs, +bs} +e Tuple{+rr, me} +d:
      pick(h, vs, bs, u, wc, Rn.runs(place)(h)(Me.St{vs, bs})(le)(e)(seen(h, Me.St{vs, bs}, rr, Ll.seen(h, Me.St{vs, bs}, u, wc, d))), after(h)(Me.St{vs, bs})(u)(wc)(right)(le)(e)(me)(d))

# LEMMA: Way.at of this way, from the state after the pass
def enters(after: After.law()) -> Wz.Way.at(La.Way.enters{}):
  +h => +x => +u => +wc => right => +le => +e => me => +d => go(Fnp.place(), after, h, x, u, wc, right, le, e, Rn.real.of(La.Here.t(h), La.Here.a(h), me), d)

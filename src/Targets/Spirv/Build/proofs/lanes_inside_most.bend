# The bound of the turns of a call has to be one
# ==============================================
#
# Here of ./lanes_lane.bend has a number most, and the laws of a turn ask that no call takes more turns (Bounds). When it is less than the turns that the first lane has made in its call, one more turn is no progress for Went (./lanes_went.bend): with the program alone,
# and no step of Flow, First.went has nothing that falls. So Turn.law of lanes_lane.bend was false for a small most: FACT stuck, with most 0. FACT calls: the number that
# ./lanes_x2.bend picks meets Bounds.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as We
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_most_turns.bend as Tn
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_x2.bend as X

def irr(n: Nat, h: Gc.Le(1n+n, n)) -> Empty:
  match n h:
    case 0n h:
      K.ff(Empty, h)
    case 1n+k h:
      irr(k, h)

def lex(xs: List<&2, Nat>, -more: Data, h: We.Lex(xs, xs, more)) -> more:
  match xs h:
    case Nil{} h:
      h
    case Con{+x, _} Inl{l}:
      Empty.absurd(more, irr(x, l))
    case Con{_, +r} Inr{Tuple{_, k}}:
      lex(r, more, k)

# the program is alone: no other job is there that could be over
def alone(+bl: S.Blocks(), +c: Ss.Call, +bs: Mm.Buffers, h: We.Jobs.fell(bl, N.Alone(c, None{}), We.Lost(N.Alone(c, None{}), bs), N.Alone(c, None{}), We.Lost(N.Alone(c, None{}), bs))) -> Empty:
  match h:
    case Inl{Tuple{_, Tuple{y, _}}}:
      K.ff(Empty, y)
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, i}, _}}}}}}:
      K.ff(Empty, i)

def Last(+two: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  We.Lex(We.After(two, a, 1n, bs), We.After(two, a, 1n, bs), We.No())

def Jobs(+bl: S.Blocks(), +two: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.Alt(We.Jobs.fell(bl, a, We.Lost(a, bs), a, We.Lost(a, bs)), Last(two, a, bs))

def jobs(+bl: S.Blocks(), +two: Nat, +c: Ss.Call, +bs: Mm.Buffers, h: Jobs(bl, two, N.Alone(c, None{}), bs)) -> Empty:
  match h:
    case Inl{j}:
      alone(bl, c, bs, j)
    case Inr{q}:
      K.ff(Empty, lex(We.After(two, N.Alone(c, None{}), 1n, bs), We.No(), q))

def Rest(+bl: S.Blocks(), +two: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Gc.Le(1n, 0n), We.Lex(We.Place(two, a, bs), We.Place(two, a, bs), Jobs(bl, two, a, bs)))

def rest(+bl: S.Blocks(), +two: Nat, +c: Ss.Call, +bs: Mm.Buffers, h: Rest(bl, two, N.Alone(c, None{}), bs)) -> Empty:
  match h:
    case Inl{l}:
      K.ff(Empty, l)
    case Inr{p}:
      jobs(bl, two, c, bs, lex(We.Place(two, N.Alone(c, None{}), bs), Jobs(bl, two, N.Alone(c, None{}), bs), p))

def stuck(+bl: S.Blocks(), +two: Nat, +c: Ss.Call, +n: Nat, +x: Bool, +y: Bool, +bs: Mm.Buffers,
  h: We.First.went(bl, two, 0n, N.Alone(c, None{}), We.Left(0n, N.Far.on{n, x}), bs, N.Alone(c, None{}), We.Left(0n, N.Far.on{1n+n, y}), bs)) -> Empty:
  rest(bl, two, c, bs, lex(We.Before(two, N.Alone(c, None{}), bs), Rest(bl, two, N.Alone(c, None{}), bs), h))

# THE BOUND THAT IS THERE: the number that lanes_x2.bend picks for each call (Calls) meets Bounds of ./lanes_lane.bend, whatever the lane is
# -------------------------------------------------------------------------------------------------------------------------------------

def calls.of(h: Hp.Ex(Nat, t => Tn.Big(t)), +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers) -> L.Bounds(L.Here{t, d, l, w0, Tn.Most(X.Words.of(h)), a, j, bs}):
  match h:
    case (+m, b):
      (m, (b, {==}))

# most is a name here: the number itself is too large to write out
def calls(+most: Nat, e: {Tn.Most(X.Words.of(Tn.big())) == most : Nat}, +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers) -> L.Bounds(L.Here{t, d, l, w0, most, a, j, bs}):
  %e : L.Bounds(L.Here{t, d, l, w0, _, a, j, bs})
  calls.of(Tn.big(), t, d, l, w0, a, j, bs)

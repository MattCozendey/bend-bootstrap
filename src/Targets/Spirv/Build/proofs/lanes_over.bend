# How a dispatch of all lanes ends
# ================================
#
# N.State of lanes_now.bend also holds after the last call (Ss.Call.done) of the program, until the host answers a question that is not for pages (N.Status.now). Then the state is Boots (Done.law of lanes_x2_laws.bend). So a
# dispatch leaves N.State, with nothing to answer but pages, or the turn is over.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# the program is alone after its last call, with the value v
def Over(+v: Fl.Val) -> S.All:
  N.Alone(Ss.Call.done{v}, None{})

# the turn is over, and the program is loaded
def Last(+t: N.Turn, +bs: Mm.Buffers) -> Type:
  Sigma<Fl.Val, v => N.Means(t, Over(v)) & Gc.And(N.Works.now(t, Over(v), Mm.Buffers.settle(bs)), N.Loaded(t, Mm.Buffers.settle(bs)))>

# the program asks for nothing, or for pages, or the run ends for want of memory, or as the turn gets stuck
def Ends(+t: N.Turn, +bs: Mm.Buffers) -> Type:
  Either<(N.State(t, bs) & N.Goes(N.Turn.stuck(t), Mm.Buffers.settle(bs))), Last(t, bs)>

# the first lane stops no lanes at the last call
def Five(x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{y}:
      U32.is_eq(y, 5)
    case None{}:
      False{}

def mode.not(+x: U32, e: {Some{G.Mode.stop()} == Some{x} : Maybe<&2, U32>}, h: Gc.Alt({x == G.Mode.none() : U32}, {x == G.Mode.new() : U32})) -> Empty:
  match h:
    case Inl{+a}:
      K.ft(Empty, Equal.cong(Maybe<&2, U32>, Bool, z => Five(z), Some{G.Mode.stop()}, Some{G.Mode.none()}, (%a : {Some{G.Mode.stop()} == Some{_} : Maybe<&2, U32>}; e)))
    case Inr{+a}:
      K.ft(Empty, Equal.cong(Maybe<&2, U32>, Bool, z => Five(z), Some{G.Mode.stop()}, Some{G.Mode.new()}, (%a : {Some{G.Mode.stop()} == Some{_} : Maybe<&2, U32>}; e)))

def stops.not(+two: Nat, +a: S.All, +bs: Mm.Buffers, mode: S.Link.is(bs, two, G.At.mode(), G.Mode.stop()), h: N.Lasts(two, a, bs)) -> Empty:
  match h:
    case Tuple{_, Tuple{+x, Tuple{d, e}}}:
      mode.not(x, Equal.trans(Maybe<&2, U32>, Some{G.Mode.stop()}, S.Link(bs, two, G.At.mode()), Some{x}, Equal.sym(Maybe<&2, U32>, S.Link(bs, two, G.At.mode()), Some{G.Mode.stop()}, mode), d), e)

def ends.last(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +u: Mm.Buffers, +a: S.All, means: N.Means(N.Turn{g, q, s, r, e, w}, a), +x: N.Lasts(N.Prog.two(g), a, Mm.Buffers.settle(u)), l: N.Loaded(N.Turn{g, q, s, r, e, w}, Mm.Buffers.settle(u)), h: N.Between.lanes(N.Turn{g, q, s, r, e, w}, a, Mm.Buffers.settle(u))) -> Last(N.Turn{g, q, s, r, e, w}, u):
  match x h:
    case Tuple{Tuple{+v, +e0}, _} Inl{h}:
      (v, ((%e0 : N.Means(N.Turn{g, q, s, r, e, w}, _); means), ((%e0 : N.Works.now(N.Turn{g, q, s, r, e, w}, _, Mm.Buffers.settle(u)); h), l)))
    case Tuple{+y0, +y1} Inr{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{mode, _}}}}}, _}}:
      Empty.absurd(Last(N.Turn{g, q, s, r, e, w}, u), stops.not(N.Prog.two(g), a, Mm.Buffers.settle(u), mode, (y0, y1)))

def ends.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +u: Mm.Buffers, +a: S.All, means: N.Means(N.Turn{g, q, s, r, e, w}, a), x: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, Mm.Buffers.settle(u)), +l: N.Loaded(N.Turn{g, q, s, r, e, w}, Mm.Buffers.settle(u)), h: N.Between.lanes(N.Turn{g, q, s, r, e, w}, a, Mm.Buffers.settle(u))) -> Ends(N.Turn{g, q, s, r, e, w}, u):
  match x:
    case Inl{+c}:
      Inl{((a, (means, (h, (l, Inl{c})))), c)}
    case Inr{+c}:
      Inr{ends.last(g, q, s, r, e, w, u, a, means, c, l, h)}

# LEMMA: so a dispatch that leaves the state ends so
def ends(t: N.Turn, +u: Mm.Buffers, h: N.State(t, u)) -> Ends(t, u):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+a, Tuple{means, Tuple{b, Tuple{+l, x}}}}:
      ends.of(g, q, s, r, e, w, u, a, means, x, l, b)

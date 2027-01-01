# The clauses that Halts.at asks of the shared texts
# ==================================================
#
# The texts for handover/gaps/HALTS.txt, so that the solver has read them. When they are in the shared files, this file goes away.
#
#   First.next   G1, for First.went of ./lanes_went.bend
#   Goes         G2, for Called.open of ./lanes_lane_named.bend and Called.by of ./lanes_lane_call.bend: the turn comes to its call by something that is more than the place, so a stop behind it still is a step
#   Wishing      G3, for Wishing of ./lanes_lane.bend
#   LEMMA next   First.next of a turn to any words that have the same Before, from Above. So the stop has Went when G1 and G2 hold

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_lane.bend as L
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_went.bend as We

# a step of the flow, or a call that goes over into one with fewer passes
def Ran(+n: Nat, +a: S.All, +b: S.All) -> Data:
  Gc.Alt(Gc.Le(1n, n), Gc.Le(1n+We.Root(b, p => We.Point.passes(p)), We.Root(a, p => We.Point.passes(p))))

def First.next(+bl: S.Blocks(), +two: Nat, +n: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  We.Lex(We.Before(two, a, bs), We.Before(two, b, u), Gc.Alt(Ran(n, a, b), We.Lex(We.Place(two, a, bs), We.Place(two, b, u), Gc.Alt(We.Jobs.fell(bl, a, We.Lost(a, bs), b, We.Lost(b, u)), We.Lex(We.After(two, a, r, bs), We.After(two, b, q, u), We.No())))))

def Above(+two: Nat, +n: Nat, +a: S.All, +bs: Mm.Buffers, +b: S.All, +u: Mm.Buffers) -> Data:
  We.Lex(We.Before(two, a, bs), We.Before(two, b, u), Ran(n, a, b))

# the last step of the turn is one of these
def Goes(t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +u: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +x, +s, +r0, +e, +w}:
      Hp.Ex(List<&2, Bool>, ks => Hp.Ex(S.All, c => Hp.Ex(Nat, i => Hp.Ex(Mm.Buffers, v => Gc.And(We.Chain(ks, N.Turn{g, x, s, r0, e, w}, a, r, bs, c, i, v), Hp.Ex(Nat, n =>
        Gc.And(We.Root.went(N.All.tasks(c), N.All.tasks(b), N.Prog.blocks(g), We.Had(c, We.Lost(c, v)), We.Had(b, We.Lost(b, u)), n),
          Gc.And(Gc.And(S.All.once(b), We.Jobs.went(S.Tasks.rest(N.All.tasks(b)), N.Prog.blocks(g), S.Tasks.rest(N.All.tasks(c)), We.Free(c, We.Lost(c, v)), We.Had(c, We.Lost(c, v)), We.Had(b, We.Lost(b, u)))), Above(N.Prog.two(g), n, c, v, b, u)))))))))

def Wishing(+x: Me.St) -> Data:
  Gc.Alt(L.Var(x, G.Mode(), G.Mode.many()), Gc.Alt(L.Var(x, G.Wish(), 0), Gc.And(L.Var(x, G.Wish(), 2), L.Var(x, G.Mode(), G.Mode.none()))))

def more.con(+x: Nat, +y: Nat, +r: We.Nats(), +q: We.Nats(), -A: Data, -B: Data, h: Gc.Alt(Gc.Le(1n+y, x), Gc.And({x == y : Nat}, We.Lex(r, q, A))), ih: We.Lex(r, q, A) -> We.Lex(r, q, Gc.Alt(A, B))) -> We.Lex(Con{x, r}, Con{y, q}, Gc.Alt(A, B)):
  match h:
    case Inl{z}:
      Inl{z}
    case Inr{z}:
      (e, g) = z
      Inr{(e, ih(g))}

def more(xs: We.Nats(), ys: We.Nats(), -A: Data, -B: Data, h: We.Lex(xs, ys, A)) -> We.Lex(xs, ys, Gc.Alt(A, B)):
  match xs ys:
    case Nil{} Nil{}:
      Inl{h}
    case Con{+x, +r} Con{+y, +q}:
      more.con(x, y, r, q, A, B, h, g => more(r, q, A, B, g))
    case Nil{} Con{+y, +q}:
      K.ff(We.Lex(Nil{}, Con{y, q}, Gc.Alt(A, B)), h)
    case Con{+x, +r} Nil{}:
      K.ff(We.Lex(Con{x, r}, Nil{}, Gc.Alt(A, B)), h)

# LEMMA
def next(+bl: S.Blocks(), +two: Nat, +n: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +v: Mm.Buffers, e: {We.Before(two, b, u) == We.Before(two, b, v) : We.Nats()}, h: Above(two, n, a, bs, b, u)) -> First.next(bl, two, n, a, r, bs, b, q, v):
  more(We.Before(two, a, bs), We.Before(two, b, v), Ran(n, a, b), We.Lex(We.Place(two, a, bs), We.Place(two, b, v), Gc.Alt(We.Jobs.fell(bl, a, We.Lost(a, bs), b, We.Lost(b, v)), We.Lex(We.After(two, a, r, bs), We.After(two, b, q, v), We.No()))),
    (%e : We.Lex(We.Before(two, a, bs), _, Ran(n, a, b)); h))

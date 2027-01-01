# A step that is more than the place holds to any words with the same Before
# =======================================================================
#
#   LEMMA next   First.went of a turn to any words that have the same Before, from Above of ./lanes_went.bend. So the stop has Went

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_went.bend as We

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
def next(+bl: S.Blocks(), +two: Nat, +n: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +v: Mm.Buffers, e: {We.Before(two, b, u) == We.Before(two, b, v) : We.Nats()}, h: We.Above(two, n, a, bs, b, u)) -> We.First.went(bl, two, n, a, r, bs, b, q, v):
  more(We.Before(two, a, bs), We.Before(two, b, v), We.Ran(n, a, b), We.Lex(We.Place(two, a, bs), We.Place(two, b, v), Gc.Alt(We.Jobs.fell(bl, a, We.Lost(a, bs), b, We.Lost(b, v)), We.Lex(We.After(two, a, r, bs), We.After(two, b, q, v), We.No()))),
    (%e : We.Lex(We.Before(two, a, bs), _, We.Ran(n, a, b)); h))

# A bound of the turns of a call that is not under a given number
# ================================================================
#
# LEMMA over: for each n there is a number as Bounds of ./lanes_lane.bend wants it that is n or more (the first lane may be given a walk of n turns back to its call, which nobody counts).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/count_states.bend as Co
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Shader/proofs/state_key.bend as Sk
import ./lanes_went.bend as We
import ./lanes_now.bend as N
import ./lanes_plain_far.bend as Pf
import ./lanes_most_turns.bend as Tn
import ./lanes_most_calls.bend as Mc

def Bound(+most: Nat) -> Data:
  Hp.Ex(Nat, t => Gc.And(Tn.Big(t), {most == Tn.Most(t) : Nat}))

def mul.le(p: Nat, +b: Nat) -> Gc.Le(p, Nat.mul(p, 1n+b)):
  match p:
    case 0n:
      {==}
    case 1n++p1:
      K.le.both(p1, Nat.add(b, Nat.mul(p1, 1n+b)), K.le.trans(p1, Nat.mul(p1, 1n+b), Nat.add(b, Nat.mul(p1, 1n+b)), mul.le(p1, b), K.le.right(b, Nat.mul(p1, 1n+b))))

def one.add(b: Nat, +m: Nat, h: Gc.Le(1n, b)) -> Gc.Le(1n+m, Nat.add(b, m)):
  match b h:
    case 0n h:
      K.ff(Gc.Le(1n+m, Nat.add(0n, m)), h)
    case 1n++q _:
      K.le.both(m, Nat.add(q, m), K.le.right(q, m))

def mul.lt(p: Nat, +b: Nat, +h: Gc.Le(1n, p), +hb: Gc.Le(1n, b)) -> Gc.Le(1n+p, Nat.mul(p, 1n+b)):
  match p h:
    case 0n h:
      K.ff(Gc.Le(1n+0n, Nat.mul(0n, 1n+b)), h)
    case 1n++p1 _:
      +m = Nat.mul(p1, 1n+b)
      K.le.both(1n+p1, Nat.add(b, m), K.le.trans(1n+p1, 1n+m, Nat.add(b, m), K.le.both(p1, m, mul.le(p1, b)), one.add(b, m, hb)))

def pow.le(n: Nat, +b: Nat, +hb: Gc.Le(1n, b)) -> Gc.Le(1n+n, Co.Pow(1n+b, n)):
  match n:
    case 0n:
      {==}
    case 1n++m:
      +q = Co.Pow(1n+b, m)
      +ih = pow.le(m, b, hb)
      K.le.trans(2n+m, 1n+q, Nat.mul(q, 1n+b), K.le.both(1n+m, q, ih), mul.lt(q, b, K.le.trans(1n, 1n+m, q, K.le.both(0n, m, K.le.of_zero(m)), ih), hb))

def two.one(w: Nat) -> Gc.Le(1n, Sk.Two(w)):
  match w:
    case 0n:
      {==}
    case 1n++p:
      K.le.trans(1n, Sk.Two(p), Nat.add(Sk.Two(p), Sk.Two(p)), two.one(p), K.le.add(Sk.Two(p), Sk.Two(p)))

def room.le(+t: Nat, +n: Nat) -> Gc.Le(t, Sk.Room(t, n)):
  +r = Nat.add(t, Nat.add(t, Nat.add(t, 0n)))
  K.le.trans(t, Nat.add(n, Nat.add(t, r)), Sk.Room(t, n), K.le.trans(t, Nat.add(t, r), Nat.add(n, Nat.add(t, r)), K.le.add(t, r), K.le.right(n, Nat.add(t, r))), K.le.right(4n, Nat.add(n, Nat.add(t, r))))

def most.le(+t: Nat, +n: Nat) -> Gc.Le(t, Sk.Most(t, n)):
  K.le.trans(t, Sk.Room(t, n), Sk.Most(t, n), room.le(t, n), K.le.trans(Sk.Room(t, n), 1n+Sk.Room(t, n), Sk.Most(t, n), K.le.right(1n, Sk.Room(t, n)), pow.le(Sk.Room(t, n), Sk.Two(32n), two.one(32n))))

# LEMMA
def over(h: Mc.Big(), +n: Nat) -> Hp.Ex(Nat, most => Gc.And(Bound(most), Gc.Le(n, most))):
  match h:
    case Tuple{+b, +big}:
      +t = Nat.add(n, b)
      (Tn.Most(t), ((t, (K.le.trans(Sk.Two(32n), b, t, big, K.le.right(n, b)), {==})), K.le.trans(n, t, Tn.Most(t), K.le.add(n, b), most.le(t, Tn.Count()))))

def near(f: N.Far, +most: Nat, h: Gc.Le(Pf.Self(f), most)) -> We.Near(most, f):
  match f:
    case N.Far.on{+ag, +n, +a}:
      We.near.on(ag, most, n, a)
    case N.Far.to{+n}:
      We.near.to(most, n, h)
    case N.Far.gathers{+n, +a}:
      We.near.gathers(most, n, a)

def nears(+f: N.Far, h: Hp.Ex(Nat, most => Gc.And(Bound(most), Gc.Le(Pf.Self(f), most)))) -> Hp.Ex(Nat, most => Gc.And(Bound(most), We.Near(most, f))):
  match h:
    case Tuple{+most, Tuple{+b, +l}}:
      (most, (b, near(f, most, l)))

# LEMMA: each count is near for such a number
def for.each(+h: Mc.Big(), +f: N.Far) -> Hp.Ex(Nat, most => Gc.And(Bound(most), We.Near(most, f))):
  nears(f, over(h, Pf.Self(f)))

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/proofs/order.bend as Od
import ./checks.bend as Ck
import ./asks.bend as As

# The lanes of the machine but the lane 0 only end
# ================================================

def middle(b: Bool, +n: U32, +more: List<&2, Sx.Val>, +r: Nat, e: As.Yes(b), h: As.Yes(As.Other(n))) -> Od.Quiet(12n, Ck.Code(), As.One(n, more, r, b)):
  match b:
    case False{}:
      K.ff(Od.Quiet(12n, Ck.Code(), As.One(n, more, r, False{})), e)
    case True{}:
      As.skip.to(9n, 3n, 12n, Ck.Code(), As.One(n, more, r, True{}), As.Two(n, more, r, As.Other(n)), {==}, {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, Unit{}))))))))), As.last(As.Other(n), n, more, r, h))

def first(+n: U32, +more: List<&2, Sx.Val>, +r: Nat) -> As.Same(59n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r))):
  (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, (+bs => {==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

# LAW: a lane whose number is not 0 ends within 71 steps
def quiet(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, +h: As.Yes(As.Other(n))) -> Od.Quiet(71n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r))):
  As.skip.to(59n, 12n, 71n, Ck.Code(), As.Begin(n, more, Nat.add(71n, r)), As.One(n, more, r, As.Other(n)), {==}, {==}, first(n, more, r), middle(As.Other(n), n, more, r, h, h))

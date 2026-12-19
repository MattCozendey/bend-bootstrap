import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_host.bend as H
import ../../Machine/shared.bend as K
import ../../need_big.bend as N
import ./check.bend as C
import ./proof.bend as P
import ./words.bend as T
import ./bounds.bend as B
import ./dispatch.bend as D

# A length mismatch never writes output and needs no output allocation.
def extend(+tests: List<&2, C.Check>, +len: U32, +pg: U32, +a: U32, +n: U32, +w: Nat,
  h: P.safe(len, tests, pg, a, n), emit: {n == len : U32} -> D.room(a, pg, w)) ->
  D.safe(len, tests, pg, a, n, w):
  match h:
    case Inl{wrong}: Inl{wrong}
    case Inr{reads}:
      K.bool.case(U32.is_ne(n, len), D.safe(len, tests, pg, a, n, w),
        wrong => Inl{wrong},
        same => Inr{(reads, emit(P.equal(n, len, same)))})

def safe(+template: List<&2, Word(8n)>, +tests: List<&2, C.Check>, +len: U32, +pg: U32, +a: U32, +n: U32,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +made: {T.plan(template) == Some{tests} : Maybe<List<&2, C.Check>>},
  +sized: {W.Wasm.length32(template) == Some{len} : Maybe<&2, U32>}, +fit: {W.Wasm.fits(pg, a, n) == True{} : Bool},
  +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w), +lo: N.Le(16n, U32.to_nat(a)), +cap: N.Le(Q.PB(pg), w),
  +large: {U32.is_lt(len, 154) == False{} : Bool}) -> D.safe(len, tests, pg, a, n, w):
  +space = H.nlt.to(len, 154, large)
  extend(tests, len, pg, a, n, w, B.safe(template, tests, len, pg, a, n, w, hw, made, sized, fit, upper),
    eq =>
      +bound : N.Le(154n, U32.to_nat(n)) = (%Equal.sym(U32, n, len, eq) : N.Le(154n, U32.to_nat(_))
        space)
      (lo, (B.hi(a, n, w, upper, bound), (B.ok(pg, a, n, w, hw, fit, upper, bound), cap))))

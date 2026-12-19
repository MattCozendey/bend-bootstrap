import Base
import ../../Cir/module_valid.bend as V
import ./compare.bend as C
import ./mismatch.bend as D
import ../../Cir/module_round_trip.bend as M
import ../../Machine/shared.bend as K
import ../../../Wasm/impl.bend as W
import ../../../Book/impl.bend as B
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../../need_big.bend as J
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../Packed/spec.bend as A
import ../Packed/proof.bend as AP
import ../Build/spec.bend as T
import ../Retrieval/spec.bend as R
import ./proof.bend as L
import ./raw.bend as U
import ../../Machine/image/impl.bend as I
import ../../../Shared/shared.bend as H
import ./machine.bend as G
import ./vector.bend as X
import ../Hash/scalar.bend as F

# Extra complete 16-byte iterations before the final unrolled iteration.
def remaining(groups: Nat, k: Nat) -> Nat:
  match groups:
    case 0n: k
    case 1n+j: 16n+remaining(j, k)

def final(+pg: U32, +s: U32, +len: U32, +x: U32, +y: U32, +k: Nat) -> Data:
  Either<&2, &2, F.overlap(pg, s, len, U32.add(x, 12), U32.add(y, 12), k),
    S.EX(j => S.P2({4n+j == k : Nat}, F.layout(pg, s, len, U32.add(x, 16), U32.add(y, 16), j)))>

def layout(groups: Nat, k: Nat, +pg: U32, +s: U32, +len: U32, +x: U32, +y: U32) -> Data:
  match groups:
    case 0n:
      S.P2(X.bounds(pg, x, y), S.P2({X.last(x, s, len) == False{} : Bool}, final(pg, s, len, x, y, k)))
    case 1n+j:
      S.P2(X.bounds(pg, x, y), S.P2({X.last(x, s, len) == True{} : Bool},
        layout(j, k, pg, s, len, U32.add(x, 16), U32.add(y, 16))))

def tail(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +x: U32, +y: U32,
  +k: Nat, w: C.word(m, U32.add(x, 12), U32.add(y, 12)), h: final(pg, s, len, x, y, k)) ->
  G.result(d, pg, m, s, len, b, id, n, U32.add(x, 12), U32.add(y, 12), 4n+k,
    G.scalar(d, pg, m, s, len, b, id, n, U32.add(x, 16), U32.add(y, 16))):
  match h:
    case Inl{partial}:
      +p = U32.add(x, 12)
      +q = U32.add(y, 12)
      %Equal.sym(U32, U32.add(x, 16), U32.add(p, 4), X.add(12n, x)) :
        G.result(d, pg, m, s, len, b, id, n, p, q, 4n+k,
          G.scalar(d, pg, m, s, len, b, id, n, _, U32.add(y, 16)))
      %Equal.sym(U32, U32.add(y, 16), U32.add(q, 4), X.add(12n, y)) :
        G.result(d, pg, m, s, len, b, id, n, p, q, 4n+k,
          G.scalar(d, pg, m, s, len, b, id, n, U32.add(p, 4), _))
      F.partial(d, pg, m, s, len, b, id, n, p, q, k, w, partial)
    case Inr{full}:
      (+j, (eq, fit)) = full
      +p = U32.add(x, 16)
      +q = U32.add(y, 16)
      +st = G.scalar(d, pg, m, s, len, b, id, n, p, q)
      %eq : G.result(d, pg, m, s, len, b, id, n, U32.add(x, 12), U32.add(y, 12), 4n+_, st)
      X.extend(d, pg, m, s, len, b, id, n, x, y, 12n, j, st, w, F.run(d, pg, m, s, len, b, id, n, p, q, j, fit))

def groups(+count: Nat, +k: Nat, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32,
  +n: U32, +x: U32, +y: U32, h: layout(count, k, pg, s, len, x, y)) ->
  G.result(d, pg, m, s, len, b, id, n, x, y, 16n+remaining(count, k), X.start(d, pg, m, s, len, b, id, n, x, y)):
  match count:
    case 0n:
      (reads, (flag, rest)) = h
      X.four(d, pg, m, s, len, b, id, n, x, y, k, False{}, flag, reads,
        w => tail(d, pg, m, s, len, b, id, n, x, y, k, w, rest))
    case 1n++j:
      (reads, (flag, rest)) = h
      +p = U32.add(x, 16)
      +q = U32.add(y, 16)
      +t = X.start(d, pg, m, s, len, b, id, n, p, q)
      X.four(d, pg, m, s, len, b, id, n, x, y, 16n+remaining(j, k), True{}, flag, reads,
        w => X.extend(d, pg, m, s, len, b, id, n, x, y, 12n, 12n+remaining(j, k), t, w,
          groups(j, k, d, pg, m, s, len, b, id, n, p, q, rest)))


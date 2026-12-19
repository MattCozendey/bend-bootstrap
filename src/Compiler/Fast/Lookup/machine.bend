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

def reaches(+a: S.MStep, +b: S.MStep) -> Data:
  S.EX(j => {U.run(j, a) == b : S.MStep})

def join(+a: S.MStep, +b: S.MStep, +c: S.MStep, h: reaches(a, b), g: reaches(b, c)) -> reaches(a, c):
  (+j, e) = h
  (+k, f) = g
  (Nat.add(j, k), S.steps.then(j, k, [], [], a, b, c, e, f))

def reject(+d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, +len: U32, b: U32, id: U32, n: U32, x: U32, y: U32, t: U32) -> S.MStep:
  Q.Cfg(T.skip(4n, U.each(d)), U.labels(d), 1n, [], [s, len, 0, b, id, n, y, x, U32.add(s, len), t], [], T.mem(pg, m))

def failed(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +st: S.MStep) -> Data:
  Sigma<&2, &2, U32, x => Sigma<&2, &2, U32, y => Sigma<&2, &2, U32, t =>
    reaches(st, reject(d, pg, m, s, len, b, id, n, x, y, t))>>>

def result(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +x: U32, +y: U32, +k: Nat, +st: S.MStep) -> Data:
  Either<&2, &2, S.P2(C.covered(k, m, x, y), reaches(st, T.done(pg, id, m))),
    S.P2(D.mismatch(k, m, x, y), failed(d, pg, m, s, len, b, id, n, st))>

def scalar(+d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, +len: U32, b: U32, id: U32, n: U32, x: U32, y: U32) -> S.MStep:
  +end = U32.add(s, len)
  Q.Cfg(T.skip(9n, U.wide(d)), U.nested(d), 1n, [], [s, len, 0, b, id, n, y, x, end, U32.sub(end, 4)], [], T.mem(pg, m))

def lift(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +i: S.MStep, +j: S.MStep, h: reaches(i, j), g: failed(d, pg, m, s, len, b, id, n, j)) ->
  failed(d, pg, m, s, len, b, id, n, i):
  (+x, (+y, (+t, end))) = g
  (x, (y, (t, join(i, j, reject(d, pg, m, s, len, b, id, n, x, y, t), h, end))))

def prepend(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +x: U32, +y: U32, +k: Nat, +i: S.MStep, +j: S.MStep, h: reaches(i, j), g: result(d, pg, m, s, len, b, id, n, x, y, k, j)) ->
  result(d, pg, m, s, len, b, id, n, x, y, k, i):
  match g:
    case Inl{pair}:
      (covered, end) = pair
      Inl{(covered, join(i, j, T.done(pg, id, m), h, end))}
    case Inr{pair}:
      (wrong, end) = pair
      Inr{(wrong, lift(d, pg, m, s, len, b, id, n, i, j, h, end))}

def move(+k: Nat, +m: W.Wasm.Bytes, +x: U32, +y: U32, h: D.mismatch(k, m, Z.incn(4n, x), Z.incn(4n, y))) ->
  D.mismatch(4n+k, m, x, y):
  (+j, bad) = h
  match bad:
    case Inl{pair}: (4n+j, Inl{pair})
    case Inr{pair}: (4n+j, Inr{pair})

def shift(+k: Nat, +m: W.Wasm.Bytes, +x: U32, +y: U32, h: D.mismatch(k, m, U32.add(x, 4), U32.add(y, 4))) ->
  D.mismatch(4n+k, m, x, y):
  move(k, m, x, y, (%C.addr(4n, x) : D.mismatch(k, m, _, Z.incn(4n, y))
    %C.addr(4n, y) : D.mismatch(k, m, U32.add(x, 4), _); h))

def step(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +x: U32, +y: U32, +k: Nat, +i: S.MStep, word: C.word(m, x, y),
  g: result(d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4), 4n+k, i)) ->
  result(d, pg, m, s, len, b, id, n, x, y, 8n+k, i):
  match g:
    case Inl{pair}:
      (covered, end) = pair
      Inl{((word, covered), end)}
    case Inr{pair}:
      (wrong, end) = pair
      Inr{(shift(4n+k, m, x, y, wrong), end)}

def first(+k: Nat, +m: W.Wasm.Bytes, +x: U32, +y: U32, h: {U32.is_ne(P.load(m, x), P.load(m, y)) == True{} : Bool}) ->
  D.mismatch(4n+k, m, x, y):
  (0n, Inr{(J.le_zero(k), h)})



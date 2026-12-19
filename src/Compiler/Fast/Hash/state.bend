import Base
import ../../../Wasm/impl.bend as W
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../Build/spec.bend as T
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S

def body(full: Bool, d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(N.lookup(full, d))

def each(full: Bool, d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.body(T.skip(27n, body(full, d))))

def outer() -> List<&2, W.Wasm.Label>:
  [W.Wasm.Label{1n, None{}, [], 0n}]

def labels(+full: Bool, +d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, Some{each(full, d)}, [], 0n} <> W.Wasm.Label{0n, None{}, T.skip(28n, body(full, d)), 0n} <> outer()

def mix(d: U32, hash: U32, len: U32) -> U32:
  +a = U32.add(hash, len)
  +b = U32.add(a, U32.shrn(a, 11n))
  U32.and(U32.shln(U32.add(b, U32.shrn(b, 13n)), 2n), U32.sub(d, 4))

def head(m: W.Wasm.Bytes, bucket: U32) -> U32:
  P.load(m, U32.add(bucket, 0))

def enter(full: Bool, d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32) -> S.MStep:
  Q.Cfg(N.lookup(full, d), [], 1n, [], [s, len, 0, 0, 0, 0, 0, 0, 0, 0], [], T.mem(pg, m))

def scan(+full: Bool, +d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, +len: U32, bucket: U32, id: U32, x: U32, y: U32) -> S.MStep:
  Q.Cfg(each(full, d), labels(full, d), 1n, [], [s, len, 0, bucket, id, 32, x, y, U32.add(s, len), 0], [], T.mem(pg, m))

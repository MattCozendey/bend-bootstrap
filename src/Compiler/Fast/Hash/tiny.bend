import Base
import ../../../Wasm/impl.bend as W
import ../Build/spec.bend as T
import ../Packed/impl.bend as P
import ../../Machine/shared.bend as K
import ../../need_big.bend as J
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../Lookup/compare.bend as C
import ../Lookup/mismatch.bend as D
import ../Lookup/raw.bend as U
import ../Lookup/machine.bend as A

import ../../../Shared/shared.bend as Sd
import ../../Cir/simulation_memory_bytes.bend as Y
import ../Build/sample.bend as X
import ./scalar.bend as F

def tiny(+d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, +len: U32, b: U32, id: U32, n: U32, a: U32, t: U32) -> S.MStep:
  Q.Cfg(T.skip(11n, U.check(d)), U.inner(d), 1n, [], [s, len, 0, b, id, n, a, s, U32.add(s, len), t], [], T.mem(pg, m))

def byte(m: W.Wasm.Bytes, x: U32) -> U32:
  Sd.Byte.to_u32(Y.R8(m, x))

def read(+pg: U32, +m: W.Wasm.Bytes, +a: U32, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>,
  +st: List<&2, U32>, +loc: List<&2, U32>, fit: {W.Wasm.inside(pg, a, 0, 1) == True{} : Bool}) ->
  {U.run(1n, Q.Cfg(W.Wasm.Instr.load8_u{0} <> xs, ls, 1n, a <> st, loc, [], T.mem(pg, m))) ==
    Q.Cfg(xs, ls, 1n, byte(m, a) <> st, loc, [], T.mem(pg, m)) : S.MStep}:
  %Y.U32.add_zero(a) :
    {U.run(1n, Q.Cfg(W.Wasm.Instr.load8_u{0} <> xs, ls, 1n, a <> st, loc, [], T.mem(pg, m))) ==
      Q.Cfg(xs, ls, 1n, byte(m, _) <> st, loc, [], T.mem(pg, m)) : S.MStep}
  X.load8.step([], [], 0, a, xs, ls, 1n, st, loc, [], pg, pg, [], m, fit)

def local(+s: U32, +len: U32, b: U32, id: U32, n: U32, t: U32, x: U32, y: U32) -> List<&2, U32>:
  [s, len, 0, b, id, n, y, x, U32.add(s, len), t]

def block(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(11n, U.check(d)))

def loop(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(4n, block(d)))

def outer(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, None{}, T.skip(12n, U.check(d)), 0n} <> U.inner(d)

def labels(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, Some{loop(d)}, [], 0n} <> outer(d)

def last(+d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32, t: U32, x: U32, y: U32) -> S.MStep:
  Q.Cfg(T.skip(12n, U.check(d)), U.inner(d), 1n, [], local(s, len, b, id, n, t, x, y), [], T.mem(pg, m))

def each(+d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32, t: U32, x: U32, y: U32) -> S.MStep:
  Q.Cfg(loop(d), labels(d), 1n, [], local(s, len, b, id, n, t, x, y), [], T.mem(pg, m))

def at(k: Nat, d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32, t: U32, x: U32, y: U32) -> S.MStep:
  match k:
    case 0n: last(d, pg, m, s, len, b, id, n, t, x, y)
    case 1n+_: each(d, pg, m, s, len, b, id, n, t, x, y)

def zero(k: Nat) -> Bool:
  match k:
    case 0n: True{}
    case 1n+_: False{}

def loads(+pg: U32, x: U32, y: U32) -> Data:
  S.P2({W.Wasm.inside(pg, x, 0, 1) == True{} : Bool}, {W.Wasm.inside(pg, y, 0, 1) == True{} : Bool})

def entry(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +t: U32, +y: U32,
  +k: Nat, h: {U32.is_eq(s, U32.add(s, len)) == zero(k) : Bool}) ->
  A.reaches(tiny(d, pg, m, s, len, b, id, n, y, t), at(k, d, pg, m, s, len, b, id, n, t, s, y)):
  match k:
    case 0n:
      (5n, (%Equal.sym(Bool, U32.is_eq(s, U32.add(s, len)), True{}, h) :
        {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, T.skip(4n, block(d)), outer(d), 1n,
          [], local(s, len, b, id, n, t, s, y), T.mem(pg, m)), []) == last(d, pg, m, s, len, b, id, n, t, s, y) : S.MStep}
        {==}))
    case 1n+_:
      (6n, (%Equal.sym(Bool, U32.is_eq(s, U32.add(s, len)), False{}, h) :
        {U.run(1n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, T.skip(4n, block(d)), outer(d), 1n,
          [], local(s, len, b, id, n, t, s, y), T.mem(pg, m)), [])) == each(d, pg, m, s, len, b, id, n, t, s, y) : S.MStep}
        {==}))

def ne(+m: W.Wasm.Bytes, x: U32, y: U32) -> Bool:
  U32.is_ne(byte(m, x), byte(m, y))

def words(+d: U32, pg: U32, +m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32, +t: U32, +x: U32, +y: U32) -> S.MStep:
  Q.Cfg(T.skip(4n, loop(d)), labels(d), 1n, [byte(m, y), byte(m, x)], local(s, len, b, id, n, t, x, y), [], T.mem(pg, m))

def take(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +t: U32,
  +x: U32, +y: U32, h: loads(pg, x, y)) ->
  {U.run(4n, each(d, pg, m, s, len, b, id, n, t, x, y)) == words(d, pg, m, s, len, b, id, n, t, x, y) : S.MStep}:
  (left, right0) = h
  +loc = local(s, len, b, id, n, t, x, y)
  +r = T.skip(2n, loop(d))
  +g = labels(d)
  +l = byte(m, x)
  +v = T.mem(pg, m)
  %Equal.sym(S.MStep, U.run(1n, Q.Cfg(W.Wasm.Instr.load8_u{0} <> r, g, 1n, [x], loc, [], v)),
    Q.Cfg(r, g, 1n, [l], loc, [], v), read(pg, m, x, r, g, [], loc, left)) :
    {U.run(2n, _) == words(d, pg, m, s, len, b, id, n, t, x, y) : S.MStep}
  read(pg, m, y, T.skip(4n, loop(d)), g, [l], loc, right0)

def next(s: U32, len: U32, x: U32) -> Bool:
  U32.is_ne(U32.add(x, 1), U32.add(s, len))

def yes(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +t: U32,
  +x: U32, +y: U32, +k: Nat, guard: {next(s, len, x) == Bool.not(zero(k)) : Bool}, good: C.byte(m, x, y)) ->
  A.reaches(words(d, pg, m, s, len, b, id, n, t, x, y), at(k, d, pg, m, s, len, b, id, n, t, U32.add(x, 1), U32.add(y, 1))):
  match k:
    case 0n:
      +u = U32.add(x, 1)
      +v = U32.add(y, 1)
      +f = last(d, pg, m, s, len, b, id, n, t, u, v)
      (15n, (%Equal.sym(Bool, ne(m, x, y), False{}, good) :
        {U.run(13n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 2, T.skip(6n, loop(d)), labels(d),
          1n, [], local(s, len, b, id, n, t, x, y), T.mem(pg, m)), [])) == f : S.MStep}
        %Equal.sym(Bool, next(s, len, x), False{}, guard) :
        {U.run(2n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, [], labels(d),
          1n, [], local(s, len, b, id, n, t, u, v), T.mem(pg, m)), [])) == f : S.MStep}
        {==}))
    case 1n+_:
      +u = U32.add(x, 1)
      +v = U32.add(y, 1)
      +f = each(d, pg, m, s, len, b, id, n, t, u, v)
      (13n, (%Equal.sym(Bool, ne(m, x, y), False{}, good) :
        {U.run(11n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 2, T.skip(6n, loop(d)), labels(d),
          1n, [], local(s, len, b, id, n, t, x, y), T.mem(pg, m)), [])) == f : S.MStep}
        %Equal.sym(Bool, next(s, len, x), True{}, guard) :
        {U.run(0n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, [], labels(d),
          1n, [], local(s, len, b, id, n, t, u, v), T.mem(pg, m)), [])) == f : S.MStep}
        {==}))

def first(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +t: U32,
  +x: U32, +y: U32, +k: Nat, h: loads(pg, x, y), guard: {next(s, len, x) == Bool.not(zero(k)) : Bool}) ->
  Either<&2, &2, S.P2(C.byte(m, x, y), A.reaches(each(d, pg, m, s, len, b, id, n, t, x, y),
    at(k, d, pg, m, s, len, b, id, n, t, U32.add(x, 1), U32.add(y, 1)))),
    S.P2({ne(m, x, y) == True{} : Bool}, A.failed(d, pg, m, s, len, b, id, n, each(d, pg, m, s, len, b, id, n, t, x, y)))>:
  +i = each(d, pg, m, s, len, b, id, n, t, x, y)
  +j = words(d, pg, m, s, len, b, id, n, t, x, y)
  +f = A.reject(d, pg, m, s, len, b, id, n, x, y, t)
  +v = at(k, d, pg, m, s, len, b, id, n, t, U32.add(x, 1), U32.add(y, 1))
  +loc = local(s, len, b, id, n, t, x, y)
  +e = take(d, pg, m, s, len, b, id, n, t, x, y, h)
  K.bool.case(ne(m, x, y), Either<&2, &2, S.P2(C.byte(m, x, y), A.reaches(i, v)),
    S.P2({ne(m, x, y) == True{} : Bool}, A.failed(d, pg, m, s, len, b, id, n, i))>,
    +bad => Inr{(bad, (x, (y, (t, (6n, S.steps.then(4n, 2n, [], [], i, j, f, e,
      (%Equal.sym(Bool, ne(m, x, y), True{}, bad) :
        {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 2, T.skip(6n, loop(d)), labels(d),
          1n, [], loc, T.mem(pg, m)), []) == f : S.MStep}; {==})))))))},
    +good => Inl{(good, A.join(i, j, v, (4n, e), yes(d, pg, m, s, len, b, id, n, t, x, y, k, guard, good)))})

def bounds(+pg: U32, +s: U32, +len: U32, +k: Nat, +x: U32, +y: U32) -> Data:
  match k:
    case 0n: Unit
    case 1n++i:
      S.P2(loads(pg, x, y), S.P2({next(s, len, x) == Bool.not(zero(i)) : Bool},
        bounds(pg, s, len, i, U32.add(x, 1), U32.add(y, 1))))

def layout(+pg: U32, +s: U32, +len: U32, +a: U32, +k: Nat) -> Data:
  S.P2(J.Le(k, 3n), S.P2({U32.is_eq(s, U32.add(s, len)) == zero(k) : Bool}, bounds(pg, s, len, k, s, a)))

def shift(+k: Nat, +m: W.Wasm.Bytes, +x: U32, +y: U32, h: D.mismatch(k, m, U32.inc(x), U32.inc(y))) ->
  D.mismatch(1n+k, m, x, y):
  (+j, bad) = h
  match bad:
    case Inl{p}: (1n+j, Inl{p})
    case Inr{p}: (1n+j, Inr{p})

def result(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +k: Nat, +x: U32, +y: U32, +i: S.MStep) -> Data:
  Either<&2, &2, S.P2(C.tiny(k, m, x, y), A.reaches(i, T.done(pg, id, m))),
    S.P2(D.mismatch(k, m, x, y), A.failed(d, pg, m, s, len, b, id, n, i))>

def step(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +k: Nat, +x: U32, +y: U32, +i: S.MStep, +j: S.MStep, word: C.byte(m, x, y), e: A.reaches(i, j),
  tail: result(d, pg, m, s, len, b, id, n, k, U32.inc(x), U32.inc(y), j)) ->
  result(d, pg, m, s, len, b, id, n, 1n+k, x, y, i):
  match tail:
    case Inl{p}:
      (ok, rest) = p
      Inl{((word, ok), A.join(i, j, T.done(pg, id, m), e, rest))}
    case Inr{p}:
      (bad, rest) = p
      Inr{(shift(k, m, x, y, bad), A.lift(d, pg, m, s, len, b, id, n, i, j, e, rest))}

def visit(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +t: U32,
  +k: Nat, +x: U32, +y: U32, h: bounds(pg, s, len, k, x, y)) ->
  result(d, pg, m, s, len, b, id, n, k, x, y, at(k, d, pg, m, s, len, b, id, n, t, x, y)):
  match k:
    case 0n: Inl{(Unit{}, (3n, {==}))}
    case 1n++j:
      (left, (guard, rest)) = h
      +i = each(d, pg, m, s, len, b, id, n, t, x, y)
      +u = U32.add(x, 1)
      +v = U32.add(y, 1)
      +target = at(j, d, pg, m, s, len, b, id, n, t, u, v)
      eq = C.byte(m, x, y)
      good = A.reaches(i, target)
      bad : Data = {ne(m, x, y) == True{} : Bool}
      fail = A.failed(d, pg, m, s, len, b, id, n, i)
      F.decide(S.P2(eq, good), S.P2(bad, fail), result(d, pg, m, s, len, b, id, n, 1n+j, x, y, i),
        first(d, pg, m, s, len, b, id, n, t, x, y, j, left, guard),
        +a => step(d, pg, m, s, len, b, id, n, j, x, y, i, target, F.fst(eq, good, a), F.snd(eq, good, a),
          (%C.addr(1n, x) : result(d, pg, m, s, len, b, id, n, j, _, U32.inc(y), target)
           %C.addr(1n, y) : result(d, pg, m, s, len, b, id, n, j, u, _, target)
           visit(d, pg, m, s, len, b, id, n, t, j, u, v, rest))),
        +a => Inr{((0n, Inl{(J.le_zero(j), F.fst(bad, fail, a))}), F.snd(bad, fail, a))})

def limit(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +k: Nat, +x: U32, +y: U32, +i: S.MStep, small: J.Le(k, 3n), r: result(d, pg, m, s, len, b, id, n, k, x, y, i)) ->
  A.result(d, pg, m, s, len, b, id, n, x, y, k, i):
  match k:
    case 0n: r
    case 1n: r
    case 2n: r
    case 3n: r
    case 4n++j: Empty.absurd(A.result(d, pg, m, s, len, b, id, n, x, y, 4n+j, i), small)

def run(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +a: U32, +t: U32, +k: Nat, h: layout(pg, s, len, a, k)) ->
  A.result(d, pg, m, s, len, b, id, n, s, a, k, tiny(d, pg, m, s, len, b, id, n, a, t)):
  (small, (guard, loads0)) = h
  +i = at(k, d, pg, m, s, len, b, id, n, t, s, a)
  A.prepend(d, pg, m, s, len, b, id, n, s, a, k, tiny(d, pg, m, s, len, b, id, n, a, t), i,
    entry(d, pg, m, s, len, b, id, n, t, a, k, guard),
    limit(d, pg, m, s, len, b, id, n, k, s, a, i, small, visit(d, pg, m, s, len, b, id, n, t, k, s, a, loads0)))

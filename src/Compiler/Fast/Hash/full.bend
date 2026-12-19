import Base
import ../../../Wasm/impl.bend as W
import ../../../Shared/shared.bend as Sd
import ../Build/spec.bend as T
import ../Build/sample.bend as X
import ../Packed/impl.bend as P
import ../Packed/spec.bend as A
import ../Packed/proof.bend as AP
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Machine/image/impl.bend as I
import ./state.bend as H
import ./route.bend as R

# The full-hash retry consumes each complete word, then each trailing
# byte. The cursor and accumulator below come from the actual loads.
def body(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(4n, H.body(True{}, d)))

def wide(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(2n, body(d)))

def words(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(4n, wide(d)))

def bytes(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(7n, body(d)))

def outer(d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, None{}, T.skip(5n, H.body(True{}, d)), 0n} <> H.outer()

def block(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, None{}, T.skip(3n, body(d)), 0n} <> outer(d)

def word_labels(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, Some{words(d)}, [], 0n} <> block(d)

def byte_labels(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, Some{bytes(d)}, [], 0n} <> outer(d)

def locals(c: R.Context, +a: U32, +n: U32, p: U32, h: U32) -> List<&2, U32>:
  [a, n, R.flag(c), h, 0, 0, 0, p, U32.add(a, n), 0]

def word_state(+c: R.Context, +d: U32, pg: U32, m: W.Wasm.Bytes, a: U32, n: U32, p: U32, h: U32) -> S.MStep:
  Q.Cfg(words(d), word_labels(d), 1n, [], locals(c, a, n, p, h), R.frames(c), T.mem(pg, m))

def tail(+c: R.Context, +d: U32, pg: U32, m: W.Wasm.Bytes, a: U32, n: U32, p: U32, h: U32) -> S.MStep:
  Q.Cfg(T.skip(3n, body(d)), outer(d), 1n, [], locals(c, a, n, p, h), R.frames(c), T.mem(pg, m))

def byte_state(+c: R.Context, +d: U32, pg: U32, m: W.Wasm.Bytes, a: U32, n: U32, p: U32, h: U32) -> S.MStep:
  Q.Cfg(bytes(d), byte_labels(d), 1n, [], locals(c, a, n, p, h), R.frames(c), T.mem(pg, m))

def start(n: U32) -> Bool:
  U32.is_zero(Bool.to_u32(U32.is_lt(n, 4)))

def last(a: U32, n: U32, p: U32) -> Bool:
  U32.is_zero(Bool.to_u32(U32.is_ge(U32.sub(U32.add(a, n), U32.add(p, 4)), 4)))

def mix(+h: U32, x: U32) -> U32:
  U32.add(U32.add(h, U32.shln(h, 5n)), x)

def word(m: W.Wasm.Bytes, p: U32, h: U32) -> U32:
  mix(h, P.load(m, U32.add(p, 0)))

def byte(m: W.Wasm.Bytes, p: U32, h: U32) -> U32:
  mix(h, Sd.Byte.to_u32(Y.R8(m, U32.add(p, 0))))

def begin(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32,
  ok: {start(n) == True{} : Bool}) ->
  {R.run(c, 14n, R.enter(c, True{}, d, pg, m, a, n)) == word_state(c, d, pg, m, a, n, a, 0) : S.MStep}:
  %Equal.sym(Bool, start(n), True{}, ok) :
    {R.run(c, 1n, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, wide(d)), block(d), 1n, [],
      locals(c, a, n, a, 0), T.mem(pg, m)), R.frames(c))) == word_state(c, d, pg, m, a, n, a, 0) : S.MStep}
  {==}

def short(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32,
  ok: {start(n) == False{} : Bool}) ->
  {R.run(c, 13n, R.enter(c, True{}, d, pg, m, a, n)) == tail(c, d, pg, m, a, n, a, 0) : S.MStep}:
  %Equal.sym(Bool, start(n), False{}, ok) :
    {S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, wide(d)), block(d), 1n, [],
      locals(c, a, n, a, 0), T.mem(pg, m)), R.frames(c)) == tail(c, d, pg, m, a, n, a, 0) : S.MStep}
  {==}

def word_done(stop: Bool, c: R.Context, d: U32, pg: U32, m: W.Wasm.Bytes, a: U32, n: U32, p: U32, h: U32) -> S.MStep:
  match stop:
    case True{}: tail(c, d, pg, m, a, n, p, h)
    case False{}: word_state(c, d, pg, m, a, n, p, h)

def word_cost(stop: Bool) -> Nat:
  match stop:
    case True{}: 20n
    case False{}: 18n

def word_step(+stop: Bool, +c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes,
  +a: U32, +n: U32, +p: U32, +h: U32, ok: {W.Wasm.inside(pg, p, 0, 4) == True{} : Bool},
  branch: {last(a, n, p) == stop : Bool}) ->
  {R.run(c, word_cost(stop), word_state(c, d, pg, m, a, n, p, h)) ==
    word_done(stop, c, d, pg, m, a, n, U32.add(p, 4), word(m, p, h)) : S.MStep}:
  match stop:
    case True{}:
      +r = T.skip(7n, words(d))
      +l = word_labels(d)
      +v = locals(c, a, n, p, h)
      +st : List<&2, U32> = [U32.add(h, U32.shln(h, 5n))]
      +cs = R.frames(c)
      +mem = T.mem(pg, m)
      +new = locals(c, a, n, U32.add(p, 4), word(m, p, h))
      +done = word_done(True{}, c, d, pg, m, a, n, U32.add(p, 4), word(m, p, h))
      %Equal.sym(S.MStep, R.run(c, 1n, Q.Cfg(P.read_code(0, r), l, 1n, p <> st, v, cs, mem)),
        Q.Cfg(r, l, 1n, P.load(m, U32.add(p, 0)) <> st, v, cs, mem),
        A.native_read(R.types(c), R.funcs(c), 0, p, r, l, 1n, st, v, cs, pg, pg, [], m, ok)) :
        {R.run(c, 13n, _) == done : S.MStep}
      %Equal.sym(Bool, last(a, n, p), True{}, branch) :
        {R.run(c, 2n, S.mstep.of(W.Wasm.step.br_if.if(_, 0, [], l, 1n, [], new, mem), cs)) == done : S.MStep}
      {==}
    case False{}:
      +r = T.skip(7n, words(d))
      +l = word_labels(d)
      +v = locals(c, a, n, p, h)
      +st : List<&2, U32> = [U32.add(h, U32.shln(h, 5n))]
      +cs = R.frames(c)
      +mem = T.mem(pg, m)
      +new = locals(c, a, n, U32.add(p, 4), word(m, p, h))
      +done = word_done(False{}, c, d, pg, m, a, n, U32.add(p, 4), word(m, p, h))
      %Equal.sym(S.MStep, R.run(c, 1n, Q.Cfg(P.read_code(0, r), l, 1n, p <> st, v, cs, mem)),
        Q.Cfg(r, l, 1n, P.load(m, U32.add(p, 0)) <> st, v, cs, mem),
        A.native_read(R.types(c), R.funcs(c), 0, p, r, l, 1n, st, v, cs, pg, pg, [], m, ok)) :
        {R.run(c, 11n, _) == done : S.MStep}
      %Equal.sym(Bool, last(a, n, p), False{}, branch) :
        {R.run(c, 0n, S.mstep.of(W.Wasm.step.br_if.if(_, 0, [], l, 1n, [], new, mem), cs)) == done : S.MStep}
      {==}

def same(a: U32, n: U32, p: U32) -> Bool:
  U32.is_zero(Bool.to_u32(U32.is_eq(p, U32.add(a, n))))

def stop(a: U32, n: U32, p: U32) -> Bool:
  U32.is_zero(Bool.to_u32(U32.is_ne(U32.add(p, 1), U32.add(a, n))))

def more(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +p: U32, +h: U32,
  ok: {same(a, n, p) == True{} : Bool}) ->
  {R.run(c, 5n, tail(c, d, pg, m, a, n, p, h)) == byte_state(c, d, pg, m, a, n, p, h) : S.MStep}:
  %Equal.sym(Bool, same(a, n, p), True{}, ok) :
    {R.run(c, 1n, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(7n, body(d)), outer(d), 1n, [],
      locals(c, a, n, p, h), T.mem(pg, m)), R.frames(c))) == byte_state(c, d, pg, m, a, n, p, h) : S.MStep}
  {==}

def skip(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +p: U32, +h: U32,
  ok: {same(a, n, p) == False{} : Bool}) ->
  {R.run(c, 4n, tail(c, d, pg, m, a, n, p, h)) == R.ready(c, True{}, d, pg, m, a, n, h, 0, p) : S.MStep}:
  %Equal.sym(Bool, same(a, n, p), False{}, ok) :
    {S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(7n, body(d)), outer(d), 1n, [],
      locals(c, a, n, p, h), T.mem(pg, m)), R.frames(c)) == R.ready(c, True{}, d, pg, m, a, n, h, 0, p) : S.MStep}
  {==}

def byte_done(done0: Bool, c: R.Context, d: U32, pg: U32, m: W.Wasm.Bytes, a: U32, n: U32, p: U32, h: U32) -> S.MStep:
  match done0:
    case True{}: R.ready(c, True{}, d, pg, m, a, n, h, 0, p)
    case False{}: byte_state(c, d, pg, m, a, n, p, h)

def byte_cost(done0: Bool) -> Nat:
  match done0:
    case True{}: 18n
    case False{}: 16n

def byte_step(+done0: Bool, +c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes,
  +a: U32, +n: U32, +p: U32, +h: U32, ok: {W.Wasm.inside(pg, p, 0, 1) == True{} : Bool},
  branch: {stop(a, n, p) == done0 : Bool}) ->
  {R.run(c, byte_cost(done0), byte_state(c, d, pg, m, a, n, p, h)) ==
    byte_done(done0, c, d, pg, m, a, n, U32.add(p, 1), byte(m, p, h)) : S.MStep}:
  match done0:
    case True{}:
      +r = T.skip(7n, bytes(d))
      +l = byte_labels(d)
      +v = locals(c, a, n, p, h)
      +st : List<&2, U32> = [U32.add(h, U32.shln(h, 5n))]
      +cs = R.frames(c)
      +mem = T.mem(pg, m)
      +new = locals(c, a, n, U32.add(p, 1), byte(m, p, h))
      +done = byte_done(True{}, c, d, pg, m, a, n, U32.add(p, 1), byte(m, p, h))
      %Equal.sym(S.MStep, R.run(c, 1n, Q.Cfg(W.Wasm.Instr.load8_u{0} <> r, l, 1n, p <> st, v, cs, mem)),
        Q.Cfg(r, l, 1n, Sd.Byte.to_u32(Y.R8(m, U32.add(p, 0))) <> st, v, cs, mem),
        X.load8.step(R.types(c), R.funcs(c), 0, p, r, l, 1n, st, v, cs, pg, pg, [], m, ok)) :
        {R.run(c, 11n, _) == done : S.MStep}
      %Equal.sym(Bool, stop(a, n, p), True{}, branch) :
        {R.run(c, 2n, S.mstep.of(W.Wasm.step.br_if.if(_, 0, [], l, 1n, [], new, mem), cs)) == done : S.MStep}
      {==}
    case False{}:
      +r = T.skip(7n, bytes(d))
      +l = byte_labels(d)
      +v = locals(c, a, n, p, h)
      +st : List<&2, U32> = [U32.add(h, U32.shln(h, 5n))]
      +cs = R.frames(c)
      +mem = T.mem(pg, m)
      +new = locals(c, a, n, U32.add(p, 1), byte(m, p, h))
      +done = byte_done(False{}, c, d, pg, m, a, n, U32.add(p, 1), byte(m, p, h))
      %Equal.sym(S.MStep, R.run(c, 1n, Q.Cfg(W.Wasm.Instr.load8_u{0} <> r, l, 1n, p <> st, v, cs, mem)),
        Q.Cfg(r, l, 1n, Sd.Byte.to_u32(Y.R8(m, U32.add(p, 0))) <> st, v, cs, mem),
        X.load8.step(R.types(c), R.funcs(c), 0, p, r, l, 1n, st, v, cs, pg, pg, [], m, ok)) :
        {R.run(c, 9n, _) == done : S.MStep}
      %Equal.sym(Bool, stop(a, n, p), False{}, branch) :
        {R.run(c, 0n, S.mstep.of(W.Wasm.step.br_if.if(_, 0, [], l, 1n, [], new, mem), cs)) == done : S.MStep}
      {==}


# Counts provide a structural recursion measure. Guards are raw
# arithmetic tests and load bounds, never an assumed hash or control trace.
def final(k: Nat) -> Bool:
  match k:
    case 0n: True{}
    case 1n+_: False{}

def word_guards(k: Nat, +pg: U32, +a: U32, +n: U32, +p: U32) -> Data:
  match k:
    case 0n: Unit
    case 1n++i:
      S.P2({W.Wasm.inside(pg, p, 0, 4) == True{} : Bool},
        S.P2({last(a, n, p) == final(i) : Bool}, word_guards(i, pg, a, n, U32.add(p, 4))))

def word_cursor(k: Nat, p: U32) -> U32:
  match k:
    case 0n: p
    case 1n+i: word_cursor(i, U32.add(p, 4))

def word_hash(k: Nat, +m: W.Wasm.Bytes, +p: U32, h: U32) -> U32:
  match k:
    case 0n: h
    case 1n+i: word_hash(i, m, U32.add(p, 4), word(m, p, h))

def word_ticks(k: Nat) -> Nat:
  match k:
    case 0n: 20n
    case 1n+i: 18n+word_ticks(i)

def word_run(+k: Nat, +c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes,
  +a: U32, +n: U32, +p: U32, +h: U32, g: word_guards(1n+k, pg, a, n, p)) ->
  {R.run(c, word_ticks(k), word_state(c, d, pg, m, a, n, p, h)) ==
    tail(c, d, pg, m, a, n, word_cursor(1n+k, p), word_hash(1n+k, m, p, h)) : S.MStep}:
  match k:
    case 0n:
      (ok, (last0, _)) = g
      word_step(True{}, c, d, pg, m, a, n, p, h, ok, last0)
    case 1n++i:
      (ok, (next, rest)) = g
      +q = U32.add(p, 4)
      +v = word(m, p, h)
      S.steps.then(18n, word_ticks(i), R.types(c), R.funcs(c),
        word_state(c, d, pg, m, a, n, p, h), word_state(c, d, pg, m, a, n, q, v),
        tail(c, d, pg, m, a, n, word_cursor(1n+i, q), word_hash(1n+i, m, q, v)),
        word_step(False{}, c, d, pg, m, a, n, p, h, ok, next),
        word_run(i, c, d, pg, m, a, n, q, v, rest))

def byte_guards(k: Nat, +pg: U32, +a: U32, +n: U32, +p: U32) -> Data:
  match k:
    case 0n: Unit
    case 1n++i:
      S.P2({W.Wasm.inside(pg, p, 0, 1) == True{} : Bool},
        S.P2({stop(a, n, p) == final(i) : Bool}, byte_guards(i, pg, a, n, U32.add(p, 1))))

def byte_cursor(k: Nat, p: U32) -> U32:
  match k:
    case 0n: p
    case 1n+i: byte_cursor(i, U32.add(p, 1))

def byte_hash(k: Nat, +m: W.Wasm.Bytes, +p: U32, h: U32) -> U32:
  match k:
    case 0n: h
    case 1n+i: byte_hash(i, m, U32.add(p, 1), byte(m, p, h))

def byte_ticks(k: Nat) -> Nat:
  match k:
    case 0n: 18n
    case 1n+i: 16n+byte_ticks(i)

def byte_run(+k: Nat, +c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes,
  +a: U32, +n: U32, +p: U32, +h: U32, g: byte_guards(1n+k, pg, a, n, p)) ->
  {R.run(c, byte_ticks(k), byte_state(c, d, pg, m, a, n, p, h)) ==
    R.ready(c, True{}, d, pg, m, a, n, byte_hash(1n+k, m, p, h), 0, byte_cursor(1n+k, p)) : S.MStep}:
  match k:
    case 0n:
      (ok, (last0, _)) = g
      byte_step(True{}, c, d, pg, m, a, n, p, h, ok, last0)
    case 1n++i:
      (ok, (next, rest)) = g
      +q = U32.add(p, 1)
      +v = byte(m, p, h)
      S.steps.then(16n, byte_ticks(i), R.types(c), R.funcs(c),
        byte_state(c, d, pg, m, a, n, p, h), byte_state(c, d, pg, m, a, n, q, v),
        R.ready(c, True{}, d, pg, m, a, n, byte_hash(1n+i, m, q, v), 0, byte_cursor(1n+i, q)),
        byte_step(False{}, c, d, pg, m, a, n, p, h, ok, next),
        byte_run(i, c, d, pg, m, a, n, q, v, rest))

def first(k: Nat) -> Nat:
  match k:
    case 0n: 13n
    case 1n+i: 14n+word_ticks(i)

def second(k: Nat) -> Nat:
  match k:
    case 0n: 4n
    case 1n+i: 5n+byte_ticks(i)

def has(k: Nat) -> Bool:
  match k:
    case 0n: False{}
    case 1n+_: True{}

def prefix(+k: Nat, +c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32,
  start0: {start(n) == has(k) : Bool}, g: word_guards(k, pg, a, n, a)) ->
  {R.run(c, first(k), R.enter(c, True{}, d, pg, m, a, n)) ==
    tail(c, d, pg, m, a, n, word_cursor(k, a), word_hash(k, m, a, 0)) : S.MStep}:
  match k:
    case 0n: short(c, d, pg, m, a, n, start0)
    case 1n++i:
      S.steps.then(14n, word_ticks(i), R.types(c), R.funcs(c), R.enter(c, True{}, d, pg, m, a, n),
        word_state(c, d, pg, m, a, n, a, 0), tail(c, d, pg, m, a, n, word_cursor(1n+i, a), word_hash(1n+i, m, a, 0)),
        begin(c, d, pg, m, a, n, start0), word_run(i, c, d, pg, m, a, n, a, 0, g))

def suffix(+k: Nat, +c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32,
  +p: U32, +h: U32, init: {same(a, n, p) == has(k) : Bool}, g: byte_guards(k, pg, a, n, p)) ->
  {R.run(c, second(k), tail(c, d, pg, m, a, n, p, h)) ==
    R.ready(c, True{}, d, pg, m, a, n, byte_hash(k, m, p, h), 0, byte_cursor(k, p)) : S.MStep}:
  match k:
    case 0n: skip(c, d, pg, m, a, n, p, h, init)
    case 1n++i:
      S.steps.then(5n, byte_ticks(i), R.types(c), R.funcs(c), tail(c, d, pg, m, a, n, p, h),
        byte_state(c, d, pg, m, a, n, p, h),
        R.ready(c, True{}, d, pg, m, a, n, byte_hash(1n+i, m, p, h), 0, byte_cursor(1n+i, p)),
        more(c, d, pg, m, a, n, p, h, init), byte_run(i, c, d, pg, m, a, n, p, h, g))

def guards(+pg: U32, +a: U32, +n: U32, +k: Nat, +j: Nat) -> Data:
  +p = word_cursor(k, a)
  S.P2({start(n) == has(k) : Bool}, S.P2(word_guards(k, pg, a, n, a),
    S.P2({same(a, n, p) == has(j) : Bool}, byte_guards(j, pg, a, n, p))))

def hash(+m: W.Wasm.Bytes, +a: U32, +k: Nat, j: Nat) -> U32:
  byte_hash(j, m, word_cursor(k, a), word_hash(k, m, a, 0))

def bucket(d: U32, m: W.Wasm.Bytes, a: U32, n: U32, k: Nat, j: Nat) -> U32:
  H.mix(d, hash(m, a, k, j), n)

def cost(k: Nat, j: Nat) -> Nat:
  Nat.add(first(k), Nat.add(second(j), 24n))

def route(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +k: Nat, +j: Nat,
  g: guards(pg, a, n, k, j), ok: {W.Wasm.inside(pg, bucket(d, m, a, n, k, j), 0, 4) == True{} : Bool}) ->
  {R.run(c, cost(k, j), R.enter(c, True{}, d, pg, m, a, n)) ==
    R.scan(c, True{}, d, pg, m, a, n, bucket(d, m, a, n, k, j), 0, byte_cursor(j, word_cursor(k, a))) : S.MStep}:
  (sw, (wg, (sb, bg))) = g
  +p = word_cursor(k, a)
  +v = word_hash(k, m, a, 0)
  +y = byte_cursor(j, p)
  +h = hash(m, a, k, j)
  +ts = R.types(c)
  +fs = R.funcs(c)
  +mid = tail(c, d, pg, m, a, n, p, v)
  +end = R.scan(c, True{}, d, pg, m, a, n, bucket(d, m, a, n, k, j), 0, y)
  S.steps.then(first(k), Nat.add(second(j), 24n), ts, fs, R.enter(c, True{}, d, pg, m, a, n), mid, end,
    prefix(k, c, d, pg, m, a, n, sw, wg),
    S.steps.then(second(j), 24n, ts, fs, mid, R.ready(c, True{}, d, pg, m, a, n, h, 0, y), end,
      suffix(j, c, d, pg, m, a, n, p, v, sb, bg), R.fold(c, True{}, d, pg, m, a, n, h, 0, y, ok)))

def read(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +k: Nat, +j: Nat,
  g: guards(pg, a, n, k, j), ok: {W.Wasm.inside(pg, bucket(d, m, a, n, k, j), 0, 4) == True{} : Bool}) ->
  {S.msteps(cost(k, j), [], [], H.enter(True{}, d, pg, m, a, n)) ==
    H.scan(True{}, d, pg, m, a, n, bucket(d, m, a, n, k, j), H.head(m, bucket(d, m, a, n, k, j)),
      0, byte_cursor(j, word_cursor(k, a))) : S.MStep}:
  route(R.probe(), d, pg, m, a, n, k, j, g, ok)

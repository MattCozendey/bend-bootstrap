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

def end(s: U32, len: U32) -> U32:
  U32.sub(U32.add(s, len), 4)

def right(s: U32, len: U32, x: U32, y: U32) -> U32:
  U32.add(y, U32.sub(end(s, len), x))

def local(+s: U32, +len: U32, b: U32, id: U32, n: U32, x: U32, y: U32) -> List<&2, U32>:
  [s, len, 0, b, id, n, y, x, U32.add(s, len), end(s, len)]

def block(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(9n, U.wide(d)))

def loop(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(4n, block(d)))

def outer(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, None{}, T.skip(10n, U.wide(d)), 0n} <> U.nested(d)

def labels(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, Some{loop(d)}, [], 0n} <> outer(d)

def last(+d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32, x: U32, y: U32) -> S.MStep:
  Q.Cfg(T.skip(10n, U.wide(d)), U.nested(d), 1n, [], local(s, len, b, id, n, x, y), [], T.mem(pg, m))

def each(+d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32, x: U32, y: U32) -> S.MStep:
  Q.Cfg(loop(d), labels(d), 1n, [], local(s, len, b, id, n, x, y), [], T.mem(pg, m))

def at(k: Nat, d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32, x: U32, y: U32) -> S.MStep:
  match k:
    case 0n: last(d, pg, m, s, len, b, id, n, x, y)
    case 1n+_: each(d, pg, m, s, len, b, id, n, x, y)

def zero(k: Nat) -> Bool:
  match k:
    case 0n: True{}
    case 1n+_: False{}

def loads(+pg: U32, x: U32, y: U32) -> Data:
  S.P2({W.Wasm.inside(pg, x, 0, 4) == True{} : Bool}, {W.Wasm.inside(pg, y, 0, 4) == True{} : Bool})

def tail(+pg: U32, +s: U32, +len: U32, x: U32, y: U32, p: U32, q: U32) -> Data:
  S.P2(loads(pg, end(s, len), right(s, len, x, y)),
    S.P2({end(s, len) == p : U32}, {right(s, len, x, y) == q : U32}))

def entry(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +x: U32, +y: U32,
  +k: Nat, h: {U32.is_ge(x, end(s, len)) == zero(k) : Bool}) ->
  A.reaches(A.scalar(d, pg, m, s, len, b, id, n, x, y), at(k, d, pg, m, s, len, b, id, n, x, y)):
  match k:
    case 0n:
      (5n, (%Equal.sym(Bool, U32.is_ge(x, end(s, len)), True{}, h) :
        {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, T.skip(4n, block(d)), outer(d), 1n,
          [], local(s, len, b, id, n, x, y), T.mem(pg, m)), []) == last(d, pg, m, s, len, b, id, n, x, y) : S.MStep}
        {==}))
    case 1n+_:
      (6n, (%Equal.sym(Bool, U32.is_ge(x, end(s, len)), False{}, h) :
        {U.run(1n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, T.skip(4n, block(d)), outer(d), 1n,
          [], local(s, len, b, id, n, x, y), T.mem(pg, m)), [])) == each(d, pg, m, s, len, b, id, n, x, y) : S.MStep}
        {==}))

def ne(+m: W.Wasm.Bytes, x: U32, y: U32) -> Bool:
  U32.is_ne(P.load(m, x), P.load(m, y))

def test(+d: U32, pg: U32, +m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32,
  x: U32, y: U32, p: U32, q: U32) -> S.MStep:
  Q.Cfg(T.skip(18n, U.wide(d)), U.nested(d), 1n, [P.load(m, q), P.load(m, p)],
    local(s, len, b, id, n, x, y), [], T.mem(pg, m))

def pair(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +x: U32, +y: U32,
  +p: U32, +q: U32, h: tail(pg, s, len, x, y, p, q)) ->
  {U.run(8n, last(d, pg, m, s, len, b, id, n, x, y)) == test(d, pg, m, s, len, b, id, n, x, y, p, q) : S.MStep}:
  ((left, right0), (ep, eq)) = h
  +loc = local(s, len, b, id, n, x, y)
  +r = T.skip(12n, U.wide(d))
  +g = U.nested(d)
  +a = end(s, len)
  +u = right(s, len, x, y)
  +v = T.mem(pg, m)
  +l = P.load(m, p)
  %Equal.sym(S.MStep, U.run(1n, Q.Cfg(P.read_code(0, r), g, 1n, [a], loc, [], v)),
    Q.Cfg(r, g, 1n, [l], loc, [], v), U.read(pg, m, a, 0, r, g, [], loc, l, left,
      (%ep : {P.load(m, U32.add(a, 0)) == P.load(m, _) : U32}; U.load_zero(m, a)))) :
    {U.run(6n, _) == test(d, pg, m, s, len, b, id, n, x, y, p, q) : S.MStep}
  U.read(pg, m, u, 0, T.skip(18n, U.wide(d)), g, [l], loc, P.load(m, q), right0,
    (%eq : {P.load(m, U32.add(u, 0)) == P.load(m, _) : U32}; U.load_zero(m, u)))

def finish(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +x: U32, +y: U32, +p: U32, +q: U32, h: tail(pg, s, len, x, y, p, q)) ->
  Either<&2, &2, S.P2(C.word(m, p, q), A.reaches(last(d, pg, m, s, len, b, id, n, x, y), T.done(pg, id, m))),
    S.P2({ne(m, p, q) == True{} : Bool}, A.failed(d, pg, m, s, len, b, id, n, last(d, pg, m, s, len, b, id, n, x, y)))>:
  +i = last(d, pg, m, s, len, b, id, n, x, y)
  +j = test(d, pg, m, s, len, b, id, n, x, y, p, q)
  +t = end(s, len)
  +f = A.reject(d, pg, m, s, len, b, id, n, x, y, t)
  +v = T.done(pg, id, m)
  +loc = local(s, len, b, id, n, x, y)
  +e = pair(d, pg, m, s, len, b, id, n, x, y, p, q, h)
  K.bool.case(ne(m, p, q), Either<&2, &2, S.P2(C.word(m, p, q), A.reaches(i, v)),
    S.P2({ne(m, p, q) == True{} : Bool}, A.failed(d, pg, m, s, len, b, id, n, i))>,
    +bad => Inr{(bad, (x, (y, (t, (10n, S.steps.then(8n, 2n, [], [], i, j, f, e,
      (%Equal.sym(Bool, ne(m, p, q), True{}, bad) :
        {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 1, T.skip(20n, U.wide(d)), U.nested(d),
          1n, [], loc, T.mem(pg, m)), []) == f : S.MStep}; {==})))))))},
    +good => Inl{(good, (13n, S.steps.then(8n, 5n, [], [], i, j, v, e,
      (%Equal.sym(Bool, ne(m, p, q), False{}, good) :
        {U.run(3n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 1, T.skip(20n, U.wide(d)), U.nested(d),
          1n, [], loc, T.mem(pg, m)), [])) == v : S.MStep}; {==}))))})

def words(+d: U32, pg: U32, +m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32, +x: U32, +y: U32) -> S.MStep:
  Q.Cfg(T.skip(4n, loop(d)), labels(d), 1n, [P.load(m, y), P.load(m, x)], local(s, len, b, id, n, x, y), [], T.mem(pg, m))

def take(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +x: U32, +y: U32, h: loads(pg, x, y)) ->
  {U.run(4n, each(d, pg, m, s, len, b, id, n, x, y)) == words(d, pg, m, s, len, b, id, n, x, y) : S.MStep}:
  (left, right0) = h
  +loc = local(s, len, b, id, n, x, y)
  +r = T.skip(2n, loop(d))
  +g = labels(d)
  +l = P.load(m, x)
  +v = T.mem(pg, m)
  %Equal.sym(S.MStep, U.run(1n, Q.Cfg(P.read_code(0, r), g, 1n, [x], loc, [], v)),
    Q.Cfg(r, g, 1n, [l], loc, [], v), U.read(pg, m, x, 0, r, g, [], loc, l, left, U.load_zero(m, x))) :
    {U.run(2n, _) == words(d, pg, m, s, len, b, id, n, x, y) : S.MStep}
  U.read(pg, m, y, 0, T.skip(4n, loop(d)), g, [l], loc, P.load(m, y), right0, U.load_zero(m, y))

def next(s: U32, len: U32, x: U32) -> Bool:
  U32.is_lt(U32.add(x, 4), end(s, len))

def yes(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +x: U32, +y: U32, +k: Nat, guard: {next(s, len, x) == Bool.not(zero(k)) : Bool}, good: C.word(m, x, y)) ->
  A.reaches(words(d, pg, m, s, len, b, id, n, x, y), at(k, d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4))):
  match k:
    case 0n:
      +u = U32.add(x, 4)
      +v = U32.add(y, 4)
      +f = last(d, pg, m, s, len, b, id, n, u, v)
      (15n, (%Equal.sym(Bool, ne(m, x, y), False{}, good) :
        {U.run(13n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 3, T.skip(6n, loop(d)), labels(d),
          1n, [], local(s, len, b, id, n, x, y), T.mem(pg, m)), [])) == f : S.MStep}
        %Equal.sym(Bool, next(s, len, x), False{}, guard) :
        {U.run(2n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, [], labels(d),
          1n, [], local(s, len, b, id, n, u, v), T.mem(pg, m)), [])) == f : S.MStep}
        {==}))
    case 1n+_:
      +u = U32.add(x, 4)
      +v = U32.add(y, 4)
      +f = each(d, pg, m, s, len, b, id, n, u, v)
      (13n, (%Equal.sym(Bool, ne(m, x, y), False{}, good) :
        {U.run(11n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 3, T.skip(6n, loop(d)), labels(d),
          1n, [], local(s, len, b, id, n, x, y), T.mem(pg, m)), [])) == f : S.MStep}
        %Equal.sym(Bool, next(s, len, x), True{}, guard) :
        {U.run(0n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, [], labels(d),
          1n, [], local(s, len, b, id, n, u, v), T.mem(pg, m)), [])) == f : S.MStep}
        {==}))

def first(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +x: U32, +y: U32, +k: Nat, h: loads(pg, x, y), guard: {next(s, len, x) == Bool.not(zero(k)) : Bool}) ->
  Either<&2, &2, S.P2(C.word(m, x, y), A.reaches(each(d, pg, m, s, len, b, id, n, x, y),
    at(k, d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4)))),
    S.P2({ne(m, x, y) == True{} : Bool}, A.failed(d, pg, m, s, len, b, id, n, each(d, pg, m, s, len, b, id, n, x, y)))>:
  +i = each(d, pg, m, s, len, b, id, n, x, y)
  +j = words(d, pg, m, s, len, b, id, n, x, y)
  +t = end(s, len)
  +f = A.reject(d, pg, m, s, len, b, id, n, x, y, t)
  +v = at(k, d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4))
  +loc = local(s, len, b, id, n, x, y)
  +e = take(d, pg, m, s, len, b, id, n, x, y, h)
  K.bool.case(ne(m, x, y), Either<&2, &2, S.P2(C.word(m, x, y), A.reaches(i, v)),
    S.P2({ne(m, x, y) == True{} : Bool}, A.failed(d, pg, m, s, len, b, id, n, i))>,
    +bad => Inr{(bad, (x, (y, (t, (6n, S.steps.then(4n, 2n, [], [], i, j, f, e,
      (%Equal.sym(Bool, ne(m, x, y), True{}, bad) :
        {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 3, T.skip(6n, loop(d)), labels(d),
          1n, [], loc, T.mem(pg, m)), []) == f : S.MStep}; {==})))))))},
    +good => Inl{(good, A.join(i, j, v, (4n, e), yes(d, pg, m, s, len, b, id, n, x, y, k, guard, good)))})

def shifted(+k: Nat, +m: W.Wasm.Bytes, +x: U32, +y: U32,
  bad: {ne(m, U32.add(x, U32.from_nat(k)), U32.add(y, U32.from_nat(k))) == True{} : Bool}) ->
  D.mismatch(4n+k, m, x, y):
  (k, Inr{(J.le_refl(k), (%C.addr(k, x) : {ne(m, _, Z.incn(k, y)) == True{} : Bool}
    %C.addr(k, y) : {ne(m, U32.add(x, U32.from_nat(k)), _) == True{} : Bool}; bad))})

def pair_layout(+pg: U32, +s: U32, +len: U32, +x: U32, +y: U32, +i: U32) -> Data:
  tail(pg, s, len, U32.add(x, 4), U32.add(y, 4), U32.add(x, i), U32.add(y, i))

def small(+pg: U32, +s: U32, +len: U32, +x: U32, +y: U32, k: Nat) -> Data:
  match k:
    case 0n: Empty
    case 1n: pair_layout(pg, s, len, x, y, 1)
    case 2n: pair_layout(pg, s, len, x, y, 2)
    case 3n: pair_layout(pg, s, len, x, y, 3)
    case 4n+_: Empty

def overlap(+pg: U32, +s: U32, +len: U32, +x: U32, +y: U32, k: Nat) -> Data:
  S.P2({U32.is_ge(U32.add(x, 4), end(s, len)) == True{} : Bool}, small(pg, s, len, x, y, k))


def decide(-B: Data, -E: Data, -F: Data, r: Either<&2, &2, B, E>, yes0: B -> F, no: E -> F) -> F:
  match r:
    case Inl{a}: yes0(a)
    case Inr{b}: no(b)

def fst(-B: Data, -E: Data, r: S.P2(B, E)) -> B:
  (a, _) = r
  a

def snd(-B: Data, -E: Data, r: S.P2(B, E)) -> E:
  (_, b) = r
  b

def trailing(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +x: U32, +y: U32, +k: Nat, word: C.word(m, x, y), h: small(pg, s, len, x, y, k)) ->
  A.result(d, pg, m, s, len, b, id, n, x, y, 4n+k,
    last(d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4))):
  match k:
    case 0n: Empty.absurd(A.result(d, pg, m, s, len, b, id, n, x, y, 4n,
      last(d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4))), h)
    case 1n:
      +p = U32.add(x, 1)
      +q = U32.add(y, 1)
      +u = U32.add(x, 4)
      +v = U32.add(y, 4)
      +start = last(d, pg, m, s, len, b, id, n, u, v)
      eq = C.word(m, p, q)
      yes0 = A.reaches(start, T.done(pg, id, m))
      diff : Data = {ne(m, p, q) == True{} : Bool}
      no = A.failed(d, pg, m, s, len, b, id, n, start)
      decide(S.P2(eq, yes0), S.P2(diff, no), A.result(d, pg, m, s, len, b, id, n, x, y, 4n+1n, start),
        finish(d, pg, m, s, len, b, id, n, u, v, p, q, h),
        +a => Inl{((word, fst(eq, yes0, a)), snd(eq, yes0, a))},
        +a => Inr{(shifted(1n, m, x, y, fst(diff, no, a)), snd(diff, no, a))})
    case 2n:
      +p = U32.add(x, 2)
      +q = U32.add(y, 2)
      +u = U32.add(x, 4)
      +v = U32.add(y, 4)
      +start = last(d, pg, m, s, len, b, id, n, u, v)
      eq = C.word(m, p, q)
      yes0 = A.reaches(start, T.done(pg, id, m))
      diff : Data = {ne(m, p, q) == True{} : Bool}
      no = A.failed(d, pg, m, s, len, b, id, n, start)
      decide(S.P2(eq, yes0), S.P2(diff, no), A.result(d, pg, m, s, len, b, id, n, x, y, 4n+2n, start),
        finish(d, pg, m, s, len, b, id, n, u, v, p, q, h),
        +a => Inl{((word, fst(eq, yes0, a)), snd(eq, yes0, a))},
        +a => Inr{(shifted(2n, m, x, y, fst(diff, no, a)), snd(diff, no, a))})
    case 3n:
      +p = U32.add(x, 3)
      +q = U32.add(y, 3)
      +u = U32.add(x, 4)
      +v = U32.add(y, 4)
      +start = last(d, pg, m, s, len, b, id, n, u, v)
      eq = C.word(m, p, q)
      yes0 = A.reaches(start, T.done(pg, id, m))
      diff : Data = {ne(m, p, q) == True{} : Bool}
      no = A.failed(d, pg, m, s, len, b, id, n, start)
      decide(S.P2(eq, yes0), S.P2(diff, no), A.result(d, pg, m, s, len, b, id, n, x, y, 4n+3n, start),
        finish(d, pg, m, s, len, b, id, n, u, v, p, q, h),
        +a => Inl{((word, fst(eq, yes0, a)), snd(eq, yes0, a))},
        +a => Inr{(shifted(3n, m, x, y, fst(diff, no, a)), snd(diff, no, a))})
    case 4n++j: Empty.absurd(A.result(d, pg, m, s, len, b, id, n, x, y, 8n+j,
      last(d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4))), h)

def partial(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +x: U32, +y: U32, +k: Nat, word: C.word(m, x, y), h: overlap(pg, s, len, x, y, k)) ->
  A.result(d, pg, m, s, len, b, id, n, x, y, 4n+k,
    A.scalar(d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4))):
  (guard, bounds) = h
  +u = U32.add(x, 4)
  +v = U32.add(y, 4)
  A.prepend(d, pg, m, s, len, b, id, n, x, y, 4n+k,
    A.scalar(d, pg, m, s, len, b, id, n, u, v), last(d, pg, m, s, len, b, id, n, u, v),
    entry(d, pg, m, s, len, b, id, n, u, v, 0n, guard), trailing(d, pg, m, s, len, b, id, n, x, y, k, word, bounds))

def check(+pg: U32, s: U32, len: U32, +x: U32, y: U32, k: Nat) -> Data:
  S.P2(loads(pg, x, y), {next(s, len, x) == Bool.not(zero(k)) : Bool})

def bounds(+pg: U32, +s: U32, +len: U32, +x: U32, +y: U32, k: Nat) -> Data:
  match k:
    case 0n: tail(pg, s, len, x, y, x, y)
    case 1n: S.P2(check(pg, s, len, x, y, 0n), small(pg, s, len, x, y, 1n))
    case 2n: S.P2(check(pg, s, len, x, y, 0n), small(pg, s, len, x, y, 2n))
    case 3n: S.P2(check(pg, s, len, x, y, 0n), small(pg, s, len, x, y, 3n))
    case 4n++i: S.P2(check(pg, s, len, x, y, i), bounds(pg, s, len, U32.add(x, 4), U32.add(y, 4), i))

def layout(+pg: U32, +s: U32, +len: U32, +x: U32, +y: U32, +k: Nat) -> Data:
  S.P2({U32.is_ge(x, end(s, len)) == zero(k) : Bool}, bounds(pg, s, len, x, y, k))

def visit(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +k: Nat, +x: U32, +y: U32, h: bounds(pg, s, len, x, y, k)) ->
  A.result(d, pg, m, s, len, b, id, n, x, y, 4n+k, at(k, d, pg, m, s, len, b, id, n, x, y)):
  match k:
    case 0n:
      +start = last(d, pg, m, s, len, b, id, n, x, y)
      diff : Data = {ne(m, x, y) == True{} : Bool}
      no = A.failed(d, pg, m, s, len, b, id, n, start)
      decide(S.P2(C.word(m, x, y), A.reaches(start, T.done(pg, id, m))), S.P2(diff, no),
        A.result(d, pg, m, s, len, b, id, n, x, y, 4n, start),
        finish(d, pg, m, s, len, b, id, n, x, y, x, y, h), a => Inl{a},
        +a => Inr{(A.first(0n, m, x, y, fst(diff, no, a)), snd(diff, no, a))})
    case 1n:
      ((ok, guard), rest) = h
      +start = each(d, pg, m, s, len, b, id, n, x, y)
      +target = at(0n, d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4))
      eq = C.word(m, x, y)
      yes0 = A.reaches(start, target)
      diff : Data = {ne(m, x, y) == True{} : Bool}
      no = A.failed(d, pg, m, s, len, b, id, n, start)
      decide(S.P2(eq, yes0), S.P2(diff, no), A.result(d, pg, m, s, len, b, id, n, x, y, 4n+1n, start),
        first(d, pg, m, s, len, b, id, n, x, y, 0n, ok, guard),
        +a => A.prepend(d, pg, m, s, len, b, id, n, x, y, 4n+1n, start, target, snd(eq, yes0, a),
          trailing(d, pg, m, s, len, b, id, n, x, y, 1n, fst(eq, yes0, a), rest)),
        +a => Inr{(A.first(1n, m, x, y, fst(diff, no, a)), snd(diff, no, a))})
    case 2n:
      ((ok, guard), rest) = h
      +start = each(d, pg, m, s, len, b, id, n, x, y)
      +target = at(0n, d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4))
      eq = C.word(m, x, y)
      yes0 = A.reaches(start, target)
      diff : Data = {ne(m, x, y) == True{} : Bool}
      no = A.failed(d, pg, m, s, len, b, id, n, start)
      decide(S.P2(eq, yes0), S.P2(diff, no), A.result(d, pg, m, s, len, b, id, n, x, y, 4n+2n, start),
        first(d, pg, m, s, len, b, id, n, x, y, 0n, ok, guard),
        +a => A.prepend(d, pg, m, s, len, b, id, n, x, y, 4n+2n, start, target, snd(eq, yes0, a),
          trailing(d, pg, m, s, len, b, id, n, x, y, 2n, fst(eq, yes0, a), rest)),
        +a => Inr{(A.first(2n, m, x, y, fst(diff, no, a)), snd(diff, no, a))})
    case 3n:
      ((ok, guard), rest) = h
      +start = each(d, pg, m, s, len, b, id, n, x, y)
      +target = at(0n, d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4))
      eq = C.word(m, x, y)
      yes0 = A.reaches(start, target)
      diff : Data = {ne(m, x, y) == True{} : Bool}
      no = A.failed(d, pg, m, s, len, b, id, n, start)
      decide(S.P2(eq, yes0), S.P2(diff, no), A.result(d, pg, m, s, len, b, id, n, x, y, 4n+3n, start),
        first(d, pg, m, s, len, b, id, n, x, y, 0n, ok, guard),
        +a => A.prepend(d, pg, m, s, len, b, id, n, x, y, 4n+3n, start, target, snd(eq, yes0, a),
          trailing(d, pg, m, s, len, b, id, n, x, y, 3n, fst(eq, yes0, a), rest)),
        +a => Inr{(A.first(3n, m, x, y, fst(diff, no, a)), snd(diff, no, a))})
    case 4n++j:
      ((ok, guard), rest) = h
      +start = each(d, pg, m, s, len, b, id, n, x, y)
      +target = at(j, d, pg, m, s, len, b, id, n, U32.add(x, 4), U32.add(y, 4))
      eq = C.word(m, x, y)
      yes0 = A.reaches(start, target)
      diff : Data = {ne(m, x, y) == True{} : Bool}
      no = A.failed(d, pg, m, s, len, b, id, n, start)
      decide(S.P2(eq, yes0), S.P2(diff, no), A.result(d, pg, m, s, len, b, id, n, x, y, 4n+4n+j, start),
        first(d, pg, m, s, len, b, id, n, x, y, j, ok, guard),
        +a => A.prepend(d, pg, m, s, len, b, id, n, x, y, 4n+4n+j, start, target, snd(eq, yes0, a),
          A.step(d, pg, m, s, len, b, id, n, x, y, j, target, fst(eq, yes0, a),
              visit(d, pg, m, s, len, b, id, n, j, U32.add(x, 4), U32.add(y, 4), rest))),
        +a => Inr{(A.first(4n+j, m, x, y, fst(diff, no, a)), snd(diff, no, a))})

def run(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +x: U32, +y: U32, +k: Nat, h: layout(pg, s, len, x, y, k)) ->
  A.result(d, pg, m, s, len, b, id, n, x, y, 4n+k, A.scalar(d, pg, m, s, len, b, id, n, x, y)):
  (guard, rest) = h
  A.prepend(d, pg, m, s, len, b, id, n, x, y, 4n+k, A.scalar(d, pg, m, s, len, b, id, n, x, y),
    at(k, d, pg, m, s, len, b, id, n, x, y), entry(d, pg, m, s, len, b, id, n, x, y, k, guard),
    visit(d, pg, m, s, len, b, id, n, k, x, y, rest))

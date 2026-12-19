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

def words(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(4n, T.body(T.skip(8n, U.wide(d)))))

def layers(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, Some{words(d)}, [], 0n} <> W.Wasm.Label{0n, None{}, T.skip(9n, U.wide(d)), 0n} <> U.nested(d)

def locals(+s: U32, +len: U32, b: U32, id: U32, n: U32, x: U32, y: U32) -> List<&2, U32>:
  +end = U32.add(s, len)
  [s, len, 0, b, id, n, y, x, end, U32.sub(end, 4)]

def state(+d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32, x: U32, y: U32,
  xs: List<&2, W.Wasm.Instr>) -> S.MStep:
  Q.Cfg(xs, layers(d), 1n, [], locals(s, len, b, id, n, x, y), [], T.mem(pg, m))

def start(+d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32, x: U32, y: U32) -> S.MStep:
  state(d, pg, m, s, len, b, id, n, x, y, words(d))

def code(+o: U32, rest: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  N.get(7) <> N.load(o) <> N.get(6) <> N.load(o) <> N.op(W.Wasm.Op.ne{}) <> N.stop(3) <> rest

def bound(+pg: U32, x: U32, y: U32, +o: U32) -> Data:
  S.P2({W.Wasm.inside(pg, x, o, 4) == True{} : Bool}, {W.Wasm.inside(pg, y, o, 4) == True{} : Bool})

def flag(+d: U32, pg: U32, m: W.Wasm.Bytes, s: U32, len: U32, b: U32, id: U32, n: U32, x: U32, y: U32,
  tail: List<&2, W.Wasm.Instr>, diff: Bool) -> S.MStep:
  S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(diff)), 3, tail, layers(d), 1n, [],
    locals(s, len, b, id, n, x, y), T.mem(pg, m)), [])

def test(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +x: U32, +y: U32,
  +o: U32, +tail: List<&2, W.Wasm.Instr>, bounds: bound(pg, x, y, o)) ->
  {U.run(6n, state(d, pg, m, s, len, b, id, n, x, y, code(o, tail))) ==
    flag(d, pg, m, s, len, b, id, n, x, y, tail, U32.is_ne(P.load(m, U32.add(x, o)), P.load(m, U32.add(y, o)))) : S.MStep}:
  (left, right) = bounds
  +l = layers(d)
  +loc = locals(s, len, b, id, n, x, y)
  +v = T.mem(pg, m)
  +a = P.load(m, U32.add(x, o))
  +c = P.load(m, U32.add(y, o))
  +r : List<&2, W.Wasm.Instr> = N.op(W.Wasm.Op.ne{}) <> N.stop(3) <> tail
  +t : List<&2, W.Wasm.Instr> = N.get(6) <> N.load(o) <> r
  +goal = flag(d, pg, m, s, len, b, id, n, x, y, tail, U32.is_ne(a, c))
  %Equal.sym(S.MStep, U.run(1n, Q.Cfg(P.read_code(o, t), l, 1n, [x], loc, [], v)),
    Q.Cfg(t, l, 1n, [a], loc, [], v), U.read(pg, m, x, o, t, l, [], loc, a, left, {==})) :
    {U.run(4n, _) == goal : S.MStep}
  %Equal.sym(S.MStep, U.run(1n, Q.Cfg(P.read_code(o, r), l, 1n, [y, a], loc, [], v)),
    Q.Cfg(r, l, 1n, [c, a], loc, [], v), U.read(pg, m, y, o, r, l, [a], loc, c, right, {==})) :
    {U.run(2n, _) == goal : S.MStep}
  {==}

def load(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +x: U32, +y: U32,
  +o: U32, +tail: List<&2, W.Wasm.Instr>, bounds: bound(pg, x, y, o), +u: U32, +v: U32,
  e: {U32.add(x, o) == u : U32}, f: {U32.add(y, o) == v : U32}, +diff: Bool,
  h: {U32.is_ne(P.load(m, u), P.load(m, v)) == diff : Bool}) ->
  G.reaches(state(d, pg, m, s, len, b, id, n, x, y, code(o, tail)), flag(d, pg, m, s, len, b, id, n, x, y, tail, diff)):
  +st = state(d, pg, m, s, len, b, id, n, x, y, code(o, tail))
  (6n, (%h : {U.run(6n, st) == flag(d, pg, m, s, len, b, id, n, x, y, tail, _) : S.MStep}
    %e : {U.run(6n, st) == flag(d, pg, m, s, len, b, id, n, x, y, tail, U32.is_ne(P.load(m, _), P.load(m, v))) : S.MStep}
    %f : {U.run(6n, st) == flag(d, pg, m, s, len, b, id, n, x, y, tail, U32.is_ne(P.load(m, U32.add(x, o)), P.load(m, _))) : S.MStep}
    test(d, pg, m, s, len, b, id, n, x, y, o, tail, bounds)))


def last(+x: U32, +s: U32, len: U32) -> Bool:
  U32.is_lt(U32.add(x, 16), U32.sub(U32.add(s, len), 16))

def go(more: Bool, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +x: U32, +y: U32) -> S.MStep:
  match more:
    case True{}: start(d, pg, m, s, len, b, id, n, x, y)
    case False{}: G.scalar(d, pg, m, s, len, b, id, n, x, y)

def stop(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +x: U32, +y: U32,
  +more: Bool, h: {last(x, s, len) == more : Bool}) ->
  G.reaches(state(d, pg, m, s, len, b, id, n, x, y, T.skip(24n, words(d))),
    go(more, d, pg, m, s, len, b, id, n, U32.add(x, 16), U32.add(y, 16))):
  match more:
    case True{}:
      +i = U32.add(x, 16)
      +j = U32.add(y, 16)
      (13n, (%Equal.sym(Bool, last(x, s, len), True{}, h) :
        {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, [], layers(d), 1n, [],
          locals(s, len, b, id, n, i, j), T.mem(pg, m)), []) == start(d, pg, m, s, len, b, id, n, i, j) : S.MStep}
        {==}))
    case False{}:
      +i = U32.add(x, 16)
      +j = U32.add(y, 16)
      (15n, (%Equal.sym(Bool, last(x, s, len), False{}, h) :
        {U.run(2n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, [], layers(d), 1n, [],
          locals(s, len, b, id, n, i, j), T.mem(pg, m)), [])) == G.scalar(d, pg, m, s, len, b, id, n, i, j) : S.MStep}
        {==}))

def gate(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +x: U32, +y: U32,
  +o: U32, +tail: List<&2, W.Wasm.Instr>, +bounds: bound(pg, x, y, o), +u: U32, +v: U32,
  +e: {U32.add(x, o) == u : U32}, +f: {U32.add(y, o) == v : U32}, +k: Nat,
  ok: @+word:C.word(m, u, v) -> G.result(d, pg, m, s, len, b, id, n, u, v, 4n+k,
    state(d, pg, m, s, len, b, id, n, x, y, tail))) ->
  G.result(d, pg, m, s, len, b, id, n, u, v, 4n+k, state(d, pg, m, s, len, b, id, n, x, y, code(o, tail))):
  +a = state(d, pg, m, s, len, b, id, n, x, y, code(o, tail))
  +c = state(d, pg, m, s, len, b, id, n, x, y, tail)
  K.bool.case(U32.is_ne(P.load(m, u), P.load(m, v)), G.result(d, pg, m, s, len, b, id, n, u, v, 4n+k, a),
    wrong => Inr{(G.first(k, m, u, v, wrong), (x, (y, (U32.sub(U32.add(s, len), 4),
      load(d, pg, m, s, len, b, id, n, x, y, o, tail, bounds, u, v, e, f, True{}, wrong)))))},
    same => G.prepend(d, pg, m, s, len, b, id, n, u, v, 4n+k, a, c,
      load(d, pg, m, s, len, b, id, n, x, y, o, tail, bounds, u, v, e, f, False{}, same), ok(same)))

def joined(+k: Nat, +x: U32) -> {Z.incn(Nat.add(k, 4n), x) == Z.incn(4n, Z.incn(k, x)) : U32}:
  match k:
    case 0n: {==}
    case 1n++j: joined(j, U32.inc(x))


def add(+k: Nat, +x: U32) ->
  {U32.add(x, U32.from_nat(Nat.add(k, 4n))) == U32.add(U32.add(x, U32.from_nat(k)), 4) : U32}:
  %Equal.sym(U32, U32.add(x, U32.from_nat(Nat.add(k, 4n))), Z.incn(Nat.add(k, 4n), x), C.addr(Nat.add(k, 4n), x)) :
    {_ == U32.add(U32.add(x, U32.from_nat(k)), 4) : U32}
  %Equal.sym(U32, U32.add(x, U32.from_nat(k)), Z.incn(k, x), C.addr(k, x)) :
    {Z.incn(Nat.add(k, 4n), x) == U32.add(_, 4) : U32}
  %Equal.sym(U32, U32.add(Z.incn(k, x), 4), Z.incn(4n, Z.incn(k, x)), C.addr(4n, Z.incn(k, x))) :
    {Z.incn(Nat.add(k, 4n), x) == _ : U32}
  joined(k, x)


def extend(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +x: U32, +y: U32,
  +o: Nat, +k: Nat, +st: S.MStep, w: C.word(m, U32.add(x, U32.from_nat(o)), U32.add(y, U32.from_nat(o))),
  tail: G.result(d, pg, m, s, len, b, id, n, U32.add(x, U32.from_nat(Nat.add(o, 4n))), U32.add(y, U32.from_nat(Nat.add(o, 4n))), 4n+k, st)) ->
  G.result(d, pg, m, s, len, b, id, n, U32.add(x, U32.from_nat(o)), U32.add(y, U32.from_nat(o)), 8n+k, st):
  +u = U32.add(x, U32.from_nat(o))
  +v = U32.add(y, U32.from_nat(o))
  G.step(d, pg, m, s, len, b, id, n, u, v, k, st, w,
    (%add(o, x) : G.result(d, pg, m, s, len, b, id, n, _, U32.add(v, 4), 4n+k, st)
     %add(o, y) : G.result(d, pg, m, s, len, b, id, n, U32.add(x, U32.from_nat(Nat.add(o, 4n))), _, 4n+k, st)
     tail))

def bounds(+pg: U32, +x: U32, +y: U32) -> Data:
  S.P2(bound(pg, x, y, 0), S.P2(bound(pg, x, y, 4), S.P2(bound(pg, x, y, 8), bound(pg, x, y, 12))))

def four(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +x: U32, +y: U32,
  +k: Nat, +more: Bool, h: {last(x, s, len) == more : Bool}, reads: bounds(pg, x, y),
  tail: @+w:C.word(m, U32.add(x, 12), U32.add(y, 12)) -> G.result(d, pg, m, s, len, b, id, n, U32.add(x, 12), U32.add(y, 12), 4n+k,
    go(more, d, pg, m, s, len, b, id, n, U32.add(x, 16), U32.add(y, 16)))) ->
  G.result(d, pg, m, s, len, b, id, n, x, y, 16n+k, start(d, pg, m, s, len, b, id, n, x, y)):
  (r0, (r4, (r8, r12))) = reads
  +a = T.skip(6n, words(d))
  +c = T.skip(12n, words(d))
  +e = T.skip(18n, words(d))
  +f = T.skip(24n, words(d))
  +st1 = state(d, pg, m, s, len, b, id, n, x, y, a)
  +st2 = state(d, pg, m, s, len, b, id, n, x, y, c)
  +st3 = state(d, pg, m, s, len, b, id, n, x, y, e)
  +st4 = state(d, pg, m, s, len, b, id, n, x, y, f)
  +out = go(more, d, pg, m, s, len, b, id, n, U32.add(x, 16), U32.add(y, 16))
  gate(d, pg, m, s, len, b, id, n, x, y, 0, a, r0, x, y, Y.U32.add_zero(x), Y.U32.add_zero(y), 12n+k,
    w0 => G.step(d, pg, m, s, len, b, id, n, x, y, 8n+k, st1, w0,
      gate(d, pg, m, s, len, b, id, n, x, y, 4, c, r4, U32.add(x, 4), U32.add(y, 4), {==}, {==}, 8n+k,
        w4 => extend(d, pg, m, s, len, b, id, n, x, y, 4n, 4n+k, st2, w4,
          gate(d, pg, m, s, len, b, id, n, x, y, 8, e, r8, U32.add(x, 8), U32.add(y, 8), {==}, {==}, 4n+k,
            w8 => extend(d, pg, m, s, len, b, id, n, x, y, 8n, k, st3, w8,
              gate(d, pg, m, s, len, b, id, n, x, y, 12, f, r12, U32.add(x, 12), U32.add(y, 12), {==}, {==}, k,
                w12 => G.prepend(d, pg, m, s, len, b, id, n, U32.add(x, 12), U32.add(y, 12), 4n+k, st4, out,
                  stop(d, pg, m, s, len, b, id, n, x, y, more, h), tail(w12)))))))))


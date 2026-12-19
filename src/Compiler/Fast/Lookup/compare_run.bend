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
import ./dispatch.bend as Y0
import ../Hash/tiny.bend as Tiny
import ../Hash/scalar.bend as Scalar

def test(+d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, +len: U32, b: U32, id: U32, n: U32, p: U32, q: U32, t: U32, size: U32) -> S.MStep:
  Q.Cfg(T.skip(2n, U.check(d)), U.inner(d), 1n, [size], [s, len, 0, b, id, n, p, q, U32.add(s, len), t], [], T.mem(pg, m))

def large(+d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, +len: U32, b: U32, id: U32, n: U32, a: U32, t: U32) -> S.MStep:
  Q.Cfg(T.skip(4n, U.wide(d)), U.nested(d), 1n, [], [s, len, 0, b, id, n, a, s, U32.add(s, len), t], [], T.mem(pg, m))

def choose(small: Bool, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +a: U32, +t: U32) -> S.MStep:
  match small:
    case True{}: Tiny.tiny(d, pg, m, s, len, b, id, n, a, t)
    case False{}: large(d, pg, m, s, len, b, id, n, a, t)

def branch(+small: Bool, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +a: U32, +t: U32) ->
  {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(small)), 0, T.skip(4n, U.wide(d)), U.nested(d), 1n, [],
    [s, len, 0, b, id, n, a, s, U32.add(s, len), t], T.mem(pg, m)), []) ==
    choose(small, d, pg, m, s, len, b, id, n, a, t) : S.MStep}:
  match small:
    case True{}: {==}
    case False{}: {==}

def same(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +p: U32, +q: U32, +t: U32, +size: U32, +a: U32, +small: Bool,
  fit: {W.Wasm.inside(pg, id, N.col(d, 2), 4) == True{} : Bool}, h: {P.load(m, U32.add(id, N.col(d, 2))) == a : U32},
  eq: {U32.is_ne(size, len) == False{} : Bool}, flag: {U32.is_lt(len, 4) == small : Bool}) ->
  G.reaches(test(d, pg, m, s, len, b, id, n, p, q, t, size), choose(small, d, pg, m, s, len, b, id, n, a, t)):
  +end = U32.add(s, len)
  +loc : List<&2, U32> = [s, len, 0, b, id, n, p, q, end, t]
  +w = T.mem(pg, m)
  +r = T.skip(7n, U.check(d))
  +o = N.col(d, 2)
  +i = U.inner(d)
  +g = U.nested(d)
  +f = choose(small, d, pg, m, s, len, b, id, n, a, t)
  (13n, (%Equal.sym(Bool, U32.is_ne(size, len), False{}, eq) :
    {U.run(10n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, T.skip(5n, U.check(d)), i,
      1n, [], loc, w), [])) == f : S.MStep}
    %Equal.sym(S.MStep, U.run(1n, Q.Cfg(P.read_code(o, r), i, 1n, [id], loc, [], w)),
      Q.Cfg(r, i, 1n, [a], loc, [], w), U.read(pg, m, id, o, r, i, [], loc, a, fit, h)) :
      {U.run(8n, _) == f : S.MStep}
    %Equal.sym(Bool, U32.is_lt(len, 4), small, flag) :
      {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, T.skip(4n, U.wide(d)), g, 1n, [],
        [s, len, 0, b, id, n, a, s, end, t], w), []) == f : S.MStep}
    branch(small, d, pg, m, s, len, b, id, n, a, t)))

def scalar(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +a: U32, +t: U32,
  h: {U32.is_le(len, 16) == True{} : Bool}) ->
  G.reaches(large(d, pg, m, s, len, b, id, n, a, t), G.scalar(d, pg, m, s, len, b, id, n, s, a)):
  +ls : List<&2, W.Wasm.Label> = W.Wasm.Label{0n, None{}, T.skip(9n, U.wide(d)), 0n} <> U.nested(d)
  (9n, (%Equal.sym(Bool, U32.is_le(len, 16), True{}, h) :
    {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, T.skip(4n, T.body(T.skip(8n, U.wide(d)))), ls,
      1n, [], X.locals(s, len, b, id, n, s, a), T.mem(pg, m)), []) == G.scalar(d, pg, m, s, len, b, id, n, s, a) : S.MStep}
    {==}))

def vector(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +a: U32, +t: U32,
  h: {U32.is_le(len, 16) == False{} : Bool}) ->
  G.reaches(large(d, pg, m, s, len, b, id, n, a, t), X.start(d, pg, m, s, len, b, id, n, s, a)):
  +ls : List<&2, W.Wasm.Label> = W.Wasm.Label{0n, None{}, T.skip(9n, U.wide(d)), 0n} <> U.nested(d)
  (10n, (%Equal.sym(Bool, U32.is_le(len, 16), False{}, h) :
    {U.run(1n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, T.skip(4n, T.body(T.skip(8n, U.wide(d)))), ls,
      1n, [], X.locals(s, len, b, id, n, s, a), T.mem(pg, m)), [])) == X.start(d, pg, m, s, len, b, id, n, s, a) : S.MStep}
    {==}))


def layout(+pg: U32, +s: U32, +len: U32, +a: U32, +k: Nat) -> Data:
  Either<&2, &2, S.P2({U32.is_lt(len, 4) == True{} : Bool}, Tiny.layout(pg, s, len, a, k)),
    S.P2({U32.is_lt(len, 4) == False{} : Bool},
      Either<&2, &2,
        S.P2({U32.is_le(len, 16) == True{} : Bool},
          S.EX(j => S.P2({4n+j == k : Nat}, Scalar.layout(pg, s, len, s, a, j)))),
        S.P2({U32.is_le(len, 16) == False{} : Bool},
          S.EX(g => S.EX(j => S.P2({16n+Y0.remaining(g, j) == k : Nat}, Y0.layout(g, j, pg, s, len, s, a)))))>)>

def after(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +a: U32, +t: U32,
  +k: Nat, h: Either<&2, &2,
        S.P2({U32.is_le(len, 16) == True{} : Bool},
          S.EX(j => S.P2({4n+j == k : Nat}, Scalar.layout(pg, s, len, s, a, j)))),
        S.P2({U32.is_le(len, 16) == False{} : Bool},
          S.EX(g => S.EX(j => S.P2({16n+Y0.remaining(g, j) == k : Nat}, Y0.layout(g, j, pg, s, len, s, a)))))>) ->
  G.result(d, pg, m, s, len, b, id, n, s, a, k, large(d, pg, m, s, len, b, id, n, a, t)):
  match h:
    case Inl{pair}:
      (yes, (+j, (eq, pred))) = pair
      +i = large(d, pg, m, s, len, b, id, n, a, t)
      %eq : G.result(d, pg, m, s, len, b, id, n, s, a, _, i)
      G.prepend(d, pg, m, s, len, b, id, n, s, a, 4n+j, i, G.scalar(d, pg, m, s, len, b, id, n, s, a),
        scalar(d, pg, m, s, len, b, id, n, a, t, yes), Scalar.run(d, pg, m, s, len, b, id, n, s, a, j, pred))
    case Inr{pair}:
      (no, (+g, (+j, (eq, pred)))) = pair
      +i = large(d, pg, m, s, len, b, id, n, a, t)
      %eq : G.result(d, pg, m, s, len, b, id, n, s, a, _, i)
      G.prepend(d, pg, m, s, len, b, id, n, s, a, 16n+Y0.remaining(g, j), i, X.start(d, pg, m, s, len, b, id, n, s, a),
        vector(d, pg, m, s, len, b, id, n, a, t, no), Y0.groups(g, j, d, pg, m, s, len, b, id, n, s, a, pred))

def run(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32,
  +p: U32, +q: U32, +t: U32, +size: U32, +a: U32, +k: Nat,
  fit: {W.Wasm.inside(pg, id, N.col(d, 2), 4) == True{} : Bool}, h: {P.load(m, U32.add(id, N.col(d, 2))) == a : U32},
  eq: {U32.is_ne(size, len) == False{} : Bool}, shape: layout(pg, s, len, a, k)) ->
  G.result(d, pg, m, s, len, b, id, n, s, a, k, test(d, pg, m, s, len, b, id, n, p, q, t, size)):
  match shape:
    case Inl{v}:
      (small, r) = v
      G.prepend(d, pg, m, s, len, b, id, n, s, a, k, test(d, pg, m, s, len, b, id, n, p, q, t, size),
        Tiny.tiny(d, pg, m, s, len, b, id, n, a, t),
        same(d, pg, m, s, len, b, id, n, p, q, t, size, a, True{}, fit, h, eq, small),
        Tiny.run(d, pg, m, s, len, b, id, n, a, t, k, r))
    case Inr{v}:
      (big, r) = v
      G.prepend(d, pg, m, s, len, b, id, n, s, a, k, test(d, pg, m, s, len, b, id, n, p, q, t, size),
        large(d, pg, m, s, len, b, id, n, a, t),
        same(d, pg, m, s, len, b, id, n, p, q, t, size, a, False{}, fit, h, eq, big),
        after(d, pg, m, s, len, b, id, n, a, t, k, r))


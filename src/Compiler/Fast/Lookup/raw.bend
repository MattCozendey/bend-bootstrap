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

# Native sampled lookup for one-word identifiers (including main).
# The instruction slices below are taken directly from the generated body.
def run(n: Nat, st: S.MStep) -> S.MStep:
  S.msteps(n, [], [], st)

def main(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(N.find(d))

def short(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(4n, main(d)))

def two(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(1n, short(d)))

def each(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.body(T.skip(27n, main(d))))

def outer() -> List<&2, W.Wasm.Label>:
  [W.Wasm.Label{1n, None{}, [], 0n}]

def prefix(+d: U32) -> List<&2, W.Wasm.Label>:
  [W.Wasm.Label{0n, None{}, T.skip(2n, short(d)), 0n},
    W.Wasm.Label{0n, None{}, T.skip(5n, main(d)), 0n},
    W.Wasm.Label{1n, None{}, [], 0n}]

def labels(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, Some{each(d)}, [], 0n} <> W.Wasm.Label{0n, None{}, T.skip(28n, main(d)), 0n} <> outer()

def mix(+v: U32, d: U32) -> U32:
  +a = U32.add(U32.add(U32.add(v, U32.shln(v, 5n)), v), 4)
  +b = U32.add(a, U32.shrn(a, 11n))
  U32.and(U32.shln(U32.add(b, U32.shrn(b, 13n)), 2n), U32.sub(d, 4))

def enter(d: U32, pg: U32, m: W.Wasm.Bytes, s: U32) -> S.MStep:
  Q.Cfg(N.find(d), [], 1n, [], [s, 4, 0, 0, 0, 0, 0, 0, 0, 0], [], T.mem(pg, m))

def loop(+d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, b: U32, id: U32) -> S.MStep:
  Q.Cfg(each(d), labels(d), 1n, [], [s, 4, 0, b, id, 32, 0, 0, U32.add(s, 4), 0], [], T.mem(pg, m))

def read(+pg: U32, +m: W.Wasm.Bytes, +a: U32, +o: U32, +xs: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>,
  +st: List<&2, U32>, +loc: List<&2, U32>, +x: U32, fit: {W.Wasm.inside(pg, a, o, 4) == True{} : Bool},
  eq: {P.load(m, U32.add(a, o)) == x : U32}) ->
  {run(1n, Q.Cfg(P.read_code(o, xs), ls, 1n, a <> st, loc, [], T.mem(pg, m))) ==
    Q.Cfg(xs, ls, 1n, x <> st, loc, [], T.mem(pg, m)) : S.MStep}:
  %eq : {run(1n, Q.Cfg(P.read_code(o, xs), ls, 1n, a <> st, loc, [], T.mem(pg, m))) ==
    Q.Cfg(xs, ls, 1n, _ <> st, loc, [], T.mem(pg, m)) : S.MStep}
  A.native_read([], [], o, a, xs, ls, 1n, st, loc, [], pg, pg, [], m, fit)

def hash(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +v: U32, +b: U32, +id: U32,
  +fit: {W.Wasm.inside(pg, s, 0, 4) == True{} : Bool}, +word: {P.load(m, U32.add(s, 0)) == v : U32},
  bucket: {mix(v, d) == b : U32}, ok: {W.Wasm.inside(pg, b, 0, 4) == True{} : Bool},
  hd: {P.load(m, U32.add(b, 0)) == id : U32}) ->
  {run(54n, enter(d, pg, m, s)) == loop(d, pg, m, s, b, id) : S.MStep}:
  +end = U32.add(s, 4)
  +a = U32.add(v, U32.shln(v, 5n))
  +r = T.skip(6n, two(d))
  +t = T.skip(15n, two(d))
  +u = T.skip(24n, main(d))
  +l = prefix(d)
  +x : List<&2, U32> = [s, 4, 0, 0, 0, 0, 0, 0, end, 0]
  +y : List<&2, U32> = [s, 4, 0, v, 0, 0, 0, 0, end, 0]
  +z : List<&2, U32> = [s, 4, 0, b, 0, 0, 0, 0, end, 0]
  +w = T.mem(pg, m)
  +f = loop(d, pg, m, s, b, id)
  %Equal.sym(S.MStep, run(1n, Q.Cfg(P.read_code(0, r), l, 1n, [s], x, [], w)),
    Q.Cfg(r, l, 1n, [v], x, [], w), read(pg, m, s, 0, r, l, [], x, v, fit, word)) :
    {run(36n, _) == f : S.MStep}
  %Equal.sym(U32, U32.sub(end, 4), s, Y.U32.add_sub(s, 4)) :
    {run(28n, Q.Cfg(P.read_code(0, t), l, 1n, [_, a], y, [], w)) == f : S.MStep}
  %Equal.sym(S.MStep, run(1n, Q.Cfg(P.read_code(0, t), l, 1n, [s, a], y, [], w)),
    Q.Cfg(t, l, 1n, [v, a], y, [], w), read(pg, m, s, 0, t, l, [a], y, v, fit, word)) :
    {run(27n, _) == f : S.MStep}
  %Equal.sym(U32, mix(v, d), b, bucket) :
    {run(7n, Q.Cfg(T.skip(22n, main(d)), outer(), 1n, [_], [s, 4, 0,
      U32.add(U32.add(U32.add(a, v), 4), U32.shrn(U32.add(U32.add(a, v), 4), 11n)), 0, 0, 0, 0, end, 0], [], w)) == f : S.MStep}
  %Equal.sym(S.MStep, run(1n, Q.Cfg(P.read_code(0, u), outer(), 1n, [b], z, [], w)),
    Q.Cfg(u, outer(), 1n, [id], z, [], w), read(pg, m, b, 0, u, outer(), [], z, id, ok, hd)) :
    {run(5n, _) == f : S.MStep}
  {==}

def ge(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {Cmp.is_ge(c) == True{} : Bool}:
  match c:
    case LT{}: h
    case EQ{}: {==}
    case GT{}: {==}

def sub(+s: U32) -> {U32.sub(s, s) == 0 : U32}:
  %Z.zero.add(s) : {U32.sub(_, s) == 0 : U32}
  Y.U32.add_sub(0, s)

def inner(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, None{}, T.skip(4n, each(d)), 0n} <> labels(d)

def check(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(3n, each(d)))

def wide(d: U32) -> List<&2, W.Wasm.Instr>:
  T.body(T.skip(10n, check(d)))

def nested(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, None{}, T.skip(11n, check(d)), 0n} <> inner(d)

def scan(+d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, b: U32, id: U32, n: U32, p: U32, q: U32, t: U32) -> S.MStep:
  Q.Cfg(each(d), labels(d), 1n, [], [s, 4, 0, b, id, n, p, q, U32.add(s, 4), t], [], T.mem(pg, m))

def test(+d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, b: U32, id: U32, n: U32, p: U32, q: U32, t: U32, len: U32) -> S.MStep:
  Q.Cfg(T.skip(2n, check(d)), inner(d), 1n, [len], [s, 4, 0, b, id, n, p, q, U32.add(s, 4), t], [], T.mem(pg, m))

def size(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +b: U32, +id: U32, +n: U32, +p: U32, +q: U32, +t: U32,
  +len: U32, nz: {U32.is_zero(id) == False{} : Bool}, fit: {W.Wasm.inside(pg, id, N.col(d, 3), 4) == True{} : Bool},
  h: {P.load(m, U32.add(id, N.col(d, 3))) == len : U32}) ->
  {run(6n, scan(d, pg, m, s, b, id, n, p, q, t)) == test(d, pg, m, s, b, id, n, p, q, t, len) : S.MStep}:
  +loc : List<&2, U32> = [s, 4, 0, b, id, n, p, q, U32.add(s, 4), t]
  %Equal.sym(Bool, U32.is_zero(id), False{}, nz) :
    {run(3n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 1, T.skip(3n, each(d)), labels(d), 1n,
      [], loc, T.mem(pg, m)), [])) == test(d, pg, m, s, b, id, n, p, q, t, len) : S.MStep}
  read(pg, m, id, N.col(d, 3), T.skip(2n, check(d)), inner(d), [], loc, len, fit, h)

def words(+d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, b: U32, id: U32, n: U32, a: U32, x: U32, y: U32) -> S.MStep:
  Q.Cfg(T.skip(18n, wide(d)), nested(d), 1n, [y, x], [s, 4, 0, b, id, n, a, s, U32.add(s, 4), s], [], T.mem(pg, m))

def pair(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +b: U32, +id: U32, +n: U32, +p: U32, +q: U32, +t: U32,
  +a: U32, +x: U32, +y: U32,
  fit: {W.Wasm.inside(pg, id, N.col(d, 2), 4) == True{} : Bool}, h: {P.load(m, U32.add(id, N.col(d, 2))) == a : U32},
  left: {W.Wasm.inside(pg, s, 0, 4) == True{} : Bool}, right: {W.Wasm.inside(pg, a, 0, 4) == True{} : Bool},
  sx: {P.load(m, U32.add(s, 0)) == x : U32}, ay: {P.load(m, U32.add(a, 0)) == y : U32}) ->
  {run(35n, test(d, pg, m, s, b, id, n, p, q, t, 4)) == words(d, pg, m, s, b, id, n, a, x, y) : S.MStep}:
  +end = U32.add(s, 4)
  +loc : List<&2, U32> = [s, 4, 0, b, id, n, p, q, end, t]
  +loc2 : List<&2, U32> = [s, 4, 0, b, id, n, a, s, end, s]
  +w = T.mem(pg, m)
  +r = T.skip(7n, check(d))
  +o = N.col(d, 2)
  +i = inner(d)
  +g = nested(d)
  +f = words(d, pg, m, s, b, id, n, a, x, y)
  %Equal.sym(S.MStep, run(1n, Q.Cfg(P.read_code(o, r), i, 1n, [id], loc, [], w)),
    Q.Cfg(r, i, 1n, [a], loc, [], w), read(pg, m, id, o, r, i, [], loc, a, fit, h)) :
    {run(30n, _) == f : S.MStep}
  %Equal.sym(U32, U32.sub(end, 4), s, Y.U32.add_sub(s, 4)) :
    {run(19n, Q.Cfg(T.skip(7n, wide(d)), g, 1n, [_], [s, 4, 0, b, id, n, a, s, end, t], [], w)) == f : S.MStep}
  +ls : List<&2, W.Wasm.Label> = W.Wasm.Label{0n, None{}, T.skip(10n, wide(d)), 0n} <> g
  %Equal.sym(Bool, U32.is_ge(s, s), True{}, ge(U32.cmp(s, s), Y.U32.is_eq.refl(s))) :
    {run(8n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, T.skip(4n, T.body(T.skip(9n, wide(d)))), ls, 1n,
      [], loc2, w), [])) == f : S.MStep}
  +u = T.skip(12n, wide(d))
  %Equal.sym(S.MStep, run(1n, Q.Cfg(P.read_code(0, u), g, 1n, [s], loc2, [], w)),
    Q.Cfg(u, g, 1n, [x], loc2, [], w), read(pg, m, s, 0, u, g, [], loc2, x, left, sx)) :
    {run(6n, _) == f : S.MStep}
  %Equal.sym(U32, U32.sub(s, s), 0, sub(s)) :
    {run(2n, Q.Cfg(T.skip(16n, wide(d)), g, 1n, [_, a, x], loc2, [], w)) == f : S.MStep}
  %Equal.sym(U32, U32.add(a, 0), a, Y.U32.add_zero(a)) :
    {run(1n, Q.Cfg(T.skip(17n, wide(d)), g, 1n, [_, x], loc2, [], w)) == f : S.MStep}
  read(pg, m, a, 0, T.skip(18n, wide(d)), g, [x], loc2, y, right, ay)

def yes(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +b: U32, +id: U32, +n: U32,
  +a: U32, +x: U32, +y: U32, eq: {U32.is_ne(x, y) == False{} : Bool}) ->
  {run(5n, words(d, pg, m, s, b, id, n, a, x, y)) == T.done(pg, id, m) : S.MStep}:
  %Equal.sym(Bool, U32.is_ne(x, y), False{}, eq) :
    {run(3n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 1, T.skip(20n, wide(d)), nested(d), 1n,
      [], [s, 4, 0, b, id, n, a, s, U32.add(s, 4), s], T.mem(pg, m)), [])) == T.done(pg, id, m) : S.MStep}
  {==}


def reject(+d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, b: U32, id: U32, n: U32, p: U32, q: U32, t: U32) -> S.MStep:
  Q.Cfg(T.skip(4n, each(d)), labels(d), 1n, [], [s, 4, 0, b, id, n, p, q, U32.add(s, 4), t], [], T.mem(pg, m))

def bad_length(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +b: U32, +id: U32, +n: U32, +p: U32, +q: U32, +t: U32,
  +len: U32, h: {U32.is_ne(len, 4) == True{} : Bool}) ->
  {run(3n, test(d, pg, m, s, b, id, n, p, q, t, len)) == reject(d, pg, m, s, b, id, n, p, q, t) : S.MStep}:
  %Equal.sym(Bool, U32.is_ne(len, 4), True{}, h) :
    {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, T.skip(5n, check(d)), inner(d), 1n,
      [], [s, 4, 0, b, id, n, p, q, U32.add(s, 4), t], T.mem(pg, m)), []) == reject(d, pg, m, s, b, id, n, p, q, t) : S.MStep}
  {==}

def bad_word(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +b: U32, +id: U32, +n: U32,
  +a: U32, +x: U32, +y: U32, ne: {U32.is_ne(x, y) == True{} : Bool}) ->
  {run(2n, words(d, pg, m, s, b, id, n, a, x, y)) == reject(d, pg, m, s, b, id, n, a, s, s) : S.MStep}:
  %Equal.sym(Bool, U32.is_ne(x, y), True{}, ne) :
    {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 1, T.skip(20n, wide(d)), nested(d), 1n,
      [], [s, 4, 0, b, id, n, a, s, U32.add(s, 4), s], T.mem(pg, m)), []) == reject(d, pg, m, s, b, id, n, a, s, s) : S.MStep}
  {==}

def dec(+k: Nat) -> {U32.sub(U32.from_nat(1n+k), 1) == U32.from_nat(k) : U32}:
  +n = U32.from_nat(k)
  %Z.add.from(1n, k) : {U32.sub(_, 1) == n : U32}
  %U32.add_comm(n, 1) : {U32.sub(_, 1) == n : U32}
  Y.U32.add_sub(n, 1)

def advance(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +b: U32, +id: U32, +k: Nat, +p: U32, +q: U32, +t: U32,
  +link: U32, fit: {W.Wasm.inside(pg, id, N.col(d, 1), 4) == True{} : Bool},
  h: {P.load(m, U32.add(id, N.col(d, 1))) == link : U32}, lo: J.Le(1n, k), hi: J.Le(k, 32n)) ->
  {run(8n, reject(d, pg, m, s, b, id, U32.from_nat(1n+k), p, q, t)) ==
   scan(d, pg, m, s, b, link, U32.from_nat(k), p, q, t) : S.MStep}:
  +n = U32.from_nat(1n+k)
  +u = U32.from_nat(k)
  +loc : List<&2, U32> = [s, 4, 0, b, id, n, p, q, U32.add(s, 4), t]
  +r = T.skip(6n, each(d))
  +o = N.col(d, 1)
  +i = labels(d)
  +w = T.mem(pg, m)
  +f = scan(d, pg, m, s, b, link, u, p, q, t)
  %Equal.sym(S.MStep, run(1n, Q.Cfg(P.read_code(o, r), i, 1n, [id], loc, [], w)),
    Q.Cfg(r, i, 1n, [link], loc, [], w), read(pg, m, id, o, r, i, [], loc, link, fit, h)) :
    {run(6n, _) == f : S.MStep}
  %Equal.sym(U32, U32.sub(n, 1), u, dec(k)) :
    {run(2n, Q.Cfg(T.skip(10n, each(d)), i, 1n, [_], [s, 4, 0, b, link, n, p, q, U32.add(s, 4), t], [], w)) == f : S.MStep}
  %Equal.sym(Bool, U32.is_zero(u), False{}, Z.nz.to(u, (%Equal.sym(Nat, U32.to_nat(u), k, M.tofrom(k, 32, hi)) : J.Le(1n, _); lo))) :
    {S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(12n, each(d)), i, 1n,
      [], [s, 4, 0, b, link, u, p, q, U32.add(s, 4), t], w), []) == f : S.MStep}
  {==}

def miss(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +b: U32, +n: U32, +p: U32, +q: U32, +t: U32) ->
  {run(9n, scan(d, pg, m, s, b, 0, n, p, q, t)) == T.done(pg, 0, m) : S.MStep}:
  {==}


def load_zero(+m: W.Wasm.Bytes, +a: U32) -> {P.load(m, U32.add(a, 0)) == P.load(m, a) : U32}:
  Equal.cong(U32, U32, p => P.load(m, p), U32.add(a, 0), a, Y.U32.add_zero(a))

def sealed(im: R.Epoch, a: U32) -> Data:
  J.Le(4n+U32.to_nat(a), U32.to_nat(L.scratch(im)))

def leading(xs: List<&2, Word(8n)>) -> Word(8n):
  match xs:
    case Nil{}: Word.zero(8n)
    case Con{x, _}: x

def octet(+j: Nat, +v: W.Wasm.Bytes, +m: W.Wasm.Bytes, +a: U32,
  e: {Q.RB(4n, v, a) == Q.RB(4n, m, a) : List<&2, Word(8n)>}, +h: J.Le(1n+j, 4n)) ->
  {Y.R8(v, U32.add(a, U32.from_nat(j))) == Y.R8(m, U32.add(a, U32.from_nat(j))) : Word(8n)}:
  %Equal.sym(U32, U32.add(a, U32.from_nat(j)), Z.incn(j, a), C.addr(j, a)) :
    {Y.R8(v, _) == Y.R8(m, U32.add(a, U32.from_nat(j))) : Word(8n)}
  %Equal.sym(U32, U32.add(a, U32.from_nat(j)), Z.incn(j, a), C.addr(j, a)) :
    {Y.R8(v, Z.incn(j, a)) == Y.R8(m, _) : Word(8n)}
  +x = Y.R8(v, Z.incn(j, a))
  +y = Y.R8(m, Z.incn(j, a))
  V.some.inj(Word(8n), x, y,
    (%Q.RB.get(4n, v, a, j, h) : {_ == Some{y} : Maybe<&2, Word(8n)>}
     %Q.RB.get(4n, m, a, j, h) : {List.get(&2, Word(8n), Q.RB(4n, v, a), j) == _ : Maybe<&2, Word(8n)>}
     Equal.cong(List<&2, Word(8n)>, Maybe<&2, Word(8n)>, xs => List.get(&2, Word(8n), xs, j), Q.RB(4n, v, a), Q.RB(4n, m, a), e)))

def intact(+im: R.Epoch, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(im, key, w), +a: U32, +safe: sealed(im, a)) ->
  {P.load(L.temp(im, key), a) == P.load(R.bytes(im), a) : U32}:
  +m = R.bytes(im)
  +v = L.temp(im, key)
  +e = C.intact(4n, m, a, key, L.scratch(im), w, hw, safe, fit)
  %Equal.sym(U32, P.load(v, a), Y.V32(v, a), AP.value(v, a)) : {_ == P.load(m, a) : U32}
  %Equal.sym(U32, P.load(m, a), Y.V32(m, a), AP.value(m, a)) : {Y.V32(v, a) == _ : U32}
  Y.V4.cong(Y.R8(v, a), Y.R8(v, U32.add(a, 1)), Y.R8(v, U32.add(a, 2)), Y.R8(v, U32.add(a, 3)),
    Y.R8(m, a), Y.R8(m, U32.add(a, 1)), Y.R8(m, U32.add(a, 2)), Y.R8(m, U32.add(a, 3)),
    Equal.cong(List<&2, Word(8n)>, Word(8n), xs => leading(xs), Q.RB(4n, v, a), Q.RB(4n, m, a), e),
    octet(1n, v, m, a, e, Unit{}), octet(2n, v, m, a, e, Unit{}), octet(3n, v, m, a, e, Unit{}))

def area(+im: R.Epoch, pg: U32, +id: U32, col: U32) -> Data:
  +o = N.col(R.stride(im), col)
  S.P2({W.Wasm.inside(pg, id, o, 4) == True{} : Bool}, sealed(im, U32.add(id, o)))

# At most 31 links and a null terminator. Every inspected word precedes
# scratch and is readable. The spelling span is needed only at equal size.
def separate(+im: R.Epoch, pg: U32, +id: U32) -> Data:
  Either<&2, &2, {U32.is_ne(R.cell(im, 3, id), 4) == True{} : Bool}, S.P2(sealed(im, R.cell(im, 2, id)),
    {W.Wasm.inside(pg, R.cell(im, 2, id), 0, 4) == True{} : Bool})>

def chain(n: Nat, +im: R.Epoch, +pg: U32, +id: U32) -> Data:
  match n:
    case 0n: Empty
    case 1n+k:
      Either<&2, &2, {id == 0 : U32}, S.P2({U32.is_zero(id) == False{} : Bool},
        S.P2({U32.is_eq(id, 4294967295) == False{} : Bool}, S.P2(area(im, pg, id, 1),
          S.P2(area(im, pg, id, 2), S.P2(area(im, pg, id, 3),
          S.P2(separate(im, pg, id),
          chain(k, im, pg, R.cell(im, 1, id))))))))>

def work(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: 51n+work(k)

def result(+n: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +id: U32, start: S.MStep) -> Data:
  Sigma<&2, &2, U32, out => S.P2({U32.is_eq(out, 4294967295) == False{} : Bool},
    S.P2(L.path(n, im, key, id, out),
      {run(work(n), start) == T.done(pg, out, L.temp(im, key)) : S.MStep}))>

def pad(+n: Nat, +extra: Nat, +start: S.MStep, +pg: U32, +id: U32, +m: W.Wasm.Bytes,
  h: {run(n, start) == T.done(pg, id, m) : S.MStep}) ->
  {run(Nat.add(extra, n), start) == T.done(pg, id, m) : S.MStep}:
  %Z.add.comm(n, extra) : {run(_, start) == T.done(pg, id, m) : S.MStep}
  S.steps.then(n, extra, [], [], start, T.done(pg, id, m), T.done(pg, id, m), h, S.steps.done(extra, [], [], [id], T.mem(pg, m)))

def positive(+n: Nat, +im: R.Epoch, +pg: U32, +id: U32, h: chain(n, im, pg, id)) -> J.Le(1n, n):
  match n:
    case 0n: h
    case 1n+k: J.le_zero(k)

def retry(+k: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +id: U32, +start: S.MStep,
  +next: S.MStep, nz: {U32.is_zero(id) == False{} : Bool}, no: L.skip(im, key, id),
  h: {run(51n, start) == next : S.MStep}, tail: result(k, im, key, pg, R.cell(im, 1, id), next)) ->
  result(1n+k, im, key, pg, id, start):
  (+out, (ok, (path, done))) = tail
  (out, (ok, (Inr{(nz, Inr{(no, path)})},
    S.steps.then(51n, work(k), [], [], start, next, T.done(pg, out, L.temp(im, key)), h, done))))

def diff(+k: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +id: U32, +start: S.MStep,
  +next: S.MStep, nz: {U32.is_zero(id) == False{} : Bool}, no: L.skip(im, key, id),
  h: {run(17n, start) == next : S.MStep}, tail: result(k, im, key, pg, R.cell(im, 1, id), next)) ->
  result(1n+k, im, key, pg, id, start):
  (+out, (ok, (path, done))) = tail
  +m = L.temp(im, key)
  (out, (ok, (Inr{(nz, Inr{(no, path)})},
    S.steps.then(17n, 34n+work(k), [], [], start, next, T.done(pg, out, m), h,
      pad(work(k), 34n, next, pg, out, m, done)))))

def word_length(+im: R.Epoch, +key: List<&2, Word(8n)>, +id: U32,
  +len: {List.length(&2, Word(8n), key) == 4n : Nat}) ->
  {L.length(im, key, id) == U32.is_ne(R.cell(im, 3, id), 4) : Bool}:
  Equal.cong(Nat, Bool, j => U32.is_ne(R.cell(im, 3, id), U32.from_nat(j)), List.length(&2, Word(8n), key), 4n, len)

def full(+im: R.Epoch, +key: List<&2, Word(8n)>, +id: U32,
  +len: {List.length(&2, Word(8n), key) == 4n : Nat}, h: sealed(im, R.cell(im, 2, id))) ->
  L.before(im, key, id):
  %Equal.sym(Nat, List.length(&2, Word(8n), key), 4n, len) :
    J.Le(Nat.add(_, U32.to_nat(R.cell(im, 2, id))), U32.to_nat(L.scratch(im)))
  h

def agree(+im: R.Epoch, +key: List<&2, Word(8n)>, +id: U32,
  +len: {List.length(&2, Word(8n), key) == 4n : Nat}, safe: sealed(im, R.cell(im, 2, id)),
  ok: {U32.is_ne(R.cell(im, 3, id), 4) == False{} : Bool}, h: C.word(L.temp(im, key), L.scratch(im), R.cell(im, 2, id))) ->
  L.hit(im, key, id):
  ((%Equal.sym(Bool, L.length(im, key, id), U32.is_ne(R.cell(im, 3, id), 4), word_length(im, key, id, len)) :
     {_ == False{} : Bool}; ok),
   (full(im, key, id, len, safe),
    (%Equal.sym(Nat, List.length(&2, Word(8n), key), 4n, len) :
       C.covered(_, L.temp(im, key), L.scratch(im), R.cell(im, 2, id)); h)))

def unequal(+im: R.Epoch, +key: List<&2, Word(8n)>, +id: U32,
  +len: {List.length(&2, Word(8n), key) == 4n : Nat}, safe: sealed(im, R.cell(im, 2, id)),
  bad: {U32.is_ne(P.load(L.temp(im, key), L.scratch(im)), P.load(L.temp(im, key), R.cell(im, 2, id))) == True{} : Bool}) ->
  L.skip(im, key, id):
  Inr{(full(im, key, id, len, safe), (0n, Inr{((%Equal.sym(Nat, List.length(&2, Word(8n), key), 4n, len) :
    J.Le(4n, _); Unit{}), bad)}))}

def span(+im: R.Epoch, +pg: U32, +id: U32, h: separate(im, pg, id),
  ok: {U32.is_ne(R.cell(im, 3, id), 4) == False{} : Bool}) ->
  S.P2(sealed(im, R.cell(im, 2, id)), {W.Wasm.inside(pg, R.cell(im, 2, id), 0, 4) == True{} : Bool}):
  match h:
    case Inl{bad}:
      Empty.absurd(S.P2(sealed(im, R.cell(im, 2, id)), {W.Wasm.inside(pg, R.cell(im, 2, id), 0, 4) == True{} : Bool}),
        J.true_ne_false((%bad : {_ == False{} : Bool}; ok)))
    case Inr{p}: p


def fst(-X: Data, -Y: Data, h: S.P2(X, Y)) -> X:
  (x, _) = h
  x

def snd(-X: Data, -Y: Data, h: S.P2(X, Y)) -> Y:
  (_, y) = h
  y

def follow(+n: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +b: U32,
  +id: U32, +p: U32, +q: U32, +t: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(im, key, w), +left: {W.Wasm.inside(pg, L.scratch(im), 0, 4) == True{} : Bool},
  +len: {List.length(&2, Word(8n), key) == 4n : Nat}, hi: J.Le(n, 32n), h: chain(n, im, pg, id)) ->
  result(n, im, key, pg, id, scan(R.stride(im), pg, L.temp(im, key), L.scratch(im), b, id, U32.from_nat(n), p, q, t)):
  match n:
    case 0n: Empty.absurd(result(0n, im, key, pg, id, scan(R.stride(im), pg, L.temp(im, key), L.scratch(im), b, id, 0, p, q, t)), h)
    case 1n++k:
      match h:
        case Inl{+zero}:
          +d = R.stride(im)
          +s = L.scratch(im)
          +m = L.temp(im, key)
          +r = U32.from_nat(1n+k)
          +start = scan(d, pg, m, s, b, id, r, p, q, t)
          (0, ({==}, (Inl{(zero, {==})},
           S.steps.then(9n, 42n+work(k), [], [], start, T.done(pg, 0, m), T.done(pg, 0, m),
             (%Equal.sym(U32, id, 0, zero) : {run(9n, scan(d, pg, m, s, b, _, r, p, q, t)) == T.done(pg, 0, m) : S.MStep}
              miss(d, pg, m, s, b, r, p, q, t)), {==}))))
        case Inr{live}:
          (+nz, (issued, ((+ok1, safe1), ((ok2, safe2), ((ok3, safe3), (names, rest)))))) = live
          +tail : chain(k, im, pg, R.cell(im, 1, id)) = rest
          +d = R.stride(im)
          +s = L.scratch(im)
          +m = L.temp(im, key)
          +r = U32.from_nat(1n+k)
          +start = scan(d, pg, m, s, b, id, r, p, q, t)
          +high = J.le_trans(k, 1n+k, 32n, J.le_succ(k, k, J.le_refl(k)), hi)
          +low = positive(k, im, pg, R.cell(im, 1, id), tail)
          +size0 = R.cell(im, 3, id)
          +a = R.cell(im, 2, id)
          +link = R.cell(im, 1, id)
          +read1 = intact(im, key, w, hw, fit, U32.add(id, N.col(d, 1)), safe1)
          +read3 = intact(im, key, w, hw, fit, U32.add(id, N.col(d, 3)), safe3)
          +begin = size(d, pg, m, s, b, id, r, p, q, t, size0, nz, ok3, read3)
          K.bool.case(U32.is_ne(size0, 4), result(1n+k, im, key, pg, id, start),
            bad =>
              +a1 = test(d, pg, m, s, b, id, r, p, q, t, size0)
              +a2 = reject(d, pg, m, s, b, id, r, p, q, t)
              +next = scan(d, pg, m, s, b, link, U32.from_nat(k), p, q, t)
              diff(k, im, key, pg, id, start, next, nz,
                Inl{(%Equal.sym(Bool, L.length(im, key, id), U32.is_ne(size0, 4), word_length(im, key, id, len)) :
                    {_ == True{} : Bool}; bad)},
                S.steps.then(6n, 11n, [], [], start, a1, next, begin,
                  S.steps.then(3n, 8n, [], [], a1, a2, next, bad_length(d, pg, m, s, b, id, r, p, q, t, size0, bad),
                    advance(d, pg, m, s, b, id, k, p, q, t, link, ok1, read1, low, high))),
                follow(k, im, key, pg, b, link, p, q, t, w, hw, fit, left, len, high, tail)),
            ok =>
              +fields = span(im, pg, id, names, ok)
              +safe = fst(sealed(im, a), {W.Wasm.inside(pg, a, 0, 4) == True{} : Bool}, fields)
              +right = snd(sealed(im, a), {W.Wasm.inside(pg, a, 0, 4) == True{} : Bool}, fields)
              +x = P.load(m, s)
              +y = P.load(m, a)
              +a1 = test(d, pg, m, s, b, id, r, p, q, t, 4)
              +a2 = words(d, pg, m, s, b, id, r, a, x, y)
              +read2 = intact(im, key, w, hw, fit, U32.add(id, N.col(d, 2)), safe2)
              +loaded = S.steps.then(6n, 35n, [], [], start, a1, a2,
                (%C.eq(size0, 4, ok) : {run(6n, start) == test(d, pg, m, s, b, id, r, p, q, t, _) : S.MStep}; begin),
                pair(d, pg, m, s, b, id, r, p, q, t, a, x, y, ok2, read2, left, right, load_zero(m, s), load_zero(m, a)))
              K.bool.case(U32.is_ne(x, y), result(1n+k, im, key, pg, id, start),
                wrong =>
                  +a3 = reject(d, pg, m, s, b, id, r, a, s, s)
                  +next = scan(d, pg, m, s, b, link, U32.from_nat(k), a, s, s)
                  retry(k, im, key, pg, id, start, next, nz, unequal(im, key, id, len, safe, wrong),
                    S.steps.then(41n, 10n, [], [], start, a2, next, loaded,
                      S.steps.then(2n, 8n, [], [], a2, a3, next, bad_word(d, pg, m, s, b, id, r, a, x, y, wrong),
                        advance(d, pg, m, s, b, id, k, a, s, s, link, ok1, read1, low, high))),
                    follow(k, im, key, pg, b, link, a, s, s, w, hw, fit, left, len, high, tail)),
                same =>
                  +f = T.done(pg, id, m)
                  (id, (issued, (Inr{(nz, Inl{({==}, agree(im, key, id, len, safe, ok, same))})},
                    S.steps.then(41n, 10n+work(k), [], [], start, a2, f, loaded,
                      S.steps.then(5n, 5n+work(k), [], [], a2, f, f, yes(d, pg, m, s, b, id, r, a, x, y, same), {==})))))))



def home(+im: R.Epoch, +key: List<&2, Word(8n)>) -> U32:
  mix(P.load(L.temp(im, key), L.scratch(im)), R.stride(im))

def directory(+im: R.Epoch, +key: List<&2, Word(8n)>) -> U32:
  P.load(R.bytes(im), U32.add(home(im, key), 0))

def directory_read(+im: R.Epoch, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(im, key, w), safe: sealed(im, U32.add(home(im, key), 0))) ->
  {P.load(L.temp(im, key), U32.add(home(im, key), 0)) == directory(im, key) : U32}:
  intact(im, key, w, hw, fit, U32.add(home(im, key), 0), safe)



def verdict(+im: R.Epoch, +key: List<&2, Word(8n)>) -> Data:
  S.P2({L.exact(32n, im, key, directory(im, key)) == Some{R.slot(im, key)} : Maybe<&2, U32>}, R.prepared(im, key))

def prepared(+im: R.Epoch, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: L.room(im, key, w), +id: U32, +mem: W.Wasm.Memory, +steps: Nat,
  call: {R.probe(im, key) == W.Wasm.Call.done{[id], mem, steps} : W.Wasm.Call},
  accepted: {U32.is_eq(id, 4294967295) == False{} : Bool},
  h: L.path(32n, im, key, directory(im, key), id)) -> verdict(im, key):
  +out = R.outcome(R.probe(im, key))
  +r = R.slot(im, key)
  +start = directory(im, key)
  +done : {out == Some{id} : Maybe<&2, U32>} =
    (%Equal.sym(W.Wasm.Call, R.probe(im, key), W.Wasm.Call.done{[id], mem, steps}, call) :
       {R.outcome(_) == Some{id} : Maybe<&2, U32>}
     %Equal.sym(Bool, U32.is_eq(id, 4294967295), False{}, accepted) :
       {R.accept(_, id) == Some{id} : Maybe<&2, U32>}
     {==})
  +same = Equal.cong(Maybe<&2, U32>, U32, answer => R.handle(answer), out, Some{id}, done)
  +to = Equal.sym(U32, r, id, same)
  L.finish({L.exact(32n, im, key, start) == Some{r} : Maybe<&2, U32>},
    {out == Some{r} : Maybe<&2, U32>}, R.identity(im, key),
    L.walk(32n, im, key, start, w, hw, fit, (%to : L.path(32n, im, key, start, _); h)),
    (%to : {out == Some{_} : Maybe<&2, U32>}; done))

def cost() -> Nat:
  54n+work(32n)

def call(+d: U32, +pg: U32, +s: U32, +fuel: Nat, +m: W.Wasm.Bytes, +id: U32) -> Data:
  S.EX(j => S.P2({W.Wasm.call(fuel, [], [], 1n, W.Wasm.Func{2, 7n, N.find(d)},
      [s, 4, 0], T.mem(pg, m)) == W.Wasm.Call.done{[id], T.mem(pg, m), j} : W.Wasm.Call}, J.Le(j, cost())))

def convert(+d: U32, +pg: U32, +s: U32, +fuel: Nat, +m: W.Wasm.Bytes, +arena: List<&2, B.Def>,
  +key: List<&2, Word(8n)>, +id: U32, +j: Nat, len: {List.length(&2, Word(8n), key) == 4n : Nat},
  done: {W.Wasm.call(fuel, [], [], 1n, W.Wasm.Func{2, 7n, N.find(d)}, [s, 4, 0], T.mem(pg, W.Wasm.write.bytes(key, s, m))) ==
    W.Wasm.Call.done{[id], T.mem(pg, W.Wasm.write.bytes(key, s, m)), j} : W.Wasm.Call}) ->
  {R.probe(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key) ==
    W.Wasm.Call.done{[id], T.mem(pg, W.Wasm.write.bytes(key, s, m)), j} : W.Wasm.Call}:
  +v = T.mem(pg, W.Wasm.write.bytes(key, s, m))
  %Equal.sym(Nat, List.length(&2, Word(8n), key), 4n, len) :
    {W.Wasm.call(fuel, [], [], 1n, W.Wasm.Func{2, 7n, N.find(d)}, [s, U32.from_nat(_), 0], v) ==
       W.Wasm.Call.done{[id], v, j} : W.Wasm.Call}
  done

def unpack(-P: Data, +c: W.Wasm.Call, +v: W.Wasm.Memory, +id: U32, +n: Nat,
  h: S.EX(j => S.P2({c == W.Wasm.Call.done{[id], v, j} : W.Wasm.Call}, J.Le(j, n))),
  g: @+j:Nat -> {c == W.Wasm.Call.done{[id], v, j} : W.Wasm.Call} -> P) -> P:
  (+j, (done, _)) = h
  g(j, done)

def conclude(+d: U32, +pg: U32, +s: U32, +fuel: Nat, +m: W.Wasm.Bytes, +arena: List<&2, B.Def>,
  +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: L.room(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key, w), +id: U32,
  len: {List.length(&2, Word(8n), key) == 4n : Nat},
  ok: {U32.is_eq(id, 4294967295) == False{} : Bool},
  trace: L.path(32n, R.Epoch{d, False{}, pg, s, fuel, m, arena}, key, directory(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), id),
  h: call(d, pg, s, fuel, W.Wasm.write.bytes(key, s, m), id)) ->
  verdict(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key):
  +v = T.mem(pg, W.Wasm.write.bytes(key, s, m))
  unpack(verdict(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), W.Wasm.call(fuel, [], [], 1n, W.Wasm.Func{2, 7n, N.find(d)}, [s, 4, 0], v),
    v, id, cost(), h, j => done => prepared(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key, w, hw, fit, id, v, j,
    convert(d, pg, s, fuel, m, arena, key, id, j, len, done), ok, trace))

def execute(+d: U32, +pg: U32, +s: U32, +fuel: Nat, +m: W.Wasm.Bytes, +arena: List<&2, B.Def>,
  +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key, w),
  +len: {List.length(&2, Word(8n), key) == 4n : Nat}, enough: J.Le(cost(), fuel),
  +left: {W.Wasm.inside(pg, s, 0, 4) == True{} : Bool},
  ok: {W.Wasm.inside(pg, home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), 0, 4) == True{} : Bool},
  safe: sealed(R.Epoch{d, False{}, pg, s, fuel, m, arena}, U32.add(home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), 0)),
  h: result(32n, R.Epoch{d, False{}, pg, s, fuel, m, arena}, key, pg, directory(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key),
    loop(d, pg, W.Wasm.write.bytes(key, s, m), s, home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key),
      directory(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key)))) ->
  verdict(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key):
  (+id, (accepted, (trace, run0))) = h
  +im : R.Epoch = R.Epoch{d, False{}, pg, s, fuel, m, arena}
  +v = L.temp(im, key)
  +b = home(im, key)
  +hd = directory(im, key)
  +first = hash(d, pg, v, s, P.load(v, s), b, hd, left, load_zero(v, s), {==}, ok,
    directory_read(im, key, w, hw, fit, safe))
  +run1 = S.steps.then(54n, work(32n), [], [], enter(d, pg, v, s), loop(d, pg, v, s, b, hd), T.done(pg, id, v), first, run0)
  conclude(d, pg, s, fuel, m, arena, key, w, hw, fit, id, len, accepted, trace,
    S.run.call(cost(), fuel, [], [], [W.Wasm.Frame{N.find(d), [], 1n, [], [s, 4, 0, 0, 0, 0, 0, 0, 0, 0]}],
      T.mem(pg, v), [id], T.mem(pg, v), run1, enough))

def start(+im: R.Epoch, +pg: U32, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(im, key, w), +len: {List.length(&2, Word(8n), key) == 4n : Nat},
  +left: {W.Wasm.inside(pg, L.scratch(im), 0, 4) == True{} : Bool},
  h: chain(32n, im, pg, directory(im, key)), +st: S.MStep,
  eq: {loop(R.stride(im), pg, L.temp(im, key), L.scratch(im), home(im, key), directory(im, key)) == st : S.MStep}) ->
  result(32n, im, key, pg, directory(im, key), st):
  %eq : result(32n, im, key, pg, directory(im, key), _)
  follow(32n, im, key, pg, home(im, key), directory(im, key), 0, 0, 0, w, hw, fit, left, len, Unit{}, h)

# No call, trace, candidate, comparison or search outcome is supplied.
def lookup(+d: U32, +pg: U32, +s: U32, +fuel: Nat, +m: W.Wasm.Bytes, +arena: List<&2, B.Def>,
  +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key, w),
  +len: {List.length(&2, Word(8n), key) == 4n : Nat}, enough: J.Le(cost(), fuel),
  +left: {W.Wasm.inside(pg, s, 0, 4) == True{} : Bool},
  ok: {W.Wasm.inside(pg, home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), 0, 4) == True{} : Bool},
  safe: sealed(R.Epoch{d, False{}, pg, s, fuel, m, arena}, U32.add(home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), 0)),
  h: chain(32n, R.Epoch{d, False{}, pg, s, fuel, m, arena}, pg, directory(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key))) ->
  verdict(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key):
  execute(d, pg, s, fuel, m, arena, key, w, hw, fit, len, enough, left, ok, safe,
    start(R.Epoch{d, False{}, pg, s, fuel, m, arena}, pg, key, w, hw, fit, len, left, h,
      loop(d, pg, W.Wasm.write.bytes(key, s, m), s, home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), directory(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key)), {==}))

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

import ./limit.bend as O
import ./machine.bend as G
import ./compare_run.bend as X

def scan(+d: U32, pg: U32, m: W.Wasm.Bytes, +s: U32, +len: U32, b: U32, id: U32, n: U32, p: U32, q: U32, t: U32) -> S.MStep:
  Q.Cfg(U.each(d), U.labels(d), 1n, [], [s, len, 0, b, id, n, p, q, U32.add(s, len), t], [], T.mem(pg, m))

def size(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +p: U32, +q: U32, +t: U32,
  +sz: U32, nz: {U32.is_zero(id) == False{} : Bool}, fit: {W.Wasm.inside(pg, id, N.col(d, 3), 4) == True{} : Bool},
  h: {P.load(m, U32.add(id, N.col(d, 3))) == sz : U32}) ->
  {U.run(6n, scan(d, pg, m, s, len, b, id, n, p, q, t)) == X.test(d, pg, m, s, len, b, id, n, p, q, t, sz) : S.MStep}:
  +loc : List<&2, U32> = [s, len, 0, b, id, n, p, q, U32.add(s, len), t]
  %Equal.sym(Bool, U32.is_zero(id), False{}, nz) :
    {U.run(3n, S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 1, T.skip(3n, U.each(d)), U.labels(d), 1n,
      [], loc, T.mem(pg, m)), [])) == X.test(d, pg, m, s, len, b, id, n, p, q, t, sz) : S.MStep}
  U.read(pg, m, id, N.col(d, 3), T.skip(2n, U.check(d)), U.inner(d), [], loc, sz, fit, h)

def bad_length(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +n: U32, +p: U32, +q: U32, +t: U32,
  +sz: U32, h: {U32.is_ne(sz, len) == True{} : Bool}) ->
  {U.run(3n, X.test(d, pg, m, s, len, b, id, n, p, q, t, sz)) == G.reject(d, pg, m, s, len, b, id, n, q, p, t) : S.MStep}:
  %Equal.sym(Bool, U32.is_ne(sz, len), True{}, h) :
    {S.mstep.of(W.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, T.skip(5n, U.check(d)), U.inner(d), 1n,
      [], [s, len, 0, b, id, n, p, q, U32.add(s, len), t], T.mem(pg, m)), []) == G.reject(d, pg, m, s, len, b, id, n, q, p, t) : S.MStep}
  {==}

def more(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +k: Nat, +p: U32, +q: U32, +t: U32,
  +link: U32, fit: {W.Wasm.inside(pg, id, N.col(d, 1), 4) == True{} : Bool},
  h: {P.load(m, U32.add(id, N.col(d, 1))) == link : U32}, lo: J.Le(1n, k), hi: J.Le(k, 32n)) ->
  {U.run(8n, G.reject(d, pg, m, s, len, b, id, U32.from_nat(1n+k), q, p, t)) ==
   scan(d, pg, m, s, len, b, link, U32.from_nat(k), p, q, t) : S.MStep}:
  +n = U32.from_nat(1n+k)
  +u = U32.from_nat(k)
  +loc : List<&2, U32> = [s, len, 0, b, id, n, p, q, U32.add(s, len), t]
  +r = T.skip(6n, U.each(d))
  +o = N.col(d, 1)
  +i = U.labels(d)
  +w = T.mem(pg, m)
  +f = scan(d, pg, m, s, len, b, link, u, p, q, t)
  %Equal.sym(S.MStep, U.run(1n, Q.Cfg(P.read_code(o, r), i, 1n, [id], loc, [], w)),
    Q.Cfg(r, i, 1n, [link], loc, [], w), U.read(pg, m, id, o, r, i, [], loc, link, fit, h)) :
    {U.run(6n, _) == f : S.MStep}
  %Equal.sym(U32, U32.sub(n, 1), u, U.dec(k)) :
    {U.run(2n, Q.Cfg(T.skip(10n, U.each(d)), i, 1n, [_], [s, len, 0, b, link, n, p, q, U32.add(s, len), t], [], w)) == f : S.MStep}
  %Equal.sym(Bool, U32.is_zero(u), False{}, Z.nz.to(u, (%Equal.sym(Nat, U32.to_nat(u), k, M.tofrom(k, 32, hi)) : J.Le(1n, _); lo))) :
    {S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(12n, U.each(d)), i, 1n,
      [], [s, len, 0, b, link, u, p, q, U32.add(s, len), t], w), []) == f : S.MStep}
  {==}

def miss(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +n: U32, +p: U32, +q: U32, +t: U32) ->
  {U.run(9n, scan(d, pg, m, s, len, b, 0, n, p, q, t)) == T.done(pg, 0, m) : S.MStep}:
  {==}


# The final nonmatching candidate still reads the successor column, but
# then writes -1 to the result without entering another iteration.
def state(+k: Nat, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +p: U32, +q: U32, +t: U32) -> S.MStep:
  match k:
    case 0n:
      Q.Cfg(T.skip(12n, U.each(d)), U.labels(d), 1n, [], [s, len, 0, b, id, 0, p, q, U32.add(s, len), t], [], T.mem(pg, m))
    case 1n+j:
      scan(d, pg, m, s, len, b, id, U32.from_nat(1n+j), p, q, t)

def advance(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +len: U32, +b: U32, +id: U32, +k: Nat, +p: U32, +q: U32, +t: U32,
  +link: U32, fit: {W.Wasm.inside(pg, id, N.col(d, 1), 4) == True{} : Bool},
  h: {P.load(m, U32.add(id, N.col(d, 1))) == link : U32}, hi: J.Le(k, 32n)) ->
  {U.run(8n, G.reject(d, pg, m, s, len, b, id, U32.from_nat(1n+k), q, p, t)) ==
   state(k, d, pg, m, s, len, b, link, p, q, t) : S.MStep}:
  match k:
    case 1n++j: more(d, pg, m, s, len, b, id, 1n+j, p, q, t, link, fit, h, J.le_zero(j), hi)
    case 0n:
      +loc : List<&2, U32> = [s, len, 0, b, id, 1, p, q, U32.add(s, len), t]
      +r = T.skip(6n, U.each(d))
      +o = N.col(d, 1)
      +i = U.labels(d)
      +w = T.mem(pg, m)
      %Equal.sym(S.MStep, U.run(1n, Q.Cfg(P.read_code(o, r), i, 1n, [id], loc, [], w)),
        Q.Cfg(r, i, 1n, [link], loc, [], w), U.read(pg, m, id, o, r, i, [], loc, link, fit, h)) :
        {U.run(6n, _) == state(0n, d, pg, m, s, len, b, link, p, q, t) : S.MStep}
      {==}



def length(key: List<&2, Word(8n)>) -> U32:
  U32.from_nat(List.length(&2, Word(8n), key))

# Bounds do not assume any spelling equality or comparison result.
def readable(+im: R.Epoch, +key: List<&2, Word(8n)>, pg: U32, +id: U32) -> Data:
  S.P2(L.before(im, key, id),
    X.layout(pg, L.scratch(im), length(key), R.cell(im, 2, id), List.length(&2, Word(8n), key)))

def span(+im: R.Epoch, +key: List<&2, Word(8n)>, pg: U32, +id: U32) -> Data:
  Either<&2, &2, {L.length(im, key, id) == True{} : Bool}, readable(im, key, pg, id)>

def chain(n: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +id: U32) -> Data:
  match n:
    case 0n: Unit
    case 1n+k:
      Either<&2, &2, {id == 0 : U32}, S.P2({U32.is_zero(id) == False{} : Bool},
        S.P2({U32.is_eq(id, 4294967295) == False{} : Bool}, S.P2(U.area(im, pg, id, 1),
          S.P2(U.area(im, pg, id, 2), S.P2(U.area(im, pg, id, 3),
          S.P2(span(im, key, pg, id), chain(k, im, key, pg, R.cell(im, 1, id))))))))>

def test(+im: R.Epoch, +key: List<&2, Word(8n)>, pg: U32, b: U32, +id: U32, n: U32, p: U32, q: U32, t: U32) -> S.MStep:
  X.test(R.stride(im), pg, L.temp(im, key), L.scratch(im), length(key), b, id, n, p, q, t, R.cell(im, 3, id))

def branch(+im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +b: U32, +id: U32, +n: U32, +st: S.MStep) -> Data:
  Either<&2, &2, S.P2(L.hit(im, key, id), G.reaches(st, T.done(pg, id, L.temp(im, key)))),
    S.P2(L.skip(im, key, id), G.failed(R.stride(im), pg, L.temp(im, key), L.scratch(im), length(key), b, id, n, st))>

def from_words(+im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +b: U32, +id: U32, +n: U32, +st: S.MStep,
  eq: {L.length(im, key, id) == False{} : Bool}, safe: L.before(im, key, id),
  h: G.result(R.stride(im), pg, L.temp(im, key), L.scratch(im), length(key), b, id, n,
    L.scratch(im), R.cell(im, 2, id), List.length(&2, Word(8n), key), st)) ->
  branch(im, key, pg, b, id, n, st):
  match h:
    case Inl{yes}:
      (words, end) = yes
      Inl{((eq, (safe, words)), end)}
    case Inr{no}:
      (bad, end) = no
      Inr{(Inr{(safe, bad)}, end)}

def check(+im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +b: U32, +id: U32, +n: U32, +p: U32, +q: U32, +t: U32,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +fit: L.room(im, key, w), +area: U.area(im, pg, id, 2), valid: span(im, key, pg, id)) ->
  branch(im, key, pg, b, id, n, test(im, key, pg, b, id, n, p, q, t)):
  match valid:
    case Inl{+wrong}:
      Inr{(Inl{wrong}, (q, (p, (t, (3n, bad_length(R.stride(im), pg, L.temp(im, key), L.scratch(im), length(key), b, id, n, p, q, t,
        R.cell(im, 3, id), wrong))))))}
    case Inr{v}:
      (safe, shape) = v
      +d = R.stride(im)
      +s = L.scratch(im)
      +m = L.temp(im, key)
      +size0 = R.cell(im, 3, id)
      +a = R.cell(im, 2, id)
      +st = test(im, key, pg, b, id, n, p, q, t)
      +o = N.col(d, 2)
      +ok = U.fst({W.Wasm.inside(pg, id, o, 4) == True{} : Bool}, U.sealed(im, U32.add(id, o)), area)
      +guard = U.snd({W.Wasm.inside(pg, id, o, 4) == True{} : Bool}, U.sealed(im, U32.add(id, o)), area)
      K.bool.case(L.length(im, key, id), branch(im, key, pg, b, id, n, st),
        wrong => Inr{(Inl{wrong}, (q, (p, (t, (3n, bad_length(d, pg, m, s, length(key), b, id, n, p, q, t, size0, wrong))))))},
        eq => from_words(im, key, pg, b, id, n, st, eq, safe,
          X.run(d, pg, m, s, length(key), b, id, n, p, q, t, size0, a, List.length(&2, Word(8n), key),
            ok, U.intact(im, key, w, hw, fit, U32.add(id, o), guard), eq, shape)))

def result(+k: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +id: U32, +st: S.MStep) -> Data:
  Sigma<&2, &2, U32, out => S.P2(O.path(k, im, key, id, out), G.reaches(st, T.done(pg, out, L.temp(im, key))))>

def at(+k: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, pg: U32, b: U32, id: U32, p: U32, q: U32, t: U32) -> S.MStep:
  state(k, R.stride(im), pg, L.temp(im, key), L.scratch(im), length(key), b, id, p, q, t)

def again(+k: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +id: U32, +st: S.MStep, +to: S.MStep,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, fit: L.room(im, key, w),
  nz: {U32.is_zero(id) == False{} : Bool}, no: L.skip(im, key, id),
  h: G.reaches(st, to), more: result(k, im, key, pg, R.cell(im, 1, id), to)) ->
  result(1n+k, im, key, pg, id, st):
  (+out, (path, done)) = more
  (out, (O.next(k, im, key, id, out, w, hw, fit, nz, no, path), G.join(st, to, T.done(pg, out, L.temp(im, key)), h, done)))


def continue(+k: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +b: U32, +id: U32, +p: U32, +q: U32, +t: U32,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +fit: L.room(im, key, w), hi: J.Le(k, 32n),
  nz: {U32.is_zero(id) == False{} : Bool}, ok: {U32.is_eq(id, 4294967295) == False{} : Bool},
  link: U.area(im, pg, id, 1),
  begin: G.reaches(at(1n+k, im, key, pg, b, id, p, q, t), test(im, key, pg, b, id, U32.from_nat(1n+k), p, q, t)),
  choice: branch(im, key, pg, b, id, U32.from_nat(1n+k), test(im, key, pg, b, id, U32.from_nat(1n+k), p, q, t)),
  tail: @+i:U32 -> @+j:U32 -> @+v:U32 ->
    result(k, im, key, pg, R.cell(im, 1, id), at(k, im, key, pg, b, R.cell(im, 1, id), i, j, v))) ->
  result(1n+k, im, key, pg, id, at(1n+k, im, key, pg, b, id, p, q, t)):
  (ok1, safe1) = link
  match choice:
    case Inl{yes}:
      (hit, done) = yes
      +st = at(1n+k, im, key, pg, b, id, p, q, t)
      +a = test(im, key, pg, b, id, U32.from_nat(1n+k), p, q, t)
      (id, (Inr{(ok, Inr{(nz, Inl{({==}, hit)})})}, G.join(st, a, T.done(pg, id, L.temp(im, key)), begin, done)))
    case Inr{no}:
      (skip, (+x, (+y, (+u, bad)))) = no
      +d = R.stride(im)
      +s = L.scratch(im)
      +m = L.temp(im, key)
      +len = length(key)
      +n = U32.from_nat(1n+k)
      +next = R.cell(im, 1, id)
      +st = at(1n+k, im, key, pg, b, id, p, q, t)
      +a = test(im, key, pg, b, id, n, p, q, t)
      +r = G.reject(d, pg, m, s, len, b, id, n, x, y, u)
      +to = at(k, im, key, pg, b, next, y, x, u)
      +read = U.intact(im, key, w, hw, fit, U32.add(id, N.col(d, 1)), safe1)
      again(k, im, key, pg, id, st, to, w, hw, fit, nz, skip,
        G.join(st, a, to, begin, G.join(a, r, to, bad,
          (8n, advance(d, pg, m, s, len, b, id, k, y, x, u, next, ok1, read, hi)))), tail(y, x, u))

def follow(+n: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +b: U32, +id: U32,
  +p: U32, +q: U32, +t: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(im, key, w), hi: J.Le(n, 32n), h: chain(n, im, key, pg, id)) ->
  result(n, im, key, pg, id, at(n, im, key, pg, b, id, p, q, t)):
  match n:
    case 0n: (4294967295, (Inl{({==}, {==})}, (3n, {==})))
    case 1n++k:
      match h:
        case Inl{+zero}:
          (0, (Inr{({==}, Inl{(zero, {==})})},
           (9n, (%Equal.sym(U32, id, 0, zero) :
              {U.run(9n, at(1n+k, im, key, pg, b, _, p, q, t)) == T.done(pg, 0, L.temp(im, key)) : S.MStep}
             miss(R.stride(im), pg, L.temp(im, key), L.scratch(im), length(key), b, U32.from_nat(1n+k), p, q, t)))))
        case Inr{live}:
          (+nz, (issued, (next, (addr, ((ok3, safe3), (names, rest)))))) = live
          +d = R.stride(im)
          +r = U32.from_nat(1n+k)
          +high = J.le_trans(k, 1n+k, 32n, J.le_succ(k, k, J.le_refl(k)), hi)
          +read = U.intact(im, key, w, hw, fit, U32.add(id, N.col(d, 3)), safe3)
          continue(k, im, key, pg, b, id, p, q, t, w, hw, fit, high, nz, issued, next,
            (6n, size(d, pg, L.temp(im, key), L.scratch(im), length(key), b, id, r, p, q, t, R.cell(im, 3, id), nz, ok3, read)),
            check(im, key, pg, b, id, r, p, q, t, w, hw, fit, addr, names),
            i => j => v => follow(k, im, key, pg, b, R.cell(im, 1, id), i, j, v, w, hw, fit, high, rest))


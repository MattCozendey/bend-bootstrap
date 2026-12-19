import Base
import ../../../Book/impl.bend as B
import ../../../Eval/impl.bend as E
import ../../../Shared/shared.bend as S
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as Steps
import ../../Cir/simulation_expr.bend as X
import ../../Cir/simulation_write_frame.bend as F
import ./impl.bend as P
import ./spec.bend as L

def stop(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>) ->
  {P.equal(a, b, False{}) == False{} : Bool}:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          {==}
        case Con{head, tail}:
          {==}
    case Con{head, tail}:
      match b:
        case Nil{}:
          {==}
        case Con{head1, tail1}:
          {==}

def test(ok: Bool, +a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>) ->
  {P.equal(a, b, True{}) == S.Name.is_eq(a, b) : Bool} ->
  {P.equal(a, b, ok) == (ok && S.Name.is_eq(a, b)) : Bool}:
  match ok:
    case False{}:
      _ => stop(a, b)
    case True{}:
      h => h

def equal(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>) ->
  {P.equal(a, b, True{}) == S.Name.is_eq(a, b) : Bool}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Con{x, +xs} Con{y, +ys}:
      test(S.Byte.is_eq(x, y), xs, ys, equal(xs, ys))
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}

def take(ok: Bool, +d: B.Def, +ds: List<&2, B.Def>, +k: List<&2, Word(8n)>) ->
  {P.one(ds, k) == E.Book.get(ds, k) : Maybe<B.Def>} ->
  {P.take(ok, d, u => P.one(ds, k)) == E.Book.get.if(ok, d, E.Book.get(ds, k)) : Maybe<B.Def>}:
  match ok:
    case False{}:
      x => x
    case True{}:
      x => {==}

def L.cold_read(ds, k):
  match ds:
    case Nil{}:
      {==}
    case Con{B.Def{+key, +t, +v, +o}, +rest}:
      +d : B.Def = B.Def{key, t, v, o}
      %equal(key, k) :
        {P.take(P.equal(key, k, True{}), d, u => P.one(rest, k)) == E.Book.get.if(_, d, E.Book.get(rest, k)) : Maybe<B.Def>}
      take(P.equal(key, k, True{}), d, rest, k, L.cold_read(rest, k))

def exact(ok: Bool, +k: List<&2, Word(8n)>, +m: W.Wasm.Bytes, +a: U32) ->
  {P.exact(k, m, a, True{}) == S.Name.is_eq(k, W.Wasm.read.bytes(List.length(&2, Word(8n), k), m, a)) : Bool} ->
  {P.exact(k, m, a, ok) == (ok && S.Name.is_eq(k, W.Wasm.read.bytes(List.length(&2, Word(8n), k), m, a))) : Bool}:
  match ok:
    case False{}:
      match k:
        case Nil{}:
          x => {==}
        case Con{head, tail}:
          x => {==}
    case True{}:
      x => x

def L.spelling(k, m, a):
  match k:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(W.Wasm.Peek<Word(8n)>, W.Wasm.read8(m, a), W.Wasm.Peek{Y.R8(m, a), m}, Y.read8.eq(m, a)) :
        {P.exact(rest, m, U32.inc(a), S.Byte.is_eq(b, P.byte(_))) ==
          S.Name.is_eq(b <> rest, W.Wasm.read.bytes.of(_, z =>
            W.Wasm.read.bytes(List.length(&2, Word(8n), rest), z, U32.inc(a)))) : Bool}
      exact(S.Byte.is_eq(b, Y.R8(m, a)), rest, m, U32.inc(a), L.spelling(rest, m, U32.inc(a)))

def value(+m: W.Wasm.Bytes, +id: U32) -> {P.load(m, id) == Y.V32(m, id) : U32}:
  %Equal.sym(W.Wasm.Peek<U32>, W.Wasm.read32(m, id), W.Wasm.Peek{Y.V32(m, id), m}, Y.read32.eq(m, id)) :
    {P.word(_) == Y.V32(m, id) : U32}
  {==}

def fail(+out: P.Rows, h: {None{} == Some{out} : Maybe<P.Rows>}) -> Empty:
  {(%h : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&1, P.Rows> -> Type}(_); Unit{}) : Empty}

def said(r: Maybe<P.Rows>) -> P.Rows:
  match r:
    case None{}:
      P.Rows{W.Wasm.Bytes.zero{}, W.Wasm.Bytes.zero{}, 0, W.Wasm.Bytes.zero{}, W.Wasm.Bytes.zero{}}
    case Some{s}:
      s

def stored(+m: W.Wasm.Bytes, +s: W.Wasm.Bytes, +n: U32, +v: W.Wasm.Bytes, +p: W.Wasm.Bytes,
  +id: U32, +row: U32, +out: P.Rows,
  h: {Some{P.Rows{W.Wasm.write32(m, id, row), s, n, v, p}} == Some{out} : Maybe<P.Rows>}) ->
  {P.Rows.read(out, id) == row : U32}:
  +w = W.Wasm.write32(m, id, row)
  %h : {P.Rows.read(said(_), id) == row : U32}
  Equal.trans(U32, P.load(w, id), Y.V32(w, id), row, value(w, id),
    Y.V32.same(m, id, row))

def unchanged(+m: W.Wasm.Bytes, +s: W.Wasm.Bytes, +n: U32, +v: W.Wasm.Bytes, +p: W.Wasm.Bytes,
  +id: U32, +row: U32, +out: P.Rows, +q: U32, +apart: Y.Disj4(q, id),
  h: {Some{P.Rows{W.Wasm.write32(m, id, row), s, n, v, p}} == Some{out} : Maybe<P.Rows>}) ->
  {P.Rows.read(out, q) == P.load(m, q) : U32}:
  +w = W.Wasm.write32(m, id, row)
  %h : {P.Rows.read(said(_), q) == P.load(m, q) : U32}
  Equal.trans(U32, P.load(w, q), Y.V32(w, q), P.load(m, q), value(w, q),
    Equal.trans(U32, Y.V32(w, q), Y.V32(m, q), P.load(m, q), Y.V32.out32(m, id, row, q, apart),
      Equal.sym(U32, P.load(m, q), Y.V32(m, q), value(m, q))))

def reveal(b: Bool, +m: W.Wasm.Bytes, +s: W.Wasm.Bytes, +n: U32, +v: W.Wasm.Bytes, +p: W.Wasm.Bytes,
  +id: U32, +i: U32, +out: P.Rows, +z: {P.load(v, 0) == 0 : U32}, +e: {U32.is_eq(i, 0) == b : Bool}) ->
  {Some{P.pop(b, m, s, n, v, p, id, i)} == Some{out} : Maybe<P.Rows>} ->
  {P.Rows.read(out, id) == P.load(v, i) : U32}:
  match b:
    case True{}:
      h => Equal.trans(U32, P.Rows.read(out, id), 0, P.load(v, i), stored(m, s, n, v, p, id, 0, out, h),
        (%Equal.sym(U32, i, 0, Y.U32.eq(i, 0, e)) : {0 == P.load(v, _) : U32};
          Equal.sym(U32, P.load(v, 0), 0, z)))
    case False{}:
      h => stored(m, W.Wasm.write32(s, id, P.load(p, i)), n, v, P.recycle(p, i), id, P.load(v, i), out, h)

def save_read(room: Bool, +m: W.Wasm.Bytes, +s: W.Wasm.Bytes, +n: U32, +v: W.Wasm.Bytes, +p: W.Wasm.Bytes,
  +id: U32, +row: U32, +old: U32, +out: P.Rows) ->
  {P.save(room, P.Rows{m, s, n, v, p}, id, row, old) == Some{out} : Maybe<P.Rows>} ->
  {P.Rows.read(out, id) == row : U32}:
  match room:
    case False{}:
      h => Empty.absurd({P.Rows.read(out, id) == row : U32}, fail(out, h))
    case True{}:
      +i = P.slot(p, n)
      h => stored(m, W.Wasm.write32(s, id, i), U32.max(n, i), W.Wasm.write32(v, i, old),
        W.Wasm.write32(P.unlink(U32.is_lt(n, i), p, i), i, P.load(s, id)), id, row, out, h)

def step_read(empty: Bool, +m: W.Wasm.Bytes, +s: W.Wasm.Bytes, +n: U32, +v: W.Wasm.Bytes, +p: W.Wasm.Bytes,
  +id: U32, +e: P.Edit, +out: P.Rows, +z: {P.load(v, 0) == 0 : U32}) ->
  {P.update(empty, P.Rows{m, s, n, v, p}, id, e, P.load(m, id)) == Some{out} : Maybe<P.Rows>} ->
  {P.Rows.read(out, id) == L.next(empty, P.load(m, id), P.load(v, P.load(s, id)), e) : U32}:
  match empty e:
    case True{} P.Edit.push{row}:
      h => stored(m, s, n, v, p, id, row, out, h)
    case True{} P.Edit.replace{_}:
      h => (%h : {P.Rows.read(said(_), id) == P.load(m, id) : U32}; {==})
    case True{} P.Edit.pop{}:
      h => (%h : {P.Rows.read(said(_), id) == P.load(m, id) : U32}; {==})
    case False{} P.Edit.push{row}:
      save_read(P.room(n, p), m, s, n, v, p, id, row, P.load(m, id), out)
    case False{} P.Edit.replace{row}:
      h => stored(m, s, n, v, p, id, row, out, h)
    case False{} P.Edit.pop{}:
      +i = P.load(s, id)
      reveal(U32.is_eq(i, 0), m, s, n, v, p, id, i, out, z, {==})

def save_other(room: Bool, +m: W.Wasm.Bytes, +s: W.Wasm.Bytes, +n: U32, +v: W.Wasm.Bytes, +p: W.Wasm.Bytes,
  +id: U32, +row: U32, +old: U32, +out: P.Rows, +q: U32, +apart: Y.Disj4(q, id)) ->
  {P.save(room, P.Rows{m, s, n, v, p}, id, row, old) == Some{out} : Maybe<P.Rows>} ->
  {P.Rows.read(out, q) == P.load(m, q) : U32}:
  match room:
    case False{}:
      h => Empty.absurd({P.Rows.read(out, q) == P.load(m, q) : U32}, fail(out, h))
    case True{}:
      +i = P.slot(p, n)
      h => unchanged(m, W.Wasm.write32(s, id, i), U32.max(n, i), W.Wasm.write32(v, i, old),
        W.Wasm.write32(P.unlink(U32.is_lt(n, i), p, i), i, P.load(s, id)), id, row, out, q, apart, h)

def pop_other(b: Bool, +m: W.Wasm.Bytes, +s: W.Wasm.Bytes, +n: U32, +v: W.Wasm.Bytes, +p: W.Wasm.Bytes,
  +id: U32, +i: U32, +out: P.Rows, +q: U32, +apart: Y.Disj4(q, id)) ->
  {Some{P.pop(b, m, s, n, v, p, id, i)} == Some{out} : Maybe<P.Rows>} ->
  {P.Rows.read(out, q) == P.load(m, q) : U32}:
  match b:
    case True{}:
      h => unchanged(m, s, n, v, p, id, 0, out, q, apart, h)
    case False{}:
      h => unchanged(m, W.Wasm.write32(s, id, P.load(p, i)), n, v, P.recycle(p, i), id, P.load(v, i), out, q, apart, h)

def step_other(empty: Bool, +m: W.Wasm.Bytes, +s: W.Wasm.Bytes, +n: U32, +v: W.Wasm.Bytes, +p: W.Wasm.Bytes,
  +id: U32, +e: P.Edit, +out: P.Rows, +q: U32, +apart: Y.Disj4(q, id)) ->
  {P.update(empty, P.Rows{m, s, n, v, p}, id, e, P.load(m, id)) == Some{out} : Maybe<P.Rows>} ->
  {P.Rows.read(out, q) == P.load(m, q) : U32}:
  match empty e:
    case True{} P.Edit.push{row}:
      h => unchanged(m, s, n, v, p, id, row, out, q, apart, h)
    case True{} P.Edit.replace{_}:
      h => (%h : {P.Rows.read(said(_), q) == P.load(m, q) : U32}; {==})
    case True{} P.Edit.pop{}:
      h => (%h : {P.Rows.read(said(_), q) == P.load(m, q) : U32}; {==})
    case False{} P.Edit.push{row}:
      save_other(P.room(n, p), m, s, n, v, p, id, row, P.load(m, id), out, q, apart)
    case False{} P.Edit.replace{row}:
      h => unchanged(m, s, n, v, p, id, row, out, q, apart, h)
    case False{} P.Edit.pop{}:
      +i = P.load(s, id)
      pop_other(U32.is_eq(i, 0), m, s, n, v, p, id, i, out, q, apart)

def L.edit_read(m, s, n, v, p, id, e, out, zero, ok):
  step_read(U32.is_eq(P.load(m, id), 0), m, s, n, v, p, id, e, out, zero, ok)

def L.edit_other(r, id, q, e, out, apart, ok):
  match r:
    case P.Rows{+m, s, n, v, p}:
      step_other(U32.is_eq(P.load(m, id), 0), m, s, n, v, p, id, e, out, q, apart, ok)

def L.native_read(ts, fs, base, id, k, ls, r, stk, loc, cs, pg, lim, gs, m, fits):
  +a = U32.add(id, base)
  +mem : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, m}
  %Equal.sym(U32, P.load(m, a), Y.V32(m, a), value(m, a)) :
    {Steps.msteps(1n, ts, fs, Q.Cfg(P.read_code(base, k), ls, r, id <> stk, loc, cs, mem)) ==
      Q.Cfg(k, ls, r, _ <> stk, loc, cs, mem) : Steps.MStep}
  X.load.step(ts, fs, base, id, k, ls, r, stk, loc, cs, pg, lim, gs, m, fits)

def L.native_write(ts, fs, base, id, row, k, ls, r, stk, loc, cs, pg, lim, gs, m, fits):
  F.store.step(ts, fs, base, id, row, k, ls, r, stk, loc, cs, pg, lim, gs, m, fits)

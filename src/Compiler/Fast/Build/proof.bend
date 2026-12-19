import Base
import ../../Machine/image/impl.bend as I
import ../../../Wasm/impl.bend as W
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../Packed/spec.bend as A
import ../Packed/proof.bend as AP
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../Writer/spec.bend as L
import ./spec.bend as T
import ../../need_big.bend as B

def empty(+d: U32, +full: Bool, +pg: U32, +m: W.Wasm.Bytes) ->
  {T.steps(d, full, 8n, T.enter(d, pg, 0, m)) == T.done(pg, 1, m) : S.MStep}:
  {==}

def begin(+d: U32, +full: Bool, +pg: U32, +end: U32, +m: W.Wasm.Bytes,
  h: {U32.is_zero(T.eqz(end)) == True{} : Bool}) ->
  {T.steps(d, full, 6n, T.enter(d, pg, end, m)) == T.loop(d, pg, end, 0, 0, m) : S.MStep}:
  %Equal.sym(Bool, U32.is_zero(T.eqz(end)), True{}, h) :
    {T.steps(d, full, 1n, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(3n, T.body(T.body(N.build(d)))),
      T.outer(d), 1n, [], [end, 0, 0], T.mem(pg, m)), [])) == T.loop(d, pg, end, 0, 0, m) : S.MStep}
  {==}

def loads(+d: U32, +full: Bool, +pg: U32, +end: U32, +old: U32, +prev: U32, +m: W.Wasm.Bytes,
  h0: {W.Wasm.inside(pg, U32.sub(end, 4), N.col(d, 8), 4) == True{} : Bool},
  h1: {W.Wasm.inside(pg, U32.sub(end, 4), U32.add(N.col(d, 8), 4), 4) == True{} : Bool}) ->
  {T.steps(d, full, 12n, T.loop(d, pg, end, old, prev, m)) ==
    T.fetch(d, full, pg, U32.sub(end, 4), prev, m) : S.MStep}:
  +at = U32.sub(end, 4)
  +a = T.start(d, at, m)
  +o = N.col(d, 8)
  +u = U32.add(o, 4)
  +r = T.skip(5n, T.each(d))
  +t = T.skip(8n, T.each(d))
  +l = T.labels(d)
  +f = T.fetch(d, full, pg, at, prev, m)
  %Equal.sym(S.MStep, T.steps(d, full, 1n, Q.Cfg(P.read_code(o, r), l, 1n, [at], [at, old, prev], [], T.mem(pg, m))),
    Q.Cfg(r, l, 1n, [a], [at, old, prev], [], T.mem(pg, m)),
    A.native_read(T.types(), T.funcs(d, full), o, at, r, l, 1n, [], [at, old, prev], [], pg, pg, [], m, h0)) :
    {T.steps(d, full, 7n, _) == f : S.MStep}
  %Equal.sym(S.MStep, T.steps(d, full, 1n, Q.Cfg(P.read_code(u, t), l, 1n, [at, a], [at, a, prev], [], T.mem(pg, m))),
    Q.Cfg(t, l, 1n, [T.last(d, at, m), a], [at, a, prev], [], T.mem(pg, m)),
    A.native_read(T.types(), T.funcs(d, full), u, at, t, l, 1n, [a], [at, a, prev], [], pg, pg, [], m, h1)) :
    {T.steps(d, full, 4n, _) == f : S.MStep}
  {==}

def accepted(+d: U32, +full: Bool, +pg: U32, +at: U32, +a: U32, +prev: U32, +id: U32, +m: W.Wasm.Bytes,
  h: {T.accepted_id(id) == True{} : Bool}) ->
  {T.steps(d, full, 13n, T.found(d, pg, at, a, prev, id, m)) == T.edit(d, pg, at, a, id, m) : S.MStep}:
  %Equal.sym(Bool, T.accepted_id(id), True{}, h) :
    {T.steps(d, full, 7n, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, T.bind(d)), T.inner(d), 1n,
      [], [at, a, id], T.mem(pg, m)), [])) == T.edit(d, pg, at, a, id, m) : S.MStep}
  {==}

def decline(+d: U32, +full: Bool, +pg: U32, +at: U32, +a: U32, +prev: U32, +m: W.Wasm.Bytes) ->
  {T.steps(d, full, 9n, T.found(d, pg, at, a, prev, 4294967295, m)) == T.done(pg, 0, m) : S.MStep}:
  {==}

def exhausted(+d: U32, +full: Bool, +pg: U32, +at: U32, +a: U32, +id: U32, +m: W.Wasm.Bytes) ->
  {T.steps(d, full, 5n, T.edited(d, pg, at, a, id, 0, m)) == T.done(pg, 0, m) : S.MStep}:
  {==}

def stored(+d: U32, +full: Bool, +pg: U32, +at: U32, +a: U32, +id: U32, +m: W.Wasm.Bytes,
  h: {U32.is_zero(T.eqz(id)) == True{} : Bool},
  ok: {W.Wasm.inside(pg, at, N.col(d, 9), 4) == True{} : Bool}) ->
  {T.steps(d, full, 5n, T.edited(d, pg, at, a, id, id, m)) ==
    Q.Cfg(T.skip(16n, T.bind(d)), T.inner(d), 1n, [], [at, a, id], [], T.mem(pg, T.publish(d, at, id, m))) : S.MStep}:
  +w = T.publish(d, at, id, m)
  +r = T.skip(16n, T.bind(d))
  +l = T.inner(d)
  %Equal.sym(Bool, U32.is_zero(T.eqz(id)), True{}, h) :
    {T.steps(d, full, 3n, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(13n, T.bind(d)), l, 1n,
      [], [at, a, id], T.mem(pg, m)), [])) == Q.Cfg(r, l, 1n, [], [at, a, id], [], T.mem(pg, w)) : S.MStep}
  A.native_write(T.types(), T.funcs(d, full), N.col(d, 9), at, id, r, l, 1n, [], [at, a, id], [], pg, pg, [], m, ok)

def zero(+d: U32, +full: Bool, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes, +xs: List<&2, T.Round>,
  h: T.valid(d, full, pg, end, prev, m, xs)) -> {U32.is_zero(end) == T.finished(xs) : Bool}:
  match xs:
    case Nil{}: h
    case Con{T.Round{_, _, _, _, _, _}, _}:
      (eq, _) = h
      eq

def flush(+m: W.Wasm.Bytes, +names: List<&2, L.Store>, +rows: List<&2, L.Store>) ->
  {L.flush(L.flush(m, names), rows) == L.flush(m, List.append(&2, L.Store, rows, names)) : W.Wasm.Bytes}:
  match rows:
    case Nil{}: {==}
    case Con{L.Store{+p, +x}, +rest}:
      Equal.cong(W.Wasm.Bytes, W.Wasm.Bytes, b => W.Wasm.write32(b, p, x),
        L.flush(L.flush(m, names), rest), L.flush(m, List.append(&2, L.Store, rest, names)), flush(m, names, rest))

def branch(stop: Bool, +d: U32, +pg: U32, +at: U32, +a: U32, +id: U32, +m: W.Wasm.Bytes) ->
  {S.mstep.of(W.Wasm.step.br_if.if(stop, 1, T.skip(18n, T.bind(d)), T.inner(d), 1n, [],
    [at, a, id], T.mem(pg, m)), []) == T.resume(stop, d, pg, at, a, id, m) : S.MStep}:
  match stop:
    case True{}: {==}
    case False{}: {==}

def after(+d: U32, +full: Bool, +pg: U32, +at: U32, +a: U32, +id: U32, +m: W.Wasm.Bytes,
  +names: List<&2, L.Store>, +rows: List<&2, L.Store>, +stop: Bool,
  h: {U32.is_zero(T.eqz(id)) == True{} : Bool},
  ok: {W.Wasm.inside(pg, at, N.col(d, 9), 4) == True{} : Bool}, last: {U32.is_zero(at) == stop : Bool}) ->
  {T.steps(d, full, 7n, T.edited(d, pg, at, a, id, id, L.flush(L.flush(m, names), rows))) ==
    T.resume(stop, d, pg, at, a, id, L.flush(m, T.stores(d, at, id, names, rows))) : S.MStep}:
  +v = L.flush(L.flush(m, names), rows)
  +u = L.flush(m, List.append(&2, L.Store, rows, names))
  +w = T.publish(d, at, id, v)
  +r = T.skip(16n, T.bind(d))
  +l = T.inner(d)
  +st = T.edited(d, pg, at, a, id, id, v)
  S.steps.then(5n, 2n, T.types(), T.funcs(d, full), st, Q.Cfg(r, l, 1n, [], [at, a, id], [], T.mem(pg, w)),
    T.resume(stop, d, pg, at, a, id, T.publish(d, at, id, u)), stored(d, full, pg, at, a, id, v, h, ok),
    (%flush(m, names, rows) :
    {T.steps(d, full, 2n, Q.Cfg(r, l, 1n, [], [at, a, id], [], T.mem(pg, w))) ==
      T.resume(stop, d, pg, at, a, id, T.publish(d, at, id, _)) : S.MStep}
  %Equal.sym(Bool, U32.is_zero(at), stop, last) :
    {S.mstep.of(W.Wasm.step.br_if.if(_, 1, T.skip(18n, T.bind(d)), l, 1n, [], [at, a, id], T.mem(pg, w)), []) ==
      T.resume(stop, d, pg, at, a, id, w) : S.MStep}
  branch(stop, d, pg, at, a, id, w)))

def advance(+d: U32, +full: Bool, +pg: U32, +end: U32, +old: U32, +prev: U32, +m: W.Wasm.Bytes,
  +id: U32, +k: Nat, +q: Nat, +names: List<&2, L.Store>, +rows: List<&2, L.Store>,
  +stop: Bool, last: {U32.is_zero(U32.sub(end, 4)) == stop : Bool},
  h: T.calls(d, full, pg, U32.sub(end, 4), prev, m, id, k, q, names, rows),
  +ticks: Nat, +finish: S.MStep,
  tail: {T.steps(d, full, ticks, T.resume(stop, d, pg, U32.sub(end, 4), T.start(d, U32.sub(end, 4), m), id,
    L.flush(m, T.stores(d, U32.sub(end, 4), id, names, rows)))) == finish : S.MStep}) ->
  {T.steps(d, full, 12n+Nat.add(k, 13n+Nat.add(q, 7n+ticks)), T.loop(d, pg, end, old, prev, m)) == finish : S.MStep}:
  ((h0, (h1, ok)), (look, (pass, (push, hit)))) = h
  +at = U32.sub(end, 4)
  +a = T.start(d, at, m)
  +u = L.flush(m, names)
  +v = L.flush(u, rows)
  +w = L.flush(m, T.stores(d, at, id, names, rows))
  +ts = T.types()
  +fs = T.funcs(d, full)
  +p0 = T.loop(d, pg, end, old, prev, m)
  +p1 = T.fetch(d, full, pg, at, prev, m)
  +p2 = T.found(d, pg, at, a, prev, id, u)
  +p3 = T.edit(d, pg, at, a, id, u)
  +p4 = T.edited(d, pg, at, a, id, id, v)
  +p5 = T.resume(stop, d, pg, at, a, id, w)
  +t3 = Nat.add(q, 7n+ticks)
  S.steps.then(12n, Nat.add(k, 13n+t3), ts, fs, p0, p1, finish, loads(d, full, pg, end, old, prev, m, h0, h1),
    S.steps.then(k, 13n+t3, ts, fs, p1, p2, finish, look,
      S.steps.then(13n, t3, ts, fs, p2, p3, finish, accepted(d, full, pg, at, a, prev, id, u, pass),
        S.steps.then(q, 7n+ticks, ts, fs, p3, p4, finish, push,
          S.steps.then(7n, ticks, ts, fs, p4, p5, finish,
            after(d, full, pg, at, a, id, m, names, rows, stop, hit, ok, last), tail)))))

def rounds(+xs: List<&2, T.Round>, +d: U32, +full: Bool, +pg: U32, +end: U32, +old: U32, +prev: U32, +m: W.Wasm.Bytes,
  h: T.valid(d, full, pg, end, prev, m, xs)) ->
  {T.steps(d, full, T.work(xs), T.resume(T.finished(xs), d, pg, end, old, prev, m)) ==
    T.done(pg, 1, T.apply(T.batches(xs, d, end), m)) : S.MStep}:
  match xs:
    case Nil{}: {==}
    case Con{T.Round{+id, _, +k, +q, +names, +rows}, +rest}:
      (_, (calls, more)) = h
      +at = U32.sub(end, 4)
      +a = T.start(d, at, m)
      +w = L.flush(m, T.stores(d, at, id, names, rows))
      +again : T.valid(d, full, pg, at, id, w, rest) = more
      advance(d, full, pg, end, old, prev, m, id, k, q, names, rows, T.finished(rest),
        zero(d, full, pg, at, id, w, rest, again), calls, T.work(rest),
        T.done(pg, 1, T.apply(T.batches(rest, d, at), w)), rounds(rest, d, full, pg, at, a, id, w, again))

def execute(+d: U32, +full: Bool, +pg: U32, +end: U32, +m: W.Wasm.Bytes, +xs: List<&2, T.Round>,
  +h: T.valid(d, full, pg, end, 0, m, xs)) ->
  {T.steps(d, full, T.cost(xs), T.enter(d, pg, end, m)) == T.done(pg, 1, T.apply(T.batches(xs, d, end), m)) : S.MStep}:
  match xs:
    case Nil{}:
      %Equal.sym(U32, end, 0, I.img.u32.eq_ok(end, 0, h)) :
        {T.steps(d, full, 8n, T.enter(d, pg, _, m)) == T.done(pg, 1, m) : S.MStep}
      empty(d, full, pg, m)
    case Con{+r, +rest}:
      +rs : List<&2, T.Round> = r <> rest
      +nz = zero(d, full, pg, end, 0, m, rs, h)
      +yes = Equal.cong(Bool, Bool, b => U32.is_zero(Bool.to_u32(b)), U32.is_zero(end), False{}, nz)
      S.steps.then(6n, T.work(rs), T.types(), T.funcs(d, full), T.enter(d, pg, end, m), T.loop(d, pg, end, 0, 0, m),
        T.done(pg, 1, T.apply(T.batches(rs, d, end), m)), begin(d, full, pg, end, m, yes),
        rounds(rs, d, full, pg, end, 0, 0, m, h))

def T.build(d, full, pg, end, m, xs, h, fuel, enough):
  S.run.call(T.cost(xs), fuel, T.types(), T.funcs(d, full),
    [W.Wasm.Frame{N.build(d), [], 1n, [], [end, 0, 0]}], T.mem(pg, m),
    [1], T.mem(pg, T.apply(T.batches(xs, d, end), m)), execute(d, full, pg, end, m, xs, h), enough)


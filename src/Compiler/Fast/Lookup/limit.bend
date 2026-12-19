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

# The final nonmatching candidate still reads the successor column, but
# then writes -1 to the result without entering another iteration.
def state(+k: Nat, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +b: U32, +id: U32, +p: U32, +q: U32, +t: U32) -> S.MStep:
  match k:
    case 0n:
      Q.Cfg(T.skip(12n, U.each(d)), U.labels(d), 1n, [], [s, 4, 0, b, id, 0, p, q, U32.add(s, 4), t], [], T.mem(pg, m))
    case 1n+j:
      U.scan(d, pg, m, s, b, id, U32.from_nat(1n+j), p, q, t)

def advance(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +s: U32, +b: U32, +id: U32, +k: Nat, +p: U32, +q: U32, +t: U32,
  +link: U32, fit: {W.Wasm.inside(pg, id, N.col(d, 1), 4) == True{} : Bool},
  h: {P.load(m, U32.add(id, N.col(d, 1))) == link : U32}, hi: J.Le(k, 32n)) ->
  {U.run(8n, U.reject(d, pg, m, s, b, id, U32.from_nat(1n+k), p, q, t)) ==
   state(k, d, pg, m, s, b, link, p, q, t) : S.MStep}:
  match k:
    case 1n++j: U.advance(d, pg, m, s, b, id, 1n+j, p, q, t, link, fit, h, J.le_zero(j), hi)
    case 0n:
      +loc : List<&2, U32> = [s, 4, 0, b, id, 1, p, q, U32.add(s, 4), t]
      +r = T.skip(6n, U.each(d))
      +o = N.col(d, 1)
      +i = U.labels(d)
      +w = T.mem(pg, m)
      %Equal.sym(S.MStep, U.run(1n, Q.Cfg(P.read_code(o, r), i, 1n, [id], loc, [], w)),
        Q.Cfg(r, i, 1n, [link], loc, [], w), U.read(pg, m, id, o, r, i, [], loc, link, fit, h)) :
        {U.run(6n, _) == state(0n, d, pg, m, s, b, link, p, q, t) : S.MStep}
      {==}

# No terminator is required. The chain may even cycle.
def chain(n: Nat, +im: R.Epoch, +pg: U32, +id: U32) -> Data:
  match n:
    case 0n: Unit
    case 1n+k:
      Either<&2, &2, {id == 0 : U32}, S.P2({U32.is_zero(id) == False{} : Bool},
        S.P2({U32.is_eq(id, 4294967295) == False{} : Bool}, S.P2(U.area(im, pg, id, 1),
          S.P2(U.area(im, pg, id, 2), S.P2(U.area(im, pg, id, 3),
          S.P2(U.separate(im, pg, id), chain(k, im, pg, R.cell(im, 1, id))))))))>

def work(n: Nat) -> Nat:
  match n:
    case 0n: 3n
    case 1n+k: 51n+work(k)

def path(+n: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +id: U32, +out: U32) -> Data:
  Either<&2, &2,
    S.P2({out == 4294967295 : U32}, {L.exact(n, im, key, id) == None{} : Maybe<&2, U32>}),
    S.P2({U32.is_eq(out, 4294967295) == False{} : Bool}, L.path(n, im, key, id, out))>

def result(+n: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +id: U32, start: S.MStep) -> Data:
  Sigma<&2, &2, U32, out => S.P2(path(n, im, key, id, out),
    {U.run(work(n), start) == T.done(pg, out, L.temp(im, key)) : S.MStep})>

def next(+k: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +id: U32, +out: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: L.room(im, key, w), nz: {U32.is_zero(id) == False{} : Bool}, no: L.skip(im, key, id),
  tail: path(k, im, key, R.cell(im, 1, id), out)) -> path(1n+k, im, key, id, out):
  match tail:
    case Inl{pair}:
      (refused, rest) = pair
      +q = L.exact(k, im, key, R.cell(im, 1, id))
      +test = H.Name.is_eq(R.spelling(im, id), key)
      Inl{(refused, (%Equal.sym(Bool, U32.is_zero(id), False{}, nz) :
        {Bool.pick(Maybe<&2, U32>, _, Some{0}, Bool.pick(Maybe<&2, U32>, test, Some{id}, q)) == None{} : Maybe<&2, U32>}
        %Equal.sym(Bool, test, False{}, L.negative(im, key, id, w, hw, fit, no)) :
        {Bool.pick(Maybe<&2, U32>, _, Some{id}, q) == None{} : Maybe<&2, U32>}
        rest))}
    case Inr{pair}:
      (ok, rest) = pair
      Inr{(ok, Inr{(nz, Inr{(no, rest)})})}

def retry(+k: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +id: U32, +start: S.MStep,
  +next0: S.MStep, +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, fit: L.room(im, key, w), nz: {U32.is_zero(id) == False{} : Bool}, no: L.skip(im, key, id),
  h: {U.run(51n, start) == next0 : S.MStep}, tail: result(k, im, key, pg, R.cell(im, 1, id), next0)) ->
  result(1n+k, im, key, pg, id, start):
  (+out, (path0, done)) = tail
  (out, (next(k, im, key, id, out, w, hw, fit, nz, no, path0),
    S.steps.then(51n, work(k), [], [], start, next0, T.done(pg, out, L.temp(im, key)), h, done)))

def diff(+k: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +id: U32, +start: S.MStep,
  +next0: S.MStep, +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, fit: L.room(im, key, w), nz: {U32.is_zero(id) == False{} : Bool}, no: L.skip(im, key, id),
  h: {U.run(17n, start) == next0 : S.MStep}, tail: result(k, im, key, pg, R.cell(im, 1, id), next0)) ->
  result(1n+k, im, key, pg, id, start):
  (+out, (path0, done)) = tail
  +m = L.temp(im, key)
  (out, (next(k, im, key, id, out, w, hw, fit, nz, no, path0),
    S.steps.then(17n, 34n+work(k), [], [], start, next0, T.done(pg, out, m), h,
      U.pad(work(k), 34n, next0, pg, out, m, done))))

def follow(+n: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +b: U32,
  +id: U32, +p: U32, +q: U32, +t: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(im, key, w), +left: {W.Wasm.inside(pg, L.scratch(im), 0, 4) == True{} : Bool},
  +len: {List.length(&2, Word(8n), key) == 4n : Nat}, hi: J.Le(n, 32n), h: chain(n, im, pg, id)) ->
  result(n, im, key, pg, id, state(n, R.stride(im), pg, L.temp(im, key), L.scratch(im), b, id, p, q, t)):
  match n:
    case 0n: (4294967295, (Inl{({==}, {==})}, {==}))
    case 1n++k:
      match h:
        case Inl{+zero}:
          +d = R.stride(im)
          +s = L.scratch(im)
          +m = L.temp(im, key)
          +r = U32.from_nat(1n+k)
          +start = U.scan(d, pg, m, s, b, id, r, p, q, t)
          (0, (Inr{({==}, Inl{(zero, {==})})},
           S.steps.then(9n, 42n+work(k), [], [], start, T.done(pg, 0, m), T.done(pg, 0, m),
             (%Equal.sym(U32, id, 0, zero) : {U.run(9n, U.scan(d, pg, m, s, b, _, r, p, q, t)) == T.done(pg, 0, m) : S.MStep}
              U.miss(d, pg, m, s, b, r, p, q, t)), {==})))
        case Inr{live}:
          (+nz, (issued, ((+ok1, safe1), ((ok2, safe2), ((ok3, safe3), (names, rest)))))) = live
          +tail : chain(k, im, pg, R.cell(im, 1, id)) = rest
          +d = R.stride(im)
          +s = L.scratch(im)
          +m = L.temp(im, key)
          +r = U32.from_nat(1n+k)
          +start = U.scan(d, pg, m, s, b, id, r, p, q, t)
          +high = J.le_trans(k, 1n+k, 32n, J.le_succ(k, k, J.le_refl(k)), hi)
          +size0 = R.cell(im, 3, id)
          +a = R.cell(im, 2, id)
          +link = R.cell(im, 1, id)
          +read1 = U.intact(im, key, w, hw, fit, U32.add(id, N.col(d, 1)), safe1)
          +read3 = U.intact(im, key, w, hw, fit, U32.add(id, N.col(d, 3)), safe3)
          +begin = U.size(d, pg, m, s, b, id, r, p, q, t, size0, nz, ok3, read3)
          K.bool.case(U32.is_ne(size0, 4), result(1n+k, im, key, pg, id, start),
            bad =>
              +a1 = U.test(d, pg, m, s, b, id, r, p, q, t, size0)
              +a2 = U.reject(d, pg, m, s, b, id, r, p, q, t)
              +next = state(k, d, pg, m, s, b, link, p, q, t)
              diff(k, im, key, pg, id, start, next, w, hw, fit, nz,
                Inl{(%Equal.sym(Bool, L.length(im, key, id), U32.is_ne(size0, 4), U.word_length(im, key, id, len)) :
                    {_ == True{} : Bool}; bad)},
                S.steps.then(6n, 11n, [], [], start, a1, next, begin,
                  S.steps.then(3n, 8n, [], [], a1, a2, next, U.bad_length(d, pg, m, s, b, id, r, p, q, t, size0, bad),
                    advance(d, pg, m, s, b, id, k, p, q, t, link, ok1, read1, high))),
                follow(k, im, key, pg, b, link, p, q, t, w, hw, fit, left, len, high, tail)),
            ok =>
              +fields = U.span(im, pg, id, names, ok)
              +safe = U.fst(U.sealed(im, a), {W.Wasm.inside(pg, a, 0, 4) == True{} : Bool}, fields)
              +right = U.snd(U.sealed(im, a), {W.Wasm.inside(pg, a, 0, 4) == True{} : Bool}, fields)
              +x = P.load(m, s)
              +y = P.load(m, a)
              +a1 = U.test(d, pg, m, s, b, id, r, p, q, t, 4)
              +a2 = U.words(d, pg, m, s, b, id, r, a, x, y)
              +read2 = U.intact(im, key, w, hw, fit, U32.add(id, N.col(d, 2)), safe2)
              +loaded = S.steps.then(6n, 35n, [], [], start, a1, a2,
                (%C.eq(size0, 4, ok) : {U.run(6n, start) == U.test(d, pg, m, s, b, id, r, p, q, t, _) : S.MStep}; begin),
                U.pair(d, pg, m, s, b, id, r, p, q, t, a, x, y, ok2, read2, left, right, U.load_zero(m, s), U.load_zero(m, a)))
              K.bool.case(U32.is_ne(x, y), result(1n+k, im, key, pg, id, start),
                wrong =>
                  +a3 = U.reject(d, pg, m, s, b, id, r, a, s, s)
                  +next = state(k, d, pg, m, s, b, link, a, s, s)
                  retry(k, im, key, pg, id, start, next, w, hw, fit, nz, U.unequal(im, key, id, len, safe, wrong),
                    S.steps.then(41n, 10n, [], [], start, a2, next, loaded,
                      S.steps.then(2n, 8n, [], [], a2, a3, next, U.bad_word(d, pg, m, s, b, id, r, a, x, y, wrong),
                        advance(d, pg, m, s, b, id, k, a, s, s, link, ok1, read1, high))),
                    follow(k, im, key, pg, b, link, a, s, s, w, hw, fit, left, len, high, tail)),
                same =>
                  +f = T.done(pg, id, m)
                  (id, (Inr{(issued, Inr{(nz, Inl{({==}, U.agree(im, key, id, len, safe, ok, same))})})},
                    S.steps.then(41n, 10n+work(k), [], [], start, a2, f, loaded,
                      S.steps.then(5n, 5n+work(k), [], [], a2, f, f, U.yes(d, pg, m, s, b, id, r, a, x, y, same), {==}))))))



def verdict(+im: R.Epoch, +key: List<&2, Word(8n)>) -> Data:
  Either<&2, &2, S.P2({L.exact(32n, im, key, U.directory(im, key)) == None{} : Maybe<&2, U32>},
    {R.outcome(R.probe(im, key)) == None{} : Maybe<&2, U32>}), U.verdict(im, key)>

def finish(+im: R.Epoch, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: L.room(im, key, w), +id: U32, +mem: W.Wasm.Memory, +j: Nat,
  call: {R.probe(im, key) == W.Wasm.Call.done{[id], mem, j} : W.Wasm.Call},
  h: path(32n, im, key, U.directory(im, key), id)) -> verdict(im, key):
  match h:
    case Inl{p}:
      (refusal, exhausted) = p
      Inl{(exhausted,
        (%Equal.sym(W.Wasm.Call, R.probe(im, key), W.Wasm.Call.done{[id], mem, j}, call) :
           {R.outcome(_) == None{} : Maybe<&2, U32>}
         %Equal.sym(U32, id, 4294967295, refusal) :
           {R.accept(U32.is_eq(_, 4294967295), id) == None{} : Maybe<&2, U32>}
         {==}))}
    case Inr{p}:
      (ok, trace) = p
      Inr{U.prepared(im, key, w, hw, fit, id, mem, j, call, ok, trace)}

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
  trace: path(32n, R.Epoch{d, False{}, pg, s, fuel, m, arena}, key, U.directory(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), id),
  h: call(d, pg, s, fuel, W.Wasm.write.bytes(key, s, m), id)) ->
  verdict(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key):
  +v = T.mem(pg, W.Wasm.write.bytes(key, s, m))
  unpack(verdict(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), W.Wasm.call(fuel, [], [], 1n, W.Wasm.Func{2, 7n, N.find(d)}, [s, 4, 0], v),
    v, id, cost(), h, j => done => finish(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key, w, hw, fit, id, v, j,
    convert(d, pg, s, fuel, m, arena, key, id, j, len, done), trace))

def execute(+d: U32, +pg: U32, +s: U32, +fuel: Nat, +m: W.Wasm.Bytes, +arena: List<&2, B.Def>,
  +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key, w),
  +len: {List.length(&2, Word(8n), key) == 4n : Nat}, enough: J.Le(cost(), fuel),
  +left: {W.Wasm.inside(pg, s, 0, 4) == True{} : Bool},
  ok: {W.Wasm.inside(pg, U.home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), 0, 4) == True{} : Bool},
  safe: U.sealed(R.Epoch{d, False{}, pg, s, fuel, m, arena}, U32.add(U.home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), 0)),
  h: result(32n, R.Epoch{d, False{}, pg, s, fuel, m, arena}, key, pg, U.directory(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key),
    U.loop(d, pg, W.Wasm.write.bytes(key, s, m), s, U.home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key),
      U.directory(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key)))) ->
  verdict(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key):
  (+id, (trace, run0)) = h
  +im : R.Epoch = R.Epoch{d, False{}, pg, s, fuel, m, arena}
  +v = L.temp(im, key)
  +b = U.home(im, key)
  +hd = U.directory(im, key)
  +first = U.hash(d, pg, v, s, P.load(v, s), b, hd, left, U.load_zero(v, s), {==}, ok,
    U.directory_read(im, key, w, hw, fit, safe))
  +run1 = S.steps.then(54n, work(32n), [], [], U.enter(d, pg, v, s), U.loop(d, pg, v, s, b, hd), T.done(pg, id, v), first, run0)
  conclude(d, pg, s, fuel, m, arena, key, w, hw, fit, id, len, trace,
    S.run.call(cost(), fuel, [], [], [W.Wasm.Frame{N.find(d), [], 1n, [], [s, 4, 0, 0, 0, 0, 0, 0, 0, 0]}],
      T.mem(pg, v), [id], T.mem(pg, v), run1, enough))

def start(+im: R.Epoch, +pg: U32, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(im, key, w), +len: {List.length(&2, Word(8n), key) == 4n : Nat},
  +left: {W.Wasm.inside(pg, L.scratch(im), 0, 4) == True{} : Bool},
  h: chain(32n, im, pg, U.directory(im, key)), +st: S.MStep,
  eq: {U.loop(R.stride(im), pg, L.temp(im, key), L.scratch(im), U.home(im, key), U.directory(im, key)) == st : S.MStep}) ->
  result(32n, im, key, pg, U.directory(im, key), st):
  %eq : result(32n, im, key, pg, U.directory(im, key), _)
  follow(32n, im, key, pg, U.home(im, key), U.directory(im, key), 0, 0, 0, w, hw, fit, left, len, Unit{}, h)

# No call, trace, candidate, comparison or search outcome is supplied.
def lookup(+d: U32, +pg: U32, +s: U32, +fuel: Nat, +m: W.Wasm.Bytes, +arena: List<&2, B.Def>,
  +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key, w),
  +len: {List.length(&2, Word(8n), key) == 4n : Nat}, enough: J.Le(cost(), fuel),
  +left: {W.Wasm.inside(pg, s, 0, 4) == True{} : Bool},
  ok: {W.Wasm.inside(pg, U.home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), 0, 4) == True{} : Bool},
  safe: U.sealed(R.Epoch{d, False{}, pg, s, fuel, m, arena}, U32.add(U.home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), 0)),
  h: chain(32n, R.Epoch{d, False{}, pg, s, fuel, m, arena}, pg, U.directory(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key))) ->
  verdict(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key):
  execute(d, pg, s, fuel, m, arena, key, w, hw, fit, len, enough, left, ok, safe,
    start(R.Epoch{d, False{}, pg, s, fuel, m, arena}, pg, key, w, hw, fit, len, left, h,
      U.loop(d, pg, W.Wasm.write.bytes(key, s, m), s, U.home(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key), U.directory(R.Epoch{d, False{}, pg, s, fuel, m, arena}, key)), {==}))

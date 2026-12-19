import Base
import ../../../Wasm/impl.bend as W
import ../../../Book/impl.bend as B
import ../../../Shared/shared.bend as Sd
import ../../../Eval/impl.bend as E
import ../Writer/spec.bend as L
import ../Writer/proof.bend as J
import ../Writer/allocator.bend as A
import ../Retrieval/spec.bend as R
import ../Index/spec.bend as IS
import ../Packed/impl.bend as P
import ../../Machine/image/impl.bend as I
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../need_big.bend as Q
import ./spec.bend as T
import ./direct.bend as D
import ./sample.bend as H
import ./columns.bend as C
import ./result.bend as G
import ./result_proof.bend as GP

# Physical row retrieval on the fresh-bucket path. Use the writer's
# actual addresses, with no layout or history evidence per write.
def swap(test: Bool, +a: U32, +b: U32, h: {U32.is_eq(a, b) == False{} : Bool},
  eq: {U32.is_eq(b, a) == test : Bool}) -> {test == False{} : Bool}:
  match test:
    case False{}: {==}
    case True{}:
      Equal.trans(Bool, True{}, U32.is_eq(a, b), False{},
        Equal.sym(Bool, U32.is_eq(a, b), True{},
          I.img.u32.eq_of(a, b, Equal.sym(U32, b, a, I.img.u32.eq_ok(b, a, eq)))), h)

def zero(+a: U32, +b: U32, h: {U32.is_eq(a, b) == False{} : Bool}) ->
  {U32.is_eq(b, a) == False{} : Bool}:
  swap(U32.is_eq(b, a), a, b, h, {==})

def offsets(+d: U32, +pg: U32, +at: U32, prev: U32, +m: W.Wasm.Bytes, w: D.HashPath) -> Data:
  S.P2(A.valid(d, at), S.P2(A.valid(d, D.slot(d, m)), A.valid(d, D.bucket(d, pg, at, prev, m, w))))

def pick(test: Bool, row: U32, old: U32) -> U32:
  match test:
    case False{}: old
    case True{}: row

def word(d: U32, q: U32, m: W.Wasm.Bytes) -> U32:
  L.load(d, m, 4, q)

def change(test: Bool, +d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes,
  +w: D.HashPath, +q: U32, +shape: C.shape(d), +vq: A.valid(d, q),
  h: offsets(d, pg, at, prev, m, w), eq: {U32.is_eq(D.slot(d, m), q) == test : Bool}) ->
  {word(d, q, D.next(d, pg, at, prev, m, w)) == pick(test, T.row(at), word(d, q, m)) : U32}:
  match test:
    case True{}:
      (va, _) = h
      +id = D.slot(d, m)
      +ws = T.stores(d, at, id, D.names(d, pg, at, prev, m, w), D.rows(d, at, m))
      J.reached(ws, m, L.addr(d, 4, q), T.row(at),
        Inr{(C.site(d, q, at, Z.H.W(32n), {==}, shape, vq, va),
          Inl{(Equal.cong(U32, U32, k => L.addr(d, 4, k), id, q, I.img.u32.eq_ok(id, q, eq)), {==})})})
    case False{}:
      (va, (+vi, vb)) = h
      +id = D.slot(d, m)
      +b = D.bucket(d, pg, at, prev, m, w)
      +a = T.start(d, at, m)
      +n = H.size(d, at, m)
      +old = H.allocate_v2(d, pg, at, prev, m, a, n, b, D.x(n, w), D.y(a, n, w), P.load(m, U32.add(b, 0)))
      +ws = T.stores(d, at, id, D.names(d, pg, at, prev, m, w), D.rows(d, at, m))
      J.untouched(ws, m, L.addr(d, 4, q),
        (C.site(d, q, at, Z.H.W(32n), {==}, shape, vq, va),
          (C.apart(d, q, 4, id, shape, vq, vi, {==}, zero(id, q, eq)),
            C.metadata(d, q, id, b, a, n, old, shape, vq, vi, vb))))

# Name identity and immutable source locations are independent of the
# row values. They are the only connection needed to the caller's arena.
def aligned(+im: R.Epoch, windows: List<&2, D.HashPath>, es: List<&2, R.Change<im>>,
  +pg: U32, end: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  match windows es:
    case Nil{} Nil{}: Unit
    case Con{+w, rest} Con{R.Change.insert{+e}, more}:
      +at = U32.sub(end, 4)
      +d = R.stride(im)
      +key = R.name(R.body(im, e))
      S.P2(offsets(d, pg, at, prev, m, w), S.P2({T.row(at) == L.index(im, e) : U32},
        S.P2({D.slot(d, m) == R.slot(im, key) : U32}, S.P2(R.issued(im, key),
          aligned(im, rest, more, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, w))))))
    case _ _: Empty

def decode(test: Bool, +im: R.Epoch, +v: U32, +a: B.Def, +old: U32, b: Maybe<B.Def>,
  h: {R.decode(im, v) == Some{a} : Maybe<B.Def>}, tail: {R.decode(im, old) == b : Maybe<B.Def>}) ->
  {R.decode(im, pick(test, v, old)) == E.Book.get.if(test, a, b) : Maybe<B.Def>}:
  match test:
    case True{}: h
    case False{}: tail

def cons(+d: B.Def, +ds: List<&2, B.Def>, +key: List<&2, Word(8n)>) ->
  {E.Book.get.if(Sd.Name.is_eq(R.name(d), key), d, E.Book.get(ds, key)) == E.Book.get(d <> ds, key) : Maybe<B.Def>}:
  match d:
    case B.Def{_, _, _, _}: {==}

def stored(+im: R.Epoch, +e: R.Entry<im>) ->
  {R.decode(im, L.index(im, e)) == Some{R.body(im, e)} : Maybe<B.Def>}:
  match e:
    case R.Entry{_, _, ok}: ok

def correct(+im: R.Epoch, key: List<&2, Word(8n)>, m: W.Wasm.Bytes, expected: Maybe<B.Def>) -> Data:
  {R.decode(im, word(R.stride(im), R.slot(im, key), m)) == expected : Maybe<B.Def>}

def step(+im: R.Epoch, +e: R.Entry<im>, +ds: List<&2, B.Def>, +key: List<&2, Word(8n)>,
  +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: D.HashPath, shape: C.shape(R.stride(im)),
  vq: A.valid(R.stride(im), R.slot(im, key)), ready: R.prepared(im, key),
  h: offsets(R.stride(im), pg, at, prev, m, w), row: {T.row(at) == L.index(im, e) : U32},
  slot: {D.slot(R.stride(im), m) == R.slot(im, R.name(R.body(im, e))) : U32},
  issued: R.issued(im, R.name(R.body(im, e))), tail: correct(im, key, m, E.Book.get(ds, key))) ->
  correct(im, key, D.next(R.stride(im), pg, at, prev, m, w), E.Book.get(R.body(im, e) <> ds, key)):
  +d = R.stride(im)
  +a = R.body(im, e)
  +k = R.name(a)
  +q = R.slot(im, key)
  +hit = Sd.Name.is_eq(k, key)
  +old = word(d, q, m)
  b = E.Book.get(ds, key)
  +eq = Equal.trans(Bool, U32.is_eq(D.slot(d, m), q), U32.is_eq(R.slot(im, k), q), hit,
    Equal.cong(U32, Bool, i => U32.is_eq(i, q), D.slot(d, m), R.slot(im, k), slot),
    J.identity(hit, im, k, key, issued, ready, {==}))
  %Equal.sym(U32, word(d, q, D.next(d, pg, at, prev, m, w)), pick(hit, T.row(at), old),
    change(hit, d, pg, at, prev, m, w, q, shape, vq, h, eq)) :
    {R.decode(im, _) == E.Book.get(a <> ds, key) : Maybe<B.Def>}
  %Equal.sym(U32, T.row(at), L.index(im, e), row) :
    {R.decode(im, pick(hit, _, old)) == E.Book.get(a <> ds, key) : Maybe<B.Def>}
  %cons(a, ds, key) : {R.decode(im, pick(hit, L.index(im, e), old)) == _ : Maybe<B.Def>}
  decode(hit, im, L.index(im, e), a, old, b, stored(im, e), tail)

def finish(+windows: List<&2, D.HashPath>, +d: U32, +pg: U32, +end: U32, prev: U32, +m: W.Wasm.Bytes) -> W.Wasm.Bytes:
  T.apply(T.batches(D.rounds(windows, d, pg, end, prev, m), d, end), m)

def run(+im: R.Epoch, +windows: List<&2, D.HashPath>, +es: List<&2, R.Change<im>>,
  +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes, +key: List<&2, Word(8n)>,
  +ds: List<&2, B.Def>, +shape: C.shape(R.stride(im)), +vq: A.valid(R.stride(im), R.slot(im, key)),
  +ready: R.prepared(im, key), h: aligned(im, windows, es, pg, end, prev, m),
  tail: correct(im, key, m, E.Book.get(ds, key))) ->
  correct(im, key, finish(windows, R.stride(im), pg, end, prev, m), E.Book.get(IS.edited(R.edits(im, es), ds), key)):
  match windows es:
    case Nil{} Nil{}: tail
    case Con{+w, +rest} Con{R.Change.insert{+e}, +more}:
      (offset, (row, (slot, (issued, chain)))) = h
      +at = U32.sub(end, 4)
      +d = R.stride(im)
      run(im, rest, more, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, w), key, R.body(im, e) <> ds,
        shape, vq, ready, chain, step(im, e, ds, key, pg, at, prev, m, w, shape, vq, ready, offset, row, slot, issued, tail))
    case Nil{} Con{+e, +more}: Empty.absurd(correct(im, key, finish([], R.stride(im), pg, end, prev, m), E.Book.get(IS.edited(R.edits(im, e <> more), ds), key)), h)
    case Con{+w, +rest} Nil{}: Empty.absurd(correct(im, key, finish(w <> rest, R.stride(im), pg, end, prev, m), E.Book.get(IS.edited(R.edits(im, []), ds), key)), h)
    case Con{+w, +rest} Con{R.Change.delete{+k}, +more}: Empty.absurd(correct(im, key, finish(w <> rest, R.stride(im), pg, end, prev, m), E.Book.get(IS.edited(R.edits(im, R.Change.delete{k} <> more), ds), key)), h)
    case Con{+w, +rest} Con{R.Change.replace{+x}, +more}: Empty.absurd(correct(im, key, finish(w <> rest, R.stride(im), pg, end, prev, m), E.Book.get(IS.edited(R.edits(im, R.Change.replace{x} <> more), ds), key)), h)

def image(+d: U32, +pg: U32, scratch: U32, budget: Nat, arena: List<&2, B.Def>,
  end: U32, m: W.Wasm.Bytes, windows: List<&2, D.HashPath>) -> R.Epoch:
  R.Epoch{d, False{}, pg, scratch, budget, finish(windows, d, pg, end, 0, m), arena}

def initial(+im: R.Epoch, +key: List<&2, Word(8n)>, +m: W.Wasm.Bytes,
  h: {word(R.stride(im), R.slot(im, key), m) == 0 : U32}) -> correct(im, key, m, None{}):
  match im:
    case R.Epoch{+d, +f, +pg, +scratch, +budget, +bytes, +arena}:
      +im : R.Epoch = R.Epoch{d, f, pg, scratch, budget, bytes, arena}
      %Equal.sym(U32, word(d, R.slot(im, key), m), 0, h) :
        {R.decode(im, _) == None{} : Maybe<B.Def>}
      {==}

# Read the row selected by a prepared query in the actual returned
# memory, including the handle-zero miss case.
def lookup(+d: U32, +pg: U32, +scratch: U32, +budget: Nat, +arena: List<&2, B.Def>,
  +end: U32, +m: W.Wasm.Bytes, +windows: List<&2, D.HashPath>,
  +xs: List<&2, R.Entry<image(d, pg, scratch, budget, arena, end, m, windows)>>,
  +key: List<&2, Word(8n)>, +fuel: Nat, shape: C.shape(d),
  guards: D.direct(windows, d, pg, end, 0, m), enough: Q.Le(T.cost(D.rounds(windows, d, pg, end, 0, m)), fuel),
  ready: R.prepared(image(d, pg, scratch, budget, arena, end, m, windows), key),
  valid: A.valid(d, R.slot(image(d, pg, scratch, budget, arena, end, m, windows), key)),
  empty: {word(d, R.slot(image(d, pg, scratch, budget, arena, end, m, windows), key), m) == 0 : U32},
  source: aligned(image(d, pg, scratch, budget, arena, end, m, windows), windows,
    L.seed(image(d, pg, scratch, budget, arena, end, m, windows), xs, []), pg, end, 0, m)) ->
  G.result(G.execute(d, False{}, pg, end, m, fuel), d, False{}, scratch, budget, arena, key,
    E.Book.get(R.book(image(d, pg, scratch, budget, arena, end, m, windows), xs), key)):
  +im = image(d, pg, scratch, budget, arena, end, m, windows)
  +es = L.seed(im, xs, [])
  +out = finish(windows, d, pg, end, 0, m)
  +ds = R.book(im, xs)
  GP.conclude(G.execute(d, False{}, pg, end, m, fuel), d, False{}, pg, scratch, budget, arena, out, key,
    E.Book.get(ds, key), T.cost(D.rounds(windows, d, pg, end, 0, m)),
    D.build(d, pg, end, m, windows, guards, fuel, enough),
    (%J.seeded(im, xs, []) : correct(im, key, out, E.Book.get(_, key));
      run(im, windows, es, pg, end, 0, m, key, [], shape, valid, ready, source, initial(im, key, m, empty))))

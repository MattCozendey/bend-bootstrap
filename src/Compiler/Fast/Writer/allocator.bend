import Base
import ./paths.bend as X
import ./spec.bend as L
import ./proof.bend as J
import ../Retrieval/spec.bend as R
import ../Packed/impl.bend as P
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_memory_bytes.bend as Y

# A static property of the epoch stride. Different columns never
# alias, and different aligned offsets in one column never alias.
def valid(+d: U32, +i: U32) -> Data:
  S.P2({U32.is_lt(i, d) == True{} : Bool}, {U32.and(i, 3) == 0 : U32})

def distinct(same: Bool, i: U32, j: U32) -> Data:
  match same:
    case True{}: {U32.is_eq(i, j) == False{} : Bool}
    case False{}: Unit

def geometry(+d: U32) -> Type:
  @+a: U32 -> @+i: U32 -> @+b: U32 -> @+j: U32 ->
  {U32.is_lt(a, 8) == True{} : Bool} -> {U32.is_lt(b, 8) == True{} : Bool} ->
  valid(d, i) -> valid(d, j) -> distinct(U32.is_eq(a, b), i, j) ->
  Y.Disj4(L.addr(d, a, i), L.addr(d, b, j))

# Only one history offset can change in a successful edit. The offset
# must be absent from surviving links. For a pop, start below the head.
def free(end: Bool, d: U32, +i: U32, p: U32) -> Data:
  match end:
    case True{}: Unit
    case False{}: S.P2(valid(d, i), {U32.is_eq(i, p) == False{} : Bool})

def excludes(n: Nat, +d: U32, +m: W.Wasm.Bytes, +c: R.Cursor, +p: U32) -> Data:
  match n:
    case 0n: Unit
    case 1n+k:
      S.P2(free(U32.is_eq(L.link(c), 0), d, L.link(c), p),
        excludes(k, d, m, L.below(d, m, c), p))

def vacant(+d: U32, +m: W.Wasm.Bytes, +c: R.Cursor, +p: U32) -> Type:
  @+n: Nat -> excludes(n, d, m, c, p)

# Function proofs are linear in Bend. Bundle a finite number of uses
# of the same static fact, independent of the heap or its contents.
def copies(n: Nat, -A: Type) -> Type:
  match n:
    case 0n: Unit
    case 1n+k: A & copies(k, A)

def avoids(+d: U32, +xs: List<&2, L.Store>, +p: U32) -> Type:
  @+i: U32 -> valid(d, i) -> {U32.is_eq(i, p) == False{} : Bool} ->
    L.outside(False{}, d, xs, i)

def check(end: Bool, +d: U32, +xs: List<&2, L.Store>, +p: U32, +i: U32,
  h: free(end, d, i, p), a: avoids(d, xs, p)) -> L.outside(end, d, xs, i):
  match end:
    case True{}: Unit{}
    case False{}:
      (v, ne) = h
      a(i, v, ne)

def protect(n: Nat, +d: U32, +m: W.Wasm.Bytes, +c: R.Cursor, +xs: List<&2, L.Store>, +p: U32,
  h: excludes(n, d, m, c, p), a: copies(n, avoids(d, xs, p))) -> L.separate(n, d, m, xs, c):
  match n:
    case 0n: Unit{}
    case 1n+k:
      (v, tail) = h
      (one, rest) = a
      (check(U32.is_eq(L.link(c), 0), d, xs, p, L.link(c), v, one),
        protect(k, d, m, L.below(d, m, c), xs, p, tail, rest))

def skip(+xs: List<&2, L.Store>, +m: W.Wasm.Bytes, +a: U32, h: L.disjoint(xs, a)) ->
  L.reaches(m, xs, a, P.load(m, a)):
  match xs:
    case Nil{}: {==}
    case Con{L.Store{p, x}, +rest}:
      (apart, tail) = h
      Inr{(apart, skip(rest, m, a, tail))}

def other(+im: R.Epoch, +m: W.Wasm.Bytes, +xs: List<&2, L.Store>, +q: U32, +p: U32, +e: R.Change<im>,
  row: L.disjoint(xs, L.addr(R.stride(im), 4, q)), link: L.disjoint(xs, L.addr(R.stride(im), 5, q)),
  h: vacant(R.stride(im), m, L.root(R.stride(im), m, q), p), a: @+n: Nat -> copies(n, avoids(R.stride(im), xs, p))) ->
  L.layout(False{}, im, m, xs, q, L.root(R.stride(im), m, q), p, e):
  +d = R.stride(im)
  ((skip(xs, m, L.addr(d, 4, q), row), skip(xs, m, L.addr(d, 5, q), link)),
    +n => protect(n, d, m, L.root(d, m, q), xs, p, h(n), a(n)))

# Ten comparisons cover the two words of a link against the largest
# batch (five writes). All comparison evidence is erased from Wasm.
def static(+d: U32) -> Type:
  copies(10n, geometry(d)) & (@+n: Nat -> copies(n, copies(10n, geometry(d))))

def single_frame(n: Nat, +d: U32, +m: W.Wasm.Bytes, +id: U32, +row: U32,
  +vid: valid(d, id), gs: copies(n, copies(10n, geometry(d)))) ->
  copies(n, avoids(d, X.bind_stores(d, id, row, m), 0)):
  match n:
    case 0n: Unit{}
    case 1n+k:
      (block, more) = gs

      (g0, t0) = block
      (g1, _) = t0
      ((+i => +vi => +ne =>
        ((g0(6, i, 4, id, {==}, {==}, vi, vid, Unit{}), Unit{}),
          (g1(7, i, 4, id, {==}, {==}, vi, vid, Unit{}), Unit{}))),
        single_frame(k, d, m, id, row, vid, more))

def single_other(+im: R.Epoch, +m: W.Wasm.Bytes, +id: U32, +row: U32, +q: U32, +e: R.Change<im>,
  +vid: valid(R.stride(im), id), +vq: valid(R.stride(im), q),
  +ne: {U32.is_eq(q, id) == False{} : Bool}, facts: static(R.stride(im)),
  h: vacant(R.stride(im), m, L.root(R.stride(im), m, q), 0)) ->
  L.layout(False{}, im, m, X.bind_stores(R.stride(im), id, row, m), q, L.root(R.stride(im), m, q), 0, e):
  (block, more) = facts
  (g0, t0) = block
  (g1, _) = t0
  +d = R.stride(im)
  +p : U32 = 0
  other(im, m, X.bind_stores(d, id, row, m), q, p, e,
    (g0(4, q, 4, id, {==}, {==}, vq, vid, ne), Unit{}),
    (g1(5, q, 4, id, {==}, {==}, vq, vid, Unit{}), Unit{}),
    h, +n => single_frame(n, d, m, id, row, vid, more(n)))

def reveal_frame(n: Nat, +d: U32, +m: W.Wasm.Bytes, +id: U32, +row: U32,
  +vid: valid(d, id), +vp: valid(d, X.reveal_r0(d, id, row, m)), +v0: valid(d, 0), gs: copies(n, copies(10n, geometry(d)))) ->
  copies(n, avoids(d, X.reveal_stores(d, id, row, m), X.reveal_r0(d, id, row, m))):
  match n:
    case 0n: Unit{}
    case 1n+k:
      (block, more) = gs

      (g0, t0) = block
      (g1, t1) = t0
      (g2, t2) = t1
      (g3, t3) = t2
      (g4, t4) = t3
      (g5, t5) = t4
      (g6, t6) = t5
      (g7, _) = t6
      +p : U32 = X.reveal_r0(d, id, row, m)
      ((+i => +vi => +ne =>
        ((g0(6, i, 4, id, {==}, {==}, vi, vid, Unit{}), (g1(6, i, 3, 0, {==}, {==}, vi, v0, Unit{}), (g2(6, i, 7, p, {==}, {==}, vi, vp, Unit{}), (g3(6, i, 5, id, {==}, {==}, vi, vid, Unit{}), Unit{})))),
          (g4(7, i, 4, id, {==}, {==}, vi, vid, Unit{}), (g5(7, i, 3, 0, {==}, {==}, vi, v0, Unit{}), (g6(7, i, 7, p, {==}, {==}, vi, vp, ne), (g7(7, i, 5, id, {==}, {==}, vi, vid, Unit{}), Unit{})))))),
        reveal_frame(k, d, m, id, row, vid, vp, v0, more))

def reveal_other(+im: R.Epoch, +m: W.Wasm.Bytes, +id: U32, +row: U32, +q: U32, +e: R.Change<im>,
  +vid: valid(R.stride(im), id), +vp: valid(R.stride(im), X.reveal_r0(R.stride(im), id, row, m)), +v0: valid(R.stride(im), 0), +vq: valid(R.stride(im), q),
  +ne: {U32.is_eq(q, id) == False{} : Bool}, facts: static(R.stride(im)),
  h: vacant(R.stride(im), m, L.root(R.stride(im), m, q), X.reveal_r0(R.stride(im), id, row, m))) ->
  L.layout(False{}, im, m, X.reveal_stores(R.stride(im), id, row, m), q, L.root(R.stride(im), m, q), X.reveal_r0(R.stride(im), id, row, m), e):
  (block, more) = facts
  (g0, t0) = block
  (g1, t1) = t0
  (g2, t2) = t1
  (g3, t3) = t2
  (g4, t4) = t3
  (g5, t5) = t4
  (g6, t6) = t5
  (g7, _) = t6
  +d = R.stride(im)
  +p : U32 = X.reveal_r0(d, id, row, m)
  other(im, m, X.reveal_stores(d, id, row, m), q, p, e,
    (g0(4, q, 4, id, {==}, {==}, vq, vid, ne), (g1(4, q, 3, 0, {==}, {==}, vq, v0, Unit{}), (g2(4, q, 7, p, {==}, {==}, vq, vp, Unit{}), (g3(4, q, 5, id, {==}, {==}, vq, vid, Unit{}), Unit{})))),
    (g4(5, q, 4, id, {==}, {==}, vq, vid, Unit{}), (g5(5, q, 3, 0, {==}, {==}, vq, v0, Unit{}), (g6(5, q, 7, p, {==}, {==}, vq, vp, Unit{}), (g7(5, q, 5, id, {==}, {==}, vq, vid, ne), Unit{})))),
    h, +n => reveal_frame(n, d, m, id, row, vid, vp, v0, more(n)))

def reuse_frame(n: Nat, +d: U32, +m: W.Wasm.Bytes, +id: U32, +row: U32,
  +vid: valid(d, id), +vp: valid(d, X.reuse_r1(d, id, row, m)), +v0: valid(d, 0), gs: copies(n, copies(10n, geometry(d)))) ->
  copies(n, avoids(d, X.reuse_stores(d, id, row, m), X.reuse_r1(d, id, row, m))):
  match n:
    case 0n: Unit{}
    case 1n+k:
      (block, more) = gs

      (g0, t0) = block
      (g1, t1) = t0
      (g2, t2) = t1
      (g3, t3) = t2
      (g4, t4) = t3
      (g5, t5) = t4
      (g6, t6) = t5
      (g7, t7) = t6
      (g8, t8) = t7
      (g9, _) = t8
      +p : U32 = X.reuse_r1(d, id, row, m)
      ((+i => +vi => +ne =>
        ((g0(6, i, 4, id, {==}, {==}, vi, vid, Unit{}), (g1(6, i, 5, id, {==}, {==}, vi, vid, Unit{}), (g2(6, i, 7, p, {==}, {==}, vi, vp, Unit{}), (g3(6, i, 6, p, {==}, {==}, vi, vp, ne), (g4(6, i, 3, 0, {==}, {==}, vi, v0, Unit{}), Unit{}))))),
          (g5(7, i, 4, id, {==}, {==}, vi, vid, Unit{}), (g6(7, i, 5, id, {==}, {==}, vi, vid, Unit{}), (g7(7, i, 7, p, {==}, {==}, vi, vp, ne), (g8(7, i, 6, p, {==}, {==}, vi, vp, Unit{}), (g9(7, i, 3, 0, {==}, {==}, vi, v0, Unit{}), Unit{}))))))),
        reuse_frame(k, d, m, id, row, vid, vp, v0, more))

def reuse_other(+im: R.Epoch, +m: W.Wasm.Bytes, +id: U32, +row: U32, +q: U32, +e: R.Change<im>,
  +vid: valid(R.stride(im), id), +vp: valid(R.stride(im), X.reuse_r1(R.stride(im), id, row, m)), +v0: valid(R.stride(im), 0), +vq: valid(R.stride(im), q),
  +ne: {U32.is_eq(q, id) == False{} : Bool}, facts: static(R.stride(im)),
  h: vacant(R.stride(im), m, L.root(R.stride(im), m, q), X.reuse_r1(R.stride(im), id, row, m))) ->
  L.layout(False{}, im, m, X.reuse_stores(R.stride(im), id, row, m), q, L.root(R.stride(im), m, q), X.reuse_r1(R.stride(im), id, row, m), e):
  (block, more) = facts
  (g0, t0) = block
  (g1, t1) = t0
  (g2, t2) = t1
  (g3, t3) = t2
  (g4, t4) = t3
  (g5, t5) = t4
  (g6, t6) = t5
  (g7, t7) = t6
  (g8, t8) = t7
  (g9, _) = t8
  +d = R.stride(im)
  +p : U32 = X.reuse_r1(d, id, row, m)
  other(im, m, X.reuse_stores(d, id, row, m), q, p, e,
    (g0(4, q, 4, id, {==}, {==}, vq, vid, ne), (g1(4, q, 5, id, {==}, {==}, vq, vid, Unit{}), (g2(4, q, 7, p, {==}, {==}, vq, vp, Unit{}), (g3(4, q, 6, p, {==}, {==}, vq, vp, Unit{}), (g4(4, q, 3, 0, {==}, {==}, vq, v0, Unit{}), Unit{}))))),
    (g5(5, q, 4, id, {==}, {==}, vq, vid, Unit{}), (g6(5, q, 5, id, {==}, {==}, vq, vid, ne), (g7(5, q, 7, p, {==}, {==}, vq, vp, Unit{}), (g8(5, q, 6, p, {==}, {==}, vq, vp, Unit{}), (g9(5, q, 3, 0, {==}, {==}, vq, v0, Unit{}), Unit{}))))),
    h, +n => reuse_frame(n, d, m, id, row, vid, vp, v0, more(n)))

def reuse_insert(+im: R.Epoch, +m: W.Wasm.Bytes, +id: U32, +x: R.Entry<im>,
  +vid: valid(R.stride(im), id), +vp: valid(R.stride(im), X.reuse_r1(R.stride(im), id, L.index(im, x), m)), +v0: valid(R.stride(im), 0),
  nz: {U32.is_eq(X.reuse_r1(R.stride(im), id, L.index(im, x), m), 0) == False{} : Bool},
  facts: static(R.stride(im)),
  h: vacant(R.stride(im), m, L.root(R.stride(im), m, id), X.reuse_r1(R.stride(im), id, L.index(im, x), m))) ->
  L.layout(True{}, im, m, X.reuse_stores(R.stride(im), id, L.index(im, x), m), id,
    L.root(R.stride(im), m, id), X.reuse_r1(R.stride(im), id, L.index(im, x), m), R.Change.insert{x}):
  (block, more) = facts
  (g0, t0) = block
  (g1, t1) = t0
  (g2, t2) = t1
  (g3, t3) = t2
  (g4, t4) = t3
  (g5, t5) = t4
  (g6, t6) = t5
  (g7, _) = t6
  +d = R.stride(im)
  +row = L.index(im, x)
  +p : U32 = X.reuse_r1(d, id, row, m)
  +xs = X.reuse_stores(d, id, row, m)
  +c = L.root(d, m, id)
  +old = J.untouched([L.Store{L.addr(d, 6, p), R.row(c)}, L.Store{L.addr(d, 3, 0), X.reuse_r2(d, id, row, m)}],
    m, L.addr(d, 5, id), (g6(5, id, 6, p, {==}, {==}, vid, vp, Unit{}), (g7(5, id, 3, 0, {==}, {==}, vid, v0, Unit{}), Unit{})))
  ((Inl{({==}, {==})}, Inr{(g0(5, id, 4, id, {==}, {==}, vid, vid, Unit{}), Inl{({==}, {==})})}),
    ((%Equal.sym(Bool, U32.is_eq(p, 0), False{}, nz) : L.saved(_, d, m, xs, p, c)
      (Inr{(g1(6, p, 4, id, {==}, {==}, vp, vid, Unit{}), Inr{(g2(6, p, 5, id, {==}, {==}, vp, vid, Unit{}), Inr{(g3(6, p, 7, p, {==}, {==}, vp, vp, Unit{}), Inl{({==}, {==})})})})},
       Inr{(g4(7, p, 4, id, {==}, {==}, vp, vid, Unit{}), Inr{(g5(7, p, 5, id, {==}, {==}, vp, vid, Unit{}), Inl{({==}, old)})})})),
     +n => protect(n, d, m, c, xs, p, h(n), reuse_frame(n, d, m, id, row, vid, vp, v0, more(n)))))

def grow_frame(n: Nat, +d: U32, +m: W.Wasm.Bytes, +id: U32, +row: U32,
  +vid: valid(d, id), +vp: valid(d, X.grow_new(d, id, row, m)), +v0: valid(d, 0), gs: copies(n, copies(10n, geometry(d)))) ->
  copies(n, avoids(d, X.grow_stores(d, id, row, m), X.grow_new(d, id, row, m))):
  match n:
    case 0n: Unit{}
    case 1n+k:
      (block, more) = gs

      (g0, t0) = block
      (g1, t1) = t0
      (g2, t2) = t1
      (g3, t3) = t2
      (g4, t4) = t3
      (g5, t5) = t4
      (g6, t6) = t5
      (g7, t7) = t6
      (g8, t8) = t7
      (g9, _) = t8
      +p : U32 = X.grow_new(d, id, row, m)
      ((+i => +vi => +ne =>
        ((g0(6, i, 4, id, {==}, {==}, vi, vid, Unit{}), (g1(6, i, 5, id, {==}, {==}, vi, vid, Unit{}), (g2(6, i, 7, p, {==}, {==}, vi, vp, Unit{}), (g3(6, i, 6, p, {==}, {==}, vi, vp, ne), (g4(6, i, 2, 0, {==}, {==}, vi, v0, Unit{}), Unit{}))))),
          (g5(7, i, 4, id, {==}, {==}, vi, vid, Unit{}), (g6(7, i, 5, id, {==}, {==}, vi, vid, Unit{}), (g7(7, i, 7, p, {==}, {==}, vi, vp, ne), (g8(7, i, 6, p, {==}, {==}, vi, vp, Unit{}), (g9(7, i, 2, 0, {==}, {==}, vi, v0, Unit{}), Unit{}))))))),
        grow_frame(k, d, m, id, row, vid, vp, v0, more))

def grow_other(+im: R.Epoch, +m: W.Wasm.Bytes, +id: U32, +row: U32, +q: U32, +e: R.Change<im>,
  +vid: valid(R.stride(im), id), +vp: valid(R.stride(im), X.grow_new(R.stride(im), id, row, m)), +v0: valid(R.stride(im), 0), +vq: valid(R.stride(im), q),
  +ne: {U32.is_eq(q, id) == False{} : Bool}, facts: static(R.stride(im)),
  h: vacant(R.stride(im), m, L.root(R.stride(im), m, q), X.grow_new(R.stride(im), id, row, m))) ->
  L.layout(False{}, im, m, X.grow_stores(R.stride(im), id, row, m), q, L.root(R.stride(im), m, q), X.grow_new(R.stride(im), id, row, m), e):
  (block, more) = facts
  (g0, t0) = block
  (g1, t1) = t0
  (g2, t2) = t1
  (g3, t3) = t2
  (g4, t4) = t3
  (g5, t5) = t4
  (g6, t6) = t5
  (g7, t7) = t6
  (g8, t8) = t7
  (g9, _) = t8
  +d = R.stride(im)
  +p : U32 = X.grow_new(d, id, row, m)
  other(im, m, X.grow_stores(d, id, row, m), q, p, e,
    (g0(4, q, 4, id, {==}, {==}, vq, vid, ne), (g1(4, q, 5, id, {==}, {==}, vq, vid, Unit{}), (g2(4, q, 7, p, {==}, {==}, vq, vp, Unit{}), (g3(4, q, 6, p, {==}, {==}, vq, vp, Unit{}), (g4(4, q, 2, 0, {==}, {==}, vq, v0, Unit{}), Unit{}))))),
    (g5(5, q, 4, id, {==}, {==}, vq, vid, Unit{}), (g6(5, q, 5, id, {==}, {==}, vq, vid, ne), (g7(5, q, 7, p, {==}, {==}, vq, vp, Unit{}), (g8(5, q, 6, p, {==}, {==}, vq, vp, Unit{}), (g9(5, q, 2, 0, {==}, {==}, vq, v0, Unit{}), Unit{}))))),
    h, +n => grow_frame(n, d, m, id, row, vid, vp, v0, more(n)))

def grow_insert(+im: R.Epoch, +m: W.Wasm.Bytes, +id: U32, +x: R.Entry<im>,
  +vid: valid(R.stride(im), id), +vp: valid(R.stride(im), X.grow_new(R.stride(im), id, L.index(im, x), m)), +v0: valid(R.stride(im), 0),
  nz: {U32.is_eq(X.grow_new(R.stride(im), id, L.index(im, x), m), 0) == False{} : Bool},
  facts: static(R.stride(im)),
  h: vacant(R.stride(im), m, L.root(R.stride(im), m, id), X.grow_new(R.stride(im), id, L.index(im, x), m))) ->
  L.layout(True{}, im, m, X.grow_stores(R.stride(im), id, L.index(im, x), m), id,
    L.root(R.stride(im), m, id), X.grow_new(R.stride(im), id, L.index(im, x), m), R.Change.insert{x}):
  (block, more) = facts
  (g0, t0) = block
  (g1, t1) = t0
  (g2, t2) = t1
  (g3, t3) = t2
  (g4, t4) = t3
  (g5, t5) = t4
  (g6, t6) = t5
  (g7, _) = t6
  +d = R.stride(im)
  +row = L.index(im, x)
  +p : U32 = X.grow_new(d, id, row, m)
  +xs = X.grow_stores(d, id, row, m)
  +c = L.root(d, m, id)
  +old = J.untouched([L.Store{L.addr(d, 6, p), R.row(c)}, L.Store{L.addr(d, 2, 0), p}],
    m, L.addr(d, 5, id), (g6(5, id, 6, p, {==}, {==}, vid, vp, Unit{}), (g7(5, id, 2, 0, {==}, {==}, vid, v0, Unit{}), Unit{})))
  ((Inl{({==}, {==})}, Inr{(g0(5, id, 4, id, {==}, {==}, vid, vid, Unit{}), Inl{({==}, {==})})}),
    ((%Equal.sym(Bool, U32.is_eq(p, 0), False{}, nz) : L.saved(_, d, m, xs, p, c)
      (Inr{(g1(6, p, 4, id, {==}, {==}, vp, vid, Unit{}), Inr{(g2(6, p, 5, id, {==}, {==}, vp, vid, Unit{}), Inr{(g3(6, p, 7, p, {==}, {==}, vp, vp, Unit{}), Inl{({==}, {==})})})})},
       Inr{(g4(7, p, 4, id, {==}, {==}, vp, vid, Unit{}), Inr{(g5(7, p, 5, id, {==}, {==}, vp, vid, Unit{}), Inl{({==}, old)})})})),
     +n => protect(n, d, m, c, xs, p, h(n), grow_frame(n, d, m, id, row, vid, vp, v0, more(n)))))

def bind(+im: R.Epoch, +m: W.Wasm.Bytes, +id: U32, +x: R.Entry<im>, +vid: valid(R.stride(im), id),
  +empty: {R.Cursor{0, 0} == L.root(R.stride(im), m, id) : R.Cursor}, facts: static(R.stride(im)),
  h: vacant(R.stride(im), m, L.root(R.stride(im), m, id), 0)) ->
  L.layout(True{}, im, m, X.bind_stores(R.stride(im), id, L.index(im, x), m), id,
    L.root(R.stride(im), m, id), 0, R.Change.insert{x}):
  ((g, _), more) = facts
  +d = R.stride(im)
  +row = L.index(im, x)
  +xs = X.bind_stores(d, id, row, m)
  +c = L.root(d, m, id)
  +z = Equal.sym(U32, 0, L.link(c), Equal.cong(R.Cursor, U32, v => L.link(v), R.Cursor{0, 0}, c, empty))
  ((Inl{({==}, {==})}, Inr{(g(5, id, 4, id, {==}, {==}, vid, vid, Unit{}), z)}),
    (empty, +n => protect(n, d, m, c, xs, 0, h(n), single_frame(n, d, m, id, row, vid, more(n)))))

def clear(+im: R.Epoch, +m: W.Wasm.Bytes, +id: U32, +key: List<&2, Word(8n)>, +vid: valid(R.stride(im), id),
  +z: {L.load(R.stride(im), m, 5, id) == 0 : U32}, facts: static(R.stride(im)),
  h: vacant(R.stride(im), m, R.Cursor{0, 0}, 0)) ->
  L.layout(True{}, im, m, X.clear_stores(R.stride(im), id, 0, m), id,
    L.root(R.stride(im), m, id), 0, R.Change.delete{key}):
  ((g, _), more) = facts
  +d = R.stride(im)
  +xs = X.clear_stores(d, id, 0, m)
  +p = L.load(d, m, 5, id)
  %Equal.sym(U32, p, 0, z) :
    (L.points(d, m, xs, 4, id, L.at(U32.is_eq(_, 0), d, m, p)) &
      L.safe(d, m, xs, L.below(d, m, L.root(d, m, id))))
  ((Inl{({==}, {==})}, Inr{(g(5, id, 4, id, {==}, {==}, vid, vid, Unit{}), z)}),
    (%Equal.sym(U32, p, 0, z) : L.safe(d, m, xs, L.at(U32.is_eq(_, 0), d, m, p))
      +n => protect(n, d, m, R.Cursor{0, 0}, xs, 0, h(n), single_frame(n, d, m, id, 0, vid, more(n)))))

def reveal(+im: R.Epoch, +m: W.Wasm.Bytes, +id: U32, +key: List<&2, Word(8n)>,
  +vid: valid(R.stride(im), id), +v0: valid(R.stride(im), 0),
  +vp: valid(R.stride(im), L.load(R.stride(im), m, 5, id)),
  nz: {U32.is_eq(L.load(R.stride(im), m, 5, id), 0) == False{} : Bool}, facts: static(R.stride(im)),
  h: vacant(R.stride(im), m, L.below(R.stride(im), m, L.root(R.stride(im), m, id)), L.load(R.stride(im), m, 5, id))) ->
  L.layout(True{}, im, m, X.reveal_stores(R.stride(im), id, 0, m), id,
    L.root(R.stride(im), m, id), L.load(R.stride(im), m, 5, id), R.Change.delete{key}):
  ((a, (b, (g, _))), more) = facts
  +d = R.stride(im)
  +xs = X.reveal_stores(d, id, 0, m)
  +p = L.load(d, m, 5, id)
  +c = L.below(d, m, L.root(d, m, id))
  ((%Equal.sym(Bool, U32.is_eq(p, 0), False{}, nz) : L.points(d, m, xs, 4, id, L.at(_, d, m, p))
     (Inl{({==}, {==})},
       Inr{(a(5, id, 4, id, {==}, {==}, vid, vid, Unit{}),
         Inr{(b(5, id, 3, 0, {==}, {==}, vid, v0, Unit{}),
           Inr{(g(5, id, 7, p, {==}, {==}, vid, vp, Unit{}), Inl{({==}, {==})})})})})),
    +n => protect(n, d, m, c, xs, p, h(n), reveal_frame(n, d, m, id, 0, vid, vp, v0, more(n))))


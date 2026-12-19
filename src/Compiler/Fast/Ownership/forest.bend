import Base
import ../../Machine/routines/prims.bend as U
import ../Writer/allocator.bend as A
import ../Writer/spec.bend as L
import ../Writer/proof.bend as J
import ../Writer/live.bend as V
import ../Writer/geometry.bend as G
import ../Retrieval/spec.bend as R
import ../Packed/impl.bend as P
import ../../../Wasm/impl.bend as W
import ../../need_big.bend as N
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_memory_bytes.bend as Y

# The ghost list contains only owners, newest first. A position determines
# one physical slot. For the dictionary, an owner is a hash bucket. For
# shadow rows, it is a name handle. No ghost words are emitted.
def high(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}: 0
    case Con{_, rest}: U32.add(high(rest), 4)

def head(xs: List<&2, U32>, +q: U32) -> U32:
  match xs:
    case Nil{}: 0
    case Con{id, +rest}: Bool.pick(U32, U32.is_eq(q, id), U32.add(high(rest), 4), head(rest, q))

def trail(+d: U32, +link: U32, +m: W.Wasm.Bytes, xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{id, +rest}:
      +p = U32.add(high(rest), 4)
      S.P2(A.valid(d, p), S.P2({U32.to_nat(p) == 4n+U32.to_nat(high(rest)) : Nat},
        S.P2({L.load(d, m, link, p) == head(rest, id) : U32}, trail(d, link, m, rest))))

def state(+d: U32, counter: U32, root: U32, link: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +q: U32) -> Data:
  S.P2(A.valid(d, high(xs)), S.P2({L.load(d, m, counter, 0) == high(xs) : U32},
    S.P2({L.load(d, m, root, q) == head(xs, q) : U32}, trail(d, link, m, xs))))

def frame(+d: U32, +link: U32, +ws: List<&2, L.Store>, xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{_, +rest}:
      S.P2(L.disjoint(ws, L.addr(d, link, U32.add(high(rest), 4))), frame(d, link, ws, rest))

def blank(+a: U32) -> {Y.R8(W.Wasm.Bytes.zero{}, a) == Word.zero(8n) : Word(8n)}:
  match a:
    case U32{+t}: Y.get.zero(32n, t)

def zero(+a: U32) -> {P.load(W.Wasm.Bytes.zero{}, a) == 0 : U32}:
  +m : W.Wasm.Bytes = W.Wasm.Bytes.zero{}
  +z = Word.zero(8n)
  +b = U32.add(a, 1)
  +c = U32.add(a, 2)
  +e = U32.add(a, 3)
  %Equal.sym(W.Wasm.Peek<U32>, W.Wasm.read32(m, a), W.Wasm.Peek{Y.V32(m, a), m}, Y.read32.eq(m, a)) : {P.word(_) == 0 : U32}
  Y.V4.cong(Y.R8(m, a), Y.R8(m, b), Y.R8(m, c), Y.R8(m, e), z, z, z, z, blank(a), blank(b), blank(c), blank(e))

def start(+ws: List<&2, L.Store>, +a: U32, h: L.disjoint(ws, a)) ->
  {P.load(L.flush(W.Wasm.Bytes.zero{}, ws), a) == 0 : U32}:
  +m : W.Wasm.Bytes = W.Wasm.Bytes.zero{}
  Equal.trans(U32, P.load(L.flush(m, ws), a), P.load(m, a), 0, J.untouched(ws, m, a, h), zero(a))

def initial(+d: U32, +counter: U32, +root: U32, +link: U32, +ws: List<&2, L.Store>, +q: U32,
  v: A.valid(d, 0), c: L.disjoint(ws, L.addr(d, counter, 0)), r: L.disjoint(ws, L.addr(d, root, q))) ->
  state(d, counter, root, link, L.flush(W.Wasm.Bytes.zero{}, ws), [], q):
  (v, (start(ws, L.addr(d, counter, 0), c), (start(ws, L.addr(d, root, q), r), Unit{})))

def empty(+im: R.Epoch, +ws: List<&2, L.Store>, +key: List<&2, Word(8n)>,
  r: L.disjoint(ws, L.addr(R.stride(im), 4, R.slot(im, key))),
  s: L.disjoint(ws, L.addr(R.stride(im), 5, R.slot(im, key)))) ->
  {L.focus(im, L.flush(W.Wasm.Bytes.zero{}, ws), key) == R.Cursor{0, 0} : R.Cursor}:
  +q = R.slot(im, key)
  +d = R.stride(im)
  +m = L.flush(W.Wasm.Bytes.zero{}, ws)
  %start(ws, L.addr(d, 4, q), r) : {R.Cursor{L.load(d, m, 4, q), L.load(d, m, 5, q)} == R.Cursor{_, 0} : R.Cursor}
  %start(ws, L.addr(d, 5, q), s) : {R.Cursor{L.load(d, m, 4, q), L.load(d, m, 5, q)} == R.Cursor{L.load(d, m, 4, q), _} : R.Cursor}
  {==}

def carry(+d: U32, +link: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +ws: List<&2, L.Store>,
  h: trail(d, link, m, xs), f: frame(d, link, ws, xs)) -> trail(d, link, L.flush(m, ws), xs):
  match xs:
    case Nil{}: Unit{}
    case Con{+id, +rest}:
      (v, (bound, (eq, tail))) = h
      (keep, others) = f
      +a = L.addr(d, link, U32.add(high(rest), 4))
      (v, (bound, (Equal.trans(U32, P.load(L.flush(m, ws), a), P.load(m, a), head(rest, id),
        J.untouched(ws, m, a, keep), eq), carry(d, link, m, rest, ws, tail, others))))

def advance(+d: U32, +counter: U32, +root: U32, +link: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>,
  +q: U32, +id: U32, +ws: List<&2, L.Store>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +hd: {U32.and(d, 3) == 0 : U32}, h: state(d, counter, root, link, m, xs, q),
  ok: {U32.is_lt(high(id <> xs), d) == True{} : Bool},
  c: L.reaches(m, ws, L.addr(d, counter, 0), high(id <> xs)),
  r: L.reaches(m, ws, L.addr(d, root, q), head(id <> xs, q)),
  l: L.reaches(m, ws, L.addr(d, link, high(id <> xs)), head(xs, id)),
  f: frame(d, link, ws, xs)) ->
  state(d, counter, root, link, L.flush(m, ws), id <> xs, q):
  (v, (_, (_, old))) = h
  +proof = G.bump(w, hw, d, high(xs), hd, v, ok)
  +p = high(id <> xs)
  +vp = V.fst(A.valid(d, p), {U32.to_nat(p) == 4n+U32.to_nat(high(xs)) : Nat}, proof)
  +inc = J.second(A.valid(d, p), {U32.to_nat(p) == 4n+U32.to_nat(high(xs)) : Nat}, proof)
  (vp, (J.reached(ws, m, L.addr(d, counter, 0), p, c),
    (J.reached(ws, m, L.addr(d, root, q), head(id <> xs, q), r),
      (vp, (inc, (J.reached(ws, m, L.addr(d, link, p), head(xs, id), l), carry(d, link, m, xs, ws, old, f)))))))

def strict(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) ->
  {U32.is_eq(a, b) == False{} : Bool}:
  Y.U32.ne(a, b, eq => N.not_succ_le(U32.to_nat(b), (%eq : N.Le(1n+U32.to_nat(_), U32.to_nat(b)); h)))

def before(+i: U32, +p: U32, +b: U32, eq: {U32.to_nat(p) == 4n+U32.to_nat(i) : Nat},
  h: N.Le(1n+U32.to_nat(p), U32.to_nat(b))) -> N.Le(1n+U32.to_nat(i), U32.to_nat(b)):
  +x = U32.to_nat(i)
  N.le_trans(1n+x, 5n+x, U32.to_nat(b), N.le_add_l(4n, 1n+x), (%eq : N.Le(1n+_, U32.to_nat(b)); h))

def split(+b: Bool, -T: Data, yes: {b == True{} : Bool} -> T, no: {b == False{} : Bool} -> T) -> T:
  match b:
    case True{}: yes({==})
    case False{}: no({==})

def base(+d: U32, +m: W.Wasm.Bytes, +row: U32, +b: U32, n: Nat) ->
  A.excludes(n, d, m, R.Cursor{row, 0}, b):
  match n:
    case 0n: Unit{}
    case 1n+k: (Unit{}, V.empty(k, d, m, b))

def skip(+d: U32, +counter: U32, +root: U32, +link: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>,
  +q: U32, +ws: List<&2, L.Store>, h: state(d, counter, root, link, m, xs, q),
  c: L.disjoint(ws, L.addr(d, counter, 0)), r: L.disjoint(ws, L.addr(d, root, q)),
  f: frame(d, link, ws, xs)) -> state(d, counter, root, link, L.flush(m, ws), xs, q):
  (v, (top, (first, old))) = h
  +a = L.addr(d, counter, 0)
  +b = L.addr(d, root, q)
  (v, (Equal.trans(U32, P.load(L.flush(m, ws), a), P.load(m, a), high(xs), J.untouched(ws, m, a, c), top),
    (Equal.trans(U32, P.load(L.flush(m, ws), b), P.load(m, b), head(xs, q), J.untouched(ws, m, b, r), first),
      carry(d, link, m, xs, ws, old, f))))

def descend(+d: U32, +m: W.Wasm.Bytes, +row: U32, +b: U32, +p: U32, +old: U32, n: Nat,
  vp: A.valid(d, p), +nz: {U32.is_eq(p, 0) == False{} : Bool}, ne: {U32.is_eq(p, b) == False{} : Bool},
  eq: {L.load(d, m, 7, p) == old : U32},
  tail: @+k: Nat -> A.excludes(k, d, m, R.Cursor{L.load(d, m, 6, p), old}, b)) ->
  A.excludes(n, d, m, R.Cursor{row, p}, b):
  match n:
    case 0n: Unit{}
    case 1n++k:
      +i = L.load(d, m, 6, p)
      (%Equal.sym(Bool, U32.is_eq(p, 0), False{}, nz) : A.free(_, d, p, b); (vp, ne),
        (%Equal.sym(Bool, U32.is_eq(p, 0), False{}, nz) : A.excludes(k, d, m, L.at(_, d, m, p), b)
         %Equal.sym(U32, L.load(d, m, 7, p), old, eq) : A.excludes(k, d, m, R.Cursor{i, _}, b)
         tail(k)))

def vacant(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +q: U32, +row: U32, +b: U32, +n: Nat,
  h: trail(d, 7, m, xs), +bound: N.Le(1n+U32.to_nat(high(xs)), U32.to_nat(b))) ->
  A.excludes(n, d, m, R.Cursor{row, head(xs, q)}, b):
  match xs:
    case Nil{}: base(d, m, row, b, n)
    case Con{+id, +rest}:
      (vp, (+inc, pair)) = h
      +both : S.P2({L.load(d, m, 7, U32.add(high(rest), 4)) == head(rest, id) : U32}, trail(d, 7, m, rest)) = pair
      +eq = V.fst({L.load(d, m, 7, U32.add(high(rest), 4)) == head(rest, id) : U32}, trail(d, 7, m, rest), both)
      +tail = J.second({L.load(d, m, 7, U32.add(high(rest), 4)) == head(rest, id) : U32}, trail(d, 7, m, rest), both)
      +p = U32.add(high(rest), 4)
      +lt = before(high(rest), p, b, inc, bound)
      +nz = U.pr.u32_ne_sym(0, p, strict(0, p, (%Equal.sym(Nat, U32.to_nat(p), 4n+U32.to_nat(high(rest)), inc) : N.Le(1n, _)
        N.le_zero(3n+U32.to_nat(high(rest))))))
      +same = U32.is_eq(q, id)
      split(same, A.excludes(n, d, m, R.Cursor{row, head(id <> rest, q)}, b),
        hit =>
          %Equal.sym(Bool, same, True{}, hit) : A.excludes(n, d, m, R.Cursor{row, Bool.pick(U32, _, p, head(rest, q))}, b)
          descend(d, m, row, b, p, head(rest, id), n, vp, nz, strict(p, b, bound), eq,
            +k => vacant(d, m, rest, id, L.load(d, m, 6, p), b, k, tail, lt)),
        miss =>
          %Equal.sym(Bool, same, False{}, miss) : A.excludes(n, d, m, R.Cursor{row, Bool.pick(U32, _, p, head(rest, q))}, b)
          vacant(d, m, rest, q, row, b, n, tail, lt))


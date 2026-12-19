import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Book
import ../../../Wasm/impl.bend as W
import ../../../Eval/impl.bend as Eval
import ../../Machine/routines/prims.bend as Pr
import ../../Cir/module_valid.bend as V
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../need_big.bend as N
import ../Writer/allocator.bend as A
import ../Writer/spec.bend as L
import ../Retrieval/spec.bend as R
import ../Build/columns.bend as C
import ../Build/direct.bend as D
import ../Build/spec.bend as T
import ../Build/result.bend as B
import ../Build/physical.bend as P
import ../Lookup/raw.bend as U
import ../Lookup/proof.bend as H
import ./source.bend as O
import ./epoch.bend as E
import ./bounds.bend as Q
import ./raw.bend as J

# A fresh bucket is empty or has one resident. Check resident addresses
# independently of the handle the generated lookup will return.
def resident(+im: R.Epoch, +id: U32) -> Data:
  Either<&2, &2, {id == 0 : U32},
    S.P2({U32.is_eq(id, 0) == False{} : Bool},
      S.P2(A.valid(R.stride(im), id), {R.cell(im, 1, id) == 0 : U32}))>

def empty(+n: Nat, +im: R.Epoch, +k: List<&2, Word(8n)>) ->
  {H.exact(1n+n, im, k, 0) == Some{0} : Maybe<&2, U32>}:
  {==}

def head(+n: Nat, +im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32,
  nz: {U32.is_eq(id, 0) == False{} : Bool}) ->
  {H.exact(1n+n, im, k, id) == Bool.pick(Maybe<&2, U32>, Sd.Name.is_eq(R.spelling(im, id), k),
    Some{id}, H.exact(n, im, k, R.cell(im, 1, id))) : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(id, 0), False{}, nz) :
    {Bool.pick(Maybe<&2, U32>, _, Some{0}, Bool.pick(Maybe<&2, U32>, Sd.Name.is_eq(R.spelling(im, id), k),
      Some{id}, H.exact(n, im, k, R.cell(im, 1, id)))) ==
      Bool.pick(Maybe<&2, U32>, Sd.Name.is_eq(R.spelling(im, id), k), Some{id}, H.exact(n, im, k, R.cell(im, 1, id))) : Maybe<&2, U32>}
  {==}

def pick(b: Bool, +d: U32, +id: U32, v0: A.valid(d, 0), vi: A.valid(d, id)) ->
  A.valid(d, R.handle(Bool.pick(Maybe<&2, U32>, b, Some{id}, Some{0}))):
  match b:
    case True{}: vi
    case False{}: v0

def valid(+n: Nat, +im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32, +out: U32,
  v0: A.valid(R.stride(im), 0), h: resident(im, id),
  eq: {H.exact(2n+n, im, k, id) == Some{out} : Maybe<&2, U32>}) -> A.valid(R.stride(im), out):
  match h:
    case Inl{z}:
      %eq : A.valid(R.stride(im), R.handle(_))
      %Equal.sym(U32, id, 0, z) : A.valid(R.stride(im), R.handle(H.exact(2n+n, im, k, _)))
      %Equal.sym(Maybe<&2, U32>, H.exact(2n+n, im, k, 0), Some{0}, empty(1n+n, im, k)) : A.valid(R.stride(im), R.handle(_))
      v0
    case Inr{(nz, (vi, end))}:
      +hit = Sd.Name.is_eq(R.spelling(im, id), k)
      +next = H.exact(1n+n, im, k, R.cell(im, 1, id))
      %eq : A.valid(R.stride(im), R.handle(_))
      %Equal.sym(Maybe<&2, U32>, H.exact(2n+n, im, k, id), Bool.pick(Maybe<&2, U32>, hit, Some{id}, next),
        head(1n+n, im, k, id, nz)) : A.valid(R.stride(im), R.handle(_))
      %Equal.sym(U32, R.cell(im, 1, id), 0, end) :
        A.valid(R.stride(im), R.handle(Bool.pick(Maybe<&2, U32>, hit, Some{id}, H.exact(1n+n, im, k, _))))
      %Equal.sym(Maybe<&2, U32>, H.exact(1n+n, im, k, 0), Some{0}, empty(n, im, k)) :
        A.valid(R.stride(im), R.handle(Bool.pick(Maybe<&2, U32>, hit, Some{id}, _)))
      pick(hit, R.stride(im), id, v0, vi)

def found(+n: Nat, +im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32,
  nz: {U32.is_eq(id, 0) == False{} : Bool}, sp: {R.spelling(im, id) == k : List<&2, Word(8n)>}) ->
  {H.exact(1n+n, im, k, id) == Some{id} : Maybe<&2, U32>}:
  +next = H.exact(n, im, k, R.cell(im, 1, id))
  +hit = Sd.Name.is_eq(R.spelling(im, id), k)
  %Equal.sym(Maybe<&2, U32>, H.exact(1n+n, im, k, id), Bool.pick(Maybe<&2, U32>, hit, Some{id}, next),
    head(n, im, k, id, nz)) : {_ == Some{id} : Maybe<&2, U32>}
  %Equal.sym(List<&2, Word(8n)>, R.spelling(im, id), k, sp) :
    {Bool.pick(Maybe<&2, U32>, Sd.Name.is_eq(_, k), Some{id}, next) == Some{id} : Maybe<&2, U32>}
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Pr.pr.name_eq_refl(k)) :
    {Bool.pick(Maybe<&2, U32>, _, Some{id}, next) == Some{id} : Maybe<&2, U32>}
  {==}

def pages(im: R.Epoch) -> U32:
  match im:
    case R.Epoch{_, _, pg, _, _, _, _}: pg

def checks(im: R.Epoch, +k: List<&2, Word(8n)>, +w: Nat) -> Data:
  match im:
    case R.Epoch{+d, False{}, +pg, +s, +f, +m, +ds}:
      +x : R.Epoch = R.Epoch{d, False{}, pg, s, f, m, ds}
      +b = U.home(x, k)
      S.P2(H.room(x, k, w), S.P2({List.length(&2, Word(8n), k) == 4n : Nat}, S.P2(N.Le(U.cost(), f),
        S.P2({W.Wasm.inside(pg, s, 0, 4) == True{} : Bool}, S.P2({W.Wasm.inside(pg, b, 0, 4) == True{} : Bool},
          U.sealed(x, U32.add(b, 0)))))))
    case R.Epoch{_, True{}, _, _, _, _, _}: Empty

def readable(+im: R.Epoch, +k: List<&2, Word(8n)>, +w: Nat) -> Data:
  S.P2(U.chain(32n, im, pages(im), U.directory(im, k)), checks(im, k, w))

def invoke(im: R.Epoch, +k: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  chain: U.chain(32n, im, pages(im), U.directory(im, k)), h: checks(im, k, w)) -> U.verdict(im, k):
  match im:
    case R.Epoch{+d, False{}, +pg, +s, +f, +m, +ds}:
      (fit, (len, (enough, (left, (ok, safe))))) = h
      U.lookup(d, pg, s, f, m, ds, k, w, hw, fit, len, enough, left, ok, safe, chain)
    case R.Epoch{+d, True{}, +pg, +s, +f, +m, +ds}:
      Empty.absurd(U.verdict(R.Epoch{d, True{}, pg, s, f, m, ds}, k), h)

def read(+im: R.Epoch, +k: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, h: readable(im, k, w)) ->
  U.verdict(im, k):
  (chain, rest) = h
  invoke(im, k, w, hw, chain, rest)

def present(+im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32, +w: Nat) -> Data:
  S.P2(readable(im, k, w), S.P2({U.directory(im, k) == id : U32},
    S.P2({U32.is_eq(id, 0) == False{} : Bool}, {R.spelling(im, id) == k : List<&2, Word(8n)>})))

def identify(+n: Nat, +im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32,
  directory: {U.directory(im, k) == id : U32}, +nz: {U32.is_eq(id, 0) == False{} : Bool},
  +sp: {R.spelling(im, id) == k : List<&2, Word(8n)>},
  eq: {H.exact(1n+n, im, k, U.directory(im, k)) == Some{R.slot(im, k)} : Maybe<&2, U32>}) ->
  S.P2({id == R.slot(im, k) : U32}, R.issued(im, k)):
  +r = R.slot(im, k)
  +e = Equal.trans(Maybe<&2, U32>, Some{id}, H.exact(1n+n, im, k, id), Some{r},
    Equal.sym(Maybe<&2, U32>, H.exact(1n+n, im, k, id), Some{id}, found(n, im, k, id, nz, sp)),
    (%directory : {H.exact(1n+n, im, k, _) == Some{r} : Maybe<&2, U32>}; eq))
  +same = V.some.inj(U32, id, r, e)
  (same, (%same : {U32.is_eq(_, 0) == False{} : Bool}; nz),
    (%same : {R.spelling(im, _) == k : List<&2, Word(8n)>}; sp))

def issue(+im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  h: present(im, k, id, w)) -> S.P2({id == R.slot(im, k) : U32}, R.issued(im, k)):
  (ok, (dir, (nz, sp))) = h
  identify(31n, im, k, id, dir, nz, sp, U.fst({H.exact(32n, im, k, U.directory(im, k)) == Some{R.slot(im, k)} : Maybe<&2, U32>},
    R.prepared(im, k), read(im, k, w, hw, ok)))

def source(+im: R.Epoch, paths: List<&2, D.HashPath>, es: List<&2, R.Change<im>>, +w: Nat,
  +pg: U32, end: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  match paths es:
    case Nil{} Nil{}: Unit
    case Con{+p, rest} Con{R.Change.insert{+e}, more}:
      +at = U32.sub(end, 4)
      +d = R.stride(im)
      +id = D.slot(d, m)
      S.P2({T.row(at) == L.index(im, e) : U32},
        S.P2(present(im, R.name(R.body(im, e)), id, w),
          source(im, rest, more, w, pg, at, id, D.next(d, pg, at, prev, m, p))))
    case _ _: Empty

def attach(+im: R.Epoch, +paths: List<&2, D.HashPath>, +es: List<&2, R.Change<im>>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes,
  h: source(im, paths, es, w, pg, end, prev, m)) ->
  O.arena(im, paths, es, pg, end, prev, m):
  match paths es:
    case Nil{} Nil{}: Unit{}
    case Con{+p, +rest} Con{R.Change.insert{+e}, +more}:
      (row, (live, chain)) = h
      +at = U32.sub(end, 4)
      +d = R.stride(im)
      +id = D.slot(d, m)
      +k = R.name(R.body(im, e))
      +q = issue(im, k, id, w, hw, live)
      (row, U.fst({id == R.slot(im, k) : U32}, R.issued(im, k), q),
        U.snd({id == R.slot(im, k) : U32}, R.issued(im, k), q),
        attach(im, rest, more, w, hw, pg, at, id, D.next(d, pg, at, prev, m, p), chain))
    case Nil{} Con{_, _}: h
    case Con{_, _} Nil{}: h
    case Con{_, _} Con{R.Change.delete{_}, _}: h
    case Con{_, _} Con{R.Change.replace{_}, _}: h

def lookup(+width: Nat, +hw: {width == Z.H.W(32n) : Nat}, +d: U32, +pg: U32, +scratch: U32, +budget: Nat,
  +ds: List<&2, Book.Def>, +end: U32, +ws: List<&2, L.Store>, +paths: List<&2, D.HashPath>,
  +xs: List<&2, R.Entry<P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths)>>,
  +key: List<&2, Word(8n)>, +fuel: Nat, +shape: C.shape(d), staged: E.staged(width, hw, d, ws),
  limit: Q.inclusive(d, end), guards: D.direct(paths, d, pg, end, 0, J.start(ws)),
  enough: N.Le(T.cost(D.rounds(paths, d, pg, end, 0, J.start(ws))), fuel),
  query: readable(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), key, width),
  chain: resident(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths),
    U.directory(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), key)),
  entries: source(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), paths,
    L.seed(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), xs, []), width, pg, end, 0, J.start(ws))) ->
  B.result(B.execute(d, False{}, pg, end, J.start(ws), fuel), d, False{}, scratch, budget, ds, key,
    Eval.Book.get(R.book(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), xs), key)):
  (_, (_, (_, (_, v0)))) = shape
  +m = J.start(ws)
  +im = P.image(d, pg, scratch, budget, ds, end, m, paths)
  +b = U.directory(im, key)
  +id = R.slot(im, key)
  +r = read(im, key, width, hw, query)
  +v = valid(30n, im, key, b, id, v0, chain,
    U.fst({H.exact(32n, im, key, b) == Some{id} : Maybe<&2, U32>}, R.prepared(im, key), r))
  O.lookup(width, hw, d, pg, scratch, budget, ds, end, ws, paths, xs, key, fuel, shape, staged, limit,
    guards, enough, U.snd({H.exact(32n, im, key, b) == Some{id} : Maybe<&2, U32>}, R.prepared(im, key), r),
    v, attach(im, paths, L.seed(im, xs, []), width, hw, pg, end, 0, m, entries))

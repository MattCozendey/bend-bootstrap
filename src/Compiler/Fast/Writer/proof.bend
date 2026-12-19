import Base
import ../Native/spec.bend as V
import ../../Cir/simulation_memory_bytes.bend as Y
import ../Packed/proof.bend as PP
import ../../../Book/impl.bend as B
import ../../../Eval/impl.bend as E
import ../../../Shared/shared.bend as S
import ../../../Wasm/impl.bend as W
import ../Index/impl.bend as I
import ../Index/spec.bend as IS
import ../State/impl.bend as St
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../Retrieval/spec.bend as R
import ../../Cir/simulation_steps.bend as Steps

import ../Retrieval/proof.bend as RP
import ../Index/proof.bend as J
import ../State/spec.bend as Ref
import ../../Machine/prims/impl.bend as Pr
import ../../Machine/image/impl.bend as T
import ../../Machine/shared.bend as K
import ./spec.bend as L

def project(ds: List<&2, B.Def>, key: List<&2, Word(8n)>) -> List<&2, B.Def>:
  J.part(ds, J.Router.exact{key}, [True{}])

def first(ds: List<&2, B.Def>, key: List<&2, Word(8n)>) -> Data:
  match ds:
    case Nil{}: Unit
    case Con{d, _}: {I.name(d) == key : List<&2, Word(8n)>}

def chain(+im: R.Epoch, +m: W.Wasm.Bytes, +c: R.Cursor, ds: List<&2, B.Def>) -> Data:
  match ds:
    case Nil{}: {c == R.Cursor{0, 0} : R.Cursor}
    case Con{d, rest}:
      Steps.P2({R.decode(im, R.row(c)) == Some{d} : Maybe<B.Def>},
        chain(im, m, L.below(R.stride(im), m, c), rest))

def flag(b: Bool) -> {J.same([True{}], [b]) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def head_case(b: Bool, +d: B.Def, +key: List<&2, Word(8n)>, +rest: List<&2, B.Def>, h: first(rest, key)) ->
  {S.Name.is_eq(I.name(d), key) == b : Bool} -> first(J.keep(b, d, rest), key):
  match b:
    case False{}: _ => h
    case True{}: e => Pr.p.name_eq_ok(I.name(d), key, e)

def head(+ds: List<&2, B.Def>, +key: List<&2, Word(8n)>) -> first(project(ds, key), key):
  match ds:
    case Nil{}: Unit{}
    case Con{+d, +rest}:
      +b = S.Name.is_eq(I.name(d), key)
      %Equal.sym(Bool, J.same([True{}], [b]), b, flag(b)) :
        first(J.keep(_, d, project(rest, key)), key)
      head_case(b, d, key, project(rest, key), head(rest, key), {==})

def projected(+ds: List<&2, B.Def>, +e: St.Edit, +key: List<&2, Word(8n)>) ->
  {project(Ref.Book.apply(ds, e), key) == Ref.Book.select(S.Name.is_eq(I.target(e), key),
    Ref.Book.apply(project(ds, key), e), project(ds, key)) : List<&2, B.Def>}:
  +b = S.Name.is_eq(I.target(e), key)
  %flag(b) :
    {project(Ref.Book.apply(ds, e), key) == Ref.Book.select(_, Ref.Book.apply(project(ds, key), e),
       project(ds, key)) : List<&2, B.Def>}
  J.apply_part(e, ds, J.Router.exact{key}, [True{}])

def carry(+im: R.Epoch, +ds: List<&2, B.Def>, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes, +c: R.Cursor,
  f: L.frame(List.length(&2, B.Def, ds), R.stride(im), m, w, c),
  h: chain(im, m, c, ds)) -> chain(im, w, c, ds):
  match ds:
    case Nil{}: h
    case Con{+d, +rest}:
      (eq, later) = f
      (hit, tail) = h
      +s = R.stride(im)
      (hit, (%Equal.sym(R.Cursor, L.below(s, w, c), L.below(s, m, c), eq) :
        chain(im, w, _, rest); carry(im, rest, m, w, L.below(s, m, c), later, tail)))

def nonzero(+im: R.Epoch, +i: U32, +d: B.Def, +hit: {R.decode(im, i) == Some{d} : Maybe<B.Def>}) ->
  {U32.is_eq(i, 0) == False{} : Bool}:
  +test = U32.is_eq(i, 0)
  K.bool.case(test, {test == False{} : Bool},
    h =>
      +bad = Equal.trans(Maybe<B.Def>, None{}, R.decode(im, 0), Some{d},
        Equal.sym(Maybe<B.Def>, R.decode(im, 0), None{}, RP.zero(im)),
        (%T.img.u32.eq_ok(i, 0, h) : {R.decode(im, _) == Some{d} : Maybe<B.Def>}; hit))
      Empty.absurd({test == False{} : Bool},
        {(%bad : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&1, B.Def> -> Type}(_); Unit{}) : Empty}),
    h => h)

def same(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +q: List<&2, Word(8n)>,
  ha: {a == q : List<&2, Word(8n)>}, hb: {S.Name.is_eq(b, q) == True{} : Bool}) ->
  {S.Name.is_eq(a, b) == True{} : Bool}:
  +eq = Equal.trans(List<&2, Word(8n)>, a, q, b, ha,
    Equal.sym(List<&2, Word(8n)>, b, q, Pr.p.name_eq_ok(b, q, hb)))
  %eq : {S.Name.is_eq(a, _) == True{} : Bool}
  T.st.tr.name.eq.refl(a)

def push(+im: R.Epoch, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes, +c: R.Cursor, +next: R.Cursor,
  +ds: List<&2, B.Def>, +x: R.Entry<im>, h: chain(im, m, c, ds),
  f: L.delta(True{}, im, m, w, c, next, R.Change.insert{x})) ->
  chain(im, w, next, R.body(im, x) <> ds):
  match x:
    case R.Entry{+i, +d, +stored}:
      (eq, pair) = f
      (below, keep) = pair
      +s = R.stride(im)
      ((%Equal.sym(U32, R.row(next), i, eq) : {R.decode(im, _) == Some{d} : Maybe<B.Def>}; stored),
       (%Equal.sym(R.Cursor, L.below(s, w, next), c, below) : chain(im, w, _, ds);
         carry(im, ds, m, w, c, keep(List.length(&2, B.Def, ds)), h)))

def pop(+im: R.Epoch, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes, +c: R.Cursor, +next: R.Cursor,
  +ds: List<&2, B.Def>, +k: List<&2, Word(8n)>, +key: List<&2, Word(8n)>,
  h: chain(im, m, c, ds), a: first(ds, key), b: {S.Name.is_eq(k, key) == True{} : Bool},
  f: L.delta(True{}, im, m, w, c, next, R.Change.delete{k})) ->
  chain(im, w, next, Ref.Book.patch(ds, k, [])):
  match ds:
    case Nil{}:
      (eq, _) = f
      Equal.trans(R.Cursor, next, L.below(R.stride(im), m, c), R.Cursor{0, 0}, eq,
        Equal.cong(R.Cursor, R.Cursor, cur => L.below(R.stride(im), m, cur), c, R.Cursor{0, 0}, h))
    case Con{B.Def{+q, +t, +v, +o}, +rest}:
      (_, tail) = h
      (eq, keep) = f
      +p = L.below(R.stride(im), m, c)
      %Equal.sym(Bool, S.Name.is_eq(q, k), True{}, same(q, k, key, a, b)) :
        chain(im, w, next, Ref.Book.select(_, rest, B.Def{q, t, v, o} <> Ref.Book.patch(rest, k, [])))
      %Equal.sym(R.Cursor, next, p, eq) : chain(im, w, _, rest)
      carry(im, rest, m, w, p, keep(List.length(&2, B.Def, rest)), tail)

def second(-A: Data, -B: Data, p: Steps.P2(A, B)) -> B:
  (_, x) = p
  x

def replace(+im: R.Epoch, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes, +c: R.Cursor, +next: R.Cursor,
  +ds: List<&2, B.Def>, +x: R.Entry<im>, +key: List<&2, Word(8n)>,
  h: chain(im, m, c, ds), a: first(ds, key), b: {S.Name.is_eq(R.name(R.body(im, x)), key) == True{} : Bool},
  f: L.delta(True{}, im, m, w, c, next, R.Change.replace{x})) ->
  chain(im, w, next, Ref.Book.apply(ds, St.Edit.replace{R.body(im, x)})):
  match ds x:
    case Nil{} R.Entry{+i, B.Def{_, _, _, _}, _}:
      (eq, _) = f
      Equal.trans(R.Cursor, next, L.overwrite(U32.is_eq(R.row(c), 0), c, i), R.Cursor{0, 0}, eq,
        Equal.cong(R.Cursor, R.Cursor, cur => L.overwrite(U32.is_eq(R.row(cur), 0), cur, i), c, R.Cursor{0, 0}, h))
    case Con{B.Def{+q, +t, +v, +o}, +rest} R.Entry{+i, B.Def{+k, +u, +x1, +y}, +stored}:
      (+old, _) = h
      (eq, keep) = f
      +d : B.Def = B.Def{q, t, v, o}
      +new : B.Def = B.Def{k, u, x1, y}
      +target : R.Cursor = R.Cursor{i, L.link(c)}
      +updated = Equal.trans(R.Cursor, next, L.overwrite(U32.is_eq(R.row(c), 0), c, i), target, eq,
        Equal.cong(Bool, R.Cursor, b1 => L.overwrite(b1, c, i), U32.is_eq(R.row(c), 0), False{},
          nonzero(im, R.row(c), d, old)))
      +moved = carry(im, d <> rest, m, w, c, keep(1n+List.length(&2, B.Def, rest)), h)
      %Equal.sym(Bool, S.Name.is_eq(q, k), True{}, same(q, k, key, a, b)) :
        chain(im, w, next, Ref.Book.select(_, new <> rest, d <> Ref.Book.patch(rest, k, [new])))
      %Equal.sym(R.Cursor, next, target, updated) : chain(im, w, _, new <> rest)
      (stored, second({R.decode(im, R.row(c)) == Some{d} : Maybe<B.Def>},
        chain(im, w, L.below(R.stride(im), w, c), rest), moved))

def one(hit: Bool, +im: R.Epoch, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes, +c: R.Cursor, +next: R.Cursor,
  +ds: List<&2, B.Def>, +e: R.Change<im>, +key: List<&2, Word(8n)>,
  h: chain(im, m, c, ds), a: first(ds, key), b: {S.Name.is_eq(I.target(R.edit(im, e)), key) == hit : Bool},
  f: L.delta(hit, im, m, w, c, next, e)) ->
  chain(im, w, next, Ref.Book.select(hit, Ref.Book.apply(ds, R.edit(im, e)), ds)):
  match hit:
    case False{}:
      (eq, keep) = f
      %Equal.sym(R.Cursor, next, c, eq) : chain(im, w, _, ds)
      carry(im, ds, m, w, c, keep(List.length(&2, B.Def, ds)), h)
    case True{}:
      match e:
        case R.Change.insert{x}: push(im, m, w, c, next, ds, x, h, f)
        case R.Change.delete{k}: pop(im, m, w, c, next, ds, k, key, h, a, b, f)
        case R.Change.replace{R.Entry{i, B.Def{k, t, v, o}, stored}}:
          replace(im, m, w, c, next, ds, R.Entry{i, B.Def{k, t, v, o}, stored}, key, h, a, b, f)

def identity(hit: Bool, +im: R.Epoch, +k: List<&2, Word(8n)>, +key: List<&2, Word(8n)>,
  +live: R.issued(im, k), +ok: R.prepared(im, key)) ->
  {S.Name.is_eq(k, key) == hit : Bool} ->
  {U32.is_eq(R.slot(im, k), R.slot(im, key)) == hit : Bool}:
  match hit:
    case True{}:
      h => T.img.u32.eq_of(R.slot(im, k), R.slot(im, key),
        Equal.cong(List<&2, Word(8n)>, U32, x => R.slot(im, x), k, key, Pr.p.name_eq_ok(k, key, h)))
    case False{}:
      h => RP.distinct(U32.is_eq(R.slot(im, k), R.slot(im, key)), im, k, key, live, ok, h, {==})

def dispatch(empty: Bool, +im: R.Epoch, +k: List<&2, Word(8n)>, +key: List<&2, Word(8n)>,
  +a: R.prepared(im, k), +b: R.prepared(im, key)) ->
  {U32.is_eq(R.slot(im, k), 0) == empty : Bool} ->
  {Bool.pick(Bool, empty, S.Name.is_eq(k, key), U32.is_eq(R.slot(im, k), R.slot(im, key))) ==
    S.Name.is_eq(k, key) : Bool}:
  match empty:
    case True{}: _ => {==}
    case False{}:
      (_, witness) = a
      +nz => identity(S.Name.is_eq(k, key), im, k, key, (nz, RP.owner(im, k, witness, nz)), b, {==})

def out(+m: W.Wasm.Bytes, +a: U32, +v: U32, +q: U32, +apart: Y.Disj4(q, a)) ->
  {P.load(W.Wasm.write32(m, a, v), q) == P.load(m, q) : U32}:
  +w = W.Wasm.write32(m, a, v)
  Equal.trans(U32, P.load(w, q), Y.V32(w, q), P.load(m, q), PP.value(w, q),
    Equal.trans(U32, Y.V32(w, q), Y.V32(m, q), P.load(m, q), Y.V32.out32(m, a, v, q, apart),
      Equal.sym(U32, P.load(m, q), Y.V32(m, q), PP.value(m, q))))

def written(+m: W.Wasm.Bytes, +p: U32, +x: U32, +a: U32, +v: U32,
  eq: Steps.P2({p == a : U32}, {x == v : U32})) ->
  {P.load(W.Wasm.write32(m, p, x), a) == v : U32}:
  (loc, val) = eq
  +w = W.Wasm.write32(m, p, x)
  %loc : {P.load(w, _) == v : U32}
  %val : {P.load(w, p) == _ : U32}
  Equal.trans(U32, P.load(w, p), Y.V32(w, p), x, PP.value(w, p), Y.V32.same(m, p, x))

def reached(+stores: List<&2, L.Store>, +m: W.Wasm.Bytes, +a: U32, +v: U32,
  h: L.reaches(m, stores, a, v)) -> {P.load(L.flush(m, stores), a) == v : U32}:
  match stores:
    case Nil{}: h
    case Con{L.Store{+p, +x}, +rest}:
      match h:
        case Inl{eq}: written(L.flush(m, rest), p, x, a, v, eq)
        case Inr{more}:
          (apart, ih) = more
          +prev = L.flush(m, rest)
          Equal.trans(U32, P.load(W.Wasm.write32(prev, p, x), a), P.load(prev, a), v,
            out(prev, p, x, a, apart), reached(rest, m, a, v, ih))

def untouched(+stores: List<&2, L.Store>, +m: W.Wasm.Bytes, +a: U32,
  h: L.disjoint(stores, a)) -> {P.load(L.flush(m, stores), a) == P.load(m, a) : U32}:
  match stores:
    case Nil{}: {==}
    case Con{L.Store{+p, +x}, +rest}:
      (apart, ih) = h
      +prev = L.flush(m, rest)
      Equal.trans(U32, P.load(W.Wasm.write32(prev, p, x), a), P.load(prev, a), P.load(m, a),
        out(prev, p, x, a, apart), untouched(rest, m, a, ih))

def pair(+x: U32, +y: U32, +c: R.Cursor, ex: {x == R.row(c) : U32}, ey: {y == L.link(c) : U32}) ->
  {R.Cursor{x, y} == c : R.Cursor}:
  match c:
    case R.Cursor{row, link}:
      %ex : {R.Cursor{x, y} == R.Cursor{_, link} : R.Cursor}
      %ey : {R.Cursor{x, y} == R.Cursor{x, _} : R.Cursor}
      {==}

def pointed(+d: U32, +m: W.Wasm.Bytes, +stores: List<&2, L.Store>, +col: U32, +i: U32, +c: R.Cursor,
  h: L.points(d, m, stores, col, i, c)) ->
  {R.Cursor{L.load(d, L.flush(m, stores), col, i), L.load(d, L.flush(m, stores), U32.inc(col), i)} == c : R.Cursor}:
  (a, b) = h
  +w = L.flush(m, stores)
  pair(L.load(d, w, col, i), L.load(d, w, U32.inc(col), i), c,
    reached(stores, m, L.addr(d, col, i), R.row(c), a),
    reached(stores, m, L.addr(d, U32.inc(col), i), L.link(c), b))

def saved(end: Bool, +d: U32, +m: W.Wasm.Bytes, +stores: List<&2, L.Store>, +p: U32, +c: R.Cursor,
  h: L.saved(end, d, m, stores, p, c)) -> {L.at(end, d, L.flush(m, stores), p) == c : R.Cursor}:
  match end:
    case True{}: h
    case False{}: pointed(d, m, stores, 6, p, c, h)

def outside(end: Bool, +d: U32, +m: W.Wasm.Bytes, +stores: List<&2, L.Store>, +p: U32,
  h: L.outside(end, d, stores, p)) -> {L.at(end, d, L.flush(m, stores), p) == L.at(end, d, m, p) : R.Cursor}:
  match end:
    case True{}: {==}
    case False{}:
      (a, b) = h
      +w = L.flush(m, stores)
      pair(L.load(d, w, 6, p), L.load(d, w, 7, p), R.Cursor{L.load(d, m, 6, p), L.load(d, m, 7, p)},
        untouched(stores, m, L.addr(d, 6, p), a), untouched(stores, m, L.addr(d, 7, p), b))

def separated(n: Nat, +d: U32, +m: W.Wasm.Bytes, +stores: List<&2, L.Store>, +c: R.Cursor,
  h: L.separate(n, d, m, stores, c)) -> L.frame(n, d, m, L.flush(m, stores), c):
  match n:
    case 0n: Unit{}
    case 1n+i:
      (a, b) = h
      +p = L.link(c)
      (outside(U32.is_eq(p, 0), d, m, stores, p, a), separated(i, d, m, stores, L.below(d, m, c), b))

def effect(hit: Bool, +im: R.Epoch, +m: W.Wasm.Bytes, +stores: List<&2, L.Store>,
  +id: U32, +c: R.Cursor, +p: U32, +e: R.Change<im>, h: L.layout(hit, im, m, stores, id, c, p, e)) ->
  L.delta(hit, im, m, L.flush(m, stores), c, L.root(R.stride(im), L.flush(m, stores), id), e):
  match hit e:
    case False{} _:
      (root, keep) = h
      +d = R.stride(im)
      (pointed(d, m, stores, 4, id, c, root), +n => separated(n, d, m, stores, c, keep(n)))
    case True{} R.Change.insert{+x}:
      (root, more) = h
      (prior, keep) = more
      +d = R.stride(im)
      +w = L.flush(m, stores)
      +i = L.index(im, x)
      +next = L.root(d, w, id)
      +eq = pointed(d, m, stores, 4, id, R.Cursor{i, p}, root)
      (Equal.cong(R.Cursor, U32, z => R.row(z), next, R.Cursor{i, p}, eq),
        ((%Equal.sym(R.Cursor, next, R.Cursor{i, p}, eq) : {L.below(d, w, _) == c : R.Cursor};
          saved(U32.is_eq(p, 0), d, m, stores, p, c, prior)),
          +n => separated(n, d, m, stores, c, keep(n))))
    case True{} R.Change.replace{+x}:
      (root, keep) = h
      +d = R.stride(im)
      +next = L.overwrite(U32.is_eq(R.row(c), 0), c, L.index(im, x))
      (pointed(d, m, stores, 4, id, next, root), +n => separated(n, d, m, stores, c, keep(n)))
    case True{} R.Change.delete{_}:
      (root, keep) = h
      +d = R.stride(im)
      +next = L.below(d, m, c)
      (pointed(d, m, stores, 4, id, next, root), +n => separated(n, d, m, stores, next, keep(n)))

def run(+im: R.Epoch, +key: List<&2, Word(8n)>, +es: List<&2, R.Change<im>>,
  +m: W.Wasm.Bytes, +ds: List<&2, B.Def>, +cuts: List<&2, L.Batch>,
  +ready: R.prepared(im, key), before: chain(im, m, L.focus(im, m, key), project(ds, key)),
  writes: L.trace(im, key, m, es, cuts)) ->
  chain(im, R.bytes(im), L.focus(im, R.bytes(im), key), project(IS.edited(R.edits(im, es), ds), key)):
  match es cuts:
    case Nil{} Nil{}:
      %writes : chain(im, _, L.focus(im, _, key), project(ds, key))
      before
    case Con{+e, +rest} Con{L.Batch{+pos, +stores}, +more}:
      (own, pair) = writes
      (raw, next) = pair
      +w = L.flush(m, stores)
      +act = R.edit(im, e)
      +xs = project(ds, key)
      +b = S.Name.is_eq(I.target(act), key)
      +p = L.focus(im, m, key)
      +q = L.focus(im, w, key)
      +target = I.target(act)
      f : L.delta(b, im, m, w, p, q, e) = (%dispatch(U32.is_eq(R.slot(im, target), 0), im, target, key, own, ready, {==}) :
        L.delta(_, im, m, w, p, q, e); effect(L.routed(im, target, key), im, m, stores, R.slot(im, key), p, pos, e, raw))
      run(im, key, rest, w, Ref.Book.apply(ds, act), more, ready,
        (%Equal.sym(List<&2, B.Def>, project(Ref.Book.apply(ds, act), key),
            Ref.Book.select(b, Ref.Book.apply(xs, act), xs), projected(ds, act, key)) :
          chain(im, w, L.focus(im, w, key), _);
          one(b, im, m, w, L.focus(im, m, key), L.focus(im, w, key), xs, e, key, before, head(ds, key), {==}, f)), next)
    case Nil{} Con{_, _}:
      Empty.absurd(chain(im, R.bytes(im), L.focus(im, R.bytes(im), key), project(ds, key)), writes)
    case Con{e, rest} Nil{}:
      Empty.absurd(chain(im, R.bytes(im), L.focus(im, R.bytes(im), key),
        project(IS.edited(R.edits(im, e <> rest), ds), key)), writes)

def seeded(+im: R.Epoch, +xs: List<&2, R.Entry<im>>, +es: List<&2, R.Change<im>>) ->
  {IS.edited(R.edits(im, L.seed(im, xs, es)), []) ==
    IS.edited(R.edits(im, es), R.book(im, xs)) : List<&2, B.Def>}:
  match xs:
    case Nil{}: {==}
    case Con{e, rest}: seeded(im, rest, R.Change.insert{e} <> es)

def read(+im: R.Epoch, +m: W.Wasm.Bytes, +c: R.Cursor, +ds: List<&2, B.Def>, +key: List<&2, Word(8n)>,
  a: first(ds, key), h: chain(im, m, c, ds)) ->
  {R.decode(im, R.row(c)) == E.Book.get(ds, key) : Maybe<B.Def>}:
  match ds:
    case Nil{}:
      %Equal.sym(R.Cursor, c, R.Cursor{0, 0}, h) : {R.decode(im, R.row(_)) == None{} : Maybe<B.Def>}
      RP.zero(im)
    case Con{B.Def{+k, +t, +v, +o}, +rest}:
      (found, _) = h
      +d : B.Def = B.Def{k, t, v, o}
      %Equal.sym(Bool, S.Name.is_eq(k, key), True{},
        (%a : {S.Name.is_eq(k, _) == True{} : Bool}; T.st.tr.name.eq.refl(k))) :
        {R.decode(im, R.row(c)) == E.Book.get.if(_, d, E.Book.get(rest, key)) : Maybe<B.Def>}
      found

def L.read_from_writes(im, xs, edits, key, start, cuts, ready, empty, writes):
  +es = L.seed(im, xs, edits)
  +ds = IS.edited(R.edits(im, es), [])
  +ys = IS.edited(R.edits(im, edits), R.book(im, xs))
  +m = R.bytes(im)
  +c = L.focus(im, m, key)
  +direct = read(im, m, c, project(ds, key), key, head(ds, key), run(im, key, es, start, [], cuts, ready, empty, writes))
  +dir : J.Router = J.Router.exact{key}
  +same = Equal.cong(Bool, List<&2, Bool>, x => [x], S.Name.is_eq(key, key), True{}, T.st.tr.name.eq.refl(key))
  Equal.trans(Maybe<B.Def>, R.decode(im, R.row(c)), E.Book.get(project(ds, key), key), E.Book.get(ys, key), direct,
    Equal.trans(Maybe<B.Def>, E.Book.get(project(ds, key), key), E.Book.get(ds, key), E.Book.get(ys, key),
      (%same : {E.Book.get(J.part(ds, dir, _), key) == E.Book.get(ds, key) : Maybe<B.Def>}; J.lookup(ds, dir, key)),
      Equal.cong(List<&2, B.Def>, Maybe<B.Def>, zs => E.Book.get(zs, key), ds, ys, seeded(im, xs, edits))))

def L.prepared_from_writes(im, xs, edits, key, start, cuts, ready, empty, writes, ts, fs, at, k, ls, r, stk,
  loc, cs, pg, lim, gs, site, input, fits):
  +id = R.cell(im, 9, at)
  +addr = N.col(R.stride(im), 9)
  +base = N.col(R.stride(im), 4)
  +bound = Equal.trans(Bool, W.Wasm.inside(pg, id, base, 4), W.Wasm.inside(pg, R.slot(im, key), base, 4), True{},
    Equal.cong(U32, Bool, x => W.Wasm.inside(pg, x, base, 4), id, R.slot(im, key), site), fits)
  +answer = R.cell(im, 4, id)
  (answer, (Equal.trans(Maybe<B.Def>, R.decode(im, answer), R.decode(im, R.cell(im, 4, R.slot(im, key))),
    E.Book.get(IS.edited(R.edits(im, edits), R.book(im, xs)), key),
    Equal.cong(U32, Maybe<B.Def>, x => R.decode(im, R.cell(im, 4, x)), id, R.slot(im, key), site),
    L.read_from_writes(im, xs, edits, key, start, cuts, ready, empty, writes)),
    V.resolve(ts, fs, addr, base, at, k, ls, r, stk, loc, cs, pg, lim, gs, R.bytes(im), input, bound)))

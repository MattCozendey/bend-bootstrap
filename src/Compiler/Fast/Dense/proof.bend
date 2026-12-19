import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../../Machine/image/impl.bend as T
import ../Names/impl.bend as P
import ../Binding/proof.bend as BP
import ../State/impl.bend as S
import ../State/spec.bend as B
import ../Index/directory.bend as D
import ../Index/impl.bend as I
import ../Index/spec.bend as IS
import ../Index/proof.bend as J
import ./impl.bend as H
import ./spec.bend as L

def drop(n: Nat, xs: List<&2, Bool>) -> List<&2, Bool>:
  match n:
    case 0n:
      xs
    case 1n+k:
      match xs:
        case Nil{}:
          []
        case Con{_, rest}:
          drop(k, rest)

def head(xs: List<&2, Bool>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{b, _}:
      b

def tail(xs: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      []
    case Con{_, rest}:
      rest

def step(+n: Nat, +xs: List<&2, Bool>) ->
  {drop(1n+n, xs) == tail(drop(n, xs)) : List<&2, Bool>}:
  match n:
    case 0n:
      match xs:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
    case 1n+k:
      match xs:
        case Nil{}:
          {==}
        case Con{_, rest}:
          step(k, rest)

def stripped(+n: Nat, +w: Word(n), +acc: List<&2, Bool>) ->
  {drop(n, H.digits(n, w, acc)) == acc : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      match w:
        case WCon{+b, +r}:
          +xs = H.digits(k, r, b <> acc)
          Equal.trans(List<&2, Bool>, drop(1n+k, xs), tail(drop(k, xs)), acc, step(k, xs),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, z => tail(z), drop(k, xs), b <> acc, stripped(k, r, b <> acc)))

def inject(+n: Nat, +u: Word(n), +v: Word(n), +a: List<&2, Bool>, +b: List<&2, Bool>) ->
  {H.digits(n, u, a) == H.digits(n, v, b) : List<&2, Bool>} -> {u == v : Word(n)}:
  match n:
    case 0n:
      match u v:
        case WNil{} WNil{}:
          _ => {==}
    case 1n+k:
      match u v:
        case WCon{+x, +r} WCon{+y, +t}:
          +e =>
            +xs = H.digits(k, r, x <> a)
            +ys = H.digits(k, t, y <> b)
            +h = Equal.trans(List<&2, Bool>, x <> a, drop(k, xs), y <> b,
              Equal.sym(List<&2, Bool>, drop(k, xs), x <> a, stripped(k, r, x <> a)),
              (%Equal.sym(List<&2, Bool>, xs, ys, e) : {drop(k, _) == y <> b : List<&2, Bool>}; stripped(k, t, y <> b)))
            %Equal.cong(List<&2, Bool>, Bool, z => head(z), x <> a, y <> b, h) :
              {WCon{x, r} == WCon{_, t} : Word(1n+k)}
            Equal.cong(Word(k), Word(1n+k), z => WCon{x, z}, r, t, inject(k, r, t, x <> a, y <> b, e))

def distinct(+n: Nat, +w: Word(n), +b: Bool, +xs: List<&2, Bool>) ->
  {J.same(H.digits(n, w, b <> xs), []) == False{} : Bool}:
  match n:
    case 0n:
      match b:
        case False{}:
          {==}
        case True{}:
          {==}
    case 1n+k:
      match w:
        case WCon{c, r}:
          distinct(k, r, c, b <> xs)

def issued(+id: U32, r: Maybe<&2, U32>) ->
  {J.same(H.path(id), H.route(r)) == True{} : Bool} -> {r == Some{id} : Maybe<&2, U32>}:
  match id:
    case U32{WCon{+b, +w}}:
      match r:
        case None{}:
              e => Empty.absurd({None{} == Some{U32{WCon{b, w}}} : Maybe<&2, U32>},
                {(%Equal.trans(Bool, False{}, J.same(H.digits(31n, w, [b]), []), True{},
                  Equal.sym(Bool, J.same(H.digits(31n, w, [b]), []), False{}, distinct(31n, w, b, [])), e) :
                  {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Some{U32{+v}}:
          e => Equal.cong(Word(32n), Maybe<&2, U32>, z => Some{U32{z}}, v, WCon{b, w},
            Equal.sym(Word(32n), WCon{b, w}, v, inject(32n, WCon{b, w}, v, [], [], J.equal(H.digits(32n, WCon{b, w}, []), H.digits(32n, v, []), e))))

def spelling(r: Maybe<P.Cached>) -> List<&2, Word(8n)>:
  match r:
    case None{}:
      []
    case Some{P.Cached{_, k}}:
      k

def recovered(+src: List<&2, Bk.Def>, +end: U32, +pool: P.Pool, +id: U32, +key: List<&2, Word(8n)>,
  +built: {P.Pool.from(src, end) == Some{pool} : Maybe<P.Pool>},
  hit: {P.Pool.id(pool, key) == Some{id} : Maybe<&2, U32>}) ->
  {spelling(P.Pool.resolve(pool, id)) == key : List<&2, Word(8n)>}:
  +dir = D.build(src)
  Equal.cong(Maybe<P.Cached>, List<&2, Word(8n)>, r => spelling(r), P.Pool.resolve(pool, id),
    Some{P.Cached{D.hash(key), key}}, BP.resolved(pool, end, id, key,
      (%built : BP.good(_, end, key); BP.all(src, Some{P.empty(dir, end)}, end, key, BP.start(dir, end, key))), hit))

def visible(b: Bool, +src: List<&2, Bk.Def>, +end: U32, +pool: P.Pool, +id: U32, +key: List<&2, Word(8n)>,
  +built: {P.Pool.from(src, end) == Some{pool} : Maybe<P.Pool>},
  +hit: {P.Pool.id(pool, key) == Some{id} : Maybe<&2, U32>},
  +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, +xs: List<&2, Bk.Def>) ->
  {J.belongs(J.Router.dense{pool}, H.path(id), k) == b : Bool} ->
  {H.top(xs) == El.Book.get(xs, key) : Maybe<Bk.Def>} ->
  {H.top(J.keep(b, Bk.Def{k, T, v, o}, xs)) == El.Book.get(J.keep(b, Bk.Def{k, T, v, o}, xs), key) : Maybe<Bk.Def>}:
  match b:
    case False{}:
      _ => ih => ih
    case True{}:
      e => _ =>
        +z = spelling(P.Pool.resolve(pool, id))
        +a = recovered(src, end, pool, id, k, built, issued(id, P.Pool.id(pool, k), e))
        +eq = Equal.trans(List<&2, Word(8n)>, k, z, key,
          Equal.sym(List<&2, Word(8n)>, z, k, a), recovered(src, end, pool, id, key, built, hit))
        +d : Bk.Def = Bk.Def{k, T, v, o}
        %Equal.sym(Bool, Sd.Name.is_eq(k, key), True{},
          (%eq : {Sd.Name.is_eq(k, _) == True{} : Bool}; T.st.tr.name.eq.refl(k))) :
          {Some{d} == El.Book.get.if(_, d, El.Book.get(xs, key)) : Maybe<Bk.Def>}
        {==}

def first(ds: List<&2, Bk.Def>, +src: List<&2, Bk.Def>, +end: U32, +pool: P.Pool, +id: U32, +key: List<&2, Word(8n)>,
  +built: {P.Pool.from(src, end) == Some{pool} : Maybe<P.Pool>},
  +hit: {P.Pool.id(pool, key) == Some{id} : Maybe<&2, U32>}) ->
  {H.top(J.part(ds, J.Router.dense{pool}, H.path(id))) ==
    El.Book.get(J.part(ds, J.Router.dense{pool}, H.path(id)), key) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +dir : J.Router = J.Router.dense{pool}
      visible(J.belongs(dir, H.path(id), k), src, end, pool, id, key, built, hit, k, T, v, o,
        J.part(rest, dir, H.path(id)), {==}, first(rest, src, end, pool, id, key, built, hit))

def nonempty(+id: U32) -> {J.same(H.path(id), []) == False{} : Bool}:
  match id:
    case U32{WCon{b, w}}:
      distinct(31n, w, b, [])

def changed(+p: List<&2, Bool>, +r: Maybe<&2, U32>, +t: I.Tree, +e: S.Edit, +xs: List<&2, Bk.Def>,
  +ne: {J.same(p, []) == False{} : Bool}, h: {I.at(p, t) == xs : List<&2, Bk.Def>}) ->
  {I.at(p, H.change(r, t, e)) == B.Book.select(J.same(p, H.route(r)), B.Book.apply(xs, e), xs) : List<&2, Bk.Def>}:
  match r:
    case None{}:
      %Equal.sym(Bool, J.same(p, []), False{}, ne) :
        {I.at(p, H.change(None{}, t, e)) == B.Book.select(_, B.Book.apply(xs, e), xs) : List<&2, Bk.Def>}
      h
    case Some{value}:
      J.updated(p, H.path(value), t, e, xs, h)

def model(ds: List<&2, Bk.Def>, +pool: P.Pool) -> I.Tree:
  match ds:
    case Nil{}:
      I.Tree.empty{}
    case Con{+d, rest}:
      H.change(P.Pool.id(pool, I.name(d)), model(rest, pool), S.Edit.insert{d})

def projected(+ds: List<&2, Bk.Def>, +pool: P.Pool, +p: List<&2, Bool>, +ne: {J.same(p, []) == False{} : Bool}) ->
  {I.at(p, model(ds, pool)) == J.part(ds, J.Router.dense{pool}, p) : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      J.blank(p)
    case Con{+d, +rest}:
      changed(p, P.Pool.id(pool, I.name(d)), model(rest, pool), S.Edit.insert{d},
        J.part(rest, J.Router.dense{pool}, p), ne, projected(rest, pool, p, ne))

def unwind(+ds: List<&2, Bk.Def>, +pool: P.Pool, +acc: List<&2, Bk.Def>) ->
  {H.drain(List.reverse.go(&2, Bk.Def, ds, acc), pool, I.Tree.empty{}) ==
    H.drain(acc, pool, model(ds, pool)) : I.Tree}:
  match ds:
    case Nil{}:
      {==}
    case Con{head, rest}:
      unwind(rest, pool, head <> acc)

def batch(+es: List<&2, S.Edit>, +ds: List<&2, Bk.Def>, +pool: P.Pool, +t: I.Tree, +p: List<&2, Bool>,
  +ne: {J.same(p, []) == False{} : Bool}, h: {I.at(p, t) == J.part(ds, J.Router.dense{pool}, p) : List<&2, Bk.Def>}) ->
  {H.Snapshot.read(H.Snapshot.batch(es, H.Snapshot{pool, t}), H.Handle{p}) ==
    H.top(J.part(IS.edited(es, ds), J.Router.dense{pool}, p)) : Maybe<Bk.Def>}:
  match es:
    case Nil{}:
      Equal.cong(List<&2, Bk.Def>, Maybe<Bk.Def>, x => H.top(x), I.at(p, t), J.part(ds, J.Router.dense{pool}, p), h)
    case Con{+e, +rest}:
      +dir : J.Router = J.Router.dense{pool}
      +q = J.route(dir, I.target(e))
      +xs = J.part(ds, dir, p)
      +u = H.change(P.Pool.id(pool, I.target(e)), t, e)
      batch(rest, B.Book.apply(ds, e), pool, u, p, ne,
        Equal.trans(List<&2, Bk.Def>, I.at(p, u), B.Book.select(J.same(p, q), B.Book.apply(xs, e), xs),
          J.part(B.Book.apply(ds, e), dir, p), changed(p, P.Pool.id(pool, I.target(e)), t, e, xs, ne, h),
          Equal.sym(List<&2, Bk.Def>, J.part(B.Book.apply(ds, e), dir, p), B.Book.select(J.same(p, q), B.Book.apply(xs, e), xs),
            J.apply_part(e, ds, dir, p))))

def L.read_after_edits(source, end, pool, key, id, ds, edits, built, hit):
  +dir : J.Router = J.Router.dense{pool}
  +p = H.path(id)
  +t = H.drain(List.reverse(&2, Bk.Def, ds), pool, I.Tree.empty{})
  +ys = IS.edited(edits, ds)
  +xs = J.part(ys, dir, p)
  Equal.trans(Maybe<Bk.Def>, H.Snapshot.read(H.Snapshot.batch(edits, H.Snapshot.from(pool, ds)), H.Handle.from(id)),
    H.top(xs), El.Book.get(ys, key),
    batch(edits, ds, pool, t, p, nonempty(id),
      (%Equal.sym(I.Tree, t, model(ds, pool), unwind(ds, pool, [])) :
        {I.at(p, _) == J.part(ds, dir, p) : List<&2, Bk.Def>}; projected(ds, pool, p, nonempty(id)))),
    Equal.trans(Maybe<Bk.Def>, H.top(xs), El.Book.get(xs, key), El.Book.get(ys, key),
      first(ys, source, end, pool, id, key, built, hit),
      (%hit : {El.Book.get(J.part(ys, dir, H.route(_)), key) == El.Book.get(ys, key) : Maybe<Bk.Def>};
        J.lookup(ys, dir, key))))

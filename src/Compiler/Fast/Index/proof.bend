import Base
import ../../need_big.bend as N
import ../../../Book/impl.bend as Bk
import ../../../Shared/shared.bend as Sd
import ../../../Eval/impl.bend as El
import ../../Machine/prims/impl.bend as Pr
import ../State/impl.bend as S
import ../State/spec.bend as B
import ../State/proof.bend as SP
import ./directory.bend as D
import ./impl.bend as I
import ./spec.bend as L
import ../Names/impl.bend as P
import ../Dense/impl.bend as H

type Router is Data:
  Router.hashed{dir: D.Directory}
  Router.dense{pool: P.Pool}
  Router.exact{key: List<&2, Word(8n)>}

def route(r: Router, k: List<&2, Word(8n)>) -> List<&2, Bool>:
  match r:
    case Router.hashed{d}:
      D.route(d, k)
    case Router.dense{p}:
      H.route(P.Pool.id(p, k))
    case Router.exact{key}:
      [Sd.Name.is_eq(k, key)]

# Project the ordered Book onto the path of one query. The directory is
# arbitrary throughout the proof. No assumption about hash quality is needed.
def same(p: List<&2, Bool>, q: List<&2, Bool>) -> Bool:
  match p q:
    case Nil{} Nil{}:
      True{}
    case Con{False{}, ps} Con{False{}, qs}:
      same(ps, qs)
    case Con{True{}, ps} Con{True{}, qs}:
      same(ps, qs)
    case _ _:
      False{}

def refl(+p: List<&2, Bool>) -> {same(p, p) == True{} : Bool}:
  match p:
    case Nil{}:
      {==}
    case Con{head, tail}:
      match head:
        case False{}:
          refl(tail)
        case True{}:
          refl(tail)

def at_update(+p: List<&2, Bool>, +q: List<&2, Bool>, +t: I.Tree, +e: S.Edit) ->
  {I.at(p, I.update(q, t, e)) == B.Book.select(same(p, q), S.State.book(S.State.apply(S.State{I.at(q, t)}, e)), I.at(p, t)) : List<&2, Bk.Def>}:
  match p:
    case Nil{}:
      match q:
        case Nil{}:
          {==}
        case Con{head, tail}:
          match head:
            case False{}:
              {==}
            case True{}:
              {==}
    case Con{head, tail}:
      match head:
        case False{}:
          match q:
            case Nil{}:
              {==}
            case Con{head, tail1}:
              match head:
                case False{}:
                  at_update(tail, tail1, I.child(False{}, t), e)
                case True{}:
                  {==}
        case True{}:
          match q:
            case Nil{}:
              {==}
            case Con{head, tail1}:
              match head:
                case False{}:
                  {==}
                case True{}:
                  at_update(tail, tail1, I.child(True{}, t), e)

def belongs(+dir: Router, p: List<&2, Bool>, k: List<&2, Word(8n)>) -> Bool:
  same(p, route(dir, k))

def keep(b: Bool, d: Bk.Def, +ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  B.Book.select(b, d <> ds, ds)

def part(ds: List<&2, Bk.Def>, +dir: Router, +p: List<&2, Bool>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      []
    case Con{+d, rest}:
      keep(belongs(dir, p, I.name(d)), d, part(rest, dir, p))

def blank(+p: List<&2, Bool>) -> {I.at(p, I.Tree.empty{}) == [] : List<&2, Bk.Def>}:
  match p:
    case Nil{}:
      {==}
    case Con{head, tail}:
      match head:
        case False{}:
          blank(tail)
        case True{}:
          blank(tail)

def equal(+p: List<&2, Bool>, +q: List<&2, Bool>) ->
  {same(p, q) == True{} : Bool} -> {p == q : List<&2, Bool>}:
  match p:
    case Nil{}:
      match q:
        case Nil{}:
          x => {==}
        case Con{head, tail}:
          x => Empty.absurd({[] == head <> tail : List<&2, Bool>}, {(%x : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Con{head, tail}:
      match head:
        case False{}:
          match q:
            case Nil{}:
              x => Empty.absurd({False{} <> tail == [] : List<&2, Bool>}, {(%x : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Con{head, tail1}:
              match head:
                case False{}:
                  x => (%equal(tail, tail1)(x) : {False{} <> tail == False{} <> _ : List<&2, Bool>}; {==})
                case True{}:
                  x => Empty.absurd({False{} <> tail == True{} <> tail1 : List<&2, Bool>}, {(%x : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case True{}:
          match q:
            case Nil{}:
              x => Empty.absurd({True{} <> tail == [] : List<&2, Bool>}, {(%x : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Con{head, tail1}:
              match head:
                case False{}:
                  x => Empty.absurd({True{} <> tail == False{} <> tail1 : List<&2, Bool>}, {(%x : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
                case True{}:
                  x => (%equal(tail, tail1)(x) : {True{} <> tail == True{} <> _ : List<&2, Bool>}; {==})

def selected(hit: Bool, +p: List<&2, Bool>, +q: List<&2, Bool>, +t: I.Tree, +e: S.Edit, +xs: List<&2, Bk.Def>) ->
  {same(p, q) == hit : Bool} -> {I.at(p, t) == xs : List<&2, Bk.Def>} ->
  {B.Book.select(hit, S.State.book(S.State.apply(S.State{I.at(q, t)}, e)), I.at(p, t)) ==
   B.Book.select(hit, B.Book.apply(xs, e), xs) : List<&2, Bk.Def>}:
  match hit:
    case False{}:
      hp => hx => hx
    case True{}:
      hp => hx => (%equal(p, q)(hp) :
        {S.State.book(S.State.apply(S.State{I.at(_, t)}, e)) == B.Book.apply(xs, e) : List<&2, Bk.Def>};
        %hx : {S.State.book(S.State.apply(S.State{I.at(p, t)}, e)) == B.Book.apply(_, e) : List<&2, Bk.Def>};
        B.apply_as_book(S.State{I.at(p, t)}, e))

def updated(+p: List<&2, Bool>, +q: List<&2, Bool>, +t: I.Tree, +e: S.Edit, +xs: List<&2, Bk.Def>,
  h: {I.at(p, t) == xs : List<&2, Bk.Def>}) ->
  {I.at(p, I.update(q, t, e)) == B.Book.select(same(p, q), B.Book.apply(xs, e), xs) : List<&2, Bk.Def>}:
  +ds = S.State.book(S.State.apply(S.State{I.at(q, t)}, e))
  Equal.trans(List<&2, Bk.Def>, I.at(p, I.update(q, t, e)), B.Book.select(same(p, q), ds, I.at(p, t)),
    B.Book.select(same(p, q), B.Book.apply(xs, e), xs), at_update(p, q, t, e), selected(same(p, q), p, q, t, e, xs)({==}, h))

def model(ds: List<&2, Bk.Def>, +dir: Router) -> I.Tree:
  match ds:
    case Nil{}:
      I.Tree.empty{}
    case Con{+d, rest}:
      I.update(route(dir, I.name(d)), model(rest, dir), S.Edit.insert{d})

def unwind(+ds: List<&2, Bk.Def>, +dir: D.Directory, +acc: List<&2, Bk.Def>) ->
  {I.drain(List.reverse.go(&2, Bk.Def, ds, acc), dir, I.Tree.empty{}) == I.drain(acc, dir, model(ds, Router.hashed{dir})) : I.Tree}:
  match ds:
    case Nil{}:
      {==}
    case Con{head, tail}:
      unwind(tail, dir, head <> acc)

def project(+ds: List<&2, Bk.Def>, +dir: Router, +p: List<&2, Bool>) ->
  {I.at(p, model(ds, dir)) == part(ds, dir, p) : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      blank(p)
    case Con{+d, +rest}:
      +t = model(rest, dir)
      +q = route(dir, I.name(d))
      updated(p, q, t, S.Edit.insert{d}, part(rest, dir, p), project(rest, dir, p))

def filled(+ds: List<&2, Bk.Def>, +dir: D.Directory, +p: List<&2, Bool>) ->
  {I.at(p, I.fill(ds, dir)) == part(ds, Router.hashed{dir}, p) : List<&2, Bk.Def>}:
  Equal.trans(List<&2, Bk.Def>, I.at(p, I.fill(ds, dir)), I.at(p, model(ds, Router.hashed{dir})), part(ds, Router.hashed{dir}, p),
    Equal.cong(I.Tree, List<&2, Bk.Def>, t => I.at(p, t), I.fill(ds, dir), model(ds, Router.hashed{dir}), unwind(ds, dir, [])),
    project(ds, Router.hashed{dir}, p))

def miss(b: Bool, +dir: Router, +p: List<&2, Bool>, +k: List<&2, Word(8n)>, +key: List<&2, Word(8n)>) ->
  {Sd.Name.is_eq(k, key) == b : Bool} -> {belongs(dir, p, k) == False{} : Bool} ->
  {belongs(dir, p, key) == True{} : Bool} -> {b == False{} : Bool}:
  match b:
    case False{}:
      e => x => y => {==}
    case True{}:
      +e => x => y => Equal.trans(Bool, True{}, belongs(dir, p, key), False{},
        Equal.sym(Bool, belongs(dir, p, key), True{}, y),
        (%Pr.p.name_eq_ok(k, key, e) : {belongs(dir, p, _) == False{} : Bool}; x))

def lookup_step(b: Bool, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rest: List<&2, Bk.Def>, +dir: Router, +key: List<&2, Word(8n)>) ->
  {belongs(dir, route(dir, key), k) == b : Bool} ->
  {El.Book.get(part(rest, dir, route(dir, key)), key) == El.Book.get(rest, key) : Maybe<Bk.Def>} ->
  {El.Book.get(keep(b, Bk.Def{k, T, v, o}, part(rest, dir, route(dir, key))), key) ==
    El.Book.get(Bk.Def{k, T, v, o} <> rest, key) : Maybe<Bk.Def>}:
  match b:
    case False{}:
      x => ih => (%Equal.sym(Bool, Sd.Name.is_eq(k, key), False{},
        miss(Sd.Name.is_eq(k, key), dir, route(dir, key), k, key)({==}, x, refl(route(dir, key)))) :
        {El.Book.get(part(rest, dir, route(dir, key)), key) ==
          El.Book.get.if(_, Bk.Def{k, T, v, o}, El.Book.get(rest, key)) : Maybe<Bk.Def>}; ih)
    case True{}:
      x => ih => Equal.cong(Maybe<Bk.Def>, Maybe<Bk.Def>,
        r => El.Book.get.if(Sd.Name.is_eq(k, key), Bk.Def{k, T, v, o}, r),
        El.Book.get(part(rest, dir, route(dir, key)), key), El.Book.get(rest, key), ih)

def lookup(+ds: List<&2, Bk.Def>, +dir: Router, +key: List<&2, Word(8n)>) ->
  {El.Book.get(part(ds, dir, route(dir, key)), key) == El.Book.get(ds, key) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      lookup_step(belongs(dir, route(dir, key), k), k, T, v, o, rest, dir, key)({==}, lookup(rest, dir, key))


# Replacing a visible binding changes only its routed bucket. Peeling
# a different name preserves that name even if both routes are equal.
def skip(here: Bool, there: Bool, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +key: List<&2, Word(8n)>, +items: List<&2, Bk.Def>, +xs: List<&2, Bk.Def>) ->
  {Sd.Name.is_eq(k, key) == False{} : Bool} ->
  {keep(here, Bk.Def{k, T, v, o}, B.Book.select(there, B.Book.patch(xs, key, items), xs)) ==
    B.Book.select(there, B.Book.patch(keep(here, Bk.Def{k, T, v, o}, xs), key, items),
      keep(here, Bk.Def{k, T, v, o}, xs)) : List<&2, Bk.Def>}:
  match here:
    case False{}:
      x => {==}
    case True{}:
      match there:
        case False{}:
          x => {==}
        case True{}:
          x => (%Equal.sym(Bool, Sd.Name.is_eq(k, key), False{}, x) : {keep(True{}, Bk.Def{k, T, v, o}, B.Book.select(True{}, B.Book.patch(xs, key, items), xs)) == B.Book.select(_, List.append(&2, Bk.Def, items, xs), Bk.Def{k, T, v, o} <> B.Book.patch(xs, key, items)) : List<&2, Bk.Def>}; {==})

def found(here: Bool, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +key: List<&2, Word(8n)>, +items: List<&2, Bk.Def>, +xs: List<&2, Bk.Def>) ->
  {Sd.Name.is_eq(k, key) == True{} : Bool} ->
  {B.Book.select(here, List.append(&2, Bk.Def, items, xs), xs) ==
    B.Book.select(here, B.Book.patch(keep(here, Bk.Def{k, T, v, o}, xs), key, items),
      keep(here, Bk.Def{k, T, v, o}, xs)) : List<&2, Bk.Def>}:
  match here:
    case False{}:
      x => {==}
    case True{}:
      x => (%Equal.sym(Bool, Sd.Name.is_eq(k, key), True{}, x) : {B.Book.select(True{}, List.append(&2, Bk.Def, items, xs), xs) == B.Book.select(_, List.append(&2, Bk.Def, items, xs), Bk.Def{k, T, v, o} <> B.Book.patch(xs, key, items)) : List<&2, Bk.Def>}; {==})

def patch_step(hit: Bool, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rest: List<&2, Bk.Def>, +key: List<&2, Word(8n)>, +items: List<&2, Bk.Def>, +dir: Router, +p: List<&2, Bool>) ->
  {Sd.Name.is_eq(k, key) == hit : Bool} ->
  {part(List.append(&2, Bk.Def, items, rest), dir, p) ==
    B.Book.select(belongs(dir, p, key), List.append(&2, Bk.Def, items, part(rest, dir, p)), part(rest, dir, p)) : List<&2, Bk.Def>} ->
  {part(B.Book.patch(rest, key, items), dir, p) ==
    B.Book.select(belongs(dir, p, key), B.Book.patch(part(rest, dir, p), key, items), part(rest, dir, p)) : List<&2, Bk.Def>} ->
  {part(B.Book.select(hit, List.append(&2, Bk.Def, items, rest), Bk.Def{k, T, v, o} <> B.Book.patch(rest, key, items)), dir, p) ==
    B.Book.select(belongs(dir, p, key), B.Book.patch(part(Bk.Def{k, T, v, o} <> rest, dir, p), key, items),
      part(Bk.Def{k, T, v, o} <> rest, dir, p)) : List<&2, Bk.Def>}:
  match hit:
    case False{}:
      e => add => ih => (%Equal.sym(List<&2, Bk.Def>, part(B.Book.patch(rest, key, items), dir, p),
        B.Book.select(belongs(dir, p, key), B.Book.patch(part(rest, dir, p), key, items), part(rest, dir, p)), ih) :
        {keep(belongs(dir, p, k), Bk.Def{k, T, v, o}, _) ==
          B.Book.select(belongs(dir, p, key), B.Book.patch(part(Bk.Def{k, T, v, o} <> rest, dir, p), key, items),
            part(Bk.Def{k, T, v, o} <> rest, dir, p)) : List<&2, Bk.Def>};
        skip(belongs(dir, p, k), belongs(dir, p, key), k, T, v, o, key, items, part(rest, dir, p))(e))
    case True{}:
      +e => add => ih =>
        Equal.trans(List<&2, Bk.Def>, part(List.append(&2, Bk.Def, items, rest), dir, p),
          B.Book.select(belongs(dir, p, key), List.append(&2, Bk.Def, items, part(rest, dir, p)), part(rest, dir, p)),
          B.Book.select(belongs(dir, p, key), B.Book.patch(part(Bk.Def{k, T, v, o} <> rest, dir, p), key, items),
            part(Bk.Def{k, T, v, o} <> rest, dir, p)), add,
          (%Pr.p.name_eq_ok(k, key, e) :
            {B.Book.select(belongs(dir, p, _), List.append(&2, Bk.Def, items, part(rest, dir, p)), part(rest, dir, p)) ==
             B.Book.select(belongs(dir, p, _), B.Book.patch(part(Bk.Def{k, T, v, o} <> rest, dir, p), key, items),
               part(Bk.Def{k, T, v, o} <> rest, dir, p)) : List<&2, Bk.Def>};
            found(belongs(dir, p, k), k, T, v, o, key, items, part(rest, dir, p))(e)))

def identical(b: Bool, +xs: List<&2, Bk.Def>) -> {xs == B.Book.select(b, xs, xs) : List<&2, Bk.Def>}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def join_item(b: Bool, +d: Bk.Def, +xs: List<&2, Bk.Def>, +ys: List<&2, Bk.Def>) ->
  {keep(b, d, List.append(&2, Bk.Def, xs, ys)) == List.append(&2, Bk.Def, keep(b, d, xs), ys) : List<&2, Bk.Def>}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def joined(+xs: List<&2, Bk.Def>, +ys: List<&2, Bk.Def>, +dir: Router, +p: List<&2, Bool>) ->
  {part(List.append(&2, Bk.Def, xs, ys), dir, p) ==
    List.append(&2, Bk.Def, part(xs, dir, p), part(ys, dir, p)) : List<&2, Bk.Def>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +b = belongs(dir, p, I.name(d))
      %Equal.sym(List<&2, Bk.Def>, part(List.append(&2, Bk.Def, rest, ys), dir, p),
        List.append(&2, Bk.Def, part(rest, dir, p), part(ys, dir, p)), joined(rest, ys, dir, p)) :
        {keep(b, d, _) == List.append(&2, Bk.Def, keep(b, d, part(rest, dir, p)), part(ys, dir, p)) : List<&2, Bk.Def>}
      join_item(b, d, part(rest, dir, p), part(ys, dir, p))

def join_if(b: Bool, +items: List<&2, Bk.Def>, +xs: List<&2, Bk.Def>) ->
  {List.append(&2, Bk.Def, B.Book.select(b, items, []), xs) ==
   B.Book.select(b, List.append(&2, Bk.Def, items, xs), xs) : List<&2, Bk.Def>}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def patch(+ds: List<&2, Bk.Def>, +key: List<&2, Word(8n)>, +items: List<&2, Bk.Def>, +dir: Router, +p: List<&2, Bool>,
  +more: {part(items, dir, p) == B.Book.select(belongs(dir, p, key), items, []) : List<&2, Bk.Def>}) ->
  {part(B.Book.patch(ds, key, items), dir, p) ==
    B.Book.select(belongs(dir, p, key), B.Book.patch(part(ds, dir, p), key, items), part(ds, dir, p)) : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      identical(belongs(dir, p, key), [])
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +b = belongs(dir, p, key)
      +xs = part(rest, dir, p)
      patch_step(Sd.Name.is_eq(k, key), k, T, v, o, rest, key, items, dir, p)({==},
        Equal.trans(List<&2, Bk.Def>, part(List.append(&2, Bk.Def, items, rest), dir, p),
          List.append(&2, Bk.Def, part(items, dir, p), xs), B.Book.select(b, List.append(&2, Bk.Def, items, xs), xs),
          joined(items, rest, dir, p),
          (%Equal.sym(List<&2, Bk.Def>, part(items, dir, p), B.Book.select(b, items, []), more) :
            {List.append(&2, Bk.Def, _, xs) == B.Book.select(b, List.append(&2, Bk.Def, items, xs), xs) : List<&2, Bk.Def>};
            join_if(b, items, xs))), patch(rest, key, items, dir, p, more))

def apply_part(+e: S.Edit, +ds: List<&2, Bk.Def>, +dir: Router, +p: List<&2, Bool>) ->
  {part(B.Book.apply(ds, e), dir, p) == B.Book.select(belongs(dir, p, I.target(e)),
    B.Book.apply(part(ds, dir, p), e), part(ds, dir, p)) : List<&2, Bk.Def>}:
  match e:
    case S.Edit.insert{d}:
      {==}
    case S.Edit.replace{Bk.Def{+k, +T, +v, +o}}:
      patch(ds, k, [Bk.Def{k, T, v, o}], dir, p, {==})
    case S.Edit.delete{+k}:
      patch(ds, k, [], dir, p, identical(belongs(dir, p, k), []))

def batch(+es: List<&2, S.Edit>, +ds: List<&2, Bk.Def>, +dir: D.Directory, +t: I.Tree, +key: List<&2, Word(8n)>,
  h: {I.at(D.route(dir, key), t) == part(ds, Router.hashed{dir}, D.route(dir, key)) : List<&2, Bk.Def>}) ->
  {I.Index.get(I.Index.batch(es, I.Index{dir, t}), key) == El.Book.get(L.edited(es, ds), key) : Maybe<Bk.Def>}:
  match es:
    case Nil{}:
      %Equal.sym(List<&2, Bk.Def>, I.at(D.route(dir, key), t), part(ds, Router.hashed{dir}, D.route(dir, key)), h) :
        {S.State.find(_, key) == El.Book.get(ds, key) : Maybe<Bk.Def>}
      Equal.trans(Maybe<Bk.Def>, S.State.find(part(ds, Router.hashed{dir}, D.route(dir, key)), key),
        El.Book.get(part(ds, Router.hashed{dir}, D.route(dir, key)), key), El.Book.get(ds, key),
        SP.find_as_book(part(ds, Router.hashed{dir}, D.route(dir, key)), key), lookup(ds, Router.hashed{dir}, key))
    case Con{+e, +rest}:
      +p = D.route(dir, key)
      +q = D.route(dir, I.target(e))
      +xs = part(ds, Router.hashed{dir}, p)
      +u = I.update(q, t, e)
      batch(rest, B.Book.apply(ds, e), dir, u, key,
        Equal.trans(List<&2, Bk.Def>, I.at(p, u), B.Book.select(same(p, q), B.Book.apply(xs, e), xs),
          part(B.Book.apply(ds, e), Router.hashed{dir}, p), updated(p, q, t, e, xs, h),
          Equal.sym(List<&2, Bk.Def>, part(B.Book.apply(ds, e), Router.hashed{dir}, p), B.Book.select(same(p, q), B.Book.apply(xs, e), xs),
            apply_part(e, ds, Router.hashed{dir}, p))))

def L.lookup_after_edits(ds, es, key):
  +dir = D.build(ds)
  batch(es, ds, dir, I.fill(ds, dir), key, filled(ds, dir, D.route(dir, key)))

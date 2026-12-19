import Base
import ../../../Book/impl.bend as B
import ../../../Program/impl.bend as P
import ../../../Shared/shared.bend as Sd
import ../../../Eval/impl.bend as El
import ../../Machine/prims/impl.bend as Pr
import ../State/impl.bend as S
import ../State/spec.bend as M
import ../Index/impl.bend as I
import ../Index/spec.bend as IS
import ../Index/proof.bend as IP
import ../Optimize/proof.bend as OP
import ./demand.bend as D

def router() -> IP.Router:
  IP.Router.exact{P.Program.name.main()}

def part(ds: List<&2, B.Def>) -> List<&2, B.Def>:
  IP.part(ds, router(), [True{}])

def ready(index: D.Index) -> Bool:
  match index:
    case Nil{}: True{}
    case Con{d, _}: Sd.Name.is_eq(I.name(d), P.Program.name.main())

# The cursor points directly at main and preserves every shadowed main
# in order. All other entries of the suffix are unconstrained.
def Valid(+index: D.Index, +ds: List<&2, B.Def>) -> Data:
  Sigma<&2, &2, {ready(index) == True{} : Bool}, _ =>
    {part(index) == part(ds) : D.Index}>

def bit(+b: Bool) -> {IP.same([True{}], [b]) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def agrees(+k: List<&2, Word(8n)>) ->
  {IP.belongs(router(), [True{}], k) == D.matches(k) : Bool}:
  Equal.trans(Bool, IP.belongs(router(), [True{}], k), Sd.Name.is_eq(k, P.Program.name.main()), D.matches(k),
    bit(Sd.Name.is_eq(k, P.Program.name.main())),
    Equal.sym(Bool, D.matches(k), Sd.Name.is_eq(k, P.Program.name.main()), OP.compare(k, P.Program.name.main(), True{})))

def exact(+k: List<&2, Word(8n)>, eq: {D.matches(k) == True{} : Bool}) ->
  {Sd.Name.is_eq(k, P.Program.name.main()) == True{} : Bool}:
  %OP.compare(k, P.Program.name.main(), True{}) : {_ == True{} : Bool}
  eq

def skip(+d: B.Def, +rest: List<&2, B.Def>, eq: {D.matches(I.name(d)) == False{} : Bool},
  ih: Valid(D.from(rest), rest)) -> Valid(D.from(rest), d <> rest):
  (r, p) = ih
  (r, (%Equal.sym(Bool, IP.belongs(router(), [True{}], I.name(d)), False{},
           Equal.trans(Bool, IP.belongs(router(), [True{}], I.name(d)), D.matches(I.name(d)), False{},
             agrees(I.name(d)), eq)) :
           {part(D.from(rest)) == IP.keep(_, d, part(rest)) : D.Index}; p))

def seek(hit: Bool, +d: B.Def, +rest: List<&2, B.Def>) ->
  {D.matches(I.name(d)) == hit : Bool} -> Valid(D.from(rest), rest) ->
  Valid(D.seek(d <> rest, hit), d <> rest):
  match hit:
    case True{}:
      eq => ih => (exact(I.name(d), eq), {==})
    case False{}:
      eq => ih => skip(d, rest, eq, ih)

def from(+ds: List<&2, B.Def>) -> Valid(D.from(ds), ds):
  match ds:
    case Nil{}: ({==}, {==})
    case Con{+d, +rest}: seek(D.matches(I.name(d)), d, rest)({==}, from(rest))

def visible(+index: D.Index) -> {ready(index) == True{} : Bool} ->
  {D.get(index) == El.Book.get(index, P.Program.name.main()) : Maybe<B.Def>}:
  match index:
    case Nil{}: r => {==}
    case Con{B.Def{+k, +ty, +v, +o}, +rest}:
      r => (%Equal.sym(Bool, Sd.Name.is_eq(k, P.Program.name.main()), True{}, r) :
        {Some{B.Def{k, ty, v, o}} == El.Book.get.if(_, B.Def{k, ty, v, o}, El.Book.get(rest, P.Program.name.main())) : Maybe<B.Def>}; {==})

def read(+index: D.Index, +ds: List<&2, B.Def>, h: Valid(index, ds)) ->
  {D.get(index) == El.Book.get(ds, P.Program.name.main()) : Maybe<B.Def>}:
  (r, p) = h
  +key = P.Program.name.main()
  %IP.lookup(ds, router(), key) : {D.get(index) == _ : Maybe<B.Def>}
  %p : {D.get(index) == El.Book.get(_, key) : Maybe<B.Def>}
  %Equal.sym(Maybe<B.Def>, El.Book.get(part(index), key), El.Book.get(index, key), IP.lookup(index, router(), key)) :
    {D.get(index) == _ : Maybe<B.Def>}
  visible(index, r)

def same(+k: List<&2, Word(8n)>, +key: List<&2, Word(8n)>,
  r: {Sd.Name.is_eq(k, P.Program.name.main()) == True{} : Bool}, eq: {D.matches(key) == True{} : Bool}) ->
  {Sd.Name.is_eq(k, key) == True{} : Bool}:
  %Equal.sym(List<&2, Word(8n)>, key, P.Program.name.main(),
    Pr.p.name_eq_ok(key, P.Program.name.main(), exact(key, eq))) : {Sd.Name.is_eq(k, _) == True{} : Bool}
  r

def effect(+e: S.Edit, +index: D.Index) ->
  {ready(index) == True{} : Bool} -> {D.matches(I.target(e)) == True{} : Bool} ->
  Valid(D.apply(True{}, e, index), M.Book.apply(index, e)):
  match e index:
    case S.Edit.insert{+d} xs: r => eq => (exact(I.name(d), eq), {==})
    case S.Edit.replace{B.Def{key, _, _, _}} Nil{}: r => eq => ({==}, {==})
    case S.Edit.delete{_} Nil{}: r => eq => ({==}, {==})
    case S.Edit.replace{B.Def{+key, +t, +v, +o}} Con{B.Def{+k, +ty, +old, +op}, +tail}:
      r => +eq =>
        (%Equal.sym(Bool, Sd.Name.is_eq(k, key), True{}, same(k, key, r, eq)) :
          Valid(B.Def{key, t, v, o} <> tail,
            M.Book.select(_, B.Def{key, t, v, o} <> tail,
              B.Def{k, ty, old, op} <> M.Book.patch(tail, key, [B.Def{key, t, v, o}]))); (exact(key, eq), {==}))
    case S.Edit.delete{+key} Con{B.Def{+k, +ty, +old, +op}, +tail}:
      r => eq =>
        (%Equal.sym(Bool, Sd.Name.is_eq(k, key), True{}, same(k, key, r, eq)) :
          Valid(D.from(tail), M.Book.select(_, tail,
            B.Def{k, ty, old, op} <> M.Book.patch(tail, key, []))); from(tail))

def projected(+e: S.Edit, +ds: D.Index, +hit: Bool, eq: {D.matches(I.target(e)) == hit : Bool}) ->
  {part(M.Book.apply(ds, e)) == M.Book.select(hit, M.Book.apply(part(ds), e), part(ds)) : D.Index}:
  %Equal.trans(Bool, IP.belongs(router(), [True{}], I.target(e)), D.matches(I.target(e)), hit, agrees(I.target(e)), eq) :
    {part(M.Book.apply(ds, e)) == M.Book.select(_, M.Book.apply(part(ds), e), part(ds)) : D.Index}
  IP.apply_part(e, ds, router(), [True{}])

def update(hit: Bool, +e: S.Edit, +index: D.Index) ->
  {ready(index) == True{} : Bool} -> {D.matches(I.target(e)) == hit : Bool} ->
  Valid(D.apply(hit, e, index), M.Book.apply(index, e)):
  match hit:
    case True{}: r => eq => effect(e, index, r, eq)
    case False{}: r => eq => (r, Equal.sym(D.Index, part(M.Book.apply(index, e)), part(index), projected(e, index, False{}, eq)))

def transfer(+e: S.Edit, +index: D.Index, +ds: D.Index, +p: {part(index) == part(ds) : D.Index},
  h: Valid(D.apply(D.matches(I.target(e)), e, index), M.Book.apply(index, e))) ->
  Valid(D.apply(D.matches(I.target(e)), e, index), M.Book.apply(ds, e)):
  (ok, q) = h
  +hit = D.matches(I.target(e))
  +next = D.apply(hit, e, index)
  (ok, (%Equal.sym(D.Index, part(M.Book.apply(ds, e)), M.Book.select(hit, M.Book.apply(part(ds), e), part(ds)),
    projected(e, ds, hit, {==})) : {part(next) == _ : D.Index};
    %p : {part(next) == M.Book.select(hit, M.Book.apply(_, e), part(ds)) : D.Index};
    %p : {part(next) == M.Book.select(hit, M.Book.apply(part(index), e), _) : D.Index};
    %projected(e, index, hit, {==}) : {part(next) == _ : D.Index}; q))

def advance(+e: S.Edit, +index: D.Index, +ds: D.Index, h: Valid(index, ds)) ->
  Valid(D.apply(D.matches(I.target(e)), e, index), M.Book.apply(ds, e)):
  (r, p) = h
  transfer(e, index, ds, p, update(D.matches(I.target(e)), e, index, r, {==}))

def reduced(+es: List<&2, S.Edit>, +index: D.Index, +ds: List<&2, B.Def>, h: Valid(index, ds)) ->
  Valid(D.batch(es, index), IS.edited(es, ds)):
  match es:
    case Nil{}: h
    case Con{+e, +tail}:
      reduced(tail, D.apply(D.matches(I.target(e)), e, index), M.Book.apply(ds, e), advance(e, index, ds, h))

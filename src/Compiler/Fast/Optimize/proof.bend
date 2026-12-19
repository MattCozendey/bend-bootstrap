import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../../Machine/prims/impl.bend as Pr
import ../../Machine/image/impl.bend as T
import ../Index/impl.bend as I
import ../Index/spec.bend as IS
import ../Index/proof.bend as IP
import ../State/impl.bend as S
import ../State/spec.bend as B
import ../Dense/impl.bend as H
import ../Dense/spec.bend as HS
import ../Dense/proof.bend as HP
import ./impl.bend as O
import ./spec.bend as L

def after(stack: List<&2, S.Edit>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match stack:
    case Nil{}: ds
    case Con{e, tail}: B.Book.apply(after(tail, ds), e)

def first(+ds: List<&2, Bk.Def>, +d: Bk.Def, +k: List<&2, Word(8n)>, +items: List<&2, Bk.Def>,
  eq: {Sd.Name.is_eq(I.name(d), k) == True{} : Bool}) ->
  {B.Book.patch(d <> ds, k, items) == List.append(&2, Bk.Def, items, ds) : List<&2, Bk.Def>}:
  match d:
    case Bk.Def{+name, +t, +v, +o}:
      +a : Bk.Def = Bk.Def{name, t, v, o}
      +yes = List.append(&2, Bk.Def, items, ds)
      +no : List<&2, Bk.Def> = a <> B.Book.patch(ds, k, items)
      %Equal.sym(Bool, Sd.Name.is_eq(name, k), True{}, eq) :
        {B.Book.select(_, yes, no) == yes : List<&2, Bk.Def>}
      {==}

def repeat_case(b: Bool, +d: Bk.Def, +rest: List<&2, Bk.Def>, +x: Bk.Def, +items: List<&2, Bk.Def>,
  ih: {B.Book.patch(B.Book.patch(rest, I.name(x), [x]), I.name(x), items) ==
    B.Book.patch(rest, I.name(x), items) : List<&2, Bk.Def>},
  eq: {Sd.Name.is_eq(I.name(d), I.name(x)) == b : Bool}) ->
  {B.Book.patch(B.Book.select(b, x <> rest, d <> B.Book.patch(rest, I.name(x), [x])), I.name(x), items) ==
    B.Book.select(b, List.append(&2, Bk.Def, items, rest), d <> B.Book.patch(rest, I.name(x), items)) :
      List<&2, Bk.Def>}:
  match b:
    case True{}: first(rest, x, I.name(x), items, T.st.tr.name.eq.refl(I.name(x)))
    case False{}:
      match d:
        case Bk.Def{+name, +t, +v, +o}:
          +a : Bk.Def = Bk.Def{name, t, v, o}
          +k = I.name(x)
          +prior = B.Book.patch(rest, k, [x])
          +yes = List.append(&2, Bk.Def, items, prior)
          +no : List<&2, Bk.Def> = a <> B.Book.patch(prior, k, items)
          %Equal.sym(Bool, Sd.Name.is_eq(name, k), False{}, eq) :
            {B.Book.select(_, yes, no) == a <> B.Book.patch(rest, k, items) : List<&2, Bk.Def>}
          Equal.cong(List<&2, Bk.Def>, List<&2, Bk.Def>, l => a <> l,
            B.Book.patch(prior, k, items), B.Book.patch(rest, k, items), ih)

def repeat(+ds: List<&2, Bk.Def>, +x: Bk.Def, +items: List<&2, Bk.Def>) ->
  {B.Book.patch(B.Book.patch(ds, I.name(x), [x]), I.name(x), items) ==
    B.Book.patch(ds, I.name(x), items) : List<&2, Bk.Def>}:
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+name, +t, +v, +o}, +rest}:
      repeat_case(Sd.Name.is_eq(name, I.name(x)), Bk.Def{name, t, v, o}, rest, x, items,
        repeat(rest, x, items), {==})

def overwrite(+ds: List<&2, Bk.Def>, +x: Bk.Def, +k: List<&2, Word(8n)>, +items: List<&2, Bk.Def>,
  +eq: {Sd.Name.is_eq(I.name(x), k) == True{} : Bool}) ->
  {B.Book.patch(B.Book.patch(ds, I.name(x), [x]), k, items) ==
    B.Book.patch(ds, k, items) : List<&2, Bk.Def>}:
  %Pr.p.name_eq_ok(I.name(x), k, eq) :
    {B.Book.patch(B.Book.patch(ds, I.name(x), [x]), _, items) == B.Book.patch(ds, _, items) : List<&2, Bk.Def>}
  repeat(ds, x, items)

def merge(hit: Bool, +older: S.Edit, +newer: S.Edit, +tail: List<&2, S.Edit>, +ds: List<&2, Bk.Def>,
  +eq: {O.eligible(older, newer) == hit : Bool}) ->
  {after(O.merge(hit, older <> tail, newer), ds) ==
    B.Book.apply(B.Book.apply(after(tail, ds), older), newer) : List<&2, Bk.Def>}:
  match hit:
    case False{}: {==}
    case True{}:
      match older newer:
        case S.Edit.insert{+d} S.Edit.delete{+k}:
          +a = after(tail, ds)
          Equal.sym(List<&2, Bk.Def>, B.Book.patch(d <> a, k, []), a, first(a, d, k, [], eq))
        case S.Edit.insert{+d} S.Edit.replace{Bk.Def{+k, +t, +v, +o}}:
          +a = after(tail, ds)
          +x : Bk.Def = Bk.Def{k, t, v, o}
          Equal.sym(List<&2, Bk.Def>, B.Book.patch(d <> a, k, [x]), x <> a, first(a, d, k, [x], eq))
        case S.Edit.replace{Bk.Def{+name, +ty, +body, +op}} S.Edit.delete{+k}:
          +a = after(tail, ds)
          +d : Bk.Def = Bk.Def{name, ty, body, op}
          Equal.sym(List<&2, Bk.Def>, B.Book.patch(B.Book.patch(a, name, [d]), k, []),
            B.Book.patch(a, k, []), overwrite(a, d, k, [], eq))
        case S.Edit.replace{Bk.Def{+name, +ty, +body, +op}} S.Edit.replace{Bk.Def{+k, +t, +v, +o}}:
          +a = after(tail, ds)
          +d : Bk.Def = Bk.Def{name, ty, body, op}
          +x : Bk.Def = Bk.Def{k, t, v, o}
          Equal.sym(List<&2, Bk.Def>, B.Book.patch(B.Book.patch(a, name, [d]), k, [x]),
            B.Book.patch(a, k, [x]), overwrite(a, d, k, [x], eq))
        case S.Edit.insert{_} S.Edit.insert{_}: {==}
        case S.Edit.replace{_} S.Edit.insert{_}: {==}
        case S.Edit.delete{_} S.Edit.insert{_}: {==}
        case S.Edit.delete{_} S.Edit.replace{_}: {==}
        case S.Edit.delete{_} S.Edit.delete{_}: {==}

def compare(+xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, ok: Bool) ->
  {O.compare(xs, ys, ok) == Bool.and(ok, Sd.Name.is_eq(xs, ys)) : Bool}:
  match xs ys ok:
    case Nil{} Nil{} True{}: {==}
    case Nil{} Nil{} False{}: {==}
    case Nil{} Con{_, _} True{}: {==}
    case Nil{} Con{_, _} False{}: {==}
    case Con{_, _} Nil{} True{}: {==}
    case Con{_, _} Nil{} False{}: {==}
    case Con{_, _} Con{_, _} False{}: {==}
    case Con{x, a} Con{y, b} True{}: compare(a, b, Sd.Byte.is_eq(x, y))

def fast(+older: S.Edit, +newer: S.Edit) ->
  {O.eligible_fast(older, newer) == O.eligible(older, newer) : Bool}:
  match older newer:
    case S.Edit.insert{_} S.Edit.insert{_}: {==}
    case S.Edit.insert{d} S.Edit.replace{x}: compare(I.name(d), I.name(x), True{})
    case S.Edit.insert{d} S.Edit.delete{k}: compare(I.name(d), k, True{})
    case S.Edit.replace{_} S.Edit.insert{_}: {==}
    case S.Edit.replace{d} S.Edit.replace{x}: compare(I.name(d), I.name(x), True{})
    case S.Edit.replace{d} S.Edit.delete{k}: compare(I.name(d), k, True{})
    case S.Edit.delete{_} S.Edit.insert{_}: {==}
    case S.Edit.delete{_} S.Edit.replace{_}: {==}
    case S.Edit.delete{_} S.Edit.delete{_}: {==}

def push_fast(+stack: List<&2, S.Edit>, +e: S.Edit) ->
  {O.push(stack, e) == O.push_spec(stack, e) : List<&2, S.Edit>}:
  match stack:
    case Nil{}: {==}
    case Con{+older, +tail}:
      Equal.cong(Bool, List<&2, S.Edit>, b => O.merge(b, older <> tail, e),
        O.eligible_fast(older, e), O.eligible(older, e), fast(older, e))

def push(+stack: List<&2, S.Edit>, +e: S.Edit, +ds: List<&2, Bk.Def>) ->
  {after(O.push(stack, e), ds) == B.Book.apply(after(stack, ds), e) : List<&2, Bk.Def>}:
  match stack:
    case Nil{}: {==}
    case Con{+older, +tail}:
      +s : List<&2, S.Edit> = older <> tail
      %Equal.sym(List<&2, S.Edit>, O.push(s, e), O.push_spec(s, e), push_fast(s, e)) :
        {after(_, ds) == B.Book.apply(after(s, ds), e) : List<&2, Bk.Def>}
      merge(O.eligible(older, e), older, e, tail, ds, {==})

def finish(+stack: List<&2, S.Edit>, +es: List<&2, S.Edit>, +ds: List<&2, Bk.Def>) ->
  {IS.edited(List.reverse.go(&2, S.Edit, stack, es), ds) == IS.edited(es, after(stack, ds)) : List<&2, Bk.Def>}:
  match stack:
    case Nil{}: {==}
    case Con{e, tail}: finish(tail, e <> es, ds)

def run(+fuel: Nat, +stack: List<&2, S.Edit>, +es: List<&2, S.Edit>, +ds: List<&2, Bk.Def>) ->
  {IS.edited(O.run(fuel, stack, es), ds) == IS.edited(es, after(stack, ds)) : List<&2, Bk.Def>}:
  match fuel es:
    case 0n _: finish(stack, es, ds)
    case 1n+_ Nil{}: finish(stack, [], ds)
    case 1n+k Con{+e, +more}:
      +s = O.push(stack, e)
      %push(stack, e, ds) :
        {IS.edited(O.run(k, s, more), ds) == IS.edited(more, _) : List<&2, Bk.Def>}
      run(k, s, more, ds)

def L.publication(fuel, ds, es):
  run(fuel, [], es, ds)

def L.lookup(fuel, ds, es, key):
  %L.publication(fuel, ds, es) :
    {I.Index.get(O.batch(fuel, es, I.Index.from(ds)), key) == El.Book.get(_, key) : Maybe<Bk.Def>}
  IS.lookup_after_edits(ds, O.reduce(fuel, es), key)

def L.prepared(fuel, source, end, pool, key, id, ds, es, built, hit):
  %L.publication(fuel, ds, es) :
    {H.Snapshot.read(O.dense(fuel, es, H.Snapshot.from(pool, ds)), H.Handle.from(id)) ==
      El.Book.get(_, key) : Maybe<Bk.Def>}
  HS.read_after_edits(source, end, pool, key, id, ds, O.reduce(fuel, es), built, hit)

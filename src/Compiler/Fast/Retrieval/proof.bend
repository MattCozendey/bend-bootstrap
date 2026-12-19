import Base
import ../../../Book/impl.bend as B
import ../../../Eval/impl.bend as E
import ../../../Shared/shared.bend as S
import ../../../Wasm/impl.bend as W
import ../Index/spec.bend as I
import ../State/impl.bend as St
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as Steps

import ../../Machine/image/impl.bend as T
import ../../Machine/prims/impl.bend as R
import ../Native/spec.bend as V
import ../Native/proof.bend as VP
import ./spec.bend as L
import ../../Machine/shared.bend as K
import ../State/spec.bend as Ref

def zero(im: L.Epoch) -> {L.decode(im, 0) == None{} : Maybe<B.Def>}:
  match im:
    case L.Epoch{_, _, _, _, _, _, _}: {==}

def owner(+im: L.Epoch, +key: List<&2, Word(8n)>, proof: L.identity(im, key)) ->
  {U32.is_eq(L.slot(im, key), 0) == False{} : Bool} ->
  {L.spelling(im, L.slot(im, key)) == key : List<&2, Word(8n)>}:
  match proof:
    case Inr{p}: _ => p
    case Inl{z}:
      h =>
        +bad = Equal.trans(Bool, False{}, U32.is_eq(L.slot(im, key), 0), True{},
          Equal.sym(Bool, U32.is_eq(L.slot(im, key), 0), False{}, h),
          T.img.u32.eq_of(L.slot(im, key), 0, z))
        Empty.absurd({L.spelling(im, L.slot(im, key)) == key : List<&2, Word(8n)>},
          {(%bad : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})

def distinct(b: Bool, +im: L.Epoch, +k: List<&2, Word(8n)>, +key: List<&2, Word(8n)>,
  +live: L.issued(im, k), +ok: L.prepared(im, key), +miss: {S.Name.is_eq(k, key) == False{} : Bool}) ->
  {U32.is_eq(L.slot(im, k), L.slot(im, key)) == b : Bool} -> {b == False{} : Bool}:
  match b:
    case False{}: _ => {==}
    case True{}:
      (+nz, +spell) = live
      (_, witness) = ok
      h =>
        +i = L.slot(im, k)
        +j = L.slot(im, key)
        +e = T.img.u32.eq_ok(i, j, h)
        +right = owner(im, key, witness, (%e : {U32.is_eq(_, 0) == False{} : Bool}; nz))
        +names = Equal.trans(List<&2, Word(8n)>, k, L.spelling(im, i), key,
          Equal.sym(List<&2, Word(8n)>, L.spelling(im, i), k, spell),
          Equal.trans(List<&2, Word(8n)>, L.spelling(im, i), L.spelling(im, j), key,
            Equal.cong(U32, List<&2, Word(8n)>, x => L.spelling(im, x), i, j, e), right))
        Equal.trans(Bool, True{}, S.Name.is_eq(k, k), False{},
          Equal.sym(Bool, S.Name.is_eq(k, k), True{}, T.st.tr.name.eq.refl(k)),
          Equal.trans(Bool, S.Name.is_eq(k, k), S.Name.is_eq(k, key), False{},
            Equal.cong(List<&2, Word(8n)>, Bool, x => S.Name.is_eq(k, x), k, key, names), miss))

def step(b: Bool, +im: L.Epoch, +used: List<&2, U32>, +k: List<&2, Word(8n)>, +key: List<&2, Word(8n)>,
  +d: B.Def, tail: Maybe<B.Def>, +live: L.issued(im, k), +ok: L.prepared(im, key),
  +first: {L.read(im, used, L.slot(im, k)) == Some{d} : Maybe<B.Def>},
  +ih: {L.read(im, L.slot(im, k) <> used, L.slot(im, key)) == tail : Maybe<B.Def>}) ->
  {S.Name.is_eq(k, key) == b : Bool} ->
  {L.read(im, used, L.slot(im, key)) == E.Book.get.if(b, d, tail) : Maybe<B.Def>}:
  match b:
    case True{}:
      h => (%R.p.name_eq_ok(k, key, h) :
        {L.read(im, used, L.slot(im, _)) == Some{d} : Maybe<B.Def>}; first)
    case False{}:
      h =>
        +id = L.slot(im, key)
        +eq = U32.is_eq(L.slot(im, k), id)
        +ne = distinct(eq, im, k, key, live, ok, h, {==})
        %ne : {L.decode(im, L.row(L.advance(_, im, L.cursor(im, used, id)))) == tail : Maybe<B.Def>}
        ih

def scan(+ds: List<&2, B.Def>, +im: L.Epoch, +used: List<&2, U32>, +key: List<&2, Word(8n)>,
  +ok: L.prepared(im, key), valid: L.partition(im, L.slot(im, key), used, ds)) ->
  {L.read(im, used, L.slot(im, key)) == E.Book.get(ds, key) : Maybe<B.Def>}:
  match ds:
    case Nil{}:
      +v = L.row(L.cursor(im, used, L.slot(im, key)))
      Equal.trans(Maybe<B.Def>, L.decode(im, v), L.decode(im, 0), None{},
        Equal.cong(U32, Maybe<B.Def>, x => L.decode(im, x), v, 0, valid), zero(im))
    case Con{B.Def{+k, +t, +v, +o}, +rest}:
      (live, more) = valid
      (first, next) = more
      step(S.Name.is_eq(k, key), im, used, k, key, B.Def{k, t, v, o}, E.Book.get(rest, key), live, ok,
        first, scan(rest, im, L.slot(im, k) <> used, key, ok, next), {==})

def joined(+im: L.Epoch, xs: List<&2, L.Entry<im>>, +ys: List<&2, L.Entry<im>>) ->
  {L.book(im, List.append(&2, L.Entry<im>, xs, ys)) ==
   List.append(&2, B.Def, L.book(im, xs), L.book(im, ys)) : List<&2, B.Def>}:
  match xs:
    case Nil{}: {==}
    case Con{+e, +rest}:
      Equal.cong(List<&2, B.Def>, List<&2, B.Def>, zs => L.body(im, e) <> zs,
        L.book(im, List.append(&2, L.Entry<im>, rest, ys)),
        List.append(&2, B.Def, L.book(im, rest), L.book(im, ys)), joined(im, rest, ys))

def branch(hit: Bool, +im: L.Epoch, +e: L.Entry<im>, +xs: List<&2, L.Entry<im>>,
  +k: List<&2, Word(8n)>, +ys: List<&2, L.Entry<im>>,
  ih: {L.book(im, L.patch(im, xs, k, ys)) == Ref.Book.patch(L.book(im, xs), k, L.book(im, ys)) : List<&2, B.Def>}) ->
  {L.book(im, Bool.pick(List<&2, L.Entry<im>>, hit, List.append(&2, L.Entry<im>, ys, xs),
      e <> L.patch(im, xs, k, ys))) ==
    Ref.Book.select(hit, List.append(&2, B.Def, L.book(im, ys), L.book(im, xs)),
      L.body(im, e) <> Ref.Book.patch(L.book(im, xs), k, L.book(im, ys))) : List<&2, B.Def>}:
  match hit:
    case True{}: joined(im, ys, xs)
    case False{}:
      Equal.cong(List<&2, B.Def>, List<&2, B.Def>, zs => L.body(im, e) <> zs,
        L.book(im, L.patch(im, xs, k, ys)), Ref.Book.patch(L.book(im, xs), k, L.book(im, ys)), ih)

def patch(+im: L.Epoch, +xs: List<&2, L.Entry<im>>, +k: List<&2, Word(8n)>, +ys: List<&2, L.Entry<im>>) ->
  {L.book(im, L.patch(im, xs, k, ys)) == Ref.Book.patch(L.book(im, xs), k, L.book(im, ys)) : List<&2, B.Def>}:
  match xs:
    case Nil{}: {==}
    case Con{L.Entry{+i, B.Def{+q, +t, +v, +o}, +stored}, +rest}:
      branch(S.Name.is_eq(q, k), im, L.Entry{i, B.Def{q, t, v, o}, stored}, rest, k, ys, patch(im, rest, k, ys))

def change(+im: L.Epoch, +xs: List<&2, L.Entry<im>>, +e: L.Change<im>) ->
  {L.book(im, L.change(im, xs, e)) == Ref.Book.apply(L.book(im, xs), L.edit(im, e)) : List<&2, B.Def>}:
  match e:
    case L.Change.insert{_}: {==}
    case L.Change.delete{+k}: patch(im, xs, k, [])
    case L.Change.replace{L.Entry{+i, B.Def{+k, +t, +v, +o}, +stored}}:
      patch(im, xs, k, [L.Entry{i, B.Def{k, t, v, o}, stored}])

def apply(+im: L.Epoch, +es: List<&2, L.Change<im>>, +xs: List<&2, L.Entry<im>>) ->
  {L.book(im, L.apply(im, es, xs)) == I.edited(L.edits(im, es), L.book(im, xs)) : List<&2, B.Def>}:
  match es:
    case Nil{}: {==}
    case Con{+e, +rest}:
      +ys = L.change(im, xs, e)
      +us = L.edits(im, rest)
      +ds = Ref.Book.apply(L.book(im, xs), L.edit(im, e))
      Equal.trans(List<&2, B.Def>, L.book(im, L.apply(im, rest, ys)), I.edited(us, L.book(im, ys)), I.edited(us, ds),
        apply(im, rest, ys), Equal.cong(List<&2, B.Def>, List<&2, B.Def>, zs => I.edited(us, zs), L.book(im, ys), ds,
          change(im, xs, e)))

def positive(b: Bool, +im: L.Epoch, +key: List<&2, Word(8n)>, +id: U32) ->
  {U32.is_eq(id, 0) == b : Bool} ->
  {Bool.or(b, S.Name.is_eq(L.spelling(im, id), key)) == True{} : Bool} ->
  Either<&2, &2, {id == 0 : U32}, {L.spelling(im, id) == key : List<&2, Word(8n)>}>:
  match b:
    case False{}: _ => h => Inr{R.p.name_eq_ok(L.spelling(im, id), key, h)}
    case True{}: h => _ => Inl{T.img.u32.eq_ok(id, 0, h)}

def accepted(+r: Maybe<&2, U32>, +im: L.Epoch, +key: List<&2, Word(8n)>) ->
  {L.confirm(im, key, r) == True{} : Bool} ->
  Steps.P2({r == Some{L.handle(r)} : Maybe<&2, U32>},
    Either<&2, &2, {L.handle(r) == 0 : U32}, {L.spelling(im, L.handle(r)) == key : List<&2, Word(8n)>}>):
  match r:
    case None{}:
      h => K.bool.ff(Steps.P2({None{} == Some{0} : Maybe<&2, U32>},
        Either<&2, &2, {0 == 0 : U32}, {L.spelling(im, 0) == key : List<&2, Word(8n)>}>), h)
    case Some{+id}:
      h => ({==}, positive(U32.is_eq(id, 0), im, key, id, {==}, h))

def checked(+im: L.Epoch, +xs: List<&2, L.Entry<im>>, +used: List<&2, U32>, +target: U32) ->
  {L.audit(im, xs, used, target) == True{} : Bool} ->
  L.partition(im, target, used, L.book(im, xs)):
  match xs:
    case Nil{}:
      h => T.img.u32.eq_ok(L.row(L.cursor(im, used, target)), 0, h)
    case Con{L.Entry{+i, B.Def{+k, +t, +v, +o}, +stored}, +rest}:
      +h =>
        +id = L.slot(im, k)
        +p = L.row(L.cursor(im, used, id))
        +a = Bool.not(U32.is_eq(id, 0))
        +b = S.Name.is_eq(L.spelling(im, id), k)
        +c = U32.is_eq(p, i)
        +d = L.audit(im, rest, id <> used, target)
        +left = K.bool.and_l(Bool.and(a, b), Bool.and(c, d), h)
        +right = K.bool.and_r(Bool.and(a, b), Bool.and(c, d), h)
        ((K.bool.not_t(U32.is_eq(id, 0), K.bool.and_l(a, b, left)),
          R.p.name_eq_ok(L.spelling(im, id), k, K.bool.and_r(a, b, left))),
          (Equal.trans(Maybe<B.Def>, L.decode(im, p), L.decode(im, i), Some{B.Def{k, t, v, o}},
            Equal.cong(U32, Maybe<B.Def>, x => L.decode(im, x), p, i, T.img.u32.eq_ok(p, i, K.bool.and_l(c, d, right))),
            stored), checked(im, rest, id <> used, target, K.bool.and_r(c, d, right))))

def L.lookup_after_edits(im, xs, changes, key, ok):
  +id = L.slot(im, key)
  +ys = L.apply(im, changes, xs)
  +r = L.outcome(L.probe(im, key))
  +a = L.confirm(im, key, r)
  +b = L.audit(im, ys, [], id)
  Equal.trans(Maybe<B.Def>, L.decode(im, L.cell(im, 4, id)), E.Book.get(L.book(im, ys), key),
    E.Book.get(I.edited(L.edits(im, changes), L.book(im, xs)), key),
    scan(L.book(im, ys), im, [], key, accepted(r, im, key, K.bool.and_l(a, b, ok)),
      checked(im, ys, [], id, K.bool.and_r(a, b, ok))),
    Equal.cong(List<&2, B.Def>, Maybe<B.Def>, zs => E.Book.get(zs, key), L.book(im, ys),
      I.edited(L.edits(im, changes), L.book(im, xs)), apply(im, changes, xs)))

def L.prepared_after_edits(im, xs, changes, key, ok, ts, fs, at, k, ls, r, stk, loc, cs, pg, lim, gs, site, input, fits):
  +id = L.cell(im, 9, at)
  +addr = N.col(L.stride(im), 9)
  +base = N.col(L.stride(im), 4)
  +bound = Equal.trans(Bool, W.Wasm.inside(pg, id, base, 4), W.Wasm.inside(pg, L.slot(im, key), base, 4), True{},
    Equal.cong(U32, Bool, x => W.Wasm.inside(pg, x, base, 4), id, L.slot(im, key), site), fits)
  +answer = L.cell(im, 4, id)
  (answer, (Equal.trans(Maybe<B.Def>, L.decode(im, answer), L.decode(im, L.cell(im, 4, L.slot(im, key))),
    E.Book.get(I.edited(L.edits(im, changes), L.book(im, xs)), key),
    Equal.cong(U32, Maybe<B.Def>, x => L.decode(im, L.cell(im, 4, x)), id, L.slot(im, key), site),
    L.lookup_after_edits(im, xs, changes, key, ok)),
    V.resolve(ts, fs, addr, base, at, k, ls, r, stk, loc, cs, pg, lim, gs, L.bytes(im), input, bound)))


def replace_case(hit: Bool, +d: B.Def, +rest: List<&2, B.Def>, +key: List<&2, Word(8n)>,
  +old: B.Def, +t: B.Term, +v: B.Term, +o: Bool,
  ih: {E.Book.get(rest, key) == Some{old} : Maybe<B.Def>} ->
    {E.Book.get(Ref.Book.patch(rest, key, [B.Def{key, t, v, o}]), key) == Some{B.Def{key, t, v, o}} : Maybe<B.Def>}) ->
  {S.Name.is_eq(L.name(d), key) == hit : Bool} ->
  {E.Book.get.if(hit, d, E.Book.get(rest, key)) == Some{old} : Maybe<B.Def>} ->
  {E.Book.get(Ref.Book.select(hit, B.Def{key, t, v, o} <> rest,
    d <> Ref.Book.patch(rest, key, [B.Def{key, t, v, o}])), key) == Some{B.Def{key, t, v, o}} : Maybe<B.Def>}:
  match hit:
    case True{}:
      _ => _ =>
        +new : B.Def = B.Def{key, t, v, o}
        %Equal.sym(Bool, S.Name.is_eq(key, key), True{}, T.st.tr.name.eq.refl(key)) :
          {E.Book.get.if(_, new, E.Book.get(rest, key)) == Some{new} : Maybe<B.Def>}
        {==}
    case False{}:
      match d:
        case B.Def{+k, +a, +b, +c}:
          e => h =>
            +new : B.Def = B.Def{key, t, v, o}
            %Equal.sym(Bool, S.Name.is_eq(k, key), False{}, e) :
              {E.Book.get.if(_, B.Def{k, a, b, c}, E.Book.get(Ref.Book.patch(rest, key, [new]), key)) ==
                Some{new} : Maybe<B.Def>}
            ih(h)

def replace_hit(+ds: List<&2, B.Def>, +key: List<&2, Word(8n)>, +old: B.Def, +t: B.Term, +v: B.Term, +o: Bool) ->
  {E.Book.get(ds, key) == Some{old} : Maybe<B.Def>} ->
  {E.Book.get(Ref.Book.patch(ds, key, [B.Def{key, t, v, o}]), key) == Some{B.Def{key, t, v, o}} : Maybe<B.Def>}:
  match ds:
    case Nil{}:
      h => Empty.absurd({None{} == Some{B.Def{key, t, v, o}} : Maybe<B.Def>},
        {(%h : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&1, B.Def> -> Type}(_); Unit{}) : Empty})
    case Con{B.Def{+k, +a, +b, +c}, +rest}:
      replace_case(S.Name.is_eq(k, key), B.Def{k, a, b, c}, rest, key, old, t, v, o,
        replace_hit(rest, key, old, t, v, o), {==})

def L.replace_live(im, xs, changes, key, ok, old, live, value, t, v, o, stored, ts, fs, at, other,
  k, ls, r, stk, loc, cs, pg, lim, gs, site, alias, input, query, fits, apart):
  +ds = I.edited(L.edits(im, changes), L.book(im, xs))

  +hit = Equal.trans(Maybe<B.Def>, E.Book.get(ds, key), L.decode(im, L.cell(im, 4, L.slot(im, key))), Some{old},
    Equal.sym(Maybe<B.Def>, L.decode(im, L.cell(im, 4, L.slot(im, key))), E.Book.get(ds, key), L.lookup_after_edits(im, xs, changes, key, ok)), live)
  +new : B.Def = B.Def{key, t, v, o}

  (value, (Equal.trans(Maybe<B.Def>, L.decode(im, value), Some{new}, E.Book.get(Ref.Book.patch(ds, key, [new]), key), stored,
    Equal.sym(Maybe<B.Def>, E.Book.get(Ref.Book.patch(ds, key, [new]), key), Some{new}, replace_hit(ds, key, old, t, v, o, hit))),
    V.alias_read(ts, fs, N.col(L.stride(im), 9), N.col(L.stride(im), 4), at, other, value, k, ls, r,
      stk, loc, cs, pg, lim, gs, L.bytes(im), input, query, fits, alias, apart)))


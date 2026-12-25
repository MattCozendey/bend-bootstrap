import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../ones.bend as On
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./solver_check.bend as Ck
import ./solver_failed.bend as Fd
import ./solver_hints.bend as H
import ./solver_limit.bend as Li
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_parts.bend as Pa
import ./solver_rest.bend as R
import ./solver_told.bend as To

# What is known of each hint of a question
# ========================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Hints() -> Data:
  List<&2, Sl.Hint>

def Has(ks: Names(), k: Name()) -> Data:
  {Th.Names.has(ks, k) == True{} : Bool}

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# ks: the names that the question asks for. left: the fuel that is left
type Tells<-i: S.Instance, -ks: Names(), -left: U32, -h: Sl.Hint> is Data:
  Tells.ok{x: Sp.Hint.Ok(i, h)}
  Tells.twice{k: Name(), eh: {h == Sl.Hint.twice{None{}, k} : Sl.Hint}, hk: Has(ks, k), hc: Is(Nat.is_gt(Old.Defs.count(Old.Instance.book(i), k), 1n))}
  Tells.fuel{k: Name(), n: U32, eh: {h == Sl.Hint.fuel{k, n} : Sl.Hint}, hk: Has(Sl.Defs.names(Old.Instance.book(i)), k), z: Is(U32.is_zero(left))}
  Tells.best{x: Sp.Partial.Of<i, ks, h>}
  Tells.self{eh: {h == Sl.Hint.partial{Nil{}, i} : Sl.Hint}, hw: O.In(Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i))), once: Is(V.Names.are_once(ks, Sp.Names.marked(i))), hk: O.In(ks, Sl.Instance.open(i))}

def All(-i: S.Instance, -ks: Names(), -left: U32, hs: Hints()) -> Data:
  Sp.Every(Sl.Hint, hs, h => Tells<i, ks, left, h>)

def of_ok(hs: Hints(), +i: S.Instance, -ks: Names(), -left: U32, h: H.Listed(i, hs)) -> All(i, ks, left, hs):
  match hs h:
    case Nil{} _:
      Unit{}
    case Con{+h0, +rest} Sp.And{a, b}:
      Sp.And{Tells.ok{a}, of_ok(rest, i, ks, left, b)}

def join(a: Hints(), -i: S.Instance, -ks: Names(), -left: U32, -b: Hints(), ha: All(i, ks, left, a), hb: All(i, ks, left, b)) -> All(i, ks, left, List.append(&2, Sl.Hint, a, b)):
  match a ha:
    case Nil{} _:
      hb
    case Con{_, rest} Sp.And{x, y}:
      Sp.And{x, join(rest, i, ks, left, b, y, hb)}

# A name that has two defs
# ------------------------

type Twin<-ks: Names(), -book: Defs(), -m: V.Misnamed> is Data:
  Twin{k: Name(), em: {V.Misnamed{True{}, k} == m : V.Misnamed}, hk: Has(ks, k), hc: Is(Nat.is_gt(Old.Defs.count(book, k), 1n))}

def twin_next(+j: Name(), +rest: Names(), -book: Defs(), -m: V.Misnamed, x: Twin<rest, book, m>) -> Twin<Con{j, rest}, book, m>:
  match x:
    case Twin{+k, em, hk, hc}:
      Twin{k, em, O.or_right(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), hk), hc}

def some_of(m: To.Bad(), d: V.Misnamed) -> V.Misnamed:
  match m:
    case Some{m}:
      m
    case None{}:
      d

def or_left(-a: Bool, -b: Bool, h: Is(a)) -> Is(Bool.or(a, b)):
  %Equal.sym(Bool, a, True{}, h) : Is(Bool.or(_, b))
  {==}

def twin_if(x: Maybe<&2, Bool>, +k: Name(), +rest: Names(), +book: Defs(), +m: V.Misnamed, ex: {Nm.Trie.get(Bool, k, H.Known(book)) == x : Maybe<&2, Bool>}, e: {V.Name.twice(x, k, V.Names.twice(rest, H.Known(book))) == Some{m} : To.Bad()},
  go: {V.Names.twice(rest, H.Known(book)) == Some{m} : To.Bad()} -> Twin<rest, book, m>) -> Twin<Con{k, rest}, book, m>:
  match x:
    case Some{True{}}:
      Twin{k, Equal.cong(To.Bad(), V.Misnamed, y => some_of(y, m), Some{V.Misnamed{True{}, k}}, Some{m}, e), or_left(Sd.Name.is_eq(k, k), Th.Names.has(rest, k), Np.name.refl(k)),
        H.count_twice(Old.Defs.count(book, k), (%H.counted(book, k) : {_ == Some{True{}} : Maybe<&2, Bool>}; ex))}
    case Some{False{}}:
      twin_next(k, rest, book, m, go(e))
    case None{}:
      twin_next(k, rest, book, m, go(e))

def twin(ks: Names(), +book: Defs(), +m: V.Misnamed, e: {V.Names.twice(ks, H.Known(book)) == Some{m} : To.Bad()}) -> Twin<ks, book, m>:
  match ks:
    case Nil{}:
      K.ff(Twin<Nil{}, book, m>, Equal.cong(To.Bad(), Bool, y => Maybe.is_some(&2, V.Misnamed, y), None{}, Some{m}, e))
    case Con{+k, +rest}:
      twin_if(Nm.Trie.get(Bool, k, H.Known(book)), k, rest, book, m, {==}, e, g => twin(rest, book, m, g))

def twin_tells(+book: Defs(), +open: Names(), -ks: Names(), -left: U32, -m: V.Misnamed, x: Twin<ks, book, m>) -> Tells<S.Instance{book, open}, ks, left, V.Misnamed.hint(m, None{})>:
  match x:
    case Twin{+k, em, hk, hc}:
      %em : Tells<S.Instance{book, open}, ks, left, V.Misnamed.hint(_, None{})>
      Tells.twice{k, {==}, hk, hc}

def put_twice(m: To.Bad(), +book: Defs(), +open: Names(), +ks: Names(), -left: U32, -hs: Hints(), em: {V.Names.twice(ks, H.Known(book)) == m : To.Bad()}, h: All(S.Instance{book, open}, ks, left, hs)) -> All(S.Instance{book, open}, ks, left, V.Twice.put(m, hs)):
  match m:
    case None{}:
      h
    case Some{+m}:
      Sp.And{twin_tells(book, open, ks, left, m, twin(ks, book, m, em)), h}

# A part with no bad name has one def for each of its holes
# ---------------------------------------------------------

def none_l(m: To.Bad(), -hs: Hints(), h: {V.Twice.put(m, hs) == Nil{} : Hints()}) -> Sp.And<To.None_(m), {hs == Nil{} : Hints()}>:
  match m:
    case None{}:
      Sp.And{{==}, h}
    case Some{+m}:
      K.ft(Sp.And<To.None_(Some{m}), {hs == Nil{} : Hints()}>, Equal.cong(Hints(), Bool, x => To.Hinted(x), Con{V.Misnamed.hint(m, None{}), hs}, Nil{}, h))

def none_r(a: Hints(), -b: Hints(), h: {List.append(&2, Sl.Hint, a, b) == Nil{} : Hints()}) -> {b == Nil{} : Hints()}:
  match a:
    case Nil{}:
      h
    case Con{+x, +rest}:
      K.ft({b == Nil{} : Hints()}, Equal.cong(Hints(), Bool, x => To.Hinted(x), Con{x, List.append(&2, Sl.Hint, rest, b)}, Nil{}, h))

# less names, less hints
def less_if(a: Bool, b: Bool, -x: Sl.Hint, -hs: Hints(), -gs: Hints(), hab: Is(a) -> Is(b), h: {To.Hinted(V.Hint.put(Bool.not(b), x, hs)) == False{} : Bool}, go: {To.Hinted(hs) == False{} : Bool} -> {To.Hinted(gs) == False{} : Bool}) -> {To.Hinted(V.Hint.put(Bool.not(a), x, gs)) == False{} : Bool}:
  match a b:
    case False{} True{}:
      K.ft({To.Hinted(gs) == False{} : Bool}, h)
    case False{} False{}:
      go(h)
    case True{} True{}:
      h
    case True{} False{}:
      K.ff({To.Hinted(V.Hint.put(False{}, x, gs)) == False{} : Bool}, hab({==}))

def less(hs: Hints(), +a: Names(), +b: Names(), +hi: O.In(a, b), h: {To.Hinted(V.Hints.within(hs, V.Marks.of(b))) == False{} : Bool}) -> {To.Hinted(V.Hints.within(hs, V.Marks.of(a))) == False{} : Bool}:
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      +k = V.Hint.name(x)
      less_if(Y.Marks.has(k, V.Marks.of(a)), Y.Marks.has(k, V.Marks.of(b)), x, V.Hints.within(rest, V.Marks.of(b)), V.Hints.within(rest, V.Marks.of(a)),
        y => Equal.trans(Bool, Y.Marks.has(k, V.Marks.of(b)), Th.Names.has(b, k), True{}, Ck.marks(b, k), O.has_in(a, b, k, hi, Equal.trans(Bool, Th.Names.has(a, k), Y.Marks.has(k, V.Marks.of(a)), True{}, Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(a)), Th.Names.has(a, k), Ck.marks(a, k)), y))),
        h, g => less(rest, a, b, hi, g))

def fits(+book: Defs(), +open: Names(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, To.Filled(book, open)>, +ks: Names(), ht: To.None_(V.Names.twice(ks, H.Known(book))), hb: {V.Hints.within(V.Hints.bad(book, H.Known(book)), V.Marks.of(Pt.C(x, ks))) == Nil{} : Hints()}) ->
  Is(H.Fits(S.Instance{book, open}, V.World.given(open, book), Pt.C(x, ks))):
  +ds = To.Filled(book, open)
  +r = R.Of(ds, ks)
  +g = less(V.Hints.bad(book, H.Known(book)), r, Pt.C(x, ks), Pt.more(x, ds, sf, ks), Equal.cong(Hints(), Bool, y => To.Hinted(y), V.Hints.within(V.Hints.bad(book, H.Known(book)), V.Marks.of(Pt.C(x, ks))), Nil{}, hb))
  %Equal.sym(Defs(), D.Defs.keep(ds, Pt.C(x, ks)), D.Defs.keep(ds, r), Pt.keep_is(x, ds, sf, ks)) : Is(Sl.Choices.fit(H.Of(_, open), open, Sl.Defs.names(book)))
  To.fit_if(To.Single(book, r), book, open, ks, {==}, g, ht)

# The hints of a look
# -------------------

def limit_by(+book: Defs(), +open: Names(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, To.Filled(book, open)>, +ks: Names(), -left: U32, +fs: List<&2, V.Failed>,
  h: Sp.And<To.None_(V.Names.twice(ks, H.Known(book))), {List.append(&2, Sl.Hint, V.Fails.hints(fs, ks, Pt.P(x, ks), open), V.Hints.within(V.Hints.bad(book, H.Known(book)), V.Part.s(Pt.P(x, ks)))) == Nil{} : Hints()}>) ->
  All(S.Instance{book, open}, ks, left, V.Limit.hints(V.Part.book(Pt.P(x, ks), x), open)):
  match h:
    case Sp.And{ht, ha}:
      +i = {S.Instance{book, open} : S.Instance}
      +w = V.World.given(open, book)
      +bad = V.Hints.bad(book, H.Known(book))
      +hb = none_r(V.Fails.hints(fs, ks, Pt.P(x, ks), open), V.Hints.within(bad, V.Part.s(Pt.P(x, ks))), ha)
      %Equal.sym(Defs(), V.Part.book(Pt.P(x, ks), x), H.Kept(i, w, Pt.C(x, ks)), Pt.book_is(x, To.Filled(book, open), sf, ks)) : All(i, ks, left, V.Limit.hints(_, open))
      of_ok(V.Limit.hints(H.Kept(i, w, Pt.C(x, ks)), open), i, ks, left,
        Li.limit_ok(i, w, Pt.C(x, ks), Fd.closed_at(i, w, x, sf, ks), fits(book, open, x, sf, ks, ht, (%Pt.part_is(x, To.Filled(book, open), sf, ks) : {V.Hints.within(bad, V.Part.s(_)) == Nil{} : Hints()}; hb))))

def first_in(ks: Names(), +js: Names(), hn: Is(Li.Some_(Name(), ks)), h: O.In(ks, js)) -> Has(js, V.Name.first(ks)):
  match ks:
    case Nil{}:
      K.ff(Has(js, V.Name.first(Nil{})), hn)
    case Con{+k, +rest}:
      K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), h)

def fuel_if(told: Bool, hs: Hints(), -i: S.Instance, -ks: Names(), -left: U32, -limit: Unit -> Hints(), +k: Name(), +n: U32, ha: All(i, ks, left, hs), hl: {told == True{} : Bool} -> {hs == Nil{} : Hints()} -> All(i, ks, left, limit(Unit{})), hk: Has(Sl.Defs.names(Old.Instance.book(i)), k), hz: {told == False{} : Bool} -> Is(U32.is_zero(left))) ->
  All(i, ks, left, V.Fuel.if(told, hs, limit, u => Sl.Hint.fuel{k, n})):
  match told hs:
    case True{} Con{_, _}:
      ha
    case True{} Nil{}:
      hl({==}, {==})
    case False{} hs:
      Sp.And{Tells.fuel{k, n, {==}, hk, hz({==})}, ha}

# the hints of a look at some names of the book
def looks(+book: Defs(), +open: Names(), -world: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, To.Filled(book, open)>, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, -g: Nm.Trie<V.Glance>, +ks: Names(), -left: U32,
  hf: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(S.Instance{book, open}, V.World.given(open, book), x, f)), hn: Is(Li.Some_(Name(), ks)), hk: O.In(ks, Sl.Defs.names(book)), hz: {V.Fails.told(fs, ks, Pt.P(x, ks), open) == False{} : Bool} -> Is(U32.is_zero(left))) ->
  All(S.Instance{book, open}, ks, left, V.Tried.hints(V.Tried{world, x, ps, ones, fs, rs, g}, open, H.Known(book), V.Hints.bad(book, H.Known(book)), ks, Pt.P(x, ks))):
  +i = {S.Instance{book, open} : S.Instance}
  +c = Pt.P(x, ks)
  +bad = V.Hints.bad(book, H.Known(book))
  +rest = List.append(&2, Sl.Hint, V.Fails.hints(fs, ks, c, open), V.Hints.within(bad, V.Part.s(c)))
  fuel_if(V.Fails.told(fs, ks, c, open), V.Names.hints(ks, H.Known(book), bad, fs, c, open), i, ks, left, u => V.Limit.hints(V.Part.book(c, x), open),
    V.Name.first(ks), V.Left.units(V.Runs.least(rs, 0n, ks, c, open, U32.to_nat(V.Part.units(c, V.Part.known(0n, ps, ones, c))))),
    put_twice(V.Names.twice(ks, H.Known(book)), book, open, ks, left, rest, {==}, of_ok(rest, i, ks, left, Fd.after_true(i, V.World.given(open, book), x, sf, fs, ks, c, open, hf))),
    _ => e => limit_by(book, open, x, sf, ks, left, fs, none_l(V.Names.twice(ks, H.Known(book)), rest, e)), first_in(ks, Sl.Defs.names(book), hn, hk), hz)

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../rest.bend as Y
import ../users.bend as U
import ../shelf.bend as Sh
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./edit_left.bend as Lf
import ./edit_refs.bend as R
import ./edit_stay.bend as St
import ./solver_check.bend as Ck
import ./solver_out.bend as O
import ./solver_over.bend as Ov
import ./solver_reach.bend as Re
import ./solver_shelf.bend as Sf
import ./shelf_tree.bend as Tr
import ../../../Shared/proofs/split.bend as By

# The index of who names a name
# =============================
#
# js: the names of defs. refs: what each def names. by: the defs that name a name. full: when j names r, then j is among
# the ones that name r. So the names that Users.go finds are all that rest on the first one (up), and no more (apart).

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Index() -> Data:
  Nm.Trie<Names()>

def Has(a: Names(), k: Name()) -> Data:
  {Th.Names.has(a, k) == True{} : Bool}

# To put in what a def names
# --------------------------

def found_get(-t: Index(), -k: Name(), -js: Names(), h: {Nm.Trie.get(Names(), k, t) == Some{js} : Maybe<&2, Names()>}) -> {U.Users.get(k, t) == js : Names()}:
  Equal.cong(Maybe<&2, Names()>, Names(), m => Y.Refs.list(m), Nm.Trie.get(Names(), k, t), Some{js}, h)

def eq_self(+k: Name()) -> {Sd.Name.is_eq(k, k) == True{} : Bool}:
  Np.name.refl(k)

def has_head(+j: Name(), +js: Names()) -> Has(Con{j, js}, j):
  %Equal.sym(Bool, Sd.Name.is_eq(j, j), True{}, eq_self(j)) : {Bool.or(_, Th.Names.has(js, j)) == True{} : Bool}
  {==}

def put_old(ks: Names(), +new: Bool, +j: Name(), +r: Name(), +i: Name(), +by: Index(), +h: Has(U.Users.get(r, by), i)) -> Has(U.Users.get(r, U.Users.put(new, j, ks, by)), i):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +b = U.Users.has(new, U.Users.get(k, by), j)
      put_old(rest, new, j, r, i, U.Users.put.if(b, j, k, U.Users.get(k, by), by), By.bool(b, b2 => Has(U.Users.get(r, U.Users.put.if(b2, j, k, U.Users.get(k, by), by)), i), By.bool.of(Sd.Name.is_eq(r, k), c => Has(U.Users.get(r, U.Users.put.if(True{}, j, k, U.Users.get(k, by), by)), i), ec => h, ec => h), By.bool.of(Sd.Name.is_eq(r, k), c => Has(U.Users.get(r, U.Users.put.if(False{}, j, k, U.Users.get(k, by), by)), i), ec => (%Np.name.eq(r, k, ec) : Has(U.Users.get(r, Nm.Trie.set(Names(), _, Some{Con{j, U.Users.get(_, by)}}, by)), i); %Equal.sym(Names(), U.Users.get(r, Nm.Trie.set(Names(), r, Some{Con{j, U.Users.get(r, by)}}, by)), Con{j, U.Users.get(r, by)}, found_get(Nm.Trie.set(Names(), r, Some{Con{j, U.Users.get(r, by)}}, by), r, Con{j, U.Users.get(r, by)}, Np.get.same(Names(), r, Some{Con{j, U.Users.get(r, by)}}, by))) : Has(_, i); %Equal.sym(Bool, Th.Names.has(U.Users.get(r, by), i), True{}, h) : {Bool.or(Sd.Name.is_eq(j, i), _) == True{} : Bool}; K.or.t(Sd.Name.is_eq(j, i))), ec => (%Equal.sym(Maybe<&2, Names()>, Nm.Trie.get(Names(), r, Nm.Trie.set(Names(), k, Some{Con{j, U.Users.get(k, by)}}, by)), Nm.Trie.get(Names(), r, by), Np.get.other(Names(), r, k, Some{Con{j, U.Users.get(k, by)}}, by, ec)) : Has(Y.Refs.list(_), i); h))))

def put_new(ks: Names(), +new: Bool, +j: Name(), +r: Name(), +by: Index(), h: Has(ks, r)) -> Has(U.Users.get(r, U.Users.put(new, j, ks, by)), j):
  match ks:
    case Nil{}:
      K.ff(Has(U.Users.get(r, by), j), h)
    case Con{+k, +rest}:
      +b = U.Users.has(new, U.Users.get(k, by), j)
      +by2 = U.Users.put.if(b, j, k, U.Users.get(k, by), by)
      By.bool.of(Sd.Name.is_eq(k, r), b3 => @h4: {Bool.or(b3, Th.Names.has(rest, r)) == True{} : Bool} -> Has(U.Users.get(r, U.Users.put(new, j, rest, by2)), j), eb => h4 => (%Np.name.eq(k, r, eb) : Has(U.Users.get(_, U.Users.put(new, j, rest, by2)), j); put_old(rest, new, j, k, j, by2, By.bool(b, b2 => @h2: ({b2 == True{} : Bool} -> Has(U.Users.get(k, by), j)) -> Has(U.Users.get(k, U.Users.put.if(b2, j, k, U.Users.get(k, by), by)), j), h2 => h2({==}), h2 => (%Equal.sym(Names(), U.Users.get(k, Nm.Trie.set(Names(), k, Some{Con{j, U.Users.get(k, by)}}, by)), Con{j, U.Users.get(k, by)}, found_get(Nm.Trie.set(Names(), k, Some{Con{j, U.Users.get(k, by)}}, by), k, Con{j, U.Users.get(k, by)}, Np.get.same(Names(), k, Some{Con{j, U.Users.get(k, by)}}, by))) : Has(_, j); has_head(j, U.Users.get(k, by))))(y => By.bool(new, is_new => @h3: {U.Users.has(is_new, U.Users.get(k, by), j) == True{} : Bool} -> Has(U.Users.get(k, by), j), h3 => K.ff(Has(U.Users.get(k, by), j), h3), h3 => h3)(y)))), eb => h4 => put_new(rest, new, j, r, by2, h4))(h)

def Refs(refs: Index(), +j: Name()) -> Names():
  Y.Refs.list(Nm.Trie.get(Names(), j, refs))

def add_old(js: Names(), +new: Bool, +refs: Index(), +r: Name(), +i: Name(), +by: Index(), h: Has(U.Users.get(r, by), i)) -> Has(U.Users.get(r, U.Users.add(new, js, refs, by)), i):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      add_old(rest, new, refs, r, i, U.Users.put(new, j, Refs(refs, j), by), put_old(Refs(refs, j), new, j, r, i, by, h))

def add_new(js: Names(), +new: Bool, +refs: Index(), +j: Name(), +r: Name(), +by: Index(), h: Has(js, j), +hr: Has(Refs(refs, j), r)) -> Has(U.Users.get(r, U.Users.add(new, js, refs, by)), j):
  match js:
    case Nil{}:
      K.ff(Has(U.Users.get(r, by), j), h)
    case Con{+k, +rest}:
      By.bool.of(Sd.Name.is_eq(k, j), b => @h2: {Bool.or(b, Th.Names.has(rest, j)) == True{} : Bool} -> Has(U.Users.get(r, U.Users.add(new, rest, refs, U.Users.put(new, k, Refs(refs, k), by))), j), eb => h2 => (%Equal.sym(Name(), k, j, Np.name.eq(k, j, eb)) : Has(U.Users.get(r, U.Users.add(new, rest, refs, U.Users.put(new, _, Refs(refs, _), by))), j); add_old(rest, new, refs, r, j, U.Users.put(new, j, Refs(refs, j), by), put_new(Refs(refs, j), new, j, r, by, hr))), eb => h2 => add_new(rest, new, refs, j, r, U.Users.put(new, k, Refs(refs, k), by), h2, hr))(h)

# The index of a shelf has all
# ----------------------------

def By(x: Sh.Shelf) -> Maybe<&2, Index()>:
  match x:
    case Sh.Shelf{_, _, _, by}:
      by

def none_some(-A: Data, -by: Index(), h: {None{} == Some{by} : Maybe<&2, Index()>}) -> A:
  K.ff(A, Equal.cong(Maybe<&2, Index()>, Bool, m => Maybe.is_some(&2, Index(), m), None{}, Some{by}, h))

def Rf(x: Sh.Shelf) -> Index():
  Re.Ix.refs(Sh.Shelf.x(x))

# after new bodies: j is one of the names ks that were looked at again, or it names what it named
def with_if(b: Bool, +ks: Names(), +refs: Index(), +old: Names(), +by0: Index(), +j: Name(), +r: Name(), eb: {Th.Names.has(ks, j) == b : Bool}, hr: Has(Refs(refs, j), r), eo: {b == False{} : Bool} -> {Refs(refs, j) == old : Names()}, go: Has(old, r) -> Has(U.Users.get(r, by0), j)) ->
  Has(U.Users.get(r, U.Users.add(False{}, ks, refs, by0)), j):
  match b:
    case True{}:
      add_new(ks, False{}, refs, j, r, by0, eb, hr)
    case False{}:
      add_old(ks, b, refs, r, j, by0, go((%eo({==}) : Has(_, r); hr)))

def pick_no(-b: Bool, -x: Re.Found(), -y: Re.Found(), h: {b == False{} : Bool}) -> {Sf.Pick(b, x, y) == y : Re.Found()}:
  %Equal.sym(Bool, b, False{}, h) : {Sf.Pick(_, x, y) == y : Re.Found()}
  {==}

def by_with(+b0: Index(), +ks: Names(), x: Y.Index, -by: Index(), e: {Sh.By.with(Some{b0}, ks, x) == Some{by} : Maybe<&2, Index()>}) -> {U.Users.add(False{}, ks, Re.Ix.refs(x), b0) == by : Index()}:
  match x:
    case Y.Index{+refs, _}:
      Equal.cong(Maybe<&2, Index()>, Index(), m => Maybe.default(&2, Index(), m, Nm.Trie.empty{}), Some{U.Users.add(False{}, ks, refs, b0)}, Some{by}, e)

# after the first edit asked for the index
def spec_there(m: Re.Found(), +ds: Defs(), +j: Name(), -r: Name(), em: {Re.Spec(ds, j) == m : Re.Found()}, h: Has(Y.Refs.list(m), r)) -> Has(Re.Ks(ds), j):
  match m:
    case Some{js}:
      Re.spec_some(ds, j, js, em)
    case None{}:
      K.ff(Has(Re.Ks(ds), j), h)

def users_at(m: Maybe<&2, Index()>, ix: Y.Index, +ns: Names(), +by: Index(), +j: Name(), +r: Name(), e: {Sh.Users.of(m, ix, u => ns) == Some{by} : Maybe<&2, Index()>}, hr: Has(Refs(Re.Ix.refs(ix), j), r), hj: Has(ns, j),
  go: @+b0: Index() -> {m == Some{b0} : Maybe<&2, Index()>} -> Has(Refs(Re.Ix.refs(ix), j), r) -> Has(U.Users.get(r, b0), j)) -> Has(U.Users.get(r, by), j):
  match m ix:
    case Some{_} +ix:
      go(by, e, hr)
    case None{} Y.Index{+refs, _}:
      %Equal.cong(Maybe<&2, Index()>, Index(), m => Maybe.default(&2, Index(), m, Nm.Trie.empty{}), Some{U.Users.add(True{}, ns, refs, Nm.Trie.empty{})}, Some{by}, e) : Has(U.Users.get(r, _), j)
      add_new(ns, True{}, refs, j, r, Nm.Trie.empty{}, hj, hr)

def end_at(m: Maybe<&2, Index()>, +t2: Sh.Tree, +at2: Sf.Ats(), +ix: Y.Index, +ks: Names(), +by: Index(), +j: Name(), +r: Name(), e: {By(Sh.Shelf.at(t2, at2, ix, m, ks)) == Some{by} : Maybe<&2, Index()>},
  hr: Has(Refs(Rf(Sh.Shelf.at(t2, at2, ix, m, ks)), j), r), eo: {Th.Names.has(ks, j) == False{} : Bool} -> {Refs(Rf(Sh.Shelf.at(t2, at2, ix, m, ks)), j) == Refs(Re.Ix.refs(ix), j) : Names()},
  go: @+b0: Index() -> {m == Some{b0} : Maybe<&2, Index()>} -> Has(Refs(Re.Ix.refs(ix), j), r) -> Has(U.Users.get(r, b0), j)) -> Has(U.Users.get(r, by), j):
  match m:
    case None{}:
      none_some(Has(U.Users.get(r, by), j), by, e)
    case Some{+b0}:
      +x2 = Sh.Index.again(ks, t2, at2, ix)
      %by_with(b0, ks, x2, by, e) : Has(U.Users.get(r, _), j)
      with_if(Th.Names.has(ks, j), ks, Re.Ix.refs(x2), Refs(Re.Ix.refs(ix), j), b0, j, r, {==}, hr, eo, y => go(b0, {==}, y))

def full_go(-x: Sh.Shelf, -ds0a: Defs(), p: Sp.Shelf.For<x, ds0a>, +ds: Defs(), +ea: {ds == ds0a : Defs()}, +by: Index(), +j: Name(), +r: Name(), e: {By(x) == Some{by} : Maybe<&2, Index()>}, hr: Has(Refs(Rf(x), j), r)) -> Has(U.Users.get(r, by), j):
  match p:
    case Sp.For.of{ex}:
      none_some(Has(U.Users.get(r, by), j), by, (%ex : {By(_) == Some{by} : Maybe<&2, Index()>}; e))
    case Sp.For.with{+x0, +ds0, +cs, +new, +p, _, _, +ex, _}:
      {\{Sf.Ok: +t => +at => +ix => +m => +e0 => +w2899 => +inv => By.maybe(Index(), m, m2 => @e2: {By(Sh.Shelf.with(Sh.Shelf{t, at, ix, m2}, cs, new)) == Some{by} : Maybe<&2, Index()>} -> @hr2: Has(Refs(Rf(Sh.Shelf.with(Sh.Shelf{t, at, ix, m2}, cs, new)), j), r) -> @eo: ({Th.Names.has(Sf.Fresh(cs, new), j) == False{} : Bool} -> {Refs(Rf(Sh.Shelf.with(Sh.Shelf{t, at, ix, m2}, cs, new)), j) == Refs(Re.Ix.refs(ix), j) : Names()}) -> @go2: (@+b02: Index() -> {m2 == Some{b02} : Maybe<&2, Index()>} -> Has(Refs(Re.Ix.refs(ix), j), r) -> Has(U.Users.get(r, b02), j)) -> Has(U.Users.get(r, by), j), e2 => hr2 => eo => go2 => none_some(Has(U.Users.get(r, by), j), by, e2), +b02 => e2 => hr2 => eo => go2 => (+ks = Sf.Fresh(cs, new); +x2 = Sh.Shelf.x(Sh.Shelf.with(Sh.Shelf{t, at, ix, Some{b02}}, cs, new)); %by_with(b02, ks, x2, by, e2) : Has(U.Users.get(r, _), j); with_if(Th.Names.has(ks, j), ks, Re.Ix.refs(x2), Refs(Re.Ix.refs(ix), j), b02, j, r, {==}, hr2, eo, y2 => go2(b02, {==}, y2))))((%e0 : {By(Sh.Shelf.with(_, cs, new)) == Some{by} : Maybe<&2, Index()>}; (%ex : {By(_) == Some{by} : Maybe<&2, Index()>}; e)))((%e0 : Has(Refs(Rf(Sh.Shelf.with(_, cs, new)), j), r); (%ex : Has(Refs(Rf(_), j), r); hr)))(y3 => (%e0 : {Refs(Rf(Sh.Shelf.with(_, cs, new)), j) == Refs(Rf(_), j) : Names()}; (+ks2 = Sf.Fresh(cs, new); +D0 = Sh.Defs.with(ds0, cs, new); %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.with(x0, cs, new)), Sf.Again(ks2, D0, Sh.Shelf.x(x0)), Sf.index_with(x0, ds0, cs, new, Sf.Ok{t, at, ix, m, e0, w2899, inv})) : {Refs(Re.Ix.refs(_), j) == Refs(Rf(x0), j) : Names()}; Equal.cong(Re.Found(), Names(), m3 => Y.Refs.list(m3), Sf.At2(Sf.Again(ks2, D0, Sh.Shelf.x(x0)), j), Sf.At2(Sh.Shelf.x(x0), j), Equal.trans(Re.Found(), Sf.At2(Sf.Again(ks2, D0, Sh.Shelf.x(x0)), j), Sf.Pick(Th.Names.has(ks2, j), Sf.Spec2(D0, j, Some{Nil{}}), Sf.At2(Sh.Shelf.x(x0), j)), Sf.At2(Sh.Shelf.x(x0), j), Sf.again_all(ks2, D0, Sh.Shelf.x(x0), j), pick_no(Th.Names.has(ks2, j), Sf.Spec2(D0, j, Some{Nil{}}), Sf.At2(Sh.Shelf.x(x0), j), y3))))))(+b03 => y3 => z2 => full_go(x0, ds0, p, ds0, {==}, b03, j, r, (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, m}, e0) : {By(_) == Some{b03} : Maybe<&2, Index()>}; y3), (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, m}, e0) : Has(Refs(Rf(_), j), r); z2))); \{}} : @+h2: Sf.Ok<x0, ds0> -> Has(U.Users.get(r, by), j)}(Sf.shelf_ok(x0, ds0, p))
    case Sp.For.less{+x0, +ds0, +n, +p, +ex, _}:
      full_go(x0, ds0, p, ds0, {==}, by, j, r, (%{\{Sh.Shelf: _ => _ => \{Y.Index: _ => _ => _ => {==}; \{}}; \{}} : @x3: Sh.Shelf -> {By(Sh.Shelf.less(x3, n)) == By(x3) : Maybe<&2, Index()>}}(x0) : {_ == Some{by} : Maybe<&2, Index()>}; %ex : {By(_) == Some{by} : Maybe<&2, Index()>}; e),
        By.bool(Sd.Name.is_eq(n, j), b => @h: Has(Y.Refs.list(Sf.Cut(b, Sf.At2(Sh.Shelf.x(x0), j))), r) -> Has(Y.Refs.list(Sf.At2(Sh.Shelf.x(x0), j)), r), h => K.ff(Has(Y.Refs.list(Sf.At2(Sh.Shelf.x(x0), j)), r), h), h => h)((%Sf.x_less(x0, n, j) : Has(Y.Refs.list(_), r); %ex : Has(Refs(Rf(_), j), r); hr)))
    case Sp.For.end{+x0, +ds0, +d, +p, +ex, _}:
      {\{Sf.Ok: +t3 => +at3 => +ix3 => +m5 => +e03 => +w2900 => +inv2 => (+es = Sf.ended_is(Sh.Tree.end(t3, d), Sh.Def.name(d), at3, ix3, m5); end_at(m5, Tr.Et(Sh.Tree.end(t3, d)), Sf.EndAt(t3, d, at3), ix3, [Sh.Def.name(d)], by, j, r, (%es : {By(_) == Some{by} : Maybe<&2, Index()>}; %e03 : {By(Sh.Shelf.end(_, d)) == Some{by} : Maybe<&2, Index()>}; (%ex : {By(_) == Some{by} : Maybe<&2, Index()>}; e)), (%es : Has(Refs(Rf(_), j), r); %e03 : Has(Refs(Rf(Sh.Shelf.end(_, d)), j), r); (%ex : Has(Refs(Rf(_), j), r); hr)), y5 => (%es : {Refs(Rf(_), j) == Refs(Re.Ix.refs(ix3), j) : Names()}; %e03 : {Refs(Rf(Sh.Shelf.end(_, d)), j) == Refs(Rf(_), j) : Names()}; (+ks3 : Names() = [Sh.Def.name(d)]; +D0 = Sl.Defs.add(ds0, d); %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.end(x0, d)), Sf.Again(ks3, D0, Sh.Shelf.x(x0)), Sf.index_end(x0, ds0, d, Sf.Ok{t3, at3, ix3, m5, e03, w2900, inv2})) : {Refs(Re.Ix.refs(_), j) == Refs(Rf(x0), j) : Names()}; Equal.cong(Re.Found(), Names(), m22 => Y.Refs.list(m22), Sf.At2(Sf.Again(ks3, D0, Sh.Shelf.x(x0)), j), Sf.At2(Sh.Shelf.x(x0), j), Equal.trans(Re.Found(), Sf.At2(Sf.Again(ks3, D0, Sh.Shelf.x(x0)), j), Sf.Pick(Th.Names.has(ks3, j), Sf.Spec2(D0, j, Some{Nil{}}), Sf.At2(Sh.Shelf.x(x0), j)), Sf.At2(Sh.Shelf.x(x0), j), Sf.again_all(ks3, D0, Sh.Shelf.x(x0), j), pick_no(Th.Names.has(ks3, j), Sf.Spec2(D0, j, Some{Nil{}}), Sf.At2(Sh.Shelf.x(x0), j), y5))))), +b05 => y5 => z4 => full_go(x0, ds0, p, ds0, {==}, b05, j, r, (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t3, at3, ix3, m5}, e03) : {By(_) == Some{b05} : Maybe<&2, Index()>}; y5), (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t3, at3, ix3, m5}, e03) : Has(Refs(Rf(_), j), r); z4)))); \{}} : @+h4: Sf.Ok<x0, ds0> -> Has(U.Users.get(r, by), j)}(Sf.shelf_ok(x0, ds0, p))
    case Sp.For.users{+x0, +p, +ex}:
      +p2 : Sp.Shelf.For<x0, ds> = (%Equal.sym(Defs(), ds, ds0a, ea) : Sp.Shelf.For<x0, _>; p)
      +hr = hr
      {\{Sf.Ok: +t2 => +at2 => +ix2 => +m4 => +e02 => +ed => _ => users_at(m4, ix2, Sl.Defs.names(Sh.Tree.defs(t2, Nil{})), by, j, r, (%e02 : {By(Sh.Shelf.users(_)) == Some{by} : Maybe<&2, Index()>}; (%ex : {By(_) == Some{by} : Maybe<&2, Index()>}; e)), (%e02 : Has(Refs(Rf(Sh.Shelf.users(_)), j), r); (%ex : Has(Refs(Rf(_), j), r); hr)), (%Equal.sym(Defs(), Sh.Tree.defs(t2, Nil{}), ds, ed) : Has(Sl.Defs.names(_), j); spec_there(Re.Spec(ds, j), ds, j, r, {==}, (%Sf.serves(x0, ds, p2, j) : Has(Y.Refs.list(_), r); %Sf.users_x(x0) : Has(Refs(Re.Ix.refs(_), j), r); %ex : Has(Refs(Rf(_), j), r); hr))), +b04 => y4 => z3 => full_go(x0, ds0a, p, ds, ea, b04, j, r, (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t2, at2, ix2, m4}, e02) : {By(_) == Some{b04} : Maybe<&2, Index()>}; y4), (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t2, at2, ix2, m4}, e02) : Has(Refs(Rf(_), j), r); z3))); \{}} : @+h3: Sf.Ok<x0, ds> -> Has(U.Users.get(r, by), j)}(Sf.shelf_ok(x0, ds, p2))

# What the walk finds
# -------------------

def Imp(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def imp(a: Bool, -b: Bool, f: {a == True{} : Bool} -> {b == True{} : Bool}) -> {Imp(a, b) == True{} : Bool}:
  match a:
    case True{}:
      f({==})
    case False{}:
      {==}

# the names that were looked at, before a step and after it. a, b: the name r. c, d, x: the name j. x2: whether j is still
# to look at then
def step_ok(a: Bool, b: Bool, c: Bool, d: Bool, x: Bool, x2: Bool, old: {Imp(b, Bool.or(d, Bool.or(c, x))) == True{} : Bool}, near: {Imp(a, Bool.or(b, x2)) == True{} : Bool}, keep: {Imp(x, x2) == True{} : Bool}) ->
  {Imp(Bool.or(a, b), Bool.or(Bool.or(c, d), x2)) == True{} : Bool}:
  match a b c d x x2:
    case False{} False{} _ _ _ _:
      {==}
    case True{} False{} True{} _ _ _:
      {==}
    case True{} False{} False{} True{} _ _:
      {==}
    case True{} False{} False{} False{} _ True{}:
      {==}
    case True{} False{} False{} False{} _ False{}:
      near
    case False{} True{} True{} _ _ _:
      {==}
    case False{} True{} False{} True{} _ _:
      {==}
    case False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{}:
      keep
    case False{} True{} False{} False{} False{} _:
      K.ff({Imp(b, Bool.or(Bool.or(a, a), x2)) == b : Bool}, old)
    case True{} True{} True{} _ _ _:
      {==}
    case True{} True{} False{} True{} _ _:
      {==}
    case True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{}:
      keep
    case True{} True{} False{} False{} False{} _:
      K.ff({Imp(a, Bool.or(Bool.or(c, c), x2)) == a : Bool}, old)

def Near(js: Names(), +k: Name(), +refs: Index(), more: Names()) -> Names():
  U.Users.near(js, k, refs, more)

def near_if(b: Bool, +i: Name(), +j: Name(), +rest: Names(), h: Has(rest, j)) -> Has(U.Near.if(b, i, rest), j):
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(rest, j), b, h) : {Bool.or(Sd.Name.is_eq(i, j), _) == b : Bool}
      K.or.t(Sd.Name.is_eq(i, j))
    case False{}:
      h

def near_old(js: Names(), +k: Name(), +refs: Index(), +more: Names(), +j: Name(), h: Has(more, j)) -> Has(Near(js, k, refs, more), j):
  match js:
    case Nil{}:
      h
    case Con{+i, +rest}:
      near_if(Th.Names.has(Refs(refs, i), k), i, j, Near(rest, k, refs, more), near_old(rest, k, refs, more, j, h))

def near_new(js: Names(), +k: Name(), +refs: Index(), +more: Names(), +j: Name(), h: Has(js, j), +hk: Has(Refs(refs, j), k)) -> Has(Near(js, k, refs, more), j):
  match js:
    case Nil{}:
      K.ff(Has(more, j), h)
    case Con{+i, +rest}:
      By.bool.of(Sd.Name.is_eq(i, j), b => @h2: {Bool.or(b, Th.Names.has(rest, j)) == True{} : Bool} -> Has(U.Near.if(Th.Names.has(Refs(refs, i), k), i, Near(rest, k, refs, more)), j), eb => h2 => (%Equal.sym(Name(), i, j, Np.name.eq(i, j, eb)) : Has(U.Near.if(Th.Names.has(Refs(refs, _), k), _, Near(rest, k, refs, more)), j); %Equal.sym(Bool, Th.Names.has(Refs(refs, j), k), True{}, hk) : Has(U.Near.if(_, j, Near(rest, k, refs, more)), j); has_head(j, Near(rest, k, refs, more))), eb => h2 => near_if(Th.Names.has(Refs(refs, i), k), i, j, Near(rest, k, refs, more), near_new(rest, k, refs, more, j, h2, hk)))(h)

def Todo(b: Bool, +k: Name(), +by: Index(), +refs: Index(), +more: Names()) -> Names():
  U.Todo.if(b, more, u => Near(U.Users.get(k, by), k, refs, more))

def some_is(-s: Nm.Trie<Bool>, -g: Nm.Trie<Bool>, e: {Some{s} == Some{g} : Maybe<&2, Nm.Trie<Bool>>}) -> {s == g : Nm.Trie<Bool>}:
  Equal.cong(Maybe<&2, Nm.Trie<Bool>>, Nm.Trie<Bool>, m => Maybe.default(&2, Nm.Trie<Bool>, m, Nm.Trie.empty{}), Some{s}, Some{g}, e)

# j names r. When r is found, then j is found or still to look at
def Rests(s: Nm.Trie<Bool>, todo: Names(), +j: Name(), +r: Name()) -> Bool:
  +s = s
  Imp(Y.Marks.has(r, s), Bool.or(Y.Marks.has(j, s), Th.Names.has(todo, j)))

def go_up(n: Nat, todo: Names(), +s: Nm.Trie<Bool>, +by: Index(), +refs: Index(), +g: Nm.Trie<Bool>, +j: Name(), +r: Name(), +hr: Has(Refs(refs, j), r), +fu: Has(U.Users.get(r, by), j), e: {U.Users.go(n, todo, s, by, refs) == Some{g} : Maybe<&2, Nm.Trie<Bool>>},
  h: {Rests(s, todo, j, r) == True{} : Bool}) -> {Rests(g, Nil{}, j, r) == True{} : Bool}:
  match n todo:
    case 0n Nil{}:
      %some_is(s, g, e) : {Rests(_, todo, j, r) == True{} : Bool}
      h
    case 1n+_ Nil{}:
      %some_is(s, g, e) : {Rests(_, todo, j, r) == True{} : Bool}
      h
    case 0n Con{_, _}:
      K.ff({Rests(g, Nil{}, j, r) == True{} : Bool}, Equal.cong(Maybe<&2, Nm.Trie<Bool>>, Bool, m => Maybe.is_some(&2, Nm.Trie<Bool>, m), None{}, Some{g}, e))
    case 1n+m Con{+k, +more}:
      +b = Y.Marks.has(k, s)
      +t = Todo(b, k, by, refs, more)
      go_up(m, t, Y.Marks.put(k, s), by, refs, g, j, r, hr, fu, e,
        (%Equal.sym(Bool, Y.Marks.has(r, Y.Marks.put(k, s)), Bool.or(Sd.Name.is_eq(k, r), Y.Marks.has(r, s)), Lf.put_is(k, s, r)) : {Imp(_, Bool.or(Y.Marks.has(j, Y.Marks.put(k, s)), Th.Names.has(t, j))) == True{} : Bool}
          %Equal.sym(Bool, Y.Marks.has(j, Y.Marks.put(k, s)), Bool.or(Sd.Name.is_eq(k, j), Y.Marks.has(j, s)), Lf.put_is(k, s, j)) : {Imp(Bool.or(Sd.Name.is_eq(k, r), Y.Marks.has(r, s)), Bool.or(_, Th.Names.has(t, j))) == True{} : Bool}
          step_ok(Sd.Name.is_eq(k, r), Y.Marks.has(r, s), Sd.Name.is_eq(k, j), Y.Marks.has(j, s), Th.Names.has(more, j), Th.Names.has(t, j), h,
            imp(Sd.Name.is_eq(k, r), Bool.or(Y.Marks.has(r, s), Th.Names.has(t, j)), +y => By.bool(b, +b2 => @eb: {Y.Marks.has(k, s) == b2 : Bool} -> {Bool.or(Y.Marks.has(r, s), Th.Names.has(Todo(b2, k, by, refs, more), j)) == True{} : Bool}, eb => (%Np.name.eq(k, r, y) : {Bool.or(Y.Marks.has(_, s), Th.Names.has(more, j)) == True{} : Bool}; %Equal.sym(Bool, Y.Marks.has(k, s), True{}, eb) : {Bool.or(_, Th.Names.has(more, j)) == True{} : Bool}; {==}), eb => (%Equal.sym(Name(), k, r, Np.name.eq(k, r, y)) : {Bool.or(Y.Marks.has(r, s), Th.Names.has(Near(U.Users.get(_, by), _, refs, more), j)) == True{} : Bool}; %Equal.sym(Bool, Th.Names.has(Near(U.Users.get(r, by), r, refs, more), j), True{}, near_new(U.Users.get(r, by), r, refs, more, j, fu, hr)) : {Bool.or(Y.Marks.has(r, s), _) == True{} : Bool}; K.or.t(Y.Marks.has(r, s))))({==})),
            imp(Th.Names.has(more, j), Th.Names.has(t, j), +y => By.bool(b, b3 => Has(Todo(b3, k, by, refs, more), j), y, near_old(U.Users.get(k, by), k, refs, more, j, y))))))

def Marks() -> Data:
  Nm.Trie<Bool>

def Going(n: Nat, todo: Names(), s: Marks(), by: Index(), refs: Index(), g: Marks()) -> Data:
  {U.Users.go(n, todo, s, by, refs) == Some{g} : Maybe<&2, Marks()>}

# what was found stays
def go_has(n: Nat, todo: Names(), +s: Marks(), +by: Index(), +refs: Index(), +g: Marks(), +i: Name(), e: Going(n, todo, s, by, refs, g), h: Lf.In(s, i)) -> Lf.In(g, i):
  match n todo:
    case 0n Nil{}:
      %some_is(s, g, e) : Lf.In(_, i)
      h
    case 1n+_ Nil{}:
      %some_is(s, g, e) : Lf.In(_, i)
      h
    case 0n Con{_, _}:
      K.ff(Lf.In(g, i), Equal.cong(Maybe<&2, Marks()>, Bool, m => Maybe.is_some(&2, Marks(), m), None{}, Some{g}, e))
    case 1n+m Con{+k, +more}:
      go_has(m, Todo(Y.Marks.has(k, s), k, by, refs, more), Y.Marks.put(k, s), by, refs, g, i, e, Lf.in_put(k, s, i, h))

# the walk of a shelf from the name k
type Walk<-x: Sh.Shelf, -k: Name(), -g: Marks()> is Data:
  Walk{m: Nat, by: Index(), eb: {By(x) == Some{by} : Maybe<&2, Index()>}, e: Going(1n+m, [k], Nm.Trie.empty{}, by, Rf(x), g)}

def walk(x: Sh.Shelf, +k: Name(), -g: Marks(), e: {Sh.Shelf.gone(x, k) == Some{g} : Maybe<&2, Marks()>}) -> Walk<x, k, g>:
  match x:
    case Sh.Shelf{t, at, Y.Index{refs, +n}, Some{+by}}:
      {\{Some: +w2901 => ea2 => e2 => Walk{n, by, {==}, Equal.trans(Maybe<&2, Marks()>, U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), Some{w2901}, Some{g}, ea2, e2)}; \{None: ea2 => e2 => Walk{U.Users.weight(by), by, {==}, e2}; \{}}} : @a2: Maybe<&2, Marks()> -> @ea2: {U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs) == a2 : Maybe<&2, Marks()>} -> @e2: {U.Gone.if(a2, u => U.Users.go(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs)) == Some{g} : Maybe<&2, Marks()>} -> Walk<Sh.Shelf{t, at, Y.Index{refs, n}, Some{by}}, k, g>}(U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), {==}, e)
    case Sh.Shelf{_, _, Y.Index{_, _}, None{}}:
      K.ff(Walk<x, k, g>, Equal.cong(Maybe<&2, Marks()>, Bool, m => Maybe.is_some(&2, Marks(), m), None{}, Some{g}, e))

def gone_n(-x: Sh.Shelf, +k: Name(), +g: Marks(), h: Walk<x, k, g>, +refs: Index(), er: {Rf(x) == refs : Index()}) -> Lf.In(g, k):
  match h:
    case Walk{+m, +by, _, e}:
      go_has(m, Todo(Y.Marks.has(k, Nm.Trie.empty{}), k, by, refs, Nil{}), Y.Marks.put(k, Nm.Trie.empty{}), by, refs, g, k, (%er : Going(1n+m, [k], Nm.Trie.empty{}, by, _, g); e), Lf.in_new(k, Nm.Trie.empty{}))

def up(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +k: Name(), +g: Marks(), h: Walk<x, k, g>, +j: Name(), +r: Name(), +hr: Has(Refs(Rf(x), j), r), hg: Lf.In(g, r)) -> Lf.In(g, j):
  match h:
    case Walk{+m, +by, eb, e}:
      %K.or.f(Y.Marks.has(j, g)) : {_ == True{} : Bool}
      By.bool(Y.Marks.has(r, g), a2 => @h2: {Imp(a2, Bool.or(Y.Marks.has(j, g), False{})) == True{} : Bool} -> @ha2: {a2 == True{} : Bool} -> {Bool.or(Y.Marks.has(j, g), False{}) == True{} : Bool}, h2 => ha2 => h2, h2 => ha2 => K.ff({Bool.or(Y.Marks.has(j, g), False{}) == True{} : Bool}, ha2))(go_up(1n+m, [k], Nm.Trie.empty{}, by, Rf(x), g, j, r, hr, full_go(x, ds, p, ds, {==}, by, j, r, eb, hr), e, (%Equal.sym(Bool, Y.Marks.has(r, Nm.Trie.empty{}), False{}, Ck.marks_empty(r)) : {Imp(_, Bool.or(Y.Marks.has(j, Nm.Trie.empty{}), Th.Names.has([k], j))) == True{} : Bool}; {==})))(hg)

# No more than that
# -----------------

def Outs(ks: Names(), +js: Names()) -> Data:
  Sp.Every(Name(), ks, k => {Th.Names.has(js, k) == False{} : Bool})

def near_out(js: Names(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Names(), +hc: St.Closed(ds, ks), +k: Name(), +more: Names(), +hk: {Th.Names.has(ks, k) == False{} : Bool}, hm: Outs(more, ks)) -> Outs(Near(js, k, Rf(x), more), ks):
  match js:
    case Nil{}:
      hm
    case Con{+i, +rest}:
      {\{False: _ => ea2 => eb2 => hi2 => near_out(rest, x, ds, p, ks, hc, k, more, hk, hm); \{True: \{False: ea2 => eb2 => hi2 => Sp.And{eb2, near_out(rest, x, ds, p, ks, hc, k, more, hk, hm)}; \{True: ea2 => eb2 => hi2 => K.ft(Outs(Con{i, Near(rest, k, Rf(x), more)}, ks), (%O.has_in(Refs(Rf(x), i), ks, k, hi2({==}), ea2) : {_ == False{} : Bool}; hk)); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @ea2: {Th.Names.has(Refs(Rf(x), i), k) == a2 : Bool} -> @eb2: {Th.Names.has(ks, i) == b2 : Bool} -> @hi2: ({b2 == True{} : Bool} -> O.In(Refs(Rf(x), i), ks)) -> Outs(U.Near.if(a2, i, Near(rest, k, Rf(x), more)), ks)}(Th.Names.has(Refs(Rf(x), i), k), Th.Names.has(ks, i), {==}, {==}, y => (%Equal.sym(Re.Found(), Sf.At2(Sh.Shelf.x(x), i), Re.Spec(ds, i), Sf.serves(x, ds, p, i)) : O.In(Y.Refs.list(_), ks); Ov.spec_in(ds, ks, i, y, hc)))

def go_apart(n: Nat, todo: Names(), +s: Marks(), +by: Index(), +g: Marks(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Names(), +hc: St.Closed(ds, ks), e: Going(n, todo, s, by, Rf(x), g), a: R.Apart(ks, s), t: Outs(todo, ks)) -> R.Apart(ks, g):
  match n todo t:
    case 0n Nil{} _:
      %some_is(s, g, e) : R.Apart(ks, _)
      a
    case 1n+_ Nil{} _:
      %some_is(s, g, e) : R.Apart(ks, _)
      a
    case 0n Con{_, _} _:
      K.ff(R.Apart(ks, g), Equal.cong(Maybe<&2, Marks()>, Bool, m => Maybe.is_some(&2, Marks(), m), None{}, Some{g}, e))
    case 1n+m Con{+k, +more} Sp.And{hk, +hm}:
      +hk : {Th.Names.has(ks, k) == False{} : Bool} = hk
      go_apart(m, Todo(Y.Marks.has(k, s), k, by, Rf(x), more), Y.Marks.put(k, s), by, g, x, ds, p, ks, hc, e, Lf.apart_put(ks, k, s, a, hk), By.bool(Y.Marks.has(k, s), b => Outs(Todo(b, k, by, Rf(x), more), ks), hm, near_out(U.Users.get(k, by), x, ds, p, ks, hc, k, more, hk, hm)))

# names that name only each other, and not k, do not go with k
def apart(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Names(), +hc: St.Closed(ds, ks), +k: Name(), hk: {Th.Names.has(ks, k) == False{} : Bool}, +g: Marks(), h: Walk<x, k, g>) -> R.Apart(ks, g):
  match h:
    case Walk{+m, +by, _, e}:
      go_apart(1n+m, [k], Nm.Trie.empty{}, by, g, x, ds, p, ks, hc, e, Lf.apart_empty(ks), Sp.And{hk, Unit{}})

# What does not go names nothing that goes
# ----------------------------------------

def Stays(ds: Defs(), +g: Marks()) -> Data:
  Sp.Every(Bk.Def, ds, d => Lf.Stay<g, d, Lf.Clean(g, d)>)

# the defs a, the last one first, and then xs
def Back(a: Defs(), xs: Defs()) -> Defs():
  match a:
    case Nil{}:
      xs
    case Con{d, more}:
      Back(more, Con{d, xs})

def spec_back(a: Defs(), +xs: Defs(), +k: Name(), +l: Names(), +h: O.In(l, Y.Refs.list(Re.Spec(xs, k)))) -> O.In(l, Y.Refs.list(Re.Spec(Back(a, xs), k))):
  match a:
    case Nil{}:
      h
    case Con{Bk.Def{+n, +T, +v, +o}, +more}:
      spec_back(more, Con{Bk.Def{n, T, v, o}, xs}, k, l, By.bool(Sd.Name.is_eq(n, k), b => O.In(l, Y.Refs.list(Re.Spec.if(b, Re.Ns(T, v), Re.Spec(xs, k)))), Re.in_join_r(l, Re.Ns(T, v), Y.Refs.list(Re.Spec(xs, k)), h), h))

# j is not found. Then nothing that it names is
def clean_refs(l: Names(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +k: Name(), +g: Marks(), +w: Walk<x, k, g>, +j: Name(), +hj: {Y.Marks.has(j, g) == False{} : Bool}, +h: O.In(l, Refs(Rf(x), j))) -> R.Apart(l, g):
  match l:
    case Nil{}:
      Unit{}
    case Con{+r, +rest}:
      +hr = K.and.l(Th.Names.has(Refs(Rf(x), j), r), Th.Names.within(rest, Refs(Rf(x), j)), h)
      Sp.And{By.bool.of(Y.Marks.has(r, g), b => @no: ({b == True{} : Bool} -> {True{} == False{} : Bool}) -> {Y.Marks.has(r, g) == False{} : Bool}, er => no => K.ft({Y.Marks.has(r, g) == False{} : Bool}, no({==})), er => no => er)(y => (%up(x, ds, p, k, g, w, j, r, hr, y) : {_ == False{} : Bool}; hj)),
        clean_refs(rest, x, ds, p, k, g, w, j, hj, K.and.r(Th.Names.has(Refs(Rf(x), j), r), Th.Names.within(rest, Refs(Rf(x), j)), h))}

def stays_go(xs: Defs(), +a: Defs(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +n: Name(), +g: Marks(), +w: Walk<x, n, g>, +e: {Back(a, xs) == ds : Defs()}) -> Stays(xs, g):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Sp.And{By.bool.of(Y.Marks.has(k, g), b => Lf.Stay<g, Bk.Def{k, T, v, o}, Lf.Clean(g, Bk.Def{k, T, v, o})>, +eb => Lf.Stay.out{eb}, +eb => (+l = Re.Ns(T, v); +a2 = clean_refs(l, x, ds, p, n, g, w, k, eb, (%Equal.sym(Re.Found(), Sf.At2(Sh.Shelf.x(x), k), Re.Spec(ds, k), Sf.serves(x, ds, p, k)) : O.In(Re.Ns(T, v), Y.Refs.list(_)) %e : O.In(Re.Ns(T, v), Y.Refs.list(Re.Spec(_, k))) spec_back(a, xs, k, Re.Ns(T, v), (%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, eq_self(k)) : O.In(Re.Ns(T, v), Y.Refs.list(Re.Spec.if(_, Re.Ns(T, v), Re.Spec(rest, k)))); Re.in_join_l(Re.Ns(T, v), Re.Ns(T, v), Y.Refs.list(Re.Spec(rest, k)), O.in_self(Re.Ns(T, v))))))); Lf.Stay.in{R.or_no(Y.Marks.has(k, g), Bool.or(E.Term.hits(T, g), E.Term.hits(v, g)), eb, R.or_no(E.Term.hits(T, g), E.Term.hits(v, g), R.no_hits(T, l, g, a2, Re.sn_within(T, Re.Sn(v, Nil{}), l, O.in_self(l))), R.no_hits(v, l, g, a2, Re.sn_within(v, Nil{}, l, Re.sn_tail(T, Re.Sn(v, Nil{}), l, O.in_self(l))))))})),
        stays_go(rest, Con{Bk.Def{k, T, v, o}, a}, x, ds, p, n, g, w, e)}

def stays_all(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +n: Name(), +g: Marks(), +w: Walk<x, n, g>) -> Stays(ds, g):
  stays_go(ds, Nil{}, x, ds, p, n, g, w, {==})

def stays_keep(ds: Defs(), +ks: Names(), +g: Marks(), h: Stays(ds, g)) -> Stays(D.Defs.keep(ds, ks), g):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Sp.And{a, +b}:
      By.bool(Th.Names.has(ks, k), b2 => Stays(D.Defs.keep.if(b2, Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks)), g), Sp.And{a, stays_keep(rest, ks, g, b)}, stays_keep(rest, ks, g, b))

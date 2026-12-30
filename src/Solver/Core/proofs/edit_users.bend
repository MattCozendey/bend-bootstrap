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
import ./ctx.bend as Ctx

# The index of who names a name
# =============================
#
# js: the names of defs. refs: what each def names. by: the defs that name a name. full: when j names r, then j is among
# the ones that name r. So the names that Users.go finds are all that rest on the first one (up), and no more (apart).

def Index() -> Data:
  Nm.Trie<Ctx.Names()>

def Has(a: Ctx.Names(), k: Ctx.Name()) -> Data:
  {Th.Names.has(a, k) == True{} : Bool}

# To put in what a def names
# --------------------------

def found_get(-t: Index(), -k: Ctx.Name(), -js: Ctx.Names(), h: {Nm.Trie.get(Ctx.Names(), k, t) == Some{js} : Maybe<&2, Ctx.Names()>}) -> {U.Users.get(k, t) == js : Ctx.Names()}:
  Equal.cong(Maybe<&2, Ctx.Names()>, Ctx.Names(), m => Y.Refs.list(m), Nm.Trie.get(Ctx.Names(), k, t), Some{js}, h)

def eq_self(+k: Ctx.Name()) -> {Sd.Name.is_eq(k, k) == True{} : Bool}:
  Np.name.refl(k)

def has_head(+j: Ctx.Name(), +js: Ctx.Names()) -> Has(Con{j, js}, j):
  %Equal.sym(Bool, Sd.Name.is_eq(j, j), True{}, eq_self(j)) : {Bool.or(_, Th.Names.has(js, j)) == True{} : Bool}
  {==}

# what one name has after one step
def if_new(b: Bool, +j: Ctx.Name(), +k: Ctx.Name(), +by: Index(), h: {b == True{} : Bool} -> Has(U.Users.get(k, by), j)) -> Has(U.Users.get(k, U.Users.put.if(b, j, k, U.Users.get(k, by), by)), j):
  match b:
    case True{}:
      h({==})
    case False{}:
      %Equal.sym(Ctx.Names(), U.Users.get(k, Nm.Trie.set(Ctx.Names(), k, Some{Con{j, U.Users.get(k, by)}}, by)), Con{j, U.Users.get(k, by)},
        found_get(Nm.Trie.set(Ctx.Names(), k, Some{Con{j, U.Users.get(k, by)}}, by), k, Con{j, U.Users.get(k, by)}, Np.get.same(Ctx.Names(), k, Some{Con{j, U.Users.get(k, by)}}, by))) : Has(_, j)
      has_head(j, U.Users.get(k, by))

# and it has all that it had
def if_old(b: Bool, c: Bool, +j: Ctx.Name(), +k: Ctx.Name(), +r: Ctx.Name(), +i: Ctx.Name(), +by: Index(), ec: {Sd.Name.is_eq(r, k) == c : Bool}, h: Has(U.Users.get(r, by), i)) -> Has(U.Users.get(r, U.Users.put.if(b, j, k, U.Users.get(k, by), by)), i):
  match b c:
    case True{} _:
      h
    case False{} True{}:
      %Np.name.eq(r, k, ec) : Has(U.Users.get(r, Nm.Trie.set(Ctx.Names(), _, Some{Con{j, U.Users.get(_, by)}}, by)), i)
      %Equal.sym(Ctx.Names(), U.Users.get(r, Nm.Trie.set(Ctx.Names(), r, Some{Con{j, U.Users.get(r, by)}}, by)), Con{j, U.Users.get(r, by)},
        found_get(Nm.Trie.set(Ctx.Names(), r, Some{Con{j, U.Users.get(r, by)}}, by), r, Con{j, U.Users.get(r, by)}, Np.get.same(Ctx.Names(), r, Some{Con{j, U.Users.get(r, by)}}, by))) : Has(_, i)
      %Equal.sym(Bool, Th.Names.has(U.Users.get(r, by), i), True{}, h) : {Bool.or(Sd.Name.is_eq(j, i), _) == True{} : Bool}
      K.or.t(Sd.Name.is_eq(j, i))
    case False{} False{}:
      %Equal.sym(Maybe<&2, Ctx.Names()>, Nm.Trie.get(Ctx.Names(), r, Nm.Trie.set(Ctx.Names(), k, Some{Con{j, U.Users.get(k, by)}}, by)), Nm.Trie.get(Ctx.Names(), r, by), Np.get.other(Ctx.Names(), r, k, Some{Con{j, U.Users.get(k, by)}}, by, ec)) : Has(Y.Refs.list(_), i)
      h

def known(is_new: Bool, +js: Ctx.Names(), +j: Ctx.Name(), h: {U.Users.has(is_new, js, j) == True{} : Bool}) -> Has(js, j):
  match is_new:
    case True{}:
      K.ff(Has(js, j), h)
    case False{}:
      h

def put_old(ks: Ctx.Names(), +new: Bool, +j: Ctx.Name(), +r: Ctx.Name(), +i: Ctx.Name(), +by: Index(), h: Has(U.Users.get(r, by), i)) -> Has(U.Users.get(r, U.Users.put(new, j, ks, by)), i):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +b = U.Users.has(new, U.Users.get(k, by), j)
      put_old(rest, new, j, r, i, U.Users.put.if(b, j, k, U.Users.get(k, by), by), if_old(b, Sd.Name.is_eq(r, k), j, k, r, i, by, {==}, h))

def put_new_if(b: Bool, +k: Ctx.Name(), +rest: Ctx.Names(), +new: Bool, +j: Ctx.Name(), +r: Ctx.Name(), +by: Index(), eb: {Sd.Name.is_eq(k, r) == b : Bool}, h: {Bool.or(b, Th.Names.has(rest, r)) == True{} : Bool}, go: Has(rest, r) -> Has(U.Users.get(r, U.Users.put(new, j, rest, by)), j),
  here: Has(U.Users.get(k, by), j)) -> Has(U.Users.get(r, U.Users.put(new, j, rest, by)), j):
  match b:
    case True{}:
      %Np.name.eq(k, r, eb) : Has(U.Users.get(_, U.Users.put(new, j, rest, by)), j)
      put_old(rest, new, j, k, j, by, here)
    case False{}:
      go(h)

def put_new(ks: Ctx.Names(), +new: Bool, +j: Ctx.Name(), +r: Ctx.Name(), +by: Index(), h: Has(ks, r)) -> Has(U.Users.get(r, U.Users.put(new, j, ks, by)), j):
  match ks:
    case Nil{}:
      K.ff(Has(U.Users.get(r, by), j), h)
    case Con{+k, +rest}:
      +b = U.Users.has(new, U.Users.get(k, by), j)
      +by2 = U.Users.put.if(b, j, k, U.Users.get(k, by), by)
      put_new_if(Sd.Name.is_eq(k, r), k, rest, new, j, r, by2, {==}, h, y => put_new(rest, new, j, r, by2, y), if_new(b, j, k, by, y => known(new, U.Users.get(k, by), j, y)))

def Refs(refs: Index(), +j: Ctx.Name()) -> Ctx.Names():
  Y.Refs.list(Nm.Trie.get(Ctx.Names(), j, refs))

def add_old(js: Ctx.Names(), +new: Bool, +refs: Index(), +r: Ctx.Name(), +i: Ctx.Name(), +by: Index(), h: Has(U.Users.get(r, by), i)) -> Has(U.Users.get(r, U.Users.add(new, js, refs, by)), i):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      add_old(rest, new, refs, r, i, U.Users.put(new, j, Refs(refs, j), by), put_old(Refs(refs, j), new, j, r, i, by, h))

def add_new_if(b: Bool, +k: Ctx.Name(), +rest: Ctx.Names(), +new: Bool, +refs: Index(), +j: Ctx.Name(), +r: Ctx.Name(), +by: Index(), eb: {Sd.Name.is_eq(k, j) == b : Bool}, h: {Bool.or(b, Th.Names.has(rest, j)) == True{} : Bool}, hr: Has(Refs(refs, j), r),
  go: Has(rest, j) -> Has(Refs(refs, j), r) -> Has(U.Users.get(r, U.Users.add(new, rest, refs, U.Users.put(new, k, Refs(refs, k), by))), j)) -> Has(U.Users.get(r, U.Users.add(new, rest, refs, U.Users.put(new, k, Refs(refs, k), by))), j):
  match b:
    case True{}:
      %Equal.sym(Ctx.Name(), k, j, Np.name.eq(k, j, eb)) : Has(U.Users.get(r, U.Users.add(new, rest, refs, U.Users.put(new, _, Refs(refs, _), by))), j)
      add_old(rest, new, refs, r, j, U.Users.put(new, j, Refs(refs, j), by), put_new(Refs(refs, j), new, j, r, by, hr))
    case False{}:
      go(h, hr)

def add_new(js: Ctx.Names(), +new: Bool, +refs: Index(), +j: Ctx.Name(), +r: Ctx.Name(), +by: Index(), h: Has(js, j), hr: Has(Refs(refs, j), r)) -> Has(U.Users.get(r, U.Users.add(new, js, refs, by)), j):
  match js:
    case Nil{}:
      K.ff(Has(U.Users.get(r, by), j), h)
    case Con{+k, +rest}:
      add_new_if(Sd.Name.is_eq(k, j), k, rest, new, refs, j, r, by, {==}, h, hr, y => z => add_new(rest, new, refs, j, r, U.Users.put(new, k, Refs(refs, k), by), y, z))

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
def with_if(b: Bool, +ks: Ctx.Names(), +refs: Index(), +old: Ctx.Names(), +by0: Index(), +j: Ctx.Name(), +r: Ctx.Name(), eb: {Th.Names.has(ks, j) == b : Bool}, hr: Has(Refs(refs, j), r), eo: {b == False{} : Bool} -> {Refs(refs, j) == old : Ctx.Names()}, go: Has(old, r) -> Has(U.Users.get(r, by0), j)) ->
  Has(U.Users.get(r, U.Users.add(False{}, ks, refs, by0)), j):
  match b:
    case True{}:
      add_new(ks, False{}, refs, j, r, by0, eb, hr)
    case False{}:
      add_old(ks, False{}, refs, r, j, by0, go((%eo({==}) : Has(_, r); hr)))

def pick_no(-b: Bool, -x: Re.Found(), -y: Re.Found(), h: {b == False{} : Bool}) -> {Sf.Pick(b, x, y) == y : Re.Found()}:
  %Equal.sym(Bool, b, False{}, h) : {Sf.Pick(_, x, y) == y : Re.Found()}
  {==}

def by_with(+b0: Index(), +ks: Ctx.Names(), x: Y.Index, -by: Index(), e: {Sh.By.with(Some{b0}, ks, x) == Some{by} : Maybe<&2, Index()>}) -> {U.Users.add(False{}, ks, Re.Ix.refs(x), b0) == by : Index()}:
  match x:
    case Y.Index{+refs, _}:
      Equal.cong(Maybe<&2, Index()>, Index(), m => Maybe.default(&2, Index(), m, Nm.Trie.empty{}), Some{U.Users.add(False{}, ks, refs, b0)}, Some{by}, e)

# what a def named that was not looked at again
def as_before(+x0: Sh.Shelf, +ds0: Ctx.Defs(), +cs: Sf.Choices(), +new: Sf.News(), h: Sf.Ok<x0, ds0>, +j: Ctx.Name(), hj: {Th.Names.has(Sf.Fresh(cs, new), j) == False{} : Bool}) -> {Refs(Rf(Sh.Shelf.with(x0, cs, new)), j) == Refs(Rf(x0), j) : Ctx.Names()}:
  +ks = Sf.Fresh(cs, new)
  +D0 = Sh.Defs.with(ds0, cs, new)
  %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.with(x0, cs, new)), Sf.Again(ks, D0, Sh.Shelf.x(x0)), Sf.index_with(x0, ds0, cs, new, h)) : {Refs(Re.Ix.refs(_), j) == Refs(Rf(x0), j) : Ctx.Names()}
  Equal.cong(Re.Found(), Ctx.Names(), m => Y.Refs.list(m), Sf.At2(Sf.Again(ks, D0, Sh.Shelf.x(x0)), j), Sf.At2(Sh.Shelf.x(x0), j),
    Equal.trans(Re.Found(), Sf.At2(Sf.Again(ks, D0, Sh.Shelf.x(x0)), j), Sf.Pick(Th.Names.has(ks, j), Sf.Spec2(D0, j, Some{Nil{}}), Sf.At2(Sh.Shelf.x(x0), j)), Sf.At2(Sh.Shelf.x(x0), j), Sf.again_all(ks, D0, Sh.Shelf.x(x0), j),
      pick_no(Th.Names.has(ks, j), Sf.Spec2(D0, j, Some{Nil{}}), Sf.At2(Sh.Shelf.x(x0), j), hj)))

def full_at(m: Maybe<&2, Index()>, +t: Sh.Tree, +at: Sf.Ats(), +ix: Y.Index, +cs: Sf.Choices(), +new: Sf.News(), +by: Index(), +j: Ctx.Name(), +r: Ctx.Name(), e: {By(Sh.Shelf.with(Sh.Shelf{t, at, ix, m}, cs, new)) == Some{by} : Maybe<&2, Index()>},
  hr: Has(Refs(Rf(Sh.Shelf.with(Sh.Shelf{t, at, ix, m}, cs, new)), j), r), eo: {Th.Names.has(Sf.Fresh(cs, new), j) == False{} : Bool} -> {Refs(Rf(Sh.Shelf.with(Sh.Shelf{t, at, ix, m}, cs, new)), j) == Refs(Re.Ix.refs(ix), j) : Ctx.Names()},
  go: @+b0: Index() -> {m == Some{b0} : Maybe<&2, Index()>} -> Has(Refs(Re.Ix.refs(ix), j), r) -> Has(U.Users.get(r, b0), j)) -> Has(U.Users.get(r, by), j):
  match m:
    case None{}:
      none_some(Has(U.Users.get(r, by), j), by, e)
    case Some{+b0}:
      +ks = Sf.Fresh(cs, new)
      +x2 = Sh.Shelf.x(Sh.Shelf.with(Sh.Shelf{t, at, ix, Some{b0}}, cs, new))
      %by_with(b0, ks, x2, by, e) : Has(U.Users.get(r, _), j)
      with_if(Th.Names.has(ks, j), ks, Re.Ix.refs(x2), Refs(Re.Ix.refs(ix), j), b0, j, r, {==}, hr, eo, y => go(b0, {==}, y))

def full_with(+x0: Sh.Shelf, +ds0: Ctx.Defs(), +cs: Sf.Choices(), +new: Sf.News(), +h: Sf.Ok<x0, ds0>, +by: Index(), +j: Ctx.Name(), +r: Ctx.Name(), e: {By(Sh.Shelf.with(x0, cs, new)) == Some{by} : Maybe<&2, Index()>}, hr: Has(Refs(Rf(Sh.Shelf.with(x0, cs, new)), j), r),
  go: @+b0: Index() -> {By(x0) == Some{b0} : Maybe<&2, Index()>} -> Has(Refs(Rf(x0), j), r) -> Has(U.Users.get(r, b0), j)) -> Has(U.Users.get(r, by), j):
  match h:
    case Sf.Ok{+t, +at, +ix, +m, +e0, ed, +inv}:
      full_at(m, t, at, ix, cs, new, by, j, r, (%e0 : {By(Sh.Shelf.with(_, cs, new)) == Some{by} : Maybe<&2, Index()>}; e), (%e0 : Has(Refs(Rf(Sh.Shelf.with(_, cs, new)), j), r); hr),
        y => (%e0 : {Refs(Rf(Sh.Shelf.with(_, cs, new)), j) == Refs(Rf(_), j) : Ctx.Names()}; as_before(x0, ds0, cs, new, Sf.Ok{t, at, ix, m, e0, ed, inv}, j, y)),
        +b0 => y => z => go(b0, (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, m}, e0) : {By(_) == Some{b0} : Maybe<&2, Index()>}; y), (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, m}, e0) : Has(Refs(Rf(_), j), r); z)))

# after the first edit asked for the index
def spec_there(m: Re.Found(), +ds: Ctx.Defs(), +j: Ctx.Name(), -r: Ctx.Name(), em: {Re.Spec(ds, j) == m : Re.Found()}, h: Has(Y.Refs.list(m), r)) -> Has(Re.Ks(ds), j):
  match m:
    case Some{js}:
      Re.spec_some(ds, j, js, em)
    case None{}:
      K.ff(Has(Re.Ks(ds), j), h)

def users_at(m: Maybe<&2, Index()>, ix: Y.Index, +ns: Ctx.Names(), +by: Index(), +j: Ctx.Name(), +r: Ctx.Name(), e: {Sh.Users.of(m, ix, u => ns) == Some{by} : Maybe<&2, Index()>}, hr: Has(Refs(Re.Ix.refs(ix), j), r), hj: Has(ns, j),
  go: @+b0: Index() -> {m == Some{b0} : Maybe<&2, Index()>} -> Has(Refs(Re.Ix.refs(ix), j), r) -> Has(U.Users.get(r, b0), j)) -> Has(U.Users.get(r, by), j):
  match m ix:
    case Some{+b0} +ix:
      go(by, e, hr)
    case None{} Y.Index{+refs, _}:
      %Equal.cong(Maybe<&2, Index()>, Index(), m => Maybe.default(&2, Index(), m, Nm.Trie.empty{}), Some{U.Users.add(True{}, ns, refs, Nm.Trie.empty{})}, Some{by}, e) : Has(U.Users.get(r, _), j)
      add_new(ns, True{}, refs, j, r, Nm.Trie.empty{}, hj, hr)

def full_users(-x0: Sh.Shelf, +ds: Ctx.Defs(), +h: Sf.Ok<x0, ds>, +by: Index(), +j: Ctx.Name(), +r: Ctx.Name(), e: {By(Sh.Shelf.users(x0)) == Some{by} : Maybe<&2, Index()>}, hr: Has(Refs(Rf(Sh.Shelf.users(x0)), j), r), hj: Has(Re.Ks(ds), j),
  go: @+b0: Index() -> {By(x0) == Some{b0} : Maybe<&2, Index()>} -> Has(Refs(Rf(x0), j), r) -> Has(U.Users.get(r, b0), j)) -> Has(U.Users.get(r, by), j):
  match h:
    case Sf.Ok{+t, +at, +ix, +m, +e0, +ed, _}:
      users_at(m, ix, Sl.Defs.names(Sh.Tree.defs(t, Nil{})), by, j, r, (%e0 : {By(Sh.Shelf.users(_)) == Some{by} : Maybe<&2, Index()>}; e), (%e0 : Has(Refs(Rf(Sh.Shelf.users(_)), j), r); hr), (%Equal.sym(Ctx.Defs(), Sh.Tree.defs(t, Nil{}), ds, ed) : Has(Sl.Defs.names(_), j); hj),
        +b0 => y => z => go(b0, (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, m}, e0) : {By(_) == Some{b0} : Maybe<&2, Index()>}; y), (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, m}, e0) : Has(Refs(Rf(_), j), r); z)))

# after a def went
def by_less(x: Sh.Shelf, -n: Ctx.Name()) -> {By(Sh.Shelf.less(x, n)) == By(x) : Maybe<&2, Index()>}:
  match x:
    case Sh.Shelf{t, at, Y.Index{refs, m}, by}:
      {==}

def cut_has(b: Bool, -m: Re.Found(), +r: Ctx.Name(), h: Has(Y.Refs.list(Sf.Cut(b, m)), r)) -> Has(Y.Refs.list(m), r):
  match b:
    case True{}:
      K.ff(Has(Y.Refs.list(m), r), h)
    case False{}:
      h

# after a def was put at the end
def end_as_before(+x0: Sh.Shelf, +ds0: Ctx.Defs(), +d: Bk.Def, h: Sf.Ok<x0, ds0>, +j: Ctx.Name(), hj: {Th.Names.has([Sh.Def.name(d)], j) == False{} : Bool}) -> {Refs(Rf(Sh.Shelf.end(x0, d)), j) == Refs(Rf(x0), j) : Ctx.Names()}:
  +ks : Ctx.Names() = [Sh.Def.name(d)]
  +D0 = Sl.Defs.add(ds0, d)
  %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.end(x0, d)), Sf.Again(ks, D0, Sh.Shelf.x(x0)), Sf.index_end(x0, ds0, d, h)) : {Refs(Re.Ix.refs(_), j) == Refs(Rf(x0), j) : Ctx.Names()}
  Equal.cong(Re.Found(), Ctx.Names(), m => Y.Refs.list(m), Sf.At2(Sf.Again(ks, D0, Sh.Shelf.x(x0)), j), Sf.At2(Sh.Shelf.x(x0), j),
    Equal.trans(Re.Found(), Sf.At2(Sf.Again(ks, D0, Sh.Shelf.x(x0)), j), Sf.Pick(Th.Names.has(ks, j), Sf.Spec2(D0, j, Some{Nil{}}), Sf.At2(Sh.Shelf.x(x0), j)), Sf.At2(Sh.Shelf.x(x0), j), Sf.again_all(ks, D0, Sh.Shelf.x(x0), j),
      pick_no(Th.Names.has(ks, j), Sf.Spec2(D0, j, Some{Nil{}}), Sf.At2(Sh.Shelf.x(x0), j), hj)))

def end_at(m: Maybe<&2, Index()>, +t2: Sh.Tree, +at2: Sf.Ats(), +ix: Y.Index, +ks: Ctx.Names(), +by: Index(), +j: Ctx.Name(), +r: Ctx.Name(), e: {By(Sh.Shelf.at(t2, at2, ix, m, ks)) == Some{by} : Maybe<&2, Index()>},
  hr: Has(Refs(Rf(Sh.Shelf.at(t2, at2, ix, m, ks)), j), r), eo: {Th.Names.has(ks, j) == False{} : Bool} -> {Refs(Rf(Sh.Shelf.at(t2, at2, ix, m, ks)), j) == Refs(Re.Ix.refs(ix), j) : Ctx.Names()},
  go: @+b0: Index() -> {m == Some{b0} : Maybe<&2, Index()>} -> Has(Refs(Re.Ix.refs(ix), j), r) -> Has(U.Users.get(r, b0), j)) -> Has(U.Users.get(r, by), j):
  match m:
    case None{}:
      none_some(Has(U.Users.get(r, by), j), by, e)
    case Some{+b0}:
      +x2 = Sh.Index.again(ks, t2, at2, ix)
      %by_with(b0, ks, x2, by, e) : Has(U.Users.get(r, _), j)
      with_if(Th.Names.has(ks, j), ks, Re.Ix.refs(x2), Refs(Re.Ix.refs(ix), j), b0, j, r, {==}, hr, eo, y => go(b0, {==}, y))

def end_shelf(+t: Sh.Tree, +at: Sf.Ats(), +ix: Y.Index, +m: Maybe<&2, Index()>, +d: Bk.Def) -> {Sh.Shelf.end(Sh.Shelf{t, at, ix, m}, d) == Sh.Shelf.at(Tr.Et(Sh.Tree.end(t, d)), Sf.EndAt(t, d, at), ix, m, [Sh.Def.name(d)]) : Sh.Shelf}:
  Sf.ended_is(Sh.Tree.end(t, d), Sh.Def.name(d), at, ix, m)

def full_end(+x0: Sh.Shelf, +ds0: Ctx.Defs(), +d: Bk.Def, +h: Sf.Ok<x0, ds0>, +by: Index(), +j: Ctx.Name(), +r: Ctx.Name(), e: {By(Sh.Shelf.end(x0, d)) == Some{by} : Maybe<&2, Index()>}, hr: Has(Refs(Rf(Sh.Shelf.end(x0, d)), j), r),
  go: @+b0: Index() -> {By(x0) == Some{b0} : Maybe<&2, Index()>} -> Has(Refs(Rf(x0), j), r) -> Has(U.Users.get(r, b0), j)) -> Has(U.Users.get(r, by), j):
  match h:
    case Sf.Ok{+t, +at, +ix, +m, +e0, ed, +inv}:
      +es = end_shelf(t, at, ix, m, d)
      end_at(m, Tr.Et(Sh.Tree.end(t, d)), Sf.EndAt(t, d, at), ix, [Sh.Def.name(d)], by, j, r, (%es : {By(_) == Some{by} : Maybe<&2, Index()>}; %e0 : {By(Sh.Shelf.end(_, d)) == Some{by} : Maybe<&2, Index()>}; e),
        (%es : Has(Refs(Rf(_), j), r); %e0 : Has(Refs(Rf(Sh.Shelf.end(_, d)), j), r); hr),
        y => (%es : {Refs(Rf(_), j) == Refs(Re.Ix.refs(ix), j) : Ctx.Names()}; %e0 : {Refs(Rf(Sh.Shelf.end(_, d)), j) == Refs(Rf(_), j) : Ctx.Names()}; end_as_before(x0, ds0, d, Sf.Ok{t, at, ix, m, e0, ed, inv}, j, y)),
        +b0 => y => z => go(b0, (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, m}, e0) : {By(_) == Some{b0} : Maybe<&2, Index()>}; y), (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, m}, e0) : Has(Refs(Rf(_), j), r); z)))

def full_go(-x: Sh.Shelf, -ds0a: Ctx.Defs(), p: Sp.Shelf.For<x, ds0a>, +ds: Ctx.Defs(), +ea: {ds == ds0a : Ctx.Defs()}, +by: Index(), +j: Ctx.Name(), +r: Ctx.Name(), e: {By(x) == Some{by} : Maybe<&2, Index()>}, hr: Has(Refs(Rf(x), j), r)) -> Has(U.Users.get(r, by), j):
  match p:
    case Sp.For.of{ex}:
      none_some(Has(U.Users.get(r, by), j), by, (%ex : {By(_) == Some{by} : Maybe<&2, Index()>}; e))
    case Sp.For.with{+x0, +ds0, +cs, +new, +p, _, _, +ex, _}:
      full_with(x0, ds0, cs, new, Sf.shelf_ok(x0, ds0, p), by, j, r, (%ex : {By(_) == Some{by} : Maybe<&2, Index()>}; e), (%ex : Has(Refs(Rf(_), j), r); hr), +b0 => y => z => full_go(x0, ds0, p, ds0, {==}, b0, j, r, y, z))
    case Sp.For.less{+x0, +ds0, +n, +p, +ex, _}:
      full_go(x0, ds0, p, ds0, {==}, by, j, r, (%by_less(x0, n) : {_ == Some{by} : Maybe<&2, Index()>}; %ex : {By(_) == Some{by} : Maybe<&2, Index()>}; e),
        cut_has(Sd.Name.is_eq(n, j), Sf.At2(Sh.Shelf.x(x0), j), r, (%Sf.x_less(x0, n, j) : Has(Y.Refs.list(_), r); %ex : Has(Refs(Rf(_), j), r); hr)))
    case Sp.For.end{+x0, +ds0, +d, +p, +ex, _}:
      full_end(x0, ds0, d, Sf.shelf_ok(x0, ds0, p), by, j, r, (%ex : {By(_) == Some{by} : Maybe<&2, Index()>}; e), (%ex : Has(Refs(Rf(_), j), r); hr), +b0 => y => z => full_go(x0, ds0, p, ds0, {==}, b0, j, r, y, z))
    case Sp.For.users{+x0, +p, +ex}:
      +p2 : Sp.Shelf.For<x0, ds> = (%Equal.sym(Ctx.Defs(), ds, ds0a, ea) : Sp.Shelf.For<x0, _>; p)
      +hr = hr
      full_users(x0, ds, Sf.shelf_ok(x0, ds, p2), by, j, r, (%ex : {By(_) == Some{by} : Maybe<&2, Index()>}; e), (%ex : Has(Refs(Rf(_), j), r); hr),
        spec_there(Re.Spec(ds, j), ds, j, r, {==}, (%Sf.serves(x0, ds, p2, j) : Has(Y.Refs.list(_), r); %Sf.users_x(x0) : Has(Refs(Re.Ix.refs(_), j), r); %ex : Has(Refs(Rf(_), j), r); hr)), +b0 => y => z => full_go(x0, ds0a, p, ds, ea, b0, j, r, y, z))

# when j names r, then j is among the ones that name r
def full(+x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +by: Index(), +j: Ctx.Name(), +r: Ctx.Name(), e: {By(x) == Some{by} : Maybe<&2, Index()>}, hr: Has(Refs(Rf(x), j), r)) -> Has(U.Users.get(r, by), j):
  full_go(x, ds, p, ds, {==}, by, j, r, e, hr)

# What the walk finds
# -------------------

def Imp(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def mp(a: Bool, -b: Bool, h: {Imp(a, b) == True{} : Bool}, ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, ha)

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
      K.ff({Imp(True{}, Bool.or(Bool.or(False{}, False{}), x2)) == True{} : Bool}, old)
    case True{} True{} True{} _ _ _:
      {==}
    case True{} True{} False{} True{} _ _:
      {==}
    case True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{}:
      keep
    case True{} True{} False{} False{} False{} _:
      K.ff({Imp(True{}, Bool.or(Bool.or(False{}, False{}), x2)) == True{} : Bool}, old)

def Near(js: Ctx.Names(), +k: Ctx.Name(), +refs: Index(), more: Ctx.Names()) -> Ctx.Names():
  U.Users.near(js, k, refs, more)

def near_if(b: Bool, +i: Ctx.Name(), +j: Ctx.Name(), +rest: Ctx.Names(), h: Has(rest, j)) -> Has(U.Near.if(b, i, rest), j):
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(rest, j), True{}, h) : {Bool.or(Sd.Name.is_eq(i, j), _) == True{} : Bool}
      K.or.t(Sd.Name.is_eq(i, j))
    case False{}:
      h

def near_old(js: Ctx.Names(), +k: Ctx.Name(), +refs: Index(), +more: Ctx.Names(), +j: Ctx.Name(), h: Has(more, j)) -> Has(Near(js, k, refs, more), j):
  match js:
    case Nil{}:
      h
    case Con{+i, +rest}:
      near_if(Th.Names.has(Refs(refs, i), k), i, j, Near(rest, k, refs, more), near_old(rest, k, refs, more, j, h))

def near_new_if(b: Bool, +i: Ctx.Name(), +j: Ctx.Name(), +k: Ctx.Name(), +refs: Index(), +rest: Ctx.Names(), -r: Bool, eb: {Sd.Name.is_eq(i, j) == b : Bool}, hk: Has(Refs(refs, j), k), h: {Bool.or(b, r) == True{} : Bool}, go: {r == True{} : Bool} -> Has(Refs(refs, j), k) -> Has(rest, j)) ->
  Has(U.Near.if(Th.Names.has(Refs(refs, i), k), i, rest), j):
  match b:
    case True{}:
      %Equal.sym(Ctx.Name(), i, j, Np.name.eq(i, j, eb)) : Has(U.Near.if(Th.Names.has(Refs(refs, _), k), _, rest), j)
      %Equal.sym(Bool, Th.Names.has(Refs(refs, j), k), True{}, hk) : Has(U.Near.if(_, j, rest), j)
      has_head(j, rest)
    case False{}:
      near_if(Th.Names.has(Refs(refs, i), k), i, j, rest, go(h, hk))

def near_new(js: Ctx.Names(), +k: Ctx.Name(), +refs: Index(), +more: Ctx.Names(), +j: Ctx.Name(), h: Has(js, j), hk: Has(Refs(refs, j), k)) -> Has(Near(js, k, refs, more), j):
  match js:
    case Nil{}:
      K.ff(Has(more, j), h)
    case Con{+i, +rest}:
      near_new_if(Sd.Name.is_eq(i, j), i, j, k, refs, Near(rest, k, refs, more), Th.Names.has(rest, j), {==}, hk, h, y => z => near_new(rest, k, refs, more, j, y, z))

def Todo(b: Bool, +k: Ctx.Name(), +by: Index(), +refs: Index(), +more: Ctx.Names()) -> Ctx.Names():
  U.Todo.if(b, more, u => Near(U.Users.get(k, by), k, refs, more))

# r is looked at now: it was before, or j is still to look at then
def new_r(b: Bool, +k: Ctx.Name(), +r: Ctx.Name(), +j: Ctx.Name(), +s: Nm.Trie<Bool>, +by: Index(), +refs: Index(), +more: Ctx.Names(), eb: {Y.Marks.has(k, s) == b : Bool}, hr: Has(Refs(refs, j), r), fu: Has(U.Users.get(r, by), j), e: {Sd.Name.is_eq(k, r) == True{} : Bool}) ->
  {Bool.or(Y.Marks.has(r, s), Th.Names.has(Todo(b, k, by, refs, more), j)) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(k, r, e) : {Bool.or(Y.Marks.has(_, s), Th.Names.has(more, j)) == True{} : Bool}
      %Equal.sym(Bool, Y.Marks.has(k, s), True{}, eb) : {Bool.or(_, Th.Names.has(more, j)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Ctx.Name(), k, r, Np.name.eq(k, r, e)) : {Bool.or(Y.Marks.has(r, s), Th.Names.has(Near(U.Users.get(_, by), _, refs, more), j)) == True{} : Bool}
      %Equal.sym(Bool, Th.Names.has(Near(U.Users.get(r, by), r, refs, more), j), True{}, near_new(U.Users.get(r, by), r, refs, more, j, fu, hr)) : {Bool.or(Y.Marks.has(r, s), _) == True{} : Bool}
      K.or.t(Y.Marks.has(r, s))

def old_j(b: Bool, +k: Ctx.Name(), +j: Ctx.Name(), +by: Index(), +refs: Index(), +more: Ctx.Names(), h: Has(more, j)) -> Has(Todo(b, k, by, refs, more), j):
  match b:
    case True{}:
      h
    case False{}:
      near_old(U.Users.get(k, by), k, refs, more, j, h)

def some_is(-s: Nm.Trie<Bool>, -g: Nm.Trie<Bool>, e: {Some{s} == Some{g} : Maybe<&2, Nm.Trie<Bool>>}) -> {s == g : Nm.Trie<Bool>}:
  Equal.cong(Maybe<&2, Nm.Trie<Bool>>, Nm.Trie<Bool>, m => Maybe.default(&2, Nm.Trie<Bool>, m, Nm.Trie.empty{}), Some{s}, Some{g}, e)

# j names r. When r is found, then j is found or still to look at
def Rests(s: Nm.Trie<Bool>, todo: Ctx.Names(), +j: Ctx.Name(), +r: Ctx.Name()) -> Bool:
  +s = s
  Imp(Y.Marks.has(r, s), Bool.or(Y.Marks.has(j, s), Th.Names.has(todo, j)))

def go_up(n: Nat, todo: Ctx.Names(), +s: Nm.Trie<Bool>, +by: Index(), +refs: Index(), +g: Nm.Trie<Bool>, +j: Ctx.Name(), +r: Ctx.Name(), +hr: Has(Refs(refs, j), r), +fu: Has(U.Users.get(r, by), j), e: {U.Users.go(n, todo, s, by, refs) == Some{g} : Maybe<&2, Nm.Trie<Bool>>},
  h: {Rests(s, todo, j, r) == True{} : Bool}) -> {Rests(g, Nil{}, j, r) == True{} : Bool}:
  match n todo:
    case 0n Nil{}:
      %some_is(s, g, e) : {Rests(_, Nil{}, j, r) == True{} : Bool}
      h
    case 1n+_ Nil{}:
      %some_is(s, g, e) : {Rests(_, Nil{}, j, r) == True{} : Bool}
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
            imp(Sd.Name.is_eq(k, r), Bool.or(Y.Marks.has(r, s), Th.Names.has(t, j)), y => new_r(b, k, r, j, s, by, refs, more, {==}, hr, fu, y)),
            imp(Th.Names.has(more, j), Th.Names.has(t, j), y => old_j(b, k, j, by, refs, more, y)))))

def Going(n: Nat, todo: Ctx.Names(), s: Ctx.Marks(), by: Index(), refs: Index(), g: Ctx.Marks()) -> Data:
  {U.Users.go(n, todo, s, by, refs) == Some{g} : Maybe<&2, Ctx.Marks()>}

# what was found stays
def go_has(n: Nat, todo: Ctx.Names(), +s: Ctx.Marks(), +by: Index(), +refs: Index(), +g: Ctx.Marks(), +i: Ctx.Name(), e: Going(n, todo, s, by, refs, g), h: Lf.In(s, i)) -> Lf.In(g, i):
  match n todo:
    case 0n Nil{}:
      %some_is(s, g, e) : Lf.In(_, i)
      h
    case 1n+_ Nil{}:
      %some_is(s, g, e) : Lf.In(_, i)
      h
    case 0n Con{_, _}:
      K.ff(Lf.In(g, i), Equal.cong(Maybe<&2, Ctx.Marks()>, Bool, m => Maybe.is_some(&2, Ctx.Marks(), m), None{}, Some{g}, e))
    case 1n+m Con{+k, +more}:
      go_has(m, Todo(Y.Marks.has(k, s), k, by, refs, more), Y.Marks.put(k, s), by, refs, g, i, e, Lf.in_put(k, s, i, h))

# the walk of a shelf from the name k
type Walk<-x: Sh.Shelf, -k: Ctx.Name(), -g: Ctx.Marks()> is Data:
  Walk{m: Nat, by: Index(), eb: {By(x) == Some{by} : Maybe<&2, Index()>}, e: Going(1n+m, [k], Nm.Trie.empty{}, by, Rf(x), g)}

# the first walk, or else the one with as many looks as users
def walk_if(a: Maybe<&2, Ctx.Marks()>, -t: Sh.Tree, -at: Sf.Ats(), -refs: Index(), +n: Nat, +by: Index(), -k: Ctx.Name(), -g: Ctx.Marks(), ea: {U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs) == a : Maybe<&2, Ctx.Marks()>},
  e: {U.Gone.if(a, u => U.Users.go(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs)) == Some{g} : Maybe<&2, Ctx.Marks()>}) -> Walk<Sh.Shelf{t, at, Y.Index{refs, n}, Some{by}}, k, g>:
  match a:
    case Some{g2}:
      Walk{n, by, {==}, Equal.trans(Maybe<&2, Ctx.Marks()>, U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), Some{g2}, Some{g}, ea, e)}
    case None{}:
      Walk{U.Users.weight(by), by, {==}, e}

def walk(x: Sh.Shelf, +k: Ctx.Name(), -g: Ctx.Marks(), e: {Sh.Shelf.gone(x, k) == Some{g} : Maybe<&2, Ctx.Marks()>}) -> Walk<x, k, g>:
  match x:
    case Sh.Shelf{t, at, Y.Index{refs, +n}, Some{+by}}:
      walk_if(U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), t, at, refs, n, by, k, g, {==}, e)
    case Sh.Shelf{t, at, Y.Index{refs, n}, None{}}:
      K.ff(Walk<Sh.Shelf{t, at, Y.Index{refs, n}, None{}}, k, g>, Equal.cong(Maybe<&2, Ctx.Marks()>, Bool, m => Maybe.is_some(&2, Ctx.Marks(), m), None{}, Some{g}, e))

def gone_n(-x: Sh.Shelf, +k: Ctx.Name(), +g: Ctx.Marks(), h: Walk<x, k, g>, +refs: Index(), er: {Rf(x) == refs : Index()}) -> Lf.In(g, k):
  match h:
    case Walk{+m, +by, _, e}:
      go_has(m, Todo(Y.Marks.has(k, Nm.Trie.empty{}), k, by, refs, Nil{}), Y.Marks.put(k, Nm.Trie.empty{}), by, refs, g, k, (%er : Going(1n+m, [k], Nm.Trie.empty{}, by, _, g); e), Lf.in_new(k, Nm.Trie.empty{}))

# j names r, and r is found. Then j is found
def up_bool(a: Bool, +b: Bool, h: {Imp(a, Bool.or(b, False{})) == True{} : Bool}, ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  %K.or.f(b) : {_ == True{} : Bool}
  mp(a, Bool.or(b, False{}), h, ha)

def first_rests(+k: Ctx.Name(), +j: Ctx.Name(), +r: Ctx.Name()) -> {Rests(Nm.Trie.empty{}, [k], j, r) == True{} : Bool}:
  %Equal.sym(Bool, Y.Marks.has(r, Nm.Trie.empty{}), False{}, Ck.marks_empty(r)) : {Imp(_, Bool.or(Y.Marks.has(j, Nm.Trie.empty{}), Th.Names.has([k], j))) == True{} : Bool}
  {==}

def up(+x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +k: Ctx.Name(), +g: Ctx.Marks(), h: Walk<x, k, g>, +j: Ctx.Name(), +r: Ctx.Name(), +hr: Has(Refs(Rf(x), j), r), hg: Lf.In(g, r)) -> Lf.In(g, j):
  match h:
    case Walk{+m, +by, eb, e}:
      up_bool(Y.Marks.has(r, g), Y.Marks.has(j, g), go_up(1n+m, [k], Nm.Trie.empty{}, by, Rf(x), g, j, r, hr, full(x, ds, p, by, j, r, eb, hr), e, first_rests(k, j, r)), hg)

# No more than that
# -----------------

def Outs(ks: Ctx.Names(), +js: Ctx.Names()) -> Data:
  Sp.Every(Ctx.Name(), ks, k => {Th.Names.has(js, k) == False{} : Bool})

# a closed list has all that its names name
def inner(+x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Ctx.Names(), +hc: St.Closed(ds, ks), +j: Ctx.Name(), +hj: Has(ks, j)) -> O.In(Refs(Rf(x), j), ks):
  %Equal.sym(Re.Found(), Sf.At2(Sh.Shelf.x(x), j), Re.Spec(ds, j), Sf.serves(x, ds, p, j)) : O.In(Y.Refs.list(_), ks)
  Ov.spec_in(ds, ks, j, hj, hc)

def near_out_if(a: Bool, b: Bool, +i: Ctx.Name(), -rest: Ctx.Names(), +ks: Ctx.Names(), +k: Ctx.Name(), +js: Ctx.Names(), ea: {Th.Names.has(js, k) == a : Bool}, eb: {Th.Names.has(ks, i) == b : Bool}, hk: {Th.Names.has(ks, k) == False{} : Bool}, hi: {b == True{} : Bool} -> O.In(js, ks), g: Outs(rest, ks)) ->
  Outs(U.Near.if(a, i, rest), ks):
  match a b:
    case False{} _:
      g
    case True{} False{}:
      Sp.And{eb, g}
    case True{} True{}:
      K.ft(Outs(Con{i, rest}, ks), (%O.has_in(js, ks, k, hi({==}), ea) : {_ == False{} : Bool}; hk))

def near_out(js: Ctx.Names(), +x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Ctx.Names(), +hc: St.Closed(ds, ks), +k: Ctx.Name(), +more: Ctx.Names(), +hk: {Th.Names.has(ks, k) == False{} : Bool}, hm: Outs(more, ks)) -> Outs(Near(js, k, Rf(x), more), ks):
  match js:
    case Nil{}:
      hm
    case Con{+i, +rest}:
      near_out_if(Th.Names.has(Refs(Rf(x), i), k), Th.Names.has(ks, i), i, Near(rest, k, Rf(x), more), ks, k, Refs(Rf(x), i), {==}, {==}, hk, y => inner(x, ds, p, ks, hc, i, y), near_out(rest, x, ds, p, ks, hc, k, more, hk, hm))

def todo_out(b: Bool, +x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Ctx.Names(), +hc: St.Closed(ds, ks), +k: Ctx.Name(), +by: Index(), +more: Ctx.Names(), +hk: {Th.Names.has(ks, k) == False{} : Bool}, hm: Outs(more, ks)) -> Outs(Todo(b, k, by, Rf(x), more), ks):
  match b:
    case True{}:
      hm
    case False{}:
      near_out(U.Users.get(k, by), x, ds, p, ks, hc, k, more, hk, hm)

def go_apart(n: Nat, todo: Ctx.Names(), +s: Ctx.Marks(), +by: Index(), +g: Ctx.Marks(), +x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Ctx.Names(), +hc: St.Closed(ds, ks), e: Going(n, todo, s, by, Rf(x), g), a: R.Apart(ks, s), t: Outs(todo, ks)) -> R.Apart(ks, g):
  match n todo t:
    case 0n Nil{} _:
      %some_is(s, g, e) : R.Apart(ks, _)
      a
    case 1n+_ Nil{} _:
      %some_is(s, g, e) : R.Apart(ks, _)
      a
    case 0n Con{_, _} _:
      K.ff(R.Apart(ks, g), Equal.cong(Maybe<&2, Ctx.Marks()>, Bool, m => Maybe.is_some(&2, Ctx.Marks(), m), None{}, Some{g}, e))
    case 1n+m Con{+k, +more} Sp.And{hk, hm}:
      +hk : {Th.Names.has(ks, k) == False{} : Bool} = hk
      go_apart(m, Todo(Y.Marks.has(k, s), k, by, Rf(x), more), Y.Marks.put(k, s), by, g, x, ds, p, ks, hc, e, Lf.apart_put(ks, k, s, a, hk), todo_out(Y.Marks.has(k, s), x, ds, p, ks, hc, k, by, more, hk, hm))

# names that name only each other, and not k, do not go with k
def apart(+x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Ctx.Names(), +hc: St.Closed(ds, ks), +k: Ctx.Name(), hk: {Th.Names.has(ks, k) == False{} : Bool}, +g: Ctx.Marks(), h: Walk<x, k, g>) -> R.Apart(ks, g):
  match h:
    case Walk{+m, +by, _, e}:
      go_apart(1n+m, [k], Nm.Trie.empty{}, by, g, x, ds, p, ks, hc, e, Lf.apart_empty(ks), Sp.And{hk, Unit{}})

# What does not go names nothing that goes
# ----------------------------------------

def Stays(ds: Ctx.Defs(), +g: Ctx.Marks()) -> Data:
  Sp.Every(Bk.Def, ds, d => Lf.Stay<g, d, Lf.Clean(g, d)>)

# the defs a, the last one first, and then xs
def Back(a: Ctx.Defs(), xs: Ctx.Defs()) -> Ctx.Defs():
  match a:
    case Nil{}:
      xs
    case Con{d, more}:
      Back(more, Con{d, xs})

def spec_in_more(b: Bool, +l: Ctx.Names(), +js: Ctx.Names(), +m: Re.Found(), h: O.In(l, Y.Refs.list(m))) -> O.In(l, Y.Refs.list(Re.Spec.if(b, js, m))):
  match b:
    case True{}:
      Re.in_join_r(l, js, Y.Refs.list(m), h)
    case False{}:
      h

def spec_back(a: Ctx.Defs(), +xs: Ctx.Defs(), +k: Ctx.Name(), +l: Ctx.Names(), h: O.In(l, Y.Refs.list(Re.Spec(xs, k)))) -> O.In(l, Y.Refs.list(Re.Spec(Back(a, xs), k))):
  match a:
    case Nil{}:
      h
    case Con{Bk.Def{+n, +T, +v, +o}, +more}:
      spec_back(more, Con{Bk.Def{n, T, v, o}, xs}, k, l, spec_in_more(Sd.Name.is_eq(n, k), l, Re.Ns(T, v), Re.Spec(xs, k), h))

def spec_own(+k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +xs: Ctx.Defs()) -> O.In(Re.Ns(T, v), Y.Refs.list(Re.Spec(Con{Bk.Def{k, T, v, o}, xs}, k))):
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, eq_self(k)) : O.In(Re.Ns(T, v), Y.Refs.list(Re.Spec.if(_, Re.Ns(T, v), Re.Spec(xs, k))))
  Re.in_join_l(Re.Ns(T, v), Re.Ns(T, v), Y.Refs.list(Re.Spec(xs, k)), O.in_self(Re.Ns(T, v)))

def clean_one(b: Bool, +g: Ctx.Marks(), +r: Ctx.Name(), er: {Y.Marks.has(r, g) == b : Bool}, no: {b == True{} : Bool} -> {True{} == False{} : Bool}) -> {Y.Marks.has(r, g) == False{} : Bool}:
  match b:
    case True{}:
      K.ft({Y.Marks.has(r, g) == False{} : Bool}, no({==}))
    case False{}:
      er

# j is not found. Then nothing that it names is
def clean_refs(l: Ctx.Names(), +x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +k: Ctx.Name(), +g: Ctx.Marks(), +w: Walk<x, k, g>, +j: Ctx.Name(), +hj: {Y.Marks.has(j, g) == False{} : Bool}, +h: O.In(l, Refs(Rf(x), j))) -> R.Apart(l, g):
  match l:
    case Nil{}:
      Unit{}
    case Con{+r, +rest}:
      +hr = K.and.l(Th.Names.has(Refs(Rf(x), j), r), Th.Names.within(rest, Refs(Rf(x), j)), h)
      Sp.And{clean_one(Y.Marks.has(r, g), g, r, {==}, y => (%up(x, ds, p, k, g, w, j, r, hr, y) : {_ == False{} : Bool}; hj)),
        clean_refs(rest, x, ds, p, k, g, w, j, hj, K.and.r(Th.Names.has(Refs(Rf(x), j), r), Th.Names.within(rest, Refs(Rf(x), j)), h))}

def stay_if(b: Bool, +x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +n: Ctx.Name(), +g: Ctx.Marks(), +w: Walk<x, n, g>, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +eb: {Y.Marks.has(k, g) == b : Bool}, +h: O.In(Re.Ns(T, v), Refs(Rf(x), k))) ->
  Lf.Stay<g, Bk.Def{k, T, v, o}, Lf.Clean(g, Bk.Def{k, T, v, o})>:
  match b:
    case True{}:
      Lf.Stay.out{eb}
    case False{}:
      +l = Re.Ns(T, v)
      +a = clean_refs(l, x, ds, p, n, g, w, k, eb, h)
      Lf.Stay.in{R.or_no(Y.Marks.has(k, g), Bool.or(E.Term.hits(T, g), E.Term.hits(v, g)), eb,
        R.or_no(E.Term.hits(T, g), E.Term.hits(v, g), R.no_hits(T, l, g, a, Re.sn_within(T, Re.Sn(v, Nil{}), l, O.in_self(l))),
          R.no_hits(v, l, g, a, Re.sn_within(v, Nil{}, l, Re.sn_tail(T, Re.Sn(v, Nil{}), l, O.in_self(l))))))}

def stays_go(xs: Ctx.Defs(), +a: Ctx.Defs(), +x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +n: Ctx.Name(), +g: Ctx.Marks(), +w: Walk<x, n, g>, +e: {Back(a, xs) == ds : Ctx.Defs()}) -> Stays(xs, g):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Sp.And{stay_if(Y.Marks.has(k, g), x, ds, p, n, g, w, k, T, v, o, {==},
          (%Equal.sym(Re.Found(), Sf.At2(Sh.Shelf.x(x), k), Re.Spec(ds, k), Sf.serves(x, ds, p, k)) : O.In(Re.Ns(T, v), Y.Refs.list(_))
            %e : O.In(Re.Ns(T, v), Y.Refs.list(Re.Spec(_, k)))
            spec_back(a, Con{Bk.Def{k, T, v, o}, rest}, k, Re.Ns(T, v), spec_own(k, T, v, o, rest)))),
        stays_go(rest, Con{Bk.Def{k, T, v, o}, a}, x, ds, p, n, g, w, e)}

def stays_all(+x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +n: Ctx.Name(), +g: Ctx.Marks(), +w: Walk<x, n, g>) -> Stays(ds, g):
  stays_go(ds, Nil{}, x, ds, p, n, g, w, {==})

def stays_keep_if(b: Bool, +d: Bk.Def, +kept: Ctx.Defs(), +g: Ctx.Marks(), h: Lf.Stay<g, d, Lf.Clean(g, d)>, r: Stays(kept, g)) -> Stays(D.Defs.keep.if(b, d, kept), g):
  match b:
    case True{}:
      Sp.And{h, r}
    case False{}:
      r

def stays_keep(ds: Ctx.Defs(), +ks: Ctx.Names(), +g: Ctx.Marks(), h: Stays(ds, g)) -> Stays(D.Defs.keep(ds, ks), g):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Sp.And{a, b}:
      stays_keep_if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks), g, a, stays_keep(rest, ks, g, b))

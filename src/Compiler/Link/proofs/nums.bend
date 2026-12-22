# Link: the numbers of a module, as the proofs see them
# =====================================================
#
# A linker chooses the numbers of the functions and labels (Nums) and puts them at the
# places of the names of an object (Rows). The proofs about functions know only that each
# name has its number there (fn, kind), and that a label has at most 27 bits (small).

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/fixed.bend as Fx
import ./table.bend as Tb

# Numbers
# -------

type Nums is Data:
  Nums{ls: Nm.Trie<U32>, cs: Nm.Trie<Ob.Fns>, vs: Nm.Trie<Ob.Fns>, ts: Nm.Trie<Ob.Fns>}

def Nums.labels(n: Nums) -> Nm.Trie<U32>:
  match n:
    case Nums{ls, _, _, _}:
      ls

def Nums.side(s: Nt.Side, n: Nums) -> Nm.Trie<Ob.Fns>:
  match s n:
    case Nt.Side.call{} Nums{_, cs, _, _}:
      cs
    case Nt.Side.value{} Nums{_, _, vs, _}:
      vs
    case Nt.Side.tree{} Nums{_, _, _, ts}:
      ts

# what t has for k, or d
def Has(-A: Data, t: Nm.Trie<A>, +k: Tb.Key(), d: A) -> A:
  Maybe.default(&2, A, Nm.Trie.get(A, k, t), d)

# the number of the label k
def Lab(n: Nums, +k: Tb.Key()) -> U32:
  Has(U32, Nums.labels(n), k, 0)

# the number of the function u of the set s of the def k
def Fun(n: Nums, s: Nt.Side, +k: Tb.Key(), u: Nat) -> U32:
  Ob.Fns.at(Has(Ob.Fns, Nums.side(s, n), k, Ob.Fns.none{}), u)

# Rows
# ----

def Table.row(-A: Data, t: Tb.Tab(), +ns: Nm.Trie<A>, +d: A) -> Ob.Row<A>:
  match t:
    case Nm.Trie.empty{}:
      Ob.Row.none{}
    case Nm.Trie.node{+h, k, _, lo, hi}:
      Ob.Row.node{Maybe.default(&2, A, Nm.Trie.find(A, ns, h, h, k), d), Table.row(A, lo, ns, d), Table.row(A, hi, ns, d)}

# the numbers n at the places of the tables t
def Rows(n: Nums, t: Ob.Tables) -> Ob.Rows:
  match n t:
    case Nums{ls, cs, vs, ts} Ob.Tables{tl, tc, tv, tt}:
      Ob.Rows{Table.row(U32, tl, ls, 0), Table.row(Ob.Fns, tc, cs, Ob.Fns.none{}), Table.row(Ob.Fns, tv, vs, Ob.Fns.none{}), Table.row(Ob.Fns, tt, ts, Ob.Fns.none{})}

# the row of a table has at the place of k what ns has for k
def row(-A: Data, t: Tb.Tab(), p: Ob.Place, -f: Ob.Place -> Ob.Place, +k: Tb.Key(), +ns: Nm.Trie<A>, +d: A, o: Tb.Own(t, f), e: {Tb.at(t, p) == Some{k} : Maybe<&2, Tb.Key()>}) ->
  {Ob.Row.at(A, p, Table.row(A, t, ns, d), d) == Has(A, ns, k, d) : A}:
  match t p:
    case Nm.Trie.empty{} +q:
      K.none.some(Tb.Key(), {Ob.Row.at(A, q, Ob.Row.none{}, d) == Has(A, ns, k, d) : A}, k, e)
    case Nm.Trie.node{+h, +j, _, _, _} Ob.Place.here{}:
      (_, r) = o
      (eh, _) = r
      %Equal.sym(U32, h, Nm.Name.hash(j), eh) : {Maybe.default(&2, A, Nm.Trie.find(A, ns, _, _, j), d) == Has(A, ns, k, d) : A}
      Equal.cong(Tb.Key(), A, x => Has(A, ns, x, d), j, k, K.some.inj(Tb.Key(), j, k, e))
    case Nm.Trie.node{_, _, _, lo, _} Ob.Place.lo{q}:
      (_, r) = o
      (_, s) = r
      (ol, _) = s
      row(A, lo, q, x => f(Ob.Place.lo{x}), k, ns, d, ol, e)
    case Nm.Trie.node{_, _, _, _, hi} Ob.Place.hi{q}:
      (_, r) = o
      (_, s) = r
      (_, oh) = s
      row(A, hi, q, x => f(Ob.Place.hi{x}), k, ns, d, oh, e)

# Tables of objects
# -----------------

def Tables.labels(t: Ob.Tables) -> Tb.Tab():
  match t:
    case Ob.Tables{ls, _, _, _}:
      ls

def Tables.side(s: Nt.Side, t: Ob.Tables) -> Tb.Tab():
  match s t:
    case Nt.Side.call{} Ob.Tables{_, cs, _, _}:
      cs
    case Nt.Side.value{} Ob.Tables{_, _, vs, _}:
      vs
    case Nt.Side.tree{} Ob.Tables{_, _, _, ts}:
      ts

# the label k has its number at its place
def kind(+p: Ob.Place, +k: Tb.Key(), n: Nums, t: Ob.Tables, o: Tb.Fine(Tables.labels(t)), e: {Tb.at(Tables.labels(t), p) == Some{k} : Maybe<&2, Tb.Key()>}) -> {Ob.Rows.kind(p, Rows(n, t)) == Lab(n, k) : U32}:
  match n t:
    case Nums{+ls, _, _, _} Ob.Tables{+tl, _, _, _}:
      row(U32, tl, p, q => q, k, ls, 0, o, e)

# the functions of the set s of the def k have theirs
def fn(s: Nt.Side, +p: Ob.Place, +u: Nat, +k: Tb.Key(), n: Nums, t: Ob.Tables, o: Tb.Fine(Tables.side(s, t)), e: {Tb.at(Tables.side(s, t), p) == Some{k} : Maybe<&2, Tb.Key()>}) -> {Ob.Rows.fn(s, p, u, Rows(n, t)) == Fun(n, s, k, u) : U32}:
  match s n t:
    case Nt.Side.call{} Nums{_, +cs, _, _} Ob.Tables{_, +tc, _, _}:
      Equal.cong(Ob.Fns, U32, x => Ob.Fns.at(x, u), Ob.Row.at(Ob.Fns, p, Table.row(Ob.Fns, tc, cs, Ob.Fns.none{}), Ob.Fns.none{}), Has(Ob.Fns, cs, k, Ob.Fns.none{}), row(Ob.Fns, tc, p, q => q, k, cs, Ob.Fns.none{}, o, e))
    case Nt.Side.value{} Nums{_, _, +vs, _} Ob.Tables{_, _, +tv, _}:
      Equal.cong(Ob.Fns, U32, x => Ob.Fns.at(x, u), Ob.Row.at(Ob.Fns, p, Table.row(Ob.Fns, tv, vs, Ob.Fns.none{}), Ob.Fns.none{}), Has(Ob.Fns, vs, k, Ob.Fns.none{}), row(Ob.Fns, tv, p, q => q, k, vs, Ob.Fns.none{}, o, e))
    case Nt.Side.tree{} Nums{_, _, _, +ts} Ob.Tables{_, _, _, +tt}:
      Equal.cong(Ob.Fns, U32, x => Ob.Fns.at(x, u), Ob.Row.at(Ob.Fns, p, Table.row(Ob.Fns, tt, ts, Ob.Fns.none{}), Ob.Fns.none{}), Has(Ob.Fns, ts, k, Ob.Fns.none{}), row(Ob.Fns, tt, p, q => q, k, ts, Ob.Fns.none{}, o, e))

# Small labels
# ------------

def Val.small(v: Maybe<&2, U32>) -> Bool:
  match v:
    case Some{x}:
      Fx.small(x)
    case None{}:
      True{}

def All.small(t: Nm.Trie<U32>) -> Bool:
  match t:
    case Nm.Trie.empty{}:
      True{}
    case Nm.Trie.node{_, _, v, lo, hi}:
      Val.small(v) && (All.small(lo) && All.small(hi))

# the labels have at most 27 bits
def Small(n: Nums) -> Data:
  {All.small(Nums.labels(n)) == True{} : Bool}

def small.val(v: Maybe<&2, U32>, h: {Val.small(v) == True{} : Bool}) -> {Fx.small(Maybe.default(&2, U32, v, 0)) == True{} : Bool}:
  match v:
    case Some{_}:
      h
    case None{}:
      {==}

def small.if(has: Bool, zero: Bool, -v: Maybe<&2, U32>, -a: Maybe<&2, U32>, -b: Maybe<&2, U32>, hv: {Fx.small(Maybe.default(&2, U32, v, 0)) == True{} : Bool}, ha: {Fx.small(Maybe.default(&2, U32, a, 0)) == True{} : Bool},
  hb: {Fx.small(Maybe.default(&2, U32, b, 0)) == True{} : Bool}) -> {Fx.small(Maybe.default(&2, U32, Nm.Find.if(U32, has, zero, v, u => a, u => b), 0)) == True{} : Bool}:
  match has zero:
    case True{} _:
      hv
    case False{} True{}:
      ha
    case False{} False{}:
      hb

def small.find(t: Nm.Trie<U32>, +b: U32, +h: U32, +k: Tb.Key(), +e: {All.small(t) == True{} : Bool}) -> {Fx.small(Maybe.default(&2, U32, Nm.Trie.find(U32, t, b, h, k), 0)) == True{} : Bool}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      +e2 = K.and.r(Val.small(v), All.small(lo) && All.small(hi), e)
      small.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(U32, lo, U32.shr(b), h, k), Nm.Trie.find(U32, hi, U32.shr(b), h, k), small.val(v, K.and.l(Val.small(v), All.small(lo) && All.small(hi), e)),
        small.find(lo, U32.shr(b), h, k, K.and.l(All.small(lo), All.small(hi), e2)), small.find(hi, U32.shr(b), h, k, K.and.r(All.small(lo), All.small(hi), e2)))

def small(+n: Nums, +k: Tb.Key(), h: Small(n)) -> {Fx.small(Lab(n, k)) == True{} : Bool}:
  +i = Nm.Name.hash(k)
  small.find(Nums.labels(n), i, i, k, h)

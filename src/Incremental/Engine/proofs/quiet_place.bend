# The host: what is at a place of an object
# =========================================
#
# The code of an object names a def or a label by its place in a table of the object. The
# numbers that the linker writes there are those of the name at this place.

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/proofs/num_order.bend as O
import ../../../Targets/shared/proofs/label_cells.bend as L
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./sets.bend as St
import ./one_tries.bend as Ot
import ../../../Shared/tree.bend as Tr
import ./quiet_out.bend as Q

def Name() -> Data:
  List<&2, Word(8n)>

def Table() -> Data:
  Nm.Trie<Ob.Place>

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# a name of a table, with the hash that the table has for it
type Spot is Data:
  Spot{h: U32, k: Name()}

# what is at the place p of the table t
def At(p: Ob.Place, t: Table()) -> Maybe<&2, Spot>:
  match p t:
    case Ob.Place.here{} Nm.Trie.node{h, k, _, _, _}:
      Some{Spot{h, k}}
    case Ob.Place.lo{q} Nm.Trie.node{_, _, _, lo, _}:
      At(q, lo)
    case Ob.Place.hi{q} Nm.Trie.node{_, _, _, _, hi}:
      At(q, hi)
    case _ _:
      None{}

# the numbers of the functions of the name m
def Fns.of(m: Maybe<&2, Spot>, +ms: Nm.Trie<Lk.Member>) -> Tr.Tree<U32>:
  match m:
    case Some{Spot{+h, k}}:
      Lk.Member.fns(Nm.Trie.find(Lk.Member, ms, h, h, k))
    case None{}:
      Tr.Tree.none{}

def Kind.of(m: Maybe<&2, Spot>, +ls: Lb.Labels) -> U32:
  match m:
    case Some{Spot{h, k}}:
      Lb.Label.number(h, k, ls)
    case None{}:
      0

def row.fns(p: Ob.Place, t: Table(), +ms: Nm.Trie<Lk.Member>) -> {Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(t, ms), Tr.Tree.none{}) == Fns.of(At(p, t), ms) : Tr.Tree<U32>}:
  match p t:
    case Ob.Place.here{} Nm.Trie.empty{}:
      {==}
    case Ob.Place.here{} Nm.Trie.node{_, _, _, _, _}:
      {==}
    case Ob.Place.lo{_} Nm.Trie.empty{}:
      {==}
    case Ob.Place.lo{+q} Nm.Trie.node{_, _, _, +lo, _}:
      row.fns(q, lo, ms)
    case Ob.Place.hi{_} Nm.Trie.empty{}:
      {==}
    case Ob.Place.hi{+q} Nm.Trie.node{_, _, _, _, +hi}:
      row.fns(q, hi, ms)

def row.kinds(p: Ob.Place, t: Table(), +ls: Lb.Labels) -> {Ob.Place.at(U32, p, Lk.Table.kinds(t, ls), 0) == Kind.of(At(p, t), ls) : U32}:
  match p t:
    case Ob.Place.here{} Nm.Trie.empty{}:
      {==}
    case Ob.Place.here{} Nm.Trie.node{_, _, _, _, _}:
      {==}
    case Ob.Place.lo{_} Nm.Trie.empty{}:
      {==}
    case Ob.Place.lo{+q} Nm.Trie.node{_, _, _, +lo, _}:
      row.kinds(q, lo, ls)
    case Ob.Place.hi{_} Nm.Trie.empty{}:
      {==}
    case Ob.Place.hi{+q} Nm.Trie.node{_, _, _, _, +hi}:
      row.kinds(q, hi, ls)

def place.eq(p: Ob.Place, q: Ob.Place, e: T(Lk.Place.is_eq(p, q))) -> {p == q : Ob.Place}:
  match p q:
    case Ob.Place.here{} Ob.Place.here{}:
      {==}
    case Ob.Place.here{} Ob.Place.lo{+b}:
      K.ff({Ob.Place.here{} == Ob.Place.lo{b} : Ob.Place}, e)
    case Ob.Place.here{} Ob.Place.hi{+b}:
      K.ff({Ob.Place.here{} == Ob.Place.hi{b} : Ob.Place}, e)
    case Ob.Place.lo{+a} Ob.Place.here{}:
      K.ff({Ob.Place.lo{a} == Ob.Place.here{} : Ob.Place}, e)
    case Ob.Place.lo{+a} Ob.Place.lo{+b}:
      Equal.cong(Ob.Place, Ob.Place, x => Ob.Place.lo{x}, a, b, place.eq(a, b, e))
    case Ob.Place.lo{+a} Ob.Place.hi{+b}:
      K.ff({Ob.Place.lo{a} == Ob.Place.hi{b} : Ob.Place}, e)
    case Ob.Place.hi{+a} Ob.Place.here{}:
      K.ff({Ob.Place.hi{a} == Ob.Place.here{} : Ob.Place}, e)
    case Ob.Place.hi{+a} Ob.Place.lo{+b}:
      K.ff({Ob.Place.hi{a} == Ob.Place.lo{b} : Ob.Place}, e)
    case Ob.Place.hi{+a} Ob.Place.hi{+b}:
      Equal.cong(Ob.Place, Ob.Place, x => Ob.Place.hi{x}, a, b, place.eq(a, b, e))

# The names of a table
# --------------------

def Spot.name(m: Maybe<&2, Spot>) -> Name():
  match m:
    case Some{Spot{_, k}}:
      k
    case None{}:
      Nil{}

def homes.keep(t: Table(), +s: Nt.Side, +r: Q.Homes(), +h: Nt.Home, e: T(En.Homes.are_in(r, h))) -> T(En.Homes.are_in(Ob.Table.homes(s, t, r), h)):
  match t:
    case Nm.Trie.empty{}:
      e
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      St.or.r(En.Home.is_eq(Nt.Home.def{s, k}, h), En.Homes.are_in(Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), h), homes.keep(lo, s, Ob.Table.homes(s, hi, r), h, homes.keep(hi, s, r, h, e)))

def homes.at(p: Ob.Place, t: Table(), +s: Nt.Side, +r: Q.Homes(), +h: U32, +k: Name(), +e: {At(p, t) == Some{Spot{h, k}} : Maybe<&2, Spot>}) -> T(En.Homes.are_in(Ob.Table.homes(s, t, r), Nt.Home.def{s, k})):
  match p t:
    case Ob.Place.here{} Nm.Trie.empty{}:
      K.none.some(Spot, T(En.Homes.are_in(r, Nt.Home.def{s, k})), Spot{h, k}, e)
    case Ob.Place.here{} Nm.Trie.node{+i, +j, _, +lo, +hi}:
      %Equal.cong(Maybe<&2, Spot>, Name(), m => Spot.name(m), Some{Spot{i, j}}, Some{Spot{h, k}}, e) : T(Bool.or(En.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, _}), En.Homes.are_in(Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), Nt.Home.def{s, _})))
      St.or.l(En.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, j}), En.Homes.are_in(Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), Nt.Home.def{s, j}), Q.self.is(Nt.Home.def{s, j}))
    case Ob.Place.lo{_} Nm.Trie.empty{}:
      K.none.some(Spot, T(En.Homes.are_in(r, Nt.Home.def{s, k})), Spot{h, k}, e)
    case Ob.Place.lo{+q} Nm.Trie.node{_, +j, _, +lo, +hi}:
      St.or.r(En.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), En.Homes.are_in(Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), Nt.Home.def{s, k}), homes.at(q, lo, s, Ob.Table.homes(s, hi, r), h, k, e))
    case Ob.Place.hi{_} Nm.Trie.empty{}:
      K.none.some(Spot, T(En.Homes.are_in(r, Nt.Home.def{s, k})), Spot{h, k}, e)
    case Ob.Place.hi{+q} Nm.Trie.node{_, +j, _, +lo, +hi}:
      St.or.r(En.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), En.Homes.are_in(Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), Nt.Home.def{s, k}), homes.keep(lo, s, Ob.Table.homes(s, hi, r), Nt.Home.def{s, k}, homes.at(q, hi, s, r, h, k, e)))

def some.r(a: Nat, -b: Nat, e: T(Nat.is_lt(0n, b))) -> T(Nat.is_lt(0n, Nat.add(a, b))):
  match a:
    case 0n:
      e
    case 1n++_:
      {==}

def some.l(a: Nat, -b: Nat, e: T(Nat.is_lt(0n, a))) -> T(Nat.is_lt(0n, Nat.add(a, b))):
  match a:
    case 0n:
      K.ff(T(Nat.is_lt(0n, b)), e)
    case 1n++_:
      {==}

def nodes.at(p: Ob.Place, t: Table(), +h: U32, +k: Name(), +e: {At(p, t) == Some{Spot{h, k}} : Maybe<&2, Spot>}) -> T(Nat.is_lt(0n, L.Nodes(Ob.Place, t, k))):
  match p t:
    case Ob.Place.here{} Nm.Trie.empty{}:
      K.none.some(Spot, T(Nat.is_lt(0n, 0n)), Spot{h, k}, e)
    case Ob.Place.here{} Nm.Trie.node{+i, +j, _, +lo, +hi}:
      +x = L.Pick(Lb.Name.cmp(k, j), 1n, 0n)
      some.r(L.Nodes(Ob.Place, hi, k), Nat.add(L.Nodes(Ob.Place, lo, k), x), some.r(L.Nodes(Ob.Place, lo, k), x,
        (%Equal.cong(Maybe<&2, Spot>, Name(), m => Spot.name(m), Some{Spot{i, j}}, Some{Spot{h, k}}, e) : T(Nat.is_lt(0n, L.Pick(Lb.Name.cmp(_, j), 1n, 0n)));
         %Equal.sym(Cmp, Lb.Name.cmp(j, j), EQ{}, O.name.refl(j)) : T(Nat.is_lt(0n, L.Pick(_, 1n, 0n))); {==})))
    case Ob.Place.lo{_} Nm.Trie.empty{}:
      K.none.some(Spot, T(Nat.is_lt(0n, 0n)), Spot{h, k}, e)
    case Ob.Place.lo{+q} Nm.Trie.node{_, +j, _, +lo, +hi}:
      +x = L.Pick(Lb.Name.cmp(k, j), 1n, 0n)
      some.r(L.Nodes(Ob.Place, hi, k), Nat.add(L.Nodes(Ob.Place, lo, k), x), some.l(L.Nodes(Ob.Place, lo, k), x, nodes.at(q, lo, h, k, e)))
    case Ob.Place.hi{_} Nm.Trie.empty{}:
      K.none.some(Spot, T(Nat.is_lt(0n, 0n)), Spot{h, k}, e)
    case Ob.Place.hi{+q} Nm.Trie.node{_, +j, _, +lo, +hi}:
      some.l(L.Nodes(Ob.Place, hi, k), Nat.add(L.Nodes(Ob.Place, lo, k), L.Pick(Lb.Name.cmp(k, j), 1n, 0n)), nodes.at(q, hi, h, k, e))

# The way to a name
# -----------------

# what a step more on a way was
def Before(m: Maybe<&2, Ob.Place>, +p: Ob.Place, -f: Ob.Place -> Ob.Place) -> Data:
  Sigma<&2, &2, Ob.Place, q => K.P2({m == Some{q} : Maybe<&2, Ob.Place>}, {f(q) == p : Ob.Place})>

def before.lo(m: Maybe<&2, Ob.Place>, +p: Ob.Place, e: {Maybe.map(&2, Ob.Place, Ob.Place, x => Ob.Place.lo{x}, m) == Some{p} : Maybe<&2, Ob.Place>}) -> Before(m, p, x => Ob.Place.lo{x}):
  match m:
    case Some{+q}:
      (q, ({==}, K.some.inj(Ob.Place, Ob.Place.lo{q}, p, e)))
    case None{}:
      K.none.some(Ob.Place, Before(None{}, p, x => Ob.Place.lo{x}), p, e)

def before.hi(m: Maybe<&2, Ob.Place>, +p: Ob.Place, e: {Maybe.map(&2, Ob.Place, Ob.Place, x => Ob.Place.hi{x}, m) == Some{p} : Maybe<&2, Ob.Place>}) -> Before(m, p, x => Ob.Place.hi{x}):
  match m:
    case Some{+q}:
      (q, ({==}, K.some.inj(Ob.Place, Ob.Place.hi{q}, p, e)))
    case None{}:
      K.none.some(Ob.Place, Before(None{}, p, x => Ob.Place.hi{x}), p, e)

def way.lo(+i: U32, +j: Name(), +v: Maybe<&2, Ob.Place>, +lo: Table(), +hi: Table(), +m: Maybe<&2, Ob.Place>, +p: Ob.Place, +x: Spot, b: Before(m, p, y => Ob.Place.lo{y}), ih: @+q: Ob.Place -> {m == Some{q} : Maybe<&2, Ob.Place>} -> {At(q, lo) == Some{x} : Maybe<&2, Spot>}) ->
  {At(p, Nm.Trie.node{i, j, v, lo, hi}) == Some{x} : Maybe<&2, Spot>}:
  (+q, w) = b
  (e, f) = w
  %f : {At(_, Nm.Trie.node{i, j, v, lo, hi}) == Some{x} : Maybe<&2, Spot>}
  ih(q, e)

def way.hi(+i: U32, +j: Name(), +v: Maybe<&2, Ob.Place>, +lo: Table(), +hi: Table(), +m: Maybe<&2, Ob.Place>, +p: Ob.Place, +x: Spot, b: Before(m, p, y => Ob.Place.hi{y}), ih: @+q: Ob.Place -> {m == Some{q} : Maybe<&2, Ob.Place>} -> {At(q, hi) == Some{x} : Maybe<&2, Spot>}) ->
  {At(p, Nm.Trie.node{i, j, v, lo, hi}) == Some{x} : Maybe<&2, Spot>}:
  (+q, w) = b
  (e, f) = w
  %f : {At(_, Nm.Trie.node{i, j, v, lo, hi}) == Some{x} : Maybe<&2, Spot>}
  ih(q, e)

def way.node(has: Bool, zero: Bool, +i: U32, +j: Name(), +v: Maybe<&2, Ob.Place>, +lo: Table(), +hi: Table(), +a: Maybe<&2, Ob.Place>, +b: Maybe<&2, Ob.Place>, +h: U32, +k: Name(), +p: Ob.Place, +eh: {Nm.Node.has(i, j, h, k) == has : Bool},
  e: {Nm.Find.if(Ob.Place, has, zero, Some{Ob.Place.here{}}, u => Maybe.map(&2, Ob.Place, Ob.Place, x => Ob.Place.lo{x}, a), u => Maybe.map(&2, Ob.Place, Ob.Place, x => Ob.Place.hi{x}, b)) == Some{p} : Maybe<&2, Ob.Place>},
  il: @+q: Ob.Place -> {a == Some{q} : Maybe<&2, Ob.Place>} -> {At(q, lo) == Some{Spot{h, k}} : Maybe<&2, Spot>}, ih: @+q: Ob.Place -> {b == Some{q} : Maybe<&2, Ob.Place>} -> {At(q, hi) == Some{Spot{h, k}} : Maybe<&2, Spot>}) ->
  {At(p, Nm.Trie.node{i, j, v, lo, hi}) == Some{Spot{h, k}} : Maybe<&2, Spot>}:
  match has zero:
    case True{} _:
      %K.some.inj(Ob.Place, Ob.Place.here{}, p, e) : {At(_, Nm.Trie.node{i, j, v, lo, hi}) == Some{Spot{h, k}} : Maybe<&2, Spot>}
      %Ot.has.hash(i, j, h, k, U32.is_eq(i, h), {==}, eh) : {Some{Spot{i, j}} == Some{Spot{_, k}} : Maybe<&2, Spot>}
      %Ot.has.name(i, j, h, k, eh) : {Some{Spot{i, j}} == Some{Spot{i, _}} : Maybe<&2, Spot>}
      {==}
    case False{} True{}:
      way.lo(i, j, v, lo, hi, a, p, Spot{h, k}, before.lo(a, p, e), il)
    case False{} False{}:
      way.hi(i, j, v, lo, hi, b, p, Spot{h, k}, before.hi(b, p, e), ih)

# FACT: the way to the name k leads to it
def way.at(t: Table(), +b: U32, +h: U32, +k: Name(), +p: Ob.Place, e: {Lk.Table.way(t, b, h, k) == Some{p} : Maybe<&2, Ob.Place>}) -> {At(p, t) == Some{Spot{h, k}} : Maybe<&2, Spot>}:
  match t:
    case Nm.Trie.empty{}:
      K.none.some(Ob.Place, {At(p, Nm.Trie.empty{}) == Some{Spot{h, k}} : Maybe<&2, Spot>}, p, e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      way.node(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, v, lo, hi, Lk.Table.way(lo, U32.shr(b), h, k), Lk.Table.way(hi, U32.shr(b), h, k), h, k, p, {==}, e, q => f => way.at(lo, U32.shr(b), h, k, q, f), q => f => way.at(hi, U32.shr(b), h, k, q, f))

# The host: what is at a place of an object
# =========================================
#
# The code of an object names a def or a label by its place in a table of the object. The
# numbers that the linker writes there are those of the name at this place.

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Compiler/Wasm/Link/proofs/num_labels.bend as L
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./one_tries.bend as Tr
import ./quiet_out.bend as Q
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ./prog_one.bend as Sprog_o

def Name() -> Data:
  List<&2, Word(8n)>

def Table() -> Data:
  Nm.Trie<Ob.Place>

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
def Fns.of(m: Maybe<&2, Spot>, +ms: Nm.Trie<Lk.Member>) -> Ob.Fns:
  match m:
    case Some{Spot{+h, k}}:
      Lk.Member.fns(Nm.Trie.find(Lk.Member, ms, h, h, k))
    case None{}:
      Ob.Fns.none{}

def Kind.of(m: Maybe<&2, Spot>, +ls: Lk.Labels) -> U32:
  match m:
    case Some{Spot{h, k}}:
      Lk.Label.number(h, k, ls)
    case None{}:
      0

def row.fns(p: Ob.Place, t: Table(), +ms: Nm.Trie<Lk.Member>) -> {Ob.Row.at(Ob.Fns, p, Lk.Table.fns(t, ms), Ob.Fns.none{}) == Fns.of(At(p, t), ms) : Ob.Fns}:
  match p t:
    case _ Nm.Trie.empty{}:
      {==}
    case Ob.Place.here{} Nm.Trie.node{_, _, _, _, _}:
      {==}
    case Ob.Place.lo{+q} Nm.Trie.node{_, _, _, +lo, _}:
      row.fns(q, lo, ms)
    case Ob.Place.hi{+q} Nm.Trie.node{_, _, _, _, +hi}:
      row.fns(q, hi, ms)

def row.kinds(p: Ob.Place, t: Table(), +ls: Lk.Labels) -> {Ob.Row.at(U32, p, Lk.Table.kinds(t, ls), 0) == Kind.of(At(p, t), ls) : U32}:
  match p t:
    case _ Nm.Trie.empty{}:
      {==}
    case Ob.Place.here{} Nm.Trie.node{_, _, _, _, _}:
      {==}
    case Ob.Place.lo{+q} Nm.Trie.node{_, _, _, +lo, _}:
      row.kinds(q, lo, ls)
    case Ob.Place.hi{+q} Nm.Trie.node{_, _, _, _, +hi}:
      row.kinds(q, hi, ls)

def place.eq(p: Ob.Place, q: Ob.Place, e: K.Yes(Lk.Place.is_eq(p, q))) -> {p == q : Ob.Place}:
  match p q:
    case Ob.Place.here{} Ob.Place.here{}:
      {==}
    case Ob.Place.here{} Ob.Place.lo{_}:
      K.ff({p == q : Ob.Place}, e)
    case Ob.Place.here{} Ob.Place.hi{_}:
      K.ff({p == q : Ob.Place}, e)
    case Ob.Place.lo{_} Ob.Place.here{}:
      K.ff({p == q : Ob.Place}, e)
    case Ob.Place.lo{+a} Ob.Place.lo{+b}:
      Equal.cong(Ob.Place, Ob.Place, x => Ob.Place.lo{x}, a, b, place.eq(a, b, e))
    case Ob.Place.lo{_} Ob.Place.hi{_}:
      K.ff({p == q : Ob.Place}, e)
    case Ob.Place.hi{_} Ob.Place.here{}:
      K.ff({p == q : Ob.Place}, e)
    case Ob.Place.hi{_} Ob.Place.lo{_}:
      K.ff({p == q : Ob.Place}, e)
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

def homes.keep(t: Table(), +s: Nt.Side, +r: Q.Homes(), +h: Nt.Home, e: K.Yes(En.Homes.are_in(r, h))) -> K.Yes(En.Homes.are_in(Ob.Table.homes(s, t, r), h)):
  match t:
    case Nm.Trie.empty{}:
      e
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      Bo.or.r(En.Home.is_eq(Nt.Home.def{s, k}, h), En.Homes.are_in(Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), h), homes.keep(lo, s, Ob.Table.homes(s, hi, r), h, homes.keep(hi, s, r, h, e)))

def homes.at(p: Ob.Place, t: Table(), +s: Nt.Side, +r: Q.Homes(), +h: U32, +k: Name(), +e: {At(p, t) == Some{Spot{h, k}} : Maybe<&2, Spot>}) -> K.Yes(En.Homes.are_in(Ob.Table.homes(s, t, r), Nt.Home.def{s, k})):
  match p t:
    case _ Nm.Trie.empty{}:
      K.none.some(Spot, K.Yes(En.Homes.are_in(r, Nt.Home.def{s, k})), Spot{h, k}, e)
    case Ob.Place.here{} Nm.Trie.node{+i, +j, _, +lo, +hi}:
      -t2 = Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r))
      +t1: Nt.Home = Nt.Home.def{s, j}
      %e : K.Yes(Bool.or(En.Home.is_eq(t1, Nt.Home.def{s, Spot.name(_)}), En.Homes.are_in(t2, Nt.Home.def{s, Spot.name(_)})))
      Bo.or.l(En.Home.is_eq(t1, t1), En.Homes.are_in(t2, t1), Sprog_o.home.same(t1))
    case Ob.Place.lo{+q} Nm.Trie.node{_, +j, _, +lo, +hi}:
      Bo.or.r(En.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), En.Homes.are_in(Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), Nt.Home.def{s, k}), homes.at(q, lo, s, Ob.Table.homes(s, hi, r), h, k, e))
    case Ob.Place.hi{+q} Nm.Trie.node{_, +j, _, +lo, +hi}:
      Bo.or.r(En.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}), En.Homes.are_in(Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), Nt.Home.def{s, k}), homes.keep(lo, s, Ob.Table.homes(s, hi, r), Nt.Home.def{s, k}, homes.at(q, hi, s, r, h, k, e)))

def some.r(a: Nat, -b: Nat, e: K.Yes(Nat.is_lt(0n, b))) -> K.Yes(Nat.is_lt(0n, Nat.add(a, b))):
  match a:
    case 0n:
      e
    case 1n++_:
      {==}

def some.l(a: Nat, -b: Nat, e: K.Yes(Nat.is_lt(0n, a))) -> K.Yes(Nat.is_lt(0n, Nat.add(a, b))):
  match a:
    case 0n:
      K.ff(K.Yes(Nat.is_lt(0n, b)), e)
    case 1n++_:
      {==}

def nodes.at(p: Ob.Place, t: Table(), +h: U32, +k: Name(), +e: {At(p, t) == Some{Spot{h, k}} : Maybe<&2, Spot>}) -> K.Yes(Nat.is_lt(0n, L.Nodes(t, k))):
  match p t:
    case _ Nm.Trie.empty{}:
      K.none.some(Spot, K.Yes(Nat.is_lt(0n, 0n)), Spot{h, k}, e)
    case Ob.Place.here{} Nm.Trie.node{+i, +j, _, +lo, +hi}:
      +x = L.Pick(Lk.Name.cmp(k, j), 1n, 0n)
      some.r(L.Nodes(hi, k), Nat.add(L.Nodes(lo, k), x), some.r(L.Nodes(lo, k), x,
        (%e : K.Yes(Nat.is_lt(0n, L.Pick(Lk.Name.cmp(Spot.name(_), j), 1n, 0n)));
         %Equal.sym(Cmp, Lk.Name.cmp(j, j), EQ{}, O.name.refl(j)) : K.Yes(Nat.is_lt(0n, L.Pick(_, 1n, 0n))); {==})))
    case Ob.Place.lo{+q} Nm.Trie.node{_, +j, _, +lo, +hi}:
      +x = L.Pick(Lk.Name.cmp(k, j), 1n, 0n)
      some.r(L.Nodes(hi, k), Nat.add(L.Nodes(lo, k), x), some.l(L.Nodes(lo, k), x, nodes.at(q, lo, h, k, e)))
    case Ob.Place.hi{+q} Nm.Trie.node{_, +j, _, +lo, +hi}:
      some.l(L.Nodes(hi, k), Nat.add(L.Nodes(lo, k), L.Pick(Lk.Name.cmp(k, j), 1n, 0n)), nodes.at(q, hi, h, k, e))

# The way to a name
# -----------------

# what a step more on a way was
def Before(m: Maybe<&2, Ob.Place>, +p: Ob.Place, -f: Ob.Place -> Ob.Place) -> Data:
  Sigma<&2, &2, Ob.Place, q => K.P2({m == Some{q} : Maybe<&2, Ob.Place>}, {f(q) == p : Ob.Place})>

# FACT: the way to the name k leads to it
def way.at(t: Table(), +b: U32, +h: U32, +k: Name(), +p: Ob.Place, e: {Lk.Table.way(t, b, h, k) == Some{p} : Maybe<&2, Ob.Place>}) -> {At(p, t) == Some{Spot{h, k}} : Maybe<&2, Spot>}:
  match t:
    case Nm.Trie.empty{}:
      K.none.some(Ob.Place, {At(p, t) == Some{Spot{h, k}} : Maybe<&2, Spot>}, p, e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      +t3 = Lk.Table.way(hi, U32.shr(b), h, k)
      +t2 = Lk.Table.way(lo, U32.shr(b), h, k)
      -t1 = At(p, Nm.Trie.node{i, j, v, lo, hi})
      {\{True: _ => +eh2 => e6 => (%K.some.inj(Ob.Place, Ob.Place.here{}, p, e6) : {At(_, Nm.Trie.node{i, j, v, lo, hi}) == Some{Spot{h, k}} : Maybe<&2, Spot>}; %Tr.has.hash(i, j, h, k, U32.is_eq(i, h), {==}, eh2) : {Some{Spot{i, j}} == Some{Spot{_, k}} : Maybe<&2, Spot>}; %Tr.has.name(i, j, h, k, eh2) : {Some{Spot{i, j}} == Some{Spot{i, _}} : Maybe<&2, Spot>}; {==}); \{False: \{True: eh2 => e6 => {\{Tuple: q4 => \{Tuple: e4 => f3 => (%f3 : {At(_, Nm.Trie.node{i, j, v, lo, hi}) == Some{Spot{h, k}} : Maybe<&2, Spot>}; way.at(lo, U32.shr(b), h, k, q4, e4)); \{}}; \{}} : @b2: Before(t2, p, y => Ob.Place.lo{y}) -> {t1 == Some{Spot{h, k}} : Maybe<&2, Spot>}}(By.maybe(Ob.Place, t2, m => @e2: {Maybe.map(&2, Ob.Place, Ob.Place, x2 => Ob.Place.lo{x2}, m) == Some{p} : Maybe<&2, Ob.Place>} -> Before(m, p, x2 => Ob.Place.lo{x2}), e2 => K.none.some(Ob.Place, Before(None{}, p, x2 => Ob.Place.lo{x2}), p, e2), +q2 => e2 => (q2, ({==}, K.some.inj(Ob.Place, Ob.Place.lo{q2}, p, e2))))(e6)); \{False: eh2 => e6 => {\{Tuple: q5 => \{Tuple: e5 => f2 => (%f2 : {At(_, Nm.Trie.node{i, j, v, lo, hi}) == Some{Spot{h, k}} : Maybe<&2, Spot>}; way.at(hi, U32.shr(b), h, k, q5, e5)); \{}}; \{}} : @b3: Before(t3, p, y2 => Ob.Place.hi{y2}) -> {t1 == Some{Spot{h, k}} : Maybe<&2, Spot>}}(By.maybe(Ob.Place, t3, m2 => @e3: {Maybe.map(&2, Ob.Place, Ob.Place, x3 => Ob.Place.hi{x3}, m2) == Some{p} : Maybe<&2, Ob.Place>} -> Before(m2, p, x3 => Ob.Place.hi{x3}), e3 => K.none.some(Ob.Place, Before(None{}, p, x3 => Ob.Place.hi{x3}), p, e3), +q3 => e3 => (q3, ({==}, K.some.inj(Ob.Place, Ob.Place.hi{q3}, p, e3))))(e6)); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @+eh2: {Nm.Node.has(i, j, h, k) == has2 : Bool} -> @e6: {Nm.Find.if(Ob.Place, has2, zero2, Some{Ob.Place.here{}}, u => Maybe.map(&2, Ob.Place, Ob.Place, x => Ob.Place.lo{x}, t2), u => Maybe.map(&2, Ob.Place, Ob.Place, x => Ob.Place.hi{x}, t3)) == Some{p} : Maybe<&2, Ob.Place>} -> {t1 == Some{Spot{h, k}} : Maybe<&2, Spot>}}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), {==}, e)

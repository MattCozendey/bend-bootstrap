# Build: the homes of a walk
# ==========================
#
# A walk (Walk in ../impl.bend) has a table of the homes that came, with their objects, and
# a list of them. Both come from one list of items, the newest one first.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Native/impl.bend as Nt
import ../../Link/impl.bend as Lk
import ../../../Build/proofs/kit.bend as K
import ../impl.bend as Bui
import ../../../../Shared/proofs/bools.bend as Boo

# Pairs
# -----

def P3(-A: Data, -B: Data, -C: Data) -> Data:
  K.P2(A, K.P2(B, C))

def P5(-A: Data, -B: Data, -C: Data, -D: Data, -E: Data) -> Data:
  K.P2(A, K.P2(B, P3(C, D, E)))

def Pick(b: Bool, A: Data, B: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      B

# A or B
def Alt(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, Bool, b => Pick(b, A, B)>

def home.eq(g: Nt.Home, h: Nt.Home, +e: Boo.True(Nt.Home.is_eq(g, h))) -> {g == h : Nt.Home}:
  match g h:
    case Nt.Home.def{+s, +k} Nt.Home.def{+t, +j}:
      +d = {K.and.l(Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j)), True{}, e) : Boo.True(Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j)))}
      %{\{Nt.Side.call: \{Nt.Side.call: h2 => {==}; \{Nt.Side.value: h2 => K.ff({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, h2); \{Nt.Side.tree: h2 => K.ff({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, h2); \{}}}}; \{Nt.Side.value: \{Nt.Side.value: h2 => {==}; \{Nt.Side.call: h2 => K.ff({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, h2); \{Nt.Side.tree: h2 => K.ff({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, h2); \{}}}}; \{Nt.Side.tree: \{Nt.Side.tree: h2 => {==}; \{Nt.Side.call: h2 => K.ff({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, h2); \{Nt.Side.value: h2 => K.ff({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, h2); \{}}}}; \{}}}} : @s2: Nt.Side -> @t2: Nt.Side -> @h2: Boo.True(Nt.Side.is_eq(s2, t2)) -> {s2 == t2 : Nt.Side}}(s, t, K.and.l(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), d)) : {g == Nt.Home.def{_, j} : Nt.Home}
      %Np.name.eq(k, j, K.and.r(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), d)) : {g == Nt.Home.def{s, _} : Nt.Home}
      {==}
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.def{_, _} Nt.Home.rt{}:
      K.ff({g == h : Nt.Home}, e)
    case Nt.Home.rt{} Nt.Home.def{_, _}:
      K.ff({g == h : Nt.Home}, e)

def home.refl(h: Nt.Home) -> Boo.True(Nt.Home.is_eq(h, h)):
  match h:
    case Nt.Home.def{+s, +k}:
      Boo.and.i(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), True{}, Boo.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k), {\{Nt.Side.call: {==}; \{Nt.Side.value: {==}; \{Nt.Side.tree: {==}; \{}}}} : @s2: Nt.Side -> Boo.True(Nt.Side.is_eq(s2, s2))}(s), Np.name.refl(k)), {==})
    case Nt.Home.rt{}:
      {==}

# Items
# -----

# the home of the side s of the def k, and what the walk has of it
type Item is Data:
  Item{s: Nt.Side, k: List<&2, Word(8n)>, v: Bui.Seen}

def Items.homes(qs: List<&2, Item>) -> List<&2, Nt.Home>:
  match qs:
    case Nil{}:
      qs
    case Con{i, rest}:
      Con{{\{Item: s => k => _ => Nt.Home.def{s, k}; \{}} : @i2: Item -> Nt.Home}(i), Items.homes(rest)}

def Items.table(qs: List<&2, Item>) -> Lk.Homes<Bui.Seen>:
  match qs:
    case Nil{}:
      Lk.Homes.none(Bui.Seen)
    case Con{Item{s, k, v}, rest}:
      Lk.Homes.set(Bui.Seen, Nt.Home.def{s, k}, Some{v}, Items.table(rest))

def Items.find.if(hit: Bool, v: Bui.Seen, rest: Unit -> Maybe<&2, Bui.Seen>) -> Maybe<&2, Bui.Seen>:
  match hit:
    case True{}:
      Some{v}
    case False{}:
      rest(Unit{})

def Items.find(qs: List<&2, Item>, +h: Nt.Home) -> Maybe<&2, Bui.Seen>:
  match qs:
    case Nil{}:
      None{}
    case Con{Item{s, k, v}, rest}:
      Items.find.if(Nt.Home.is_eq(Nt.Home.def{s, k}, h), v, u => Items.find(rest, h))

# The table
# ---------

def same.trie(hit: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +v: Bui.Seen, +t: Nm.Trie<Bui.Seen>, e: {Sd.Name.is_eq(k, j) == hit : Bool}) ->
  {Nm.Trie.get(Bui.Seen, j, Nm.Trie.set(Bui.Seen, k, Some{v}, t)) == Items.find.if(Bool.and(hit, True{}), v, u => Nm.Trie.get(Bui.Seen, j, t)) : Maybe<&2, Bui.Seen>}:
  match hit:
    case True{}:
      %Np.name.eq(k, j, e) : {Nm.Trie.get(Bui.Seen, _, Nm.Trie.set(Bui.Seen, k, Some{v}, t)) == Some{v} : Maybe<&2, Bui.Seen>}
      Np.get.same(Bui.Seen, k, Some{v}, t)
    case False{}:
      Np.get.other(Bui.Seen, j, k, Some{v}, t, Np.name.sym(k, j, e))

def rt.find(qs: List<&2, Item>) -> {None{} == Items.find(qs, Nt.Home.rt{}) : Maybe<&2, Bui.Seen>}:
  match qs:
    case Nil{}:
      {==}
    case Con{Item{_, _, _}, rest}:
      rt.find(rest)

def def.find(qs: List<&2, Item>, +t: Nt.Side, +j: List<&2, Word(8n)>) -> {Lk.Homes.get(Bui.Seen, Nt.Home.def{t, j}, Items.table(qs)) == Items.find(qs, Nt.Home.def{t, j}) : Maybe<&2, Bui.Seen>}:
  match qs:
    case Nil{}:
      match t:
        case Nt.Side.call{}:
          {==}
        case Nt.Side.value{}:
          {==}
        case Nt.Side.tree{}:
          {==}
    case Con{Item{+s, +k, +v}, +rest}:
      %def.find(rest, t, j) : {Lk.Homes.get(Bui.Seen, Nt.Home.def{t, j}, Lk.Homes.set(Bui.Seen, Nt.Home.def{s, k}, Some{v}, Items.table(rest))) == Items.find.if(Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{t, j}), v, u => _) : Maybe<&2, Bui.Seen>}
      {\{Nt.Side.call: \{Nt.Side.call: \{Lk.Homes: +a => _ => _ => same.trie(Sd.Name.is_eq(k, j), k, j, v, a, {==}); \{}}; \{Nt.Side.value: \{Lk.Homes: _ => _ => _ => {==}; \{}}; \{Nt.Side.tree: \{Lk.Homes: _ => _ => _ => {==}; \{}}; \{}}}}; \{Nt.Side.value: \{Nt.Side.value: \{Lk.Homes: _ => +b => _ => same.trie(Sd.Name.is_eq(k, j), k, j, v, b, {==}); \{}}; \{Nt.Side.call: \{Lk.Homes: _ => _ => _ => {==}; \{}}; \{Nt.Side.tree: \{Lk.Homes: _ => _ => _ => {==}; \{}}; \{}}}}; \{Nt.Side.tree: \{Nt.Side.tree: \{Lk.Homes: _ => _ => +c => same.trie(Sd.Name.is_eq(k, j), k, j, v, c, {==}); \{}}; \{Nt.Side.call: \{Lk.Homes: _ => _ => _ => {==}; \{}}; \{Nt.Side.value: \{Lk.Homes: _ => _ => _ => {==}; \{}}; \{}}}}; \{}}}} : @s2: Nt.Side -> @t2: Nt.Side -> @hs2: Lk.Homes<Bui.Seen> -> {Lk.Homes.get(Bui.Seen, Nt.Home.def{t2, j}, Lk.Homes.set(Bui.Seen, Nt.Home.def{s2, k}, Some{v}, hs2)) == Items.find.if(Nt.Home.is_eq(Nt.Home.def{s2, k}, Nt.Home.def{t2, j}), v, u3 => Lk.Homes.get(Bui.Seen, Nt.Home.def{t2, j}, hs2)) : Maybe<&2, Bui.Seen>}}(s, t, Items.table(rest))

# FACT: the table has the homes of the items
def table.find(+qs: List<&2, Item>, h: Nt.Home) -> {Lk.Homes.get(Bui.Seen, h, Items.table(qs)) == Items.find(qs, h) : Maybe<&2, Bui.Seen>}:
  match h:
    case Nt.Home.def{+t, +j}:
      def.find(qs, t, j)
    case Nt.Home.rt{}:
      rt.find(qs)

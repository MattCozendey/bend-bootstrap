# Build: the homes of a walk
# ==========================
#
# A walk (Walk in ../impl.bend) has a table of the homes that came, with their objects, and
# a list of them. Both come from one list of items, the newest one first.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../impl.bend as Bd
import ./kit.bend as K

# Pairs
# -----

def P3(-A: Data, -B: Data, -C: Data) -> Data:
  K.P2(A, K.P2(B, C))

def P4(-A: Data, -B: Data, -C: Data, -D: Data) -> Data:
  K.P2(A, P3(B, C, D))

def P5(-A: Data, -B: Data, -C: Data, -D: Data, -E: Data) -> Data:
  K.P2(A, P4(B, C, D, E))

def Pick(b: Bool, A: Data, B: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      B

# A or B
def Alt(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, Bool, b => Pick(b, A, B)>

def True(-b: Bool) -> Data:
  {b == True{} : Bool}

# Bools
# -----

def and.i(a: Bool, -b: Bool, h: True(a), g: True(b)) -> True(Bool.and(a, b)):
  match a:
    case True{}:
      g
    case False{}:
      h

def or.r(a: Bool, -b: Bool, h: True(b)) -> True(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.l(a: Bool, -b: Bool, h: True(a)) -> True(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(True(b), h)

def or.none(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

# The same home
# -------------

def side.eq(s: Nt.Side, t: Nt.Side, h: True(Nt.Side.is_eq(s, t))) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      K.ff({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.call{} Nt.Side.tree{}:
      K.ff({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.call{}:
      K.ff({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.tree{}:
      K.ff({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.call{}:
      K.ff({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.value{}:
      K.ff({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, h)

def side.refl(s: Nt.Side) -> True(Nt.Side.is_eq(s, s)):
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def home.eq(g: Nt.Home, h: Nt.Home, +e: True(Nt.Home.is_eq(g, h))) -> {g == h : Nt.Home}:
  match g h:
    case Nt.Home.def{+s, +k} Nt.Home.def{+t, +j}:
      +d = {K.and.l(Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j)), True{}, e) : True(Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j)))}
      %side.eq(s, t, K.and.l(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), d)) : {Nt.Home.def{s, k} == Nt.Home.def{_, j} : Nt.Home}
      %Np.name.eq(k, j, K.and.r(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), d)) : {Nt.Home.def{s, k} == Nt.Home.def{s, _} : Nt.Home}
      {==}
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k} Nt.Home.rt{}:
      K.ff({Nt.Home.def{s, k} == Nt.Home.rt{} : Nt.Home}, e)
    case Nt.Home.rt{} Nt.Home.def{+s, +k}:
      K.ff({Nt.Home.rt{} == Nt.Home.def{s, k} : Nt.Home}, e)

def home.refl(h: Nt.Home) -> True(Nt.Home.is_eq(h, h)):
  match h:
    case Nt.Home.def{+s, +k}:
      and.i(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), True{}, and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k), side.refl(s), Np.name.refl(k)), {==})
    case Nt.Home.rt{}:
      {==}

# Items
# -----

# the home of the side s of the def k, and what the walk has of it
type Item is Data:
  Item{s: Nt.Side, k: List<&2, Word(8n)>, v: Bd.Seen}

def Item.home(i: Item) -> Nt.Home:
  match i:
    case Item{s, k, _}:
      Nt.Home.def{s, k}

def Item.seen(i: Item) -> Bd.Seen:
  match i:
    case Item{_, _, v}:
      v

def Items.homes(qs: List<&2, Item>) -> List<&2, Nt.Home>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{i, rest}:
      Con{Item.home(i), Items.homes(rest)}

def Items.table(qs: List<&2, Item>) -> Lk.Homes<Bd.Seen>:
  match qs:
    case Nil{}:
      Lk.Homes.none(Bd.Seen)
    case Con{Item{s, k, v}, rest}:
      Lk.Homes.set(Bd.Seen, Nt.Home.def{s, k}, Some{v}, Items.table(rest))

def Items.find.if(hit: Bool, v: Bd.Seen, rest: Unit -> Maybe<&2, Bd.Seen>) -> Maybe<&2, Bd.Seen>:
  match hit:
    case True{}:
      Some{v}
    case False{}:
      rest(Unit{})

def Items.find(qs: List<&2, Item>, +h: Nt.Home) -> Maybe<&2, Bd.Seen>:
  match qs:
    case Nil{}:
      None{}
    case Con{Item{s, k, v}, rest}:
      Items.find.if(Nt.Home.is_eq(Nt.Home.def{s, k}, h), v, u => Items.find(rest, h))

# The table
# ---------

def same.trie(hit: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +v: Bd.Seen, +t: Nm.Trie<Bd.Seen>, e: {Sd.Name.is_eq(k, j) == hit : Bool}) ->
  {Nm.Trie.get(Bd.Seen, j, Nm.Trie.set(Bd.Seen, k, Some{v}, t)) == Items.find.if(Bool.and(hit, True{}), v, u => Nm.Trie.get(Bd.Seen, j, t)) : Maybe<&2, Bd.Seen>}:
  match hit:
    case True{}:
      %Np.name.eq(k, j, e) : {Nm.Trie.get(Bd.Seen, _, Nm.Trie.set(Bd.Seen, k, Some{v}, t)) == Some{v} : Maybe<&2, Bd.Seen>}
      Np.get.same(Bd.Seen, k, Some{v}, t)
    case False{}:
      Np.get.other(Bd.Seen, j, k, Some{v}, t, Np.name.sym(k, j, e))

# what a table with one home more has of the home def{t, j}
def set.get(s: Nt.Side, t: Nt.Side, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +v: Bd.Seen, hs: Lk.Homes<Bd.Seen>) ->
  {Lk.Homes.get(Bd.Seen, Nt.Home.def{t, j}, Lk.Homes.set(Bd.Seen, Nt.Home.def{s, k}, Some{v}, hs)) == Items.find.if(Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{t, j}), v, u => Lk.Homes.get(Bd.Seen, Nt.Home.def{t, j}, hs)) : Maybe<&2, Bd.Seen>}:
  match s t hs:
    case Nt.Side.call{} Nt.Side.call{} Lk.Homes{+a, +b, +c}:
      same.trie(Sd.Name.is_eq(k, j), k, j, v, a, {==})
    case Nt.Side.value{} Nt.Side.value{} Lk.Homes{+a, +b, +c}:
      same.trie(Sd.Name.is_eq(k, j), k, j, v, b, {==})
    case Nt.Side.tree{} Nt.Side.tree{} Lk.Homes{+a, +b, +c}:
      same.trie(Sd.Name.is_eq(k, j), k, j, v, c, {==})
    case Nt.Side.call{} Nt.Side.value{} Lk.Homes{+a, +b, +c}:
      {==}
    case Nt.Side.call{} Nt.Side.tree{} Lk.Homes{+a, +b, +c}:
      {==}
    case Nt.Side.value{} Nt.Side.call{} Lk.Homes{+a, +b, +c}:
      {==}
    case Nt.Side.value{} Nt.Side.tree{} Lk.Homes{+a, +b, +c}:
      {==}
    case Nt.Side.tree{} Nt.Side.call{} Lk.Homes{+a, +b, +c}:
      {==}
    case Nt.Side.tree{} Nt.Side.value{} Lk.Homes{+a, +b, +c}:
      {==}

def none.get(t: Nt.Side, -j: List<&2, Word(8n)>) -> {Lk.Homes.get(Bd.Seen, Nt.Home.def{t, j}, Lk.Homes.none(Bd.Seen)) == None{} : Maybe<&2, Bd.Seen>}:
  match t:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def rt.find(qs: List<&2, Item>) -> {None{} == Items.find(qs, Nt.Home.rt{}) : Maybe<&2, Bd.Seen>}:
  match qs:
    case Nil{}:
      {==}
    case Con{Item{_, _, _}, rest}:
      rt.find(rest)

def def.find(qs: List<&2, Item>, +t: Nt.Side, +j: List<&2, Word(8n)>) -> {Lk.Homes.get(Bd.Seen, Nt.Home.def{t, j}, Items.table(qs)) == Items.find(qs, Nt.Home.def{t, j}) : Maybe<&2, Bd.Seen>}:
  match qs:
    case Nil{}:
      none.get(t, j)
    case Con{Item{+s, +k, +v}, +rest}:
      %def.find(rest, t, j) : {Lk.Homes.get(Bd.Seen, Nt.Home.def{t, j}, Lk.Homes.set(Bd.Seen, Nt.Home.def{s, k}, Some{v}, Items.table(rest))) == Items.find.if(Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{t, j}), v, u => _) : Maybe<&2, Bd.Seen>}
      set.get(s, t, k, j, v, Items.table(rest))

# FACT: the table has the homes of the items
def table.find(+qs: List<&2, Item>, h: Nt.Home) -> {Lk.Homes.get(Bd.Seen, h, Items.table(qs)) == Items.find(qs, h) : Maybe<&2, Bd.Seen>}:
  match h:
    case Nt.Home.def{+t, +j}:
      def.find(qs, t, j)
    case Nt.Home.rt{}:
      rt.find(qs)

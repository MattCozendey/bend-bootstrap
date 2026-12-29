# Build: the homes of a walk
# ==========================
#
# A walk (Walk in ../impl.bend) has a table of the homes that came, with their objects, and
# a list of them. Both come from one list of items, the newest one first.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../Wasm/Link/impl.bend as Lk
import ../../../Compiler/Build/proofs/kit.bend as K
import ../walk.bend as Wk
import ../../../Shared/proofs/bools.bend as Boo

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

def or.false.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.false.r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

# The same home
# -------------

def side.eq(s: Nt.Side, t: Nt.Side, h: Boo.True(Nt.Side.is_eq(s, t))) -> {s == t : Nt.Side}:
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

def side.refl(s: Nt.Side) -> Boo.True(Nt.Side.is_eq(s, s)):
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def home.eq(g: Nt.Home, h: Nt.Home, +e: Boo.True(Nt.Home.is_eq(g, h))) -> {g == h : Nt.Home}:
  match g h:
    case Nt.Home.def{+s, +k} Nt.Home.def{+t, +j}:
      +d = {K.and.l(Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j)), True{}, e) : Boo.True(Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j)))}
      %side.eq(s, t, K.and.l(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), d)) : {Nt.Home.def{s, k} == Nt.Home.def{_, j} : Nt.Home}
      %Np.name.eq(k, j, K.and.r(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), d)) : {Nt.Home.def{s, k} == Nt.Home.def{s, _} : Nt.Home}
      {==}
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k} Nt.Home.rt{}:
      K.ff({Nt.Home.def{s, k} == Nt.Home.rt{} : Nt.Home}, e)
    case Nt.Home.rt{} Nt.Home.def{+s, +k}:
      K.ff({Nt.Home.rt{} == Nt.Home.def{s, k} : Nt.Home}, e)

def home.refl(h: Nt.Home) -> Boo.True(Nt.Home.is_eq(h, h)):
  match h:
    case Nt.Home.def{+s, +k}:
      Boo.and.i(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), True{}, Boo.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k), side.refl(s), Np.name.refl(k)), {==})
    case Nt.Home.rt{}:
      {==}

# Items
# -----

# the home of the side s of the def k, and what the walk has of it
type Item<-O: Data> is Data:
  Item{s: Nt.Side, k: List<&2, Word(8n)>, v: Wk.Seen<O>}

def Item.home(-O: Data, i: Item<O>) -> Nt.Home:
  match i:
    case Item{s, k, _}:
      Nt.Home.def{s, k}

def Item.seen(-O: Data, i: Item<O>) -> Wk.Seen<O>:
  match i:
    case Item{_, _, v}:
      v

def Items.homes(-O: Data, qs: List<&2, Item<O>>) -> List<&2, Nt.Home>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{i, rest}:
      Con{Item.home(O, i), Items.homes(O, rest)}

def Items.table(-O: Data, qs: List<&2, Item<O>>) -> Lk.Homes<Wk.Seen<O>>:
  match qs:
    case Nil{}:
      Lk.Homes.none(Wk.Seen<O>)
    case Con{Item{s, k, v}, rest}:
      Lk.Homes.set(Wk.Seen<O>, Nt.Home.def{s, k}, Some{v}, Items.table(O, rest))

def Items.find.if(-O: Data, hit: Bool, v: Wk.Seen<O>, rest: Unit -> Maybe<&2, Wk.Seen<O>>) -> Maybe<&2, Wk.Seen<O>>:
  match hit:
    case True{}:
      Some{v}
    case False{}:
      rest(Unit{})

def Items.find(-O: Data, qs: List<&2, Item<O>>, +h: Nt.Home) -> Maybe<&2, Wk.Seen<O>>:
  match qs:
    case Nil{}:
      None{}
    case Con{Item{s, k, v}, rest}:
      Items.find.if(O, Nt.Home.is_eq(Nt.Home.def{s, k}, h), v, u => Items.find(O, rest, h))

# The table
# ---------

def same.trie(-O: Data, hit: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +v: Wk.Seen<O>, +t: Nm.Trie<Wk.Seen<O>>, e: {Sd.Name.is_eq(k, j) == hit : Bool}) ->
  {Nm.Trie.get(Wk.Seen<O>, j, Nm.Trie.set(Wk.Seen<O>, k, Some{v}, t)) == Items.find.if(O, Bool.and(hit, True{}), v, u => Nm.Trie.get(Wk.Seen<O>, j, t)) : Maybe<&2, Wk.Seen<O>>}:
  match hit:
    case True{}:
      %Np.name.eq(k, j, e) : {Nm.Trie.get(Wk.Seen<O>, _, Nm.Trie.set(Wk.Seen<O>, k, Some{v}, t)) == Some{v} : Maybe<&2, Wk.Seen<O>>}
      Np.get.same(Wk.Seen<O>, k, Some{v}, t)
    case False{}:
      Np.get.other(Wk.Seen<O>, j, k, Some{v}, t, Np.name.sym(k, j, e))

# what a table with one home more has of the home def{t, j}
def set.get(-O: Data, s: Nt.Side, t: Nt.Side, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +v: Wk.Seen<O>, hs: Lk.Homes<Wk.Seen<O>>) ->
  {Lk.Homes.get(Wk.Seen<O>, Nt.Home.def{t, j}, Lk.Homes.set(Wk.Seen<O>, Nt.Home.def{s, k}, Some{v}, hs)) == Items.find.if(O, Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{t, j}), v, u => Lk.Homes.get(Wk.Seen<O>, Nt.Home.def{t, j}, hs)) : Maybe<&2, Wk.Seen<O>>}:
  match s t hs:
    case Nt.Side.call{} Nt.Side.call{} Lk.Homes{+a, +b, +c}:
      same.trie(O, Sd.Name.is_eq(k, j), k, j, v, a, {==})
    case Nt.Side.value{} Nt.Side.value{} Lk.Homes{+a, +b, +c}:
      same.trie(O, Sd.Name.is_eq(k, j), k, j, v, b, {==})
    case Nt.Side.tree{} Nt.Side.tree{} Lk.Homes{+a, +b, +c}:
      same.trie(O, Sd.Name.is_eq(k, j), k, j, v, c, {==})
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

def none.get(-O: Data, t: Nt.Side, -j: List<&2, Word(8n)>) -> {Lk.Homes.get(Wk.Seen<O>, Nt.Home.def{t, j}, Lk.Homes.none(Wk.Seen<O>)) == None{} : Maybe<&2, Wk.Seen<O>>}:
  match t:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def rt.find(-O: Data, qs: List<&2, Item<O>>) -> {None{} == Items.find(O, qs, Nt.Home.rt{}) : Maybe<&2, Wk.Seen<O>>}:
  match qs:
    case Nil{}:
      {==}
    case Con{Item{_, _, _}, rest}:
      rt.find(O, rest)

def def.find(-O: Data, qs: List<&2, Item<O>>, +t: Nt.Side, +j: List<&2, Word(8n)>) -> {Lk.Homes.get(Wk.Seen<O>, Nt.Home.def{t, j}, Items.table(O, qs)) == Items.find(O, qs, Nt.Home.def{t, j}) : Maybe<&2, Wk.Seen<O>>}:
  match qs:
    case Nil{}:
      none.get(O, t, j)
    case Con{Item{+s, +k, +v}, +rest}:
      %def.find(O, rest, t, j) : {Lk.Homes.get(Wk.Seen<O>, Nt.Home.def{t, j}, Lk.Homes.set(Wk.Seen<O>, Nt.Home.def{s, k}, Some{v}, Items.table(O, rest))) == Items.find.if(O, Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{t, j}), v, u => _) : Maybe<&2, Wk.Seen<O>>}
      set.get(O, s, t, k, j, v, Items.table(O, rest))

# FACT: the table has the homes of the items
def table.find(-O: Data, +qs: List<&2, Item<O>>, h: Nt.Home) -> {Lk.Homes.get(Wk.Seen<O>, h, Items.table(O, qs)) == Items.find(O, qs, h) : Maybe<&2, Wk.Seen<O>>}:
  match h:
    case Nt.Home.def{+t, +j}:
      def.find(O, qs, t, j)
    case Nt.Home.rt{}:
      rt.find(O, qs)

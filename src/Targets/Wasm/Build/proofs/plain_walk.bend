# Build: a sum over the homes of a walk
# =====================================
#
# The items of a walk have different homes (walk_ends.bend), and each one is a side of a def.
# So a sum over the items is at most the sum over the three sides of each def of the book.
# Z gives a number for a def and its object: these are templates, Z is a def.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../../../Compiler/Flat/proofs/whole_plain.bend as Wp
import ../../../../Compiler/Drive/proofs/call_defs.bend as Cf
import ../../../../Compiler/Drive/proofs/prog_land.bend as A
import ../../../../Compiler/Drive/proofs/prog_part.bend as T
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/proofs/whole.bend as Bw
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_ends.bend as E
import ../impl.bend as Bui
import ../../../shared/walk.bend as Wk

def Qs() -> Data:
  List<&2, H.Item<Ob.Obj>>

def Key() -> Data:
  List<&2, Word(8n)>

# Plain objects
# -------------

# what the plain code of the side s of the def k knows of the other defs of the book all
def Tab(s: Nt.Side, +all: List<&2, Bk.Def>, +k: Key(), +v: Bk.Term) -> Nm.Trie<Fc.Info>:
  match s:
    case Nt.Side.tree{}:
      A.Known.infos(~Tune.limits(), None{}, T.Names.at(k, v), all)
    case _:
      A.Known.infos(~Tune.limits(), T.Own.at(~Tune.limits(), all, k, v), T.Names.at(k, v), all)

def Blocks(+all: List<&2, Bk.Def>, +s: Nt.Side, d: Bk.Def) -> List<&2, Fl.Block>:
  match d:
    case Bk.Def{+k, _, +v, _}:
      Wp.Blocks(Bw.Book.found(all), s, Nv.Sigs.of(all), Tab(s, all, k, v), Cf.core(k, v))

def Obj(+all: List<&2, Bk.Def>, +s: Nt.Side, d: Bk.Def) -> Ob.Obj:
  Ob.Obj.of(Sl.Home.funs(~Tune.limits(), Blocks(all, s, d)))

# Sums
# ----

def Of(~Z: Bk.Def -> Ob.Obj -> Nat, +all: List<&2, Bk.Def>, +s: Nt.Side, +d: Bk.Def) -> Nat:
  Z(d, Obj(all, s, d))

def One(~Z: Bk.Def -> Ob.Obj -> Nat, +all: List<&2, Bk.Def>, +s: Nt.Side, m: Maybe<&2, Bk.Def>) -> Nat:
  match m:
    case Some{+d}:
      Of(~Z, all, s, d)
    case None{}:
      0n

# of the items qs, whose defs are in the table t
def Items(~Z: Bk.Def -> Ob.Obj -> Nat, +all: List<&2, Bk.Def>, qs: Qs(), +t: Nm.Trie<Bk.Def>) -> Nat:
  match qs:
    case Nil{}:
      0n
    case Con{H.Item{+s, k, _}, rest}:
      Nat.add(One(~Z, all, s, Nm.Trie.get(Bk.Def, k, t)), Items(~Z, all, rest, t))

# all three sides of d
def Three(~Z: Bk.Def -> Ob.Obj -> Nat, +all: List<&2, Bk.Def>, +d: Bk.Def) -> Nat:
  Nat.add(Of(~Z, all, Nt.Side.call{}, d), Nat.add(Of(~Z, all, Nt.Side.value{}, d), Of(~Z, all, Nt.Side.tree{}, d)))

def Defs(~Z: Bk.Def -> Ob.Obj -> Nat, +all: List<&2, Bk.Def>, ds: List<&2, Bk.Def>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{d, rest}:
      Nat.add(Three(~Z, all, Bd.Def.core(d)), Defs(~Z, all, rest))

# One home
# --------

def Pick(b: Bool, a: Nat) -> Nat:
  match b:
    case True{}:
      a
    case False{}:
      0n

# a for each item whose home is g
def At(+g: Nt.Home, +a: Nat, qs: Qs()) -> Nat:
  match qs:
    case Nil{}:
      0n
    case Con{H.Item{s, k, _}, rest}:
      Nat.add(Pick(Nt.Home.is_eq(Nt.Home.def{s, k}, g), a), At(g, a, rest))

def pick.no(b: Bool, +a: Nat, h: {b == False{} : Bool}) -> {Nat.is_le(Pick(b, a), 0n) == True{} : Bool}:
  match b:
    case True{}:
      K.ft({Nat.is_le(a, 0n) == True{} : Bool}, h)
    case False{}:
      {==}

def none(qs: Qs(), +g: Nt.Home, +a: Nat, h: {H.Items.find(Ob.Obj, qs, g) == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>}) -> {Nat.is_le(At(g, a, qs), 0n) == True{} : Bool}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      +b = Nt.Home.is_eq(Nt.Home.def{s, k}, g)
      +n = {E.none.ne(Ob.Obj, b, v, H.Items.find(Ob.Obj, rest, g), h) : K.P2({b == False{} : Bool}, {H.Items.find(Ob.Obj, rest, g) == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>})}
      Li.lin([Pick(b, a), At(g, a, rest)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{0n}, {==}, (pick.no(b, a, K.p2.fst({b == False{} : Bool}, {H.Items.find(Ob.Obj, rest, g) == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>}, n)), (none(rest, g, a, K.p2.snd({b == False{} : Bool}, {H.Items.find(Ob.Obj, rest, g) == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>}, n)), {==})))

def once.if(b: Bool, +s: Nt.Side, +k: Key(), +g: Nt.Home, +a: Nat, +rest: Qs(), eb: {Nt.Home.is_eq(Nt.Home.def{s, k}, g) == b : Bool}, n: {H.Items.find(Ob.Obj, rest, Nt.Home.def{s, k}) == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>}, ih: {Nat.is_le(At(g, a, rest), a) == True{} : Bool}) -> {Nat.is_le(Nat.add(Pick(b, a), At(g, a, rest)), a) == True{} : Bool}:
  match b:
    case True{}:
      Li.lin([At(g, a, rest), a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (none(rest, g, a, (%Same.home.eq(Nt.Home.def{s, k}, g, eb) : {H.Items.find(Ob.Obj, rest, _) == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>}; n)), {==}))
    case False{}:
      ih

# an item has the home g once at most
def once(qs: Qs(), +g: Nt.Home, +a: Nat, o: E.Once(Ob.Obj, qs)) -> {Nat.is_le(At(g, a, qs), a) == True{} : Bool}:
  match qs:
    case Nil{}:
      Li.le.zero(a)
    case Con{H.Item{+s, +k, _}, +rest}:
      (n, r) = o
      once.if(Nt.Home.is_eq(Nt.Home.def{s, k}, g), s, k, g, a, rest, {==}, n, once(rest, g, a, r))

# One def more
# ------------

def Eq(+s: Nt.Side, +t: Nt.Side, +k: Key(), +j: Key()) -> Bool:
  Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{t, j})

def Side.of(s: Nt.Side, a: Nat, b: Nat, c: Nat) -> Nat:
  match s:
    case Nt.Side.call{}:
      a
    case Nt.Side.value{}:
      b
    case Nt.Side.tree{}:
      c

# an item of the side s of k has its own home
def own(s: Nt.Side, +k: Key(), +a: Nat, +b: Nat, +c: Nat) -> {Nat.is_le(Side.of(s, a, b, c), Nat.add(Pick(Eq(s, Nt.Side.call{}, k, k), a), Nat.add(Pick(Eq(s, Nt.Side.value{}, k, k), b), Pick(Eq(s, Nt.Side.tree{}, k, k), c)))) == True{} : Bool}:
  match s:
    case Nt.Side.call{}:
      %Equal.sym(Bool, Eq(Nt.Side.call{}, Nt.Side.call{}, k, k), True{}, Same.home.refl(Nt.Home.def{Nt.Side.call{}, k})) : {Nat.is_le(a, Nat.add(Pick(_, a), Nat.add(Pick(Eq(Nt.Side.call{}, Nt.Side.value{}, k, k), b), Pick(Eq(Nt.Side.call{}, Nt.Side.tree{}, k, k), c)))) == True{} : Bool}
      Li.lin([a, Pick(Eq(Nt.Side.call{}, Nt.Side.value{}, k, k), b), Pick(Eq(Nt.Side.call{}, Nt.Side.tree{}, k, k), c)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, {==})
    case Nt.Side.value{}:
      %Equal.sym(Bool, Eq(Nt.Side.value{}, Nt.Side.value{}, k, k), True{}, Same.home.refl(Nt.Home.def{Nt.Side.value{}, k})) : {Nat.is_le(b, Nat.add(Pick(Eq(Nt.Side.value{}, Nt.Side.call{}, k, k), a), Nat.add(Pick(_, b), Pick(Eq(Nt.Side.value{}, Nt.Side.tree{}, k, k), c)))) == True{} : Bool}
      Li.lin([b, Pick(Eq(Nt.Side.value{}, Nt.Side.call{}, k, k), a), Pick(Eq(Nt.Side.value{}, Nt.Side.tree{}, k, k), c)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, {==})
    case Nt.Side.tree{}:
      %Equal.sym(Bool, Eq(Nt.Side.tree{}, Nt.Side.tree{}, k, k), True{}, Same.home.refl(Nt.Home.def{Nt.Side.tree{}, k})) : {Nat.is_le(c, Nat.add(Pick(Eq(Nt.Side.tree{}, Nt.Side.call{}, k, k), a), Nat.add(Pick(Eq(Nt.Side.tree{}, Nt.Side.value{}, k, k), b), Pick(_, c)))) == True{} : Bool}
      Li.lin([c, Pick(Eq(Nt.Side.tree{}, Nt.Side.call{}, k, k), a), Pick(Eq(Nt.Side.tree{}, Nt.Side.value{}, k, k), b)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}, {==}, {==})

def side.of(~Z: Bk.Def -> Ob.Obj -> Nat, s: Nt.Side, +all: List<&2, Bk.Def>, +d: Bk.Def) -> {Of(~Z, all, s, d) == Side.of(s, Of(~Z, all, Nt.Side.call{}, d), Of(~Z, all, Nt.Side.value{}, d), Of(~Z, all, Nt.Side.tree{}, d)) : Nat}:
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

# what the item of the side s of k gives, when the def j is d now
def Now(~Z: Bk.Def -> Ob.Obj -> Nat, +all: List<&2, Bk.Def>, +s: Nt.Side, +k: Key(), +j: Key(), +d: Bk.Def) -> Nat:
  Nat.add(Pick(Eq(s, Nt.Side.call{}, k, j), Of(~Z, all, Nt.Side.call{}, d)), Nat.add(Pick(Eq(s, Nt.Side.value{}, k, j), Of(~Z, all, Nt.Side.value{}, d)), Pick(Eq(s, Nt.Side.tree{}, k, j), Of(~Z, all, Nt.Side.tree{}, d))))

def step.if(~Z: Bk.Def -> Ob.Obj -> Nat, b: Bool, +all: List<&2, Bk.Def>, +s: Nt.Side, +k: Key(), +j: Key(), +d: Bk.Def, +t: Nm.Trie<Bk.Def>, eb: {Sd.Name.is_eq(k, j) == b : Bool}) ->
  {Nat.is_le(One(~Z, all, s, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, Some{d}, t))), Nat.add(Now(~Z, all, s, k, j, d), One(~Z, all, s, Nm.Trie.get(Bk.Def, k, t)))) == True{} : Bool}:
  match b:
    case True{}:
      +r = One(~Z, all, s, Nm.Trie.get(Bk.Def, k, t))
      +x = Of(~Z, all, s, d)
      %Np.name.eq(k, j, eb) : {Nat.is_le(One(~Z, all, s, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, _, Some{d}, t))), Nat.add(Now(~Z, all, s, k, _, d), r)) == True{} : Bool}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, k, Some{d}, t)), Some{d}, Np.get.same(Bk.Def, k, Some{d}, t)) : {Nat.is_le(One(~Z, all, s, _), Nat.add(Now(~Z, all, s, k, k, d), r)) == True{} : Bool}
      Li.lin([x, Now(~Z, all, s, k, k, d), r], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, ((%Equal.sym(Nat, x, Side.of(s, Of(~Z, all, Nt.Side.call{}, d), Of(~Z, all, Nt.Side.value{}, d), Of(~Z, all, Nt.Side.tree{}, d)), side.of(~Z, s, all, d)) : {Nat.is_le(_, Now(~Z, all, s, k, k, d)) == True{} : Bool};
        own(s, k, Of(~Z, all, Nt.Side.call{}, d), Of(~Z, all, Nt.Side.value{}, d), Of(~Z, all, Nt.Side.tree{}, d))), {==}))
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, Some{d}, t)), Nm.Trie.get(Bk.Def, k, t), Np.get.other(Bk.Def, k, j, Some{d}, t, eb)) : {Nat.is_le(One(~Z, all, s, _), Nat.add(Now(~Z, all, s, k, j, d), One(~Z, all, s, Nm.Trie.get(Bk.Def, k, t)))) == True{} : Bool}
      Li.lin([One(~Z, all, s, Nm.Trie.get(Bk.Def, k, t)), Now(~Z, all, s, k, j, d)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, {==}, {==})

def step(~Z: Bk.Def -> Ob.Obj -> Nat, qs: Qs(), +all: List<&2, Bk.Def>, +j: Key(), +d: Bk.Def, +t: Nm.Trie<Bk.Def>) ->
  {Nat.is_le(Items(~Z, all, qs, Nm.Trie.set(Bk.Def, j, Some{d}, t)), Nat.add(Nat.add(At(Nt.Home.def{Nt.Side.call{}, j}, Of(~Z, all, Nt.Side.call{}, d), qs), Nat.add(At(Nt.Home.def{Nt.Side.value{}, j}, Of(~Z, all, Nt.Side.value{}, d), qs), At(Nt.Home.def{Nt.Side.tree{}, j}, Of(~Z, all, Nt.Side.tree{}, d), qs))), Items(~Z, all, qs, t))) == True{} : Bool}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, _}, +rest}:
      +u = Nm.Trie.set(Bk.Def, j, Some{d}, t)
      +a = Of(~Z, all, Nt.Side.call{}, d)
      +b = Of(~Z, all, Nt.Side.value{}, d)
      +c = Of(~Z, all, Nt.Side.tree{}, d)
      +a1 = Pick(Eq(s, Nt.Side.call{}, k, j), a)
      +b1 = Pick(Eq(s, Nt.Side.value{}, k, j), b)
      +c1 = Pick(Eq(s, Nt.Side.tree{}, k, j), c)
      +a2 = At(Nt.Home.def{Nt.Side.call{}, j}, a, rest)
      +b2 = At(Nt.Home.def{Nt.Side.value{}, j}, b, rest)
      +c2 = At(Nt.Home.def{Nt.Side.tree{}, j}, c, rest)
      +x = One(~Z, all, s, Nm.Trie.get(Bk.Def, k, u))
      +y = One(~Z, all, s, Nm.Trie.get(Bk.Def, k, t))
      +p = Items(~Z, all, rest, u)
      +q = Items(~Z, all, rest, t)
      Li.lin([x, a1, b1, c1, y, p, a2, b2, c2, q], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}, Li.Ex.v{9n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{8n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{9n}}}, {==}, (step.if(~Z, Sd.Name.is_eq(k, j), all, s, k, j, d, t, {==}), (step(~Z, rest, all, j, d, t), {==})))

def empty(~Z: Bk.Def -> Ob.Obj -> Nat, qs: Qs(), +all: List<&2, Bk.Def>) -> {Nat.is_le(Items(~Z, all, qs, Nm.Trie.empty{}), 0n) == True{} : Bool}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{_, _, _}, +rest}:
      empty(~Z, rest, all)

# FACT: items with different homes have at most what the defs of the book have
def book(~Z: Bk.Def -> Ob.Obj -> Nat, ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>, +qs: Qs(), +o: E.Once(Ob.Obj, qs)) -> {Nat.is_le(Items(~Z, all, qs, Bd.Defs.of(ds)), Defs(~Z, all, ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      empty(~Z, qs, all)
    case Con{+d0, +rest}:
      +j = Bd.Def.name(d0)
      +d = Bd.Def.core(d0)
      +t = Bd.Defs.of(rest)
      +a = Of(~Z, all, Nt.Side.call{}, d)
      +b = Of(~Z, all, Nt.Side.value{}, d)
      +c = Of(~Z, all, Nt.Side.tree{}, d)
      +a2 = At(Nt.Home.def{Nt.Side.call{}, j}, a, qs)
      +b2 = At(Nt.Home.def{Nt.Side.value{}, j}, b, qs)
      +c2 = At(Nt.Home.def{Nt.Side.tree{}, j}, c, qs)
      +x = Items(~Z, all, qs, Nm.Trie.set(Bk.Def, j, Some{d}, t))
      +y = Items(~Z, all, qs, t)
      Li.lin([x, a2, b2, c2, y, a, b, c, Defs(~Z, all, rest)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{6n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{7n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{8n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, Li.Ex.v{8n}}, {==}, (step(~Z, qs, all, j, d, t), (once(qs, Nt.Home.def{Nt.Side.call{}, j}, a, o), (once(qs, Nt.Home.def{Nt.Side.value{}, j}, b, o), (once(qs, Nt.Home.def{Nt.Side.tree{}, j}, c, o), (book(~Z, rest, all, qs, o), {==}))))))

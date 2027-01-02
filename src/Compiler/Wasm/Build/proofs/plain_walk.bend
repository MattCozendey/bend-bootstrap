# Build: a sum over the homes of a walk
# =====================================
#
# The items of a walk have different homes (walk_ends.bend), and each one is a side of a def.
# So a sum over the items is at most the sum over the three sides of each def of the book.
# Z gives a number for a def and its object: these are templates, Z is a def.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/kit.bend as K
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as L
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Face/impl.bend as Fc
import ../../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../../Flat/proofs/whole_plain.bend as Wp
import ../../../Drive/proofs/call_defs.bend as Cf
import ../../../Drive/proofs/prog_land.bend as A
import ../../../Drive/proofs/prog_part.bend as T
import ../../../Build/impl.bend as Bd
import ../../../Build/proofs/whole.bend as Bw
import ./walk_homes.bend as H
import ./walk_ends.bend as E
import ../impl.bend as Bui
import ../../../../Shared/proofs/split.bend as By
import ../../../Drive/proofs/terms.bend as Te
import ./terms.bend as Te2
import ../../../Spirv/Build/proofs/terms.bend as Te3
import ../../../Flat/proofs/terms.bend as Te4

def Qs() -> Data:
  List<&2, H.Item>

def Key() -> Data:
  List<&2, Word(8n)>

# Plain objects
# -------------

# what the plain code of the side s of the def k knows of the other defs of the book all
def Tab(s: Nt.Side, +all: List<&2, Bk.Def>, +k: Key(), +v: Bk.Term) -> Nm.Trie<Fc.Info>:
  match s:
    case Nt.Side.tree{}:
      A.Known.infos(None{}, T.Names.at(k, v), all)
    case _:
      T.infos.at(all, k, v)

def Blocks(+all: List<&2, Bk.Def>, +s: Nt.Side, d: Bk.Def) -> List<&2, Fl.Block>:
  match d:
    case Bk.Def{+k, _, +v, _}:
      Wp.Blocks(Bw.Book.found(all), s, Nv.Sigs.of(all), Tab(s, all, k, v), Cf.core(k, v))

def Obj(+all: List<&2, Bk.Def>, +s: Nt.Side, d: Bk.Def) -> Ob.Obj:
  Ob.Obj.of(Sl.Home.funs(Blocks(all, s, d)))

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

# a for each item whose home is g
def At(+g: Nt.Home, +a: Nat, qs: Qs()) -> Nat:
  match qs:
    case Nil{}:
      0n
    case Con{H.Item{s, k, _}, rest}:
      Nat.add(Sd.Nat.only_if(Nt.Home.is_eq(Nt.Home.def{s, k}, g), a), At(g, a, rest))

def none(qs: Qs(), +g: Nt.Home, +a: Nat, h: {H.Items.find(qs, g) == None{} : Maybe<&2, Bui.Seen>}) -> K.Yes(Nat.is_le(At(g, a, qs), 0n)):
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      -t1 = H.Items.find(rest, g)
      +b = Nt.Home.is_eq(Nt.Home.def{s, k}, g)
      +n = {E.none.ne(b, v, t1, h) : K.P2(K.No(b), {t1 == None{} : Maybe<&2, Bui.Seen>})}
      L.le([Sd.Nat.only_if(b, a), At(g, a, rest)], [L.F{L.V{0n}, L.C{0n}}, L.F{L.V{1n}, L.C{0n}}], L.P{L.V{0n}, L.V{1n}}, L.C{0n}, (By.bool(b, b2 => @h2: K.No(b2) -> K.Yes(Nat.is_le(Sd.Nat.only_if(b2, a), 0n)), h2 => K.ft(K.Yes(Nat.is_le(a, 0n)), h2), h2 => {==})(K.p2.fst(K.No(b), {t1 == None{} : Maybe<&2, Bui.Seen>}, n)), (none(rest, g, a, K.p2.snd(K.No(b), {t1 == None{} : Maybe<&2, Bui.Seen>}, n)), {==})))

# an item has the home g once at most
def once(qs: Qs(), +g: Nt.Home, +a: Nat, o: E.Once(qs)) -> K.Yes(Nat.is_le(At(g, a, qs), a)):
  match qs:
    case Nil{}:
      K.le.of_zero(a)
    case Con{H.Item{+s, +k, _}, +rest}:
      (n, r) = o
      By.bool.of(Nt.Home.is_eq(Nt.Home.def{s, k}, g), b => K.Yes(Nat.is_le(Nat.add(Sd.Nat.only_if(b, a), At(g, a, rest)), a)), eb => L.le([At(g, a, rest), a], [L.F{L.V{0n}, L.C{0n}}], L.P{L.V{1n}, L.V{0n}}, L.V{1n}, (none(rest, g, a, (%H.home.eq(Nt.Home.def{s, k}, g, eb) : {H.Items.find(rest, _) == None{} : Maybe<&2, Bui.Seen>}; n)), {==})), eb => once(rest, g, a, r))

# One def more
# ------------

def Eq(+s: Nt.Side, +t: Nt.Side, +k: Key(), +j: Key()) -> Bool:
  Te2.is_eq.def(s, k, t, j)

def Side.of(s: Nt.Side, a: Nat, b: Nat, c: Nat) -> Nat:
  match s:
    case Nt.Side.call{}:
      a
    case Nt.Side.value{}:
      b
    case Nt.Side.tree{}:
      c

# an item of the side s of k has its own home
def own(s: Nt.Side, +k: Key(), +a: Nat, +b: Nat, +c: Nat) -> K.Yes(Nat.is_le(Side.of(s, a, b, c), Nat.add(Sd.Nat.only_if(Eq(s, Nt.Side.call{}, k, k), a), Nat.add(Sd.Nat.only_if(Eq(s, Nt.Side.value{}, k, k), b), Sd.Nat.only_if(Eq(s, Nt.Side.tree{}, k, k), c))))):
  match s:
    case Nt.Side.call{}:
      %Equal.sym(Bool, Eq(s, s, k, k), True{}, H.home.refl(Nt.Home.def{s, k})) : K.Yes(Nat.is_le(a, Nat.add(Sd.Nat.only_if(_, a), Nat.add(Sd.Nat.only_if(Eq(s, Nt.Side.value{}, k, k), b), Sd.Nat.only_if(Eq(s, Nt.Side.tree{}, k, k), c)))))
      L.le([a, Sd.Nat.only_if(Eq(s, Nt.Side.value{}, k, k), b), Sd.Nat.only_if(Eq(s, Nt.Side.tree{}, k, k), c)], Nil{}, L.V{0n}, L.p.V(), {==})
    case Nt.Side.value{}:
      %Equal.sym(Bool, Eq(s, s, k, k), True{}, H.home.refl(Nt.Home.def{s, k})) : K.Yes(Nat.is_le(b, Nat.add(Sd.Nat.only_if(Eq(s, Nt.Side.call{}, k, k), a), Nat.add(Sd.Nat.only_if(_, b), Sd.Nat.only_if(Eq(s, Nt.Side.tree{}, k, k), c)))))
      L.le([b, Sd.Nat.only_if(Eq(s, Nt.Side.call{}, k, k), a), Sd.Nat.only_if(Eq(s, Nt.Side.tree{}, k, k), c)], Nil{}, L.V{0n}, L.p.V8(), {==})
    case Nt.Side.tree{}:
      %Equal.sym(Bool, Eq(s, s, k, k), True{}, H.home.refl(Nt.Home.def{s, k})) : K.Yes(Nat.is_le(c, Nat.add(Sd.Nat.only_if(Eq(s, Nt.Side.call{}, k, k), a), Nat.add(Sd.Nat.only_if(Eq(s, Nt.Side.value{}, k, k), b), Sd.Nat.only_if(_, c)))))
      L.le([c, Sd.Nat.only_if(Eq(s, Nt.Side.call{}, k, k), a), Sd.Nat.only_if(Eq(s, Nt.Side.value{}, k, k), b)], Nil{}, L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{0n}}}, {==})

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
  Nat.add(Sd.Nat.only_if(Eq(s, Nt.Side.call{}, k, j), Of(~Z, all, Nt.Side.call{}, d)), Nat.add(Sd.Nat.only_if(Eq(s, Nt.Side.value{}, k, j), Of(~Z, all, Nt.Side.value{}, d)), Sd.Nat.only_if(Eq(s, Nt.Side.tree{}, k, j), Of(~Z, all, Nt.Side.tree{}, d))))

def step.if(~Z: Bk.Def -> Ob.Obj -> Nat, b: Bool, +all: List<&2, Bk.Def>, +s: Nt.Side, +k: Key(), +j: Key(), +d: Bk.Def, +t: Nm.Trie<Bk.Def>, eb: {Sd.Name.is_eq(k, j) == b : Bool}) ->
  K.Yes(Nat.is_le(One(~Z, all, s, Nm.Trie.get(Bk.Def, k, Te3.set.of2(j, d, t))), Nat.add(Now(~Z, all, s, k, j, d), One(~Z, all, s, Nm.Trie.get(Bk.Def, k, t))))):
  match b:
    case True{}:
      +r = One(~Z, all, s, Nm.Trie.get(Bk.Def, k, t))
      +x = Of(~Z, all, s, d)
      %Np.name.eq(k, j, eb) : {Nat.is_le(One(~Z, all, s, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, _, Some{d}, t))), Nat.add(Now(~Z, all, s, k, _, d), r)) == b : Bool}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Te3.set.of2(k, d, t)), Some{d}, Np.get.same(Bk.Def, k, Some{d}, t)) : {Nat.is_le(One(~Z, all, s, _), Nat.add(Now(~Z, all, s, k, k, d), r)) == b : Bool}
      L.le([x, Now(~Z, all, s, k, k, d), r], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.V{1n}, L.V{2n}}, ((%Equal.sym(Nat, x, Side.of(s, Of(~Z, all, Nt.Side.call{}, d), Of(~Z, all, Nt.Side.value{}, d), Of(~Z, all, Nt.Side.tree{}, d)), side.of(~Z, s, all, d)) : {Nat.is_le(_, Now(~Z, all, s, k, k, d)) == b : Bool};
        own(s, k, Of(~Z, all, Nt.Side.call{}, d), Of(~Z, all, Nt.Side.value{}, d), Of(~Z, all, Nt.Side.tree{}, d))), {==}))
    case False{}:
      +t1 = Nm.Trie.get(Bk.Def, k, t)
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Te3.set.of2(j, d, t)), t1, Np.get.other(Bk.Def, k, j, Some{d}, t, eb)) : K.Yes(Nat.is_le(One(~Z, all, s, _), Nat.add(Now(~Z, all, s, k, j, d), One(~Z, all, s, t1))))
      L.le([One(~Z, all, s, t1), Now(~Z, all, s, k, j, d)], Nil{}, L.V{0n}, L.P{L.V{1n}, L.V{0n}}, {==})

def step(~Z: Bk.Def -> Ob.Obj -> Nat, qs: Qs(), +all: List<&2, Bk.Def>, +j: Key(), +d: Bk.Def, +t: Nm.Trie<Bk.Def>) ->
  K.Yes(Nat.is_le(Items(~Z, all, qs, Te3.set.of2(j, d, t)), Nat.add(Nat.add(At(Te4.def.call(j), Of(~Z, all, Nt.Side.call{}, d), qs), Nat.add(At(Te.def.value(j), Of(~Z, all, Nt.Side.value{}, d), qs), At(Te4.def.tree2(j), Of(~Z, all, Nt.Side.tree{}, d), qs))), Items(~Z, all, qs, t)))):
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, _}, +rest}:
      +u = Te3.set.of2(j, d, t)
      +a = Of(~Z, all, Nt.Side.call{}, d)
      +b = Of(~Z, all, Nt.Side.value{}, d)
      +c = Of(~Z, all, Nt.Side.tree{}, d)
      +a1 = Sd.Nat.only_if(Eq(s, Nt.Side.call{}, k, j), a)
      +b1 = Sd.Nat.only_if(Eq(s, Nt.Side.value{}, k, j), b)
      +c1 = Sd.Nat.only_if(Eq(s, Nt.Side.tree{}, k, j), c)
      +a2 = At(Te4.def.call(j), a, rest)
      +b2 = At(Te.def.value(j), b, rest)
      +c2 = At(Te4.def.tree2(j), c, rest)
      +x = One(~Z, all, s, Nm.Trie.get(Bk.Def, k, u))
      +y = One(~Z, all, s, Nm.Trie.get(Bk.Def, k, t))
      +p = Items(~Z, all, rest, u)
      +q = Items(~Z, all, rest, t)
      L.le([x, a1, b1, c1, y, p, a2, b2, c2, q], [L.F{L.V{0n}, L.P{L.p.V3(), L.V{4n}}}, L.F{L.V{5n}, L.P{L.P{L.V{6n}, L.P{L.V{7n}, L.V{8n}}}, L.V{9n}}}], L.P{L.V{0n}, L.V{5n}}, L.P{L.P{L.P{L.V{1n}, L.V{6n}}, L.P{L.P{L.V{2n}, L.V{7n}}, L.P{L.V{3n}, L.V{8n}}}}, L.P{L.V{4n}, L.V{9n}}}, (step.if(~Z, Sd.Name.is_eq(k, j), all, s, k, j, d, t, {==}), (step(~Z, rest, all, j, d, t), {==})))

def empty(~Z: Bk.Def -> Ob.Obj -> Nat, qs: Qs(), +all: List<&2, Bk.Def>) -> K.Yes(Nat.is_le(Items(~Z, all, qs, Nm.Trie.empty{}), 0n)):
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{_, _, _}, +rest}:
      empty(~Z, rest, all)

# FACT: items with different homes have at most what the defs of the book have
def book(~Z: Bk.Def -> Ob.Obj -> Nat, ds: List<&2, Bk.Def>, +all: List<&2, Bk.Def>, +qs: Qs(), +o: E.Once(qs)) -> K.Yes(Nat.is_le(Items(~Z, all, qs, Bd.Defs.of(ds)), Defs(~Z, all, ds))):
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
      +a2 = At(Te4.def.call(j), a, qs)
      +b2 = At(Te.def.value(j), b, qs)
      +c2 = At(Te4.def.tree2(j), c, qs)
      +x = Items(~Z, all, qs, Te3.set.of2(j, d, t))
      +y = Items(~Z, all, qs, t)
      L.le([x, a2, b2, c2, y, a, b, c, Defs(~Z, all, rest)], [L.F{L.V{0n}, L.P{L.p.V3(), L.V{4n}}}, L.F{L.V{1n}, L.V{5n}}, L.F{L.V{2n}, L.V{6n}}, L.F{L.V{3n}, L.V{7n}}, L.F{L.V{4n}, L.V{8n}}], L.V{0n}, L.P{L.P{L.V{5n}, L.P{L.V{6n}, L.V{7n}}}, L.V{8n}}, (step(~Z, qs, all, j, d, t), (once(qs, Te4.def.call(j), a, o), (once(qs, Te.def.value(j), b, o), (once(qs, Te4.def.tree2(j), c, o), (book(~Z, rest, all, qs, o), {==}))))))

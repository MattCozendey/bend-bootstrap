# Build: the parts of a walk are the parts of a program
# =====================================================
#
# Link compares homes by their names (Hm.Home.cmp). This finds the same homes, so each part
# of a walk is new for the ones before it, and none is the runtime.

import Base
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../Object/impl.bend as Ob
import ../../../shared/proofs/home_order.bend as Ord
import ../../Link/numbers.bend as Nu
import ../../../../Compiler/Build/impl.bend as Bd
import ../spec.bend as Sp
import ../../../../Compiler/Build/proofs/kit.bend as K
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_step.bend as S
import ../../../shared/proofs/walk_ends.bend as E
import ./walk_book.bend as Wb
import ../impl.bend as Bui
import ../../../shared/walk.bend as Wk
import ../../../shared/parts.bend as Pt
import ../../../shared/homes.bend as Hm

def Bs() -> Data:
  List<&2, Word(8n)>

# Equal homes
# -----------

def ne.if(b: Bool, +h: Nt.Home, +i: Nt.Home, e: {Nu.Home.is_eq(h, i) == b : Bool}, n: {Nt.Home.is_eq(i, h) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nt.Home.is_eq(i, h), False{}, Equal.sym(Bool, Nt.Home.is_eq(i, h), True{}, (%Ord.home.eq(h, i, Wo.is_eq.cmp(Hm.Home.cmp(h, i), e)) : {Nt.Home.is_eq(_, h) == True{} : Bool}; Same.home.refl(h))), n))
    case False{}:
      {==}

# New parts
# ---------

# the items qs as parts, the newest first, then r
def Items.now(qs: List<&2, H.Item<Ob.Obj>>, r: List<&2, Nu.Part>) -> List<&2, Nu.Part>:
  match qs:
    case Nil{}:
      r
    case Con{H.Item{s, k, v}, rest}:
      Con{Pt.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)}, Items.now(rest, r)}

def now.if(+h: Nt.Home, +i: Nt.Home, -o: Ob.Obj, -ps: List<&2, Nu.Part>, -m: Maybe<&2, Wk.Seen<Ob.Obj>>, n: K.P2({Nt.Home.is_eq(i, h) == False{} : Bool}, {m == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>}), f: @c: {m == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>} -> {Nu.Parts.find(ps, h) == None{} : Maybe<&2, Ob.Obj>}) ->
  {Nu.Parts.find(Con{Pt.Part{i, o}, ps}, h) == None{} : Maybe<&2, Ob.Obj>}:
  (x, y) = n
  %Equal.sym(Bool, Nu.Home.is_eq(h, i), False{}, ne.if(Nu.Home.is_eq(h, i), h, i, {==}, x)) : {Nu.Parts.find.if(_, o, u => Nu.Parts.find(ps, h)) == None{} : Maybe<&2, Ob.Obj>}
  f(y)

# a home that is not there is none of the parts, nor the runtime
def now.none(qs: List<&2, H.Item<Ob.Obj>>, +s: Nt.Side, +k: Bs(), +o: Ob.Obj, n: {H.Items.find(Ob.Obj, qs, Nt.Home.def{s, k}) == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>}) -> {Nu.Parts.find(Items.now(qs, [Pt.Part{Nt.Home.rt{}, o}]), Nt.Home.def{s, k}) == None{} : Maybe<&2, Ob.Obj>}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+t, +j, +v}, +rest}:
      now.if(Nt.Home.def{s, k}, Nt.Home.def{t, j}, S.Seen.obj(Ob.Obj, v), Items.now(rest, [Pt.Part{Nt.Home.rt{}, o}]), H.Items.find(Ob.Obj, rest, Nt.Home.def{s, k}),
        E.none.ne(Ob.Obj, Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), v, H.Items.find(Ob.Obj, rest, Nt.Home.def{s, k}), n), c => now.none(rest, s, k, o, c))

def parts.new(qs: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Nu.Part>, +o: Ob.Obj, h: E.Once(Ob.Obj, qs)) -> {Nu.Parts.are_new(Wb.Items.parts(qs, r), [Pt.Part{Nt.Home.rt{}, o}]) == Nu.Parts.are_new(r, Items.now(qs, [Pt.Part{Nt.Home.rt{}, o}])) : Bool}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (n, b) = h
      +p = {Pt.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)} : Nu.Part}
      +now = Items.now(rest, [Pt.Part{Nt.Home.rt{}, o}])
      %Equal.sym(Bool, Nu.Parts.are_new(Wb.Items.parts(rest, Con{p, r}), [Pt.Part{Nt.Home.rt{}, o}]), Nu.Parts.are_new(Con{p, r}, now), parts.new(rest, Con{p, r}, o, b)) : {_ == Nu.Parts.are_new(r, Con{p, now}) : Bool}
      %Equal.sym(Maybe<&2, Ob.Obj>, Nu.Parts.find(now, Nt.Home.def{s, k}), None{}, now.none(rest, s, k, o, n)) : {Bool.and(Bool.not(Maybe.is_some(&2, Ob.Obj, _)), Nu.Parts.are_new(r, Con{p, now})) == Nu.Parts.are_new(r, Con{p, now}) : Bool}
      {==}

# FACT: each part is there once, and none is the runtime
def parts.once(+qs: List<&2, H.Item<Ob.Obj>>, +o: Ob.Obj, h: E.Once(Ob.Obj, qs)) -> {Nu.Parts.are_new(Wb.Items.parts(qs, Nil{}), [Pt.Part{Nt.Home.rt{}, o}]) == True{} : Bool}:
  parts.new(qs, Nil{}, o, h)

# FACT: each part has the object that the compiler makes of its def
def parts.made(qs: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Nu.Part>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, -ss: List<&2, Nt.Home>, h: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g)), m: Sp.Parts.are_made(r, Sp.Made.book{kn}, t)) -> Sp.Parts.are_made(Wb.Items.parts(qs, r), Sp.Made.book{kn}, t):
  match qs:
    case Nil{}:
      m
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      parts.made(rest, Con{Pt.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)}, r}, t, kn, ss, o,
        ((%Wb.def.obj.eq(kn, s, Nm.Trie.get(Bk.Def, k, t)) : {_ == Some{S.Seen.obj(Ob.Obj, v)} : Maybe<&2, Ob.Obj>}; e), m))

# backend: target-agnostic incremental linking interface and home utilities
# =========================================================================
#
# Shared home operations and compile-time (~) incremental edit/link types used by
# the generic incremental engine and target backends. Never names any concrete target.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Native/impl.bend as Nt
import ./homes.bend as Hm
import ./walk.bend as Wk

# Homes
# -----

def Home.is_eq(h: Nt.Home, i: Nt.Home) -> Bool:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      True{}
    case Nt.Home.def{Nt.Side.call{}, j} Nt.Home.def{Nt.Side.call{}, k}:
      Sd.Name.is_eq(j, k)
    case Nt.Home.def{Nt.Side.value{}, j} Nt.Home.def{Nt.Side.value{}, k}:
      Sd.Name.is_eq(j, k)
    case Nt.Home.def{Nt.Side.tree{}, j} Nt.Home.def{Nt.Side.tree{}, k}:
      Sd.Name.is_eq(j, k)
    case _ _:
      False{}

def Parent.is_eq.by(~eq: Nt.Home -> Nt.Home -> Bool, p: Maybe<&2, Nt.Home>, q: Maybe<&2, Nt.Home>) -> Bool:
  match p q:
    case None{} None{}:
      True{}
    case Some{h} Some{i}:
      eq(h, i)
    case _ _:
      False{}

def Parent.is_eq(p: Maybe<&2, Nt.Home>, q: Maybe<&2, Nt.Home>) -> Bool:
  Parent.is_eq.by(~Home.is_eq, p, q)

def Home.name(h: Nt.Home) -> List<&2, Word(8n)>:
  match h:
    case Nt.Home.def{_, k}:
      k
    case Nt.Home.rt{}:
      Nil{}

def Home.is_free(h: Nt.Home, ds: Nm.Trie<Bk.Def>) -> Bool:
  match h:
    case Nt.Home.def{_, k}:
      Bool.not(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, ds)))
    case Nt.Home.rt{}:
      True{}

def Homes.if(add: Bool, h: Nt.Home, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match add:
    case True{}:
      Con{h, r}
    case False{}:
      r

def Homes.once.if(has: Bool, +h: Nt.Home, seen: Hm.Homes<Unit>, more: Hm.Homes<Unit> -> List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match has:
    case True{}:
      more(seen)
    case False{}:
      Con{h, more(Hm.Homes.set(Unit, h, Some{Unit{}}, seen))}

# hs with each home of a def once, in order; drops Nt.Home.rt{}
def Homes.once(hs: List<&2, Nt.Home>, +seen: Hm.Homes<Unit>) -> List<&2, Nt.Home>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{Nt.Home.rt{}, rest}:
      Homes.once(rest, seen)
    case Con{+h, rest}:
      Homes.once.if(Wk.Homes.has(Unit, h, seen), h, seen, s => Homes.once(rest, s))

def Homes.are_in.go(~eq: Nt.Home -> Nt.Home -> Bool, hs: List<&2, Nt.Home>, found: Bool, +h: Nt.Home) -> Bool:
  match hs found:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{i, rest} False{}:
      Homes.are_in.go(~eq, rest, eq(i, h), h)

def Homes.are_in.by(~eq: Nt.Home -> Nt.Home -> Bool, hs: List<&2, Nt.Home>, +h: Nt.Home) -> Bool:
  Homes.are_in.go(~eq, hs, False{}, h)

def Homes.are_in(hs: List<&2, Nt.Home>, +h: Nt.Home) -> Bool:
  Homes.are_in.by(~Home.is_eq, hs, h)

def Homes.list(hs: List<&2, Nt.Home>, r: Hm.Homes<Unit>) -> Hm.Homes<Unit>:
  match hs:
    case Nil{}:
      r
    case Con{h, rest}:
      Homes.list(rest, Hm.Homes.set(Unit, h, Some{Unit{}}, r))

# those of hs that s does not have, then r
def Homes.minus(hs: List<&2, Nt.Home>, +s: Hm.Homes<Unit>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match hs:
    case Nil{}:
      r
    case Con{+h, rest}:
      Homes.minus(rest, s, Homes.if(Bool.not(Wk.Homes.has(Unit, h, s)), h, r))

# all three sides of each name in ks, then r
def Names.homes(ks: List<&2, List<&2, Word(8n)>>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match ks:
    case Nil{}:
      r
    case Con{+k, rest}:
      Names.homes(rest, Con{Nt.Home.def{Nt.Side.call{}, k}, Con{Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}})

# Incremental link interface
# --------------------------

# a change to one home's object, from old to new
type Edit<-O: Data> is Data:
  Edit{h: Nt.Home, old: Maybe<&2, O>, new: Maybe<&2, O>}

# result of one incremental link step: host patches, next linked state,
# extra watched homes (e.g. hidden-function callers), and whether it fits
type LinkOut<-L: Data, -P: Data> is Data:
  LinkOut{ps: List<&2, P>, linked: L, odd: List<&2, Nt.Home>, fits: Bool}

# initial edits from a fresh walk: every home in ts is newly added
def Edits.new(~O: Data, ~E: Data, ~mk: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O>>, r: List<&2, E>) -> List<&2, E>:
  match ts:
    case Nil{}:
      r
    case Con{+h, rest}:
      Edits.new(~O, ~E, ~mk, rest, hs, Con{mk(h, None{}, Wk.Seen.obj(O, Hm.Homes.get(Wk.Seen<O>, h, hs))), r})

def Edits.if(~O: Data, ~E: Data, ~mk: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, changed: Bool, h: Nt.Home, o: Maybe<&2, O>, p: Maybe<&2, O>, r: List<&2, E>) -> List<&2, E>:
  match changed o p:
    case False{} Some{_} Some{_}:
      r
    case _ None{} None{}:
      r
    case _ o0 p0:
      Con{mk(h, o0, p0), r}

# incremental edits for homes hs from old to new; has_ch tests whether a home's def could have changed
def Edits.of(~O: Data, ~E: Data, ~C: Data, ~mk: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~has_ch: C -> List<&2, Word(8n)> -> Bool,
  hs: List<&2, Nt.Home>, +old: Hm.Homes<Wk.Seen<O>>, +new: Hm.Homes<Wk.Seen<O>>, +ch: C, r: List<&2, E>) -> List<&2, E>:
  match hs:
    case Nil{}:
      r
    case Con{+h, rest}:
      Edits.of(~O, ~E, ~C, ~mk, ~has_ch, rest, old, new, ch,
        Edits.if(~O, ~E, ~mk, has_ch(ch, Home.name(h)), h, Wk.Seen.obj(O, Hm.Homes.get(Wk.Seen<O>, h, old)), Wk.Seen.obj(O, Hm.Homes.get(Wk.Seen<O>, h, new)), r))

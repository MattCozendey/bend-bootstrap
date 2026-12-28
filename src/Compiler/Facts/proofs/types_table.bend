# Facts: the table of the types of a book says of each def no less than its body
# ===============================================================================
#
# Rounds.go gives a table only when a round over it found each def's fam within it (Defs.check), or else the empty table,
# which says nothing.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as F
import ./types_step.bend as S

# each def's fam within the table, as a round checks it
def Defs.check(ds: List<&2, Bk.Def>, +tab: Nm.Trie<F.Fam>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{+d, rest}:
      Bool.and(F.Fam.le(F.Def.fam(d, tab), Nm.Trie.get(F.Fam, F.Def.name(d), tab)), Defs.check(rest, tab))

def Round.ok(r: F.Round) -> Bool:
  match r:
    case F.Round{_, ok}:
      ok

def and.assoc(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a round over ds finds what Defs.check finds
def round.ok(ds: List<&2, Bk.Def>, +old: Nm.Trie<F.Fam>, +t: Nm.Trie<F.Fam>, +b: Bool) -> {Round.ok(F.Defs.round(ds, old, F.Round{t, b})) == Bool.and(b, Defs.check(ds, old)) : Bool}:
  match ds:
    case Nil{}:
      Equal.sym(Bool, Bool.and(b, True{}), b, K.and.t(b))
    case Con{+d, +rest}:
      Equal.trans(Bool, Round.ok(F.Defs.round(rest, old, F.Round{F.Round.next(F.Def.fam(d, old), F.Def.name(d), t), Bool.and(b, F.Fam.le(F.Def.fam(d, old), Nm.Trie.get(F.Fam, F.Def.name(d), old)))})),
        Bool.and(Bool.and(b, F.Fam.le(F.Def.fam(d, old), Nm.Trie.get(F.Fam, F.Def.name(d), old))), Defs.check(rest, old)),
        Bool.and(b, Bool.and(F.Fam.le(F.Def.fam(d, old), Nm.Trie.get(F.Fam, F.Def.name(d), old)), Defs.check(rest, old))),
        round.ok(rest, old, F.Round.next(F.Def.fam(d, old), F.Def.name(d), t), Bool.and(b, F.Fam.le(F.Def.fam(d, old), Nm.Trie.get(F.Fam, F.Def.name(d), old)))),
        and.assoc(b, F.Fam.le(F.Def.fam(d, old), Nm.Trie.get(F.Fam, F.Def.name(d), old)), Defs.check(rest, old)))

def fam.ok(-a: Maybe<&2, F.Fam>, b: Maybe<&2, F.Fam>, h: {F.Fam.le(a, b) == True{} : Bool}) -> {S.Fam.ok(a, b) == True{} : Bool}:
  match b:
    case None{}:
      {==}
    case Some{_}:
      h

def check.sound(ds: List<&2, Bk.Def>, +tab: Nm.Trie<F.Fam>, +h: {Defs.check(ds, tab) == True{} : Bool}) -> {S.Defs.sound(ds, tab) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(Bool, S.Fam.ok(F.Def.fam(d, tab), Nm.Trie.get(F.Fam, F.Def.name(d), tab)), True{}, fam.ok(F.Def.fam(d, tab), Nm.Trie.get(F.Fam, F.Def.name(d), tab), K.and.l(F.Fam.le(F.Def.fam(d, tab), Nm.Trie.get(F.Fam, F.Def.name(d), tab)), Defs.check(rest, tab), h))) :
        {Bool.and(_, S.Defs.sound(rest, tab)) == True{} : Bool}
      check.sound(rest, tab, K.and.r(F.Fam.le(F.Def.fam(d, tab), Nm.Trie.get(F.Fam, F.Def.name(d), tab)), Defs.check(rest, tab), h))

# the empty table says nothing
def sound.empty(ds: List<&2, Bk.Def>) -> {S.Defs.sound(ds, Nm.Trie.empty{}) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      sound.empty(rest)

def go(m: Nat, +ds: List<&2, Bk.Def>, +old: Nm.Trie<F.Fam>, r: F.Round, +er: {Round.ok(r) == Defs.check(ds, old) : Bool}) -> {S.Defs.sound(ds, F.Rounds.go(m, ds, old, r)) == True{} : Bool}:
  match m r:
    case 0n F.Round{_, True{}}:
      check.sound(ds, old, Equal.sym(Bool, True{}, Defs.check(ds, old), er))
    case 1n+_ F.Round{_, True{}}:
      check.sound(ds, old, Equal.sym(Bool, True{}, Defs.check(ds, old), er))
    case 0n F.Round{_, False{}}:
      sound.empty(ds)
    case 1n+k F.Round{+tab, False{}}:
      go(k, ds, tab, F.Defs.round(ds, tab, F.Round.empty()), round.ok(ds, tab, Nm.Trie.empty{}, True{}))

# FACT: the table of the types of ds says of each def of ds no less than its body
def types.sound(+ds: List<&2, Bk.Def>) -> {S.Defs.sound(ds, F.Types.of(ds)) == True{} : Bool}:
  go(F.Types.rounds(), ds, F.Defs.start(ds, Nm.Trie.empty{}), F.Defs.round(ds, F.Defs.start(ds, Nm.Trie.empty{}), F.Round.empty()), round.ok(ds, F.Defs.start(ds, Nm.Trie.empty{}), Nm.Trie.empty{}, True{}))

# The tables of a talk, changed at many keys
# ==========================================
#
# Once: a key has one row. So what a key has after rows are taken out by what they say is known from what it had.

import Base
import ../../role.bend as Ro
import ../../link.bend as L
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ./inv.bend as I
import ./tables.bend as Tb

def None.at(~A: Data, t: Ro.Table(A), k: U32) -> Data:
  {Ro.Table.get(~A, t, k) == None{} : Maybe<&2, A>}

def Once(~A: Data, t: Ro.Table(A)) -> Data:
  match t:
    case Nil{}:
      Unit
    case Con{Ro.Row{+k, _}, +r}:
      K.P2(None.at(~A, r, k), Once(~A, r))

def pick.none(-A: Data, c: Bool, -m: Maybe<&2, A>, h: {m == None{} : Maybe<&2, A>}) -> {Tb.pick(A, c, None{}, m) == None{} : Maybe<&2, A>}:
  match c:
    case True{}:
      {==}
    case False{}:
      h

def none.del(~A: Data, +t: Ro.Table(A), +j: U32, +k: U32, h: None.at(~A, t, k)) -> None.at(~A, Ro.Table.del(~A, t, j), k):
  Equal.trans(Maybe<&2, A>, Ro.Table.get(~A, Ro.Table.del(~A, t, j), k), Tb.pick(A, U32.is_eq(j, k), None{}, Ro.Table.get(~A, t, k)), None{}, Tb.table.del(~A, t, j, k), pick.none(A, U32.is_eq(j, k), Ro.Table.get(~A, t, k), h))

def none.same(~A: Data, +t: Ro.Table(A), +k: U32) -> None.at(~A, Ro.Table.del(~A, t, k), k):
  %Equal.sym(Maybe<&2, A>, Ro.Table.get(~A, Ro.Table.del(~A, t, k), k), Tb.pick(A, U32.is_eq(k, k), None{}, Ro.Table.get(~A, t, k)), Tb.table.del(~A, t, k, k)) : {_ == None{} : Maybe<&2, A>}
  %Equal.sym(Bool, U32.is_eq(k, k), True{}, Q.eq.same(k)) : {Tb.pick(A, _, None{}, Ro.Table.get(~A, t, k)) == None{} : Maybe<&2, A>}
  {==}

def once.if(~A: Data, c: Bool, +k: U32, -x: A, +r: Ro.Table(A), no: None.at(~A, r, k), h: Once(~A, r)) -> Once(~A, Ro.Row.unless(A, c, Ro.Row{k, x}, r)):
  match c:
    case True{}:
      h
    case False{}:
      Tuple{no, h}

def once.del(~A: Data, t: Ro.Table(A), +k: U32, h: Once(~A, t)) -> Once(~A, Ro.Table.del(~A, t, k)):
  match t h:
    case Nil{} _:
      Unit{}
    case Con{Ro.Row{+i, +x}, +r} Tuple{no, h}:
      once.if(~A, U32.is_eq(i, k), i, x, Ro.Table.del(~A, r, k), none.del(~A, r, k, i, no), once.del(~A, r, k, h))

def once.put(~A: Data, +t: Ro.Table(A), +k: U32, -x: A, h: Once(~A, t)) -> Once(~A, Ro.Table.put(~A, t, k, x)):
  Tuple{none.same(~A, t, k), once.del(~A, t, k, h)}

# Cells and keys that are given up
# --------------------------------

def pick.or(-A: Data, a: Bool, b: Bool, -m: Maybe<&2, A>) -> {Tb.pick(A, a, None{}, Tb.pick(A, b, None{}, m)) == Tb.pick(A, a || b, None{}, m) : Maybe<&2, A>}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def table.cut(~A: Data, ks: L.Us(), +t: Ro.Table(A), +j: U32) -> {Ro.Table.get(~A, Ro.Table.cut(~A, ks, t), j) == Tb.pick(A, I.has(ks, j), None{}, Ro.Table.get(~A, t, j)) : Maybe<&2, A>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      %pick.or(A, U32.is_eq(k, j), I.has(r, j), Ro.Table.get(~A, t, j)) : {Ro.Table.get(~A, Ro.Table.del(~A, Ro.Table.cut(~A, r, t), k), j) == _ : Maybe<&2, A>}
      %table.cut(~A, r, t, j) : {Ro.Table.get(~A, Ro.Table.del(~A, Ro.Table.cut(~A, r, t), k), j) == Tb.pick(A, U32.is_eq(k, j), None{}, _) : Maybe<&2, A>}
      Tb.table.del(~A, Ro.Table.cut(~A, r, t), k, j)

def once.cut(~A: Data, ks: L.Us(), +t: Ro.Table(A), h: Once(~A, t)) -> Once(~A, Ro.Table.cut(~A, ks, t)):
  match ks:
    case Nil{}:
      h
    case Con{+k, +r}:
      once.del(~A, Ro.Table.cut(~A, r, t), k, once.cut(~A, r, t, h))

# The names of the open offers
# ----------------------------

def names.if(c: Bool, -x: Ro.Open, m: Maybe<&2, Ro.Open>) -> {c || Maybe.is_some(&2, Ro.Open, m) == Maybe.is_some(&2, Ro.Open, Tb.pick(Ro.Open, c, Some{x}, m)) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def names(os: Ro.Table(Ro.Open), +j: U32) -> {I.has(Ro.Opens.names(os), j) == Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, os, j)) : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{Ro.Row{+k, +x}, +r}:
      %Equal.sym(Bool, I.has(Ro.Opens.names(r), j), Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, r, j)), names(r, j)) :
        {U32.is_eq(k, j) || _ == Maybe.is_some(&2, Ro.Open, Tb.pick(Ro.Open, U32.is_eq(k, j), Some{x}, Ro.Table.get(~Ro.Open, r, j))) : Bool}
      names.if(U32.is_eq(k, j), x, Ro.Table.get(~Ro.Open, r, j))

# The parts of a call that is over
# --------------------------------

# what is left of an open offer
def left(m: Maybe<&2, Ro.Open>, +t: U32) -> Maybe<&2, Ro.Open>:
  match m:
    case None{}:
      None{}
    case Some{+o}:
      Tb.pick(Ro.Open, Ro.Open.is_under(o, t), None{}, Some{o})

def left.none(-m: Maybe<&2, Ro.Open>, +t: U32, h: {m == None{} : Maybe<&2, Ro.Open>}) -> {left(m, t) == None{} : Maybe<&2, Ro.Open>}:
  %Equal.sym(Maybe<&2, Ro.Open>, m, None{}, h) : {left(_, t) == None{} : Maybe<&2, Ro.Open>}
  {==}

def Got(os: Ro.Table(Ro.Open), +j: U32) -> Maybe<&2, Ro.Open>:
  Ro.Table.get(~Ro.Open, os, j)

# c: whether the row is of j. u: whether it goes
def without.if(c: Bool, u: Bool, +k: U32, +o: Ro.Open, +r: Ro.Table(Ro.Open), +t: U32, +j: U32, ec: {U32.is_eq(k, j) == c : Bool}, eu: {Ro.Open.is_under(o, t) == u : Bool},
  no: None.at(~Ro.Open, r, k), +ih: {Got(Ro.Opens.without(r, t), j) == left(Got(r, j), t) : Maybe<&2, Ro.Open>}) ->
  {Got(Ro.Row.unless(Ro.Open, u, Ro.Row{k, o}, Ro.Opens.without(r, t)), j) == left(Tb.pick(Ro.Open, c, Some{o}, Got(r, j)), t) : Maybe<&2, Ro.Open>}:
  match c u:
    case True{} True{}:
      %Equal.sym(Bool, Ro.Open.is_under(o, t), True{}, eu) : {Got(Ro.Opens.without(r, t), j) == Tb.pick(Ro.Open, _, None{}, Some{o}) : Maybe<&2, Ro.Open>}
      Equal.trans(Maybe<&2, Ro.Open>, Got(Ro.Opens.without(r, t), j), left(Got(r, j), t), None{}, ih, left.none(Got(r, j), t, (%Q.eq.of(k, j, ec) : {Got(r, _) == None{} : Maybe<&2, Ro.Open>}; no)))
    case True{} False{}:
      %Equal.sym(Bool, Ro.Open.is_under(o, t), False{}, eu) : {Got(Con{Ro.Row{k, o}, Ro.Opens.without(r, t)}, j) == Tb.pick(Ro.Open, _, None{}, Some{o}) : Maybe<&2, Ro.Open>}
      %Equal.sym(Bool, U32.is_eq(k, j), True{}, ec) : {Tb.pick(Ro.Open, _, Some{o}, Got(Ro.Opens.without(r, t), j)) == Some{o} : Maybe<&2, Ro.Open>}
      {==}
    case False{} True{}:
      ih
    case False{} False{}:
      %Equal.sym(Bool, U32.is_eq(k, j), False{}, ec) : {Tb.pick(Ro.Open, _, Some{o}, Got(Ro.Opens.without(r, t), j)) == left(Got(r, j), t) : Maybe<&2, Ro.Open>}
      ih

def without(os: Ro.Table(Ro.Open), +t: U32, +j: U32, h: Once(~Ro.Open, os)) -> {Got(Ro.Opens.without(os, t), j) == left(Got(os, j), t) : Maybe<&2, Ro.Open>}:
  match os h:
    case Nil{} _:
      {==}
    case Con{Ro.Row{+k, +o}, +r} Tuple{no, h}:
      without.if(U32.is_eq(k, j), Ro.Open.is_under(o, t), k, o, r, t, j, {==}, {==}, no, without(r, t, j, h))

def none.without(+r: Ro.Table(Ro.Open), +t: U32, +k: U32, h: Once(~Ro.Open, r), no: None.at(~Ro.Open, r, k)) -> None.at(~Ro.Open, Ro.Opens.without(r, t), k):
  Equal.trans(Maybe<&2, Ro.Open>, Got(Ro.Opens.without(r, t), k), left(Got(r, k), t), None{}, without(r, t, k, h), left.none(Got(r, k), t, no))

def once.without(os: Ro.Table(Ro.Open), +t: U32, h: Once(~Ro.Open, os)) -> Once(~Ro.Open, Ro.Opens.without(os, t)):
  match os h:
    case Nil{} _:
      Unit{}
    case Con{Ro.Row{+k, +o}, +r} Tuple{no, +h}:
      once.if(~Ro.Open, Ro.Open.is_under(o, t), k, o, Ro.Opens.without(r, t), none.without(r, t, k, h, no), once.without(r, t, h))

# A use with real types, so that our solver checks the templates above
def real(+os: Ro.Table(Ro.Open), +ks: L.Us(), +k: U32, +x: Ro.Open, +j: U32, +h: Once(~Ro.Open, os)) ->
  K.P2(Once(~Ro.Open, Ro.Table.put(~Ro.Open, Ro.Table.cut(~Ro.Open, ks, os), k, x)), {Got(Ro.Table.cut(~Ro.Open, ks, os), j) == Tb.pick(Ro.Open, I.has(ks, j), None{}, Got(os, j)) : Maybe<&2, Ro.Open>}):
  Tuple{once.put(~Ro.Open, Ro.Table.cut(~Ro.Open, ks, os), k, x, once.cut(~Ro.Open, ks, os, h)), table.cut(~Ro.Open, ks, os, j)}

# Facts: the book that the solver gets has all that main uses
# ==========================================================
#
# When the walk from main comes to its end, each def that it put down is the first of its name in the
# book, and all names of its type and body are names of defs that it put down. So main runs in the
# solver's book as it does in the book of the source.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Build/proofs/kit.bend as K
import ../impl.bend as F
import ./used_names.bend as N
import ./used_run.bend as R

# The map of a book
# -----------------

def first(m: Maybe<&2, Bk.Def>) -> Maybe<Bk.Def>:
  match m:
    case Some{d}:
      Some{d}
    case None{}:
      None{}

def get.if(b: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +T0: Bk.Term, +v: Bk.Term, +o: Bool, +rest: List<&2, Bk.Def>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {first(Nm.Trie.get(Bk.Def, k, F.Defs.of(rest))) == El.Book.get(rest, k) : Maybe<Bk.Def>}, q: @x: {Sd.Name.is_eq(j, k) == True{} : Bool} -> {j == k : List<&2, Word(8n)>}) ->
  {first(Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, Some{Bk.Def{j, T0, v, o}}, F.Defs.of(rest)))) == El.Book.get.if(b, Bk.Def{j, T0, v, o}, El.Book.get(rest, k)) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      %q(e) : {first(Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, j, Some{Bk.Def{j, T0, v, o}}, F.Defs.of(rest)))) == Some{Bk.Def{j, T0, v, o}} : Maybe<Bk.Def>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Nm.Trie.set(Bk.Def, j, Some{Bk.Def{j, T0, v, o}}, F.Defs.of(rest))), Some{Bk.Def{j, T0, v, o}}, Np.get.same(Bk.Def, j, Some{Bk.Def{j, T0, v, o}}, F.Defs.of(rest))) : {first(_) == Some{Bk.Def{j, T0, v, o}} : Maybe<Bk.Def>}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, Some{Bk.Def{j, T0, v, o}}, F.Defs.of(rest))), Nm.Trie.get(Bk.Def, k, F.Defs.of(rest)), Np.get.other(Bk.Def, k, j, Some{Bk.Def{j, T0, v, o}}, F.Defs.of(rest), Np.name.sym(j, k, e))) : {first(_) == El.Book.get(rest, k) : Maybe<Bk.Def>}
      i

# FACT: the map of a book gives the first def of each name
def gets(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {first(Nm.Trie.get(Bk.Def, k, F.Defs.of(ds))) == El.Book.get(ds, k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +T0, +v, +o}, +rest}:
      get.if(Sd.Name.is_eq(j, k), k, j, T0, v, o, rest, {==}, gets(rest, k), x => Np.name.eq(j, k, x))

def Named(m: Maybe<Bk.Def>, +k: List<&2, Word(8n)>) -> Data:
  match m:
    case Some{d}:
      {F.Def.name(d) == k : List<&2, Word(8n)>}
    case None{}:
      Unit

def named.if(b: Bool, -k: List<&2, Word(8n)>, -j: List<&2, Word(8n)>, -T0: Bk.Term, -v: Bk.Term, -o: Bool, -m: Maybe<Bk.Def>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: Named(m, k), q: @x: {Sd.Name.is_eq(j, k) == True{} : Bool} -> {j == k : List<&2, Word(8n)>}) -> Named(El.Book.get.if(b, Bk.Def{j, T0, v, o}, m), k):
  match b:
    case True{}:
      q(e)
    case False{}:
      i

def named(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Named(El.Book.get(ds, k), k):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+j, +T0, +v, +o}, +rest}:
      named.if(Sd.Name.is_eq(j, k), k, j, T0, v, o, El.Book.get(rest, k), {==}, named(rest, k), x => Np.name.eq(j, k, x))

# the map ds gives d for k
def Gives(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def) -> Data:
  {Nm.Trie.get(Bk.Def, k, F.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}

def gives.book(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, h: Gives(ds, k, d)) -> {El.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}:
  %gets(ds, k) : {_ == Some{d} : Maybe<Bk.Def>}
  %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, F.Defs.of(ds)), Some{d}, h) : {first(_) == Some{d} : Maybe<Bk.Def>}
  {==}

def gives.name(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, h: Gives(ds, k, d)) -> {F.Def.name(d) == k : List<&2, Word(8n)>}:
  %gives.book(ds, k, d, h) : Named(_, k)
  named(ds, k)

# The names that the walk went into
# ---------------------------------

def sets(L: List<&2, List<&2, Word(8n)>>) -> Nm.Trie<Unit>:
  match L:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{k, rest}:
      Nm.Trie.set(Unit, k, Some{Unit{}}, sets(rest))

def seen.if(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, sets(rest))) == N.has(rest, k) : Bool}, q: @x: {Sd.Name.is_eq(j, k) == True{} : Bool} -> {j == k : List<&2, Word(8n)>}) ->
  {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, j, Some{Unit{}}, sets(rest)))) == Bool.or(b, N.has(rest, k)) : Bool}:
  match b:
    case True{}:
      %q(e) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Nm.Trie.set(Unit, j, Some{Unit{}}, sets(rest)))) == True{} : Bool}
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, j, Some{Unit{}}, sets(rest))), Some{Unit{}}, Np.get.same(Unit, j, Some{Unit{}}, sets(rest))) : {Maybe.is_some(&2, Unit, _) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, j, Some{Unit{}}, sets(rest))), Nm.Trie.get(Unit, k, sets(rest)), Np.get.other(Unit, k, j, Some{Unit{}}, sets(rest), Np.name.sym(j, k, e))) : {Maybe.is_some(&2, Unit, _) == N.has(rest, k) : Bool}
      i

def seen(L: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, sets(L))) == N.has(L, k) : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      seen.if(Sd.Name.is_eq(j, k), j, k, rest, {==}, seen(rest, k), x => Np.name.eq(j, k, x))

# States of the walk
# ------------------

def Walk.sees(w: F.Walk) -> Nm.Trie<Unit>:
  match w:
    case F.Walk{s, _, _, _}:
      s

def Walk.out(w: F.Walk) -> List<&2, Bk.Def>:
  match w:
    case F.Walk{_, o, _, _}:
      o

def Walk.more(w: F.Walk) -> List<&2, List<&2, Word(8n)>>:
  match w:
    case F.Walk{_, _, m, _}:
      m

def Walk.ok(w: F.Walk) -> Bool:
  match w:
    case F.Walk{_, _, _, b}:
      b

def names(ds: List<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{F.Def.name(d), names(rest)}

# d is the def of its name; the names that run are in L, and the others in L or M
def Entry(+ds: List<&2, Bk.Def>, +d: Bk.Def, +L: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>) -> Data:
  K.P2(Gives(ds, F.Def.name(d), d), K.P2({N.sub(F.Def.runs(d), L) == True{} : Bool}, {N.sub(F.Def.rest(d, Nil{}), N.app(L, M)) == True{} : Bool}))

def Entries(o: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +L: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>) -> Data:
  match o:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      K.P2(Entry(ds, d, L, M), Entries(rest, ds, L, M))

def entries.up(o: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +L: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>, +L2: List<&2, List<&2, Word(8n)>>, +M2: List<&2, List<&2, Word(8n)>>, h: Entries(o, ds, L, M), +g: {N.sub(L, L2) == True{} : Bool}, +i: {N.sub(N.app(L, M), N.app(L2, M2)) == True{} : Bool}) -> Entries(o, ds, L2, M2):
  match o:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      ((a, (b, c)), more) = h
      Tuple{Tuple{a, Tuple{N.sub.trans(F.Def.runs(d), L, L2, b, g), N.sub.trans(F.Def.rest(d, Nil{}), N.app(L, M), N.app(L2, M2), c, i)}}, entries.up(rest, ds, L, M, L2, M2, more, g, i)}

# L: the names that the walk w went into. P: those that it did not leave yet; Q: the names that the
# round has to go into
type Inv<-ds: List<&2, Bk.Def>, -w: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, -L: List<&2, List<&2, Word(8n)>>> is Data:
  Inv{
    sv: {Walk.sees(w) == sets(L) : Nm.Trie<Unit>},
    lo: {N.sub(L, N.app(names(Walk.out(w)), P)) == True{} : Bool},
    es: Entries(Walk.out(w), ds, L, N.app(Walk.more(w), Q))}

# from w to z, through the names ks
type Went<-ds: List<&2, Bk.Def>, -w: F.Walk, -z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, -L: List<&2, List<&2, Word(8n)>>, -ks: List<&2, List<&2, Word(8n)>>> is Data:
  Went{L2: List<&2, List<&2, Word(8n)>>, i: Inv<ds, z, P, Q, L2>, up: {N.sub(L, L2) == True{} : Bool}, all: {N.sub(ks, L2) == True{} : Bool}, more: {N.sub(Walk.more(w), Walk.more(z)) == True{} : Bool}}

def Went.names(-ds: List<&2, Bk.Def>, -w: F.Walk, -z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, -L: List<&2, List<&2, Word(8n)>>, -ks: List<&2, List<&2, Word(8n)>>, g: Went<ds, w, z, P, Q, L, ks>) -> List<&2, List<&2, Word(8n)>>:
  match g:
    case Went{L2, _, _, _, _}:
      L2

def Went.inv(-ds: List<&2, Bk.Def>, -w: F.Walk, -z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, -L: List<&2, List<&2, Word(8n)>>, -ks: List<&2, List<&2, Word(8n)>>, g: Went<ds, w, z, P, Q, L, ks>) -> Inv<ds, z, P, Q, Went.names(ds, w, z, P, Q, L, ks, g)>:
  match g:
    case Went{_, i, _, _, _}:
      i

# A walk that is right at the end was right before
# ------------------------------------------------

def leave.ok(l: F.Look, w: F.Walk) -> {Walk.ok(F.Walk.leave(l, w)) == Walk.ok(w) : Bool}:
  match l w:
    case F.Look.new{d} F.Walk{_, _, _, _}:
      {==}
    case F.Look.old{} _:
      {==}
    case F.Look.none{} _:
      {==}

def fail.no(w: F.Walk) -> {Walk.ok(F.Walk.fail(w)) == False{} : Bool}:
  match w:
    case F.Walk{_, _, _, _}:
      {==}

def failed(-X: Type, +w: F.Walk, h: {Walk.ok(F.Walk.fail(w)) == True{} : Bool}) -> X:
  Np.ft(X, (%fail.no(w) : {_ == True{} : Bool}; h))

def enter.ok.new(-d: Bk.Def, -k: List<&2, Word(8n)>, w: F.Walk, h: {Walk.ok(F.Walk.enter(F.Look.new{d}, k, w)) == True{} : Bool}) -> {Walk.ok(w) == True{} : Bool}:
  match w:
    case F.Walk{_, _, _, _}:
      h

def enter.ok(l: F.Look, -k: List<&2, Word(8n)>, +w: F.Walk, h: {Walk.ok(F.Walk.enter(l, k, w)) == True{} : Bool}) -> {Walk.ok(w) == True{} : Bool}:
  match l:
    case F.Look.new{d}:
      enter.ok.new(d, k, w, h)
    case F.Look.old{}:
      h
    case F.Look.none{}:
      failed({Walk.ok(w) == True{} : Bool}, w, h)

def back(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +w: F.Walk, +h: {Walk.ok(F.Walk.go(n, ks, t, w)) == True{} : Bool}) -> {Walk.ok(w) == True{} : Bool}:
  match n ks:
    case 0n Nil{}:
      h
    case 1n++p Nil{}:
      h
    case 0n Con{_, _}:
      failed({Walk.ok(w) == True{} : Bool}, w, h)
    case 1n++p Con{+k, +rest}:
      +l = F.Walk.look(w, k, t)
      +x = F.Walk.go(p, F.Look.names(l), t, F.Walk.enter(l, k, w))
      enter.ok(l, k, w, back(p, F.Look.names(l), t, F.Walk.enter(l, k, w), (%leave.ok(l, x) : {_ == True{} : Bool}; back(1n+p, rest, t, F.Walk.leave(l, x), h))))

# A step into a name
# ------------------

def Look.open(l: F.Look, k: List<&2, Word(8n)>, P: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match l:
    case F.Look.new{_}:
      Con{k, P}
    case _:
      P

# more names in M are more in L and M
def app.up(+L: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>, +M2: List<&2, List<&2, Word(8n)>>, h: {N.sub(M, M2) == True{} : Bool}) -> {N.sub(N.app(L, M), N.app(L, M2)) == True{} : Bool}:
  N.app.sub(L, M, N.app(L, M2), N.app.l(L, M2), N.sub.trans(M, M2, N.app(L, M2), h, N.app.r(L, M2)))

def app.left(+L: List<&2, List<&2, Word(8n)>>, +L2: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>, h: {N.sub(L, L2) == True{} : Bool}) -> {N.sub(N.app(L, M), N.app(L2, M)) == True{} : Bool}:
  N.app.sub(L, M, N.app(L2, M), N.sub.trans(L, L2, N.app(L2, M), h, N.app.l(L2, M)), N.app.r(L2, M))

# the names of the type and of the parts that do not run are added
def rest.more(d: Bk.Def, +more: List<&2, List<&2, Word(8n)>>) -> {N.sub(more, F.Def.rest(d, more)) == True{} : Bool}:
  match d:
    case Bk.Def{+k, +T0, +v, +o}:
      +ks = F.Term.names(v, F.Part.rest{}, more)
      N.tail(v, F.Part.rest{}, more, F.Term.names(T0, F.Part.all{}, ks), N.tail(T0, F.Part.all{}, ks, F.Term.names(T0, F.Part.all{}, ks), N.sub.refl(F.Term.names(T0, F.Part.all{}, ks))))

def rest.own(d: Bk.Def, +more: List<&2, List<&2, Word(8n)>>) -> {N.sub(F.Def.rest(d, Nil{}), F.Def.rest(d, more)) == True{} : Bool}:
  match d:
    case Bk.Def{+k, +T0, +v, +o}:
      +ks = F.Term.names(v, F.Part.rest{}, more)
      +Z = F.Term.names(T0, F.Part.all{}, ks)
      +a = {N.sub.refl(Z) : {N.sub(Z, Z) == True{} : Bool}}
      N.swap(T0, F.Part.all{}, ks, F.Term.names(v, F.Part.rest{}, Nil{}), Z, a, N.swap(v, F.Part.rest{}, more, Nil{}, Z, N.tail(T0, F.Part.all{}, ks, Z, a), {==}))

def entered.new(+ds: List<&2, Bk.Def>, +d: Bk.Def, +k: List<&2, Word(8n)>, w: F.Walk, +P: List<&2, List<&2, Word(8n)>>, +Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, i: Inv<ds, w, P, Q, L>) -> Inv<ds, F.Walk.enter(F.Look.new{d}, k, w), Con{k, P}, Q, Con{k, L}>:
  match w i:
    case F.Walk{+s, +o, +m, +b} Inv{sv, lo, es}:
      +O = names(o)
      Inv{
        (%sv : {Nm.Trie.set(Unit, k, Some{Unit{}}, s) == Nm.Trie.set(Unit, k, Some{Unit{}}, _) : Nm.Trie<Unit>}; {==}),
        N.both(N.has(N.app(O, Con{k, P}), k), N.sub(L, N.app(O, Con{k, P})),
          N.sub.at(Con{k, P}, N.app(O, Con{k, P}), k, N.app.r(O, Con{k, P}), N.has.head(k, P)),
          N.sub.trans(L, N.app(O, P), N.app(O, Con{k, P}), lo, app.up(O, P, Con{k, P}, N.sub.con(P, P, k, N.sub.refl(P))))),
        entries.up(o, ds, L, N.app(m, Q), Con{k, L}, N.app(F.Def.rest(d, m), Q), es, N.sub.con(L, L, k, N.sub.refl(L)),
          N.sub.con(N.app(L, N.app(m, Q)), N.app(L, N.app(F.Def.rest(d, m), Q)), k, app.up(L, N.app(m, Q), N.app(F.Def.rest(d, m), Q), app.left(m, F.Def.rest(d, m), Q, rest.more(d, m)))))}

def entered.fail(-ds: List<&2, Bk.Def>, w: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, -L: List<&2, List<&2, Word(8n)>>, i: Inv<ds, w, P, Q, L>) -> Inv<ds, F.Walk.fail(w), P, Q, L>:
  match w i:
    case F.Walk{s, o, m, b} Inv{sv, lo, es}:
      Inv{sv, lo, es}

def entered(l: F.Look, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +w: F.Walk, +P: List<&2, List<&2, Word(8n)>>, +Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, i: Inv<ds, w, P, Q, L>) -> Inv<ds, F.Walk.enter(l, k, w), Look.open(l, k, P), Q, Look.open(l, k, L)>:
  match l:
    case F.Look.new{+d}:
      entered.new(ds, d, k, w, P, Q, L, i)
    case F.Look.old{}:
      i
    case F.Look.none{}:
      entered.fail(ds, w, P, Q, L, i)

# what a look says
def Looked(l: F.Look, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +w: F.Walk) -> Data:
  match l:
    case F.Look.new{+d}:
      Gives(ds, k, d)
    case F.Look.old{}:
      {F.Walk.seen(w, k) == True{} : Bool}
    case F.Look.none{}:
      Unit

def looked.of(m: Maybe<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +w: F.Walk, e: {Nm.Trie.get(Bk.Def, k, F.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}) -> Looked(F.Look.of(m), ds, k, w):
  match m:
    case Some{+d}:
      e
    case None{}:
      Unit{}

def looked.if(b: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +w: F.Walk, e: {F.Walk.seen(w, k) == b : Bool}) -> Looked(F.Look.if(b, k, F.Defs.of(ds)), ds, k, w):
  match b:
    case True{}:
      e
    case False{}:
      looked.of(Nm.Trie.get(Bk.Def, k, F.Defs.of(ds)), ds, k, w, {==})

def seen.in(w: F.Walk, -ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, i: Inv<ds, w, P, Q, L>, h: {F.Walk.seen(w, k) == True{} : Bool}) -> {N.has(L, k) == True{} : Bool}:
  match w i:
    case F.Walk{+s, +o, +m, +b} Inv{sv, lo, es}:
      %seen(L, k) : {_ == True{} : Bool}
      %sv : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, _)) == True{} : Bool}
      h

def sub.one(+k: List<&2, Word(8n)>, +L: List<&2, List<&2, Word(8n)>>, h: {N.has(L, k) == True{} : Bool}) -> {N.sub(Con{k, Nil{}}, L) == True{} : Bool}:
  N.both(N.has(L, k), True{}, h, {==})

def left.new(+ds: List<&2, Bk.Def>, +d: Bk.Def, +k: List<&2, Word(8n)>, w: F.Walk, z: F.Walk, +P: List<&2, List<&2, Word(8n)>>, +Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, +a: Gives(ds, k, d), g: Went<ds, F.Walk.enter(F.Look.new{d}, k, w), z, Con{k, P}, Q, Con{k, L}, F.Def.runs(d)>) ->
  Went<ds, w, F.Walk.leave(F.Look.new{d}, z), P, Q, L, Con{k, Nil{}}>:
  match w z g:
    case F.Walk{+s, +o, +m, +b} F.Walk{+s2, +o2, +m2, +b2} Went{+L2, Inv{sv, lo, es}, +up, all, +more}:
      +O = names(o2)
      +x = {N.sub.trans(m, F.Def.rest(d, m), m2, rest.more(d, m), more) : {N.sub(m, m2) == True{} : Bool}}
      Went{L2,
        Inv{sv,
          (%Equal.sym(List<&2, Word(8n)>, F.Def.name(d), k, gives.name(ds, k, d, a)) : {N.sub(L2, Con{_, N.app(O, P)}) == True{} : Bool};
            N.sub.trans(L2, N.app(O, Con{k, P}), Con{k, N.app(O, P)}, lo,
              N.app.sub(O, Con{k, P}, Con{k, N.app(O, P)}, N.sub.con(O, N.app(O, P), k, N.app.l(O, P)), N.sub.two(k, P, N.app(O, P), N.app.r(O, P))))),
          Tuple{Tuple{(%Equal.sym(List<&2, Word(8n)>, F.Def.name(d), k, gives.name(ds, k, d, a)) : Gives(ds, _, d); a),
            Tuple{all, N.sub.trans(F.Def.rest(d, Nil{}), F.Def.rest(d, m), N.app(L2, N.app(m2, Q)), rest.own(d, m),
              N.sub.trans(F.Def.rest(d, m), m2, N.app(L2, N.app(m2, Q)), more, N.sub.trans(m2, N.app(m2, Q), N.app(L2, N.app(m2, Q)), N.app.l(m2, Q), N.app.r(L2, N.app(m2, Q)))))}}, es}},
        Np.and.r(N.has(L2, k), N.sub(L, L2), up),
        sub.one(k, L2, Np.and.l(N.has(L2, k), N.sub(L, L2), up)),
        x}

def left.old(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -w: F.Walk, -z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, h: {N.has(L, k) == True{} : Bool}, g: Went<ds, w, z, P, Q, L, Nil{}>) -> Went<ds, w, z, P, Q, L, Con{k, Nil{}}>:
  match g:
    case Went{+L2, i, +up, all, more}:
      Went{L2, i, up, sub.one(k, L2, N.sub.at(L, L2, k, up, h)), more}

def left(l: F.Look, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +w: F.Walk, +z: F.Walk, +P: List<&2, List<&2, Word(8n)>>, +Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, a: Looked(l, ds, k, w), i: Inv<ds, w, P, Q, L>, f: {Walk.ok(F.Walk.enter(l, k, w)) == True{} : Bool},
  g: Went<ds, F.Walk.enter(l, k, w), z, Look.open(l, k, P), Q, Look.open(l, k, L), F.Look.names(l)>) -> Went<ds, w, F.Walk.leave(l, z), P, Q, L, Con{k, Nil{}}>:
  match l:
    case F.Look.new{+d}:
      left.new(ds, d, k, w, z, P, Q, L, a, g)
    case F.Look.old{}:
      left.old(ds, k, w, z, P, Q, L, seen.in(w, ds, k, P, Q, L, i, a), g)
    case F.Look.none{}:
      failed(Went<ds, w, z, P, Q, L, Con{k, Nil{}}>, w, f)

# a step, and then the other names
def went.two(-ds: List<&2, Bk.Def>, +w: F.Walk, +y: F.Walk, +z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, +L2: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, up: {N.sub(L, L2) == True{} : Bool}, hk: {N.has(L2, k) == True{} : Bool}, more: {N.sub(Walk.more(w), Walk.more(y)) == True{} : Bool}, j: Went<ds, y, z, P, Q, L2, rest>) -> Went<ds, w, z, P, Q, L, Con{k, rest}>:
  match j:
    case Went{+L3, i, +up3, all3, more3}:
      Went{L3, i, N.sub.trans(L, L2, L3, up, up3), N.both(N.has(L3, k), N.sub(rest, L3), N.sub.at(L2, L3, k, up3, hk), all3), N.sub.trans(Walk.more(w), Walk.more(y), Walk.more(z), more, more3)}

def went.then(-ds: List<&2, Bk.Def>, +w: F.Walk, +y: F.Walk, +z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, g: Went<ds, w, y, P, Q, L, Con{k, Nil{}}>) ->
  @j: Went<ds, y, z, P, Q, Went.names(ds, w, y, P, Q, L, Con{k, Nil{}}, g), rest> -> Went<ds, w, z, P, Q, L, Con{k, rest}>:
  match g:
    case Went{+L2, i, up, +all, more}:
      j => went.two(ds, w, y, z, P, Q, L, L2, k, rest, up, Np.and.l(N.has(L2, k), True{}, all), more, j)

# FACT: a walk that is right went into each of its names
def go(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +w: F.Walk, +P: List<&2, List<&2, Word(8n)>>, +Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, +i: Inv<ds, w, P, Q, L>, +h: {Walk.ok(F.Walk.go(n, ks, F.Defs.of(ds), w)) == True{} : Bool}) -> Went<ds, w, F.Walk.go(n, ks, F.Defs.of(ds), w), P, Q, L, ks>:
  match n ks:
    case 0n Nil{}:
      Went{L, i, N.sub.refl(L), {==}, N.sub.refl(Walk.more(w))}
    case 1n++p Nil{}:
      Went{L, i, N.sub.refl(L), {==}, N.sub.refl(Walk.more(w))}
    case 0n Con{+k, +rest}:
      failed(Went<ds, w, F.Walk.fail(w), P, Q, L, Con{k, rest}>, w, h)
    case 1n++p Con{+k, +rest}:
      +t = F.Defs.of(ds)
      +l = F.Walk.look(w, k, t)
      +e = F.Walk.enter(l, k, w)
      +x = F.Walk.go(p, F.Look.names(l), t, e)
      +y = F.Walk.leave(l, x)
      +hx = {(%leave.ok(l, x) : {_ == True{} : Bool}; back(1n+p, rest, t, y, h)) : {Walk.ok(x) == True{} : Bool}}
      +g = {left(l, ds, k, w, x, P, Q, L, looked.if(F.Walk.seen(w, k), ds, k, w, {==}), i, back(p, F.Look.names(l), t, e, hx),
        go(p, F.Look.names(l), ds, e, Look.open(l, k, P), Q, Look.open(l, k, L), entered(l, ds, k, w, P, Q, L, i), hx)) : Went<ds, w, y, P, Q, L, Con{k, Nil{}}>}
      went.then(ds, w, y, F.Walk.go(1n+p, rest, t, y), P, Q, L, k, rest, g, 
        go(1n+p, rest, ds, y, P, Q, Went.names(ds, w, y, P, Q, L, Con{k, Nil{}}, g), Went.inv(ds, w, y, P, Q, L, Con{k, Nil{}}, g), h))

# Rounds
# ------

def rounds.back(m: Nat, +n: Nat, +t: Nm.Trie<Bk.Def>, w: F.Walk, +h: {Walk.ok(F.Walk.rounds(m, n, t, w)) == True{} : Bool}) -> {Walk.ok(w) == True{} : Bool}:
  match m w:
    case 0n F.Walk{+s, +o, Nil{}, +b}:
      h
    case 1n++l F.Walk{+s, +o, Nil{}, +b}:
      h
    case 0n F.Walk{+s, +o, Con{+k, +ks}, +b}:
      Np.ft({b == True{} : Bool}, h)
    case 1n++l F.Walk{+s, +o, Con{+k, +ks}, +b}:
      back(n, Con{k, ks}, t, F.Walk{s, o, Nil{}, b}, rounds.back(l, n, t, F.Walk.go(n, Con{k, ks}, t, F.Walk{s, o, Nil{}, b}), h))

type Ended<-ds: List<&2, Bk.Def>, -w: F.Walk, -z: F.Walk, -L: List<&2, List<&2, Word(8n)>>> is Data:
  Ended{L2: List<&2, List<&2, Word(8n)>>, i: Inv<ds, z, Nil{}, Nil{}, L2>, up: {N.sub(L, L2) == True{} : Bool}, all: {N.sub(Walk.more(w), L2) == True{} : Bool}, no: {Walk.more(z) == Nil{} : List<&2, List<&2, Word(8n)>>}}

def opening(+ds: List<&2, Bk.Def>, -s: Nm.Trie<Unit>, +o: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, -b: Bool, +L: List<&2, List<&2, Word(8n)>>, i: Inv<ds, F.Walk{s, o, ks, b}, Nil{}, Nil{}, L>) -> Inv<ds, F.Walk{s, o, Nil{}, b}, Nil{}, ks, L>:
  match i:
    case Inv{sv, lo, es}:
      Inv{sv, lo, entries.up(o, ds, L, N.app(ks, Nil{}), L, ks, es, N.sub.refl(L), app.up(L, N.app(ks, Nil{}), ks, N.app.sub(ks, Nil{}, ks, N.sub.refl(ks), {==})))}

def closing(+ds: List<&2, Bk.Def>, z: F.Walk, +ks: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, +h: {N.sub(ks, L) == True{} : Bool}, i: Inv<ds, z, Nil{}, ks, L>) -> Inv<ds, z, Nil{}, Nil{}, L>:
  match z i:
    case F.Walk{+s, +o, +m, +b} Inv{sv, lo, es}:
      Inv{sv, lo, entries.up(o, ds, L, N.app(m, ks), L, N.app(m, Nil{}), es, N.sub.refl(L),
        N.app.sub(L, N.app(m, ks), N.app(L, N.app(m, Nil{})), N.app.l(L, N.app(m, Nil{})),
          N.app.sub(m, ks, N.app(L, N.app(m, Nil{})), N.sub.trans(m, N.app(m, Nil{}), N.app(L, N.app(m, Nil{})), N.app.l(m, Nil{}), N.app.r(L, N.app(m, Nil{}))),
            N.sub.trans(ks, L, N.app(L, N.app(m, Nil{})), h, N.app.l(L, N.app(m, Nil{}))))))}

def Went.all(-ds: List<&2, Bk.Def>, -w: F.Walk, -z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, -L: List<&2, List<&2, Word(8n)>>, -ks: List<&2, List<&2, Word(8n)>>, g: Went<ds, w, z, P, Q, L, ks>) -> {N.sub(ks, Went.names(ds, w, z, P, Q, L, ks, g)) == True{} : Bool}:
  match g:
    case Went{_, _, _, all, _}:
      all

def Went.up(-ds: List<&2, Bk.Def>, -w: F.Walk, -z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, -L: List<&2, List<&2, Word(8n)>>, -ks: List<&2, List<&2, Word(8n)>>, g: Went<ds, w, z, P, Q, L, ks>) -> {N.sub(L, Went.names(ds, w, z, P, Q, L, ks, g)) == True{} : Bool}:
  match g:
    case Went{_, _, up, _, _}:
      up

def ended.then(-ds: List<&2, Bk.Def>, -w: F.Walk, -y: F.Walk, -z: F.Walk, +L: List<&2, List<&2, Word(8n)>>, +L1: List<&2, List<&2, Word(8n)>>, +up: {N.sub(L, L1) == True{} : Bool}, +all: {N.sub(Walk.more(w), L1) == True{} : Bool}, +ks: List<&2, List<&2, Word(8n)>>, +e: {Walk.more(w) == ks : List<&2, List<&2, Word(8n)>>}, j: Ended<ds, y, z, L1>) -> Ended<ds, w, z, L>:
  match j:
    case Ended{+L2, i, +up2, all2, no}:
      Ended{L2, i, N.sub.trans(L, L1, L2, up, up2),
        (%Equal.sym(List<&2, List<&2, Word(8n)>>, Walk.more(w), ks, e) : {N.sub(_, L2) == True{} : Bool}; N.sub.trans(ks, L1, L2, (%e : {N.sub(_, L1) == True{} : Bool}; all), up2)), no}

# FACT: rounds that are right leave no name
def rounds(m: Nat, +n: Nat, +ds: List<&2, Bk.Def>, w: F.Walk, +L: List<&2, List<&2, Word(8n)>>, +i: Inv<ds, w, Nil{}, Nil{}, L>, +h: {Walk.ok(F.Walk.rounds(m, n, F.Defs.of(ds), w)) == True{} : Bool}) -> Ended<ds, w, F.Walk.rounds(m, n, F.Defs.of(ds), w), L>:
  match m w:
    case 0n F.Walk{+s, +o, Nil{}, +b}:
      Ended{L, i, N.sub.refl(L), {==}, {==}}
    case 1n++l F.Walk{+s, +o, Nil{}, +b}:
      Ended{L, i, N.sub.refl(L), {==}, {==}}
    case 0n F.Walk{+s, +o, Con{+k, +ks}, +b}:
      Np.ft(Ended<ds, F.Walk{s, o, Con{k, ks}, b}, F.Walk{s, o, Con{k, ks}, False{}}, L>, h)
    case 1n++l F.Walk{+s, +o, Con{+k, +ks}, +b}:
      +t = F.Defs.of(ds)
      +K0 = {Con{k, ks} : List<&2, List<&2, Word(8n)>>}
      +w0 = {F.Walk{s, o, Nil{}, b} : F.Walk}
      +z = F.Walk.go(n, K0, t, w0)
      +g = {go(n, K0, ds, w0, Nil{}, K0, L, opening(ds, s, o, K0, b, L, i), rounds.back(l, n, t, z, h)) : Went<ds, w0, z, Nil{}, K0, L, K0>}
      +L1 = Went.names(ds, w0, z, Nil{}, K0, L, K0, g)
      ended.then(ds, F.Walk{s, o, Con{k, ks}, b}, z, F.Walk.rounds(l, n, t, z), L, L1, Went.up(ds, w0, z, Nil{}, K0, L, K0, g), Went.all(ds, w0, z, Nil{}, K0, L, K0, g), K0, {==},
        rounds(l, n, ds, z, L1, closing(ds, z, K0, L1, Went.all(ds, w0, z, Nil{}, K0, L, K0, g), Went.inv(ds, w0, z, Nil{}, K0, L, K0, g)), h))

# The defs that main uses
# -----------------------

# d is the def of its name, and all its names are in M
def Whole(+ds: List<&2, Bk.Def>, +d: Bk.Def, +M: List<&2, List<&2, Word(8n)>>) -> Data:
  K.P2(Gives(ds, F.Def.name(d), d), {R.defs(Some{d}, M) == True{} : Bool})

def Wholes(o: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +M: List<&2, List<&2, Word(8n)>>) -> Data:
  match o:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      K.P2(Whole(ds, d, M), Wholes(rest, ds, M))

def whole(d: Bk.Def, +M: List<&2, List<&2, Word(8n)>>, +h: {N.sub(F.Def.runs(d), M) == True{} : Bool}, +g: {N.sub(F.Def.rest(d, Nil{}), M) == True{} : Bool}) -> {R.defs(Some{d}, M) == True{} : Bool}:
  match d:
    case Bk.Def{+k, +T0, +v, +o}:
      +ks = F.Term.names(v, F.Part.rest{}, Nil{})
      N.both(N.known(T0, M), N.known(v, M), N.full(T0, ks, M, g), N.halves(v, Nil{}, Nil{}, M, h, N.tail(T0, F.Part.all{}, ks, M, g)))

def wholes(o: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +L: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>, h: Entries(o, ds, L, Nil{}), +g: {N.sub(L, M) == True{} : Bool}) -> Wholes(o, ds, M):
  match o:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      ((a, (b, c)), more) = h
      Tuple{Tuple{a, whole(d, M, N.sub.trans(F.Def.runs(d), L, M, b, g), N.sub.trans(F.Def.rest(d, Nil{}), N.app(L, Nil{}), M, c, N.app.sub(L, Nil{}, M, g, {==})))}, wholes(rest, ds, L, M, more, g)}

# The solver's book
# -----------------

def some.eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +d0: Bk.Def, h: Gives(ds, k, d), g: Gives(ds, k, d0)) -> {Some{d} == Some{d0} : Maybe<Bk.Def>}:
  Equal.trans(Maybe<Bk.Def>, Some{d}, El.Book.get(ds, k), Some{d0}, Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, k), Some{d}, gives.book(ds, k, d, h)), gives.book(ds, k, d0, g))

def keep.if(b: Bool, -j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +d: Bk.Def, +d0: Bk.Def, -m: Maybe<Bk.Def>, e: {Sd.Name.is_eq(j, k) == b : Bool}, a: Gives(ds, j, d), g: Gives(ds, k, d0), h: {m == Some{d0} : Maybe<Bk.Def>}, q: @x: {Sd.Name.is_eq(j, k) == True{} : Bool} -> {j == k : List<&2, Word(8n)>}) ->
  {El.Book.get.if(b, d, m) == Some{d0} : Maybe<Bk.Def>}:
  match b:
    case True{}:
      some.eq(ds, k, d, d0, (%q(e) : Gives(ds, _, d); a), g)
    case False{}:
      h

# defs in front that are the first of their names in ds hide no def of ds
def keep(rs: List<&2, Bk.Def>, +xs: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +M: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +d0: Bk.Def, a: Wholes(rs, ds, M), +g: Gives(ds, k, d0), h: {El.Book.get(xs, k) == Some{d0} : Maybe<Bk.Def>}) -> {El.Book.get(F.Defs.back(rs, xs), k) == Some{d0} : Maybe<Bk.Def>}:
  match rs:
    case Nil{}:
      h
    case Con{Bk.Def{+j, +T0, +v, +o}, +rest}:
      ((b, _), more) = a
      keep(rest, Con{Bk.Def{j, T0, v, o}, xs}, ds, M, k, d0, more, g, keep.if(Sd.Name.is_eq(j, k), j, k, ds, Bk.Def{j, T0, v, o}, d0, El.Book.get(xs, k), {==}, b, g, h, x => Np.name.eq(j, k, x)))

def hit.if(b: Bool, -c: Bool, -j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +d: Bk.Def, +d0: Bk.Def, -m: Maybe<Bk.Def>, -G: Data, e: {Sd.Name.is_eq(j, k) == b : Bool}, a: Gives(ds, j, d), +g: Gives(ds, k, d0), h: {Bool.or(b, c) == True{} : Bool}, q: @x: {Sd.Name.is_eq(j, k) == True{} : Bool} -> {j == k : List<&2, Word(8n)>},
  r: @x: {c == True{} : Bool} -> G, s: @y: {El.Book.get.if(b, d, m) == Some{d0} : Maybe<Bk.Def>} -> G) -> G:
  match b:
    case True{}:
      s(some.eq(ds, k, d, d0, (%q(e) : Gives(ds, _, d); a), g))
    case False{}:
      r(h)

# each def of rs is found in the book with rs in front
def hit(rs: List<&2, Bk.Def>, +xs: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +M: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +d0: Bk.Def, a: Wholes(rs, ds, M), +g: Gives(ds, k, d0), h: {N.has(names(rs), k) == True{} : Bool}) -> {El.Book.get(F.Defs.back(rs, xs), k) == Some{d0} : Maybe<Bk.Def>}:
  match rs:
    case Nil{}:
      Np.ft({El.Book.get(xs, k) == Some{d0} : Maybe<Bk.Def>}, h)
    case Con{Bk.Def{+j, +T0, +v, +o}, +rest}:
      ((b, _), +more) = a
      hit.if(Sd.Name.is_eq(j, k), N.has(names(rest), k), j, k, ds, Bk.Def{j, T0, v, o}, d0, El.Book.get(xs, k), {El.Book.get(F.Defs.back(rest, Con{Bk.Def{j, T0, v, o}, xs}), k) == Some{d0} : Maybe<Bk.Def>}, {==}, b, g, h, x => Np.name.eq(j, k, x),
        x => hit(rest, Con{Bk.Def{j, T0, v, o}, xs}, ds, M, k, d0, more, g, x), y => keep(rest, Con{Bk.Def{j, T0, v, o}, xs}, ds, M, k, d0, more, g, y))

def agree(p: List<&2, Bk.Def>, +o: List<&2, Bk.Def>, +xs: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, a: Wholes(p, ds, names(o)), +b: Wholes(o, ds, names(o)), +h: {N.sub(names(p), names(o)) == True{} : Bool}) -> R.Agree(names(p), names(o), ds, F.Defs.back(o, xs)):
  match p:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      ((+g, w), more) = a
      +k = F.Def.name(d)
      Tuple{Tuple{
        (%Equal.sym(Maybe<Bk.Def>, El.Book.get(F.Defs.back(o, xs), k), Some{d}, hit(o, xs, ds, names(o), k, d, b, g, Np.and.l(N.has(names(o), k), N.sub(names(rest), names(o)), h))) : {El.Book.get(ds, k) == _ : Maybe<Bk.Def>}; gives.book(ds, k, d, g)),
        (%Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, k), Some{d}, gives.book(ds, k, d, g)) : {R.defs(_, names(o)) == True{} : Bool}; w)},
        agree(rest, o, xs, ds, more, b, Np.and.r(N.has(names(o), k), N.sub(names(rest), names(o)), h))}

# FACTS
# -----

# what a found book gives. T0: the type of main; o: the defs that main uses, the last one first
type Found<-k: Nat, -ds: List<&2, Bk.Def>> is Data:
  Found{
    T0: Bk.Term, v: Bk.Term, b: Bool, o: List<&2, Bk.Def>,
    main: Gives(ds, Pg.Program.name.main(), Bk.Def{Pg.Program.name.main(), T0, v, b}),
    has: {N.has(names(o), Pg.Program.name.main()) == True{} : Bool},
    all: Wholes(o, ds, names(o)),
    ask: {F.Defs.are_found(U32.from_nat(k), F.Used.book(T0, o)) == True{} : Bool}}

def found.ok(-k: U32, -T0: Bk.Term, z: F.Walk, h: {F.Walk.is_found(k, T0, z) == True{} : Bool}) -> {Walk.ok(z) == True{} : Bool}:
  match z:
    case F.Walk{_, _, _, True{}}:
      {==}
    case F.Walk{_, _, _, False{}}:
      h

def found.walk(+k: Nat, +ds: List<&2, Bk.Def>, z: F.Walk, +T0: Bk.Term, +v: Bk.Term, +b: Bool, +w: F.Walk, hj: {N.has(Walk.more(w), Pg.Program.name.main()) == True{} : Bool}, m: Gives(ds, Pg.Program.name.main(), Bk.Def{Pg.Program.name.main(), T0, v, b}), g: Ended<ds, w, z, Nil{}>, h: {F.Walk.is_found(U32.from_nat(k), T0, z) == True{} : Bool}) -> Found<k, ds>:
  match z g:
    case F.Walk{s, o, mo, False{}} _:
      Np.ft(Found<k, ds>, h)
    case F.Walk{+s, +o, +mo, True{}} Ended{+L, Inv{sv, +lo, +es}, up, +all, +no}:
      +a = {N.sub.trans(L, N.app(names(o), Nil{}), names(o), lo, N.app.sub(names(o), Nil{}, names(o), N.sub.refl(names(o)), {==})) : {N.sub(L, names(o)) == True{} : Bool}}
      Found{T0, v, b, o, m, N.sub.at(L, names(o), Pg.Program.name.main(), a, N.sub.at(Walk.more(w), L, Pg.Program.name.main(), all, hj)),
        wholes(o, ds, L, names(o), (%no : Entries(o, ds, L, N.app(_, Nil{})); es), a), h}

def start(+n: Nat, +k: Nat, +ds: List<&2, Bk.Def>, +T0: Bk.Term, +v: Bk.Term, +b: Bool, m: Gives(ds, Pg.Program.name.main(), Bk.Def{Pg.Program.name.main(), T0, v, b}), +h: {F.Walk.is_found(U32.from_nat(k), T0, F.Used.walk(n, F.Defs.of(ds))) == True{} : Bool}) -> Found<k, ds>:
  +w = {F.Walk{Nm.Trie.empty{}, Nil{}, [Pg.Program.name.main()], True{}} : F.Walk}
  found.walk(k, ds, F.Used.walk(n, F.Defs.of(ds)), T0, v, b, w, {==}, m,
    rounds(n, n, ds, w, Nil{}, Inv{{==}, {==}, Unit{}}, found.ok(U32.from_nat(k), T0, F.Used.walk(n, F.Defs.of(ds)), h)), h)

def found.main(m: Maybe<&2, Bk.Def>, +k: Nat, +ds: List<&2, Bk.Def>, +e: {Nm.Trie.get(Bk.Def, Pg.Program.name.main(), F.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, h: {F.Main.is_found(U32.from_nat(k), m, F.Defs.of(ds)) == True{} : Bool}) -> Found<k, ds>:
  match m:
    case Some{Bk.Def{+j, +T0, +v, +b}}:
      start(F.Walk.room(), k, ds, T0, v, b,
        (%gives.name(ds, Pg.Program.name.main(), Bk.Def{j, T0, v, b}, e) : Gives(ds, Pg.Program.name.main(), Bk.Def{_, T0, v, b}); e), h)
    case None{}:
      Np.ft(Found<k, ds>, h)

# FACT: when the solver finds a book, it was asked of defs that have all that main uses
def found(k: Nat, +ds: List<&2, Bk.Def>, h: {F.Book.is_found(k, ds) == True{} : Bool}) -> Found<k, ds>:
  match k:
    case 0n:
      Np.ft(Found<0n, ds>, h)
    case 1n++p:
      found.main(Nm.Trie.get(Bk.Def, Pg.Program.name.main(), F.Defs.of(ds)), 1n+p, ds, {==}, h)

def book.of(-k: Nat, -ds: List<&2, Bk.Def>, g: Found<k, ds>) -> List<&2, Bk.Def>:
  match g:
    case Found{T0, _, _, o, _, _, _, _}:
      F.Used.book(T0, o)

# FACT: the book that the solver was asked of was found
def asked(-k: Nat, -ds: List<&2, Bk.Def>, g: Found<k, ds>) -> {F.Defs.are_found(U32.from_nat(k), book.of(k, ds, g)) == True{} : Bool}:
  match g:
    case Found{_, _, _, _, _, _, _, ask}:
      ask

# FACT: a program runs in the source's book as in the solver's, for any number of steps
def runs(-k: Nat, +ds: List<&2, Bk.Def>, g: Found<k, ds>, +n: Nat, +i: List<&2, Word(8n)>) -> {El.Eval.steps(n, ds, Pg.Program.start(i)) == El.Eval.steps(n, book.of(k, ds, g), Pg.Program.start(i)) : Maybe<Bk.Term>}:
  match g:
    case Found{+T0, v, b, +o, m, has, +all, ask}:
      R.programs(n, i, names(o), ds, F.Used.book(T0, o), agree(o, o, F.Start.defs(T0), ds, all, all, N.sub.refl(names(o))), has)

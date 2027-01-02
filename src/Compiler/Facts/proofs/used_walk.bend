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
import ../impl.bend as F
import ./used_names.bend as N
import ./used_run.bend as R
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Demand/terms.bend as Te
import ../../../Incremental/Engine/proofs/terms.bend as Te2
import ./terms.bend as Te3

# The map of a book
# -----------------

def first(m: Maybe<&2, Bk.Def>) -> Maybe<Bk.Def>:
  match m:
    case Some{_}:
      m
    case None{}:
      m

# FACT: the map of a book gives the first def of each name
def gets(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {first(Te2.get.of(k, ds)) == El.Book.get(ds, k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +T0, +v, +o}, +rest}:
      +t2: Bk.Def = Bk.Def{j, T0, v, o}
      -t1 = Nm.Trie.set(Bk.Def, j, Some{t2}, F.Defs.of(rest))
      By.bool.of(Sd.Name.is_eq(j, k), b => {first(Nm.Trie.get(Bk.Def, k, t1)) == El.Book.get.if(b, t2, El.Book.get(rest, k)) : Maybe<Bk.Def>}, e => (%Np.name.eq(j, k, e) : {first(Nm.Trie.get(Bk.Def, _, t1)) == Some{t2} : Maybe<Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, t1), Some{t2}, Np.get.same(Bk.Def, j, Some{t2}, F.Defs.of(rest))) : {first(_) == Some{t2} : Maybe<Bk.Def>}; {==}), e => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t1), Te2.get.of(k, rest), Np.get.other(Bk.Def, k, j, Some{t2}, F.Defs.of(rest), Np.name.sym(j, k, e))) : {first(_) == El.Book.get(rest, k) : Maybe<Bk.Def>}; gets(rest, k)))

def Named(m: Maybe<Bk.Def>, +k: List<&2, Word(8n)>) -> Data:
  match m:
    case Some{d}:
      {F.Def.name(d) == k : List<&2, Word(8n)>}
    case None{}:
      Unit

def named(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Named(El.Book.get(ds, k), k):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+j, +T0, +v, +o}, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => Named(El.Book.get.if(b, Bk.Def{j, T0, v, o}, El.Book.get(rest, k)), k), e => Np.name.eq(j, k, e), e => named(rest, k))

# the map ds gives d for k
def Gives(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def) -> Data:
  {Te2.get.of(k, ds) == Some{d} : Maybe<&2, Bk.Def>}

def gives.book(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, h: Gives(ds, k, d)) -> {El.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}:
  %gets(ds, k) : {_ == Some{d} : Maybe<Bk.Def>}
  %Equal.sym(Maybe<&2, Bk.Def>, Te2.get.of(k, ds), Some{d}, h) : {first(_) == Some{d} : Maybe<Bk.Def>}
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

def seen(L: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, sets(L))) == Sd.Names.has(L, k) : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      -t1 = Nm.Trie.set(Unit, j, Some{Unit{}}, sets(rest))
      By.bool.of(Sd.Name.is_eq(j, k), b => {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, t1)) == Bool.or(b, Sd.Names.has(rest, k)) : Bool}, e => (%Np.name.eq(j, k, e) : K1.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, t1))); %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, t1), Some{Unit{}}, Np.get.same(Unit, j, Some{Unit{}}, sets(rest))) : K1.Yes(Maybe.is_some(&2, Unit, _)); {==}), e => (%Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, t1), Nm.Trie.get(Unit, k, sets(rest)), Np.get.other(Unit, k, j, Some{Unit{}}, sets(rest), Np.name.sym(j, k, e))) : {Maybe.is_some(&2, Unit, _) == Sd.Names.has(rest, k) : Bool}; seen(rest, k)))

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
      ds
    case Con{d, rest}:
      Con{F.Def.name(d), names(rest)}

def Entries(o: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +L: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>) -> Data:
  match o:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      K1.P2(K1.P2(Gives(ds, F.Def.name(d), d), K1.P2(K1.Yes(Sd.Names.within(F.Def.runs(d), L)), K1.Yes(Sd.Names.within(F.Def.rest(d, Nil{}), N.app(L, M))))), Entries(rest, ds, L, M))

def entries.up(o: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +L: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>, +L2: List<&2, List<&2, Word(8n)>>, +M2: List<&2, List<&2, Word(8n)>>, h: Entries(o, ds, L, M), +g: K1.Yes(Sd.Names.within(L, L2)), +i: K1.Yes(Sd.Names.within(N.app(L, M), N.app(L2, M2)))) -> Entries(o, ds, L2, M2):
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
    lo: K1.Yes(Sd.Names.within(L, N.app(names(Walk.out(w)), P))),
    es: Entries(Walk.out(w), ds, L, N.app(Walk.more(w), Q))}

# from w to z, through the names ks
type Went<-ds: List<&2, Bk.Def>, -w: F.Walk, -z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, -L: List<&2, List<&2, Word(8n)>>, -ks: List<&2, List<&2, Word(8n)>>> is Data:
  Went{L2: List<&2, List<&2, Word(8n)>>, i: Inv<ds, z, P, Q, L2>, up: K1.Yes(Sd.Names.within(L, L2)), all: K1.Yes(Sd.Names.within(ks, L2)), more: K1.Yes(Sd.Names.within(Walk.more(w), Walk.more(z)))}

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
    case F.Look.new{_} F.Walk{_, _, _, _}:
      {==}
    case F.Look.old{} _:
      {==}
    case F.Look.none{} _:
      {==}

def failed(-X: Type, +w: F.Walk, h: K1.Yes(Walk.ok(F.Walk.fail(w)))) -> X:
  K1.ff(X, (%{\{F.Walk: _ => _ => _ => _ => {==}; \{}} : @w2: F.Walk -> K1.No(Walk.ok(F.Walk.fail(w2)))}(w) : K1.Yes(_); h))

def back(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +w: F.Walk, +h: K1.Yes(Walk.ok(F.Walk.go(n, ks, t, w)))) -> K1.Yes(Walk.ok(w)):
  match n ks:
    case _ Nil{}:
      h
    case 0n Con{_, _}:
      failed(K1.Yes(Walk.ok(w)), w, h)
    case 1n++p Con{+k, +rest}:
      +l = F.Walk.look(w, k, t)
      +x = F.Walk.go(p, F.Look.names(l), t, F.Walk.enter(l, k, w))
      {\{F.Look.new: d => \{F.Walk: _ => _ => _ => _ => h2 => h2; \{}}; \{F.Look.old: w2 => h2 => h2; \{F.Look.none: +w2 => h2 => failed(K1.Yes(Walk.ok(w2)), w2, h2); \{}}}} : @l2: F.Look -> @+w2: F.Walk -> @h2: K1.Yes(Walk.ok(F.Walk.enter(l2, k, w2))) -> K1.Yes(Walk.ok(w2))}(l, w, back(p, F.Look.names(l), t, F.Walk.enter(l, k, w), (%leave.ok(l, x) : K1.Yes(_); back(1n+p, rest, t, F.Walk.leave(l, x), h))))

# A step into a name
# ------------------

def Look.open(l: F.Look, k: List<&2, Word(8n)>, P: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match l:
    case F.Look.new{_}:
      Con{k, P}
    case _:
      P

# more names in M are more in L and M
def app.up(+L: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>, +M2: List<&2, List<&2, Word(8n)>>, h: K1.Yes(Sd.Names.within(M, M2))) -> K1.Yes(Sd.Names.within(N.app(L, M), N.app(L, M2))):
  N.app.sub(L, M, N.app(L, M2), N.app.l(L, M2), N.sub.trans(M, M2, N.app(L, M2), h, N.app.r(L, M2)))

# the names of the type and of the parts that do not run are added
def rest.more(d: Bk.Def, +more: List<&2, List<&2, Word(8n)>>) -> K1.Yes(Sd.Names.within(more, F.Def.rest(d, more))):
  match d:
    case Bk.Def{_, +T0, +v, _}:
      +ks = Te3.names.rest(v, more)
      +t1 = F.Term.names(T0, F.Part.all{}, ks)
      N.tail(v, F.Part.rest{}, more, t1, N.tail(T0, F.Part.all{}, ks, t1, N.sub.refl(t1)))

def rest.own(d: Bk.Def, +more: List<&2, List<&2, Word(8n)>>) -> K1.Yes(Sd.Names.within(F.Def.rest(d, Nil{}), F.Def.rest(d, more))):
  match d:
    case Bk.Def{_, +T0, +v, _}:
      +ks = Te3.names.rest(v, more)
      +Z = F.Term.names(T0, F.Part.all{}, ks)
      +a = {N.sub.refl(Z) : K1.Yes(Sd.Names.within(Z, Z))}
      N.swap(T0, F.Part.all{}, ks, F.Term.names(v, F.Part.rest{}, Nil{}), Z, a, N.swap(v, F.Part.rest{}, more, Nil{}, Z, N.tail(T0, F.Part.all{}, ks, Z, a), {==}))

# what a look says
def Looked(l: F.Look, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +w: F.Walk) -> Data:
  match l:
    case F.Look.new{+d}:
      Gives(ds, k, d)
    case F.Look.old{}:
      K1.Yes(F.Walk.seen(w, k))
    case F.Look.none{}:
      Unit

def left(l: F.Look, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +w: F.Walk, +z: F.Walk, +P: List<&2, List<&2, Word(8n)>>, +Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, +a: Looked(l, ds, k, w), i: Inv<ds, w, P, Q, L>, f: K1.Yes(Walk.ok(F.Walk.enter(l, k, w))),
  g: Went<ds, F.Walk.enter(l, k, w), z, Look.open(l, k, P), Q, Look.open(l, k, L), F.Look.names(l)>) -> Went<ds, w, F.Walk.leave(l, z), P, Q, L, Con{k, Nil{}}>:
  match l:
    case F.Look.new{+d}:
      match w z g:
        case F.Walk{_, _, +m, _} F.Walk{_, +o2, +m2, _} Went{+L2, Inv{sv2, lo, es}, +up, all, +more}:
          +O = names(o2)
          +x = {N.sub.trans(m, F.Def.rest(d, m), m2, rest.more(d, m), more) : K1.Yes(Sd.Names.within(m, m2))}
          Went{L2,
            Inv{sv2,
              (%Equal.sym(List<&2, Word(8n)>, F.Def.name(d), k, gives.name(ds, k, d, a)) : K1.Yes(Sd.Names.within(L2, Con{_, N.app(O, P)}));
                N.sub.trans(L2, N.app(O, Con{k, P}), Con{k, N.app(O, P)}, lo,
                  N.app.sub(O, Con{k, P}, Con{k, N.app(O, P)}, N.sub.con(O, N.app(O, P), k, N.app.l(O, P)), N.sub.two(k, P, N.app(O, P), N.app.r(O, P))))),
              Tuple{Tuple{(%Equal.sym(List<&2, Word(8n)>, F.Def.name(d), k, gives.name(ds, k, d, a)) : Gives(ds, _, d); a),
                Tuple{all, N.sub.trans(F.Def.rest(d, Nil{}), F.Def.rest(d, m), N.app(L2, N.app(m2, Q)), rest.own(d, m),
                  N.sub.trans(F.Def.rest(d, m), m2, N.app(L2, N.app(m2, Q)), more, N.sub.trans(m2, N.app(m2, Q), N.app(L2, N.app(m2, Q)), N.app.l(m2, Q), N.app.r(L2, N.app(m2, Q)))))}}, es}},
            K1.and.r(Sd.Names.has(L2, k), Sd.Names.within(L, L2), up),
            K1.and.i(Sd.Names.has(L2, k), True{}, K1.and.l(Sd.Names.has(L2, k), Sd.Names.within(L, L2), up), {==}),
            x}
    case F.Look.old{}:
      match g:
        case Went{+L2, i3, +up2, _, more2}:
          Went{L2, i3, up2, K1.and.i(Sd.Names.has(L2, k), True{}, N.sub.at(L, L2, k, up2, {\{F.Walk: _ => _ => _ => _ => \{Inv: sv => _ => _ => h2 => (%seen(L, k) : K1.Yes(_); %sv : K1.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, _))); h2); \{}}; \{}} : @w2: F.Walk -> @i2: Inv<ds, w2, P, Q, L> -> @h2: K1.Yes(F.Walk.seen(w2, k)) -> K1.Yes(Sd.Names.has(L, k))}(w, i, a)), {==}), more2}
    case F.Look.none{}:
      failed(Went<ds, w, z, P, Q, L, Con{k, Nil{}}>, w, f)

# a step, and then the other names
def went.two(-ds: List<&2, Bk.Def>, +w: F.Walk, +y: F.Walk, +z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, +L2: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, up: K1.Yes(Sd.Names.within(L, L2)), hk: K1.Yes(Sd.Names.has(L2, k)), more: K1.Yes(Sd.Names.within(Walk.more(w), Walk.more(y))), j: Went<ds, y, z, P, Q, L2, rest>) -> Went<ds, w, z, P, Q, L, Con{k, rest}>:
  match j:
    case Went{+L3, i, +up3, all3, more3}:
      Went{L3, i, N.sub.trans(L, L2, L3, up, up3), K1.and.i(Sd.Names.has(L3, k), Sd.Names.within(rest, L3), N.sub.at(L2, L3, k, up3, hk), all3), N.sub.trans(Walk.more(w), Walk.more(y), Walk.more(z), more, more3)}

def went.then(-ds: List<&2, Bk.Def>, +w: F.Walk, +y: F.Walk, +z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, g: Went<ds, w, y, P, Q, L, Con{k, Nil{}}>) ->
  @j: Went<ds, y, z, P, Q, Went.names(ds, w, y, P, Q, L, Con{k, Nil{}}, g), rest> -> Went<ds, w, z, P, Q, L, Con{k, rest}>:
  match g:
    case Went{+L2, _, up, +all, more}:
      j => went.two(ds, w, y, z, P, Q, L, L2, k, rest, up, K1.and.l(Sd.Names.has(L2, k), True{}, all), more, j)

# FACT: a walk that is right went into each of its names
def go(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +w: F.Walk, +P: List<&2, List<&2, Word(8n)>>, +Q: List<&2, List<&2, Word(8n)>>, +L: List<&2, List<&2, Word(8n)>>, +i: Inv<ds, w, P, Q, L>, +h: K1.Yes(Walk.ok(F.Walk.go(n, ks, F.Defs.of(ds), w)))) -> Went<ds, w, F.Walk.go(n, ks, F.Defs.of(ds), w), P, Q, L, ks>:
  match n ks:
    case _ Nil{}:
      Went{L, i, N.sub.refl(L), {==}, N.sub.refl(Walk.more(w))}
    case 0n Con{+k, +rest}:
      failed(Went<ds, w, F.Walk.fail(w), P, Q, L, ks>, w, h)
    case 1n++p Con{+k, +rest}:
      +t = F.Defs.of(ds)
      +l = F.Walk.look(w, k, t)
      +e = F.Walk.enter(l, k, w)
      +x = F.Walk.go(p, F.Look.names(l), t, e)
      +y = F.Walk.leave(l, x)
      +hx = {(%leave.ok(l, x) : K1.Yes(_); back(1n+p, rest, t, y, h)) : K1.Yes(Walk.ok(x))}
      +g = {left(l, ds, k, w, x, P, Q, L, By.bool.of(F.Walk.seen(w, k), b => Looked(F.Look.if(b, k, F.Defs.of(ds)), ds, k, w), e3 => e3, e3 => By.maybe.of(Bk.Def, Te2.get.of(k, ds), m => Looked(F.Look.of(m), ds, k, w), e2 => Unit{}, _ => e2 => e2)), i, back(p, F.Look.names(l), t, e, hx),
        go(p, F.Look.names(l), ds, e, Look.open(l, k, P), Q, Look.open(l, k, L), {\{F.Look.new: +d => \{F.Walk: s => +o => +m2 => _ => (+t1 = F.Def.rest(d, m2); \{Inv: sv => lo => es => (+O = names(o); +t2 = N.app(O, Con{k, P}); Inv{ (%sv : {Te.set.of2(k, s) == Nm.Trie.set(Unit, k, Some{Unit{}}, _) : Nm.Trie<Unit>}; {==}), K1.and.i(Sd.Names.has(t2, k), Sd.Names.within(L, t2), N.sub.at(Con{k, P}, t2, k, N.app.r(O, Con{k, P}), N.has.head(k, P)), N.sub.trans(L, N.app(O, P), t2, lo, app.up(O, P, Con{k, P}, N.sub.con(P, P, k, N.sub.refl(P))))), entries.up(o, ds, L, N.app(m2, Q), Con{k, L}, N.app(t1, Q), es, N.sub.con(L, L, k, N.sub.refl(L)), N.sub.con(N.app(L, N.app(m2, Q)), N.app(L, N.app(t1, Q)), k, app.up(L, N.app(m2, Q), N.app(t1, Q), N.app.sub(m2, Q, N.app(t1, Q), N.sub.trans(m2, t1, N.app(t1, Q), rest.more(d, m2), N.app.l(t1, Q)), N.app.r(t1, Q)))))}); \{}}); \{}}; \{F.Look.old: w2 => i2 => i2; \{F.Look.none: \{F.Walk: _ => _ => _ => _ => \{Inv: w1117 => w1118 => w1119 => Inv{w1117, w1118, w1119}; \{}}; \{}}; \{}}}} : @l2: F.Look -> @+w2: F.Walk -> @i2: Inv<ds, w2, P, Q, L> -> Inv<ds, F.Walk.enter(l2, k, w2), Look.open(l2, k, P), Q, Look.open(l2, k, L)>}(l, w, i), hx)) : Went<ds, w, y, P, Q, L, Con{k, Nil{}}>}
      went.then(ds, w, y, F.Walk.go(1n+p, rest, t, y), P, Q, L, k, rest, g, 
        go(1n+p, rest, ds, y, P, Q, Went.names(ds, w, y, P, Q, L, Con{k, Nil{}}, g), Went.inv(ds, w, y, P, Q, L, Con{k, Nil{}}, g), h))

# Rounds
# ------

def rounds.back(m: Nat, +n: Nat, +t: Nm.Trie<Bk.Def>, w: F.Walk, +h: K1.Yes(Walk.ok(F.Walk.rounds(m, n, t, w)))) -> K1.Yes(Walk.ok(w)):
  match m w:
    case _ F.Walk{_, _, Nil{}, _}:
      h
    case 0n F.Walk{_, _, Con{_, _}, +b}:
      K1.ff(K1.Yes(b), h)
    case 1n++l F.Walk{+s, +o, Con{+k, +ks}, +b}:
      back(n, Con{k, ks}, t, F.Walk{s, o, Nil{}, b}, rounds.back(l, n, t, F.Walk.go(n, Con{k, ks}, t, F.Walk{s, o, Nil{}, b}), h))

type Ended<-ds: List<&2, Bk.Def>, -w: F.Walk, -z: F.Walk, -L: List<&2, List<&2, Word(8n)>>> is Data:
  Ended{L2: List<&2, List<&2, Word(8n)>>, i: Inv<ds, z, Nil{}, Nil{}, L2>, up: K1.Yes(Sd.Names.within(L, L2)), all: K1.Yes(Sd.Names.within(Walk.more(w), L2)), no: {Walk.more(z) == Nil{} : List<&2, List<&2, Word(8n)>>}}

def Went.all(-ds: List<&2, Bk.Def>, -w: F.Walk, -z: F.Walk, -P: List<&2, List<&2, Word(8n)>>, -Q: List<&2, List<&2, Word(8n)>>, -L: List<&2, List<&2, Word(8n)>>, -ks: List<&2, List<&2, Word(8n)>>, g: Went<ds, w, z, P, Q, L, ks>) -> K1.Yes(Sd.Names.within(ks, Went.names(ds, w, z, P, Q, L, ks, g))):
  match g:
    case Went{_, _, _, all, _}:
      all

def ended.then(-ds: List<&2, Bk.Def>, -w: F.Walk, -y: F.Walk, -z: F.Walk, +L: List<&2, List<&2, Word(8n)>>, +L1: List<&2, List<&2, Word(8n)>>, +up: K1.Yes(Sd.Names.within(L, L1)), +all: K1.Yes(Sd.Names.within(Walk.more(w), L1)), +ks: List<&2, List<&2, Word(8n)>>, +e: {Walk.more(w) == ks : List<&2, List<&2, Word(8n)>>}, j: Ended<ds, y, z, L1>) -> Ended<ds, w, z, L>:
  match j:
    case Ended{+L2, i, +up2, _, no}:
      Ended{L2, i, N.sub.trans(L, L1, L2, up, up2),
        (%Equal.sym(List<&2, List<&2, Word(8n)>>, Walk.more(w), ks, e) : K1.Yes(Sd.Names.within(_, L2)); N.sub.trans(ks, L1, L2, (%e : K1.Yes(Sd.Names.within(_, L1)); all), up2)), no}

# FACT: rounds that are right leave no name
def rounds(m: Nat, +n: Nat, +ds: List<&2, Bk.Def>, w: F.Walk, +L: List<&2, List<&2, Word(8n)>>, +i: Inv<ds, w, Nil{}, Nil{}, L>, +h: K1.Yes(Walk.ok(F.Walk.rounds(m, n, F.Defs.of(ds), w)))) -> Ended<ds, w, F.Walk.rounds(m, n, F.Defs.of(ds), w), L>:
  match m w:
    case _ F.Walk{_, _, Nil{}, _}:
      Ended{L, i, N.sub.refl(L), {==}, {==}}
    case 0n F.Walk{+s, +o, Con{+k, +ks}, +b}:
      K1.ff(Ended<ds, w, F.Walk{s, o, Con{k, ks}, False{}}, L>, h)
    case 1n++l F.Walk{+s, +o, Con{+k, +ks}, +b}:
      +t = F.Defs.of(ds)
      +K0 = {Con{k, ks} : List<&2, List<&2, Word(8n)>>}
      +w0 = {F.Walk{s, o, Nil{}, b} : F.Walk}
      +z = F.Walk.go(n, K0, t, w0)
      +g = {go(n, K0, ds, w0, Nil{}, K0, L, {\{Inv: sv => lo => es => Inv{sv, lo, entries.up(o, ds, L, N.app(K0, Nil{}), L, K0, es, N.sub.refl(L), app.up(L, N.app(K0, Nil{}), K0, N.app.sub(K0, Nil{}, K0, N.sub.refl(K0), {==})))}; \{}} : @i2: Inv<ds, F.Walk{s, o, K0, b}, Nil{}, Nil{}, L> -> Inv<ds, F.Walk{s, o, Nil{}, b}, Nil{}, K0, L>}(i), rounds.back(l, n, t, z, h)) : Went<ds, w0, z, Nil{}, K0, L, K0>}
      +t2 = Went.all(ds, w0, z, Nil{}, K0, L, K0, g)
      +L1 = Went.names(ds, w0, z, Nil{}, K0, L, K0, g)
      ended.then(ds, w, z, F.Walk.rounds(l, n, t, z), L, L1, {\{Went: _ => _ => up => _ => _ => up; \{}} : @g2: Went<ds, w0, z, Nil{}, K0, L, K0> -> K1.Yes(Sd.Names.within(L, Went.names(ds, w0, z, Nil{}, K0, L, K0, g2)))}(g), t2, K0, {==},
        rounds(l, n, ds, z, L1, {\{F.Walk: _ => o2 => +m2 => _ => (+t1 = N.app(m2, Nil{}); \{Inv: sv2 => lo2 => es2 => Inv{sv2, lo2, entries.up(o2, ds, L1, N.app(m2, K0), L1, t1, es2, N.sub.refl(L1), N.app.sub(L1, N.app(m2, K0), N.app(L1, t1), N.app.l(L1, t1), N.app.sub(m2, K0, N.app(L1, t1), N.sub.trans(m2, t1, N.app(L1, t1), N.app.l(m2, Nil{}), N.app.r(L1, t1)), N.sub.trans(K0, L1, N.app(L1, t1), t2, N.app.l(L1, t1)))))}; \{}}); \{}} : @z2: F.Walk -> @i3: Inv<ds, z2, Nil{}, K0, L1> -> Inv<ds, z2, Nil{}, Nil{}, L1>}(z, Went.inv(ds, w0, z, Nil{}, K0, L, K0, g)), h))

# The defs that main uses
# -----------------------

# d is the def of its name, and all its names are in M
def Whole(+ds: List<&2, Bk.Def>, +d: Bk.Def, +M: List<&2, List<&2, Word(8n)>>) -> Data:
  K1.P2(Gives(ds, F.Def.name(d), d), K1.Yes(R.defs(Some{d}, M)))

def Wholes(o: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +M: List<&2, List<&2, Word(8n)>>) -> Data:
  match o:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      K1.P2(Whole(ds, d, M), Wholes(rest, ds, M))

def whole(d: Bk.Def, +M: List<&2, List<&2, Word(8n)>>, +h: K1.Yes(Sd.Names.within(F.Def.runs(d), M)), +g: K1.Yes(Sd.Names.within(F.Def.rest(d, Nil{}), M))) -> K1.Yes(R.defs(Some{d}, M)):
  match d:
    case Bk.Def{_, +T0, +v, _}:
      +ks = F.Term.names(v, F.Part.rest{}, Nil{})
      K1.and.i(N.known(T0, M), N.known(v, M), N.full(T0, ks, M, g), N.halves(v, Nil{}, Nil{}, M, h, N.tail(T0, F.Part.all{}, ks, M, g)))

def wholes(o: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +L: List<&2, List<&2, Word(8n)>>, +M: List<&2, List<&2, Word(8n)>>, h: Entries(o, ds, L, Nil{}), +g: K1.Yes(Sd.Names.within(L, M))) -> Wholes(o, ds, M):
  match o:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      ((a, (b, c)), more) = h
      Tuple{Tuple{a, whole(d, M, N.sub.trans(F.Def.runs(d), L, M, b, g), N.sub.trans(F.Def.rest(d, Nil{}), N.app(L, Nil{}), M, c, N.app.sub(L, Nil{}, M, g, {==})))}, wholes(rest, ds, L, M, more, g)}

# The solver's book
# -----------------

def some.eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +d0: Bk.Def, h: Gives(ds, k, d), g: Gives(ds, k, d0)) -> {Some{d} == Some{d0} : Maybe<Bk.Def>}:
  %gives.book(ds, k, d, h) : {_ == Some{d0} : Maybe<Bk.Def>}
  gives.book(ds, k, d0, g)

# defs in front that are the first of their names in ds hide no def of ds
def keep(rs: List<&2, Bk.Def>, +xs: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +M: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +d0: Bk.Def, a: Wholes(rs, ds, M), +g: Gives(ds, k, d0), h: {El.Book.get(xs, k) == Some{d0} : Maybe<Bk.Def>}) -> {El.Book.get(F.Defs.back(rs, xs), k) == Some{d0} : Maybe<Bk.Def>}:
  match rs:
    case Nil{}:
      h
    case Con{Bk.Def{+j, +T0, +v, +o}, +rest}:
      ((b, _), more) = a
      keep(rest, Con{Bk.Def{j, T0, v, o}, xs}, ds, M, k, d0, more, g, By.bool.of(Sd.Name.is_eq(j, k), b2 => {El.Book.get.if(b2, Bk.Def{j, T0, v, o}, El.Book.get(xs, k)) == Some{d0} : Maybe<Bk.Def>}, e => some.eq(ds, k, Bk.Def{j, T0, v, o}, d0, (%Np.name.eq(j, k, e) : Gives(ds, _, Bk.Def{j, T0, v, o}); b), g), e => h))

# each def of rs is found in the book with rs in front
def hit(rs: List<&2, Bk.Def>, +xs: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +M: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +d0: Bk.Def, a: Wholes(rs, ds, M), +g: Gives(ds, k, d0), h: K1.Yes(Sd.Names.has(names(rs), k))) -> {El.Book.get(F.Defs.back(rs, xs), k) == Some{d0} : Maybe<Bk.Def>}:
  match rs:
    case Nil{}:
      K1.ff({El.Book.get(xs, k) == Some{d0} : Maybe<Bk.Def>}, h)
    case Con{Bk.Def{+j, +T0, +v, +o}, +rest}:
      ((b, _), +more) = a
      +t1: Bk.Def = Bk.Def{j, T0, v, o}
      -t2 = El.Book.get(F.Defs.back(rest, Con{t1, xs}), k)
      By.bool.of(Sd.Name.is_eq(j, k), b2 => @h2: K1.Yes(Bool.or(b2, Sd.Names.has(names(rest), k))) -> @s: (@y: {El.Book.get.if(b2, t1, El.Book.get(xs, k)) == Some{d0} : Maybe<Bk.Def>} -> {t2 == Some{d0} : Maybe<Bk.Def>}) -> {t2 == Some{d0} : Maybe<Bk.Def>}, e => h2 => s => s(some.eq(ds, k, t1, d0, (%Np.name.eq(j, k, e) : Gives(ds, _, t1); b), g)), e => h2 => s => hit(rest, Con{t1, xs}, ds, M, k, d0, more, g, h2))(h)(y => keep(rest, Con{t1, xs}, ds, M, k, d0, more, g, y))

def agree(p: List<&2, Bk.Def>, +o: List<&2, Bk.Def>, +xs: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, a: Wholes(p, ds, names(o)), +b: Wholes(o, ds, names(o)), +h: K1.Yes(Sd.Names.within(names(p), names(o)))) -> R.Agree(names(p), names(o), ds, F.Defs.back(o, xs)):
  match p:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      ((+g, w), more) = a
      +k = F.Def.name(d)
      Tuple{Tuple{
        (%Equal.sym(Maybe<Bk.Def>, El.Book.get(F.Defs.back(o, xs), k), Some{d}, hit(o, xs, ds, names(o), k, d, b, g, K1.and.l(Sd.Names.has(names(o), k), Sd.Names.within(names(rest), names(o)), h))) : {El.Book.get(ds, k) == _ : Maybe<Bk.Def>}; gives.book(ds, k, d, g)),
        (%Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, k), Some{d}, gives.book(ds, k, d, g)) : K1.Yes(R.defs(_, names(o))); w)},
        agree(rest, o, xs, ds, more, b, K1.and.r(Sd.Names.has(names(o), k), Sd.Names.within(names(rest), names(o)), h))}

# FACTS
# -----

def ended.whole(+ds: List<&2, Bk.Def>, -s: Nm.Trie<Unit>, +o: List<&2, Bk.Def>, -mo: List<&2, List<&2, Word(8n)>>, -b: Bool, +w: F.Walk, hj: K1.Yes(Sd.Names.has(Walk.more(w), Pg.Program.name.main())), g: Ended<ds, w, F.Walk{s, o, mo, b}, Nil{}>) -> K1.P2(K1.Yes(Sd.Names.has(names(o), Pg.Program.name.main())), Wholes(o, ds, names(o))):
  match g:
    case Ended{+L, Inv{_, +lo, +es}, _, +all, +no}:
      +a = {N.sub.trans(L, N.app(names(o), Nil{}), names(o), lo, N.app.sub(names(o), Nil{}, names(o), N.sub.refl(names(o)), {==})) : K1.Yes(Sd.Names.within(L, names(o)))}
      Tuple{N.sub.at(L, names(o), Pg.Program.name.main(), a, N.sub.at(Walk.more(w), L, Pg.Program.name.main(), all, hj)),
        wholes(o, ds, L, names(o), (%no : Entries(o, ds, L, N.app(_, Nil{})); es), a)}

# FACT: when the walk comes to its end, main is a name of the defs o that it put down, each of these is
# the first of its name in ds, and all names of its type and its body are names of o. n: the room of the walk
def whole.used(+n: Nat, +ds: List<&2, Bk.Def>, -s: Nm.Trie<Unit>, +o: List<&2, Bk.Def>, -mo: List<&2, List<&2, Word(8n)>>, +e: {F.Used.walk(n, F.Defs.of(ds)) == F.Walk{s, o, mo, True{}} : F.Walk}) -> K1.P2(K1.Yes(Sd.Names.has(names(o), Pg.Program.name.main())), Wholes(o, ds, names(o))):
  +w = {F.Walk{Nm.Trie.empty{}, Nil{}, [Pg.Program.name.main()], True{}} : F.Walk}
  ended.whole(ds, s, o, mo, True{}, w, {==},
    (%e : Ended<ds, w, _, Nil{}>; rounds(n, n, ds, w, Nil{}, Inv{{==}, {==}, Unit{}}, (%Equal.sym(F.Walk, F.Used.walk(n, F.Defs.of(ds)), F.Walk{s, o, mo, True{}}, e) : K1.Yes(Walk.ok(_)); {==}))))

# FACT: then a program runs in the solver's book as in the source's, for any number m of steps
def runs(+n: Nat, +ds: List<&2, Bk.Def>, -s: Nm.Trie<Unit>, +o: List<&2, Bk.Def>, -mo: List<&2, List<&2, Word(8n)>>, +e: {F.Used.walk(n, F.Defs.of(ds)) == F.Walk{s, o, mo, True{}} : F.Walk}, +T0: Bk.Term, +m: Nat, +i: List<&2, Word(8n)>) ->
  {El.Eval.steps(m, ds, Pg.Program.start(i)) == El.Eval.steps(m, F.Used.book(T0, o), Pg.Program.start(i)) : Maybe<Bk.Term>}:
  {\{Tuple: has => +all => R.programs(m, i, names(o), ds, F.Used.book(T0, o), agree(o, o, F.Start.defs(T0), ds, all, all, N.sub.refl(names(o))), has); \{}} : @h2: K1.P2(K1.Yes(Sd.Names.has(names(o), Pg.Program.name.main())), Wholes(o, ds, names(o))) -> {El.Eval.steps(m, ds, Pg.Program.start(i)) == El.Eval.steps(m, F.Used.book(T0, o), Pg.Program.start(i)) : Maybe<Bk.Term>}}(whole.used(n, ds, s, o, mo, e))

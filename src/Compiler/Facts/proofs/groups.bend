# Facts: the groups are the book
# ==============================
#
# A book is good when no name is there twice and each name of its groups has a good def. This holds for any cut of
# the book in groups, so the numbers of the cut (Group.size and Group.most of ../impl.bend) are in no proof.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Solver/spec.bend as D
import ../../../Solver/Core/laws.bend as La
import ../../../Solver/Core/rest.bend as Y
import ../../../Solver/Core/solver_laws.bend as Sl
import ../../../Solver/Core/proofs/edit_left.bend as El
import ../../../Solver/Core/proofs/laws.bend as Lp
import ../../../Solver/Core/proofs/solver_reach.bend as Re
import ../../shared/wasm/kit.bend as K
import ../impl.bend as F

# Tests, one after the other
# --------------------------

def and.then(a: Bool, -b: Unit -> Bool, -G: Type, k: {a == True{} : Bool} -> {b(Unit{}) == True{} : Bool} -> G, h: {F.And.then(a, b) == True{} : Bool}) -> G:
  match a:
    case True{}:
      k({==}, h)
    case False{}:
      K.ff(G, h)

def or.else(a: Bool, -b: Unit -> Bool, -G: Type, x: {a == True{} : Bool} -> G, y: {b(Unit{}) == True{} : Bool} -> G, h: {F.Or.else(a, b) == True{} : Bool}) -> G:
  match a:
    case True{}:
      x({==})
    case False{}:
      y(h)

# No name is there twice
# ----------------------

def Once(-ds: Re.Defs(), -s: Nm.Trie<Bool>, -p: Nat, -k: Re.Name()) -> Data:
  K.P2({Lv.Book.index(ds, k) == Some{p} : Maybe<&2, Nat>}, {Y.Marks.has(k, s) == False{} : Bool})

def or.no(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a b:
    case False{} False{}:
      ({==}, {==})
    case False{} True{}:
      K.ff(K.P2({False{} == False{} : Bool}, {True{} == False{} : Bool}), Equal.sym(Bool, True{}, False{}, h))
    case True{} +b:
      K.ff(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), Equal.sym(Bool, True{}, False{}, h))

def once.next(-rest: Re.Defs(), +s: Nm.Trie<Bool>, -q: Nat, +j: Re.Name(), +k: Re.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, x: Once(rest, Y.Marks.put(j, s), q, k)) -> Once(Con{Bk.Def{j, T, v, o}, rest}, s, 1n+q, k):
  (e, n) = x
  +z = or.no(Sd.Name.is_eq(j, k), Y.Marks.has(k, s), Equal.trans(Bool, Bool.or(Sd.Name.is_eq(j, k), Y.Marks.has(k, s)), Y.Marks.has(k, Y.Marks.put(j, s)), False{},
    Equal.sym(Bool, Y.Marks.has(k, Y.Marks.put(j, s)), Bool.or(Sd.Name.is_eq(j, k), Y.Marks.has(k, s)), El.put_is(j, s, k)), n))
  +a = K.p2.fst({Sd.Name.is_eq(j, k) == False{} : Bool}, {Y.Marks.has(k, s) == False{} : Bool}, z)
  +b = K.p2.snd({Sd.Name.is_eq(j, k) == False{} : Bool}, {Y.Marks.has(k, s) == False{} : Bool}, z)
  ((%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, a) : {Lv.Book.index.if(_, Lv.Book.index(rest, k)) == Some{1n+q} : Maybe<&2, Nat>};
    %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(rest, k), Some{q}, e) : {Lv.Book.index.if(False{}, _) == Some{1n+q} : Maybe<&2, Nat>};
    {==}), b)

def once(ds: Re.Defs(), +s: Nm.Trie<Bool>, p: Nat, +d: Bk.Def, h: {F.Defs.are_new(ds, s) == True{} : Bool}, g: {List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}) -> Once(ds, s, p, La.Def.name(d)):
  match ds p:
    case Nil{} +p:
      K.none.some(Bk.Def, Once(Nil{}, s, p, La.Def.name(d)), d, g)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} 0n:
      %K.some.inj(Bk.Def, Bk.Def{k, T, v, o}, d, g) : Once(Con{Bk.Def{k, T, v, o}, rest}, s, 0n, La.Def.name(_))
      and.then(Bool.not(Y.Marks.has(k, s)), u => F.Defs.are_new(rest, Y.Marks.put(k, s)), Once(Con{Bk.Def{k, T, v, o}, rest}, s, 0n, k),
        a => _ => ((%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Lv.Book.index.if(_, Lv.Book.index(rest, k)) == Some{0n} : Maybe<&2, Nat>}; {==}), K.not.t(Y.Marks.has(k, s), a)), h)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} 1n++q:
      and.then(Bool.not(Y.Marks.has(k, s)), u => F.Defs.are_new(rest, Y.Marks.put(k, s)), Once(Con{Bk.Def{k, T, v, o}, rest}, s, 1n+q, La.Def.name(d)),
        _ => b => once.next(rest, s, q, k, La.Def.name(d), T, v, o, once(rest, Y.Marks.put(k, s), q, d, b, g)), h)

def distinct(+ds: Re.Defs(), +h: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}) -> La.Defs.Distinct(ds):
  +i => +d => g => K.p2.fst({Lv.Book.index(ds, La.Def.name(d)) == Some{i} : Maybe<&2, Nat>}, {Y.Marks.has(La.Def.name(d), Nm.Trie.empty{}) == False{} : Bool}, once(ds, Nm.Trie.empty{}, i, d, h, g))

# The names
# ---------

# the book ds has a good def of the name k
def Held(-ds: Re.Defs(), -k: Re.Name()) -> Type:
  Sigma<&2, &1, Nat, i => Sigma<&2, &1, {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, _ => La.Good<ds, i>>>

def All(ks: Re.Names(), -ds: Re.Defs()) -> Type:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<Held(ds, k), _ => All(rest, ds)>

def all.join(js: Re.Names(), -ks: Re.Names(), -ds: Re.Defs(), a: All(js, ds), b: All(ks, ds)) -> All(Re.Join(js, ks), ds):
  match js:
    case Nil{}:
      b
    case Con{_, rest}:
      (x, a) = a
      (x, all.join(rest, ks, ds, a, b))

# the names of the groups
def Named(gs: List<&2, F.Group>) -> Re.Names():
  match gs:
    case Nil{}:
      Nil{}
    case Con{F.Group{_, js}, rest}:
      Re.Join(js, Named(rest))

def named.new(ends: Bool, -k: Re.Name(), -n: U32, -js: Re.Names(), -rest: List<&2, F.Group>) -> {Named(F.Groups.new(ends, k, n, js, rest)) == Con{k, Re.Join(js, Named(rest))} : Re.Names()}:
  match ends:
    case True{}:
      {==}
    case False{}:
      {==}

def named.put(ends: Bool, +k: Re.Name(), gs: List<&2, F.Group>) -> {Named(F.Groups.put(ends, k, gs)) == Con{k, Named(gs)} : Re.Names()}:
  match gs:
    case Nil{}:
      {==}
    case Con{F.Group{+n, +js}, +rest}:
      named.new(Bool.or(ends, U32.is_ge(n, F.Group.most())), k, n, js, rest)

def named(ds: Re.Defs()) -> {Named(F.Groups.of(ds)) == Sl.Defs.names(ds) : Re.Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      Equal.trans(Re.Names(), Named(F.Groups.put(F.Name.ends(k), k, F.Groups.of(rest))), Con{k, Named(F.Groups.of(rest))}, Con{k, Sl.Defs.names(rest)},
        named.put(F.Name.ends(k), k, F.Groups.of(rest)), Equal.cong(Re.Names(), Re.Names(), l => Con{k, l}, Named(F.Groups.of(rest)), Sl.Defs.names(rest), named(rest)))

# The book
# --------

# what comes after a def in a book
def get.drop(p: Nat, ds: Re.Defs(), -d: Bk.Def, -t: Re.Defs(), h: {Lp.drop(p, ds) == Con{d, t} : Re.Defs()}) -> K.P2({List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Re.Defs()}):
  match p ds:
    case 0n Nil{}:
      K.none.some(Bk.Def, K.P2({List.get(&2, Bk.Def, Nil{}, 0n) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n, Nil{}) == t : Re.Defs()}), d, Equal.cong(Re.Defs(), Maybe<&2, Bk.Def>, l => List.get(&2, Bk.Def, l, 0n), Nil{}, Con{d, t}, h))
    case 1n++p Nil{}:
      K.none.some(Bk.Def, K.P2({List.get(&2, Bk.Def, Nil{}, 1n+p) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(2n+p, Nil{}) == t : Re.Defs()}), d, Equal.cong(Re.Defs(), Maybe<&2, Bk.Def>, l => List.get(&2, Bk.Def, l, 0n), Nil{}, Con{d, t}, h))
    case 0n Con{+x, +r}:
      +h = h
      (Equal.cong(Re.Defs(), Maybe<&2, Bk.Def>, l => List.get(&2, Bk.Def, l, 0n), Con{x, r}, Con{d, t}, h), Equal.cong(Re.Defs(), Re.Defs(), l => Lp.drop(1n, l), Con{x, r}, Con{d, t}, h))
    case 1n+p Con{_, r}:
      get.drop(p, r, d, t, h)

def held.at(+ds: Re.Defs(), +p: Nat, -k: Re.Name(), e: {Lv.Book.index(ds, k) == Some{p} : Maybe<&2, Nat>}, h: Held(ds, k)) -> La.Good<ds, p>:
  (+i, h) = h
  (ei, g) = h
  %K.some.inj(Nat, i, p, Equal.trans(Maybe<&2, Nat>, Some{i}, Lv.Book.index(ds, k), Some{p}, Equal.sym(Maybe<&2, Nat>, Lv.Book.index(ds, k), Some{i}, ei), e)) : La.Good<ds, _>
  g

def good.go(rest: Re.Defs(), +ds: Re.Defs(), +p: Nat, +n: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}, +e: {Lp.drop(p, ds) == rest : Re.Defs()}, a: All(Sl.Defs.names(rest), ds)) -> D.Defs.Good(ds, p, Lp.drop(p, ds)):
  match rest:
    case Nil{}:
      %Equal.sym(Re.Defs(), Lp.drop(p, ds), Nil{}, e) : D.Defs.Good(ds, p, _)
      Unit{}
    case Con{+d, +t}:
      (h, a) = a
      +z = get.drop(p, ds, d, t, e)
      +g = K.p2.fst({List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Re.Defs()}, z)
      +et = K.p2.snd({List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Re.Defs()}, z)
      Lp.defs_next(ds, p, held.at(ds, p, La.Def.name(d), distinct(ds, n)(p, d, g), h), good.go(t, ds, 1n+p, n, et, a))

def Good(+ds: Re.Defs()) -> Type:
  Sigma<D.Defs.Good(ds, 0n, ds), _ => La.Defs.Distinct(ds)>

def book.good(+ds: Re.Defs(), +n: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}, a: All(Named(F.Groups.of(ds)), ds)) -> Good(ds):
  (good.go(ds, ds, 0n, n, {==}, (%named(ds) : All(_, ds); a)), distinct(ds, n))

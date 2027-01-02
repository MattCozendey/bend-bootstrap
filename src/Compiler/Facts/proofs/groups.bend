# Facts: the groups are the book
# ==============================
#
# A book is good when no name is there twice and each name of its groups has a good def. This holds for any cut of
# the book in groups, so the numbers of the cut (Group.size and Group.most of ../impl.bend) are in no proof.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/live.bend as Lv
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../../Solver/spec.bend as D
import ../../../Solver/Core/laws.bend as La
import ../../../Solver/Core/rest.bend as Y
import ../../../Solver/Core/solver_laws.bend as Sl
import ../../../Solver/Core/proofs/laws.bend as Lp
import ../../../Solver/Core/proofs/shelf_tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as F
import ../../../Shared/proofs/split.bend as By
import ../../../Front/Gate/proofs/terms.bend as Te

# Tests, one after the other
# --------------------------

def and.then(a: Bool, -b: Unit -> Bool, -G: Type, k: K.Yes(a) -> K.Yes(b(Unit{})) -> G, h: K.Yes(Sd.Bool.then(a, b))) -> G:
  match a:
    case True{}:
      k({==}, h)
    case False{}:
      K.ff(G, h)

def or.else(a: Bool, -b: Unit -> Bool, -G: Type, x: K.Yes(a) -> G, y: K.Yes(b(Unit{})) -> G, h: K.Yes(Sd.Bool.or_else(a, b))) -> G:
  match a:
    case True{}:
      x({==})
    case False{}:
      y(h)

# No name is there twice
# ----------------------

def Once(-ds: Tr.Defs(), -s: Nm.Trie<Bool>, -p: Nat, -k: Tr.Name()) -> Data:
  K.P2({Lv.Book.index(ds, k) == Some{p} : Maybe<&2, Nat>}, K.No(Y.Marks.has(k, s)))

def once.next(-rest: Tr.Defs(), +s: Nm.Trie<Bool>, -q: Nat, +j: Tr.Name(), +k: Tr.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, x: Once(rest, Y.Marks.put(j, s), q, k)) -> Once(Con{Bk.Def{j, T, v, o}, rest}, s, 1n+q, k):
  (e, n) = x
  -t2 = Y.Marks.has(k, s)
  +t1 = Sd.Name.is_eq(j, k)
  +z = K.or.false(t1, t2, (%Tr.marks_put(t1, j, k, s, t2, {==}, {==}) : {_ == False{} : Bool}; n))
  +a = K.p2.fst(K.No(t1), K.No(t2), z)
  +b = K.p2.snd(K.No(t1), K.No(t2), z)
  ((%Equal.sym(Bool, t1, False{}, a) : {Lv.Book.index.if(_, Lv.Book.index(rest, k)) == Some{1n+q} : Maybe<&2, Nat>};
    %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(rest, k), Some{q}, e) : {Lv.Book.index.if(False{}, _) == Some{1n+q} : Maybe<&2, Nat>};
    {==}), b)

def once(ds: Tr.Defs(), +s: Nm.Trie<Bool>, p: Nat, +d: Bk.Def, h: K.Yes(F.Defs.are_new(ds, s)), g: {List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}) -> Once(ds, s, p, La.Def.name(d)):
  match ds p:
    case Nil{} +p:
      K.none.some(Bk.Def, Once(ds, s, p, La.Def.name(d)), d, g)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} 0n:
      %K.some.inj(Bk.Def, Bk.Def{k, T, v, o}, d, g) : Once(ds, s, 0n, La.Def.name(_))
      and.then(Bool.not(Y.Marks.has(k, s)), u => F.Defs.are_new(rest, Y.Marks.put(k, s)), Once(ds, s, 0n, k),
        a => _ => ((%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Lv.Book.index.if(_, Lv.Book.index(rest, k)) == Some{0n} : Maybe<&2, Nat>}; {==}), K.not.t(Y.Marks.has(k, s), a)), h)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} 1n++q:
      and.then(Bool.not(Y.Marks.has(k, s)), u => F.Defs.are_new(rest, Y.Marks.put(k, s)), Once(ds, s, 1n+q, La.Def.name(d)),
        _ => b => once.next(rest, s, q, k, La.Def.name(d), T, v, o, once(rest, Y.Marks.put(k, s), q, d, b, g)), h)

def distinct(+ds: Tr.Defs(), +h: K.Yes(F.Defs.are_new(ds, Nm.Trie.empty{}))) -> La.Defs.Distinct(ds):
  +i => +d => g => K.p2.fst({Lv.Book.index(ds, La.Def.name(d)) == Some{i} : Maybe<&2, Nat>}, K.No(Y.Marks.has(La.Def.name(d), Nm.Trie.empty{})), once(ds, Nm.Trie.empty{}, i, d, h, g))

# The names
# ---------

# the book ds has a good def of the name k
def Held(-ds: Tr.Defs(), -k: Tr.Name()) -> Type:
  Sigma<&2, &1, Nat, i => Sigma<&2, &1, {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, _ => La.Good<ds, i>>>

def All(ks: Tr.Names(), -ds: Tr.Defs()) -> Type:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<Held(ds, k), _ => All(rest, ds)>

def all.join(js: Tr.Names(), -ks: Tr.Names(), -ds: Tr.Defs(), a: All(js, ds), b: All(ks, ds)) -> All(List.append(&2, Tr.Name(), js, ks), ds):
  match js:
    case Nil{}:
      b
    case Con{_, rest}:
      (x, a) = a
      (x, all.join(rest, ks, ds, a, b))

# the names of the groups
def Named(gs: List<&2, F.Group>) -> Tr.Names():
  match gs:
    case Nil{}:
      gs
    case Con{F.Group{_, js}, rest}:
      List.append(&2, Tr.Name(), js, Named(rest))

def named(ds: Tr.Defs()) -> {Named(F.Groups.of(ds)) == Sl.Defs.names(ds) : Tr.Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, +o}, +rest}:
      +e = Te.or.turn(k, rest, o)
      %named(rest) : {Named(F.Groups.put(e, k, F.Groups.of(rest))) == Con{k, _} : Tr.Names()}
      {\{Nil: {==}; \{Con: \{F.Group: +n => +js => +rest2 => By.bool(Bool.or(e, U32.is_ge(n, F.Group.most())), ends2 => {Named(F.Groups.new(ends2, k, n, js, rest2)) == Con{k, List.append(&2, Tr.Name(), js, Named(rest2))} : Tr.Names()}, {==}, {==}); \{}}; \{}}} : @gs2: List<&2, F.Group> -> {Named(F.Groups.put(e, k, gs2)) == Con{k, Named(gs2)} : Tr.Names()}}(F.Groups.of(rest))

# The book
# --------

# what comes after a def in a book
def get.drop(p: Nat, ds: Tr.Defs(), -d: Bk.Def, -t: Tr.Defs(), h: {Lp.drop(p, ds) == Con{d, t} : Tr.Defs()}) -> K.P2({List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Tr.Defs()}):
  match p ds:
    case 0n Nil{}:
      K.none.some(Bk.Def, K.P2({List.get(&2, Bk.Def, ds, 0n) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n, ds) == t : Tr.Defs()}), d, Equal.cong(Tr.Defs(), Maybe<&2, Bk.Def>, l => List.get(&2, Bk.Def, l, 0n), ds, Con{d, t}, h))
    case 1n++p Nil{}:
      K.none.some(Bk.Def, K.P2({List.get(&2, Bk.Def, ds, 1n+p) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(2n+p, ds) == t : Tr.Defs()}), d, Equal.cong(Tr.Defs(), Maybe<&2, Bk.Def>, l => List.get(&2, Bk.Def, l, 0n), ds, Con{d, t}, h))
    case 0n Con{+x, +r}:
      +h = h
      (Equal.cong(Tr.Defs(), Maybe<&2, Bk.Def>, l => List.get(&2, Bk.Def, l, 0n), ds, Con{d, t}, h), (%h : {Lp.drop(1n, ds) == Lp.drop(1n, _) : Tr.Defs()}; {==}))
    case 1n+p Con{_, r}:
      get.drop(p, r, d, t, h)

def held.at(+ds: Tr.Defs(), +p: Nat, -k: Tr.Name(), e: {Lv.Book.index(ds, k) == Some{p} : Maybe<&2, Nat>}, h: Held(ds, k)) -> La.Good<ds, p>:
  (+i, h) = h
  (ei, g) = h
  %K.some.inj(Nat, i, p, (%ei : {_ == Some{p} : Maybe<&2, Nat>}; e)) : La.Good<ds, _>
  g

def good.go(rest: Tr.Defs(), +ds: Tr.Defs(), +p: Nat, +n: K.Yes(F.Defs.are_new(ds, Nm.Trie.empty{})), +e: {Lp.drop(p, ds) == rest : Tr.Defs()}, a: All(Sl.Defs.names(rest), ds)) -> D.Defs.Good(ds, p, Lp.drop(p, ds)):
  match rest:
    case Nil{}:
      %Equal.sym(Tr.Defs(), Lp.drop(p, ds), rest, e) : D.Defs.Good(ds, p, _)
      Unit{}
    case Con{+d, +t}:
      (h, a) = a
      +z = get.drop(p, ds, d, t, e)
      +g = K.p2.fst({List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Tr.Defs()}, z)
      +et = K.p2.snd({List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Tr.Defs()}, z)
      Lp.defs_next(ds, p, held.at(ds, p, La.Def.name(d), distinct(ds, n)(p, d, g), h), good.go(t, ds, 1n+p, n, et, a))

def Good(+ds: Tr.Defs()) -> Type:
  Sigma<D.Defs.Good(ds, 0n, ds), _ => La.Defs.Distinct(ds)>

def book.good(+ds: Tr.Defs(), +n: K.Yes(F.Defs.are_new(ds, Nm.Trie.empty{})), a: All(Named(F.Groups.of(ds)), ds)) -> Good(ds):
  (good.go(ds, ds, 0n, n, {==}, (%named(ds) : All(_, ds); a)), distinct(ds, n))

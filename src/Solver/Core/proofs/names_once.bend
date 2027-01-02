import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ./solver_named.bend as Bo
import ./solver_names.bend as Ns
import ./solver_hints.bend as Hn
import ../../../Shared/proofs/split.bend as By

# Each name once
# ==============
#
# In a book where no name is there twice (V.Names.are_once of its own names), a name is the name of one def only.

def Defs() -> Data:
  List<&2, Bk.Def>

def Bytes() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Bytes()>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# no name of the book ds is there twice
def Twice(ds: Defs()) -> Type:
  @k: Bytes() -> {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool} -> {Nm.Trie.get(Bool, k, V.Names.of(Sl.Defs.names(ds))) == Some{True{}} : Maybe<&2, Bool>} -> Empty

def Once(+ds: Defs()) -> Data:
  Is(V.Names.are_once(Sl.Defs.names(ds), V.Names.of(Sl.Defs.names(ds))))

def once_has(b: Bool, +j: Bytes(), -rest: Names(), +t: Nm.Trie<Bool>, +k: Bytes(), -m: Maybe<&2, Bool>, eb: {Sd.Name.is_eq(j, k) == b : Bool}, em: {Nm.Trie.get(Bool, j, t) == m : Maybe<&2, Bool>},
  nm: {m == Some{True{}} : Maybe<&2, Bool>} -> Empty, hk: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool}, e: {Nm.Trie.get(Bool, k, t) == Some{True{}} : Maybe<&2, Bool>},
  go: {Th.Names.has(rest, k) == True{} : Bool} -> Empty) -> Empty:
  match b:
    case True{}:
      +ej = Np.name.eq(j, k, eb)
      nm(Equal.trans(Maybe<&2, Bool>, m, Nm.Trie.get(Bool, j, t), Some{b}, Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, j, t), m, em),
        (%Equal.sym(Bytes(), j, k, ej) : {Nm.Trie.get(Bool, _, t) == Some{b} : Maybe<&2, Bool>}; e)))
    case False{}:
      go(hk)

# a name of ks that is there once is no name with a True
def once_get(ks: Names(), +t: Nm.Trie<Bool>, +k: Bytes(), ho: Is(V.Names.are_once(ks, t)), hk: {Th.Names.has(ks, k) == True{} : Bool}, +e: {Nm.Trie.get(Bool, k, t) == Some{True{}} : Maybe<&2, Bool>}) -> Empty:
  match ks:
    case Nil{}:
      K.ff(Empty, hk)
    case Con{+j, +rest}:
      {\{Some: \{True: em2 => ho2 => K.ff(Empty, ho2); \{False: em2 => ho2 => once_has(Sd.Name.is_eq(j, k), j, rest, t, k, Some{False{}}, {==}, em2, x => K.ff(Empty, Equal.cong(Maybe<&2, Bool>, Bool, m3 => By.maybe(Bool, m3, m2 => Bool, False{}, b => b), Some{False{}}, Some{True{}}, x)), hk, e, h => once_get(rest, t, k, ho2, h, e)); \{}}}; \{None: em2 => ho2 => once_has(Sd.Name.is_eq(j, k), j, rest, t, k, None{}, {==}, em2, x => K.none.some(Bool, Empty, True{}, x), hk, e, h => once_get(rest, t, k, ho2, h, e)); \{}}} : @m4: Maybe<&2, Bool> -> @em2: {Nm.Trie.get(Bool, j, t) == m4 : Maybe<&2, Bool>} -> @ho2: Is(Bool.not(Maybe.is_some(&2, V.Misnamed, V.Name.twice(m4, j, V.Names.twice(rest, t))))) -> Empty}(Nm.Trie.get(Bool, j, t), {==}, ho)

def twice_here(+k: Bytes(), +rest: Names(), h: {Th.Names.has(rest, k) == True{} : Bool}) -> {Nm.Trie.get(Bool, k, V.Names.of(Con{k, rest})) == Some{True{}} : Maybe<&2, Bool>}:
  +s = V.Names.of(rest)
  Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, k, Some{Y.Marks.has(k, s)}, s)), Some{Y.Marks.has(k, s)}, Some{True{}}, Np.get.same(Bool, k, Some{Y.Marks.has(k, s)}, s),
    Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Y.Marks.has(k, s), True{}, Equal.trans(Bool, Y.Marks.has(k, s), Th.Names.has(rest, k), True{}, Bo.named(rest, k), h)))

def once_rest(+n: Bytes(), +rest: Names(), no: @k: Bytes() -> {Th.Names.has(Con{n, rest}, k) == True{} : Bool} -> {Nm.Trie.get(Bool, k, V.Names.of(Con{n, rest})) == Some{True{}} : Maybe<&2, Bool>} -> Empty) ->
  @k: Bytes() -> {Th.Names.has(rest, k) == True{} : Bool} -> {Nm.Trie.get(Bool, k, V.Names.of(rest)) == Some{True{}} : Maybe<&2, Bool>} -> Empty:
  +k => hk => +h => no(k, Ns.or.r(Sd.Name.is_eq(n, k), Th.Names.has(rest, k), hk), By.bool.of(Sd.Name.is_eq(k, n), b => {Nm.Trie.get(Bool, k, V.Names.of(Con{n, rest})) == Some{True{}} : Maybe<&2, Bool>}, eb => (+s = V.Names.of(rest); +ek = Np.name.eq(k, n, eb); +hn : {Nm.Trie.get(Bool, n, s) == Some{True{}} : Maybe<&2, Bool>} = (%ek : {Nm.Trie.get(Bool, _, s) == Some{True{}} : Maybe<&2, Bool>}; h); %Equal.sym(Bytes(), k, n, ek) : {Nm.Trie.get(Bool, _, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)) == Some{True{}} : Maybe<&2, Bool>}; %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)), Some{Y.Marks.has(n, s)}, Np.get.same(Bool, n, Some{Y.Marks.has(n, s)}, s)) : {_ == Some{True{}} : Maybe<&2, Bool>}; %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, s), Some{True{}}, hn) : {Some{Maybe.is_some(&2, Bool, _)} == Some{True{}} : Maybe<&2, Bool>}; {==}), eb => (+s = V.Names.of(rest); Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)), Nm.Trie.get(Bool, k, s), Some{True{}}, Np.get.other(Bool, k, n, Some{Y.Marks.has(n, s)}, s, eb), h))))

def has_at(r: Defs(), +b: Nat, +d: Bk.Def, g: {List.get(&2, Bk.Def, r, b) == Some{d} : Maybe<&2, Bk.Def>}) -> {Th.Names.has(Sl.Defs.names(r), L.Def.name(d)) == True{} : Bool}:
  match r b:
    case Nil{} _:
      K.none.some(Bk.Def, {Th.Names.has(r, L.Def.name(d)) == True{} : Bool}, d, g)
    case Con{+x, +rest} 0n:
      +n = L.Def.name(x)
      %Equal.sym(Bytes(), L.Def.name(d), n, Equal.sym(Bytes(), L.Def.name(x), L.Def.name(d), Equal.cong(Maybe<&2, Bk.Def>, Bytes(), m => By.maybe(Bk.Def, m, m2 => Bytes(), Nil{}, d2 => L.Def.name(d2)), Some{x}, Some{d}, g))) : {Th.Names.has(Con{n, Sl.Defs.names(rest)}, _) == True{} : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Th.Names.has(Sl.Defs.names(rest), n)) == True{} : Bool}
      {==}
    case Con{+x, +rest} 1n+b:
      Ns.or.r(Sd.Name.is_eq(L.Def.name(x), L.Def.name(d)), Th.Names.has(Sl.Defs.names(rest), L.Def.name(d)), has_at(rest, b, d, g))

def names_fill(ds: Defs(), +open: Names(), +world: List<&2, Bk.Term>) -> {Sl.Defs.names(D.Defs.fill(ds, open, world)) == Sl.Defs.names(ds) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, _, _}, +rest}:
      Equal.cong(Names(), Names(), r => Con{k, r}, Sl.Defs.names(D.Defs.fill(rest, open, world)), Sl.Defs.names(rest), names_fill(rest, open, world))

# in an instance that fits, no name of the filled book is there twice
def fill_once(i: D.Instance, +world: List<&2, Bk.Term>, hf: Sp.Fits(i)) -> Once(D.Instance.fill(i, world)):
  match i:
    case D.Instance{+ds, +open}:
      %Equal.sym(Names(), Sl.Defs.names(D.Defs.fill(ds, open, world)), Sl.Defs.names(ds), names_fill(ds, open, world)) : Is(V.Names.are_once(_, V.Names.of(_)))
      {\{D.Instance: +ds2 => +open2 => hf2 => (+names = Sp.Names.marked(D.Instance{ds2, open2}); +bad = V.Hints.bad(ds2, names); +l = List.length(&2, Bk.Def, ds2); K.and.l(V.Names.are_once(Sl.Defs.names(ds2), names), V.Index.fits(l), K.and.r(Bool.and(V.Hints.none(bad), V.Names.none(open2)), Bool.and(V.Names.are_once(Sl.Defs.names(ds2), names), V.Index.fits(l)), hf2))); \{}} : @i2: D.Instance -> @hf2: Sp.Fits(i2) -> Is(V.Names.are_once(Sl.Defs.names(Sl.Instance.book(i2)), Sp.Names.marked(i2)))}(i, hf)

# A name of the book
# ------------------

def count_none(ds: Defs(), +k: Bytes(), +h: {Th.Names.has(Sl.Defs.names(ds), k) == False{} : Bool}) -> {Sl.Defs.count(ds, k) == 0n : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, T, _, _}, +r}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Hn.or_no_l(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(r), k), h)) : {Sl.Defs.count.if(_, Sl.Defs.count(r, k)) == 0n : Nat}
      count_none(r, k, Hn.or_no_r(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(r), k), h))

# a name of a book in which no name is there twice is the name of one def
def twice_count(ds: Defs(), +k: Bytes(), hk: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}, no: Twice(ds)) -> {Sl.Defs.count(ds, k) == 1n : Nat}:
  match ds:
    case Nil{}:
      K.ff({0n == 1n : Nat}, hk)
    case Con{Bk.Def{+n, T, v, o}, +r}:
      {\{True: eb3 => hk2 => Equal.cong(Nat, Nat, m => 1n+m, Sl.Defs.count(r, k), 0n, By.bool.of(Th.Names.has(Sl.Defs.names(r), k), b2 => {Sl.Defs.count(r, k) == 0n : Nat}, eb2 => (+hr : {Th.Names.has(Sl.Defs.names(r), n) == True{} : Bool} = (%Equal.sym(Bytes(), n, k, Np.name.eq(n, k, eb3)) : {Th.Names.has(Sl.Defs.names(r), _) == True{} : Bool}; eb2); Empty.absurd({Sl.Defs.count(r, k) == 0n : Nat}, no(n, (%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), n)) == True{} : Bool}; {==}), twice_here(n, Sl.Defs.names(r), hr)))), eb2 => count_none(r, k, eb2))); \{False: eb3 => hk2 => twice_count(r, k, hk2, once_rest(n, Sl.Defs.names(r), no)); \{}}} : @b3: Bool -> @eb3: {Sd.Name.is_eq(n, k) == b3 : Bool} -> @hk2: {Bool.or(b3, Th.Names.has(Sl.Defs.names(r), k)) == True{} : Bool} -> {Sl.Defs.count.if(b3, Sl.Defs.count(r, k)) == 1n : Nat}}(Sd.Name.is_eq(n, k), {==}, hk)

def once_twice(+ds: Defs(), ho: Once(ds)) -> Twice(ds):
  +k => hk => e => once_get(Sl.Defs.names(ds), V.Names.of(Sl.Defs.names(ds)), k, ho, hk, e)

# THE ONE: a name of a book in which no name is there twice is the name of one def
def once_count(+ds: Defs(), +k: Bytes(), ho: Once(ds), hk: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Sl.Defs.count(ds, k) == 1n : Nat}:
  twice_count(ds, k, hk, once_twice(ds, ho))

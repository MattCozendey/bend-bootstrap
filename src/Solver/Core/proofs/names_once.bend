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
import ./ctx.bend as Ctx

# Each name once
# ==============
#
# In a book where no name is there twice (V.Names.are_once of its own names), a name is the name of one def only.

def Names() -> Data:
  List<&2, Ctx.Name()>

def name_of(m: Maybe<&2, Bk.Def>) -> Ctx.Name():
  match m:
    case Some{d}:
      L.Def.name(d)
    case None{}:
      Nil{}

def name_eq(-a: Bk.Def, -d: Bk.Def, h: {Some{a} == Some{d} : Maybe<&2, Bk.Def>}) -> {L.Def.name(d) == L.Def.name(a) : Ctx.Name()}:
  Equal.sym(Ctx.Name(), L.Def.name(a), L.Def.name(d), Equal.cong(Maybe<&2, Bk.Def>, Ctx.Name(), m => name_of(m), Some{a}, Some{d}, h))

def none_true(h: {None{} == Some{True{}} : Maybe<&2, Bool>}) -> Empty:
  K.none.some(Bool, Empty, True{}, h)

def bool_of(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case Some{b}:
      b
    case None{}:
      False{}

def false_true(h: {Some{False{}} == Some{True{}} : Maybe<&2, Bool>}) -> Empty:
  K.ff(Empty, Equal.cong(Maybe<&2, Bool>, Bool, m => bool_of(m), Some{False{}}, Some{True{}}, h))

# no name of the book ds is there twice
def Twice(ds: Ctx.Defs()) -> Type:
  @k: Ctx.Name() -> {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool} -> {Nm.Trie.get(Bool, k, V.Names.of(Sl.Defs.names(ds))) == Some{True{}} : Maybe<&2, Bool>} -> Empty

def Once(+ds: Ctx.Defs()) -> Data:
  Ctx.Is(V.Names.are_once(Sl.Defs.names(ds), V.Names.of(Sl.Defs.names(ds))))

def once_has(b: Bool, +j: Ctx.Name(), -rest: Names(), +t: Nm.Trie<Bool>, +k: Ctx.Name(), -m: Maybe<&2, Bool>, eb: {Sd.Name.is_eq(j, k) == b : Bool}, em: {Nm.Trie.get(Bool, j, t) == m : Maybe<&2, Bool>},
  nm: {m == Some{True{}} : Maybe<&2, Bool>} -> Empty, hk: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool}, e: {Nm.Trie.get(Bool, k, t) == Some{True{}} : Maybe<&2, Bool>},
  go: {Th.Names.has(rest, k) == True{} : Bool} -> Empty) -> Empty:
  match b:
    case True{}:
      +ej = Np.name.eq(j, k, eb)
      nm(Equal.trans(Maybe<&2, Bool>, m, Nm.Trie.get(Bool, j, t), Some{True{}}, Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, j, t), m, em),
        (%Equal.sym(Ctx.Name(), j, k, ej) : {Nm.Trie.get(Bool, _, t) == Some{True{}} : Maybe<&2, Bool>}; e)))
    case False{}:
      go(hk)

def once_name(m: Maybe<&2, Bool>, +j: Ctx.Name(), +rest: Names(), +t: Nm.Trie<Bool>, +k: Ctx.Name(), em: {Nm.Trie.get(Bool, j, t) == m : Maybe<&2, Bool>}, ho: Ctx.Is(Bool.not(Maybe.is_some(&2, V.Misnamed, V.Name.twice(m, j, V.Names.twice(rest, t))))),
  hk: {Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k)) == True{} : Bool}, e: {Nm.Trie.get(Bool, k, t) == Some{True{}} : Maybe<&2, Bool>},
  go: Ctx.Is(V.Names.are_once(rest, t)) -> {Th.Names.has(rest, k) == True{} : Bool} -> Empty) -> Empty:
  match m:
    case Some{True{}}:
      K.ff(Empty, ho)
    case Some{False{}}:
      once_has(Sd.Name.is_eq(j, k), j, rest, t, k, Some{False{}}, {==}, em, x => false_true(x), hk, e, h => go(ho, h))
    case None{}:
      once_has(Sd.Name.is_eq(j, k), j, rest, t, k, None{}, {==}, em, x => none_true(x), hk, e, h => go(ho, h))

# a name of ks that is there once is no name with a True
def once_get(ks: Names(), +t: Nm.Trie<Bool>, +k: Ctx.Name(), ho: Ctx.Is(V.Names.are_once(ks, t)), hk: {Th.Names.has(ks, k) == True{} : Bool}, +e: {Nm.Trie.get(Bool, k, t) == Some{True{}} : Maybe<&2, Bool>}) -> Empty:
  match ks:
    case Nil{}:
      K.ff(Empty, hk)
    case Con{+j, +rest}:
      once_name(Nm.Trie.get(Bool, j, t), j, rest, t, k, {==}, ho, hk, e, h2 => hk2 => once_get(rest, t, k, h2, hk2, e))

def twice_here(+k: Ctx.Name(), +rest: Names(), h: {Th.Names.has(rest, k) == True{} : Bool}) -> {Nm.Trie.get(Bool, k, V.Names.of(Con{k, rest})) == Some{True{}} : Maybe<&2, Bool>}:
  +s = V.Names.of(rest)
  Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, k, Some{Y.Marks.has(k, s)}, s)), Some{Y.Marks.has(k, s)}, Some{True{}}, Np.get.same(Bool, k, Some{Y.Marks.has(k, s)}, s),
    Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Y.Marks.has(k, s), True{}, Equal.trans(Bool, Y.Marks.has(k, s), Th.Names.has(rest, k), True{}, Bo.named(rest, k), h)))

def twice_if(b: Bool, +n: Ctx.Name(), +rest: Names(), +k: Ctx.Name(), eb: {Sd.Name.is_eq(k, n) == b : Bool}, h: {Nm.Trie.get(Bool, k, V.Names.of(rest)) == Some{True{}} : Maybe<&2, Bool>}) ->
  {Nm.Trie.get(Bool, k, V.Names.of(Con{n, rest})) == Some{True{}} : Maybe<&2, Bool>}:
  match b:
    case True{}:
      +s = V.Names.of(rest)
      +ek = Np.name.eq(k, n, eb)
      +hn : {Nm.Trie.get(Bool, n, s) == Some{True{}} : Maybe<&2, Bool>} = (%ek : {Nm.Trie.get(Bool, _, s) == Some{True{}} : Maybe<&2, Bool>}; h)
      %Equal.sym(Ctx.Name(), k, n, ek) : {Nm.Trie.get(Bool, _, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)) == Some{True{}} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)), Some{Y.Marks.has(n, s)}, Np.get.same(Bool, n, Some{Y.Marks.has(n, s)}, s)) : {_ == Some{True{}} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, s), Some{True{}}, hn) : {Some{Maybe.is_some(&2, Bool, _)} == Some{True{}} : Maybe<&2, Bool>}
      {==}
    case False{}:
      +s = V.Names.of(rest)
      Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)), Nm.Trie.get(Bool, k, s), Some{True{}}, Np.get.other(Bool, k, n, Some{Y.Marks.has(n, s)}, s, eb), h)

def once_rest(+n: Ctx.Name(), +rest: Names(), no: @k: Ctx.Name() -> {Th.Names.has(Con{n, rest}, k) == True{} : Bool} -> {Nm.Trie.get(Bool, k, V.Names.of(Con{n, rest})) == Some{True{}} : Maybe<&2, Bool>} -> Empty) ->
  @k: Ctx.Name() -> {Th.Names.has(rest, k) == True{} : Bool} -> {Nm.Trie.get(Bool, k, V.Names.of(rest)) == Some{True{}} : Maybe<&2, Bool>} -> Empty:
  +k => hk => h => no(k, Ns.or.r(Sd.Name.is_eq(n, k), Th.Names.has(rest, k), hk), twice_if(Sd.Name.is_eq(k, n), n, rest, k, {==}, h))

def has_at(r: Ctx.Defs(), +b: Nat, +d: Bk.Def, g: {List.get(&2, Bk.Def, r, b) == Some{d} : Maybe<&2, Bk.Def>}) -> {Th.Names.has(Sl.Defs.names(r), L.Def.name(d)) == True{} : Bool}:
  match r b:
    case Nil{} _:
      K.none.some(Bk.Def, {Th.Names.has(Nil{}, L.Def.name(d)) == True{} : Bool}, d, g)
    case Con{+x, +rest} 0n:
      +n = L.Def.name(x)
      %Equal.sym(Ctx.Name(), L.Def.name(d), n, name_eq(x, d, g)) : {Th.Names.has(Con{n, Sl.Defs.names(rest)}, _) == True{} : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Th.Names.has(Sl.Defs.names(rest), n)) == True{} : Bool}
      {==}
    case Con{+x, +rest} 1n+b:
      Ns.or.r(Sd.Name.is_eq(L.Def.name(x), L.Def.name(d)), Th.Names.has(Sl.Defs.names(rest), L.Def.name(d)), has_at(rest, b, d, g))

# two defs with one name are one def
def uniq(ds: Ctx.Defs(), +a: Nat, +b: Nat, -k: Ctx.Name(), ga: Sp.Def.At<ds, a, k>, gb: Sp.Def.At<ds, b, k>, no: Twice(ds)) -> {a == b : Nat}:
  match ds a b ga gb:
    case Nil{} _ _ Sp.Def.At{d, g, _} _:
      K.none.some(Bk.Def, {a == b : Nat}, d, g)
    case Con{x, r} 0n 0n _ _:
      {==}
    case Con{+x, +r} 0n 1n+b Sp.Def.At{d, g, na} Sp.Def.At{d2, g2, nb}:
      +n = L.Def.name(x)
      +hx : {L.Def.name(x) == k : Ctx.Name()} = Equal.trans(Ctx.Name(), L.Def.name(x), L.Def.name(d), k, Equal.sym(Ctx.Name(), L.Def.name(d), L.Def.name(x), name_eq(x, d, g)), na)
      +hr : {Th.Names.has(Sl.Defs.names(r), n) == True{} : Bool} = (%Equal.sym(Ctx.Name(), L.Def.name(x), k, hx) : {Th.Names.has(Sl.Defs.names(r), _) == True{} : Bool}; (%nb : {Th.Names.has(Sl.Defs.names(r), _) == True{} : Bool}; has_at(r, b, d2, g2)))
      Empty.absurd({0n == 1n+b : Nat}, no(n, (%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), n)) == True{} : Bool}; {==}), twice_here(n, Sl.Defs.names(r), hr)))
    case Con{+x, +r} 1n+a 0n Sp.Def.At{d2, g2, nb} Sp.Def.At{d, g, na}:
      +n = L.Def.name(x)
      +hx : {L.Def.name(x) == k : Ctx.Name()} = Equal.trans(Ctx.Name(), L.Def.name(x), L.Def.name(d), k, Equal.sym(Ctx.Name(), L.Def.name(d), L.Def.name(x), name_eq(x, d, g)), na)
      +hr : {Th.Names.has(Sl.Defs.names(r), n) == True{} : Bool} = (%Equal.sym(Ctx.Name(), L.Def.name(x), k, hx) : {Th.Names.has(Sl.Defs.names(r), _) == True{} : Bool}; (%nb : {Th.Names.has(Sl.Defs.names(r), _) == True{} : Bool}; has_at(r, a, d2, g2)))
      Empty.absurd({1n+a == 0n : Nat}, no(n, (%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), n)) == True{} : Bool}; {==}), twice_here(n, Sl.Defs.names(r), hr)))
    case Con{+x, +r} 1n+a 1n+b Sp.Def.At{d, g, na} Sp.Def.At{d2, g2, nb}:
      Equal.cong(Nat, Nat, m => 1n+m, a, b, uniq(r, a, b, k, Sp.Def.At{d, g, na}, Sp.Def.At{d2, g2, nb}, once_rest(L.Def.name(x), Sl.Defs.names(r), no)))

def fits_once(i: D.Instance, hf: Sp.Fits(i)) -> Ctx.Is(V.Names.are_once(Sl.Defs.names(Sl.Instance.book(i)), Sp.Names.marked(i))):
  match i:
    case D.Instance{+ds, +open}:
      +names = Sp.Names.marked(D.Instance{ds, open})
      +bad = V.Hints.bad(ds, names)
      +l = List.length(&2, Bk.Def, ds)
      K.and.l(V.Names.are_once(Sl.Defs.names(ds), names), V.Index.fits(l), K.and.r(Bool.and(V.Hints.none(bad), V.Names.none(open)), Bool.and(V.Names.are_once(Sl.Defs.names(ds), names), V.Index.fits(l)), hf))

def names_fill(ds: Ctx.Defs(), +open: Names(), +world: List<&2, Bk.Term>) -> {Sl.Defs.names(D.Defs.fill(ds, open, world)) == Sl.Defs.names(ds) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Equal.cong(Names(), Names(), r => Con{k, r}, Sl.Defs.names(D.Defs.fill(rest, open, world)), Sl.Defs.names(rest), names_fill(rest, open, world))

# in an instance that fits, no name of the filled book is there twice
def fill_once(i: D.Instance, +world: List<&2, Bk.Term>, hf: Sp.Fits(i)) -> Once(D.Instance.fill(i, world)):
  match i:
    case D.Instance{+ds, +open}:
      %Equal.sym(Names(), Sl.Defs.names(D.Defs.fill(ds, open, world)), Sl.Defs.names(ds), names_fill(ds, open, world)) : Ctx.Is(V.Names.are_once(_, V.Names.of(_)))
      fits_once(D.Instance{ds, open}, hf)

# A name of the book
# ------------------

def count_none(ds: Ctx.Defs(), +k: Ctx.Name(), +h: {Th.Names.has(Sl.Defs.names(ds), k) == False{} : Bool}) -> {Sl.Defs.count(ds, k) == 0n : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, T, v, o}, +r}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Hn.or_no_l(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(r), k), h)) : {Sl.Defs.count.if(_, Sl.Defs.count(r, k)) == 0n : Nat}
      count_none(r, k, Hn.or_no_r(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(r), k), h))

def count_here(b: Bool, +n: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Ctx.Defs(), +k: Ctx.Name(), +ek: {n == k : Ctx.Name()}, eb: {Th.Names.has(Sl.Defs.names(r), k) == b : Bool}, no: Twice(Con{Bk.Def{n, T, v, o}, r})) ->
  {Sl.Defs.count(r, k) == 0n : Nat}:
  match b:
    case True{}:
      +hr : {Th.Names.has(Sl.Defs.names(r), n) == True{} : Bool} = (%Equal.sym(Ctx.Name(), n, k, ek) : {Th.Names.has(Sl.Defs.names(r), _) == True{} : Bool}; eb)
      Empty.absurd({Sl.Defs.count(r, k) == 0n : Nat}, no(n, (%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), n)) == True{} : Bool}; {==}), twice_here(n, Sl.Defs.names(r), hr)))
    case False{}:
      count_none(r, k, eb)

def count_if(b: Bool, +n: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Ctx.Defs(), +k: Ctx.Name(), eb: {Sd.Name.is_eq(n, k) == b : Bool}, hk: {Bool.or(b, Th.Names.has(Sl.Defs.names(r), k)) == True{} : Bool},
  no: Twice(Con{Bk.Def{n, T, v, o}, r}), go: {Th.Names.has(Sl.Defs.names(r), k) == True{} : Bool} -> Twice(r) -> {Sl.Defs.count(r, k) == 1n : Nat}) -> {Sl.Defs.count.if(b, Sl.Defs.count(r, k)) == 1n : Nat}:
  match b:
    case True{}:
      Equal.cong(Nat, Nat, m => 1n+m, Sl.Defs.count(r, k), 0n, count_here(Th.Names.has(Sl.Defs.names(r), k), n, T, v, o, r, k, Np.name.eq(n, k, eb), {==}, no))
    case False{}:
      go(hk, once_rest(n, Sl.Defs.names(r), no))

# a name of a book in which no name is there twice is the name of one def
def twice_count(ds: Ctx.Defs(), +k: Ctx.Name(), hk: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}, no: Twice(ds)) -> {Sl.Defs.count(ds, k) == 1n : Nat}:
  match ds:
    case Nil{}:
      K.ff({0n == 1n : Nat}, hk)
    case Con{Bk.Def{+n, T, v, o}, +r}:
      count_if(Sd.Name.is_eq(n, k), n, T, v, o, r, k, {==}, hk, no, h => n2 => twice_count(r, k, h, n2))

def once_twice(+ds: Ctx.Defs(), ho: Once(ds)) -> Twice(ds):
  +k => hk => e => once_get(Sl.Defs.names(ds), V.Names.of(Sl.Defs.names(ds)), k, ho, hk, e)

# THE ONE: a name of a book in which no name is there twice is the name of one def
def once_count(+ds: Ctx.Defs(), +k: Ctx.Name(), ho: Once(ds), hk: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Sl.Defs.count(ds, k) == 1n : Nat}:
  twice_count(ds, k, hk, once_twice(ds, ho))

# the def at an index has its name once
def at_count(+ds: Ctx.Defs(), +j: Nat, +k: Ctx.Name(), ho: Once(ds), at: Sp.Def.At<ds, j, k>) -> {Sl.Defs.count(ds, k) == 1n : Nat}:
  match at:
    case Sp.Def.At{+d, g, nm}:
      once_count(ds, k, ho, (%nm : {Th.Names.has(Sl.Defs.names(ds), _) == True{} : Bool}; has_at(ds, j, d, g)))

# in an instance that fits, the def at an index of the filled book has its name once
def fill_count(+i: D.Instance, +world: List<&2, Bk.Term>, +hf: Sp.Fits(i), +j: Nat, +k: Ctx.Name(), at: Sp.Def.At<D.Instance.fill(i, world), j, k>) -> {Sl.Defs.count(D.Instance.fill(i, world), k) == 1n : Nat}:
  at_count(D.Instance.fill(i, world), j, k, fill_once(i, world, hf), at)

# Build: the laws of Prims hold for its map of defs
# =================================================
#
# Build keeps the defs without their types. Prims.at reads bodies only, so it says
# the same for the map of the whole defs, which the laws of Prims speak of.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Prims/impl.bend as Pm
import ../../Prims/spec.bend as Ps
import ../impl.bend as Bd
import ./kit.bend as K
import ../../../Shared/proofs/split.bend as By

# the defs of a book by name, as they are; the first def of a name counts
def Defs.whole(ds: List<&2, Bk.Def>) -> Nm.Trie<Bk.Def>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{Bk.Def{+k, t, v, o}, rest}:
      Nm.Trie.set(Bk.Def, k, Some{Bk.Def{k, t, v, o}}, Defs.whole(rest))

def Maybe.core(d: Maybe<&2, Bk.Def>) -> Maybe<&2, Bk.Def>:
  match d:
    case Some{d0}:
      Some{Bd.Def.core(d0)}
    case None{}:
      d

# each def of the one map is the core of that of the other one
def core.get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Maybe.core(Nm.Trie.get(Bk.Def, k, Defs.whole(ds))) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{Bk.Def{j, t, v, o}, rest})) == Maybe.core(Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(j, k, e) : {Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{Bk.Def{j, t, v, o}, rest})) == Maybe.core(Nm.Trie.get(Bk.Def, _, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) : Maybe<&2, Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Con{Bk.Def{j, t, v, o}, rest})), Some{Bd.Def.core(Bk.Def{j, t, v, o})}, Np.get.same(Bk.Def, j, Some{Bd.Def.core(Bk.Def{j, t, v, o})}, Bd.Defs.of(rest))) : {_ == Maybe.core(Nm.Trie.get(Bk.Def, j, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) : Maybe<&2, Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Defs.whole(Con{Bk.Def{j, t, v, o}, rest})), Some{Bk.Def{j, t, v, o}}, Np.get.same(Bk.Def, j, Some{Bk.Def{j, t, v, o}}, Defs.whole(rest))) : {Some{Bd.Def.core(Bk.Def{j, t, v, o})} == Maybe.core(_) : Maybe<&2, Bk.Def>}; {==}), +e => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{Bk.Def{j, t, v, o}, rest})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), Np.get.other(Bk.Def, k, j, Some{Bd.Def.core(Bk.Def{j, t, v, o})}, Bd.Defs.of(rest), Np.name.sym(j, k, e))) : {_ == Maybe.core(Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) : Maybe<&2, Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest})), Nm.Trie.get(Bk.Def, k, Defs.whole(rest)), Np.get.other(Bk.Def, k, j, Some{Bk.Def{j, t, v, o}}, Defs.whole(rest), Np.name.sym(j, k, e))) : {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)) == Maybe.core(_) : Maybe<&2, Bk.Def>}; core.get(rest, k)))

def fit.same(+px: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Pm.Def.fit(px, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), k) == Pm.Def.fit(px, Nm.Trie.get(Bk.Def, k, Defs.whole(ds)), k) : Maybe<&2, Pm.Fit>}:
  %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Maybe.core(Nm.Trie.get(Bk.Def, k, Defs.whole(ds))), core.get(ds, k)) :
    {Pm.Def.fit(px, _, k) == Pm.Def.fit(px, Nm.Trie.get(Bk.Def, k, Defs.whole(ds)), k) : Maybe<&2, Pm.Fit>}
  {\{Some: \{Bk.Def: _ => _ => _ => _ => {==}; \{}}; \{None: {==}; \{}}} : @d2: Maybe<&2, Bk.Def> -> {Pm.Def.fit(px, Maybe.core(d2), k) == Pm.Def.fit(px, d2, k) : Maybe<&2, Pm.Fit>}}(Nm.Trie.get(Bk.Def, k, Defs.whole(ds)))

def are.same(+px: List<&2, Word(8n)>, n: Nat, us: List<&2, Pm.Prim>, cs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> {Pm.Prims.are(px, n, Bd.Defs.of(ds), us, cs) == Pm.Prims.are(px, n, Defs.whole(ds), us, cs) : Bool}:
  match n us cs:
    case 0n Nil{} Nil{}:
      {==}
    case 0n Nil{} Con{_, _}:
      {==}
    case 0n Con{_, _} Nil{}:
      {==}
    case 0n Con{_, _} Con{_, _}:
      {==}
    case 1n+m Nil{} Nil{}:
      {==}
    case 1n+m Nil{} Con{_, _}:
      {==}
    case 1n+m Con{_, _} Nil{}:
      {==}
    case 1n++m Con{+p, +us2} Con{+c, +rest}:
      %fit.same(px, ds, c) :
        {Pm.Bool.all(Pm.Fit.is(Pm.Def.fit(px, Nm.Trie.get(Bk.Def, c, Bd.Defs.of(ds)), c), p, vs => es => Pm.Prims.are(px, m, Bd.Defs.of(ds), vs, es)), x => Pm.Prims.are(px, 1n+m, Bd.Defs.of(ds), us2, rest)) ==
          Pm.Bool.all(Pm.Fit.is(_, p, vs => es => Pm.Prims.are(px, m, Defs.whole(ds), vs, es)), x => Pm.Prims.are(px, 1n+m, Defs.whole(ds), us2, rest)) : Bool}
      {\{Some: \{Pm.Fit: +q => +vs2 => +cs2 => K.cong2(Bool, Bool, Bool, a => b => Pm.Bool.all(Pm.Bool.all(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)), x2 => a), y => b), Pm.Prims.are(px, m, Bd.Defs.of(ds), vs2, cs2), Pm.Prims.are(px, m, Defs.whole(ds), vs2, cs2), Pm.Prims.are(px, 1n+m, Bd.Defs.of(ds), us2, rest), Pm.Prims.are(px, 1n+m, Defs.whole(ds), us2, rest), are.same(px, m, vs2, cs2, ds), are.same(px, 1n+m, us2, rest, ds)); \{}}; \{None: {==}; \{}}} : @f2: Maybe<&2, Pm.Fit> -> {Pm.Bool.all(Pm.Fit.is(f2, p, vs3 => ds3 => Pm.Prims.are(px, m, Bd.Defs.of(ds), vs3, ds3)), x3 => Pm.Prims.are(px, 1n+m, Bd.Defs.of(ds), us2, rest)) == Pm.Bool.all(Pm.Fit.is(f2, p, vs3 => ds3 => Pm.Prims.are(px, m, Defs.whole(ds), vs3, ds3)), x3 => Pm.Prims.are(px, 1n+m, Defs.whole(ds), us2, rest)) : Bool}}(Pm.Def.fit(px, Nm.Trie.get(Bk.Def, c, Bd.Defs.of(ds)), c))

def whole.get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Ps.Defs.first(Nm.Trie.get(Bk.Def, k, Defs.whole(ds))) == El.Book.get(ds, k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => {Ps.Defs.first(Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) == El.Book.get(Con{Bk.Def{j, t, v, o}, rest}, k) : Maybe<Bk.Def>}, +e => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, e) : {Ps.Defs.first(Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) == El.Book.get.if(_, Bk.Def{j, t, v, o}, El.Book.get(rest, k)) : Maybe<Bk.Def>}; %Np.name.eq(j, k, e) : {Ps.Defs.first(Nm.Trie.get(Bk.Def, _, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) == Some{Bk.Def{j, t, v, o}} : Maybe<Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Defs.whole(Con{Bk.Def{j, t, v, o}, rest})), Some{Bk.Def{j, t, v, o}}, Np.get.same(Bk.Def, j, Some{Bk.Def{j, t, v, o}}, Defs.whole(rest))) : {Ps.Defs.first(_) == Some{Bk.Def{j, t, v, o}} : Maybe<Bk.Def>}; {==}), +e => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, e) : {Ps.Defs.first(Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) == El.Book.get.if(_, Bk.Def{j, t, v, o}, El.Book.get(rest, k)) : Maybe<Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest})), Nm.Trie.get(Bk.Def, k, Defs.whole(rest)), Np.get.other(Bk.Def, k, j, Some{Bk.Def{j, t, v, o}}, Defs.whole(rest), Np.name.sym(j, k, e))) : {Ps.Defs.first(_) == El.Book.get(rest, k) : Maybe<Bk.Def>}; whole.get(rest, k)))

def whole.at(ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> Ps.Holds.at(Defs.whole(ds), ds, ks):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{whole.get(ds, k), whole.at(rest, ds)}

# FACT: the map of the whole defs has the first def of each name
def whole.holds(+ds: List<&2, Bk.Def>) -> Ps.Holds(Defs.whole(ds), ds):
  +ks => whole.at(ks, ds)

# FACT: a def that Build takes for a primitive is one for the laws of Prims
def is.whole(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -p: Pm.Prim, h: Ps.Is(Bd.Defs.of(ds), k, p)) -> Ps.Is(Defs.whole(ds), k, p):
  Equal.trans(Maybe<&2, Pm.Prim>, Pm.Prims.at(Defs.whole(ds), k), Pm.Prims.at(Bd.Defs.of(ds), k), Some{p},
    Equal.sym(Maybe<&2, Pm.Prim>, Pm.Prims.at(Bd.Defs.of(ds), k), Pm.Prims.at(Defs.whole(ds), k), (%fit.same(Pm.Px.of(k), ds, k) : {Pm.Prims.at.px(Pm.Px.of(k), Bd.Defs.of(ds), k) == Pm.Px.check(Pm.Px.of(k), Pm.Fit.prim(_, us => cs => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), Defs.whole(ds), us, cs))) : Maybe<&2, Pm.Prim>}; Equal.cong(Maybe<&2, Pm.Prim>, Maybe<&2, Pm.Prim>, m => Pm.Px.check(Pm.Px.of(k), m), Pm.Fit.prim(Pm.Def.fit(Pm.Px.of(k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), k), us => cs => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), Bd.Defs.of(ds), us, cs)), Pm.Fit.prim(Pm.Def.fit(Pm.Px.of(k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), k), us => cs => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), Defs.whole(ds), us, cs)), {\{Some: \{Pm.Fit: +p2 => +us2 => +cs2 => Equal.cong(Bool, Maybe<&2, Pm.Prim>, b => Pm.Prim.if(b, p2), Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), Bd.Defs.of(ds), us2, cs2), Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), Defs.whole(ds), us2, cs2), are.same(Pm.Px.of(k), Pm.Prims.depth(), us2, cs2, ds)); \{}}; \{None: {==}; \{}}} : @f2: Maybe<&2, Pm.Fit> -> {Pm.Fit.prim(f2, us3 => cs3 => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), Bd.Defs.of(ds), us3, cs3)) == Pm.Fit.prim(f2, us3 => cs3 => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), Defs.whole(ds), us3, cs3)) : Maybe<&2, Pm.Prim>}}(Pm.Def.fit(Pm.Px.of(k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), k))))), h)

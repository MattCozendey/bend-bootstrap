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
import ../../Drive/proofs/terms.bend as Te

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
def core.get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Te.get.of(k, ds) == Maybe.core(Nm.Trie.get(Bk.Def, k, Defs.whole(ds))) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      +t1: Bk.Def = Bk.Def{j, t, v, o}
      +t5 = Bd.Def.core(t1)
      -t3 = Bd.Defs.of(Con{t1, rest})
      -t2 = Defs.whole(Con{t1, rest})
      -t4 = Nm.Trie.get(Bk.Def, k, t2)
      By.bool.of(Sd.Name.is_eq(j, k), b => {Nm.Trie.get(Bk.Def, k, t3) == Maybe.core(t4) : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(j, k, e) : {Nm.Trie.get(Bk.Def, _, t3) == Maybe.core(Nm.Trie.get(Bk.Def, _, t2)) : Maybe<&2, Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, t3), Some{t5}, Np.get.same(Bk.Def, j, Some{t5}, Bd.Defs.of(rest))) : {_ == Maybe.core(Nm.Trie.get(Bk.Def, j, t2)) : Maybe<&2, Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, t2), Some{t1}, Np.get.same(Bk.Def, j, Some{t1}, Defs.whole(rest))) : {Some{t5} == Maybe.core(_) : Maybe<&2, Bk.Def>}; {==}), +e => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t3), Te.get.of(k, rest), Np.get.other(Bk.Def, k, j, Some{t5}, Bd.Defs.of(rest), Np.name.sym(j, k, e))) : {_ == Maybe.core(t4) : Maybe<&2, Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, t4, Nm.Trie.get(Bk.Def, k, Defs.whole(rest)), Np.get.other(Bk.Def, k, j, Some{t1}, Defs.whole(rest), Np.name.sym(j, k, e))) : {Te.get.of(k, rest) == Maybe.core(_) : Maybe<&2, Bk.Def>}; core.get(rest, k)))

def fit.same(+px: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Pm.Def.fit(px, Te.get.of(k, ds), k) == Pm.Def.fit(px, Nm.Trie.get(Bk.Def, k, Defs.whole(ds)), k) : Maybe<&2, Pm.Fit>}:
  +t1 = Nm.Trie.get(Bk.Def, k, Defs.whole(ds))
  %Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), Maybe.core(t1), core.get(ds, k)) :
    {Pm.Def.fit(px, _, k) == Pm.Def.fit(px, t1, k) : Maybe<&2, Pm.Fit>}
  {\{Some: \{Bk.Def: _ => _ => _ => _ => {==}; \{}}; \{None: {==}; \{}}} : @d2: Maybe<&2, Bk.Def> -> {Pm.Def.fit(px, Maybe.core(d2), k) == Pm.Def.fit(px, d2, k) : Maybe<&2, Pm.Fit>}}(t1)

def are.same(+px: List<&2, Word(8n)>, n: Nat, us: List<&2, Pm.Prim>, cs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> {Pm.Prims.are(px, n, Bd.Defs.of(ds), us, cs) == Pm.Prims.are(px, n, Defs.whole(ds), us, cs) : Bool}:
  match n us cs:
    case _ Nil{} Nil{}:
      {==}
    case _ Nil{} Con{_, _}:
      {==}
    case _ Con{_, _} Nil{}:
      {==}
    case 0n Con{_, _} Con{_, _}:
      {==}
    case 1n++m Con{+p, +us2} Con{+c, +rest}:
      -t2 = Pm.Prims.are(px, 1n+m, Defs.whole(ds), us2, rest)
      -t1 = Pm.Prims.are(px, 1n+m, Bd.Defs.of(ds), us2, rest)
      %fit.same(px, ds, c) :
        {Sd.Bool.then(Pm.Fit.is(Pm.Def.fit(px, Te.get.of(c, ds), c), p, vs => es => Pm.Prims.are(px, m, Bd.Defs.of(ds), vs, es)), x => t1) ==
          Sd.Bool.then(Pm.Fit.is(_, p, vs => es => Pm.Prims.are(px, m, Defs.whole(ds), vs, es)), x => t2) : Bool}
      {\{Some: \{Pm.Fit: q => +vs2 => +cs2 => K.cong2(Bool, Bool, Bool, a => b => Sd.Bool.then(Sd.Bool.then(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)), x2 => a), y => b), Pm.Prims.are(px, m, Bd.Defs.of(ds), vs2, cs2), Pm.Prims.are(px, m, Defs.whole(ds), vs2, cs2), t1, t2, are.same(px, m, vs2, cs2, ds), are.same(px, 1n+m, us2, rest, ds)); \{}}; \{None: {==}; \{}}} : @f2: Maybe<&2, Pm.Fit> -> {Sd.Bool.then(Pm.Fit.is(f2, p, vs3 => ds3 => Pm.Prims.are(px, m, Bd.Defs.of(ds), vs3, ds3)), x3 => t1) == Sd.Bool.then(Pm.Fit.is(f2, p, vs3 => ds3 => Pm.Prims.are(px, m, Defs.whole(ds), vs3, ds3)), x3 => t2) : Bool}}(Pm.Def.fit(px, Te.get.of(c, ds), c))

def whole.get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Ps.Defs.first(Nm.Trie.get(Bk.Def, k, Defs.whole(ds))) == El.Book.get(ds, k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      +t1: Bk.Def = Bk.Def{j, t, v, o}
      -t3 = Defs.whole(Con{t1, rest})
      -t2 = Nm.Trie.get(Bk.Def, k, t3)
      By.bool.of(Sd.Name.is_eq(j, k), b => {Ps.Defs.first(t2) == El.Book.get(Con{t1, rest}, k) : Maybe<Bk.Def>}, +e => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, e) : {Ps.Defs.first(t2) == El.Book.get.if(_, t1, El.Book.get(rest, k)) : Maybe<Bk.Def>}; %Np.name.eq(j, k, e) : {Ps.Defs.first(Nm.Trie.get(Bk.Def, _, t3)) == Some{t1} : Maybe<Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, t3), Some{t1}, Np.get.same(Bk.Def, j, Some{t1}, Defs.whole(rest))) : {Ps.Defs.first(_) == Some{t1} : Maybe<Bk.Def>}; {==}), +e => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, e) : {Ps.Defs.first(t2) == El.Book.get.if(_, t1, El.Book.get(rest, k)) : Maybe<Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, t2, Nm.Trie.get(Bk.Def, k, Defs.whole(rest)), Np.get.other(Bk.Def, k, j, Some{t1}, Defs.whole(rest), Np.name.sym(j, k, e))) : {Ps.Defs.first(_) == El.Book.get(rest, k) : Maybe<Bk.Def>}; whole.get(rest, k)))

def whole.at(ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> Ps.Holds.at(Defs.whole(ds), ds, ks):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{whole.get(ds, k), whole.at(rest, ds)}

# FACT: the map of the whole defs has the first def of each name
def whole.holds(+ds: List<&2, Bk.Def>) -> Ps.Holds(Defs.whole(ds), ds):
  ks => whole.at(ks, ds)

# FACT: a def that Build takes for a primitive is one for the laws of Prims
def is.whole(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -p: Pm.Prim, h: Ps.Is(Bd.Defs.of(ds), k, p)) -> Ps.Is(Defs.whole(ds), k, p):
  -t3 = Bd.Defs.of(ds)
  -t2 = Defs.whole(ds)
  +t1 = Pm.Def.fit(Pm.Px.of(k), Te.get.of(k, ds), k)
  %h : {Pm.Prims.at(t2, k) == _ : Maybe<&2, Pm.Prim>}
  Equal.sym(Maybe<&2, Pm.Prim>, Pm.Prims.at(t3, k), Pm.Prims.at(t2, k), (%fit.same(Pm.Px.of(k), ds, k) : {Pm.Prims.at.px(Pm.Px.of(k), t3, k) == Pm.Px.check(Pm.Px.of(k), Pm.Fit.prim(_, us => cs => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), t2, us, cs))) : Maybe<&2, Pm.Prim>}; Equal.cong(Maybe<&2, Pm.Prim>, Maybe<&2, Pm.Prim>, m => Pm.Px.check(Pm.Px.of(k), m), Pm.Fit.prim(t1, us => cs => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), t3, us, cs)), Pm.Fit.prim(t1, us => cs => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), t2, us, cs)), {\{Some: \{Pm.Fit: p2 => +us2 => +cs2 => (%are.same(Pm.Px.of(k), Pm.Prims.depth(), us2, cs2, ds) : {Pm.Prim.if(Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), t3, us2, cs2), p2) == Pm.Prim.if(_, p2) : Maybe<&2, Pm.Prim>}; {==}); \{}}; \{None: {==}; \{}}} : @f2: Maybe<&2, Pm.Fit> -> {Pm.Fit.prim(f2, us3 => cs3 => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), t3, us3, cs3)) == Pm.Fit.prim(f2, us3 => cs3 => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), t2, us3, cs3)) : Maybe<&2, Pm.Prim>}}(t1))))

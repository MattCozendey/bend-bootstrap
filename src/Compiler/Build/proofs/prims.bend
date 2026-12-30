# Build: the laws of Prims hold for its map of defs
# =================================================
#
# Build keeps the defs without their types. Prims.at reads bodies only, so it says
# the same for the map of the whole defs, which the laws of Prims speak of.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Prims/impl.bend as Pm
import ../../Prims/spec.bend as Ps
import ../impl.bend as Bd
import ./kit.bend as K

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
      None{}

# The two maps
# ------------

def core.if(b: Bool, +j: List<&2, Word(8n)>, +t: Bk.Term, +v: Bk.Term, +o: Bool, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool},
  ih: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)) == Maybe.core(Nm.Trie.get(Bk.Def, k, Defs.whole(rest))) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{Bk.Def{j, t, v, o}, rest})) == Maybe.core(Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{Bk.Def{j, t, v, o}, rest})) == Maybe.core(Nm.Trie.get(Bk.Def, _, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) : Maybe<&2, Bk.Def>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Con{Bk.Def{j, t, v, o}, rest})), Some{Bd.Def.core(Bk.Def{j, t, v, o})}, Np.get.same(Bk.Def, j, Some{Bd.Def.core(Bk.Def{j, t, v, o})}, Bd.Defs.of(rest))) :
        {_ == Maybe.core(Nm.Trie.get(Bk.Def, j, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) : Maybe<&2, Bk.Def>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Defs.whole(Con{Bk.Def{j, t, v, o}, rest})), Some{Bk.Def{j, t, v, o}}, Np.get.same(Bk.Def, j, Some{Bk.Def{j, t, v, o}}, Defs.whole(rest))) :
        {Some{Bd.Def.core(Bk.Def{j, t, v, o})} == Maybe.core(_) : Maybe<&2, Bk.Def>}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{Bk.Def{j, t, v, o}, rest})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), Np.get.other(Bk.Def, k, j, Some{Bd.Def.core(Bk.Def{j, t, v, o})}, Bd.Defs.of(rest), Np.name.sym(j, k, e))) :
        {_ == Maybe.core(Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) : Maybe<&2, Bk.Def>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest})), Nm.Trie.get(Bk.Def, k, Defs.whole(rest)), Np.get.other(Bk.Def, k, j, Some{Bk.Def{j, t, v, o}}, Defs.whole(rest), Np.name.sym(j, k, e))) :
        {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)) == Maybe.core(_) : Maybe<&2, Bk.Def>}
      ih

# each def of the one map is the core of that of the other one
def core.get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Maybe.core(Nm.Trie.get(Bk.Def, k, Defs.whole(ds))) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      core.if(Sd.Name.is_eq(j, k), j, t, v, o, rest, k, {==}, core.get(rest, k))

# Answers
# -------

def core.fit(+px: List<&2, Word(8n)>, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Pm.Def.fit(px, Maybe.core(d), k) == Pm.Def.fit(px, d, k) : Maybe<&2, Pm.Fit>}:
  match d:
    case Some{Bk.Def{_, _, _, _}}:
      {==}
    case None{}:
      {==}

def fit.same(+px: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Pm.Def.fit(px, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), k) == Pm.Def.fit(px, Nm.Trie.get(Bk.Def, k, Defs.whole(ds)), k) : Maybe<&2, Pm.Fit>}:
  %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Maybe.core(Nm.Trie.get(Bk.Def, k, Defs.whole(ds))), core.get(ds, k)) :
    {Pm.Def.fit(px, _, k) == Pm.Def.fit(px, Nm.Trie.get(Bk.Def, k, Defs.whole(ds)), k) : Maybe<&2, Pm.Fit>}
  core.fit(px, Nm.Trie.get(Bk.Def, k, Defs.whole(ds)), k)

def are.fit(+px: List<&2, Word(8n)>, f: Maybe<&2, Pm.Fit>, +p: Pm.Prim, +m: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +us: List<&2, Pm.Prim>, +rest: List<&2, List<&2, Word(8n)>>,
  ih: @+vs: List<&2, Pm.Prim> -> @+cs: List<&2, List<&2, Word(8n)>> -> {Pm.Prims.are(px, m, t, vs, cs) == Pm.Prims.are(px, m, u, vs, cs) : Bool}, r: {Pm.Prims.are(px, 1n+m, t, us, rest) == Pm.Prims.are(px, 1n+m, u, us, rest) : Bool}) ->
  {Pm.Bool.all(Pm.Fit.is(f, p, vs => ds => Pm.Prims.are(px, m, t, vs, ds)), x => Pm.Prims.are(px, 1n+m, t, us, rest)) == Pm.Bool.all(Pm.Fit.is(f, p, vs => ds => Pm.Prims.are(px, m, u, vs, ds)), x => Pm.Prims.are(px, 1n+m, u, us, rest)) : Bool}:
  match f:
    case Some{Pm.Fit{+q, +vs, +cs}}:
      Kt.cong2(Bool, Bool, Bool, a => b => Pm.Bool.all(Pm.Bool.all(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)), x => a), y => b),
        Pm.Prims.are(px, m, t, vs, cs), Pm.Prims.are(px, m, u, vs, cs), Pm.Prims.are(px, 1n+m, t, us, rest), Pm.Prims.are(px, 1n+m, u, us, rest), ih(vs, cs), r)
    case None{}:
      {==}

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
      are.fit(px, Pm.Def.fit(px, Nm.Trie.get(Bk.Def, c, Bd.Defs.of(ds)), c), p, m, Bd.Defs.of(ds), Defs.whole(ds), us2, rest, vs => es => are.same(px, m, vs, es, ds), are.same(px, 1n+m, us2, rest, ds))

def at.fit(+px: List<&2, Word(8n)>, f: Maybe<&2, Pm.Fit>, +ds: List<&2, Bk.Def>) ->
  {Pm.Fit.prim(f, us => cs => Pm.Prims.are(px, Pm.Prims.depth(), Bd.Defs.of(ds), us, cs)) == Pm.Fit.prim(f, us => cs => Pm.Prims.are(px, Pm.Prims.depth(), Defs.whole(ds), us, cs)) : Maybe<&2, Pm.Prim>}:
  match f:
    case Some{Pm.Fit{+p, +us, +cs}}:
      Equal.cong(Bool, Maybe<&2, Pm.Prim>, b => Pm.Prim.if(b, p), Pm.Prims.are(px, Pm.Prims.depth(), Bd.Defs.of(ds), us, cs), Pm.Prims.are(px, Pm.Prims.depth(), Defs.whole(ds), us, cs), are.same(px, Pm.Prims.depth(), us, cs, ds))
    case None{}:
      {==}

def at.px(+px: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Pm.Prims.at.px(px, Bd.Defs.of(ds), k) == Pm.Prims.at.px(px, Defs.whole(ds), k) : Maybe<&2, Pm.Prim>}:
  %fit.same(px, ds, k) : {Pm.Prims.at.px(px, Bd.Defs.of(ds), k) == Pm.Px.check(px, Pm.Fit.prim(_, us => cs => Pm.Prims.are(px, Pm.Prims.depth(), Defs.whole(ds), us, cs))) : Maybe<&2, Pm.Prim>}
  Equal.cong(Maybe<&2, Pm.Prim>, Maybe<&2, Pm.Prim>, m => Pm.Px.check(px, m),
    Pm.Fit.prim(Pm.Def.fit(px, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), k), us => cs => Pm.Prims.are(px, Pm.Prims.depth(), Bd.Defs.of(ds), us, cs)),
    Pm.Fit.prim(Pm.Def.fit(px, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), k), us => cs => Pm.Prims.are(px, Pm.Prims.depth(), Defs.whole(ds), us, cs)),
    at.fit(px, Pm.Def.fit(px, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), k), ds))

# FACT: Prims.at says the same for the two maps of a book
def at.same(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Pm.Prims.at(Bd.Defs.of(ds), k) == Pm.Prims.at(Defs.whole(ds), k) : Maybe<&2, Pm.Prim>}:
  at.px(Pm.Px.of(k), ds, k)

# The laws of Prims
# -----------------

def whole.if(b: Bool, +j: List<&2, Word(8n)>, +t: Bk.Term, +v: Bk.Term, +o: Bool, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool},
  ih: {Ps.Defs.first(Nm.Trie.get(Bk.Def, k, Defs.whole(rest))) == El.Book.get(rest, k) : Maybe<Bk.Def>}) ->
  {Ps.Defs.first(Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) == El.Book.get(Con{Bk.Def{j, t, v, o}, rest}, k) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, e) : {Ps.Defs.first(Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) == El.Book.get.if(_, Bk.Def{j, t, v, o}, El.Book.get(rest, k)) : Maybe<Bk.Def>}
      %Np.name.eq(j, k, e) : {Ps.Defs.first(Nm.Trie.get(Bk.Def, _, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) == Some{Bk.Def{j, t, v, o}} : Maybe<Bk.Def>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Defs.whole(Con{Bk.Def{j, t, v, o}, rest})), Some{Bk.Def{j, t, v, o}}, Np.get.same(Bk.Def, j, Some{Bk.Def{j, t, v, o}}, Defs.whole(rest))) :
        {Ps.Defs.first(_) == Some{Bk.Def{j, t, v, o}} : Maybe<Bk.Def>}
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, e) : {Ps.Defs.first(Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest}))) == El.Book.get.if(_, Bk.Def{j, t, v, o}, El.Book.get(rest, k)) : Maybe<Bk.Def>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Defs.whole(Con{Bk.Def{j, t, v, o}, rest})), Nm.Trie.get(Bk.Def, k, Defs.whole(rest)), Np.get.other(Bk.Def, k, j, Some{Bk.Def{j, t, v, o}}, Defs.whole(rest), Np.name.sym(j, k, e))) :
        {Ps.Defs.first(_) == El.Book.get(rest, k) : Maybe<Bk.Def>}
      ih

def whole.get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Ps.Defs.first(Nm.Trie.get(Bk.Def, k, Defs.whole(ds))) == El.Book.get(ds, k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      whole.if(Sd.Name.is_eq(j, k), j, t, v, o, rest, k, {==}, whole.get(rest, k))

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
    Equal.sym(Maybe<&2, Pm.Prim>, Pm.Prims.at(Bd.Defs.of(ds), k), Pm.Prims.at(Defs.whole(ds), k), at.same(ds, k)), h)

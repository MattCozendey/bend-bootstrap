# The names of a first link
# =========================
#
# The linker asks a trie of indexes if a name came before, the fresh build asks its places. Both say the same.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../shared/place.bend as Pl
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cells_row.bend as R
import ./first_row.bend as Fi

def Key() -> Data:
  List<&2, Word(8n)>

# both have the same names
type Sync<-p: Pl.Places, -t: R.Names()> is Data:
  Sync.none{ps: {Pl.Places.none() == p : Pl.Places}, keys: {Nm.Trie.empty{} == t : R.Names()}}
  Sync.add{q: Pl.Places, s: R.Names(), j: Key(), n: U32, i: Nat, prev: Sync<q, s>, ps: {Pl.Places.add(q, j, n) == p : Pl.Places}, keys: {Nm.Trie.set(Nat, j, Some{i}, s) == t : R.Names()}}

def Same(-p: Pl.Places, -t: R.Names(), -k: Key()) -> Data:
  {Maybe.is_none(&2, Nat, Pl.Places.slot(p, k)) == Maybe.is_none(&2, Nat, Nm.Trie.get(Nat, k, t)) : Bool}

def same.add(b: Bool, p: Pl.Places, +t: R.Names(), +k: Key(), +j: Key(), +n: U32, +i: Nat, +e: {Sd.Name.is_eq(k, j) == b : Bool}, h: Same(p, t, k)) ->
  Same(Pl.Places.add(p, j, n), Nm.Trie.set(Nat, j, Some{i}, t), k):
  match b p:
    case True{} Pl.Places{+ks, +s}:
      +c = Pl.Sums.count(s)
      %Equal.sym(Key(), k, j, Np.name.eq(k, j, e)) : Same(Pl.Places.add(Pl.Places{ks, s}, j, n), Nm.Trie.set(Nat, j, Some{i}, t), _)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, j, Nm.Trie.set(Nat, j, Some{c}, ks)), Some{c}, Np.get.same(Nat, j, Some{c}, ks)) :
        {Maybe.is_none(&2, Nat, _) == Maybe.is_none(&2, Nat, Nm.Trie.get(Nat, j, Nm.Trie.set(Nat, j, Some{i}, t))) : Bool}
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, j, Nm.Trie.set(Nat, j, Some{i}, t)), Some{i}, Np.get.same(Nat, j, Some{i}, t)) : {False{} == Maybe.is_none(&2, Nat, _) : Bool}
      {==}
    case False{} Pl.Places{+ks, +s}:
      +c = Pl.Sums.count(s)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{c}, ks)), Nm.Trie.get(Nat, k, ks), Np.get.other(Nat, k, j, Some{c}, ks, e)) :
        {Maybe.is_none(&2, Nat, _) == Maybe.is_none(&2, Nat, Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{i}, t))) : Bool}
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{i}, t)), Nm.Trie.get(Nat, k, t), Np.get.other(Nat, k, j, Some{i}, t, e)) :
        {Maybe.is_none(&2, Nat, Nm.Trie.get(Nat, k, ks)) == Maybe.is_none(&2, Nat, _) : Bool}
      h

def sync.same(-p: Pl.Places, -t: R.Names(), +k: Key(), h: Sync<p, t>) -> Same(p, t, k):
  match h:
    case Sync.none{a, b}:
      %a : Same(_, t, k)
      %b : Same(Pl.Places.none(), _, k)
      {==}
    case Sync.add{+q, +s, +j, +n, +i, prev, a, b}:
      %a : Same(_, t, k)
      %b : Same(Pl.Places.add(q, j, n), _, k)
      same.add(Sd.Name.is_eq(k, j), q, s, k, j, n, i, {==}, sync.same(q, s, k, prev))

def unique.if(b: Bool, +x: Maybe<&2, Pl.Places>, +r: Bool, h: {Maybe.is_some(&2, Pl.Places, x) == r : Bool}) ->
  {Maybe.is_some(&2, Pl.Places, Ct.If(~Maybe<&2, Pl.Places>, b, u => x, u => None{})) == (b && r) : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

# FACT: no name comes twice for the one exactly when none does for the other
def unique.is(bs: Fi.Bodies(), +p: Pl.Places, +t: R.Names(), +j: Nat, +h: Sync<p, t>) -> {Maybe.is_some(&2, Pl.Places, Lk.Bodies.unique(bs, p)) == Fi.Free(bs, t, j) : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +k = Lk.Body.key(b)
      +n = Lk.Body.size(b)
      +m = Nat.add(j, Rl.Body.pieces(b))
      +t1 = Nm.Trie.set(Nat, k, Some{j}, t)
      +p1 = Pl.Places.add(p, k, n)
      %sync.same(p, t, k, h) : {Maybe.is_some(&2, Pl.Places, Lk.Bodies.unique(Con{b, rest}, p)) == (_ && Fi.Free(rest, t1, m)) : Bool}
      unique.if(Maybe.is_none(&2, Nat, Pl.Places.slot(p, k)), Lk.Bodies.unique(rest, p1), Fi.Free(rest, t1, m),
        unique.is(rest, p1, t1, m, Sync.add{p, t, k, n, j, h, {==}, {==}}))

# Build: a scope that hashes each name once
# =========================================
#
# Scope.of walks with Scope.run. It gives what Scope.go gives, which the other proofs are about.

import Base
import ../../shared.bend as Cfg
import ../../Names/impl.bend as Nm
import ../../Face/impl.bend as Fc
import ../impl.bend as Bd

# a look with the hash at hand is a look
def find.is(-V: Data, +k: List<&2, Word(8n)>, t: Nm.Trie<V>) -> {Nm.Trie.find(V, t, Nm.Name.hash(k), Nm.Name.hash(k), k) == Nm.Trie.get(V, k, t) : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, _, _, _, _}:
      {==}

def put.is(i: Maybe<&2, Bd.Iface>, +k: List<&2, Word(8n)>, r: Bd.Scope) -> {Bd.Scope.put(k, Nm.Name.hash(k), i, r) == Bd.Scope.add(k, i, r) : Bd.Scope}:
  match i r:
    case Some{Bd.Iface{_, _}} Bd.Scope{_, _, _}:
      {==}
    case None{} Bd.Scope{_, _, _}:
      {==}

def see.is(b: Bool, +k: List<&2, Word(8n)>, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope) -> {Bd.Scope.see(b, k, Nm.Name.hash(k), f, r) == Bd.Scope.look(b, k, f, r) : Bd.Scope}:
  match b:
    case True{}:
      {==}
    case False{}:
      %find.is(Bd.Iface, k, f) : {Bd.Scope.put(k, Nm.Name.hash(k), Nm.Trie.find(Bd.Iface, f, Nm.Name.hash(k), Nm.Name.hash(k), k), r) == Bd.Scope.add(k, _, r) : Bd.Scope}
      put.is(Nm.Trie.find(Bd.Iface, f, Nm.Name.hash(k), Nm.Name.hash(k), k), k, r)

def seen.is(+k: List<&2, Word(8n)>, r: Bd.Scope) -> {Bd.Scope.seen(r, k, Nm.Name.hash(k)) == Bd.Scope.has(r, k) : Bool}:
  match r:
    case Bd.Scope{+ns, _, _}:
      Equal.cong(Maybe<&2, Fc.Info>, Bool, i => Maybe.is_some(&2, Fc.Info, i), Nm.Trie.find(Fc.Info, ns, Nm.Name.hash(k), Nm.Name.hash(k), k), Nm.Trie.get(Fc.Info, k, ns), find.is(Fc.Info, k, ns))

def run.is(n: Nat, js: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope) -> {Bd.Scope.run(n, js, f, r) == Bd.Scope.go(n, js, f, r) : Bd.Scope}:
  match n js r:
    case 0n _ r0:
      {==}
    case 1n+(+p) Con{+k, +rest} +r0:
      %seen.is(k, r0) : {Bd.Scope.run(p, rest, f, Bd.Scope.see(Bd.Scope.seen(r0, k, Nm.Name.hash(k)), k, Nm.Name.hash(k), f, r0)) == Bd.Scope.go(p, rest, f, Bd.Scope.look(_, k, f, r0)) : Bd.Scope}
      %see.is(Bd.Scope.seen(r0, k, Nm.Name.hash(k)), k, f, r0) : {Bd.Scope.run(p, rest, f, Bd.Scope.see(Bd.Scope.seen(r0, k, Nm.Name.hash(k)), k, Nm.Name.hash(k), f, r0)) == Bd.Scope.go(p, rest, f, _) : Bd.Scope}
      run.is(p, rest, f, Bd.Scope.see(Bd.Scope.seen(r0, k, Nm.Name.hash(k)), k, Nm.Name.hash(k), f, r0))
    case 1n+(+p) Nil{} Bd.Scope{+ns, +ks, Nil{}}:
      {==}
    case 1n+(+p) Nil{} Bd.Scope{+ns, +ks, Con{+l, +ls}}:
      run.is(p, Bd.Names.queue(Con{l, ls}, Nil{}), f, Bd.Scope{ns, ks, Nil{}})

# the scope that Scope.go gives
def Of(~limits: Cfg.Limits, +js: List<&2, List<&2, Word(8n)>>, f: Nm.Trie<Bd.Iface>) -> Bd.Scope:
  Bd.Scope.go(Nat.add(List.length(&2, List<&2, Word(8n)>, js), Cfg.limit(~Bd.Scope.room(limits))), js, f, Bd.Scope.empty())

# FACT: Scope.of is Scope.go from nothing
def of.is(~limits: Cfg.Limits, +js: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>) -> {Bd.Scope.of(~limits, js, f) == Of(~limits, js, f) : Bd.Scope}:
  run.is(Nat.add(List.length(&2, List<&2, Word(8n)>, js), Cfg.limit(~Bd.Scope.room(limits))), js, f, Bd.Scope.empty())

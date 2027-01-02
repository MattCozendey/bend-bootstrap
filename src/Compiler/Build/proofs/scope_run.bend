# Build: a scope that hashes each name once
# =========================================
#
# Scope.of walks with Scope.run. It gives what Scope.go gives, which the other proofs are about.

import Base
import ../../Names/impl.bend as Nm
import ../../Face/impl.bend as Fc
import ../impl.bend as Bd
import ../../../Shared/proofs/split.bend as By

# a look with the hash at hand is a look
def find.is(-V: Data, +k: List<&2, Word(8n)>, t: Nm.Trie<V>) -> {Nm.Trie.find(V, t, Nm.Name.hash(k), Nm.Name.hash(k), k) == Nm.Trie.get(V, k, t) : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, _, _, _, _}:
      {==}

def run.is(n: Nat, js: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope) -> {Bd.Scope.run(n, js, f, r) == Bd.Scope.go(n, js, f, r) : Bd.Scope}:
  match n js r:
    case 0n _ +r0:
      {==}
    case 1n+(+p) Con{+k, +rest} +r0:
      %{\{Bd.Scope: +ns2 => _ => _ => Equal.cong(Maybe<&2, Fc.Info>, Bool, i => Maybe.is_some(&2, Fc.Info, i), Nm.Trie.find(Fc.Info, ns2, Nm.Name.hash(k), Nm.Name.hash(k), k), Nm.Trie.get(Fc.Info, k, ns2), find.is(Fc.Info, k, ns2)); \{}} : @r3: Bd.Scope -> {Bd.Scope.seen(r3, k, Nm.Name.hash(k)) == Bd.Scope.has(r3, k) : Bool}}(r0) : {Bd.Scope.run(p, rest, f, Bd.Scope.see(Bd.Scope.seen(r0, k, Nm.Name.hash(k)), k, Nm.Name.hash(k), f, r0)) == Bd.Scope.go(p, rest, f, Bd.Scope.look(_, k, f, r0)) : Bd.Scope}
      %By.bool(Bd.Scope.seen(r0, k, Nm.Name.hash(k)), b => {Bd.Scope.see(b, k, Nm.Name.hash(k), f, r0) == Bd.Scope.look(b, k, f, r0) : Bd.Scope}, {==}, (%find.is(Bd.Iface, k, f) : {Bd.Scope.put(k, Nm.Name.hash(k), Nm.Trie.find(Bd.Iface, f, Nm.Name.hash(k), Nm.Name.hash(k), k), r0) == Bd.Scope.add(k, _, r0) : Bd.Scope}; {\{Some: \{Bd.Iface: _ => _ => \{Bd.Scope: _ => _ => _ => {==}; \{}}; \{}}; \{None: \{Bd.Scope: _ => _ => _ => {==}; \{}}; \{}}} : @i2: Maybe<&2, Bd.Iface> -> @r2: Bd.Scope -> {Bd.Scope.put(k, Nm.Name.hash(k), i2, r2) == Bd.Scope.add(k, i2, r2) : Bd.Scope}}(Nm.Trie.find(Bd.Iface, f, Nm.Name.hash(k), Nm.Name.hash(k), k), r0))) : {Bd.Scope.run(p, rest, f, Bd.Scope.see(Bd.Scope.seen(r0, k, Nm.Name.hash(k)), k, Nm.Name.hash(k), f, r0)) == Bd.Scope.go(p, rest, f, _) : Bd.Scope}
      run.is(p, rest, f, Bd.Scope.see(Bd.Scope.seen(r0, k, Nm.Name.hash(k)), k, Nm.Name.hash(k), f, r0))
    case 1n+(_) Nil{} Bd.Scope{_, _, Nil{}}:
      {==}
    case 1n+(+p) Nil{} Bd.Scope{+ns, +ks, Con{+l, +ls}}:
      run.is(p, Bd.Names.queue(Con{l, ls}, js), f, Bd.Scope{ns, ks, js})

# the scope that Scope.go gives
def Of(+js: List<&2, List<&2, Word(8n)>>, f: Nm.Trie<Bd.Iface>) -> Bd.Scope:
  Bd.Scope.go(Nat.add(List.length(&2, List<&2, Word(8n)>, js), Bd.Scope.room()), js, f, Bd.Scope.empty())

# FACT: Scope.of is Scope.go from nothing
def of.is(+js: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>) -> {Bd.Scope.of(js, f) == Of(js, f) : Bd.Scope}:
  run.is(Nat.add(List.length(&2, List<&2, Word(8n)>, js), Bd.Scope.room()), js, f, Bd.Scope.empty())

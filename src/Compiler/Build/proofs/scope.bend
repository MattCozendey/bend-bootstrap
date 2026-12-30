# Build: what a scope depends on
# ==============================
#
# A scope comes from the Iface of the names that it lists, and from no others.

import Base
import ../../shared.bend as Cfg
import ../../Names/impl.bend as Nm
import ../impl.bend as Bd
import ./scope_run.bend as Srn
import ./kit.bend as K

# Earlier names stay
# ------------------

def add.rest(i: Maybe<&2, Bd.Iface>, +k: List<&2, Word(8n)>, r: Bd.Scope, -V: Data, -g: Nm.Trie<V>, -h: Nm.Trie<V>, e: K.Same(V, Bd.Scope.names(Bd.Scope.add(k, i, r)), g, h)) -> K.Same(V, Bd.Scope.names(r), g, h):
  match i r:
    case Some{Bd.Iface{_, _}} Bd.Scope{_, +ks, _}:
      K.p2.snd({Nm.Trie.get(V, k, g) == Nm.Trie.get(V, k, h) : Maybe<&2, V>}, K.Same(V, ks, g, h), e)
    case None{} Bd.Scope{_, +ks, _}:
      K.p2.snd({Nm.Trie.get(V, k, g) == Nm.Trie.get(V, k, h) : Maybe<&2, V>}, K.Same(V, ks, g, h), e)

def look.rest(b: Bool, +k: List<&2, Word(8n)>, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope, -V: Data, -g: Nm.Trie<V>, -h: Nm.Trie<V>, e: K.Same(V, Bd.Scope.names(Bd.Scope.look(b, k, f, r)), g, h)) -> K.Same(V, Bd.Scope.names(r), g, h):
  match b:
    case True{}:
      e
    case False{}:
      add.rest(Nm.Trie.get(Bd.Iface, k, f), k, r, V, g, h, e)

def go.rest(n: Nat, js: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope, -V: Data, -g: Nm.Trie<V>, -h: Nm.Trie<V>, e: K.Same(V, Bd.Scope.names(Bd.Scope.go(n, js, f, r)), g, h)) -> K.Same(V, Bd.Scope.names(r), g, h):
  match n js r:
    case 0n _ r0:
      e
    case 1n+p Con{+k, +rest} +r0:
      look.rest(Bd.Scope.has(r0, k), k, f, r0, V, g, h, go.rest(p, rest, f, Bd.Scope.look(Bd.Scope.has(r0, k), k, f, r0), V, g, h, e))
    case 1n+p Nil{} Bd.Scope{+ns, +ks, Nil{}}:
      e
    case 1n+p Nil{} Bd.Scope{+ns, +ks, Con{+l, +ls}}:
      go.rest(p, Bd.Names.queue(Con{l, ls}, Nil{}), f, Bd.Scope{ns, ks, Nil{}}, V, g, h, e)

# The same scope
# --------------

def add.head(i: Maybe<&2, Bd.Iface>, +k: List<&2, Word(8n)>, r: Bd.Scope, -f: Nm.Trie<Bd.Iface>, -g: Nm.Trie<Bd.Iface>, e: K.Same(Bd.Iface, Bd.Scope.names(Bd.Scope.add(k, i, r)), f, g)) -> {Nm.Trie.get(Bd.Iface, k, f) == Nm.Trie.get(Bd.Iface, k, g) : Maybe<&2, Bd.Iface>}:
  match i r:
    case Some{Bd.Iface{_, _}} Bd.Scope{_, +ks, _}:
      K.p2.fst({Nm.Trie.get(Bd.Iface, k, f) == Nm.Trie.get(Bd.Iface, k, g) : Maybe<&2, Bd.Iface>}, K.Same(Bd.Iface, ks, f, g), e)
    case None{} Bd.Scope{_, +ks, _}:
      K.p2.fst({Nm.Trie.get(Bd.Iface, k, f) == Nm.Trie.get(Bd.Iface, k, g) : Maybe<&2, Bd.Iface>}, K.Same(Bd.Iface, ks, f, g), e)

def look.same(b: Bool, +k: List<&2, Word(8n)>, +f: Nm.Trie<Bd.Iface>, +g: Nm.Trie<Bd.Iface>, +r: Bd.Scope, e: K.Same(Bd.Iface, Bd.Scope.names(Bd.Scope.look(b, k, f, r)), f, g)) -> {Bd.Scope.look(b, k, f, r) == Bd.Scope.look(b, k, g, r) : Bd.Scope}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Maybe<&2, Bd.Iface>, Bd.Scope, i => Bd.Scope.add(k, i, r), Nm.Trie.get(Bd.Iface, k, f), Nm.Trie.get(Bd.Iface, k, g), add.head(Nm.Trie.get(Bd.Iface, k, f), k, r, f, g, e))

def go.same(n: Nat, js: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +g: Nm.Trie<Bd.Iface>, +r: Bd.Scope, +e: K.Same(Bd.Iface, Bd.Scope.names(Bd.Scope.go(n, js, f, r)), f, g)) -> {Bd.Scope.go(n, js, f, r) == Bd.Scope.go(n, js, g, r) : Bd.Scope}:
  match n js r:
    case 0n _ r0:
      {==}
    case 1n+(+p) Con{+k, +rest} +r0:
      %look.same(Bd.Scope.has(r0, k), k, f, g, r0, go.rest(p, rest, f, Bd.Scope.look(Bd.Scope.has(r0, k), k, f, r0), Bd.Iface, f, g, e)) :
        {Bd.Scope.go(p, rest, f, Bd.Scope.look(Bd.Scope.has(r0, k), k, f, r0)) == Bd.Scope.go(p, rest, g, _) : Bd.Scope}
      go.same(p, rest, f, g, Bd.Scope.look(Bd.Scope.has(r0, k), k, f, r0), e)
    case 1n+(+p) Nil{} Bd.Scope{+ns, +ks, Nil{}}:
      {==}
    case 1n+(+p) Nil{} Bd.Scope{+ns, +ks, Con{+l, +ls}}:
      go.same(p, Bd.Names.queue(Con{l, ls}, Nil{}), f, g, Bd.Scope{ns, ks, Nil{}}, e)

# FACT: two maps that say the same of the names of a scope give the same scope
def of.same(~limits: Cfg.Limits, +js: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +g: Nm.Trie<Bd.Iface>, +e: K.Same(Bd.Iface, Bd.Scope.names(Bd.Scope.of(~limits, js, f)), f, g)) -> {Bd.Scope.of(~limits, js, f) == Bd.Scope.of(~limits, js, g) : Bd.Scope}:
  %Equal.sym(Bd.Scope, Bd.Scope.of(~limits, js, f), Srn.Of(~limits, js, f), Srn.of.is(~limits, js, f)) : {_ == Bd.Scope.of(~limits, js, g) : Bd.Scope}
  %Equal.sym(Bd.Scope, Bd.Scope.of(~limits, js, g), Srn.Of(~limits, js, g), Srn.of.is(~limits, js, g)) : {Srn.Of(~limits, js, f) == _ : Bd.Scope}
  go.same(Nat.add(List.length(&2, List<&2, Word(8n)>, js), Cfg.limit(~Bd.Scope.room(limits))), js, f, g, Bd.Scope.empty(), (%Srn.of.is(~limits, js, f) : K.Same(Bd.Iface, Bd.Scope.names(_), f, g); e))

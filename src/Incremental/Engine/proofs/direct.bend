# The engine: a scope lists the names of its def
# ==============================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Face/impl.bend as Fc
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/scope_run.bend as Srn
import ./sets.bend as St
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1

# What a scope knows comes from its names
# ---------------------------------------

def Infos.add(+k: List<&2, Word(8n)>, i: Maybe<&2, Bd.Iface>, t: Nm.Trie<Fc.Info>) -> Nm.Trie<Fc.Info>:
  match i:
    case Some{Bd.Iface{i0, _}}:
      Nm.Trie.set(Fc.Info, k, Some{i0}, t)
    case None{}:
      t

def Infos(ks: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>) -> Nm.Trie<Fc.Info>:
  match ks:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{+k, rest}:
      Infos.add(k, Nm.Trie.get(Bd.Iface, k, f), Infos(rest, f))

def Fit(r: Bd.Scope, -f: Nm.Trie<Bd.Iface>) -> Data:
  match r:
    case Bd.Scope{ns, ks, _}:
      {ns == Infos(ks, f) : Nm.Trie<Fc.Info>}

def infos.has(ks: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +k: List<&2, Word(8n)>, h: K1.Yes(Maybe.is_some(&2, Fc.Info, Nm.Trie.get(Fc.Info, k, Infos(ks, f))))) -> St.In(ks, k):
  match ks:
    case Nil{}:
      h
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => K1.Yes(Bool.or(b, Sd.Names.has(rest, k))), +e => {==}, e => infos.has(rest, f, k, (%{\{Some: \{Bd.Iface: i0 => _ => Np.get.other(Fc.Info, k, j, Some{i0}, Infos(rest, f), Np.name.sym(j, k, e)); \{}}; \{None: {==}; \{}}} : @i2: Maybe<&2, Bd.Iface> -> {Nm.Trie.get(Fc.Info, k, Infos.add(j, i2, Infos(rest, f))) == Nm.Trie.get(Fc.Info, k, Infos(rest, f)) : Maybe<&2, Fc.Info>}}(Nm.Trie.get(Bd.Iface, j, f)) : K1.Yes(Maybe.is_some(&2, Fc.Info, _)); h : K1.Yes(Maybe.is_some(&2, Fc.Info, Nm.Trie.get(Fc.Info, k, Infos(rest, f)))))))

def go.keep(n: Nat, js: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope, +j: List<&2, Word(8n)>, +h: St.In(Bd.Scope.names(r), j)) -> St.In(Bd.Scope.names(Bd.Scope.go(n, js, f, r)), j):
  match n js r:
    case 0n _ +r0:
      h
    case 1n+p Con{+k, +rest} +r0:
      go.keep(p, rest, f, Bd.Scope.look(Bd.Scope.has(r0, k), k, f, r0), j, By.bool(Bd.Scope.has(r0, k), b => St.In(Bd.Scope.names(Bd.Scope.look(b, k, f, r0)), j), h, {\{Some: \{Bd.Iface: _ => _ => \{Bd.Scope: _ => ks2 => _ => h2 => St.in.there(k, ks2, j, h2); \{}}; \{}}; \{None: \{Bd.Scope: _ => ks2 => _ => h2 => St.in.there(k, ks2, j, h2); \{}}; \{}}} : @i2: Maybe<&2, Bd.Iface> -> @r2: Bd.Scope -> @h2: St.In(Bd.Scope.names(r2), j) -> St.In(Bd.Scope.names(Bd.Scope.add(k, i2, r2)), j)}(Nm.Trie.get(Bd.Iface, k, f), r0, h)))
    case 1n+p Nil{} Bd.Scope{_, _, Nil{}}:
      h
    case 1n+p Nil{} Bd.Scope{+ns, +ks, Con{+l, +ls}}:
      go.keep(p, Bd.Names.queue(Con{l, ls}, js), f, Bd.Scope{ns, ks, js}, j, h)

def go.direct(js: List<&2, List<&2, Word(8n)>>, +m: Nat, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope, +fit: Fit(r, f), +j: List<&2, Word(8n)>, i: St.In(js, j)) -> St.In(Bd.Scope.names(Bd.Scope.go(Nat.add(List.length(&2, List<&2, Word(8n)>, js), m), js, f, r)), j):
  match js:
    case Nil{}:
      K1.ff(St.In(Bd.Scope.names(Bd.Scope.go(m, js, f, r)), j), i)
    case Con{+k, +rest}:
      +t2 = Nm.Trie.get(Bd.Iface, k, f)
      +t1 = Bd.Scope.look(Bd.Scope.has(r, k), k, f, r)
      By.bool.of(Sd.Name.is_eq(k, j), b3 => @i2: K1.Yes(Bool.or(b3, Sd.Names.has(rest, j))) -> St.In(Bd.Scope.names(Bd.Scope.go(Nat.add(List.length(&2, List<&2, Word(8n)>, rest), m), rest, f, t1)), j), +e => i2 => go.keep(Nat.add(List.length(&2, List<&2, Word(8n)>, rest), m), rest, f, t1, j, (%Np.name.eq(k, j, e) : St.In(Bd.Scope.names(t1), _); By.bool.of(Bd.Scope.has(r, k), b2 => St.In(Bd.Scope.names(Bd.Scope.look(b2, k, f, r)), k), e2 => {\{Bd.Scope: _ => +ks => _ => fit2 => h2 => infos.has(ks, f, k, (%fit2 : K1.Yes(Maybe.is_some(&2, Fc.Info, Nm.Trie.get(Fc.Info, k, _))); h2 : K1.Yes(Maybe.is_some(&2, Fc.Info, Nm.Trie.get(Fc.Info, k, Infos(ks, f)))))); \{}} : @r2: Bd.Scope -> @fit2: Fit(r2, f) -> @h2: K1.Yes(Bd.Scope.has(r2, k)) -> St.In(Bd.Scope.names(r2), k)}(r, fit, e2), e2 => {\{Some: \{Bd.Iface: _ => _ => \{Bd.Scope: _ => ks3 => _ => St.in.here(k, ks3); \{}}; \{}}; \{None: \{Bd.Scope: _ => ks3 => _ => St.in.here(k, ks3); \{}}; \{}}} : @i4: Maybe<&2, Bd.Iface> -> @r4: Bd.Scope -> St.In(Bd.Scope.names(Bd.Scope.add(k, i4, r4)), k)}(t2, r)) : St.In(Bd.Scope.names(t1), j))), e => i2 => go.direct(rest, m, f, t1, By.bool(Bd.Scope.has(r, k), b => Fit(Bd.Scope.look(b, k, f, r), f), fit, {\{Some: \{Bd.Iface: +i0 => js2 => \{Bd.Scope: +ns => ks2 => _ => e3 => fit3 => (%Equal.sym(Maybe<&2, Bd.Iface>, t2, Some{Bd.Iface{i0, js2}}, e3) : {Nm.Trie.set(Fc.Info, k, Some{i0}, ns) == Infos.add(k, _, Infos(ks2, f)) : Nm.Trie<Fc.Info>}; %fit3 : {Nm.Trie.set(Fc.Info, k, Some{i0}, ns) == Nm.Trie.set(Fc.Info, k, Some{i0}, _) : Nm.Trie<Fc.Info>}; {==}); \{}}; \{}}; \{None: \{Bd.Scope: ns => ks2 => _ => e3 => fit3 => (%Equal.sym(Maybe<&2, Bd.Iface>, t2, None{}, e3) : {ns == Infos.add(k, _, Infos(ks2, f)) : Nm.Trie<Fc.Info>}; fit3); \{}}; \{}}} : @i3: Maybe<&2, Bd.Iface> -> @r3: Bd.Scope -> @e3: {t2 == i3 : Maybe<&2, Bd.Iface>} -> @fit3: Fit(r3, f) -> Fit(Bd.Scope.add(k, i3, r3), f)}(t2, r, {==}, fit)), j, i2))(i)

# FACT: the names js of a def are among those of its scope
def direct(+js: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +j: List<&2, Word(8n)>, i: St.In(js, j)) -> St.In(Bd.Scope.names(Bd.Scope.of(js, f)), j):
  %Equal.sym(Bd.Scope, Bd.Scope.of(js, f), Srn.Of(js, f), Srn.of.is(js, f)) : St.In(Bd.Scope.names(_), j)
  go.direct(js, Bd.Scope.room(), f, Bd.Scope.empty(), {==}, j, i)

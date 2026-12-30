# The engine: a scope lists the names of its def
# ==============================================

import Base
import ../../../Compiler/shared.bend as Cfg
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Face/impl.bend as Fc
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/scope_run.bend as Srn
import ../../../Compiler/Build/proofs/kit.bend as K
import ../core.bend as Eg
import ./sets.bend as St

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

def infos.other(i: Maybe<&2, Bd.Iface>, +j: List<&2, Word(8n)>, +t: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Nm.Trie.get(Fc.Info, k, Infos.add(j, i, t)) == Nm.Trie.get(Fc.Info, k, t) : Maybe<&2, Fc.Info>}:
  match i:
    case Some{Bd.Iface{+i0, _}}:
      Np.get.other(Fc.Info, k, j, Some{i0}, t, Np.name.sym(j, k, n))
    case None{}:
      {==}

def infos.has.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Maybe.is_some(&2, Fc.Info, Nm.Trie.get(Fc.Info, k, Infos(Con{j, rest}, f))) == True{} : Bool},
  next: {Maybe.is_some(&2, Fc.Info, Nm.Trie.get(Fc.Info, k, Infos(rest, f))) == True{} : Bool} -> St.In(rest, k)) -> {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      next((%infos.other(Nm.Trie.get(Bd.Iface, j, f), j, Infos(rest, f), k, e) : {Maybe.is_some(&2, Fc.Info, _) == True{} : Bool}; h : {Maybe.is_some(&2, Fc.Info, Nm.Trie.get(Fc.Info, k, Infos(rest, f))) == True{} : Bool}))

def infos.has(ks: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +k: List<&2, Word(8n)>, h: {Maybe.is_some(&2, Fc.Info, Nm.Trie.get(Fc.Info, k, Infos(ks, f))) == True{} : Bool}) -> St.In(ks, k):
  match ks:
    case Nil{}:
      h
    case Con{+j, +rest}:
      infos.has.if(Sd.Name.is_eq(j, k), j, rest, f, k, {==}, h, x => infos.has(rest, f, k, x))

def has.in(r: Bd.Scope, +f: Nm.Trie<Bd.Iface>, +k: List<&2, Word(8n)>, fit: Fit(r, f), h: {Bd.Scope.has(r, k) == True{} : Bool}) -> St.In(Bd.Scope.names(r), k):
  match r:
    case Bd.Scope{+ns, +ks, _}:
      infos.has(ks, f, k, (%fit : {Maybe.is_some(&2, Fc.Info, Nm.Trie.get(Fc.Info, k, _)) == True{} : Bool}; h : {Maybe.is_some(&2, Fc.Info, Nm.Trie.get(Fc.Info, k, Infos(ks, f))) == True{} : Bool}))

# Steps
# -----

def add.fit(i: Maybe<&2, Bd.Iface>, +k: List<&2, Word(8n)>, +f: Nm.Trie<Bd.Iface>, r: Bd.Scope, e: {Nm.Trie.get(Bd.Iface, k, f) == i : Maybe<&2, Bd.Iface>}, fit: Fit(r, f)) -> Fit(Bd.Scope.add(k, i, r), f):
  match i r:
    case Some{Bd.Iface{+i0, +js}} Bd.Scope{+ns, +ks, _}:
      %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, f), Some{Bd.Iface{i0, js}}, e) : {Nm.Trie.set(Fc.Info, k, Some{i0}, ns) == Infos.add(k, _, Infos(ks, f)) : Nm.Trie<Fc.Info>}
      %fit : {Nm.Trie.set(Fc.Info, k, Some{i0}, ns) == Nm.Trie.set(Fc.Info, k, Some{i0}, _) : Nm.Trie<Fc.Info>}
      {==}
    case None{} Bd.Scope{+ns, +ks, _}:
      %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, f), None{}, e) : {ns == Infos.add(k, _, Infos(ks, f)) : Nm.Trie<Fc.Info>}
      fit

def look.fit(b: Bool, +k: List<&2, Word(8n)>, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope, fit: Fit(r, f)) -> Fit(Bd.Scope.look(b, k, f, r), f):
  match b:
    case True{}:
      fit
    case False{}:
      add.fit(Nm.Trie.get(Bd.Iface, k, f), k, f, r, {==}, fit)

def add.in(i: Maybe<&2, Bd.Iface>, +k: List<&2, Word(8n)>, r: Bd.Scope) -> St.In(Bd.Scope.names(Bd.Scope.add(k, i, r)), k):
  match i r:
    case Some{Bd.Iface{_, _}} Bd.Scope{_, +ks, _}:
      St.in.here(k, ks)
    case None{} Bd.Scope{_, +ks, _}:
      St.in.here(k, ks)

def look.in(b: Bool, +k: List<&2, Word(8n)>, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope, fit: Fit(r, f), e: {Bd.Scope.has(r, k) == b : Bool}) -> St.In(Bd.Scope.names(Bd.Scope.look(b, k, f, r)), k):
  match b:
    case True{}:
      has.in(r, f, k, fit, e)
    case False{}:
      add.in(Nm.Trie.get(Bd.Iface, k, f), k, r)

def add.keep(i: Maybe<&2, Bd.Iface>, +k: List<&2, Word(8n)>, r: Bd.Scope, +j: List<&2, Word(8n)>, h: St.In(Bd.Scope.names(r), j)) -> St.In(Bd.Scope.names(Bd.Scope.add(k, i, r)), j):
  match i r:
    case Some{Bd.Iface{_, _}} Bd.Scope{_, +ks, _}:
      St.in.there(k, ks, j, h)
    case None{} Bd.Scope{_, +ks, _}:
      St.in.there(k, ks, j, h)

def look.keep(b: Bool, +k: List<&2, Word(8n)>, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope, +j: List<&2, Word(8n)>, h: St.In(Bd.Scope.names(r), j)) -> St.In(Bd.Scope.names(Bd.Scope.look(b, k, f, r)), j):
  match b:
    case True{}:
      h
    case False{}:
      add.keep(Nm.Trie.get(Bd.Iface, k, f), k, r, j, h)

def go.keep(n: Nat, js: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope, +j: List<&2, Word(8n)>, h: St.In(Bd.Scope.names(r), j)) -> St.In(Bd.Scope.names(Bd.Scope.go(n, js, f, r)), j):
  match n js r:
    case 0n _ r0:
      h
    case 1n+p Con{+k, +rest} +r0:
      go.keep(p, rest, f, Bd.Scope.look(Bd.Scope.has(r0, k), k, f, r0), j, look.keep(Bd.Scope.has(r0, k), k, f, r0, j, h))
    case 1n+p Nil{} Bd.Scope{+ns, +ks, Nil{}}:
      h
    case 1n+p Nil{} Bd.Scope{+ns, +ks, Con{+l, +ls}}:
      go.keep(p, Bd.Names.queue(Con{l, ls}, Nil{}), f, Bd.Scope{ns, ks, Nil{}}, j, h)

# The names of the def
# --------------------

def go.direct.if(b: Bool, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +m: Nat, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope, +fit: Fit(r, f), +j: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(k, j) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, j)) == True{} : Bool},
  next: St.In(rest, j) -> St.In(Bd.Scope.names(Bd.Scope.go(m, rest, f, Bd.Scope.look(Bd.Scope.has(r, k), k, f, r))), j)) -> St.In(Bd.Scope.names(Bd.Scope.go(m, rest, f, Bd.Scope.look(Bd.Scope.has(r, k), k, f, r))), j):
  match b:
    case True{}:
      go.keep(m, rest, f, Bd.Scope.look(Bd.Scope.has(r, k), k, f, r), j, (%Np.name.eq(k, j, e) : St.In(Bd.Scope.names(Bd.Scope.look(Bd.Scope.has(r, k), k, f, r)), _); look.in(Bd.Scope.has(r, k), k, f, r, fit, {==}) : St.In(Bd.Scope.names(Bd.Scope.look(Bd.Scope.has(r, k), k, f, r)), j)))
    case False{}:
      next(i)

def go.direct(js: List<&2, List<&2, Word(8n)>>, +m: Nat, +f: Nm.Trie<Bd.Iface>, +r: Bd.Scope, +fit: Fit(r, f), +j: List<&2, Word(8n)>, i: St.In(js, j)) -> St.In(Bd.Scope.names(Bd.Scope.go(Nat.add(List.length(&2, List<&2, Word(8n)>, js), m), js, f, r)), j):
  match js:
    case Nil{}:
      K.ff(St.In(Bd.Scope.names(Bd.Scope.go(m, Nil{}, f, r)), j), i)
    case Con{+k, +rest}:
      go.direct.if(Sd.Name.is_eq(k, j), k, rest, Nat.add(List.length(&2, List<&2, Word(8n)>, rest), m), f, r, fit, j, {==}, i, x => go.direct(rest, m, f, Bd.Scope.look(Bd.Scope.has(r, k), k, f, r), look.fit(Bd.Scope.has(r, k), k, f, r, fit), j, x))

# FACT: the names js of a def are among those of its scope
def direct(+js: List<&2, List<&2, Word(8n)>>, +f: Nm.Trie<Bd.Iface>, +j: List<&2, Word(8n)>, i: St.In(js, j)) -> St.In(Bd.Scope.names(Bd.Scope.of(~Tune.limits(), js, f)), j):
  %Equal.sym(Bd.Scope, Bd.Scope.of(~Tune.limits(), js, f), Srn.Of(~Tune.limits(), js, f), Srn.of.is(~Tune.limits(), js, f)) : St.In(Bd.Scope.names(_), j)
  go.direct(js, Cfg.limit(~Bd.Scope.room(Tune.limits())), f, Bd.Scope.empty(), {==}, j, i)

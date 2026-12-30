# The engine: its decisions on single defs
# ========================================
#
# The tables of the engine say which defs may depend on a name. For each of them the engine
# then looks at the def itself, or at its objects. Here: what these tests say.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Shared/proofs/kit.bend as Kt
import ../impl.bend as Eg
import ../core.bend as Co
import ./sets.bend as St
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/shared/walk.bend as Wk

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# Misses
# ------

def and.no.r(a: Bool, -b: Bool, h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def misses.if(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +cs: Co.Picked, +i: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, i) == b : Bool}, n: {Bool.or(b, Eg.Names.has(rest, i)) == True{} : Bool}, h: {Eg.Picked.has(cs, i) == True{} : Bool},
  next: St.In(rest, i) -> {Eg.Picked.misses(rest, cs) == False{} : Bool}) -> {Eg.Picked.misses(Con{j, rest}, cs) == False{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : {Bool.and(Bool.not(Eg.Picked.has(cs, _)), Eg.Picked.misses(rest, cs)) == False{} : Bool}
      %Equal.sym(Bool, Eg.Picked.has(cs, i), True{}, h) : {Bool.and(Bool.not(_), Eg.Picked.misses(rest, cs)) == False{} : Bool}
      {==}
    case False{}:
      and.no.r(Bool.not(Eg.Picked.has(cs, j)), Eg.Picked.misses(rest, cs), next(n))

# FACT: cs does not miss names one of which it has
def misses.no(xs: Names(), +cs: Co.Picked, +i: List<&2, Word(8n)>, n: St.In(xs, i), +h: {Eg.Picked.has(cs, i) == True{} : Bool}) -> {Eg.Picked.misses(xs, cs) == False{} : Bool}:
  match xs:
    case Nil{}:
      K.ff({True{} == False{} : Bool}, n)
    case Con{+j, +rest}:
      misses.if(Sd.Name.is_eq(j, i), j, rest, cs, i, {==}, n, h, x => misses.no(rest, cs, i, x, h))

# FACT: what cs misses is not in it
def misses.out(b: Bool, +xs: Names(), +cs: Co.Picked, +i: List<&2, Word(8n)>, n: St.In(xs, i), m: {Eg.Picked.misses(xs, cs) == True{} : Bool}, e: {Eg.Picked.has(cs, i) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Eg.Picked.misses(xs, cs), False{}, Equal.sym(Bool, Eg.Picked.misses(xs, cs), True{}, m), misses.no(xs, cs, i, n, e)))

# Picked with a condition
# -----------------------

def unless.good(no: Bool, +k: List<&2, Word(8n)>, +s: Co.Picked, +g: St.Good(s)) -> St.Good(Eg.Picked.unless(no, k, s)):
  match no:
    case True{}:
      g
    case False{}:
      St.add.good(k, s, g)

def unless.keep(no: Bool, +j: List<&2, Word(8n)>, +s: Co.Picked, +k: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(s), k)) -> St.In(Eg.Picked.names(Eg.Picked.unless(no, j, s)), k):
  match no:
    case True{}:
      h
    case False{}:
      St.add.keep(j, s, k, h)

def unless.here(no: Bool, +k: List<&2, Word(8n)>, +s: Co.Picked, +g: St.Good(s), n: {no == False{} : Bool}) -> St.In(Eg.Picked.names(Eg.Picked.unless(no, k, s)), k):
  match no:
    case True{}:
      K.ft(St.In(Eg.Picked.names(s), k), n)
    case False{}:
      St.add.here(k, s, g)

def add.other.if(b: Bool, +j: List<&2, Word(8n)>, s: Co.Picked, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}, o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.if(b, j, s)), k):
  match b s:
    case True{} Co.Picked{_, _}:
      o
    case False{} Co.Picked{+ks, _}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, n) : {Bool.or(_, Eg.Names.has(ks, k)) == False{} : Bool}
      o

# another name than j is not put in
def add.other(+j: List<&2, Word(8n)>, +s: Co.Picked, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}, o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.add(j, s)), k):
  add.other.if(Eg.Picked.has(s, j), j, s, k, n, o)

def unless.other(no: Bool, +j: List<&2, Word(8n)>, +s: Co.Picked, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}, o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.unless(no, j, s)), k):
  match no:
    case True{}:
      o
    case False{}:
      add.other(j, s, k, n, o)

# Lookers
# -------

# what the test of the def k asks
def Looks(+ds: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> Names():
  Eg.Prims.names(ds, k)

def looks.good(ks: Names(), +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +g: St.Good(s)) -> St.Good(Eg.Picked.looks(ks, cs, ds, s)):
  match ks:
    case Nil{}:
      g
    case Con{+k, +rest}:
      looks.good(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, k), cs), k, s), unless.good(Eg.Picked.misses(Looks(ds, k), cs), k, s, g))

def looks.keep(js: Names(), +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +k: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(s), k)) -> St.In(Eg.Picked.names(Eg.Picked.looks(js, cs, ds, s)), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      looks.keep(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, j), cs), j, s), k, unless.keep(Eg.Picked.misses(Looks(ds, j), cs), j, s, k, h))

def looks.if(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +k: List<&2, Word(8n)>, +g: St.Good(s), e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool}, n: {Eg.Picked.misses(Looks(ds, k), cs) == False{} : Bool},
  next: St.In(rest, k) -> St.In(Eg.Picked.names(Eg.Picked.looks(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, j), cs), j, s))), k)) -> St.In(Eg.Picked.names(Eg.Picked.looks(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, j), cs), j, s))), k):
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.In(Eg.Picked.names(Eg.Picked.looks(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, _), cs), _, s))), k)
      looks.keep(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, k), cs), k, s), k, unless.here(Eg.Picked.misses(Looks(ds, k), cs), k, s, g, n))
    case False{}:
      next(i)

# FACT: a def of ks that asks for a name of cs is put in
def looks.here(ks: Names(), +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +k: List<&2, Word(8n)>, +g: St.Good(s), i: St.In(ks, k), +n: {Eg.Picked.misses(Looks(ds, k), cs) == False{} : Bool}) -> St.In(Eg.Picked.names(Eg.Picked.looks(ks, cs, ds, s)), k):
  match ks:
    case Nil{}:
      K.ff(St.In(Eg.Picked.names(s), k), i)
    case Con{+j, +rest}:
      looks.if(Sd.Name.is_eq(j, k), j, rest, cs, ds, s, k, g, {==}, i, n, x => looks.here(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, j), cs), j, s), k, unless.good(Eg.Picked.misses(Looks(ds, j), cs), j, s, g), x, n))

def looks.miss.if(b: Bool, +j: List<&2, Word(8n)>, +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, m: {Eg.Picked.misses(Looks(ds, k), cs) == True{} : Bool}, o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.unless(Eg.Picked.misses(Looks(ds, j), cs), j, s)), k):
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.Out(Eg.Picked.names(Eg.Picked.unless(Eg.Picked.misses(Looks(ds, _), cs), _, s)), k)
      %Equal.sym(Bool, Eg.Picked.misses(Looks(ds, k), cs), True{}, m) : St.Out(Eg.Picked.names(Eg.Picked.unless(_, k, s)), k)
      o
    case False{}:
      unless.other(Eg.Picked.misses(Looks(ds, j), cs), j, s, k, e, o)

# FACT: a def that asks for no name of cs is not put in
def looks.miss(js: Names(), +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +k: List<&2, Word(8n)>, +m: {Eg.Picked.misses(Looks(ds, k), cs) == True{} : Bool}, o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.looks(js, cs, ds, s)), k):
  match js:
    case Nil{}:
      o
    case Con{+j, +rest}:
      looks.miss(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, j), cs), j, s), k, m, looks.miss.if(Sd.Name.is_eq(j, k), j, cs, ds, s, k, {==}, m, o))

# Users
# -----

# what the test of the def k asks
def Calls(+ds: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> Names():
  Eg.Def.names(Nm.Trie.get(Bk.Def, k, ds))

def calls.good(ks: Names(), +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +g: St.Good(s)) -> St.Good(Eg.Picked.calls(ks, cs, ds, s)):
  match ks:
    case Nil{}:
      g
    case Con{+k, +rest}:
      calls.good(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, k), cs), k, s), unless.good(Eg.Picked.misses(Calls(ds, k), cs), k, s, g))

def calls.keep(js: Names(), +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +k: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(s), k)) -> St.In(Eg.Picked.names(Eg.Picked.calls(js, cs, ds, s)), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      calls.keep(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, j), cs), j, s), k, unless.keep(Eg.Picked.misses(Calls(ds, j), cs), j, s, k, h))

def calls.if(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +k: List<&2, Word(8n)>, +g: St.Good(s), e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool}, n: {Eg.Picked.misses(Calls(ds, k), cs) == False{} : Bool},
  next: St.In(rest, k) -> St.In(Eg.Picked.names(Eg.Picked.calls(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, j), cs), j, s))), k)) -> St.In(Eg.Picked.names(Eg.Picked.calls(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, j), cs), j, s))), k):
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.In(Eg.Picked.names(Eg.Picked.calls(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, _), cs), _, s))), k)
      calls.keep(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, k), cs), k, s), k, unless.here(Eg.Picked.misses(Calls(ds, k), cs), k, s, g, n))
    case False{}:
      next(i)

# FACT: a def of ks that asks for a name of cs is put in
def calls.here(ks: Names(), +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +k: List<&2, Word(8n)>, +g: St.Good(s), i: St.In(ks, k), +n: {Eg.Picked.misses(Calls(ds, k), cs) == False{} : Bool}) -> St.In(Eg.Picked.names(Eg.Picked.calls(ks, cs, ds, s)), k):
  match ks:
    case Nil{}:
      K.ff(St.In(Eg.Picked.names(s), k), i)
    case Con{+j, +rest}:
      calls.if(Sd.Name.is_eq(j, k), j, rest, cs, ds, s, k, g, {==}, i, n, x => calls.here(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, j), cs), j, s), k, unless.good(Eg.Picked.misses(Calls(ds, j), cs), j, s, g), x, n))

def calls.miss.if(b: Bool, +j: List<&2, Word(8n)>, +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, m: {Eg.Picked.misses(Calls(ds, k), cs) == True{} : Bool}, o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.unless(Eg.Picked.misses(Calls(ds, j), cs), j, s)), k):
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.Out(Eg.Picked.names(Eg.Picked.unless(Eg.Picked.misses(Calls(ds, _), cs), _, s)), k)
      %Equal.sym(Bool, Eg.Picked.misses(Calls(ds, k), cs), True{}, m) : St.Out(Eg.Picked.names(Eg.Picked.unless(_, k, s)), k)
      o
    case False{}:
      unless.other(Eg.Picked.misses(Calls(ds, j), cs), j, s, k, e, o)

# FACT: a def that asks for no name of cs is not put in
def calls.miss(js: Names(), +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, +s: Co.Picked, +k: List<&2, Word(8n)>, +m: {Eg.Picked.misses(Calls(ds, k), cs) == True{} : Bool}, o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.calls(js, cs, ds, s)), k):
  match js:
    case Nil{}:
      o
    case Con{+j, +rest}:
      calls.miss(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, j), cs), j, s), k, m, calls.miss.if(Sd.Name.is_eq(j, k), j, cs, ds, s, k, {==}, m, o))

# Objects that go
# ---------------

def hit.put(b: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +k: List<&2, Word(8n)>, h: St.In(ks, k)) -> St.In(Eg.Names.hit.if(b, j, ks), k):
  match b:
    case True{}:
      St.in.there(j, ks, k, h)
    case False{}:
      h

def hit.first(b: Bool, +k: List<&2, Word(8n)>, +ks: Names(), h: {b == True{} : Bool}) -> St.In(Eg.Names.hit.if(b, k, ks), k):
  match b:
    case True{}:
      St.in.here(k, ks)
    case False{}:
      K.ff(St.In(ks, k), h)

def hit.if(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +cs: Co.Picked, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool}, h: {Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), cs) == True{} : Bool},
  next: St.In(rest, k) -> St.In(Eg.Names.hit(rest, cs, es), k)) -> St.In(Eg.Names.hit(Con{j, rest}, cs, es), k):
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.In(Eg.Names.hit.if(Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, _, es), cs), _, Eg.Names.hit(rest, cs, es)), k)
      hit.first(Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), cs), k, Eg.Names.hit(rest, cs, es), h)
    case False{}:
      hit.put(Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es), cs), j, Eg.Names.hit(rest, cs, es), k, next(i))

# FACT: a def of ks with an object that comes from a name of cs goes
def hit.here(ks: Names(), +cs: Co.Picked, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, i: St.In(ks, k), +h: {Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), cs) == True{} : Bool}) -> St.In(Eg.Names.hit(ks, cs, es), k):
  match ks:
    case Nil{}:
      K.ff(St.In(Nil{}, k), i)
    case Con{+j, +rest}:
      hit.if(Sd.Name.is_eq(j, k), j, rest, cs, es, k, {==}, i, h, x => hit.here(rest, cs, es, k, x, h))

def out.hit(+o: Wk.Out<Ob.Obj>, +cs: Co.Picked, +i: List<&2, Word(8n)>, n: St.In(Wk.Out.names(Ob.Obj, o), i), h: {Eg.Picked.has(cs, i) == True{} : Bool}) -> {Eg.Out.hit(Some{o}, cs) == True{} : Bool}:
  %Equal.sym(Bool, Eg.Picked.misses(Wk.Out.names(Ob.Obj, o), cs), False{}, misses.no(Wk.Out.names(Ob.Obj, o), cs, i, n, h)) : {Bool.not(_) == True{} : Bool}
  {==}

def three(c: Maybe<&2, Wk.Out<Ob.Obj>>, v: Maybe<&2, Wk.Out<Ob.Obj>>, t: Maybe<&2, Wk.Out<Ob.Obj>>, +cs: Co.Picked) -> Bool:
  Bool.or(Bool.or(Eg.Out.hit(c, cs), Eg.Out.hit(v, cs)), Eg.Out.hit(t, cs))

# FACT: an entry with an object that comes from a name of cs
def entry.hit(e: Maybe<&2, Co.Entry<Ob.Obj>>, s: Nt.Side, +o: Wk.Out<Ob.Obj>, +cs: Co.Picked, +i: List<&2, Word(8n)>, eo: {Eg.Entry.out(e, s) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}, n: St.In(Wk.Out.names(Ob.Obj, o), i), h: {Eg.Picked.has(cs, i) == True{} : Bool}) -> {Eg.Entry.hit(e, cs) == True{} : Bool}:
  match e s:
    case Some{Co.Entry{_, +c, +v, +t}} Nt.Side.call{}:
      %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, c, Some{o}, eo) : {three(_, v, t, cs) == True{} : Bool}
      St.or.l(Bool.or(Eg.Out.hit(Some{o}, cs), Eg.Out.hit(v, cs)), Eg.Out.hit(t, cs), St.or.l(Eg.Out.hit(Some{o}, cs), Eg.Out.hit(v, cs), out.hit(o, cs, i, n, h)))
    case Some{Co.Entry{_, +c, +v, +t}} Nt.Side.value{}:
      %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, v, Some{o}, eo) : {three(c, _, t, cs) == True{} : Bool}
      St.or.l(Bool.or(Eg.Out.hit(c, cs), Eg.Out.hit(Some{o}, cs)), Eg.Out.hit(t, cs), St.or.r(Eg.Out.hit(c, cs), Eg.Out.hit(Some{o}, cs), out.hit(o, cs, i, n, h)))
    case Some{Co.Entry{_, +c, +v, +t}} Nt.Side.tree{}:
      %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, t, Some{o}, eo) : {three(c, v, _, cs) == True{} : Bool}
      St.or.r(Bool.or(Eg.Out.hit(c, cs), Eg.Out.hit(v, cs)), Eg.Out.hit(Some{o}, cs), out.hit(o, cs, i, n, h))
    case None{} _:
      Kt.none.some(Wk.Out<Ob.Obj>, {False{} == True{} : Bool}, o, eo)

def hit.other(b: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}, o: St.Out(ks, k)) -> St.Out(Eg.Names.hit.if(b, j, ks), k):
  match b:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, n) : {Bool.or(_, Eg.Names.has(ks, k)) == False{} : Bool}
      o
    case False{}:
      o

# a def that does not use the names does not go
def hit.out(ks: Names(), +cs: Co.Picked, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, +o: St.Out(ks, k)) -> St.Out(Eg.Names.hit(ks, cs, es), k):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      hit.other(Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es), cs), j, Eg.Names.hit(rest, cs, es), k, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o), hit.out(rest, cs, es, k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o)))

def dropped.out(wide: Bool, +ks: Names(), +cs: Names(), +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, +o: St.Out(ks, k)) -> St.Out(Eg.Names.dropped(wide, ks, cs, es), k):
  match wide:
    case False{}:
      o
    case True{}:
      hit.out(ks, Eg.Picked.of(cs), es, k, o)

def hit.miss.if(b: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +cs: Co.Picked, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, m: {Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), cs) == False{} : Bool}, o: St.Out(ks, k)) -> St.Out(Eg.Names.hit.if(Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es), cs), j, ks), k):
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.Out(Eg.Names.hit.if(Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, _, es), cs), _, ks), k)
      %Equal.sym(Bool, Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), cs), False{}, m) : St.Out(Eg.Names.hit.if(_, k, ks), k)
      o
    case False{}:
      hit.other(Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es), cs), j, ks, k, e, o)

# FACT: a def without such an object stays
def hit.miss(ks: Names(), +cs: Co.Picked, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, +m: {Eg.Entry.hit(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), cs) == False{} : Bool}) -> St.Out(Eg.Names.hit(ks, cs, es), k):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      hit.miss.if(Sd.Name.is_eq(j, k), j, Eg.Names.hit(rest, cs, es), cs, es, k, {==}, m, hit.miss(rest, cs, es, k, m))

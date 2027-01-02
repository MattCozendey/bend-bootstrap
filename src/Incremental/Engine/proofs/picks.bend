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
import ./sets.bend as St
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# FACT: cs does not miss names one of which it has
def misses.no(xs: Names(), +cs: Eg.Picked, +i: List<&2, Word(8n)>, n: St.In(xs, i), +h: {Eg.Picked.has(cs, i) == True{} : Bool}) -> {Eg.Picked.misses(xs, cs) == False{} : Bool}:
  match xs:
    case Nil{}:
      K.ff({True{} == False{} : Bool}, n)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, i), b => @n2: {Bool.or(b, Eg.Names.has(rest, i)) == True{} : Bool} -> {Eg.Picked.misses(Con{j, rest}, cs) == False{} : Bool}, e => n2 => (%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : {Bool.and(Bool.not(Eg.Picked.has(cs, _)), Eg.Picked.misses(rest, cs)) == False{} : Bool}; %Equal.sym(Bool, Eg.Picked.has(cs, i), True{}, h) : {Bool.and(Bool.not(_), Eg.Picked.misses(rest, cs)) == False{} : Bool}; {==}), e => n2 => By.bool(Bool.not(Eg.Picked.has(cs, j)), a => {Bool.and(a, Eg.Picked.misses(rest, cs)) == False{} : Bool}, misses.no(rest, cs, i, n2, h), {==}))(n)

# Picked with a condition
# -----------------------

def unless.good(no: Bool, +k: List<&2, Word(8n)>, +s: Eg.Picked, +g: St.Good(s)) -> St.Good(Eg.Picked.unless(no, k, s)):
  match no:
    case True{}:
      g
    case False{}:
      St.add.good(k, s, g)

def unless.keep(no: Bool, +j: List<&2, Word(8n)>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(s), k)) -> St.In(Eg.Picked.names(Eg.Picked.unless(no, j, s)), k):
  match no:
    case True{}:
      h
    case False{}:
      St.add.keep(j, s, k, h)

def unless.here(no: Bool, +k: List<&2, Word(8n)>, +s: Eg.Picked, +g: St.Good(s), n: {no == False{} : Bool}) -> St.In(Eg.Picked.names(Eg.Picked.unless(no, k, s)), k):
  match no:
    case True{}:
      K.ft(St.In(Eg.Picked.names(s), k), n)
    case False{}:
      St.add.here(k, s, g)

# another name than j is not put in
def add.other(+j: List<&2, Word(8n)>, +s: Eg.Picked, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}, o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.add(j, s)), k):
  {\{True: \{Eg.Picked: _ => _ => o2 => o2; \{}}; \{False: \{Eg.Picked: +ks => _ => o2 => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, n) : {Bool.or(_, Eg.Names.has(ks, k)) == False{} : Bool}; o2); \{}}; \{}}} : @b2: Bool -> @s2: Eg.Picked -> @o2: St.Out(Eg.Picked.names(s2), k) -> St.Out(Eg.Picked.names(Eg.Picked.if(b2, j, s2)), k)}(Eg.Picked.has(s, j), s, o)

def unless.other(no: Bool, +j: List<&2, Word(8n)>, +s: Eg.Picked, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}, o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.unless(no, j, s)), k):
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

def looks.good(ks: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +g: St.Good(s)) -> St.Good(Eg.Picked.looks(ks, cs, ds, s)):
  match ks:
    case Nil{}:
      g
    case Con{+k, +rest}:
      looks.good(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, k), cs), k, s), unless.good(Eg.Picked.misses(Looks(ds, k), cs), k, s, g))

def looks.keep(js: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(s), k)) -> St.In(Eg.Picked.names(Eg.Picked.looks(js, cs, ds, s)), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      looks.keep(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, j), cs), j, s), k, unless.keep(Eg.Picked.misses(Looks(ds, j), cs), j, s, k, h))

# FACT: a def of ks that asks for a name of cs is put in
def looks.here(ks: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +g: St.Good(s), i: St.In(ks, k), +n: {Eg.Picked.misses(Looks(ds, k), cs) == False{} : Bool}) -> St.In(Eg.Picked.names(Eg.Picked.looks(ks, cs, ds, s)), k):
  match ks:
    case Nil{}:
      K.ff(St.In(Eg.Picked.names(s), k), i)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool} -> St.In(Eg.Picked.names(Eg.Picked.looks(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, j), cs), j, s))), k), e => i2 => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.In(Eg.Picked.names(Eg.Picked.looks(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, _), cs), _, s))), k); looks.keep(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, k), cs), k, s), k, unless.here(Eg.Picked.misses(Looks(ds, k), cs), k, s, g, n))), e => i2 => looks.here(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, j), cs), j, s), k, unless.good(Eg.Picked.misses(Looks(ds, j), cs), j, s, g), i2, n))(i)

# FACT: a def that asks for no name of cs is not put in
def looks.miss(js: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +m: {Eg.Picked.misses(Looks(ds, k), cs) == True{} : Bool}, +o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.looks(js, cs, ds, s)), k):
  match js:
    case Nil{}:
      o
    case Con{+j, +rest}:
      looks.miss(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, j), cs), j, s), k, m, By.bool.of(Sd.Name.is_eq(j, k), b => St.Out(Eg.Picked.names(Eg.Picked.unless(Eg.Picked.misses(Looks(ds, j), cs), j, s)), k), e => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.Out(Eg.Picked.names(Eg.Picked.unless(Eg.Picked.misses(Looks(ds, _), cs), _, s)), k); %Equal.sym(Bool, Eg.Picked.misses(Looks(ds, k), cs), True{}, m) : St.Out(Eg.Picked.names(Eg.Picked.unless(_, k, s)), k); o), e => unless.other(Eg.Picked.misses(Looks(ds, j), cs), j, s, k, e, o)))

# Users
# -----

# what the test of the def k asks
def Calls(+ds: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> Names():
  Eg.Def.names(Nm.Trie.get(Bk.Def, k, ds))

def calls.good(ks: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +g: St.Good(s)) -> St.Good(Eg.Picked.calls(ks, cs, ds, s)):
  match ks:
    case Nil{}:
      g
    case Con{+k, +rest}:
      calls.good(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, k), cs), k, s), unless.good(Eg.Picked.misses(Calls(ds, k), cs), k, s, g))

def calls.keep(js: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(s), k)) -> St.In(Eg.Picked.names(Eg.Picked.calls(js, cs, ds, s)), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      calls.keep(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, j), cs), j, s), k, unless.keep(Eg.Picked.misses(Calls(ds, j), cs), j, s, k, h))

# FACT: a def of ks that asks for a name of cs is put in
def calls.here(ks: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +g: St.Good(s), i: St.In(ks, k), +n: {Eg.Picked.misses(Calls(ds, k), cs) == False{} : Bool}) -> St.In(Eg.Picked.names(Eg.Picked.calls(ks, cs, ds, s)), k):
  match ks:
    case Nil{}:
      K.ff(St.In(Eg.Picked.names(s), k), i)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool} -> St.In(Eg.Picked.names(Eg.Picked.calls(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, j), cs), j, s))), k), e => i2 => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.In(Eg.Picked.names(Eg.Picked.calls(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, _), cs), _, s))), k); calls.keep(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, k), cs), k, s), k, unless.here(Eg.Picked.misses(Calls(ds, k), cs), k, s, g, n))), e => i2 => calls.here(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, j), cs), j, s), k, unless.good(Eg.Picked.misses(Calls(ds, j), cs), j, s, g), i2, n))(i)

# FACT: a def that asks for no name of cs is not put in
def calls.miss(js: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +m: {Eg.Picked.misses(Calls(ds, k), cs) == True{} : Bool}, +o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.calls(js, cs, ds, s)), k):
  match js:
    case Nil{}:
      o
    case Con{+j, +rest}:
      calls.miss(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, j), cs), j, s), k, m, By.bool.of(Sd.Name.is_eq(j, k), b => St.Out(Eg.Picked.names(Eg.Picked.unless(Eg.Picked.misses(Calls(ds, j), cs), j, s)), k), e => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.Out(Eg.Picked.names(Eg.Picked.unless(Eg.Picked.misses(Calls(ds, _), cs), _, s)), k); %Equal.sym(Bool, Eg.Picked.misses(Calls(ds, k), cs), True{}, m) : St.Out(Eg.Picked.names(Eg.Picked.unless(_, k, s)), k); o), e => unless.other(Eg.Picked.misses(Calls(ds, j), cs), j, s, k, e, o)))

# FACT: a def of ks with an object that comes from a name of cs goes
def hit.here(ks: Names(), +cs: Eg.Picked, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, i: St.In(ks, k), +h: {Eg.Entry.hit(Nm.Trie.get(Eg.Entry, k, es), cs) == True{} : Bool}) -> St.In(Eg.Names.hit(ks, cs, es), k):
  match ks:
    case Nil{}:
      K.ff(St.In(ks, k), i)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool} -> St.In(Eg.Names.hit(Con{j, rest}, cs, es), k), e => i2 => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.In(Eg.Names.hit.if(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, _, es), cs), _, Eg.Names.hit(rest, cs, es)), k); By.bool(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, k, es), cs), +b2 => @h2: {b2 == True{} : Bool} -> St.In(Eg.Names.hit.if(b2, k, Eg.Names.hit(rest, cs, es)), k), h2 => St.in.here(k, Eg.Names.hit(rest, cs, es)), h2 => K.ff(St.In(Eg.Names.hit(rest, cs, es), k), h2))(h)), e => +i2 => By.bool(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, j, es), cs), b3 => St.In(Eg.Names.hit.if(b3, j, Eg.Names.hit(rest, cs, es)), k), St.in.there(j, Eg.Names.hit(rest, cs, es), k, hit.here(rest, cs, es, k, i2, h)), hit.here(rest, cs, es, k, i2, h)))(i)

def out.hit(+o: Bui.Out, +cs: Eg.Picked, +i: List<&2, Word(8n)>, n: St.In(Bui.Out.names(o), i), h: {Eg.Picked.has(cs, i) == True{} : Bool}) -> {Eg.Out.hit(Some{o}, cs) == True{} : Bool}:
  %Equal.sym(Bool, Eg.Picked.misses(Bui.Out.names(o), cs), False{}, misses.no(Bui.Out.names(o), cs, i, n, h)) : {Bool.not(_) == True{} : Bool}
  {==}

def three(c: Maybe<&2, Bui.Out>, v: Maybe<&2, Bui.Out>, t: Maybe<&2, Bui.Out>, +cs: Eg.Picked) -> Bool:
  Bool.or(Bool.or(Eg.Out.hit(c, cs), Eg.Out.hit(v, cs)), Eg.Out.hit(t, cs))

# FACT: an entry with an object that comes from a name of cs
def entry.hit(e: Maybe<&2, Eg.Entry>, s: Nt.Side, +o: Bui.Out, +cs: Eg.Picked, +i: List<&2, Word(8n)>, eo: {Eg.Entry.out(e, s) == Some{o} : Maybe<&2, Bui.Out>}, n: St.In(Bui.Out.names(o), i), h: {Eg.Picked.has(cs, i) == True{} : Bool}) -> {Eg.Entry.hit(e, cs) == True{} : Bool}:
  match e s:
    case Some{Eg.Entry{_, +c, +v, +t}} Nt.Side.call{}:
      %Equal.sym(Maybe<&2, Bui.Out>, c, Some{o}, eo) : {three(_, v, t, cs) == True{} : Bool}
      St.or.l(Bool.or(Eg.Out.hit(Some{o}, cs), Eg.Out.hit(v, cs)), Eg.Out.hit(t, cs), St.or.l(Eg.Out.hit(Some{o}, cs), Eg.Out.hit(v, cs), out.hit(o, cs, i, n, h)))
    case Some{Eg.Entry{_, +c, +v, +t}} Nt.Side.value{}:
      %Equal.sym(Maybe<&2, Bui.Out>, v, Some{o}, eo) : {three(c, _, t, cs) == True{} : Bool}
      St.or.l(Bool.or(Eg.Out.hit(c, cs), Eg.Out.hit(Some{o}, cs)), Eg.Out.hit(t, cs), St.or.r(Eg.Out.hit(c, cs), Eg.Out.hit(Some{o}, cs), out.hit(o, cs, i, n, h)))
    case Some{Eg.Entry{_, +c, +v, +t}} Nt.Side.tree{}:
      %Equal.sym(Maybe<&2, Bui.Out>, t, Some{o}, eo) : {three(c, v, _, cs) == True{} : Bool}
      St.or.r(Bool.or(Eg.Out.hit(c, cs), Eg.Out.hit(v, cs)), Eg.Out.hit(Some{o}, cs), out.hit(o, cs, i, n, h))
    case None{} _:
      Kt.none.some(Bui.Out, {False{} == True{} : Bool}, o, eo)

def hit.other(b: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}, o: St.Out(ks, k)) -> St.Out(Eg.Names.hit.if(b, j, ks), k):
  match b:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, n) : {Bool.or(_, Eg.Names.has(ks, k)) == False{} : Bool}
      o
    case False{}:
      o

# a def that does not use the names does not go
def hit.out(ks: Names(), +cs: Eg.Picked, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +o: St.Out(ks, k)) -> St.Out(Eg.Names.hit(ks, cs, es), k):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      hit.other(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, j, es), cs), j, Eg.Names.hit(rest, cs, es), k, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o), hit.out(rest, cs, es, k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o)))

def dropped.out(wide: Bool, +ks: Names(), +cs: Names(), +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +o: St.Out(ks, k)) -> St.Out(Eg.Names.dropped(wide, ks, cs, es), k):
  match wide:
    case False{}:
      o
    case True{}:
      hit.out(ks, Eg.Picked.of(cs), es, k, o)

# FACT: a def without such an object stays
def hit.miss(ks: Names(), +cs: Eg.Picked, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +m: {Eg.Entry.hit(Nm.Trie.get(Eg.Entry, k, es), cs) == False{} : Bool}) -> St.Out(Eg.Names.hit(ks, cs, es), k):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => St.Out(Eg.Names.hit.if(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, j, es), cs), j, Eg.Names.hit(rest, cs, es)), k), e => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.Out(Eg.Names.hit.if(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, _, es), cs), _, Eg.Names.hit(rest, cs, es)), k); %Equal.sym(Bool, Eg.Entry.hit(Nm.Trie.get(Eg.Entry, k, es), cs), False{}, m) : St.Out(Eg.Names.hit.if(_, k, Eg.Names.hit(rest, cs, es)), k); hit.miss(rest, cs, es, k, m)), e => hit.other(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, j, es), cs), j, Eg.Names.hit(rest, cs, es), k, e, hit.miss(rest, cs, es, k, m)))

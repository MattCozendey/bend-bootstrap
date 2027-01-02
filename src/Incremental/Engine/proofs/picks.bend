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
import ../../../Shared/proofs/kit.bend as Kt
import ../impl.bend as Eg
import ./sets.bend as St
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# FACT: cs does not miss names one of which it has
def misses.no(xs: Names(), +cs: Eg.Picked, +i: List<&2, Word(8n)>, n: St.In(xs, i), +h: Kt.Yes(Eg.Picked.has(cs, i))) -> Kt.No(Eg.Picked.misses(xs, cs)):
  match xs:
    case Nil{}:
      Kt.ff(Kt.No(True{}), n)
    case Con{+j, +rest}:
      -t1 = Eg.Picked.misses(rest, cs)
      By.bool.of(Sd.Name.is_eq(j, i), b => @n2: Kt.Yes(Bool.or(b, Sd.Names.has(rest, i))) -> Kt.No(Eg.Picked.misses(Con{j, rest}, cs)), e => n2 => (%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : Kt.No(Bool.and(Bool.not(Eg.Picked.has(cs, _)), t1)); %Equal.sym(Bool, Eg.Picked.has(cs, i), True{}, h) : Kt.No(Bool.and(Bool.not(_), t1)); {==}), e => n2 => By.bool(Bool.not(Eg.Picked.has(cs, j)), a => Kt.No(Bool.and(a, t1)), misses.no(rest, cs, i, n2, h), {==}))(n)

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

def unless.here(no: Bool, +k: List<&2, Word(8n)>, +s: Eg.Picked, +g: St.Good(s), n: Kt.No(no)) -> St.In(Eg.Picked.names(Eg.Picked.unless(no, k, s)), k):
  match no:
    case True{}:
      Kt.ft(St.In(Eg.Picked.names(s), k), n)
    case False{}:
      St.add.here(k, s, g)

# another name than j is not put in
def add.other(+j: List<&2, Word(8n)>, +s: Eg.Picked, +k: List<&2, Word(8n)>, n: Kt.No(Sd.Name.is_eq(j, k)), o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.add(j, s)), k):
  {\{True: \{Eg.Picked: _ => _ => o2 => o2; \{}}; \{False: \{Eg.Picked: ks => _ => o2 => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, n) : Kt.No(Bool.or(_, Sd.Names.has(ks, k))); o2); \{}}; \{}}} : @b2: Bool -> @s2: Eg.Picked -> @o2: St.Out(Eg.Picked.names(s2), k) -> St.Out(Eg.Picked.names(Eg.Picked.if(b2, j, s2)), k)}(Eg.Picked.has(s, j), s, o)

def unless.other(no: Bool, +j: List<&2, Word(8n)>, +s: Eg.Picked, +k: List<&2, Word(8n)>, n: Kt.No(Sd.Name.is_eq(j, k)), o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.unless(no, j, s)), k):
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
def looks.here(ks: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +g: St.Good(s), i: St.In(ks, k), +n: Kt.No(Eg.Picked.misses(Looks(ds, k), cs))) -> St.In(Eg.Picked.names(Eg.Picked.looks(ks, cs, ds, s)), k):
  match ks:
    case Nil{}:
      Kt.ff(St.In(Eg.Picked.names(s), k), i)
    case Con{+j, +rest}:
      +t1 = Eg.Picked.misses(Looks(ds, j), cs)
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: Kt.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> St.In(Eg.Picked.names(Eg.Picked.looks(rest, cs, ds, Eg.Picked.unless(t1, j, s))), k), e => i2 => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.In(Eg.Picked.names(Eg.Picked.looks(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, _), cs), _, s))), k); looks.keep(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Looks(ds, k), cs), k, s), k, unless.here(Eg.Picked.misses(Looks(ds, k), cs), k, s, g, n))), e => i2 => looks.here(rest, cs, ds, Eg.Picked.unless(t1, j, s), k, unless.good(t1, j, s, g), i2, n))(i)

# FACT: a def that asks for no name of cs is not put in
def looks.miss(js: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +m: Kt.Yes(Eg.Picked.misses(Looks(ds, k), cs)), +o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.looks(js, cs, ds, s)), k):
  match js:
    case Nil{}:
      o
    case Con{+j, +rest}:
      +t1 = Eg.Picked.misses(Looks(ds, j), cs)
      looks.miss(rest, cs, ds, Eg.Picked.unless(t1, j, s), k, m, By.bool.of(Sd.Name.is_eq(j, k), b => St.Out(Eg.Picked.names(Eg.Picked.unless(t1, j, s)), k), e => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.Out(Eg.Picked.names(Eg.Picked.unless(Eg.Picked.misses(Looks(ds, _), cs), _, s)), k); %Equal.sym(Bool, Eg.Picked.misses(Looks(ds, k), cs), True{}, m) : St.Out(Eg.Picked.names(Eg.Picked.unless(_, k, s)), k); o), e => unless.other(t1, j, s, k, e, o)))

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
def calls.here(ks: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +g: St.Good(s), i: St.In(ks, k), +n: Kt.No(Eg.Picked.misses(Calls(ds, k), cs))) -> St.In(Eg.Picked.names(Eg.Picked.calls(ks, cs, ds, s)), k):
  match ks:
    case Nil{}:
      Kt.ff(St.In(Eg.Picked.names(s), k), i)
    case Con{+j, +rest}:
      +t1 = Eg.Picked.misses(Calls(ds, j), cs)
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: Kt.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> St.In(Eg.Picked.names(Eg.Picked.calls(rest, cs, ds, Eg.Picked.unless(t1, j, s))), k), e => i2 => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.In(Eg.Picked.names(Eg.Picked.calls(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, _), cs), _, s))), k); calls.keep(rest, cs, ds, Eg.Picked.unless(Eg.Picked.misses(Calls(ds, k), cs), k, s), k, unless.here(Eg.Picked.misses(Calls(ds, k), cs), k, s, g, n))), e => i2 => calls.here(rest, cs, ds, Eg.Picked.unless(t1, j, s), k, unless.good(t1, j, s, g), i2, n))(i)

# FACT: a def that asks for no name of cs is not put in
def calls.miss(js: Names(), +cs: Eg.Picked, +ds: Nm.Trie<Bk.Def>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +m: Kt.Yes(Eg.Picked.misses(Calls(ds, k), cs)), +o: St.Out(Eg.Picked.names(s), k)) -> St.Out(Eg.Picked.names(Eg.Picked.calls(js, cs, ds, s)), k):
  match js:
    case Nil{}:
      o
    case Con{+j, +rest}:
      +t1 = Eg.Picked.misses(Calls(ds, j), cs)
      calls.miss(rest, cs, ds, Eg.Picked.unless(t1, j, s), k, m, By.bool.of(Sd.Name.is_eq(j, k), b => St.Out(Eg.Picked.names(Eg.Picked.unless(t1, j, s)), k), e => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.Out(Eg.Picked.names(Eg.Picked.unless(Eg.Picked.misses(Calls(ds, _), cs), _, s)), k); %Equal.sym(Bool, Eg.Picked.misses(Calls(ds, k), cs), True{}, m) : St.Out(Eg.Picked.names(Eg.Picked.unless(_, k, s)), k); o), e => unless.other(t1, j, s, k, e, o)))

# FACT: a def of ks with an object that comes from a name of cs goes
def hit.here(ks: Names(), +cs: Eg.Picked, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, i: St.In(ks, k), +h: Kt.Yes(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, k, es), cs))) -> St.In(Eg.Names.hit(ks, cs, es), k):
  match ks:
    case Nil{}:
      Kt.ff(St.In(ks, k), i)
    case Con{+j, +rest}:
      +t1 = Eg.Names.hit(rest, cs, es)
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: Kt.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> St.In(Eg.Names.hit(Con{j, rest}, cs, es), k), e => i2 => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.In(Sd.Names.put_if(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, _, es), cs), _, t1), k); By.bool(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, k, es), cs), +b2 => @h2: Kt.Yes(b2) -> St.In(Sd.Names.put_if(b2, k, t1), k), h2 => St.in.here(k, t1), h2 => Kt.ff(St.In(t1, k), h2))(h)), e => +i2 => By.bool(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, j, es), cs), b3 => St.In(Sd.Names.put_if(b3, j, t1), k), St.in.there(j, t1, k, hit.here(rest, cs, es, k, i2, h)), hit.here(rest, cs, es, k, i2, h)))(i)

def out.hit(+o: Bui.Out, +cs: Eg.Picked, +i: List<&2, Word(8n)>, n: St.In(Bui.Out.names(o), i), h: Kt.Yes(Eg.Picked.has(cs, i))) -> Kt.Yes(Eg.Out.hit(Some{o}, cs)):
  %Equal.sym(Bool, Eg.Picked.misses(Bui.Out.names(o), cs), False{}, misses.no(Bui.Out.names(o), cs, i, n, h)) : Kt.Yes(Bool.not(_))
  {==}

def three(c: Maybe<&2, Bui.Out>, v: Maybe<&2, Bui.Out>, t: Maybe<&2, Bui.Out>, +cs: Eg.Picked) -> Bool:
  Bool.or(Bool.or(Eg.Out.hit(c, cs), Eg.Out.hit(v, cs)), Eg.Out.hit(t, cs))

# FACT: an entry with an object that comes from a name of cs
def entry.hit(e: Maybe<&2, Eg.Entry>, s: Nt.Side, +o: Bui.Out, +cs: Eg.Picked, +i: List<&2, Word(8n)>, eo: {Eg.Entry.out(e, s) == Some{o} : Maybe<&2, Bui.Out>}, n: St.In(Bui.Out.names(o), i), h: Kt.Yes(Eg.Picked.has(cs, i))) -> Kt.Yes(Eg.Entry.hit(e, cs)):
  match e s:
    case Some{Eg.Entry{_, +c, +v, +t}} Nt.Side.call{}:
      %Equal.sym(Maybe<&2, Bui.Out>, c, Some{o}, eo) : Kt.Yes(three(_, v, t, cs))
      Bo.or.l(Bool.or(Eg.Out.hit(Some{o}, cs), Eg.Out.hit(v, cs)), Eg.Out.hit(t, cs), Bo.or.l(Eg.Out.hit(Some{o}, cs), Eg.Out.hit(v, cs), out.hit(o, cs, i, n, h)))
    case Some{Eg.Entry{_, +c, +v, +t}} Nt.Side.value{}:
      %Equal.sym(Maybe<&2, Bui.Out>, v, Some{o}, eo) : Kt.Yes(three(c, _, t, cs))
      Bo.or.l(Bool.or(Eg.Out.hit(c, cs), Eg.Out.hit(Some{o}, cs)), Eg.Out.hit(t, cs), Bo.or.r(Eg.Out.hit(c, cs), Eg.Out.hit(Some{o}, cs), out.hit(o, cs, i, n, h)))
    case Some{Eg.Entry{_, +c, +v, +t}} Nt.Side.tree{}:
      %Equal.sym(Maybe<&2, Bui.Out>, t, Some{o}, eo) : Kt.Yes(three(c, v, _, cs))
      Bo.or.r(Bool.or(Eg.Out.hit(c, cs), Eg.Out.hit(v, cs)), Eg.Out.hit(Some{o}, cs), out.hit(o, cs, i, n, h))
    case None{} _:
      Kt.none.some(Bui.Out, Kt.Yes(False{}), o, eo)

def hit.other(b: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +k: List<&2, Word(8n)>, n: Kt.No(Sd.Name.is_eq(j, k)), o: St.Out(ks, k)) -> St.Out(Sd.Names.put_if(b, j, ks), k):
  match b:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, n) : Kt.No(Bool.or(_, Sd.Names.has(ks, k)))
      o
    case False{}:
      o

# a def that does not use the names does not go
def hit.out(ks: Names(), +cs: Eg.Picked, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +o: St.Out(ks, k)) -> St.Out(Eg.Names.hit(ks, cs, es), k):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      hit.other(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, j, es), cs), j, Eg.Names.hit(rest, cs, es), k, Kt.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o), hit.out(rest, cs, es, k, Kt.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o)))

def dropped.out(wide: Bool, +ks: Names(), +cs: Names(), +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +o: St.Out(ks, k)) -> St.Out(Eg.Names.dropped(wide, ks, cs, es), k):
  match wide:
    case False{}:
      o
    case True{}:
      hit.out(ks, Eg.Picked.of(cs), es, k, o)

# FACT: a def without such an object stays
def hit.miss(ks: Names(), +cs: Eg.Picked, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +m: Kt.No(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, k, es), cs))) -> St.Out(Eg.Names.hit(ks, cs, es), k):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +t2 = Eg.Entry.hit(Nm.Trie.get(Eg.Entry, j, es), cs)
      +t1 = Eg.Names.hit(rest, cs, es)
      By.bool.of(Sd.Name.is_eq(j, k), b => St.Out(Sd.Names.put_if(t2, j, t1), k), e => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.Out(Sd.Names.put_if(Eg.Entry.hit(Nm.Trie.get(Eg.Entry, _, es), cs), _, t1), k); %Equal.sym(Bool, Eg.Entry.hit(Nm.Trie.get(Eg.Entry, k, es), cs), False{}, m) : St.Out(Sd.Names.put_if(_, k, t1), k); hit.miss(rest, cs, es, k, m)), e => hit.other(t2, j, t1, k, e, hit.miss(rest, cs, es, k, m)))

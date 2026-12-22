import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Naive/impl.bend as Nv
import ../../Compiler/Prims/impl.bend as Pm
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Face/impl.bend as Fc
import ../../Compiler/Drive/impl.bend as Dr
import ../../Compiler/Object/impl.bend as Ob
import ../../Compiler/Build/impl.bend as Bd
import ../impl.bend as Inc

# Engine
# ======
#
# The compiler of a book that changes: it holds the defs, what src/Compiler/Build
# says of them, and the objects that it made. An edit does again only the
# signatures and the interfaces that it can change, and drops the objects that
# come from them; the next compile makes those that it needs and that are not
# there. So an edit in the body of a large def compiles this def alone. The
# program that comes out is the one that a fresh compile of the defs gives
# (spec.bend).

# Equality
# --------

def Bool.same(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def Quan.same(p: Bk.Quan, q: Bk.Quan) -> Bool:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      True{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      True{}
    case _ _:
      False{}

def Names.same(ks: List<&2, List<&2, Word(8n)>>, js: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks js:
    case Nil{} Nil{}:
      True{}
    case Con{k, r} Con{j, s}:
      Sd.Name.is_eq(k, j) && Names.same(r, s)
    case _ _:
      False{}

def Term.same(t: Bk.Term, u: Bk.Term) -> Bool:
  match t u:
    case Bk.Term.Var{i} Bk.Term.Var{j}:
      Nat.is_eq(i, j)
    case Bk.Term.Ref{k} Bk.Term.Ref{j}:
      Sd.Name.is_eq(k, j)
    case Bk.Term.Ann{x, a} Bk.Term.Ann{y, b}:
      Term.same(x, y) && Term.same(a, b)
    case Bk.Term.Let{p, v, f} Bk.Term.Let{q, w, g}:
      Quan.same(p, q) && Term.same(v, w) && Term.same(f, g)
    case Bk.Term.Typ{x} Bk.Term.Typ{y}:
      Term.same(x, y)
    case Bk.Term.Min{a, b} Bk.Term.Min{c, d}:
      Term.same(a, c) && Term.same(b, d)
    case Bk.Term.All{p, a, b} Bk.Term.All{q, c, d}:
      Quan.same(p, q) && Term.same(a, c) && Term.same(b, d)
    case Bk.Term.Lam{p, f} Bk.Term.Lam{q, g}:
      Quan.same(p, q) && Term.same(f, g)
    case Bk.Term.App{p, f, x} Bk.Term.App{q, g, y}:
      Quan.same(p, q) && Term.same(f, g) && Term.same(x, y)
    case Bk.Term.Sig{p, a, b} Bk.Term.Sig{q, c, d}:
      Quan.same(p, q) && Term.same(a, c) && Term.same(b, d)
    case Bk.Term.Tup{p, a, b} Bk.Term.Tup{q, c, d}:
      Quan.same(p, q) && Term.same(a, c) && Term.same(b, d)
    case Bk.Term.Prj{h} Bk.Term.Prj{i}:
      Term.same(h, i)
    case Bk.Term.Enu{ks} Bk.Term.Enu{js}:
      Names.same(ks, js)
    case Bk.Term.Lab{k} Bk.Term.Lab{j}:
      Sd.Name.is_eq(k, j)
    case Bk.Term.Mat{k, h, m} Bk.Term.Mat{j, i, n}:
      Sd.Name.is_eq(k, j) && Term.same(h, i) && Term.same(m, n)
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      True{}
    case Bk.Term.Eql{a, b, t2} Bk.Term.Eql{c, d, u2}:
      Term.same(a, c) && Term.same(b, d) && Term.same(t2, u2)
    case Bk.Term.Rfl{} Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Rwt{e, p, f} Bk.Term.Rwt{d, q, g}:
      Term.same(e, d) && Term.same(p, q) && Term.same(f, g)
    case _ _:
      False{}

def Def.same(d: Maybe<&2, Bk.Def>, e: Maybe<&2, Bk.Def>) -> Bool:
  match d e:
    case Some{Bk.Def{k, t, v, o}} Some{Bk.Def{j, u, w, p}}:
      Sd.Name.is_eq(k, j) && Term.same(v, w) && Term.same(t, u) && Bool.same(o, p)
    case None{} None{}:
      True{}
    case _ _:
      False{}

def Def.names(d: Maybe<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match d:
    case Some{d0}:
      Bd.Def.names(d0)
    case None{}:
      Nil{}

def Sig.same(f: Maybe<&2, Nv.Sig>, g: Maybe<&2, Nv.Sig>) -> Bool:
  match f g:
    case Some{Nv.Sig.fun{m}} Some{Nv.Sig.fun{n}}:
      Nat.is_eq(m, n)
    case Some{Nv.Sig.run{}} Some{Nv.Sig.run{}}:
      True{}
    case None{} None{}:
      True{}
    case _ _:
      False{}

def Flags.same(as: List<&2, Bool>, bs: List<&2, Bool>) -> Bool:
  match as bs:
    case Nil{} Nil{}:
      True{}
    case Con{a, r} Con{b, s}:
      Bool.same(a, b) && Flags.same(r, s)
    case _ _:
      False{}

# Sets of names
# -------------

# the names ks, each of them once, and a trie that has them
type Picked is Data:
  Picked{ks: List<&2, List<&2, Word(8n)>>, t: Nm.Trie<Unit>}

def Picked.empty() -> Picked:
  Picked{Nil{}, Nm.Trie.empty{}}

def Picked.names(s: Picked) -> List<&2, List<&2, Word(8n)>>:
  match s:
    case Picked{ks, _}:
      ks

def Picked.has(s: Picked, k: List<&2, Word(8n)>) -> Bool:
  match s:
    case Picked{_, t}:
      Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, t))

def Picked.if(has: Bool, +k: List<&2, Word(8n)>, s: Picked) -> Picked:
  match has s:
    case True{} s0:
      s0
    case False{} Picked{ks, t}:
      Picked{Con{k, ks}, Nm.Trie.set(Unit, k, Some{Unit{}}, t)}

def Picked.add(+k: List<&2, Word(8n)>, +s: Picked) -> Picked:
  Picked.if(Picked.has(s, k), k, s)

def Picked.adds(ks: List<&2, List<&2, Word(8n)>>, s: Picked) -> Picked:
  match ks:
    case Nil{}:
      s
    case Con{k, rest}:
      Picked.adds(rest, Picked.add(k, s))

# those of the names js that s does not have
def Picked.others.if(has: Bool, k: List<&2, Word(8n)>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match has:
    case True{}:
      js
    case False{}:
      Con{k, js}

def Picked.others(js: List<&2, List<&2, Word(8n)>>, +s: Picked) -> List<&2, List<&2, Word(8n)>>:
  match js:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Picked.others.if(Picked.has(s, k), k, Picked.others(rest, s))

# whether s has none of the names ks
def Picked.misses(ks: List<&2, List<&2, Word(8n)>>, +s: Picked) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.not(Picked.has(s, k)) && Picked.misses(rest, s)

# Users
# -----
#
# For each name, the defs that use it: a def uses the names in its term, and when
# it has an object, those that the object comes from.

def Users.get(us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, j: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Maybe.default(&2, List<&2, List<&2, Word(8n)>>, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, j, us), Nil{})

# s with the users of the names js
def Users.all(js: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, s: Picked) -> Picked:
  match js:
    case Nil{}:
      s
    case Con{j, rest}:
      Users.all(rest, us, Picked.adds(Users.get(us, j), s))

def Users.list(ks: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match ks:
    case Nil{}:
      None{}
    case Con{k, rest}:
      Some{Con{k, rest}}

def Users.set(+j: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Nm.Trie.set(List<&2, List<&2, Word(8n)>>, j, Users.list(ks), us)

# the def k uses the names js too
def Users.add(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match js:
    case Nil{}:
      us
    case Con{+j, rest}:
      Users.add(rest, k, Users.set(j, Con{k, Users.get(us, j)}, us))

def Names.without.if(same: Bool, j: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match same:
    case True{}:
      ks
    case False{}:
      Con{j, ks}

def Names.without(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+j, rest}:
      Names.without.if(Sd.Name.is_eq(j, k), j, Names.without(rest, k))

# the def k uses the names js no more
def Users.drop(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match js:
    case Nil{}:
      us
    case Con{+j, rest}:
      Users.drop(rest, k, Users.set(j, Names.without(Users.get(us, j), k), us))

# Engines
# -------

# what an engine keeps of a def: the names that it uses, and the objects of its
# sides, when they are there
type Entry is Data:
  Entry{ks: List<&2, List<&2, Word(8n)>>, c: Maybe<&2, Bd.Out>, v: Maybe<&2, Bd.Out>, t: Maybe<&2, Bd.Out>}

type Engine is Data:
  Engine{
    # the object of the runtime
    rt: Ob.Obj,
    ds: Nm.Trie<Bk.Def>,
    kn: Bd.Known,
    es: Nm.Trie<Entry>,
    us: Nm.Trie<List<&2, List<&2, Word(8n)>>>,
    # for each name, the defs that look at it to see whether they are primitives
    ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>,
    # whether the last program was too large, so that it has only plain code
    pl: Bool}

# an engine with no defs. rt: the object of the runtime; n: how many defs the
# optimizer may put in place of calls, in each object
def Engine.open(rt: Ob.Obj, n: Nat) -> Engine:
  Engine{rt, Nm.Trie.empty{}, Bd.Known{n, Nm.Trie.empty{}, Nm.Trie.empty{}}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, False{}}

def Engine.runtime(st: Engine) -> Ob.Obj:
  match st:
    case Engine{rt, _, _, _, _, _, _}:
      rt

def Engine.defs(st: Engine) -> Nm.Trie<Bk.Def>:
  match st:
    case Engine{_, ds, _, _, _, _, _}:
      ds

def Engine.known(st: Engine) -> Bd.Known:
  match st:
    case Engine{_, _, kn, _, _, _, _}:
      kn

def Engine.entries(st: Engine) -> Nm.Trie<Entry>:
  match st:
    case Engine{_, _, _, es, _, _, _}:
      es

def Engine.users(st: Engine) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match st:
    case Engine{_, _, _, _, us, _, _}:
      us

def Engine.lookers(st: Engine) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match st:
    case Engine{_, _, _, _, _, ws, _}:
      ws

def Engine.is_plain(st: Engine) -> Bool:
  match st:
    case Engine{_, _, _, _, _, _, pl}:
      pl

def Entry.names(e: Maybe<&2, Entry>) -> List<&2, List<&2, Word(8n)>>:
  match e:
    case Some{Entry{ks, _, _, _}}:
      ks
    case None{}:
      Nil{}

def Entry.out(e: Maybe<&2, Entry>, s: Nt.Side) -> Maybe<&2, Bd.Out>:
  match e s:
    case Some{Entry{_, c, _, _}} Nt.Side.call{}:
      c
    case Some{Entry{_, _, v, _}} Nt.Side.value{}:
      v
    case Some{Entry{_, _, _, t}} Nt.Side.tree{}:
      t
    case None{} _:
      None{}

# the entry of a def that uses the names ks and has no object
def Entry.empty(ks: List<&2, List<&2, Word(8n)>>) -> Entry:
  Entry{ks, None{}, None{}, None{}}

# the entry e with the object o for the side s, which uses the names ks
def Entry.with(e: Entry, s: Nt.Side, o: Bd.Out, ks: List<&2, List<&2, Word(8n)>>) -> Entry:
  match e s:
    case Entry{_, _, v, t} Nt.Side.call{}:
      Entry{ks, Some{o}, v, t}
    case Entry{_, c, _, t} Nt.Side.value{}:
      Entry{ks, c, Some{o}, t}
    case Entry{_, c, v, _} Nt.Side.tree{}:
      Entry{ks, c, v, Some{o}}

def Entry.bare(ks: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, Entry>:
  match ks:
    case Nil{}:
      None{}
    case Con{k, rest}:
      Some{Entry.empty(Con{k, rest})}

def Picked.of(ks: List<&2, List<&2, Word(8n)>>) -> Picked:
  Picked.adds(ks, Picked.empty())

# the def k uses the names of new, and no longer the other ones of old
def Users.move(+old: Picked, +new: Picked, +k: List<&2, Word(8n)>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Users.add(Picked.others(Picked.names(new), old), k, Users.drop(Picked.others(Picked.names(old), new), k, us))

# What an edit changes
# --------------------

# the names whose defs are not what they were, and those whose signatures are
# not
type Diff is Data:
  Diff{ks: Picked, ss: Picked}

def Diff.defs(r: Diff) -> Picked:
  match r:
    case Diff{ks, _}:
      ks

def Diff.sigs(r: Diff) -> Picked:
  match r:
    case Diff{_, ss}:
      ss

def Diff.sig(same: Bool, k: List<&2, Word(8n)>, r: Diff) -> Diff:
  match same r:
    case True{} r0:
      r0
    case False{} Diff{ks, ss}:
      Diff{ks, Picked.add(k, ss)}

def Diff.def(same: Bool, +k: List<&2, Word(8n)>, f: Maybe<&2, Nv.Sig>, g: Maybe<&2, Nv.Sig>, r: Diff) -> Diff:
  match same r:
    case True{} r0:
      r0
    case False{} Diff{ks, ss}:
      Diff.sig(Sig.same(f, g), k, Diff{Picked.add(k, ks), ss})

# r with those of the names js that say something else in ds and sg than in es
# and fg
def Diff.of(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, r: Diff) -> Diff:
  match js:
    case Nil{}:
      r
    case Con{+k, rest}:
      Diff.of(rest, es, fg, ds, sg,
        Diff.def(Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))

# whether what goes in place of the calls of a small def is what it was: the def
# is, and it names no def of ss, whose signatures are not
def Small.same(d: Maybe<&2, Bk.Def>, +e: Maybe<&2, Bk.Def>, ss: Picked) -> Bool:
  Def.same(d, e) && Picked.misses(Def.names(e), ss)

# whether a def is what it was to the ones that name it. A primitive that was
# edited, or is new, counts as another one
def Iface.same(i: Maybe<&2, Bd.Iface>, j: Maybe<&2, Bd.Iface>, small: Unit -> Bool) -> Bool:
  match i j:
    case Some{Bd.Iface{Fc.Info{ds, w, None{}, None{}}, Nil{}}} Some{Bd.Iface{Fc.Info{es, v, None{}, None{}}, Nil{}}}:
      Flags.same(ds, es) && Nat.is_eq(w, v)
    case Some{Bd.Iface{Fc.Info{_, _, Some{_}, None{}}, _}} Some{Bd.Iface{Fc.Info{_, _, Some{_}, None{}}, _}}:
      small(Unit{})
    case None{} None{}:
      True{}
    case _ _:
      False{}

# the Iface of all defs, and the names that say something else than before
type Ifaces is Data:
  Ifaces{ifs: Nm.Trie<Bd.Iface>, cs: List<&2, List<&2, Word(8n)>>}

def Ifaces.trie(r: Ifaces) -> Nm.Trie<Bd.Iface>:
  match r:
    case Ifaces{ifs, _}:
      ifs

def Ifaces.changed(r: Ifaces) -> List<&2, List<&2, Word(8n)>>:
  match r:
    case Ifaces{_, cs}:
      cs

def Ifaces.if(same: Bool, +k: List<&2, Word(8n)>, i: Maybe<&2, Bd.Iface>, r: Ifaces) -> Ifaces:
  match same r:
    case True{} r0:
      r0
    case False{} Ifaces{ifs, cs}:
      Ifaces{Nm.Trie.set(Bd.Iface, k, i, ifs), Con{k, cs}}

def Iface.of(d: Maybe<&2, Bk.Def>, sg: Nm.Trie<Nv.Sig>, ds: Nm.Trie<Bk.Def>) -> Maybe<&2, Bd.Iface>:
  match d:
    case Some{d0}:
      Some{Bd.Def.iface(sg, ds, d0)}
    case None{}:
      None{}

def Ifaces.step(+k: List<&2, Word(8n)>, +i: Maybe<&2, Bd.Iface>, +d: Maybe<&2, Bk.Def>, +e: Maybe<&2, Bk.Def>, +ss: Picked, +r: Ifaces) -> Ifaces:
  Ifaces.if(Iface.same(Nm.Trie.get(Bd.Iface, k, Ifaces.trie(r)), i, u => Small.same(d, e, ss)), k, i, r)

# r with those of the names js done again. es: the defs before; ds, sg: the defs
# now, and their signatures
def Ifaces.redo(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ss: Picked, r: Ifaces) -> Ifaces:
  match js:
    case Nil{}:
      r
    case Con{+k, rest}:
      +d = Nm.Trie.get(Bk.Def, k, ds)
      Ifaces.redo(rest, es, ds, sg, ss, Ifaces.step(k, Iface.of(d, sg, ds), Nm.Trie.get(Bk.Def, k, es), d, ss, r))

# es without the objects of the defs js
def Entries.drop(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Entry>) -> Nm.Trie<Entry>:
  match js:
    case Nil{}:
      es
    case Con{+k, rest}:
      Entries.drop(rest, Nm.Trie.set(Entry, k, Entry.bare(Entry.names(Nm.Trie.get(Entry, k, es))), es))

# the names that a def uses whose term is now that of d: those of old and those in
# this term
def Names.renewed(d: Maybe<&2, Bk.Def>, old: List<&2, List<&2, Word(8n)>>) -> Picked:
  match d:
    case Some{d0}:
      Picked.adds(Bd.Def.names(d0), Picked.of(old))
    case None{}:
      Picked.empty()

# es without the objects of the defs js, whose terms are now those of ds
def Entries.renew(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Entry>) -> Nm.Trie<Entry>:
  match js:
    case Nil{}:
      es
    case Con{+k, rest}:
      Entries.renew(rest, ds, Nm.Trie.set(Entry, k, Entry.bare(Picked.names(Names.renewed(Nm.Trie.get(Bk.Def, k, ds), Entry.names(Nm.Trie.get(Entry, k, es))))), es))

# the users us, when the terms of the defs js are now those of ds. es: what they
# used before
def Users.renew(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Entry>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match js:
    case Nil{}:
      us
    case Con{+k, rest}:
      +old = Entry.names(Nm.Trie.get(Entry, k, es))
      Users.renew(rest, ds, es, Users.move(Picked.of(old), Names.renewed(Nm.Trie.get(Bk.Def, k, ds), old), k, us))

# Primitives
# ----------
#
# Whether a def is a primitive depends on a few defs: itself, those that it
# calls, and so on (Prims.at).

def Fit.names(f: Maybe<&2, Pm.Fit>, js: List<&2, List<&2, Word(8n)>>, go: List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match f:
    case Some{Pm.Fit{_, _, cs}}:
      go(cs, js)
    case None{}:
      js

# the names cs, and those that the defs of t with these names depend on. n: how
# deep their calls go
def Prims.under(n: Nat, +t: Nm.Trie<Bk.Def>, cs: List<&2, List<&2, Word(8n)>>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match n cs:
    case 1n++m Con{+c, rest}:
      Con{c, Fit.names(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Prims.under(1n+m, t, rest, js), ds => ks => Prims.under(m, t, ds, ks))}
    case _ _:
      js

# the names that Prims.at(t, k) depends on
def Prims.names(t: Nm.Trie<Bk.Def>, k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Prims.under(1n+Pm.Prims.depth(), t, [k], Nil{})

def Names.has(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(Sd.Name.is_eq(j, k), Names.has(rest, k))

def Lookers.if(has: Bool, +j: List<&2, Word(8n)>, k: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match has:
    case True{}:
      ws
    case False{}:
      Users.set(j, Con{k, Users.get(ws, j)}, ws)

# the def k looks at the names js. An entry of its own name would say nothing
def Lookers.add(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match js:
    case Nil{}:
      ws
    case Con{+j, rest}:
      Lookers.add(rest, k, Lookers.if(Bool.or(Sd.Name.is_eq(j, k), Names.has(Users.get(ws, j), k)), j, k, ws))

# the same for each def of js
def Lookers.adds(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match js:
    case Nil{}:
      ws
    case Con{+k, rest}:
      Lookers.adds(rest, ds, Lookers.add(Prims.names(ds, k), k, ws))

# Moves
# -----

# the defs to do again when those of r are not what they were: these, those that
# look at one of them, and those that use one with another signature
def Engine.again(+r: Diff, +st: Engine) -> List<&2, List<&2, Word(8n)>>:
  Picked.names(Users.all(Picked.names(Diff.defs(r)), Engine.lookers(st), Users.all(Picked.names(Diff.sigs(r)), Engine.users(st), Diff.defs(r))))

# st with the defs ds, whose signatures are sg and whose Iface are those of r,
# without the objects that come from a def in js, or from one with another Iface
def Engine.renew(+js: List<&2, List<&2, Word(8n)>>, +r: Ifaces, +st: Engine, +ds: Nm.Trie<Bk.Def>, sg: Nm.Trie<Nv.Sig>) -> Engine:
  +es = Engine.entries(st)
  +us = Engine.users(st)
  Engine{Engine.runtime(st), ds, Bd.Known{Bd.Known.fuel(Engine.known(st)), sg, Ifaces.trie(r)},
    Entries.renew(js, ds, Entries.drop(Picked.names(Users.all(Ifaces.changed(r), us, Picked.empty())), es)),
    Users.renew(js, ds, es, us),
    Lookers.adds(js, ds, Engine.lookers(st)), Engine.is_plain(st)}

def Engine.move.of(+js: List<&2, List<&2, Word(8n)>>, ss: Picked, +st: Engine, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> Engine:
  Engine.renew(js, Ifaces.redo(js, Engine.defs(st), ds, sg, ss, Ifaces{Bd.Known.ifaces(Engine.known(st)), Nil{}}), st, ds, sg)

# st with the defs ds, whose signatures are sg. js: the names that may have
# another def than before, all of them
def Engine.move(js: List<&2, List<&2, Word(8n)>>, +st: Engine, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> Engine:
  +r = Diff.of(js, Engine.defs(st), Bd.Known.sigs(Engine.known(st)), ds, sg, Diff{Picked.empty(), Picked.empty()})
  Engine.move.of(Engine.again(r, st), Diff.sigs(r), st, ds, sg)

# Edits
# -----

# the defs ds after the edits es
def Defs.edit(es: List<&2, Inc.DefDelta>, +ds: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  match es:
    case Nil{}:
      ds
    case Con{Inc.DefDelta.upsert{+d}, rest}:
      Defs.edit(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, ds))
    case Con{Inc.DefDelta.remove{k}, rest}:
      Defs.edit(rest, Nm.Trie.set(Bk.Def, k, None{}, ds))

def Edits.names(es: List<&2, Inc.DefDelta>) -> List<&2, List<&2, Word(8n)>>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Inc.DefDelta.upsert{d}, rest}:
      Con{Bd.Def.name(d), Edits.names(rest)}
    case Con{Inc.DefDelta.remove{k}, rest}:
      Con{k, Edits.names(rest)}

def Sig.of(d: Maybe<&2, Bk.Def>) -> Maybe<&2, Nv.Sig>:
  match d:
    case Some{d0}:
      Bd.Def.sig(d0)
    case None{}:
      None{}

# sg, with the signatures of the names js in ds
def Sigs.redo(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> Nm.Trie<Nv.Sig>:
  match js:
    case Nil{}:
      sg
    case Con{+k, rest}:
      Sigs.redo(rest, ds, Nm.Trie.set(Nv.Sig, k, Sig.of(Nm.Trie.get(Bk.Def, k, ds)), sg))

def Engine.edit.of(+js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +st: Engine) -> Engine:
  Engine.move(js, st, ds, Sigs.redo(js, ds, Bd.Known.sigs(Engine.known(st))))

# st after the edits es
def Engine.edit(+es: List<&2, Inc.DefDelta>, +st: Engine) -> Engine:
  Engine.edit.of(Edits.names(es), Defs.edit(es, Engine.defs(st)), st)

# the names of the defs ds, then js
def Defs.names(ds: List<&2, Bk.Def>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      js
    case Con{d, rest}:
      Con{Bd.Def.name(d), Defs.names(rest, js)}

# the names in t, then js
def Trie.names(-V: Data, t: Nm.Trie<V>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Nm.Trie.empty{}:
      js
    case Nm.Trie.node{_, k, _, lo, hi}:
      Con{k, Trie.names(V, lo, Trie.names(V, hi, js))}

# st with the defs of the book ds, and no others
def Engine.load(+ds: List<&2, Bk.Def>, +st: Engine) -> Engine:
  Engine.move(Defs.names(ds, Trie.names(Bk.Def, Engine.defs(st), Nil{})), st, Bd.Defs.of(ds), Nv.Sigs.of(ds))

# Results
# -------

# st with the object o for the side s of the def k, which was not there. new: the
# names that o comes from
def Engine.keep.of(+new: Picked, o: Bd.Out, s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Engine:
  +e = Nm.Trie.get(Entry, k, Engine.entries(st))
  Engine{Engine.runtime(st), Engine.defs(st), Engine.known(st),
    Nm.Trie.set(Entry, k, Some{Entry.with(Maybe.default(&2, Entry, e, Entry.empty(Nil{})), s, o, Picked.names(new))}, Engine.entries(st)),
    Users.move(Picked.of(Entry.names(e)), new, k, Engine.users(st)),
    Engine.lookers(st), Engine.is_plain(st)}

def Engine.keep(+o: Bd.Out, s: Nt.Side, k: List<&2, Word(8n)>, st: Engine) -> Engine:
  Engine.keep.of(Picked.of(Bd.Out.names(o)), o, s, k, st)

def Engine.make(o: Maybe<&2, Bd.Out>, s: Nt.Side, k: List<&2, Word(8n)>, st: Engine) -> Bd.Got<Engine>:
  match o:
    case Some{+o0}:
      Bd.Got{Some{o0}, Engine.keep(o0, s, k, st)}
    case None{}:
      Bd.Got{None{}, st}

def Engine.look(o: Maybe<&2, Bd.Out>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Bd.Got<Engine>:
  match o:
    case Some{o0}:
      Bd.Got{Some{o0}, st}
    case None{}:
      Engine.make(Bd.Known.made(Nm.Trie.get(Bk.Def, k, Engine.defs(st)), Engine.known(st), s), s, k, st)

# the object of the side s of the def k; st has it from then on
def Engine.made(+st: Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Bd.Got<Engine>:
  Engine.look(Entry.out(Nm.Trie.get(Entry, k, Engine.entries(st)), s), s, k, st)

def Engine.get(st: Engine, h: Nt.Home) -> Bd.Got<Engine>:
  match h:
    case Nt.Home.def{s, k}:
      Engine.made(st, s, k)
    case Nt.Home.rt{}:
      Bd.Got{None{}, st}

type Compiled is Data:
  Compiled{p: List<&2, Word(8n)>, st: Engine}

def Compiled.module(c: Compiled) -> List<&2, Word(8n)>:
  match c:
    case Compiled{p, _}:
      p

def Compiled.engine(c: Compiled) -> Engine:
  match c:
    case Compiled{_, st}:
      st

def Engine.linked(+st: Engine, pl: Bool) -> Engine:
  Engine{Engine.runtime(st), Engine.defs(st), Engine.known(st), Engine.entries(st), Engine.users(st), Engine.lookers(st), pl}

def Compiled.end(m: Maybe<&2, List<&2, Word(8n)>>, +st: Engine) -> Compiled:
  match m:
    case Some{p}:
      Compiled{p, Engine.linked(st, False{})}
    case None{}:
      Compiled{Bd.Book.plain(Engine.runtime(st), Engine.defs(st), Engine.known(st)), Engine.linked(st, True{})}

def Compiled.of(+w: Bd.Walk<Engine>) -> Compiled:
  Compiled.end(Bd.Walk.module(~Engine, w), Bd.Walk.state(~Engine, w))

# the module of the defs, and the engine with all its objects
def Engine.compile(+st: Engine) -> Compiled:
  Compiled.of(Bd.Program.walk(~Engine, ~Engine.get, Engine.runtime(st), Engine.known(st), st))

def Engine.log.of(plain: Bool, s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  match plain:
    case False{}:
      Maybe.map(&2, Bd.Out, Maybe<&2, List<&2, Dr.Choice>>, o => Bd.Out.log(o), Entry.out(Nm.Trie.get(Entry, k, Engine.entries(st)), s))
    case True{}:
      Maybe.map(&2, Bk.Def, Maybe<&2, List<&2, Dr.Choice>>, d => None{}, Nm.Trie.get(Bk.Def, k, Engine.defs(st)))

# the log of the side s of the def k in the last program: the choices that the
# optimizer made, or None{} for plain code; None{} when nothing is known of it
def Engine.log(+st: Engine, s: Nt.Side, k: List<&2, Word(8n)>) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  Engine.log.of(Engine.is_plain(st), s, k, st)

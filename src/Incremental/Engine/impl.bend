import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Naive/impl.bend as Nv
import ../../Compiler/Prims/impl.bend as Pm
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Face/impl.bend as Fc
import ../../Compiler/Drive/impl.bend as Dr
import ../../Targets/Wasm/Object/impl.bend as Ob
import ../../Targets/Wasm/Link/impl.bend as Lk
import ../../Targets/shared/homes.bend as Hm
import ../../Targets/shared/label.bend as Lb
import ../../Compiler/Facts/impl.bend as Fx
import ../../Solver/Core/shelf.bend as Sh
import ../../Solver/Core/small.bend as Sb
import ../../Compiler/Build/impl.bend as Bd
import ../impl.bend as Inc
import ../../Book/Same/impl.bend as Sm
import ../../Targets/Wasm/Build/impl.bend as Bui
import ../../Targets/shared/walk.bend as Wk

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

def Def.same(d: Maybe<&2, Bk.Def>, e: Maybe<&2, Bk.Def>) -> Bool:
  match d e:
    case Some{Bk.Def{k, t, v, o}} Some{Bk.Def{j, u, w, p}}:
      Sd.Name.is_eq(k, j) && Sm.Term.same(v, w) && Sm.Term.same(t, u) && Bool.same(o, p)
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
  Entry{ks: List<&2, List<&2, Word(8n)>>, c: Maybe<&2, Wk.Out<Ob.Obj>>, v: Maybe<&2, Wk.Out<Ob.Obj>>, t: Maybe<&2, Wk.Out<Ob.Obj>>}

# the last program
type Last is Data:
  Last{
    l: Lk.Linked, hs: Hm.Homes<Wk.Seen<Ob.Obj>>,
    # the next rank
    k: Nat,
    # the homes that the start names
    ss: List<&2, Nt.Home>,
    # the homes that name hidden functions of others
    os: List<&2, Nt.Home>,
    # the defs whose objects went away since then
    ch: Picked}

# what the engine notes of its work
type Notes is Data:
  Notes{
    # whether the last program was too large, so that it has only plain code
    pl: Bool,
    # whether an object names another def that it does not come from. None does; the engine
    # tests each one, so that no proof about the optimizer has to say it
    wd: Bool,
    # the sides that it made since the last compile ended, and those between that one and the
    # one before
    now: List<&2, Nt.Home>, was: List<&2, Nt.Home>}

# What our solver said of some defs: ok tells whether it found the defs js in the small book ds. This is so for ever, so an
# answer needs no care when a def changes: it is one for another small book then
type Ask is Data:
  Ask{js: List<&2, List<&2, Word(8n)>>, ds: List<&2, Bk.Def>, ok: Bool}

# What is kept for the next question. on: a question was asked. k: the work that its book allowed. ls: the links of the defs
# with their types. asks: the answers of a group, at its first name
type Kept is Data:
  Kept{on: Bool, k: U32, ls: Nm.Trie<Fx.Link>, asks: Nm.Trie<List<&2, Ask>>}

def Kept.none() -> Kept:
  Kept{False{}, 0, Nm.Trie.empty{}, Nm.Trie.empty{}}

# What only our solver reads. ts: the defs with their types
type Facts is Data:
  Facts{ts: Nm.Trie<Bk.Def>, ke: Kept}

type Engine is Data:
  Engine{
    # the object of the runtime
    rt: Ob.Obj,
    ds: Nm.Trie<Bk.Def>,
    kn: Bd.Known,
    es: Nm.Trie<Entry>,
    us: Nm.Trie<List<&2, List<&2, Word(8n)>>>,
    # for each name, the defs that look at it to see whether they are primitives
    ws: Nm.Trie<Picked>,
    nt: Notes,
    la: Last,
    fs: Facts}

def Last.none() -> Last:
  Last{Lk.Linked.empty(), Hm.Homes.none(Wk.Seen<Ob.Obj>), 0n, Nil{}, Nil{}, Picked.empty()}

# an engine with no defs. rt: the object of the runtime; n: how many defs the
# optimizer may put in place of calls, in each object
def Engine.open(rt: Ob.Obj, n: Nat) -> Engine:
  Engine{rt, Nm.Trie.empty{}, Bd.Known{n, Nm.Trie.empty{}, Nm.Trie.empty{}, False{}}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Notes{False{}, False{}, Nil{}, Nil{}}, Last.none(), Facts{Nm.Trie.empty{}, Kept.none()}}

def Engine.runtime(st: Engine) -> Ob.Obj:
  match st:
    case Engine{rt, _, _, _, _, _, _, _, _}:
      rt

def Engine.defs(st: Engine) -> Nm.Trie<Bk.Def>:
  match st:
    case Engine{_, ds, _, _, _, _, _, _, _}:
      ds

def Engine.known(st: Engine) -> Bd.Known:
  match st:
    case Engine{_, _, kn, _, _, _, _, _, _}:
      kn

def Engine.entries(st: Engine) -> Nm.Trie<Entry>:
  match st:
    case Engine{_, _, _, es, _, _, _, _, _}:
      es

def Engine.users(st: Engine) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match st:
    case Engine{_, _, _, _, us, _, _, _, _}:
      us

def Engine.lookers(st: Engine) -> Nm.Trie<Picked>:
  match st:
    case Engine{_, _, _, _, _, ws, _, _, _}:
      ws

def Engine.notes(st: Engine) -> Notes:
  match st:
    case Engine{_, _, _, _, _, _, nt, _, _}:
      nt

def Engine.last(st: Engine) -> Last:
  match st:
    case Engine{_, _, _, _, _, _, _, la, _}:
      la

def Engine.facts(st: Engine) -> Facts:
  match st:
    case Engine{_, _, _, _, _, _, _, _, fs}:
      fs

def Facts.types(fs: Facts) -> Nm.Trie<Bk.Def>:
  match fs:
    case Facts{ts, _}:
      ts

def Facts.kept(fs: Facts) -> Kept:
  match fs:
    case Facts{_, ke}:
      ke

def Engine.types(st: Engine) -> Nm.Trie<Bk.Def>:
  Facts.types(Engine.facts(st))

def Notes.plain(nt: Notes) -> Bool:
  match nt:
    case Notes{pl, _, _, _}:
      pl

def Notes.wide(nt: Notes) -> Bool:
  match nt:
    case Notes{_, wd, _, _}:
      wd

def Notes.was(nt: Notes) -> List<&2, Nt.Home>:
  match nt:
    case Notes{_, _, _, was}:
      was

def Engine.is_plain(st: Engine) -> Bool:
  Notes.plain(Engine.notes(st))

def Engine.is_wide(st: Engine) -> Bool:
  Notes.wide(Engine.notes(st))

def Entry.names(e: Maybe<&2, Entry>) -> List<&2, List<&2, Word(8n)>>:
  match e:
    case Some{Entry{ks, _, _, _}}:
      ks
    case None{}:
      Nil{}

def Entry.out(e: Maybe<&2, Entry>, s: Nt.Side) -> Maybe<&2, Wk.Out<Ob.Obj>>:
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
def Entry.with(e: Entry, s: Nt.Side, o: Wk.Out<Ob.Obj>, ks: List<&2, List<&2, Word(8n)>>) -> Entry:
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
    case Some{Bd.Iface{Fc.Info{ds, w, None{}, None{}, b}, Nil{}}} Some{Bd.Iface{Fc.Info{es, v, None{}, None{}, c}, Nil{}}}:
      Flags.same(ds, es) && Nat.is_eq(w, v) && Bool.same(b, c)
    case Some{Bd.Iface{Fc.Info{_, _, Some{_}, None{}, _}, _}} Some{Bd.Iface{Fc.Info{_, _, Some{_}, None{}, _}, _}}:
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

def Iface.of(d: Maybe<&2, Bk.Def>, fd: Bool, sg: Nm.Trie<Nv.Sig>, ds: Nm.Trie<Bk.Def>) -> Maybe<&2, Bd.Iface>:
  match d:
    case Some{d0}:
      Some{Bd.Def.iface(fd, sg, ds, d0)}
    case None{}:
      None{}

# same: whether our solver's answer is what it was, since the body of a small def depends on it
def Ifaces.step(+k: List<&2, Word(8n)>, +i: Maybe<&2, Bd.Iface>, +d: Maybe<&2, Bk.Def>, +e: Maybe<&2, Bk.Def>, +ss: Picked, same: Bool, +r: Ifaces) -> Ifaces:
  Ifaces.if(Iface.same(Nm.Trie.get(Bd.Iface, k, Ifaces.trie(r)), i, u => Bool.and(same, Small.same(d, e, ss))), k, i, r)

# r with those of the names js done again. es: the defs before; ds, sg: the defs
# now, and their signatures; fd: whether our solver found them; same: whether it said so before
def Ifaces.redo(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +same: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Picked, r: Ifaces) -> Ifaces:
  match js:
    case Nil{}:
      r
    case Con{+k, rest}:
      +d = Nm.Trie.get(Bk.Def, k, ds)
      Ifaces.redo(rest, es, ds, fd, same, sg, ss, Ifaces.step(k, Iface.of(d, fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), d, ss, same, r))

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

# the names cs, and those that the defs of t with these names depend on, read
# through the Ren of px. n: how deep their calls go
def Prims.under(+px: List<&2, Word(8n)>, n: Nat, +t: Nm.Trie<Bk.Def>, cs: List<&2, List<&2, Word(8n)>>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match n cs:
    case 1n++m Con{+c, rest}:
      Con{c, Fit.names(Pm.Def.fit(px, Nm.Trie.get(Bk.Def, c, t), c), Prims.under(px, 1n+m, t, rest, js), ds => ks => Prims.under(px, m, t, ds, ks))}
    case _ _:
      js

# the names that Prims.at(t, k) depends on
def Prims.names(t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Prims.under(Pm.Px.of(k), 1n+Pm.Prims.depth(), t, [k], Nil{})

def Names.has(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(Sd.Name.is_eq(j, k), Names.has(rest, k))

def Lookers.get(ws: Nm.Trie<Picked>, j: List<&2, Word(8n)>) -> Picked:
  Maybe.default(&2, Picked, Nm.Trie.get(Picked, j, ws), Picked.empty())

# s with the lookers of the names js
def Lookers.all(js: List<&2, List<&2, Word(8n)>>, +ws: Nm.Trie<Picked>, s: Picked) -> Picked:
  match js:
    case Nil{}:
      s
    case Con{j, rest}:
      Lookers.all(rest, ws, Picked.adds(Picked.names(Lookers.get(ws, j)), s))

def Lookers.if(same: Bool, +j: List<&2, Word(8n)>, k: List<&2, Word(8n)>, +ws: Nm.Trie<Picked>) -> Nm.Trie<Picked>:
  match same:
    case True{}:
      ws
    case False{}:
      Nm.Trie.set(Picked, j, Some{Picked.add(k, Lookers.get(ws, j))}, ws)

# the def k looks at the names js. An entry of its own name would say nothing
def Lookers.add(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Picked>) -> Nm.Trie<Picked>:
  match js:
    case Nil{}:
      ws
    case Con{+j, rest}:
      Lookers.add(rest, k, Lookers.if(Sd.Name.is_eq(j, k), j, k, ws))

# the same for each def of js
def Lookers.adds(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, ws: Nm.Trie<Picked>) -> Nm.Trie<Picked>:
  match js:
    case Nil{}:
      ws
    case Con{+k, rest}:
      Lookers.adds(rest, ds, Lookers.add(Prims.names(ds, k), k, ws))

# What our solver says
# --------------------
#
# The same as Trie.found of Facts, with the answers that are kept. The question is made anew each time, from the links; so
# only an answer that was for the very same small book is used.

def Defs.same(ds: List<&2, Bk.Def>, es: List<&2, Bk.Def>) -> Bool:
  match ds es:
    case Nil{} Nil{}:
      True{}
    case Con{d, r} Con{e, s}:
      Fx.And.then(Def.same(Some{d}, Some{e}), u => Defs.same(r, s))
    case _ _:
      False{}

def Asks.if(is_it: Bool, ok: Bool, next: Unit -> Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match is_it:
    case True{}:
      Some{ok}
    case False{}:
      next(Unit{})

# the answer for the defs js in the small book ds, when it is there
def Asks.find(xs: List<&2, Ask>, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> Maybe<&2, Bool>:
  match xs:
    case Nil{}:
      None{}
    case Con{Ask{ks, es, ok}, rest}:
      Asks.if(Fx.And.then(Sm.Names.same(ks, js), u => Defs.same(es, ds)), ok, u => Asks.find(rest, js, ds))

def Ask.done(m: Maybe<&2, Bool>, k: U32, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> Ask:
  match m:
    case Some{ok}:
      Ask{js, ds, ok}
    case None{}:
      Ask{js, ds, Fx.Small.is_found(k, js, ds)}

def Ask.of(k: U32, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, xs: List<&2, Ask>) -> Ask:
  Ask.done(Asks.find(xs, js, ds), k, js, ds)

def Need.ask(k: U32, x: Sh.Shelf, js: List<&2, List<&2, Word(8n)>>, need: Fx.Need, xs: List<&2, Ask>) -> Ask:
  match need:
    case Fx.Need{ks, real, _}:
      Ask.of(k, js, Sb.Small.book(ks, real, x), xs)

# done with the answer a, and when it is no, what comes next
def Ask.then(a: Ask, done: List<&2, Ask>, next: List<&2, Ask> -> List<&2, Ask>) -> List<&2, Ask>:
  match a:
    case Ask{js, ds, True{}}:
      Con{Ask{js, ds, True{}}, done}
    case Ask{js, ds, False{}}:
      next(Con{Ask{js, ds, False{}}, done})

# done with the answers for the small books ws of the group js, the last one first
def Widths.ask(ws: List<&2, Fx.Width>, +k: U32, +x: Sh.Shelf, +js: List<&2, List<&2, Word(8n)>>, +ls: Fx.Links, +xs: List<&2, Ask>, done: List<&2, Ask>) -> List<&2, Ask>:
  match ws:
    case Nil{}:
      done
    case Con{w, rest}:
      Ask.then(Need.ask(k, x, js, Fx.Need.group(js, ls, w), xs), done, done => Widths.ask(rest, k, x, js, ls, xs, done))

def Group.ask(+k: U32, +x: Sh.Shelf, +js: List<&2, List<&2, Word(8n)>>, +ls: Fx.Links, +xs: List<&2, Ask>) -> List<&2, Ask>:
  Widths.ask(Fx.Widths.for(js), k, x, js, ls, xs, Nil{})

def Asks.ok(xs: List<&2, Ask>) -> Bool:
  match xs:
    case Con{Ask{_, _, ok}, _}:
      ok
    case Nil{}:
      False{}

def Asks.list(m: Maybe<&2, List<&2, Ask>>) -> List<&2, Ask>:
  match m:
    case Some{xs}:
      xs
    case None{}:
      Nil{}

# the first name of a group
def Names.first(js: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match js:
    case Con{k, _}:
      k
    case Nil{}:
      Nil{}

# whether the solver found all that it was asked, and what to keep
type Told is Data:
  Told{ok: Bool, asks: Nm.Trie<List<&2, Ask>>}

def Told.then(ok: Bool, +t: Nm.Trie<List<&2, Ask>>, next: Nm.Trie<List<&2, Ask>> -> Told) -> Told:
  match ok:
    case True{}:
      next(t)
    case False{}:
      Told{False{}, t}

def Groups.ask(gs: List<&2, Fx.Group>, +k: U32, +x: Sh.Shelf, +ls: Fx.Links, +t: Nm.Trie<List<&2, Ask>>) -> Told:
  match gs:
    case Nil{}:
      Told{True{}, t}
    case Con{Fx.Group{_, +js}, rest}:
      +xs = Group.ask(k, x, js, ls, Asks.list(Nm.Trie.get(List<&2, Ask>, Names.first(js), t)))
      Told.then(Asks.ok(xs), Nm.Trie.set(List<&2, Ask>, Names.first(js), Some{xs}, t), t => Groups.ask(rest, k, x, ls, t))

def Question.ask(q: Maybe<&2, Fx.Question>, k: U32, +t: Nm.Trie<List<&2, Ask>>) -> Told:
  match q:
    case Some{Fx.Question{+ds, ls}}:
      Told.then(Fx.Defs.are_new(ds, Nm.Trie.empty{}), t, t => Groups.ask(Fx.Groups.of(ds), k, Fx.Defs.shelf(ds), ls, t))
    case None{}:
      Told{False{}, t}

# ls with the links of the defs js of ts
def Links.renew(js: List<&2, List<&2, Word(8n)>>, +ts: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>) -> Nm.Trie<Fx.Link>:
  match js:
    case Nil{}:
      ls
    case Con{+k, rest}:
      Links.renew(rest, ts, Nm.Trie.set(Fx.Link, k, Fx.Link.may(Nm.Trie.get(Bk.Def, k, ts)), ls))

# the links of ts. js: the names that may have another def than before
def Kept.links(ke: Kept, js: List<&2, List<&2, Word(8n)>>, ts: Nm.Trie<Bk.Def>) -> Nm.Trie<Fx.Link>:
  match ke:
    case Kept{True{}, _, ls, _}:
      Links.renew(js, ts, ls)
    case Kept{False{}, _, _, _}:
      Fx.Trie.links(ts)

def Kept.asks.if(same: Bool, t: Nm.Trie<List<&2, Ask>>) -> Nm.Trie<List<&2, Ask>>:
  match same:
    case True{}:
      t
    case False{}:
      Nm.Trie.empty{}

# the answers that were given with the work k
def Kept.asks(ke: Kept, k: U32) -> Nm.Trie<List<&2, Ask>>:
  match ke:
    case Kept{_, j, _, t}:
      Kept.asks.if(U32.is_eq(j, k), t)

type Answer is Data:
  Answer{fd: Bool, ke: Kept}

def Answer.fd(a: Answer) -> Bool:
  match a:
    case Answer{fd, _}:
      fd

def Answer.kept(a: Answer) -> Kept:
  match a:
    case Answer{_, ke}:
      ke

def Told.answer(x: Told, w: Bool, k: U32, ls: Nm.Trie<Fx.Link>) -> Answer:
  match x:
    case Told{ok, t}:
      Answer{Bool.and(ok, w), Kept{True{}, k, ls, t}}

# n: the work that the defs ts allow
def Kept.move(n: Nat, js: List<&2, List<&2, Word(8n)>>, ts: Nm.Trie<Bk.Def>, +ke: Kept) -> Answer:
  match n:
    case 0n:
      Answer{False{}, Kept.none()}
    case 1n+p:
      +k = U32.from_nat(1n+p)
      +ls = Kept.links(ke, js, ts)
      +q = Fx.Links.question(ls)
      Told.answer(Question.ask(q, k, Kept.asks(ke, k)), Fx.Question.whole(q), k, ls)

# whether our solver finds the defs ts, and their halts hold pairs of Q1. js: the names that may have another def than before. same: they have none. fd:
# what it said before
def Facts.move(same: Bool, js: List<&2, List<&2, Word(8n)>>, +ts: Nm.Trie<Bk.Def>, fd: Bool, ke: Kept) -> Answer:
  match same:
    case True{}:
      Answer{fd, ke}
    case False{}:
      Kept.move(Bd.Known.work(ts), js, ts, ke)

# Moves
# -----

def Picked.unless(no: Bool, k: List<&2, Word(8n)>, s: Picked) -> Picked:
  match no:
    case True{}:
      s
    case False{}:
      Picked.add(k, s)

# s with those of the defs ks of ds that look at a name of cs
def Picked.looks(ks: List<&2, List<&2, Word(8n)>>, +cs: Picked, +ds: Nm.Trie<Bk.Def>, s: Picked) -> Picked:
  match ks:
    case Nil{}:
      s
    case Con{+k, rest}:
      Picked.looks(rest, cs, ds, Picked.unless(Picked.misses(Prims.names(ds, k), cs), k, s))

# s with those that have a name of cs in their terms
def Picked.calls(ks: List<&2, List<&2, Word(8n)>>, +cs: Picked, +ds: Nm.Trie<Bk.Def>, s: Picked) -> Picked:
  match ks:
    case Nil{}:
      s
    case Con{+k, rest}:
      Picked.calls(rest, cs, ds, Picked.unless(Picked.misses(Def.names(Nm.Trie.get(Bk.Def, k, ds)), cs), k, s))

# the defs to do again when those of r are not what they were: these, those that look at one
# of them, and those that name one with another signature. The tables say more: a def may have
# looked at a name before, or use it only through others
def Engine.again(+r: Diff, +st: Engine) -> List<&2, List<&2, Word(8n)>>:
  Picked.names(Picked.looks(Picked.names(Lookers.all(Picked.names(Diff.defs(r)), Engine.lookers(st), Picked.empty())), Diff.defs(r), Engine.defs(st),
    Picked.calls(Picked.names(Users.all(Picked.names(Diff.sigs(r)), Engine.users(st), Picked.empty())), Diff.sigs(r), Engine.defs(st), Diff.defs(r))))

# whether an object of the entry e comes from a name of cs
def Out.hit(o: Maybe<&2, Wk.Out<Ob.Obj>>, cs: Picked) -> Bool:
  match o:
    case Some{o0}:
      Bool.not(Picked.misses(Wk.Out.names(Ob.Obj, o0), cs))
    case None{}:
      False{}

def Entry.hit(e: Maybe<&2, Entry>, +cs: Picked) -> Bool:
  match e:
    case Some{Entry{_, c, v, t}}:
      Out.hit(c, cs) || Out.hit(v, cs) || Out.hit(t, cs)
    case None{}:
      False{}

def Names.hit.if(hit: Bool, k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match hit:
    case True{}:
      Con{k, ks}
    case False{}:
      ks

# those of the defs ks with an object that comes from a name of cs
def Names.hit(ks: List<&2, List<&2, Word(8n)>>, +cs: Picked, +es: Nm.Trie<Entry>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Names.hit.if(Entry.hit(Nm.Trie.get(Entry, k, es), cs), k, Names.hit(rest, cs, es))

# the defs to drop, when ks use one of cs. wide: whether an object may name a def that it does not come from
def Names.dropped(wide: Bool, ks: List<&2, List<&2, Word(8n)>>, cs: List<&2, List<&2, Word(8n)>>, es: Nm.Trie<Entry>) -> List<&2, List<&2, Word(8n)>>:
  match wide:
    case False{}:
      ks
    case True{}:
      Names.hit(ks, Picked.of(cs), es)

# st with the defs ds, whose signatures are sg and whose Iface are those of r,
# without the objects that come from a def in js, or from one with another Iface
def Last.changed(js: List<&2, List<&2, Word(8n)>>, la: Last) -> Last:
  match la:
    case Last{l, hs, k, ss, os, ch}:
      Last{l, hs, k, ss, os, Picked.adds(js, ch)}

# whether each of the names js has the same def in t and u, with its type
def Types.same(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      Def.same(Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, u)) && Types.same(rest, t, u)

def Engine.renew(+js: List<&2, List<&2, Word(8n)>>, +r: Ifaces, +st: Engine, +ds: Nm.Trie<Bk.Def>, sg: Nm.Trie<Nv.Sig>, fs: Facts, fd: Bool) -> Engine:
  +es = Engine.entries(st)
  +us = Engine.users(st)
  +cs = Ifaces.changed(r)
  +ks = Picked.names(Users.all(cs, us, Picked.empty()))
  Engine{Engine.runtime(st), ds, Bd.Known{Bd.Known.fuel(Engine.known(st)), sg, Ifaces.trie(r), fd},
    Entries.renew(js, ds, Entries.drop(Names.dropped(Engine.is_wide(st), ks, cs, es), es)),
    Users.renew(js, ds, es, us),
    Lookers.adds(js, ds, Engine.lookers(st)), Engine.notes(st), Last.changed(ks, Last.changed(js, Engine.last(st))), fs}

# the names in t, then js
def Trie.names(-V: Data, t: Nm.Trie<V>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Nm.Trie.empty{}:
      js
    case Nm.Trie.node{_, k, _, lo, hi}:
      Con{k, Trie.names(V, lo, Trie.names(V, hi, js))}

# the defs to do again: js, or (each once) these and all the others, those before and those of ds, when our solver's
# answer changed (same: it did not), since the code of each def depends on it (Bd.Def.code)
def Engine.redo(same: Bool, js: List<&2, List<&2, Word(8n)>>, +st: Engine, ds: Nm.Trie<Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match same:
    case True{}:
      js
    case False{}:
      Picked.names(Picked.adds(Trie.names(Bk.Def, ds, Trie.names(Bk.Def, Engine.defs(st), Nil{})), Picked.of(js)))

def Engine.move.of(+js: List<&2, List<&2, Word(8n)>>, ss: Picked, +st: Engine, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, fs: Facts, +fd: Bool) -> Engine:
  Engine.renew(js, Ifaces.redo(js, Engine.defs(st), ds, fd, Nt.Bool.is_eq(fd, Bd.Known.found(Engine.known(st))), sg, ss, Ifaces{Bd.Known.ifaces(Engine.known(st)), Nil{}}), st, ds, sg, fs, fd)

# st with the defs ds, whose signatures are sg; ts: these defs with their types. js: the names
# that may have another def than before, all of them
def Engine.move(+js: List<&2, List<&2, Word(8n)>>, +st: Engine, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ts: Nm.Trie<Bk.Def>) -> Engine:
  +r = Diff.of(js, Engine.defs(st), Bd.Known.sigs(Engine.known(st)), ds, sg, Diff{Picked.empty(), Picked.empty()})
  +a = Facts.move(Types.same(js, Engine.types(st), ts), js, ts, Bd.Known.found(Engine.known(st)), Facts.kept(Engine.facts(st)))
  +fd = Answer.fd(a)
  Engine.move.of(Engine.redo(Nt.Bool.is_eq(fd, Bd.Known.found(Engine.known(st))), Engine.again(r, st), st, ds), Diff.sigs(r), st, ds, sg, Facts{ts, Answer.kept(a)}, fd)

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

# the defs ts after the edits es, with their types
def Types.edit(es: List<&2, Inc.DefDelta>, +ts: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  match es:
    case Nil{}:
      ts
    case Con{Inc.DefDelta.upsert{+d}, rest}:
      Types.edit(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, ts))
    case Con{Inc.DefDelta.remove{k}, rest}:
      Types.edit(rest, Nm.Trie.set(Bk.Def, k, None{}, ts))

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

def Engine.edit.of(+js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +st: Engine, ts: Nm.Trie<Bk.Def>) -> Engine:
  Engine.move(js, st, ds, Sigs.redo(js, ds, Bd.Known.sigs(Engine.known(st))), ts)

# st after the edits es
def Engine.edit(+es: List<&2, Inc.DefDelta>, +st: Engine) -> Engine:
  Engine.edit.of(Edits.names(es), Defs.edit(es, Engine.defs(st)), st, Types.edit(es, Engine.types(st)))

# the names of the defs ds, then js
def Defs.names(ds: List<&2, Bk.Def>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      js
    case Con{d, rest}:
      Con{Bd.Def.name(d), Defs.names(rest, js)}

# st with the defs of the book ds, and no others
def Engine.load(+ds: List<&2, Bk.Def>, +st: Engine) -> Engine:
  Engine.move(Defs.names(ds, Trie.names(Bk.Def, Engine.defs(st), Nil{})), st, Bd.Defs.of(ds), Nv.Sigs.of(ds), Fx.Defs.of(ds))

# Results
# -------

# the engine made the home h
def Notes.made(nt: Notes, wide: Bool, h: Nt.Home) -> Notes:
  match nt:
    case Notes{pl, wd, now, was}:
      Notes{pl, Bool.or(wide, wd), Con{h, now}, was}

# st with the object o for the side s of the def k, which was not there. new: the
# names that o comes from; wide: whether some of them come only from its code
def Engine.keep.of(+new: Picked, wide: Bool, o: Wk.Out<Ob.Obj>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Engine:
  +e = Nm.Trie.get(Entry, k, Engine.entries(st))
  Engine{Engine.runtime(st), Engine.defs(st), Engine.known(st),
    Nm.Trie.set(Entry, k, Some{Entry.with(Maybe.default(&2, Entry, e, Entry.empty(Nil{})), s, o, Picked.names(new))}, Engine.entries(st)),
    Users.move(Picked.of(Entry.names(e)), new, k, Engine.users(st)),
    Engine.lookers(st), Notes.made(Engine.notes(st), wide, Nt.Home.def{s, k}), Engine.last(st), Engine.facts(st)}

def Homes.names(hs: List<&2, Nt.Home>, r: Picked) -> Picked:
  match hs:
    case Nil{}:
      r
    case Con{Nt.Home.def{_, k}, rest}:
      Homes.names(rest, Picked.add(k, r))
    case Con{Nt.Home.rt{}, rest}:
      Homes.names(rest, r)

# the names that the objects of e use; none when it has no object
def Entry.used(e: Maybe<&2, Entry>) -> List<&2, List<&2, Word(8n)>>:
  match e:
    case Some{Entry{_, None{}, None{}, None{}}}:
      Nil{}
    case Some{Entry{ks, _, _, _}}:
      ks
    case None{}:
      Nil{}

# whether some names are those of the homes of an object of a def
type Fit is Data:
  # they are
  Fit.all{}
  # all but the name of the def itself
  Fit.own{}
  Fit.no{}

def Fit.mine(mine: Bool, next: Fit -> Fit) -> Fit:
  match mine:
    case True{}:
      next(Fit.own{})
    case False{}:
      Fit.no{}

def Fit.with(has: Bool, mine: Unit -> Bool, f: Fit, next: Fit -> Fit) -> Fit:
  match has:
    case True{}:
      next(f)
    case False{}:
      Fit.mine(mine(Unit{}), next)

# the names of s, for the homes hs that the def k names. f: for those before them
def Homes.fit(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +s: Picked, f: Fit) -> Fit:
  match hs:
    case Nil{}:
      f
    case Con{Nt.Home.def{_, +j}, rest}:
      Fit.with(Picked.has(s, j), u => Sd.Name.is_eq(j, k), f, g => Homes.fit(rest, k, s, g))
    case Con{Nt.Home.rt{}, rest}:
      Homes.fit(rest, k, s, f)

def Engine.keep.if(f: Fit, new: Picked, hs: List<&2, Nt.Home>, o: Wk.Out<Ob.Obj>, s: Nt.Side, +k: List<&2, Word(8n)>, st: Engine) -> Engine:
  match f:
    case Fit.all{}:
      Engine.keep.of(new, False{}, o, s, k, st)
    case Fit.own{}:
      Engine.keep.of(Picked.add(k, new), False{}, o, s, k, st)
    case Fit.no{}:
      Engine.keep.of(Homes.names(hs, new), True{}, o, s, k, st)

# a def uses the defs that its objects come from, and those that they name
def Engine.keep(+o: Wk.Out<Ob.Obj>, s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Engine:
  +new = Picked.adds(Wk.Out.names(Ob.Obj, o), Picked.of(Entry.used(Nm.Trie.get(Entry, k, Engine.entries(st)))))
  +hs = Ob.Obj.homes(Wk.Out.obj(Ob.Obj, o), Nil{})
  Engine.keep.if(Homes.fit(hs, k, new, Fit.all{}), new, hs, o, s, k, st)

def Engine.make(o: Maybe<&2, Wk.Out<Ob.Obj>>, s: Nt.Side, k: List<&2, Word(8n)>, st: Engine) -> Wk.Got<Engine, Ob.Obj>:
  match o:
    case Some{+o0}:
      Wk.Got{Some{o0}, Engine.keep(o0, s, k, st)}
    case None{}:
      Wk.Got{None{}, st}

def Engine.look(o: Maybe<&2, Wk.Out<Ob.Obj>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Wk.Got<Engine, Ob.Obj>:
  match o:
    case Some{o0}:
      Wk.Got{Some{o0}, st}
    case None{}:
      Engine.make(Bui.Known.made(Nm.Trie.get(Bk.Def, k, Engine.defs(st)), Engine.known(st), s), s, k, st)

# the object of the side s of the def k; st has it from then on
def Engine.made(+st: Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Wk.Got<Engine, Ob.Obj>:
  Engine.look(Entry.out(Nm.Trie.get(Entry, k, Engine.entries(st)), s), s, k, st)

def Engine.get(st: Engine, h: Nt.Home) -> Wk.Got<Engine, Ob.Obj>:
  match h:
    case Nt.Home.def{s, k}:
      Engine.made(st, s, k)
    case Nt.Home.rt{}:
      Wk.Got{None{}, st}

# Homes of the program
# --------------------
#
# The program has the homes that the start names, those that these name, and so on. An
# edit takes some links between homes away and adds others. A home stays as long as it is
# there for another one that stays. When this link is gone, the home and all that are
# there for it are in doubt, and each of them looks for another home that names it. So an
# edit looks at the homes below the links that it takes away, and at no others. What this
# search finds is only a proposal: the next section tests it.

# whether the object o names the home h
def Obj.names(o: Ob.Obj, h: Nt.Home) -> Bool:
  match o h:
    case Ob.Obj{_, _, _, Ob.Tables{_, cs, _, _}} Nt.Home.def{Nt.Side.call{}, k}:
      Maybe.is_some(&2, Ob.Place, Nm.Trie.get(Ob.Place, k, cs))
    case Ob.Obj{_, _, _, Ob.Tables{_, _, vs, _}} Nt.Home.def{Nt.Side.value{}, k}:
      Maybe.is_some(&2, Ob.Place, Nm.Trie.get(Ob.Place, k, vs))
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, ts}} Nt.Home.def{Nt.Side.tree{}, k}:
      Maybe.is_some(&2, Ob.Place, Nm.Trie.get(Ob.Place, k, ts))
    case _ Nt.Home.rt{}:
      False{}

def Home.is_eq(h: Nt.Home, i: Nt.Home) -> Bool:
  Cmp.is_eq(Lk.Home.cmp(h, i))

def Parent.is_eq(p: Maybe<&2, Nt.Home>, q: Maybe<&2, Nt.Home>) -> Bool:
  match p q:
    case None{} None{}:
      True{}
    case Some{h} Some{i}:
      Home.is_eq(h, i)
    case _ _:
      False{}

# whether the home of m is there for p
def Seen.is_for(m: Maybe<&2, Wk.Seen<Ob.Obj>>, p: Maybe<&2, Nt.Home>) -> Bool:
  match m:
    case Some{Wk.Seen{_, _, q}}:
      Parent.is_eq(p, q)
    case None{}:
      False{}

def Homes.if(add: Bool, h: Nt.Home, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match add:
    case True{}:
      Con{h, r}
    case False{}:
      r

# those of hs that are there for p, then r
def Homes.below(ls: List<&2, Nt.Home>, +p: Maybe<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match ls:
    case Nil{}:
      r
    case Con{+h, rest}:
      Homes.below(rest, p, hs, Homes.if(Seen.is_for(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), p), h, r))

# those of hs that o does not name, then r
def Homes.others(hs: List<&2, Nt.Home>, +o: Ob.Obj, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match hs:
    case Nil{}:
      r
    case Con{+h, rest}:
      Homes.others(rest, o, Homes.if(Bool.not(Obj.names(o, h)), h, r))

# r, and the homes whose link is gone
type Loss is Data:
  Loss{r: Wk.Walk<Engine, Ob.Obj>, ls: List<&2, Nt.Home>}

def Loss.got(g: Wk.Got<Engine, Ob.Obj>, +h: Nt.Home, o: Ob.Obj, k: Nat, p: Maybe<&2, Nt.Home>, js: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, n: Nat, ts: List<&2, Nt.Home>, ls: List<&2, Nt.Home>) -> Loss:
  match g:
    case Wk.Got{Some{Wk.Out{+ob, _, _}}, st}:
      Loss{Wk.Walk{Bd.Homes.wants(Ob.Obj.homes(ob, Nil{}), Some{h}, js), Hm.Homes.set(Wk.Seen<Ob.Obj>, h, Some{Wk.Seen{ob, k, p}}, hs), n, Con{h, ts}, st}, Homes.below(Homes.others(Ob.Obj.homes(o, Nil{}), ob, Nil{}), Some{h}, hs, ls)}
    case Wk.Got{None{}, st}:
      Loss{Wk.Walk{js, Hm.Homes.set(Wk.Seen<Ob.Obj>, h, None{}, hs), n, Con{h, ts}, st}, Homes.below(Ob.Obj.homes(o, Nil{}), Some{h}, hs, ls)}

def Loss.again(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, r: Loss) -> Loss:
  match m r:
    case Some{Wk.Seen{o, k, p}} Loss{Wk.Walk{js, hs, n, ts, st}, ls}:
      Loss.got(Engine.get(st, h), h, o, k, p, js, hs, n, ts, ls)
    case None{} r0:
      r0

def Loss.homes(r: Loss) -> Hm.Homes<Wk.Seen<Ob.Obj>>:
  match r:
    case Loss{Wk.Walk{_, hs, _, _, _}, _}:
      hs

def Loss.home(+h: Nt.Home, +r: Loss) -> Loss:
  Loss.again(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, Loss.homes(r)), h, r)

# r with the new objects of the defs ks
def Loss.all(ks: List<&2, List<&2, Word(8n)>>, r: Loss) -> Loss:
  match ks:
    case Nil{}:
      r
    case Con{+k, rest}:
      Loss.all(rest, Loss.home(Nt.Home.def{Nt.Side.call{}, k}, Loss.home(Nt.Home.def{Nt.Side.value{}, k}, Loss.home(Nt.Home.def{Nt.Side.tree{}, k}, r))))

# Homes in doubt
# --------------

# the homes in doubt, in a list too, and those of which the links are still to look at
type Doubt is Data:
  Doubt{ls: List<&2, Nt.Home>, qs: Hm.Homes<Unit>, ds: List<&2, Nt.Home>}

def Doubt.add(new: Bool, +h: Nt.Home, m: Maybe<&2, Wk.Seen<Ob.Obj>>, ls: List<&2, Nt.Home>, qs: Hm.Homes<Unit>, ds: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>) -> Doubt:
  match new m:
    case True{} Some{Wk.Seen{o, _, _}}:
      Doubt{Homes.below(Ob.Obj.homes(o, Nil{}), Some{h}, hs, ls), Hm.Homes.set(Unit, h, Some{Unit{}}, qs), Con{h, ds}}
    case _ _:
      Doubt{ls, qs, ds}

# d with the homes below the first 2^n of its links, or fewer when none is left
def Doubt.go(n: Nat, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, d: Doubt) -> Doubt:
  match n d:
    case _ Doubt{Nil{}, qs, ds}:
      Doubt{Nil{}, qs, ds}
    case 0n Doubt{Con{+h, ls}, +qs, ds}:
      Doubt.add(Bool.not(Wk.Homes.has(Unit, h, qs)), h, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), ls, qs, ds, hs)
    case 1n++p Doubt{Con{h, ls}, qs, ds}:
      Doubt.go(p, hs, Doubt.go(p, hs, Doubt{Con{h, ls}, qs, ds}))

def Seen.names(m: Maybe<&2, Wk.Seen<Ob.Obj>>, h: Nt.Home) -> Bool:
  match m:
    case Some{Wk.Seen{o, _, _}}:
      Obj.names(o, h)
    case None{}:
      False{}

def Home.or(yes: Bool, h: Nt.Home, other: Unit -> Maybe<&2, Nt.Home>) -> Maybe<&2, Nt.Home>:
  match yes:
    case True{}:
      Some{h}
    case False{}:
      other(Unit{})

# whether the home i is not in doubt and names h
def Home.holds(+i: Nt.Home, h: Nt.Home, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, qs: Hm.Homes<Unit>) -> Bool:
  Bool.and(Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), h), Bool.not(Wk.Homes.has(Unit, i, qs)))

# a home of the defs ks that is not in doubt and names h
def Names.holder(ks: List<&2, List<&2, Word(8n)>>, +h: Nt.Home, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +qs: Hm.Homes<Unit>) -> Maybe<&2, Nt.Home>:
  match ks:
    case Nil{}:
      None{}
    case Con{+k, +rest}:
      +c = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      +v = {Nt.Home.def{Nt.Side.value{}, k} : Nt.Home}
      +t = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      Home.or(Home.holds(c, h, hs, qs), c, x => Home.or(Home.holds(v, h, hs, qs), v, y => Home.or(Home.holds(t, h, hs, qs), t, z => Names.holder(rest, h, hs, qs))))

def Home.users(h: Nt.Home, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> List<&2, List<&2, Word(8n)>>:
  match h:
    case Nt.Home.def{_, k}:
      Users.get(us, k)
    case Nt.Home.rt{}:
      Nil{}

# homes that stay for another one: js; qs: those still in doubt; ts: those that found
# another one
type Hold is Data:
  Hold{js: List<&2, Bd.Want>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, qs: Hm.Homes<Unit>, ts: List<&2, Nt.Home>}

def Hold.keep(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, p: Maybe<&2, Nt.Home>, js: List<&2, Bd.Want>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, qs: Hm.Homes<Unit>, ts: List<&2, Nt.Home>) -> Hold:
  match m:
    case Some{Wk.Seen{+o, _, _}}:
      Hold{Bd.Homes.wants(Ob.Obj.homes(o, Nil{}), Some{h}, js), Hm.Homes.set(Wk.Seen<Ob.Obj>, h, Some{Wk.Seen{o, k, p}}, hs), 1n+k, Hm.Homes.set(Unit, h, None{}, qs), Con{h, ts}}
    case None{}:
      Hold{js, hs, k, qs, ts}

def Hold.if(doubt: Bool, +h: Nt.Home, p: Maybe<&2, Nt.Home>, js: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, qs: Hm.Homes<Unit>, ts: List<&2, Nt.Home>) -> Hold:
  match doubt:
    case True{}:
      Hold.keep(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), h, p, js, hs, k, qs, ts)
    case False{}:
      Hold{js, hs, k, qs, ts}

# r after 2^n homes more, or fewer when none is left: a home that stays holds those in
# doubt that it names
def Hold.go(n: Nat, r: Hold) -> Hold:
  match n r:
    case _ Hold{Nil{}, hs, k, qs, ts}:
      Hold{Nil{}, hs, k, qs, ts}
    case 0n Hold{Con{Bd.Want{+h, p}, js}, hs, k, +qs, ts}:
      Hold.if(Wk.Homes.has(Unit, h, qs), h, p, js, hs, k, qs, ts)
    case 1n++q Hold{Con{w, js}, hs, k, qs, ts}:
      Hold.go(q, Hold.go(q, Hold{Con{w, js}, hs, k, qs, ts}))

def Hold.found(p: Maybe<&2, Nt.Home>, h: Nt.Home, r: Hold) -> Hold:
  match p r:
    case Some{q} Hold{_, hs, k, qs, ts}:
      Hold.go(32n, Hold{[Bd.Want{h, Some{q}}], hs, k, qs, ts})
    case None{} r0:
      r0

def Hold.home(doubt: Bool, +h: Nt.Home, r: Hold, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Hold:
  match doubt r:
    case True{} Hold{js, +hs, k, +qs, ts}:
      Hold.found(Names.holder(Home.users(h, us), h, hs, qs), h, Hold{js, hs, k, qs, ts})
    case False{} r0:
      r0

def Hold.doubts(r: Hold) -> Hm.Homes<Unit>:
  match r:
    case Hold{_, _, _, qs, _}:
      qs

# r, when each of the homes ds that is in doubt has looked for another home that names it
def Hold.all(ds: List<&2, Nt.Home>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +r: Hold) -> Hold:
  match ds:
    case Nil{}:
      r
    case Con{+h, rest}:
      Hold.all(rest, us, Hold.home(Wk.Homes.has(Unit, h, Hold.doubts(r)), h, r, us))

def Homes.gone.if(gone: Bool, +h: Nt.Home, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, ts: List<&2, Nt.Home>, next: Hm.Homes<Wk.Seen<Ob.Obj>> -> List<&2, Nt.Home> -> Wk.Walk<Engine, Ob.Obj>) -> Wk.Walk<Engine, Ob.Obj>:
  match gone:
    case True{}:
      next(Hm.Homes.set(Wk.Seen<Ob.Obj>, h, None{}, hs), Con{h, ts})
    case False{}:
      next(hs, ts)

# hs without those of ds that are still in doubt, which are gone then (ts)
def Homes.gone(ds: List<&2, Nt.Home>, +qs: Hm.Homes<Unit>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, ts: List<&2, Nt.Home>, st: Engine) -> Wk.Walk<Engine, Ob.Obj>:
  match ds:
    case Nil{}:
      Wk.Walk{Nil{}, hs, k, ts, st}
    case Con{+h, rest}:
      Homes.gone.if(Wk.Homes.has(Unit, h, qs), h, hs, ts, u => ns => Homes.gone(rest, qs, u, k, ns, st))

def Reach.held(r: Hold, ds: List<&2, Nt.Home>, st: Engine) -> Wk.Walk<Engine, Ob.Obj>:
  match r:
    case Hold{_, hs, k, qs, ts}:
      Homes.gone(ds, qs, hs, k, ts, st)

# the start holds the homes ss
def Reach.doubt(d: Doubt, ss: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, ts: List<&2, Nt.Home>, +st: Engine) -> Wk.Walk<Engine, Ob.Obj>:
  match d:
    case Doubt{_, qs, +ds}:
      Reach.held(Hold.all(ds, Engine.users(st), Hold.go(32n, Hold{Bd.Homes.wants(ss, None{}, Nil{}), hs, k, qs, ts})), ds, st)

# the homes that are still there once the links of ls are gone
def Reach.lose(r: Wk.Walk<Engine, Ob.Obj>, ls: List<&2, Nt.Home>, ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  match r:
    case Wk.Walk{_, +hs, k, ts, st}:
      Reach.doubt(Doubt.go(32n, hs, Doubt{ls, Hm.Homes.none(Unit), Nil{}}), ss, hs, k, ts, st)

# f: how many rounds the walk may take. As a Nat, a proof would count up to it
def Loss.reach(f: U32, r: Loss, ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  match r:
    case Loss{r0, ls}:
      Reach.lose(Wk.Walk.go(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Engine.get, U32.to_nat(f), r0), ls, ss)

def Homes.list(hs: List<&2, Nt.Home>, r: Hm.Homes<Unit>) -> Hm.Homes<Unit>:
  match hs:
    case Nil{}:
      r
    case Con{h, rest}:
      Homes.list(rest, Hm.Homes.set(Unit, h, Some{Unit{}}, r))

# those of hs that s does not have
def Homes.minus(hs: List<&2, Nt.Home>, +s: Hm.Homes<Unit>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match hs:
    case Nil{}:
      r
    case Con{+h, rest}:
      Homes.minus(rest, s, Homes.if(Bool.not(Wk.Homes.has(Unit, h, s)), h, r))

# the homes of the program from those before the edits. ss: the homes that the start
# names now
def Reach.next(f: U32, la: Last, +st: Engine, +ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  match la:
    case Last{_, +hs, k, ps, _, ch}:
      Loss.reach(f, Loss.all(Picked.names(ch), Loss{Wk.Walk{Bd.Homes.wants(ss, None{}, Nil{}), hs, k, Nil{}, st}, Homes.below(Homes.minus(ps, Homes.list(ss, Hm.Homes.none(Unit)), Nil{}), None{}, hs, Nil{})}), ss)

def Last.homes(la: Last) -> Hm.Homes<Wk.Seen<Ob.Obj>>:
  match la:
    case Last{_, hs, _, _, _, _}:
      hs

def Engine.reach(+st: Engine, ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  Reach.next(4294967295, Engine.last(st), st, ss)

# The test of a program
# ---------------------
#
# A set of homes is the program when it has all that it names (a home stays out when it
# has no def), and when each of its homes is there for one with a smaller rank that names
# it, or for the start. When this was true before, one has to look only at the homes that
# changed (ts) and at what they named.

def Names.homes(ks: List<&2, List<&2, Word(8n)>>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match ks:
    case Nil{}:
      r
    case Con{+k, rest}:
      Names.homes(rest, Con{Nt.Home.def{Nt.Side.call{}, k}, Con{Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}})

# what the engine has made of h
def Engine.object(h: Nt.Home, st: Engine) -> Maybe<&2, Ob.Obj>:
  match h:
    case Nt.Home.def{s, k}:
      Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, o => Wk.Out.obj(Ob.Obj, o), Entry.out(Nm.Trie.get(Entry, k, Engine.entries(st)), s))
    case Nt.Home.rt{}:
      None{}

def Seen.with(m: Maybe<&2, Wk.Seen<Ob.Obj>>, o: Maybe<&2, Ob.Obj>) -> Maybe<&2, Wk.Seen<Ob.Obj>>:
  match m o:
    case Some{Wk.Seen{_, k, p}} Some{o0}:
      Some{Wk.Seen{o0, k, p}}
    case _ _:
      None{}

# hs, where the homes ts are there as in ns, each with its object now
def Homes.renew(ts: List<&2, Nt.Home>, +ns: Hm.Homes<Wk.Seen<Ob.Obj>>, +st: Engine, hs: Hm.Homes<Wk.Seen<Ob.Obj>>) -> Hm.Homes<Wk.Seen<Ob.Obj>>:
  match ts:
    case Nil{}:
      hs
    case Con{+h, rest}:
      Hm.Homes.set(Wk.Seen<Ob.Obj>, h, Seen.with(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, ns), Engine.object(h, st)), Homes.renew(rest, ns, st, hs))

def Homes.are_in(hs: List<&2, Nt.Home>, +h: Nt.Home) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{i, rest}:
      Bool.or(Home.is_eq(i, h), Homes.are_in(rest, h))

# whether h is a home without a def
def Home.is_free(h: Nt.Home, ds: Nm.Trie<Bk.Def>) -> Bool:
  match h:
    case Nt.Home.def{_, k}:
      Bool.not(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, ds)))
    case Nt.Home.rt{}:
      True{}

# the homes ls are in hs, or have no def
def Homes.are_there(ls: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ds: Nm.Trie<Bk.Def>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{+h, +rest}:
      Bool.and(Bool.or(Wk.Homes.has(Wk.Seen<Ob.Obj>, h, hs), Home.is_free(h, ds)), Homes.are_there(rest, hs, ds))

# whether m names h, and has a smaller rank than k
def Seen.is_over(m: Maybe<&2, Wk.Seen<Ob.Obj>>, h: Nt.Home, k: Nat) -> Bool:
  match m:
    case Some{Wk.Seen{o, j, _}}:
      Bool.and(Nat.is_lt(j, k), Obj.names(o, h))
    case None{}:
      False{}

# whether the home h, which is there as m says, is there for one that names it
def Seen.is_held(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, ss: List<&2, Nt.Home>) -> Bool:
  match m:
    case Some{Wk.Seen{_, k, Some{p}}}:
      Seen.is_over(Hm.Homes.get(Wk.Seen<Ob.Obj>, p, hs), h, k)
    case Some{Wk.Seen{_, _, None{}}}:
      Homes.are_in(ss, h)
    case None{}:
      True{}

# the same for each of ls
def Homes.are_held(ls: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{+h, +rest}:
      Bool.and(Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), h, hs, ss), Homes.are_held(rest, hs, ss))

# whether none of the homes ls names h
def Homes.are_apart(ls: List<&2, Nt.Home>, +h: Nt.Home, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{i, +rest}:
      Bool.and(Bool.not(Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), h)), Homes.are_apart(rest, h, hs))

# whether h, which is not there, is missed by none of its users ks and not by the start
def Home.is_missed(free: Bool, ks: List<&2, List<&2, Word(8n)>>, +h: Nt.Home, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, ss: List<&2, Nt.Home>) -> Bool:
  match free:
    case True{}:
      False{}
    case False{}:
      Bool.not(Bool.and(Bool.not(Homes.are_in(ss, h)), Homes.are_apart(Names.homes(ks, Nil{}), h, hs)))

# whether the home h, which is there now as m says, may be so
def Seen.is_fine(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +st: Engine) -> Bool:
  match m:
    case Some{Wk.Seen{+o, k, p}}:
      Bool.and(Seen.is_held(Some{Wk.Seen{o, k, p}}, h, hs, ss), Homes.are_there(Ob.Obj.homes(o, Nil{}), hs, Engine.defs(st)))
    case None{}:
      Bool.not(Home.is_missed(Home.is_free(h, Engine.defs(st)), Home.users(h, Engine.users(st)), h, hs, ss))

def Seen.homes(m: Maybe<&2, Wk.Seen<Ob.Obj>>) -> List<&2, Nt.Home>:
  match m:
    case Some{Wk.Seen{o, _, _}}:
      Ob.Obj.homes(o, Nil{})
    case None{}:
      Nil{}

# whether all of ts may be as hs says; was: how they were
def Homes.are_fine(ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +was: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +st: Engine) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+h, +rest}:
      Bool.and(Bool.and(Seen.is_fine(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), h, hs, ss, st), Homes.are_held(Seen.homes(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, was)), hs, ss)), Homes.are_fine(rest, hs, was, ss, st))

# whether hs is the program that starts with the homes ss. It was was, which started with
# rs, and only the homes ts are not what they were
def Homes.are_program(ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, was: Hm.Homes<Wk.Seen<Ob.Obj>>, rs: List<&2, Nt.Home>, +ss: List<&2, Nt.Home>, +st: Engine) -> Bool:
  Bool.and(Bool.and(Homes.are_held(rs, hs, ss), Homes.are_there(ss, hs, Engine.defs(st))), Homes.are_fine(ts, hs, was, ss, st))

# Edits of the program
# --------------------

def Home.name(h: Nt.Home) -> List<&2, Word(8n)>:
  match h:
    case Nt.Home.def{_, k}:
      k
    case Nt.Home.rt{}:
      Nil{}

def Edits.if(changed: Bool, h: Nt.Home, o: Maybe<&2, Ob.Obj>, p: Maybe<&2, Ob.Obj>, r: List<&2, Lk.Edit>) -> List<&2, Lk.Edit>:
  match changed o p:
    case False{} Some{_} Some{_}:
      r
    case _ None{} None{}:
      r
    case _ o0 p0:
      Con{Lk.Edit{h, o0, p0}, r}

# the edits of the homes hs, from old to new. ch: the defs that could have other objects
def Edits.of(hs: List<&2, Nt.Home>, +old: Hm.Homes<Wk.Seen<Ob.Obj>>, +new: Hm.Homes<Wk.Seen<Ob.Obj>>, +ch: Picked, r: List<&2, Lk.Edit>) -> List<&2, Lk.Edit>:
  match hs:
    case Nil{}:
      r
    case Con{+h, rest}:
      Edits.of(rest, old, new, ch, Edits.if(Picked.has(ch, Home.name(h)), h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, old)), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, new)), r))

# Compiles
# --------

# the homes that may name a function that moved: by the names of their defs, or hs
type Moves is Data:
  Moves{ks: Picked, hs: List<&2, Nt.Home>}

# a hidden function moves only for its own home
def Moves.add(hidden: Bool, +h: Nt.Home, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, m: Moves) -> Moves:
  match hidden m:
    case True{} Moves{ks, hs}:
      Moves{ks, Con{h, hs}}
    case False{} Moves{ks, hs}:
      Moves{Picked.adds(Home.users(h, us), ks), Con{h, hs}}

def Func.move(f: Lk.Func, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, m: Moves) -> Moves:
  match f:
    case Lk.Func{_, +h, u, _, _, _, _, _}:
      Moves.add(Lk.Home.hides(h, u), h, us, m)

def Puts.moves(ps: List<&2, Lk.Put>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, m: Moves) -> Moves:
  match ps:
    case Nil{}:
      m
    case Con{Lk.Put{f, _}, rest}:
      Puts.moves(rest, us, Func.move(f, us, m))

def Funcs.moves(fs: List<&2, Lk.Func>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, m: Moves) -> Moves:
  match fs:
    case Nil{}:
      m
    case Con{f, rest}:
      Funcs.moves(rest, us, Func.move(f, us, m))

def Home.odd.if(keeps: Bool, h: Nt.Home, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match keeps:
    case True{}:
      r
    case False{}:
      Con{h, r}

# the homes of the edits that name hidden functions of others, then r
def Edits.odd(es: List<&2, Lk.Edit>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match es:
    case Nil{}:
      r
    case Con{Lk.Edit{+h, _, Some{o}}, rest}:
      Edits.odd(rest, Home.odd.if(Lk.Home.keeps(h, o), h, r))
    case Con{Lk.Edit{_, _, None{}}, rest}:
      Edits.odd(rest, r)

def Last.odd(la: Last) -> List<&2, Nt.Home>:
  match la:
    case Last{_, _, _, _, os, _}:
      os

def Edits.homes(es: List<&2, Lk.Edit>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match es:
    case Nil{}:
      r
    case Con{Lk.Edit{h, _, _}, rest}:
      Edits.homes(rest, Con{h, r})

def Moves.homes(m: Moves, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match m:
    case Moves{ks, hs}:
      Lk.Homes.once(Names.homes(Picked.names(ks), List.append(&2, Nt.Home, hs, r)), Hm.Homes.none(Unit))

# new: there was no function before; same: each label that is still there has its number
def Step.homes.if(new: Bool, same: Bool, l: Lk.Linked, +es: List<&2, Lk.Edit>, ps: List<&2, Lk.Put>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, os: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match new same:
    case True{} _:
      Edits.homes(es, Nil{})
    case False{} False{}:
      Lk.Homes.all(Lk.Linked.members(l))
    case False{} True{}:
      Moves.homes(Puts.moves(ps, us, Funcs.moves(Lk.Edits.cuts(es), us, Moves{Picked.empty(), Nil{}})), Edits.homes(es, os))

# the homes that are not what they were after the step s, or may name a function or a
# label with another number. os: those that name hidden functions of others
def Step.homes(s: Lk.Step, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, os: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match s:
    case Lk.Step{+o, +l, es, ps, _}:
      Step.homes.if(Nat.is_eq(Lk.Linked.count(o), 0n), Sm.Names.same(Lb.Labels.others(Lk.Linked.labels(o)), Lb.Labels.others(Lk.Linked.labels(l))), l, es, ps, us, os)

type Compiled is Data:
  # ps: what the host gets; ok: the program is not too large
  Compiled{ps: List<&2, Lk.Patch>, st: Engine, ok: Bool}

def Last.linked(la: Last) -> Lk.Linked:
  match la:
    case Last{l, _, _, _, _, _}:
      l

def Last.changes(la: Last) -> Picked:
  match la:
    case Last{_, _, _, _, _, ch}:
      ch

def Engine.with(st: Engine, la: Last) -> Engine:
  match st:
    case Engine{rt, ds, kn, es, us, ws, nt, _, ts}:
      Engine{rt, ds, kn, es, us, ws, nt, la, ts}

# the engine st after the step s to a program with the homes hs, the next rank k and the
# start ss. os: the homes that name hidden functions of others
def Compiled.of(+s: Lk.Step, +os: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, ss: List<&2, Nt.Home>, +st: Engine) -> Compiled:
  +l = Lk.Step.linked(s)
  Compiled{Lk.Step.patches(s, Step.homes(s, Engine.users(st), os)), Engine.with(st, Last{l, hs, k, ss, os, Picked.empty()}), Lk.Linked.fits(l)}

# the program from nothing, by the walk of Build
def Compiled.walked(w: Wk.Walk<Engine, Ob.Obj>, rt: Ob.Obj, ss: List<&2, Nt.Home>) -> Compiled:
  match w:
    case Wk.Walk{_, +hs, k, ts, st}:
      +es = Bui.Edits.new(ts, hs, Nil{})
      Compiled.of(Lk.Linked.step(Lk.Linked.empty(), rt, es), Edits.odd(es, Nil{}), hs, k, ss, st)

def Compiled.fresh(+st: Engine, rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Compiled:
  Compiled.walked(Wk.Program.walk(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Engine.get, Engine.defs(st), ss, st), rt, ss)

# ts: the homes that changed; hs: the program now
def Compiled.changed(+ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, +st: Engine, +la: Last, rt: Ob.Obj, ss: List<&2, Nt.Home>) -> Compiled:
  +es = Edits.of(ts, Last.homes(la), hs, Last.changes(la), Nil{})
  Compiled.of(Lk.Linked.step(Last.linked(la), rt, es), Edits.odd(es, Last.odd(la)), hs, k, ss, st)

def Compiled.if(fine: Bool, ts: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, st: Engine, la: Last, rt: Ob.Obj, ss: List<&2, Nt.Home>) -> Compiled:
  match fine:
    case True{}:
      Compiled.changed(ts, hs, k, st, la, rt, ss)
    case False{}:
      Compiled.fresh(st, rt, ss)

def Last.start(la: Last) -> List<&2, Nt.Home>:
  match la:
    case Last{_, _, _, ss, _, _}:
      ss

def Compiled.renewed(+ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, +st: Engine, +la: Last, rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Compiled:
  Compiled.if(Homes.are_program(ts, hs, Last.homes(la), Last.start(la), ss, st), ts, hs, k, st, la, rt, ss)

# the program that the search r proposes, when it is right
def Compiled.reach(r: Wk.Walk<Engine, Ob.Obj>, +la: Last, rt: Ob.Obj, ss: List<&2, Nt.Home>) -> Compiled:
  match r:
    case Wk.Walk{_, ns, k, ts, +st}:
      +us = Lk.Homes.once(Names.homes(Picked.names(Last.changes(la)), ts), Hm.Homes.none(Unit))
      Compiled.renewed(us, Homes.renew(us, ns, st, Last.homes(la)), k, st, la, rt, ss)

def Last.rank(la: Last) -> Nat:
  match la:
    case Last{_, _, k, _, _, _}:
      k

# k: the next rank: 0 when there is no program yet
def Compiled.start(k: Nat, +st: Engine, rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Compiled:
  match k:
    case 0n:
      Compiled.fresh(st, rt, ss)
    case 1n+_:
      Compiled.reach(Engine.reach(st, ss), Engine.last(st), rt, ss)

def Compiled.try(+st: Engine, +rt: Ob.Obj) -> Compiled:
  Compiled.start(Last.rank(Engine.last(st)), st, rt, Ob.Obj.homes(rt, Nil{}))

def Engine.try(+st: Engine) -> Compiled:
  Compiled.try(st, Lk.Runtime.with(Engine.runtime(st), Bd.Start.funs(Engine.known(st))))

def Notes.end(nt: Notes, pl: Bool) -> Notes:
  match nt:
    case Notes{_, wd, now, _}:
      Notes{pl, wd, Nil{}, now}

# the engine at the end of a compile
def Engine.linked(st: Engine, pl: Bool) -> Engine:
  match st:
    case Engine{rt, ds, kn, es, us, ws, nt, la, ts}:
      Engine{rt, ds, kn, es, us, ws, Notes.end(nt, pl), la, ts}

# all that the host needs for the program of the step s, which starts from nothing
def Step.whole(+s: Lk.Step) -> List<&2, Lk.Patch>:
  match s:
    case Lk.Step{o, l, +es, ps, cs}:
      Lk.Step.patches(Lk.Step{o, l, es, ps, cs}, Edits.homes(es, Nil{}))

# s: the program without the optimizer, or one that runs out of memory at once when this
# is still too large. The engine keeps nothing of it
def Compiled.plain(fits: Bool, s: Lk.Step, +st: Engine) -> Compiled:
  match fits:
    case True{}:
      Compiled{Step.whole(s), Engine.linked(Engine.with(st, Last.none()), True{}), True{}}
    case False{}:
      Compiled{Step.whole(Bui.Status.step(Engine.runtime(st), Nt.Status.memory())), Engine.linked(Engine.with(st, Last.none()), True{}), True{}}

def Engine.plain(+s: Lk.Step, st: Engine) -> Compiled:
  Compiled.plain(Lk.Linked.fits(Lk.Step.linked(s)), s, st)

def Compiled.end(c: Compiled) -> Compiled:
  match c:
    case Compiled{ps, st, True{}}:
      Compiled{ps, Engine.linked(st, False{}), True{}}
    case Compiled{_, +st, False{}}:
      Engine.plain(Bui.Book.step(Engine.runtime(st), Engine.defs(st), Bd.Known.plain(Engine.known(st))), st)

# what changes in the module of the defs, and the engine with all its objects
def Engine.compile(st: Engine) -> Compiled:
  Compiled.end(Engine.try(st))

def Engine.log.of(plain: Bool, s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  match plain:
    case False{}:
      Maybe.map(&2, Wk.Out<Ob.Obj>, Maybe<&2, List<&2, Dr.Choice>>, o => Wk.Out.log(Ob.Obj, o), Entry.out(Nm.Trie.get(Entry, k, Engine.entries(st)), s))
    case True{}:
      Maybe.map(&2, Bk.Def, Maybe<&2, List<&2, Dr.Choice>>, d => None{}, Nm.Trie.get(Bk.Def, k, Engine.defs(st)))

# the log of the side s of the def k in the last program: the choices that the
# optimizer made, or None{} for plain code; None{} when nothing is known of it
def Engine.log(+st: Engine, s: Nt.Side, k: List<&2, Word(8n)>) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  Engine.log.of(Engine.is_plain(st), s, k, st)

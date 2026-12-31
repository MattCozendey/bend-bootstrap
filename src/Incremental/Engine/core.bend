# Generic incremental compiler engine (target-agnostic)
# =====================================================
#
# Target-agnostic incremental compiler engine parameterized at compile time (~) over
# runtime handle R, per-home object O, linked state L, and host patch P.
# Never imports or names any concrete target (WASM, SPIR-V, etc.).

import Base
import ../../Compiler/shared.bend as Cfg
import ../../Shared/shared.bend as Sd
import ../../Shared/ctrl.bend as Ct
import ../../Book/impl.bend as Bk
import ../../Book/Same/impl.bend as Sm
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Naive/impl.bend as Nv
import ../../Compiler/Prims/impl.bend as Pm
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Face/impl.bend as Fc
import ../../Compiler/Drive/impl.bend as Dr
import ../../Compiler/Facts/impl.bend as Fx
import ../../Compiler/Build/impl.bend as Bd
import ../../Solver/Core/shelf.bend as Sh
import ../../Solver/Core/small.bend as Sb
import ../../Targets/shared/homes.bend as Hm
import ../../Targets/shared/walk.bend as Wk
import ../../Targets/shared/backend.bend as Be
import ../impl.bend as Inc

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

def Picked.of(ks: List<&2, List<&2, Word(8n)>>) -> Picked:
  Picked.adds(ks, Picked.empty())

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

def Users.get(us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, j: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Maybe.default(&2, List<&2, List<&2, Word(8n)>>, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, j, us), Nil{})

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

def Users.drop(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match js:
    case Nil{}:
      us
    case Con{+j, rest}:
      Users.drop(rest, k, Users.set(j, Names.without(Users.get(us, j), k), us))

def Users.move(+old: Picked, +new: Picked, +k: List<&2, Word(8n)>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Users.add(Picked.others(Picked.names(new), old), k, Users.drop(Picked.others(Picked.names(old), new), k, us))

def Home.users(h: Nt.Home, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> List<&2, List<&2, Word(8n)>>:
  match h:
    case Nt.Home.def{_, k}:
      Users.get(us, k)
    case Nt.Home.rt{}:
      Nil{}

# Engine data
# -----------

# what an engine keeps of a def: the names it uses, and the objects of its sides
type Entry<-O: Data> is Data:
  Entry{ks: List<&2, List<&2, Word(8n)>>, c: Maybe<&2, Wk.Out<O>>, v: Maybe<&2, Wk.Out<O>>, t: Maybe<&2, Wk.Out<O>>}

# the last linked program
type Last<-O: Data, -L: Data> is Data:
  Last{
    l: L,
    hs: Hm.Homes<Wk.Seen<O>>,
    k: Nat,
    ss: List<&2, Nt.Home>,
    os: List<&2, Nt.Home>,
    ch: Picked}

# what the engine notes of its work
type Notes is Data:
  Notes{pl: Bool, wd: Bool, now: List<&2, Nt.Home>, was: List<&2, Nt.Home>}

type Ask is Data:
  Ask{js: List<&2, List<&2, Word(8n)>>, ds: List<&2, Bk.Def>, ok: Bool}

type Kept is Data:
  Kept{on: Bool, k: U32, ls: Nm.Trie<Fx.Link>, asks: Nm.Trie<List<&2, Ask>>}

def Kept.none() -> Kept:
  Kept{False{}, 0, Nm.Trie.empty{}, Nm.Trie.empty{}}

type Facts is Data:
  Facts{ts: Nm.Trie<Bk.Def>, ke: Kept}

def Facts.types(fs: Facts) -> Nm.Trie<Bk.Def>:
  match fs:
    case Facts{ts, _}:
      ts

def Facts.kept(fs: Facts) -> Kept:
  match fs:
    case Facts{_, ke}:
      ke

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

def Notes.made(nt: Notes, wide: Bool, h: Nt.Home) -> Notes:
  match nt:
    case Notes{pl, wd, now, was}:
      Notes{pl, Bool.or(wide, wd), Con{h, now}, was}

def Notes.end(nt: Notes, pl: Bool) -> Notes:
  match nt:
    case Notes{_, wd, now, _}:
      Notes{pl, wd, Nil{}, now}

def Entry.names(-O: Data, e: Maybe<&2, Entry<O>>) -> List<&2, List<&2, Word(8n)>>:
  match e:
    case Some{Entry{ks, _, _, _}}:
      ks
    case None{}:
      Nil{}

def Entry.out(-O: Data, e: Maybe<&2, Entry<O>>, s: Nt.Side) -> Maybe<&2, Wk.Out<O>>:
  match e s:
    case Some{Entry{_, c, _, _}} Nt.Side.call{}:
      c
    case Some{Entry{_, _, v, _}} Nt.Side.value{}:
      v
    case Some{Entry{_, _, _, t}} Nt.Side.tree{}:
      t
    case None{} _:
      None{}

def Entry.empty(-O: Data, ks: List<&2, List<&2, Word(8n)>>) -> Entry<O>:
  Entry{ks, None{}, None{}, None{}}

def Entry.with(-O: Data, e: Entry<O>, s: Nt.Side, o: Wk.Out<O>, ks: List<&2, List<&2, Word(8n)>>) -> Entry<O>:
  match e s:
    case Entry{_, _, v, t} Nt.Side.call{}:
      Entry{ks, Some{o}, v, t}
    case Entry{_, c, _, t} Nt.Side.value{}:
      Entry{ks, c, Some{o}, t}
    case Entry{_, c, v, _} Nt.Side.tree{}:
      Entry{ks, c, v, Some{o}}

def Entry.bare(-O: Data, ks: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, Entry<O>>:
  match ks:
    case Nil{}:
      None{}
    case Con{k, rest}:
      Some{Entry.empty(O, Con{k, rest})}

def Entry.used(-O: Data, e: Maybe<&2, Entry<O>>) -> List<&2, List<&2, Word(8n)>>:
  match e:
    case Some{Entry{_, None{}, None{}, None{}}}:
      Nil{}
    case Some{Entry{ks, _, _, _}}:
      ks
    case None{}:
      Nil{}

def Last.none(-O: Data, -L: Data, l: L) -> Last<O, L>:
  Last{l, Hm.Homes.none(Wk.Seen<O>), 0n, Nil{}, Nil{}, Picked.empty()}

def Last.linked(-O: Data, -L: Data, la: Last<O, L>) -> L:
  match la:
    case Last{l, _, _, _, _, _}:
      l

def Last.homes(-O: Data, -L: Data, la: Last<O, L>) -> Hm.Homes<Wk.Seen<O>>:
  match la:
    case Last{_, hs, _, _, _, _}:
      hs

def Last.rank(-O: Data, -L: Data, la: Last<O, L>) -> Nat:
  match la:
    case Last{_, _, k, _, _, _}:
      k

def Last.start(-O: Data, -L: Data, la: Last<O, L>) -> List<&2, Nt.Home>:
  match la:
    case Last{_, _, _, ss, _, _}:
      ss

def Last.odd(-O: Data, -L: Data, la: Last<O, L>) -> List<&2, Nt.Home>:
  match la:
    case Last{_, _, _, _, os, _}:
      os

def Last.changes(-O: Data, -L: Data, la: Last<O, L>) -> Picked:
  match la:
    case Last{_, _, _, _, _, ch}:
      ch

def Last.changed(-O: Data, -L: Data, js: List<&2, List<&2, Word(8n)>>, la: Last<O, L>) -> Last<O, L>:
  match la:
    case Last{l, hs, k, ss, os, ch}:
      Last{l, hs, k, ss, os, Picked.adds(js, ch)}

# What an edit changes
# --------------------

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

def Diff.of(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, r: Diff) -> Diff:
  match js:
    case Nil{}:
      r
    case Con{+k, rest}:
      Diff.of(rest, es, fg, ds, sg,
        Diff.def(Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))

def Small.same(d: Maybe<&2, Bk.Def>, +e: Maybe<&2, Bk.Def>, ss: Picked) -> Bool:
  Def.same(d, e) && Picked.misses(Def.names(e), ss)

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

def Iface.of(~limits: Cfg.Limits, d: Maybe<&2, Bk.Def>, fd: Bool, sg: Nm.Trie<Nv.Sig>, ds: Nm.Trie<Bk.Def>) -> Maybe<&2, Bd.Iface>:
  match d:
    case Some{d0}:
      Some{Bd.Def.iface(~limits, fd, sg, ds, d0)}
    case None{}:
      None{}

def Ifaces.step(+k: List<&2, Word(8n)>, +i: Maybe<&2, Bd.Iface>, +d: Maybe<&2, Bk.Def>, +e: Maybe<&2, Bk.Def>, +ss: Picked, same: Bool, +r: Ifaces) -> Ifaces:
  Ifaces.if(Iface.same(Nm.Trie.get(Bd.Iface, k, Ifaces.trie(r)), i, u => Bool.and(same, Small.same(d, e, ss))), k, i, r)

def Ifaces.redo(~limits: Cfg.Limits, js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +same: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Picked, r: Ifaces) -> Ifaces:
  match js:
    case Nil{}:
      r
    case Con{+k, rest}:
      +d = Nm.Trie.get(Bk.Def, k, ds)
      Ifaces.redo(~limits, rest, es, ds, fd, same, sg, ss, Ifaces.step(k, Iface.of(~limits, d, fd, sg, ds), Nm.Trie.get(Bk.Def, k, es), d, ss, same, r))

def Entries.drop(-O: Data, js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Entry<O>>) -> Nm.Trie<Entry<O>>:
  match js:
    case Nil{}:
      es
    case Con{+k, rest}:
      Entries.drop(O, rest, Nm.Trie.set(Entry<O>, k, Entry.bare(O, Entry.names(O, Nm.Trie.get(Entry<O>, k, es))), es))

def Names.renewed(d: Maybe<&2, Bk.Def>, old: List<&2, List<&2, Word(8n)>>) -> Picked:
  match d:
    case Some{d0}:
      Picked.adds(Bd.Def.names(d0), Picked.of(old))
    case None{}:
      Picked.empty()

def Entries.renew(-O: Data, js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Entry<O>>) -> Nm.Trie<Entry<O>>:
  match js:
    case Nil{}:
      es
    case Con{+k, rest}:
      Entries.renew(O, rest, ds, Nm.Trie.set(Entry<O>, k, Entry.bare(O, Picked.names(Names.renewed(Nm.Trie.get(Bk.Def, k, ds), Entry.names(O, Nm.Trie.get(Entry<O>, k, es))))), es))

def Users.renew(-O: Data, js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Entry<O>>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match js:
    case Nil{}:
      us
    case Con{+k, rest}:
      +old = Entry.names(O, Nm.Trie.get(Entry<O>, k, es))
      Users.renew(O, rest, ds, es, Users.move(Picked.of(old), Names.renewed(Nm.Trie.get(Bk.Def, k, ds), old), k, us))

# Primitives
# ----------

def Fit.names(f: Maybe<&2, Pm.Fit>, js: List<&2, List<&2, Word(8n)>>, go: List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match f:
    case Some{Pm.Fit{_, _, cs}}:
      go(cs, js)
    case None{}:
      js

def Prims.under(+px: List<&2, Word(8n)>, n: Nat, +t: Nm.Trie<Bk.Def>, cs: List<&2, List<&2, Word(8n)>>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match n cs:
    case 1n++m Con{+c, rest}:
      Con{c, Fit.names(Pm.Def.fit(px, Nm.Trie.get(Bk.Def, c, t), c), Prims.under(px, 1n+m, t, rest, js), ds => ks => Prims.under(px, m, t, ds, ks))}
    case _ _:
      js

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

def Lookers.add(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Picked>) -> Nm.Trie<Picked>:
  match js:
    case Nil{}:
      ws
    case Con{+j, rest}:
      Lookers.add(rest, k, Lookers.if(Sd.Name.is_eq(j, k), j, k, ws))

def Lookers.adds(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, ws: Nm.Trie<Picked>) -> Nm.Trie<Picked>:
  match js:
    case Nil{}:
      ws
    case Con{+k, rest}:
      Lookers.adds(rest, ds, Lookers.add(Prims.names(ds, k), k, ws))

# What our solver says
# --------------------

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

def Ask.then(a: Ask, done: List<&2, Ask>, next: List<&2, Ask> -> List<&2, Ask>) -> List<&2, Ask>:
  match a:
    case Ask{js, ds, True{}}:
      Con{Ask{js, ds, True{}}, done}
    case Ask{js, ds, False{}}:
      next(Con{Ask{js, ds, False{}}, done})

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

def Names.first(js: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match js:
    case Con{k, _}:
      k
    case Nil{}:
      Nil{}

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

def Links.renew(js: List<&2, List<&2, Word(8n)>>, +ts: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>) -> Nm.Trie<Fx.Link>:
  match js:
    case Nil{}:
      ls
    case Con{+k, rest}:
      Links.renew(rest, ts, Nm.Trie.set(Fx.Link, k, Fx.Link.may(Nm.Trie.get(Bk.Def, k, ts)), ls))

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

def Kept.move(n: Nat, js: List<&2, List<&2, Word(8n)>>, ts: Nm.Trie<Bk.Def>, +ke: Kept) -> Answer:
  match n:
    case 0n:
      Answer{False{}, Kept.none()}
    case 1n+p:
      +k = U32.from_nat(1n+p)
      +ls = Kept.links(ke, js, ts)
      +q = Fx.Links.question(ls)
      Told.answer(Question.ask(q, k, Kept.asks(ke, k)), Fx.Question.whole(q), k, ls)

def Facts.move(same: Bool, js: List<&2, List<&2, Word(8n)>>, +ts: Nm.Trie<Bk.Def>, fd: Bool, ke: Kept) -> Answer:
  match same:
    case True{}:
      Answer{fd, ke}
    case False{}:
      Kept.move(Bd.Known.work(ts), js, ts, ke)

# Moves & Edits
# -------------

def Picked.unless(no: Bool, k: List<&2, Word(8n)>, s: Picked) -> Picked:
  match no:
    case True{}:
      s
    case False{}:
      Picked.add(k, s)

def Picked.looks(ks: List<&2, List<&2, Word(8n)>>, +cs: Picked, +ds: Nm.Trie<Bk.Def>, s: Picked) -> Picked:
  match ks:
    case Nil{}:
      s
    case Con{+k, rest}:
      Picked.looks(rest, cs, ds, Picked.unless(Picked.misses(Prims.names(ds, k), cs), k, s))

def Picked.calls(ks: List<&2, List<&2, Word(8n)>>, +cs: Picked, +ds: Nm.Trie<Bk.Def>, s: Picked) -> Picked:
  match ks:
    case Nil{}:
      s
    case Con{+k, rest}:
      Picked.calls(rest, cs, ds, Picked.unless(Picked.misses(Def.names(Nm.Trie.get(Bk.Def, k, ds)), cs), k, s))

def Again(+r: Diff, +ds: Nm.Trie<Bk.Def>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +ws: Nm.Trie<Picked>) -> List<&2, List<&2, Word(8n)>>:
  Picked.names(Picked.looks(Picked.names(Lookers.all(Picked.names(Diff.defs(r)), ws, Picked.empty())), Diff.defs(r), ds,
    Picked.calls(Picked.names(Users.all(Picked.names(Diff.sigs(r)), us, Picked.empty())), Diff.sigs(r), ds, Diff.defs(r))))

def Out.hit(-O: Data, o: Maybe<&2, Wk.Out<O>>, cs: Picked) -> Bool:
  match o:
    case Some{o0}:
      Bool.not(Picked.misses(Wk.Out.names(O, o0), cs))
    case None{}:
      False{}

def Entry.hit(-O: Data, e: Maybe<&2, Entry<O>>, +cs: Picked) -> Bool:
  match e:
    case Some{Entry{_, c, v, t}}:
      Out.hit(O, c, cs) || Out.hit(O, v, cs) || Out.hit(O, t, cs)
    case None{}:
      False{}

def Names.hit.if(hit: Bool, k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match hit:
    case True{}:
      Con{k, ks}
    case False{}:
      ks

def Names.hit(-O: Data, ks: List<&2, List<&2, Word(8n)>>, +cs: Picked, +es: Nm.Trie<Entry<O>>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Names.hit.if(Entry.hit(O, Nm.Trie.get(Entry<O>, k, es), cs), k, Names.hit(O, rest, cs, es))

def Names.dropped(-O: Data, wide: Bool, ks: List<&2, List<&2, Word(8n)>>, cs: List<&2, List<&2, Word(8n)>>, es: Nm.Trie<Entry<O>>) -> List<&2, List<&2, Word(8n)>>:
  match wide:
    case False{}:
      ks
    case True{}:
      Names.hit(O, ks, Picked.of(cs), es)

def Types.same(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      Def.same(Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, u)) && Types.same(rest, t, u)

def Trie.names(-V: Data, t: Nm.Trie<V>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Nm.Trie.empty{}:
      js
    case Nm.Trie.node{_, k, _, lo, hi}:
      Con{k, Trie.names(V, lo, Trie.names(V, hi, js))}

def Redo(same: Bool, js: List<&2, List<&2, Word(8n)>>, old_ds: Nm.Trie<Bk.Def>, ds: Nm.Trie<Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match same:
    case True{}:
      js
    case False{}:
      Picked.names(Picked.adds(Trie.names(Bk.Def, ds, Trie.names(Bk.Def, old_ds, Nil{})), Picked.of(js)))

def Defs.edit(es: List<&2, Inc.DefDelta>, +ds: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  match es:
    case Nil{}:
      ds
    case Con{Inc.DefDelta.upsert{+d}, rest}:
      Defs.edit(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, ds))
    case Con{Inc.DefDelta.remove{k}, rest}:
      Defs.edit(rest, Nm.Trie.set(Bk.Def, k, None{}, ds))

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

def Sigs.redo(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> Nm.Trie<Nv.Sig>:
  match js:
    case Nil{}:
      sg
    case Con{+k, rest}:
      Sigs.redo(rest, ds, Nm.Trie.set(Nv.Sig, k, Sig.of(Nm.Trie.get(Bk.Def, k, ds)), sg))

def Defs.names(ds: List<&2, Bk.Def>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      js
    case Con{d, rest}:
      Con{Bd.Def.name(d), Defs.names(rest, js)}

# Fit
# ---

def Homes.names(hs: List<&2, Nt.Home>, r: Picked) -> Picked:
  match hs:
    case Nil{}:
      r
    case Con{Nt.Home.def{_, k}, rest}:
      Homes.names(rest, Picked.add(k, r))
    case Con{Nt.Home.rt{}, rest}:
      Homes.names(rest, r)

type Fit is Data:
  Fit.all{}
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

def Homes.fit(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +s: Picked, f: Fit) -> Fit:
  match hs:
    case Nil{}:
      f
    case Con{Nt.Home.def{_, +j}, rest}:
      Fit.with(Picked.has(s, j), u => Sd.Name.is_eq(j, k), f, g => Homes.fit(rest, k, s, g))
    case Con{Nt.Home.rt{}, rest}:
      Homes.fit(rest, k, s, f)

# Incremental reachability & program verification (generic over ~S, ~O)
# ---------------------------------------------------------------------

def Seen.is_for(~O: Data, ~home_eq: Nt.Home -> Nt.Home -> Bool, m: Maybe<&2, Wk.Seen<O>>, p: Maybe<&2, Nt.Home>) -> Bool:
  match m:
    case Some{Wk.Seen{_, _, q}}:
      Be.Parent.is_eq.by(~home_eq, p, q)
    case None{}:
      False{}

def Homes.below(~O: Data, ~home_eq: Nt.Home -> Nt.Home -> Bool, ls: List<&2, Nt.Home>, +p: Maybe<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O>>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match ls:
    case Nil{}:
      r
    case Con{+h, rest}:
      Homes.below(~O, ~home_eq, rest, p, hs, Be.Homes.if(Seen.is_for(~O, ~home_eq, Hm.Homes.get(Wk.Seen<O>, h, hs), p), h, r))

def Homes.others(~O: Data, ~obj_names: O -> Nt.Home -> Bool, hs: List<&2, Nt.Home>, +o: O, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match hs:
    case Nil{}:
      r
    case Con{+h, rest}:
      Homes.others(~O, ~obj_names, rest, o, Be.Homes.if(Bool.not(obj_names(o, h)), h, r))

type Loss<-S: Data, -O: Data> is Data:
  Loss{r: Wk.Walk<S, O>, ls: List<&2, Nt.Home>}

def Loss.got(~S: Data, ~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool,
  g: Wk.Got<S, O>, +h: Nt.Home, o: O, k: Nat, p: Maybe<&2, Nt.Home>, js: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<O>>, n: Nat, ts: List<&2, Nt.Home>, ls: List<&2, Nt.Home>) -> Loss<S, O>:
  match g:
    case Wk.Got{Some{Wk.Out{+ob, _, _}}, st}:
      Loss{Wk.Walk{Bd.Homes.wants(obj_homes(ob), Some{h}, js), Hm.Homes.set(Wk.Seen<O>, h, Some{Wk.Seen{ob, k, p}}, hs), n, Con{h, ts}, st},
        Homes.below(~O, ~home_eq, Homes.others(~O, ~obj_names, obj_homes(o), ob, Nil{}), Some{h}, hs, ls)}
    case Wk.Got{None{}, st}:
      Loss{Wk.Walk{js, Hm.Homes.set(Wk.Seen<O>, h, None{}, hs), n, Con{h, ts}, st}, Homes.below(~O, ~home_eq, obj_homes(o), Some{h}, hs, ls)}

def Loss.again(~S: Data, ~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool, ~get: S -> Nt.Home -> Wk.Got<S, O>,
  m: Maybe<&2, Wk.Seen<O>>, +h: Nt.Home, r: Loss<S, O>) -> Loss<S, O>:
  match m r:
    case Some{Wk.Seen{o, k, p}} Loss{Wk.Walk{js, hs, n, ts, st}, ls}:
      Loss.got(~S, ~O, ~obj_homes, ~obj_names, ~home_eq, get(st, h), h, o, k, p, js, hs, n, ts, ls)
    case None{} r0:
      r0

def Loss.homes(-S: Data, -O: Data, r: Loss<S, O>) -> Hm.Homes<Wk.Seen<O>>:
  match r:
    case Loss{Wk.Walk{_, hs, _, _, _}, _}:
      hs

def Loss.home(~S: Data, ~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool, ~get: S -> Nt.Home -> Wk.Got<S, O>, +h: Nt.Home, +r: Loss<S, O>) -> Loss<S, O>:
  Loss.again(~S, ~O, ~obj_homes, ~obj_names, ~home_eq, ~get, Hm.Homes.get(Wk.Seen<O>, h, Loss.homes(S, O, r)), h, r)

def Loss.all(~S: Data, ~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool, ~get: S -> Nt.Home -> Wk.Got<S, O>, ks: List<&2, List<&2, Word(8n)>>, r: Loss<S, O>) -> Loss<S, O>:
  match ks:
    case Nil{}:
      r
    case Con{+k, rest}:
      Loss.all(~S, ~O, ~obj_homes, ~obj_names, ~home_eq, ~get, rest,
        Loss.home(~S, ~O, ~obj_homes, ~obj_names, ~home_eq, ~get, Nt.Home.def{Nt.Side.call{}, k},
          Loss.home(~S, ~O, ~obj_homes, ~obj_names, ~home_eq, ~get, Nt.Home.def{Nt.Side.value{}, k},
            Loss.home(~S, ~O, ~obj_homes, ~obj_names, ~home_eq, ~get, Nt.Home.def{Nt.Side.tree{}, k}, r))))

type Doubt is Data:
  Doubt{ls: List<&2, Nt.Home>, qs: Hm.Homes<Unit>, ds: List<&2, Nt.Home>}

def Doubt.add(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~home_eq: Nt.Home -> Nt.Home -> Bool, new: Bool, +h: Nt.Home, m: Maybe<&2, Wk.Seen<O>>, ls: List<&2, Nt.Home>, qs: Hm.Homes<Unit>, ds: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<O>>) -> Doubt:
  match new m:
    case True{} Some{Wk.Seen{o, _, _}}:
      Doubt{Homes.below(~O, ~home_eq, obj_homes(o), Some{h}, hs, ls), Hm.Homes.set(Unit, h, Some{Unit{}}, qs), Con{h, ds}}
    case _ _:
      Doubt{ls, qs, ds}

def Doubt.go(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~home_eq: Nt.Home -> Nt.Home -> Bool, n: Nat, +hs: Hm.Homes<Wk.Seen<O>>, d: Doubt) -> Doubt:
  match n d:
    case _ Doubt{Nil{}, qs, ds}:
      Doubt{Nil{}, qs, ds}
    case 0n Doubt{Con{+h, ls}, +qs, ds}:
      Doubt.add(~O, ~obj_homes, ~home_eq, Bool.not(Wk.Homes.has(Unit, h, qs)), h, Hm.Homes.get(Wk.Seen<O>, h, hs), ls, qs, ds, hs)
    case 1n++p Doubt{Con{h, ls}, qs, ds}:
      Doubt.go(~O, ~obj_homes, ~home_eq, p, hs, Doubt.go(~O, ~obj_homes, ~home_eq, p, hs, Doubt{Con{h, ls}, qs, ds}))

def Seen.names(~O: Data, ~obj_names: O -> Nt.Home -> Bool, m: Maybe<&2, Wk.Seen<O>>, h: Nt.Home) -> Bool:
  match m:
    case Some{Wk.Seen{o, _, _}}:
      obj_names(o, h)
    case None{}:
      False{}

def Home.or(yes: Bool, h: Nt.Home, other: Unit -> Maybe<&2, Nt.Home>) -> Maybe<&2, Nt.Home>:
  match yes:
    case True{}:
      Some{h}
    case False{}:
      other(Unit{})

def Home.holds(~O: Data, ~obj_names: O -> Nt.Home -> Bool, +i: Nt.Home, h: Nt.Home, hs: Hm.Homes<Wk.Seen<O>>, qs: Hm.Homes<Unit>) -> Bool:
  Bool.and(Seen.names(~O, ~obj_names, Hm.Homes.get(Wk.Seen<O>, i, hs), h), Bool.not(Wk.Homes.has(Unit, i, qs)))

def Names.holder(~O: Data, ~obj_names: O -> Nt.Home -> Bool, ks: List<&2, List<&2, Word(8n)>>, +h: Nt.Home, +hs: Hm.Homes<Wk.Seen<O>>, +qs: Hm.Homes<Unit>) -> Maybe<&2, Nt.Home>:
  match ks:
    case Nil{}:
      None{}
    case Con{+k, +rest}:
      +c = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      +v = {Nt.Home.def{Nt.Side.value{}, k} : Nt.Home}
      +t = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      Home.or(Home.holds(~O, ~obj_names, c, h, hs, qs), c, x => Home.or(Home.holds(~O, ~obj_names, v, h, hs, qs), v, y => Home.or(Home.holds(~O, ~obj_names, t, h, hs, qs), t, z => Names.holder(~O, ~obj_names, rest, h, hs, qs))))

type Hold<-O: Data> is Data:
  Hold{js: List<&2, Bd.Want>, hs: Hm.Homes<Wk.Seen<O>>, k: Nat, qs: Hm.Homes<Unit>, ts: List<&2, Nt.Home>}

def Hold.keep(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, m: Maybe<&2, Wk.Seen<O>>, +h: Nt.Home, p: Maybe<&2, Nt.Home>, js: List<&2, Bd.Want>, hs: Hm.Homes<Wk.Seen<O>>, +k: Nat, qs: Hm.Homes<Unit>, ts: List<&2, Nt.Home>) -> Hold<O>:
  match m:
    case Some{Wk.Seen{+o, _, _}}:
      Hold{Bd.Homes.wants(obj_homes(o), Some{h}, js), Hm.Homes.set(Wk.Seen<O>, h, Some{Wk.Seen{o, k, p}}, hs), 1n+k, Hm.Homes.set(Unit, h, None{}, qs), Con{h, ts}}
    case None{}:
      Hold{js, hs, k, qs, ts}

def Hold.if(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, doubt: Bool, +h: Nt.Home, p: Maybe<&2, Nt.Home>, js: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<O>>, k: Nat, qs: Hm.Homes<Unit>, ts: List<&2, Nt.Home>) -> Hold<O>:
  match doubt:
    case True{}:
      Hold.keep(~O, ~obj_homes, Hm.Homes.get(Wk.Seen<O>, h, hs), h, p, js, hs, k, qs, ts)
    case False{}:
      Hold{js, hs, k, qs, ts}

def Hold.go(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, n: Nat, r: Hold<O>) -> Hold<O>:
  match n r:
    case _ Hold{Nil{}, hs, k, qs, ts}:
      Hold{Nil{}, hs, k, qs, ts}
    case 0n Hold{Con{Bd.Want{+h, p}, js}, hs, k, +qs, ts}:
      Hold.if(~O, ~obj_homes, Wk.Homes.has(Unit, h, qs), h, p, js, hs, k, qs, ts)
    case 1n++q Hold{Con{w, js}, hs, k, qs, ts}:
      Hold.go(~O, ~obj_homes, q, Hold.go(~O, ~obj_homes, q, Hold{Con{w, js}, hs, k, qs, ts}))

def Hold.found(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, p: Maybe<&2, Nt.Home>, h: Nt.Home, r: Hold<O>) -> Hold<O>:
  match p r:
    case Some{q} Hold{_, hs, k, qs, ts}:
      Hold.go(~O, ~obj_homes, 32n, Hold{[Bd.Want{h, Some{q}}], hs, k, qs, ts})
    case None{} r0:
      r0

def Hold.home(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, doubt: Bool, +h: Nt.Home, r: Hold<O>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Hold<O>:
  match doubt r:
    case True{} Hold{js, +hs, k, +qs, ts}:
      Hold.found(~O, ~obj_homes, Names.holder(~O, ~obj_names, Home.users(h, us), h, hs, qs), h, Hold{js, hs, k, qs, ts})
    case False{} r0:
      r0

def Hold.doubts(-O: Data, r: Hold<O>) -> Hm.Homes<Unit>:
  match r:
    case Hold{_, _, _, qs, _}:
      qs

def Hold.all(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ds: List<&2, Nt.Home>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +r: Hold<O>) -> Hold<O>:
  match ds:
    case Nil{}:
      r
    case Con{+h, rest}:
      Hold.all(~O, ~obj_homes, ~obj_names, rest, us, Hold.home(~O, ~obj_homes, ~obj_names, Wk.Homes.has(Unit, h, Hold.doubts(O, r)), h, r, us))

def Homes.gone.if(-S: Data, -O: Data, gone: Bool, +h: Nt.Home, hs: Hm.Homes<Wk.Seen<O>>, ts: List<&2, Nt.Home>, next: Hm.Homes<Wk.Seen<O>> -> List<&2, Nt.Home> -> Wk.Walk<S, O>) -> Wk.Walk<S, O>:
  match gone:
    case True{}:
      next(Hm.Homes.set(Wk.Seen<O>, h, None{}, hs), Con{h, ts})
    case False{}:
      next(hs, ts)

def Homes.gone(-S: Data, -O: Data, ds: List<&2, Nt.Home>, +qs: Hm.Homes<Unit>, hs: Hm.Homes<Wk.Seen<O>>, k: Nat, ts: List<&2, Nt.Home>, st: S) -> Wk.Walk<S, O>:
  match ds:
    case Nil{}:
      Wk.Walk{Nil{}, hs, k, ts, st}
    case Con{+h, rest}:
      Homes.gone.if(S, O, Wk.Homes.has(Unit, h, qs), h, hs, ts, u => ns => Homes.gone(S, O, rest, qs, u, k, ns, st))

def Reach.held(-S: Data, -O: Data, r: Hold<O>, ds: List<&2, Nt.Home>, st: S) -> Wk.Walk<S, O>:
  match r:
    case Hold{_, hs, k, qs, ts}:
      Homes.gone(S, O, ds, qs, hs, k, ts, st)

def Reach.doubt(~S: Data, ~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~users: S -> Nm.Trie<List<&2, List<&2, Word(8n)>>>,
  d: Doubt, ss: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<O>>, k: Nat, ts: List<&2, Nt.Home>, +st: S) -> Wk.Walk<S, O>:
  match d:
    case Doubt{_, qs, +ds}:
      Reach.held(S, O, Hold.all(~O, ~obj_homes, ~obj_names, ds, users(st), Hold.go(~O, ~obj_homes, 32n, Hold{Bd.Homes.wants(ss, None{}, Nil{}), hs, k, qs, ts})), ds, st)

def Reach.lose(~S: Data, ~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool, ~users: S -> Nm.Trie<List<&2, List<&2, Word(8n)>>>,
  r: Wk.Walk<S, O>, ls: List<&2, Nt.Home>, ss: List<&2, Nt.Home>) -> Wk.Walk<S, O>:
  match r:
    case Wk.Walk{_, +hs, k, ts, st}:
      Reach.doubt(~S, ~O, ~obj_homes, ~obj_names, ~users, Doubt.go(~O, ~obj_homes, ~home_eq, 32n, hs, Doubt{ls, Hm.Homes.none(Unit), Nil{}}), ss, hs, k, ts, st)

def Loss.reach(~S: Data, ~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool, ~get: S -> Nt.Home -> Wk.Got<S, O>, ~users: S -> Nm.Trie<List<&2, List<&2, Word(8n)>>>,
  f: U32, r: Loss<S, O>, ss: List<&2, Nt.Home>) -> Wk.Walk<S, O>:
  match r:
    case Loss{r0, ls}:
      Reach.lose(~S, ~O, ~obj_homes, ~obj_names, ~home_eq, ~users, Wk.Walk.go(~S, ~O, ~obj_homes, ~get, U32.to_nat(f), r0), ls, ss)

def Reach.next(~S: Data, ~O: Data, ~L: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool, ~get: S -> Nt.Home -> Wk.Got<S, O>, ~users: S -> Nm.Trie<List<&2, List<&2, Word(8n)>>>,
  f: U32, la: Last<O, L>, +st: S, +ss: List<&2, Nt.Home>) -> Wk.Walk<S, O>:
  match la:
    case Last{_, +hs, k, ps, _, ch}:
      Loss.reach(~S, ~O, ~obj_homes, ~obj_names, ~home_eq, ~get, ~users, f,
        Loss.all(~S, ~O, ~obj_homes, ~obj_names, ~home_eq, ~get, Picked.names(ch),
          Loss{Wk.Walk{Bd.Homes.wants(ss, None{}, Nil{}), hs, k, Nil{}, st}, Homes.below(~O, ~home_eq, Be.Homes.minus(ps, Be.Homes.list(ss, Hm.Homes.none(Unit)), Nil{}), None{}, hs, Nil{})}), ss)

# Program test
# ------------

def Seen.with(-O: Data, m: Maybe<&2, Wk.Seen<O>>, o: Maybe<&2, O>) -> Maybe<&2, Wk.Seen<O>>:
  match m o:
    case Some{Wk.Seen{_, k, p}} Some{o0}:
      Some{Wk.Seen{o0, k, p}}
    case _ _:
      None{}

def Homes.renew(~S: Data, ~O: Data, ~object: Nt.Home -> S -> Maybe<&2, O>, ts: List<&2, Nt.Home>, +ns: Hm.Homes<Wk.Seen<O>>, +st: S, hs: Hm.Homes<Wk.Seen<O>>) -> Hm.Homes<Wk.Seen<O>>:
  match ts:
    case Nil{}:
      hs
    case Con{+h, rest}:
      Hm.Homes.set(Wk.Seen<O>, h, Seen.with(O, Hm.Homes.get(Wk.Seen<O>, h, ns), object(h, st)), Homes.renew(~S, ~O, ~object, rest, ns, st, hs))

def Homes.are_there(-O: Data, ls: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O>>, +ds: Nm.Trie<Bk.Def>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{+h, +rest}:
      Bool.and(Bool.or(Wk.Homes.has(Wk.Seen<O>, h, hs), Be.Home.is_free(h, ds)), Homes.are_there(O, rest, hs, ds))

def Seen.is_over(~O: Data, ~obj_names: O -> Nt.Home -> Bool, m: Maybe<&2, Wk.Seen<O>>, h: Nt.Home, k: Nat) -> Bool:
  match m:
    case Some{Wk.Seen{o, j, _}}:
      Bool.and(Nat.is_lt(j, k), obj_names(o, h))
    case None{}:
      False{}

def Seen.is_held(~O: Data, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool, m: Maybe<&2, Wk.Seen<O>>, +h: Nt.Home, hs: Hm.Homes<Wk.Seen<O>>, ss: List<&2, Nt.Home>) -> Bool:
  match m:
    case Some{Wk.Seen{_, k, Some{p}}}:
      Seen.is_over(~O, ~obj_names, Hm.Homes.get(Wk.Seen<O>, p, hs), h, k)
    case Some{Wk.Seen{_, _, None{}}}:
      Be.Homes.are_in.by(~home_eq, ss, h)
    case None{}:
      True{}

def Homes.are_held(~O: Data, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool, ls: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O>>, +ss: List<&2, Nt.Home>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{+h, +rest}:
      Bool.and(Seen.is_held(~O, ~obj_names, ~home_eq, Hm.Homes.get(Wk.Seen<O>, h, hs), h, hs, ss), Homes.are_held(~O, ~obj_names, ~home_eq, rest, hs, ss))

def Homes.are_apart(~O: Data, ~obj_names: O -> Nt.Home -> Bool, ls: List<&2, Nt.Home>, +h: Nt.Home, +hs: Hm.Homes<Wk.Seen<O>>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{i, +rest}:
      Bool.and(Bool.not(Seen.names(~O, ~obj_names, Hm.Homes.get(Wk.Seen<O>, i, hs), h)), Homes.are_apart(~O, ~obj_names, rest, h, hs))

def Home.is_missed(~O: Data, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool, free: Bool, ks: List<&2, List<&2, Word(8n)>>, +h: Nt.Home, hs: Hm.Homes<Wk.Seen<O>>, ss: List<&2, Nt.Home>) -> Bool:
  match free:
    case True{}:
      False{}
    case False{}:
      Ct.Or.then(Be.Homes.are_in.by(~home_eq, ss, h), u => Bool.not(Homes.are_apart(~O, ~obj_names, Be.Names.homes(ks, Nil{}), h, hs)))

def Seen.is_fine(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool,
  m: Maybe<&2, Wk.Seen<O>>, +h: Nt.Home, +hs: Hm.Homes<Wk.Seen<O>>, +ss: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Bool:
  match m:
    case Some{Wk.Seen{+o, k, p}}:
      Bool.and(Seen.is_held(~O, ~obj_names, ~home_eq, Some{Wk.Seen{o, k, p}}, h, hs, ss), Homes.are_there(O, obj_homes(o), hs, ds))
    case None{}:
      Bool.not(Home.is_missed(~O, ~obj_names, ~home_eq, Be.Home.is_free(h, ds), Home.users(h, us), h, hs, ss))

def Seen.homes(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, m: Maybe<&2, Wk.Seen<O>>) -> List<&2, Nt.Home>:
  match m:
    case Some{Wk.Seen{o, _, _}}:
      obj_homes(o)
    case None{}:
      Nil{}

def Homes.are_fine(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool,
  ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O>>, +was: Hm.Homes<Wk.Seen<O>>, +ss: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+h, +rest}:
      Bool.and(Bool.and(Seen.is_fine(~O, ~obj_homes, ~obj_names, ~home_eq, Hm.Homes.get(Wk.Seen<O>, h, hs), h, hs, ss, ds, us),
        Homes.are_held(~O, ~obj_names, ~home_eq, Seen.homes(~O, ~obj_homes, Hm.Homes.get(Wk.Seen<O>, h, was)), hs, ss)),
        Homes.are_fine(~O, ~obj_homes, ~obj_names, ~home_eq, rest, hs, was, ss, ds, us))

def Homes.are_program(~O: Data, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~home_eq: Nt.Home -> Nt.Home -> Bool,
  ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O>>, was: Hm.Homes<Wk.Seen<O>>, rs: List<&2, Nt.Home>, +ss: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Bool:
  Bool.and(Bool.and(Homes.are_held(~O, ~obj_names, ~home_eq, rs, hs, ss), Homes.are_there(O, ss, hs, ds)), Homes.are_fine(~O, ~obj_homes, ~obj_names, ~home_eq, ts, hs, was, ss, ds, us))

# Generic Engine<R, O, L>
# -----------------------

type Engine<-R: Data, -O: Data, -L: Data> is Data:
  Engine{
    rt: R,
    ds: Nm.Trie<Bk.Def>,
    kn: Bd.Known,
    es: Nm.Trie<Entry<O>>,
    us: Nm.Trie<List<&2, List<&2, Word(8n)>>>,
    ws: Nm.Trie<Picked>,
    nt: Notes,
    la: Last<O, L>,
    fs: Facts}

type Compiled<-R: Data, -O: Data, -L: Data, -P: Data> is Data:
  Compiled{ps: List<&2, P>, st: Engine<R, O, L>, ok: Bool}

def Engine.open(-R: Data, -O: Data, -L: Data, rt: R, l0: L, n: Nat) -> Engine<R, O, L>:
  Engine{rt, Nm.Trie.empty{}, Bd.Known{n, Nm.Trie.empty{}, Nm.Trie.empty{}, False{}}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Notes{False{}, False{}, Nil{}, Nil{}}, Last.none(O, L, l0), Facts{Nm.Trie.empty{}, Kept.none()}}

def Engine.runtime(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> R:
  match st:
    case Engine{rt, _, _, _, _, _, _, _, _}:
      rt

def Engine.defs(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> Nm.Trie<Bk.Def>:
  match st:
    case Engine{_, ds, _, _, _, _, _, _, _}:
      ds

def Engine.known(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> Bd.Known:
  match st:
    case Engine{_, _, kn, _, _, _, _, _, _}:
      kn

def Engine.entries(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> Nm.Trie<Entry<O>>:
  match st:
    case Engine{_, _, _, es, _, _, _, _, _}:
      es

def Engine.users(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match st:
    case Engine{_, _, _, _, us, _, _, _, _}:
      us

def Engine.lookers(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> Nm.Trie<Picked>:
  match st:
    case Engine{_, _, _, _, _, ws, _, _, _}:
      ws

def Engine.notes(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> Notes:
  match st:
    case Engine{_, _, _, _, _, _, nt, _, _}:
      nt

def Engine.last(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> Last<O, L>:
  match st:
    case Engine{_, _, _, _, _, _, _, la, _}:
      la

def Engine.facts(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> Facts:
  match st:
    case Engine{_, _, _, _, _, _, _, _, fs}:
      fs

def Engine.types(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> Nm.Trie<Bk.Def>:
  Facts.types(Engine.facts(R, O, L, st))

def Engine.is_plain(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> Bool:
  Notes.plain(Engine.notes(R, O, L, st))

def Engine.is_wide(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>) -> Bool:
  Notes.wide(Engine.notes(R, O, L, st))

def Engine.with(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>, la: Last<O, L>) -> Engine<R, O, L>:
  match st:
    case Engine{rt, ds, kn, es, us, ws, nt, _, fs}:
      Engine{rt, ds, kn, es, us, ws, nt, la, fs}

def Engine.linked(-R: Data, -O: Data, -L: Data, st: Engine<R, O, L>, pl: Bool) -> Engine<R, O, L>:
  match st:
    case Engine{rt, ds, kn, es, us, ws, nt, la, fs}:
      Engine{rt, ds, kn, es, us, ws, Notes.end(nt, pl), la, fs}

def Engine.object(-R: Data, -O: Data, -L: Data, h: Nt.Home, st: Engine<R, O, L>) -> Maybe<&2, O>:
  match h:
    case Nt.Home.def{s, k}:
      Maybe.map(&2, Wk.Out<O>, O, o => Wk.Out.obj(O, o), Entry.out(O, Nm.Trie.get(Entry<O>, k, Engine.entries(R, O, L, st)), s))
    case Nt.Home.rt{}:
      None{}

# Generic edit / load
# -------------------

def Engine.renew(-R: Data, -O: Data, -L: Data, +js: List<&2, List<&2, Word(8n)>>, +r: Ifaces, +st: Engine<R, O, L>, +ds: Nm.Trie<Bk.Def>, sg: Nm.Trie<Nv.Sig>, fs: Facts, fd: Bool) -> Engine<R, O, L>:
  +es = Engine.entries(R, O, L, st)
  +us = Engine.users(R, O, L, st)
  +cs = Ifaces.changed(r)
  +ks = Picked.names(Users.all(cs, us, Picked.empty()))
  Engine{Engine.runtime(R, O, L, st), ds, Bd.Known{Bd.Known.fuel(Engine.known(R, O, L, st)), sg, Ifaces.trie(r), fd},
    Entries.renew(O, js, ds, Entries.drop(O, Names.dropped(O, Engine.is_wide(R, O, L, st), ks, cs, es), es)),
    Users.renew(O, js, ds, es, us),
    Lookers.adds(js, ds, Engine.lookers(R, O, L, st)), Engine.notes(R, O, L, st), Last.changed(O, L, ks, Last.changed(O, L, js, Engine.last(R, O, L, st))), fs}

def Engine.move.of(~limits: Cfg.Limits, -R: Data, -O: Data, -L: Data, +js: List<&2, List<&2, Word(8n)>>, ss: Picked, +st: Engine<R, O, L>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, fs: Facts, +fd: Bool) -> Engine<R, O, L>:
  Engine.renew(R, O, L, js, Ifaces.redo(~limits, js, Engine.defs(R, O, L, st), ds, fd, Nt.Bool.is_eq(fd, Bd.Known.found(Engine.known(R, O, L, st))), sg, ss, Ifaces{Bd.Known.ifaces(Engine.known(R, O, L, st)), Nil{}}), st, ds, sg, fs, fd)

def Engine.move(~limits: Cfg.Limits, -R: Data, -O: Data, -L: Data, +js: List<&2, List<&2, Word(8n)>>, +st: Engine<R, O, L>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ts: Nm.Trie<Bk.Def>) -> Engine<R, O, L>:
  +r = Diff.of(js, Engine.defs(R, O, L, st), Bd.Known.sigs(Engine.known(R, O, L, st)), ds, sg, Diff{Picked.empty(), Picked.empty()})
  +a = Facts.move(Types.same(js, Engine.types(R, O, L, st), ts), js, ts, Bd.Known.found(Engine.known(R, O, L, st)), Facts.kept(Engine.facts(R, O, L, st)))
  +fd = Answer.fd(a)
  Engine.move.of(~limits, R, O, L, Redo(Nt.Bool.is_eq(fd, Bd.Known.found(Engine.known(R, O, L, st))), Again(r, Engine.defs(R, O, L, st), Engine.users(R, O, L, st), Engine.lookers(R, O, L, st)), Engine.defs(R, O, L, st), ds), Diff.sigs(r), st, ds, sg, Facts{ts, Answer.kept(a)}, fd)

def Engine.edit.of(~limits: Cfg.Limits, -R: Data, -O: Data, -L: Data, +js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +st: Engine<R, O, L>, ts: Nm.Trie<Bk.Def>) -> Engine<R, O, L>:
  Engine.move(~limits, R, O, L, js, st, ds, Sigs.redo(js, ds, Bd.Known.sigs(Engine.known(R, O, L, st))), ts)

def Engine.edit(~limits: Cfg.Limits, -R: Data, -O: Data, -L: Data, +es: List<&2, Inc.DefDelta>, +st: Engine<R, O, L>) -> Engine<R, O, L>:
  Engine.edit.of(~limits, R, O, L, Edits.names(es), Defs.edit(es, Engine.defs(R, O, L, st)), st, Types.edit(es, Engine.types(R, O, L, st)))

def Engine.load(~limits: Cfg.Limits, -R: Data, -O: Data, -L: Data, +ds: List<&2, Bk.Def>, +st: Engine<R, O, L>) -> Engine<R, O, L>:
  Engine.move(~limits, R, O, L, Defs.names(ds, Trie.names(Bk.Def, Engine.defs(R, O, L, st), Nil{})), st, Bd.Defs.of(ds), Nv.Sigs.of(ds), Fx.Defs.of(ds))

# Generic object cache & compile (compile-time ~ backend)
# -------------------------------------------------------

def Engine.keep.of(-R: Data, -O: Data, -L: Data, +new: Picked, wide: Bool, o: Wk.Out<O>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine<R, O, L>) -> Engine<R, O, L>:
  +e = Nm.Trie.get(Entry<O>, k, Engine.entries(R, O, L, st))
  Engine{Engine.runtime(R, O, L, st), Engine.defs(R, O, L, st), Engine.known(R, O, L, st),
    Nm.Trie.set(Entry<O>, k, Some{Entry.with(O, Maybe.default(&2, Entry<O>, e, Entry.empty(O, Nil{})), s, o, Picked.names(new))}, Engine.entries(R, O, L, st)),
    Users.move(Picked.of(Entry.names(O, e)), new, k, Engine.users(R, O, L, st)),
    Engine.lookers(R, O, L, st), Notes.made(Engine.notes(R, O, L, st), wide, Nt.Home.def{s, k}), Engine.last(R, O, L, st), Engine.facts(R, O, L, st)}

def Engine.keep.if(-R: Data, -O: Data, -L: Data, f: Fit, new: Picked, hs: List<&2, Nt.Home>, o: Wk.Out<O>, s: Nt.Side, +k: List<&2, Word(8n)>, st: Engine<R, O, L>) -> Engine<R, O, L>:
  match f:
    case Fit.all{}:
      Engine.keep.of(R, O, L, new, False{}, o, s, k, st)
    case Fit.own{}:
      Engine.keep.of(R, O, L, Picked.add(k, new), False{}, o, s, k, st)
    case Fit.no{}:
      Engine.keep.of(R, O, L, Homes.names(hs, new), True{}, o, s, k, st)

def Engine.keep(~R: Data, ~O: Data, ~L: Data, ~obj_homes: O -> List<&2, Nt.Home>, +o: Wk.Out<O>, s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine<R, O, L>) -> Engine<R, O, L>:
  +new = Picked.adds(Wk.Out.names(O, o), Picked.of(Entry.used(O, Nm.Trie.get(Entry<O>, k, Engine.entries(R, O, L, st)))))
  +hs = obj_homes(Wk.Out.obj(O, o))
  Engine.keep.if(R, O, L, Homes.fit(hs, k, new, Fit.all{}), new, hs, o, s, k, st)

def Engine.make(~R: Data, ~O: Data, ~L: Data, ~obj_homes: O -> List<&2, Nt.Home>, o: Maybe<&2, Wk.Out<O>>, s: Nt.Side, k: List<&2, Word(8n)>, st: Engine<R, O, L>) -> Wk.Got<Engine<R, O, L>, O>:
  match o:
    case Some{+o0}:
      Wk.Got{Some{o0}, Engine.keep(~R, ~O, ~L, ~obj_homes, o0, s, k, st)}
    case None{}:
      Wk.Got{None{}, st}

def Engine.look(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, o: Maybe<&2, Wk.Out<O>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine<R, O, L>) -> Wk.Got<Engine<R, O, L>, O>:
  match o:
    case Some{o0}:
      Wk.Got{Some{o0}, st}
    case None{}:
      Engine.make(~R, ~O, ~L, ~obj_homes, Wk.Known.made(~limits, ~O, ~obj_of, Nm.Trie.get(Bk.Def, k, Engine.defs(R, O, L, st)), Engine.known(R, O, L, st), s), s, k, st)

def Engine.made(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, +st: Engine<R, O, L>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Wk.Got<Engine<R, O, L>, O>:
  Engine.look(~limits, ~R, ~O, ~L, ~obj_of, ~obj_homes, Entry.out(O, Nm.Trie.get(Entry<O>, k, Engine.entries(R, O, L, st)), s), s, k, st)

def Engine.get(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, st: Engine<R, O, L>, h: Nt.Home) -> Wk.Got<Engine<R, O, L>, O>:
  match h:
    case Nt.Home.def{s, k}:
      Engine.made(~limits, ~R, ~O, ~L, ~obj_of, ~obj_homes, st, s, k)
    case Nt.Home.rt{}:
      Wk.Got{None{}, st}

def Engine.reach(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, +st: Engine<R, O, L>, ss: List<&2, Nt.Home>) -> Wk.Walk<Engine<R, O, L>, O>:
  Reach.next(~Engine<R, O, L>, ~O, ~L, ~obj_homes, ~obj_names, ~Nt.Home.is_eq, ~(s => h => Engine.get(~limits, ~R, ~O, ~L, ~obj_of, ~obj_homes, s, h)), ~(s => Engine.users(R, O, L, s)), 4294967295, Engine.last(R, O, L, st), st, ss)

# What a target gives, all at compile time (~):
#   R, O, L, P, E   its runtime, objects, linked program, patches and edits
#   obj_of          the object of some functions; obj_homes, obj_names: the homes that it names
#   start_rt        the runtime with the functions that start the program; start_homes: the homes that it names
#   empty           the program with nothing in it. A first link is a step from it
#   edit, link      an edit, and one step of the linker: the last program, the runtime, the edits, who uses each name, and
#                   the homes that an earlier step asked to look at again
#   plain           the patches of the whole program with no optimizer, for one that is too large

def Compiled.of(-R: Data, -O: Data, -L: Data, -P: Data, lo: Be.LinkOut<L, P>, hs: Hm.Homes<Wk.Seen<O>>, k: Nat, ss: List<&2, Nt.Home>, st: Engine<R, O, L>) -> Compiled<R, O, L, P>:
  match lo:
    case Be.LinkOut{ps, l, os, ok}:
      Compiled{ps, Engine.with(R, O, L, st, Last{l, hs, k, ss, os, Picked.empty()}), ok}

# l: the last program. With the empty one this is a compile from nothing
def Compiled.walked(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  w: Wk.Walk<Engine<R, O, L>, O>, l: L, rt: R, ss: List<&2, Nt.Home>) -> Compiled<R, O, L, P>:
  match w:
    case Wk.Walk{_, +hs, k, ts, +st}:
      Compiled.of(R, O, L, P, link(l, rt, Be.Edits.new(~O, ~E, ~edit, ts, hs, Nil{}), Engine.users(R, O, L, st), Nil{}), hs, k, ss, st)

def Compiled.fresh(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  +st: Engine<R, O, L>, +rt: R, +ss: List<&2, Nt.Home>) -> Compiled<R, O, L, P>:
  Compiled.walked(~R, ~O, ~L, ~P, ~E, ~edit, ~link,
    Wk.Program.walk(~Engine<R, O, L>, ~O, ~obj_homes, ~(s => h => Engine.get(~limits, ~R, ~O, ~L, ~obj_of, ~obj_homes, s, h)), Engine.defs(R, O, L, st), ss, st), empty(rt), rt, ss)

def Compiled.changed(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  +ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O>>, k: Nat, +st: Engine<R, O, L>, +la: Last<O, L>, rt: R, ss: List<&2, Nt.Home>) -> Compiled<R, O, L, P>:
  Compiled.of(R, O, L, P, link(Last.linked(O, L, la), rt, Be.Edits.of(~O, ~E, ~Picked, ~edit, ~Picked.has, ts, Last.homes(O, L, la), hs, Last.changes(O, L, la), Nil{}), Engine.users(R, O, L, st), Last.odd(O, L, la)), hs, k, ss, st)

def Compiled.if(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  fine: Bool, ts: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<O>>, k: Nat, st: Engine<R, O, L>, la: Last<O, L>, rt: R, ss: List<&2, Nt.Home>) -> Compiled<R, O, L, P>:
  match fine:
    case True{}:
      Compiled.changed(~R, ~O, ~L, ~P, ~E, ~edit, ~link, ts, hs, k, st, la, rt, ss)
    case False{}:
      Compiled.fresh(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~empty, ~edit, ~link, st, rt, ss)

def Compiled.renewed(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  +ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O>>, k: Nat, +st: Engine<R, O, L>, +la: Last<O, L>, rt: R, +ss: List<&2, Nt.Home>) -> Compiled<R, O, L, P>:
  Compiled.if(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~empty, ~edit, ~link,
    Homes.are_program(~O, ~obj_homes, ~obj_names, ~Nt.Home.is_eq, ts, hs, Last.homes(O, L, la), Last.start(O, L, la), ss, Engine.defs(R, O, L, st), Engine.users(R, O, L, st)),
    ts, hs, k, st, la, rt, ss)

def Compiled.reach(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  r: Wk.Walk<Engine<R, O, L>, O>, +la: Last<O, L>, rt: R, ss: List<&2, Nt.Home>) -> Compiled<R, O, L, P>:
  match r:
    case Wk.Walk{_, ns, k, ts, +st}:
      +us = Hm.Homes.once(Be.Names.homes(Picked.names(Last.changes(O, L, la)), ts), Hm.Homes.none(Unit))
      Compiled.renewed(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~obj_names, ~empty, ~edit, ~link,
        us, Homes.renew(~Engine<R, O, L>, ~O, ~(h => s => Engine.object(R, O, L, h, s)), us, ns, st, Last.homes(O, L, la)), k, st, la, rt, ss)

def Compiled.start(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  k: Nat, +st: Engine<R, O, L>, rt: R, +ss: List<&2, Nt.Home>) -> Compiled<R, O, L, P>:
  match k:
    case 0n:
      Compiled.fresh(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~empty, ~edit, ~link, st, rt, ss)
    case 1n+_:
      Compiled.reach(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~obj_names, ~empty, ~edit, ~link,
        Engine.reach(~limits, ~R, ~O, ~L, ~obj_of, ~obj_homes, ~obj_names, st, ss), Engine.last(R, O, L, st), rt, ss)

def Compiled.try(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~start_homes: R -> List<&2, Nt.Home>, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  +st: Engine<R, O, L>, +rt: R) -> Compiled<R, O, L, P>:
  Compiled.start(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~obj_names, ~empty, ~edit, ~link,
    Last.rank(O, L, Engine.last(R, O, L, st)), st, rt, start_homes(rt))

def Engine.try(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~start_rt: R -> List<&2, Nt.Fun> -> R, ~start_homes: R -> List<&2, Nt.Home>, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  +st: Engine<R, O, L>) -> Compiled<R, O, L, P>:
  Compiled.try(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~obj_names, ~start_homes, ~empty, ~edit, ~link,
    st, start_rt(Engine.runtime(R, O, L, st), Bd.Start.funs(Engine.known(R, O, L, st))))

# mk: the result in the type C of the target, so that a target can have a type of its own with no cell more
def Compiled.end(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~C: Data, ~empty: R -> L, ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> List<&2, P>, ~mk: List<&2, P> -> Engine<R, O, L> -> Bool -> C,
  c: Compiled<R, O, L, P>) -> C:
  match c:
    case Compiled{ps, st, True{}}:
      mk(ps, Engine.linked(R, O, L, st, False{}), True{})
    case Compiled{_, +st, False{}}:
      +rt = Engine.runtime(R, O, L, st)
      mk(plain(rt, Engine.defs(R, O, L, st), Engine.known(R, O, L, st)),
        Engine.linked(R, O, L, Engine.with(R, O, L, st, Last.none(O, L, empty(rt))), True{}), True{})

def Engine.compile(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~C: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~start_rt: R -> List<&2, Nt.Fun> -> R, ~start_homes: R -> List<&2, Nt.Home>, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~plain: R -> Nm.Trie<Bk.Def> -> Bd.Known -> List<&2, P>, ~mk: List<&2, P> -> Engine<R, O, L> -> Bool -> C,
  st: Engine<R, O, L>) -> C:
  Compiled.end(~R, ~O, ~L, ~P, ~C, ~empty, ~plain, ~mk,
    Engine.try(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~obj_names, ~start_rt, ~start_homes, ~empty, ~edit, ~link, st))

def Engine.log.of(-R: Data, -O: Data, -L: Data, plain: Bool, s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine<R, O, L>) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  match plain:
    case False{}:
      Maybe.map(&2, Wk.Out<O>, Maybe<&2, List<&2, Dr.Choice>>, o => Wk.Out.log(O, o), Entry.out(O, Nm.Trie.get(Entry<O>, k, Engine.entries(R, O, L, st)), s))
    case True{}:
      Maybe.map(&2, Bk.Def, Maybe<&2, List<&2, Dr.Choice>>, d => None{}, Nm.Trie.get(Bk.Def, k, Engine.defs(R, O, L, st)))

def Engine.log(-R: Data, -O: Data, -L: Data, +st: Engine<R, O, L>, s: Nt.Side, k: List<&2, Word(8n)>) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  Engine.log.of(R, O, L, Engine.is_plain(R, O, L, st), s, k, st)

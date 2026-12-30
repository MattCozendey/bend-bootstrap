# WASM incremental compiler engine
# ================================
#
# Instantiates the target-agnostic incremental engine (./core.bend) and shared backend
# utilities (Targets/shared/backend.bend) for WASM at compile time (~).
# Keeps WASM's unboxed Engine / Compiled types and WASM-specific hidden-function move
# tracking (Moves / Step.homes / Step.whole).

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Book/Same/impl.bend as Sm
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Naive/impl.bend as Nv
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Drive/impl.bend as Dr
import ../../Compiler/Facts/impl.bend as Fx
import ../../Compiler/Build/impl.bend as Bd
import ../../Targets/Wasm/Object/impl.bend as Ob
import ../../Targets/Wasm/Link/impl.bend as Lk
import ../../Targets/Wasm/Build/impl.bend as Bui
import ../../Targets/shared/homes.bend as Hm
import ../../Targets/shared/label.bend as Lb
import ../../Targets/shared/walk.bend as Wk
import ../../Targets/shared/backend.bend as Be
import ../impl.bend as Inc
import ./core.bend as Co

# Core forwards (target-agnostic defs in ./core.bend & Targets/shared/backend.bend)
# ---------------------------------------------------------------------------------

def Bool.same(a: Bool, b: Bool) -> Bool:
  Co.Bool.same(a, b)

def Def.same(d: Maybe<&2, Bk.Def>, e: Maybe<&2, Bk.Def>) -> Bool:
  Co.Def.same(d, e)

def Def.names(d: Maybe<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  Co.Def.names(d)

def Sig.same(f: Maybe<&2, Nv.Sig>, g: Maybe<&2, Nv.Sig>) -> Bool:
  Co.Sig.same(f, g)

def Flags.same(as: List<&2, Bool>, bs: List<&2, Bool>) -> Bool:
  Co.Flags.same(as, bs)

def Picked.empty() -> Co.Picked:
  Co.Picked.empty()

def Picked.names(s: Co.Picked) -> List<&2, List<&2, Word(8n)>>:
  Co.Picked.names(s)

def Picked.has(s: Co.Picked, k: List<&2, Word(8n)>) -> Bool:
  Co.Picked.has(s, k)

def Picked.if(has: Bool, +k: List<&2, Word(8n)>, s: Co.Picked) -> Co.Picked:
  Co.Picked.if(has, k, s)

def Picked.add(+k: List<&2, Word(8n)>, +s: Co.Picked) -> Co.Picked:
  Co.Picked.add(k, s)

def Picked.adds(ks: List<&2, List<&2, Word(8n)>>, s: Co.Picked) -> Co.Picked:
  Co.Picked.adds(ks, s)

def Picked.of(ks: List<&2, List<&2, Word(8n)>>) -> Co.Picked:
  Co.Picked.of(ks)

def Picked.others.if(has: Bool, k: List<&2, Word(8n)>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Picked.others.if(has, k, js)

def Picked.others(js: List<&2, List<&2, Word(8n)>>, +s: Co.Picked) -> List<&2, List<&2, Word(8n)>>:
  Co.Picked.others(js, s)

def Picked.misses(ks: List<&2, List<&2, Word(8n)>>, +s: Co.Picked) -> Bool:
  Co.Picked.misses(ks, s)

def Users.get(us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, j: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Co.Users.get(us, j)

def Users.all(js: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, s: Co.Picked) -> Co.Picked:
  Co.Users.all(js, us, s)

def Users.list(ks: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  Co.Users.list(ks)

def Users.set(+j: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Co.Users.set(j, ks, us)

def Users.add(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Co.Users.add(js, k, us)

def Names.without.if(same: Bool, j: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Names.without.if(same, j, ks)

def Names.without(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Co.Names.without(ks, k)

def Users.drop(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Co.Users.drop(js, k, us)

def Users.move(+old: Co.Picked, +new: Co.Picked, +k: List<&2, Word(8n)>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Co.Users.move(old, new, k, us)

def Home.users(h: Nt.Home, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Home.users(h, us)

def Kept.none() -> Co.Kept:
  Co.Kept.none()

def Facts.types(fs: Co.Facts) -> Nm.Trie<Bk.Def>:
  Co.Facts.types(fs)

def Facts.kept(fs: Co.Facts) -> Co.Kept:
  Co.Facts.kept(fs)

def Notes.plain(nt: Co.Notes) -> Bool:
  Co.Notes.plain(nt)

def Notes.wide(nt: Co.Notes) -> Bool:
  Co.Notes.wide(nt)

def Notes.was(nt: Co.Notes) -> List<&2, Nt.Home>:
  Co.Notes.was(nt)

def Notes.made(nt: Co.Notes, wide: Bool, h: Nt.Home) -> Co.Notes:
  Co.Notes.made(nt, wide, h)

def Notes.end(nt: Co.Notes, pl: Bool) -> Co.Notes:
  Co.Notes.end(nt, pl)

def Entry.names(e: Maybe<&2, Co.Entry<Ob.Obj>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Entry.names(Ob.Obj, e)

def Entry.out(e: Maybe<&2, Co.Entry<Ob.Obj>>, s: Nt.Side) -> Maybe<&2, Wk.Out<Ob.Obj>>:
  Co.Entry.out(Ob.Obj, e, s)

def Entry.empty(ks: List<&2, List<&2, Word(8n)>>) -> Co.Entry<Ob.Obj>:
  Co.Entry.empty(Ob.Obj, ks)

def Entry.with(e: Co.Entry<Ob.Obj>, s: Nt.Side, o: Wk.Out<Ob.Obj>, ks: List<&2, List<&2, Word(8n)>>) -> Co.Entry<Ob.Obj>:
  Co.Entry.with(Ob.Obj, e, s, o, ks)

def Entry.bare(ks: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, Co.Entry<Ob.Obj>>:
  Co.Entry.bare(Ob.Obj, ks)

def Entry.used(e: Maybe<&2, Co.Entry<Ob.Obj>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Entry.used(Ob.Obj, e)

def Last.none() -> Co.Last<Ob.Obj, Lk.Linked>:
  Co.Last.none(Ob.Obj, Lk.Linked, Lk.Linked.empty())

def Last.linked(la: Co.Last<Ob.Obj, Lk.Linked>) -> Lk.Linked:
  Co.Last.linked(Ob.Obj, Lk.Linked, la)

def Last.homes(la: Co.Last<Ob.Obj, Lk.Linked>) -> Hm.Homes<Wk.Seen<Ob.Obj>>:
  Co.Last.homes(Ob.Obj, Lk.Linked, la)

def Last.rank(la: Co.Last<Ob.Obj, Lk.Linked>) -> Nat:
  Co.Last.rank(Ob.Obj, Lk.Linked, la)

def Last.start(la: Co.Last<Ob.Obj, Lk.Linked>) -> List<&2, Nt.Home>:
  Co.Last.start(Ob.Obj, Lk.Linked, la)

def Last.odd(la: Co.Last<Ob.Obj, Lk.Linked>) -> List<&2, Nt.Home>:
  Co.Last.odd(Ob.Obj, Lk.Linked, la)

def Last.changes(la: Co.Last<Ob.Obj, Lk.Linked>) -> Co.Picked:
  Co.Last.changes(Ob.Obj, Lk.Linked, la)

def Last.changed(js: List<&2, List<&2, Word(8n)>>, la: Co.Last<Ob.Obj, Lk.Linked>) -> Co.Last<Ob.Obj, Lk.Linked>:
  Co.Last.changed(Ob.Obj, Lk.Linked, js, la)

def Diff.defs(r: Co.Diff) -> Co.Picked:
  Co.Diff.defs(r)

def Diff.sigs(r: Co.Diff) -> Co.Picked:
  Co.Diff.sigs(r)

def Diff.sig(same: Bool, k: List<&2, Word(8n)>, r: Co.Diff) -> Co.Diff:
  Co.Diff.sig(same, k, r)

def Diff.def(same: Bool, +k: List<&2, Word(8n)>, f: Maybe<&2, Nv.Sig>, g: Maybe<&2, Nv.Sig>, r: Co.Diff) -> Co.Diff:
  Co.Diff.def(same, k, f, g, r)

def Diff.of(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, r: Co.Diff) -> Co.Diff:
  Co.Diff.of(js, es, fg, ds, sg, r)

def Small.same(d: Maybe<&2, Bk.Def>, +e: Maybe<&2, Bk.Def>, ss: Co.Picked) -> Bool:
  Co.Small.same(d, e, ss)

def Iface.same(i: Maybe<&2, Bd.Iface>, j: Maybe<&2, Bd.Iface>, small: Unit -> Bool) -> Bool:
  Co.Iface.same(i, j, small)

def Ifaces.trie(r: Co.Ifaces) -> Nm.Trie<Bd.Iface>:
  Co.Ifaces.trie(r)

def Ifaces.changed(r: Co.Ifaces) -> List<&2, List<&2, Word(8n)>>:
  Co.Ifaces.changed(r)

def Ifaces.if(same: Bool, +k: List<&2, Word(8n)>, i: Maybe<&2, Bd.Iface>, r: Co.Ifaces) -> Co.Ifaces:
  Co.Ifaces.if(same, k, i, r)

def Iface.of(d: Maybe<&2, Bk.Def>, fd: Bool, sg: Nm.Trie<Nv.Sig>, ds: Nm.Trie<Bk.Def>) -> Maybe<&2, Bd.Iface>:
  Co.Iface.of(d, fd, sg, ds)

def Ifaces.step(+k: List<&2, Word(8n)>, +i: Maybe<&2, Bd.Iface>, +d: Maybe<&2, Bk.Def>, +e: Maybe<&2, Bk.Def>, +ss: Co.Picked, same: Bool, +r: Co.Ifaces) -> Co.Ifaces:
  Co.Ifaces.step(k, i, d, e, ss, same, r)

def Ifaces.redo(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +same: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Co.Picked, r: Co.Ifaces) -> Co.Ifaces:
  Co.Ifaces.redo(js, es, ds, fd, same, sg, ss, r)

def Entries.drop(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<Ob.Obj>>) -> Nm.Trie<Co.Entry<Ob.Obj>>:
  Co.Entries.drop(Ob.Obj, js, es)

def Names.renewed(d: Maybe<&2, Bk.Def>, old: List<&2, List<&2, Word(8n)>>) -> Co.Picked:
  Co.Names.renewed(d, old)

def Entries.renew(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<Ob.Obj>>) -> Nm.Trie<Co.Entry<Ob.Obj>>:
  Co.Entries.renew(Ob.Obj, js, ds, es)

def Users.renew(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Co.Users.renew(Ob.Obj, js, ds, es, us)

def Prims.under(+px: List<&2, Word(8n)>, n: Nat, +t: Nm.Trie<Bk.Def>, cs: List<&2, List<&2, Word(8n)>>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Prims.under(px, n, t, cs, js)

def Prims.names(t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Co.Prims.names(t, k)

def Names.has(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Bool:
  Co.Names.has(ks, k)

def Lookers.get(ws: Nm.Trie<Co.Picked>, j: List<&2, Word(8n)>) -> Co.Picked:
  Co.Lookers.get(ws, j)

def Lookers.all(js: List<&2, List<&2, Word(8n)>>, +ws: Nm.Trie<Co.Picked>, s: Co.Picked) -> Co.Picked:
  Co.Lookers.all(js, ws, s)

def Lookers.if(same: Bool, +j: List<&2, Word(8n)>, k: List<&2, Word(8n)>, +ws: Nm.Trie<Co.Picked>) -> Nm.Trie<Co.Picked>:
  Co.Lookers.if(same, j, k, ws)

def Lookers.add(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Co.Picked>) -> Nm.Trie<Co.Picked>:
  Co.Lookers.add(js, k, ws)

def Lookers.adds(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, ws: Nm.Trie<Co.Picked>) -> Nm.Trie<Co.Picked>:
  Co.Lookers.adds(js, ds, ws)

def Defs.same(ds: List<&2, Bk.Def>, es: List<&2, Bk.Def>) -> Bool:
  Co.Defs.same(ds, es)

def Asks.if(is_it: Bool, ok: Bool, next: Unit -> Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  Co.Asks.if(is_it, ok, next)

def Asks.find(xs: List<&2, Co.Ask>, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> Maybe<&2, Bool>:
  Co.Asks.find(xs, js, ds)

def Ask.done(m: Maybe<&2, Bool>, k: U32, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> Co.Ask:
  Co.Ask.done(m, k, js, ds)

def Ask.of(k: U32, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, xs: List<&2, Co.Ask>) -> Co.Ask:
  Co.Ask.of(k, js, ds, xs)

def Asks.ok(xs: List<&2, Co.Ask>) -> Bool:
  Co.Asks.ok(xs)

def Asks.list(m: Maybe<&2, List<&2, Co.Ask>>) -> List<&2, Co.Ask>:
  Co.Asks.list(m)

def Names.first(js: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  Co.Names.first(js)

def Told.then(ok: Bool, +t: Nm.Trie<List<&2, Co.Ask>>, next: Nm.Trie<List<&2, Co.Ask>> -> Co.Told) -> Co.Told:
  Co.Told.then(ok, t, next)

def Links.renew(js: List<&2, List<&2, Word(8n)>>, +ts: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>) -> Nm.Trie<Fx.Link>:
  Co.Links.renew(js, ts, ls)

def Kept.links(ke: Co.Kept, js: List<&2, List<&2, Word(8n)>>, ts: Nm.Trie<Bk.Def>) -> Nm.Trie<Fx.Link>:
  Co.Kept.links(ke, js, ts)

def Kept.asks.if(same: Bool, t: Nm.Trie<List<&2, Co.Ask>>) -> Nm.Trie<List<&2, Co.Ask>>:
  Co.Kept.asks.if(same, t)

def Kept.asks(ke: Co.Kept, k: U32) -> Nm.Trie<List<&2, Co.Ask>>:
  Co.Kept.asks(ke, k)

def Answer.fd(a: Co.Answer) -> Bool:
  Co.Answer.fd(a)

def Answer.kept(a: Co.Answer) -> Co.Kept:
  Co.Answer.kept(a)

def Told.answer(x: Co.Told, w: Bool, k: U32, ls: Nm.Trie<Fx.Link>) -> Co.Answer:
  Co.Told.answer(x, w, k, ls)

def Kept.move(n: Nat, js: List<&2, List<&2, Word(8n)>>, ts: Nm.Trie<Bk.Def>, +ke: Co.Kept) -> Co.Answer:
  Co.Kept.move(n, js, ts, ke)

def Facts.move(same: Bool, js: List<&2, List<&2, Word(8n)>>, +ts: Nm.Trie<Bk.Def>, fd: Bool, ke: Co.Kept) -> Co.Answer:
  Co.Facts.move(same, js, ts, fd, ke)

def Picked.unless(no: Bool, k: List<&2, Word(8n)>, s: Co.Picked) -> Co.Picked:
  Co.Picked.unless(no, k, s)

def Picked.looks(ks: List<&2, List<&2, Word(8n)>>, +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, s: Co.Picked) -> Co.Picked:
  Co.Picked.looks(ks, cs, ds, s)

def Picked.calls(ks: List<&2, List<&2, Word(8n)>>, +cs: Co.Picked, +ds: Nm.Trie<Bk.Def>, s: Co.Picked) -> Co.Picked:
  Co.Picked.calls(ks, cs, ds, s)

def Out.hit(o: Maybe<&2, Wk.Out<Ob.Obj>>, cs: Co.Picked) -> Bool:
  Co.Out.hit(Ob.Obj, o, cs)

def Entry.hit(e: Maybe<&2, Co.Entry<Ob.Obj>>, +cs: Co.Picked) -> Bool:
  Co.Entry.hit(Ob.Obj, e, cs)

def Names.hit.if(hit: Bool, k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Names.hit.if(hit, k, ks)

def Names.hit(ks: List<&2, List<&2, Word(8n)>>, +cs: Co.Picked, +es: Nm.Trie<Co.Entry<Ob.Obj>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Names.hit(Ob.Obj, ks, cs, es)

def Names.dropped(wide: Bool, ks: List<&2, List<&2, Word(8n)>>, cs: List<&2, List<&2, Word(8n)>>, es: Nm.Trie<Co.Entry<Ob.Obj>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Names.dropped(Ob.Obj, wide, ks, cs, es)

def Types.same(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>) -> Bool:
  Co.Types.same(js, t, u)

def Trie.names(-V: Data, t: Nm.Trie<V>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Trie.names(V, t, js)

def Defs.edit(es: List<&2, Inc.DefDelta>, +ds: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  Co.Defs.edit(es, ds)

def Types.edit(es: List<&2, Inc.DefDelta>, +ts: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  Co.Types.edit(es, ts)

def Edits.names(es: List<&2, Inc.DefDelta>) -> List<&2, List<&2, Word(8n)>>:
  Co.Edits.names(es)

def Sig.of(d: Maybe<&2, Bk.Def>) -> Maybe<&2, Nv.Sig>:
  Co.Sig.of(d)

def Sigs.redo(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> Nm.Trie<Nv.Sig>:
  Co.Sigs.redo(js, ds, sg)

def Defs.names(ds: List<&2, Bk.Def>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Defs.names(ds, js)

def Homes.names(hs: List<&2, Nt.Home>, r: Co.Picked) -> Co.Picked:
  Co.Homes.names(hs, r)

def Fit.with(has: Bool, mine: Unit -> Bool, f: Co.Fit, next: Co.Fit -> Co.Fit) -> Co.Fit:
  Co.Fit.with(has, mine, f, next)

def Homes.fit(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +s: Co.Picked, f: Co.Fit) -> Co.Fit:
  Co.Homes.fit(hs, k, s, f)

def Home.name(h: Nt.Home) -> List<&2, Word(8n)>:
  Be.Home.name(h)

def Home.is_free(h: Nt.Home, ds: Nm.Trie<Bk.Def>) -> Bool:
  Be.Home.is_free(h, ds)

def Homes.if(add: Bool, h: Nt.Home, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  Be.Homes.if(add, h, r)

def Homes.list(hs: List<&2, Nt.Home>, r: Hm.Homes<Unit>) -> Hm.Homes<Unit>:
  Be.Homes.list(hs, r)

def Homes.minus(hs: List<&2, Nt.Home>, +s: Hm.Homes<Unit>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  Be.Homes.minus(hs, s, r)

def Names.homes(ks: List<&2, List<&2, Word(8n)>>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  Be.Names.homes(ks, r)

# WASM Engine (unboxed)
# ---------------------

type Engine is Data:
  Engine{
    rt: Ob.Obj,
    ds: Nm.Trie<Bk.Def>,
    kn: Bd.Known,
    es: Nm.Trie<Co.Entry<Ob.Obj>>,
    us: Nm.Trie<List<&2, List<&2, Word(8n)>>>,
    ws: Nm.Trie<Co.Picked>,
    nt: Co.Notes,
    la: Co.Last<Ob.Obj, Lk.Linked>,
    fs: Co.Facts}

def Engine.open(rt: Ob.Obj, n: Nat) -> Engine:
  Engine{rt, Nm.Trie.empty{}, Bd.Known{n, Nm.Trie.empty{}, Nm.Trie.empty{}, False{}}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Co.Notes{False{}, False{}, Nil{}, Nil{}}, Last.none(), Co.Facts{Nm.Trie.empty{}, Co.Kept.none()}}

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

def Engine.entries(st: Engine) -> Nm.Trie<Co.Entry<Ob.Obj>>:
  match st:
    case Engine{_, _, _, es, _, _, _, _, _}:
      es

def Engine.users(st: Engine) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match st:
    case Engine{_, _, _, _, us, _, _, _, _}:
      us

def Engine.lookers(st: Engine) -> Nm.Trie<Co.Picked>:
  match st:
    case Engine{_, _, _, _, _, ws, _, _, _}:
      ws

def Engine.notes(st: Engine) -> Co.Notes:
  match st:
    case Engine{_, _, _, _, _, _, nt, _, _}:
      nt

def Engine.last(st: Engine) -> Co.Last<Ob.Obj, Lk.Linked>:
  match st:
    case Engine{_, _, _, _, _, _, _, la, _}:
      la

def Engine.facts(st: Engine) -> Co.Facts:
  match st:
    case Engine{_, _, _, _, _, _, _, _, fs}:
      fs

def Engine.types(st: Engine) -> Nm.Trie<Bk.Def>:
  Co.Facts.types(Engine.facts(st))

def Engine.is_plain(st: Engine) -> Bool:
  Co.Notes.plain(Engine.notes(st))

def Engine.is_wide(st: Engine) -> Bool:
  Co.Notes.wide(Engine.notes(st))

def Engine.with(st: Engine, la: Co.Last<Ob.Obj, Lk.Linked>) -> Engine:
  match st:
    case Engine{rt, ds, kn, es, us, ws, nt, _, ts}:
      Engine{rt, ds, kn, es, us, ws, nt, la, ts}

def Engine.linked(st: Engine, pl: Bool) -> Engine:
  match st:
    case Engine{rt, ds, kn, es, us, ws, nt, la, ts}:
      Engine{rt, ds, kn, es, us, ws, Co.Notes.end(nt, pl), la, ts}

def Engine.again(+r: Co.Diff, +st: Engine) -> List<&2, List<&2, Word(8n)>>:
  Co.Again(r, Engine.defs(st), Engine.users(st), Engine.lookers(st))

def Engine.renew(+js: List<&2, List<&2, Word(8n)>>, +r: Co.Ifaces, +st: Engine, +ds: Nm.Trie<Bk.Def>, sg: Nm.Trie<Nv.Sig>, fs: Co.Facts, fd: Bool) -> Engine:
  +es = Engine.entries(st)
  +us = Engine.users(st)
  +cs = Co.Ifaces.changed(r)
  +ks = Co.Picked.names(Co.Users.all(cs, us, Co.Picked.empty()))
  Engine{Engine.runtime(st), ds, Bd.Known{Bd.Known.fuel(Engine.known(st)), sg, Co.Ifaces.trie(r), fd},
    Co.Entries.renew(Ob.Obj, js, ds, Co.Entries.drop(Ob.Obj, Co.Names.dropped(Ob.Obj, Engine.is_wide(st), ks, cs, es), es)),
    Co.Users.renew(Ob.Obj, js, ds, es, us),
    Co.Lookers.adds(js, ds, Engine.lookers(st)), Engine.notes(st), Co.Last.changed(Ob.Obj, Lk.Linked, ks, Co.Last.changed(Ob.Obj, Lk.Linked, js, Engine.last(st))), fs}

def Engine.redo(same: Bool, js: List<&2, List<&2, Word(8n)>>, +st: Engine, ds: Nm.Trie<Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  Co.Redo(same, js, Engine.defs(st), ds)

def Engine.move.of(+js: List<&2, List<&2, Word(8n)>>, ss: Co.Picked, +st: Engine, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, fs: Co.Facts, +fd: Bool) -> Engine:
  Engine.renew(js, Co.Ifaces.redo(js, Engine.defs(st), ds, fd, Nt.Bool.is_eq(fd, Bd.Known.found(Engine.known(st))), sg, ss, Co.Ifaces{Bd.Known.ifaces(Engine.known(st)), Nil{}}), st, ds, sg, fs, fd)

def Engine.move(+js: List<&2, List<&2, Word(8n)>>, +st: Engine, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ts: Nm.Trie<Bk.Def>) -> Engine:
  +r = Co.Diff.of(js, Engine.defs(st), Bd.Known.sigs(Engine.known(st)), ds, sg, Co.Diff{Co.Picked.empty(), Co.Picked.empty()})
  +a = Co.Facts.move(Co.Types.same(js, Engine.types(st), ts), js, ts, Bd.Known.found(Engine.known(st)), Co.Facts.kept(Engine.facts(st)))
  +fd = Co.Answer.fd(a)
  Engine.move.of(Engine.redo(Nt.Bool.is_eq(fd, Bd.Known.found(Engine.known(st))), Engine.again(r, st), st, ds), Co.Diff.sigs(r), st, ds, sg, Co.Facts{ts, Co.Answer.kept(a)}, fd)

def Engine.edit.of(+js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +st: Engine, ts: Nm.Trie<Bk.Def>) -> Engine:
  Engine.move(js, st, ds, Co.Sigs.redo(js, ds, Bd.Known.sigs(Engine.known(st))), ts)

def Engine.edit(+es: List<&2, Inc.DefDelta>, +st: Engine) -> Engine:
  Engine.edit.of(Co.Edits.names(es), Co.Defs.edit(es, Engine.defs(st)), st, Co.Types.edit(es, Engine.types(st)))

def Engine.load(+ds: List<&2, Bk.Def>, +st: Engine) -> Engine:
  Engine.move(Co.Defs.names(ds, Co.Trie.names(Bk.Def, Engine.defs(st), Nil{})), st, Bd.Defs.of(ds), Nv.Sigs.of(ds), Fx.Defs.of(ds))

# WASM object hooks & reachability (instantiating ./core.bend via ~)
# ------------------------------------------------------------------

def Engine.keep.of(+new: Co.Picked, wide: Bool, o: Wk.Out<Ob.Obj>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Engine:
  +e = Nm.Trie.get(Co.Entry<Ob.Obj>, k, Engine.entries(st))
  Engine{Engine.runtime(st), Engine.defs(st), Engine.known(st),
    Nm.Trie.set(Co.Entry<Ob.Obj>, k, Some{Co.Entry.with(Ob.Obj, Maybe.default(&2, Co.Entry<Ob.Obj>, e, Co.Entry.empty(Ob.Obj, Nil{})), s, o, Co.Picked.names(new))}, Engine.entries(st)),
    Co.Users.move(Co.Picked.of(Co.Entry.names(Ob.Obj, e)), new, k, Engine.users(st)),
    Engine.lookers(st), Co.Notes.made(Engine.notes(st), wide, Nt.Home.def{s, k}), Engine.last(st), Engine.facts(st)}

def Engine.keep.if(f: Co.Fit, new: Co.Picked, hs: List<&2, Nt.Home>, o: Wk.Out<Ob.Obj>, s: Nt.Side, +k: List<&2, Word(8n)>, st: Engine) -> Engine:
  match f:
    case Co.Fit.all{}:
      Engine.keep.of(new, False{}, o, s, k, st)
    case Co.Fit.own{}:
      Engine.keep.of(Co.Picked.add(k, new), False{}, o, s, k, st)
    case Co.Fit.no{}:
      Engine.keep.of(Co.Homes.names(hs, new), True{}, o, s, k, st)

def Engine.keep(+o: Wk.Out<Ob.Obj>, s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Engine:
  +new = Co.Picked.adds(Wk.Out.names(Ob.Obj, o), Co.Picked.of(Co.Entry.used(Ob.Obj, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Engine.entries(st)))))
  +hs = Ob.Obj.homes(Wk.Out.obj(Ob.Obj, o), Nil{})
  Engine.keep.if(Co.Homes.fit(hs, k, new, Co.Fit.all{}), new, hs, o, s, k, st)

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

def Engine.made(+st: Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Wk.Got<Engine, Ob.Obj>:
  Engine.look(Co.Entry.out(Ob.Obj, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Engine.entries(st)), s), s, k, st)

def Engine.get(st: Engine, h: Nt.Home) -> Wk.Got<Engine, Ob.Obj>:
  match h:
    case Nt.Home.def{s, k}:
      Engine.made(st, s, k)
    case Nt.Home.rt{}:
      Wk.Got{None{}, st}

def Engine.object(h: Nt.Home, st: Engine) -> Maybe<&2, Ob.Obj>:
  match h:
    case Nt.Home.def{s, k}:
      Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, o => Wk.Out.obj(Ob.Obj, o), Co.Entry.out(Ob.Obj, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Engine.entries(st)), s))
    case Nt.Home.rt{}:
      None{}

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
  Be.Parent.is_eq.by(~Home.is_eq, p, q)

def Seen.is_for(m: Maybe<&2, Wk.Seen<Ob.Obj>>, p: Maybe<&2, Nt.Home>) -> Bool:
  Co.Seen.is_for(~Ob.Obj, ~Home.is_eq, m, p)

def Homes.below(ls: List<&2, Nt.Home>, +p: Maybe<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  Co.Homes.below(~Ob.Obj, ~Home.is_eq, ls, p, hs, r)

def Homes.others(hs: List<&2, Nt.Home>, +o: Ob.Obj, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  Co.Homes.others(~Ob.Obj, ~Obj.names, hs, o, r)

def Loss.got(g: Wk.Got<Engine, Ob.Obj>, +h: Nt.Home, o: Ob.Obj, k: Nat, p: Maybe<&2, Nt.Home>, js: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, n: Nat, ts: List<&2, Nt.Home>, ls: List<&2, Nt.Home>) -> Co.Loss<Engine, Ob.Obj>:
  Co.Loss.got(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Home.is_eq, g, h, o, k, p, js, hs, n, ts, ls)

def Loss.again(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, r: Co.Loss<Engine, Ob.Obj>) -> Co.Loss<Engine, Ob.Obj>:
  Co.Loss.again(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Home.is_eq, ~Engine.get, m, h, r)

def Loss.homes(r: Co.Loss<Engine, Ob.Obj>) -> Hm.Homes<Wk.Seen<Ob.Obj>>:
  Co.Loss.homes(Engine, Ob.Obj, r)

def Loss.home(+h: Nt.Home, +r: Co.Loss<Engine, Ob.Obj>) -> Co.Loss<Engine, Ob.Obj>:
  Co.Loss.home(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Home.is_eq, ~Engine.get, h, r)

def Loss.all(ks: List<&2, List<&2, Word(8n)>>, r: Co.Loss<Engine, Ob.Obj>) -> Co.Loss<Engine, Ob.Obj>:
  Co.Loss.all(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Home.is_eq, ~Engine.get, ks, r)

def Doubt.add(new: Bool, +h: Nt.Home, m: Maybe<&2, Wk.Seen<Ob.Obj>>, ls: List<&2, Nt.Home>, qs: Hm.Homes<Unit>, ds: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>) -> Co.Doubt:
  Co.Doubt.add(~Ob.Obj, ~Bui.Obj.homes, ~Home.is_eq, new, h, m, ls, qs, ds, hs)

def Doubt.go(n: Nat, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, d: Co.Doubt) -> Co.Doubt:
  Co.Doubt.go(~Ob.Obj, ~Bui.Obj.homes, ~Home.is_eq, n, hs, d)

def Seen.names(m: Maybe<&2, Wk.Seen<Ob.Obj>>, h: Nt.Home) -> Bool:
  Co.Seen.names(~Ob.Obj, ~Obj.names, m, h)

def Hold.go(n: Nat, r: Co.Hold<Ob.Obj>) -> Co.Hold<Ob.Obj>:
  Co.Hold.go(~Ob.Obj, ~Bui.Obj.homes, n, r)

def Hold.all(ds: List<&2, Nt.Home>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +r: Co.Hold<Ob.Obj>) -> Co.Hold<Ob.Obj>:
  Co.Hold.all(~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ds, us, r)

def Homes.gone.if(gone: Bool, +h: Nt.Home, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, ts: List<&2, Nt.Home>, next: Hm.Homes<Wk.Seen<Ob.Obj>> -> List<&2, Nt.Home> -> Wk.Walk<Engine, Ob.Obj>) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Homes.gone.if(Engine, Ob.Obj, gone, h, hs, ts, next)

def Homes.gone(ds: List<&2, Nt.Home>, +qs: Hm.Homes<Unit>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, ts: List<&2, Nt.Home>, st: Engine) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Homes.gone(Engine, Ob.Obj, ds, qs, hs, k, ts, st)

def Reach.held(r: Co.Hold<Ob.Obj>, ds: List<&2, Nt.Home>, st: Engine) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Reach.held(Engine, Ob.Obj, r, ds, st)

def Reach.doubt(d: Co.Doubt, ss: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, ts: List<&2, Nt.Home>, +st: Engine) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Reach.doubt(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Engine.users, d, ss, hs, k, ts, st)

def Reach.lose(r: Wk.Walk<Engine, Ob.Obj>, ls: List<&2, Nt.Home>, ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Reach.lose(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Home.is_eq, ~Engine.users, r, ls, ss)

def Loss.reach(f: U32, r: Co.Loss<Engine, Ob.Obj>, ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Loss.reach(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Home.is_eq, ~Engine.get, ~Engine.users, f, r, ss)

def Reach.next(f: U32, la: Co.Last<Ob.Obj, Lk.Linked>, +st: Engine, +ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Reach.next(~Engine, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, ~Obj.names, ~Home.is_eq, ~Engine.get, ~Engine.users, f, la, st, ss)

def Engine.reach(+st: Engine, ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  Reach.next(4294967295, Engine.last(st), st, ss)

def Seen.with(m: Maybe<&2, Wk.Seen<Ob.Obj>>, o: Maybe<&2, Ob.Obj>) -> Maybe<&2, Wk.Seen<Ob.Obj>>:
  Co.Seen.with(Ob.Obj, m, o)

def Homes.renew(ts: List<&2, Nt.Home>, +ns: Hm.Homes<Wk.Seen<Ob.Obj>>, +st: Engine, hs: Hm.Homes<Wk.Seen<Ob.Obj>>) -> Hm.Homes<Wk.Seen<Ob.Obj>>:
  Co.Homes.renew(~Engine, ~Ob.Obj, ~Engine.object, ts, ns, st, hs)

def Homes.are_in(hs: List<&2, Nt.Home>, +h: Nt.Home) -> Bool:
  Be.Homes.are_in.by(~Home.is_eq, hs, h)

def Homes.are_there(ls: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ds: Nm.Trie<Bk.Def>) -> Bool:
  Co.Homes.are_there(Ob.Obj, ls, hs, ds)

def Seen.is_over(m: Maybe<&2, Wk.Seen<Ob.Obj>>, h: Nt.Home, k: Nat) -> Bool:
  Co.Seen.is_over(~Ob.Obj, ~Obj.names, m, h, k)

def Seen.is_held(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, ss: List<&2, Nt.Home>) -> Bool:
  Co.Seen.is_held(~Ob.Obj, ~Obj.names, ~Home.is_eq, m, h, hs, ss)

def Homes.are_held(ls: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>) -> Bool:
  Co.Homes.are_held(~Ob.Obj, ~Obj.names, ~Home.is_eq, ls, hs, ss)

def Homes.are_apart(ls: List<&2, Nt.Home>, +h: Nt.Home, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>) -> Bool:
  Co.Homes.are_apart(~Ob.Obj, ~Obj.names, ls, h, hs)

def Home.is_missed(free: Bool, ks: List<&2, List<&2, Word(8n)>>, +h: Nt.Home, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, ss: List<&2, Nt.Home>) -> Bool:
  Co.Home.is_missed(~Ob.Obj, ~Obj.names, ~Home.is_eq, free, ks, h, hs, ss)

def Seen.is_fine(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +st: Engine) -> Bool:
  Co.Seen.is_fine(~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Home.is_eq, m, h, hs, ss, Engine.defs(st), Engine.users(st))

def Seen.homes(m: Maybe<&2, Wk.Seen<Ob.Obj>>) -> List<&2, Nt.Home>:
  Co.Seen.homes(~Ob.Obj, ~Bui.Obj.homes, m)

def Homes.are_fine(ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +was: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +st: Engine) -> Bool:
  Co.Homes.are_fine(~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Home.is_eq, ts, hs, was, ss, Engine.defs(st), Engine.users(st))

def Homes.are_program(ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, was: Hm.Homes<Wk.Seen<Ob.Obj>>, rs: List<&2, Nt.Home>, +ss: List<&2, Nt.Home>, +st: Engine) -> Bool:
  Co.Homes.are_program(~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Home.is_eq, ts, hs, was, rs, ss, Engine.defs(st), Engine.users(st))

def Edits.if(changed: Bool, h: Nt.Home, o: Maybe<&2, Ob.Obj>, p: Maybe<&2, Ob.Obj>, r: List<&2, Lk.Edit>) -> List<&2, Lk.Edit>:
  Be.Edits.if(~Ob.Obj, ~Lk.Edit, ~(j => x => y => Lk.Edit{j, x, y}), changed, h, o, p, r)

def Edits.of(hs: List<&2, Nt.Home>, +old: Hm.Homes<Wk.Seen<Ob.Obj>>, +new: Hm.Homes<Wk.Seen<Ob.Obj>>, +ch: Co.Picked, r: List<&2, Lk.Edit>) -> List<&2, Lk.Edit>:
  Be.Edits.of(~Ob.Obj, ~Lk.Edit, ~Co.Picked, ~(j => x => y => Lk.Edit{j, x, y}), ~Co.Picked.has, hs, old, new, ch, r)

# WASM linker moves & compiles
# ----------------------------

type Moves is Data:
  Moves{ks: Co.Picked, hs: List<&2, Nt.Home>}

def Moves.add(hidden: Bool, +h: Nt.Home, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, m: Moves) -> Moves:
  match hidden m:
    case True{} Moves{ks, hs}:
      Moves{ks, Con{h, hs}}
    case False{} Moves{ks, hs}:
      Moves{Co.Picked.adds(Co.Home.users(h, us), ks), Con{h, hs}}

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

def Edits.odd(es: List<&2, Lk.Edit>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match es:
    case Nil{}:
      r
    case Con{Lk.Edit{+h, _, Some{o}}, rest}:
      Edits.odd(rest, Home.odd.if(Lk.Home.keeps(h, o), h, r))
    case Con{Lk.Edit{_, _, None{}}, rest}:
      Edits.odd(rest, r)

def Edits.homes(es: List<&2, Lk.Edit>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match es:
    case Nil{}:
      r
    case Con{Lk.Edit{h, _, _}, rest}:
      Edits.homes(rest, Con{h, r})

def Moves.homes(m: Moves, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match m:
    case Moves{ks, hs}:
      Lk.Homes.once(Be.Names.homes(Co.Picked.names(ks), List.append(&2, Nt.Home, hs, r)), Hm.Homes.none(Unit))

def Step.homes.if(new: Bool, same: Bool, l: Lk.Linked, +es: List<&2, Lk.Edit>, ps: List<&2, Lk.Put>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, os: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match new same:
    case True{} _:
      Edits.homes(es, Nil{})
    case False{} False{}:
      Lk.Homes.all(Lk.Linked.members(l))
    case False{} True{}:
      Moves.homes(Puts.moves(ps, us, Funcs.moves(Lk.Edits.cuts(es), us, Moves{Picked.empty(), Nil{}})), Edits.homes(es, os))

def Step.homes(s: Lk.Step, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, os: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match s:
    case Lk.Step{+o, +l, es, ps, _}:
      Step.homes.if(Nat.is_eq(Lk.Linked.count(o), 0n), Sm.Names.same(Lb.Labels.others(Lk.Linked.labels(o)), Lb.Labels.others(Lk.Linked.labels(l))), l, es, ps, us, os)

type Compiled is Data:
  Compiled{ps: List<&2, Lk.Patch>, st: Engine, ok: Bool}

def Compiled.of(+s: Lk.Step, +os: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, ss: List<&2, Nt.Home>, +st: Engine) -> Compiled:
  +l = Lk.Step.linked(s)
  Compiled{Lk.Step.patches(s, Step.homes(s, Engine.users(st), os)), Engine.with(st, Co.Last{l, hs, k, ss, os, Picked.empty()}), Lk.Linked.fits(l)}

def Compiled.walked(w: Wk.Walk<Engine, Ob.Obj>, rt: Ob.Obj, ss: List<&2, Nt.Home>) -> Compiled:
  match w:
    case Wk.Walk{_, +hs, k, ts, st}:
      +es = Bui.Edits.new(ts, hs, Nil{})
      Compiled.of(Lk.Linked.step(Lk.Linked.empty(), rt, es), Edits.odd(es, Nil{}), hs, k, ss, st)

def Compiled.fresh(+st: Engine, rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Compiled:
  Compiled.walked(Wk.Program.walk(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Engine.get, Engine.defs(st), ss, st), rt, ss)

def Compiled.changed(+ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, +st: Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, rt: Ob.Obj, ss: List<&2, Nt.Home>) -> Compiled:
  +es = Edits.of(ts, Last.homes(la), hs, Last.changes(la), Nil{})
  Compiled.of(Lk.Linked.step(Last.linked(la), rt, es), Edits.odd(es, Last.odd(la)), hs, k, ss, st)

def Compiled.if(fine: Bool, ts: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, st: Engine, la: Co.Last<Ob.Obj, Lk.Linked>, rt: Ob.Obj, ss: List<&2, Nt.Home>) -> Compiled:
  match fine:
    case True{}:
      Compiled.changed(ts, hs, k, st, la, rt, ss)
    case False{}:
      Compiled.fresh(st, rt, ss)

def Compiled.renewed(+ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, +st: Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Compiled:
  Compiled.if(Homes.are_program(ts, hs, Last.homes(la), Last.start(la), ss, st), ts, hs, k, st, la, rt, ss)

def Compiled.reach(r: Wk.Walk<Engine, Ob.Obj>, +la: Co.Last<Ob.Obj, Lk.Linked>, rt: Ob.Obj, ss: List<&2, Nt.Home>) -> Compiled:
  match r:
    case Wk.Walk{_, ns, k, ts, +st}:
      +us = Lk.Homes.once(Names.homes(Picked.names(Last.changes(la)), ts), Hm.Homes.none(Unit))
      Compiled.renewed(us, Homes.renew(us, ns, st, Last.homes(la)), k, st, la, rt, ss)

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

def Step.whole(+s: Lk.Step) -> List<&2, Lk.Patch>:
  match s:
    case Lk.Step{o, l, +es, ps, cs}:
      Lk.Step.patches(Lk.Step{o, l, es, ps, cs}, Edits.homes(es, Nil{}))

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

def Engine.compile(st: Engine) -> Compiled:
  Compiled.end(Engine.try(st))

def Engine.log.of(plain: Bool, s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  match plain:
    case False{}:
      Maybe.map(&2, Wk.Out<Ob.Obj>, Maybe<&2, List<&2, Dr.Choice>>, o => Wk.Out.log(Ob.Obj, o), Co.Entry.out(Ob.Obj, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Engine.entries(st)), s))
    case True{}:
      Maybe.map(&2, Bk.Def, Maybe<&2, List<&2, Dr.Choice>>, d => None{}, Nm.Trie.get(Bk.Def, k, Engine.defs(st)))

def Engine.log(+st: Engine, s: Nt.Side, k: List<&2, Word(8n)>) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  Engine.log.of(Engine.is_plain(st), s, k, st)

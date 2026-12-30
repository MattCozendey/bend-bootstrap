# WASM incremental compiler engine
# ================================
#
# Instantiates the target-agnostic incremental engine (./core.bend) and shared backend
# utilities (Targets/shared/backend.bend) for WASM at compile time (~).
# What is WASM's own is its linker: which homes to send again after a step moved functions.

import Base
import ../../Targets/Wasm/tuning.bend as Tune
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Book/Same/impl.bend as Sm
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Naive/impl.bend as Nv
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Drive/impl.bend as Dr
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

def Entry.names(e: Maybe<&2, Co.Entry<Ob.Obj>>) -> List<&2, List<&2, Word(8n)>>:
  Co.Entry.names(Ob.Obj, e)

def Entry.out(e: Maybe<&2, Co.Entry<Ob.Obj>>, s: Nt.Side) -> Maybe<&2, Wk.Out<Ob.Obj>>:
  Co.Entry.out(Ob.Obj, e, s)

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

def Entries.drop(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<Ob.Obj>>) -> Nm.Trie<Co.Entry<Ob.Obj>>:
  Co.Entries.drop(Ob.Obj, js, es)

def Prims.names(t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Co.Prims.names(t, k)

def Out.hit(o: Maybe<&2, Wk.Out<Ob.Obj>>, cs: Co.Picked) -> Bool:
  Co.Out.hit(Ob.Obj, o, cs)

def Entry.hit(e: Maybe<&2, Co.Entry<Ob.Obj>>, +cs: Co.Picked) -> Bool:
  Co.Entry.hit(Ob.Obj, e, cs)

def Defs.edit(es: List<&2, Inc.DefDelta>, +ds: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  Co.Defs.edit(es, ds)

# The engine
# ----------

def Engine() -> Data:
  Co.Engine<Ob.Obj, Ob.Obj, Lk.Linked>

def Engine.open(rt: Ob.Obj, n: Nat) -> Engine:
  Co.Engine.open(Ob.Obj, Ob.Obj, Lk.Linked, rt, Lk.Linked.empty(), n)

def Engine.runtime(st: Engine) -> Ob.Obj:
  Co.Engine.runtime(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.defs(st: Engine) -> Nm.Trie<Bk.Def>:
  Co.Engine.defs(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.known(st: Engine) -> Bd.Known:
  Co.Engine.known(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.entries(st: Engine) -> Nm.Trie<Co.Entry<Ob.Obj>>:
  Co.Engine.entries(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.users(st: Engine) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Co.Engine.users(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.lookers(st: Engine) -> Nm.Trie<Co.Picked>:
  Co.Engine.lookers(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.notes(st: Engine) -> Co.Notes:
  Co.Engine.notes(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.last(st: Engine) -> Co.Last<Ob.Obj, Lk.Linked>:
  Co.Engine.last(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.facts(st: Engine) -> Co.Facts:
  Co.Engine.facts(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.types(st: Engine) -> Nm.Trie<Bk.Def>:
  Co.Engine.types(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.is_plain(st: Engine) -> Bool:
  Co.Engine.is_plain(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.is_wide(st: Engine) -> Bool:
  Co.Engine.is_wide(Ob.Obj, Ob.Obj, Lk.Linked, st)

def Engine.with(st: Engine, la: Co.Last<Ob.Obj, Lk.Linked>) -> Engine:
  Co.Engine.with(Ob.Obj, Ob.Obj, Lk.Linked, st, la)

def Engine.linked(st: Engine, pl: Bool) -> Engine:
  Co.Engine.linked(Ob.Obj, Ob.Obj, Lk.Linked, st, pl)

def Engine.object(h: Nt.Home, st: Engine) -> Maybe<&2, Ob.Obj>:
  Co.Engine.object(Ob.Obj, Ob.Obj, Lk.Linked, h, st)

def Engine.renew(+js: List<&2, List<&2, Word(8n)>>, +r: Co.Ifaces, +st: Engine, +ds: Nm.Trie<Bk.Def>, sg: Nm.Trie<Nv.Sig>, fs: Co.Facts, fd: Bool) -> Engine:
  Co.Engine.renew(Ob.Obj, Ob.Obj, Lk.Linked, js, r, st, ds, sg, fs, fd)

def Engine.move.of(+js: List<&2, List<&2, Word(8n)>>, ss: Co.Picked, +st: Engine, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, fs: Co.Facts, +fd: Bool) -> Engine:
  Co.Engine.move.of(~Tune.limits(), Ob.Obj, Ob.Obj, Lk.Linked, js, ss, st, ds, sg, fs, fd)

def Engine.move(+js: List<&2, List<&2, Word(8n)>>, +st: Engine, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ts: Nm.Trie<Bk.Def>) -> Engine:
  Co.Engine.move(~Tune.limits(), Ob.Obj, Ob.Obj, Lk.Linked, js, st, ds, sg, ts)

def Engine.edit(+es: List<&2, Inc.DefDelta>, +st: Engine) -> Engine:
  Co.Engine.edit(~Tune.limits(), Ob.Obj, Ob.Obj, Lk.Linked, es, st)

def Engine.load(+ds: List<&2, Bk.Def>, +st: Engine) -> Engine:
  Co.Engine.load(~Tune.limits(), Ob.Obj, Ob.Obj, Lk.Linked, ds, st)

def Engine.keep.of(+new: Co.Picked, wide: Bool, o: Wk.Out<Ob.Obj>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Engine:
  Co.Engine.keep.of(Ob.Obj, Ob.Obj, Lk.Linked, new, wide, o, s, k, st)

def Engine.keep.if(f: Co.Fit, new: Co.Picked, hs: List<&2, Nt.Home>, o: Wk.Out<Ob.Obj>, s: Nt.Side, +k: List<&2, Word(8n)>, st: Engine) -> Engine:
  Co.Engine.keep.if(Ob.Obj, Ob.Obj, Lk.Linked, f, new, hs, o, s, k, st)

def Engine.keep(+o: Wk.Out<Ob.Obj>, s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Engine:
  Co.Engine.keep(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, o, s, k, st)

def Engine.make(o: Maybe<&2, Wk.Out<Ob.Obj>>, s: Nt.Side, k: List<&2, Word(8n)>, st: Engine) -> Wk.Got<Engine, Ob.Obj>:
  Co.Engine.make(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, o, s, k, st)

def Engine.look(o: Maybe<&2, Wk.Out<Ob.Obj>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Engine) -> Wk.Got<Engine, Ob.Obj>:
  Co.Engine.look(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, o, s, k, st)

def Engine.made(+st: Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Wk.Got<Engine, Ob.Obj>:
  Co.Engine.made(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, st, s, k)

def Engine.get(st: Engine, h: Nt.Home) -> Wk.Got<Engine, Ob.Obj>:
  Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, st, h)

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

def Homes.below(ls: List<&2, Nt.Home>, +p: Maybe<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  Co.Homes.below(~Ob.Obj, ~Nt.Home.is_eq, ls, p, hs, r)

def Loss.got(g: Wk.Got<Engine, Ob.Obj>, +h: Nt.Home, o: Ob.Obj, k: Nat, p: Maybe<&2, Nt.Home>, js: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, n: Nat, ts: List<&2, Nt.Home>, ls: List<&2, Nt.Home>) -> Co.Loss<Engine, Ob.Obj>:
  Co.Loss.got(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Nt.Home.is_eq, g, h, o, k, p, js, hs, n, ts, ls)

def Loss.again(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, r: Co.Loss<Engine, Ob.Obj>) -> Co.Loss<Engine, Ob.Obj>:
  Co.Loss.again(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Nt.Home.is_eq, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), m, h, r)

def Loss.home(+h: Nt.Home, +r: Co.Loss<Engine, Ob.Obj>) -> Co.Loss<Engine, Ob.Obj>:
  Co.Loss.home(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Nt.Home.is_eq, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), h, r)

def Loss.all(ks: List<&2, List<&2, Word(8n)>>, r: Co.Loss<Engine, Ob.Obj>) -> Co.Loss<Engine, Ob.Obj>:
  Co.Loss.all(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Nt.Home.is_eq, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), ks, r)

def Doubt.go(n: Nat, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, d: Co.Doubt) -> Co.Doubt:
  Co.Doubt.go(~Ob.Obj, ~Bui.Obj.homes, ~Nt.Home.is_eq, n, hs, d)

def Seen.names(m: Maybe<&2, Wk.Seen<Ob.Obj>>, h: Nt.Home) -> Bool:
  Co.Seen.names(~Ob.Obj, ~Obj.names, m, h)

def Hold.go(n: Nat, r: Co.Hold<Ob.Obj>) -> Co.Hold<Ob.Obj>:
  Co.Hold.go(~Ob.Obj, ~Bui.Obj.homes, n, r)

def Hold.all(ds: List<&2, Nt.Home>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +r: Co.Hold<Ob.Obj>) -> Co.Hold<Ob.Obj>:
  Co.Hold.all(~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ds, us, r)

def Reach.doubt(d: Co.Doubt, ss: List<&2, Nt.Home>, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, k: Nat, ts: List<&2, Nt.Home>, +st: Engine) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Reach.doubt(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~(s => Co.Engine.users(Ob.Obj, Ob.Obj, Lk.Linked, s)), d, ss, hs, k, ts, st)

def Reach.lose(r: Wk.Walk<Engine, Ob.Obj>, ls: List<&2, Nt.Home>, ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Reach.lose(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Nt.Home.is_eq, ~(s => Co.Engine.users(Ob.Obj, Ob.Obj, Lk.Linked, s)), r, ls, ss)

def Loss.reach(f: U32, r: Co.Loss<Engine, Ob.Obj>, ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Loss.reach(~Engine, ~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Nt.Home.is_eq, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), ~(s => Co.Engine.users(Ob.Obj, Ob.Obj, Lk.Linked, s)), f, r, ss)

def Reach.next(f: U32, la: Co.Last<Ob.Obj, Lk.Linked>, +st: Engine, +ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Reach.next(~Engine, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, ~Obj.names, ~Nt.Home.is_eq, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), ~(s => Co.Engine.users(Ob.Obj, Ob.Obj, Lk.Linked, s)), f, la, st, ss)

def Engine.reach(+st: Engine, ss: List<&2, Nt.Home>) -> Wk.Walk<Engine, Ob.Obj>:
  Co.Engine.reach(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Obj.names, st, ss)

def Homes.renew(ts: List<&2, Nt.Home>, +ns: Hm.Homes<Wk.Seen<Ob.Obj>>, +st: Engine, hs: Hm.Homes<Wk.Seen<Ob.Obj>>) -> Hm.Homes<Wk.Seen<Ob.Obj>>:
  Co.Homes.renew(~Engine, ~Ob.Obj, ~(h => s => Co.Engine.object(Ob.Obj, Ob.Obj, Lk.Linked, h, s)), ts, ns, st, hs)

def Homes.are_in(hs: List<&2, Nt.Home>, +h: Nt.Home) -> Bool:
  Be.Homes.are_in.by(~Nt.Home.is_eq, hs, h)

def Homes.are_there(ls: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ds: Nm.Trie<Bk.Def>) -> Bool:
  Co.Homes.are_there(Ob.Obj, ls, hs, ds)

def Seen.is_over(m: Maybe<&2, Wk.Seen<Ob.Obj>>, h: Nt.Home, k: Nat) -> Bool:
  Co.Seen.is_over(~Ob.Obj, ~Obj.names, m, h, k)

def Seen.is_held(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, ss: List<&2, Nt.Home>) -> Bool:
  Co.Seen.is_held(~Ob.Obj, ~Obj.names, ~Nt.Home.is_eq, m, h, hs, ss)

def Homes.are_held(ls: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>) -> Bool:
  Co.Homes.are_held(~Ob.Obj, ~Obj.names, ~Nt.Home.is_eq, ls, hs, ss)

def Homes.are_apart(ls: List<&2, Nt.Home>, +h: Nt.Home, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>) -> Bool:
  Co.Homes.are_apart(~Ob.Obj, ~Obj.names, ls, h, hs)

def Home.is_missed(free: Bool, ks: List<&2, List<&2, Word(8n)>>, +h: Nt.Home, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, ss: List<&2, Nt.Home>) -> Bool:
  Co.Home.is_missed(~Ob.Obj, ~Obj.names, ~Nt.Home.is_eq, free, ks, h, hs, ss)

def Seen.is_fine(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +st: Engine) -> Bool:
  Co.Seen.is_fine(~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Nt.Home.is_eq, m, h, hs, ss, Engine.defs(st), Engine.users(st))

def Seen.homes(m: Maybe<&2, Wk.Seen<Ob.Obj>>) -> List<&2, Nt.Home>:
  Co.Seen.homes(~Ob.Obj, ~Bui.Obj.homes, m)

def Homes.are_fine(ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +was: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +st: Engine) -> Bool:
  Co.Homes.are_fine(~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Nt.Home.is_eq, ts, hs, was, ss, Engine.defs(st), Engine.users(st))

def Homes.are_program(ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, was: Hm.Homes<Wk.Seen<Ob.Obj>>, rs: List<&2, Nt.Home>, +ss: List<&2, Nt.Home>, +st: Engine) -> Bool:
  Co.Homes.are_program(~Ob.Obj, ~Bui.Obj.homes, ~Obj.names, ~Nt.Home.is_eq, ts, hs, was, rs, ss, Engine.defs(st), Engine.users(st))

def Edit.of(h: Nt.Home, o: Maybe<&2, Ob.Obj>, p: Maybe<&2, Ob.Obj>) -> Lk.Edit:
  Lk.Edit{h, o, p}

def Edits.if(changed: Bool, h: Nt.Home, o: Maybe<&2, Ob.Obj>, p: Maybe<&2, Ob.Obj>, r: List<&2, Lk.Edit>) -> List<&2, Lk.Edit>:
  Be.Edits.if(~Ob.Obj, ~Lk.Edit, ~(h => o => p => Lk.Edit{h, o, p}), changed, h, o, p, r)

def Edits.of(hs: List<&2, Nt.Home>, +old: Hm.Homes<Wk.Seen<Ob.Obj>>, +new: Hm.Homes<Wk.Seen<Ob.Obj>>, +ch: Co.Picked, r: List<&2, Lk.Edit>) -> List<&2, Lk.Edit>:
  Be.Edits.of(~Ob.Obj, ~Lk.Edit, ~Co.Picked, ~(h => o => p => Lk.Edit{h, o, p}), ~Co.Picked.has, hs, old, new, ch, r)

# What the linker moved
# ---------------------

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
      Hm.Homes.once(Be.Names.homes(Co.Picked.names(ks), List.append(&2, Nt.Home, hs, r)), Hm.Homes.none(Unit))

def Step.homes.if(new: Bool, same: Bool, l: Lk.Linked, +es: List<&2, Lk.Edit>, ps: List<&2, Lk.Put>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, os: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match new same:
    case True{} _:
      Edits.homes(es, Nil{})
    case False{} False{}:
      Lk.Homes.all(Lk.Linked.members(l))
    case False{} True{}:
      Moves.homes(Puts.moves(ps, us, Funcs.moves(Lk.Edits.cuts(es), us, Moves{Co.Picked.empty(), Nil{}})), Edits.homes(es, os))

def Step.homes(s: Lk.Step, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, os: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match s:
    case Lk.Step{+o, +l, es, ps, _}:
      Step.homes.if(Nat.is_eq(Lk.Linked.count(o), 0n), Sm.Names.same(Lb.Labels.others(Lk.Linked.labels(o)), Lb.Labels.others(Lk.Linked.labels(l))), l, es, ps, us, os)

# The linker, as the engine asks for it
# ---------------------------------------

def Link.none(rt: Ob.Obj) -> Lk.Linked:
  Lk.Linked.empty()

def Link.out(+s: Lk.Step, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +os: List<&2, Nt.Home>) -> Be.LinkOut<Lk.Linked, Lk.Patch>:
  +l = Lk.Step.linked(s)
  Be.LinkOut{Lk.Step.patches(s, Step.homes(s, us, os)), l, os, Lk.Linked.fits(l)}

def Link.of(l: Lk.Linked, rt: Ob.Obj, +es: List<&2, Lk.Edit>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, os: List<&2, Nt.Home>) -> Be.LinkOut<Lk.Linked, Lk.Patch>:
  Link.out(Lk.Linked.step(l, rt, es), us, Edits.odd(es, os))

# the engine takes a step by its name, so it cannot have a + of its own
def Link.step(l: Lk.Linked, rt: Ob.Obj, es: List<&2, Lk.Edit>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, os: List<&2, Nt.Home>) -> Be.LinkOut<Lk.Linked, Lk.Patch>:
  Link.of(l, rt, es, us, os)

def Step.whole(+s: Lk.Step) -> List<&2, Lk.Patch>:
  match s:
    case Lk.Step{o, l, +es, ps, cs}:
      Lk.Step.patches(Lk.Step{o, l, es, ps, cs}, Edits.homes(es, Nil{}))

def Plain.if(fits: Bool, s: Lk.Step, rt: Ob.Obj) -> List<&2, Lk.Patch>:
  match fits:
    case True{}:
      Step.whole(s)
    case False{}:
      Step.whole(Bui.Status.step(rt, Nt.Status.memory()))

# the patches of the program s; or, when it is too large, of the one that says so
def Plain.of(+s: Lk.Step, rt: Ob.Obj) -> List<&2, Lk.Patch>:
  Plain.if(Lk.Linked.fits(Lk.Step.linked(s)), s, rt)

def Plain.by(+rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, kn: Bd.Known) -> List<&2, Lk.Patch>:
  Plain.of(Bui.Book.step(rt, ds, Bd.Known.plain(kn)), rt)

def Plain.patches(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, kn: Bd.Known) -> List<&2, Lk.Patch>:
  Plain.by(rt, ds, kn)

# One compile
# -----------

type Compiled is Data:
  Compiled{ps: List<&2, Lk.Patch>, st: Engine, ok: Bool}

def Engine.try(+st: Engine) -> Co.Compiled<Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch>:
  Co.Engine.try(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Lk.Edit, ~Ob.Obj.of, ~Bui.Obj.homes, ~Obj.names, ~Lk.Runtime.with, ~Bui.Obj.homes,
    ~Link.none, ~(h => o => p => Lk.Edit{h, o, p}), ~Link.step, st)

def Compiled.end(c: Co.Compiled<Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch>) -> Compiled:
  Co.Compiled.end(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Compiled, ~Link.none, ~Plain.patches, ~(ps => st => ok => Compiled{ps, st, ok}), c)

def Engine.compile(st: Engine) -> Compiled:
  Compiled.end(Engine.try(st))

def Engine.log(+st: Engine, s: Nt.Side, k: List<&2, Word(8n)>) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  Co.Engine.log(Ob.Obj, Ob.Obj, Lk.Linked, st, s, k)

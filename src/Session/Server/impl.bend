# WASM compile server
# ===================
#
# Instantiates the target-agnostic compile server (./core.bend) for WASM at compile time (~).
# Keeps Made nominal for off-limits Demand/impl.bend until Batch 3 unifies it onto core.bend.

import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Drive/impl.bend as Dr
import ../../Compiler/Build/impl.bend as Bd
import ../../Targets/Wasm/Object/impl.bend as Ob
import ../../Targets/Wasm/Link/impl.bend as Lk
import ../../Targets/Wasm/Build/impl.bend as Bui
import ../../Targets/shared/walk.bend as Wk
import ../../Incremental/impl.bend as Inc
import ../../Incremental/Engine/core.bend as Ec
import ../../Incremental/Engine/impl.bend as En
import ./core.bend as Sc

# Patches
# -------

def Reply.room() -> Nat:
  Sc.Reply.room()

def Patches.cut(ps: List<&2, Lk.Patch>, room: Nat, r: List<&2, Lk.Patch>) -> Sc.Cut<Lk.Patch>:
  Sc.Patches.cut(~Lk.Patch, ~Lk.Patch.room, ps, room, r)

def Patches.put(xs: List<&2, Lk.Patch>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Sc.Patches.put(~Lk.Patch, ~Lk.Patch.put, xs, r)

# Made (kept nominal for Demand/impl.bend)
# ----------------------------------------

type Made is Data:
  Made{s: Nt.Side, k: List<&2, Word(8n)>, n: Nat, size: Nat, cs: Nat}

def Made.put(m: Made, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match m:
    case Made{s, k, n, size, cs}:
      Sc.Made.put.fields(s, k, n, size, cs, r)

def Obj.count(o: Ob.Obj) -> Nat:
  match o:
    case Ob.Obj{n, _, _, _}:
      n

def Obj.size(o: Ob.Obj) -> Nat:
  match o:
    case Ob.Obj{_, size, _, _}:
      size

def Made.of(s: Nt.Side, k: List<&2, Word(8n)>, o: Maybe<&2, Wk.Out<Ob.Obj>>) -> Made:
  Sc.Made.of(~Ob.Obj, ~Made, ~(s0 => k0 => n => sz => cs => Made{s0, k0, n, sz, cs}), ~Obj.count, ~Obj.size, s, k, o)

def Homes.made(hs: List<&2, Nt.Home>, +es: Nm.Trie<Ec.Entry<Ob.Obj>>, r: List<&2, Made>) -> List<&2, Made>:
  Sc.Homes.made(~Ob.Obj, ~Made, ~(s0 => k0 => n => sz => cs => Made{s0, k0, n, sz, cs}), ~Obj.count, ~Obj.size, hs, es, r)

def Engine.made(+st: En.Engine) -> List<&2, Made>:
  Homes.made(Ec.Notes.was(En.Engine.notes(st)), En.Engine.entries(st), Nil{})

# Server & Turns
# --------------

def Server.open(o: Bd.Own, n: Nat) -> Sc.Server<En.Engine, Lk.Patch>:
  Sc.Server.open(En.Engine, Lk.Patch, En.Engine.open(Bui.Own.runtime(o), n))

def Server.changed(st: En.Engine, +rev: U32, ps: List<&2, Lk.Patch>) -> Sc.Turn<En.Engine, Lk.Patch, Made>:
  Sc.Server.changed(En.Engine, Lk.Patch, Made, st, rev, ps)

def Server.load(ds: Maybe<List<&2, Bk.Def>>, st: En.Engine, rev: U32, ps: List<&2, Lk.Patch>) -> Sc.Turn<En.Engine, Lk.Patch, Made>:
  Sc.Server.load(~En.Engine, ~Lk.Patch, ~Made, ~(ds0 => s => En.Engine.load(ds0, s)), ds, st, rev, ps)

def Defs.upserts(ds: List<&2, Bk.Def>) -> List<&2, Inc.DefDelta>:
  Sc.Defs.upserts(ds)

def Server.upsert(ds: Maybe<List<&2, Bk.Def>>, st: En.Engine, rev: U32, ps: List<&2, Lk.Patch>) -> Sc.Turn<En.Engine, Lk.Patch, Made>:
  Sc.Server.upsert(~En.Engine, ~Lk.Patch, ~Made, ~(es0 => s => En.Engine.edit(es0, s)), ds, st, rev, ps)

def Server.cut(c: Sc.Cut<Lk.Patch>, st: En.Engine, rev: U32) -> Sc.Turn<En.Engine, Lk.Patch, Made>:
  Sc.Server.cut(~En.Engine, ~Lk.Patch, ~Made, ~Lk.Patch.put, c, st, rev)

def Server.compiled(c: En.Compiled, ps: List<&2, Lk.Patch>, rev: U32) -> Sc.Turn<En.Engine, Lk.Patch, Made>:
  match c:
    case En.Compiled{qs, st, _}:
      Sc.Server.compiled(~En.Engine, ~Lk.Patch, ~Made, ~Lk.Patch.room, ~Lk.Patch.put, qs, st, ps, rev)

def Reply.of(lg: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>) -> Sc.Reply<Made>:
  Sc.Reply.of(Made, lg)

def Compile.turn(st: En.Engine, ps: List<&2, Lk.Patch>, rev: U32) -> Sc.Turn<En.Engine, Lk.Patch, Made>:
  Server.compiled(En.Engine.compile(st), ps, rev)

def Server.step(sv: Sc.Server<En.Engine, Lk.Patch>, c: Sc.Cmd) -> Sc.Turn<En.Engine, Lk.Patch, Made>:
  Sc.Server.step(~En.Engine, ~Lk.Patch, ~Made,
    ~(ds0 => s => En.Engine.load(ds0, s)),
    ~(es0 => s => En.Engine.edit(es0, s)),
    ~Compile.turn,
    ~(s => sd => k => En.Engine.log(s, sd, k)),
    ~(s => Engine.made(s)),
    ~Lk.Patch.room,
    ~Lk.Patch.put,
    sv, c)

# Bytes & Session
# ---------------

def Cmd.read(p: List<&2, Word(8n)>) -> Sc.Cmd:
  Sc.Cmd.read(p)

def Choices.put(cs: List<&2, Dr.Choice>) -> List<&2, Word(8n)>:
  Sc.Choices.put(cs)

def Side.byte(s: Nt.Side) -> U32:
  Sc.Side.byte(s)

def Mades.put(ms: List<&2, Made>) -> List<&2, Word(8n)>:
  Sc.Mades.put(~Made, ~Made.put, ms)

def Reply.put(r: Sc.Reply<Made>) -> List<&2, Word(8n)>:
  Sc.Reply.put(~Made, ~Made.put, r)

def Turn.session(~L: Type, ~ask: List<&2, Word(8n)> -> (List<&2, Word(8n)> -> L) -> L, ~end: L, t: Sc.Turn<En.Engine, Lk.Patch, Made>, go: Sc.Server<En.Engine, Lk.Patch> -> List<&2, Word(8n)> -> L) -> L:
  Sc.Turn.session(~En.Engine, ~Lk.Patch, ~Made, ~Made.put, ~L, ~ask, ~end, t, go)

def Server.session(~L: Type, ~ask: List<&2, Word(8n)> -> (List<&2, Word(8n)> -> L) -> L, ~end: L, n: Nat, sv: Sc.Server<En.Engine, Lk.Patch>, q: List<&2, Word(8n)>) -> L:
  Sc.Server.session(~En.Engine, ~Lk.Patch, ~Made, ~Made.put, ~Server.step, ~L, ~ask, ~end, n, sv, q)

def Live.run(n: Nat, sv: Sc.Server<En.Engine, Lk.Patch>, q: List<&2, Word(8n)>) -> Sc.Live:
  Sc.Live.run(~En.Engine, ~Lk.Patch, ~Made, ~Made.put, ~Server.step, n, sv, q)

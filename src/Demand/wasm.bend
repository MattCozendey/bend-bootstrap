# WASM operations of the incremental Demand session.
# ================================================

import Base
import ../Targets/Wasm/impl.bend as C
import ../Targets/Wasm/Link/impl.bend as Lk
import ../Targets/Wasm/Build/impl.bend as Bui
import ../Targets/Wasm/Object/impl.bend as Ob
import ../Compiler/Native/impl.bend as Nt
import ../Compiler/Build/impl.bend as Bd
import ../Incremental/Engine/impl.bend as En
import ../Incremental/Engine/core.bend as Co
import ../Session/Server/impl.bend as Sv
import ../Session/Server/core.bend as Sc
import ../Front/Text/impl.bend as X
import ./impl.bend as Dm

def Engine() -> Data:
  En.Engine

def Engine.open(_u: Unit) -> Engine():
  En.Engine.open(Bui.Own.runtime(Bd.Own{}), C.Compiler.fuel())

def Compile.plain_bytes(m: Maybe<&2, X.Bytes>, +st: En.Engine) -> X.Bytes:
  match m:
    case Some{bs}:
      bs
    case None{}:
      Lk.Linked.bytes(Lk.Step.linked(Bui.Status.step(En.Engine.runtime(st), Nt.Status.memory())))

def Compile.module_bytes(is_plain: Bool, +st: En.Engine) -> X.Bytes:
  match is_plain:
    case False{}:
      Lk.Linked.bytes(En.Last.linked(En.Engine.last(st)))
    case True{}:
      Compile.plain_bytes(Lk.Linked.module(Lk.Step.linked(Bui.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(En.Engine.known(st))))), st)

def Compile.compiled(c: En.Compiled) -> Dm.Compiled<Engine()>:
  match c:
    case En.Compiled{_, +st1, _}:
      Dm.Compiled{Compile.module_bytes(En.Engine.is_plain(st1), st1), st1}

def Engine.made(+st: Engine()) -> List<&2, Sc.Made>:
  Sc.Homes.made(~Ob.Obj, ~Sc.Made, ~(s => k => n => sz => cs => Sc.Made{s, k, n, sz, cs}),
    ~Sv.Obj.count, ~Sv.Obj.size, Co.Notes.was(En.Engine.notes(st)), En.Engine.entries(st), Nil{})

def Server.step(d: Dm.Demand<Engine()>, c: Dm.Cmd) -> Dm.Turn<Engine()>:
  Dm.Server.step(~Engine(), ~Engine.open,
    ~(ds => st => En.Engine.load(ds, st)), ~(es => st => En.Engine.edit(es, st)),
    ~(st => Compile.compiled(En.Engine.compile(st))), ~(st => Engine.made(st)),
    ~(st => side => k => En.Engine.log(st, side, k)), d, c)

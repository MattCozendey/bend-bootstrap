# The retained patch host belongs to the same session as the engine.
# ================================================================

import Base
import ../Book/impl.bend as Bk
import ../Compiler/Build/impl.bend as Bd
import ../Compiler/Drive/impl.bend as Dr
import ../Compiler/Native/impl.bend as Nt
import ../Front/Text/impl.bend as X
import ../Incremental/impl.bend as Inc
import ../Incremental/Engine/core.bend as Co
import ../Incremental/Engine/spirv.bend as Es
import ../Session/Server/core.bend as Sc
import ../Session/Server/spirv.bend as Ss
import ../Shared/bittree.bend as Bt
import ../Targets/Spirv/impl.bend as C
import ../Targets/Spirv/Link/edit.bend as Ed
import ../Targets/Spirv/Link/host.bend as J
import ../Targets/Spirv/Link/impl.bend as Lk
import ./impl.bend as Dm

type State is Data:
  State{engine: Es.Engine(), host: J.Host}

def Engine() -> Data:
  State

def Engine.open(_u: Unit) -> Engine():
  State{Es.Engine.open(Ed.Runtime.own(Lk.Box{}, Bd.Own{}), C.Compiler.fuel()),
    J.Host{Nil{}, Nil{}, Bt.BitTree.none{}, 0n}}

def Engine.load(ds: List<&2, Bk.Def>, st: Engine()) -> Engine():
  match st:
    case State{en, h}:
      State{Es.Engine.load(ds, en), h}

def Engine.edit(es: List<&2, Inc.DefDelta>, st: Engine()) -> Engine():
  match st:
    case State{en, h}:
      State{Es.Engine.edit(es, en), h}

def Compile.compiled(c: Es.Compiled(), h: J.Host) -> Dm.Compiled<Engine()>:
  match c:
    case Co.Compiled{ps, next, _}:
      +out = J.Host.applies(ps, h)
      Dm.Compiled{J.Host.bytes(out), State{next, out}}

def Engine.compile(st: Engine()) -> Dm.Compiled<Engine()>:
  match st:
    case State{en, h}:
      Compile.compiled(Es.Engine.compile(en), h)

def Engine.made(st: Engine()) -> List<&2, Sc.Made>:
  match st:
    case State{en, _}:
      Ss.Engine.made(en)

def Engine.log(st: Engine(), side: Nt.Side, k: X.Bytes) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  match st:
    case State{en, _}:
      Es.Engine.log(en, side, k)

def Server.step(d: Dm.Demand<Engine()>, c: Dm.Cmd) -> Dm.Turn<Engine()>:
  Dm.Server.step(~Engine(), ~Engine.open, ~Engine.load, ~Engine.edit, ~Engine.compile, ~Engine.made, ~Engine.log, d, c)

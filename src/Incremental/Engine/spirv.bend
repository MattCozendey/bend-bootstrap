# Incremental SPIR-V engine
# =========================
#
# Instantiates the target-agnostic incremental engine (Incremental/Engine/core.bend)
# with the incremental SPIR-V linker (Targets/Spirv/Link/edit.bend) at compile time (~).

import Base
import ../../Targets/Spirv/tuning.bend as Tune
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Drive/impl.bend as Dr
import ../../Compiler/Build/impl.bend as Bd
import ../../Targets/shared/backend.bend as Be
import ../../Targets/Spirv/Code/impl.bend as Cd
import ../../Targets/Spirv/Link/impl.bend as Lk
import ../../Targets/Spirv/Link/edit.bend as Sp
import ../../Targets/Spirv/Build/impl.bend as Bui
import ../impl.bend as Inc
import ./core.bend as Co

def Obj() -> Data:
  List<&2, Cd.Body>

def Engine() -> Data:
  Co.Engine<Sp.Runtime, Obj(), Sp.Linked>

def Compiled() -> Data:
  Co.Compiled<Sp.Runtime, Obj(), Sp.Linked, Sp.Patch>

# the functions of the target that the engine calls have one name each, so that a proof can name the same ones
def Obj.names(bs: Obj(), h: Nt.Home) -> Bool:
  Sp.Bodies.names(bs, h)

def Link.none(r: Sp.Runtime) -> Sp.Linked:
  Sp.Linked.empty(Sp.Runtime.box(r))

def Engine.open(+rt: Sp.Runtime, n: Nat) -> Engine():
  Co.Engine.open(Sp.Runtime, Obj(), Sp.Linked, rt, Sp.Linked.empty(Sp.Runtime.box(rt)), n)

def Engine.edit(es: List<&2, Inc.DefDelta>, st: Engine()) -> Engine():
  Co.Engine.edit(~Tune.limits(), Sp.Runtime, Obj(), Sp.Linked, es, st)

def Engine.load(ds: List<&2, Bk.Def>, st: Engine()) -> Engine():
  Co.Engine.load(~Tune.limits(), Sp.Runtime, Obj(), Sp.Linked, ds, st)

def Link.step(l: Sp.Linked, rt: Sp.Runtime, es: List<&2, Be.Edit<Obj()>>, _us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, _os: List<&2, Nt.Home>) -> Be.LinkOut<Sp.Linked, Sp.Patch>:
  Sp.Linked.step(l, rt, es, Bui.Locals.few())

def Engine.compile(st: Engine()) -> Compiled():
  Co.Engine.compile(~Tune.limits(), ~Sp.Runtime, ~Obj(), ~Sp.Linked, ~Sp.Patch, ~Compiled(),
    ~Bui.Obj.of, ~Bui.Bodies.homes, ~Obj.names,
    ~Sp.Runtime.with, ~Sp.Runtime.homes,
    ~Link.none, ~Link.step,
    ~Sp.Plain.patches,
    ~(ps => s => ok => Co.Compiled{ps, s, ok}), st)

def Engine.log(st: Engine(), s: Nt.Side, k: List<&2, Word(8n)>) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  Co.Engine.log(Sp.Runtime, Obj(), Sp.Linked, st, s, k)

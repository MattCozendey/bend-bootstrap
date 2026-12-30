# Incremental SPIR-V engine
# =========================
#
# Instantiates the target-agnostic incremental engine (Incremental/Engine/core.bend)
# with the incremental SPIR-V linker (Targets/Spirv/Link/edit.bend) at compile time (~).

import Base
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

def Engine.open(+rt: Sp.Runtime, n: Nat) -> Engine():
  Co.Engine.open(Sp.Runtime, Obj(), Sp.Linked, rt, Sp.Linked.empty(Sp.Runtime.box(rt)), n)

def Engine.edit(es: List<&2, Inc.DefDelta>, st: Engine()) -> Engine():
  Co.Engine.edit(Sp.Runtime, Obj(), Sp.Linked, es, st)

def Engine.load(ds: List<&2, Bk.Def>, st: Engine()) -> Engine():
  Co.Engine.load(Sp.Runtime, Obj(), Sp.Linked, ds, st)

def Link.fresh(+rt: Sp.Runtime, es: List<&2, Be.Edit<Obj()>>, _us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Be.LinkOut<Sp.Linked, Sp.Patch>:
  Sp.Linked.step(Sp.Linked.empty(Sp.Runtime.box(rt)), rt, es, Bui.Locals.few())

def Link.step(l: Sp.Linked, rt: Sp.Runtime, es: List<&2, Be.Edit<Obj()>>, _us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, _os: List<&2, Nt.Home>) -> Be.LinkOut<Sp.Linked, Sp.Patch>:
  Sp.Linked.step(l, rt, es, Bui.Locals.few())

def Engine.compile(st: Engine()) -> Compiled():
  Co.Engine.compile(~Sp.Runtime, ~Obj(), ~Sp.Linked, ~Sp.Patch,
    ~Bui.Obj.of, ~Bui.Bodies.homes, ~(bs => h => Sp.Bodies.names(bs, h)),
    ~Sp.Runtime.with, ~Sp.Runtime.homes,
    ~(r => Sp.Linked.empty(Sp.Runtime.box(r))),
    ~(r => es => us => Link.fresh(r, es, us)),
    ~Link.step,
    ~(r => ds => kn => Sp.Plain.patches(r, ds, kn)), st)

def Engine.log(st: Engine(), s: Nt.Side, k: List<&2, Word(8n)>) -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>:
  Co.Engine.log(Sp.Runtime, Obj(), Sp.Linked, st, s, k)

# The turns of the SPIR-V linker
# ==============================
#
# What the engine asks of the linker of this target, in the words of Targets/shared/proofs/turns.bend. No proof is here.

import Base
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Incremental/Engine/spirv.bend as Es
import ../../../shared/backend.bend as Be
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../host.bend as J
import ../impl.bend as Lk
import ../relocate.bend as Rl

def O() -> Data:
  List<&2, Cd.Body>

def Turn() -> Data:
  Tu.Turn<Ed.Runtime, O()>

def Turns() -> Data:
  Tu.Turns(Ed.Runtime, O())

def Link.none(r: Ed.Runtime) -> Ed.Linked:
  Ed.Linked.empty(Ed.Runtime.box(r))

def Own(o: Bd.Own) -> Ed.Runtime:
  Ed.Runtime.own(Lk.Box{}, o)

def Out(t: Turn(), us: Turns(), rt: Ed.Runtime) -> Be.LinkOut<Ed.Linked, Ed.Patch>:
  Tu.Turns.out(~Ed.Runtime, ~O(), ~Ed.Linked, ~Ed.Patch, ~Link.none, ~Es.Link.step, t, us, rt)

def Asked(+t: Turn(), us: Turns(), +rt: Ed.Runtime) -> Data:
  Tu.Asked(~Ed.Runtime, ~O(), ~C.Obj.of, ~Ed.Runtime.with, t, us, rt)

def Right(ts: Turns(), +rt: Ed.Runtime) -> Data:
  Tu.Right(~Ed.Runtime, ~O(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~Ed.Runtime.with, ~Link.none, ~Es.Link.step, ts, rt)

# the host after the turns, when it had h
def Host(ts: Turns(), +rt: Ed.Runtime, h: J.Host) -> J.Host:
  match ts:
    case Nil{}:
      h
    case Con{t, +us}:
      J.Host.applies(Tu.Out.patches(Ed.Linked, Ed.Patch, Out(t, us, rt)), Host(us, rt, h))

# fe makes the program of the turns ts from nothing: the edits of a fresh walk
def Fresh(+fe: List<&2, Be.Edit<O()>>, ts: Turns()) -> Data:
  Sigma<&2, &2, Tu.Fair(O(), fe, Nil{}), _ => {G.Reg.edits(O(), fe, Nil{}) == Tu.Turns.homes(Ed.Runtime, O(), ts) : G.Reg(O())}>

# the functions of the fresh program, in the order of its walk
def Bodies(fe: List<&2, Be.Edit<O()>>, +r: Ed.Runtime) -> O():
  Rl.Objects.first(fe, List.append(&2, Cd.Body, Ed.Runtime.rt(r), Ed.Runtime.start(r)))

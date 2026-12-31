# The border between the engine and the SPIR-V linker (statements, no proofs)
# ==========================================================================

import Base
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Book/impl.bend as Bk
import ../../../../Incremental/Engine/spirv.bend as Es
import ../../../shared/backend.bend as Be
import ../../../shared/build.bend as Tb
import ../../../shared/homes.bend as Hm
import ../../../shared/walk.bend as Wk
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../tuning.bend as Tune
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../host.bend as J
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ../relocation.bend as Re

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

def Homes.are_defs(hs: List<&2, Nt.Home>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      Sigma<&2, &2, {Tu.Home.is_def(h) == True{} : Bool}, _ => Homes.are_defs(rest)>

def Homes.have(hs: List<&2, Nt.Home>, +h: Nt.Home) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{i, rest}:
      Nt.Home.is_eq(i, h) || Homes.have(rest, h)

# 1. an object names defs only
def S1() -> Type:
  @o: O() -> Homes.are_defs(C.Bodies.homes(o))

# 2. it names h exactly when h is one of its homes
def S2() -> Type:
  @o: O() -> @+h: Nt.Home -> {Ed.Bodies.names(o, h) == Homes.have(C.Bodies.homes(o), h) : Bool}

# 3. the start is no part of the empty program
def S3() -> Type:
  @r: Ed.Runtime -> @fs: List<&2, Nt.Fun> -> {Link.none(Ed.Runtime.with(r, fs)) == Link.none(r) : Ed.Linked}

# 4. what the start names is what the fresh build starts with
def S4() -> Type:
  @+o: Bd.Own -> @+fs: List<&2, Nt.Fun> ->
  {Ed.Runtime.homes(Ed.Runtime.with(Own(o), fs)) == C.Bodies.homes(C.Funs.bodies(Bd.Own.funs(~Tune.layout(), o), C.Funs.bodies(fs, Nil{}))) : List<&2, Nt.Home>}

# 5. the edits of a walk give its functions in the order of the fresh build
def S5() -> Type:
  @+ts: List<&2, Nt.Home> -> @+hs: Hm.Homes<Wk.Seen<O()>> -> @+r: O() ->
  {Rl.Objects.first(Be.Edits.new(O(), ts, hs, Nil{}), r) == C.Homes.bodies(ts, hs, r) : O()}

# 6. a step fits exactly when the fresh program does
def S6() -> Type:
  @+o: Bd.Own -> @+t: Turn() -> @+us: Turns() -> @+fe: List<&2, Be.Edit<O()>> ->
  Right(us, Own(o)) -> Asked(t, us, Own(o)) -> Fresh(fe, Con{t, us}) ->
  {Tu.Out.fits(Ed.Linked, Ed.Patch, Out(t, us, Own(o))) ==
    Maybe.is_some(&2, Re.Bytes(), C.Bodies.bytes.of(Lk.Box{}, Bodies(fe, Tu.Turn.runtime(Ed.Runtime, O(), t)), C.Locals.few())) : Bool}

# 7. after turns that all fit, a host has the relocated fresh program, whatever it had before
def S7() -> Type:
  @+o: Bd.Own -> @+t: Turn() -> @+us: Turns() -> @+fe: List<&2, Be.Edit<O()>> -> @+h: J.Host ->
  Right(Con{t, us}, Own(o)) -> Fresh(fe, Con{t, us}) ->
  Re.Moved(U32.from_nat(Lk.Bodies.top(Bodies(fe, Tu.Turn.runtime(Ed.Runtime, O(), t)), 8n)),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Bodies(fe, Tu.Turn.runtime(Ed.Runtime, O(), t))},
    J.Host.bytes(Host(Con{t, us}, Own(o), h)))

# 8. when a program does not fit, a host gets the fresh one without the optimizer, whatever it had
def S8() -> Type:
  @+o: Bd.Own -> @+ds: Nm.Trie<Bk.Def> -> @+kn: Bd.Known -> @+h: J.Host ->
  {J.Host.bytes(J.Host.applies(Ed.Plain.patches(Own(o), ds, kn), h)) ==
    Maybe.default(&2, Re.Bytes(), C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, o}), ds, Bd.Known.plain(kn)),
      C.BoxFuns.status(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, o}), Nt.Status.memory())) : Re.Bytes()}

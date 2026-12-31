# What the engine needs of the SPIR-V linker (statements, no proofs)
# ==================================================================
#
# S6 to S8 are the premises of incremental_equals_fresh and of the laws that follow from it. They are open here.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/backend.bend as Be
import ../../../shared/proofs/turns.bend as Tu
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../host.bend as J
import ../impl.bend as Lk
import ../relocation.bend as Re
import ./border.bend as Bo

# OPEN: a step fits exactly when the fresh program does
def S6() -> Type:
  @+o: Bd.Own -> @+t: Bo.Turn() -> @+us: Bo.Turns() -> @+fe: List<&2, Be.Edit<Bo.O()>> ->
  Bo.Right(us, Bo.Own(o)) -> Bo.Asked(t, us, Bo.Own(o)) -> Bo.Fresh(fe, Con{t, us}) ->
  {Tu.Out.fits(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))) ==
    Maybe.is_some(&2, Re.Bytes(), C.Bodies.bytes.of(Lk.Box{}, Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, Bo.O(), t)), C.Locals.few())) : Bool}

# OPEN: after turns that all fit, a host has the moved fresh program, whatever it had before
def S7() -> Type:
  @+o: Bd.Own -> @+t: Bo.Turn() -> @+us: Bo.Turns() -> @+fe: List<&2, Be.Edit<Bo.O()>> -> @+h: J.Host ->
  Bo.Right(Con{t, us}, Bo.Own(o)) -> Bo.Fresh(fe, Con{t, us}) ->
  Re.Moved(U32.from_nat(Lk.Bodies.top(Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, Bo.O(), t)), 8n)),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, Bo.O(), t))},
    J.Host.bytes(Bo.Host(Con{t, us}, Bo.Own(o), h)))

# OPEN: when a program does not fit, a host gets the fresh one without the optimizer, whatever it had
def S8() -> Type:
  @+o: Bd.Own -> @+ds: Nm.Trie<Bk.Def> -> @+kn: Bd.Known -> @+h: J.Host ->
  {J.Host.bytes(J.Host.applies(Ed.Plain.patches(Bo.Own(o), ds, kn), h)) ==
    Maybe.default(&2, Re.Bytes(), C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, o}), ds, Bd.Known.plain(kn)),
      C.BoxFuns.status(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, o}), Nt.Status.memory())) : Re.Bytes()}

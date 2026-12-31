# LAW: when a program does not fit, a host gets the fresh one without the optimizer (S8)
# =======================================================================================

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Select/proofs/source.bend as Se
import ../../tuning.bend as Tune
import ../../Build/impl.bend as C
import ../../Build/proofs/status.bend as Sta
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../host.bend as Ho
import ../impl.bend as Lk
import ../spec.bend as Spc
import ./border.bend as Bo
import ./first_fits.bend as Ff
import ./order.bend as Od
import ./plain_host.bend as Ph

def status.at(+y: Rt.Layout) -> {Maybe.is_some(&2, List<&2, U32>, Ph.Status(Rt.Runtime.funs.of(y))) == True{} : Bool}:
  +rs = Rt.Runtime.funs.of(y)
  +st : Od.Fns() = [Cd.Fun.body(Sta.Status.start(False{}))]
  +code = Lk.Program.code.box(Lk.Box{}, Spc.Funs.bodies(rs, st), C.Locals.few())
  %Sta.funs.bodies.same(rs, st) : {Maybe.is_some(&2, List<&2, U32>, Lk.Program.code.box(Lk.Box{}, _, C.Locals.few())) == True{} : Bool}
  %Ff.map.some(List<&2, U32>, Ph.Bytes(), ws => Spc.Code.bytes.box(Lk.Box{}, ws), code) : {_ == True{} : Bool}
  Equal.cong(Maybe<&2, Ph.Bytes()>, Bool, m => Maybe.is_some(&2, Ph.Bytes(), m), Spc.Bodies.bytes.of(Lk.Box{}, Spc.Source.bodies(Rp.Source{rs, [Sta.Status.start(False{})], Nil{}}), C.Locals.few()),
    Some{C.Status.bytes.of(Lk.Box{}, rs, Nt.Status.memory())}, Sta.status.bytes.at(Lk.Box{}, y, False{}))

def status.some(o: Bd.Own) -> {Maybe.is_some(&2, List<&2, U32>, Ph.Status(Bd.Own.funs(~Tune.layout(), o))) == True{} : Bool}:
  match o:
    case Bd.Own{}:
      %Equal.sym(List<&2, Nt.Fun>, Rt.Runtime.funs(~Tune.layout()), Rt.Runtime.funs.of(Tune.layout()), Se.runtime.eq(~Tune.layout())) : {Maybe.is_some(&2, List<&2, U32>, Ph.Status(_)) == True{} : Bool}
      status.at(Tune.layout())

# LAW: S8. The host gets the plain program, or the status program, whatever it had
def plain.host(+o: Bd.Own, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +h: Ho.Host) ->
  {Ho.Host.bytes(Ho.Host.applies(Ed.Plain.patches(Bo.Own(o), ds, kn), h)) ==
    Maybe.default(&2, Ph.Bytes(), C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, o}), ds, Bd.Known.plain(kn)),
      C.BoxFuns.status(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, o}), Nt.Status.memory())) : Ph.Bytes()}:
  Ph.ladder(Bd.Own.funs(~Tune.layout(), o), ds, Bd.Known.plain(kn), h, status.some(o))

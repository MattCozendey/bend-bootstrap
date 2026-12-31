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
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../shared/build.bend as Tb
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

# over variables: with the real runtime the solver would compute the whole program
def some.of(+b: Lk.Box, +rs: List<&2, Nt.Fun>, +st: Nt.Fun, +x: Ph.Bytes(),
  e: {Spc.Bodies.bytes.of(b, Spc.Source.bodies(Rp.Source{rs, [st], Nil{}}), C.Locals.few()) == Some{x} : Maybe<&2, Ph.Bytes()>}) ->
  {Maybe.is_some(&2, List<&2, U32>, Lk.Program.code.box(b, C.Funs.bodies(rs, [Cd.Fun.body(st)]), C.Locals.few())) == True{} : Bool}:
  +code = Lk.Program.code.box(b, Spc.Funs.bodies(rs, [Cd.Fun.body(st)]), C.Locals.few())
  %Sta.funs.bodies.same(rs, [Cd.Fun.body(st)]) : {Maybe.is_some(&2, List<&2, U32>, Lk.Program.code.box(b, _, C.Locals.few())) == True{} : Bool}
  %Ff.map.some(List<&2, U32>, Ph.Bytes(), ws => Spc.Code.bytes.box(b, ws), code) : {_ == True{} : Bool}
  Equal.cong(Maybe<&2, Ph.Bytes()>, Bool, m => Maybe.is_some(&2, Ph.Bytes(), m), Spc.Bodies.bytes.of(b, Spc.Source.bodies(Rp.Source{rs, [st], Nil{}}), C.Locals.few()), Some{x}, e)

def status.at(+y: Rt.Layout) -> {Maybe.is_some(&2, List<&2, U32>, Lk.Program.code.box(Lk.Box{}, C.Funs.bodies(Rt.Runtime.funs.of(y), [Cd.Fun.body(Sta.Status.start(False{}))]), C.Locals.few())) == True{} : Bool}:
  some.of(Lk.Box{}, Rt.Runtime.funs.of(y), Sta.Status.start(False{}), C.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs.of(y), Ss.Status.word(False{})), Sta.status.bytes.at(Lk.Box{}, y, False{}))

def start.is() -> {C.Obj.of(Tb.Status.funs(Nt.Status.memory())) == [Cd.Fun.body(Sta.Status.start(False{}))] : Od.Fns()}:
  {==}

def own.is(o: Bd.Own) -> {Bd.Own.funs(~Tune.layout(), o) == Rt.Runtime.funs.of(Tune.layout()) : List<&2, Nt.Fun>}:
  match o:
    case Bd.Own{}:
      Se.runtime.eq(~Tune.layout())

def status.some(+o: Bd.Own) -> {Maybe.is_some(&2, List<&2, U32>, Ph.Status(Bd.Own.funs(~Tune.layout(), o))) == True{} : Bool}:
  %Equal.sym(Od.Fns(), C.Obj.of(Tb.Status.funs(Nt.Status.memory())), [Cd.Fun.body(Sta.Status.start(False{}))], start.is()) :
    {Maybe.is_some(&2, List<&2, U32>, Lk.Program.code.box(Lk.Box{}, C.Funs.bodies(Bd.Own.funs(~Tune.layout(), o), _), C.Locals.few())) == True{} : Bool}
  %Equal.sym(List<&2, Nt.Fun>, Bd.Own.funs(~Tune.layout(), o), Rt.Runtime.funs.of(Tune.layout()), own.is(o)) :
    {Maybe.is_some(&2, List<&2, U32>, Lk.Program.code.box(Lk.Box{}, C.Funs.bodies(_, [Cd.Fun.body(Sta.Status.start(False{}))]), C.Locals.few())) == True{} : Bool}
  status.at(Tune.layout())

# LAW: S8. The host gets the plain program, or the status program, whatever it had
def plain.host(+o: Bd.Own, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +h: Ho.Host) ->
  {Ho.Host.bytes(Ho.Host.applies(Ed.Plain.patches(Bo.Own(o), ds, kn), h)) ==
    Maybe.default(&2, Ph.Bytes(), C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, o}), ds, Bd.Known.plain(kn)),
      C.BoxFuns.status(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, o}), Nt.Status.memory())) : Ph.Bytes()}:
  Ph.ladder(Bd.Own.funs(~Tune.layout(), o), ds, Bd.Known.plain(kn), h, status.some(o))

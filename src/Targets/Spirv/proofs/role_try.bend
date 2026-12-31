# A use of role_right.bend, so that the book has its template. The law of a role takes its place
# ===============================================================================================

import Base
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/program.bend as Rp
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../../Pair/role.bend as Ro
import ../../Pair/body.bend as B
import ../spec.bend as Spec
import ../tuning.bend as Tune
import ../Model/impl.bend as Sv
import ../Model/host.bend as Sh
import ../Link/spec.bend as Ls
import ./role_goes.bend as Rg
import ./role_right.bend as Rr

def names(q: Fs.Prog) -> B.Names:
  B.Names{Nil{}, Nil{}}

def use(+c: Rp.Source, +ds: List<&2, Nat>, +most: U32, +w: T.Bytes(), +valid: {Nt.Program.is_valid(Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, +made: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, T.Bytes()>}, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), h: Rr.Right(c, names(q), main, q, p)) ->
  Ro.Role.is_right(~Sv.Spirv.Driver, ~Spec.Size, ~Sh.Spirv.Resident, ~Spec.Size.of, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Rg.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~names, main, w, q, p):
  Rr.right(~names, c, ds, most, w, valid, made, main, q, p, h)

# A use of role_right.bend, so that the book has its template. The law of a role takes its place
# ===============================================================================================

import Base
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/program.bend as Rup
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../../Pair/role.bend as Ro
import ../../Pair/body.bend as B
import ../spec.bend as Sp
import ../tuning.bend as Tune
import ../Model/impl.bend as W
import ../Model/host.bend as Wh
import ../Link/spec.bend as Ls
import ./role_right.bend as Rr

def names(q: Fs.Prog) -> B.Names:
  B.Names{Nil{}, Nil{}}

def use(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, +made: {Ls.Source.module(c) == Some{w} : Maybe<&2, T.Bytes()>}, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), h: Rr.Right(c, names(q), main, q, p)) ->
  Ro.Role.is_right(~W.Wasm.Engine, ~Word(64n), ~Wh.Wasm.Resident, ~Sp.Engine.pages, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~names, main, w, q, p):
  Rr.right(~names, c, ds, w, valid, made, main, q, p, h)

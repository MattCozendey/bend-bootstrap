# The roles of a program are right on SPIR-V when they are right in the low language
# =================================================================================
#
# LEMMAS main and worker: from Main.law and Work.law of src/Targets/shared/roles/proofs/steps.bend.

import Base
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Compiler/Select/proofs/valid.bend as V
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../../shared/roles/main.bend as Ma
import ../../shared/roles/worker.bend as Wo
import ../../shared/roles/names.bend as Nm
import ../../shared/roles/proofs/names_spec.bend as Ns
import ../../shared/roles/proofs/steps.bend as Se
import ../../shared/roles/proofs/valid_main.bend as Vm
import ../../shared/roles/proofs/valid_work.bend as Vw
import ../../Pair/body.bend as B
import ../../Pair/role.bend as Ro
import ../../Pair/tuning.bend as Tu
import ../spec.bend as Spec
import ../tuning.bend as Tune
import ../Model/impl.bend as Sv
import ../Model/host.bend as Sh
import ../Link/spec.bend as Ls
import ./roles_valid.bend as Va
import ./role_goes.bend as Rg
import ./role_right.bend as Rr

# the names that both roles of q use
def names(q: Fs.Prog) -> B.Names:
  Ns.Names.law(Nm.Prog.names(q))

# the program w is a right role on SPIR-V
def Right(+main: Bool, +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Ro.Role.is_right(~Sv.Spirv.Driver, ~Spec.Size, ~Sh.Spirv.Resident, ~Spec.Size.of, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Rg.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~names, main, w, q, p)

# the same goal in the two files, which each have an instance of Role.goes
def goes(+c: Rup.Source, +n: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +max: Nat, +t: Ro.Talk, h: Se.Goes(n, r, main, due, ns, Se.First(~Tune.layout(), c, max, Nil{}), t)) -> Rr.Goes(n, r, main, due, ns, Rr.First(c, max), t):
  h

def fuel(+c: Rup.Source, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +max: Nat, +steps: Nat, +most: Nat, +long: Nat,
  h: Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} -> Se.Goes(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Se.First(~Tune.layout(), c, max, oks), t)>) ->
  Sigma<Nat, fuel => @+n: Nat -> {Nat.is_le(steps, n) == True{} : Bool} -> Rr.Goes(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Rr.First(c, max), t)>:
  (+f, g) = h
  (f, +n => l => goes(c, n, r, main, Ro.Due{True{}, f, long, most}, ns, max, t, g(n)(Nil{})(l)))

def ends(+c: Rup.Source, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +max: Nat,
  h: Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} -> Se.Goes(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Se.First(~Tune.layout(), c, max, oks), t)>>>) -> Rr.Ends(c, r, main, ns, t, max):
  (+steps, h1) = h
  (+most, h2) = h1
  (steps, (most, +long => fuel(c, r, main, ns, t, max, steps, most, long, h2(long))))

def at(+c: Rup.Source, +main: Bool, +ns: B.Names, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, h: Se.Role.safe(~Tune.layout(), c, main, ns, q, p) & Se.Role.ends(~Tune.layout(), c, main, ns, q, p)) ->
  Rr.Safe(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs)) &
    (@+us: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Rr.Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Rr.Ends(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs), max)):
  (a, b) = h
  (+n => +max => l => g => goes(c, n, Ro.Run{q, p, i, rs}, main, Ro.Due{False{}, 0n, 0n, 0n}, ns, max, Ro.Talk.new(main, rs), a(i)(rs)(n)(max)((l, g))(Nil{})),
    +us => +tr => +max => e => l => g => ends(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs), max, b(i)(rs)(us)(tr)(max)((l, g))(e)))

def low(+c: Rup.Source, +main: Bool, +ns: B.Names, +q: Fs.Prog, +p: T.Bytes(), h: Se.Role.safe(~Tune.layout(), c, main, ns, q, p) & Se.Role.ends(~Tune.layout(), c, main, ns, q, p)) -> Rr.Right(c, ns, main, q, p):
  +i => +rs => at(c, main, ns, q, p, i, rs, h)

# LEMMA
def main(+q: Fs.Prog, +p: T.Bytes(), +ok: V.T(Fs.Prog.is_ok(q)), +good: Se.Run.good(~Tune.limits(), Ro.Run{q, p, Nil{}, Nil{}}), +c: Rup.Source, +e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q) == Some{c} : Maybe<&2, Rup.Source>}, +most: U32, +w: T.Bytes(), +made: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, T.Bytes()>},
  h: Se.Main.law(~Tune.layout(), ~Tune.limits())) -> Right(True{}, w, q, p):
  Rr.right(~names, c, Vm.Depths(~Tune.limits(), q), most, w, Va.main(q, ok, c, e), made, True{}, q, p, low(c, True{}, names(q), q, p, h(c)(q)(p)(good)(e)))

# LEMMA
def worker(+q: Fs.Prog, +p: T.Bytes(), +ok: V.T(Fs.Prog.is_ok(q)), +good: Se.Run.good(~Tune.limits(), Ro.Run{q, p, Nil{}, Nil{}}), +c: Rup.Source, +e: {Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q) == Some{c} : Maybe<&2, Rup.Source>}, +most: U32, +w: T.Bytes(), +made: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, T.Bytes()>},
  h: Se.Work.law(~Tune.layout(), ~Tune.limits())) -> Right(False{}, w, q, p):
  Rr.right(~names, c, Vw.Depths(~Tune.limits(), q), most, w, Va.worker(q, ok, c, e), made, False{}, q, p, low(c, False{}, names(q), q, p, h(c)(q)(p)(good)(e)))

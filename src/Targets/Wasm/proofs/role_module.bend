# The main and the helper of a program as WASM modules are right roles
# =====================================================================
#
# From the main laws of a role in the low language (Main.law and Work.law of ../../shared/roles/proofs/steps.bend), with the names of the program, and
# role_right.bend. LEMMA main, LEMMA helper: what ../../Pair/make.bend makes of a program is right in the sense of Role.is_right of ../../Pair/role.bend.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Session/impl.bend as Sn
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../../shared/roles/names.bend as Nm
import ../../shared/roles/main.bend as Ma
import ../../shared/roles/worker.bend as Wo
import ../../shared/roles/proofs/names_spec.bend as Ns
import ../../shared/roles/proofs/steps.bend as Sp
import ../../shared/roles/proofs/built.bend as Bu
import ../../shared/roles/proofs/goes_paged.bend as Gp
import ../../shared/roles/proofs/valid_main.bend as Vm
import ../../shared/roles/proofs/valid_work.bend as Vw
import ../../shared/roles/proofs/valid_roles.bend as Vr
import ../../Pair/tuning.bend as Tu
import ../../Pair/body.bend as B
import ../../Pair/role.bend as Ro
import ../../Pair/make.bend as Mk
import ../spec.bend as Ws
import ../tuning.bend as Tune
import ../Model/impl.bend as W
import ../Model/host.bend as Wh
import ../Link/spec.bend as Ls
import ./role_right.bend as Rr

# the names that both sides of a program use
def names(q: Fs.Prog) -> B.Names:
  Ns.Names.law(Nm.Prog.names(q))

# the module w is a right role of the program q, which is the one of the book p
def Right(+main: Bool, +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Ro.Role.is_right(~W.Wasm.Engine, ~Word(64n), ~Wh.Wasm.Resident, ~Ws.Engine.pages, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~names, main, w, q, p)

# The role in the low language
# ----------------------------

def ends.long(+c: Rup.Source, +main: Bool, +ns: B.Names, +r: Ro.Run, +t: Ro.Talk, +max: Nat, +steps: Nat, +most: Nat, +long: Nat,
  h: Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} -> Gp.Paged(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Sp.First(~Tune.layout(), c, max, oks), t)>) ->
  Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} -> Rr.Goes(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Rr.First(c, max, oks), t)>:
  (+fuel, g) = h
  (fuel, +n => +oks => l => Gp.goes(n, r, main, True{}, fuel, long, most, ns, Rr.First(c, max, oks), t, g(n)(oks)(l)))

def ends(+c: Rup.Source, +main: Bool, +ns: B.Names, +r: Ro.Run, +t: Ro.Talk, +max: Nat,
  h: Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} -> Gp.Paged(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Sp.First(~Tune.layout(), c, max, oks), t)>>>) ->
  Rr.Ends(c, r, main, ns, t, max):
  (+steps, h1) = h
  (+most, h2) = h1
  (steps, (most, +long => ends.long(c, main, ns, r, t, max, steps, most, long, h2(long))))

def low.of(+c: Rup.Source, +main: Bool, +ns: B.Names, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>,
  a: @+n: Nat -> @+max: Nat -> Sp.Max.fits(~Tune.layout(), max) -> @+oks: List<&2, Bool> -> Gp.Paged(n, Ro.Run{q, p, i, rs}, main, Ro.Due{False{}, 0n, 0n, 0n}, ns, Sp.First(~Tune.layout(), c, max, oks), Ro.Talk.new(main, rs)),
  b: Sp.Role.ends(~Tune.layout(), c, main, ns, q, p)) ->
  Rr.Safe(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs)) &
    (@+us: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Rr.Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Rr.Ends(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs), max)):
  (+n => +max => +oks => l => m => Gp.goes(n, Ro.Run{q, p, i, rs}, main, False{}, 0n, 0n, 0n, ns, Rr.First(c, max, oks), Ro.Talk.new(main, rs), a(n)(max)((l, m))(oks)),
    +us => +tr => +max => g => l => m => ends(c, main, ns, Ro.Run{q, p, i, rs}, Ro.Talk.new(main, rs), max, b(i)(rs)(us)(tr)(max)((l, m))(g)))

def low(+c: Rup.Source, +main: Bool, +ns: B.Names, +q: Fs.Prog, +p: T.Bytes(), h: Sp.Role.safe(~Tune.layout(), c, main, ns, q, p) & Sp.Role.ends(~Tune.layout(), c, main, ns, q, p)) -> Rr.Right(c, ns, main, q, p):
  (a, b) = h
  +i => +rs => low.of(c, main, ns, q, p, i, rs, a(i)(rs), b)

# The modules
# -----------

# the source whose module w is
def Made(+m: Maybe<&2, Rup.Source>, +w: T.Bytes()) -> Data:
  Sigma<&2, &2, Rup.Source, c => K.P2({m == Some{c} : Maybe<&2, Rup.Source>}, {Ls.Source.module(c) == Some{w} : Maybe<&2, T.Bytes()>})>

def made(m: Maybe<&2, Rup.Source>, +w: T.Bytes(), e: {Maybe.bind(&2, Rup.Source, T.Bytes(), m, Ls.Source.module) == Some{w} : Maybe<&2, T.Bytes()>}) -> Made(m, w):
  match m e:
    case Some{+c} e:
      (c, ({==}, e))
    case None{} e:
      K.none.some(T.Bytes(), Made(None{}, w), w, e)

def main.of(+w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), all: Sp.Main.law(~Tune.layout(), ~Tune.limits()), +good: Sp.Run.good(~Tune.limits(), Ro.Run{q, p, Nil{}, Nil{}}),
  x: Made(Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q), w)) -> Right(True{}, w, q, p):
  (+c, y) = x
  (+e, +f) = y
  Rr.right(~names, c, Vm.Depths(~Tune.limits(), q), w, Vr.main.wasm(q, Bu.ok(~Tune.limits(), q, p, Nil{}, Nil{}, good), c, e), f, True{}, q, p, low(c, True{}, names(q), q, p, all(c)(q)(p)(good)(e)))

def helper.of(+w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), all: Sp.Work.law(~Tune.layout(), ~Tune.limits()), +good: Sp.Run.good(~Tune.limits(), Ro.Run{q, p, Nil{}, Nil{}}),
  x: Made(Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q), w)) -> Right(False{}, w, q, p):
  (+c, y) = x
  (+e, +f) = y
  Rr.right(~names, c, Vw.Depths(~Tune.limits(), q), w, Vr.worker.wasm(q, Bu.ok(~Tune.limits(), q, p, Nil{}, Nil{}, good), c, e), f, False{}, q, p, low(c, False{}, names(q), q, p, all(c)(q)(p)(good)(e)))

# LEMMA
def main(all: Sp.Main.law(~Tune.layout(), ~Tune.limits()), +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +good: Sp.Run.good(~Tune.limits(), Ro.Run{q, p, Nil{}, Nil{}}), e: {Mk.Wasm.main(q) == Some{w} : Maybe<&2, T.Bytes()>}) -> Right(True{}, w, q, p):
  main.of(w, q, p, all, good, made(Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q), w, e))

# LEMMA
def helper(all: Sp.Work.law(~Tune.layout(), ~Tune.limits()), +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +good: Sp.Run.good(~Tune.limits(), Ro.Run{q, p, Nil{}, Nil{}}), e: {Mk.Wasm.helper(q) == Some{w} : Maybe<&2, T.Bytes()>}) -> Right(False{}, w, q, p):
  helper.of(w, q, p, all, good, made(Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q), w, e))

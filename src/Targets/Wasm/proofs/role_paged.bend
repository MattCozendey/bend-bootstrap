# A role that is right on Paged is a right module
# ===============================================
#
# LEMMA right: the premise of role_right.bend from the same one on Paged (src/Targets/shared/roles/proofs/paged.bend), which SPIR-V asks for.

import Base
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../../shared/roles/proofs/state.bend as St
import ../../shared/roles/proofs/paged.bend as Pg
import ../../shared/roles/proofs/paged_cell.bend as Pc
import ../../Pair/body.bend as B
import ../../Pair/role.bend as Ro
import ../tuning.bend as Tune
import ./role_read.bend as Rd
import ./role_right.bend as Rr

def Goes(+n: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +y: St.Cell, +t: Ro.Talk) -> Type:
  Ro.Role.goes(~St.Cell, ~Pg.look, ~Pg.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, due, ns, y, t)

def Safe(+c: Rup.Source, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk) -> Type:
  @+n: Nat -> @+max: Nat -> {Nat.is_le(Rr.Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} -> Goes(n, r, main, Ro.Due{False{}, 0n, 0n, 0n}, ns, Rr.First(c, max, Nil{}), t)

def Ends(+c: Rup.Source, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +max: Nat) -> Type:
  Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> {Nat.is_le(steps, n) == True{} : Bool} -> Goes(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Rr.First(c, max, Nil{}), t)>>>

def Right(+c: Rup.Source, +ns: B.Names, +main: Bool, +q: Fs.Prog, +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> Safe(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs)) &
    (@+us: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Rr.Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Ends(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs), max))

def look.same(x: St.Cell, +a: Nat, +n: Nat) -> {Rd.Cell.look(x, a, n) == Pg.look(x, a, n) : Maybe<&2, T.Bytes()>}:
  match x:
    case St.Cell{_, Nt.State{_, _, _, _, _}}:
      {==}

def cell(+c: Rup.Source, +n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, +max: Nat, +oks: List<&2, Bool>, +t: Ro.Talk, h: Goes(n, r, main, Ro.Due{due, fuel, long, most}, ns, Rr.First(c, max, Nil{}), t)) -> Rr.Goes(n, r, main, Ro.Due{due, fuel, long, most}, ns, Rr.First(c, max, oks), t):
  Pc.goes.cell(~Rd.Cell.look, ~(+x => +a => +k => look.same(x, a, k)), n, r, main, due, fuel, long, most, ns, Rup.Source.program(~Tune.layout(), c), Nil{}, Gc.Regs.words(Gc.Start.regs(Tune.layout())), Rt.Layout.pages(Tune.layout()), max, oks, t, h)

def fuel(+c: Rup.Source, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +max: Nat, +steps: Nat, +most: Nat, +long: Nat, h: Sigma<Nat, fuel => @+n: Nat -> {Nat.is_le(steps, n) == True{} : Bool} -> Goes(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Rr.First(c, max, Nil{}), t)>) ->
  Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} -> Rr.Goes(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Rr.First(c, max, oks), t)>:
  (+f, g) = h
  (f, +n => +oks => l => cell(c, n, r, main, True{}, f, long, most, ns, max, oks, t, g(n)(l)))

def ends(+c: Rup.Source, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +max: Nat, h: Ends(c, r, main, ns, t, max)) -> Rr.Ends(c, r, main, ns, t, max):
  (+steps, h1) = h
  (+most, h2) = h1
  (steps, (most, +long => fuel(c, r, main, ns, t, max, steps, most, long, h2(long))))

def both(+c: Rup.Source, +ns: B.Names, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>,
  h: Safe(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs)) &
    (@+us: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Rr.Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Ends(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs), max))) ->
  Rr.Safe(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs)) &
    (@+us: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Rr.Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Rr.Ends(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs), max)):
  (a, b) = h
  (+n => +max => +oks => l => g => cell(c, n, Ro.Run{q, p, i, rs}, main, False{}, 0n, 0n, 0n, ns, max, oks, Ro.Talk.new(main, rs), a(n)(max)(l)(g)),
    +us => +tr => +max => e => l => g => ends(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs), max, b(us)(tr)(max)(e)(l)(g)))

# LEMMA
def right(+c: Rup.Source, +ns: B.Names, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), h: Right(c, ns, main, q, p)) -> Rr.Right(c, ns, main, q, p):
  +i => +rs => both(c, ns, main, q, p, i, rs, h(i)(rs))

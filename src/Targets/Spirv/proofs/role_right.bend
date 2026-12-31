# A right role in the low language is a right SPIR-V program
# ==========================================================
#
# LEMMA right: when the program of a source is a right role in the low language, with new answers of the host in each step (paged.bend), from its start on any memory
# with enough pages (P3 or P4) and with one fuel for all drivers of a size (P5), its SPIR-V program is a right role (Role.is_right). With fewer
# pages, or when the driver refuses the program, it gives up in its first step.

import Base
import ../../../Shared/order.bend as O
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Shared/proofs/lin.bend as Li
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rp
import ../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../../shared/roles/proofs/state.bend as St
import ../../shared/roles/proofs/paged.bend as Pg
import ../../shared/roles/proofs/goes_slot.bend as Gs
import ../../Pair/Model/host.bend as H
import ../../Pair/body.bend as B
import ../../Pair/role.bend as Ro
import ../spec.bend as Spec
import ../tuning.bend as Tune
import ../Model/impl.bend as Sv
import ../Model/host.bend as Sh
import ../Machine/proofs/host/law.bend as Lw
import ../Machine/proofs/host/serve.bend as Sr
import ../Machine/proofs/host/slice.bend as Sc
import ../Link/spec.bend as Ls
import ../Link/proofs/session.bend as Ss
import ../Link/proofs/boot.bend as Bt
import ../Link/proofs/rel.bend as Re
import ../Link/proofs/decode_prog.bend as De
import ./role_step.bend as Rs
import ./role_goes.bend as Rg

# The start of the role
# ---------------------

# the state before the first step. The answers do not count: each step gets its own
def First(+c: Rp.Source, +max: Nat) -> St.Cell:
  St.Cell{Rp.Source.program(~Tune.layout(), c), Gc.Start.state(Tune.layout(), max, Nil{})}

def Goes(+n: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +y: St.Cell, +t: Ro.Talk) -> Type:
  Ro.Role.goes(~St.Cell, ~Pg.look, ~Pg.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, due, ns, y, t)

def Spirv(+n: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +x: Rs.Res(), +t: Ro.Talk) -> Type:
  Ro.Role.goes(~Rs.Res(), ~Sh.Spirv.read, ~Rg.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, due, ns, x, t)

def Pages() -> Nat:
  Rt.Start.pages(~Tune.layout())

# the most pages of a driver of m pages
def Most(+m: Word(64n)) -> Nat:
  U32.to_nat(Sv.Spirv.most(m))

def max.fits(+m: Word(64n)) -> {Nat.is_le(Most(m), U32.to_nat(Gc.Pages.most())) == True{} : Bool}:
  K.lt.weak(Most(m), U32.to_nat(Gc.Pages.most()), (%Na.lt.to(Sv.Spirv.most(m), Gc.Pages.most()) : {_ == True{} : Bool}; De.most.lt65536(m)))

# Enough pages
# ------------

def goes.enough(+c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +ns: B.Names, +m: Word(64n), +grows: Sr.Grows(), +ts: List<&2, Sv.Spirv.Round>, +groups: Word(16n), +os: List<&2, Nat>, +t: Ro.Talk, +k: Ss.CompiledProg(c, ds, w), +ft: Rs.Fits(due, fx, fy, c),
  g: Goes(n, r, main, Ro.Due{due, fy, long, most}, ns, First(c, Most(m)), t)) -> Spirv(n, r, main, Ro.Due{due, fx, long, most}, ns, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, True{}, ts, groups, os}}, t):
  Gs.goes.slot(~Rs.Res(), ~St.Cell, ~Rg.Rel, ~Sh.Spirv.read, ~Pg.look, ~Rg.drive, ~Pg.drive,
    ~(+d => +a => +b => +l => +x => +y => +z => +p => +q => +o => e => Rg.reads(d, a, b, l, x, y, z, p, q, o, e)),
    ~(+on => +d => +a => +b => +l => +x => +y => +z => +live => +mapped => fair => far => +f => +bs => +mo => met => Rg.steps(on, d, a, b, l, x, y, z, live, mapped, fair, far, f, bs, mo, met)),
    n, r, main, False{}, due, fx, fy, long, most, ns, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, True{}, ts, groups, os}}, First(c, Most(m)),
    (c, (ds, (w, (m, (grows, (ts, (groups, (os, (Nil{}, ({==}, ({==}, (k, ft)))))))))))), t, g)

# A driver that gives up
# ----------------------

# the fuel in which it does
def Quick() -> Nat:
  Lw.Bound(Nu.n48(), O.Page.never())

def quick(due: Bool, +f: Nat, +long: Nat, +mo: Nat, +n: Nat, h: Ro.Due.is_met(Ro.Due{due, Quick(), long, mo}, f, n)) -> Rs.Time(due, Quick(), f):
  match due:
    case True{}:
      K.and.l(Nat.is_le(Quick(), f), Nat.is_le(n, long), h)
    case False{}:
      Unit{}

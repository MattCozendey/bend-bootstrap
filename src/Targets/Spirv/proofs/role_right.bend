# A right role in the low language is a right SPIR-V program
# ==========================================================
#
# LEMMA right: when the program of a source is a right role in the low language, with new answers of the host in each step (paged.bend), from its start on any memory
# with enough pages (P3 or P4) and with one fuel for all drivers of a size (P5), its SPIR-V program is a right role (Role.is_right). With fewer
# pages, or when the driver refuses the program, it gives up in its first step.
# Both sides of a role exchange copies here (gives and takes are Reach.never, the window is local): only such links are shipped.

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
import ../Model/shared/memory.bend as Mm
import ../Machine/proofs/host/model.bend as Md
import ../Link/impl.bend as Lk
import ../Code/impl.bend as Cd
import ../../shared/place.bend as Pl
import ../../shared/label.bend as Lb
import ../Machine/proofs/host/law.bend as Lw
import ../Machine/proofs/host/serve.bend as Sr
import ../Machine/proofs/host/slice.bend as Sc
import ../Link/spec.bend as Ls
import ../Shader/proofs/lane.bend as L
import ../Link/proofs/session.bend as Ss
import ../Link/proofs/boot.bend as Bt
import ../Link/proofs/rel.bend as Re
import ../Link/proofs/decode_prog.bend as De
import ./role_step.bend as Rs
import ../Machine/impl.bend as Ma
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

# It does in Lw.Bound(Nu.n48(), O.Page.never()) steps.

# the boot of a module on too few pages
def few.boot(+top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +linked: List<&2, U32>, +regs: List<&2, Nt.Wd>, +due: Bool, +i: Nat, +f: Nat, +m: Word(64n), +grows: Sr.Grows(), +ts: List<&2, Sv.Spirv.Round>, +groups: Word(16n), +os: List<&2, Nat>, +bs: T.Bytes(), +t: Rs.Time(due, Lw.Bound(Nu.n48(), O.Page.never()), f), +el: {Nat.is_le(Pages(), Most(m)) == False{} : Bool}, h: Bt.BootEither.of(regs, Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), turn, U32.to_nat(Sv.Spirv.most(m)), Nil{}, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), [bs], Nil{}, Sv.Spirv.most(m))) ->
  Rg.Ended(due, Sc.Adv(i, f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), Rg.Group(groups), Sv.Spirv.most(m)), Rs.Here(List.length(&2, U32, Ma.Machine.words()), Rg.Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs))):
  match h:
    case Inl{hoom}:
      Rg.boot.none(top, linked, due, i, f, m, grows, ts, groups, os, bs, t, hoom)
    case Inr{Tuple{_, Tuple{_, Tuple{+mb, Tuple{_, Tuple{_, Tuple{_, Tuple{+z1, Tuple{_, Tuple{_, Tuple{+inv, _}}}}}}}}}}}:
      K.ft(Rg.Ended(due, Sc.Adv(i, f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), Rg.Group(groups), Sv.Spirv.most(m)), Rs.Here(List.length(&2, U32, Ma.Machine.words()), Rg.Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs))), Equal.trans(Bool, True{}, Nat.is_le(Pages(), Most(m)), False{}, Equal.sym(Bool, Nat.is_le(Pages(), Most(m)), True{},
        Ss.boot.pages.le(regs, Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), Most(m), mb, Sv.Spirv.most(m), De.most.lt65536(m), inv, Ss.size_most.to.bound(mb, 1, Sv.Spirv.most(m), De.most.lt65536(m), z1))), el))

def few.at(+c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +due: Bool, +i: Nat, +f: Nat, +m: Word(64n), +grows: Sr.Grows(), ok: Bool, +ts: List<&2, Sv.Spirv.Round>, +groups: Word(16n), +os: List<&2, Nat>, +bs: T.Bytes(), +t: Rs.Time(due, Lw.Bound(Nu.n48(), O.Page.never()), f), +el: {(ok && Nat.is_le(Pages(), Most(m))) == False{} : Bool}, h: Ss.CompiledProg(c, ds, w)) ->
  Rg.Ended(due, Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, ok, ts, groups, os}}, bs)):
  match ok h:
    case False{} Tuple{+regs, Tuple{+top, Tuple{+ps, Tuple{+ls, Tuple{+linked, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ew, Tuple{+hf, _}}}}}}}}}}}}}}}:
      %Equal.sym(Sc.Slice(), Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, False{}, ts, groups, os}}, bs), Sc.Ends(Oc.Outcome.refused{}), Rg.opened(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), w, i, f, False{}, m, grows, ts, groups, os, bs, ew, hf)) : Rg.Ended(due, _)
      Inl{{==}}
    case True{} Tuple{+regs, Tuple{+top, Tuple{+ps, Tuple{+ls, Tuple{+linked, Tuple{+eregs, Tuple{_, Tuple{+hl, Tuple{+turn, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ew, Tuple{+hf, Tuple{_, Tuple{+t24, Tuple{+p1, _}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Sc.Slice(), Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, True{}, ts, groups, os}}, bs), Sc.Adv(i, f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), Rg.Group(groups), Sv.Spirv.most(m)), Rs.Here(List.length(&2, U32, Ma.Machine.words()), Rg.Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs)), Rg.opened(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), w, i, f, True{}, m, grows, ts, groups, os, bs, ew, hf)) : Rg.Ended(due, _)
      few.boot(top, ps, ls, turn, linked, regs, due, i, f, m, grows, ts, groups, os, bs, t, el, Rg.boot.of(c, top, ps, ls, turn, linked, regs, eregs, m, grows, ts, groups, os, bs, hl, t24, p1, hf))

# whether the driver takes the program and has the pages
def Holds(d: Sv.Spirv.Driver) -> Bool:
  match d:
    case Sv.Spirv.Driver{m, _, ok, _, _, _}:
      ok && Nat.is_le(Pages(), Most(m))

# with a fuel qk that has the steps of the boot
def quick.of(+qk: Nat, +due: Bool, +f: Nat, +long: Nat, +mo: Nat, +n: Nat, hq: Rs.Time(due, Lw.Bound(Nu.n48(), O.Page.never()), qk), h: Ro.Due.is_met(Ro.Due{due, qk, long, mo}, f, n)) -> Rs.Time(due, Lw.Bound(Nu.n48(), O.Page.never()), f):
  match due:
    case True{}:
      K.le.trans(Lw.Bound(Nu.n48(), O.Page.never()), qk, f, hq, K.and.l(Nat.is_le(qk, f), Nat.is_le(n, long), h))
    case False{}:
      Unit{}

def goes.few(+qk: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +hq: Rs.Time(due, Lw.Bound(Nu.n48(), O.Page.never()), qk), +long: Nat, +mo: Nat, +ns: B.Names, d: Sv.Spirv.Driver, +t: Ro.Talk, +k: Ss.CompiledProg(c, ds, w), +el: {Holds(d) == False{} : Bool}) -> Spirv(1n+n, r, main, Ro.Due{due, qk, long, mo}, ns, Sh.Spirv.Resident.new{w, d}, t):
  match d:
    case Sv.Spirv.Driver{+m, +grows, +ok, +ts, +groups, +os}:
      +x : Rs.Res() = Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, ok, ts, groups, os}}
      Gs.goes.short(~Rs.Res(), ~Sh.Spirv.read, ~Rg.drive, n, r, main, due, qk, long, mo, ns, x, t,
        +live => +mapped => fair => far => +f => +bs => met =>
          %Equal.sym(Sc.Slice(), Rg.drive(live, mapped, f, x, bs), Sh.Spirv.drive(Gs.Slot(Pg.Live.slot(live)), Sh.Spirv.Window.local{}, f, x, bs), Rg.free(live, mapped, f, x, bs, fair, far)) : Rg.Ended(due, _)
          few.at(c, ds, w, due, Pg.Live.slot(live), f, m, grows, ok, ts, groups, os, bs, quick.of(qk, due, f, long, mo, Ro.size(bs), hq, met), el, k))

# Any driver
# ----------

# P3 and P4 of the role in the low language, for the run r
def Safe(+c: Rp.Source, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk) -> Type:
  @+n: Nat -> @+max: Nat -> {Nat.is_le(Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} -> Goes(n, r, main, Ro.Due{False{}, 0n, 0n, 0n}, ns, First(c, max), t)

# P5, on a memory of at most max pages
def Ends(+c: Rp.Source, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +max: Nat) -> Type:
  Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> {Nat.is_le(steps, n) == True{} : Bool} -> Goes(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, First(c, max), t)>>>

def Driver.max(d: Sv.Spirv.Driver) -> Nat:
  match d:
    case Sv.Spirv.Driver{+m, _, _, _, _, _}:
      Most(m)

def goes.of(+c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +mo: Nat, +ns: B.Names, d: Sv.Spirv.Driver, +t: Ro.Talk, +k: Ss.CompiledProg(c, ds, w), +ft: Rs.Fits(due, fx, fy, c), +el: {Holds(d) == True{} : Bool},
  g: {Nat.is_le(Pages(), Driver.max(d)) == True{} : Bool} -> Goes(n, r, main, Ro.Due{due, fy, long, mo}, ns, First(c, Driver.max(d)), t)) -> Spirv(n, r, main, Ro.Due{due, fx, long, mo}, ns, Sh.Spirv.Resident.new{w, d}, t):
  match d:
    case Sv.Spirv.Driver{+m, +grows, True{}, +ts, +groups, +os}:
      goes.enough(c, ds, w, n, r, main, due, fx, fy, long, mo, ns, m, grows, ts, groups, os, t, k, ft, g(el))
    case Sv.Spirv.Driver{+m, +grows, False{}, +ts, +groups, +os}:
      K.ft(Spirv(n, r, main, Ro.Due{due, fx, long, mo}, ns, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, False{}, ts, groups, os}}, t), Equal.sym(Bool, False{}, True{}, el))

def driver.fits(d: Sv.Spirv.Driver) -> {Nat.is_le(Driver.max(d), U32.to_nat(Gc.Pages.most())) == True{} : Bool}:
  match d:
    case Sv.Spirv.Driver{+m, _, _, _, _, _}:
      max.fits(m)

def idle(main: Bool, +t: Ro.Talk) -> {(Bool.not(main) || Bool.not(False{}) || Ro.Talk.is_over(t)) == True{} : Bool}:
  match main:
    case True{}:
      {==}
    case False{}:
      {==}

def safe.at(b: Bool, n: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +k: Ss.CompiledProg(c, ds, w), h: Safe(c, r, main, ns, t), +d: Sv.Spirv.Driver, +e: {Holds(d) == b : Bool}) ->
  Spirv(n, r, main, Ro.Due{False{}, 0n, 0n, 0n}, ns, Sh.Spirv.Resident.new{w, d}, t):
  match b n:
    case True{} +j:
      goes.of(c, ds, w, j, r, main, False{}, 0n, 0n, 0n, 0n, ns, d, t, k, Unit{}, e, l => h(j)(Driver.max(d))(l)(driver.fits(d)))
    case False{} 0n:
      idle(main, t)
    case False{} 1n+(+j):
      goes.few(0n, c, ds, w, j, r, main, False{}, Unit{}, 0n, 0n, ns, d, t, k, e)

# a role that is due
def due.at(b: Bool, n: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +fx: Nat, +fy: Nat, +long: Nat, +mo: Nat, +ns: B.Names, +t: Ro.Talk, +k: Ss.CompiledProg(c, ds, w), +ft: Rs.Fits(True{}, fx, fy, c), +hq: Rs.Time(True{}, Lw.Bound(Nu.n48(), O.Page.never()), fx), +d: Sv.Spirv.Driver, +e: {Holds(d) == b : Bool},
  +l: {Nat.is_le(1n, n) == True{} : Bool}, g: {Nat.is_le(Pages(), Driver.max(d)) == True{} : Bool} -> Goes(n, r, main, Ro.Due{True{}, fy, long, mo}, ns, First(c, Driver.max(d)), t)) -> Spirv(n, r, main, Ro.Due{True{}, fx, long, mo}, ns, Sh.Spirv.Resident.new{w, d}, t):
  match b n:
    case True{} +j:
      goes.of(c, ds, w, j, r, main, True{}, fx, fy, long, mo, ns, d, t, k, ft, e, g)
    case False{} 0n:
      K.ff(Spirv(0n, r, main, Ro.Due{True{}, fx, long, mo}, ns, Sh.Spirv.Resident.new{w, d}, t), l)
    case False{} 1n+(+j):
      goes.few(fx, c, ds, w, j, r, main, True{}, hq, long, mo, ns, d, t, k, e)

# what the program owes for P5, on the drivers of the size z
def Ends.of(+w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +z: Spec.Size) -> Type:
  Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> @+d: Sv.Spirv.Driver -> {Nat.is_le(steps, n) == True{} : Bool} -> {Spec.Size.of(d) == z : Spec.Size} ->
    Spirv(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Sh.Spirv.Resident.new{w, d}, t)>>>

def Size.max(z: Spec.Size) -> Nat:
  match z:
    case Spec.Size{+m, _}:
      Most(m)

def size.max(d: Sv.Spirv.Driver, +z: Spec.Size, e: {Spec.Size.of(d) == z : Spec.Size}) -> {Driver.max(d) == Size.max(z) : Nat}:
  match d:
    case Sv.Spirv.Driver{+m, _, _, _, +k, _}:
      Equal.cong(Spec.Size, Nat, x => Size.max(x), Spec.Size{m, k}, z, e)

def size.fits(z: Spec.Size) -> {Nat.is_le(Size.max(z), U32.to_nat(Gc.Pages.most())) == True{} : Bool}:
  match z:
    case Spec.Size{+m, _}:
      max.fits(m)

# a fuel of the host for the fuel fy of the low language, and for the boot
def Paid(+c: Rp.Source, +fy: Nat, +fx: Nat) -> Data:
  K.P2(Rs.Fits(True{}, fx, fy, c), Rs.Time(True{}, Lw.Bound(Nu.n48(), O.Page.never()), fx))

def paid.of(+c: Rp.Source, +fy: Nat, +fx: Nat, +e: {Rs.Cost(c, fy) == fx : Nat}) -> Paid(c, fy, fx):
  ((%e : L.Le(Rs.Cost(c, fy), _); K.le.refl(Rs.Cost(c, fy))),
    (%e : L.Le(Lw.Bound(Nu.n48(), O.Page.never()), _); Rg.boot.cost(c, fy)))

def paid(+c: Rp.Source, +fy: Nat) -> &fx: Nat -> Paid(c, fy, fx):
  (Rs.Cost(c, fy), paid.of(c, fy, Rs.Cost(c, fy), {==}))

# a use of the pages of d for those of z
def big.goes(+c: Rp.Source, +n: Nat, +r: Ro.Run, +main: Bool, +fy: Nat, +long: Nat, +mo: Nat, +ns: B.Names, +t: Ro.Talk, +d: Sv.Spirv.Driver, +z: Spec.Size, +e: {Spec.Size.of(d) == z : Spec.Size}, g: Goes(n, r, main, Ro.Due{True{}, fy, long, mo}, ns, First(c, Size.max(z)), t)) -> Goes(n, r, main, Ro.Due{True{}, fy, long, mo}, ns, First(c, Driver.max(d)), t):
  %Equal.sym(Nat, Driver.max(d), Size.max(z), size.max(d, z, e)) : Goes(n, r, main, Ro.Due{True{}, fy, long, mo}, ns, First(c, _), t)
  g

def big.at(+c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +z: Spec.Size, +k: Ss.CompiledProg(c, ds, w), +steps: Nat, +most: Nat, +long: Nat, +fy: Nat, a: &fx: Nat -> Paid(c, fy, fx),
  g: @+n: Nat -> {Nat.is_le(steps, n) == True{} : Bool} -> Goes(n, r, main, Ro.Due{True{}, fy, long, most}, ns, First(c, Size.max(z)), t)) ->
  Sigma<Nat, fuel => @+n: Nat -> @+d: Sv.Spirv.Driver -> {Nat.is_le(1n+steps, n) == True{} : Bool} -> {Spec.Size.of(d) == z : Spec.Size} -> Spirv(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Sh.Spirv.Resident.new{w, d}, t)>:
  (+fx, (+ft, +hq)) = a
  (fx, +n => +d => +l => +e => due.at(Holds(d), n, c, ds, w, r, main, fx, fy, long, most, ns, t, k, ft, hq, d, {==}, K.le.trans(1n, 1n+steps, n, K.le.of_zero(steps), l),
    _ => big.goes(c, n, r, main, fy, long, most, ns, t, d, z, e, g(n)(K.le.trans(steps, 1n+steps, n, K.le.succ(steps, steps, K.le.refl(steps)), l)))))

def big.fuel(+c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +z: Spec.Size, +k: Ss.CompiledProg(c, ds, w), +steps: Nat, +most: Nat, +long: Nat,
  h: Sigma<Nat, fuel => @+n: Nat -> {Nat.is_le(steps, n) == True{} : Bool} -> Goes(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, First(c, Size.max(z)), t)>) ->
  Sigma<Nat, fuel => @+n: Nat -> @+d: Sv.Spirv.Driver -> {Nat.is_le(1n+steps, n) == True{} : Bool} -> {Spec.Size.of(d) == z : Spec.Size} -> Spirv(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Sh.Spirv.Resident.new{w, d}, t)>:
  (+fy, g) = h
  big.at(c, ds, w, r, main, ns, t, z, k, steps, most, long, fy, paid(c, fy), g)

def ends.big(+c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +z: Spec.Size, +k: Ss.CompiledProg(c, ds, w), h: Ends(c, r, main, ns, t, Size.max(z))) -> Ends.of(w, r, main, ns, t, z):
  (+steps, h1) = h
  (+most, h2) = h1
  (1n+steps, (most, +long => big.fuel(c, ds, w, r, main, ns, t, z, k, steps, most, long, h2(long))))

def closed(ok: Bool, +b: Bool, h: {b == False{} : Bool}) -> {(ok && b) == False{} : Bool}:
  match ok:
    case True{}:
      h
    case False{}:
      {==}

def small.of(d: Sv.Spirv.Driver, h: {Nat.is_le(Pages(), Driver.max(d)) == False{} : Bool}) -> {Holds(d) == False{} : Bool}:
  match d:
    case Sv.Spirv.Driver{+m, _, +ok, _, _, _}:
      closed(ok, Nat.is_le(Pages(), Most(m)), h)

def small(+d: Sv.Spirv.Driver, +z: Spec.Size, +e: {Spec.Size.of(d) == z : Spec.Size}, +el: {Nat.is_le(Pages(), Size.max(z)) == False{} : Bool}) -> {Holds(d) == False{} : Bool}:
  small.of(d, (%Equal.sym(Nat, Driver.max(d), Size.max(z), size.max(d, z, e)) : {Nat.is_le(Pages(), _) == False{} : Bool}; el))

def few.steps(n: Nat, +fx: Nat, +hq: Rs.Time(True{}, Lw.Bound(Nu.n48(), O.Page.never()), fx), +c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +long: Nat, +ns: B.Names, +t: Ro.Talk, +k: Ss.CompiledProg(c, ds, w), +d: Sv.Spirv.Driver, +e: {Holds(d) == False{} : Bool}, l: {Nat.is_le(1n, n) == True{} : Bool}) ->
  Spirv(n, r, main, Ro.Due{True{}, fx, long, 0n}, ns, Sh.Spirv.Resident.new{w, d}, t):
  match n:
    case 0n:
      K.ff(Spirv(0n, r, main, Ro.Due{True{}, fx, long, 0n}, ns, Sh.Spirv.Resident.new{w, d}, t), l)
    case 1n+(+j):
      goes.few(fx, c, ds, w, j, r, main, True{}, hq, long, 0n, ns, d, t, k, e)

def few.fuel(+c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +z: Spec.Size, +k: Ss.CompiledProg(c, ds, w), +long: Nat, +el: {Nat.is_le(Pages(), Size.max(z)) == False{} : Bool}, a: &fx: Nat -> Paid(c, 0n, fx)) ->
  Sigma<Nat, fuel => @+n: Nat -> @+d: Sv.Spirv.Driver -> {Nat.is_le(1n, n) == True{} : Bool} -> {Spec.Size.of(d) == z : Spec.Size} -> Spirv(n, r, main, Ro.Due{True{}, fuel, long, 0n}, ns, Sh.Spirv.Resident.new{w, d}, t)>:
  (+fx, (_, +hq)) = a
  (fx, +n => +d => l => +e => few.steps(n, fx, hq, c, ds, w, r, main, long, ns, t, k, d, small(d, z, e, el), l))

# b: whether the pages of the size are enough
def ends.of(b: Bool, +c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +z: Spec.Size, +k: Ss.CompiledProg(c, ds, w), +el: {Nat.is_le(Pages(), Size.max(z)) == b : Bool},
  h: {Nat.is_le(Pages(), Size.max(z)) == True{} : Bool} -> Ends(c, r, main, ns, t, Size.max(z))) -> Ends.of(w, r, main, ns, t, z):
  match b:
    case True{}:
      ends.big(c, ds, w, r, main, ns, t, z, k, h(el))
    case False{}:
      (1n, (0n, +long => few.fuel(c, ds, w, r, main, ns, t, z, k, long, el, paid(c, 0n))))

# The law
# -------

# what a role in the low language owes (P3 or P4, and P5)
def Right(+c: Rp.Source, +ns: B.Names, +main: Bool, +q: Fs.Prog, +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> Safe(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs)) &
    (@+us: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Ends(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs), max))

def right.of(~names: Fs.Prog -> B.Names, +c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +k: Ss.CompiledProg(c, ds, w),
  h: Safe(c, Ro.Run{q, p, i, rs}, main, names(q), Ro.Talk.new(main, rs)) &
    (@+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Ends(c, Ro.Run{q, p, i, rs}, main, names(q), Ro.Talk.new(main, rs), max))) ->
  (@+n: Nat -> @+d: Sv.Spirv.Driver -> Spirv(n, Ro.Run{q, p, i, rs}, main, Ro.Due{False{}, 0n, 0n, 0n}, names(q), Sh.Spirv.resident(w, d), Ro.Talk.new(main, rs))) &
    (@+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+z: Spec.Size -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> Ends.of(w, Ro.Run{q, p, i, rs}, main, names(q), Ro.Talk.new(main, rs), z)):
  (a, b) = h
  (+n => +d => safe.at(Holds(d), n, c, ds, w, Ro.Run{q, p, i, rs}, main, names(q), Ro.Talk.new(main, rs), k, a, d, {==}),
    +ns => +tr => +z => g => ends.of(Nat.is_le(Pages(), Size.max(z)), c, ds, w, Ro.Run{q, p, i, rs}, main, names(q), Ro.Talk.new(main, rs), z, k, {==}, el => b(ns)(tr)(Size.max(z))(g)(el)(size.fits(z))))

# LEMMA
def right(~names: Fs.Prog -> B.Names, +c: Rp.Source, +ds: List<&2, Nat>, +most: U32, +w: T.Bytes(), +valid: {Nt.Program.is_valid(Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, +made: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, T.Bytes()>}, +main: Bool, +q: Fs.Prog, +p: T.Bytes(),
  h: Right(c, names(q), main, q, p)) -> Ro.Role.is_right(~Sv.Spirv.Driver, ~Spec.Size, ~Sh.Spirv.Resident, ~Spec.Size.of, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Rg.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~names, main, w, q, p):
  +i => +rs => right.of(~names, c, ds, w, main, q, p, i, rs, Ss.compiled.prog.of(c, ds, most, w, valid, made), h(i)(rs))

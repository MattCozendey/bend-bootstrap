# Both roles of a pair are right
# ==============================
#
# What Pair.is_role (../nest.bend) and the link ask for of the programs of make.bend: Role.is_right for main and for the helper, with ONE names function
# (../names.bend), both with the reach Never. It rests on the laws Main.law and Work.law of the low language (steps.bend), which are premises here. The same laws
# serve WASM and SPIR-V: the two targets have the same layout and the same limits.
#
# FACT wasm.main, wasm.helper, spirv.helper: they come out.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Session/impl.bend as Sn
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../../shared/roles/main.bend as Ma
import ../../shared/roles/worker.bend as Wo
import ../../shared/roles/proofs/steps.bend as Sp
import ../../shared/roles/proofs/valid_main.bend as Vm
import ../../shared/roles/proofs/valid_work.bend as Vw
import ../../shared/roles/proofs/valid_roles.bend as Vr
import ../../Wasm/tuning.bend as Wt
import ../../Wasm/spec.bend as Ws
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../../Wasm/Link/spec.bend as Ls
import ../../Wasm/proofs/role_plain.bend as Rp
import ../../Wasm/proofs/role_right.bend as Rr
import ../../Spirv/tuning.bend as St
import ../../Spirv/spec.bend as Ss
import ../../Spirv/Model/impl.bend as S
import ../../Spirv/Model/host.bend as Sh
import ../../Spirv/proofs/role_goes.bend as Sg
import ../../Spirv/Link/spec.bend as Lp
import ../../Spirv/Build/impl.bend as Sb
import ../../Spirv/proofs/role_right.bend as Rs
import ../../shared/roles/slots.bend as Sl
import ../../shared/roles/proofs/valid_fine.bend as F
import ../../shared/roles/proofs/cut_ok.bend as Ck
import ../../../Compiler/Select/proofs/valid.bend as V
import ../../../Compiler/proofs/core.bend as Co
import ../../Wasm/Link/proofs/session_of.bend as So
import ../../Spirv/Link/proofs/session.bend as QSs
import ../../Wasm/Link/proofs/linked.bend as Lk0
import ../tuning.bend as Pt
import ../body.bend as B
import ../role.bend as Ro
import ../make.bend as M
import ../names.bend as Na
import ./make_homes.bend as Mh
import ./prog_ok.bend as Po

def MB() -> Data:
  Maybe<&2, T.Bytes()>

def MS() -> Data:
  Maybe<&2, Rup.Source>

# What each role owes
# -------------------

def Wasm.role(+main: Bool, +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Ro.Role.is_right(~W.Wasm.Engine, ~Word(64n), ~Wh.Wasm.Resident, ~Ws.Engine.pages, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~Na.Prog.names, main, w, q, p)

# the size of a driver has its groups, too (Size of ../right.bend and of the ordinary law). The window is the one of ../instances.bend
def Spirv.role(+w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Ro.Role.is_right(~S.Spirv.Driver, ~Ss.Size, ~Sh.Spirv.Resident, ~Ss.Size.of, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Sg.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~Na.Prog.names, False{}, w, q, p)

def Spirv.is_helper() -> Type:
  @+n: Nat -> @+p: T.Bytes() -> @+ds: List<&2, Bk.Def> -> @+read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>} -> @+few: {Bd.Bytes.are_few(p, 0) == True{} : Bool} ->
  @+b: T.Bytes() -> @+made: {M.Spirv.helper(M.Book.prog(n, ds)) == Some{b} : MB()} -> Sp.Work.law(~St.layout(), ~St.limits()) -> Spirv.role(b, M.Book.prog(n, ds), p)

# The program is the one of the book
# ----------------------------------

def ok(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) -> {Fs.Prog.is_ok(M.Book.prog(n, ds)) == True{} : Bool}:
  %Equal.sym(Fs.Prog, M.Book.prog(n, ds), Bp.Book.prog(~Wt.limits(), n, ds, Mh.The.homes(n, ds)), Mh.book.prog(n, ds)) : {Fs.Prog.is_ok(_) == True{} : Bool}
  Po.is_ok(n, ds, Mh.The.homes(n, ds), Mh.book.ok(n, ds), p, read, few)

def good(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +ap: V.T(Ck.Apart(M.Book.prog(n, ds)))) -> Sp.Run.good(~Wt.limits(), Ro.Run{M.Book.prog(n, ds), p, Nil{}, Nil{}}):
  (n, (ds, (Mh.The.homes(n, ds), (read, (Mh.book.ok(n, ds), (Mh.book.prog(n, ds), (ok(n, p, ds, read, few), ap)))))))

# the source of a role that was made
def Made(-c: MS(), -w: T.Bytes()) -> Type:
  Sigma<Rup.Source, src => {c == Some{src} : MS()} & {Ls.Source.module(src) == Some{w} : MB()}>

def made(c: MS(), -w: T.Bytes(), e: {Maybe.bind(&2, Rup.Source, T.Bytes(), c, Ls.Source.module) == Some{w} : MB()}) -> Made(c, w):
  match c:
    case Some{+src}: (src, ({==}, e))
    case None{}: K.none.some(T.Bytes(), Made(None{}, w), w, e)

# From the low language to WASM
# -----------------------------

def fits(+max: Nat, l: {Nat.is_le(Rr.Pages(), max) == True{} : Bool}, u: {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool}) -> Sp.Max.fits(~Wt.layout(), max):
  (l, u)

def Safe(+src: Rup.Source, +main: Bool, +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Sp.Role.safe(~Wt.layout(), src, main, Na.Prog.names(q), q, p)

def Ends(+src: Rup.Source, +main: Bool, +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Sp.Role.ends(~Wt.layout(), src, main, Na.Prog.names(q), q, p)

def Runs(+src: Rup.Source, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +max: Nat) -> Type:
  Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} ->
    Sp.Goes(n, Ro.Run{q, p, i, rs}, main, Ro.Due{True{}, fuel, long, most}, Na.Prog.names(q), Sp.First(~Wt.layout(), src, max, oks), Ro.Talk.new(main, rs))>>>

def Fueled(+src: Rup.Source, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +max: Nat, +steps: Nat, +most: Nat, +long: Nat) -> Type:
  Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} ->
    Sp.Goes(n, Ro.Run{q, p, i, rs}, main, Ro.Due{True{}, fuel, long, most}, Na.Prog.names(q), Sp.First(~Wt.layout(), src, max, oks), Ro.Talk.new(main, rs))>

def long.plain(+src: Rup.Source, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +max: Nat, +steps: Nat, +most: Nat, +long: Nat, h: Fueled(src, main, q, p, i, rs, max, steps, most, long)) ->
  Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} ->
    Rr.Goes(n, Ro.Run{q, p, i, rs}, main, Ro.Due{True{}, fuel, long, most}, Na.Prog.names(q), Rr.First(src, max, oks), Ro.Talk.new(main, rs))>:
  (+fuel, g) = h
  (fuel, +n => +oks => l => Rp.goes.plain(n, Ro.Run{q, p, i, rs}, main, True{}, fuel, long, most, Na.Prog.names(q), Rr.First(src, max, oks), Ro.Talk.new(main, rs), g(n)(oks)(l)))

def ends.plain(+src: Rup.Source, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +max: Nat, h: Runs(src, main, q, p, i, rs, max)) ->
  Rr.Ends(src, Ro.Run{q, p, i, rs}, main, Na.Prog.names(q), Ro.Talk.new(main, rs), max):
  (+steps, h1) = h
  (+most, h2) = h1
  (steps, (most, +long => long.plain(src, main, q, p, i, rs, max, steps, most, long, h2(long))))

def low(+src: Rup.Source, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, h: Safe(src, main, q, p) & Ends(src, main, q, p)) ->
  Rr.Safe(src, Ro.Run{q, p, i, rs}, main, Na.Prog.names(q), Ro.Talk.new(main, rs)) &
    (@+us: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Rr.Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Rr.Ends(src, Ro.Run{q, p, i, rs}, main, Na.Prog.names(q), Ro.Talk.new(main, rs), max)):
  (a, b) = h
  (+n => +max => +oks => l => u => Rp.goes.plain(n, Ro.Run{q, p, i, rs}, main, False{}, 0n, 0n, 0n, Na.Prog.names(q), Rr.First(src, max, oks), Ro.Talk.new(main, rs), a(i)(rs)(n)(max)(fits(max, l, u))(oks)),
    +us => +tr => +max => g => l => u => ends.plain(src, main, q, p, i, rs, max, b(i)(rs)(us)(tr)(max)(fits(max, l, u))(g)))

# right.of of the two role_right.bend, with the names as a value. As a template they need more memory: 4074 MB against 3474 for the main alone. With all
# three roles this file still needs 4066 MB (small book)

def wasm.plain(+ns0: B.Names, +c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +k: Rr.Known(c, ds, w),
  h: Rr.Safe(c, Ro.Run{q, p, i, rs}, main, ns0, Ro.Talk.new(main, rs)) &
    (@+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Rr.Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Rr.Ends(c, Ro.Run{q, p, i, rs}, main, ns0, Ro.Talk.new(main, rs), max))) ->
  (@+n: Nat -> @+d: W.Wasm.Engine -> Rr.Wasm(n, Ro.Run{q, p, i, rs}, main, Ro.Due{False{}, 0n, 0n, 0n}, ns0, Wh.Wasm.resident(w, d), Ro.Talk.new(main, rs))) &
    (@+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Word(64n) -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> Rr.Ends.of(w, Ro.Run{q, p, i, rs}, main, ns0, Ro.Talk.new(main, rs), m)):
  (a, b) = h
  (+n => +d => Rr.safe.at(Rr.Holds(d), n, c, ds, w, Ro.Run{q, p, i, rs}, main, ns0, Ro.Talk.new(main, rs), k, a, d, {==}),
    +ns => +tr => +m => g => Rr.ends.of(Nat.is_le(Rr.Pages(), So.Most(m)), c, ds, w, Ro.Run{q, p, i, rs}, main, ns0, Ro.Talk.new(main, rs), m, k, {==}, el => b(ns)(tr)(So.Most(m))(g)(el)(Co.pages.fit(m))))

def spirv.plain(+ns0: B.Names, +c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +k: QSs.CompiledProg(c, ds, w),
  h: Rs.Safe(c, Ro.Run{q, p, i, rs}, main, ns0, Ro.Talk.new(main, rs)) &
    (@+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Rs.Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Rs.Ends(c, Ro.Run{q, p, i, rs}, main, ns0, Ro.Talk.new(main, rs), max))) ->
  (@+n: Nat -> @+d: S.Spirv.Driver -> Rs.Spirv(n, Ro.Run{q, p, i, rs}, main, Ro.Due{False{}, 0n, 0n, 0n}, ns0, Sh.Spirv.resident(w, d), Ro.Talk.new(main, rs))) &
    (@+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+z: Ss.Size -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> Rs.Ends.of(w, Ro.Run{q, p, i, rs}, main, ns0, Ro.Talk.new(main, rs), z)):
  (a, b) = h
  (+n => +d => Rs.safe.at(Rs.Holds(d), n, c, ds, w, Ro.Run{q, p, i, rs}, main, ns0, Ro.Talk.new(main, rs), k, a, d, {==}),
    +ns => +tr => +z => g => Rs.ends.of(Nat.is_le(Rs.Pages(), Rs.Size.max(z)), c, ds, w, Ro.Run{q, p, i, rs}, main, ns0, Ro.Talk.new(main, rs), z, k, {==}, el => b(ns)(tr)(Rs.Size.max(z))(g)(el)(Rs.size.fits(z))))

# The facts for any program q

# FACT
def wasm.main.of(+q: Fs.Prog, +p: T.Bytes(), +ok: {Fs.Prog.is_ok(q) == True{} : Bool}, gd: V.T(Ck.Apart(q)) -> Sp.Run.good(~Wt.limits(), Ro.Run{q, p, Nil{}, Nil{}}), +a: T.Bytes(),
  h: Made(Ma.Prog.main(~Wt.layout(), ~Wt.limits(), ~Pt.pays(), q), a), lw: Sp.Main.law(~Wt.layout(), ~Wt.limits())) -> Wasm.role(True{}, a, q, p):
  (+src, h1) = h
  (+e, +made) = h1
  +i => +rs => wasm.plain(Na.Prog.names(q), src, Vm.Depths(~Wt.limits(), q), a, True{}, q, p, i, rs, Rr.known.of(src, Vm.Depths(~Wt.limits(), q), a, Vr.main.wasm(q, ok, src, e), Lk0.of(src, Vm.Depths(~Wt.limits(), q), a, Vr.main.wasm(q, ok, src, e), made)),
    low(src, True{}, q, p, i, rs, lw(src)(q)(p)(gd(Vr.main.apart(~Wt.layout(), ~Wt.limits(), q, src, e)))(e)))

def wasm.main(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, lw: Sp.Main.law(~Wt.layout(), ~Wt.limits())) -> Wasm.role(True{}, a, M.Book.prog(n, ds), p):
  wasm.main.of(M.Book.prog(n, ds), p, ok(n, p, ds, read, few), ap => good(n, p, ds, read, few, ap), a, made(Ma.Prog.main(~Wt.layout(), ~Wt.limits(), ~Pt.pays(), M.Book.prog(n, ds)), a, e), lw)

def wasm.helper.of(+q: Fs.Prog, +p: T.Bytes(), +ok: {Fs.Prog.is_ok(q) == True{} : Bool}, gd: V.T(Ck.Apart(q)) -> Sp.Run.good(~Wt.limits(), Ro.Run{q, p, Nil{}, Nil{}}), +b: T.Bytes(),
  h: Made(Wo.Prog.worker(~Wt.layout(), ~Wt.limits(), ~Pt.pays(), q), b), lw: Sp.Work.law(~Wt.layout(), ~Wt.limits())) -> Wasm.role(False{}, b, q, p):
  (+src, h1) = h
  (+e, +made) = h1
  +i => +rs => wasm.plain(Na.Prog.names(q), src, Vw.Depths(~Wt.limits(), q), b, False{}, q, p, i, rs, Rr.known.of(src, Vw.Depths(~Wt.limits(), q), b, Vr.worker.wasm(q, ok, src, e), Lk0.of(src, Vw.Depths(~Wt.limits(), q), b, Vr.worker.wasm(q, ok, src, e), made)),
    low(src, False{}, q, p, i, rs, lw(src)(q)(p)(gd(Vr.worker.apart(~Wt.layout(), ~Wt.limits(), q, src, e)))(e)))

def wasm.helper(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +b: T.Bytes(),
  +e: {M.Wasm.helper(M.Book.prog(n, ds)) == Some{b} : MB()}, lw: Sp.Work.law(~Wt.layout(), ~Wt.limits())) -> Wasm.role(False{}, b, M.Book.prog(n, ds), p):
  wasm.helper.of(M.Book.prog(n, ds), p, ok(n, p, ds, read, few), ap => good(n, p, ds, read, few, ap), b, made(Wo.Prog.worker(~Wt.layout(), ~Wt.limits(), ~Pt.pays(), M.Book.prog(n, ds)), b, e), lw)

# From the low language to SPIR-V
# -------------------------------

def Bound(-c: MS(), -w: T.Bytes()) -> Type:
  Sigma<Rup.Source, src => {c == Some{src} : MS()} & {Lp.Source.bytes(src, Sb.Locals.few()) == Some{w} : MB()}>

def bound(c: MS(), -w: T.Bytes(), e: {Maybe.bind(&2, Rup.Source, T.Bytes(), c, x => Lp.Source.bytes(x, Sb.Locals.few())) == Some{w} : MB()}) -> Bound(c, w):
  match c:
    case Some{+src}: (src, ({==}, e))
    case None{}: K.none.some(T.Bytes(), Bound(None{}, w), w, e)

def spirv.long(+src: Rup.Source, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +max: Nat, +steps: Nat, +most: Nat, +long: Nat, h: Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} -> Sp.Goes(n, Ro.Run{q, p, i, rs}, False{}, Ro.Due{True{}, fuel, long, most}, Na.Prog.names(q), Sp.First(~St.layout(), src, max, oks), Ro.Talk.new(False{}, rs))>) ->
  Sigma<Nat, fuel => @+n: Nat -> {Nat.is_le(steps, n) == True{} : Bool} -> Rs.Goes(n, Ro.Run{q, p, i, rs}, False{}, Ro.Due{True{}, fuel, long, most}, Na.Prog.names(q), Rs.First(src, max), Ro.Talk.new(False{}, rs))>:
  (+fuel, g) = h
  (fuel, +n => l => g(n)(Nil{})(l))

def spirv.ends(+src: Rup.Source, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +max: Nat, h: Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} -> Sp.Goes(n, Ro.Run{q, p, i, rs}, False{}, Ro.Due{True{}, fuel, long, most}, Na.Prog.names(q), Sp.First(~St.layout(), src, max, oks), Ro.Talk.new(False{}, rs))>>>) ->
  Rs.Ends(src, Ro.Run{q, p, i, rs}, False{}, Na.Prog.names(q), Ro.Talk.new(False{}, rs), max):
  (+steps, h1) = h
  (+most, h2) = h1
  (steps, (most, +long => spirv.long(src, q, p, i, rs, max, steps, most, long, h2(long))))

def spirv.low(+src: Rup.Source, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>,
  h: Sp.Role.safe(~St.layout(), src, False{}, Na.Prog.names(q), q, p) & Sp.Role.ends(~St.layout(), src, False{}, Na.Prog.names(q), q, p)) ->
  Rs.Safe(src, Ro.Run{q, p, i, rs}, False{}, Na.Prog.names(q), Ro.Talk.new(False{}, rs)) &
    (@+us: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Rs.Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Rs.Ends(src, Ro.Run{q, p, i, rs}, False{}, Na.Prog.names(q), Ro.Talk.new(False{}, rs), max)):
  (a, b) = h
  (+n => +max => l => u => a(i)(rs)(n)(max)((l, u))(Nil{}), +us => +tr => +max => g => l => u => spirv.ends(src, q, p, i, rs, max, b(i)(rs)(us)(tr)(max)((l, u))(g)))

def spirv.fine() -> F.Fine(Sl.Layout.role(St.layout()), Sl.Slots.of(St.layout())):
  (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))), ({==}, ({==}, {==})))

def spirv.helper.of(+q: Fs.Prog, +p: T.Bytes(), +ok: {Fs.Prog.is_ok(q) == True{} : Bool}, gd: V.T(Ck.Apart(q)) -> Sp.Run.good(~Wt.limits(), Ro.Run{q, p, Nil{}, Nil{}}), +b: T.Bytes(),
  h: Bound(Wo.Prog.worker(~St.layout(), ~St.limits(), ~Pt.pays(), q), b), lw: Sp.Work.law(~St.layout(), ~St.limits())) -> Spirv.role(b, q, p):
  (+src, h1) = h
  (+e, +made) = h1
  +i => +rs => spirv.plain(Na.Prog.names(q), src, Vw.Depths(~St.limits(), q), b, False{}, q, p, i, rs, QSs.compiled.prog.of(src, Vw.Depths(~St.limits(), q), Sb.Locals.few(), b, Vr.worker(~St.layout(), ~St.limits(), {==}, spirv.fine(), q, ok, src, e), made),
    spirv.low(src, q, p, i, rs, lw(src)(q)(p)(gd(Vr.worker.apart(~St.layout(), ~St.limits(), q, src, e)))(e)))

# FACT
def spirv.helper() -> Spirv.is_helper():
  +n => +p => +ds => +read => +few => +b => +e => lw => spirv.helper.of(M.Book.prog(n, ds), p, ok(n, p, ds, read, few), ap => good(n, p, ds, read, few, ap), b, bound(Wo.Prog.worker(~St.layout(), ~St.limits(), ~Pt.pays(), M.Book.prog(n, ds)), b, e), lw)

# A right role in the low language is a right module
# ===================================================
#
# LEMMA right: when the program of a source is a right role in the low language, from its start on any memory with enough pages (P3 or P4) and with one fuel for all
# engines of a size (P5), its module is a right role (Role.is_right). With fewer pages, or when the engine refuses the module, it gives up in its first step.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/nums.bend as Nms
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/proofs/core.bend as Co
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../../shared/roles/proofs/state.bend as St
import ../../shared/roles/proofs/goes_map.bend as G
import ../../Pair/Model/host.bend as H
import ../../Pair/body.bend as B
import ../../Pair/role.bend as Ro
import ../spec.bend as Sp
import ../tuning.bend as Tune
import ../Model/impl.bend as W
import ../Model/host.bend as Wh
import ../shared/proofs/inst.bend as In
import ../shared/proofs/module.bend as M
import ../Link/spec.bend as Ls
import ../Link/proofs/nums.bend as Nu
import ../Link/proofs/slots.bend as Sl
import ../Link/proofs/world_of.bend as Wo
import ../Link/proofs/does.bend as Do
import ../Link/proofs/host.bend as Ho
import ../Link/proofs/fine.bend as Fn
import ../Link/proofs/source.bend as So2
import ../Link/proofs/linked.bend as Li
import ../Link/proofs/turn.bend as Tu
import ../Link/proofs/session_of.bend as So
import ../Link/proofs/start.bend as Sta
import ./role_turn.bend as Rt2
import ./role_read.bend as Rr
import ./role_step.bend as Rs
import ./role_goes.bend as Rg

# The module of a source
# ----------------------

# w is the module that the linker makes of c
def Known(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes()) -> Data:
  Sigma<&2, &2, Ho.Ss(), ss => Sigma<&2, &2, Nu.Nums, n => Sigma<&2, &2, Nat, z => Sigma<&2, &2, Nat, a => Sigma<&2, &2, Nat, r => Sigma<&2, &2, T.Bytes(), ns =>
    K.P2({w == M.Mod.bytes(Rg.Mod(z, ss, n, a, r, ns)) : T.Bytes()}, Rg.Linked(z, ss, n, a, r, ns, So.Parts(c), ds))>>>>>>

def known.at(l: Sl.Linked, +c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +g: Sl.Good(l, So2.Funs(c)), +v: Fn.Valid(So2.Funs(c), ds), +lb: Wo.Labs(So2.Funs(c), Wo.Nums(l)), +e: {w == M.Mod.bytes(Sl.Linked.mod(l)) : T.Bytes()}) -> Known(c, ds, w):
  match l:
    case Sl.Linked{+ss, +n, +z, +a, +r, +ns}:
      (ss, (n, (z, (a, (r, (ns, ((%Equal.sym(M.Mod, Rg.Mod(z, ss, n, a, r, ns), Sl.Linked.mod(Sl.Linked{ss, n, z, a, r, ns}), Sl.mod.is(ss, n, z, a, r, ns)) : {w == M.Mod.bytes(_) : T.Bytes()}; e),
        ((%So.funs(c) : Sl.Good(Sl.Linked{ss, n, z, a, r, ns}, _); g), ((%So.funs(c) : Fn.Valid(_, ds); v), (%So.funs(c) : Wo.Labs(_, n); lb))))))))))

def known.of(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, o: So2.Of(c, w)) -> Known(c, ds, w):
  (+l, p) = o
  (+g, q) = p
  (+lb, +e) = q
  known.at(l, c, ds, w, g, So2.valid(c, ds, valid), lb, e)

# The start of the role
# ---------------------

# the state before the first step, as state.bend has it
def First(+c: Rup.Source, +max: Nat, +oks: List<&2, Bool>) -> St.Cell:
  St.Cell{Rup.Source.program(~Tune.layout(), c), Gc.Start.state(Tune.layout(), max, oks)}

def first.is(+c: Rup.Source, +max: Nat, +oks: List<&2, Bool>) -> {First(c, max, oks) == St.Cell{Rg.Start(So.Parts(c)), Sta.State(max, oks)} : St.Cell}:
  Equal.cong(Nt.Program, St.Cell, p => St.Cell{p, Sta.State(max, oks)}, Rup.Source.program(~Tune.layout(), c), Rg.Start(So.Parts(c)), So.program(c))

def Goes(+n: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +y: St.Cell, +t: Ro.Talk) -> Type:
  Ro.Role.goes(~St.Cell, ~St.Cell.read, ~St.Cell.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, due, ns, y, t)

def Wasm(+n: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +x: Rs.Res(), +t: Ro.Talk) -> Type:
  Ro.Role.goes(~Rs.Res(), ~Wh.Wasm.read, ~Wh.Wasm.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, due, ns, x, t)

def Pages() -> Nat:
  Rt.Start.pages(~Tune.layout())

# the engine d has the pages
def Holds(d: W.Wasm.Engine) -> Bool:
  Nat.is_le(Pages(), Rs.Engine.max(d))

# Enough pages
# ------------

def Oks(d: W.Wasm.Engine) -> List<&2, Bool>:
  match d:
    case W.Wasm.Engine{_, oks, _, _, _}:
      oks

def start.is(+c: Rup.Source, d: W.Wasm.Engine) -> {First(c, Rs.Engine.max(d), Oks(d)) == St.Cell{Rg.Start(So.Parts(c)), Rs.Start.state(d)} : St.Cell}:
  match d:
    case W.Wasm.Engine{+m, +oks, _, _, _}:
      first.is(c, So.Most(m), oks)

# w is the module of c, and a step of it has fuel enough (Rs.Fits)
def Enough(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +due: Bool, +fx: Nat, +fy: Nat) -> Data:
  Sigma<&2, &2, Ho.Ss(), ss => Sigma<&2, &2, Nu.Nums, n => Sigma<&2, &2, Nat, z => Sigma<&2, &2, Nat, a => Sigma<&2, &2, Nat, r => Sigma<&2, &2, T.Bytes(), ns =>
    K.P2({w == M.Mod.bytes(Rg.Mod(z, ss, n, a, r, ns)) : T.Bytes()}, K.P2(Rg.Linked(z, ss, n, a, r, ns, So.Parts(c), ds), Rs.Fits(due, fx, fy, So.Parts(c), n)))>>>>>>

# the fuel for a role that is due
def enough(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), k: Known(c, ds, w), +fy: Nat) -> &fx: Nat -> Enough(c, ds, w, True{}, fx, fy):
  (+ss, k1) = k
  (+n, k2) = k1
  (+z, k3) = k2
  (+a, k4) = k3
  (+r, k5) = k4
  (+ns, k6) = k5
  (+ew, +l) = k6
  (Tu.Cost(fy, Rs.Funs(So.Parts(c)), n), (ss, (n, (z, (a, (r, (ns, (ew, (l, K.le.refl(Tu.Cost(fy, Rs.Funs(So.Parts(c)), n)))))))))))

def loose(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), k: Known(c, ds, w)) -> Enough(c, ds, w, False{}, 0n, 0n):
  (+ss, k1) = k
  (+n, k2) = k1
  (+z, k3) = k2
  (+a, k4) = k3
  (+r, k5) = k4
  (+ns, k6) = k5
  (+ew, +l) = k6
  (ss, (n, (z, (a, (r, (ns, (ew, (l, Unit{}))))))))

def new.of(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +due: Bool, +fx: Nat, +fy: Nat, +d: W.Wasm.Engine, k: Enough(c, ds, w, due, fx, fy), +el: {Holds(d) == True{} : Bool}) -> Rs.New.at(due, fx, fy, w, d, First(c, Rs.Engine.max(d), Oks(d))):
  (+ss, k1) = k
  (+n, k2) = k1
  (+z, k3) = k2
  (+a, k4) = k3
  (+r, k5) = k4
  (+ns, k6) = k5
  (+ew, k7) = k6
  (+l, +ft) = k7
  (So.Parts(c), (ds, (ss, (n, (z, (a, (r, (ns, (start.is(c, d), (ew, (l, (el, ft))))))))))))

def goes.enough(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +ns: B.Names, +d: W.Wasm.Engine, +t: Ro.Talk, +k: Enough(c, ds, w, due, fx, fy), +el: {Holds(d) == True{} : Bool},
  g: Goes(n, r, main, Ro.Due{due, fy, long, most}, ns, First(c, Rs.Engine.max(d), Oks(d)), t)) -> Wasm(n, r, main, Ro.Due{due, fx, long, most}, ns, Wh.Wasm.Resident.new{w, d}, t):
  Rg.goes(n, r, main, due, fx, fy, long, most, ns, w, d, First(c, Rs.Engine.max(d), Oks(d)), t, new.of(c, ds, w, due, fx, fy, d, k, el), g)

# Too few pages
# -------------

def ends.at(acc: Bool, +z: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: T.Bytes(), +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>, +l: Rg.Linked(z, ss, n, a, r, ns, ps, ds), +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +el: {Nat.is_le(Pages(), So.Most(lim)) == False{} : Bool},
  +live: H.Live, +mapped: Bool, +f: Nat, +i: T.Bytes()) -> G.Pulse.ends(Rs.Res(), Wh.Wasm.drive(live, mapped, f, Wh.Wasm.Resident.new{M.Mod.bytes(Rg.Mod(z, ss, n, a, r, ns)), W.Wasm.Engine{lim, oks, acc, cs, bits}}, i)):
  match acc:
    case True{}:
      +hg = K.p2.fst(Sl.Good(Sl.Linked{ss, n, z, a, r, ns}, Rs.Funs(ps)), K.P2(Fn.Valid(Rs.Funs(ps), ds), Wo.Labs(Rs.Funs(ps), n)), l)
      %Equal.sym(Rt2.MP(), Wh.Wasm.drive(live, mapped, f, Wh.Wasm.Resident.new{M.Mod.bytes(Rg.Mod(z, ss, n, a, r, ns)), W.Wasm.Engine{lim, oks, True{}, cs, bits}}, i), Rg.Closed(Oc.Outcome.out_of_memory{}),
        Rg.new.crowded(live, mapped, f, Rg.Mod(z, ss, n, a, r, ns), i, lim, oks, cs, bits, Rg.mod.fine(z, ss, n, a, r, ns, ps, ds, l), Rg.mod.count(z, ss, n, a, r, ns, ps, hg), Rg.allows(False{}, z, ss, n, a, r, ns, lim, el))) : G.Pulse.ends(Rs.Res(), _)
      {==}
    case False{}:
      +hg = K.p2.fst(Sl.Good(Sl.Linked{ss, n, z, a, r, ns}, Rs.Funs(ps)), K.P2(Fn.Valid(Rs.Funs(ps), ds), Wo.Labs(Rs.Funs(ps), n)), l)
      %Equal.sym(Rt2.MP(), Wh.Wasm.drive(live, mapped, f, Wh.Wasm.Resident.new{M.Mod.bytes(Rg.Mod(z, ss, n, a, r, ns)), W.Wasm.Engine{lim, oks, False{}, cs, bits}}, i), Rg.Closed(Oc.Outcome.refused{}),
        Rg.new.refused(live, mapped, f, Rg.Mod(z, ss, n, a, r, ns), i, lim, oks, cs, bits, Rg.mod.fine(z, ss, n, a, r, ns, ps, ds, l), Rg.mod.count(z, ss, n, a, r, ns, ps, hg))) : G.Pulse.ends(Rs.Res(), _)
      {==}

def ends(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), k: Known(c, ds, w), d: W.Wasm.Engine, +el: {Holds(d) == False{} : Bool}, +live: H.Live, +mapped: Bool, +f: Nat, +i: T.Bytes()) -> G.Pulse.ends(Rs.Res(), Wh.Wasm.drive(live, mapped, f, Wh.Wasm.Resident.new{w, d}, i)):
  (+ss, k1) = k
  (+n, k2) = k1
  (+z, k3) = k2
  (+a, k4) = k3
  (+r, k5) = k4
  (+ns, k6) = k5
  (+ew, +l) = k6
  match d:
    case W.Wasm.Engine{+lim, +oks, +acc, +cs, +bits}:
      %Equal.sym(T.Bytes(), w, M.Mod.bytes(Rg.Mod(z, ss, n, a, r, ns)), ew) : G.Pulse.ends(Rs.Res(), Wh.Wasm.drive(live, mapped, f, Wh.Wasm.Resident.new{_, W.Wasm.Engine{lim, oks, acc, cs, bits}}, i))
      ends.at(acc, z, ss, n, a, r, ns, So.Parts(c), ds, l, lim, oks, cs, bits, el, live, mapped, f, i)

def goes.few(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +m: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +d: W.Wasm.Engine, +t: Ro.Talk, +k: Known(c, ds, w), +el: {Holds(d) == False{} : Bool}) -> Wasm(1n+m, r, main, due, ns, Wh.Wasm.Resident.new{w, d}, t):
  G.goes.quits(~Rs.Res(), ~Wh.Wasm.read, ~Wh.Wasm.drive, m, r, main, due, ns, Wh.Wasm.Resident.new{w, d}, t, +live => +mapped => +f => +i => ends(c, ds, w, k, d, el, live, mapped, f, i))

# Any engine
# ----------

def max.fits(d: W.Wasm.Engine) -> {Nat.is_le(Rs.Engine.max(d), U32.to_nat(Gc.Pages.most())) == True{} : Bool}:
  match d:
    case W.Wasm.Engine{+m, _, _, _, _}:
      Co.pages.fit(m)

# P3 and P4 of the role in the low language, for the run r
def Safe(+c: Rup.Source, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk) -> Type:
  @+n: Nat -> @+max: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} -> Goes(n, r, main, Ro.Due{False{}, 0n, 0n, 0n}, ns, First(c, max, oks), t)

# P5, on a memory of at most max pages
def Ends(+c: Rup.Source, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +max: Nat) -> Type:
  Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} -> Goes(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, First(c, max, oks), t)>>>

def idle(main: Bool, +t: Ro.Talk) -> {(Bool.not(main) || Bool.not(False{}) || Ro.Talk.is_over(t)) == True{} : Bool}:
  match main:
    case True{}:
      {==}
    case False{}:
      {==}

def safe.at(b: Bool, n: Nat, +c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +k: Known(c, ds, w), h: Safe(c, r, main, ns, t), +d: W.Wasm.Engine, +e: {Holds(d) == b : Bool}) ->
  Wasm(n, r, main, Ro.Due{False{}, 0n, 0n, 0n}, ns, Wh.Wasm.Resident.new{w, d}, t):
  match b n:
    case True{} +j:
      goes.enough(c, ds, w, j, r, main, False{}, 0n, 0n, 0n, 0n, ns, d, t, loose(c, ds, w, k), e, h(j)(Rs.Engine.max(d))(Oks(d))(e)(max.fits(d)))
    case False{} 0n:
      idle(main, t)
    case False{} 1n+(+j):
      goes.few(c, ds, w, j, r, main, Ro.Due{False{}, 0n, 0n, 0n}, ns, d, t, k, e)

# what the module owes for P5, on the engines with m pages
def Ends.of(+w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +m: Word(64n)) -> Type:
  Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> @+d: W.Wasm.Engine -> {Nat.is_le(steps, n) == True{} : Bool} -> {Sp.Engine.pages(d) == m : Word(64n)} ->
    Wasm(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Wh.Wasm.Resident.new{w, d}, t)>>>

def max.of(d: W.Wasm.Engine, +m: Word(64n), e: {Sp.Engine.pages(d) == m : Word(64n)}) -> {Rs.Engine.max(d) == So.Most(m) : Nat}:
  match d:
    case W.Wasm.Engine{+k, _, _, _, _}:
      Equal.cong(Word(64n), Nat, x => So.Most(x), k, m, e)

def holds.of(+d: W.Wasm.Engine, +m: Word(64n), +b: Bool, +e: {Sp.Engine.pages(d) == m : Word(64n)}, h: {Nat.is_le(Pages(), So.Most(m)) == b : Bool}) -> {Holds(d) == b : Bool}:
  %Equal.sym(Nat, Rs.Engine.max(d), So.Most(m), max.of(d, m, e)) : {Nat.is_le(Pages(), _) == b : Bool}
  h

def few.at(n: Nat, +c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +k: Known(c, ds, w), +d: W.Wasm.Engine, +due: Ro.Due, l: {Nat.is_le(1n, n) == True{} : Bool}, +e: {Holds(d) == False{} : Bool}) -> Wasm(n, r, main, due, ns, Wh.Wasm.Resident.new{w, d}, t):
  match n:
    case 0n:
      K.ff(Wasm(0n, r, main, due, ns, Wh.Wasm.Resident.new{w, d}, t), l)
    case 1n+(+j):
      goes.few(c, ds, w, j, r, main, due, ns, d, t, k, e)

# with the fuel of the role
def long.at(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +m: Word(64n), +el: {Nat.is_le(Pages(), So.Most(m)) == True{} : Bool}, +steps: Nat, +most: Nat, +long: Nat, +fy: Nat, z: &fx: Nat -> Enough(c, ds, w, True{}, fx, fy),
  g: @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} -> Goes(n, r, main, Ro.Due{True{}, fy, long, most}, ns, First(c, So.Most(m), oks), t)) ->
  Sigma<Nat, fuel => @+n: Nat -> @+d: W.Wasm.Engine -> {Nat.is_le(steps, n) == True{} : Bool} -> {Sp.Engine.pages(d) == m : Word(64n)} -> Wasm(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Wh.Wasm.Resident.new{w, d}, t)>:
  (+fx, +k) = z
  (fx, +n => +d => l => +e => goes.enough(c, ds, w, n, r, main, True{}, fx, fy, long, most, ns, d, t, k, holds.of(d, m, True{}, e, el),
    (%Equal.sym(Nat, Rs.Engine.max(d), So.Most(m), max.of(d, m, e)) : Goes(n, r, main, Ro.Due{True{}, fy, long, most}, ns, First(c, _, Oks(d)), t); g(n)(Oks(d))(l))))

def fuel.at(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +m: Word(64n), +k: Known(c, ds, w), +el: {Nat.is_le(Pages(), So.Most(m)) == True{} : Bool}, +steps: Nat, +most: Nat, +long: Nat,
  h: Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} -> Goes(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, First(c, So.Most(m), oks), t)>) ->
  Sigma<Nat, fuel => @+n: Nat -> @+d: W.Wasm.Engine -> {Nat.is_le(steps, n) == True{} : Bool} -> {Sp.Engine.pages(d) == m : Word(64n)} -> Wasm(n, r, main, Ro.Due{True{}, fuel, long, most}, ns, Wh.Wasm.Resident.new{w, d}, t)>:
  (+fy, g) = h
  long.at(c, ds, w, r, main, ns, t, m, el, steps, most, long, fy, enough(c, ds, w, k, fy), g)

def ends.big(+c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +m: Word(64n), +k: Known(c, ds, w), +el: {Nat.is_le(Pages(), So.Most(m)) == True{} : Bool}, h: Ends(c, r, main, ns, t, So.Most(m))) -> Ends.of(w, r, main, ns, t, m):
  (+steps, h1) = h
  (+most, h2) = h1
  (steps, (most, +long => fuel.at(c, ds, w, r, main, ns, t, m, k, el, steps, most, long, h2(long))))

# b: whether m pages are enough
def ends.of(b: Bool, +c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, +m: Word(64n), +k: Known(c, ds, w), +el: {Nat.is_le(Pages(), So.Most(m)) == b : Bool},
  h: {Nat.is_le(Pages(), So.Most(m)) == True{} : Bool} -> Ends(c, r, main, ns, t, So.Most(m))) -> Ends.of(w, r, main, ns, t, m):
  match b:
    case True{}:
      ends.big(c, ds, w, r, main, ns, t, m, k, el, h(el))
    case False{}:
      (1n, (0n, +long => (0n, +n => +d => l => +e => few.at(n, c, ds, w, r, main, ns, t, k, d, Ro.Due{True{}, 0n, long, 0n}, l, holds.of(d, m, False{}, e, el)))))

# The law
# -------

# what a role in the low language owes (P3 or P4, and P5)
def Right(+c: Rup.Source, +ns: B.Names, +main: Bool, +q: Fs.Prog, +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> Safe(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs)) &
    (@+us: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Ends(c, Ro.Run{q, p, i, rs}, main, ns, Ro.Talk.new(main, rs), max))

def right.of(~names: Fs.Prog -> B.Names, +c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +k: Known(c, ds, w),
  h: Safe(c, Ro.Run{q, p, i, rs}, main, names(q), Ro.Talk.new(main, rs)) &
    (@+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Nat.is_le(Pages(), max) == True{} : Bool} -> {Nat.is_le(max, U32.to_nat(Gc.Pages.most())) == True{} : Bool} ->
      Ends(c, Ro.Run{q, p, i, rs}, main, names(q), Ro.Talk.new(main, rs), max))) ->
  (@+n: Nat -> @+d: W.Wasm.Engine -> Wasm(n, Ro.Run{q, p, i, rs}, main, Ro.Due{False{}, 0n, 0n, 0n}, names(q), Wh.Wasm.resident(w, d), Ro.Talk.new(main, rs))) &
    (@+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Word(64n) -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> Ends.of(w, Ro.Run{q, p, i, rs}, main, names(q), Ro.Talk.new(main, rs), m)):
  (a, b) = h
  (+n => +d => safe.at(Holds(d), n, c, ds, w, Ro.Run{q, p, i, rs}, main, names(q), Ro.Talk.new(main, rs), k, a, d, {==}),
    +ns => +tr => +m => g => ends.of(Nat.is_le(Pages(), So.Most(m)), c, ds, w, Ro.Run{q, p, i, rs}, main, names(q), Ro.Talk.new(main, rs), m, k, {==}, el => b(ns)(tr)(So.Most(m))(g)(el)(Co.pages.fit(m))))

# LEMMA
def right(~names: Fs.Prog -> B.Names, +c: Rup.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, +made: {Ls.Source.module(c) == Some{w} : Maybe<&2, T.Bytes()>}, +main: Bool, +q: Fs.Prog, +p: T.Bytes(),
  h: Right(c, names(q), main, q, p)) -> Ro.Role.is_right(~W.Wasm.Engine, ~Word(64n), ~Wh.Wasm.Resident, ~Sp.Engine.pages, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~names, main, w, q, p):
  +i => +rs => right.of(~names, c, ds, w, main, q, p, i, rs, known.of(c, ds, w, valid, Li.of(c, ds, w, valid, made)), h(i)(rs))

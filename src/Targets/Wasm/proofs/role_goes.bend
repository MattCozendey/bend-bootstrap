# The module of a role is as right as the role
# =============================================
#
# LEMMA steps: a step of a machine, also its first one, is Cell.drive of the role (role_step.bend has the relation).
# LEMMA goes: so a role that is right in the low language, from its start, is right as a module, on each engine with enough pages.
# role_right.bend has both for the module that the linker makes, and the other engines.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/nums.bend as Nms
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/Flow/spec.bend as Fs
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
import ../Model/shared/exec.bend as Ex
import ../Model/impl.bend as W
import ../Model/host.bend as Wh
import ../Module/proof.bend as Mp
import ../shared/proofs/grow.bend as Gw
import ../shared/proofs/inst.bend as In
import ../shared/proofs/memstep.bend as Ms
import ../shared/proofs/module.bend as M
import ../Link/spec.bend as Ls
import ../Link/proofs/nums.bend as Nu
import ../Link/proofs/place.bend as Pc
import ../Link/proofs/state.bend as Sa
import ../Link/proofs/slots.bend as Sl
import ../Link/proofs/world.bend as Wl
import ../Link/proofs/world_of.bend as Wo
import ../Link/proofs/does.bend as Do
import ../Link/proofs/host.bend as Ho
import ../Link/proofs/fine.bend as Fn
import ../Link/proofs/subset.bend as Su
import ../Link/proofs/start.bend as Sta
import ../Link/proofs/source.bend as So2
import ../Link/proofs/linked.bend as Li
import ../Link/proofs/turn.bend as Tu
import ../Link/proofs/session.bend as Se
import ../Link/proofs/session_of.bend as So
import ./role_turn.bend as Rt2
import ./role_read.bend as Rr
import ./role_step.bend as Rs

# Fuel
# ----

# the fuel for the role, against the fuel f of the module
def fuel(due: Bool, +fx: Nat, +fy: Nat, +long: Nat, -most: Nat, +f: Nat, +size: Nat, +ps: List<&2, Nt.Part>, +n: Nu.Nums, ft: Rs.Fits(due, fx, fy, ps, n), met: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, size)) ->
  Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, size) & Rs.Fuel(due, g, f, Tu.Cost(g, Rs.Funs(ps), n))>:
  match due:
    case False{}:
      (f, (Unit{}, {==}))
    case True{}:
      +m = {met : {(Nat.is_le(fx, f) && Nat.is_le(size, long)) == True{} : Bool}}
      (fy, (K.and.i(Nat.is_le(fy, fy), Nat.is_le(size, long), K.le.refl(fy), K.and.r(Nat.is_le(fx, f), Nat.is_le(size, long), m)),
        K.le.trans(Tu.Cost(fy, Rs.Funs(ps), n), fx, f, ft, K.and.l(Nat.is_le(fx, f), Nat.is_le(size, long), m))))

# A machine that runs
# -------------------

def live.turn(+s: Nt.State, +due: Bool, +fx: Nat, +fy: Nat, +g: Nat, +f: Nat, +k: Nat, +i: T.Bytes(), +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +fix: Ex.Wasm.Fixed, +a: U32, +r: U32, +o: Ms.Out, +n: Nu.Nums, +ds: List<&2, Nat>, +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(),
  +h: Rs.Fixed(fix, a, r, o, n, ps, ds), +hg: Do.Glob(fix, n, gl, mem, s), +ft: Rs.Fits(due, fx, fy, ps, n), +hf: Rs.Fuel(due, g, f, Tu.Cost(g, Rs.Funs(ps), n))) ->
  Rs.Same(due, fx, fy, St.Turn.pulse(Nt.Program.turn(g, Rs.Prog(ps, r0, pages), i, s), St.Cell{Rs.Prog(ps, r0, pages), s}), Wh.Wasm.input(Rt2.None(k), False{}, f, W.Wasm.Instance{fix, Do.Store(o, gl, mem, s), cs}, i)):
  (+h1, h2) = h
  (+h3, +h4) = h2
  +inst = {W.Wasm.Instance{fix, Do.Store(o, gl, mem, s), cs} : W.Wasm.Instance}
  %Equal.sym(Rt2.MP(), Wh.Wasm.input(Rt2.None(k), False{}, f, inst, i), Some{Wh.Wasm.answered(W.Wasm.turn(f, inst, i))}, Rt2.drive.plain(k, fix, a, r, h1, f, i, Do.Store(o, gl, mem, s), cs)) :
    Rs.Same(due, fx, fy, St.Turn.pulse(Nt.Program.turn(g, Rs.Prog(ps, r0, pages), i, s), St.Cell{Rs.Prog(ps, r0, pages), s}), _)
  Rs.turn.is(Nt.Program.turn(g, Rs.Prog(ps, r0, pages), i, s), s, due, fx, fy, g, f, Tu.Cost(g, Rs.Funs(ps), n), ps, r0, pages, fix, a, r, o, n, ds, cs, W.Wasm.turn(f, inst, i), h, ft, hf,
    Se.turn.of(g, f, i, ps, r0, pages, s, fix, a, r, h1, o, n, ds, h3, gl, mem, cs, hg, h4))

# what a step owes
def Step(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +f: Nat, +i: T.Bytes(), +x: Rs.Res(), +y: St.Cell, +live: H.Live) -> Type:
  Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(i)) & Rs.Same(due, fx, fy, St.Cell.drive(G.Live.none(), False{}, g, y, i), Wh.Wasm.drive(live, False{}, f, x, i))>

def live.fuel(+s: Nt.State, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +f: Nat, +i: T.Bytes(), +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +fix: Ex.Wasm.Fixed, +a: U32, +r: U32, +o: Ms.Out, +n: Nu.Nums, +ds: List<&2, Nat>, +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +live: H.Live,
  +h: Rs.Fixed(fix, a, r, o, n, ps, ds), +hg: Do.Glob(fix, n, gl, mem, s), +ft: Rs.Fits(due, fx, fy, ps, n), free: &k: Nat -> {Wh.Wasm.input(live, False{}, f, W.Wasm.Instance{fix, Do.Store(o, gl, mem, s), cs}, i) == Wh.Wasm.input(Rt2.None(k), False{}, f, W.Wasm.Instance{fix, Do.Store(o, gl, mem, s), cs}, i) : Rt2.MP()},
  z: Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(i)) & Rs.Fuel(due, g, f, Tu.Cost(g, Rs.Funs(ps), n))>) ->
  Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.live{W.Wasm.Instance{fix, Do.Store(o, gl, mem, s), cs}}, St.Cell{Rs.Prog(ps, r0, pages), s}, live):
  (+k, +e) = free
  (+g, z1) = z
  (z2, +z3) = z1
  +inst = {W.Wasm.Instance{fix, Do.Store(o, gl, mem, s), cs} : W.Wasm.Instance}
  (g, (z2, (%Equal.sym(Rt2.MP(), Wh.Wasm.input(live, False{}, f, inst, i), Wh.Wasm.input(Rt2.None(k), False{}, f, inst, i), e) : Rs.Same(due, fx, fy, St.Turn.pulse(Nt.Program.turn(g, Rs.Prog(ps, r0, pages), i, s), St.Cell{Rs.Prog(ps, r0, pages), s}), _);
    live.turn(s, due, fx, fy, g, f, k, i, ps, r0, pages, fix, a, r, o, n, ds, gl, mem, cs, h, hg, ft, z3))))

def live.step(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +f: Nat, +i: T.Bytes(), +inst: W.Wasm.Instance, +y: St.Cell, +live: H.Live, w: Rs.Live.at(due, fx, fy, inst, y), free: @+a: Nat -> @+n: Nat -> {H.Live.safe(live, a, n) == True{} : Bool}, met: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(i))) ->
  Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.live{inst}, y, live):
  (+ps, w1) = w
  (+r0, w2) = w1
  (+pages, w3) = w2
  (+s, w4) = w3
  (+fix, w5) = w4
  (+a, w6) = w5
  (+r, w7) = w6
  (+o, w8) = w7
  (+n, w9) = w8
  (+ds, w10) = w9
  (+gl, w11) = w10
  (+mem, w12) = w11
  (+cs, w13) = w12
  (+ey, w14) = w13
  (+ei, w15) = w14
  (+h, w16) = w15
  (+hg, +ft) = w16
  %Equal.sym(St.Cell, y, St.Cell{Rs.Prog(ps, r0, pages), s}, ey) : Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.live{inst}, _, live)
  %Equal.sym(W.Wasm.Instance, inst, W.Wasm.Instance{fix, Do.Store(o, gl, mem, s), cs}, ei) : Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.live{_}, St.Cell{Rs.Prog(ps, r0, pages), s}, live)
  live.fuel(s, due, fx, fy, long, most, f, i, ps, r0, pages, fix, a, r, o, n, ds, gl, mem, cs, live, h, hg, ft, Rt2.input.free(live, f, W.Wasm.Instance{fix, Do.Store(o, gl, mem, s), cs}, i, free), fuel(due, fx, fy, long, most, f, Ro.size(i), ps, n, ft, met))

# The first step
# --------------

def Mod(+z: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: T.Bytes()) -> M.Mod:
  Mp.Mod(z, Sl.Slots.fns(ss, n), a, r, ns)

# what the linker says of the module
def Linked(+z: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: T.Bytes(), +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>) -> Data:
  K.P2(Sl.Good(Sl.Linked{ss, n, z, a, r, ns}, Rs.Funs(ps)), K.P2(Fn.Valid(Rs.Funs(ps), ds), Wo.Labs(Rs.Funs(ps), n)))

def mod.count(+z: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: T.Bytes(), +ps: List<&2, Nt.Part>, h: Sl.Good(Sl.Linked{ss, n, z, a, r, ns}, Rs.Funs(ps))) -> {N.fits(Nms.n32(), In.Mod.count(Mod(z, ss, n, a, r, ns))) == True{} : Bool}:
  (_, k2) = h
  (_, k3) = k2
  (_, k4) = k3
  (_, k5) = k4
  (_, k6) = k5
  (+h6, _) = k6
  Su.count(z, ss, n, a, r, ns, h6)

def mod.fine(+z: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: T.Bytes(), +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>, l: Linked(z, ss, n, a, r, ns, ps, ds)) -> {In.Mod.fine(Mod(z, ss, n, a, r, ns)) == True{} : Bool}:
  (+h, l1) = l
  (+v, _) = l1
  %Equal.sym(M.Mod, Mod(z, ss, n, a, r, ns), Sl.Linked.mod(Sl.Linked{ss, n, z, a, r, ns}), Sl.mod.is(ss, n, z, a, r, ns)) : {In.Mod.fine(_) == True{} : Bool}
  Fn.fine(Sl.Linked{ss, n, z, a, r, ns}, Rs.Funs(ps), ds, h, v)

def mod.world(+z: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: T.Bytes(), +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>, +lim: Word(Nms.n64()), +bits: List<&2, Bool>, l: Linked(z, ss, n, a, r, ns, ps, ds)) ->
  Wl.World(Rs.Funs(ps), In.Fx(Mod(z, ss, n, a, r, ns), lim, bits), In.Out(Mod(z, ss, n, a, r, ns), bits), n, Rs.Funs(ps), ds):
  (+h, l1) = l
  (+v, +lb) = l1
  %Equal.sym(M.Mod, Mod(z, ss, n, a, r, ns), Sl.Linked.mod(Sl.Linked{ss, n, z, a, r, ns}), Sl.mod.is(ss, n, z, a, r, ns)) : Wl.World(Rs.Funs(ps), In.Fx(_, lim, bits), In.Out(_, bits), n, Rs.Funs(ps), ds)
  Wo.linked(Sl.Linked{ss, n, z, a, r, ns}, Rs.Funs(ps), ds, lim, bits, h, v, lb)

def mod.host(+z: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: T.Bytes(), +ps: List<&2, Nt.Part>, +lim: Word(Nms.n64()), +bits: List<&2, Bool>, h: Sl.Good(Sl.Linked{ss, n, z, a, r, ns}, Rs.Funs(ps))) ->
  K.P2(Nu.Made(n), Ho.Host(In.Fx(Mod(z, ss, n, a, r, ns), lim, bits), U32.from_nat(a), U32.from_nat(r))):
  (+md, k2) = h
  (_, k3) = k2
  (_, k4) = k3
  (+h4, k5) = k4
  (+h5, k6) = k5
  (+h6, _) = k6
  (md, Ho.host(z, ss, n, a, r, ns, lim, bits, Su.number.fits(ss, a, Sl.Slot.alloc{}, h6, h4), Su.number.fits(ss, r, Sl.Slot.run{}, h6, h5), h4, h5))

def mod.fixed(+z: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: T.Bytes(), +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>, +lim: Word(Nms.n64()), +bits: List<&2, Bool>, +l: Linked(z, ss, n, a, r, ns, ps, ds),
  q: K.P2(Nu.Made(n), Ho.Host(In.Fx(Mod(z, ss, n, a, r, ns), lim, bits), U32.from_nat(a), U32.from_nat(r)))) -> Rs.Fixed(In.Fx(Mod(z, ss, n, a, r, ns), lim, bits), U32.from_nat(a), U32.from_nat(r), In.Out(Mod(z, ss, n, a, r, ns), bits), n, ps, ds):
  (md, ho) = q
  (ho, (mod.world(z, ss, n, a, r, ns, ps, ds, lim, bits, l), md))

# an engine that accepts the module makes its instance
def new.opens(+f: Nat, +k: Nat, +m: M.Mod, +i: T.Bytes(), +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +a: U32, +r: U32, h: Ho.Host(In.Fx(m, lim, bits), a, r), +hf: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(m)) == True{} : Bool}, +e: {In.Allows(lim, m) == True{} : Bool}) ->
  {Wh.Wasm.drive(Rt2.None(k), False{}, f, Wh.Wasm.Resident.new{M.Mod.bytes(m), W.Wasm.Engine{lim, oks, True{}, cs, bits}}, i) == Wh.Wasm.input(Rt2.None(k), False{}, f, W.Wasm.Instance{In.Fx(m, lim, bits), In.Start(m, oks, bits), cs}, i) : Rt2.MP()}:
  +inst = {W.Wasm.Instance{In.Fx(m, lim, bits), In.Start(m, oks, bits), cs} : W.Wasm.Instance}
  +x = Wh.Wasm.input(Rt2.None(k), False{}, f, inst, i)
  %Equal.sym(W.Wasm.Made, W.Wasm.instantiate(f, M.Mod.bytes(m), W.Wasm.Engine{lim, oks, True{}, cs, bits}), W.Wasm.Made.instance{inst, 0n}, In.started(f, m, lim, oks, cs, bits, hf, hn, e)) : {Wh.Wasm.open(Rt2.None(k), False{}, _, f, i) == x : Rt2.MP()}
  %Equal.sym(Bool, W.Wasm.run.is_host(inst), True{}, Ho.is_host(In.Fx(m, lim, bits), a, r, h, In.Start(m, oks, bits), cs)) : {Wh.Wasm.enter(Rt2.None(k), False{}, _, inst, Nat.sub(f, 0n), i) == x : Rt2.MP()}
  %Equal.sym(Nat, Nat.sub(f, 0n), f, K.sub.zero(f)) : {Wh.Wasm.input(Rt2.None(k), False{}, _, inst, i) == x : Rt2.MP()}
  {==}

def Closed(+o: Oc.Outcome) -> Rt2.MP():
  Some{H.Pulse.end{Wh.Wasm.Resident.closed{o}, o}}

# one that does not, on any host
def new.refused(+live: H.Live, +mapped: Bool, +f: Nat, +m: M.Mod, +i: T.Bytes(), +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +hf: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(m)) == True{} : Bool}) ->
  {Wh.Wasm.drive(live, mapped, f, Wh.Wasm.Resident.new{M.Mod.bytes(m), W.Wasm.Engine{lim, oks, False{}, cs, bits}}, i) == Closed(Oc.Outcome.refused{}) : Rt2.MP()}:
  +en = {W.Wasm.Engine{lim, oks, False{}, cs, bits} : W.Wasm.Engine}
  %Equal.sym(W.Wasm.Made, W.Wasm.instantiate(f, M.Mod.bytes(m), en), W.Wasm.instantiate.valid(True{}, f, M.Mod.module(m), en), Su.looked(f, m, en, hf, hn)) : {Wh.Wasm.open(live, mapped, _, f, i) == Closed(Oc.Outcome.refused{}) : Rt2.MP()}
  {==}

def new.crowded(+live: H.Live, +mapped: Bool, +f: Nat, +m: M.Mod, +i: T.Bytes(), +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +hf: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(m)) == True{} : Bool}, +e: {In.Allows(lim, m) == False{} : Bool}) ->
  {Wh.Wasm.drive(live, mapped, f, Wh.Wasm.Resident.new{M.Mod.bytes(m), W.Wasm.Engine{lim, oks, True{}, cs, bits}}, i) == Closed(Oc.Outcome.out_of_memory{}) : Rt2.MP()}:
  +en = {W.Wasm.Engine{lim, oks, True{}, cs, bits} : W.Wasm.Engine}
  %Equal.sym(W.Wasm.Made, W.Wasm.instantiate(f, M.Mod.bytes(m), en), W.Wasm.instantiate.valid(True{}, f, M.Mod.module(m), en), Su.looked(f, m, en, hf, hn)) : {Wh.Wasm.open(live, mapped, _, f, i) == Closed(Oc.Outcome.out_of_memory{}) : Rt2.MP()}
  %Equal.sym(W.Wasm.Made, W.Wasm.instantiate.accepted(True{}, f, M.Mod.module(m), lim, oks, cs, bits), W.Wasm.Made.out_of_memory{}, Su.crowded(f, m, lim, oks, cs, bits, e)) : {Wh.Wasm.open(live, mapped, _, f, i) == Closed(Oc.Outcome.out_of_memory{}) : Rt2.MP()}
  {==}

def allows(b: Bool, +z: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: T.Bytes(), +lim: Word(Nms.n64()), el: {Nat.is_le(Rt.Start.pages(~Tune.layout()), So.Most(lim)) == b : Bool}) -> {In.Allows(lim, Mod(z, ss, n, a, r, ns)) == b : Bool}:
  Equal.trans(Bool, In.Allows(lim, Mod(z, ss, n, a, r, ns)), Nat.is_le(Rt.Start.pages(~Tune.layout()), So.Most(lim)), b, Sta.allows(z, Sl.Slots.fns(ss, n), a, r, ns, lim), el)

def Start(ps: List<&2, Nt.Part>) -> Nt.Program:
  Rs.Prog(ps, Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()))

def new.live(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +f: Nat, +i: T.Bytes(), +live: H.Live, +z: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: T.Bytes(), +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>, +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>,
  +l: Linked(z, ss, n, a, r, ns, ps, ds), +h: Rs.Fixed(In.Fx(Mod(z, ss, n, a, r, ns), lim, bits), U32.from_nat(a), U32.from_nat(r), In.Out(Mod(z, ss, n, a, r, ns), bits), n, ps, ds), +hn: {N.fits(Nms.n32(), In.Mod.count(Mod(z, ss, n, a, r, ns))) == True{} : Bool},
  +el: {Nat.is_le(Rt.Start.pages(~Tune.layout()), So.Most(lim)) == True{} : Bool}, +ft: Rs.Fits(due, fx, fy, ps, n),
  free: &k: Nat -> {Wh.Wasm.drive(live, False{}, f, Wh.Wasm.Resident.new{M.Mod.bytes(Mod(z, ss, n, a, r, ns)), W.Wasm.Engine{lim, oks, True{}, cs, bits}}, i) == Wh.Wasm.drive(Rt2.None(k), False{}, f, Wh.Wasm.Resident.new{M.Mod.bytes(Mod(z, ss, n, a, r, ns)), W.Wasm.Engine{lim, oks, True{}, cs, bits}}, i) : Rt2.MP()},
  q: Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(i)) & Rs.Fuel(due, g, f, Tu.Cost(g, Rs.Funs(ps), n))>) ->
  Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.new{M.Mod.bytes(Mod(z, ss, n, a, r, ns)), W.Wasm.Engine{lim, oks, True{}, cs, bits}}, St.Cell{Start(ps), Sta.State(So.Most(lim), oks)}, live):
  (+k, +e) = free
  (+g, q1) = q
  (q2, +q3) = q1
  +m = Mod(z, ss, n, a, r, ns)
  +fix = In.Fx(m, lim, bits)
  +o = In.Out(m, bits)
  +gl = In.Gls.values(In.Mod.gs(m))
  +s = Sta.State(So.Most(lim), oks)
  +x = {Wh.Wasm.Resident.new{M.Mod.bytes(m), W.Wasm.Engine{lim, oks, True{}, cs, bits}} : Rs.Res()}
  +y = St.Turn.pulse(Nt.Program.turn(g, Start(ps), i, s), St.Cell{Start(ps), s})
  +ho = K.p2.fst(Ho.Host(fix, U32.from_nat(a), U32.from_nat(r)), K.P2(Wl.World(Rs.Funs(ps), fix, o, n, Rs.Funs(ps), ds), Nu.Made(n)), h)
  (g, (q2, (%Equal.sym(Rt2.MP(), Wh.Wasm.drive(live, False{}, f, x, i), Wh.Wasm.drive(Rt2.None(k), False{}, f, x, i), e) : Rs.Same(due, fx, fy, y, _);
    %Equal.sym(Rt2.MP(), Wh.Wasm.drive(Rt2.None(k), False{}, f, x, i), Wh.Wasm.input(Rt2.None(k), False{}, f, W.Wasm.Instance{fix, In.Start(m, oks, bits), cs}, i),
      new.opens(f, k, m, i, lim, oks, cs, bits, U32.from_nat(a), U32.from_nat(r), ho, mod.fine(z, ss, n, a, r, ns, ps, ds, l), hn, allows(True{}, z, ss, n, a, r, ns, lim, el))) : Rs.Same(due, fx, fy, y, _);
    %Equal.sym(Ex.Wasm.Store, In.Start(m, oks, bits), Do.Store(o, gl, In.Zero(), s), So.store(z, Sl.Slots.fns(ss, n), a, r, ns, bits, oks, So.Most(lim))) : Rs.Same(due, fx, fy, y, Wh.Wasm.input(Rt2.None(k), False{}, f, W.Wasm.Instance{fix, _, cs}, i));
    live.turn(s, due, fx, fy, g, f, k, i, ps, Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()), fix, U32.from_nat(a), U32.from_nat(r), o, n, ds, gl, In.Zero(), cs, h,
      Sta.glob(z, Sl.Slots.fns(ss, n), a, r, ns, lim, bits, n, So.Most(lim), oks, Sta.limit(lim), el), ft, q3))))

def new.none(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +f: Nat, +i: T.Bytes(), +x: Rs.Res(), +y: St.Cell, +live: H.Live, +e: {Wh.Wasm.drive(live, False{}, f, x, i) == Closed(Oc.Outcome.refused{}) : Rt2.MP()}, -b: Nat -> Nat,
  q: Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(i)) & Rs.Fuel(due, g, f, b(g))>) -> Step(due, fx, fy, long, most, f, i, x, y, live):
  (+g, q1) = q
  (q2, _) = q1
  (g, (q2, (%Equal.sym(Rt2.MP(), Wh.Wasm.drive(live, False{}, f, x, i), Closed(Oc.Outcome.refused{}), e) : Rs.Same(due, fx, fy, St.Cell.drive(G.Live.none(), False{}, g, y, i), _);
    Rs.up(St.Cell.drive(G.Live.none(), False{}, g, y, i), due, fx, fy, Wh.Wasm.Resident.closed{Oc.Outcome.refused{}}, Oc.Outcome.refused{}, Inl{{==}}))))

# acc: whether the engine accepts the module
def new.at(acc: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +f: Nat, +i: T.Bytes(), +live: H.Live, +z: Nat, +ss: Ho.Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: T.Bytes(), +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>, +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>,
  +l: Linked(z, ss, n, a, r, ns, ps, ds), +el: {Nat.is_le(Rt.Start.pages(~Tune.layout()), So.Most(lim)) == True{} : Bool}, +ft: Rs.Fits(due, fx, fy, ps, n), free: @+a: Nat -> @+n: Nat -> {H.Live.safe(live, a, n) == True{} : Bool}, met: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(i))) ->
  Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.new{M.Mod.bytes(Mod(z, ss, n, a, r, ns)), W.Wasm.Engine{lim, oks, acc, cs, bits}}, St.Cell{Start(ps), Sta.State(So.Most(lim), oks)}, live):
  match acc:
    case True{}:
      +hg = K.p2.fst(Sl.Good(Sl.Linked{ss, n, z, a, r, ns}, Rs.Funs(ps)), K.P2(Fn.Valid(Rs.Funs(ps), ds), Wo.Labs(Rs.Funs(ps), n)), l)
      new.live(due, fx, fy, long, most, f, i, live, z, ss, n, a, r, ns, ps, ds, lim, oks, cs, bits, l, mod.fixed(z, ss, n, a, r, ns, ps, ds, lim, bits, l, mod.host(z, ss, n, a, r, ns, ps, lim, bits, hg)), mod.count(z, ss, n, a, r, ns, ps, hg), el, ft,
        Rt2.new.free(live, f, M.Mod.bytes(Mod(z, ss, n, a, r, ns)), W.Wasm.Engine{lim, oks, True{}, cs, bits}, i, free), fuel(due, fx, fy, long, most, f, Ro.size(i), ps, n, ft, met))
    case False{}:
      +hg = K.p2.fst(Sl.Good(Sl.Linked{ss, n, z, a, r, ns}, Rs.Funs(ps)), K.P2(Fn.Valid(Rs.Funs(ps), ds), Wo.Labs(Rs.Funs(ps), n)), l)
      new.none(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.new{M.Mod.bytes(Mod(z, ss, n, a, r, ns)), W.Wasm.Engine{lim, oks, False{}, cs, bits}}, St.Cell{Start(ps), Sta.State(So.Most(lim), oks)}, live,
        new.refused(live, False{}, f, Mod(z, ss, n, a, r, ns), i, lim, oks, cs, bits, mod.fine(z, ss, n, a, r, ns, ps, ds, l), mod.count(z, ss, n, a, r, ns, ps, hg)), g => Tu.Cost(g, Rs.Funs(ps), n), fuel(due, fx, fy, long, most, f, Ro.size(i), ps, n, ft, met))

def new.step(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +f: Nat, +i: T.Bytes(), +w: T.Bytes(), d: W.Wasm.Engine, +y: St.Cell, +live: H.Live, h: Rs.New.at(due, fx, fy, w, d, y), free: @+a: Nat -> @+n: Nat -> {H.Live.safe(live, a, n) == True{} : Bool}, met: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(i))) ->
  Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.new{w, d}, y, live):
  match d:
    case W.Wasm.Engine{+lim, +oks, +acc, +cs, +bits}:
      (+ps, h1) = h
      (+ds, h2) = h1
      (+ss, h3) = h2
      (+n, h4) = h3
      (+z, h5) = h4
      (+a, h6) = h5
      (+r, h7) = h6
      (+ns, h8) = h7
      (+ey, h9) = h8
      (+ew, h10) = h9
      (+l, h11) = h10
      (+el, +ft) = h11
      %Equal.sym(St.Cell, y, St.Cell{Start(ps), Sta.State(So.Most(lim), oks)}, ey) : Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.new{w, W.Wasm.Engine{lim, oks, acc, cs, bits}}, _, live)
      %Equal.sym(T.Bytes(), w, M.Mod.bytes(Mod(z, ss, n, a, r, ns)), ew) : Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.new{_, W.Wasm.Engine{lim, oks, acc, cs, bits}}, St.Cell{Start(ps), Sta.State(So.Most(lim), oks)}, live)
      new.at(acc, due, fx, fy, long, most, f, i, live, z, ss, n, a, r, ns, ps, ds, lim, oks, cs, bits, l, el, ft, free, met)

# Any step
# --------

def step(on: Bool, x: Rs.Res(), +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +y: St.Cell, w: Rs.Rel(on, due, fx, fy, long, x, y), +live: H.Live, free: @+a: Nat -> @+n: Nat -> {H.Live.safe(live, a, n) == True{} : Bool}, +f: Nat, +i: T.Bytes(), +most: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(i))) ->
  Step(due, fx, fy, long, most, f, i, x, y, live):
  match on x:
    case True{} Wh.Wasm.Resident.live{+inst}:
      live.step(due, fx, fy, long, most, f, i, inst, y, live, w, free, met)
    case False{} Wh.Wasm.Resident.live{+inst}:
      live.step(due, fx, fy, long, most, f, i, inst, y, live, w, free, met)
    case False{} Wh.Wasm.Resident.new{+q, +d}:
      new.step(due, fx, fy, long, most, f, i, q, d, y, live, w, free, met)
    case True{} Wh.Wasm.Resident.new{+q, +d}:
      Empty.absurd(Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.new{q, d}, y, live), w)
    case True{} Wh.Wasm.Resident.closed{+o}:
      Empty.absurd(Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.closed{o}, y, live), w)
    case False{} Wh.Wasm.Resident.closed{+o}:
      Empty.absurd(Step(due, fx, fy, long, most, f, i, Wh.Wasm.Resident.closed{o}, y, live), w)

# the relation does not look at long
def rel.long(a: Rs.Res(), -due: Bool, -fx: Nat, -fy: Nat, -long: Nat, -b: St.Cell, h: Rs.Rel(True{}, due, fx, fy, 0n, a, b)) -> Rs.Rel(True{}, due, fx, fy, long, a, b):
  match a:
    case Wh.Wasm.Resident.live{_}:
      h
    case Wh.Wasm.Resident.new{_, _}:
      h
    case Wh.Wasm.Resident.closed{_}:
      h

def Any(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, y: Maybe<&2, H.Pulse<St.Cell>>, x: Maybe<&2, H.Pulse<Rs.Res()>>) -> Data:
  G.Pulse.same(Rs.Res(), St.Cell, a => b => Rs.Rel(True{}, due, fx, fy, long, a, b), due, y, x)

def same.long(y: Maybe<&2, H.Pulse<St.Cell>>, x: Maybe<&2, H.Pulse<Rs.Res()>>, -due: Bool, -fx: Nat, -fy: Nat, -long: Nat, h: Rs.Same(due, fx, fy, y, x)) -> Any(due, fx, fy, long, y, x):
  match y x:
    case None{} _:
      Unit{}
    case Some{H.Pulse.end{_, _}} Some{H.Pulse.end{_, _}}:
      h
    case Some{H.Pulse.end{_, _}} Some{H.Pulse.reply{_, _}}:
      h
    case Some{H.Pulse.end{_, _}} None{}:
      h
    case Some{H.Pulse.reply{+b, _}} Some{H.Pulse.reply{+a, _}}:
      (e, k) = h
      (e, rel.long(a, due, fx, fy, long, b, k))
    case Some{H.Pulse.reply{_, _}} Some{H.Pulse.end{_, _}}:
      h
    case Some{H.Pulse.reply{_, _}} None{}:
      h

def step.long(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +f: Nat, +i: T.Bytes(), +x: Rs.Res(), +y: St.Cell, +live: H.Live, h: Step(due, fx, fy, long, most, f, i, x, y, live)) ->
  Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(i)) & Any(due, fx, fy, long, St.Cell.drive(G.Live.none(), False{}, g, y, i), Wh.Wasm.drive(live, False{}, f, x, i))>:
  (+g, h1) = h
  (h2, h3) = h1
  (g, (h2, same.long(St.Cell.drive(G.Live.none(), False{}, g, y, i), Wh.Wasm.drive(live, False{}, f, x, i), due, fx, fy, long, h3)))

# LEMMA
def steps(+on: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: Rs.Res(), +y: St.Cell, +w: Rs.Rel(on, due, fx, fy, long, x, y), +live: H.Live, +mapped: Bool, fair: Ro.Live.is_fair(live, Nil{}), far: {mapped == False{} : Bool}, +f: Nat, +i: T.Bytes(), +most: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(i))) ->
  Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(i)) & G.Pulse.same(Rs.Res(), St.Cell, a => b => Rs.Rel(True{}, due, fx, fy, long, a, b), due, St.Cell.drive(G.Live.none(), False{}, g, y, i), Wh.Wasm.drive(live, mapped, f, x, i))>:
  %Equal.sym(Bool, mapped, False{}, far) : Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(i)) & Any(due, fx, fy, long, St.Cell.drive(G.Live.none(), False{}, g, y, i), Wh.Wasm.drive(live, _, f, x, i))>
  step.long(due, fx, fy, long, most, f, i, x, y, live, step(on, x, due, fx, fy, long, y, w, live, +a => +n => fair(a)(n)({==}), f, i, most, met))

# LEMMA
def goes(+n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +ns: B.Names, +w: T.Bytes(), +d: W.Wasm.Engine, +y: St.Cell, +t: Ro.Talk, +h: Rs.New.at(due, fx, fy, w, d, y),
  g: Ro.Role.goes(~St.Cell, ~St.Cell.read, ~St.Cell.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fy, long, most}, ns, y, t)) ->
  Ro.Role.goes(~Rs.Res(), ~Wh.Wasm.read, ~Wh.Wasm.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fx, long, most}, ns, Wh.Wasm.Resident.new{w, d}, t):
  G.goes.map(~Rs.Res(), ~St.Cell, ~Rs.Rel, ~Wh.Wasm.read, ~St.Cell.read, ~Wh.Wasm.drive, ~St.Cell.drive, ~Rs.reads, ~steps, n, r, main, False{}, due, fx, fy, long, most, ns, Wh.Wasm.Resident.new{w, d}, y, h, t, g)

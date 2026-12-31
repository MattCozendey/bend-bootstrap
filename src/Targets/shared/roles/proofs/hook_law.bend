# roles: the hook gets a value, or none
# =====================================
#
# LAWS reply, refuse: Reply.law and Refuse.law of steps.bend, from work_any.bend and what is known of a helper (helper_known.bend, hook_found.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./steps.bend as Sp
import ./main_goes.bend as Mg
import ./main_end_spec.bend as Me
import ./main_rests.bend as Mr
import ./role_fine.bend as Rf
import ./built.bend as Bt
import ./hook_found.bend as Hk
import ./helper_known.bend as Wk
import ./collect_room.bend as Cr
import ./collect_talk.bend as Ct
import ./collect_laid.bend as La
import ./work_collect.bend as Wco
import ./work_room.bend as Wr
import ./work_any.bend as Wy
import ./layout_fits.bend as Lf
import ./valid_big.bend as Bg

# What the hook needs
# -------------------

def Fits(memory: Rt.Layout) -> Data:
  {Lm.Layout.fits(Sl2.Layout.role(memory)) == True{} : Bool}

def Hooked(r: Sa.Role) -> Data:
  match r:
    case Sa.Role{_, +gs, +b, _, _, _}: Mg.Name(gs, Wo.Fun.reply(b, Tu.pays()))

def hooked(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: Fits(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run)) -> Hooked(r):
  match run of:
    case Ro.Run{+q, +p, +i, +rs} Tuple{Tuple{+good, +e}, Tuple{+er, _}}:
      %Equal.sym(Sa.Role, r, Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), er) : Hooked(_)
      Hk.worker(~memory, ~limits, fits, src, q, Bt.ok(~limits, q, p, i, rs, good), e)

def slots.in(+y0: Rt.Layout, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, h: Wr.Role.asks(y0, Sa.Role{x, gs, b, s, cs, pg})) -> Gc.And(Ss.Fix.fine(x), Mr.Slots.fine(x, s)):
  match x s h:
    case Ss.Fix{+z, +l, +max, +st, +ps} Sl2.Slots{+a, +c} Tuple{Tuple{+ez, Tuple{+es, _}}, Tuple{+fine, Tuple{_, Tuple{+la, +rm}}}}:
      +e2 = {Equal.cong(Sl2.Slots, Nat, v => Sl2.Slots.states(v), Sl2.Slots{a, c}, Sl2.Slots.of(y0), es) : {a == Rt.Layout.start(y0) : Nat}}
      (fine, Wco.in.of(z, a, c, (%Equal.sym(Nat, a, Rt.Layout.start(y0), e2) : Gc.Le(40n, _); la), (%Equal.sym(Rt.Layout, z, Sl2.Layout.role(y0), ez) : Ct.Room(_, Sl2.Slots{a, c}, 40n); (%Equal.sym(Sl2.Slots, Sl2.Slots{a, c}, Sl2.Slots.of(y0), es) : Ct.Room(Sl2.Layout.role(y0), _, 40n); rm))))

def asks.known(+y: Rt.Layout, +r: Sa.Role, h: Wk.Known(y, r)) -> Wr.Role.asks(y, r):
  (a, _) = h
  a

def Most(+r: Sa.Role) -> Nat:
  2n+Wr.Steps(r)

# The laws
# --------

def reply.with(+y0: Rt.Layout, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +found: Mg.Name(gs, Wo.Fun.reply(b, Tu.pays())), +asks: Wr.Role.asks(y0, Sa.Role{x, gs, b, s, cs, pg}), fi: Gc.And(Ss.Fix.fine(x), Mr.Slots.fine(x, s)),
  +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here,
  +w: Sa.Work.runs(Sa.Role{x, gs, b, s, cs, pg}, t, us, k, o, i, Ss.Give.call(v, [Sa.Hook.frame()]), ds, vs, qs, g, ws, h), +n: Nat) -> Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Sp.Runs.near(qs, i), Most(Sa.Role{x, gs, b, s, cs, pg}), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), gs)):
  (+fine, +in) = fi
  Wy.replied(x, gs, b, Tu.pays(), found, s, cs, pg, t, us, k, o, i, v, ds, vs, qs, g, ws, h, fine, in, y0, asks, w, n)

def refuse.with(+y0: Rt.Layout, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +found: Mg.Name(gs, Wo.Fun.reply(b, Tu.pays())), +asks: Wr.Role.asks(y0, Sa.Role{x, gs, b, s, cs, pg}), fi: Gc.And(Ss.Fix.fine(x), Mr.Slots.fine(x, s)),
  +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here,
  +w: Sa.Work.refuses(Sa.Role{x, gs, b, s, cs, pg}, t, us, k, o, ds, vs, qs, g, ws, h), +n: Nat) -> Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Sp.Runs.near(qs, 0n), Most(Sa.Role{x, gs, b, s, cs, pg}), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), gs)):
  (+fine, +in) = fi
  Wy.refused(x, gs, b, Tu.pays(), found, s, cs, pg, t, us, k, o, ds, vs, qs, g, ws, h, fine, in, y0, asks, w, n)

def reply.role(+y0: Rt.Layout, r: Sa.Role, +found: Hooked(r), asks: Wr.Role.asks(y0, r), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here,
  w: Sa.Work.runs(r, t, us, k, o, i, Ss.Give.call(v, [Sa.Hook.frame()]), ds, vs, qs, g, ws, h), +n: Nat) -> Sp.Work.next(r, t, us, Sp.Runs.near(qs, i), Most(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match r found asks w:
    case Sa.Role{+x, +gs, +b, +s, +cs, +pg} +f1 +a1 +w1: reply.with(y0, x, gs, b, s, cs, pg, f1, a1, slots.in(y0, x, gs, b, s, cs, pg, a1), t, us, k, o, i, v, ds, vs, qs, g, ws, h, w1, n)

def refuse.role(+y0: Rt.Layout, r: Sa.Role, +found: Hooked(r), asks: Wr.Role.asks(y0, r), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here,
  w: Sa.Work.refuses(r, t, us, k, o, ds, vs, qs, g, ws, h), +n: Nat) -> Sp.Work.next(r, t, us, Sp.Runs.near(qs, 0n), Most(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match r found asks w:
    case Sa.Role{+x, +gs, +b, +s, +cs, +pg} +f1 +a1 +w1: refuse.with(y0, x, gs, b, s, cs, pg, f1, a1, slots.in(y0, x, gs, b, s, cs, pg, a1), t, us, k, o, ds, vs, qs, g, ws, h, w1, n)

# LAWS: with most steps at least
def reply(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +fits: Fits(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run),
  +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here,
  +w: Sa.Work.runs(r, t, us, k, o, i, Ss.Give.call(v, [Sa.Hook.frame()]), ds, vs, qs, g, ws, h), +n: Nat, +most: Nat, +le: Gc.Le(Most(r), most)) -> Sp.Work.next(r, t, us, Sp.Runs.near(qs, i), most, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  Wy.wide(r, t, us, Sp.Runs.near(qs, i), Most(r), most, le, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)),
    reply.role(memory, r, hooked(~memory, ~limits, fits, src, max, names, r, run, of), asks.known(memory, r, Wk.known(~memory, ~limits, laid, src, max, names, r, run, of)), t, us, k, o, i, v, ds, vs, qs, g, ws, h, w, n))

def refuse(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +fits: Fits(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run),
  +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here,
  +w: Sa.Work.refuses(r, t, us, k, o, ds, vs, qs, g, ws, h), +n: Nat, +most: Nat, +le: Gc.Le(Most(r), most)) -> Sp.Work.next(r, t, us, Sp.Runs.near(qs, 0n), most, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  Wy.wide(r, t, us, Sp.Runs.near(qs, 0n), Most(r), most, le, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)),
    refuse.role(memory, r, hooked(~memory, ~limits, fits, src, max, names, r, run, of), asks.known(memory, r, Wk.known(~memory, ~limits, laid, src, max, names, r, run, of)), t, us, k, o, ds, vs, qs, g, ws, h, w, n))

# For both targets
# ----------------

def reply.wasm() -> Sp.Reply.law(~Tune.layout(), ~Tune.limits(), ~(r => Most(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +k => +o => +i => +v => +ds => +vs => +qs => +g => +ws => +h => +w => +n =>
    reply(~Tune.layout(), ~Tune.limits(), La.wasm(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm()), src, max, names, r, run, of, t, us, k, o, i, v, ds, vs, qs, g, ws, h, w, n, Most(r), K.le.refl(Most(r)))

def refuse.wasm() -> Sp.Refuse.law(~Tune.layout(), ~Tune.limits(), ~(r => Most(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +k => +o => +ds => +vs => +qs => +g => +ws => +h => +w => +n =>
    refuse(~Tune.layout(), ~Tune.limits(), La.wasm(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm()), src, max, names, r, run, of, t, us, k, o, ds, vs, qs, g, ws, h, w, n, Most(r), K.le.refl(Most(r)))

def reply.spirv() -> Sp.Reply.law(~Stu.layout(), ~Stu.limits(), ~(r => Most(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +k => +o => +i => +v => +ds => +vs => +qs => +g => +ws => +h => +w => +n =>
    reply(~Stu.layout(), ~Stu.limits(), La.spirv(), Bg.fits.at(~Stu.layout(), Stu.layout(), {==}, Lf.spirv()), src, max, names, r, run, of, t, us, k, o, i, v, ds, vs, qs, g, ws, h, w, n, Most(r), K.le.refl(Most(r)))

def refuse.spirv() -> Sp.Refuse.law(~Stu.layout(), ~Stu.limits(), ~(r => Most(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +k => +o => +ds => +vs => +qs => +g => +ws => +h => +w => +n =>
    refuse(~Stu.layout(), ~Stu.limits(), La.spirv(), Bg.fits.at(~Stu.layout(), Stu.layout(), {==}, Lf.spirv()), src, max, names, r, run, of, t, us, k, o, ds, vs, qs, g, ws, h, w, n, Most(r), K.le.refl(Most(r)))

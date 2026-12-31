# roles: a helper goes on after its row
# =====================================
#
# LAW go: Go.law of steps.bend, with the functions that Work.built says. The cell of the stop is right in the heap (Resumes of work_row_spec.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../cut.bend as Cu
import ../names.bend as Nm
import ../slots.bend as Sl2
import ../worker.bend as Wo
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./steps.bend as Sp
import ./main_goes.bend as Mg
import ./work_row_spec.bend as Ws
import ./help_linked.bend as Hl
import ./work_row.bend as Wrw
import ./work_go.bend as Wg
import ./work_any.bend as Wy

# What the builder gives
# ----------------------

def Found(+gs: R.Funs(), +b: Nat, +s: Sl2.Slots) -> Data:
  Gc.And(Mg.Name(gs, Wo.Fun.next(b, s)), Gc.Funs.in(Wo.Funs.resume(Wo.Words.most(), b, 0n), gs))

def found.of(+y0: Rt.Layout, +b: Nat, +s: Sl2.Slots, +es: {s == Sl2.Slots.of(y0) : Sl2.Slots}, +ns: Nm.Names, +ps: List<&2, Wo.Part>, +gs: R.Funs(), h: Hl.Each(b, y0, ns, ps, gs)) -> Found(gs, b, s):
  match h:
    case Tuple{Tuple{_, Tuple{+nx, _}}, Tuple{+rs, _}}:
      %Equal.sym(Sl2.Slots, s, Sl2.Slots.of(y0), es) : Found(gs, b, _)
      (nx, rs)

# The three stops
# ---------------

def base.of(+m: List<&2, Nt.Wd>, +g: Gc.Regs, +i: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +e: {Nt.Mem.get(m, Wo.Base.at()) == Nt.Wd.adr{Gc.Regs.hp(g)} : Nt.Wd}) -> Sa.Base.at(Ss.Here{m, g, i, new, old}):
  (Gc.Regs.hp(g), (e, K.le.refl(Gc.Regs.hp(g))))

def go.with(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), js: List<&2, Th.Call>, c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here, k: Ss.Here, f: Found(gs, b, s),
  cell: Sp.Stop.has_cell(c), fi: Sa.Stop.fine(js, c, cs, Ss.Fix.bs(x), us), w: Ws.Work.goes(Sa.Role{x, gs, b, s, cs, pg}, t, us, js, c, qs, h, k), +n: Nat, +e: Nt.Res, st: Ws.Starts(Sa.Role{x, gs, b, s, cs, pg}, c, k, n, e)) ->
  Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, e):
  match js c k f cell fi w st:
    case Nil{} Sa.Stop.none{} _ _ no _ _ _: Empty.absurd(Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, e), no)
    case Nil{} Sa.Stop.refused{} _ _ _ no _ _: Empty.absurd(Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, e), no)
    case Nil{} Sa.Stop.at{_} _ _ _ no _ _: Empty.absurd(Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, e), no)
    case Con{Th.Call{_, _}, Nil{}} Sa.Stop.none{} _ _ no _ _ _: Empty.absurd(Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, e), no)
    case Con{Th.Call{_, _}, Nil{}} Sa.Stop.next{} _ _ _ no _ _: Empty.absurd(Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, e), no)
    case Con{Th.Call{_, _}, Con{_, _}} Sa.Stop.none{} _ _ no _ _ _: Empty.absurd(Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, e), no)
    case Con{Th.Call{_, _}, Con{_, _}} Sa.Stop.next{} _ _ _ no _ _: Empty.absurd(Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, e), no)
    case Con{Th.Call{_, _}, Con{_, _}} Sa.Stop.refused{} _ _ _ no _ _: Empty.absurd(Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, e), no)
    case Con{Th.Call{_, _}, Con{_, _}} Sa.Stop.at{_} _ _ _ no _ _: Empty.absurd(Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, e), no)
    case Nil{} Sa.Stop.next{} Ss.Here{+m, +g, +i, +new, +old} Tuple{+nx, +rs} _ _ w1 Tuple{+eb, Tuple{+wd, Tuple{+holds, +er}}}:
      %Equal.sym(Nt.Res, e, Gc.Fn.run(n, Nt.Fn.rt{Wo.Code.resume(b, 0n)}, [wd], Ss.Here.state(Ss.Here{m, g, i, new, old}), gs), er) : Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, _)
      Wg.next.steps(n, x, fine, gs, b, s, cs, pg, t, us, qs, Ss.Here{m, g, i, new, old}, 1n, {==}, nx, Wrw.resume.zero(0n, b, gs, {==}, rs), wd, holds,
        Wg.went(x, gs, b, s, cs, pg, t, us, Nil{}, Sa.Stop.next{}, qs, h, Ss.Here{m, g, i, new, old}, base.of(m, g, i, new, old, eb), w1))
    case Con{Th.Call{+j, +o}, Nil{}} Sa.Stop.refused{} Ss.Here{+m, +g, +i, +new, +old} Tuple{_, +rs} _ _ w1 Tuple{+eb, Tuple{+wd, Tuple{+holds, +er}}}:
      %Equal.sym(Nt.Res, e, Gc.Fn.run(n, Nt.Fn.rt{Wo.Code.resume(b, 2n)}, [wd], Ss.Here.state(Ss.Here{m, g, i, new, old}), gs), er) : Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, _)
      Wg.refused.steps(n, x, fine, gs, b, s, cs, pg, t, us, j, o, qs, Ss.Here{m, g, i, new, old}, 1n, {==}, Wrw.resume.zero(2n, b, gs, {==}, rs), wd, holds,
        Wg.went(x, gs, b, s, cs, pg, t, us, [Th.Call{j, o}], Sa.Stop.refused{}, qs, h, Ss.Here{m, g, i, new, old}, base.of(m, g, i, new, old, eb), w1))
    case Con{Th.Call{+j, +o}, Nil{}} Sa.Stop.at{+d} Ss.Here{+m, +g, +i, +new, +old} Tuple{_, +rs} _ Tuple{+job, +lt} w1 Tuple{+eb, Tuple{+wd, Tuple{+holds, +er}}}:
      +q = {Gc.Tree.count(Ss.Call.trees(d)) : Nat}
      %Equal.sym(Nt.Res, e, Gc.Fn.run(n, Nt.Fn.rt{Wo.Code.resume(b, q)}, [wd], Ss.Here.state(Ss.Here{m, g, i, new, old}), gs), er) : Sp.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Wg.Start.near(qs), 1n, n, _)
      Wg.at.steps(n, x, fine, gs, b, s, cs, pg, t, us, j, o, d, qs, Ss.Here{m, g, i, new, old}, 1n, {==}, Wrw.resume.zero(q, b, gs, lt, rs), wd, holds,
        Wg.went(x, gs, b, s, cs, pg, t, us, [Th.Call{j, o}], Sa.Stop.at{d}, qs, h, Ss.Here{m, g, i, new, old}, base.of(m, g, i, new, old, eb), w1), job)

def goes.fine(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +js: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here, +k: Ss.Here, w: Ws.Work.goes(Sa.Role{x, gs, b, s, cs, pg}, t, us, js, c, qs, h, k)) -> Sa.Stop.fine(js, c, cs, Ss.Fix.bs(x), us):
  match w:
    case Tuple{Tuple{_, Tuple{_, a}}, _}: a

def go.role(+y0: Rt.Layout, +ns: Nm.Names, +names: B.Names, r: Sa.Role, built: Ws.Work.built(y0, ns, names, r), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +js: List<&2, Th.Call>, +c: Sa.Stop, cell: Sp.Stop.has_cell(c), +qs: Th.Nexts(), +h: Ss.Here, +k: Ss.Here, w: Ws.Work.goes(r, t, us, js, c, qs, h, k), +n: Nat, +e: Nt.Res, st: Ws.Starts(r, c, k, n, e)) ->
  Sp.Work.next(r, t, us, Wg.Start.near(qs), 1n, n, e):
  match r built w st:
    case Sa.Role{+x, +gs, +b, +s, +cs, +pg} Tuple{Tuple{_, Tuple{+es, _}}, Tuple{_, Tuple{+fine, Tuple{_, +fs}}}} +w1 st1:
      go.with(x, fine, gs, b, s, cs, pg, t, us, js, c, qs, h, k, found.of(y0, b, s, es, ns, Wo.Cuts.parts(cs, ns), gs, Hl.each.of(b, y0, ns, Wo.Cuts.parts(cs, ns), gs, fs)), cell, goes.fine(x, gs, b, s, cs, pg, t, us, js, c, qs, h, k, w1), w1, n, e, st1)

def go.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +js: List<&2, Th.Call>, +c: Sa.Stop, cell: Sp.Stop.has_cell(c), +qs: Th.Nexts(), +h: Ss.Here, +k: Ss.Here, w: Ws.Work.goes(r, t, us, js, c, qs, h, k), +n: Nat, +e: Nt.Res, st: Ws.Starts(r, c, k, n, e)) ->
  Sp.Work.next(r, t, us, Wg.Start.near(qs), 1n, n, e):
  match run of:
    case Ro.Run{+q, +p, +i, +rs} Tuple{_, Tuple{_, Tuple{_, built}}}: go.role(memory, Nm.Prog.names(q), names, r, built, t, us, js, c, cell, qs, h, k, w, n, e, st)

# LAW: with most steps at least
def go(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +js: List<&2, Th.Call>, +c: Sa.Stop, cell: Sp.Stop.has_cell(c), +qs: Th.Nexts(), +h: Ss.Here, +k: Ss.Here, w: Ws.Work.goes(r, t, us, js, c, qs, h, k), +n: Nat, +e: Nt.Res, st: Ws.Starts(r, c, k, n, e), +most: Nat, +le: Gc.Le(1n, most)) ->
  Sp.Work.next(r, t, us, Wg.Start.near(qs), most, n, e):
  Wy.wide(r, t, us, Wg.Start.near(qs), 1n, most, le, n, e, go.of(~memory, ~limits, src, max, names, r, run, of, t, us, js, c, cell, qs, h, k, w, n, e, st))

# For both targets
# ----------------

def wasm() -> Sp.Go.law(~Tune.layout(), ~Tune.limits(), ~(r => Sp.One(r))):
  +src => +max => +names => +r => +run => of => +t => +us => +js => +c => cell => +qs => +h => +k => w => +n => +e => st => go(~Tune.layout(), ~Tune.limits(), src, max, names, r, run, of, t, us, js, c, cell, qs, h, k, w, n, e, st, 1n, {==})

def spirv() -> Sp.Go.law(~Stu.layout(), ~Stu.limits(), ~(r => Sp.One(r))):
  +src => +max => +names => +r => +run => of => +t => +us => +js => +c => cell => +qs => +h => +k => w => +n => +e => st => go(~Stu.layout(), ~Stu.limits(), src, max, names, r, run, of, t, us, js, c, cell, qs, h, k, w, n, e, st, 1n, {==})

# In the text of steps.bend
# -------------------------

def cell.of(c: Sa.Stop, h: Sp.Stop.has_cell(c)) -> Gs.Cell(c):
  match c h:
    case Sa.Stop.none{} no:
      no
    case Sa.Stop.next{} _:
      Unit{}
    case Sa.Stop.refused{} _:
      Unit{}
    case Sa.Stop.at{_} _:
      Unit{}

def law.wasm() -> Sp.Go.law(~Tune.layout(), ~Tune.limits(), ~(r => Sp.One(r))):
  +src => +max => +names => +r => +run => is_of => +t => +us => +js => +c => h => wasm()(src)(max)(names)(r)(run)(is_of)(t)(us)(js)(c)(cell.of(c, h))

def law.spirv() -> Sp.Go.law(~Stu.layout(), ~Stu.limits(), ~(r => Sp.One(r))):
  +src => +max => +names => +r => +run => is_of => +t => +us => +js => +c => h => spirv()(src)(max)(names)(r)(run)(is_of)(t)(us)(js)(c)(cell.of(c, h))

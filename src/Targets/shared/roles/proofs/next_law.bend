# roles: Next.law of steps.bend for the helper of a program
# =========================================================
#
# fun_next.bend has Fun.next for a role in parts. Here the parts come from Work.is_of. LAW next: Next.law, for any number of steps that is large enough.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_env.bend as Sv
import ../../../../Compiler/Select/proofs/sim_val.bend as Va
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tu
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../main.bend as Ma
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./mark.bend as Mk
import ./call_spec.bend as C
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_cell.bend as Mc
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_settle.bend as Se
import ./work_calls.bend as Wc
import ./cut_own.bend as Co2
import ./work_counts.bend as Wk
import ./work_start.bend as Ws
import ./work_any.bend as Wy
import ./work_room.bend as Wr
import ./work_room_next.bend as Wrn
import ./work_real.bend as Wre
import ./work_mix.bend as Mi
import ./steps.bend as Sb
import ./queue_spec.bend as Q
import ./queue_next.bend as Qn
import ./queue_proof.bend as Qp
import ./queue_calls.bend as Qa
import ./queue_submit.bend as Qs
import ./queue_facts.bend as Qf
import ./queue_run.bend as Qr
import ./slots_number.bend as Nu
import ./talk_slots.bend as Ts
import ./commands_held.bend as Ch
import ./field_spec.bend as S
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ./state.bend as Sa
import ./work_row_spec.bend as Wrs
import ./help_linked.bend as Hl
import ./work_collect.bend as Wco
import ./helper_known.bend as Wro
import ./collect_room.bend as Cr
import ./collect_talk.bend as Ct
import ./collect_laid.bend as La
import ./role_fine.bend as Rf
import ./fun_next.bend as Fu
import ../names.bend as Nm
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../Pair/body.bend as B
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu

# The slots have a name
# ---------------------

def slots.move(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +s2: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +same: St.Works.same(St.Talk.work(t), us), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, +n: Nat, +e: {s == s2 : Sl2.Slots}, at0: Sb.Work.idle(Sa.Role{x, gs, b, s, cs, pg}, t, us, ds, vs, qs, h), f: Sb.Work.idle(Sa.Role{x, gs, b, s2, cs, pg}, t, us, ds, vs, qs, h) -> Sb.Work.next(Sa.Role{x, gs, b, s2, cs, pg}, t, us, Sb.Idle.near(qs), Fu.Big(Sa.Role{x, gs, b, s2, cs, pg}), n, Wrn.Run(Sa.Role{x, gs, b, s2, cs, pg}, n, h))) -> Sb.Work.next(Sa.Role{x, gs, b, s, cs, pg}, t, us, Sb.Idle.near(qs), Fu.Big(Sa.Role{x, gs, b, s, cs, pg}), n, Wrn.Run(Sa.Role{x, gs, b, s, cs, pg}, n, h)):
  %Equal.sym(Sl2.Slots, s, s2, e) : Sb.Work.next(Sa.Role{x, gs, b, _, cs, pg}, t, us, Sb.Idle.near(qs), Fu.Big(Sa.Role{x, gs, b, _, cs, pg}), n, Wrn.Run(Sa.Role{x, gs, b, _, cs, pg}, n, h))
  f((%e : Sb.Work.idle(Sa.Role{x, gs, b, _, cs, pg}, t, us, ds, vs, qs, h); at0))

# The functions are there
# -----------------------

def Found3(+y0: Rt.Layout, +b: Nat, +gs: R.Funs()) -> Data:
  +a = Rt.Layout.start(y0)
  Gc.And(Qr.Found(Qn.Next(b, a, Qs.Count()), gs), Gc.And(Qr.Found(Sl2.Fun.free(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs), Qr.Found(Sl2.Fun.trim(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs)))

def found.of(+y0: Rt.Layout, +b: Nat, +ns: Nm.Names, +ps: List<&2, Wo.Part>, +gs: R.Funs(), h: Hl.Each(b, y0, ns, ps, gs)) -> Found3(y0, b, gs):
  match h:
    case Tuple{Tuple{_, Tuple{+nx, _}}, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{+fr, Tuple{+tr, _}}}, _}}}}}: (nx, (fr, tr))

def built.found(+y0: Rt.Layout, +ns: Nm.Names, +names: B.Names, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, h: Wrs.Work.built(y0, ns, names, Sa.Role{x, gs, b, s, cs, pg})) -> Found3(y0, b, gs):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +fs}}}}: found.of(y0, b, ns, Wo.Cuts.parts(cs, ns), gs, Hl.each.of(b, y0, ns, Wo.Cuts.parts(cs, ns), gs, fs))

# The helper of a program
# -----------------------

def with.asks(+y0: Rt.Layout, +z: Rt.Layout, +l: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +own: Co2.Cuts.own(cs), f: Found3(y0, b, gs), +asks: Wr.Role.asks(y0, Sa.Role{Ss.Fix{z, l, max, st, ps}, gs, b, s, cs, pg}), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +same: St.Works.same(St.Talk.work(t), us), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, +n: Nat, a: Wr.Role.asks(y0, Sa.Role{Ss.Fix{z, l, max, st, ps}, gs, b, s, cs, pg}), at0: Sb.Work.idle(Sa.Role{Ss.Fix{z, l, max, st, ps}, gs, b, s, cs, pg}, t, us, ds, vs, qs, h)) -> Sb.Work.next(Sa.Role{Ss.Fix{z, l, max, st, ps}, gs, b, s, cs, pg}, t, us, Sb.Idle.near(qs), Fu.Big(Sa.Role{Ss.Fix{z, l, max, st, ps}, gs, b, s, cs, pg}), n, Wrn.Run(Sa.Role{Ss.Fix{z, l, max, st, ps}, gs, b, s, cs, pg}, n, h)):
  match f a:
    case Tuple{+nx, Tuple{+fr, +tr}} Tuple{Tuple{+ez, Tuple{+es, _}}, Tuple{+fine, Tuple{_, Tuple{+la, +rm}}}}:
      +in = {Wco.in.of(z, Rt.Layout.start(y0), Qs.Count(), la, (%Equal.sym(Rt.Layout, z, Sl2.Layout.role(y0), ez) : Ct.Room(_, Sl2.Slots.of(y0), 40n); rm)) : Ke.Slots.in(z, Rt.Layout.start(y0), Qs.Count())}
      slots.move(Ss.Fix{z, l, max, st, ps}, gs, b, s, Sl2.Slots.of(y0), cs, pg, t, us, same, ds, vs, qs, h, n, es, at0,
        +at2 => Fu.next.at(z, l, max, st, ps, gs, b, Rt.Layout.start(y0), cs, pg, fine, own, in, nx, fr, tr, y0, (%es : Wr.Role.asks(y0, Sa.Role{Ss.Fix{z, l, max, st, ps}, gs, b, _, cs, pg}); asks), t, us, ds, vs, qs, same, h, at2, n))

def with.role(+y0: Rt.Layout, +ns: Nm.Names, +names: B.Names, r: Sa.Role, +own: Co2.Cuts.own(Sa.Role.cuts(r)), +asks: Wr.Role.asks(y0, r), built: Wrs.Work.built(y0, ns, names, r), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +same: St.Works.same(St.Talk.work(t), us), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, +n: Nat, at0: Sb.Work.idle(r, t, us, ds, vs, qs, h)) -> Sb.Work.next(r, t, us, Sb.Idle.near(qs), Fu.Big(r), n, Sb.Role.call(r, u => Wo.Code.next(u), n, Nil{}, h)):
  match r own asks built at0:
    case Sa.Role{Ss.Fix{+z, +l, +max, +st, +ps}, +gs, +b, +s, +cs, +pg} +own1 +asks1 b1 a1:
      with.asks(y0, z, l, max, st, ps, gs, b, s, cs, pg, own1, built.found(y0, ns, names, Ss.Fix{z, l, max, st, ps}, gs, b, s, cs, pg, b1), asks1, t, us, same, ds, vs, qs, h, n, asks1, a1)

def role.own(~memory: Rt.Layout, ~limits: Cfg.Limits, +q: Fs.Prog, +src: Rup.Source, +max: Nat, +r: Sa.Role, +e: {r == Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max) : Sa.Role}) -> Co2.Cuts.own(Sa.Role.cuts(r)):
  %Equal.sym(Sa.Role, r, Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), e) : Co2.Cuts.own(Sa.Role.cuts(_))
  Co2.worker(~memory, ~limits, q, src, Gc.Lim.none{}, max)

def next.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: Sb.Work.is_of(~memory, ~limits, src, max, names, r, run), +kn: Wro.Known(memory, r), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +same: St.Works.same(St.Talk.work(t), us), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, +n: Nat, at0: Sb.Work.idle(r, t, us, ds, vs, qs, h)) ->
  Sb.Work.next(r, t, us, Sb.Idle.near(qs), Fu.Big(r), n, Sb.Role.call(r, u => Wo.Code.next(u), n, Nil{}, h)):
  match run of kn:
    case Ro.Run{+q, +p, +i, +rs} Tuple{_, Tuple{+er, Tuple{_, +built}}} Tuple{+asks, _}:
      with.role(memory, Nm.Prog.names(q), names, r, role.own(~memory, ~limits, q, src, max, r, er), asks, built, t, us, same, ds, vs, qs, h, n, at0)

# LAW: Fun.next, with most steps at least
def next(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sb.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +same: St.Works.same(St.Talk.work(t), us), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, +n: Nat, +at0: Sb.Work.idle(r, t, us, ds, vs, qs, h), +most: Nat, +le: Gc.Le(Fu.Big(r), most)) ->
  Sb.Work.next(r, t, us, Sb.Idle.near(qs), most, n, Sb.Role.call(r, u => Wo.Code.next(u), n, Nil{}, h)):
  Wy.wide(r, t, us, Sb.Idle.near(qs), Fu.Big(r), most, le, n, Sb.Role.call(r, u => Wo.Code.next(u), n, Nil{}, h), next.of(~memory, ~limits, laid, src, max, names, r, run, of, Wro.known(~memory, ~limits, laid, src, max, names, r, run, of), t, us, same, ds, vs, qs, h, n, at0))

# For both targets
# ----------------

def wasm() -> Sb.Next.law(~Tune.layout(), ~Tune.limits(), ~(r => Fu.Big(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +same => +ds => +vs => +qs => +h => +at0 => +n => next(~Tune.layout(), ~Tune.limits(), La.wasm(), src, max, names, r, run, of, t, us, same, ds, vs, qs, h, n, at0, Fu.Big(r), K.le.refl(Fu.Big(r)))

def spirv() -> Sb.Next.law(~Stu.layout(), ~Stu.limits(), ~(r => Fu.Big(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +same => +ds => +vs => +qs => +h => +at0 => +n => next(~Stu.layout(), ~Stu.limits(), La.spirv(), src, max, names, r, run, of, t, us, same, ds, vs, qs, h, n, at0, Fu.Big(r), K.le.refl(Fu.Big(r)))

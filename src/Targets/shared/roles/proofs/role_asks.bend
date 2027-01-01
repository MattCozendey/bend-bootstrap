# roles: the helper that the builder gives can ask for room
# =========================================================
#
# Role.asks of work_room.bend for what Prog.worker gives: FACT asks, from the parts of Work.is_of of steps.bend. asks_role.bend has the functions, and
# collect_laid.bend the numbers of the two targets.

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../cut.bend as Cu
import ../names.bend as Nm
import ../slots.bend as Sl
import ../worker.bend as Wo
import ./role_fine.bend as Rf
import ./collect_room.bend as Rm
import ./collect_laid.bend as La
import ./collect_work.bend as Cw
import ./asks_role.bend as Ar
import ./work_room.bend as Wr
import ./work_room_next.bend as Wn
import ./work_row_spec.bend as Ws
import ./state.bend as Sa
import ./steps.bend as St

def laid.low(+y: Rt.Layout, h: Rm.Laid(y)) -> Gc.Le(40n, Rt.Layout.start(y)):
  (lo, _) = h
  lo

# for the blocks p of the role
def asks.with(+y: Rt.Layout, +laid: Rm.Laid(y), p: Fs.Prog, +max: Nat, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, linked: Gc.Funs.in(Cw.Funs(b, y), gs), fine: Rf.Role.fine(Sa.Role{Rf.Fix.of(Sl.Layout.role(y), Gc.Lim.none{}, max, p), gs, b, Sl.Slots.of(y), cs, q})) ->
  Wr.Role.asks(y, Sa.Role{Rf.Fix.of(Sl.Layout.role(y), Gc.Lim.none{}, max, p), gs, b, Sl.Slots.of(y), cs, q}):
  match p fine:
    case Fs.Prog{+st, +ps} Tuple{+fine, _}:
      (({==}, ({==}, {==})), (fine, (linked, (laid.low(y, laid), Rm.room(y, laid, 40n, {==})))))

def asks(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Rm.Laid(memory), +q: Fs.Prog, +src: Rup.Source, e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +max: Nat, fine: Rf.Role.fine(Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max))) ->
  Wr.Role.asks(memory, Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)):
  asks.with(memory, laid, Rf.Flow(~limits, q, Cu.End.call{}), max, Rf.Src.funs(~memory, src), Rf.First(~limits, q), Rf.Prog.cuts(q, Cu.End.call{}), q, Ar.worker(~memory, ~limits, q, src, e), fine)

# FACT: from Work.is_of
def helper(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Rm.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, h: St.Work.is_of(~memory, ~limits, src, max, names, r, run)) -> Wr.Role.asks(memory, r):
  match run h:
    case Ro.Run{+q, _, _, _} Tuple{Tuple{_, +e}, Tuple{+er, Tuple{+fine, _}}}:
      +r0 = Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)
      %Equal.sym(Sa.Role, r, r0, er) : Wr.Role.asks(memory, _)
      asks(~memory, ~limits, laid, q, src, e, max, (%er : Rf.Role.fine(_); fine))

# FACT: Fun.next is there (work_room_next.bend)
def next.in(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +ps: List<&2, Wo.Part>, +gs: List<&2, Nt.Fun>, h: Gc.Funs.in(Wo.Role.funs(b, y, ns, ps), gs)) -> {Nt.Fun.find(gs, Nt.Fn.rt{Wo.Code.next(b)}) == Some{Wo.Fun.next(b, Sl.Slots.of(y))} : Maybe<&2, Nt.Fun>}:
  (_, (e, _)) = h
  e

def built.next(+y: Rt.Layout, +ns: Nm.Names, +names: B.Names, r: Sa.Role, h: Ws.Work.built(y, ns, names, r)) -> Wn.Has(r):
  match r h:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Tuple{Tuple{_, Tuple{+es, _}}, Tuple{_, Tuple{_, Tuple{_, fs}}}}:
      %Equal.sym(Sl.Slots, s, Sl.Slots.of(y), es) : Wn.Has(Sa.Role{x, gs, b, _, cs, q})
      next.in(b, y, ns, Wo.Cuts.parts(cs, ns), gs, fs)

def next(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, h: St.Work.is_of(~memory, ~limits, src, max, names, r, run)) -> Wn.Has(r):
  match run h:
    case Ro.Run{+q, _, _, _} Tuple{_, Tuple{_, Tuple{_, built}}}:
      built.next(memory, Nm.Prog.names(q), names, r, built)

# With the numbers of the targets
# -------------------------------

def helper.wasm(+src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, h: St.Work.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run)) -> Wr.Role.asks(Tune.layout(), r):
  helper(~Tune.layout(), ~Tune.limits(), La.wasm(), src, max, names, r, run, h)

def helper.spirv(+src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, h: St.Work.is_of(~Stu.layout(), ~Stu.limits(), src, max, names, r, run)) -> Wr.Role.asks(Stu.layout(), r):
  helper(~Stu.layout(), ~Stu.limits(), La.spirv(), src, max, names, r, run, h)

def next.wasm(+src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, h: St.Work.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run)) -> Wn.Has(r):
  next(~Tune.layout(), ~Tune.limits(), src, max, names, r, run, h)

def next.spirv(+src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, h: St.Work.is_of(~Stu.layout(), ~Stu.limits(), src, max, names, r, run)) -> Wn.Has(r):
  next(~Stu.layout(), ~Stu.limits(), src, max, names, r, run, h)

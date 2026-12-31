# What the laws of a call ask of a helper
# =======================================
#
# FACT asks: the helper that the builder gives has what a collection asks for (Role.asks of work_room.bend). FACT ready: its blocks push no hook, and the
# hook is there (Ready of frames_over.bend). FACT known: all of it from Work.is_of of steps.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Spirv/tuning.bend as Tuns
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../worker.bend as Wo
import ./answer_law.bend as Al
import ./asks_role.bend as Ar
import ./block_entry.bend as Be
import ./collect_laid.bend as La
import ./collect_room.bend as Cr
import ./frames_over.bend as Fo
import ./free_flow.bend as Ff
import ./main_end_spec.bend as Me
import ./role_fine.bend as Rf
import ./role_found.bend as Rn
import ./state.bend as Sa
import ./steps.bend as St
import ./work_enter.bend as We
import ./work_room.bend as Wr
import ./work_round.bend as Wd

def start(+y: Rt.Layout, h: Cr.Laid(y)) -> Gc.Le(40n, Rt.Layout.start(y)):
  (a, _) = h
  a

def asks.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), q: Fs.Prog, +src: Rup.Source, +max: Nat, +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +fine: Rf.Role.fine(Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max))) ->
  Wr.Role.asks(memory, Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)):
  match q e fine:
    case Fs.Prog{+st, +ps} +e Tuple{+fx, _}:
      (({==}, ({==}, {==})), (fx, (Ar.worker(~memory, ~limits, Fs.Prog{st, ps}, src, e), (start(memory, laid), Cr.room(memory, laid, 40n, {==})))))

# what is known of the helper r
def Known(+y: Rt.Layout, +r: Sa.Role) -> Data:
  K.P2(Wr.Role.asks(y, r), K.P2(We.Fine(r), Fo.Ready(Wd.Role.bs(r))))

def fix.of(r: Sa.Role, h: Rf.Role.fine(r)) -> We.Fine(r):
  match r h:
    case Sa.Role{_, _, _, _, _, _} Tuple{a, _}:
      a

def bs.of(~memory: Rt.Layout, ~limits: Cfg.Limits, q: Fs.Prog, +src: Rup.Source, +max: Nat) -> {Wd.Role.bs(Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)) == Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})) : List<&2, Fl.Block>}:
  match q:
    case Fs.Prog{_, _}:
      {==}

def known.at(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +src: Rup.Source, +max: Nat, +q: Fs.Prog, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +good: St.Run.good(~limits, Ro.Run{q, p, i, rs}),
  +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +fine: Rf.Role.fine(Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max))) -> Known(memory, Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)):
  +r = Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)
  (asks.of(~memory, ~limits, laid, q, src, max, e, fine), (fix.of(r, fine), (%Equal.sym(List<&2, Fl.Block>, Wd.Role.bs(r), Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), bs.of(~memory, ~limits, q, src, max)) : Fo.Ready(_); Ff.run(~limits, q, p, i, rs, good))))

# FACT
def known(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, h: St.Work.is_of(~memory, ~limits, src, max, names, r, run)) -> Known(memory, r):
  match run h:
    case Ro.Run{+q, +p, +i, +rs} Tuple{Tuple{+good, +e}, Tuple{+er, Tuple{+fine, _}}}:
      %Equal.sym(Sa.Role, r, Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), er) : Known(memory, _)
      known.at(~memory, ~limits, laid, src, max, q, p, i, rs, good, e, (%er : Rf.Role.fine(_); fine))

# with the numbers of the targets, so that the solver sees them
def wasm(+src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, h: St.Work.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run)) -> Known(Tune.layout(), r):
  known(~Tune.layout(), ~Tune.limits(), La.wasm(), src, max, names, r, run, h)

def spirv(+src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, h: St.Work.is_of(~Tuns.layout(), ~Tuns.limits(), src, max, names, r, run)) -> Known(Tuns.layout(), r):
  known(~Tuns.layout(), ~Tuns.limits(), La.spirv(), src, max, names, r, run, h)

# The blocks of the helper
# ------------------------

def blocks.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +q: Fs.Prog, +src: Rup.Source, +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +ok: Ss.T(Fs.Prog.is_ok(Rf.Flow(~limits, q, Cu.End.call{}))),
  +f: Nt.Fn, +no: {Nt.Fn.is_eq(f, Cu.Hook.fn()) == False{} : Bool}, +fit: Ss.T(Fd.Fit(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Fs.Room.most())), +w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms()) ->
  Be.Entry(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Rf.Src.funs(~memory, src), f, w, vs, fs):
  Be.entry(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Rf.Src.funs(~memory, src), fit, f, w, vs, fs, +x => +g => Rn.work(~memory, ~limits, q, src, e, ok, f, no, x, g))

def fit.at(~memory: Rt.Layout, ~limits: Cfg.Limits, q: Fs.Prog, +src: Rup.Source, +max: Nat, h: Rf.Role.fine(Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max))) -> Ss.T(Fd.Fit(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Fs.Room.most())):
  match q h:
    case Fs.Prog{+st, +ps} Tuple{a, _}:
      Bk.fine.fit(Sl2.Layout.role(memory), Gc.Lim.none{}, max, Sl.Home.blocks(~limits, st), Rf.Homes(~limits, ps, Cu.End.call{}), a)

def funs.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +q: Fs.Prog, +src: Rup.Source, +max: Nat) -> {Me.Role.funs(Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)) == Rf.Src.funs(~memory, src) : List<&2, Nt.Fun>}:
  {==}

def Role.entry(+r: Sa.Role, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms()) -> Data:
  Be.Entry(Wd.Role.bs(r), Me.Role.funs(r), f, w, vs, fs)

def enters.at(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +q: Fs.Prog, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, fine: Al.Fine(q),
  +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +rf: Rf.Role.fine(Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)), +f: Nt.Fn, +no: {Nt.Fn.is_eq(f, Cu.Hook.fn()) == False{} : Bool}, +w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms()) ->
  Role.entry(Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), f, w, vs, fs):
  match fine:
    case Tuple{+ok, +a}:
      +r = Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)
      %Equal.sym(List<&2, Fl.Block>, Wd.Role.bs(r), Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), bs.of(~memory, ~limits, q, src, max)) : Be.Entry(_, Me.Role.funs(r), f, w, vs, fs)
      blocks.of(~memory, ~limits, q, src, e, Rf.flow(~limits, q, Cu.End.call{}, ok, a), f, no, fit.at(~memory, ~limits, q, src, max, rf), w, vs, fs)

# FACT: how a call of the block f enters its function, when f is not the hook
def enters(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, h: St.Work.is_of(~memory, ~limits, src, max, names, r, run),
  +f: Nt.Fn, +no: {Nt.Fn.is_eq(f, Cu.Hook.fn()) == False{} : Bool}, +w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms()) -> Role.entry(r, f, w, vs, fs):
  match run h:
    case Ro.Run{+q, +p, +i, +rs} Tuple{Tuple{+good, +e}, Tuple{+er, Tuple{+fine, _}}}:
      %Equal.sym(Sa.Role, r, Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), er) : Role.entry(_, f, w, vs, fs)
      enters.at(~memory, ~limits, src, max, q, p, i, rs, Al.good.fine(~limits, q, p, i, rs, good), e, (%er : Rf.Role.fine(_); fine), f, no, w, vs, fs)

def wasm.enters(+src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, h: St.Work.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run),
  +f: Nt.Fn, +no: {Nt.Fn.is_eq(f, Cu.Hook.fn()) == False{} : Bool}, +w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms()) -> Role.entry(r, f, w, vs, fs):
  enters(~Tune.layout(), ~Tune.limits(), src, max, names, r, run, h, f, no, w, vs, fs)

def spirv.enters(+src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, h: St.Work.is_of(~Tuns.layout(), ~Tuns.limits(), src, max, names, r, run),
  +f: Nt.Fn, +no: {Nt.Fn.is_eq(f, Cu.Hook.fn()) == False{} : Bool}, +w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms()) -> Role.entry(r, f, w, vs, fs):
  enters(~Tuns.layout(), ~Tuns.limits(), src, max, names, r, run, h, f, no, w, vs, fs)

# roles: the collections of a role that the builder gives have what they ask for
# ==============================================================================
#
# collect_here.bend asks for the slots, for a fine nursery, and for the runtime of a main in the functions of the role (Asks). FACT main: this is
# so for what Prog.main gives. FACT worker: the runtime of a helper is in what Prog.worker gives.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Se
import ../../../../Compiler/Select/proofs/sim_linked.bend as Lk
import ../../../../Compiler/Select/proofs/status_run.bend as Sr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../cut.bend as Cu
import ../names.bend as Nm
import ../main.bend as Ma
import ../worker.bend as Wo
import ./role_fine.bend as Rf
import ./valid_base.bend as Ba
import ./valid_main.bend as Vm
import ./valid_main_rt.bend as Tm
import ./collect_room.bend as Rm
import ./collect_laid.bend as La
import ./collect_main.bend as Cm
import ./collect_work.bend as Cw
import ./collect_here.bend as Ch
import ./enter_funs.bend as Ef

def Funs() -> Data:
  List<&2, Nt.Fun>

def Pts() -> Data:
  List<&2, Fs.Part>

# the functions rs that a list starts with are in it, since their names have rising numbers
def in.start(+rs: Funs(), +as: Funs(), +bs: Funs(), +t: {Lk.Funs.rise(rs, 0n) == True{} : Bool}) -> Gc.Funs.in(rs, Rf.Fcat(Rf.Fcat(rs, as), bs)):
  Sr.in.app(rs, Rf.Fcat(rs, as), bs, Lk.in.first(rs, as, 0n, t))

# The main
# --------

# the runtime of a main, as the two files of its laws have it, and its rising numbers: here with an open b and an open y
def main.funs(+b: Nat, +y: Rt.Layout) -> {Cm.Funs(b, y, Tu.pays()) == Tm.Funs(b, y) : Funs()}:
  {==}

def main.rise(+b: Nat, +y: Rt.Layout) -> {Lk.Funs.rise(Cm.Funs(b, y, Tu.pays()), 0n) == True{} : Bool}:
  {==}

def main.with(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Funs(), +ps: Pts(), +b: Nat, +ns: Nm.Names, few: Bool, +src: Rup.Source, e: {Ma.Main.with(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, few) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Gc.Funs.in(Cm.Funs(b, memory, Tu.pays()), Rf.Src.funs(~memory, src)):
  match few e:
    case True{} e:
      Rf.src.some(Ma.Main.of(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, Vm.Blocks(b, ns)), src, r => Gc.Funs.in(Cm.Funs(b, memory, Tu.pays()), Rf.Src.funs(~memory, r)), e,
        (%Vm.source.eq(~memory, ~limits, ss, ps, b, ns) : Gc.Funs.in(Cm.Funs(b, memory, Tu.pays()), Rf.Src.funs(~memory, _));
          Rf.src.funs(~memory, Tm.Funs(b, memory), Rf.Fcat(ss, Vm.Gl(b, memory, ns)), Vm.Hs(~limits, ps, b, memory, ns), Vm.Source(~memory, ~limits, ss, ps, b, ns), Vm.source.parts(~memory, ~limits, ss, ps, b, ns), r => Gc.Funs.in(Cm.Funs(b, memory, Tu.pays()), r),
            (%main.funs(b, memory) : Gc.Funs.in(Cm.Funs(b, memory, Tu.pays()), Rf.Fcat(Rf.Fcat(_, Rf.Fcat(ss, Vm.Gl(b, memory, ns))), Nt.Parts.funs(Vm.Hs(~limits, ps, b, memory, ns))));
              in.start(Cm.Funs(b, memory, Tu.pays()), Rf.Fcat(ss, Vm.Gl(b, memory, ns)), Nt.Parts.funs(Vm.Hs(~limits, ps, b, memory, ns)), main.rise(b, memory))))))
    case False{} e:
      K.none.some(Rup.Source, Gc.Funs.in(Cm.Funs(b, memory, Tu.pays()), Rf.Src.funs(~memory, src)), src, e)

# FACT: the premise Asks of collect_here.bend. e and fine are parts of Main.is_of of steps.bend
def main(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Rm.Laid(memory), q: Fs.Prog, +src: Rup.Source, e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +lq: Gc.Lim, +max: Nat, fine: Rf.Role.fine(Rf.Main.role(~memory, ~limits, q, src, lq, max))) ->
  Ch.Asks(memory, Tu.pays(), Rf.First(~limits, q), Rf.Src.funs(~memory, src)):
  match q e fine:
    case Fs.Prog{+st, +ps} e Tuple{Tuple{lay, _}, _}:
      +ss = Se.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      (laid, (lay, main.with(~memory, ~limits, ss, ps, Ba.At(ss), ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, e)))

# The helper
# ----------

# FACT: the runtime of a helper. e is a part of Work.is_of
def worker(~memory: Rt.Layout, ~limits: Cfg.Limits, q: Fs.Prog, +src: Rup.Source, e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) -> Gc.Funs.in(Cw.Funs(Rf.First(~limits, q), memory), Rf.Src.funs(~memory, src)):
  Ef.linked(~memory, ~limits, q, src, e)

# With the numbers of the targets
# -------------------------------

# y: the memory by its name. It is changed for its numbers in one step, or the kernel makes the runtime for both and compares the two
def main.at(~memory: Rt.Layout, ~limits: Cfg.Limits, +y: Rt.Layout, +es: {memory == y : Rt.Layout}, +laid: Rm.Laid(memory), q: Fs.Prog, +src: Rup.Source, e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +lq: Gc.Lim, +max: Nat, fine: Rf.Role.fine(Rf.Main.role(~memory, ~limits, q, src, lq, max))) ->
  Ch.Asks(y, Tu.pays(), Rf.First(~limits, q), Rf.Src.funs(~memory, src)):
  %es : Ch.Asks(_, Tu.pays(), Rf.First(~limits, q), Rf.Src.funs(~memory, src))
  main(~memory, ~limits, laid, q, src, e, lq, max, fine)

def worker.at(~memory: Rt.Layout, ~limits: Cfg.Limits, +y: Rt.Layout, +es: {memory == y : Rt.Layout}, q: Fs.Prog, +src: Rup.Source, e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) -> Gc.Funs.in(Cw.Funs(Rf.First(~limits, q), y), Rf.Src.funs(~memory, src)):
  %es : Gc.Funs.in(Cw.Funs(Rf.First(~limits, q), _), Rf.Src.funs(~memory, src))
  worker(~memory, ~limits, q, src, e)

def main.wasm(q: Fs.Prog, +src: Rup.Source, e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +lq: Gc.Lim, +max: Nat, fine: Rf.Role.fine(Rf.Main.role(~Tune.layout(), ~Tune.limits(), q, src, lq, max))) ->
  Ch.Asks(Tune.layout(), Tu.pays(), Rf.First(~Tune.limits(), q), Rf.Src.funs(~Tune.layout(), src)):
  main.at(~Tune.layout(), ~Tune.limits(), Tune.layout(), {==}, La.wasm(), q, src, e, lq, max, fine)

def worker.wasm(q: Fs.Prog, +src: Rup.Source, e: {Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) -> Gc.Funs.in(Cw.Funs(Rf.First(~Tune.limits(), q), Tune.layout()), Rf.Src.funs(~Tune.layout(), src)):
  worker.at(~Tune.layout(), ~Tune.limits(), Tune.layout(), {==}, q, src, e)

def main.spirv(q: Fs.Prog, +src: Rup.Source, e: {Ma.Prog.main(~Stu.layout(), ~Stu.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +lq: Gc.Lim, +max: Nat, fine: Rf.Role.fine(Rf.Main.role(~Stu.layout(), ~Stu.limits(), q, src, lq, max))) ->
  Ch.Asks(Stu.layout(), Tu.pays(), Rf.First(~Stu.limits(), q), Rf.Src.funs(~Stu.layout(), src)):
  main.at(~Stu.layout(), ~Stu.limits(), Stu.layout(), {==}, La.spirv(), q, src, e, lq, max, fine)

def worker.spirv(q: Fs.Prog, +src: Rup.Source, e: {Wo.Prog.worker(~Stu.layout(), ~Stu.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) -> Gc.Funs.in(Cw.Funs(Rf.First(~Stu.limits(), q), Stu.layout()), Rf.Src.funs(~Stu.layout(), src)):
  worker.at(~Stu.layout(), ~Stu.limits(), Stu.layout(), {==}, q, src, e)

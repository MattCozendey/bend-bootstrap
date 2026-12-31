# What the program of a role is made of
# =====================================
#
# FACTS main, worker: the blocks of the Role that belongs to a main, and of the one of its helper (role_fine.bend). These are: the start of the source
# program as Select makes it, for a main then its stubs, the homes that Select makes, and the two homes of the cuts and the hook. For a helper the list
# of the stubs is empty.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ./cut_ok.bend as Ck
import ./role_fine.bend as Rf
import ./state.bend as St
import ./stubs.bend as Sb
import ./valid_hook.bend as H

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# the start st with the blocks ss after it, and the homes ps with qs after them
def Form(+st: Bls(), +ss: Bls(), +ps: Pts(), +qs: Pts()) -> Bls():
  Fs.Prog.blocks(Fs.Prog{List.append(&2, Fl.Block, st, ss), List.append(&2, Fs.Part, ps, qs)})

# the homes of the cuts and of the hook
def Own(+ps: Pts(), +e: Cu.End) -> Pts():
  Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)), [H.Hook.block(e)])

def Role.blocks(r: St.Role) -> Bls():
  match r:
    case St.Role{x, _, _, _, _, _}:
      Ss.Fix.bs(x)

# FACT
def main(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +src: Rup.Source, +q: Gc.Lim, +max: Nat) ->
  {Role.blocks(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, q, max)) == Form(Sl.Home.blocks(~limits, st), St.Stubs(Sb.Next(Sl.Home.blocks(~limits, st))), J.Parts.join(~limits, ps), Own(ps, Cu.End.value{})) : Bls()}:
  {==}

# FACT
def worker(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +src: Rup.Source, +q: Gc.Lim, +max: Nat) ->
  {Role.blocks(Rf.Work.role(~memory, ~limits, Fs.Prog{st, ps}, src, q, max)) == Form(Sl.Home.blocks(~limits, st), Nil{}, J.Parts.join(~limits, ps), Own(ps, Cu.End.call{})) : Bls()}:
  %Equal.sym(Bls(), List.append(&2, Fl.Block, Sl.Home.blocks(~limits, st), Nil{}), Sl.Home.blocks(~limits, st), K.app.nil(Fl.Block, Sl.Home.blocks(~limits, st))) :
    {Fs.Prog.blocks(Fs.Prog{Sl.Home.blocks(~limits, st), List.append(&2, Fs.Part, J.Parts.join(~limits, ps), Own(ps, Cu.End.call{}))}) == Fs.Prog.blocks(Fs.Prog{_, List.append(&2, Fs.Part, J.Parts.join(~limits, ps), Own(ps, Cu.End.call{}))}) : Bls()}
  {==}

# With the limits of the WASM target
# ----------------------------------

def main.wasm(+st: Bls(), +ps: Pts(), +src: Rup.Source, +q: Gc.Lim, +max: Nat) ->
  {Role.blocks(Rf.Main.role(~Tune.layout(), ~Tune.limits(), Fs.Prog{st, ps}, src, q, max)) == Form(Sl.Home.blocks(~Tune.limits(), st), St.Stubs(Sb.Next(Sl.Home.blocks(~Tune.limits(), st))), J.Parts.join(~Tune.limits(), ps), Own(ps, Cu.End.value{})) : Bls()}:
  main(~Tune.layout(), ~Tune.limits(), st, ps, src, q, max)

def worker.wasm(+st: Bls(), +ps: Pts(), +src: Rup.Source, +q: Gc.Lim, +max: Nat) ->
  {Role.blocks(Rf.Work.role(~Tune.layout(), ~Tune.limits(), Fs.Prog{st, ps}, src, q, max)) == Form(Sl.Home.blocks(~Tune.limits(), st), Nil{}, J.Parts.join(~Tune.limits(), ps), Own(ps, Cu.End.call{})) : Bls()}:
  worker(~Tune.layout(), ~Tune.limits(), st, ps, src, q, max)

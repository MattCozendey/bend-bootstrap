# The roles of a pair have the blocks of their program
# =====================================================
#
# a_role_has_the_blocks (role_has.bend) for the two roles of role_fine.bend. So a run of the program that Select makes of p is one in the
# blocks of its main and of its helper, too.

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
import ../../../Spirv/tuning.bend as Stu
import ../cut.bend as Cu
import ./cut_ok.bend as Ck
import ./role_call.bend as Rc
import ./role_fine.bend as Rf
import ./role_has.bend as Rh
import ./state.bend as St
import ./stubs.bend as Sb
import ./valid_hook.bend as H

def Role.blocks(r: St.Role) -> List<&2, Fl.Block>:
  match r:
    case St.Role{x, _, _, _, _, _}:
      Ss.Fix.bs(x)

# LAW: the main of p has each block that Select makes of p
def main.has(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat, ok: {Fs.Prog.is_ok(p) == True{} : Bool}) -> Rc.Has(J.New(~limits, p), Role.blocks(Rf.Main.role(~memory, ~limits, p, src, q, max))):
  match p ok:
    case Fs.Prog{+st, +ps} o:
      +e = {Cu.End.value{} : Cu.End}
      +u = Sb.Next(Sl.Home.blocks(~limits, st))
      Rh.a_role_has_the_blocks(~limits, st, ps, St.Stubs(u), Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)), [H.Hook.block(e)]), Rh.stubs.rt(u), o)

# LAW: so does its helper
def work.has(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat, ok: {Fs.Prog.is_ok(p) == True{} : Bool}) -> Rc.Has(J.New(~limits, p), Role.blocks(Rf.Work.role(~memory, ~limits, p, src, q, max))):
  match p ok:
    case Fs.Prog{+st, +ps} o:
      +e = {Cu.End.call{} : Cu.End}
      +qs = Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)), [H.Hook.block(e)])
      %K.app.nil(Fl.Block, Sl.Home.blocks(~limits, st)) : Rc.Has(J.New(~limits, Fs.Prog{st, ps}), Fs.Prog.blocks(Fs.Prog{_, List.append(&2, Fs.Part, J.Parts.join(~limits, ps), qs)}))
      Rh.a_role_has_the_blocks(~limits, st, ps, Nil{}, qs, Unit{}, o)

# with the numbers of the targets, so that the solver sees them
def wasm.main(+p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat, ok: {Fs.Prog.is_ok(p) == True{} : Bool}) -> Rc.Has(J.New(~Tune.limits(), p), Role.blocks(Rf.Main.role(~Tune.layout(), ~Tune.limits(), p, src, q, max))):
  main.has(~Tune.layout(), ~Tune.limits(), p, src, q, max, ok)

def wasm.work(+p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat, ok: {Fs.Prog.is_ok(p) == True{} : Bool}) -> Rc.Has(J.New(~Tune.limits(), p), Role.blocks(Rf.Work.role(~Tune.layout(), ~Tune.limits(), p, src, q, max))):
  work.has(~Tune.layout(), ~Tune.limits(), p, src, q, max, ok)

def spirv.main(+p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat, ok: {Fs.Prog.is_ok(p) == True{} : Bool}) -> Rc.Has(J.New(~Stu.limits(), p), Role.blocks(Rf.Main.role(~Stu.layout(), ~Stu.limits(), p, src, q, max))):
  main.has(~Stu.layout(), ~Stu.limits(), p, src, q, max, ok)

def spirv.work(+p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat, ok: {Fs.Prog.is_ok(p) == True{} : Bool}) -> Rc.Has(J.New(~Stu.limits(), p), Role.blocks(Rf.Work.role(~Stu.layout(), ~Stu.limits(), p, src, q, max))):
  work.has(~Stu.layout(), ~Stu.limits(), p, src, q, max, ok)

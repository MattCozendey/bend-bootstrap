# roles: the programs of a pair are valid
# =======================================
#
# FACT main, worker: both programs that a source program p is built to are valid (Nt.Program.is_valid), so a linker takes them.
# fits, fine: what the memory of the target gives. ok: p is a program, also with a block for each frame that can wait.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Select/proofs/better.bend as Be
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ../main.bend as Ma
import ../slots.bend as Ss
import ../worker.bend as Wo
import ./valid_fine.bend as F
import ./valid_hook.bend as H
import ./valid_main.bend as M
import ./valid_role.bend as R
import ./valid_work.bend as W

def Homes() -> Data:
  List<&2, Nt.Part>

def sel.more(~limits: Cfg.Limits, ps: List<&2, Fs.Part>, +qs: List<&2, Fs.Part>) -> {Raw.Parts.sel(J.Parts.join(~limits, List.append(&2, Fs.Part, ps, qs))) == R.More.parts(Cu.Parts.funs(~limits, ps), Raw.Parts.sel(J.Parts.join(~limits, qs))) : Homes()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      Equal.cong(Homes(), Homes(), r => Con{Nt.Part{h, Sl.Home.funs(~limits, bs)}, r}, Raw.Parts.sel(J.Parts.join(~limits, List.append(&2, Fs.Part, rest, qs))), R.More.parts(Cu.Parts.funs(~limits, rest), Raw.Parts.sel(J.Parts.join(~limits, qs))), sel.more(~limits, rest, qs))

# FACT: the program with the two homes is valid by the ordinary law. z: the layout of the role
def good(~limits: Cfg.Limits, +z: Rt.Layout, +fits: V.T(Lm.Layout.fits(z)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +e: Cu.End, +ok: V.T(Fs.Prog.is_ok(H.Prog.more(Fs.Prog{st, ps}, e)))) ->
  R.Good(R.Cat(Rt.Runtime.funs.of(z), Sl.Home.funs(~limits, st)), H.Was(~limits, ps, e)):
  +qs = {[Fs.Part{Cu.Home.cuts(), Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e))}, Fs.Part{Cu.Home.hook(), [H.Hook.block(e)]}] : List<&2, Fs.Part>}
  +qp = List.append(&2, Fs.Part, ps, qs)
  %sel.more(~limits, ps, qs) : R.Good(R.Cat(Rt.Runtime.funs.of(z), Sl.Home.funs(~limits, st)), _)
  R.good(z, fits, Sl.Home.recode(Sl.Home.joined(~limits, st)), J.Parts.join(~limits, qp), Be.ok(~limits, Fs.Prog{st, qp}, ok))

def ordinary(~limits: Cfg.Limits, +z: Rt.Layout, +fits: V.T(Lm.Layout.fits(z)), p: Fs.Prog, +e: Cu.End, ok: V.T(Fs.Prog.is_ok(H.Prog.more(p, e)))) -> H.Law(~limits, z, p, e):
  match p ok:
    case Fs.Prog{+st, +ps} +ok:
      good(~limits, z, fits, st, ps, e, ok)

def main(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Ss.Layout.role(memory))), +fine: F.Fine(Ss.Layout.role(memory), Ss.Slots.of(memory)), +p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(H.Prog.more(p, Cu.End.value{}))),
  +src: Rup.Source, +e: {Ma.Prog.main(~memory, ~limits, p) == Some{src} : Maybe<&2, Rup.Source>}) -> {Nt.Program.is_valid(Rup.Source.program(~memory, src), M.Depths(~limits, p)) == True{} : Bool}:
  M.prog(~memory, ~limits, fine, p, ordinary(~limits, Ss.Layout.role(memory), fits, p, Cu.End.value{}, ok), src, e)

def worker(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Ss.Layout.role(memory))), +fine: F.Fine(Ss.Layout.role(memory), Ss.Slots.of(memory)), +p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(H.Prog.more(p, Cu.End.call{}))),
  +src: Rup.Source, +e: {Wo.Prog.worker(~memory, ~limits, p) == Some{src} : Maybe<&2, Rup.Source>}) -> {Nt.Program.is_valid(Rup.Source.program(~memory, src), W.Depths(~limits, p)) == True{} : Bool}:
  W.prog(~memory, ~limits, fine, p, ordinary(~limits, Ss.Layout.role(memory), fits, p, Cu.End.call{}, ok), src, e)

# In the memory of the WASM target
# --------------------------------

def fine() -> F.Fine(Ss.Layout.role(Tune.layout()), Ss.Slots.of(Tune.layout())):
  (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), ({==}, ({==}, {==})))

def main.wasm(+p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(H.Prog.more(p, Cu.End.value{}))), +src: Rup.Source, +e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), p) == Some{src} : Maybe<&2, Rup.Source>}) ->
  {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), src), M.Depths(~Tune.limits(), p)) == True{} : Bool}:
  main(~Tune.layout(), ~Tune.limits(), {==}, fine(), p, ok, src, e)

def worker.wasm(+p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(H.Prog.more(p, Cu.End.call{}))), +src: Rup.Source, +e: {Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), p) == Some{src} : Maybe<&2, Rup.Source>}) ->
  {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), src), W.Depths(~Tune.limits(), p)) == True{} : Bool}:
  worker(~Tune.layout(), ~Tune.limits(), {==}, fine(), p, ok, src, e)

# roles: the programs of a pair are valid
# =======================================
#
# FACT main, worker: both programs that a source program p is built to are valid (Nt.Program.is_valid), so a linker takes them.
# fits, fine: what the memory of the target gives. ok: p is well formed. The numbers of the rule when a call pays are those of the pair
# (Pair/tuning.bend), not all: the length of the code depends on two of them.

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
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../slots.bend as Ss
import ../worker.bend as Wo
import ./cut_ok.bend as Ck
import ./unjoined.bend as Un
import ./valid_fine.bend as F
import ./valid_big.bend as Bg
import ./valid_hook.bend as H
import ./valid_main.bend as M
import ./valid_role.bend as R
import ./valid_work.bend as W

def Homes() -> Data:
  List<&2, Nt.Part>

def sel.more(~limits: Cfg.Limits, ps: List<&2, Fs.Part>, +qs: List<&2, Fs.Part>) -> {Raw.Parts.sel(List.append(&2, Fs.Part, J.Parts.join(~limits, ps), qs)) == R.More.parts(Cu.Parts.funs(~limits, ps), Raw.Parts.sel(qs)) : Homes()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      Equal.cong(Homes(), Homes(), r => Con{Nt.Part{h, Sl.Home.funs(~limits, bs)}, r}, Raw.Parts.sel(List.append(&2, Fs.Part, J.Parts.join(~limits, rest), qs)), R.More.parts(Cu.Parts.funs(~limits, rest), Raw.Parts.sel(qs)), sel.more(~limits, rest, qs))

def Two(+ps: List<&2, Fs.Part>, +e: Cu.End) -> List<&2, Fs.Part>:
  [Fs.Part{Cu.Home.cuts(), Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e))}, Fs.Part{Cu.Home.hook(), [H.Hook.block(e)]}]

def was(~limits: Cfg.Limits, +ps: List<&2, Fs.Part>, +e: Cu.End) -> {Raw.Parts.sel(List.append(&2, Fs.Part, J.Parts.join(~limits, ps), Two(ps, e))) == H.Was(~limits, ps, e) : Homes()}:
  sel.more(~limits, ps, Two(ps, e))

def runtime(+z: Rt.Layout, +bs: List<&2, Fl.Block>) -> {R.Was(z, bs) == R.Cat(Rt.Runtime.funs.of(z), Sl.Blocks.sel(bs)) : List<&2, Nt.Fun>}:
  {==}

def funs(~limits: Cfg.Limits, +st: List<&2, Fl.Block>) -> {Sl.Blocks.sel(Sl.Home.blocks(~limits, st)) == Sl.Home.funs(~limits, st) : List<&2, Nt.Fun>}:
  {==}

# FACT: the program with the two homes is valid by the ordinary law. z: the layout of the role. Each other spelling is an equation, so that the kernel does not
# run the runtime to see it
def good(~limits: Cfg.Limits, +z: Rt.Layout, +fits: V.T(Lm.Layout.fits(z)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +e: Cu.End, +ok: V.T(Fs.Prog.is_ok(H.Prog.more(Fs.Prog{st, ps}, e)))) ->
  R.Good(R.Cat(Rt.Runtime.funs.of(z), Sl.Home.funs(~limits, st)), H.Was(~limits, ps, e)):
  %was(~limits, ps, e) : R.Good(R.Cat(Rt.Runtime.funs.of(z), Sl.Home.funs(~limits, st)), _)
  %funs(~limits, st) : R.Good(R.Cat(Rt.Runtime.funs.of(z), _), Raw.Parts.sel(List.append(&2, Fs.Part, J.Parts.join(~limits, ps), Two(ps, e))))
  %runtime(z, Sl.Home.blocks(~limits, st)) : R.Good(_, Raw.Parts.sel(List.append(&2, Fs.Part, J.Parts.join(~limits, ps), Two(ps, e))))
  R.good(z, fits, Sl.Home.blocks(~limits, st), List.append(&2, Fs.Part, J.Parts.join(~limits, ps), Two(ps, e)), Un.ok(~limits, st, ps, Two(ps, e), ok))

def ordinary(~limits: Cfg.Limits, +z: Rt.Layout, +fits: V.T(Lm.Layout.fits(z)), p: Fs.Prog, +e: Cu.End, ok: V.T(Fs.Prog.is_ok(H.Prog.more(p, e)))) -> H.Law(~limits, z, p, e):
  match p ok:
    case Fs.Prog{+st, +ps} +ok:
      good(~limits, z, fits, st, ps, e, ok)

# A role is made only for a program that has no name of a role
# --------------------------------------------------------------

def main.few(~memory: Rt.Layout, ~limits: Cfg.Limits, few: Bool, +st: List<&2, Nt.Fun>, +ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names, +src: Rup.Source, e: {Ma.Main.with(~memory, ~limits, ~Tu.pays(), st, ps, b, ns, few) == Some{src} : Maybe<&2, Rup.Source>}) -> V.T(few):
  match few:
    case True{}:
      {==}
    case False{}:
      K.none.some(Rup.Source, V.T(False{}), src, e)

def main.apart(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, +src: Rup.Source, +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) -> V.T(Ck.Apart(p)):
  match p:
    case Fs.Prog{+st, +ps}:
      +ss = Sl.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      K.and.l(Cu.Parts.are_apart(ps), Nm.Names.are_few(ns), main.few(~memory, ~limits, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), ss, ps, Nat.add(Rt.Rt.start(), List.length(&2, Nt.Fun, ss)), ns, src, e))

def worker.few(~memory: Rt.Layout, ~limits: Cfg.Limits, few: Bool, +st: List<&2, Nt.Fun>, +ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names, +src: Rup.Source, e: {Wo.Worker.with(~memory, ~limits, ~Tu.pays(), st, ps, b, ns, few) == Some{src} : Maybe<&2, Rup.Source>}) -> V.T(few):
  match few:
    case True{}:
      {==}
    case False{}:
      K.none.some(Rup.Source, V.T(False{}), src, e)

def worker.apart(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, +src: Rup.Source, +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) -> V.T(Ck.Apart(p)):
  match p:
    case Fs.Prog{+st, +ps}:
      +ss = Sl.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      K.and.l(Cu.Parts.are_apart(ps), Nm.Names.are_few(ns), worker.few(~memory, ~limits, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), ss, ps, Nat.add(Rt.Rt.start(), List.length(&2, Nt.Fun, ss)), ns, src, e))

def main(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Ss.Layout.role(memory))), +fine: F.Fine(Ss.Layout.role(memory), Ss.Slots.of(memory)), +p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(p)),
  +src: Rup.Source, +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) -> {Nt.Program.is_valid(Rup.Source.program(~memory, src), M.Depths(~limits, p)) == True{} : Bool}:
  M.prog(~memory, ~limits, p, fine, ordinary(~limits, Ss.Layout.role(memory), fits, p, Cu.End.value{}, Ck.more(p, Cu.End.value{}, ok, main.apart(~memory, ~limits, p, src, e))), src, e)

def worker(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Ss.Layout.role(memory))), +fine: F.Fine(Ss.Layout.role(memory), Ss.Slots.of(memory)), +p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(p)),
  +src: Rup.Source, +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) -> {Nt.Program.is_valid(Rup.Source.program(~memory, src), W.Depths(~limits, p)) == True{} : Bool}:
  W.prog(~memory, ~limits, p, fine, ordinary(~limits, Ss.Layout.role(memory), fits, p, Cu.End.call{}, Ck.more(p, Cu.End.call{}, ok, worker.apart(~memory, ~limits, p, src, e))), src, e)

# In the memory of the WASM target
# --------------------------------

# FACTS: the layout of this target, by running the tests. With no parameter in scope the kernel evaluates each number once
def fits() -> V.T(Lm.Layout.fits(Ss.Layout.role(Tune.layout()))):
  Bg.fits(Ss.Layout.role(Tune.layout()), ({==}, ({==}, {==})), {==})

def fine() -> F.Fine(Ss.Layout.role(Tune.layout()), Ss.Slots.of(Tune.layout())):
  Bg.fine(Tune.layout(), ({==}, ({==}, {==})))

def main.wasm(+p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) ->
  {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), src), M.Depths(~Tune.limits(), p)) == True{} : Bool}:
  main(~Tune.layout(), ~Tune.limits(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, fits()), Bg.fine.at(~Tune.layout(), Tune.layout(), {==}, fine()), p, ok, src, e)

def worker.wasm(+p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) ->
  {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), src), W.Depths(~Tune.limits(), p)) == True{} : Bool}:
  worker(~Tune.layout(), ~Tune.limits(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, fits()), Bg.fine.at(~Tune.layout(), Tune.layout(), {==}, fine()), p, ok, src, e)

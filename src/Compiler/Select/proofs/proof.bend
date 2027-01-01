# selection: the proofs of its laws
# =================================

import Base
import ./layout.bend as Lm
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./raw_spec.bend as Raw
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ./source.bend as So
import ./valid.bend as V
import ./valid_rt.bend as R
import ./valid_all.bend as A
import ../../Runtime/program.bend as Rup

# A valid program
# ---------------

def source.is(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {So.Source.of(y, st, ps) == Rup.Source{Rt.Runtime.funs.of(y), Sl.Blocks.sel(st), Raw.Parts.sel(ps)} : Rup.Source}:
  {==}

# for any layout y whose sums have 32 bits
def program.valid(~memory: Rt.Layout, +y: Rt.Layout, +fits: V.T(Lm.Layout.fits(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n1: V.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())),
  +n2: V.T(Fs.Parts.are_named(ps)), start: R.Start(st, ps), +ok: V.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  {Nt.Program.is_valid(Rup.Source.program(~memory, So.Source.of(y, st, ps)), V.Depths()) == True{} : Bool}:
  %Equal.sym(Rup.Source, So.Source.of(y, st, ps), Rup.Source{Rt.Runtime.funs.of(y), Sl.Blocks.sel(st), Raw.Parts.sel(ps)}, source.is(y, st, ps)) : {Nt.Program.is_valid(Rup.Source.program(~memory, _), V.Depths()) == True{} : Bool}
  A.program.whole(~memory, Rt.Runtime.funs.of(y), st, ps, V.Depths(), A.all.named(y, st, ps, n1, n2), {==}, {==}, A.whole.all(y, st, ps, A.all.valid(y, fits, st, ps, (n1, n2), start, ok)))

def Raw.a_program_is_valid(memory, p, ok):
  match p:
    case Fs.Prog{+st, +ps}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t1 = Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())
      +t2 = Fs.Parts.are_named(ps)
      +t3 = Fs.Block.takes(Fl.Block.find(bs, Nt.Fn.rt{Fs.Prog.start()}), 1n)
      +t4 = Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), bs)
      +h4 = {ok : V.T(t1 && t2 && t3 && t4)}
      +h3 = K.and.l(t1 && t2 && t3, t4, h4)
      +h2 = K.and.l(t1 && t2, t3, h3)
      (V.Depths(),
        (%Equal.sym(Rup.Source, Raw.Prog.sel(~Lm.Memory.layout(memory(Unit{})), Fs.Prog{st, ps}), So.Source.of(Lm.Memory.layout(memory(Unit{})), st, ps), So.source.eq.at(~Lm.Memory.layout(memory(Unit{})), Lm.Memory.layout(memory(Unit{})), {==}, st, ps)) : {Nt.Program.is_valid(Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), _), V.Depths()) == True{} : Bool};
         program.valid(~Lm.Memory.layout(memory(Unit{})), Lm.Memory.layout(memory(Unit{})), Lm.Memory.fits(memory(Unit{})), st, ps, K.and.l(t1, t2, h2), K.and.r(t1, t2, h2), K.and.r(t1 && t2, t3, h3), K.and.r(t1 && t2 && t3, t4, h4))))

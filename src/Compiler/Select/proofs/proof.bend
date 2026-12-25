# selection: the proofs of its laws
# =================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./raw_spec.bend as Raw
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Link/spec.bend as Ls
import ./spec.bend as Sp
import ./source.bend as So
import ./valid.bend as V
import ./valid_rt.bend as R
import ./valid_all.bend as A

# A valid program
# ---------------

def source.is(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {So.Source.of(y, st, ps) == Ls.Source{Rt.Runtime.funs.of(y), Sl.Blocks.sel(st), Raw.Parts.sel(ps)} : Ls.Source}:
  {==}

# for any layout y whose sums have 32 bits
def program.valid(+y: Rt.Layout, +fits: V.T(R.Layout.fits(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n1: V.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())),
  +n2: V.T(Fs.Parts.are_named(ps)), start: R.Start(st, ps), +ok: V.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  {Nt.Program.is_valid(Ls.Source.program(So.Source.of(y, st, ps)), V.Depths()) == True{} : Bool}:
  %Equal.sym(Ls.Source, So.Source.of(y, st, ps), Ls.Source{Rt.Runtime.funs.of(y), Sl.Blocks.sel(st), Raw.Parts.sel(ps)}, source.is(y, st, ps)) : {Nt.Program.is_valid(Ls.Source.program(_), V.Depths()) == True{} : Bool}
  A.program.whole(Rt.Runtime.funs.of(y), st, ps, V.Depths(), A.all.named(y, st, ps, n1, n2), {==}, {==}, A.whole.all(y, st, ps, A.all.valid(y, fits, st, ps, (n1, n2), start, ok)))

def Sp.a_program_is_valid(p, ok):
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
        (%Equal.sym(Ls.Source, Raw.Prog.sel(Fs.Prog{st, ps}), So.Source.of(Rt.Layout.main(), st, ps), So.source.eq(st, ps)) : {Nt.Program.is_valid(Ls.Source.program(_), V.Depths()) == True{} : Bool};
         program.valid(Rt.Layout.main(), R.main.fits(), st, ps, K.and.l(t1, t2, h2), K.and.r(t1, t2, h2), K.and.r(t1 && t2, t3, h3), K.and.r(t1 && t2 && t3, t4, h4))))

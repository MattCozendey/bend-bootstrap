# selection: the proofs of its laws
# =================================

import Base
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
import ./find.bend as Fin
import ./found.bend as Fou
import ./valid_fun.bend as Val
import ./terms.bend as Te

# A valid program
# ---------------

# for any layout y whose sums have 32 bits
def program.valid(+y: Rt.Layout, +fits: K.Yes(R.Layout.fits(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n1: K.Yes(Te.are_of.rt(st)),
  +n2: K.Yes(Fs.Parts.are_named(ps)), start: R.Start(st, ps), +ok: K.Yes(Fs.Blocks.are_ok(Te.append.of2(st, ps), Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  K.Yes(Nt.Program.is_valid(So.program.of(y, st, ps), V.Depths())):
  +t3 = Raw.Parts.sel(ps)
  +t2 = Sl.Blocks.sel(st)
  +t1 = Rt.Runtime.funs.of(y)
  %Equal.sym(Rup.Source, So.Source.of(y, st, ps), Rup.Source{t1, t2, t3}, {==}) : K.Yes(Nt.Program.is_valid(Rup.Source.program(_), V.Depths()))
  A.program.of(t1, t2, t3, V.Depths(), (+new = Bool.not(Nt.Parts.has(t3, Nt.Home.rt{})); +own = Nt.Fun.are_of(List.append(&2, Nt.Fun, t1, t2), Nt.Home.rt{}, 0n); K.and.i(new && own, Nt.Parts.are_named(t3), K.and.i(new, own, (%Equal.sym(Bool, Nt.Parts.has(t3, Nt.Home.rt{}), False{}, A.has.rt(ps, n2)) : K.Yes(Bool.not(_)); {==}), A.are.of(st, Nt.Home.rt{}, 127n, n1)), A.native.named(ps, n2))), {==}, {==}, (%Equal.sym(List<&2, Nt.Fun>, Fin.Prog.whole(t1, st, ps), Fin.Prog.funs(y, st, ps), Fou.whole.eq(y, st, ps)) : K.Yes(Nt.Fun.all_valid(_, _, V.Depths())); (+all = Fs.Prog.blocks(Fs.Prog{st, ps}); +fs = Fin.Prog.funs(y, st, ps); +n12 = K.p2.fst(K.Yes(Te.are_of.rt(st)), K.Yes(Fs.Parts.are_named(ps)), (n1, n2)); +n22 = K.p2.snd(K.Yes(Te.are_of.rt(st)), K.Yes(Fs.Parts.are_named(ps)), (n1, n2)); %Fou.whole.eq(y, st, ps) : K.Yes(Nt.Fun.all_valid(_, fs, V.Depths())); Val.all.app(List.append(&2, Nt.Fun, t1, t2), Raw.funs.sel(ps), fs, Val.all.app(t1, t2, fs, R.funs.valid(t1, fs, R.rt.ok(y, fits, st, ps, (n1, n2), start)), A.blocks.valid(st, Nt.Home.rt{}, Fs.Prog.start(), y, st, ps, fs, {==}, (n1, n2), n12, {==}, A.ok.app.l(st, Fs.Parts.blocks(ps), all, ok))), A.parts.valid(ps, y, st, ps, fs, {==}, (n1, n2), n22, A.ok.app.r(st, Fs.Parts.blocks(ps), all, ok))))))

def Raw.a_program_is_valid(p, ok):
  match p:
    case Fs.Prog{+st, +ps}:
      +bs = Fs.Prog.blocks(p)
      +t1 = Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())
      +t2 = Fs.Parts.are_named(ps)
      +t3 = Fs.Block.takes(Fl.Block.find(bs, Nt.Fn.rt{Fs.Prog.start()}), 1n)
      +t4 = Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), bs)
      +h4 = {ok : K.Yes(t1 && t2 && t3 && t4)}
      +h3 = K.and.l(t1 && t2 && t3, t4, h4)
      +h2 = K.and.l(t1 && t2, t3, h3)
      (V.Depths(),
        (%Equal.sym(Rup.Source, Raw.Prog.sel(p), So.Source.of(Rt.Layout.main(), st, ps), So.source.eq(st, ps)) : K.Yes(Nt.Program.is_valid(Rup.Source.program(_), V.Depths()));
         program.valid(Rt.Layout.main(), R.main.fits(), st, ps, K.and.l(t1, t2, h2), K.and.r(t1, t2, h2), K.and.r(t1 && t2, t3, h3), K.and.r(t1 && t2 && t3, t4, h4))))

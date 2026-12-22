# Drive: the first block of a def that is arithmetic
# ==================================================
#
# It tests whether its values are numbers of the kinds that the arithmetic asks for. When
# they are, it computes the value that K gives; else it goes to the block of the def's own
# code, which starts at the same place of K.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as W
import ./call_arith.bend as Ar

# the block of the calls of the def d, of which i is known
def entry(+i: Fc.Info, +d: Cd.Def) -> Dr.Tpl:
  Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d))

# the code: u is the block of the def's own code
def code(+k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, ts: List<&2, Nt.Num>, z: Fc.Does, u: Nat) -> Fl.Code:
  Dr.Guards.code(ts, 0n, Fl.Code.jump{Nt.Fn.def{Nt.Side.call{}, k, u}, Dr.Levels.of(Dr.Tpl.count(entry(i, d)), 0n)}, Dr.Does.code(z, Dr.Tpl.count(entry(i, d))))

# LEMMA: it does what K does
def block.right(+E: D.Env, +k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, +ts: List<&2, Nt.Num>, +z: Fc.Does, +p: Fs.Prog, +hi: {D.Info.of(D.Env.book(E), k) == Some{i} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>},
  +ha: {Ar.Info.arith(i) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, +mine: W.Own(E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, entry(i, d)), +own: W.Own(E, Nt.Fn.def{Nt.Side.call{}, k, 1n}, entry(i, d))) ->
  N.Block.right(p, E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, entry(i, d), code(k, i, d, ts, z, 1n)):
  ?TODO

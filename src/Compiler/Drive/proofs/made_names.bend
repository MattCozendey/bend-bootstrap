# Drive: what Build says of a def of the book
# ===========================================
#
# The def k of the book ds, as Build has it, is the one that K finds, and what the
# optimizer gets about it is what D.Info.of says.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Face/impl.bend as Fc
import ../../Build/impl.bend as Bd
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./run_spec.bend as W
import ./call_defs.bend as Cf
import ./prog_ctx.bend as Px
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

def Known(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def) -> Data:
  K1.P3({k == W.name.code(ds, d) : List<&2, Word(8n)>}, {D.Info.of(ds, k) == Some{W.Def.info(ds, d)} : Maybe<&2, Fc.Info>}, {Bw.find.made2(ds, k) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>})

def known(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, h: W.Def.at(ds, k, d)) -> Known(ds, k, d):
  {\{Some: +v => e2 => +g2 => (%K1.some.inj(Bk.Def, Cf.core(k, v), d, (%g2 : {_ == Some{d} : Maybe<&2, Bk.Def>}; h)) : Known(ds, k, _); (Px.name.ok(ds, k, v), (Px.info.ok(ds, k, v, g2), Px.own.ok(ds, k, v, e2)))); \{None: e2 => g2 => K1.none.some(Bk.Def, Known(ds, k, d), d, (%g2 : {_ == Some{d} : Maybe<&2, Bk.Def>}; h)); \{}}} : @m2: Maybe<Bk.Term> -> @+e2: {Gh.bod(El.Book.get(ds, k)) == m2 : Maybe<Bk.Term>} -> @+g2: {Te.get.of(k, ds) == Cf.core.of(m2, k) : Maybe<&2, Bk.Def>} -> Known(ds, k, d)}(Gh.bod(El.Book.get(ds, k)), {==}, Cf.get(ds, k))

# the same, and that it is in the book
def known.at(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +h: W.Def.at(ds, k, d)) -> K1.P2(W.Def.at(ds, k, d), Known(ds, k, d)):
  (h, known(ds, k, d, h))

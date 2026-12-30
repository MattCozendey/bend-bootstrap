# Drive: what Build says of a def of the book
# ===========================================
#
# The def k of the book ds, as Build has it, is the one that K finds, and what the
# optimizer gets about it is what D.Info.of says.

import Base
import ../../shared.bend as Cfg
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
import ./rel.bend as R
import ./run_spec.bend as W
import ./val_kit.bend as K
import ./call_defs.bend as Cf
import ./prog_ctx.bend as Px

def Known(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def) -> Data:
  R.P3({k == Cd.Def.name(W.Def.code(ds, d)) : List<&2, Word(8n)>}, {D.Info.of(~limits, ds, k) == Some{W.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}, {Cd.Def.find(Bw.Book.made(ds), k) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>})

def known.of(~limits: Cfg.Limits, m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(m, k) : Maybe<&2, Bk.Def>}, h: W.Def.at(ds, k, d)) -> Known(~limits, ds, k, d):
  match m:
    case Some{+v}:
      %K.some.inj(Bk.Def, Cf.core(k, v), d, Equal.trans(Maybe<&2, Bk.Def>, Some{Cf.core(k, v)}, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, g), h)) : Known(~limits, ds, k, _)
      (Px.name.ok(ds, k, v), (Px.info.ok(~limits, ds, k, v, g), Px.own.ok(ds, k, v, e)))
    case None{}:
      K.none.some(Bk.Def, Known(~limits, ds, k, d), d, Equal.trans(Maybe<&2, Bk.Def>, None{}, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, g), h))

def known(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, h: W.Def.at(ds, k, d)) -> Known(~limits, ds, k, d):
  known.of(~limits, Gh.bod(El.Book.get(ds, k)), ds, k, d, {==}, Cf.get(ds, k), h)

# the same, and that it is in the book
def known.at(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +h: W.Def.at(ds, k, d)) -> R.P2(W.Def.at(ds, k, d), Known(~limits, ds, k, d)):
  (h, known(~limits, ds, k, d, h))

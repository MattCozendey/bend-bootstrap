# Programs: the three objects of a def
# ====================================
#
# The blocks that Build makes for a side of a def are a well formed object: those of the
# optimizer (prog_opt.bend), or the plain ones (../../Flat/proofs/spec.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Prims/impl.bend as Pm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/spec.bend as Ps
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as W
import ./val_kit.bend as K
import ./val_num.bend as Nu
import ./code_kit.bend as Ki
import ./call_defs.bend as Cf
import ./prog_ctx.bend as X
import ./prog_land.bend as A
import ./prog_opt.bend as O

# A def of the book
# -----------------

# the first def k of the book ds has the body v
def Body.at(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term) -> Data:
  {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{Cf.core(k, v)} : Maybe<&2, Bk.Def>}

# what Build knows of it
def Info.at(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Fc.Info:
  W.Def.info(ds, Cf.core(k, v))

# the names in its term
def Names.at(+k: List<&2, Word(8n)>, +v: Bk.Term) -> List<&2, List<&2, Word(8n)>>:
  Bd.Def.names(Cf.core(k, v))

def info.same(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +g: Body.at(ds, k, v)) -> {Info.at(ds, k, v) == Cf.info(ds, k, v) : Fc.Info}:
  K.some.inj(Fc.Info, Info.at(ds, k, v), Cf.info(ds, k, v), Equal.trans(Maybe<&2, Fc.Info>, Some{Info.at(ds, k, v)}, D.Info.of(ds, k), Some{Cf.info(ds, k, v)}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{Info.at(ds, k, v)}, X.info.ok(ds, k, v, g)),
    Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, Fc.Info>, m => D.Info.made(m, ds), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, g)))

# the arguments that its calls give
def args.same(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, g: Body.at(ds, k, v)) -> {Dr.Info.ds(Info.at(ds, k, v)) == Pl.Def.args(Cf.core(k, v)) : List<&2, Bool>}:
  Equal.cong(Fc.Info, List<&2, Bool>, i => Dr.Info.ds(i), Info.at(ds, k, v), Cf.info(ds, k, v), info.same(ds, k, v, g))

# The plain blocks
# ----------------

# a def of a book has the signature that it has alone
def sig.own(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of([Cf.core(k, v)])) : Maybe<&2, Nv.Sig>}:
  Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of([Cf.core(k, v)])),
    Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Gh.bod(El.Book.get(ds, k))), Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Sg.sig.get(ds, k), Equal.cong(Maybe<Bk.Term>, Maybe<&2, Nv.Sig>, m => Sg.sgm(m), Gh.bod(El.Book.get(ds, k)), Some{v}, e)),
    Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of([Cf.core(k, v)])), Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Np.get.same(Nv.Sig, k, Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Nm.Trie.empty{})))

# the def d has fewer than 2^25 nodes. This number stays as it is written: never compare it
# with another term
def Small(-d: Bk.Def) -> Data:
  {Nat.is_lt(Pl.Term.units(Pl.Def.term(d)), U32.to_nat(33554432)) == True{} : Bool}

def small.fit(+s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def, small: Small(d)) -> R.True(Pl.Blocks.fit(Pl.Plain.blocks(s, sg, ns, d), Fs.Room.most())):
  Ps.fits(s, sg, ns, d, small)

def plain.good(+s: Nt.Side, +o: Maybe<&2, A.Own>, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +i: A.Own.is(o, ds), e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, small: Small(Cf.core(k, v)),
  args: {Pl.Own.takes(s, Nm.Trie.get(Fc.Info, k, A.Known.infos(o, js, ds)), List.length(&2, Bool, Pl.Def.args(Cf.core(k, v)))) == True{} : Bool}) -> O.Object.good(Pl.Plain.blocks(s, Nv.Sigs.of(ds), A.Known.infos(o, js, ds), Cf.core(k, v)), Nt.Home.def{s, k}, ds):
  (Ps.names(s, Nv.Sigs.of(ds), A.Known.infos(o, js, ds), Cf.core(k, v)), (small.fit(s, Nv.Sigs.of(ds), A.Known.infos(o, js, ds), Cf.core(k, v), small),
    A.plain.blocks(Pl.Plain.blocks(s, Nv.Sigs.of(ds), A.Known.infos(o, js, ds), Cf.core(k, v)), Pl.Plain.blocks(s, Nv.Sigs.of(ds), A.Known.infos(o, js, ds), Cf.core(k, v)), ds, o, js, i,
      Ps.jumps(s, Nv.Sigs.of(ds), A.Known.infos(o, js, ds), Cf.core(k, v), sig.own(ds, k, v, e), args))))

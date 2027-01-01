# Programs: no constant of a block has a cell
# ===========================================
#
# This holds for each object of a book, however large it is (../../Build/proofs/walk_bare.bend
# has the test, and what it is for): the blocks that the optimizer keeps fit, and the plain
# code is made so.

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/good.bend as Gd
import ../../Flat/proofs/whole_plain.bend as Wp
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../../Build/proofs/walk_bare.bend as B
import ../../Build/proofs/whole.bend as Bw
import ../impl.bend as Dr
import ./rel.bend as R
import ./val_kit.bend as K
import ./call_defs.bend as Cf
import ./prog_land.bend as A
import ./prog_opt.bend as O
import ./prog_part.bend as T
import ./prog_whole.bend as W

def Bare(-bs: List<&2, Fl.Block>) -> Data:
  R.True(B.Blocks.are_bare(bs))

# The objects of a def
# --------------------

def kept.bare(fit: Bool, +bs: List<&2, Fl.Block>, -lg: List<&2, Dr.Choice>, -flat: Unit -> List<&2, Fl.Block>, e: {Dr.Blocks.fit(bs) == fit : Bool}, k: Bare(flat(Unit{}))) -> Bare(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat))):
  match fit:
    case False{}:
      k
    case True{}:
      B.rev.bare(bs, Nil{}, B.kept.fits(bs, e), {==})

def opt.bare(r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, k: Bare(flat(Unit{}))) -> Bare(Bp.Opt.blocks(Dr.Blocks.opt(r, flat))):
  match r:
    case Dr.Blocks{Some{+bs}, _, Dr.Chooser{_, lg}}:
      kept.bare(Dr.Blocks.fit(bs), bs, lg, flat, {==}, k)
    case Dr.Blocks{None{}, _, _}:
      k

def call.bare(~limits: Cfg.Limits, n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, k: Bare(Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d))) -> Bare(Bp.Opt.blocks(Dr.Call.opt(~limits, n, ns, i, d))):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Call.opt(~limits, 1n+p, ns, i, d), Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d)), O.call.eq(~limits, p, ns, i, d)) : Bare(Bp.Opt.blocks(_))
      opt.bare(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d), k)

def value.bare(~limits: Cfg.Limits, n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, k: Bare(Fa.Def.value(Dr.Info.ds(i), d))) -> Bare(Bp.Opt.blocks(Dr.Value.opt(~limits, n, ns, i, d))):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Value.opt(~limits, 1n+p, ns, i, d), Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), O.value.eq(~limits, p, ns, i, d)) : Bare(Bp.Opt.blocks(_))
      opt.bare(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d), k)

def plain.bare.with(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def) -> Bare(Wp.Blocks(fd, s, sg, ns, d)):
  B.goods(Wp.Blocks(fd, s, sg, ns, d), Gd.Sigs{True{}, sg}, ns, Wp.goods(fd, s, sg, ns, d))

def side.bare(~limits: Cfg.Limits, s: Nt.Side, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +g: T.Body.at(ds, k, v)) -> Bare(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, Cf.core(k, v))):
  match s:
    case Nt.Side.call{}:
      call.bare(~limits, n, T.Infos.at(~limits, ds, k, v), T.Info.at(~limits, ds, k, v), Cf.code(ds, k, v),
        (%Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(~limits, ds, k, v)), Pl.Def.args(Cf.core(k, v)), T.args.same(~limits, ds, k, v, g)) : Bare(Fa.Def.call(A.Known.infos(~limits, T.Own.at(~limits, ds, k, v), T.Names.at(k, v), ds), _, Cf.code(ds, k, v)));
          (%Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), T.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : Bare(Fa.Def.call(A.Known.infos(~limits, T.Own.at(~limits, ds, k, v), T.Names.at(k, v), ds), Pl.Def.args(Cf.core(k, v)), _));
            plain.bare.with(Bw.Book.found(ds), Nt.Side.call{}, Nv.Sigs.of(ds), A.Known.infos(~limits, T.Own.at(~limits, ds, k, v), T.Names.at(k, v), ds), Cf.core(k, v)))))
    case Nt.Side.value{}:
      value.bare(~limits, n, T.Infos.at(~limits, ds, k, v), T.Info.at(~limits, ds, k, v), Cf.code(ds, k, v),
        (%Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(~limits, ds, k, v)), Pl.Def.args(Cf.core(k, v)), T.args.same(~limits, ds, k, v, g)) : Bare(Fa.Def.value(_, Cf.code(ds, k, v)));
          (%Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), T.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : Bare(Fa.Def.value(Pl.Def.args(Cf.core(k, v)), _));
            plain.bare.with(Bw.Book.found(ds), Nt.Side.value{}, Nv.Sigs.of(ds), A.Known.infos(~limits, T.Own.at(~limits, ds, k, v), T.Names.at(k, v), ds), Cf.core(k, v)))))
    case Nt.Side.tree{}:
      %Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), T.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) :
        Bare(Fa.Def.tree(A.Known.infos(~limits, None{}, T.Names.at(k, v), ds), _))
      plain.bare.with(Bw.Book.found(ds), Nt.Side.tree{}, Nv.Sigs.of(ds), A.Known.infos(~limits, None{}, T.Names.at(k, v), ds), Cf.core(k, v))

# The objects of a book, and its start
# ------------------------------------

def home.of(~limits: Cfg.Limits, q: Maybe<Bk.Term>, +s: Nt.Side, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(q, k) : Maybe<&2, Bk.Def>}) -> Bare(W.Home.blocks(~limits, Nt.Home.def{s, k}, n, ds)):
  match q:
    case Some{+v}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, g) : Bare(W.Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)))
      side.bare(~limits, s, n, ds, k, v, g)
    case None{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, g) : Bare(W.Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)))
      {==}

def home.bare(~limits: Cfg.Limits, h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> {B.Blocks.are_bare(W.Home.blocks(~limits, h, n, ds)) == True{} : Bool}:
  match h:
    case Nt.Home.def{+s, +k}:
      home.of(~limits, Gh.bod(El.Book.get(ds, k)), s, n, ds, k, Cf.get(ds, k))
    case Nt.Home.rt{}:
      {==}

def fit.bare(bs: List<&2, Fl.Block>, +most: U32, +h: R.True(Pl.Blocks.fit(bs, most))) -> Bare(bs):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(B.Block.is_bare(b), B.Blocks.are_bare(rest), B.block.fits(b, most, K.and.l(Fl.Block.fits(b, most), Pl.Blocks.fit(rest, most), h)), fit.bare(rest, most, K.and.r(Fl.Block.fits(b, most), Pl.Blocks.fit(rest, most), h)))

def start.bare(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>) -> {B.Blocks.are_bare(Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds))) == True{} : Bool}:
  +g = Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds))
  fit.bare(W.Start.of(g, W.Start.infos(~limits, ds)), Fs.Room.most(), W.start.fit(g, W.Start.infos(~limits, ds)))

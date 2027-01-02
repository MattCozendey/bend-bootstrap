# Programs: no constant of a block has a cell
# ===========================================
#
# This holds for each object of a book, however large it is (../../Build/proofs/walk_bare.bend
# has the test, and what it is for): the blocks that the optimizer keeps fit, and the plain
# code is made so.

import Base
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
import ./call_defs.bend as Cf
import ./prog_land.bend as A
import ./prog_opt.bend as O
import ./prog_part.bend as T
import ./prog_whole.bend as W
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

def Bare(-bs: List<&2, Fl.Block>) -> Data:
  K1.Yes(B.Blocks.are_bare(bs))

def opt.bare(r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, k: Bare(flat(Unit{}))) -> Bare(Bp.Opt.blocks(Dr.Blocks.opt(r, flat))):
  match r:
    case Dr.Blocks{Some{+bs}, _, Dr.Chooser{_, lg}}:
      By.bool.of(Dr.Blocks.fit(bs), fit => Bare(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat))), e => B.rev.bare(bs, Nil{}, B.kept.fits(bs, e), {==}), e => k)
    case Dr.Blocks{None{}, _, _}:
      k

def call.bare(n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, k: Bare(Te.call.defs(ns, i, d))) -> Bare(Bp.Opt.blocks(Dr.Call.opt(n, ns, i, d))):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Call.opt(1n+p, ns, i, d), Te.opt.calls(d, i, ns, p), O.call.eq(p, ns, i, d)) : Bare(Bp.Opt.blocks(_))
      opt.bare(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Te.of.size(p, d), Dr.Acts.of(Fc.Def.size(d))), u => Te.call.defs(ns, i, d), k)

def value.bare(n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, k: Bare(Te.value.ds(i, d))) -> Bare(Bp.Opt.blocks(Dr.Value.opt(n, ns, i, d))):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Value.opt(1n+p, ns, i, d), Dr.Blocks.opt(Te.values.Ctx(d, i, ns, p), u => Te.value.ds(i, d)), O.value.eq(p, ns, i, d)) : Bare(Bp.Opt.blocks(_))
      opt.bare(Te.values.Ctx(d, i, ns, p), u => Te.value.ds(i, d), k)

def plain.bare.with(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def) -> Bare(Wp.Blocks(fd, s, sg, ns, d)):
  B.goods(Wp.Blocks(fd, s, sg, ns, d), Gd.Sigs{True{}, sg}, ns, Wp.goods(fd, s, sg, ns, d))

def home.bare(h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> K1.Yes(B.Blocks.are_bare(W.Home.blocks(h, n, ds))):
  match h:
    case Nt.Home.def{+s, +k}:
      +t5 = Bw.Book.found(ds)
      {\{Some: +v => +g2 => (+t8 = A.Known.infos(None{}, T.Names.at(k, v), ds); (+t7 = T.Info.at(ds, k, v); (+t6 = T.infos.at(ds, k, v); (-t4 = Pl.Def.args(Cf.core(k, v)); (+t3 = Cf.code(ds, k, v); (-t2 = Wp.Def.with(t5, Cf.code.of(ds, k, v)); (+t1 = T.code.with(t5, Nv.Sigs.of(ds), Cf.core(k, v)); (%Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), Some{Cf.core(k, v)}, g2) : Bare(W.Side.blocks(_, s, Bd.Known.of(n, ds))); {\{Nt.Side.call: call.bare(n, T.Infos.at(ds, k, v), t7, t3, (%Equal.sym(List<&2, Bool>, Dr.Info.ds(t7), t4, T.args.same(ds, k, v, g2)) : Bare(Fa.Def.call(t6, _, t3)); (%Equal.sym(Cd.Def, t3, t2, t1) : Bare(Fa.Def.call(t6, t4, _)); plain.bare.with(t5, Nt.Side.call{}, Nv.Sigs.of(ds), t6, Cf.core(k, v))))); \{Nt.Side.value: value.bare(n, T.Infos.at(ds, k, v), t7, t3, (%Equal.sym(List<&2, Bool>, Dr.Info.ds(t7), t4, T.args.same(ds, k, v, g2)) : Bare(Fa.Def.value(_, t3)); (%Equal.sym(Cd.Def, t3, t2, t1) : Bare(Fa.Def.value(t4, _)); plain.bare.with(t5, Nt.Side.value{}, Nv.Sigs.of(ds), t6, Cf.core(k, v))))); \{Nt.Side.tree: (%Equal.sym(Cd.Def, t3, t2, t1) : Bare(Fa.Def.tree(t8, _)); plain.bare.with(t5, Nt.Side.tree{}, Nv.Sigs.of(ds), t8, Cf.core(k, v))); \{}}}} : @s2: Nt.Side -> Bare(Bp.Def.blocks(Bd.Known.of(n, ds), s2, Cf.core(k, v)))}(s))))))))); \{None: g2 => (%Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), None{}, g2) : Bare(W.Side.blocks(_, s, Bd.Known.of(n, ds))); {==}); \{}}} : @q2: Maybe<Bk.Term> -> @+g2: {Te.get.of(k, ds) == Cf.core.of(q2, k) : Maybe<&2, Bk.Def>} -> Bare(W.blocks.def(s, k, n, ds))}(Gh.bod(El.Book.get(ds, k)), Cf.get(ds, k))
    case Nt.Home.rt{}:
      {==}

def fit.bare(bs: List<&2, Fl.Block>, +most: U32, +h: K1.Yes(Pl.Blocks.fit(bs, most))) -> Bare(bs):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K1.and.i(B.Block.is_bare(b), B.Blocks.are_bare(rest), B.block.fits(b, most, K1.and.l(Fl.Block.fits(b, most), Pl.Blocks.fit(rest, most), h)), fit.bare(rest, most, K1.and.r(Fl.Block.fits(b, most), Pl.Blocks.fit(rest, most), h)))

def start.bare(+n: Nat, +ds: List<&2, Bk.Def>) -> K1.Yes(B.Blocks.are_bare(Bp.Start.blocks(Bd.Known.of(n, ds)))):
  +g = Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds))
  fit.bare(W.Start.of(g, W.Start.infos(ds)), Fs.Room.most(), W.start.fit(g, W.Start.infos(ds)))

# Drive: the program has the block of each template
# =================================================
#
# What a home says of its blocks, it has: those of the optimizer from the last world, the
# plain ones from Flat. The program has them all, and those of the runtime.

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/specs.bend as Ps
import ../../Flat/proofs/run_spec.bend as Pr
import ../../Flat/proofs/run_side_has.bend as Sh
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./code_kit.bend as Ki
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_sides.bend as Sx
import ./run_ctx.bend as Cx
import ./run_homes.bend as H
import ./run_look.bend as Lo
import ./run_blocks.bend as Bs
import ./made_names.bend as Mn
import ./prog_opt.bend as O
import ./prog_whole.bend as W

# A home
# ------

# r: what the optimizer made; it keeps the blocks if they fit
def kept.if(~limits: Cfg.Limits, fit: Bool, +bs: List<&2, Fl.Block>, -lg: List<&2, Dr.Choice>, -flat: Unit -> List<&2, Fl.Block>, +w: Dr.World, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +ns2: Dr.Infos, +lo: Nat, +bs0: List<&2, Fl.Block>, -plain: Unit -> List<&2, D.Spec>, +u: Nat, +t: Dr.Tpl,
  k: O.Known.blocks(~limits, bs, S.World.todos(w), o, d, ns2, lo, w, bs0, Dr.World.count(w)), e: Lo.Found(B.Blocks.specs.if(fit, w, Dr.Ctx{o, d, ns}, plain), Nt.Home.fn(o, u), t), q: Lo.Found(plain(Unit{}), Nt.Home.fn(o, u), t) -> O.Tpl.there(flat(Unit{}), o, u, t)) ->
  O.Tpl.there(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat)), o, u, t):
  match fit:
    case True{}:
      O.there.rev(~limits, bs, S.World.todos(w), o, d, ns2, lo, w, bs0, Dr.World.count(w), k, u, t, Bs.todos.find(S.World.todos(w), o, d, ns, u, t, e))
    case False{}:
      q(e)

def blocks.has(~limits: Cfg.Limits, r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +lo: Nat, -plain: Unit -> List<&2, D.Spec>, +u: Nat, +t: Dr.Tpl,
  k: Sx.Kept(~limits, r, o, d, Dr.Infos.defs(ns), lo), e: Lo.Found(B.Blocks.specs(r, Dr.Ctx{o, d, ns}, plain), Nt.Home.fn(o, u), t), q: Lo.Found(plain(Unit{}), Nt.Home.fn(o, u), t) -> O.Tpl.there(flat(Unit{}), o, u, t)) -> O.Tpl.there(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), o, u, t):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{_, lg}}:
      (_, (+l, (+bs0, (kn, _)))) = k
      kept.if(~limits, Dr.Blocks.fit(bs), bs, lg, flat, w, o, d, ns, Dr.Infos{Dr.Infos.defs(ns), l}, lo, bs0, plain, u, t, kn, e, q)
    case Dr.Blocks{None{}, _, _}:
      q(e)

def there.of(-bs: List<&2, Fl.Block>, -o: Nt.Home, -u: Nat, -t: Dr.Tpl, h: &c: Fl.Code -> {Fl.Block.find(bs, Nt.Home.fn(o, u)) == Some{Dr.Tpl.block(t, Nt.Home.fn(o, u), c)} : Maybe<&2, Fl.Block>}) -> O.Tpl.there(bs, o, u, t):
  (+c, e) = h
  (c, e)

# the plain blocks of a side
def plain.has(~limits: Cfg.Limits, +s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +as: List<&2, Bool>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, at: S.Def.at(ds, k, d), +o: Nt.Home, +u: Nat, +t: Dr.Tpl, e: Lo.Found(Ps.Side.specs(s, ns, as, S.Def.code(ds, d)), Nt.Home.fn(o, u), t)) ->
  O.Tpl.there(Pl.Side.blocks(s, ns, as, S.Def.code(ds, d)), o, u, t):
  there.of(Pl.Side.blocks(s, ns, as, S.Def.code(ds, d)), o, u, t, Pr.side.has(~limits, ds, k, d, at, s, ns, as, Nt.Home.fn(o, u), t, e))

# the calls and the values of a def, by what the optimizer made
def call.has(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), +u: Nat, +t: Dr.Tpl, e: Lo.Found(B.Def.specs(~limits, Nt.Side.call{}, 1n+p, ds, d), Nt.Home.fn(H.Def.home(Nt.Side.call{}, ds, d), u), t)) ->
  O.Tpl.there(Bp.Opt.blocks(Dr.Call.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))), H.Def.home(Nt.Side.call{}, ds, d), u, t):
  +c = S.Def.code(ds, d)
  +z = Fc.Def.size(c)
  +i = S.Def.info(~limits, ds, d)
  +ns = B.Def.own(~limits, ds, d)
  +ow = B.Def.infos(~limits, ds, d)
  +o = {Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))} : Nt.Home}
  %Equal.sym(Nt.Home, H.Def.home(Nt.Side.call{}, ds, d), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, H.home.is(Nt.Side.call{}, ds, d)) : O.Tpl.there(Bp.Opt.blocks(Dr.Call.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))), _, u, t)
  %Equal.sym(Dr.Opt, Dr.Call.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)), Dr.Blocks.opt(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(~limits, ds, d)), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), Cx.call.opt(~limits, p, ds, d)) : O.Tpl.there(Bp.Opt.blocks(_), o, u, t)
  blocks.has(~limits, Dr.Def.calls(~limits, c, i, S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(~limits, z)), x => Fa.Def.call(Dr.Infos.defs(ow), Dr.Info.ds(i), c), o, c, ow, 1n, x => Ps.Side.specs(Nt.Side.call{}, ns, Dr.Info.ds(i), c), u, t,
    (%Cx.own.is(~limits, ds, d) : Sx.Kept(~limits, Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), _, 1n); Cx.call.kept(~limits, p, ds, d)),
    (%H.home.is(Nt.Side.call{}, ds, d) : Lo.Found(B.Blocks.specs(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), Nt.Home.fn(_, u), t); (%Cx.call.open(~limits, p, ds, d) : Lo.Found(_, Nt.Home.fn(H.Def.home(Nt.Side.call{}, ds, d), u), t); e)), e2 => plain.has(~limits, Nt.Side.call{}, ns, Dr.Info.ds(i), ds, k, d, at, o, u, t, e2))

def value.has(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), +u: Nat, +t: Dr.Tpl, e: Lo.Found(B.Def.specs(~limits, Nt.Side.value{}, 1n+p, ds, d), Nt.Home.fn(H.Def.home(Nt.Side.value{}, ds, d), u), t)) ->
  O.Tpl.there(Bp.Opt.blocks(Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))), H.Def.home(Nt.Side.value{}, ds, d), u, t):
  +c = S.Def.code(ds, d)
  +z = Fc.Def.size(c)
  +i = S.Def.info(~limits, ds, d)
  +ns = B.Def.own(~limits, ds, d)
  +ow = B.Def.infos(~limits, ds, d)
  +o = {Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))} : Nt.Home}
  %Equal.sym(Nt.Home, H.Def.home(Nt.Side.value{}, ds, d), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, H.home.is(Nt.Side.value{}, ds, d)) : O.Tpl.there(Bp.Opt.blocks(Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))), _, u, t)
  %Equal.sym(Dr.Opt, Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)), Dr.Blocks.opt(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.value(Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), Cx.value.opt(~limits, p, ds, d)) : O.Tpl.there(Bp.Opt.blocks(_), o, u, t)
  blocks.has(~limits, Dr.Def.values(~limits, c, i, S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(~limits, z)), x => Fa.Def.value(Dr.Info.ds(i), c), o, c, ow, List.length(&2, Bool, Dr.Info.ds(i)), x => Ps.Side.specs(Nt.Side.value{}, ns, Dr.Info.ds(i), c), u, t,
    (%Cx.own.is(~limits, ds, d) : Sx.Kept(~limits, Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), _, List.length(&2, Bool, Dr.Info.ds(i))); Cx.value.kept(~limits, p, ds, d, H.own.info(~limits, ds, d))),
    (%H.home.is(Nt.Side.value{}, ds, d) : Lo.Found(B.Blocks.specs(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), Nt.Home.fn(_, u), t); (%Cx.value.open(~limits, p, ds, d) : Lo.Found(_, Nt.Home.fn(H.Def.home(Nt.Side.value{}, ds, d), u), t); e)), e2 => plain.has(~limits, Nt.Side.value{}, ns, Dr.Info.ds(i), ds, k, d, at, o, u, t, e2))

def def.has(~limits: Cfg.Limits, s: Nt.Side, n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), +u: Nat, +t: Dr.Tpl, e: Lo.Found(B.Def.specs(~limits, s, n, ds, d), Nt.Home.fn(H.Def.home(s, ds, d), u), t)) ->
  O.Tpl.there(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d), H.Def.home(s, ds, d), u, t):
  match s n:
    case Nt.Side.call{} 0n:
      plain.has(~limits, Nt.Side.call{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), ds, k, d, at, H.Def.home(Nt.Side.call{}, ds, d), u, t, e)
    case Nt.Side.call{} 1n+(+p):
      %Equal.sym(List<&2, Fl.Block>, Bp.Def.blocks(~limits, Bd.Known.of(~limits, 1n+p, ds), Nt.Side.call{}, d), Bp.Opt.blocks(Dr.Call.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))), Cx.blocks.call(~limits, 1n+p, ds, d)) : O.Tpl.there(_, H.Def.home(Nt.Side.call{}, ds, d), u, t)
      call.has(~limits, p, ds, k, d, at, u, t, e)
    case Nt.Side.value{} 0n:
      plain.has(~limits, Nt.Side.value{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), ds, k, d, at, H.Def.home(Nt.Side.value{}, ds, d), u, t, e)
    case Nt.Side.value{} 1n+(+p):
      %Equal.sym(List<&2, Fl.Block>, Bp.Def.blocks(~limits, Bd.Known.of(~limits, 1n+p, ds), Nt.Side.value{}, d), Bp.Opt.blocks(Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))), Cx.blocks.value(~limits, 1n+p, ds, d)) : O.Tpl.there(_, H.Def.home(Nt.Side.value{}, ds, d), u, t)
      value.has(~limits, p, ds, k, d, at, u, t, e)
    case Nt.Side.tree{} 0n:
      plain.has(~limits, Nt.Side.tree{}, B.Def.scope(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), ds, k, d, at, H.Def.home(Nt.Side.tree{}, ds, d), u, t, e)
    case Nt.Side.tree{} 1n+_:
      plain.has(~limits, Nt.Side.tree{}, B.Def.scope(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), ds, k, d, at, H.Def.home(Nt.Side.tree{}, ds, d), u, t, e)

def def.has.at(~limits: Cfg.Limits, +s: Nt.Side, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def, +u: Nat, +t: Dr.Tpl, +q: S.Def.at(ds, k, d), +g: {k == Cd.Def.name(S.Def.code(ds, d)) : List<&2, Word(8n)>}, e: Lo.Found(B.Def.specs(~limits, s, n, ds, d), Nt.Fn.def{s, k, u}, t)) ->
  O.Tpl.there(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d), Nt.Home.def{s, k}, u, t):
  %Equal.sym(List<&2, Word(8n)>, k, Cd.Def.name(S.Def.code(ds, d)), g) : O.Tpl.there(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d), Nt.Home.def{s, _}, u, t)
  def.has(~limits, s, n, ds, k, d, q, u, t, (%g : Lo.Found(B.Def.specs(~limits, s, n, ds, d), Nt.Fn.def{s, _, u}, t); e))

# m: the def that the book has under the name k
def side.has(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, Bk.Def>, +u: Nat, +t: Dr.Tpl, +q: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, e: Lo.Found(B.Home.specs.of(~limits, m, s, n, ds), Nt.Fn.def{s, k, u}, t)) ->
  O.Tpl.there(W.Side.blocks(~limits, m, s, Bd.Known.of(~limits, n, ds)), Nt.Home.def{s, k}, u, t):
  match m:
    case Some{+d}:
      def.has.at(~limits, s, k, n, ds, d, u, t, q, Ki.fst({k == Cd.Def.name(S.Def.code(ds, d)) : List<&2, Word(8n)>}, R.P2({D.Info.of(~limits, ds, k) == Some{S.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}, {Cd.Def.find(Bw.Book.made(ds), k) == Some{S.Def.code(ds, d)} : Maybe<&2, Cd.Def>}), Mn.known(~limits, ds, k, d, q)), e)
    case None{}:
      K.none.some(Dr.Tpl, O.Tpl.there(Nil{}, Nt.Home.def{s, k}, u, t), t, e)

# each template of a home has its block
def home.has(~limits: Cfg.Limits, +s: Nt.Side, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, Bk.Def>, +u: Nat, +t: Dr.Tpl, e: Lo.Found(B.Home.specs(~limits, Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}, t)) -> O.Tpl.there(W.Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, u, t):
  side.has(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, n, ds, u, t, {==}, e)

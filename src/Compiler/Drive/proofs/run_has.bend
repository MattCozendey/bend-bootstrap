# Drive: the program has the block of each template
# =================================================
#
# What a home says of its blocks, it has: those of the optimizer from the last world, the
# plain ones from Flat. The program has them all, and those of the runtime.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/specs.bend as Ps
import ../../Flat/proofs/run_spec.bend as Pr
import ../../Runtime/impl.bend as Rt
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./code_kit.bend as Ki
import ./run.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_lists.bend as Li
import ./run_sides.bend as Sx
import ./run_plain.bend as Px
import ./run_homes.bend as H
import ./run_look.bend as Lo
import ./run_blocks.bend as Bs
import ./made_names.bend as Mn
import ./prog_find.bend as P
import ./prog_opt.bend as O
import ./prog_part.bend as Pt
import ./prog_whole.bend as W

# A home
# ------

# r: what the optimizer made; it keeps the blocks if they fit
def kept.if(fit: Bool, +bs: List<&2, Fl.Block>, -lg: List<&2, Dr.Choice>, -flat: Unit -> List<&2, Fl.Block>, +w: Dr.World, +o: Nt.Home, +d: Cd.Def, +ns: Nm.Trie<Fc.Info>, +lo: Nat, +bs0: List<&2, Fl.Block>, -plain: Unit -> List<&2, D.Spec>, +u: Nat, +t: Dr.Tpl,
  k: O.Known.blocks(bs, S.World.todos(w), o, d, ns, lo, w, bs0, Dr.World.count(w)), e: Lo.Found(B.Blocks.specs.if(fit, w, Dr.Ctx{o, d, ns}, plain), Nt.Home.fn(o, u), t), q: Lo.Found(plain(Unit{}), Nt.Home.fn(o, u), t) -> O.Tpl.there(flat(Unit{}), o, u, t)) ->
  O.Tpl.there(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat)), o, u, t):
  match fit:
    case True{}:
      O.there.rev(bs, S.World.todos(w), o, d, ns, lo, w, bs0, Dr.World.count(w), k, u, t, Bs.todos.find(S.World.todos(w), o, d, ns, u, t, e))
    case False{}:
      q(e)

def blocks.has(r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, +o: Nt.Home, +d: Cd.Def, +ns: Nm.Trie<Fc.Info>, +lo: Nat, -plain: Unit -> List<&2, D.Spec>, +u: Nat, +t: Dr.Tpl,
  k: Sx.Kept(r, o, d, ns, lo), e: Lo.Found(B.Blocks.specs(r, Dr.Ctx{o, d, ns}, plain), Nt.Home.fn(o, u), t), q: Lo.Found(plain(Unit{}), Nt.Home.fn(o, u), t) -> O.Tpl.there(flat(Unit{}), o, u, t)) -> O.Tpl.there(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), o, u, t):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{_, lg}}:
      (_, (+bs0, kn)) = k
      kept.if(Dr.Blocks.fit(bs), bs, lg, flat, w, o, d, ns, lo, bs0, plain, u, t, kn, e, q)
    case Dr.Blocks{None{}, _, _}:
      q(e)

def there.of(-bs: List<&2, Fl.Block>, -o: Nt.Home, -u: Nat, -t: Dr.Tpl, h: &c: Fl.Code -> {Fl.Block.find(bs, Nt.Home.fn(o, u)) == Some{Dr.Tpl.block(t, Nt.Home.fn(o, u), c)} : Maybe<&2, Fl.Block>}) -> O.Tpl.there(bs, o, u, t):
  (+c, e) = h
  (c, e)

# the plain blocks of a side
def plain.has(+s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +as: List<&2, Bool>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, at: S.Def.at(ds, k, d), +o: Nt.Home, +u: Nat, +t: Dr.Tpl, e: Lo.Found(Ps.Side.specs(s, ns, as, S.Def.code(ds, d)), Nt.Home.fn(o, u), t)) ->
  O.Tpl.there(Pl.Side.blocks(s, ns, as, S.Def.code(ds, d)), o, u, t):
  there.of(Pl.Side.blocks(s, ns, as, S.Def.code(ds, d)), o, u, t, Pr.side.has(ds, k, d, at, s, ns, as, Nt.Home.fn(o, u), t, e))

# the calls and the values of a def, by what the optimizer made
def call.has(+p: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), +u: Nat, +t: Dr.Tpl, e: Lo.Found(B.Def.specs(Nt.Side.call{}, 1n+p, ds, d), Nt.Home.fn(H.Def.home(Nt.Side.call{}, ds, d), u), t)) ->
  O.Tpl.there(Bp.Opt.blocks(Dr.Call.opt(1n+p, B.Def.own(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))), H.Def.home(Nt.Side.call{}, ds, d), u, t):
  +c = S.Def.code(ds, d)
  +z = Fc.Def.size(c)
  +i = S.Def.info(ds, d)
  +ns = B.Def.own(ds, d)
  +o = H.Def.home(Nt.Side.call{}, ds, d)
  %Equal.sym(Dr.Opt, Dr.Call.opt(1n+p, ns, i, c), Dr.Blocks.opt(Dr.Def.calls(c, i, Dr.Ctx{Dr.Def.home(c), c, ns}, Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), x => Fa.Def.call(ns, Dr.Info.ds(i), c)), O.call.eq(p, ns, i, c)) : O.Tpl.there(Bp.Opt.blocks(_), o, u, t)
  blocks.has(Dr.Def.calls(c, i, S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), x => Fa.Def.call(ns, Dr.Info.ds(i), c), o, c, ns, 1n, x => Ps.Side.specs(Nt.Side.call{}, ns, Dr.Info.ds(i), c), u, t,
    Sx.calls.kept(i, c, ns, Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), e, e2 => plain.has(Nt.Side.call{}, ns, Dr.Info.ds(i), ds, k, d, at, o, u, t, e2))

def value.has(+p: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), +u: Nat, +t: Dr.Tpl, e: Lo.Found(B.Def.specs(Nt.Side.value{}, 1n+p, ds, d), Nt.Home.fn(H.Def.home(Nt.Side.value{}, ds, d), u), t)) ->
  O.Tpl.there(Bp.Opt.blocks(Dr.Value.opt(1n+p, B.Def.own(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))), H.Def.home(Nt.Side.value{}, ds, d), u, t):
  +c = S.Def.code(ds, d)
  +z = Fc.Def.size(c)
  +i = S.Def.info(ds, d)
  +ns = B.Def.own(ds, d)
  +o = H.Def.home(Nt.Side.value{}, ds, d)
  %Equal.sym(Dr.Opt, Dr.Value.opt(1n+p, ns, i, c), Dr.Blocks.opt(Dr.Def.values(c, i, Dr.Ctx{Dr.Val.home(c), c, ns}, Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), x => Fa.Def.value(Dr.Info.ds(i), c)), O.value.eq(p, ns, i, c)) : O.Tpl.there(Bp.Opt.blocks(_), o, u, t)
  blocks.has(Dr.Def.values(c, i, S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), x => Fa.Def.value(Dr.Info.ds(i), c), o, c, ns, List.length(&2, Bool, Dr.Info.ds(i)), x => Ps.Side.specs(Nt.Side.value{}, ns, Dr.Info.ds(i), c), u, t,
    Sx.values.kept(i, c, ns, Dr.Oracle.of(1n+p, z), Dr.Acts.of(z), H.own.info(ds, d)), e, e2 => plain.has(Nt.Side.value{}, ns, Dr.Info.ds(i), ds, k, d, at, o, u, t, e2))

def def.has(s: Nt.Side, n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), +u: Nat, +t: Dr.Tpl, e: Lo.Found(B.Def.specs(s, n, ds, d), Nt.Home.fn(H.Def.home(s, ds, d), u), t)) ->
  O.Tpl.there(Bp.Def.blocks(Bd.Known.of(n, ds), s, d), H.Def.home(s, ds, d), u, t):
  match s n:
    case Nt.Side.call{} 0n:
      plain.has(Nt.Side.call{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), ds, k, d, at, H.Def.home(Nt.Side.call{}, ds, d), u, t, e)
    case Nt.Side.call{} 1n+(+p):
      call.has(p, ds, k, d, at, u, t, e)
    case Nt.Side.value{} 0n:
      plain.has(Nt.Side.value{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), ds, k, d, at, H.Def.home(Nt.Side.value{}, ds, d), u, t, e)
    case Nt.Side.value{} 1n+(+p):
      value.has(p, ds, k, d, at, u, t, e)
    case Nt.Side.tree{} 0n:
      plain.has(Nt.Side.tree{}, B.Def.scope(ds, d), Dr.Info.ds(S.Def.info(ds, d)), ds, k, d, at, H.Def.home(Nt.Side.tree{}, ds, d), u, t, e)
    case Nt.Side.tree{} 1n+_:
      plain.has(Nt.Side.tree{}, B.Def.scope(ds, d), Dr.Info.ds(S.Def.info(ds, d)), ds, k, d, at, H.Def.home(Nt.Side.tree{}, ds, d), u, t, e)

def def.has.at(+s: Nt.Side, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def, +u: Nat, +t: Dr.Tpl, +q: S.Def.at(ds, k, d), +g: {k == Cd.Def.name(S.Def.code(ds, d)) : List<&2, Word(8n)>}, e: Lo.Found(B.Def.specs(s, n, ds, d), Nt.Fn.def{s, k, u}, t)) ->
  O.Tpl.there(Bp.Def.blocks(Bd.Known.of(n, ds), s, d), Nt.Home.def{s, k}, u, t):
  %Equal.sym(List<&2, Word(8n)>, k, Cd.Def.name(S.Def.code(ds, d)), g) : O.Tpl.there(Bp.Def.blocks(Bd.Known.of(n, ds), s, d), Nt.Home.def{s, _}, u, t)
  def.has(s, n, ds, k, d, q, u, t, (%g : Lo.Found(B.Def.specs(s, n, ds, d), Nt.Fn.def{s, _, u}, t); e))

# m: the def that the book has under the name k
def side.has(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, Bk.Def>, +u: Nat, +t: Dr.Tpl, +q: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, e: Lo.Found(B.Home.specs.of(m, s, n, ds), Nt.Fn.def{s, k, u}, t)) ->
  O.Tpl.there(W.Side.blocks(m, s, Bd.Known.of(n, ds)), Nt.Home.def{s, k}, u, t):
  match m:
    case Some{+d}:
      def.has.at(s, k, n, ds, d, u, t, q, Ki.fst({k == Cd.Def.name(S.Def.code(ds, d)) : List<&2, Word(8n)>}, R.P2({D.Info.of(ds, k) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}, {Cd.Def.find(Nv.Book.code(ds), k) == Some{S.Def.code(ds, d)} : Maybe<&2, Cd.Def>}), Mn.known(ds, k, d, q)), e)
    case None{}:
      K.none.some(Dr.Tpl, O.Tpl.there(Nil{}, Nt.Home.def{s, k}, u, t), t, e)

# each template of a home has its block
def home.has(+s: Nt.Side, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, Bk.Def>, +u: Nat, +t: Dr.Tpl, e: Lo.Found(B.Home.specs(Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}, t)) -> O.Tpl.there(W.Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, u, t):
  side.has(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, n, ds, u, t, {==}, e)

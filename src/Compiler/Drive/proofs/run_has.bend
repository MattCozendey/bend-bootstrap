# Drive: the program has the block of each template
# =================================================
#
# What a home says of its blocks, it has: those of the optimizer from the last world, the
# plain ones from Flat. The program has them all, and those of the runtime.

import Base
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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1

# A home
# ------

# r: what the optimizer made; it keeps the blocks if they fit

def blocks.has(r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +lo: Nat, -plain: Unit -> List<&2, D.Spec>, +u: Nat, +t: Dr.Tpl,
  k: Sx.Kept(r, o, d, Dr.Infos.defs(ns), lo), e: Lo.Found(B.Blocks.specs(r, Dr.Ctx{o, d, ns}, plain), Nt.Home.fn(o, u), t), q: Lo.Found(plain(Unit{}), Nt.Home.fn(o, u), t) -> O.Tpl.there(flat(Unit{}), o, u, t)) -> O.Tpl.there(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), o, u, t):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{_, lg}}:
      (_, (+l, (+bs0, kn))) = k
      By.bool(Dr.Blocks.fit(bs), fit => @e2: Lo.Found(B.Blocks.specs.if(fit, w, Dr.Ctx{o, d, ns}, plain), Nt.Home.fn(o, u), t) -> O.Tpl.there(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat)), o, u, t), e2 => O.there.rev(bs, S.World.todos(w), o, d, Dr.Infos{Dr.Infos.defs(ns), l}, lo, w, bs0, Dr.World.count(w), kn, u, t, Bs.todos.find(S.World.todos(w), o, d, ns, u, t, e2)), e2 => q(e2))(e)
    case Dr.Blocks{None{}, _, _}:
      q(e)

# the plain blocks of a side
def plain.has(+s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +as: List<&2, Bool>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, at: S.Def.at(ds, k, d), +o: Nt.Home, +u: Nat, +t: Dr.Tpl, e: Lo.Found(Ps.Side.specs(s, ns, as, S.Def.code(ds, d)), Nt.Home.fn(o, u), t)) ->
  O.Tpl.there(Pl.Side.blocks(s, ns, as, S.Def.code(ds, d)), o, u, t):
  -t1 = Pl.Side.blocks(s, ns, as, S.Def.code(ds, d))
  {\{Tuple: c => e2 => (c, e2); \{}} : @h2: (&c2: Fl.Code -> {Fl.Block.find(t1, Nt.Home.fn(o, u)) == Some{Dr.Tpl.block(t, Nt.Home.fn(o, u), c2)} : Maybe<&2, Fl.Block>}) -> O.Tpl.there(t1, o, u, t)}(Pr.side.has(ds, k, d, at, s, ns, as, Nt.Home.fn(o, u), t, e))

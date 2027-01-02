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
import ../../../Shared/proofs/split.bend as By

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
  {\{Tuple: +c => e2 => (c, e2); \{}} : @h2: (&c2: Fl.Code -> {Fl.Block.find(Pl.Side.blocks(s, ns, as, S.Def.code(ds, d)), Nt.Home.fn(o, u)) == Some{Dr.Tpl.block(t, Nt.Home.fn(o, u), c2)} : Maybe<&2, Fl.Block>}) -> O.Tpl.there(Pl.Side.blocks(s, ns, as, S.Def.code(ds, d)), o, u, t)}(Pr.side.has(ds, k, d, at, s, ns, as, Nt.Home.fn(o, u), t, e))

# each template of a home has its block
def home.has(+s: Nt.Side, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, Bk.Def>, +u: Nat, +t: Dr.Tpl, e: Lo.Found(B.Home.specs(Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}, t)) -> O.Tpl.there(W.Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, u, t):
  By.maybe.of(Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), m => @e2: Lo.Found(B.Home.specs.of(m, s, n, ds), Nt.Fn.def{s, k, u}, t) -> O.Tpl.there(W.Side.blocks(m, s, Bd.Known.of(n, ds)), Nt.Home.def{s, k}, u, t), +q => e2 => K.none.some(Dr.Tpl, O.Tpl.there(Nil{}, Nt.Home.def{s, k}, u, t), t, e2), +d => +q => e2 => (%Equal.sym(List<&2, Word(8n)>, k, Cd.Def.name(S.Def.code(ds, d)), Ki.fst({k == Cd.Def.name(S.Def.code(ds, d)) : List<&2, Word(8n)>}, R.P2({D.Info.of(ds, k) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}, {Cd.Def.find(Bw.Book.made(ds), k) == Some{S.Def.code(ds, d)} : Maybe<&2, Cd.Def>}), Mn.known(ds, k, d, q))) : O.Tpl.there(Bp.Def.blocks(Bd.Known.of(n, ds), s, d), Nt.Home.def{s, _}, u, t); {\{Nt.Side.call: \{Zero: e3 => plain.has(Nt.Side.call{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), ds, k, d, q, H.Def.home(Nt.Side.call{}, ds, d), u, t, e3); \{Succ: +p => e3 => (%Equal.sym(List<&2, Fl.Block>, Bp.Def.blocks(Bd.Known.of(1n+p, ds), Nt.Side.call{}, d), Bp.Opt.blocks(Dr.Call.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))), Cx.blocks.call(1n+p, ds, d)) : O.Tpl.there(_, H.Def.home(Nt.Side.call{}, ds, d), u, t); +c = S.Def.code(ds, d); +z = Fc.Def.size(c); +i = S.Def.info(ds, d); +ns = B.Def.own(ds, d); +ow = B.Def.infos(ds, d); +o = {Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))} : Nt.Home}; %Equal.sym(Nt.Home, H.Def.home(Nt.Side.call{}, ds, d), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, H.home.is(Nt.Side.call{}, ds, d)) : O.Tpl.there(Bp.Opt.blocks(Dr.Call.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))), _, u, t); %Equal.sym(Dr.Opt, Dr.Call.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d)), Dr.Blocks.opt(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(ds, d)), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))), Cx.call.opt(p, ds, d)) : O.Tpl.there(Bp.Opt.blocks(_), o, u, t); blocks.has(Dr.Def.calls(c, i, S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), x => Fa.Def.call(Dr.Infos.defs(ow), Dr.Info.ds(i), c), o, c, ow, 1n, x => Ps.Side.specs(Nt.Side.call{}, ns, Dr.Info.ds(i), c), u, t, (%Cx.own.is(ds, d) : Sx.Kept(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), _, 1n); Cx.call.kept(p, ds, d)), (%H.home.is(Nt.Side.call{}, ds, d) : Lo.Found(B.Blocks.specs(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(ds, d)}, u2 => Ps.Side.specs(Nt.Side.call{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))), Nt.Home.fn(_, u), t); (%Cx.call.open(p, ds, d) : Lo.Found(_, Nt.Home.fn(H.Def.home(Nt.Side.call{}, ds, d), u), t); e3)), e23 => plain.has(Nt.Side.call{}, ns, Dr.Info.ds(i), ds, k, d, q, o, u, t, e23))); \{}}}; \{Nt.Side.value: \{Zero: e3 => plain.has(Nt.Side.value{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), ds, k, d, q, H.Def.home(Nt.Side.value{}, ds, d), u, t, e3); \{Succ: +p => e3 => (%Equal.sym(List<&2, Fl.Block>, Bp.Def.blocks(Bd.Known.of(1n+p, ds), Nt.Side.value{}, d), Bp.Opt.blocks(Dr.Value.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))), Cx.blocks.value(1n+p, ds, d)) : O.Tpl.there(_, H.Def.home(Nt.Side.value{}, ds, d), u, t); +c2 = S.Def.code(ds, d); +z2 = Fc.Def.size(c2); +i2 = S.Def.info(ds, d); +ns2 = B.Def.own(ds, d); +ow2 = B.Def.infos(ds, d); +o2 = {Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))} : Nt.Home}; %Equal.sym(Nt.Home, H.Def.home(Nt.Side.value{}, ds, d), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, H.home.is(Nt.Side.value{}, ds, d)) : O.Tpl.there(Bp.Opt.blocks(Dr.Value.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))), _, u, t); %Equal.sym(Dr.Opt, Dr.Value.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d)), Dr.Blocks.opt(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), x2 => Fa.Def.value(Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))), Cx.value.opt(p, ds, d)) : O.Tpl.there(Bp.Opt.blocks(_), o2, u, t); blocks.has(Dr.Def.values(c2, i2, S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, z2), Dr.Acts.of(z2)), x2 => Fa.Def.value(Dr.Info.ds(i2), c2), o2, c2, ow2, List.length(&2, Bool, Dr.Info.ds(i2)), x2 => Ps.Side.specs(Nt.Side.value{}, ns2, Dr.Info.ds(i2), c2), u, t, (%Cx.own.is(ds, d) : Sx.Kept(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), _, List.length(&2, Bool, Dr.Info.ds(i2))); Cx.value.kept(p, ds, d, H.own.info(ds, d))), (%H.home.is(Nt.Side.value{}, ds, d) : Lo.Found(B.Blocks.specs(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(ds, d)}, u3 => Ps.Side.specs(Nt.Side.value{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))), Nt.Home.fn(_, u), t); (%Cx.value.open(p, ds, d) : Lo.Found(_, Nt.Home.fn(H.Def.home(Nt.Side.value{}, ds, d), u), t); e3)), e22 => plain.has(Nt.Side.value{}, ns2, Dr.Info.ds(i2), ds, k, d, q, o2, u, t, e22))); \{}}}; \{Nt.Side.tree: \{Zero: e3 => plain.has(Nt.Side.tree{}, B.Def.scope(ds, d), Dr.Info.ds(S.Def.info(ds, d)), ds, k, d, q, H.Def.home(Nt.Side.tree{}, ds, d), u, t, e3); \{Succ: _ => e3 => plain.has(Nt.Side.tree{}, B.Def.scope(ds, d), Dr.Info.ds(S.Def.info(ds, d)), ds, k, d, q, H.Def.home(Nt.Side.tree{}, ds, d), u, t, e3); \{}}}; \{}}}} : @s2: Nt.Side -> @n2: Nat -> @e3: Lo.Found(B.Def.specs(s2, n2, ds, d), Nt.Home.fn(H.Def.home(s2, ds, d), u), t) -> O.Tpl.there(Bp.Def.blocks(Bd.Known.of(n2, ds), s2, d), H.Def.home(s2, ds, d), u, t)}(s, n, (%Ki.fst({k == Cd.Def.name(S.Def.code(ds, d)) : List<&2, Word(8n)>}, R.P2({D.Info.of(ds, k) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}, {Cd.Def.find(Bw.Book.made(ds), k) == Some{S.Def.code(ds, d)} : Maybe<&2, Cd.Def>}), Mn.known(ds, k, d, q)) : Lo.Found(B.Def.specs(s, n, ds, d), Nt.Fn.def{s, _, u}, t); e2))))(e)

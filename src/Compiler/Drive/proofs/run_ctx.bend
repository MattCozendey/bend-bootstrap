# Drive: what the optimizer gets for a def of a book
# ==================================================
#
# run_spec.bend and run_book.bend say it with names of their own, and to open one of these
# takes the checker long: it then evaluates all that stands next to it. So each one is opened
# once, here, and the other proofs rewrite with these equations.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/specs.bend as Ps
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_sides.bend as Sx
import ./prog_opt.bend as O
import ./terms.bend as Ter
import ../../../Shared/proofs/kit.bend as Kit

# Each name alone
# ---------------

def ctx.is(+s: Nt.Side, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {S.Def.ctx(ds, s, d) == Dr.Ctx{Nt.Home.def{s, S.name.code(ds, d)}, S.Def.code(ds, d), B.Def.infos(ds, d)} : Dr.Ctx}:
  {==}

def infos.is(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.infos(ds, d) == Dr.Infos{B.Def.own(ds, d), B.Def.loop(ds, d)} : Dr.Infos}:
  {==}

def own.is(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.own(ds, d) == Dr.Infos.defs(B.Def.infos(ds, d)) : Nm.Trie<Fc.Info>}:
  {==}

def val.home(+c: Cd.Def) -> {Dr.Val.home(c) == Nt.Home.def{Nt.Side.value{}, Cd.Def.name(c)} : Nt.Home}:
  {==}

def call.home(+c: Cd.Def) -> {Dr.Def.home(c) == Nt.Home.def{Nt.Side.call{}, Cd.Def.name(c)} : Nt.Home}:
  {==}

# The templates
# -------------

def specs.value(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.specs(Nt.Side.value{}, 1n+p, ds, d) ==
  B.Blocks.specs(S.values.code(ds, d, p), S.ctx.value(ds, d),
    u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  {==}

def specs.call(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.specs(Nt.Side.call{}, 1n+p, ds, d) ==
  B.Blocks.specs(S.calls.code(ds, d, p), S.ctx.call(ds, d),
    u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  {==}

# The templates again, with the parts of what the optimizer gets
def value.open(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.specs(Nt.Side.value{}, 1n+p, ds, d) == B.Blocks.specs(S.values.code(ds, d, p), Dr.Ctx{S.def.value(ds, d), S.Def.code(ds, d), B.Def.infos(ds, d)}, u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  %ctx.is(Nt.Side.value{}, ds, d) : {B.Def.specs(Nt.Side.value{}, 1n+p, ds, d) == B.Blocks.specs(S.values.code(ds, d, p), _, u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}
  specs.value(p, ds, d)

# the blocks that the optimizer makes
def value.opt(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.opt.infos(p, ds, d) == Dr.Blocks.opt(S.values.code(ds, d, p), x => Fa.Def.value(Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : Dr.Opt}:
  +t2 = S.Def.info(ds, d)
  +t1 = S.Def.code(ds, d)
  %Equal.sym(Dr.Ctx, S.ctx.value(ds, d), Dr.Ctx{S.def.value(ds, d), t1, B.Def.infos(ds, d)}, ctx.is(Nt.Side.value{}, ds, d)) : {B.opt.infos(p, ds, d) == Dr.Blocks.opt(Dr.Def.values(t1, t2, _, S.of.size(p, ds, d), Dr.Acts.of(S.size.code(ds, d))), x => Fa.Def.value(Dr.Info.ds(t2), t1)) : Dr.Opt}
  %val.home(t1) : {B.opt.infos(p, ds, d) == Dr.Blocks.opt(Dr.Def.values(t1, t2, Dr.Ctx{_, t1, B.Def.infos(ds, d)}, S.of.size(p, ds, d), Dr.Acts.of(S.size.code(ds, d))), x => Fa.Def.value(Dr.Info.ds(t2), t1)) : Dr.Opt}
  O.value.eq(p, B.Def.infos(ds, d), t2, t1)

def value.kept(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def, a: {Dr.Ctx.info(S.ctx.value(ds, d), S.name.code(ds, d)) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}) ->
  Sx.Kept(S.values.code(ds, d, p), S.def.value(ds, d), S.Def.code(ds, d), B.Def.own(ds, d), S.length.info(ds, d)):
  +t5 = S.of.size(p, ds, d)
  -t4 = S.def.value(ds, d)
  +t3 = B.Def.own(ds, d)
  +t2 = S.Def.info(ds, d)
  +t1 = S.Def.code(ds, d)
  %Equal.sym(Dr.Ctx, S.ctx.value(ds, d), Dr.Ctx{t4, t1, B.Def.infos(ds, d)}, ctx.is(Nt.Side.value{}, ds, d)) : Sx.Kept(Dr.Def.values(t1, t2, _, t5, Dr.Acts.of(S.size.code(ds, d))), t4, t1, t3, S.length.info(ds, d))
  %Equal.sym(Dr.Infos, B.Def.infos(ds, d), Dr.Infos{t3, B.Def.loop(ds, d)}, infos.is(ds, d)) : Sx.Kept(Dr.Def.values(t1, t2, Dr.Ctx{t4, t1, _}, t5, Dr.Acts.of(S.size.code(ds, d))), t4, t1, t3, S.length.info(ds, d))
  %val.home(t1) : Sx.Kept(Dr.Def.values(t1, t2, Dr.Ctx{_, t1, Dr.Infos{t3, B.Def.loop(ds, d)}}, t5, Dr.Acts.of(S.size.code(ds, d))), _, t1, t3, S.length.info(ds, d))
  +lo = Ter.length.of3(t2)
  Sx.rounds.kept(Dr.Drive.depth(Dr.Acts.of(S.size.code(ds, d))), Dr.Vals.run(Dr.Info.ds(t2), 0n, Cd.Def.name(t1), Dr.Info.ds(t2), Dr.Ctx{Dr.Val.home(t1), t1, Dr.Infos{t3, B.Def.loop(ds, d)}}, Nil{}, Dr.Def.world(lo, Dr.Acts.of(S.size.code(ds, d))), Dr.Chooser{t5, Nil{}}), Dr.Val.home(t1), t1, t3, B.Def.loop(ds, d), lo, O.none.tpl(), O.vals.good(Dr.Info.ds(t2), 0n, Cd.Def.name(t1), Dr.Info.ds(t2), t1, Dr.Infos{t3, B.Def.loop(ds, d)}, Nil{}, Dr.Def.world(lo, Dr.Acts.of(S.size.code(ds, d))), Dr.Chooser{t5, Nil{}}, O.none.tpl(), lo, t2, Kit.add.zero(lo), (%infos.is(ds, d) : {Dr.Ctx.info(Dr.Ctx{Dr.Val.home(t1), t1, _}, S.name.code(ds, d)) == Some{t2} : Maybe<&2, Fc.Info>}; (%Equal.sym(Nt.Home, Dr.Val.home(t1), t4, val.home(t1)) : {Dr.Ctx.info(Dr.Ctx{_, t1, B.Def.infos(ds, d)}, S.name.code(ds, d)) == Some{t2} : Maybe<&2, Fc.Info>}; (%ctx.is(Nt.Side.value{}, ds, d) : {Dr.Ctx.info(_, S.name.code(ds, d)) == Some{t2} : Maybe<&2, Fc.Info>}; a))), {==}, O.world.fits(lo, Dr.Acts.of(S.size.code(ds, d)), O.none.tpl()), Unit{}, Unit{}))

def call.open(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.specs(Nt.Side.call{}, 1n+p, ds, d) == B.Blocks.specs(S.calls.code(ds, d, p), Dr.Ctx{S.def.call(ds, d), S.Def.code(ds, d), B.Def.infos(ds, d)}, u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  %ctx.is(Nt.Side.call{}, ds, d) : {B.Def.specs(Nt.Side.call{}, 1n+p, ds, d) == B.Blocks.specs(S.calls.code(ds, d, p), _, u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}
  specs.call(p, ds, d)

# the blocks that the optimizer makes
def call.opt(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Dr.Call.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(S.calls.code(ds, d, p), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(ds, d)), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : Dr.Opt}:
  +t3 = S.Def.info(ds, d)
  +t2 = B.Def.infos(ds, d)
  +t1 = S.Def.code(ds, d)
  -t4 = Fa.Def.call(Dr.Infos.defs(t2), Dr.Info.ds(t3), t1)
  %Equal.sym(Dr.Ctx, S.ctx.call(ds, d), Dr.Ctx{S.def.call(ds, d), t1, t2}, ctx.is(Nt.Side.call{}, ds, d)) : {Dr.Call.opt(1n+p, t2, t3, t1) == Dr.Blocks.opt(Dr.Def.calls(t1, t3, _, S.of.size(p, ds, d), Dr.Acts.of(S.size.code(ds, d))), x => t4) : Dr.Opt}
  %call.home(t1) : {Dr.Call.opt(1n+p, t2, t3, t1) == Dr.Blocks.opt(Dr.Def.calls(t1, t3, Dr.Ctx{_, t1, t2}, S.of.size(p, ds, d), Dr.Acts.of(S.size.code(ds, d))), x => t4) : Dr.Opt}
  O.call.eq(p, t2, t3, t1)

def call.kept(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) ->
  Sx.Kept(S.calls.code(ds, d, p), S.def.call(ds, d), S.Def.code(ds, d), B.Def.own(ds, d), 1n):
  +t5 = S.Def.info(ds, d)
  -t4 = S.def.call(ds, d)
  +t3 = S.of.size(p, ds, d)
  +t2 = B.Def.own(ds, d)
  +t1 = S.Def.code(ds, d)
  %Equal.sym(Dr.Ctx, S.ctx.call(ds, d), Dr.Ctx{t4, t1, B.Def.infos(ds, d)}, ctx.is(Nt.Side.call{}, ds, d)) : Sx.Kept(Dr.Def.calls(t1, t5, _, t3, Dr.Acts.of(S.size.code(ds, d))), t4, t1, t2, 1n)
  %Equal.sym(Dr.Infos, B.Def.infos(ds, d), Dr.Infos{t2, B.Def.loop(ds, d)}, infos.is(ds, d)) : Sx.Kept(Dr.Def.calls(t1, t5, Dr.Ctx{t4, t1, _}, t3, Dr.Acts.of(S.size.code(ds, d))), t4, t1, t2, 1n)
  %call.home(t1) : Sx.Kept(Dr.Def.calls(t1, t5, Dr.Ctx{_, t1, Dr.Infos{t2, B.Def.loop(ds, d)}}, t3, Dr.Acts.of(S.size.code(ds, d))), _, t1, t2, 1n)
  Sx.calls.kept(t5, t1, t2, B.Def.loop(ds, d), t3, Dr.Acts.of(S.size.code(ds, d)))

# the same home, and the same names in scope. All are variables, so that nothing opens r
def kept.to(-r: Dr.Blocks, -o: Nt.Home, -o2: Nt.Home, -d: Cd.Def, -t: Nm.Trie<Fc.Info>, -t2: Nm.Trie<Fc.Info>, -lo: Nat, e: {o == o2 : Nt.Home}, f: {t == t2 : Nm.Trie<Fc.Info>}, k: Sx.Kept(r, o, d, t, lo)) -> Sx.Kept(r, o2, d, t2, lo):
  %e : Sx.Kept(r, _, d, t2, lo)
  %f : Sx.Kept(r, o, d, _, lo)
  k

# The blocks of a side
# --------------------

def blocks.value(+m: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Bp.Def.blocks(Bd.Known.of(m, ds), Nt.Side.value{}, d) == Bp.Opt.blocks(Dr.Value.opt(m, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))) : List<&2, Fl.Block>}:
  {==}

def blocks.call(+m: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Bp.Def.blocks(Bd.Known.of(m, ds), Nt.Side.call{}, d) == Bp.Opt.blocks(Dr.Call.opt(m, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))) : List<&2, Fl.Block>}:
  {==}

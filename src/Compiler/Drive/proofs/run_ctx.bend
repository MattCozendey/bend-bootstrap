# Drive: what the optimizer gets for a def of a book
# ==================================================
#
# run_spec.bend and run_book.bend say it with names of their own, and to open one of these
# takes the checker long: it then evaluates all that stands next to it. So each one is opened
# once, here, and the other proofs rewrite with these equations.

import Base
import ../../shared.bend as Cfg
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
import ./den.bend as D
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_sides.bend as Sx
import ./prog_opt.bend as O

# Each name alone
# ---------------

def ctx.is(~limits: Cfg.Limits, +s: Nt.Side, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {S.Def.ctx(~limits, ds, s, d) == Dr.Ctx{Nt.Home.def{s, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)} : Dr.Ctx}:
  {==}

def infos.is(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.infos(~limits, ds, d) == Dr.Infos{B.Def.own(~limits, ds, d), B.Def.loop(~limits, ds, d)} : Dr.Infos}:
  {==}

def own.is(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.own(~limits, ds, d) == Dr.Infos.defs(B.Def.infos(~limits, ds, d)) : Nm.Trie<Fc.Info>}:
  {==}

def val.home(+c: Cd.Def) -> {Dr.Val.home(c) == Nt.Home.def{Nt.Side.value{}, Cd.Def.name(c)} : Nt.Home}:
  {==}

def call.home(+c: Cd.Def) -> {Dr.Def.home(c) == Nt.Home.def{Nt.Side.call{}, Cd.Def.name(c)} : Nt.Home}:
  {==}

# The templates
# -------------

def specs.value(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.specs(~limits, Nt.Side.value{}, 1n+p, ds, d) ==
  B.Blocks.specs(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), S.Def.ctx(~limits, ds, Nt.Side.value{}, d),
    u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  {==}

def specs.call(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.specs(~limits, Nt.Side.call{}, 1n+p, ds, d) ==
  B.Blocks.specs(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), S.Def.ctx(~limits, ds, Nt.Side.call{}, d),
    u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  {==}

# The templates again, with the parts of what the optimizer gets
def value.open(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.specs(~limits, Nt.Side.value{}, 1n+p, ds, d) == B.Blocks.specs(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  %ctx.is(~limits, Nt.Side.value{}, ds, d) : {B.Def.specs(~limits, Nt.Side.value{}, 1n+p, ds, d) == B.Blocks.specs(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), _, u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}
  specs.value(~limits, p, ds, d)

# the blocks that the optimizer makes
def value.opt(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.value(Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : Dr.Opt}:
  %Equal.sym(Dr.Ctx, S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, ctx.is(~limits, Nt.Side.value{}, ds, d)) : {Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), _, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.value(Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : Dr.Opt}
  %val.home(S.Def.code(ds, d)) : {Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), Dr.Ctx{_, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.value(Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : Dr.Opt}
  O.value.eq(~limits, p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))

def value.kept(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def, a: {Dr.Ctx.info(S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Cd.Def.name(S.Def.code(ds, d))) == Some{S.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}) ->
  Sx.Kept(~limits, Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(~limits, ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d)))):
  %Equal.sym(Dr.Ctx, S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, ctx.is(~limits, Nt.Side.value{}, ds, d)) : Sx.Kept(~limits, Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), _, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(~limits, ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d))))
  %Equal.sym(Dr.Infos, B.Def.infos(~limits, ds, d), Dr.Infos{B.Def.own(~limits, ds, d), B.Def.loop(~limits, ds, d)}, infos.is(~limits, ds, d)) : Sx.Kept(~limits, Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), _}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(~limits, ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d))))
  %val.home(S.Def.code(ds, d)) : Sx.Kept(~limits, Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), Dr.Ctx{_, S.Def.code(ds, d), Dr.Infos{B.Def.own(~limits, ds, d), B.Def.loop(~limits, ds, d)}}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), _, S.Def.code(ds, d), B.Def.own(~limits, ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d))))
  Sx.values.kept(~limits, S.Def.info(~limits, ds, d), S.Def.code(ds, d), B.Def.own(~limits, ds, d), B.Def.loop(~limits, ds, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d))),
    (%infos.is(~limits, ds, d) : {Dr.Ctx.info(Dr.Ctx{Dr.Val.home(S.Def.code(ds, d)), S.Def.code(ds, d), _}, Cd.Def.name(S.Def.code(ds, d))) == Some{S.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}; (%Equal.sym(Nt.Home, Dr.Val.home(S.Def.code(ds, d)), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, val.home(S.Def.code(ds, d))) : {Dr.Ctx.info(Dr.Ctx{_, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, Cd.Def.name(S.Def.code(ds, d))) == Some{S.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}; (%ctx.is(~limits, Nt.Side.value{}, ds, d) : {Dr.Ctx.info(_, Cd.Def.name(S.Def.code(ds, d))) == Some{S.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}; a))))

def call.open(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.specs(~limits, Nt.Side.call{}, 1n+p, ds, d) == B.Blocks.specs(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  %ctx.is(~limits, Nt.Side.call{}, ds, d) : {B.Def.specs(~limits, Nt.Side.call{}, 1n+p, ds, d) == B.Blocks.specs(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), _, u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}
  specs.call(~limits, p, ds, d)

# the blocks that the optimizer makes
def call.opt(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Dr.Call.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(~limits, ds, d)), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : Dr.Opt}:
  %Equal.sym(Dr.Ctx, S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, ctx.is(~limits, Nt.Side.call{}, ds, d)) : {Dr.Call.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), _, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(~limits, ds, d)), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : Dr.Opt}
  %call.home(S.Def.code(ds, d)) : {Dr.Call.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), Dr.Ctx{_, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(~limits, ds, d)), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))) : Dr.Opt}
  O.call.eq(~limits, p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))

def call.kept(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) ->
  Sx.Kept(~limits, Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(~limits, ds, d), 1n):
  %Equal.sym(Dr.Ctx, S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, ctx.is(~limits, Nt.Side.call{}, ds, d)) : Sx.Kept(~limits, Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), _, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(~limits, ds, d), 1n)
  %Equal.sym(Dr.Infos, B.Def.infos(~limits, ds, d), Dr.Infos{B.Def.own(~limits, ds, d), B.Def.loop(~limits, ds, d)}, infos.is(~limits, ds, d)) : Sx.Kept(~limits, Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), _}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(~limits, ds, d), 1n)
  %call.home(S.Def.code(ds, d)) : Sx.Kept(~limits, Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), Dr.Ctx{_, S.Def.code(ds, d), Dr.Infos{B.Def.own(~limits, ds, d), B.Def.loop(~limits, ds, d)}}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), _, S.Def.code(ds, d), B.Def.own(~limits, ds, d), 1n)
  Sx.calls.kept(~limits, S.Def.info(~limits, ds, d), S.Def.code(ds, d), B.Def.own(~limits, ds, d), B.Def.loop(~limits, ds, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d))))

# the same home, and the same names in scope. All are variables, so that nothing opens r
def kept.to(~limits: Cfg.Limits, -r: Dr.Blocks, -o: Nt.Home, -o2: Nt.Home, -d: Cd.Def, -t: Nm.Trie<Fc.Info>, -t2: Nm.Trie<Fc.Info>, -lo: Nat, e: {o == o2 : Nt.Home}, f: {t == t2 : Nm.Trie<Fc.Info>}, k: Sx.Kept(~limits, r, o, d, t, lo)) -> Sx.Kept(~limits, r, o2, d, t2, lo):
  %e : Sx.Kept(~limits, r, _, d, t2, lo)
  %f : Sx.Kept(~limits, r, o, d, _, lo)
  k

# The blocks of a side
# --------------------

def blocks.value(~limits: Cfg.Limits, +m: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Bp.Def.blocks(~limits, Bd.Known.of(~limits, m, ds), Nt.Side.value{}, d) == Bp.Opt.blocks(Dr.Value.opt(~limits, m, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))) : List<&2, Fl.Block>}:
  {==}

def blocks.call(~limits: Cfg.Limits, +m: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Bp.Def.blocks(~limits, Bd.Known.of(~limits, m, ds), Nt.Side.call{}, d) == Bp.Opt.blocks(Dr.Call.opt(~limits, m, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))) : List<&2, Fl.Block>}:
  {==}

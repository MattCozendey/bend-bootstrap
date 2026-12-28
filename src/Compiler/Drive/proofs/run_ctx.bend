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
import ../../Naive/impl.bend as Nv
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

# Each name alone
# ---------------

def ctx.is(+s: Nt.Side, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {S.Def.ctx(ds, s, d) == Dr.Ctx{Nt.Home.def{s, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(ds, d)} : Dr.Ctx}:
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
  B.Blocks.specs(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), S.Def.ctx(ds, Nt.Side.value{}, d),
    u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  {==}

def specs.call(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.specs(Nt.Side.call{}, 1n+p, ds, d) ==
  B.Blocks.specs(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), S.Def.ctx(ds, Nt.Side.call{}, d),
    u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  {==}

# The templates again, with the parts of what the optimizer gets
def value.open(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.specs(Nt.Side.value{}, 1n+p, ds, d) == B.Blocks.specs(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(ds, d)}, u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  %ctx.is(Nt.Side.value{}, ds, d) : {B.Def.specs(Nt.Side.value{}, 1n+p, ds, d) == B.Blocks.specs(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), _, u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}
  specs.value(p, ds, d)

# the blocks that the optimizer makes
def value.opt(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Dr.Value.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.value(Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : Dr.Opt}:
  %Equal.sym(Dr.Ctx, S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(ds, d)}, ctx.is(Nt.Side.value{}, ds, d)) : {Dr.Value.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), _, Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.value(Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : Dr.Opt}
  %val.home(S.Def.code(ds, d)) : {Dr.Value.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), Dr.Ctx{_, S.Def.code(ds, d), B.Def.infos(ds, d)}, Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.value(Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : Dr.Opt}
  O.value.eq(p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))

def value.kept(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def, a: {Dr.Ctx.info(S.Def.ctx(ds, Nt.Side.value{}, d), Cd.Def.name(S.Def.code(ds, d))) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}) ->
  Sx.Kept(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(ds, d)))):
  %Equal.sym(Dr.Ctx, S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(ds, d)}, ctx.is(Nt.Side.value{}, ds, d)) : Sx.Kept(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), _, Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(ds, d))))
  %Equal.sym(Dr.Infos, B.Def.infos(ds, d), Dr.Infos{B.Def.own(ds, d), B.Def.loop(ds, d)}, infos.is(ds, d)) : Sx.Kept(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), _}, Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(ds, d))))
  %val.home(S.Def.code(ds, d)) : Sx.Kept(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), Dr.Ctx{_, S.Def.code(ds, d), Dr.Infos{B.Def.own(ds, d), B.Def.loop(ds, d)}}, Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), _, S.Def.code(ds, d), B.Def.own(ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(ds, d))))
  Sx.values.kept(S.Def.info(ds, d), S.Def.code(ds, d), B.Def.own(ds, d), B.Def.loop(ds, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d))),
    (%infos.is(ds, d) : {Dr.Ctx.info(Dr.Ctx{Dr.Val.home(S.Def.code(ds, d)), S.Def.code(ds, d), _}, Cd.Def.name(S.Def.code(ds, d))) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}; (%Equal.sym(Nt.Home, Dr.Val.home(S.Def.code(ds, d)), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, val.home(S.Def.code(ds, d))) : {Dr.Ctx.info(Dr.Ctx{_, S.Def.code(ds, d), B.Def.infos(ds, d)}, Cd.Def.name(S.Def.code(ds, d))) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}; (%ctx.is(Nt.Side.value{}, ds, d) : {Dr.Ctx.info(_, Cd.Def.name(S.Def.code(ds, d))) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}; a))))

def call.open(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {B.Def.specs(Nt.Side.call{}, 1n+p, ds, d) == B.Blocks.specs(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(ds, d)}, u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}:
  %ctx.is(Nt.Side.call{}, ds, d) : {B.Def.specs(Nt.Side.call{}, 1n+p, ds, d) == B.Blocks.specs(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), _, u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : List<&2, D.Spec>}
  specs.call(p, ds, d)

# the blocks that the optimizer makes
def call.opt(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Dr.Call.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(ds, d)), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : Dr.Opt}:
  %Equal.sym(Dr.Ctx, S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(ds, d)}, ctx.is(Nt.Side.call{}, ds, d)) : {Dr.Call.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), _, Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(ds, d)), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : Dr.Opt}
  %call.home(S.Def.code(ds, d)) : {Dr.Call.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d)) == Dr.Blocks.opt(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), Dr.Ctx{_, S.Def.code(ds, d), B.Def.infos(ds, d)}, Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(ds, d)), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))) : Dr.Opt}
  O.call.eq(p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))

def call.kept(+p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) ->
  Sx.Kept(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(ds, d), 1n):
  %Equal.sym(Dr.Ctx, S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(ds, d)}, ctx.is(Nt.Side.call{}, ds, d)) : Sx.Kept(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), _, Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(ds, d), 1n)
  %Equal.sym(Dr.Infos, B.Def.infos(ds, d), Dr.Infos{B.Def.own(ds, d), B.Def.loop(ds, d)}, infos.is(ds, d)) : Sx.Kept(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), _}, Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.own(ds, d), 1n)
  %call.home(S.Def.code(ds, d)) : Sx.Kept(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), Dr.Ctx{_, S.Def.code(ds, d), Dr.Infos{B.Def.own(ds, d), B.Def.loop(ds, d)}}, Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), _, S.Def.code(ds, d), B.Def.own(ds, d), 1n)
  Sx.calls.kept(S.Def.info(ds, d), S.Def.code(ds, d), B.Def.own(ds, d), B.Def.loop(ds, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d))))

# the same home, and the same names in scope. All are variables, so that nothing opens r
def kept.to(-r: Dr.Blocks, -o: Nt.Home, -o2: Nt.Home, -d: Cd.Def, -t: Nm.Trie<Fc.Info>, -t2: Nm.Trie<Fc.Info>, -lo: Nat, e: {o == o2 : Nt.Home}, f: {t == t2 : Nm.Trie<Fc.Info>}, k: Sx.Kept(r, o, d, t, lo)) -> Sx.Kept(r, o2, d, t2, lo):
  %e : Sx.Kept(r, _, d, t2, lo)
  %f : Sx.Kept(r, o, d, _, lo)
  k

# The blocks of a side
# --------------------

def blocks.is(+s: Nt.Side, +m: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Bp.Def.blocks(Bd.Known.of(m, ds), s, d) == Bp.Opt.blocks(Bd.Def.opt(s, m, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Scope.of(Bd.Def.names(d), S.Defs.ifaces(ds)), S.Def.info(ds, d), d)) : List<&2, Fl.Block>}:
  {==}

def side.value(+n: Nat, +t: Bd.Scope, +i: Fc.Info, +c: Cd.Def) -> {Bd.Side.opt(Nt.Side.value{}, n, Bd.Scope.infos(t), i, c) == Dr.Value.opt(n, Dr.Info.own(Bd.Scope.infos(t), i, c), i, c) : Dr.Opt}:
  {==}

def blocks.value(+m: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Bp.Def.blocks(Bd.Known.of(m, ds), Nt.Side.value{}, d) == Bp.Opt.blocks(Dr.Value.opt(m, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))) : List<&2, Fl.Block>}:
  {==}

def side.call(+n: Nat, +t: Bd.Scope, +i: Fc.Info, +c: Cd.Def) -> {Bd.Side.opt(Nt.Side.call{}, n, Bd.Scope.infos(t), i, c) == Dr.Call.opt(n, Dr.Info.own(Bd.Scope.infos(t), i, c), i, c) : Dr.Opt}:
  {==}

def blocks.call(+m: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Bp.Def.blocks(Bd.Known.of(m, ds), Nt.Side.call{}, d) == Bp.Opt.blocks(Dr.Call.opt(m, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))) : List<&2, Fl.Block>}:
  {==}

# Programs: the three objects of a def
# ====================================
#
# The blocks that Build makes for a side of a def are a well formed object: those of the
# optimizer (prog_opt.bend), or the plain ones (../../Flat/proofs/spec.bend).

import Base
import ../../shared.bend as Cfg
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
import ../../Native/proofs/same.bend as Same
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/names.bend as Pn
import ../../Flat/proofs/jumps.bend as Pj
import ../../Flat/proofs/room.bend as Pr
import ../../Flat/proofs/whole_plain.bend as Wp
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../../Build/proofs/whole.bend as Bw
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run_spec.bend as W
import ./val_kit.bend as K
import ./val_num.bend as Nu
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
def Info.at(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Fc.Info:
  W.Def.info(~limits, ds, Cf.core(k, v))

# the names in its term
def Names.at(+k: List<&2, Word(8n)>, +v: Bk.Term) -> List<&2, List<&2, Word(8n)>>:
  Bd.Def.names(Cf.core(k, v))

def info.same(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +g: Body.at(ds, k, v)) -> {Info.at(~limits, ds, k, v) == Cf.info(~limits, ds, k, v) : Fc.Info}:
  K.some.inj(Fc.Info, Info.at(~limits, ds, k, v), Cf.info(~limits, ds, k, v), Equal.trans(Maybe<&2, Fc.Info>, Some{Info.at(~limits, ds, k, v)}, D.Info.of(~limits, ds, k), Some{Cf.info(~limits, ds, k, v)}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), Some{Info.at(~limits, ds, k, v)}, X.info.ok(~limits, ds, k, v, g)),
    Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, Fc.Info>, m => D.Info.made(~limits, m, ds), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, g)))

# the arguments that its calls give
def args.same(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, g: Body.at(ds, k, v)) -> {Dr.Info.ds(Info.at(~limits, ds, k, v)) == Pl.Def.args(Cf.core(k, v)) : List<&2, Bool>}:
  Equal.cong(Fc.Info, List<&2, Bool>, i => Dr.Info.ds(i), Info.at(~limits, ds, k, v), Cf.info(~limits, ds, k, v), info.same(~limits, ds, k, v, g))

# The plain blocks
# ----------------

def code.with(fd: Bool, +sg: Nm.Trie<Nv.Sig>, +d: Bk.Def) -> {Bd.Def.code(fd, sg, d) == Wp.Def.with(fd, Nv.Def.code(sg, d)) : Cd.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

# a def of a book has the signature that it has alone
def sig.own(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of([Cf.core(k, v)])) : Maybe<&2, Nv.Sig>}:
  Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of([Cf.core(k, v)])),
    Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Gh.bod(El.Book.get(ds, k))), Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Sg.sig.get(ds, k), Equal.cong(Maybe<Bk.Term>, Maybe<&2, Nv.Sig>, m => Sg.sgm(m), Gh.bod(El.Book.get(ds, k)), Some{v}, e)),
    Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of([Cf.core(k, v)])), Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Np.get.same(Nv.Sig, k, Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Nm.Trie.empty{})))

# The premise of Ps.fits has a number that no comparison may look into: so its type stands
# here as it stands there, in all places.

def small.fit.with(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def, small: {Nat.is_lt(Pl.Term.units(Pl.Def.term(d)), U32.to_nat(33554432)) == True{} : Bool}) -> R.True(Pl.Blocks.fit(Wp.Blocks(fd, s, sg, ns, d), Fs.Room.most())):
  Wp.fits(fd, s, sg, ns, d, small)

def plain.good.with(~limits: Cfg.Limits, +fd: Bool, +s: Nt.Side, +o: Maybe<&2, A.Own>, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +i: A.Own.is(~limits, o, ds), e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>},
  args: {Pl.Own.takes(s, Nm.Trie.get(Fc.Info, k, A.Known.infos(~limits, o, js, ds)), List.length(&2, Bool, Pl.Def.args(Cf.core(k, v)))) == True{} : Bool}) -> O.Object.good(~limits, Wp.Blocks(fd, s, Nv.Sigs.of(ds), A.Known.infos(~limits, o, js, ds), Cf.core(k, v)), Nt.Home.def{s, k}, ds):
  (Wp.names(fd, s, Nv.Sigs.of(ds), A.Known.infos(~limits, o, js, ds), Cf.core(k, v)),
    A.plain.blocks(~limits, Wp.Blocks(fd, s, Nv.Sigs.of(ds), A.Known.infos(~limits, o, js, ds), Cf.core(k, v)), Wp.Blocks(fd, s, Nv.Sigs.of(ds), A.Known.infos(~limits, o, js, ds), Cf.core(k, v)), ds, o, js, i,
      Wp.jumps(fd, s, Nv.Sigs.of(ds), A.Known.infos(~limits, o, js, ds), Cf.core(k, v), sig.own(ds, k, v, e), args), Nt.Home.def{s, k}, Wp.names(fd, s, Nv.Sigs.of(ds), A.Known.infos(~limits, o, js, ds), Cf.core(k, v)), Wp.frames(fd, s, Nv.Sigs.of(ds), A.Known.infos(~limits, o, js, ds), Cf.core(k, v))))

# The object of a side
# --------------------

# what the objects for the calls and for the value know
def Own.at(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Maybe<&2, A.Own>:
  Some{A.Own{Cd.Def.name(Cf.code(ds, k, v)), Info.at(~limits, ds, k, v)}}

# what the optimizer knows of the def as a loop, before it looks at its code
def Loop.at(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Dr.Loop:
  Dr.Loop.of(Nm.Trie.get(Fc.Info, Cd.Def.name(Cf.code(ds, k, v)), A.Known.infos(~limits, None{}, Names.at(k, v), ds)))

def Infos.at(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Dr.Infos:
  Dr.Infos{A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), Loop.at(~limits, ds, k, v)}

def own.at(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, g: Body.at(ds, k, v)) -> {D.Info.of(~limits, ds, Cd.Def.name(Cf.code(ds, k, v))) == Some{Info.at(~limits, ds, k, v)} : Maybe<&2, Fc.Info>}:
  %X.name.ok(ds, k, v) : {D.Info.of(~limits, ds, _) == Some{Info.at(~limits, ds, k, v)} : Maybe<&2, Fc.Info>}
  X.info.ok(~limits, ds, k, v, g)

def same.takes(+a: List<&2, Bool>, -b: List<&2, Bool>, e: {a == b : List<&2, Bool>}) -> R.True(Nat.is_eq(List.length(&2, Bool, a), List.length(&2, Bool, b))):
  %e : R.True(Nat.is_eq(List.length(&2, Bool, a), List.length(&2, Bool, _)))
  Nu.nat.same(List.length(&2, Bool, a))

def info.takes(i: Fc.Info, -n: Nat, h: R.True(Nat.is_eq(List.length(&2, Bool, Dr.Info.ds(i)), n))) -> R.True(Pl.Info.takes(Some{i}, n)):
  match i:
    case Fc.Info{_, _, _, _, _}:
      h

# the blocks for the value know the def itself
def own.takes(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +js: List<&2, List<&2, Word(8n)>>, g: Body.at(ds, k, v)) ->
  R.True(Pl.Info.takes(Nm.Trie.get(Fc.Info, k, A.Known.infos(~limits, Own.at(~limits, ds, k, v), js, ds)), List.length(&2, Bool, Pl.Def.args(Cf.core(k, v))))):
  %Equal.sym(List<&2, Word(8n)>, k, Cd.Def.name(Cf.code(ds, k, v)), X.name.ok(ds, k, v)) :
    R.True(Pl.Info.takes(Nm.Trie.get(Fc.Info, _, Nm.Trie.set(Fc.Info, Cd.Def.name(Cf.code(ds, k, v)), Some{Info.at(~limits, ds, k, v)}, Bd.Scope.infos(Bd.Scope.of(~limits, js, W.Defs.ifaces(~limits, ds))))), List.length(&2, Bool, Pl.Def.args(Cf.core(k, v)))))
  %Equal.sym(Maybe<&2, Fc.Info>, Nm.Trie.get(Fc.Info, Cd.Def.name(Cf.code(ds, k, v)), Nm.Trie.set(Fc.Info, Cd.Def.name(Cf.code(ds, k, v)), Some{Info.at(~limits, ds, k, v)}, Bd.Scope.infos(Bd.Scope.of(~limits, js, W.Defs.ifaces(~limits, ds))))), Some{Info.at(~limits, ds, k, v)},
      Np.get.same(Fc.Info, Cd.Def.name(Cf.code(ds, k, v)), Some{Info.at(~limits, ds, k, v)}, Bd.Scope.infos(Bd.Scope.of(~limits, js, W.Defs.ifaces(~limits, ds))))) : R.True(Pl.Info.takes(_, List.length(&2, Bool, Pl.Def.args(Cf.core(k, v)))))
  info.takes(Info.at(~limits, ds, k, v), List.length(&2, Bool, Pl.Def.args(Cf.core(k, v))), same.takes(Dr.Info.ds(Info.at(~limits, ds, k, v)), Pl.Def.args(Cf.core(k, v)), args.same(~limits, ds, k, v, g)))

# the blocks for the calls
def call.side(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +g: Body.at(ds, k, v)) ->
  O.Object.good(~limits, Bp.Opt.blocks(Dr.Call.opt(~limits, n, Infos.at(~limits, ds, k, v), Info.at(~limits, ds, k, v), Cf.code(ds, k, v))), Nt.Home.def{Nt.Side.call{}, k}, ds):
  %Equal.sym(List<&2, Word(8n)>, k, Cd.Def.name(Cf.code(ds, k, v)), X.name.ok(ds, k, v)) : O.Object.good(~limits, Bp.Opt.blocks(Dr.Call.opt(~limits, n, Infos.at(~limits, ds, k, v), Info.at(~limits, ds, k, v), Cf.code(ds, k, v))), Nt.Home.def{Nt.Side.call{}, _}, ds)
  O.call.good(~limits, n, Info.at(~limits, ds, k, v), Cf.code(ds, k, v), Names.at(k, v), ds, Loop.at(~limits, ds, k, v), own.at(~limits, ds, k, v, g),
    (%X.name.ok(ds, k, v) : O.Object.good(~limits, Fa.Def.call(A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), Dr.Info.ds(Info.at(~limits, ds, k, v)), Cf.code(ds, k, v)), Nt.Home.def{Nt.Side.call{}, _}, ds);
      (%Equal.sym(List<&2, Bool>, Dr.Info.ds(Info.at(~limits, ds, k, v)), Pl.Def.args(Cf.core(k, v)), args.same(~limits, ds, k, v, g)) : O.Object.good(~limits, Fa.Def.call(A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), _, Cf.code(ds, k, v)), Nt.Home.def{Nt.Side.call{}, k}, ds);
        (%Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : O.Object.good(~limits, Fa.Def.call(A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), Pl.Def.args(Cf.core(k, v)), _), Nt.Home.def{Nt.Side.call{}, k}, ds);
          plain.good.with(~limits, Bw.Book.found(ds), Nt.Side.call{}, Own.at(~limits, ds, k, v), Names.at(k, v), ds, k, v, own.at(~limits, ds, k, v, g), e, {==})))))

# those for the value
def value.side(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +g: Body.at(ds, k, v)) ->
  O.Object.good(~limits, Bp.Opt.blocks(Dr.Value.opt(~limits, n, Infos.at(~limits, ds, k, v), Info.at(~limits, ds, k, v), Cf.code(ds, k, v))), Nt.Home.def{Nt.Side.value{}, k}, ds):
  %Equal.sym(List<&2, Word(8n)>, k, Cd.Def.name(Cf.code(ds, k, v)), X.name.ok(ds, k, v)) : O.Object.good(~limits, Bp.Opt.blocks(Dr.Value.opt(~limits, n, Infos.at(~limits, ds, k, v), Info.at(~limits, ds, k, v), Cf.code(ds, k, v))), Nt.Home.def{Nt.Side.value{}, _}, ds)
  O.value.good(~limits, n, Info.at(~limits, ds, k, v), Cf.code(ds, k, v), Names.at(k, v), ds, Loop.at(~limits, ds, k, v), own.at(~limits, ds, k, v, g),
    (%X.name.ok(ds, k, v) : O.Object.good(~limits, Fa.Def.value(Dr.Info.ds(Info.at(~limits, ds, k, v)), Cf.code(ds, k, v)), Nt.Home.def{Nt.Side.value{}, _}, ds);
      (%Equal.sym(List<&2, Bool>, Dr.Info.ds(Info.at(~limits, ds, k, v)), Pl.Def.args(Cf.core(k, v)), args.same(~limits, ds, k, v, g)) : O.Object.good(~limits, Fa.Def.value(_, Cf.code(ds, k, v)), Nt.Home.def{Nt.Side.value{}, k}, ds);
        (%Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : O.Object.good(~limits, Fa.Def.value(Pl.Def.args(Cf.core(k, v)), _), Nt.Home.def{Nt.Side.value{}, k}, ds);
          plain.good.with(~limits, Bw.Book.found(ds), Nt.Side.value{}, Own.at(~limits, ds, k, v), Names.at(k, v), ds, k, v, own.at(~limits, ds, k, v, g), e, own.takes(~limits, ds, k, v, Names.at(k, v), g))))))

# all three
def side.good(~limits: Cfg.Limits, s: Nt.Side, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +g: Body.at(ds, k, v)) ->
  O.Object.good(~limits, Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, Cf.core(k, v)), Nt.Home.def{s, k}, ds):
  match s:
    case Nt.Side.call{}:
      call.side(~limits, n, ds, k, v, e, g)
    case Nt.Side.value{}:
      value.side(~limits, n, ds, k, v, e, g)
    case Nt.Side.tree{}:
      %Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) :
        O.Object.good(~limits, Fa.Def.tree(A.Known.infos(~limits, None{}, Names.at(k, v), ds), _), Nt.Home.def{Nt.Side.tree{}, k}, ds)
      plain.good.with(~limits, Bw.Book.found(ds), Nt.Side.tree{}, None{}, Names.at(k, v), ds, k, v, Unit{}, e, {==})

# Sizes
# -----

# Select can write the blocks of all three
def side.fit(~limits: Cfg.Limits, s: Nt.Side, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +g: Body.at(ds, k, v), small: {Nat.is_lt(Pl.Term.units(Pl.Def.term(Cf.core(k, v))), U32.to_nat(33554432)) == True{} : Bool}) -> O.Object.fit(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, Cf.core(k, v))):
  match s:
    case Nt.Side.call{}:
      O.call.fit(~limits, n, Infos.at(~limits, ds, k, v), Info.at(~limits, ds, k, v), Cf.code(ds, k, v),
        (%Equal.sym(List<&2, Bool>, Dr.Info.ds(Info.at(~limits, ds, k, v)), Pl.Def.args(Cf.core(k, v)), args.same(~limits, ds, k, v, g)) : O.Object.fit(Fa.Def.call(A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), _, Cf.code(ds, k, v)));
          (%Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : O.Object.fit(Fa.Def.call(A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), Pl.Def.args(Cf.core(k, v)), _));
            small.fit.with(Bw.Book.found(ds), Nt.Side.call{}, Nv.Sigs.of(ds), A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), Cf.core(k, v), small))))
    case Nt.Side.value{}:
      O.value.fit(~limits, n, Infos.at(~limits, ds, k, v), Info.at(~limits, ds, k, v), Cf.code(ds, k, v),
        (%Equal.sym(List<&2, Bool>, Dr.Info.ds(Info.at(~limits, ds, k, v)), Pl.Def.args(Cf.core(k, v)), args.same(~limits, ds, k, v, g)) : O.Object.fit(Fa.Def.value(_, Cf.code(ds, k, v)));
          (%Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : O.Object.fit(Fa.Def.value(Pl.Def.args(Cf.core(k, v)), _));
            small.fit.with(Bw.Book.found(ds), Nt.Side.value{}, Nv.Sigs.of(ds), A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), Cf.core(k, v), small))))
    case Nt.Side.tree{}:
      %Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) :
        O.Object.fit(Fa.Def.tree(A.Known.infos(~limits, None{}, Names.at(k, v), ds), _))
      small.fit.with(Bw.Book.found(ds), Nt.Side.tree{}, Nv.Sigs.of(ds), A.Known.infos(~limits, None{}, Names.at(k, v), ds), Cf.core(k, v), small)

# First blocks
# ------------

def flat.first(r: Fa.Flat, +f: Nt.Fn, +n: Nat, -then: List<&2, Fl.Block>) -> O.Takes(Fa.Flat.blocks(r, f, n, then), f, n):
  match r:
    case Fa.Flat{c, bs, _}:
      %Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, Same.fn.refl(f)) : R.True(Fs.Block.takes(Fl.Block.find.if(_, Fl.Block{f, Fl.Way.run{}, n, c}, u => Fl.Block.find(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{})), f)), n))
      Nu.nat.same(n)

# the plain block for the calls takes the arguments, and the one of a code to run nothing
def flat.call.with(fd: Bool, b: Bool, +n: Maybe<&2, Nat>, +v: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>) ->
  O.Takes(Fa.Def.call(ns, Fc.Def.args(b, v), Wp.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(b, n), sg, k, v))), Nt.Fn.call(k), List.length(&2, Bool, Fc.Def.args(b, v))):
  match fd b:
    case True{} True{}:
      %Equal.sym(Cd.Def, Nv.Def.code.of(Nv.Sig.of(True{}, n), sg, k, v), Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(sg, k, v)}, Sg.of.fun(n, sg, k, v)) :
        O.Takes(Fa.Def.call(ns, Fc.Def.args(True{}, v), Cd.Def.whole(_)), Nt.Fn.call(k), List.length(&2, Bool, Fc.Def.args(True{}, v)))
      +as = Fc.Def.args(True{}, v)
      +m = List.length(&2, Bool, as)
      O.entry.one(Nt.Fn.call(k), m, Fa.Args.code(k, as, Fa.Atoms.levels(m, 0n), m), m, {==})
    case False{} True{}:
      %Equal.sym(Cd.Def, Nv.Def.code.of(Nv.Sig.of(True{}, n), sg, k, v), Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(sg, k, v)}, Sg.of.fun(n, sg, k, v)) :
        O.Takes(Fa.Def.call(ns, Fc.Def.args(True{}, v), _), Nt.Fn.call(k), List.length(&2, Bool, Fc.Def.args(True{}, v)))
      +as = Fc.Def.args(True{}, v)
      +m = List.length(&2, Bool, as)
      O.entry.one(Nt.Fn.call(k), m, Fa.Args.code(k, as, Fa.Atoms.levels(m, 0n), m), m, {==})
    case True{} False{}:
      +c = Cd.Code.whole(Sg.rcode(sg, k, v))
      flat.first(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}]), 0n, Nil{}, 1n), Nt.Fn.call(k), 0n, Nil{})
    case False{} False{}:
      +c = Sg.rcode(sg, k, v)
      flat.first(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}]), 0n, Nil{}, 1n), Nt.Fn.call(k), 0n, Nil{})

def flat.tree.with(fd: Bool, b: Bool, +n: Maybe<&2, Nat>, +v: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, h: R.True(Pl.Sig.is_fun(Some{Nv.Sig.of(b, n)}))) ->
  O.Takes(Fa.Def.tree(ns, Wp.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(b, n), sg, k, v))), Nt.Fn.tree(k), 1n):
  match fd b:
    case True{} True{}:
      %Equal.sym(Cd.Def, Nv.Def.code.of(Nv.Sig.of(True{}, n), sg, k, v), Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(sg, k, v)}, Sg.of.fun(n, sg, k, v)) :
        O.Takes(Fa.Def.tree(ns, Cd.Def.whole(_)), Nt.Fn.tree(k), 1n)
      +c = Cd.Code.whole(Gh.dcode(sg, k, v))
      flat.first(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 4n), Nt.Fn.tree(k), 1n,
        [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}])
    case False{} True{}:
      %Equal.sym(Cd.Def, Nv.Def.code.of(Nv.Sig.of(True{}, n), sg, k, v), Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(sg, k, v)}, Sg.of.fun(n, sg, k, v)) :
        O.Takes(Fa.Def.tree(ns, _), Nt.Fn.tree(k), 1n)
      +c = Gh.dcode(sg, k, v)
      flat.first(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 4n), Nt.Fn.tree(k), 1n,
        [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}])
    case True{} False{}:
      K.ff(O.Takes(Fa.Def.tree(ns, Cd.Def.whole(Nv.Def.code.of(Nv.Sig.of(False{}, n), sg, k, v))), Nt.Fn.tree(k), 1n), h)
    case False{} False{}:
      K.ff(O.Takes(Fa.Def.tree(ns, Nv.Def.code.of(Nv.Sig.of(False{}, n), sg, k, v)), Nt.Fn.tree(k), 1n), h)

# the object for the calls of the def k takes the arguments that its calls give
def call.takes(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +g: Body.at(ds, k, v)) -> O.Takes(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), Nt.Side.call{}, Cf.core(k, v)), Nt.Fn.call(k), List.length(&2, Bool, Pl.Def.args(Cf.core(k, v)))):
  %args.same(~limits, ds, k, v, g) : O.Takes(Bp.Opt.blocks(Dr.Call.opt(~limits, n, Infos.at(~limits, ds, k, v), Info.at(~limits, ds, k, v), Cf.code(ds, k, v))), Nt.Fn.call(k), List.length(&2, Bool, _))
  %Equal.sym(List<&2, Word(8n)>, k, Cd.Def.name(Cf.code(ds, k, v)), X.name.ok(ds, k, v)) :
    O.Takes(Bp.Opt.blocks(Dr.Call.opt(~limits, n, Infos.at(~limits, ds, k, v), Info.at(~limits, ds, k, v), Cf.code(ds, k, v))), Nt.Fn.call(_), List.length(&2, Bool, Dr.Info.ds(Info.at(~limits, ds, k, v))))
  O.call.entry(~limits, n, Info.at(~limits, ds, k, v), Cf.code(ds, k, v), Infos.at(~limits, ds, k, v),
    (%X.name.ok(ds, k, v) : O.Takes(Fa.Def.call(A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), Dr.Info.ds(Info.at(~limits, ds, k, v)), Cf.code(ds, k, v)), Nt.Fn.call(_), List.length(&2, Bool, Dr.Info.ds(Info.at(~limits, ds, k, v))));
      (%Equal.sym(List<&2, Bool>, Dr.Info.ds(Info.at(~limits, ds, k, v)), Pl.Def.args(Cf.core(k, v)), args.same(~limits, ds, k, v, g)) : O.Takes(Fa.Def.call(A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), _, Cf.code(ds, k, v)), Nt.Fn.call(k), List.length(&2, Bool, _));
        (%Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) :
          O.Takes(Fa.Def.call(A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), Pl.Def.args(Cf.core(k, v)), _), Nt.Fn.call(k), List.length(&2, Bool, Pl.Def.args(Cf.core(k, v))));
          flat.call.with(Bw.Book.found(ds), Nv.Term.is_fun(v), Nv.Term.arity(v), v, Nv.Sigs.of(ds), A.Known.infos(~limits, Own.at(~limits, ds, k, v), Names.at(k, v), ds), k)))))

# the object for the code of the function k takes the list of the arguments
def tree.takes(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, f: A.Is_fun(ds, k)) -> O.Takes(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), Nt.Side.tree{}, Cf.core(k, v)), Nt.Fn.tree(k), 1n):
  %Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) :
    O.Takes(Fa.Def.tree(A.Known.infos(~limits, None{}, Names.at(k, v), ds), _), Nt.Fn.tree(k), 1n)
  flat.tree.with(Bw.Book.found(ds), Nv.Term.is_fun(v), Nv.Term.arity(v), v, Nv.Sigs.of(ds), A.Known.infos(~limits, None{}, Names.at(k, v), ds), k,
    (%Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Gh.bod(El.Book.get(ds, k))), Sg.sgm(Some{v}), Sg.sig.get(ds, k), Equal.cong(Maybe<Bk.Term>, Maybe<&2, Nv.Sig>, m => Sg.sgm(m), Gh.bod(El.Book.get(ds, k)), Some{v}, e)) : R.True(Pl.Sig.is_fun(_)); f))

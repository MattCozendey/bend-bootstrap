# Programs: what Build gives the optimizer is true (the law ctx.made)
# ===================================================================
#
# The scope of a def knows of each name nothing, or what D.Info.of says of it.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Prims/impl.bend as Pm
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Build/impl.bend as Bd
import ../../Build/proofs/scope_run.bend as Srn
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./run_spec.bend as S
import ./val_kit.bend as K
import ./call_defs.bend as Cf

# What a def is to the others
# ---------------------------

# the iface i says of a name what j says
def Told(i: Maybe<&2, Bd.Iface>, -j: Maybe<&2, Fc.Info>) -> Data:
  match i:
    case Some{Bd.Iface{i0, _}}:
      {j == Some{i0} : Maybe<&2, Fc.Info>}
    case None{}:
      {j == None{} : Maybe<&2, Fc.Info>}

def iface.told(i: Fc.Info, +d: Bk.Def) -> Told(Some{Bd.Iface.of(i, d)}, Some{i}):
  match i:
    case Fc.Info{_, _, Some{Fc.Body.rec{_, _}}, _, _}:
      {==}
    case Fc.Info{_, _, Some{Fc.Body{_, _}}, _, _}:
      {==}
    case Fc.Info{_, _, Some{Fc.Body.val{_}}, _, _}:
      {==}
    case Fc.Info{_, _, None{}, _, _}:
      {==}

# the defs of the list ls, a part of the book ds
def told.if(~limits: Cfg.Limits, b: Bool, +ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +v: Bk.Term, +f: Nm.Trie<Bd.Iface>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(n, k) == b : Bool},
  h: Told(Nm.Trie.get(Bd.Iface, k, f), D.Info.made(~limits, Nm.Trie.get(Bk.Def, k, t), ds))) ->
  Told(Nm.Trie.get(Bd.Iface, k, Nm.Trie.set(Bd.Iface, n, Some{Bd.Def.iface(~limits, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds), Cf.core(n, v))}, f)), D.Info.made(~limits, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, n, Some{Cf.core(n, v)}, t)), ds)):
  match b:
    case True{}:
      %Np.name.eq(n, k, e) : Told(Nm.Trie.get(Bd.Iface, _, Nm.Trie.set(Bd.Iface, n, Some{Bd.Def.iface(~limits, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds), Cf.core(n, v))}, f)), D.Info.made(~limits, Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, n, Some{Cf.core(n, v)}, t)), ds))
      %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, n, Nm.Trie.set(Bd.Iface, n, Some{Bd.Def.iface(~limits, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds), Cf.core(n, v))}, f)), Some{Bd.Def.iface(~limits, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds), Cf.core(n, v))},
          Np.get.same(Bd.Iface, n, Some{Bd.Def.iface(~limits, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds), Cf.core(n, v))}, f)) : Told(_, D.Info.made(~limits, Nm.Trie.get(Bk.Def, n, Nm.Trie.set(Bk.Def, n, Some{Cf.core(n, v)}, t)), ds))
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, n, Nm.Trie.set(Bk.Def, n, Some{Cf.core(n, v)}, t)), Some{Cf.core(n, v)}, Np.get.same(Bk.Def, n, Some{Cf.core(n, v)}, t)) : Told(Some{Bd.Def.iface(~limits, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds), Cf.core(n, v))}, D.Info.made(~limits, _, ds))
      iface.told(Cf.info(~limits, ds, n, v), Cf.core(n, v))
    case False{}:
      %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Nm.Trie.set(Bd.Iface, n, Some{Bd.Def.iface(~limits, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds), Cf.core(n, v))}, f)), Nm.Trie.get(Bd.Iface, k, f),
          Np.get.other(Bd.Iface, k, n, Some{Bd.Def.iface(~limits, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds), Cf.core(n, v))}, f, Np.name.sym(n, k, e))) : Told(_, D.Info.made(~limits, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, n, Some{Cf.core(n, v)}, t)), ds))
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, n, Some{Cf.core(n, v)}, t)), Nm.Trie.get(Bk.Def, k, t), Np.get.other(Bk.Def, k, n, Some{Cf.core(n, v)}, t, Np.name.sym(n, k, e))) : Told(Nm.Trie.get(Bd.Iface, k, f), D.Info.made(~limits, _, ds))
      h

def told.go(~limits: Cfg.Limits, ls: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Told(Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(~limits, ls, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds))), D.Info.made(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ls)), ds)):
  match ls:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      told.if(~limits, Sd.Name.is_eq(n, k), ds, n, v, Bd.Defs.ifaces(~limits, rest, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Defs.of(rest), k, {==}, told.go(~limits, rest, ds, k))

# the ifaces of a book say of each name what D.Info.of says
def told(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Told(Nm.Trie.get(Bd.Iface, k, S.Defs.ifaces(~limits, ds)), D.Info.of(~limits, ds, k)):
  told.go(~limits, ds, ds, k)

# Scopes
# ------

# what ns says of each name is true in the book ds
def True.of(~limits: Cfg.Limits, -ns: Nm.Trie<Fc.Info>, -ds: List<&2, Bk.Def>) -> Type:
  @+k: List<&2, Word(8n)> -> R.Info.part(Nm.Trie.get(Fc.Info, k, ns), D.Info.of(~limits, ds, k))

def set.if(~limits: Cfg.Limits, b: Bool, +j: List<&2, Word(8n)>, +i: Fc.Info, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, g: {D.Info.of(~limits, ds, j) == Some{i} : Maybe<&2, Fc.Info>}, h: True.of(~limits, ns, ds)) ->
  R.Info.part(Nm.Trie.get(Fc.Info, k, Nm.Trie.set(Fc.Info, j, Some{i}, ns)), D.Info.of(~limits, ds, k)):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : R.Info.part(Nm.Trie.get(Fc.Info, _, Nm.Trie.set(Fc.Info, j, Some{i}, ns)), D.Info.of(~limits, ds, _))
      %Equal.sym(Maybe<&2, Fc.Info>, Nm.Trie.get(Fc.Info, j, Nm.Trie.set(Fc.Info, j, Some{i}, ns)), Some{i}, Np.get.same(Fc.Info, j, Some{i}, ns)) : R.Info.part(_, D.Info.of(~limits, ds, j))
      g
    case False{}:
      %Equal.sym(Maybe<&2, Fc.Info>, Nm.Trie.get(Fc.Info, k, Nm.Trie.set(Fc.Info, j, Some{i}, ns)), Nm.Trie.get(Fc.Info, k, ns), Np.get.other(Fc.Info, k, j, Some{i}, ns, Np.name.sym(j, k, e))) : R.Info.part(_, D.Info.of(~limits, ds, k))
      h(k)

# one name more, of which i is true
def set.ok(~limits: Cfg.Limits, +j: List<&2, Word(8n)>, +i: Fc.Info, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bk.Def>, g: {D.Info.of(~limits, ds, j) == Some{i} : Maybe<&2, Fc.Info>}, h: True.of(~limits, ns, ds)) -> True.of(~limits, Nm.Trie.set(Fc.Info, j, Some{i}, ns), ds):
  +k => set.if(~limits, Sd.Name.is_eq(j, k), j, i, ns, ds, k, {==}, g, h)

def add.ok(~limits: Cfg.Limits, i: Maybe<&2, Bd.Iface>, +j: List<&2, Word(8n)>, r: Bd.Scope, +ds: List<&2, Bk.Def>, g: Told(i, D.Info.of(~limits, ds, j)), h: True.of(~limits, Bd.Scope.infos(r), ds)) -> True.of(~limits, Bd.Scope.infos(Bd.Scope.add(j, i, r)), ds):
  match i r:
    case Some{Bd.Iface{+i0, _}} Bd.Scope{+ns, _, _}:
      set.ok(~limits, j, i0, ns, ds, g, h)
    case None{} Bd.Scope{+ns, _, _}:
      h

def look.ok(~limits: Cfg.Limits, b: Bool, +j: List<&2, Word(8n)>, +r: Bd.Scope, +ds: List<&2, Bk.Def>, h: True.of(~limits, Bd.Scope.infos(r), ds)) -> True.of(~limits, Bd.Scope.infos(Bd.Scope.look(b, j, S.Defs.ifaces(~limits, ds), r)), ds):
  match b:
    case True{}:
      h
    case False{}:
      add.ok(~limits, Nm.Trie.get(Bd.Iface, j, S.Defs.ifaces(~limits, ds)), j, r, ds, told(~limits, ds, j), h)

def go.ok(~limits: Cfg.Limits, n: Nat, js: List<&2, List<&2, Word(8n)>>, +r: Bd.Scope, +ds: List<&2, Bk.Def>, h: True.of(~limits, Bd.Scope.infos(r), ds)) -> True.of(~limits, Bd.Scope.infos(Bd.Scope.go(n, js, S.Defs.ifaces(~limits, ds), r)), ds):
  match n js r:
    case 0n _ r0:
      h
    case 1n+p Con{+j, +rest} +r0:
      go.ok(~limits, p, rest, Bd.Scope.look(Bd.Scope.has(r0, j), j, S.Defs.ifaces(~limits, ds), r0), ds, look.ok(~limits, Bd.Scope.has(r0, j), j, r0, ds, h))
    case 1n+p Nil{} Bd.Scope{+ns, +ks, Nil{}}:
      h
    case 1n+p Nil{} Bd.Scope{+ns, +ks, Con{+l, +ls}}:
      go.ok(~limits, p, Bd.Names.queue(Con{l, ls}, Nil{}), Bd.Scope{ns, ks, Nil{}}, ds, h)

# what a scope says is true
def scope.ok(~limits: Cfg.Limits, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> True.of(~limits, Bd.Scope.infos(Bd.Scope.of(~limits, js, S.Defs.ifaces(~limits, ds))), ds):
  %Equal.sym(Bd.Scope, Bd.Scope.of(~limits, js, S.Defs.ifaces(~limits, ds)), Srn.Of(~limits, js, S.Defs.ifaces(~limits, ds)), Srn.of.is(~limits, js, S.Defs.ifaces(~limits, ds))) : True.of(~limits, Bd.Scope.infos(_), ds)
  go.ok(~limits, Nat.add(List.length(&2, List<&2, Word(8n)>, js), Cfg.limit(~Bd.Scope.room(limits))), js, Bd.Scope.empty(), ds, +k => Unit{})

# The law
# -------

def info.at(i: Maybe<&2, Bd.Iface>, -j: Maybe<&2, Fc.Info>, -x: Fc.Info, t: Told(i, j), g: {j == Some{x} : Maybe<&2, Fc.Info>}) -> {j == Some{Bd.Iface.info(i)} : Maybe<&2, Fc.Info>}:
  match i:
    case Some{Bd.Iface{_, _}}:
      t
    case None{}:
      K.none.some(Fc.Info, {j == Some{Fc.Info{Nil{}, 0n, None{}, None{}, False{}}} : Maybe<&2, Fc.Info>}, x, Equal.trans(Maybe<&2, Fc.Info>, None{}, j, Some{x}, Equal.sym(Maybe<&2, Fc.Info>, j, None{}, t), g))

# the def k of the body v is the one that K finds
def own.ok(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> {Cd.Def.find(Bw.Book.made(ds), k) == Some{Cf.code(ds, k, v)} : Maybe<&2, Cd.Def>}:
  +fd = Bw.Book.found(ds)
  +sg = Nv.Sigs.of(ds)
  Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Bw.Maybe.with(fd, Sg.dfm(Some{v}, sg, k)), Some{Cf.code(ds, k, v)},
    (%e : {Cd.Def.find(Bw.Book.made(ds), k) == Bw.Maybe.with(fd, Sg.dfm(_, sg, k)) : Maybe<&2, Cd.Def>}; Cf.find.dfm(ds, k)),
    Equal.cong(Cd.Def, Maybe<&2, Cd.Def>, z => Some{z}, Bw.Def.with(fd, Nv.Def.code(sg, Cf.core(k, v))), Cf.code(ds, k, v), Equal.sym(Cd.Def, Cf.code(ds, k, v), Bw.Def.with(fd, Nv.Def.code(sg, Cf.core(k, v))), Bw.code.with(fd, sg, Cf.core(k, v)))))

# Build knows of it what D.Info.of says
def info.ok(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{Cf.core(k, v)} : Maybe<&2, Bk.Def>}) -> {D.Info.of(~limits, ds, k) == Some{S.Def.info(~limits, ds, Cf.core(k, v))} : Maybe<&2, Fc.Info>}:
  info.at(Nm.Trie.get(Bd.Iface, k, S.Defs.ifaces(~limits, ds)), D.Info.of(~limits, ds, k), Cf.info(~limits, ds, k, v), told(~limits, ds, k), Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, Fc.Info>, m => D.Info.made(~limits, m, ds), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, g))

def name.ok(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> {k == Cd.Def.name(Cf.code(ds, k, v)) : List<&2, Word(8n)>}:
  Equal.trans(List<&2, Word(8n)>, k, Cd.Def.name(Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), Cd.Def.name(Cf.code(ds, k, v)), Sg.name.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v),
    Equal.sym(List<&2, Word(8n)>, Cd.Def.name(Cf.code(ds, k, v)), Cd.Def.name(Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), Bw.name.code(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))))

def core.ok(~limits: Cfg.Limits, +E: D.Env, +l: Dr.Loop, +s: Nt.Side, +k: List<&2, Word(8n)>, +v: Bk.Term, +e: {Gh.bod(El.Book.get(D.Env.book(E), k)) == Some{v} : Maybe<Bk.Term>}, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(D.Env.book(E))) == Some{Cf.core(k, v)} : Maybe<&2, Bk.Def>}) ->
  R.Ctx.fits(~limits, Dr.Ctx.with(S.Def.ctx(~limits, D.Env.book(E), s, Cf.core(k, v)), l), E):
  ((%name.ok(D.Env.book(E), k, v) : {Cd.Def.find(D.Env.defs(E), _) == Some{Cf.code(D.Env.book(E), k, v)} : Maybe<&2, Cd.Def>}; own.ok(D.Env.book(E), k, v, e)),
    set.ok(~limits, Cd.Def.name(Cf.code(D.Env.book(E), k, v)), S.Def.info(~limits, D.Env.book(E), Cf.core(k, v)), Bd.Scope.infos(Bd.Scope.of(~limits, Bd.Def.names(Cf.core(k, v)), S.Defs.ifaces(~limits, D.Env.book(E)))), D.Env.book(E),
      (%name.ok(D.Env.book(E), k, v) : {D.Info.of(~limits, D.Env.book(E), _) == Some{S.Def.info(~limits, D.Env.book(E), Cf.core(k, v))} : Maybe<&2, Fc.Info>}; info.ok(~limits, D.Env.book(E), k, v, g)), scope.ok(~limits, Bd.Def.names(Cf.core(k, v)), D.Env.book(E))))

def def.ok(~limits: Cfg.Limits, m: Maybe<Bk.Term>, +E: D.Env, +l: Dr.Loop, +s: Nt.Side, +k: List<&2, Word(8n)>, -d: Bk.Def, +e: {Gh.bod(El.Book.get(D.Env.book(E), k)) == m : Maybe<Bk.Term>}, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(D.Env.book(E))) == Cf.core.of(m, k) : Maybe<&2, Bk.Def>},
  h: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(D.Env.book(E))) == Some{d} : Maybe<&2, Bk.Def>}) -> R.Ctx.fits(~limits, Dr.Ctx.with(S.Def.ctx(~limits, D.Env.book(E), s, d), l), E):
  match m:
    case Some{+v}:
      %K.some.inj(Bk.Def, Cf.core(k, v), d, Equal.trans(Maybe<&2, Bk.Def>, Some{Cf.core(k, v)}, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(D.Env.book(E))), Some{d}, Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(D.Env.book(E))), Some{Cf.core(k, v)}, g), h)) :
        R.Ctx.fits(~limits, Dr.Ctx.with(S.Def.ctx(~limits, D.Env.book(E), s, _), l), E)
      core.ok(~limits, E, l, s, k, v, e, g)
    case None{}:
      K.none.some(Bk.Def, R.Ctx.fits(~limits, Dr.Ctx.with(S.Def.ctx(~limits, D.Env.book(E), s, d), l), E), d, Equal.trans(Maybe<&2, Bk.Def>, None{}, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(D.Env.book(E))), Some{d}, Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(D.Env.book(E))), None{}, g), h))

def S.ctx.made(limits, cx, E, h):
  match h:
    case (+k, (d, (+s, (+l, (at, e))))):
      %Equal.sym(Dr.Ctx, cx, Dr.Ctx.with(S.Def.ctx(~limits, D.Env.book(E), s, d), l), e) : R.Ctx.fits(~limits, _, E)
      def.ok(~limits, Gh.bod(El.Book.get(D.Env.book(E), k)), E, l, s, k, d, {==}, Cf.get(D.Env.book(E), k), at)

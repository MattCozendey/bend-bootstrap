# Drive: the templates of each home in the whole program
# ======================================================
#
# The list of Book.env has the calls of the defs first, then the start, then the homes one
# after the other. Their names differ, so what a home says of its blocks, the program says.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Native/proofs/same.bend as Same
import ../../Flat/proofs/specs.bend as Ps
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_lists.bend as Li
import ./run_sides.bend as Sx
import ./run_ctx.bend as Cx
import ./run_plain.bend as Px
import ./made_names.bend as Mn
import ../../Flow/spec.bend as Fs

# One side of a def
# -----------------

# the names of the list ss of the home h are different, and from lo on
def Fine(-ss: List<&2, D.Spec>, -h: Nt.Home, -lo: Nat) -> Data:
  R.P2(Li.Apart(ss), Li.Named(ss, h, lo))

def fine.up(+ss: List<&2, D.Spec>, +h: Nt.Home, +m: Nat, u: Li.Up(ss, h, m)) -> Fine(ss, h, m):
  +v = {u : Li.Up(ss, h, m)}
  (Li.up.apart(ss, h, m, v), Li.up.named(ss, h, m, m, T.le.refl(m), v))

# numbers from lo on are from a smaller one on too
def named.less(ss: List<&2, D.Spec>, -h: Nt.Home, +lo: Nat, +lo2: Nat, +l: T.Le(lo2, lo), n: Li.Named(ss, h, lo)) -> Li.Named(ss, h, lo2):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{f, _, _, _}, rest}:
      ((+u, (e, a)), r) = n
      ((u, (e, T.le.trans(lo2, lo, u, l, a))), named.less(rest, h, lo, lo2, l, r))

def kept.fine(fit: Bool, +w: Dr.World, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +lo: Nat, +lo2: Nat, l: T.Le(lo2, lo), -plain: Unit -> List<&2, D.Spec>, u: R.True(S.Todos.go_down(S.World.todos(w), Dr.World.count(w), lo)), p: Fine(plain(Unit{}), o, lo2)) ->
  Fine(B.Blocks.specs.if(fit, w, Dr.Ctx{o, d, ns}, plain), o, lo2):
  match fit:
    case True{}:
      +v = {u : R.True(S.Todos.go_down(S.World.todos(w), Dr.World.count(w), lo))}
      +ss = B.Todos.specs(S.World.todos(w), Dr.Ctx{o, d, ns})
      (Li.falls.apart(ss, o, Dr.World.count(w), Sx.todos.falls(S.World.todos(w), o, d, ns, Dr.World.count(w), lo, v)),
        named.less(ss, o, lo, lo2, l, Sx.todos.named(S.World.todos(w), o, d, ns, Dr.World.count(w), lo, v)))
    case False{}:
      p

# the templates of the optimizer, or the plain ones where it gives up
def blocks.fine(~limits: Cfg.Limits, r: Dr.Blocks, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +lo: Nat, +lo2: Nat, l: T.Le(lo2, lo), -plain: Unit -> List<&2, D.Spec>, k: Sx.Kept(~limits, r, o, d, Dr.Infos.defs(ns), lo), p: Fine(plain(Unit{}), o, lo2)) -> Fine(B.Blocks.specs(r, Dr.Ctx{o, d, ns}, plain), o, lo2):
  match r:
    case Dr.Blocks{Some{+bs}, +w, _}:
      (u, _) = k
      kept.fine(Dr.Blocks.fit(bs), w, o, d, ns, lo, lo2, l, plain, u, p)
    case Dr.Blocks{None{}, _, _}:
      p

# what the optimizer knows of the def itself
def own.info(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Dr.Ctx.info(S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Cd.Def.name(S.Def.code(ds, d))) == Some{S.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}:
  Np.get.same(Fc.Info, Cd.Def.name(S.Def.code(ds, d)), Some{S.Def.info(~limits, ds, d)}, B.Def.scope(~limits, ds, d))

def Def.home(s: Nt.Side, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> Nt.Home:
  Nt.Home.def{s, Cd.Def.name(S.Def.code(ds, d))}

def plain.fine(+s: Nt.Side, -ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> Fine(Ps.Side.specs(s, ns, as, S.Def.code(ds, d)), Def.home(s, ds, d), Px.Side.first(s)):
  fine.up(Ps.Side.specs(s, ns, as, S.Def.code(ds, d)), Def.home(s, ds, d), Px.Side.first(s), Px.side.up(s, ns, as, S.Def.code(ds, d)))

def home.is(+s: Nt.Side, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Def.home(s, ds, d) == Nt.Home.def{s, Cd.Def.name(S.Def.code(ds, d))} : Nt.Home}:
  {==}

def first.call() -> {1n == Px.Side.first(Nt.Side.call{}) : Nat}:
  {==}

def first.value() -> {0n == Px.Side.first(Nt.Side.value{}) : Nat}:
  {==}

def def.fine(~limits: Cfg.Limits, s: Nt.Side, n: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> Fine(B.Def.specs(~limits, s, n, ds, d), Def.home(s, ds, d), Px.Side.first(s)):
  match s n:
    case Nt.Side.call{} 0n:
      plain.fine(Nt.Side.call{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), ds, d)
    case Nt.Side.call{} 1n+(+p):
      +c = S.Def.code(ds, d)
      +z = Fc.Def.size(c)
      +i = S.Def.info(~limits, ds, d)
      +ns = B.Def.own(~limits, ds, d)
      %Equal.sym(List<&2, D.Spec>, B.Def.specs(~limits, Nt.Side.call{}, 1n+p, ds, d), B.Blocks.specs(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), Cx.call.open(~limits, p, ds, d)) : Fine(_, Def.home(Nt.Side.call{}, ds, d), Px.Side.first(Nt.Side.call{}))
      %Equal.sym(Nt.Home, Def.home(Nt.Side.call{}, ds, d), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, home.is(Nt.Side.call{}, ds, d)) : Fine(B.Blocks.specs(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), _, Px.Side.first(Nt.Side.call{}))
      %first.call() : Fine(B.Blocks.specs(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, u => Ps.Side.specs(Nt.Side.call{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, _)
      blocks.fine(~limits, Dr.Def.calls(~limits, c, i, S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(~limits, z)), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, c, B.Def.infos(~limits, ds, d), 1n, 1n, {==}, u => Ps.Side.specs(Nt.Side.call{}, ns, Dr.Info.ds(i), c),
        (%Cx.own.is(~limits, ds, d) : Sx.Kept(~limits, Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.call{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), _, 1n); Cx.call.kept(~limits, p, ds, d)), (%home.is(Nt.Side.call{}, ds, d) : Fine(Ps.Side.specs(Nt.Side.call{}, ns, Dr.Info.ds(i), c), _, 1n); (%Equal.sym(Nat, Px.Side.first(Nt.Side.call{}), 1n, first.call()) : Fine(Ps.Side.specs(Nt.Side.call{}, ns, Dr.Info.ds(i), c), Def.home(Nt.Side.call{}, ds, d), _); plain.fine(Nt.Side.call{}, ns, Dr.Info.ds(i), ds, d))))
    case Nt.Side.value{} 0n:
      plain.fine(Nt.Side.value{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), ds, d)
    case Nt.Side.value{} 1n+(+p):
      +c = S.Def.code(ds, d)
      +z = Fc.Def.size(c)
      +i = S.Def.info(~limits, ds, d)
      +ns = B.Def.own(~limits, ds, d)
      +lo = List.length(&2, Bool, Dr.Info.ds(i))
      %Equal.sym(List<&2, D.Spec>, B.Def.specs(~limits, Nt.Side.value{}, 1n+p, ds, d), B.Blocks.specs(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), Cx.value.open(~limits, p, ds, d)) : Fine(_, Def.home(Nt.Side.value{}, ds, d), Px.Side.first(Nt.Side.value{}))
      %Equal.sym(Nt.Home, Def.home(Nt.Side.value{}, ds, d), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, home.is(Nt.Side.value{}, ds, d)) : Fine(B.Blocks.specs(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), _, Px.Side.first(Nt.Side.value{}))
      %first.value() : Fine(B.Blocks.specs(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), B.Def.infos(~limits, ds, d)}, u => Ps.Side.specs(Nt.Side.value{}, B.Def.own(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, _)
      blocks.fine(~limits, Dr.Def.values(~limits, c, i, S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(~limits, z)), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, c, B.Def.infos(~limits, ds, d), lo, 0n, T.le.zero(lo), u => Ps.Side.specs(Nt.Side.value{}, ns, Dr.Info.ds(i), c),
        (%Cx.own.is(~limits, ds, d) : Sx.Kept(~limits, Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, S.Def.code(ds, d), _, List.length(&2, Bool, Dr.Info.ds(i))); Cx.value.kept(~limits, p, ds, d, own.info(~limits, ds, d))), (%home.is(Nt.Side.value{}, ds, d) : Fine(Ps.Side.specs(Nt.Side.value{}, ns, Dr.Info.ds(i), c), _, 0n); (%Equal.sym(Nat, Px.Side.first(Nt.Side.value{}), 0n, first.value()) : Fine(Ps.Side.specs(Nt.Side.value{}, ns, Dr.Info.ds(i), c), Def.home(Nt.Side.value{}, ds, d), _); plain.fine(Nt.Side.value{}, ns, Dr.Info.ds(i), ds, d))))
    case Nt.Side.tree{} 0n:
      plain.fine(Nt.Side.tree{}, B.Def.scope(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), ds, d)
    case Nt.Side.tree{} 1n+_:
      plain.fine(Nt.Side.tree{}, B.Def.scope(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), ds, d)

# The home of a def
# -----------------

def Home.first(h: Nt.Home) -> Nat:
  match h:
    case Nt.Home.def{s, _}:
      Px.Side.first(s)
    case Nt.Home.rt{}:
      0n

def home.known(~limits: Cfg.Limits, +s: Nt.Side, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def, h: Mn.Known(~limits, ds, k, d)) -> Fine(B.Def.specs(~limits, s, n, ds, d), Nt.Home.def{s, k}, Px.Side.first(s)):
  (e, _) = h
  %Equal.sym(List<&2, Word(8n)>, k, Cd.Def.name(S.Def.code(ds, d)), e) : Fine(B.Def.specs(~limits, s, n, ds, d), Nt.Home.def{s, _}, Px.Side.first(s))
  def.fine(~limits, s, n, ds, d)

# m: the def that the book has under the name k
def home.of(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, Bk.Def>, e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}) -> Fine(B.Home.specs.of(~limits, m, s, n, ds), Nt.Home.def{s, k}, Px.Side.first(s)):
  match m:
    case Some{+d}:
      home.known(~limits, s, k, n, ds, d, Mn.known(~limits, ds, k, d, e))
    case None{}:
      (Unit{}, Unit{})

def home.fine(~limits: Cfg.Limits, h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> Fine(B.Home.specs(~limits, h, n, ds), h, Home.first(h)):
  match h:
    case Nt.Home.def{+s, +k}:
      home.of(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, n, ds, {==})
    case Nt.Home.rt{}:
      (Unit{}, Unit{})

# All homes
# ---------

def fine.apart(-ss: List<&2, D.Spec>, -h: Nt.Home, -lo: Nat, f: Fine(ss, h, lo)) -> Li.Apart(ss):
  (a, _) = f
  a

def fine.named(-ss: List<&2, D.Spec>, -h: Nt.Home, -lo: Nat, f: Fine(ss, h, lo)) -> Li.Named(ss, h, lo):
  (_, a) = f
  a

def homes.if(~limits: Cfg.Limits, b: Bool, +g: Nt.Home, +rest: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +e: {Nt.Home.is_eq(g, h) == b : Bool}, o: R.True(Bool.or(b, Bp.Homes.has(rest, h))), ih: @o: R.True(Bp.Homes.has(rest, h)) -> Li.All(B.Home.specs(~limits, h, n, ds), B.Homes.specs(~limits, rest, n, ds))) ->
  Li.All(B.Home.specs(~limits, h, n, ds), List.append(&2, D.Spec, B.Home.specs(~limits, g, n, ds), B.Homes.specs(~limits, rest, n, ds))):
  match b:
    case True{}:
      %Same.home.eq(g, h, e) : Li.All(B.Home.specs(~limits, _, n, ds), List.append(&2, D.Spec, B.Home.specs(~limits, g, n, ds), B.Homes.specs(~limits, rest, n, ds)))
      Li.all.front(B.Home.specs(~limits, g, n, ds), B.Homes.specs(~limits, rest, n, ds), fine.apart(B.Home.specs(~limits, g, n, ds), g, Home.first(g), home.fine(~limits, g, n, ds)))
    case False{}:
      Li.all.after(B.Home.specs(~limits, g, n, ds), B.Home.specs(~limits, h, n, ds), B.Homes.specs(~limits, rest, n, ds),
        Li.others.home(B.Home.specs(~limits, g, n, ds), B.Home.specs(~limits, h, n, ds), g, Home.first(g), h, Home.first(h), e, fine.named(B.Home.specs(~limits, g, n, ds), g, Home.first(g), home.fine(~limits, g, n, ds)), fine.named(B.Home.specs(~limits, h, n, ds), h, Home.first(h), home.fine(~limits, h, n, ds))), ih(o))

# the list of a home of hs is in that of all of them
def homes.all(~limits: Cfg.Limits, hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, o: R.True(Bp.Homes.has(hs, h))) -> Li.All(B.Home.specs(~limits, h, n, ds), B.Homes.specs(~limits, hs, n, ds)):
  match hs:
    case Nil{}:
      K.ff(Li.All(B.Home.specs(~limits, h, n, ds), Nil{}), o)
    case Con{+g, +rest}:
      homes.if(~limits, Nt.Home.is_eq(g, h), g, rest, n, ds, h, {==}, o, z => homes.all(~limits, rest, n, ds, h, z))

# The calls of the defs come first
# --------------------------------

# the block 0 of the calls is not in the list of a home
def zero.side(s: Nt.Side, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, u: Nat, l: T.Le(Px.Side.first(s), u)) -> {Nt.Fn.is_eq(Nt.Fn.call(j), Nt.Home.fn(Nt.Home.def{s, k}, u)) == False{} : Bool}:
  match s u:
    case Nt.Side.call{} 0n:
      K.ff({Nt.Fn.is_eq(Nt.Fn.call(j), Nt.Home.fn(Nt.Home.def{Nt.Side.call{}, k}, 0n)) == False{} : Bool}, l)
    case Nt.Side.call{} 1n+_:
      Bo.and.f.r(Sd.Name.is_eq(j, k), False{}, {==})
    case Nt.Side.value{} _:
      {==}
    case Nt.Side.tree{} _:
      {==}

def zero.fresh(ss: List<&2, D.Spec>, +j: List<&2, Word(8n)>, +s: Nt.Side, +k: List<&2, Word(8n)>, n: Li.Named(ss, Nt.Home.def{s, k}, Px.Side.first(s))) -> Li.Fresh(Nt.Fn.call(j), ss):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+f, _, _, _}, rest}:
      ((+u, (e, l)), r) = n
      ((%Equal.sym(Nt.Fn, f, Nt.Home.fn(Nt.Home.def{s, k}, u), e) : {Nt.Fn.is_eq(Nt.Fn.call(j), _) == False{} : Bool}; zero.side(s, j, k, u, l)), zero.fresh(rest, j, s, k, r))

def entries.others(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +ss: List<&2, D.Spec>, +s: Nt.Side, +k: List<&2, Word(8n)>, +n: Li.Named(ss, Nt.Home.def{s, k}, Px.Side.first(s))) -> Li.Others(B.Entries.specs(kd, ds), ss):
  match kd:
    case Nil{}:
      Unit{}
    case Con{+d, rest}:
      (zero.fresh(ss, Cd.Def.name(d), s, k, n), entries.others(rest, ds, ss, s, k, n))

# nor in that of the start
def start.others(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +ss: List<&2, D.Spec>, +n: Li.Named(ss, Nt.Home.rt{}, Fs.Prog.start())) -> Li.Others(B.Entries.specs(kd, ds), ss):
  match kd:
    case Nil{}:
      Unit{}
    case Con{+d, rest}:
      (Li.fresh.other(ss, Nt.Home.def{Nt.Side.call{}, Cd.Def.name(d)}, 0n, Nt.Home.rt{}, Fs.Prog.start(), {==}, n), start.others(rest, ds, ss, n))

# The whole list
# --------------

def start.fine(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>) -> Fine(B.Start.specs(~limits, ds), Nt.Home.rt{}, Fs.Prog.start()):
  fine.up(B.Start.specs(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), Px.start.up(Fs.Prog.start(), Bd.Scope.infos(Bd.Scope.of(~limits, [Pg.Program.name.main()], S.Defs.ifaces(~limits, ds))), Nv.Book.start(Nv.Sigs.of(ds), Pg.Program.name.main())))

# the templates of the program
def Tpls(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> List<&2, D.Spec>:
  List.append(&2, D.Spec, B.Entries.specs(Bw.Book.made(ds), ds), List.append(&2, D.Spec, B.Start.specs(~limits, ds), B.Homes.specs(~limits, hs, n, ds)))

# what each home of the program says of its blocks, the program says
def home.all(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, o: R.True(Bp.Homes.has(hs, Nt.Home.def{s, k}))) -> Li.All(B.Home.specs(~limits, Nt.Home.def{s, k}, n, ds), Tpls(~limits, n, ds, hs)):
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +ss = B.Home.specs(~limits, h, n, ds)
  +nm = {fine.named(ss, h, Px.Side.first(s), home.fine(~limits, h, n, ds)) : Li.Named(ss, h, Px.Side.first(s))}
  Li.all.after(B.Entries.specs(Bw.Book.made(ds), ds), ss, List.append(&2, D.Spec, B.Start.specs(~limits, ds), B.Homes.specs(~limits, hs, n, ds)), entries.others(Bw.Book.made(ds), ds, ss, s, k, nm),
    Li.all.after(B.Start.specs(~limits, ds), ss, B.Homes.specs(~limits, hs, n, ds), Li.others.home(B.Start.specs(~limits, ds), ss, Nt.Home.rt{}, Fs.Prog.start(), h, Px.Side.first(s), {==}, fine.named(B.Start.specs(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), start.fine(~limits, ds)), nm),
      homes.all(~limits, hs, n, ds, h, o)))

# and what the start says
def start.all(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Li.All(B.Start.specs(~limits, ds), Tpls(~limits, n, ds, hs)):
  Li.all.after(B.Entries.specs(Bw.Book.made(ds), ds), B.Start.specs(~limits, ds), List.append(&2, D.Spec, B.Start.specs(~limits, ds), B.Homes.specs(~limits, hs, n, ds)), start.others(Bw.Book.made(ds), ds, B.Start.specs(~limits, ds), fine.named(B.Start.specs(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), start.fine(~limits, ds))),
    Li.all.front(B.Start.specs(~limits, ds), B.Homes.specs(~limits, hs, n, ds), fine.apart(B.Start.specs(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), start.fine(~limits, ds))))

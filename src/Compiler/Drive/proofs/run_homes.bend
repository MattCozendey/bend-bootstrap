# Drive: the templates of each home in the whole program
# ======================================================
#
# The list of Book.env has the calls of the defs first, then the start, then the homes one
# after the other. Their names differ, so what a home says of its blocks, the program says.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flat/proofs/specs.bend as Ps
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./tab_nat.bend as T
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_lists.bend as Li
import ./run_sides.bend as Sx
import ./run_ctx.bend as Cx
import ./run_plain.bend as Px
import ./made_names.bend as Mn
import ./prog_find.bend as P
import ../../Flow/spec.bend as Fs
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te
import ../../Flat/proofs/terms.bend as Te2

# One side of a def
# -----------------

# the names of the list ss of the home h are different, and from lo on

def Fine(-ss: List<&2, D.Spec>, -h: Nt.Home, -lo: Nat) -> Data:
  K1.P2(Li.Apart(ss), Li.Named(ss, h, lo))

def fine.up(+ss: List<&2, D.Spec>, +h: Nt.Home, +m: Nat, u: Li.Up(ss, h, m)) -> Fine(ss, h, m):
  +v = {u : Li.Up(ss, h, m)}
  (Li.up.apart(ss, h, m, v), Li.up.named(ss, h, m, m, K1.le.refl(m), v))

# numbers from lo on are from a smaller one on too
def named.less(ss: List<&2, D.Spec>, -h: Nt.Home, +lo: Nat, +lo2: Nat, +l: T.Le(lo2, lo), n: Li.Named(ss, h, lo)) -> Li.Named(ss, h, lo2):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{_, _, _, _}, rest}:
      ((+u, (e, a)), r) = n
      ((u, (e, K1.le.trans(lo2, lo, u, l, a))), named.less(rest, h, lo, lo2, l, r))

# the templates of the optimizer, or the plain ones where it gives up
def blocks.fine(r: Dr.Blocks, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +lo: Nat, +lo2: Nat, l: T.Le(lo2, lo), -plain: Unit -> List<&2, D.Spec>, k: Sx.Kept(r, o, d, Dr.Infos.defs(ns), lo), p: Fine(plain(Unit{}), o, lo2)) -> Fine(B.Blocks.specs(r, Dr.Ctx{o, d, ns}, plain), o, lo2):
  match r:
    case Dr.Blocks{Some{+bs}, +w, _}:
      (u, _) = k
      By.bool(Dr.Blocks.fit(bs), fit => Fine(B.Blocks.specs.if(fit, w, Dr.Ctx{o, d, ns}, plain), o, lo2), (+v = {u : S.Yes.go_down(w, lo)}; +ss = B.Todos.specs(S.World.todos(w), Dr.Ctx{o, d, ns}); (Li.falls.apart(ss, o, Dr.World.count(w), Sx.todos.falls(S.World.todos(w), o, d, ns, Dr.World.count(w), lo, v)), named.less(ss, o, lo, lo2, l, Sx.todos.named(S.World.todos(w), o, d, ns, Dr.World.count(w), lo, v)))), p)
    case Dr.Blocks{None{}, _, _}:
      p

# what the optimizer knows of the def itself
def own.info(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Dr.Ctx.info(S.ctx.value(ds, d), S.name.code(ds, d)) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}:
  Np.get.same(Fc.Info, S.name.code(ds, d), Some{S.Def.info(ds, d)}, B.Def.scope(ds, d))

def Def.home(s: Nt.Side, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> Nt.Home:
  Nt.Home.def{s, S.name.code(ds, d)}

def plain.fine(+s: Nt.Side, -ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> Fine(Ps.Side.specs(s, ns, as, S.Def.code(ds, d)), Def.home(s, ds, d), Px.Side.first(s)):
  fine.up(Ps.Side.specs(s, ns, as, S.Def.code(ds, d)), Def.home(s, ds, d), Px.Side.first(s), Px.side.up(s, ns, as, S.Def.code(ds, d)))

def home.is(+s: Nt.Side, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> {Def.home(s, ds, d) == Nt.Home.def{s, S.name.code(ds, d)} : Nt.Home}:
  {==}

def first.call() -> {1n == Px.Side.first(Nt.Side.call{}) : Nat}:
  {==}

def first.value() -> {0n == Px.Side.first(Nt.Side.value{}) : Nat}:
  {==}

def def.fine(s: Nt.Side, n: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> Fine(B.Def.specs(s, n, ds, d), Def.home(s, ds, d), Px.Side.first(s)):
  match s n:
    case Nt.Side.call{} 0n:
      plain.fine(s, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), ds, d)
    case Nt.Side.call{} 1n+(+p):
      -t3 = B.Blocks.specs(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, s, d), S.of.size(p, ds, d), Dr.Acts.of(S.size.code(ds, d))), Dr.Ctx{Nt.Home.def{s, S.name.code(ds, d)}, S.Def.code(ds, d), B.Def.infos(ds, d)}, u => B.specs.own(s, ds, d))
      +t2 = S.name.code(ds, d)
      +c = S.Def.code(ds, d)
      +z = Fc.Def.size(c)
      +i = S.Def.info(ds, d)
      +ns = B.Def.own(ds, d)
      -t1 = Ps.Side.specs(s, ns, Dr.Info.ds(i), c)
      %Equal.sym(List<&2, D.Spec>, B.Def.specs(s, 1n+p, ds, d), t3, Cx.call.open(p, ds, d)) : Fine(_, Def.home(s, ds, d), Px.Side.first(s))
      %Equal.sym(Nt.Home, Def.home(s, ds, d), Nt.Home.def{s, t2}, home.is(s, ds, d)) : Fine(t3, _, Px.Side.first(s))
      %first.call() : Fine(t3, Nt.Home.def{s, t2}, _)
      blocks.fine(Dr.Def.calls(c, i, S.Def.ctx(ds, s, d), Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), Nt.Home.def{s, t2}, c, B.Def.infos(ds, d), 1n, 1n, {==}, u => t1,
        (%Cx.own.is(ds, d) : Sx.Kept(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, s, d), S.of.size(p, ds, d), Dr.Acts.of(S.size.code(ds, d))), Nt.Home.def{s, t2}, S.Def.code(ds, d), _, 1n); Cx.call.kept(p, ds, d)), (%home.is(s, ds, d) : Fine(t1, _, 1n); (%Equal.sym(Nat, Px.Side.first(s), 1n, first.call()) : Fine(t1, Def.home(s, ds, d), _); plain.fine(s, ns, Dr.Info.ds(i), ds, d))))
    case Nt.Side.value{} 0n:
      plain.fine(s, B.Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), ds, d)
    case Nt.Side.value{} 1n+(+p):
      -t6 = B.Blocks.specs(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, s, d), S.of.size(p, ds, d), Dr.Acts.of(S.size.code(ds, d))), Dr.Ctx{Nt.Home.def{s, S.name.code(ds, d)}, S.Def.code(ds, d), B.Def.infos(ds, d)}, u => B.specs.own(s, ds, d))
      +t5 = S.name.code(ds, d)
      +c = S.Def.code(ds, d)
      +z = Fc.Def.size(c)
      +i = S.Def.info(ds, d)
      +ns = B.Def.own(ds, d)
      -t4 = Ps.Side.specs(s, ns, Dr.Info.ds(i), c)
      +lo = Te.length.of3(i)
      %Equal.sym(List<&2, D.Spec>, B.Def.specs(s, 1n+p, ds, d), t6, Cx.value.open(p, ds, d)) : Fine(_, Def.home(s, ds, d), Px.Side.first(s))
      %Equal.sym(Nt.Home, Def.home(s, ds, d), Nt.Home.def{s, t5}, home.is(s, ds, d)) : Fine(t6, _, Px.Side.first(s))
      %first.value() : Fine(t6, Nt.Home.def{s, t5}, _)
      blocks.fine(Dr.Def.values(c, i, S.Def.ctx(ds, s, d), Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), Nt.Home.def{s, t5}, c, B.Def.infos(ds, d), lo, 0n, K1.le.of_zero(lo), u => t4,
        (%Cx.own.is(ds, d) : Sx.Kept(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, s, d), S.of.size(p, ds, d), Dr.Acts.of(S.size.code(ds, d))), Nt.Home.def{s, t5}, S.Def.code(ds, d), _, Te.length.of3(i)); Cx.value.kept(p, ds, d, own.info(ds, d))), (%home.is(s, ds, d) : Fine(t4, _, 0n); (%Equal.sym(Nat, Px.Side.first(s), 0n, first.value()) : Fine(t4, Def.home(s, ds, d), _); plain.fine(s, ns, Dr.Info.ds(i), ds, d))))
    case Nt.Side.tree{} _:
      plain.fine(s, B.Def.scope(ds, d), Dr.Info.ds(S.Def.info(ds, d)), ds, d)
# The home of a def
# -----------------

def Home.first(h: Nt.Home) -> Nat:
  match h:
    case Nt.Home.def{s, _}:
      Px.Side.first(s)
    case Nt.Home.rt{}:
      0n

def home.fine(h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> Fine(B.Home.specs(h, n, ds), h, Home.first(h)):
  match h:
    case Nt.Home.def{+s, +k}:
      By.maybe.of(Bk.Def, Te.get.of(k, ds), m => Fine(B.Home.specs.of(m, s, n, ds), Nt.Home.def{s, k}, Px.Side.first(s)), e => (Unit{}, Unit{}), +d => e => {\{Tuple: e2 => _ => (%Equal.sym(List<&2, Word(8n)>, k, S.name.code(ds, d), e2) : Fine(B.Def.specs(s, n, ds, d), Nt.Home.def{s, _}, Px.Side.first(s)); def.fine(s, n, ds, d)); \{}} : @h2: Mn.Known(ds, k, d) -> Fine(B.Def.specs(s, n, ds, d), Nt.Home.def{s, k}, Px.Side.first(s))}(Mn.known(ds, k, d, e)))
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

# the list of a home of hs is in that of all of them
def homes.all(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, o: K1.Yes(Bp.Homes.has(hs, h))) -> Li.All(B.Home.specs(h, n, ds), B.Homes.specs(hs, n, ds)):
  match hs:
    case Nil{}:
      K1.ff(Li.All(B.Home.specs(h, n, ds), hs), o)
    case Con{+g, +rest}:
      +t3 = B.Home.specs(h, n, ds)
      +t2 = B.Homes.specs(rest, n, ds)
      +t1 = B.Home.specs(g, n, ds)
      {\{True: e2 => o2 => ih2 => (%P.home.eq(g, h, e2) : Li.All(B.Home.specs(_, n, ds), List.append(&2, D.Spec, t1, t2)); Li.all.front(t1, t2, fine.apart(t1, g, Home.first(g), home.fine(g, n, ds)))); \{False: e2 => o2 => ih2 => Li.all.after(t1, t3, t2, Li.others.home(t1, t3, g, Home.first(g), h, Home.first(h), e2, fine.named(t1, g, Home.first(g), home.fine(g, n, ds)), fine.named(t3, h, Home.first(h), home.fine(h, n, ds))), ih2(o2)); \{}}} : @b2: Bool -> @+e2: {Nt.Home.is_eq(g, h) == b2 : Bool} -> @o2: K1.Yes(Bool.or(b2, Bp.Homes.has(rest, h))) -> @ih2: (@o2: K1.Yes(Bp.Homes.has(rest, h)) -> Li.All(t3, t2)) -> Li.All(t3, List.append(&2, D.Spec, t1, t2))}(Nt.Home.is_eq(g, h), {==}, o, z => homes.all(rest, n, ds, h, z))

def zero.fresh(ss: List<&2, D.Spec>, +j: List<&2, Word(8n)>, +s: Nt.Side, +k: List<&2, Word(8n)>, n: Li.Named(ss, Nt.Home.def{s, k}, Px.Side.first(s))) -> Li.Fresh(Nt.Fn.call(j), ss):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+f, _, _, _}, rest}:
      ((+u, (e, l)), r) = n
      ((%Equal.sym(Nt.Fn, f, Nt.Home.fn(Nt.Home.def{s, k}, u), e) : K1.No(Nt.Fn.is_eq(Nt.Fn.call(j), _)); {\{Nt.Side.call: \{Zero: l2 => K1.ff(K1.No(Nt.Fn.is_eq(Nt.Fn.call(j), Nt.Home.fn(Te2.def.call(k), 0n))), l2); \{Succ: _ => l2 => Bo.and.fr(Sd.Name.is_eq(j, k), False{}, {==}); \{}}}; \{Nt.Side.value: _ => l2 => {==}; \{Nt.Side.tree: _ => l2 => {==}; \{}}}} : @s2: Nt.Side -> @u2: Nat -> @l2: T.Le(Px.Side.first(s2), u2) -> K1.No(Nt.Fn.is_eq(Nt.Fn.call(j), Nt.Home.fn(Nt.Home.def{s2, k}, u2)))}(s, u, l)), zero.fresh(rest, j, s, k, r))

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

def start.fine(+ds: List<&2, Bk.Def>) -> Fine(B.Start.specs(ds), Nt.Home.rt{}, Fs.Prog.start()):
  fine.up(B.Start.specs(ds), Nt.Home.rt{}, Fs.Prog.start(), Px.start.up(Fs.Prog.start(), Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], S.Defs.ifaces(ds))), Nv.Book.start(Nv.Sigs.of(ds), Pg.Program.name.main())))

def named.specs(ds: List<&2, Bk.Def>) -> Li.Named(B.Start.specs(ds), ( Nt.Home.rt{}), ( Fs.Prog.start())):
  fine.named(B.Start.specs(ds), Nt.Home.rt{}, Fs.Prog.start(), start.fine(ds))


# the templates of the program
def Tpls(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> List<&2, D.Spec>:
  List.append(&2, D.Spec, B.Entries.specs(Bw.Book.made(ds), ds), B.append.specs(ds, hs, n))

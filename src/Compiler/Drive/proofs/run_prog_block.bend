# Drive: book.block, each block of a program ends right
# =====================================================
#
# The program finds the block of a def in its home. There it is one of the optimizer's
# (made_calls.bend, made_values.bend) or a plain one (../../Flat/proofs/run_spec.bend).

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
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_lists.bend as Li
import ./run_sides.bend as Sx
import ./run_ctx.bend as Cx
import ./run_plain.bend as Px
import ./run_homes.bend as H
import ./run_look.bend as Lo
import ./run_blocks.bend as Bs
import ./run_known.bend as Kn
import ./run_owns.bend as Ow
import ./run_first.bend as Fi
import ./run_prog_has.bend as Ph
import ./prog_find.bend as P
import ../../Flat/proofs/run_flags.bend as Pf
# the laws side.right and start.right are filled in this file
import ../../Flat/proofs/run_right.bend as Rr
import ./prog_ctx.bend as X
import ./prog_opt.bend as O
import ./prog_whole.bend as W
import ./prog_within.bend as Wi
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te
import ../../Flat/proofs/terms.bend as Te2

# Blocks
# ------

def Block.code(b: Fl.Block) -> Fl.Code:
  match b:
    case Fl.Block{_, _, _, c}:
      c

def tpl.code(t: Dr.Tpl, -f: Nt.Fn, -c: Fl.Code) -> {Block.code(Dr.Tpl.block(t, f, c)) == c : Fl.Code}:
  match t:
    case Dr.Tpl{_, _, _, _}:
      {==}

# two blocks of one template that are the same have one code
def code.same(+t: Dr.Tpl, +f: Nt.Fn, +c: Fl.Code, +c2: Fl.Code, e: {Dr.Tpl.block(t, f, c) == Dr.Tpl.block(t, f, c2) : Fl.Block}) -> {c == c2 : Fl.Code}:
  %tpl.code(t, f, c) : {_ == c2 : Fl.Code}
  %tpl.code(t, f, c2) : {Block.code(Dr.Tpl.block(t, f, c)) == _ : Fl.Code}
  %e : {Block.code(Dr.Tpl.block(t, f, c)) == Block.code(_) : Fl.Code}
  {==}

def Right(-n: Nat, -ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, -f: Nt.Fn, -b: Fl.Block) -> Type:
  Pr.Done(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), f, b)

def done.right(-p: Fs.Prog, -E: D.Env, +f: Nt.Fn, +t: Dr.Tpl, +c: Fl.Code, e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, d: Pr.Done(p, E, f, Dr.Tpl.block(t, f, c))) -> N.Block.right(p, E, f, t, c):
  (+t2, (+c2, (o, r))) = d
  (a, g) = o
  +q = {K1.some.inj(Dr.Tpl, t2, t, (%a : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e)) : {t2 == t : Dr.Tpl}}
  %q : N.Block.right(p, E, f, _, c)
  %code.same(t2, f, c2, c, Equal.sym(Fl.Block, Dr.Tpl.block(t2, f, c), Dr.Tpl.block(t2, f, c2), (%Equal.sym(Dr.Tpl, t2, t, q) : {Dr.Tpl.block(_, f, c) == Dr.Tpl.block(t2, f, c2) : Fl.Block}; g))) : N.Block.right(p, E, f, t2, _)
  r

def done.drop(-p: Fs.Prog, -E: D.Env, -f: Nt.Fn, -b: Fl.Block, d: S.Block.done(p, E, f, b)) -> Pr.Done(p, E, f, b):
  (t, (c, (o, r))) = d
  (t, (c, ({\{Tuple: \{Tuple: a => _ => g => (a, g); \{}}; \{}} : @o2: K1.P2(S.Own(E, f, t), {b == Dr.Tpl.block(t, f, c) : Fl.Block}) -> K1.P2({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {b == Dr.Tpl.block(t, f, c) : Fl.Block})}(o), r)))

# What the plain blocks ask
# -------------------------

def Infos(-ns: Nm.Trie<Fc.Info>, -n: Nat, -ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>) -> Type:
  Pr.Infos.are_true(ns, B.Book.env(n, ds, hs))

# what a def knows of the others, and of itself, is true
def infos.scope(-n: Nat, +ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, +d: Bk.Def) -> Infos(B.Def.scope(ds, d), n, ds, hs):
  X.scope.ok(Bd.Def.names(d), ds)

def infos.own(-n: Nat, +ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, +d: Bk.Def, at: S.Def.at(ds, Ow.Name(ds, d), d)) -> Infos(B.Def.own(ds, d), n, ds, hs):
  X.set.ok(Ow.Name(ds, d), S.Def.info(ds, d), B.Def.scope(ds, d), ds, Kn.info(ds, Ow.Name(ds, d), d, at), infos.scope(n, ds, hs, d))

# what the program has for the def k, if this is a function with the code c
def Tree(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code) -> Data:
  K1.P2(Pr.Has(Ps.Side.specs(Nt.Side.tree{}, Nm.Trie.empty{}, Nil{}, Cd.Def.fun{k, dead, c}), B.Book.env(n, ds, hs)), Pr.Joined.in(Bp.Book.prog(n, ds, hs), k))

def trees(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs)) -> Pr.Trees(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs)):
  +k => +dead => +c => +e => +h => (+t5 = Fa.Block.pap(k, True{}); (+t4 = Fa.Block.pap(k, False{}); (+t3 = Te2.def.tree(k); (+t2 = Pr.Joined.block(k); (+t1: Cd.Def = Cd.Def.fun{k, dead, c}; Kn.book.case(ds, k, Tree(n, ds, hs, k, dead, c), _ => f0 => K1.none.some(Cd.Def, Tree(n, ds, hs, k, dead, c), t1, (%f0 : {_ == Some{t1} : Maybe<&2, Cd.Def>}; e)), +d => +at => (Px.side.has(Nt.Side.tree{}, Nm.Trie.empty{}, Nil{}, t1, ds, H.Tpls(n, ds, hs), (%K1.some.inj(Cd.Def, S.Def.code(ds, d), t1, (%Kn.code(ds, k, d, at) : {_ == Some{t1} : Maybe<&2, Cd.Def>}; e)) : Li.All(Ps.Side.specs(Nt.Side.tree{}, B.Def.scope(ds, d), Dr.Info.ds(S.Def.info(ds, d)), _), H.Tpls(n, ds, hs)); Ph.def.all(n, ds, hs, Nt.Side.tree{}, k, d, (ok, (at, h))))), (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Ph.Blocks(n, ds, hs), t3), Fl.Block.find(W.Home.blocks(Te2.def.tree2(k), n, ds), t3), Ph.home.block(n, ds, hs, ok, Nt.Side.tree{}, k, 3n, h)) : {_ == Some{t2} : Maybe<&2, Fl.Block>}; (%Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), Some{d}, at) : Bs.Hit(W.Side.blocks(_, Nt.Side.tree{}, Bd.Known.of(n, ds)), t3, t2); (%Equal.sym(Cd.Def, S.Def.code(ds, d), t1, K1.some.inj(Cd.Def, S.Def.code(ds, d), t1, (%Kn.code(ds, k, d, at) : {_ == Some{t1} : Maybe<&2, Cd.Def>}; e))) : Bs.Hit(Fa.Def.tree(B.Def.scope(ds, d), _), t3, t2); {\{Fa.Flat: +c2 => +bs => _ => (+h2 = {Te2.def.tree2(k) : Nt.Home}; +f = {t3 : Nt.Fn}; +r3 = {Con{t2, Fa.Blocks.rev(bs, Nil{})} : List<&2, Fl.Block>}; +r2 = {Con{t5, r3} : List<&2, Fl.Block>}; +r1 = {Con{t4, r2} : List<&2, Fl.Block>}; (%Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(r1, f), Fl.Block.find(r2, f), Some{t2}, Bs.number.skip(h2, 1n, 3n, Fl.Way.fun{False{}}, 2n, Block.code(t4), r2, {==}), (%{(+t1 = Nt.Home.fn(h2, 3n); %Equal.sym(Bool, Nt.Fn.is_eq(t1, t1), True{}, O.fn.refl(t1)) : {Fl.Block.find.if(_, Fl.Block{t1, Fl.Way.frame{}, 1n, Block.code(t2)}, z => Te.find.fn(Fa.Blocks.rev(bs, Nil{}), h2, 3n)) == Some{Fl.Block{t1, Fl.Way.frame{}, 1n, Block.code(t2)}} : Maybe<&2, Fl.Block>}; {==}) : {Fl.Block.find(Con{Fl.Block{Nt.Home.fn(h2, 3n), Fl.Way.frame{}, 1n, Block.code(t2)}, Fa.Blocks.rev(bs, Nil{})}, Nt.Home.fn(h2, 3n)) == Some{Fl.Block{Nt.Home.fn(h2, 3n), Fl.Way.frame{}, 1n, Block.code(t2)}} : Maybe<&2, Fl.Block>}} : {Fl.Block.find(r2, f) == _ : Maybe<&2, Fl.Block>}; Bs.number.skip(h2, 2n, 3n, Fl.Way.fun{True{}}, 2n, Block.code(t5), r3, {==}))) : {Fl.Block.find(Con{Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, c2}, r1}, f) == _ : Maybe<&2, Fl.Block>}; Bs.number.skip(h2, 0n, 3n, Fl.Way.run{}, 1n, c2, r1, {==}))); \{}} : @r4: Fa.Flat -> Bs.Hit(Fa.Flat.blocks(r4, Nt.Fn.tree(k), 1n, [t4, t5, t2]), t3, t2)}(Fa.Code.flat(c, Fa.Place{Te2.def.tree2(k), B.Def.scope(ds, d)}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 4n))))))))))))

def within(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(n, ds, hs), +f: Nt.Fn, +b: Fl.Block, +has: Bs.Hit(Ph.Blocks(n, ds, hs), f, b)) -> Pr.Block.in(b, B.Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs)):
  +p = Bp.Book.prog(n, ds, hs)
  +bk = Bd.Defs.of(ds)
  {\{Fl.Block: _ => _ => _ => _ => h2 => h2; \{}} : @b2: Fl.Block -> @h2: K1.Yes(Wi.Block.in(Some{b2}, S.Env.names(B.Book.env(n, ds, hs)), S.Prog.parts(p))) -> Pr.Block.in(b2, B.Book.env(n, ds, hs), p)}(b, (%has : K1.Yes(Wi.Block.in(_, bk, S.Prog.parts(p))); Wi.find.in(Ph.Blocks(n, ds, hs), f, bk, S.Prog.parts(p), Wi.blocks.in(p, bk, K1.and.r(Bp.Homes.are_once(hs), Bp.Prog.is_closed(p, bk), ok)))))

# A plain block
# -------------

def Get(-bs: List<&2, Fl.Block>, -u: Nat, -b: Fl.Block) -> Data:
  {List.get(&2, Fl.Block, bs, u) == Some{b} : Maybe<&2, Fl.Block>}

# The program and the environment are opened here alone, with the block a variable
def right.mk(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +f: Nt.Fn, +b: Fl.Block, h: Pr.Done(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), f, b)) -> Right(n, ds, hs, f, b):
  h

def plain.right(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs), +s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), infos: Infos(ns, n, ds, hs),
  a: Li.All(Ps.Side.specs(s, ns, Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d)), H.Tpls(n, ds, hs)), +u: Nat, +b: Fl.Block, has: Get(Pl.Side.blocks(s, ns, Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d)), u, b),
  w: Pr.Block.in(b, B.Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs))) -> Right(n, ds, hs, Nt.Fn.def{s, Ow.Name(ds, d), u}, b):
  right.mk(n, ds, hs, Nt.Fn.def{s, Ow.Name(ds, d), u}, b, Pr.side.right(B.Book.env(n, ds, hs), Ow.Name(ds, d), d, at, s, ns, infos, Px.side.has(s, ns, Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d), ds, H.Tpls(n, ds, hs), a), B.book.entries(n, ds, hs),
    B.book.entries(n, ds, hs)(Ow.Name(ds, d), S.Def.code(ds, d), Kn.code(ds, Ow.Name(ds, d), d, at)), Bp.Book.prog(n, ds, hs), trees(n, ds, hs, ok), u, b, has, w))

def call.made(r: Dr.Blocks, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +or: Dr.Oracle, +z: Nat, -flat: Unit -> List<&2, Fl.Block>, -plain: Unit -> List<&2, D.Spec>,
  +q: {Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.ctx.call(ds, d), or, z) == r : Dr.Blocks}, a: Li.All(B.Blocks.specs(r, S.ctx.call(ds, d), plain), H.Tpls(n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), u, b), k: @a: Li.All(plain(Unit{}), H.Tpls(n, ds, hs)) -> @has: Get(flat(Unit{}), u, b) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b)) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{+or2, +lg}}:
      +t2 = H.Tpls(n, ds, hs)
      +t1: Nt.Fn = Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}
      {\{True: a2 => has2 => k2 => right.mk(n, ds, hs, t1, b, done.drop(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), t1, b, S.calls.ok(ds, Ow.Name(ds, d), d, at, or, z, bs, w, Dr.Chooser{or2, lg}, q, B.Book.env(n, ds, hs), {==}, Ow.owns.call(S.World.todos(w), ds, t2, Ow.Name(ds, d), S.Def.code(ds, d), B.Def.infos(ds, d), a2), Ow.first.call(ds, t2, Ow.Name(ds, d), d, at, B.book.entries(n, ds, hs)), B.book.entries(n, ds, hs), Bp.Book.prog(n, ds, hs), u, b, has2))); \{False: a2 => has2 => k2 => k2(a2, has2); \{}}} : @fit2: Bool -> @a2: Li.All(B.Blocks.specs.if(fit2, w, S.ctx.call(ds, d), plain), t2) -> @has2: Get(Bp.Opt.blocks(Dr.Opt.if(fit2, bs, lg, flat)), u, b) -> @k2: (@a2: Li.All(plain(Unit{}), t2) -> @has2: Get(flat(Unit{}), u, b) -> Right(n, ds, hs, t1, b)) -> Right(n, ds, hs, t1, b)}(Dr.Blocks.fit(bs), a, has, k)
    case Dr.Blocks{None{}, _, _}:
      k(a, has)

def value.made(r: Dr.Blocks, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +or: Dr.Oracle, +z: Nat, -flat: Unit -> List<&2, Fl.Block>, -plain: Unit -> List<&2, D.Spec>,
  +q: {Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.ctx.value(ds, d), or, z) == r : Dr.Blocks}, kn: Sx.Kept(r, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, S.Def.code(ds, d), B.Def.own(ds, d), S.length.info(ds, d)),
  a: Li.All(B.Blocks.specs(r, S.ctx.value(ds, d), plain), H.Tpls(n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), u, b), k: @a: Li.All(plain(Unit{}), H.Tpls(n, ds, hs)) -> @has: Get(flat(Unit{}), u, b) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b)) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{+or2, +lg}}:
      (g, _) = kn
      +t1: Nt.Fn = Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}
      {\{True: a2 => has2 => k2 => right.mk(n, ds, hs, t1, b, done.drop(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), t1, b, Ow.values.done(n, ds, hs, d, at, or, z, bs, w, Dr.Chooser{or2, lg}, q, g, a2, Bp.Book.prog(n, ds, hs), u, b, has2))); \{False: a2 => has2 => k2 => k2(a2, has2); \{}}} : @fit2: Bool -> @a2: Li.All(B.Blocks.specs.if(fit2, w, S.ctx.value(ds, d), plain), H.Tpls(n, ds, hs)) -> @has2: Get(Bp.Opt.blocks(Dr.Opt.if(fit2, bs, lg, flat)), u, b) -> @k2: (@a2: Li.All(plain(Unit{}), H.Tpls(n, ds, hs)) -> @has2: Get(flat(Unit{}), u, b) -> Right(n, ds, hs, t1, b)) -> Right(n, ds, hs, t1, b)}(Dr.Blocks.fit(bs), a, has, k)
    case Dr.Blocks{None{}, _, _}:
      k(a, has)

def def.right(s: Nt.Side, m: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs), +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), a: Li.All(B.Def.specs(s, m, ds, d), H.Tpls(n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Def.blocks(Bd.Known.of(m, ds), s, d), u, b), +w: Pr.Block.in(b, B.Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs))) -> Right(n, ds, hs, Nt.Fn.def{s, Ow.Name(ds, d), u}, b):
  match s m:
    case Nt.Side.call{} 0n:
      plain.right(n, ds, hs, ok, s, B.Def.own(ds, d), d, at, infos.own(n, ds, hs, d, at), a, u, b, has, w)
    case Nt.Side.call{} 1n+(+p):
      +c = S.Def.code(ds, d)
      +z = Fc.Def.size(c)
      +i = S.Def.info(ds, d)
      +ns = B.Def.own(ds, d)
      call.made(Dr.Def.calls(c, i, S.ctx.call(ds, d), Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), n, ds, hs, d, at, Dr.Oracle.of(1n+p, z), Dr.Acts.of(z), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(ds, d)), Dr.Info.ds(i), c), x => Ps.Side.specs(Nt.Side.call{}, ns, Dr.Info.ds(i), c), {==}, (%Cx.specs.call(p, ds, d) : Li.All(_, H.Tpls(n, ds, hs)); a), u, b, (%Cx.call.opt(p, ds, d) : Get(Bp.Opt.blocks(_), u, b); (%Cx.blocks.call(1n+p, ds, d) : Get(_, u, b); has)), a2 => has2 => plain.right(n, ds, hs, ok, Nt.Side.call{}, ns, d, at, infos.own(n, ds, hs, d, at), a2, u, b, has2, w))
    case Nt.Side.value{} 0n:
      plain.right(n, ds, hs, ok, s, B.Def.own(ds, d), d, at, infos.own(n, ds, hs, d, at), a, u, b, has, w)
    case Nt.Side.value{} 1n+(+p):
      +c2 = S.Def.code(ds, d)
      +z2 = Fc.Def.size(c2)
      +i2 = S.Def.info(ds, d)
      +ns2 = B.Def.own(ds, d)
      value.made(Dr.Def.values(c2, i2, S.ctx.value(ds, d), Dr.Oracle.of(1n+p, z2), Dr.Acts.of(z2)), n, ds, hs, d, at, Dr.Oracle.of(1n+p, z2), Dr.Acts.of(z2), x2 => Te.value.ds(i2, c2), x2 => Ps.Side.specs(Nt.Side.value{}, ns2, Dr.Info.ds(i2), c2), {==}, Cx.kept.to(S.values.code(ds, d, p), S.def.value(ds, d), Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, S.Def.code(ds, d), B.Def.own(ds, d), B.Def.own(ds, d), S.length.info(ds, d), {==}, {==}, Cx.value.kept(p, ds, d, H.own.info(ds, d))), (%Cx.specs.value(p, ds, d) : Li.All(_, H.Tpls(n, ds, hs)); a), u, b, (%Cx.value.opt(p, ds, d) : Get(Bp.Opt.blocks(_), u, b); (%Cx.blocks.value(1n+p, ds, d) : Get(_, u, b); has)), a22 => has22 => plain.right(n, ds, hs, ok, Nt.Side.value{}, ns2, d, at, infos.own(n, ds, hs, d, at), a22, u, b, has22, w))
    case Nt.Side.tree{} _:
      plain.right(n, ds, hs, ok, s, B.Def.scope(ds, d), d, at, infos.scope(n, ds, hs, d), a, u, b, has, w)

# Each block
# ----------

def block.of(f: Nt.Fn, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs), +t: Dr.Tpl, +c: Fl.Code, +has: Bs.Hit(Ph.Blocks(n, ds, hs), f, Dr.Tpl.block(t, f, c)),
  +e: {D.Spec.at(B.Book.env(n, ds, hs), f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> N.Block.right(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), f, t, c):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      +p = Bp.Book.prog(n, ds, hs)
      +E = B.Book.env(n, ds, hs)
      +j = {f : Nt.Fn}
      +t1 = Dr.Tpl.block(t, j, c)
      Kn.book.case(ds, k, N.Block.right(p, E, j, t, c), g => f0 => Ph.none.case(N.Block.right(p, E, j, t, c), s, u, n, ds, hs, k, t, g, f0, e),
        +d => +at => (+t2 = Ow.Name(ds, d); done.right(p, E, j, t, c, e, (+g2 = {Kn.name(ds, k, d, at) : {k == t2 : List<&2, Word(8n)>}}; +p2 = {By.bool.of(W.has.of(hs, n, ds, s, k), b2 => K1.Yes(b2), q => {==}, q => K1.none.some(Fl.Block, K1.Yes(False{}), t1, (%{(+f2 = {Nt.Fn.def{s, k, u} : Nt.Fn}; +ps = W.blocks.of(hs, n, ds); (%P.parts.none(W.Parts.of(hs, n, ds), Nt.Home.def{s, k}, u, q, Ph.parts.named(n, ds, hs, ok)) : {Fl.Block.find(List.append(&2, Fl.Block, Ph.Start(ds), ps), f2) == _ : Maybe<&2, Fl.Block>}; P.find.skip(Ph.Start(ds), ps, f2, P.find.other(Ph.Start(ds), Nt.Home.rt{}, Fs.Prog.start(), Nt.Home.def{s, k}, u, {==}, Ph.start.named(ds))))) : {Fl.Block.find(Ph.Blocks(n, ds, hs), Nt.Fn.def{s, k, u}) == None{} : Maybe<&2, Fl.Block>}} : {_ == Some{t1} : Maybe<&2, Fl.Block>}; has))) : K1.Yes(W.has.of(hs, n, ds, s, k))}; %Equal.sym(List<&2, Word(8n)>, k, t2, g2) : Right(n, ds, hs, Nt.Fn.def{s, _, u}, t1); def.right(s, n, n, ds, hs, ok, d, (%g2 : S.Def.at(ds, _, d); at), Ph.def.all(n, ds, hs, s, t2, d, (ok, ((%g2 : S.Def.at(ds, _, d); at), (%g2 : K1.Yes(Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, _})); p2)))), u, t1, (%{(%g2 : S.Def.at(ds, _, d); at) : S.Def.at(ds, t2, d)} : Get(W.Side.blocks(_, s, Bd.Known.of(n, ds)), u, t1); Bs.find.get(W.Home.blocks(Nt.Home.def{s, t2}, n, ds), Nt.Home.def{s, t2}, u, t1, W.home.named(Nt.Home.def{s, t2}, n, ds), (%Ph.home.block(n, ds, hs, ok, s, t2, u, (%g2 : K1.Yes(Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, _})); p2)) : {_ == Some{t1} : Maybe<&2, Fl.Block>}; (%g2 : Bs.Hit(Ph.Blocks(n, ds, hs), Nt.Fn.def{s, _, u}, t1); has)))), within(n, ds, hs, ok, Nt.Fn.def{s, t2, u}, t1, (%g2 : Bs.Hit(Ph.Blocks(n, ds, hs), Nt.Fn.def{s, _, u}, t1); has)))))))
    case Nt.Fn.rt{+u}:
      +t4 = B.Start.specs(ds)
      +p3 = Bp.Book.prog(n, ds, hs)
      +E = B.Book.env(n, ds, hs)
      +f4 = {Nt.Fn.rt{u} : Nt.Fn}
      +b = Dr.Tpl.block(t, f4, c)
      -t5 = Bs.Place(Ph.Start(ds), Fs.Prog.start(), u, b)
      Lo.or.first(D.Rt.tpl(u), D.Spec.find(H.Tpls(n, ds, hs), f4), t, N.Block.right(p3, E, f4, t, c), e, a => {\{Tuple: +c2 => \{Tuple: e2 => r => (+f22 = {Nt.Fn.rt{u} : Nt.Fn}; %code.same(t, f22, c2, c, K1.some.inj(Fl.Block, Dr.Tpl.block(t, f22, c2), Dr.Tpl.block(t, f22, c), (%e2 : {_ == Some{Dr.Tpl.block(t, f22, c)} : Maybe<&2, Fl.Block>}; has))) : N.Block.right(p3, E, f22, t, _); r); \{}}; \{}} : @h2: (&c22: Fl.Code -> &_2: {Fl.Block.find(Fs.Prog.blocks(p3), Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c22)} : Maybe<&2, Fl.Block>} -> N.Block.right(p3, E, Nt.Fn.rt{u}, t, c22)) -> N.Block.right(p3, E, Nt.Fn.rt{u}, t, c)}(S.rt.ok(p3, E, u, t, a)), +a => done.right(p3, E, f4, t, c, e, {\{Tuple: +i => \{Tuple: g3 => e3 => (+E = B.Book.env(n, ds, hs); +ns = W.Start.infos(ds); %Equal.sym(Nat, u, Nat.add(i, Fs.Prog.start()), g3) : Right(n, ds, hs, Nt.Fn.rt{_}, b); Pr.start.right(E, ns, X.scope.ok([W.Main()], ds), Px.has.start(t4, ds, H.Tpls(n, ds, hs), 0n, Li.all.after(B.Entries.specs(Bw.Book.made(ds), ds), t4, B.append.specs(ds, hs, n), H.start.others(Bw.Book.made(ds), ds, t4, H.named.specs(ds)), Li.all.front(t4, B.Homes.specs(hs, n, ds), H.fine.apart(t4, Nt.Home.rt{}, Fs.Prog.start(), H.start.fine(ds)))), Px.start.up(Fs.Prog.start(), ns, Pr.Start.code(E)), Pf.start.flags(Fs.Prog.start(), ns, Pr.Start.code(E))), B.book.entries(n, ds, hs), Bp.Book.prog(n, ds, hs), trees(n, ds, hs, ok), i, b, e3, within(n, ds, hs, ok, f4, b, has))); \{}}; \{}} : @h3: t5 -> Right(n, ds, hs, Nt.Fn.rt{u}, b)}({\{Tuple: +i3 => g0 => (+t3: Nt.Fn = Nt.Fn.rt{Nat.add(Fs.Prog.start(), i3)}; (+g22 = {g0 : {Nat.add(Fs.Prog.start(), i3) == u : Nat}}; %g22 : Bs.Place(Ph.Start(ds), Fs.Prog.start(), _, b); Bs.find.place(Ph.Start(ds), Nt.Home.rt{}, Fs.Prog.start(), Nat.add(Fs.Prog.start(), i3), b, Ph.start.named(ds), {\{Tuple: +c3 => e0 => (+f3 = {t3 : Nt.Fn}; +ps2 = W.blocks.of(hs, n, ds); +e22 = {e0 : {Fl.Block.find(Ph.Start(ds), f3) == Some{Dr.Tpl.block(t, f3, c3)} : Maybe<&2, Fl.Block>}}; Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(Ph.Start(ds), f3), Some{Dr.Tpl.block(t, f3, c3)}, Some{b}, e22, (%e22 : {P.Find.or(_, Fl.Block.find(ps2, f3)) == Some{b} : Maybe<&2, Fl.Block>}; (%P.find.append(Ph.Start(ds), ps2, f3) : {_ == Some{b} : Maybe<&2, Fl.Block>}; (%Equal.sym(Nat, Nat.add(Fs.Prog.start(), i3), u, g22) : Bs.Hit(Ph.Blocks(n, ds, hs), Nt.Fn.rt{_}, b); has))))); \{}} : @h22: Fi.There(Ph.Start(ds), t3, t) -> Bs.Hit(Ph.Start(ds), t3, b)}(Ph.start.there(Ph.Start(ds), Nat.add(Fs.Prog.start(), i3), t, Pr.start.has(ds, Pg.Program.name.main(), W.Start.infos(ds), t3, t, (%Equal.sym(Nat, Nat.add(Fs.Prog.start(), i3), u, g22) : Lo.Found(t4, Nt.Fn.rt{_}, t); Lo.rt.find(n, ds, hs, u, t, a)))))))); \{}} : @s2: Sigma<&2, &2, Nat, i2 => {Nat.add(Fs.Prog.start(), i2) == u : Nat}> -> t5}(Ph.le.split(Fs.Prog.start(), u, Ph.found.from(t4, Nt.Home.rt{}, Fs.Prog.start(), u, t, H.named.specs(ds), Lo.rt.find(n, ds, hs, u, t, a)))))))

def B.book.block(n, ds, hs, ok, f, t, c, has, e):
  block.of(f, n, ds, hs, ok, t, c, has, e)

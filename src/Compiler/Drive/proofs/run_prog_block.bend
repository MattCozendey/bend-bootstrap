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
import ./tab_kit.bend as K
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
  Equal.trans(Fl.Code, c, Block.code(Dr.Tpl.block(t, f, c)), c2, Equal.sym(Fl.Code, Block.code(Dr.Tpl.block(t, f, c)), c, tpl.code(t, f, c)),
    Equal.trans(Fl.Code, Block.code(Dr.Tpl.block(t, f, c)), Block.code(Dr.Tpl.block(t, f, c2)), c2, Equal.cong(Fl.Block, Fl.Code, b => Block.code(b), Dr.Tpl.block(t, f, c), Dr.Tpl.block(t, f, c2), e), tpl.code(t, f, c2)))

def Right(-n: Nat, -ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, -f: Nt.Fn, -b: Fl.Block) -> Type:
  Pr.Done(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), f, b)

def done.right(-p: Fs.Prog, -E: D.Env, +f: Nt.Fn, +t: Dr.Tpl, +c: Fl.Code, e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, d: Pr.Done(p, E, f, Dr.Tpl.block(t, f, c))) -> N.Block.right(p, E, f, t, c):
  (+t2, (+c2, (o, r))) = d
  (a, g) = o
  +q = {K.some.inj(Dr.Tpl, t2, t, Equal.trans(Maybe<&2, Dr.Tpl>, Some{t2}, D.Spec.at(E, f), Some{t}, Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, f), Some{t2}, a), e)) : {t2 == t : Dr.Tpl}}
  %q : N.Block.right(p, E, f, _, c)
  %code.same(t2, f, c2, c, Equal.sym(Fl.Block, Dr.Tpl.block(t2, f, c), Dr.Tpl.block(t2, f, c2), (%Equal.sym(Dr.Tpl, t2, t, q) : {Dr.Tpl.block(_, f, c) == Dr.Tpl.block(t2, f, c2) : Fl.Block}; g))) : N.Block.right(p, E, f, t2, _)
  r

def done.drop(-p: Fs.Prog, -E: D.Env, -f: Nt.Fn, -b: Fl.Block, d: S.Block.done(p, E, f, b)) -> Pr.Done(p, E, f, b):
  (t, (c, (o, r))) = d
  (t, (c, ({\{Tuple: \{Tuple: a => _ => g => (a, g); \{}}; \{}} : @o2: R.P2(S.Own(E, f, t), {b == Dr.Tpl.block(t, f, c) : Fl.Block}) -> R.P2({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {b == Dr.Tpl.block(t, f, c) : Fl.Block})}(o), r)))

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
  R.P2(Pr.Has(Ps.Side.specs(Nt.Side.tree{}, Nm.Trie.empty{}, Nil{}, Cd.Def.fun{k, dead, c}), B.Book.env(n, ds, hs)), Pr.Joined.in(Bp.Book.prog(n, ds, hs), k))

def trees(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs)) -> Pr.Trees(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs)):
  +k => +dead => +c => +e => +h => Kn.book.case(ds, k, Tree(n, ds, hs, k, dead, c), _ => f0 => K.none.some(Cd.Def, Tree(n, ds, hs, k, dead, c), Cd.Def.fun{k, dead, c}, Equal.trans(Maybe<&2, Cd.Def>, None{}, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.fun{k, dead, c}}, Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), None{}, f0), e)), +d => +at => (Px.side.has(Nt.Side.tree{}, Nm.Trie.empty{}, Nil{}, Cd.Def.fun{k, dead, c}, ds, H.Tpls(n, ds, hs), (%K.some.inj(Cd.Def, S.Def.code(ds, d), Cd.Def.fun{k, dead, c}, Equal.trans(Maybe<&2, Cd.Def>, Some{S.Def.code(ds, d)}, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.fun{k, dead, c}}, Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{S.Def.code(ds, d)}, Kn.code(ds, k, d, at)), e)) : Li.All(Ps.Side.specs(Nt.Side.tree{}, B.Def.scope(ds, d), Dr.Info.ds(S.Def.info(ds, d)), _), H.Tpls(n, ds, hs)); Ph.def.all(n, ds, hs, Nt.Side.tree{}, k, d, (ok, (at, h))))), (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Ph.Blocks(n, ds, hs), Nt.Fn.def{Nt.Side.tree{}, k, 3n}), Fl.Block.find(W.Home.blocks(Nt.Home.def{Nt.Side.tree{}, k}, n, ds), Nt.Fn.def{Nt.Side.tree{}, k, 3n}), Ph.home.block(n, ds, hs, ok, Nt.Side.tree{}, k, 3n, h)) : {_ == Some{Pr.Joined.block(k)} : Maybe<&2, Fl.Block>}; (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, at) : Bs.Hit(W.Side.blocks(_, Nt.Side.tree{}, Bd.Known.of(n, ds)), Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Pr.Joined.block(k)); (%Equal.sym(Cd.Def, S.Def.code(ds, d), Cd.Def.fun{k, dead, c}, K.some.inj(Cd.Def, S.Def.code(ds, d), Cd.Def.fun{k, dead, c}, Equal.trans(Maybe<&2, Cd.Def>, Some{S.Def.code(ds, d)}, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.fun{k, dead, c}}, Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{S.Def.code(ds, d)}, Kn.code(ds, k, d, at)), e))) : Bs.Hit(Fa.Def.tree(B.Def.scope(ds, d), _), Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Pr.Joined.block(k)); {\{Fa.Flat: +c2 => +bs => _ => (+h2 = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}; +f = {Nt.Fn.def{Nt.Side.tree{}, k, 3n} : Nt.Fn}; +r3 = {Con{Pr.Joined.block(k), Fa.Blocks.rev(bs, Nil{})} : List<&2, Fl.Block>}; +r2 = {Con{Fa.Block.pap(k, True{}), r3} : List<&2, Fl.Block>}; +r1 = {Con{Fa.Block.pap(k, False{}), r2} : List<&2, Fl.Block>}; Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(Con{Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, c2}, r1}, f), Fl.Block.find(r1, f), Some{Pr.Joined.block(k)}, Bs.number.skip(h2, 0n, 3n, Fl.Way.run{}, 1n, c2, r1, {==}), Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(r1, f), Fl.Block.find(r2, f), Some{Pr.Joined.block(k)}, Bs.number.skip(h2, 1n, 3n, Fl.Way.fun{False{}}, 2n, Block.code(Fa.Block.pap(k, False{})), r2, {==}), Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(r2, f), Fl.Block.find(r3, f), Some{Pr.Joined.block(k)}, Bs.number.skip(h2, 2n, 3n, Fl.Way.fun{True{}}, 2n, Block.code(Fa.Block.pap(k, True{})), r3, {==}), Bs.number.hit(h2, 3n, Fl.Way.frame{}, 1n, Block.code(Pr.Joined.block(k)), Fa.Blocks.rev(bs, Nil{})))))); \{}} : @r4: Fa.Flat -> Bs.Hit(Fa.Flat.blocks(r4, Nt.Fn.tree(k), 1n, [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Pr.Joined.block(k)]), Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Pr.Joined.block(k))}(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, B.Def.scope(ds, d)}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 4n)))))))

def within(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(n, ds, hs), +f: Nt.Fn, +b: Fl.Block, +has: Bs.Hit(Ph.Blocks(n, ds, hs), f, b)) -> Pr.Block.in(b, B.Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs)):
  +p = Bp.Book.prog(n, ds, hs)
  +bk = Bd.Defs.of(ds)
  {\{Fl.Block: _ => _ => _ => _ => h2 => h2; \{}} : @b2: Fl.Block -> @h2: R.True(Wi.Block.in(Some{b2}, S.Env.names(B.Book.env(n, ds, hs)), S.Prog.parts(p))) -> Pr.Block.in(b2, B.Book.env(n, ds, hs), p)}(b, (%has : R.True(Wi.Block.in(_, bk, S.Prog.parts(p))); Wi.find.in(Ph.Blocks(n, ds, hs), f, bk, S.Prog.parts(p), Wi.blocks.in(p, bk, K.and.r(Bp.Homes.are_once(hs), Bp.Prog.is_closed(p, bk), ok)))))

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
  +q: {Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.call{}, d), or, z) == r : Dr.Blocks}, a: Li.All(B.Blocks.specs(r, S.Def.ctx(ds, Nt.Side.call{}, d), plain), H.Tpls(n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), u, b), k: @a: Li.All(plain(Unit{}), H.Tpls(n, ds, hs)) -> @has: Get(flat(Unit{}), u, b) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b)) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{+or2, +lg}}:
      {\{True: a2 => has2 => k2 => right.mk(n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b, done.drop(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b, Ow.calls.done(n, ds, hs, d, at, or, z, bs, w, Dr.Chooser{or2, lg}, q, a2, Bp.Book.prog(n, ds, hs), u, b, has2))); \{False: a2 => has2 => k2 => k2(a2, has2); \{}}} : @fit2: Bool -> @a2: Li.All(B.Blocks.specs.if(fit2, w, S.Def.ctx(ds, Nt.Side.call{}, d), plain), H.Tpls(n, ds, hs)) -> @has2: Get(Bp.Opt.blocks(Dr.Opt.if(fit2, bs, lg, flat)), u, b) -> @k2: (@a2: Li.All(plain(Unit{}), H.Tpls(n, ds, hs)) -> @has2: Get(flat(Unit{}), u, b) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b)) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b)}(Dr.Blocks.fit(bs), a, has, k)
    case Dr.Blocks{None{}, _, _}:
      k(a, has)

def value.made(r: Dr.Blocks, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +or: Dr.Oracle, +z: Nat, -flat: Unit -> List<&2, Fl.Block>, -plain: Unit -> List<&2, D.Spec>,
  +q: {Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), or, z) == r : Dr.Blocks}, kn: Sx.Kept(r, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, S.Def.code(ds, d), B.Def.own(ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(ds, d)))),
  a: Li.All(B.Blocks.specs(r, S.Def.ctx(ds, Nt.Side.value{}, d), plain), H.Tpls(n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), u, b), k: @a: Li.All(plain(Unit{}), H.Tpls(n, ds, hs)) -> @has: Get(flat(Unit{}), u, b) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b)) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{+or2, +lg}}:
      (g, _) = kn
      {\{True: a2 => has2 => k2 => right.mk(n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b, done.drop(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b, Ow.values.done(n, ds, hs, d, at, or, z, bs, w, Dr.Chooser{or2, lg}, q, g, a2, Bp.Book.prog(n, ds, hs), u, b, has2))); \{False: a2 => has2 => k2 => k2(a2, has2); \{}}} : @fit2: Bool -> @a2: Li.All(B.Blocks.specs.if(fit2, w, S.Def.ctx(ds, Nt.Side.value{}, d), plain), H.Tpls(n, ds, hs)) -> @has2: Get(Bp.Opt.blocks(Dr.Opt.if(fit2, bs, lg, flat)), u, b) -> @k2: (@a2: Li.All(plain(Unit{}), H.Tpls(n, ds, hs)) -> @has2: Get(flat(Unit{}), u, b) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b)) -> Right(n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b)}(Dr.Blocks.fit(bs), a, has, k)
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
      call.made(Dr.Def.calls(c, i, S.Def.ctx(ds, Nt.Side.call{}, d), Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), n, ds, hs, d, at, Dr.Oracle.of(1n+p, z), Dr.Acts.of(z), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(ds, d)), Dr.Info.ds(i), c), x => Ps.Side.specs(Nt.Side.call{}, ns, Dr.Info.ds(i), c), {==}, (%Cx.specs.call(p, ds, d) : Li.All(_, H.Tpls(n, ds, hs)); a), u, b, (%Cx.call.opt(p, ds, d) : Get(Bp.Opt.blocks(_), u, b); (%Cx.blocks.call(1n+p, ds, d) : Get(_, u, b); has)), a2 => has2 => plain.right(n, ds, hs, ok, Nt.Side.call{}, ns, d, at, infos.own(n, ds, hs, d, at), a2, u, b, has2, w))
    case Nt.Side.value{} 0n:
      plain.right(n, ds, hs, ok, s, B.Def.own(ds, d), d, at, infos.own(n, ds, hs, d, at), a, u, b, has, w)
    case Nt.Side.value{} 1n+(+p):
      +c2 = S.Def.code(ds, d)
      +z2 = Fc.Def.size(c2)
      +i2 = S.Def.info(ds, d)
      +ns2 = B.Def.own(ds, d)
      value.made(Dr.Def.values(c2, i2, S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, z2), Dr.Acts.of(z2)), n, ds, hs, d, at, Dr.Oracle.of(1n+p, z2), Dr.Acts.of(z2), x2 => Fa.Def.value(Dr.Info.ds(i2), c2), x2 => Ps.Side.specs(Nt.Side.value{}, ns2, Dr.Info.ds(i2), c2), {==}, Cx.kept.to(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, S.Def.code(ds, d), B.Def.own(ds, d), B.Def.own(ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(ds, d))), {==}, {==}, Cx.value.kept(p, ds, d, H.own.info(ds, d))), (%Cx.specs.value(p, ds, d) : Li.All(_, H.Tpls(n, ds, hs)); a), u, b, (%Cx.value.opt(p, ds, d) : Get(Bp.Opt.blocks(_), u, b); (%Cx.blocks.value(1n+p, ds, d) : Get(_, u, b); has)), a22 => has22 => plain.right(n, ds, hs, ok, Nt.Side.value{}, ns2, d, at, infos.own(n, ds, hs, d, at), a22, u, b, has22, w))
    case Nt.Side.tree{} 0n:
      plain.right(n, ds, hs, ok, s, B.Def.scope(ds, d), d, at, infos.scope(n, ds, hs, d), a, u, b, has, w)
    case Nt.Side.tree{} 1n+_:
      plain.right(n, ds, hs, ok, s, B.Def.scope(ds, d), d, at, infos.scope(n, ds, hs, d), a, u, b, has, w)

def def.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs), +s: Nt.Side, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +u: Nat, +b: Fl.Block, +p: R.True(Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, Ow.Name(ds, d)})),
  +has: Bs.Hit(Ph.Blocks(n, ds, hs), Nt.Fn.def{s, Ow.Name(ds, d), u}, b)) -> Right(n, ds, hs, Nt.Fn.def{s, Ow.Name(ds, d), u}, b):
  def.right(s, n, n, ds, hs, ok, d, at, Ph.def.all(n, ds, hs, s, Ow.Name(ds, d), d, (ok, (at, p))), u, b,
    (%at : Get(W.Side.blocks(_, s, Bd.Known.of(n, ds)), u, b); Bs.find.get(W.Home.blocks(Nt.Home.def{s, Ow.Name(ds, d)}, n, ds), Nt.Home.def{s, Ow.Name(ds, d)}, u, b, W.home.named(Nt.Home.def{s, Ow.Name(ds, d)}, n, ds), (%Ph.home.block(n, ds, hs, ok, s, Ow.Name(ds, d), u, p) : {_ == Some{b} : Maybe<&2, Fl.Block>}; has))), within(n, ds, hs, ok, Nt.Fn.def{s, Ow.Name(ds, d), u}, b, has))

# Each block
# ----------

def block.of(f: Nt.Fn, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs), +t: Dr.Tpl, +c: Fl.Code, +has: Bs.Hit(Ph.Blocks(n, ds, hs), f, Dr.Tpl.block(t, f, c)),
  +e: {D.Spec.at(B.Book.env(n, ds, hs), f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> N.Block.right(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), f, t, c):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      +p = Bp.Book.prog(n, ds, hs)
      +E = B.Book.env(n, ds, hs)
      +j = {f : Nt.Fn}
      Kn.book.case(ds, k, N.Block.right(p, E, j, t, c), g => f0 => Ph.none.case(N.Block.right(p, E, j, t, c), s, u, n, ds, hs, k, t, g, f0, e),
        +d => +at => done.right(p, E, j, t, c, e, (+g2 = {Kn.name(ds, k, d, at) : {k == Ow.Name(ds, d) : List<&2, Word(8n)>}}; +p2 = {By.bool.of(Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, k}), b2 => R.True(b2), q => {==}, q => K.none.some(Fl.Block, {False{} == True{} : Bool}, Dr.Tpl.block(t, j, c), (%{(+f2 = {Nt.Fn.def{s, k, u} : Nt.Fn}; +ps = Fs.Parts.blocks(W.Parts.of(hs, n, ds)); Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, Ph.Start(ds), ps), f2), Fl.Block.find(ps, f2), None{}, P.find.skip(Ph.Start(ds), ps, f2, P.find.other(Ph.Start(ds), Nt.Home.rt{}, Fs.Prog.start(), Nt.Home.def{s, k}, u, {==}, Ph.start.named(ds))), P.parts.none(W.Parts.of(hs, n, ds), Nt.Home.def{s, k}, u, q, Ph.parts.named(n, ds, hs, ok)))) : {Fl.Block.find(Ph.Blocks(n, ds, hs), Nt.Fn.def{s, k, u}) == None{} : Maybe<&2, Fl.Block>}} : {_ == Some{Dr.Tpl.block(t, j, c)} : Maybe<&2, Fl.Block>}; has))) : R.True(Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, k}))}; %Equal.sym(List<&2, Word(8n)>, k, Ow.Name(ds, d), g2) : Right(n, ds, hs, Nt.Fn.def{s, _, u}, Dr.Tpl.block(t, j, c)); def.at(n, ds, hs, ok, s, d, (%g2 : S.Def.at(ds, _, d); at), u, Dr.Tpl.block(t, j, c), (%g2 : R.True(Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, _})); p2), (%g2 : Bs.Hit(Ph.Blocks(n, ds, hs), Nt.Fn.def{s, _, u}, Dr.Tpl.block(t, j, c)); has)))))
    case Nt.Fn.rt{+u}:
      +p3 = Bp.Book.prog(n, ds, hs)
      +E = B.Book.env(n, ds, hs)
      +f4 = {Nt.Fn.rt{u} : Nt.Fn}
      +b = Dr.Tpl.block(t, f4, c)
      Lo.or.first(D.Rt.tpl(u), D.Spec.find(H.Tpls(n, ds, hs), f4), t, N.Block.right(p3, E, f4, t, c), e, a => {\{Tuple: +c2 => \{Tuple: e2 => r => (+f22 = {Nt.Fn.rt{u} : Nt.Fn}; %code.same(t, f22, c2, c, K.some.inj(Fl.Block, Dr.Tpl.block(t, f22, c2), Dr.Tpl.block(t, f22, c), Equal.trans(Maybe<&2, Fl.Block>, Some{Dr.Tpl.block(t, f22, c2)}, Fl.Block.find(Fs.Prog.blocks(p3), f22), Some{Dr.Tpl.block(t, f22, c)}, Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p3), f22), Some{Dr.Tpl.block(t, f22, c2)}, e2), has))) : N.Block.right(p3, E, f22, t, _); r); \{}}; \{}} : @h2: (&c22: Fl.Code -> &_2: {Fl.Block.find(Fs.Prog.blocks(p3), Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c22)} : Maybe<&2, Fl.Block>} -> N.Block.right(p3, E, Nt.Fn.rt{u}, t, c22)) -> N.Block.right(p3, E, Nt.Fn.rt{u}, t, c)}(S.rt.ok(p3, E, u, t, a)), +a => done.right(p3, E, f4, t, c, e, {\{Tuple: +i => \{Tuple: g3 => e3 => (+E = B.Book.env(n, ds, hs); +ns = W.Start.infos(ds); %Equal.sym(Nat, u, Nat.add(i, Fs.Prog.start()), g3) : Right(n, ds, hs, Nt.Fn.rt{_}, b); Pr.start.right(E, ns, X.scope.ok([W.Main()], ds), Px.has.start(B.Start.specs(ds), ds, H.Tpls(n, ds, hs), 0n, H.start.all(n, ds, hs), Px.start.up(Fs.Prog.start(), ns, Pr.Start.code(E)), Pf.start.flags(Fs.Prog.start(), ns, Pr.Start.code(E))), B.book.entries(n, ds, hs), Bp.Book.prog(n, ds, hs), trees(n, ds, hs, ok), i, b, e3, within(n, ds, hs, ok, f4, b, has))); \{}}; \{}} : @h3: Bs.Place(Ph.Start(ds), Fs.Prog.start(), u, b) -> Right(n, ds, hs, Nt.Fn.rt{u}, b)}({\{Tuple: +i3 => g0 => (+g22 = {g0 : {Nat.add(Fs.Prog.start(), i3) == u : Nat}}; %g22 : Bs.Place(Ph.Start(ds), Fs.Prog.start(), _, b); Bs.find.place(Ph.Start(ds), Nt.Home.rt{}, Fs.Prog.start(), Nat.add(Fs.Prog.start(), i3), b, Ph.start.named(ds), {\{Tuple: +c3 => e0 => (+f3 = {Nt.Fn.rt{Nat.add(Fs.Prog.start(), i3)} : Nt.Fn}; +ps2 = Fs.Parts.blocks(W.Parts.of(hs, n, ds)); +e22 = {e0 : {Fl.Block.find(Ph.Start(ds), f3) == Some{Dr.Tpl.block(t, f3, c3)} : Maybe<&2, Fl.Block>}}; Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(Ph.Start(ds), f3), Some{Dr.Tpl.block(t, f3, c3)}, Some{b}, e22, (%e22 : {P.Find.or(_, Fl.Block.find(ps2, f3)) == Some{b} : Maybe<&2, Fl.Block>}; (%P.find.append(Ph.Start(ds), ps2, f3) : {_ == Some{b} : Maybe<&2, Fl.Block>}; (%Equal.sym(Nat, Nat.add(Fs.Prog.start(), i3), u, g22) : Bs.Hit(Ph.Blocks(n, ds, hs), Nt.Fn.rt{_}, b); has))))); \{}} : @h22: Fi.There(Ph.Start(ds), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i3)}, t) -> Bs.Hit(Ph.Start(ds), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i3)}, b)}(Ph.start.there(Ph.Start(ds), Nat.add(Fs.Prog.start(), i3), t, Pr.start.has(ds, Pg.Program.name.main(), W.Start.infos(ds), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i3)}, t, (%Equal.sym(Nat, Nat.add(Fs.Prog.start(), i3), u, g22) : Lo.Found(B.Start.specs(ds), Nt.Fn.rt{_}, t); Lo.rt.find(n, ds, hs, u, t, a))))))); \{}} : @s2: Sigma<&2, &2, Nat, i2 => {Nat.add(Fs.Prog.start(), i2) == u : Nat}> -> Bs.Place(Ph.Start(ds), Fs.Prog.start(), u, b)}(Ph.le.split(Fs.Prog.start(), u, Ph.found.from(B.Start.specs(ds), Nt.Home.rt{}, Fs.Prog.start(), u, t, H.fine.named(B.Start.specs(ds), Nt.Home.rt{}, Fs.Prog.start(), H.start.fine(ds)), Lo.rt.find(n, ds, hs, u, t, a)))))))

def B.book.block(n, ds, hs, ok, f, t, c, has, e):
  block.of(f, n, ds, hs, ok, t, c, has, e)

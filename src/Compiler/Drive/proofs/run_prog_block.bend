# Drive: book.block, each block of a program ends right
# =====================================================
#
# The program finds the block of a def in its home. There it is one of the optimizer's
# (made_calls.bend, made_values.bend) or a plain one (../../Flat/proofs/run_spec.bend).

import Base
import ../../shared.bend as Cfg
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

def Right(~limits: Cfg.Limits, -n: Nat, -ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, -f: Nt.Fn, -b: Fl.Block) -> Type:
  Pr.Done(Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), f, b)

# the template and the code of a block are the only ones
def right.same(-p: Fs.Prog, -E: D.Env, +f: Nt.Fn, +t: Dr.Tpl, +c: Fl.Code, +t2: Dr.Tpl, +c2: Fl.Code, e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>},
  o: R.P2({D.Spec.at(E, f) == Some{t2} : Maybe<&2, Dr.Tpl>}, {Dr.Tpl.block(t, f, c) == Dr.Tpl.block(t2, f, c2) : Fl.Block}), r: N.Block.right(p, E, f, t2, c2)) -> N.Block.right(p, E, f, t, c):
  (a, g) = o
  +q = {K.some.inj(Dr.Tpl, t2, t, Equal.trans(Maybe<&2, Dr.Tpl>, Some{t2}, D.Spec.at(E, f), Some{t}, Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, f), Some{t2}, a), e)) : {t2 == t : Dr.Tpl}}
  %q : N.Block.right(p, E, f, _, c)
  %code.same(t2, f, c2, c, Equal.sym(Fl.Block, Dr.Tpl.block(t2, f, c), Dr.Tpl.block(t2, f, c2), (%Equal.sym(Dr.Tpl, t2, t, q) : {Dr.Tpl.block(_, f, c) == Dr.Tpl.block(t2, f, c2) : Fl.Block}; g))) : N.Block.right(p, E, f, t2, _)
  r

def done.right(-p: Fs.Prog, -E: D.Env, +f: Nt.Fn, +t: Dr.Tpl, +c: Fl.Code, e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, d: Pr.Done(p, E, f, Dr.Tpl.block(t, f, c))) -> N.Block.right(p, E, f, t, c):
  (t2, (c2, (o, r))) = d
  right.same(p, E, f, t, c, t2, c2, e, o, r)

# what the optimizer's laws say of a block
def own.drop(-E: D.Env, -f: Nt.Fn, -t: Dr.Tpl, -c: Fl.Code, -b: Fl.Block, o: R.P2(S.Own(E, f, t), {b == Dr.Tpl.block(t, f, c) : Fl.Block})) -> R.P2({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {b == Dr.Tpl.block(t, f, c) : Fl.Block}):
  ((a, _), g) = o
  (a, g)

def done.drop(-p: Fs.Prog, -E: D.Env, -f: Nt.Fn, -b: Fl.Block, d: S.Block.done(p, E, f, b)) -> Pr.Done(p, E, f, b):
  (t, (c, (o, r))) = d
  (t, (c, (own.drop(E, f, t, c, b, o), r)))

# What the plain blocks ask
# -------------------------

def Infos(~limits: Cfg.Limits, -ns: Nm.Trie<Fc.Info>, -n: Nat, -ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>) -> Type:
  Pr.Infos.are_true(~limits, ns, B.Book.env(~limits, n, ds, hs))

# what a def knows of the others, and of itself, is true
def infos.scope(~limits: Cfg.Limits, -n: Nat, +ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, +d: Bk.Def) -> Infos(~limits, B.Def.scope(~limits, ds, d), n, ds, hs):
  X.scope.ok(~limits, Bd.Def.names(d), ds)

def infos.own(~limits: Cfg.Limits, -n: Nat, +ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, +d: Bk.Def, at: S.Def.at(ds, Ow.Name(ds, d), d)) -> Infos(~limits, B.Def.own(~limits, ds, d), n, ds, hs):
  X.set.ok(~limits, Ow.Name(ds, d), S.Def.info(~limits, ds, d), B.Def.scope(~limits, ds, d), ds, Kn.info(~limits, ds, Ow.Name(ds, d), d, at), infos.scope(~limits, n, ds, hs, d))

# the blocks of the code of a def, with its list of arguments
def trees.of(~limits: Cfg.Limits, cd: Cd.Def, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, -ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, e: {cd == Cd.Def.fun{k, dead, c} : Cd.Def}, a: Li.All(Ps.Side.specs(Nt.Side.tree{}, ns, as, cd), H.Tpls(~limits, n, ds, hs))) ->
  Pr.Has(Ps.Side.specs(Nt.Side.tree{}, Nm.Trie.empty{}, Nil{}, Cd.Def.fun{k, dead, c}), B.Book.env(~limits, n, ds, hs)):
  Px.side.has(~limits, Nt.Side.tree{}, Nm.Trie.empty{}, Nil{}, Cd.Def.fun{k, dead, c}, ds, H.Tpls(~limits, n, ds, hs), (%e : Li.All(Ps.Side.specs(Nt.Side.tree{}, ns, as, _), H.Tpls(~limits, n, ds, hs)); a))

# the frame that waits for this list is the block 3
def joined.flat(r: Fa.Flat, +k: List<&2, Word(8n)>) -> Bs.Hit(Fa.Flat.blocks(r, Nt.Fn.tree(k), 1n, [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Pr.Joined.block(k)]), Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Pr.Joined.block(k)):
  match r:
    case Fa.Flat{+c, +bs, _}:
      +h = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      +f = {Nt.Fn.def{Nt.Side.tree{}, k, 3n} : Nt.Fn}
      +r3 = {Con{Pr.Joined.block(k), Fa.Blocks.rev(bs, Nil{})} : List<&2, Fl.Block>}
      +r2 = {Con{Fa.Block.pap(k, True{}), r3} : List<&2, Fl.Block>}
      +r1 = {Con{Fa.Block.pap(k, False{}), r2} : List<&2, Fl.Block>}
      Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(Con{Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, c}, r1}, f), Fl.Block.find(r1, f), Some{Pr.Joined.block(k)}, Bs.number.skip(h, 0n, 3n, Fl.Way.run{}, 1n, c, r1, {==}),
        Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(r1, f), Fl.Block.find(r2, f), Some{Pr.Joined.block(k)}, Bs.number.skip(h, 1n, 3n, Fl.Way.fun{False{}}, 2n, Block.code(Fa.Block.pap(k, False{})), r2, {==}),
          Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(r2, f), Fl.Block.find(r3, f), Some{Pr.Joined.block(k)}, Bs.number.skip(h, 2n, 3n, Fl.Way.fun{True{}}, 2n, Block.code(Fa.Block.pap(k, True{})), r3, {==}),
            Bs.number.hit(h, 3n, Fl.Way.frame{}, 1n, Block.code(Pr.Joined.block(k)), Fa.Blocks.rev(bs, Nil{})))))

def joined.of(cd: Cd.Def, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, e: {cd == Cd.Def.fun{k, dead, c} : Cd.Def}) -> Bs.Hit(Fa.Def.tree(ns, cd), Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Pr.Joined.block(k)):
  %Equal.sym(Cd.Def, cd, Cd.Def.fun{k, dead, c}, e) : Bs.Hit(Fa.Def.tree(ns, _), Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Pr.Joined.block(k))
  joined.flat(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 4n), k)

# what the program has for the def k, if this is a function with the code c
def Tree(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code) -> Data:
  R.P2(Pr.Has(Ps.Side.specs(Nt.Side.tree{}, Nm.Trie.empty{}, Nil{}, Cd.Def.fun{k, dead, c}), B.Book.env(~limits, n, ds, hs)), Pr.Joined.in(Bp.Book.prog(~limits, n, ds, hs), k))

def tree.def(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +h: R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{Nt.Side.tree{}, k})), +d: Bk.Def, +at: S.Def.at(ds, k, d),
  +e: {S.Def.code(ds, d) == Cd.Def.fun{k, dead, c} : Cd.Def}) -> Tree(~limits, n, ds, hs, k, dead, c):
  (trees.of(~limits, S.Def.code(ds, d), n, ds, hs, k, dead, c, B.Def.scope(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), e, Ph.def.all(~limits, n, ds, hs, Nt.Side.tree{}, k, d, (ok, (at, h)))),
    (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.def{Nt.Side.tree{}, k, 3n}), Fl.Block.find(W.Home.blocks(~limits, Nt.Home.def{Nt.Side.tree{}, k}, n, ds), Nt.Fn.def{Nt.Side.tree{}, k, 3n}), Ph.home.block(~limits, n, ds, hs, ok, Nt.Side.tree{}, k, 3n, h)) :
      {_ == Some{Pr.Joined.block(k)} : Maybe<&2, Fl.Block>};
      (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, at) : Bs.Hit(W.Side.blocks(~limits, _, Nt.Side.tree{}, Bd.Known.of(~limits, n, ds)), Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Pr.Joined.block(k));
        joined.of(S.Def.code(ds, d), B.Def.scope(~limits, ds, d), k, dead, c, e))))

def trees.at(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +e: {Cd.Def.find(Bw.Book.made(ds), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>},
  +h: R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{Nt.Side.tree{}, k}))) -> Tree(~limits, n, ds, hs, k, dead, c):
  Kn.book.case(ds, k, Tree(~limits, n, ds, hs, k, dead, c),
    _ => f0 => K.none.some(Cd.Def, Tree(~limits, n, ds, hs, k, dead, c), Cd.Def.fun{k, dead, c}, Equal.trans(Maybe<&2, Cd.Def>, None{}, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.fun{k, dead, c}}, Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), None{}, f0), e)),
    d => at => tree.def(~limits, n, ds, hs, ok, k, dead, c, h, d, at,
      K.some.inj(Cd.Def, S.Def.code(ds, d), Cd.Def.fun{k, dead, c}, Equal.trans(Maybe<&2, Cd.Def>, Some{S.Def.code(ds, d)}, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.fun{k, dead, c}}, Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{S.Def.code(ds, d)}, Kn.code(~limits, ds, k, d, at)), e))))

def trees(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs)) -> Pr.Trees(Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs)):
  k => dead => c => e => h => trees.at(~limits, n, ds, hs, ok, k, dead, c, e, h)

# the code of a found block names the homes of the program
def in.same(b: Fl.Block, -E: D.Env, -p: Fs.Prog, h: R.True(Wi.Block.in(Some{b}, S.Env.names(E), S.Prog.parts(p)))) -> Pr.Block.in(b, E, p):
  match b:
    case Fl.Block{_, _, _, _}:
      h

def within(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(~limits, n, ds, hs), +f: Nt.Fn, +b: Fl.Block, +has: Bs.Hit(Ph.Blocks(~limits, n, ds, hs), f, b)) -> Pr.Block.in(b, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs)):
  +p = Bp.Book.prog(~limits, n, ds, hs)
  +bk = Bd.Defs.of(ds)
  in.same(b, B.Book.env(~limits, n, ds, hs), p, (%has : R.True(Wi.Block.in(_, bk, S.Prog.parts(p)));
    Wi.find.in(Ph.Blocks(~limits, n, ds, hs), f, bk, S.Prog.parts(p), Wi.blocks.in(p, bk, K.and.r(Bp.Homes.are_once(hs), Bp.Prog.is_closed(p, bk), ok)))))

# A plain block
# -------------

def Get(-bs: List<&2, Fl.Block>, -u: Nat, -b: Fl.Block) -> Data:
  {List.get(&2, Fl.Block, bs, u) == Some{b} : Maybe<&2, Fl.Block>}

# The program and the environment are opened here alone, with the block a variable
def right.mk(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +f: Nt.Fn, +b: Fl.Block, h: Pr.Done(Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), f, b)) -> Right(~limits, n, ds, hs, f, b):
  h

def plain.right(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), infos: Infos(~limits, ns, n, ds, hs),
  a: Li.All(Ps.Side.specs(s, ns, Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d)), H.Tpls(~limits, n, ds, hs)), +u: Nat, +b: Fl.Block, has: Get(Pl.Side.blocks(s, ns, Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d)), u, b),
  w: Pr.Block.in(b, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs))) -> Right(~limits, n, ds, hs, Nt.Fn.def{s, Ow.Name(ds, d), u}, b):
  right.mk(~limits, n, ds, hs, Nt.Fn.def{s, Ow.Name(ds, d), u}, b, Pr.side.right(~limits, B.Book.env(~limits, n, ds, hs), Ow.Name(ds, d), d, at, s, ns, infos, Px.side.has(~limits, s, ns, Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d), ds, H.Tpls(~limits, n, ds, hs), a), B.book.entries(~limits, n, ds, hs),
    B.book.entries(~limits, n, ds, hs)(Ow.Name(ds, d), S.Def.code(ds, d), Kn.code(~limits, ds, Ow.Name(ds, d), d, at)), Bp.Book.prog(~limits, n, ds, hs), trees(~limits, n, ds, hs, ok), u, b, has, w))

# What the optimizer made
# -----------------------

# fit: it keeps these blocks
def call.if(~limits: Cfg.Limits, fit: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +or: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, -lg: List<&2, Dr.Choice>, -flat: Unit -> List<&2, Fl.Block>, -plain: Unit -> List<&2, D.Spec>,
  +q: {Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), or, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, a: Li.All(B.Blocks.specs.if(fit, w, S.Def.ctx(~limits, ds, Nt.Side.call{}, d), plain), H.Tpls(~limits, n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat)), u, b), k: @a: Li.All(plain(Unit{}), H.Tpls(~limits, n, ds, hs)) -> @has: Get(flat(Unit{}), u, b) -> Right(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b)) -> Right(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b):
  match fit:
    case True{}:
      right.mk(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b, done.drop(Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b, Ow.calls.done(~limits, n, ds, hs, d, at, or, z, bs, w, h, q, a, Bp.Book.prog(~limits, n, ds, hs), u, b, has)))
    case False{}:
      k(a, has)

def call.made(~limits: Cfg.Limits, r: Dr.Blocks, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +or: Dr.Oracle, +z: Nat, -flat: Unit -> List<&2, Fl.Block>, -plain: Unit -> List<&2, D.Spec>,
  +q: {Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), or, z) == r : Dr.Blocks}, a: Li.All(B.Blocks.specs(r, S.Def.ctx(~limits, ds, Nt.Side.call{}, d), plain), H.Tpls(~limits, n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), u, b), k: @a: Li.All(plain(Unit{}), H.Tpls(~limits, n, ds, hs)) -> @has: Get(flat(Unit{}), u, b) -> Right(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b)) -> Right(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{+or2, +lg}}:
      call.if(~limits, Dr.Blocks.fit(bs), n, ds, hs, d, at, or, z, bs, w, Dr.Chooser{or2, lg}, lg, flat, plain, q, a, u, b, has, k)
    case Dr.Blocks{None{}, _, _}:
      k(a, has)

def value.if(~limits: Cfg.Limits, fit: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +or: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, -lg: List<&2, Dr.Choice>, -flat: Unit -> List<&2, Fl.Block>, -plain: Unit -> List<&2, D.Spec>,
  +q: {Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), or, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +g: R.True(S.Todos.go_down(S.World.todos(w), Dr.World.count(w), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d))))),
  a: Li.All(B.Blocks.specs.if(fit, w, S.Def.ctx(~limits, ds, Nt.Side.value{}, d), plain), H.Tpls(~limits, n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat)), u, b), k: @a: Li.All(plain(Unit{}), H.Tpls(~limits, n, ds, hs)) -> @has: Get(flat(Unit{}), u, b) -> Right(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b)) -> Right(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b):
  match fit:
    case True{}:
      right.mk(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b, done.drop(Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b, Ow.values.done(~limits, n, ds, hs, d, at, or, z, bs, w, h, q, g, a, Bp.Book.prog(~limits, n, ds, hs), u, b, has)))
    case False{}:
      k(a, has)

def value.made(~limits: Cfg.Limits, r: Dr.Blocks, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +or: Dr.Oracle, +z: Nat, -flat: Unit -> List<&2, Fl.Block>, -plain: Unit -> List<&2, D.Spec>,
  +q: {Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), or, z) == r : Dr.Blocks}, kn: Sx.Kept(~limits, r, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, S.Def.code(ds, d), B.Def.own(~limits, ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d)))),
  a: Li.All(B.Blocks.specs(r, S.Def.ctx(~limits, ds, Nt.Side.value{}, d), plain), H.Tpls(~limits, n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), u, b), k: @a: Li.All(plain(Unit{}), H.Tpls(~limits, n, ds, hs)) -> @has: Get(flat(Unit{}), u, b) -> Right(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b)) -> Right(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{+or2, +lg}}:
      (g, _) = kn
      value.if(~limits, Dr.Blocks.fit(bs), n, ds, hs, d, at, or, z, bs, w, Dr.Chooser{or2, lg}, lg, flat, plain, q, g, a, u, b, has, k)
    case Dr.Blocks{None{}, _, _}:
      k(a, has)

# The blocks of a side
# --------------------

def call.right(~limits: Cfg.Limits, +p: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), a: Li.All(B.Def.specs(~limits, Nt.Side.call{}, 1n+p, ds, d), H.Tpls(~limits, n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Opt.blocks(Dr.Call.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))), u, b), +w: Pr.Block.in(b, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs))) -> Right(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.call{}, Ow.Name(ds, d), u}, b):
  +c = S.Def.code(ds, d)
  +z = Fc.Def.size(c)
  +i = S.Def.info(~limits, ds, d)
  +ns = B.Def.own(~limits, ds, d)
  call.made(~limits, Dr.Def.calls(~limits, c, i, S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(~limits, z)), n, ds, hs, d, at, Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(~limits, z), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(~limits, ds, d)), Dr.Info.ds(i), c), x => Ps.Side.specs(Nt.Side.call{}, ns, Dr.Info.ds(i), c), {==}, (%Cx.specs.call(~limits, p, ds, d) : Li.All(_, H.Tpls(~limits, n, ds, hs)); a), u, b,
    (%Cx.call.opt(~limits, p, ds, d) : Get(Bp.Opt.blocks(_), u, b); has), a2 => has2 => plain.right(~limits, n, ds, hs, ok, Nt.Side.call{}, ns, d, at, infos.own(~limits, n, ds, hs, d, at), a2, u, b, has2, w))

def value.right(~limits: Cfg.Limits, +p: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), a: Li.All(B.Def.specs(~limits, Nt.Side.value{}, 1n+p, ds, d), H.Tpls(~limits, n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Opt.blocks(Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))), u, b), +w: Pr.Block.in(b, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs))) -> Right(~limits, n, ds, hs, Nt.Fn.def{Nt.Side.value{}, Ow.Name(ds, d), u}, b):
  +c = S.Def.code(ds, d)
  +z = Fc.Def.size(c)
  +i = S.Def.info(~limits, ds, d)
  +ns = B.Def.own(~limits, ds, d)
  value.made(~limits, Dr.Def.values(~limits, c, i, S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(~limits, z)), n, ds, hs, d, at, Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(~limits, z), x => Fa.Def.value(Dr.Info.ds(i), c), x => Ps.Side.specs(Nt.Side.value{}, ns, Dr.Info.ds(i), c), {==},
    Cx.kept.to(~limits, Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, S.Def.code(ds, d), B.Def.own(~limits, ds, d), B.Def.own(~limits, ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d))), {==}, {==}, Cx.value.kept(~limits, p, ds, d, H.own.info(~limits, ds, d))), (%Cx.specs.value(~limits, p, ds, d) : Li.All(_, H.Tpls(~limits, n, ds, hs)); a), u, b,
    (%Cx.value.opt(~limits, p, ds, d) : Get(Bp.Opt.blocks(_), u, b); has), a2 => has2 => plain.right(~limits, n, ds, hs, ok, Nt.Side.value{}, ns, d, at, infos.own(~limits, n, ds, hs, d, at), a2, u, b, has2, w))

def def.right(~limits: Cfg.Limits, s: Nt.Side, m: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), a: Li.All(B.Def.specs(~limits, s, m, ds, d), H.Tpls(~limits, n, ds, hs)), +u: Nat, +b: Fl.Block,
  has: Get(Bp.Def.blocks(~limits, Bd.Known.of(~limits, m, ds), s, d), u, b), +w: Pr.Block.in(b, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs))) -> Right(~limits, n, ds, hs, Nt.Fn.def{s, Ow.Name(ds, d), u}, b):
  match s m:
    case Nt.Side.call{} 0n:
      plain.right(~limits, n, ds, hs, ok, Nt.Side.call{}, B.Def.own(~limits, ds, d), d, at, infos.own(~limits, n, ds, hs, d, at), a, u, b, has, w)
    case Nt.Side.call{} 1n+(+p):
      call.right(~limits, p, n, ds, hs, ok, d, at, a, u, b, (%Cx.blocks.call(~limits, 1n+p, ds, d) : Get(_, u, b); has), w)
    case Nt.Side.value{} 0n:
      plain.right(~limits, n, ds, hs, ok, Nt.Side.value{}, B.Def.own(~limits, ds, d), d, at, infos.own(~limits, n, ds, hs, d, at), a, u, b, has, w)
    case Nt.Side.value{} 1n+(+p):
      value.right(~limits, p, n, ds, hs, ok, d, at, a, u, b, (%Cx.blocks.value(~limits, 1n+p, ds, d) : Get(_, u, b); has), w)
    case Nt.Side.tree{} 0n:
      plain.right(~limits, n, ds, hs, ok, Nt.Side.tree{}, B.Def.scope(~limits, ds, d), d, at, infos.scope(~limits, n, ds, hs, d), a, u, b, has, w)
    case Nt.Side.tree{} 1n+_:
      plain.right(~limits, n, ds, hs, ok, Nt.Side.tree{}, B.Def.scope(~limits, ds, d), d, at, infos.scope(~limits, n, ds, hs, d), a, u, b, has, w)

# The blocks of a program
# -----------------------

# without its part, a home has no block there
def no.block(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(~limits, n, ds, hs), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, q: {Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k}) == False{} : Bool}) ->
  {Fl.Block.find(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.def{s, k, u}) == None{} : Maybe<&2, Fl.Block>}:
  +f = {Nt.Fn.def{s, k, u} : Nt.Fn}
  +ps = Fs.Parts.blocks(W.Parts.of(~limits, hs, n, ds))
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, Ph.Start(~limits, ds), ps), f), Fl.Block.find(ps, f), None{},
    P.find.skip(Ph.Start(~limits, ds), ps, f, P.find.other(Ph.Start(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), Nt.Home.def{s, k}, u, {==}, Ph.start.named(~limits, ds))),
    P.parts.none(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k}, u, q, Ph.parts.named(~limits, n, ds, hs, ok)))

def part.if(~limits: Cfg.Limits, b: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +b0: Fl.Block, q: {Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k}) == b : Bool},
  has: Bs.Hit(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.def{s, k, u}, b0)) -> R.True(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(Fl.Block, {False{} == True{} : Bool}, b0, (%no.block(~limits, n, ds, hs, ok, s, k, u, q) : {_ == Some{b0} : Maybe<&2, Fl.Block>}; has))

# the block u of the side s of the def k is the one of this place
def home.get(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +b: Fl.Block, p: R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})),
  has: Bs.Hit(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.def{s, k, u}, b)) -> Get(W.Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), u, b):
  Bs.find.get(W.Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, u, b, W.home.named(~limits, Nt.Home.def{s, k}, n, ds), (%Ph.home.block(~limits, n, ds, hs, ok, s, k, u, p) : {_ == Some{b} : Maybe<&2, Fl.Block>}; has))

def def.at(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +s: Nt.Side, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +u: Nat, +b: Fl.Block, +p: R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, Ow.Name(ds, d)})),
  +has: Bs.Hit(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.def{s, Ow.Name(ds, d), u}, b)) -> Right(~limits, n, ds, hs, Nt.Fn.def{s, Ow.Name(ds, d), u}, b):
  def.right(~limits, s, n, n, ds, hs, ok, d, at, Ph.def.all(~limits, n, ds, hs, s, Ow.Name(ds, d), d, (ok, (at, p))), u, b,
    (%at : Get(W.Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)), u, b); home.get(~limits, n, ds, hs, ok, s, Ow.Name(ds, d), u, b, p, has)), within(~limits, n, ds, hs, ok, Nt.Fn.def{s, Ow.Name(ds, d), u}, b, has))

def def.name(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +s: Nt.Side, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), +u: Nat, +b: Fl.Block, +has: Bs.Hit(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.def{s, k, u}, b)) ->
  Right(~limits, n, ds, hs, Nt.Fn.def{s, k, u}, b):
  +g = {Kn.name(~limits, ds, k, d, at) : {k == Ow.Name(ds, d) : List<&2, Word(8n)>}}
  +p = {part.if(~limits, Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k}), n, ds, hs, ok, s, k, u, b, {==}, has) : R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k}))}
  %Equal.sym(List<&2, Word(8n)>, k, Ow.Name(ds, d), g) : Right(~limits, n, ds, hs, Nt.Fn.def{s, _, u}, b)
  def.at(~limits, n, ds, hs, ok, s, d, (%g : S.Def.at(ds, _, d); at), u, b, (%g : R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, _})); p), (%g : Bs.Hit(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.def{s, _, u}, b); has))

# The runtime and the start
# -------------------------

def rt.same(+p: Fs.Prog, +E: D.Env, +u: Nat, +t: Dr.Tpl, +c: Fl.Code, has: Bs.Hit(Fs.Prog.blocks(p), Nt.Fn.rt{u}, Dr.Tpl.block(t, Nt.Fn.rt{u}, c)),
  h: &c2: Fl.Code -> &_: {Fl.Block.find(Fs.Prog.blocks(p), Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c2)} : Maybe<&2, Fl.Block>} -> N.Block.right(p, E, Nt.Fn.rt{u}, t, c2)) -> N.Block.right(p, E, Nt.Fn.rt{u}, t, c):
  (+c2, (e, r)) = h
  +f = {Nt.Fn.rt{u} : Nt.Fn}
  %code.same(t, f, c2, c, K.some.inj(Fl.Block, Dr.Tpl.block(t, f, c2), Dr.Tpl.block(t, f, c), Equal.trans(Maybe<&2, Fl.Block>, Some{Dr.Tpl.block(t, f, c2)}, Fl.Block.find(Fs.Prog.blocks(p), f), Some{Dr.Tpl.block(t, f, c)},
    Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), f), Some{Dr.Tpl.block(t, f, c2)}, e), has))) : N.Block.right(p, E, f, t, _)
  r

# the place of a block of the start
def start.right(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +u: Nat, +b: Fl.Block, w: Pr.Block.in(b, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs)), h: Bs.Place(Ph.Start(~limits, ds), Fs.Prog.start(), u, b)) -> Right(~limits, n, ds, hs, Nt.Fn.rt{u}, b):
  (+i, (g, e)) = h
  +E = B.Book.env(~limits, n, ds, hs)
  +ns = W.Start.infos(~limits, ds)
  %Equal.sym(Nat, u, Nat.add(i, Fs.Prog.start()), g) : Right(~limits, n, ds, hs, Nt.Fn.rt{_}, b)
  Pr.start.right(~limits, E, ns, X.scope.ok(~limits, [W.Main()], ds), Px.has.start(B.Start.specs(~limits, ds), ds, H.Tpls(~limits, n, ds, hs), 0n, H.start.all(~limits, n, ds, hs), Px.start.up(Fs.Prog.start(), ns, Pr.Start.code(E)), Pf.start.flags(Fs.Prog.start(), ns, Pr.Start.code(E))),
    B.book.entries(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs), trees(~limits, n, ds, hs, ok), i, b, e, w)

# the program has the blocks of the start as they are
def start.hit(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +i: Nat, -t: Dr.Tpl, +b: Fl.Block, h: Fi.There(Ph.Start(~limits, ds), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)}, t), has: Bs.Hit(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)}, b)) -> Bs.Hit(Ph.Start(~limits, ds), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)}, b):
  (+c, e0) = h
  +f = {Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)} : Nt.Fn}
  +ps = Fs.Parts.blocks(W.Parts.of(~limits, hs, n, ds))
  +e = {e0 : {Fl.Block.find(Ph.Start(~limits, ds), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}}
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(Ph.Start(~limits, ds), f), Some{Dr.Tpl.block(t, f, c)}, Some{b}, e,
    (%e : {P.Find.or(_, Fl.Block.find(ps, f)) == Some{b} : Maybe<&2, Fl.Block>}; (%P.find.append(Ph.Start(~limits, ds), ps, f) : {_ == Some{b} : Maybe<&2, Fl.Block>}; has)))

def start.place(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +u: Nat, +t: Dr.Tpl, +b: Fl.Block, e: Lo.Found(B.Start.specs(~limits, ds), Nt.Fn.rt{u}, t), has: Bs.Hit(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.rt{u}, b), s: Sigma<&2, &2, Nat, i => {Nat.add(Fs.Prog.start(), i) == u : Nat}>) -> Bs.Place(Ph.Start(~limits, ds), Fs.Prog.start(), u, b):
  (+i, g0) = s
  +g = {g0 : {Nat.add(Fs.Prog.start(), i) == u : Nat}}
  %g : Bs.Place(Ph.Start(~limits, ds), Fs.Prog.start(), _, b)
  Bs.find.place(Ph.Start(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), Nat.add(Fs.Prog.start(), i), b, Ph.start.named(~limits, ds), start.hit(~limits, n, ds, hs, i, t, b,
    Ph.start.there(Ph.Start(~limits, ds), Nat.add(Fs.Prog.start(), i), t, Pr.start.has(ds, Pg.Program.name.main(), W.Start.infos(~limits, ds), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)}, t, (%Equal.sym(Nat, Nat.add(Fs.Prog.start(), i), u, g) : Lo.Found(B.Start.specs(~limits, ds), Nt.Fn.rt{_}, t); e))),
    (%Equal.sym(Nat, Nat.add(Fs.Prog.start(), i), u, g) : Bs.Hit(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.rt{_}, b); has)))

def rt.place(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +u: Nat, +t: Dr.Tpl, +b: Fl.Block, +e: Lo.Found(B.Start.specs(~limits, ds), Nt.Fn.rt{u}, t), has: Bs.Hit(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.rt{u}, b)) -> Bs.Place(Ph.Start(~limits, ds), Fs.Prog.start(), u, b):
  start.place(~limits, n, ds, hs, u, t, b, e, has, Ph.le.split(Fs.Prog.start(), u, Ph.found.from(B.Start.specs(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), u, t, H.fine.named(B.Start.specs(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), H.start.fine(~limits, ds)), e)))

def rt.case(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +u: Nat, +t: Dr.Tpl, +c: Fl.Code, +has: Bs.Hit(Ph.Blocks(~limits, n, ds, hs), Nt.Fn.rt{u}, Dr.Tpl.block(t, Nt.Fn.rt{u}, c)),
  +e: {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.rt{u}) == Some{t} : Maybe<&2, Dr.Tpl>}) -> N.Block.right(Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), Nt.Fn.rt{u}, t, c):
  +p = Bp.Book.prog(~limits, n, ds, hs)
  +E = B.Book.env(~limits, n, ds, hs)
  +f = {Nt.Fn.rt{u} : Nt.Fn}
  +b = Dr.Tpl.block(t, f, c)
  Lo.or.first(D.Rt.tpl(u), D.Spec.find(H.Tpls(~limits, n, ds, hs), f), t, N.Block.right(p, E, f, t, c), e,
    a => rt.same(p, E, u, t, c, has, S.rt.ok(p, E, u, t, a)),
    a => done.right(p, E, f, t, c, e, start.right(~limits, n, ds, hs, ok, u, b, within(~limits, n, ds, hs, ok, f, b, has), rt.place(~limits, n, ds, hs, u, t, b, Lo.rt.find(~limits, n, ds, hs, u, t, a), has))))

# Each block
# ----------

def block.of(~limits: Cfg.Limits, f: Nt.Fn, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +t: Dr.Tpl, +c: Fl.Code, +has: Bs.Hit(Ph.Blocks(~limits, n, ds, hs), f, Dr.Tpl.block(t, f, c)),
  +e: {D.Spec.at(B.Book.env(~limits, n, ds, hs), f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> N.Block.right(Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), f, t, c):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      +p = Bp.Book.prog(~limits, n, ds, hs)
      +E = B.Book.env(~limits, n, ds, hs)
      +j = {Nt.Fn.def{s, k, u} : Nt.Fn}
      Kn.book.case(ds, k, N.Block.right(p, E, j, t, c), g => f0 => Ph.none.case(~limits, N.Block.right(p, E, j, t, c), s, u, n, ds, hs, k, t, g, f0, e),
        d => at => done.right(p, E, j, t, c, e, def.name(~limits, n, ds, hs, ok, s, k, d, at, u, Dr.Tpl.block(t, j, c), has)))
    case Nt.Fn.rt{+u}:
      rt.case(~limits, n, ds, hs, ok, u, t, c, has, e)

def B.book.block(limits, n, ds, hs, ok, f, t, c, has, e):
  block.of(~limits, f, n, ds, hs, ok, t, c, has, e)

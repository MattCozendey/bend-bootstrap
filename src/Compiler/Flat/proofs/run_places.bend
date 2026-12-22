# flat: the blocks of a side and their templates
# ==============================================
#
# A side of a def has its first block, those that Flat writes itself, and then one for each
# site of the code (specs.bend: Code.sites), at the same place and with the same number.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_spec.bend as S
import ../../Drive/proofs/made_names.bend as Mn
import ../../Drive/proofs/tab_kit.bend as B
import ../../Drive/proofs/tab_nat.bend as W
import ../impl.bend as Fa
import ./plain.bend as Pl
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_spec.bend as Pr
import ./run_code.bend as C
import ./run_sites.bend as St
import ./run_shapes.bend as F
import ./run_flat.bend as Ff
# the laws of run_kind.bend are filled there
import ./run_defs.bend as Rd

# What a side is
# --------------

# the first block, then the other ones of the side, then those of the sites
def all.of(+c: Cd.Code, +o: Fa.Place, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +f: Nt.Fn, +then: List<&2, Fl.Block>, h: F.Fit(c, kd, ls, False{})) ->
  {Fa.Flat.blocks(Fa.Code.flat(c, o, Ff.Env.is(ls), n, Nil{}, u), f, n, then) == Con{Fl.Block{f, Fl.Way.run{}, n, C.Code.plain(c, o, ls, n, u)}, List.append(&2, Fl.Block, then, St.Code.blocks(c, o, ls, n, u))} : List<&2, Fl.Block>}:
  +bs = St.Code.blocks(c, o, ls, n, u)
  +b = {Fl.Block{f, Fl.Way.run{}, n, C.Code.plain(c, o, ls, n, u)} : Fl.Block}
  %Equal.sym(Fa.Flat, Fa.Code.flat(c, o, Ff.Env.is(ls), n, Nil{}, u), Ff.Out(c, o, ls, n, Nil{}, u), Ff.flat.is(c, o, kd, ls, n, False{}, h, Nil{}, u)) : {Fa.Flat.blocks(_, f, n, then) == Con{b, List.append(&2, Fl.Block, then, bs)} : List<&2, Fl.Block>}
  Equal.cong(List<&2, Fl.Block>, List<&2, Fl.Block>, xs => Con{b, List.append(&2, Fl.Block, then, xs)}, Fa.Blocks.rev(Fa.Blocks.rev(bs, Nil{}), Nil{}), bs, Ff.rev.back(bs))

# the levels of the first block: K has no arguments yet, the list of them, or the input
def Call.levels() -> List<&2, Ps.Lv>:
  [Ps.Lv.list{Fl.Atom.imm{Fl.Val.nil{}}, 0n}]

def Tree.levels() -> List<&2, Ps.Lv>:
  [Ps.Lv.args()]

def Start.levels() -> List<&2, Ps.Lv>:
  Ps.Lvs.terms(1n, 0n)

def run.fit(-k: List<&2, Word(8n)>, -c: Cd.Code, -kd: List<&2, Cd.Def>, h: K.Df(Cd.Def.run{k, c}, kd)) -> F.Fit(c, kd, Call.levels(), False{}):
  (_, k0) = h
  ((({==}, {==}), Unit{}), k0)

def fun.fit(-k: List<&2, Word(8n)>, -x: Bool, -c: Cd.Code, -kd: List<&2, Cd.Def>, h: K.Df(Cd.Def.fun{k, x, c}, kd)) -> F.Fit(c, kd, Tree.levels(), False{}):
  (_, k0) = h
  ((Unit{}, Unit{}), k0)

def start.fit(-c: Cd.Code, -kd: List<&2, Cd.Def>, h: K.Root(c, kd, K.Sh.term{})) -> F.Fit(c, kd, Start.levels(), False{}):
  (_, k0) = h
  ((Unit{}, Unit{}), k0)

def call.all(+k: List<&2, Word(8n)>, +c: Cd.Code, +ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, +kd: List<&2, Cd.Def>, h: K.Df(Cd.Def.run{k, c}, kd)) ->
  {Fa.Def.call(ns, as, Cd.Def.run{k, c}) == Con{Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Call.levels(), 0n, 1n)}, St.Code.blocks(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Call.levels(), 0n, 1n)} : List<&2, Fl.Block>}:
  all.of(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, kd, Call.levels(), 0n, 1n, Nt.Fn.call(k), Nil{}, run.fit(k, c, kd, h))

# the blocks that Flat writes for the arguments of a function
def Tree.own(+k: List<&2, Word(8n)>) -> List<&2, Fl.Block>:
  [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Pr.Joined.block(k)]

def tree.all(+k: List<&2, Word(8n)>, -x: Bool, +c: Cd.Code, +ns: Nm.Trie<Fc.Info>, +kd: List<&2, Cd.Def>, h: K.Df(Cd.Def.fun{k, x, c}, kd)) ->
  {Fa.Def.tree(ns, Cd.Def.fun{k, x, c}) == Con{Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Tree.levels(), 1n, 4n)}, List.append(&2, Fl.Block, Tree.own(k), St.Code.blocks(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Tree.levels(), 1n, 4n))} : List<&2, Fl.Block>}:
  all.of(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, kd, Tree.levels(), 1n, 4n, Nt.Fn.tree(k), Tree.own(k), fun.fit(k, x, c, kd, h))

def start.all(+c: Cd.Code, +u: Nat, +ns: Nm.Trie<Fc.Info>, +kd: List<&2, Cd.Def>, h: K.Root(c, kd, K.Sh.term{})) ->
  {Fa.Start.flat(u, ns, c) == Con{Fl.Block{Nt.Fn.rt{u}, Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.rt{}, ns}, Start.levels(), 1n, 1n+u)}, St.Code.blocks(c, Fa.Place{Nt.Home.rt{}, ns}, Start.levels(), 1n, 1n+u)} : List<&2, Fl.Block>}:
  all.of(c, Fa.Place{Nt.Home.rt{}, ns}, kd, Start.levels(), 1n, 1n+u, Nt.Fn.rt{u}, Nil{}, start.fit(c, kd, h))

# Sites and blocks
# ----------------

def args.vals(r: Nat, t: Dr.Tab, +so: Dr.Sort, +up: Maybe<&2, Nat>) -> {Dr.Tab.vals(Dr.Tab.news(r, t, so, up)) == Nat.add(r, Dr.Tab.vals(t)) : Nat}:
  match r t:
    case 0n _:
      {==}
    case 1n+(+p) Dr.Tab{+es, +m, +n}:
      Equal.trans(Nat, Dr.Tab.vals(Dr.Tab.news(p, Dr.Tab.new(Dr.Tab{es, m, n}, Dr.Node.any{}, so, up), so, up)), Nat.add(p, 1n+n), 1n+Nat.add(p, n), args.vals(p, Dr.Tab.new(Dr.Tab{es, m, n}, Dr.Node.any{}, so, up), so, up), W.add.succ(p, n))

# a table of n arguments has n values
def tab.vals(+n: Nat) -> {Dr.Tab.vals(Dr.Tab.args(n)) == n : Nat}:
  Equal.trans(Nat, Dr.Tab.vals(Dr.Tab.args(n)), Nat.add(n, 0n), n, args.vals(n, Dr.Tab{Nil{}, 0n, 0n}, Dr.Sort.any{}, None{}), W.add.zero(n))

# how many values the block of a site gets
def Site.count(w: Fl.Way, xs: List<&2, Ps.Lv>) -> Nat:
  match w:
    case Fl.Way.frame{}:
      1n+Ps.Held.count(xs)
    case Fl.Way.fun{_}:
      1n+Ps.Held.count(xs)
    case _:
      Ps.Held.count(xs)

def tpl.site(w: Fl.Way, -f: Cd.Code, +xs: List<&2, Ps.Lv>, -g: Nt.Fn, -c: Fl.Code) -> {Fl.Block{g, w, Site.count(w, xs), c} == Dr.Tpl.block(Ps.Way.tpl(w, f, xs), g, c) : Fl.Block}:
  match w:
    case Fl.Way.frame{}:
      Equal.cong(Nat, Fl.Block, m => Fl.Block{g, Fl.Way.frame{}, m, c}, 1n+Ps.Held.count(xs), Dr.Tab.vals(Dr.Tab.args(1n+Ps.Held.count(xs))), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(1n+Ps.Held.count(xs))), 1n+Ps.Held.count(xs), tab.vals(1n+Ps.Held.count(xs))))
    case Fl.Way.fun{+d}:
      Equal.cong(Nat, Fl.Block, m => Fl.Block{g, Fl.Way.fun{d}, m, c}, 1n+Ps.Held.count(xs), Dr.Tab.vals(Dr.Tab.args(1n+Ps.Held.count(xs))), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(1n+Ps.Held.count(xs))), 1n+Ps.Held.count(xs), tab.vals(1n+Ps.Held.count(xs))))
    case Fl.Way.exp{}:
      Equal.cong(Nat, Fl.Block, m => Fl.Block{g, Fl.Way.exp{}, m, c}, Ps.Held.count(xs), Dr.Tab.vals(Dr.Tab.args(Ps.Held.count(xs))), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(Ps.Held.count(xs))), Ps.Held.count(xs), tab.vals(Ps.Held.count(xs))))
    case Fl.Way.run{}:
      Equal.cong(Nat, Fl.Block, m => Fl.Block{g, Fl.Way.run{}, m, c}, Ps.Held.count(xs), Dr.Tab.vals(Dr.Tab.args(Ps.Held.count(xs))), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(Ps.Held.count(xs))), Ps.Held.count(xs), tab.vals(Ps.Held.count(xs))))

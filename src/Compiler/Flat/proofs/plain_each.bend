# flat: the functions of plain blocks
# ===================================
#
# Select looks for functions that go down an array among the blocks of a def called with arguments,
# with frames (Blocks.are_open). A plain def has no such blocks: so its functions are those of each
# block.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Select/impl.bend as Sl
import ../impl.bend as Fa
import ./plain.bend as Pl

def Same(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>) -> Data:
  {Sl.Home.funs(~limits, bs) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}

# blocks among which no function goes down an array: nothing is joined, and no walk is looked for
def closed(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>, +e: {Sl.Blocks.are_open(bs) == False{} : Bool}) -> Same(~limits, bs):
  %Equal.sym(Bool, Sl.Blocks.are_open(bs), False{}, e) : {Sl.Blocks.sel(Sl.Home.recode(Sl.Open.blocks(~limits, _, bs))) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}
  %Equal.sym(Bool, Sl.Blocks.are_open(bs), False{}, e) : {Sl.Blocks.sel(Sl.Open.recode(_, bs, Sl.Join.room())) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}
  %Equal.sym(Bool, Sl.Blocks.are_open(bs), False{}, e) : {Sl.Funs.if(_, bs) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}
  {==}

def one.closed(f: Nt.Fn, -w: Fl.Way, n: Nat, -c: Fl.Code) -> {Sl.Blocks.are_open([Fl.Block{f, w, n, c}]) == False{} : Bool}:
  match f n:
    case Nt.Fn.def{Nt.Side.call{}, _, _} 0n:
      {==}
    case Nt.Fn.def{Nt.Side.call{}, _, _} 1n+_:
      {==}
    case Nt.Fn.def{Nt.Side.value{}, _, _} _:
      {==}
    case Nt.Fn.def{Nt.Side.tree{}, _, _} _:
      {==}
    case Nt.Fn.rt{_} _:
      {==}

# one block
def one(~limits: Cfg.Limits, b: Fl.Block) -> Same(~limits, [b]):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      closed(~limits, [Fl.Block{f, w, n, c}], one.closed(f, w, n, c))

def bare.closed(f: Nt.Fn, -w: Fl.Way, -c: Fl.Code, -rest: List<&2, Fl.Block>) -> {Sl.Blocks.are_open(Con{Fl.Block{f, w, 0n, c}, rest}) == False{} : Bool}:
  match f:
    case Nt.Fn.def{Nt.Side.call{}, _, _}:
      {==}
    case Nt.Fn.def{Nt.Side.value{}, _, _}:
      {==}
    case Nt.Fn.def{Nt.Side.tree{}, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

# a first block that takes no argument
def bare(~limits: Cfg.Limits, +f: Nt.Fn, +w: Fl.Way, +c: Fl.Code, +rest: List<&2, Fl.Block>) -> Same(~limits, Con{Fl.Block{f, w, 0n, c}, rest}):
  closed(~limits, Con{Fl.Block{f, w, 0n, c}, rest}, bare.closed(f, w, c, rest))

def flat.bare(~limits: Cfg.Limits, r: Fa.Flat, +f: Nt.Fn) -> Same(~limits, Fa.Flat.blocks(r, f, 0n, Nil{})):
  match r:
    case Fa.Flat{+c, +bs, _}:
      bare(~limits, f, Fl.Way.run{}, c, Fa.Blocks.rev(bs, Nil{}))

def flat.tree(~limits: Cfg.Limits, r: Fa.Flat, +k: List<&2, Word(8n)>, +then: List<&2, Fl.Block>) -> Same(~limits, Fa.Flat.blocks(r, Nt.Fn.tree(k), 1n, then)):
  match r:
    case Fa.Flat{_, _, _}:
      {==}

def flat.start(~limits: Cfg.Limits, r: Fa.Flat, +u: Nat) -> Same(~limits, Fa.Flat.blocks(r, Nt.Fn.rt{u}, 1n, Nil{})):
  match r:
    case Fa.Flat{_, _, _}:
      {==}

# the blocks of a def
def call(~limits: Cfg.Limits, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, d: Cd.Def) -> Same(~limits, Fa.Def.call(ns, ds, d)):
  match d:
    case Cd.Def.fun{+k, _, _}:
      +n = List.length(&2, Bool, ds)
      one(~limits, Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, n, Fa.Args.code(k, ds, Fa.Atoms.levels(n, 0n), n)})
    case Cd.Def.run{+k, +c}:
      flat.bare(~limits, Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}]), 0n, Nil{}, 1n), Nt.Fn.call(k))

def vals(~limits: Cfg.Limits, ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>) -> Same(~limits, Fa.Vals.blocks(ds, k, i, all)):
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def tree(~limits: Cfg.Limits, +ns: Nm.Trie<Fc.Info>, d: Cd.Def) -> Same(~limits, Fa.Def.tree(ns, d)):
  match d:
    case Cd.Def.fun{+k, _, +c}:
      flat.tree(~limits, Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 4n), k,
        [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}])
    case Cd.Def.run{_, _}:
      {==}

def start(~limits: Cfg.Limits, +u: Nat, +ns: Nm.Trie<Fc.Info>, +c: Cd.Code) -> Same(~limits, Fa.Start.flat(u, ns, c)):
  flat.start(~limits, Fa.Code.flat(c, Fa.Place{Nt.Home.rt{}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 1n+u), u)

def side(~limits: Cfg.Limits, s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +d: Cd.Def) -> Same(~limits, Pl.Side.blocks(s, ns, ds, d)):
  match s:
    case Nt.Side.call{}:
      call(~limits, ns, ds, d)
    case Nt.Side.value{}:
      vals(~limits, ds, Cd.Def.name(d), 0n, ds)
    case Nt.Side.tree{}:
      tree(~limits, ns, d)

# FACT
def plain(~limits: Cfg.Limits, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def) -> Same(~limits, Pl.Plain.blocks(s, sg, ns, d)):
  side(~limits, s, ns, Pl.Def.args(d), Nv.Def.code(sg, d))

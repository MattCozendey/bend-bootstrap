# flat: the functions of plain blocks
# ===================================
#
# Select makes a fast function for some array functions of the optimizer. A plain def has no such
# one: so the functions of its blocks are those of each block.

import Base
import ../../../Shared/shared.bend as Sd
import ../../shared/wasm/kit.bend as K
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

def Same(+bs: List<&2, Fl.Block>) -> Data:
  {Sl.Home.funs(bs) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}

def by.false(b: Bool, +t: Sl.Walk, +bs: List<&2, Fl.Block>, e: {b == False{} : Bool}) -> {Sl.Funs.of(b, t, bs) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({Sl.Funs.of(True{}, t, bs) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}, e)

def and.no(b: Bool) -> {b && False{} == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# one block
def walk.one(t: Sl.Walk, +h: Nt.Home, +b: Fl.Block) -> {Sl.Walk.is(t, h, [b]) == False{} : Bool}:
  match t:
    case Sl.Walk.none{}:
      {==}
    case Sl.Walk.size{}:
      and.no(Sl.Blocks.has([b], 0n, Nt.Home.fn(h, 0n), Fl.Way.run{}, 2n, Sl.Code.size(Nt.Home.fn(h, 0n), Nt.Home.fn(h, 1n))))
    case Sl.Walk.get{}:
      {==}
    case Sl.Walk.set{}:
      {==}
    case Sl.Walk.new{}:
      {==}

def one(+b: Fl.Block) -> Same([b]):
  +h = Sl.Blocks.home([b])
  +t = Sl.Home.walk(h)
  by.false(Sl.Walk.is(t, h, [b]) && Sl.Blocks.are_called([b]), t, [b],
    (%Equal.sym(Bool, Sl.Walk.is(t, h, [b]), False{}, walk.one(t, h, b)) : {_ && Sl.Blocks.are_called([b]) == False{} : Bool}; {==}))

# a first block that takes no argument
def bare(+f: Nt.Fn, +w: Fl.Way, +c: Fl.Code, +rest: List<&2, Fl.Block>) -> Same(Con{Fl.Block{f, w, 0n, c}, rest}):
  +bs = {Con{Fl.Block{f, w, 0n, c}, rest} : List<&2, Fl.Block>}
  +h = Sl.Blocks.home(bs)
  +t = Sl.Home.walk(h)
  by.false(Sl.Walk.is(t, h, bs) && False{}, t, bs, and.no(Sl.Walk.is(t, h, bs)))

def flat.bare(r: Fa.Flat, +f: Nt.Fn) -> Same(Fa.Flat.blocks(r, f, 0n, Nil{})):
  match r:
    case Fa.Flat{+c, +bs, _}:
      bare(f, Fl.Way.run{}, c, Fa.Blocks.rev(bs, Nil{}))

def flat.tree(r: Fa.Flat, +k: List<&2, Word(8n)>, +then: List<&2, Fl.Block>) -> Same(Fa.Flat.blocks(r, Nt.Fn.tree(k), 1n, then)):
  match r:
    case Fa.Flat{_, _, _}:
      {==}

def flat.start(r: Fa.Flat, +u: Nat) -> Same(Fa.Flat.blocks(r, Nt.Fn.rt{u}, 1n, Nil{})):
  match r:
    case Fa.Flat{_, _, _}:
      {==}

# the blocks of a def
def call(+ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, d: Cd.Def) -> Same(Fa.Def.call(ns, ds, d)):
  match d:
    case Cd.Def.fun{+k, _, _}:
      +n = List.length(&2, Bool, ds)
      one(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, n, Fa.Args.code(k, ds, Fa.Atoms.levels(n, 0n), n)})
    case Cd.Def.run{+k, +c}:
      flat.bare(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}]), 0n, Nil{}, 1n), Nt.Fn.call(k))

def vals(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>) -> Same(Fa.Vals.blocks(ds, k, i, all)):
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def tree(+ns: Nm.Trie<Fc.Info>, d: Cd.Def) -> Same(Fa.Def.tree(ns, d)):
  match d:
    case Cd.Def.fun{+k, _, +c}:
      flat.tree(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 4n), k,
        [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}])
    case Cd.Def.run{_, _}:
      {==}

def start(+u: Nat, +ns: Nm.Trie<Fc.Info>, +c: Cd.Code) -> Same(Fa.Start.flat(u, ns, c)):
  flat.start(Fa.Code.flat(c, Fa.Place{Nt.Home.rt{}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 1n+u), u)

def side(s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +d: Cd.Def) -> Same(Pl.Side.blocks(s, ns, ds, d)):
  match s:
    case Nt.Side.call{}:
      call(ns, ds, d)
    case Nt.Side.value{}:
      vals(ds, Cd.Def.name(d), 0n, ds)
    case Nt.Side.tree{}:
      tree(ns, d)

# FACT
def plain(+s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def) -> Same(Pl.Plain.blocks(s, sg, ns, d)):
  side(s, ns, Pl.Def.args(d), Nv.Def.code(sg, d))

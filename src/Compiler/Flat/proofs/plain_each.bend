# flat: the functions of plain blocks
# ===================================
#
# Select looks for functions that go down an array among the blocks of a def called with arguments,
# with frames (Blocks.are_open). A plain def has no such blocks: so its functions are those of each
# block.

import Base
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

def Same(+bs: List<&2, Fl.Block>) -> Data:
  {Sl.Home.funs(bs) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}

# blocks among which no function goes down an array: nothing is joined, and no walk is looked for
def closed(+bs: List<&2, Fl.Block>, +e: {Sl.Blocks.are_open(bs) == False{} : Bool}) -> Same(bs):
  %Equal.sym(Bool, Sl.Blocks.are_open(bs), False{}, e) : {Sl.Blocks.sel(Sl.Home.recode(Sl.Open.blocks(_, bs))) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}
  %Equal.sym(Bool, Sl.Blocks.are_open(bs), False{}, e) : {Sl.Blocks.sel(Sl.Open.recode(_, bs, Sl.Join.room())) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}
  %Equal.sym(Bool, Sl.Blocks.are_open(bs), False{}, e) : {Sl.Funs.if(_, bs) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}
  {==}

# one block
def one(b: Fl.Block) -> Same([b]):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      closed([b], {\{Nt.Fn.def: \{Nt.Side.call: _ => _ => \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Nt.Side.value: _ => _ => _ => {==}; \{Nt.Side.tree: _ => _ => _ => {==}; \{}}}}; \{Nt.Fn.rt: _ => _ => {==}; \{}}} : @f2: Nt.Fn -> @n2: Nat -> {Sl.Blocks.are_open([Fl.Block{f2, w, n2, c}]) == False{} : Bool}}(f, n))

def start(+u: Nat, +ns: Nm.Trie<Fc.Info>, +c: Cd.Code) -> Same(Fa.Start.flat(u, ns, c)):
  {\{Fa.Flat: _ => _ => _ => {==}; \{}} : @r2: Fa.Flat -> Same(Fa.Flat.blocks(r2, Nt.Fn.rt{u}, 1n, Nil{}))}(Fa.Code.flat(c, Fa.Place{Nt.Home.rt{}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 1n+u))

def side(s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +d: Cd.Def) -> Same(Pl.Side.blocks(s, ns, ds, d)):
  match s:
    case Nt.Side.call{}:
      match d:
        case Cd.Def.fun{+k, _, _}:
          +n = List.length(&2, Bool, ds)
          one(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, n, Fa.Args.code(k, ds, Fa.Atoms.levels(n, 0n), n)})
        case Cd.Def.run{+k, +c}:
          {\{Fa.Flat: +c2 => +bs => _ => closed(Con{Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, c2}, Fa.Blocks.rev(bs, Nil{})}, {\{Nt.Fn.def: \{Nt.Side.call: _ => _ => {==}; \{Nt.Side.value: _ => _ => {==}; \{Nt.Side.tree: _ => _ => {==}; \{}}}}; \{Nt.Fn.rt: _ => {==}; \{}}} : @f2: Nt.Fn -> {Sl.Blocks.are_open(Con{Fl.Block{f2, Fl.Way.run{}, 0n, c2}, Fa.Blocks.rev(bs, Nil{})}) == False{} : Bool}}(Nt.Fn.call(k))); \{}} : @r2: Fa.Flat -> Same(Fa.Flat.blocks(r2, Nt.Fn.call(k), 0n, Nil{}))}(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}]), 0n, Nil{}, 1n))
    case Nt.Side.value{}:
      match ds:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
    case Nt.Side.tree{}:
      match d:
        case Cd.Def.fun{+k2, _, +c3}:
          {\{Fa.Flat: _ => _ => _ => {==}; \{}} : @r22: Fa.Flat -> Same(Fa.Flat.blocks(r22, Nt.Fn.tree(k2), 1n, [Fa.Block.pap(k2, False{}), Fa.Block.pap(k2, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k2, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k2), [Fl.Atom.loc{0n}]}}]))}(Fa.Code.flat(c3, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k2}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 4n))
        case Cd.Def.run{_, _}:
          {==}

# FACT
def plain(+s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def) -> Same(Pl.Plain.blocks(s, sg, ns, d)):
  side(s, ns, Pl.Def.args(d), Nv.Def.code(sg, d))

# flat: the laws of the plain blocks
# ==================================
#
# For each def of any book, also of one that the kernel does not accept, and whatever is
# known of the other defs (sg, ns).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Runtime/impl.bend as Rt
import ../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../impl.bend as Fa
import ./plain.bend as Pl

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

# LAW: a block asks for few words: a bounded number, and four for each node of the def in
# the data form of its book
law room:
  for +s: Nt.Side
  for +sg: Nm.Trie<Nv.Sig>
  for +ns: Nm.Trie<Fc.Info>
  for +d: Bk.Def
  {Nat.is_le(Fs.Blocks.room(Pl.Plain.blocks(s, sg, ns, d)), Pl.Room.bound(d)) == True{} : Bool}

# LAW: Select can write the blocks of a def of fewer than 2^25 nodes, where the index of a
# variable counts too
law fits:
  for +s: Nt.Side
  for +sg: Nm.Trie<Nv.Sig>
  for +ns: Nm.Trie<Fc.Info>
  for +d: Bk.Def
  for small: {Nat.is_lt(Pl.Term.units(Pl.Def.term(d)), U32.to_nat(33554432)) == True{} : Bool}
  {Pl.Blocks.fit(Pl.Plain.blocks(s, sg, ns, d), Fs.Room.most()) == True{} : Bool}

# LAW: the blocks have the names of their places
law names:
  for +s: Nt.Side
  for +sg: Nm.Trie<Nv.Sig>
  for +ns: Nm.Trie<Fc.Info>
  for +d: Bk.Def
  {Fs.Blocks.are_of(Pl.Plain.blocks(s, sg, ns, d), Nt.Home.def{s, Def.name(d)}, 0n) == True{} : Bool}

# LAW: each jump goes to a block that takes so many values. d is the def that sg and ns
# know by its name
law jumps:
  for +s: Nt.Side
  for +sg: Nm.Trie<Nv.Sig>
  for +ns: Nm.Trie<Fc.Info>
  for +d: Bk.Def
  for own: {Nm.Trie.get(Nv.Sig, Def.name(d), sg) == Nm.Trie.get(Nv.Sig, Def.name(d), Nv.Sigs.of([d])) : Maybe<&2, Nv.Sig>}
  for args: {Pl.Own.takes(s, Nm.Trie.get(Fc.Info, Def.name(d), ns), List.length(&2, Bool, Pl.Def.args(d))) == True{} : Bool}
  {Pl.Jumps.are_known(Pl.Blocks.jumps(Pl.Plain.blocks(s, sg, ns, d)), Pl.Plain.blocks(s, sg, ns, d), sg, ns) == True{} : Bool}

# LAW: the three objects of a def take at most 128 * 64 bytes for each node of the def in the data
# form of its book: the bytes of each function, and 52 more
law weight:
  for +sg: Nm.Trie<Nv.Sig>
  for +ns: Nm.Trie<Fc.Info>
  for +d: Bk.Def
  {Nat.is_le(Pl.Def.load(sg, ns, d), Nat.mul(128n, Nat.mul(64n, Pl.Def.nodes(d)))) == True{} : Bool}

# LAW: the three objects of a def have at most one function for two nodes of the def in the
# data form of its book, and at most one label for four
law few:
  for +sg: Nm.Trie<Nv.Sig>
  for +ns: Nm.Trie<Fc.Info>
  for +d: Bk.Def
  {Pl.Weight.is_few(Pl.Def.weight(sg, ns, d), Pl.Def.nodes(d)) == True{} : Bool}

# LAW: the functions that start a program, with a main of any kind, are no more than those of
# 8 nodes
law start:
  for +sg: Nm.Trie<Nv.Sig>
  for +ns: Nm.Trie<Fc.Info>
  {Pl.Start.is_light(Ob.Obj.of(Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), ns, Nv.Book.start(sg, Pg.Program.name.main()))))) == True{} : Bool}

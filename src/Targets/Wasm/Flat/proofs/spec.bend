# The laws of the size of the plain code in a module
# ==================================================

import Base
import ../../tuning.bend as Tune
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ./plain.bend as Pla

# LAW: the three objects of a def take at most 64 bytes for each node of the def in the data
# form of its book: the bytes of each function, and 7 more
law weight:
  for +sg: Nm.Trie<Nv.Sig>
  for +ns: Nm.Trie<Fc.Info>
  for +d: Bk.Def
  {Nat.is_le(Pla.Def.load(sg, ns, d), Nat.mul(64n, Pl.Def.nodes(d))) == True{} : Bool}

# LAW: the three objects of a def have at most one function for two nodes of the def in the
# data form of its book, and at most one label for four
law few:
  for +sg: Nm.Trie<Nv.Sig>
  for +ns: Nm.Trie<Fc.Info>
  for +d: Bk.Def
  {Pl.Weight.is_few(Pla.Def.weight(sg, ns, d), Pl.Def.nodes(d)) == True{} : Bool}

# LAW: the functions that start a program, with a main of any kind, are no more than those of
# 8 nodes
law start:
  for +sg: Nm.Trie<Nv.Sig>
  for +ns: Nm.Trie<Fc.Info>
  {Pla.Start.is_light(Ob.Obj.of(Sl.Home.funs(~Tune.limits(), Fa.Start.flat(Rt.Rt.start(), ns, Nv.Book.start(sg, Pg.Program.name.main()))))) == True{} : Bool}

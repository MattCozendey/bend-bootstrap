# The weight of the plain code in a module
# ========================================

import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Flat/impl.bend as Fa
import ./plain.bend as Pla
import ../../../../Compiler/Flat/proofs/weight_spec.bend as prw

def Blocks.load(bs: List<&2, Fl.Block>) -> Nat:
  Pla.Obj.load(Ob.Obj.of(Sl.Blocks.each(bs)))

# LAW: the fixed blocks
law fixed:
  for +k: List<&2, Word(8n)>
  {Nat.is_le(Blocks.load(prw.Fixed.blocks(k)), 312n) == True{} : Bool}

# LAW: the call side and the value side of a function whose calls give at most 19 arguments
# at once: q and qs say which of them are dead
law sides:
  for +ns: Nm.Trie<Fc.Info>
  for +k: List<&2, Word(8n)>
  for +dead: Bool
  for +c: Cd.Code
  for +q: Bool
  for +qs: List<&2, Bool>
  for few: {Nat.is_le(List.length(&2, Bool, qs), 18n) == True{} : Bool}
  {Nat.is_le(Nat.add(Blocks.load(Fa.Def.call(ns, Con{q, qs}, Cd.Def.fun{k, dead, c})), Blocks.load(Fa.Def.value(Con{q, qs}, Cd.Def.fun{k, dead, c}))), Nat.add(1060n, Nat.mul(279n, List.length(&2, Bool, qs)))) == True{} : Bool}

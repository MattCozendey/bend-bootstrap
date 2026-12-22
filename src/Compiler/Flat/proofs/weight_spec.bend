# flat: the laws under the law weight
# ===================================
#
# The load of a def is that of its main block and of the blocks that this one makes, of three
# fixed blocks, and of the two small sides that take its arguments one by one or all at once.

import Base
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../impl.bend as Fa
import ./plain.bend as Pl

def Blocks.load(bs: List<&2, Fl.Block>) -> Nat:
  Pl.Obj.load(Ob.Obj.of(Sl.Blocks.funs(bs)))

# the blocks of a function besides its main one: two for a call with too few arguments, and
# the frame that goes on with its case tree
def Fixed.blocks(+k: List<&2, Word(8n)>) -> List<&2, Fl.Block>:
  [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}]

# LAW: the fixed blocks
law fixed:
  for +k: List<&2, Word(8n)>
  {Nat.is_le(Blocks.load(Fixed.blocks(k)), 330n) == True{} : Bool}

# LAW: the call side and the value side of a function whose calls give at most 16 arguments
# at once: q and qs say which of them are dead
law sides:
  for +ns: Nm.Trie<Fc.Info>
  for +k: List<&2, Word(8n)>
  for +dead: Bool
  for +c: Cd.Code
  for +q: Bool
  for +qs: List<&2, Bool>
  for few: {Nat.is_le(List.length(&2, Bool, qs), 15n) == True{} : Bool}
  {Nat.is_le(Nat.add(Blocks.load(Fa.Def.call(ns, Con{q, qs}, Cd.Def.fun{k, dead, c})), Blocks.load(Fa.Def.value(Con{q, qs}, Cd.Def.fun{k, dead, c}))), Nat.add(283n, Nat.mul(273n, List.length(&2, Bool, qs)))) == True{} : Bool}

# The size of the plain code in a module
# ======================================

import Base
import ../../tuning.bend as Tune
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Flat/proofs/plain.bend as Pla

def Table.size(t: Nm.Trie<Ob.Place>) -> Nat:
  match t:
    case Nm.Trie.empty{}:
      0n
    case Nm.Trie.node{_, _, _, lo, hi}:
      1n+Nat.add(Table.size(lo), Table.size(hi))

def Obj.weight(o: Ob.Obj) -> Pla.Weight:
  match o:
    case Ob.Obj{n, size, _, Ob.Tables{ls, _, _, _}}:
      Pla.Weight{n, size, Table.size(ls)}

def Plain.weight(s: Nt.Side, sg: Nm.Trie<Nv.Sig>, ns: Nm.Trie<Fc.Info>, d: Bk.Def) -> Pla.Weight:
  Obj.weight(Ob.Obj.of(Sl.Home.funs(~Tune.limits(), Pla.Plain.blocks(s, sg, ns, d))))

# that of the three objects of d
def Def.weight(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def) -> Pla.Weight:
  Pla.Weight.add(Plain.weight(Nt.Side.call{}, sg, ns, d), Pla.Weight.add(Plain.weight(Nt.Side.value{}, sg, ns, d), Plain.weight(Nt.Side.tree{}, sg, ns, d)))

# what functions take of a module: a function whose code has m bytes counts as m + 7, 2 for
# its size in front of it, and 5 for its share of the numbers that the linker leaves free
def Bodies.load(bs: List<&2, Ob.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Ob.Body{_, m, _}, rest}:
      Nat.add(7n+m, Bodies.load(rest))

def Obj.load(o: Ob.Obj) -> Nat:
  match o:
    case Ob.Obj{_, _, bs, _}:
      Bodies.load(bs)

def Plain.load(s: Nt.Side, sg: Nm.Trie<Nv.Sig>, ns: Nm.Trie<Fc.Info>, d: Bk.Def) -> Nat:
  Obj.load(Ob.Obj.of(Sl.Home.funs(~Tune.limits(), Pla.Plain.blocks(s, sg, ns, d))))

# that of the three objects of d
def Def.load(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def) -> Nat:
  Nat.add(Plain.load(Nt.Side.call{}, sg, ns, d), Nat.add(Plain.load(Nt.Side.value{}, sg, ns, d), Plain.load(Nt.Side.tree{}, sg, ns, d)))

def Start.is_light(+o: Ob.Obj) -> Bool:
  Pla.Weight.is_few(Obj.weight(o), 8n) && Nat.is_le(Obj.load(o), 512n)

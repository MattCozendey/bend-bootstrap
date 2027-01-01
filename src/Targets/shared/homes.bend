# Homes: a map from the homes of the defs
# =======================================
#
# Each def has three sides (call, value, tree), stored in three name tries.
# The runtime home is not in the map: Homes.get returns None{} and Homes.set leaves the map as it is.

import Base
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Native/impl.bend as Nt
import ./label.bend as Lb
import ../../Shared/order.bend as Ord

# what is known of the homes of the defs
type Homes<-V: Data> is Data:
  Homes{cs: Nm.Trie<V>, vs: Nm.Trie<V>, ts: Nm.Trie<V>}

def Homes.none(-V: Data) -> Homes<V>:
  Homes{Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}}

def Homes.side(-V: Data, s: Nt.Side, ms: Homes<V>) -> Nm.Trie<V>:
  match s ms:
    case Nt.Side.call{} Homes{cs, _, _}:
      cs
    case Nt.Side.value{} Homes{_, vs, _}:
      vs
    case Nt.Side.tree{} Homes{_, _, ts}:
      ts

def Homes.get(-V: Data, h: Nt.Home, ms: Homes<V>) -> Maybe<&2, V>:
  match h:
    case Nt.Home.def{s, k}:
      Nm.Trie.get(V, k, Homes.side(V, s, ms))
    case Nt.Home.rt{}:
      None{}

def Homes.set(-V: Data, h: Nt.Home, m: Maybe<&2, V>, ms: Homes<V>) -> Homes<V>:
  match h ms:
    case Nt.Home.def{Nt.Side.call{}, k} Homes{cs, vs, ts}:
      Homes{Nm.Trie.set(V, k, m, cs), vs, ts}
    case Nt.Home.def{Nt.Side.value{}, k} Homes{cs, vs, ts}:
      Homes{cs, Nm.Trie.set(V, k, m, vs), ts}
    case Nt.Home.def{Nt.Side.tree{}, k} Homes{cs, vs, ts}:
      Homes{cs, vs, Nm.Trie.set(V, k, m, ts)}
    case Nt.Home.rt{} ms0:
      ms0

def Homes.once.if(has: Bool, +h: Nt.Home, t: Homes<Unit>, next: Homes<Unit> -> List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match has:
    case True{}:
      next(t)
    case False{}:
      Con{h, next(Homes.set(Unit, h, Some{Unit{}}, t))}

# the homes hs but for those of t, each of them once
def Homes.once(hs: List<&2, Nt.Home>, +t: Homes<Unit>) -> List<&2, Nt.Home>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{+h, rest}:
      Homes.once.if(Maybe.is_some(&2, Unit, Homes.get(Unit, h, t)), h, t, u => Homes.once(rest, u))

# The order of homes
# ------------------

def Side.rank(s: Nt.Side) -> Nat:
  match s:
    case Nt.Side.call{}:
      0n
    case Nt.Side.value{}:
      1n
    case Nt.Side.tree{}:
      2n

def Home.cmp(h: Nt.Home, i: Nt.Home) -> Cmp:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      EQ{}
    case Nt.Home.rt{} Nt.Home.def{_, _}:
      LT{}
    case Nt.Home.def{_, _} Nt.Home.rt{}:
      GT{}
    case Nt.Home.def{s, j} Nt.Home.def{t, k}:
      Ord.Cmp.or(Lb.Name.cmp(j, k), u => Nat.cmp(Side.rank(s), Side.rank(t)))

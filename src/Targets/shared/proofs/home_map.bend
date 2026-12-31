# Maps by homes
# =============
#
# What one finds for a home after a change of a map.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ../homes.bend as Hm
import ../label.bend as Lb
import ./registry.bend as G
import ../../../Shared/order.bend as Ord
import ./label_names.bend as Ln
import ./turns.bend as Tu

def Apart(+h: Nt.Home, +i: Nt.Home) -> Data:
  {Cmp.is_eq(Hm.Home.cmp(h, i)) == False{} : Bool}

def get.set(-V: Data, h: Nt.Home, +m: Maybe<&2, V>, ms: Hm.Homes<V>, d: {Tu.Home.is_def(h) == True{} : Bool}) -> {Hm.Homes.get(V, h, Hm.Homes.set(V, h, m, ms)) == m : Maybe<&2, V>}:
  match h ms:
    case Nt.Home.def{Nt.Side.call{}, +k} Hm.Homes{+cs, _, _}:
      Np.get.same(V, k, m, cs)
    case Nt.Home.def{Nt.Side.value{}, +k} Hm.Homes{_, +vs, _}:
      Np.get.same(V, k, m, vs)
    case Nt.Home.def{Nt.Side.tree{}, +k} Hm.Homes{_, _, +ts}:
      Np.get.same(V, k, m, ts)
    case Nt.Home.rt{} _:
      K.ff({Hm.Homes.get(V, Nt.Home.rt{}, Hm.Homes.set(V, Nt.Home.rt{}, m, ms)) == m : Maybe<&2, V>}, d)

def name.apart(+j: Ln.Name(), +k: Ln.Name(), +r: Cmp, h: {Cmp.is_eq(Ord.Cmp.or(Lb.Name.cmp(j, k), u => r)) == False{} : Bool}, e: {r == EQ{} : Cmp}) -> {Sd.Name.is_eq(k, j) == False{} : Bool}:
  G.not.by(Sd.Name.is_eq(k, j), g => (%h : {True{} == _ : Bool};
    (%Np.name.eq(k, j, g) : {True{} == Cmp.is_eq(Ord.Cmp.or(Lb.Name.cmp(_, k), u => r)) : Bool};
     %Equal.sym(Cmp, Lb.Name.cmp(k, k), EQ{}, Ln.name.refl(k)) : {True{} == Cmp.is_eq(Ord.Cmp.or(_, u => r)) : Bool};
     %Equal.sym(Cmp, r, EQ{}, e) : {True{} == Cmp.is_eq(_) : Bool}; {==}) : {True{} == Cmp.is_eq(Ord.Cmp.or(Lb.Name.cmp(j, k), u => r)) : Bool}))

# the home i, when h changes
def get.other(-V: Data, h: Nt.Home, i: Nt.Home, +m: Maybe<&2, V>, ms: Hm.Homes<V>, +a: Apart(i, h)) -> {Hm.Homes.get(V, i, Hm.Homes.set(V, h, m, ms)) == Hm.Homes.get(V, i, ms) : Maybe<&2, V>}:
  match h i ms:
    case Nt.Home.rt{} _ _:
      {==}
    case Nt.Home.def{Nt.Side.call{}, +k} Nt.Home.rt{} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, +k} Nt.Home.rt{} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, +k} Nt.Home.rt{} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.call{}, +k} Nt.Home.def{Nt.Side.call{}, +j} Hm.Homes{+cs, _, _}:
      Np.get.other(V, j, k, m, cs, Np.name.sym(k, j, name.apart(j, k, EQ{}, a, {==})))
    case Nt.Home.def{Nt.Side.call{}, +k} Nt.Home.def{Nt.Side.value{}, +j} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.call{}, +k} Nt.Home.def{Nt.Side.tree{}, +j} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, +k} Nt.Home.def{Nt.Side.value{}, +j} Hm.Homes{_, +vs, _}:
      Np.get.other(V, j, k, m, vs, Np.name.sym(k, j, name.apart(j, k, EQ{}, a, {==})))
    case Nt.Home.def{Nt.Side.value{}, +k} Nt.Home.def{Nt.Side.call{}, +j} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, +k} Nt.Home.def{Nt.Side.tree{}, +j} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, +k} Nt.Home.def{Nt.Side.tree{}, +j} Hm.Homes{_, _, +ts}:
      Np.get.other(V, j, k, m, ts, Np.name.sym(k, j, name.apart(j, k, EQ{}, a, {==})))
    case Nt.Home.def{Nt.Side.tree{}, +k} Nt.Home.def{Nt.Side.call{}, +j} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, +k} Nt.Home.def{Nt.Side.value{}, +j} Hm.Homes{_, _, _}:
      {==}

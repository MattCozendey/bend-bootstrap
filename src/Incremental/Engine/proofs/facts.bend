# The engine: what it takes from the WASM target
# ==============================================

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../impl.bend as En
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Compiler/Native/proofs/same.bend as Same
import ./prog_one.bend as Po
import ./owed.bend as Ow

# FACT: the start is no part of the empty program
def none.start(rt: Ob.Obj, -fs: List<&2, Nt.Fun>) -> {En.Link.none(Lk.Runtime.with(rt, fs)) == En.Link.none(rt) : Lk.Linked}:
  {==}

# the homes of a table come before r
def table.rest(t: Nm.Trie<Ob.Place>, +s: Nt.Side, +r: List<&2, Nt.Home>, +h: Nt.Home, +e: Po.T(En.Homes.are_in(r, h))) -> Po.T(En.Homes.are_in(Ob.Table.homes(s, t, r), h)):
  match t:
    case Nm.Trie.empty{}:
      e
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      Po.homes.tail(Nt.Home.def{s, k}, Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), h, table.rest(lo, s, Ob.Table.homes(s, hi, r), h, table.rest(hi, s, r, h, e)))

def table.in(t: Nm.Trie<Ob.Place>, +s: Nt.Side, +r: List<&2, Nt.Home>, +b: U32, +h: U32, +k: Po.Name(), e: Po.T(Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, t, b, h, k)))) -> Po.T(En.Homes.are_in(Ob.Table.homes(s, t, r), Nt.Home.def{s, k})):
  match t:
    case Nm.Trie.empty{}:
      K.ff(Po.T(En.Homes.are_in(r, Nt.Home.def{s, k})), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      +more = Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r))
      +one = {Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}) : Bool}
      +two = {En.Homes.are_in(more, Nt.Home.def{s, k}) : Bool}
      %Po.homes.or(Nt.Home.def{s, j}, more, Nt.Home.def{s, k}) : Po.T(_)
      Po.is_node(Ob.Place, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(Ob.Place, lo, U32.shr(b), h, k), Nm.Trie.find(Ob.Place, hi, U32.shr(b), h, k), Po.T(Bool.or(one, two)), e, c => Bo.or.l(one, two, (%Po.node.name(i, j, h, k, c) : Po.T(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, _})); Same.home.refl(Nt.Home.def{s, j}))), a => Bo.or.r(one, two, table.in(lo, s, Ob.Table.homes(s, hi, r), U32.shr(b), h, k, a)), a => Bo.or.r(one, two, table.rest(lo, s, Ob.Table.homes(s, hi, r), Nt.Home.def{s, k}, table.in(hi, s, r, U32.shr(b), h, k, a))))

# FACT: a home that an object names is among its homes
def names.in(o: Ob.Obj, h: Nt.Home, e: Po.T(En.Obj.names(o, h))) -> Po.T(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), h)):
  match o h:
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Home.def{Nt.Side.call{}, +k}:
      table.in(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Ob.Place, m => Po.T(Maybe.is_some(&2, Ob.Place, m)), k, cs, e))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Home.def{Nt.Side.value{}, +k}:
      +r = Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})
      table.rest(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, r), Nt.Home.def{Nt.Side.value{}, k}, table.in(vs, Nt.Side.value{}, r, Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Ob.Place, m => Po.T(Maybe.is_some(&2, Ob.Place, m)), k, vs, e)))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Home.def{Nt.Side.tree{}, +k}:
      +r = Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})
      table.rest(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, r), Nt.Home.def{Nt.Side.tree{}, k}, table.rest(vs, Nt.Side.value{}, r, Nt.Home.def{Nt.Side.tree{}, k}, table.in(ts, Nt.Side.tree{}, Nil{}, Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Ob.Place, m => Po.T(Maybe.is_some(&2, Ob.Place, m)), k, ts, e))))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Home.rt{}:
      K.ff(Po.T(En.Homes.are_in(Ob.Table.homes(Nt.Side.call{}, cs, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}))), Nt.Home.rt{})), e)

def table.defs(t: Nm.Trie<Ob.Place>, +s: Nt.Side, +r: List<&2, Nt.Home>, d: Ow.All.defs(r)) -> Ow.All.defs(Ob.Table.homes(s, t, r)):
  match t:
    case Nm.Trie.empty{}:
      d
    case Nm.Trie.node{_, _, _, +lo, +hi}:
      table.defs(lo, s, Ob.Table.homes(s, hi, r), table.defs(hi, s, r, d))

def obj.defs(o: Ob.Obj) -> Ow.All.defs(Ob.Obj.homes(o, Nil{})):
  match o:
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}}:
      table.defs(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), table.defs(vs, Nt.Side.value{}, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}), table.defs(ts, Nt.Side.tree{}, Nil{}, Unit{})))


# The engine: an object finds each home that it lists
# ===================================================
#
# Delegates to prog_tabs.bend via the equivalence between En.Homes.are_in and Bp.Homes.has.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Build/program.bend as Bp
import ../../../Shared/proofs/bools.bend as Boo
import ../impl.bend as En
import ./prog_one.bend as Po
import ./prog_tabs.bend as Pt

def are_in.has(hs: List<&2, Nt.Home>, +j: Nt.Home, e: Boo.True(En.Homes.are_in(hs, j))) -> Boo.True(Bp.Homes.has(hs, j)):
  match hs:
    case Nil{}: e
    case Con{+i, +rest}:
      Boo.or.map(Nt.Home.is_eq(i, j), En.Homes.are_in(rest, j), Nt.Home.is_eq(i, j), Bp.Homes.has(rest, j), Po.homes.open(i, rest, j, e),
        q => (%Same.home.eq(i, j, q) : Boo.True(Nt.Home.is_eq(i, _)); Same.home.refl(i)),
        q => are_in.has(rest, j, q))

# FACT: the object of some functions names each home that it lists
def names.found(+fs: List<&2, Nt.Fun>, +j: Nt.Home, e: Boo.True(En.Homes.are_in(Ob.Obj.homes(Ob.Obj.of(fs), Nil{}), j))) -> Boo.True(En.Obj.names(Ob.Obj.of(fs), j)):
  Pt.names.at(Ob.Obj.homes(Ob.Obj.of(fs), Nil{}), Ob.Obj.of(fs), j, Pt.obj.names(Ob.Obj.of(fs), Pt.of.full(fs)), are_in.has(Ob.Obj.homes(Ob.Obj.of(fs), Nil{}), j, e))

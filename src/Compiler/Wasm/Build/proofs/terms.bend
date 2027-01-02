# names for the terms that the proofs of this area write again and again

import Base
import ../../../Native/impl.bend as Im
import ../../../../Book/impl.bend as Im2
import ../../../Select/impl.bend as Im3
import ../../../Build/program.bend as Pr
import ../../../Build/impl.bend as Im4

def funs.blocks(n: Nat, ds: List<&2, Im2.Def>) -> List<&2, Im.Fun>:
  Im3.Home.funs(Pr.Start.blocks(Im4.Known.of(n, ds)))

def is_eq.def(t: Im.Side, j: List<&2, Word(8n)>, s: Im.Side, k: List<&2, Word(8n)>) -> Bool:
  Im.Home.is_eq(Im.Home.def{t, j}, Im.Home.def{s, k})

def prim.u32_shrn() -> Im.Op:
  Im.Op.prim{Im.Prim.u32_shrn{}}

def prim.u32_shln() -> Im.Op:
  Im.Op.prim{Im.Prim.u32_shln{}}


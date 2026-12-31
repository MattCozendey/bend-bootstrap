import Base
import ../../../src/Front/Gate/spec.bend as Sp
import ../../../src/Front/Gate/impl.bend as G
import ../../../src/Front/Gate/proof.bend as _Filled
import ./old_gate.bend as L

# laws 4 and 12 of main and of the branch are the same type once the two compilers have their new paths

def seals.to_old(h: Sp.Law.Module.Seals()) -> L.Law.Module.Seals():
  h

def seals.to_new(h: L.Law.Module.Seals()) -> Sp.Law.Module.Seals():
  h

def L.a_spirv_comes_from_a_good_part(write, files, m, e, no):
  Sp.a_spirv_comes_from_a_good_part(write, files, m, e, no)

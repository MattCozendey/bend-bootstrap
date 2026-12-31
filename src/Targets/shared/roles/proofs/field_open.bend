# roles: the laws on fields that are still open
# =============================================
#
# Our own solver takes no file that imports an open law. So these are apart from field_spec.bend until they are proven.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../codec.bend as Cd
import ./field_spec.bend as S

# LAW: the expression for the length of a field gives it
law field.size:
  for +s: Nt.State
  for +ls: List<&2, Nt.Wd>
  for +e: Nt.Exp
  for +v: U32
  for +means: {Nt.State.exp(s, e, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}
  {Nt.State.exp(s, Cd.Field.size(e), ls) == Some{S.Wd.u32(U32.from_nat(By.len(S.Field(v))))} : Maybe<&2, Nt.Wd>}

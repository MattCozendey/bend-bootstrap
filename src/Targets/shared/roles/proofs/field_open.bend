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

# LAW: where the memory has the bytes bs, the field of v and the bytes cs, the code reads v at the place
# after bs, and leaves the place of cs in the word at Place.at
law field.read:
  for +fs: List<&2, Nt.Fun>
  for +b: Nat
  for +found: {Nt.Fun.find(fs, Nt.Fn.rt{Cd.Code.field.read(b)}) == Some{Cd.Fun.field.read(b)} : Maybe<&2, Nt.Fun>}
  for +m: List<&2, Nt.Wd>
  for +r: Gc.Regs
  for +g: Hp.Eng
  for +a: Nat
  for +end: Nat
  for +bs: S.Bytes()
  for +v: U32
  for +cs: S.Bytes()
  for +room: S.Room(S.Plus(bs, S.Plus(S.Field(v), cs)), a, end, g)
  for +there: By.words(S.Plus(bs, S.Plus(S.Field(v), cs)), m, a)
  for +at: Gc.Le(1n+Cd.Place.at(), end)
  for +q: Nat
  for +steps: Gc.Le(5n, q)
  {Gc.Fn.run(q, Nt.Fn.rt{Cd.Code.field.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(0), S.Wd.u32(1)], Hp.State.of(m, r, g), fs)
    == Nt.Res.ret{S.Wd.u32(v), Hp.State.of(Nt.Wds.set(m, Cd.Place.at(), Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))}), r, g)} : Nt.Res}

# LAW: the expression for the length of a field gives it
law field.size:
  for +s: Nt.State
  for +ls: List<&2, Nt.Wd>
  for +e: Nt.Exp
  for +v: U32
  for +means: {Nt.State.exp(s, e, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}
  {Nt.State.exp(s, Cd.Field.size(e), ls) == Some{S.Wd.u32(U32.from_nat(By.len(S.Field(v))))} : Maybe<&2, Nt.Wd>}

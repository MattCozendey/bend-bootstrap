# roles: the fields that Native code writes and reads
# ===================================================
#
# The code of ../codec.bend, against the fields that the law of a pair reads (F.Field.put and
# F.Field.read). Memories, registers and engines are those of the proofs of the runtime.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/Model/impl.bend as F
import ../codec.bend as Cd

def Bytes() -> Data:
  List<&2, Word(8n)>

# the field of the number v
def Field(v: U32) -> Bytes():
  F.Field.put(U32.to_nat(v), Nil{})

def Plus(bs: Bytes(), cs: Bytes()) -> Bytes():
  List.append(&2, Word(8n), bs, cs)

# the word of the number v
def Wd.u32(v: U32) -> Nt.Wd:
  match v:
    case U32{w}:
      Nt.Wd.u32{w}

# the memory m with the bytes bs from the address a on, as the host puts them (Nt.State.write)
def Mem.with(bs: Bytes(), m: List<&2, Nt.Wd>, a: Nat) -> List<&2, Nt.Wd>:
  Nt.Mem.put(Nt.Bytes.words(bs), m, a)

# the pages of g end at the address end, at most 2^29, and the bytes bs are before it, from a on
def Room(+bs: Bytes(), +a: Nat, +end: Nat, +g: Hp.Eng) -> Data:
  Gc.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Gc.And(Ft.Cap(Gc.Pages.most(), end),
    Gc.And(Gc.Le(2n, a), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end))))

# LAW: after the bytes bs the code puts exactly the bytes of the field, and gives the place after them
law field.write:
  for +fs: List<&2, Nt.Fun>
  for +b: Nat
  for +found: {Nt.Fun.find(fs, Nt.Fn.rt{Cd.Code.field.write(b)}) == Some{Cd.Fun.field.write(b)} : Maybe<&2, Nt.Fun>}
  for +m: List<&2, Nt.Wd>
  for +r: Gc.Regs
  for +g: Hp.Eng
  for +a: Nat
  for +end: Nat
  for +bs: Bytes()
  for +v: U32
  for +room: Room(Plus(bs, Field(v)), a, end, g)
  for +q: Nat
  for +steps: Gc.Le(5n, q)
  {Gc.Fn.run(q, Nt.Fn.rt{Cd.Code.field.write(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, Wd.u32(v)], Hp.State.of(Mem.with(bs, m, a), r, g), fs)
    == Nt.Res.ret{Nt.Wd.num{By.len(Plus(bs, Field(v)))}, Hp.State.of(Mem.with(Plus(bs, Field(v)), m, a), r, g)} : Nt.Res}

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
  for +bs: Bytes()
  for +v: U32
  for +cs: Bytes()
  for +room: Room(Plus(bs, Plus(Field(v), cs)), a, end, g)
  for +there: By.words(Plus(bs, Plus(Field(v), cs)), m, a)
  for +at: Gc.Le(1n+Cd.Place.at(), end)
  for +q: Nat
  for +steps: Gc.Le(5n, q)
  {Gc.Fn.run(q, Nt.Fn.rt{Cd.Code.field.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, Wd.u32(0), Wd.u32(1)], Hp.State.of(m, r, g), fs)
    == Nt.Res.ret{Wd.u32(v), Hp.State.of(Nt.Wds.set(m, Cd.Place.at(), Nt.Wd.num{By.len(Plus(bs, Field(v)))}), r, g)} : Nt.Res}

# LAW: the expression for the length of a field gives it
law field.size:
  for +s: Nt.State
  for +ls: List<&2, Nt.Wd>
  for +e: Nt.Exp
  for +v: U32
  for +means: {Nt.State.exp(s, e, ls) == Some{Wd.u32(v)} : Maybe<&2, Nt.Wd>}
  {Nt.State.exp(s, Cd.Field.size(e), ls) == Some{Wd.u32(U32.from_nat(By.len(Field(v))))} : Maybe<&2, Nt.Wd>}

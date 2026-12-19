# Byte input is mode, repetitions, one-based target, then 1..N.
# Modes measure one scan, build, reads and edits respectively.
import Base
import ../../src/Book/impl.bend as B
import ../../src/Compiler/Fast/Packed/impl.bend as P
import ../../src/Shared/shared.bend as S

def name(+b: Word(8n)) -> List<&2, Word(8n)>:
  [b, b, b, b, b, b, b, b]

def defs(xs: List<&2, Word(8n)>, acc: List<&2, B.Def>) -> List<&2, B.Def>:
  match xs:
    case Nil{}:
      List.reverse(&2, B.Def, acc)
    case Con{b, rest}:
      defs(rest, B.Def{name(b), B.Term.Rfl{}, B.Term.Rfl{}, False{}} <> acc)

def copies(n: Nat, +b: Word(8n), out: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      out
    case 1n+k:
      copies(k, b, b <> out)

def cold(n: Nat, hit: Maybe<B.Def>) -> List<&2, Word(8n)>:
  match hit:
    case Some{B.Def{Con{b, _}, _, _, _}}:
      copies(n, b, [])
    case _:
      []

def reads(n: Nat, +s: P.Store, +id: U32, out: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      out
    case 1n+k:
      reads(k, s, id, S.Byte.from_u32(P.Store.read(s, id)) <> out)

def writes(n: Nat, r: Maybe<P.Store>, +id: U32, +row: U32, out: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n r:
    case _ None{}:
      []
    case 0n Some{+s}:
      S.Byte.from_u32(P.Store.read(s, id)) <> out
    case 1n+k Some{+s}:
      writes(k, P.Store.change(s, id, P.Edit.replace{row}), id, row, S.Byte.from_u32(P.Store.read(s, id)) <> out)

def run(mode: Nat, n: Nat, +s: P.Store, r: Maybe<&2, U32>, b: Word(8n)) -> List<&2, Word(8n)>:
  match mode r:
    case 0n Some{id}:
      [S.Byte.from_u32(P.Store.read(s, id))]
    case 1n Some{id}:
      reads(n, s, id, [])
    case 2n+_ Some{id}:
      writes(n, Some{s}, id, U32.inc(S.Byte.to_u32(b)), [])
    case _ None{}:
      []

def ready(r: Maybe<P.Store>, mode: Nat, n: Nat, +b: Word(8n)) -> List<&2, Word(8n)>:
  match r:
    case None{}:
      []
    case Some{+s}:
      run(mode, n, s, P.Store.find(s, name(b)), b)

def go(mode: Nat, n: Nat, b: Word(8n), ds: List<&2, B.Def>) -> List<&2, Word(8n)>:
  match mode:
    case 0n:
      cold(n, P.one(ds, name(b)))
    case 1n+m:
      ready(P.Store.from(ds), m, n, b)

def main(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Con{mode, Con{n, Con{b, rest}}}:
      go(U32.to_nat(S.Byte.to_u32(mode)), U32.to_nat(S.Byte.to_u32(n)), b, defs(rest, []))
    case _:
      []

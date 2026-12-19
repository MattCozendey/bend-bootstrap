# Input is mode, read count, query byte, then one byte per definition.
# Each spelling repeats that byte eight times. Emit one byte per hit.
import Base
import ../../src/Compiler/Fast/State/impl.bend as S
import ../../src/Book/impl.bend as B
import ../../src/Shared/shared.bend as Sd
import ../../src/Compiler/Fast/Index/impl.bend as I
import ../../src/Compiler/Fast/Names/impl.bend as P
import ../../src/Compiler/Fast/Dense/impl.bend as H

def defs(xs: List<&2, Word(8n)>, ds: List<&2, B.Def>) -> List<&2, B.Def>:
  match xs:
    case Nil{}:
      ds
    case Con{+b, rest}:
      defs(rest, B.Def{[b,b,b,b,b,b,b,b], B.Term.Rfl{}, B.Term.Var{U32.to_nat(Sd.Byte.to_u32(b))}, False{}} <> ds)

def result(r: Maybe<B.Def>, out: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match r:
    case Some{B.Def{Con{b, _}, _, _, _}}:
      b <> out
    case _:
      out

def old(n: Nat, +ix: I.Index, +k: List<&2, Word(8n)>, out: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      out
    case 1n+m:
      old(m, ix, k, result(I.Index.get(ix, k), out))

def fast(n: Nat, +s: H.Snapshot, +h: H.Handle, out: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      out
    case 1n+m:
      fast(m, s, h, result(H.Snapshot.read(s, h), out))

def ready(r: Maybe<&2, U32>, s: H.Snapshot, n: Nat) -> List<&2, Word(8n)>:
  match r:
    case Some{id}:
      fast(n, s, H.Handle.from(id), [])
    case None{}:
      []

def build(r: Maybe<P.Pool>, ds: List<&2, B.Def>, k: List<&2, Word(8n)>, n: Nat) -> List<&2, Word(8n)>:
  match r:
    case None{}:
      []
    case Some{+p}:
      ready(P.Pool.id(p, k), H.Snapshot.from(p, ds), n)

def repeat(n: Nat, +d: B.Def, out: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      out
    case 1n+m:
      repeat(m, d, result(Some{d}, out))

def reuse(n: Nat, hit: Maybe<B.Def>) -> List<&2, Word(8n)>:
  match hit:
    case None{}:
      []
    case Some{d}:
      repeat(n, d, [])

def go(mode: Nat, +ds: List<&2, B.Def>, +k: List<&2, Word(8n)>, n: Nat) -> List<&2, Word(8n)>:
  match mode:
    case 0n:
      old(n, I.Index.from(ds), k, [])
    case 1n:
      build(P.Pool.from(ds, 1024), ds, k, n)
    case 2n:
      reuse(n, S.State.find(ds, k))
    case _:
      reuse(n, I.Index.get(I.Index.from(ds), k))

def main(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Con{mode, Con{n, Con{+b, rest}}}:
      go(U32.to_nat(Sd.Byte.to_u32(mode)), defs(rest, []), [b,b,b,b,b,b,b,b], U32.to_nat(Sd.Byte.to_u32(n)))
    case _:
      []

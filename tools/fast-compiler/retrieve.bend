# Read count, count definitions, then query count and queries. Each spelling starts with
# its byte length. The result holds the first matching row or zero per query.
import Base
import ../../src/Book/impl.bend as B
import ../../src/Compiler/Fast/State/impl.bend as S
import ../../src/Shared/shared.bend as D

def row(hit: Maybe<B.Def>) -> Word(8n):
  match hit:
    case Some{B.Def{_, _, B.Term.Var{i}, _}}:
      D.Byte.from_u32(U32.from_nat(i))
    case _:
      D.Byte.from_u32(0)

def take(n: Nat, xs: List<&2, Word(8n)>, key: List<&2, Word(8n)>,
  next: List<&2, Word(8n)> -> List<&2, Word(8n)> -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      next(List.reverse(&2, Word(8n), key), xs)
    case 1n+m:
      match xs:
        case Nil{}:
          []
        case Con{b, rest}:
          take(m, rest, b <> key, next)

def queries(n: Nat, xs: List<&2, Word(8n)>, +ds: List<&2, B.Def>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      []
    case 1n+m:
      match xs:
        case Nil{}:
          []
        case Con{b, rest}:
          take(U32.to_nat(D.Byte.to_u32(b)), rest, [], key => tail =>
            row(S.State.find(ds, key)) <> queries(m, tail, ds))

def defs(n: Nat, +i: Nat, xs: List<&2, Word(8n)>, ds: List<&2, B.Def>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      match xs:
        case Nil{}:
          []
        case Con{b, rest}:
          queries(U32.to_nat(D.Byte.to_u32(b)), rest, List.reverse(&2, B.Def, ds))
    case 1n+m:
      match xs:
        case Nil{}:
          []
        case Con{b, rest}:
          take(U32.to_nat(D.Byte.to_u32(b)), rest, [], key => tail =>
            defs(m, 1n+i, tail, B.Def{key, B.Term.Rfl{}, B.Term.Var{i}, False{}} <> ds))

def main(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      []
    case Con{b, rest}:
      defs(U32.to_nat(D.Byte.to_u32(b)), 1n, rest, [])

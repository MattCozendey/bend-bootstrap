# The demo of fast defs (src/Compiler/Fast): a sum with a proven closed form
import Base
import ../../src/Shared/shared.bend as Sd
import ../../src/Compiler/shared/wasm/kit.bend as K

# 2 × (0 + 1 + .. + n), one step for each number
def twice(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n++p:
      Nat.add(Nat.double(1n+p), twice(p))

# the same in closed form: n × (n + 1)
def twice.closed(+n: Nat) -> Nat:
  Nat.mul(n, 1n+n)

# the 4 bytes of x, the low one first
def u32_bytes(+x: U32) -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, 16n)), Sd.Byte.from_u32(U32.shrn(x, 24n))]

# the number of the first two bytes, the high one first
def number(i: List<&2, Word(8n)>) -> Nat:
  match i:
    case Con{h, Con{l, _}}:
      Nat.add(Nat.mul(Word.to_nat(8n, h), 256n), Word.to_nat(8n, l))
    case _:
      0n

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  u32_bytes(U32.from_nat(twice(number(i))))

# Proofs
# ------

def mul.succ(a: Nat, +b: Nat) -> {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), mul.succ(p, b)) : {1n+Nat.add(b, _) == 1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))) : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(p, Nat.add(b, Nat.mul(p, b))), K.add.swap(p, b, Nat.mul(p, b)))

def double.add(p: Nat, +m: Nat) -> {Nat.add(Nat.double(p), m) == Nat.add(p, Nat.add(p, m)) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      %Equal.sym(Nat, Nat.add(q, 1n+Nat.add(q, m)), 1n+Nat.add(q, Nat.add(q, m)), K.add.succ(q, Nat.add(q, m))) : {2n+Nat.add(Nat.double(q), m) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, n => 2n+n, Nat.add(Nat.double(q), m), Nat.add(q, Nat.add(q, m)), double.add(q, m))

# LAW: the closed form gives what the sum gives; the compiler may run it in place of twice
def twice.fast(n: Nat) -> {twice(n) == twice.closed(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, twice(p), twice.closed(p), twice.fast(p)) : {Nat.add(Nat.double(1n+p), _) == Nat.mul(1n+p, 2n+p) : Nat}
      %Equal.sym(Nat, Nat.mul(p, 2n+p), Nat.add(p, Nat.mul(p, 1n+p)), mul.succ(p, 1n+p)) : {Nat.add(Nat.double(1n+p), Nat.mul(p, 1n+p)) == Nat.add(2n+p, _) : Nat}
      Equal.cong(Nat, Nat, n => 2n+n, Nat.add(Nat.double(p), Nat.mul(p, 1n+p)), Nat.add(p, Nat.add(p, Nat.mul(p, 1n+p))), double.add(p, Nat.mul(p, 1n+p)))

# the laws that the compiler may use
def fast() -> Unit:
  -l = twice.fast
  Unit{}

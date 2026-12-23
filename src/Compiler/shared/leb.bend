import Base

# LEB128
# ======
#
# The numbers of the Wasm binary format, 7 bits in a byte. put adds a byte to a
# list, which holds bytes for the linker, and pieces for the emitter.

def Leb.if(~T: Data, ~put: U32 -> List<&2, T> -> List<&2, T>, last: Bool, +b: U32, +r: List<&2, T>, more: List<&2, T> -> List<&2, T>) -> List<&2, T>:
  match last:
    case True{}:
      put(b, r)
    case False{}:
      put(U32.or(b, 128), more(r))

# the unsigned number x, in at most n bytes, then r
def Leb.unsigned.go(~T: Data, ~put: U32 -> List<&2, T> -> List<&2, T>, n: Nat, +x: U32, r: List<&2, T>) -> List<&2, T>:
  match n:
    case 0n:
      r
    case 1n+p:
      Leb.if(~T, ~put, U32.is_lt(x, 128), U32.and(x, 127), r, s => Leb.unsigned.go(~T, ~put, p, U32.shrn(x, 7n), s))

def Leb.unsigned(~T: Data, ~put: U32 -> List<&2, T> -> List<&2, T>, x: U32, r: List<&2, T>) -> List<&2, T>:
  Leb.unsigned.go(~T, ~put, 5n, x, r)

# the low half of a number of 64 bits, 7 bits further
def Leb.next(hi: U32, lo: U32) -> U32:
  U32.or(U32.shrn(lo, 7n), U32.shln(hi, 25n))

# the signed number of 64 bits whose halves are hi and lo, and which is not
# negative, in at most n bytes, then r
def Leb.signed.go(~T: Data, ~put: U32 -> List<&2, T> -> List<&2, T>, n: Nat, +hi: U32, +lo: U32, r: List<&2, T>) -> List<&2, T>:
  match n:
    case 0n:
      r
    case 1n+p:
      Leb.if(~T, ~put, U32.is_zero(hi) && U32.is_lt(lo, 64), U32.and(lo, 127), r, s => Leb.signed.go(~T, ~put, p, U32.shrn(hi, 7n), Leb.next(hi, lo), s))

def Leb.signed(~T: Data, ~put: U32 -> List<&2, T> -> List<&2, T>, hi: U32, lo: U32, r: List<&2, T>) -> List<&2, T>:
  Leb.signed.go(~T, ~put, 10n, hi, lo, r)

# the byte with the low 7 bits of x, after which there are more
def Leb.more(x: U32) -> U32:
  U32.or(U32.and(x, 127), 128)

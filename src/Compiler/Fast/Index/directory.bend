import Base
import ../../../Book/impl.bend as Bk
import ../../Machine/impl.bend as Mc

# All snapshots in a lineage use the same number of low hash bits.
type Directory is Data:
  Directory{bits: Nat}

def mix(+h: U32) -> U32:
  +a = U32.xor(h, U32.shrn(h, 16n))
  +b = U32.xor(a, U32.shln(a, 7n))
  U32.xor(b, U32.shrn(b, 9n))

def hash(key: List<&2, Word(8n)>) -> U32:
  mix(Mc.Img.hash(key, 5381))

# Pick a power of two with at least 1.5 slots per entry when possible.
# Cap the depth at 30 for a future table of Wasm32 word offsets.
def size(fuel: Nat, +bits: Nat, +capacity: U32, +wanted: U32, enough: Bool) -> Directory:
  match fuel enough:
    case 1n+k False{}:
      +next = U32.shl(capacity)
      size(k, 1n+bits, next, wanted, U32.is_le(wanted, next))
    case _ _:
      Directory{bits}

def count(ds: List<&2, Bk.Def>, n: U32) -> U32:
  match ds:
    case Nil{}:
      n
    case Con{_, rest}:
      count(rest, U32.inc(n))

def build(ds: List<&2, Bk.Def>) -> Directory:
  +n = count(ds, 0)
  +wanted = U32.add(n, U32.shr(U32.inc(n)))
  size(29n, 1n, 2, wanted, U32.is_le(wanted, 2))

def path(bits: Nat, +x: U32) -> List<&2, Bool>:
  match bits:
    case 0n:
      []
    case 1n+k:
      U32.is_ne(U32.and(x, 1), 0) <> path(k, U32.shr(x))

def route(dir: Directory, key: List<&2, Word(8n)>) -> List<&2, Bool>:
  match dir:
    case Directory{bits}:
      path(bits, hash(key))

import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/bittree.bend as Bt

# Memory
# ======
#
# The linear memory of WebAssembly 3.0 (spec 4.2.9, 4.6.8, 4.7.1), for
# addresses of 32 bits and of 64 bits (memory64), as pure functions. An
# address, an offset, a size or a count is a Word(64n): the executor extends
# an i32 operand with 0 bits, and takes the low 32 bits of a result for a
# 32-bit memory. Sums of them are computed in 80 bits, so that they never
# wrap: the spec adds them as integers. A trap gives None, and so changes
# nothing.

# Types
# -----

# the bytes of a memory: a sparse bit-tree over address bits, lowest bit first,
# 32 deep for 32-bit addresses and 64 deep for 64-bit ones
def Wasm.Bytes() -> Data:
  Bt.BitTree<Word(8n)>

def Wasm.Bytes.zero() -> Wasm.Bytes():
  Bt.BitTree.none{}

# a memory instance (spec 4.2.9): whether its addresses have 64 bits (else
# 32), its size and its maximum in pages of 2^16 bytes, and its bytes, which
# are 0 past its size
type Wasm.Mem is Data:
  Wasm.Mem{is64: Bool, pages: Word(64n), max: Maybe<&2, Word(64n)>, bytes: Wasm.Bytes()}

# where the bytes of a bulk write come from: one byte again and again
# (memory.fill), the bytes of a memory from an address on (memory.copy), or
# a list of bytes (memory.init)
type Wasm.Mem.Src is Data:
  Wasm.Mem.Src.byte{b: Word(8n)}
  Wasm.Mem.Src.bytes{is64: Bool, a: Word(64n), m: Wasm.Bytes()}
  Wasm.Mem.Src.list{xs: List<&2, Word(8n)>}

# a bulk write under way: the address of the next byte, the bytes written so
# far, and the source of the next byte
type Wasm.Mem.Run is Data:
  Wasm.Mem.Run{is64: Bool, a: Word(64n), m: Wasm.Bytes(), s: Wasm.Mem.Src}

# Words
# -----

def Word.pred.of(-p: Nat, r: Maybe<&2, Word(p)>) -> Maybe<&2, Word(1n+p)>:
  match r:
    case None{}:
      None{}
    case Some{t}:
      Some{WCon{True{}, t}}

# w - 1; None when w is 0
def Word.pred(n: Nat, w: Word(n)) -> Maybe<&2, Word(n)>:
  match n:
    case 0n:
      None{}
    case 1n+p:
      match w:
        case WCon{True{}, t}:
          Some{WCon{False{}, t}}
        case WCon{False{}, t}:
          Word.pred.of(p, Word.pred(p, t))

# Bytes
# -----

# the byte at the address of the d low bits of w (the k bits above them are
# past the tree's depth)
def Wasm.Bytes.get.go(d: Nat, k: Nat, w: Word(Nat.add(d, k)), +m: Wasm.Bytes()) -> Word(8n):
  match d:
    case 0n:
      match m:
        case Bt.BitTree.leaf{b}:
          b
        case _:
          Word.zero(8n)
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit:
            case False{}:
              match m:
                case Bt.BitTree.node{lo, hi}:
                  Wasm.Bytes.get.go(p, k, t, lo)
                case _:
                  Word.zero(8n)
            case True{}:
              match m:
                case Bt.BitTree.node{lo, hi}:
                  Wasm.Bytes.get.go(p, k, t, hi)
                case _:
                  Word.zero(8n)

# the bytes with b at the address of the d low bits of w
def Wasm.Bytes.set.go(d: Nat, k: Nat, w: Word(Nat.add(d, k)), m: Wasm.Bytes(), b: Word(8n)) -> Wasm.Bytes():
  match d:
    case 0n:
      Bt.BitTree.leaf{b}
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit:
            case False{}:
              match m:
                case Bt.BitTree.node{lo, hi}:
                  Bt.BitTree.node{Wasm.Bytes.set.go(p, k, t, lo, b), hi}
                case _:
                  Bt.BitTree.node{Wasm.Bytes.set.go(p, k, t, Bt.BitTree.none{}, b), Bt.BitTree.none{}}
            case True{}:
              match m:
                case Bt.BitTree.node{lo, hi}:
                  Bt.BitTree.node{lo, Wasm.Bytes.set.go(p, k, t, hi, b)}
                case _:
                  Bt.BitTree.node{Bt.BitTree.none{}, Wasm.Bytes.set.go(p, k, t, Bt.BitTree.none{}, b)}

# the byte at address a, in the bytes of a memory whose addresses have 64
# bits when is64, else 32
def Wasm.Bytes.get(is64: Bool, a: Word(64n), +m: Wasm.Bytes()) -> Word(8n):
  match is64:
    case True{}:
      Wasm.Bytes.get.go(64n, 0n, a, m)
    case False{}:
      Wasm.Bytes.get.go(32n, 32n, a, m)

def Wasm.Bytes.set(is64: Bool, a: Word(64n), m: Wasm.Bytes(), b: Word(8n)) -> Wasm.Bytes():
  match is64:
    case True{}:
      Wasm.Bytes.set.go(64n, 0n, a, m, b)
    case False{}:
      Wasm.Bytes.set.go(32n, 32n, a, m, b)

# the number of bits in k bytes
def Wasm.Bytes.bits(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      8n+Wasm.Bytes.bits(p)

# the k bytes from a on, the first lowest (spec 4.6.8: little endian)
def Wasm.Bytes.read(+k: Nat, +is64: Bool, +m: Wasm.Bytes(), +a: Word(64n)) -> Word(Wasm.Bytes.bits(k)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      Sd.Word.cat(8n, Wasm.Bytes.bits(p), Wasm.Bytes.get(is64, a, m), Wasm.Bytes.read(p, is64, m, Word.inc(64n, a)))

# the bytes with the k bytes of v from a on, the first lowest
def Wasm.Bytes.write(k: Nat, +is64: Bool, +a: Word(64n), m: Wasm.Bytes(), v: Word(Wasm.Bytes.bits(k))) -> Wasm.Bytes():
  match k:
    case 0n:
      m
    case 1n+p:
      match v:
        case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, hi}}}}}}}}:
          Wasm.Bytes.write(p, is64, Word.inc(64n, a),
            Wasm.Bytes.set(is64, a, m, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}), hi)

# Memory
# ------

# x in 80 bits: room for a sum of three 64-bit numbers
def Wasm.Mem.wide(x: Word(64n)) -> Word(80n):
  Sd.Word.pad(64n, 16n, x)

# the size in bytes of p pages, p * 2^16 (spec 4.2.9)
def Wasm.Mem.size_bytes(p: Word(64n)) -> Word(80n):
  Sd.Word.cat(16n, 64n, Word.zero(16n), p)

# start + len is at most the size in bytes of p pages: an access past it
# traps (spec 4.6.8)
def Wasm.Mem.fits(p: Word(64n), start: Word(80n), len: Word(64n)) -> Bool:
  Cmp.is_le(Word.cmp(80n, Word.add(80n, start, Wasm.Mem.wide(len)), Wasm.Mem.size_bytes(p)))

# a new memory (spec 4.7.1 allocmem) of min pages of zeros, of maximum max,
# whose addresses have 64 bits when is64; its type is valid (spec 3.2: min
# is at most 2^16 pages for 32-bit addresses, 2^48 for 64-bit ones)
def Wasm.Mem.alloc(is64: Bool, min: Word(64n), max: Maybe<&2, Word(64n)>) -> Wasm.Mem:
  Wasm.Mem{is64, min, max, Bt.BitTree.none{}}

def Wasm.Mem.load.if(ok: Bool, k: Nat, is64: Bool, m: Wasm.Bytes(), a: Word(64n)) -> Maybe<&2, Word(Wasm.Bytes.bits(k))>:
  match ok:
    case True{}:
      Some{Wasm.Bytes.read(k, is64, m, a)}
    case False{}:
      None{}

# load (spec 4.6.8): the k bytes of m from a + o on, the first lowest; None
# when a + o + k is past the end of m
def Wasm.Mem.load(+k: Nat, m: Wasm.Mem, +a: Word(64n), +o: Word(64n)) -> Maybe<&2, Word(Wasm.Bytes.bits(k))>:
  match m:
    case Wasm.Mem{is64, pages, max, bytes}:
      Wasm.Mem.load.if(
        Wasm.Mem.fits(pages, Word.add(80n, Wasm.Mem.wide(a), Wasm.Mem.wide(o)), Sd.Word.from_nat(64n, k)),
        k, is64, bytes, Word.add(64n, a, o))

def Wasm.Mem.store.if(
  ok: Bool, k: Nat, +is64: Bool, pages: Word(64n), max: Maybe<&2, Word(64n)>, bytes: Wasm.Bytes(), a: Word(64n),
  v: Word(Wasm.Bytes.bits(k))
) -> Maybe<&2, Wasm.Mem>:
  match ok:
    case True{}:
      Some{Wasm.Mem{is64, pages, max, Wasm.Bytes.write(k, is64, a, bytes, v)}}
    case False{}:
      None{}

# store (spec 4.6.8): m with the k bytes of v from a + o on, the first
# lowest; None when a + o + k is past the end of m
def Wasm.Mem.store(+k: Nat, m: Wasm.Mem, +a: Word(64n), +o: Word(64n), v: Word(Wasm.Bytes.bits(k))) -> Maybe<&2, Wasm.Mem>:
  match m:
    case Wasm.Mem{is64, +pages, max, bytes}:
      Wasm.Mem.store.if(
        Wasm.Mem.fits(pages, Word.add(80n, Wasm.Mem.wide(a), Wasm.Mem.wide(o)), Sd.Word.from_nat(64n, k)),
        k, is64, pages, max, bytes, Word.add(64n, a, o), v)

def Wasm.Mem.grow.if(ok: Bool, is64: Bool, +pages: Word(64n), max: Maybe<&2, Word(64n)>, bytes: Wasm.Bytes(), n: Word(64n)) -> Wasm.Mem & Word(64n):
  match ok:
    case True{}:
      (Wasm.Mem{is64, Word.add(64n, pages, n), max, bytes}, pages)
    case False{}:
      (Wasm.Mem{is64, pages, max, bytes}, Word.not(64n, Word.zero(64n)))

# the size new is at most the maximum, if there is one
def Wasm.Mem.grow.max(new: Word(80n), max: Maybe<&2, Word(64n)>) -> Bool:
  match max:
    case None{}:
      True{}
    case Some{j}:
      Cmp.is_le(Word.cmp(80n, new, Wasm.Mem.wide(j)))

# the most pages that a memory can have: 2^16 for 32-bit addresses, 2^48 for
# 64-bit ones (spec 4.7.1 growmem)
def Wasm.Mem.grow.limit(is64: Bool) -> Word(80n):
  match is64:
    case True{}:
      Sd.Word.cat(48n, 32n, Word.zero(48n), Word.inc(32n, Word.zero(32n)))
    case False{}:
      Sd.Word.cat(16n, 64n, Word.zero(16n), Word.inc(64n, Word.zero(64n)))

# memory.grow (spec 4.6.8, 4.7.1 growmem): m with n more pages of zeros, and
# its old size; or m again and -1 (all ones) when it fails: when the engine
# does not grant it (ok is False), or the new size is past the maximum or the
# limit
def Wasm.Mem.grow(m: Wasm.Mem, +n: Word(64n), ok: Bool) -> Wasm.Mem & Word(64n):
  match m:
    case Wasm.Mem{+is64, +pages, +max, bytes}:
      +new = Word.add(80n, Wasm.Mem.wide(pages), Wasm.Mem.wide(n))
      Wasm.Mem.grow.if(
        ok && Cmp.is_le(Word.cmp(80n, new, Wasm.Mem.grow.limit(is64))) && Wasm.Mem.grow.max(new, max),
        is64, pages, max, bytes, n)

# r after one more byte
def Wasm.Mem.Run.step(r: Wasm.Mem.Run) -> Maybe<&2, Wasm.Mem.Run>:
  match r:
    case Wasm.Mem.Run{+is64, +a, m, s}:
      match s:
        case Wasm.Mem.Src.byte{+b}:
          Some{Wasm.Mem.Run{is64, Word.inc(64n, a), Wasm.Bytes.set(is64, a, m, b), Wasm.Mem.Src.byte{b}}}
        case Wasm.Mem.Src.bytes{+s64, +sa, +sm}:
          Some{Wasm.Mem.Run{is64, Word.inc(64n, a), Wasm.Bytes.set(is64, a, m, Wasm.Bytes.get(s64, sa, sm)),
            Wasm.Mem.Src.bytes{s64, Word.inc(64n, sa), sm}}}
        case Wasm.Mem.Src.list{xs}:
          match xs:
            case Nil{}:
              None{}
            case Con{x, rest}:
              Some{Wasm.Mem.Run{is64, Word.inc(64n, a), Wasm.Bytes.set(is64, a, m, x), Wasm.Mem.Src.list{rest}}}

def Wasm.Mem.run.done(pages: Word(64n), max: Maybe<&2, Word(64n)>, r: Maybe<&2, Wasm.Mem.Run>) -> Maybe<&2, Wasm.Mem>:
  match r:
    case None{}:
      None{}
    case Some{Wasm.Mem.Run{is64, a, m, s}}:
      Some{Wasm.Mem{is64, pages, max, m}}

# a bulk write (spec 4.6.8): when its bounds hold (ok), the memory of
# is64, pages, max and the bytes m, with the n next bytes of s written from a
# on; None (a trap) when they do not hold, or s ends first
def Wasm.Mem.run(
  ok: Bool, +is64: Bool, pages: Word(64n), max: Maybe<&2, Word(64n)>, m: Wasm.Bytes(), a: Word(64n),
  s: Wasm.Mem.Src, +n: Word(64n)
) -> Maybe<&2, Wasm.Mem>:
  match ok:
    case True{}:
      Wasm.Mem.run.done(pages, max,
        Sd.Word.times(~Wasm.Mem.Run, ~Wasm.Mem.Run.step, 64n, n, Some{Wasm.Mem.Run{is64, a, m, s}}))
    case False{}:
      None{}

# memory.fill (spec 4.6.8): m with n bytes b from a on (b: the low byte of
# the i32 operand); None when a + n is past the end of m
def Wasm.Mem.fill(m: Wasm.Mem, +a: Word(64n), b: Word(8n), +n: Word(64n)) -> Maybe<&2, Wasm.Mem>:
  match m:
    case Wasm.Mem{is64, +pages, max, bytes}:
      Wasm.Mem.run(Wasm.Mem.fits(pages, Wasm.Mem.wide(a), n), is64, pages, max, bytes, a, Wasm.Mem.Src.byte{b}, n)

# memory.copy (spec 4.6.8): m with the n bytes of src from s on, written
# from d on, as if through a buffer between them; src is m for a copy inside
# one memory. None when d + n is past the end of m, or s + n past the end of
# src
def Wasm.Mem.copy(m: Wasm.Mem, +d: Word(64n), src: Wasm.Mem, +s: Word(64n), +n: Word(64n)) -> Maybe<&2, Wasm.Mem>:
  match m src:
    case Wasm.Mem{is64, +pages, max, bytes} Wasm.Mem{s64, +spages, smax, sbytes}:
      Wasm.Mem.run(
        Wasm.Mem.fits(pages, Wasm.Mem.wide(d), n) && Wasm.Mem.fits(spages, Wasm.Mem.wide(s), n),
        is64, pages, max, bytes, d, Wasm.Mem.Src.bytes{s64, s, sbytes}, n)

def Wasm.Mem.drop.one(xs: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  match xs:
    case Nil{}:
      None{}
    case Con{x, rest}:
      Some{rest}

def Wasm.Mem.init.of(
  ok: Bool, is64: Bool, pages: Word(64n), max: Maybe<&2, Word(64n)>, m: Wasm.Bytes(), a: Word(64n),
  xs: Maybe<&2, List<&2, Word(8n)>>, n: Word(64n)
) -> Maybe<&2, Wasm.Mem>:
  match xs:
    case None{}:
      None{}
    case Some{rest}:
      Wasm.Mem.run(ok, is64, pages, max, m, a, Wasm.Mem.Src.list{rest}, n)

# memory.init (spec 4.6.8): m with the n bytes of xs, a data segment's bytes,
# from j on, written from a on; None when a + n is past the end of m, or j + n
# past the end of xs. A dropped segment has no bytes (data.drop)
def Wasm.Mem.init(m: Wasm.Mem, +a: Word(64n), xs: List<&2, Word(8n)>, +j: Word(32n), n: Word(32n)) -> Maybe<&2, Wasm.Mem>:
  match m:
    case Wasm.Mem{is64, +pages, max, bytes}:
      +n64 = Sd.Word.pad(32n, 32n, n)
      Wasm.Mem.init.of(
        Wasm.Mem.fits(pages, Wasm.Mem.wide(a), n64), is64, pages, max, bytes, a,
        Sd.Word.times(~List<&2, Word(8n)>, ~Wasm.Mem.drop.one, 32n, j, Some{xs}), n64)

# the bytes m with xs written from a on, when they fit in the room bytes
# left; None when they do not
def Wasm.Mem.write.go(
  xs: List<&2, Word(8n)>, room: Maybe<&2, Word(80n)>, +is64: Bool, +a: Word(64n), m: Wasm.Bytes()
) -> Maybe<&2, Wasm.Bytes()>:
  match xs:
    case Nil{}:
      match room:
        case None{}:
          None{}
        case Some{r}:
          Some{m}
    case Con{x, rest}:
      match room:
        case None{}:
          None{}
        case Some{r}:
          Wasm.Mem.write.go(rest, Word.pred(80n, r), is64, Word.inc(64n, a), Wasm.Bytes.set(is64, a, m, x))

def Wasm.Mem.write.room(ok: Bool, size: Word(80n), a: Word(80n)) -> Maybe<&2, Word(80n)>:
  match ok:
    case True{}:
      Some{Word.sub(80n, size, a)}
    case False{}:
      None{}

def Wasm.Mem.write.done(is64: Bool, pages: Word(64n), max: Maybe<&2, Word(64n)>, r: Maybe<&2, Wasm.Bytes()>) -> Maybe<&2, Wasm.Mem>:
  match r:
    case None{}:
      None{}
    case Some{m}:
      Some{Wasm.Mem{is64, pages, max, m}}

# m with the bytes xs of an active data segment written from a on (spec
# 4.7.2: memory.init of all of xs, then data.drop); None when a + |xs| is
# past the end of m
def Wasm.Mem.write(m: Wasm.Mem, +a: Word(64n), xs: List<&2, Word(8n)>) -> Maybe<&2, Wasm.Mem>:
  match m:
    case Wasm.Mem{+is64, +pages, max, bytes}:
      +size = Wasm.Mem.size_bytes(pages)
      +wa = Wasm.Mem.wide(a)
      Wasm.Mem.write.done(is64, pages, max,
        Wasm.Mem.write.go(xs, Wasm.Mem.write.room(Cmp.is_le(Word.cmp(80n, wa, size)), size, wa), is64, a, bytes))

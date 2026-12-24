import Base
import ../../Shared/shared.bend as Sd
import ./word.bend as W

# X86-64 Virtual Memory & VMAs
# ============================
#
# Models Linux user-space virtual memory (matching Rattle x86-user Linux/Mm):
# a 64-bit byte trie plus a list of non-overlapping mapped VMAs (base, len, r/w/x).

type Bytes is Data:
  Bytes.zero{}
  Bytes.byte{b: Word(8n)}
  Bytes.node{lo: Bytes, hi: Bytes}

type Vma is Data:
  Vma{base: Word(64n), len: Word(64n), r: Bool, w: Bool, x: Bool}

type Mem is Data:
  Mem{vmas: List<&2, Vma>, bytes: Bytes, next_mmap: Word(64n)}

type MmapRes is Data:
  MmapRes{addr: Word(64n), mem: Mem}

# 64-deep binary trie over Word(64n) (lowest bit first)
# -----------------------------------------------------

def Bytes.get.go(d: Nat, w: Word(d), m: Bytes) -> Word(8n):
  match d:
    case 0n:
      match m:
        case Bytes.byte{b}:
          b
        case _:
          Word.zero(8n)
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit:
            case False{}:
              match m:
                case Bytes.node{lo, _}:
                  Bytes.get.go(p, t, lo)
                case _:
                  Word.zero(8n)
            case True{}:
              match m:
                case Bytes.node{_, hi}:
                  Bytes.get.go(p, t, hi)
                case _:
                  Word.zero(8n)

def Bytes.get(m: Bytes, addr: Word(64n)) -> Word(8n):
  Bytes.get.go(64n, addr, m)

def Bytes.set.go(d: Nat, w: Word(d), m: Bytes, b: Word(8n)) -> Bytes:
  match d:
    case 0n:
      Bytes.byte{b}
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit:
            case False{}:
              match m:
                case Bytes.node{lo, hi}:
                  Bytes.node{Bytes.set.go(p, t, lo, b), hi}
                case _:
                  Bytes.node{Bytes.set.go(p, t, Bytes.zero{}, b), Bytes.zero{}}
            case True{}:
              match m:
                case Bytes.node{lo, hi}:
                  Bytes.node{lo, Bytes.set.go(p, t, hi, b)}
                case _:
                  Bytes.node{Bytes.zero{}, Bytes.set.go(p, t, Bytes.zero{}, b)}

def Bytes.set(m: Bytes, addr: Word(64n), b: Word(8n)) -> Bytes:
  Bytes.set.go(64n, addr, m, b)

def Bytes.write_list(bs: List<&2, Word(8n)>, m: Bytes, +addr: Word(64n)) -> Bytes:
  match bs:
    case Nil{}:
      m
    case Con{b, rest}:
      Bytes.write_list(rest, Bytes.set(m, addr, b), Word.add(64n, addr, W.U64.one()))

def Bytes.read_list(n: Nat, +m: Bytes, +addr: Word(64n)) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Bytes.get(m, addr), Bytes.read_list(p, m, Word.add(64n, addr, W.U64.one()))}

# VMA permission & range checks
# -----------------------------

def Vma.perm_ok(v: Vma, nr: Bool, nw: Bool, nx: Bool) -> Bool:
  match v:
    case Vma{_, _, r, w, x}:
      Bool.and(Bool.or(Bool.not(nr), r), Bool.and(Bool.or(Bool.not(nw), w), Bool.or(Bool.not(nx), x)))

# Checks [addr, addr + size) lies inside v (with no 64-bit wrap)
def Vma.covers(v: Vma, +addr: Word(64n), +size: Word(64n), nr: Bool, nw: Bool, nx: Bool) -> Bool:
  match v:
    case Vma{+base, +len, +r, +w, +x}:
      +end = Word.add(64n, addr, size)
      +vend = Word.add(64n, base, len)
      Bool.and(Vma.perm_ok(Vma{base, len, r, w, x}, nr, nw, nx),
        Bool.and(W.U64.ge_u(end, addr),
          Bool.and(W.U64.ge_u(addr, base), W.U64.le_u(end, vend))))

def Vmas.can(vs: List<&2, Vma>, +addr: Word(64n), +size: Word(64n), +nr: Bool, +nw: Bool, +nx: Bool) -> Bool:
  match vs:
    case Nil{}:
      False{}
    case Con{v, rest}:
      Bool.or(Vma.covers(v, addr, size, nr, nw, nx), Vmas.can(rest, addr, size, nr, nw, nx))

def Mem.can(m: Mem, addr: Word(64n), size: Word(64n), nr: Bool, nw: Bool, nx: Bool) -> Bool:
  match m:
    case Mem{vs, _, _}:
      Vmas.can(vs, addr, size, nr, nw, nx)

# Checked loads, stores, and instruction fetch
# --------------------------------------------

def Mem.load_u8.if(ok: Bool, bytes: Bytes, addr: Word(64n)) -> Maybe<&2, Word(8n)>:
  match ok:
    case True{}:
      Some{Bytes.get(bytes, addr)}
    case False{}:
      None{}

def Mem.load_u8(m: Mem, +addr: Word(64n)) -> Maybe<&2, Word(8n)>:
  match m:
    case Mem{vs, bytes, _}:
      Mem.load_u8.if(Vmas.can(vs, addr, W.U64.one(), True{}, False{}, False{}), bytes, addr)

def Mem.load_u32.if(ok: Bool, +bytes: Bytes, +addr: Word(64n)) -> Maybe<&2, Word(32n)>:
  match ok:
    case True{}:
      +a1 = Word.add(64n, addr, W.U64.one())
      +a2 = Word.add(64n, addr, W.U64.from_nat(2n))
      +a3 = Word.add(64n, addr, W.U64.from_nat(3n))
      Some{W.U64.of_bytes4(Bytes.get(bytes, addr), Bytes.get(bytes, a1), Bytes.get(bytes, a2), Bytes.get(bytes, a3))}
    case False{}:
      None{}

def Mem.load_u32(m: Mem, +addr: Word(64n)) -> Maybe<&2, Word(32n)>:
  match m:
    case Mem{vs, bytes, _}:
      Mem.load_u32.if(Vmas.can(vs, addr, W.U64.from_nat(4n), True{}, False{}, False{}), bytes, addr)

def Mem.load_u64.if(ok: Bool, +bytes: Bytes, +addr: Word(64n)) -> Maybe<&2, Word(64n)>:
  match ok:
    case True{}:
      +a1 = Word.add(64n, addr, W.U64.one())
      +a2 = Word.add(64n, addr, W.U64.from_nat(2n))
      +a3 = Word.add(64n, addr, W.U64.from_nat(3n))
      +a4 = Word.add(64n, addr, W.U64.from_nat(4n))
      +a5 = Word.add(64n, addr, W.U64.from_nat(5n))
      +a6 = Word.add(64n, addr, W.U64.from_nat(6n))
      +a7 = Word.add(64n, addr, W.U64.from_nat(7n))
      Some{W.U64.of_bytes8(Bytes.get(bytes, addr), Bytes.get(bytes, a1), Bytes.get(bytes, a2), Bytes.get(bytes, a3),
        Bytes.get(bytes, a4), Bytes.get(bytes, a5), Bytes.get(bytes, a6), Bytes.get(bytes, a7))}
    case False{}:
      None{}

def Mem.load_u64(m: Mem, +addr: Word(64n)) -> Maybe<&2, Word(64n)>:
  match m:
    case Mem{vs, bytes, _}:
      Mem.load_u64.if(Vmas.can(vs, addr, W.U64.from_nat(8n), True{}, False{}, False{}), bytes, addr)

def Mem.store_bytes.if(ok: Bool, vs: List<&2, Vma>, bytes: Bytes, next: Word(64n), addr: Word(64n), bs: List<&2, Word(8n)>) -> Maybe<&2, Mem>:
  match ok:
    case True{}:
      Some{Mem{vs, Bytes.write_list(bs, bytes, addr), next}}
    case False{}:
      None{}

def Mem.store_u8(m: Mem, +addr: Word(64n), b: Word(8n)) -> Maybe<&2, Mem>:
  match m:
    case Mem{+vs, bytes, next}:
      Mem.store_bytes.if(Vmas.can(vs, addr, W.U64.one(), False{}, True{}, False{}), vs, bytes, next, addr, [b])

def Mem.store_u32(m: Mem, +addr: Word(64n), w: Word(32n)) -> Maybe<&2, Mem>:
  match m:
    case Mem{+vs, bytes, next}:
      Mem.store_bytes.if(Vmas.can(vs, addr, W.U64.from_nat(4n), False{}, True{}, False{}), vs, bytes, next, addr, W.U64.to_bytes4(w))

def Mem.store_u64(m: Mem, +addr: Word(64n), w: Word(64n)) -> Maybe<&2, Mem>:
  match m:
    case Mem{+vs, bytes, next}:
      Mem.store_bytes.if(Vmas.can(vs, addr, W.U64.from_nat(8n), False{}, True{}, False{}), vs, bytes, next, addr, W.U64.to_bytes8(w))

def Mem.read_bytes.if(ok: Bool, n: Nat, bytes: Bytes, addr: Word(64n)) -> Maybe<&2, List<&2, Word(8n)>>:
  match ok:
    case True{}:
      Some{Bytes.read_list(n, bytes, addr)}
    case False{}:
      None{}

def Mem.read_bytes(m: Mem, +addr: Word(64n), +n: Nat) -> Maybe<&2, List<&2, Word(8n)>>:
  match m:
    case Mem{vs, bytes, _}:
      Mem.read_bytes.if(Vmas.can(vs, addr, W.U64.from_nat(n), True{}, False{}, False{}), n, bytes, addr)

def Mem.write_bytes(m: Mem, +addr: Word(64n), +bs: List<&2, Word(8n)>) -> Maybe<&2, Mem>:
  match m:
    case Mem{+vs, bytes, next}:
      Mem.store_bytes.if(Vmas.can(vs, addr, W.U64.from_nat(List.length(&2, Word(8n), bs)), False{}, True{}, False{}), vs, bytes, next, addr, bs)

# Fetch up to n executable bytes from rip (stops at non-executable boundary)
def Mem.fetch.if(ok: Bool, b: Word(8n), rest: Unit -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ok:
    case True{}:
      Con{b, rest(Unit{})}
    case False{}:
      Nil{}

def Mem.fetch.go(n: Nat, +vs: List<&2, Vma>, +bytes: Bytes, +rip: Word(64n)) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Mem.fetch.if(Vmas.can(vs, rip, W.U64.one(), False{}, False{}, True{}), Bytes.get(bytes, rip),
        u => Mem.fetch.go(p, vs, bytes, Word.add(64n, rip, W.U64.one())))

def Mem.fetch(m: Mem, rip: Word(64n)) -> List<&2, Word(8n)>:
  match m:
    case Mem{vs, bytes, _}:
      Mem.fetch.go(15n, vs, bytes, rip)

# Page alignment & dynamic mmap / munmap / mremap
# -----------------------------------------------

# Round x up to 4096-byte page boundary (assumes x <= 0x100000000)
def Page.round4k(x: Word(64n)) -> Word(64n):
  +mask = Word.sub(64n, W.U64.zero(), W.U64.of_u32(4096))
  Word.and(64n, Word.add(64n, x, W.U64.of_u32(4095)), mask)

# Initial mmap arena at 0x1000000000 (64 GiB), stride 0x100000000 (4 GiB) per mapping
def Mmap.start() -> Word(64n):
  Sd.Word.cat(32n, 32n, W.U64.lo32(W.U64.zero()), W.U64.lo32(W.U64.of_u32(512)))

def Mmap.stride() -> Word(64n):
  Sd.Word.cat(32n, 32n, W.U64.lo32(W.U64.zero()), W.U64.lo32(W.U64.of_u32(2)))

def Mem.mmap_anon.if(ok: Bool, vs: List<&2, Vma>, bytes: Bytes, +next: Word(64n), sz: Word(64n)) -> Maybe<&2, MmapRes>:
  match ok:
    case True{}:
      Some{MmapRes{next, Mem{Con{Vma{next, sz, True{}, True{}, False{}}, vs}, bytes, Word.add(64n, next, Mmap.stride())}}}
    case False{}:
      None{}

def Mem.mmap_anon(m: Mem, +len: Word(64n)) -> Maybe<&2, MmapRes>:
  match m:
    case Mem{vs, bytes, +next}:
      +sz = Page.round4k(len)
      +ok = Bool.and(W.U64.gt_u(sz, W.U64.zero()), W.U64.le_u(sz, Mmap.stride()))
      Mem.mmap_anon.if(ok, vs, bytes, next, sz)

def Vmas.remove.if(hit: Bool, v: Vma, rest: List<&2, Vma>, more: Unit -> List<&2, Vma>) -> List<&2, Vma>:
  match hit:
    case True{}:
      rest
    case False{}:
      Con{v, more(Unit{})}

def Vmas.remove(vs: List<&2, Vma>, +addr: Word(64n)) -> List<&2, Vma>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{Vma{+base, len, r, w, x}, +rest}:
      Vmas.remove.if(W.U64.eq(base, addr), Vma{base, len, r, w, x}, rest, u => Vmas.remove(rest, addr))

def Mem.munmap(m: Mem, addr: Word(64n)) -> Mem:
  match m:
    case Mem{vs, bytes, next}:
      Mem{Vmas.remove(vs, addr), bytes, next}

def Vmas.resize.if(hit: Bool, v: Vma, rest: List<&2, Vma>, new_len: Word(64n), more: Unit -> Maybe<&2, List<&2, Vma>>) -> Maybe<&2, List<&2, Vma>>:
  match hit v:
    case True{} Vma{base, _, r, w, x}:
      Some{Con{Vma{base, new_len, r, w, x}, rest}}
    case False{} v0:
      Maybe.map(&2, List<&2, Vma>, List<&2, Vma>, rs => Con{v0, rs}, more(Unit{}))

def Vmas.resize(vs: List<&2, Vma>, +addr: Word(64n), +new_len: Word(64n)) -> Maybe<&2, List<&2, Vma>>:
  match vs:
    case Nil{}:
      None{}
    case Con{Vma{+base, len, r, w, x}, +rest}:
      Vmas.resize.if(W.U64.eq(base, addr), Vma{base, len, r, w, x}, rest, new_len, u => Vmas.resize(rest, addr, new_len))

def Mem.mremap.of(vs: Maybe<&2, List<&2, Vma>>, bytes: Bytes, next: Word(64n)) -> Maybe<&2, Mem>:
  match vs:
    case Some{vs2}:
      Some{Mem{vs2, bytes, next}}
    case None{}:
      None{}

def Mem.mremap.if(ok: Bool, vs: List<&2, Vma>, bytes: Bytes, next: Word(64n), addr: Word(64n), sz: Word(64n)) -> Maybe<&2, Mem>:
  match ok:
    case True{}:
      Mem.mremap.of(Vmas.resize(vs, addr, sz), bytes, next)
    case False{}:
      None{}

def Mem.mremap(m: Mem, addr: Word(64n), +new_len: Word(64n)) -> Maybe<&2, Mem>:
  match m:
    case Mem{vs, bytes, next}:
      +sz = Page.round4k(new_len)
      +ok = Bool.and(W.U64.gt_u(sz, W.U64.zero()), W.U64.le_u(sz, Mmap.stride()))
      Mem.mremap.if(ok, vs, bytes, next, addr, sz)

import Base
import ../../Shared/shared.bend as Sd

# Backend.Value
# =============
#
# Target-independent 64-bit tagged-word value representation and RC-with-reuse
# heap node layout (Step 5 measured winner: 2.4x faster on batch trees and
# 6.2x-8.4x faster on live session 16-way tries than Wasm GC).
#
# Low 3 tag bits of every i64 value:
#   0 = HeapPtr  (8-byte aligned linear-memory byte offset)
#   1 = ImmLab   (interned 61-bit LabId: True, False, Nil, Unit, WNil, ...)
#   2 = ImmInt   (unboxed 61-bit Nat / Byte / U32)
#   3 = ImmSpec  (Rfl=0, Efq=1, Era=2, Hole=3)
#   4 = ImmFn    (0-capture closure / top-level fn_idx in bits [35..4])
#   5 = ImmQ0    (erased Q0 placeholder)
#
# Heap node layout at [ptr + 0] (8-byte aligned, total bytes = 8 + 8 * arity):
#   [ptr + 0] (i64 header):
#     bits [63..32] : u32 rc (0 = static/immortal, 1 = unique/reusable, >=2 = shared)
#     bits [31..24] : u8  node kind
#     bits [23..16] : u8  flags (DATA, VALUE, Q0_FST, Q2_FST)
#     bits [15..0]  : u16 field count (arity)
#   [ptr + 8*(1+k)] : i64 tagged-word field k

# Low 3-bit value tags
def Val.tag_mask() -> U32:
  7

def Val.tag.ptr() -> U32:
  0

def Val.tag.lab() -> U32:
  1

def Val.tag.int() -> U32:
  2

def Val.tag.spec() -> U32:
  3

def Val.tag.fn() -> U32:
  4

def Val.tag.q0() -> U32:
  5

# Special immediate payloads (with tag = ImmSpec)
def Val.spec.rfl() -> U32:
  0

def Val.spec.efq() -> U32:
  1

def Val.spec.era() -> U32:
  2

def Val.spec.hole() -> U32:
  3

# Heap node kinds (header bits [31..24])
type NodeKind is Data:
  NodeKind.tup{}
  NodeKind.closure{}
  NodeKind.pap{}
  NodeKind.bytes{}
  NodeKind.trie16{}
  NodeKind.term{}

def NodeKind.code(k: NodeKind) -> U32:
  match k:
    case NodeKind.tup{}:
      0
    case NodeKind.closure{}:
      1
    case NodeKind.pap{}:
      2
    case NodeKind.bytes{}:
      3
    case NodeKind.trie16{}:
      4
    case NodeKind.term{}:
      5

# Header flags (bits [23..16])
def NodeFlag.data() -> U32:
  1

def NodeFlag.value() -> U32:
  2

def NodeFlag.q0_fst() -> U32:
  4

def NodeFlag.q2_fst() -> U32:
  8

# Byte size of a heap node with n 64-bit fields (header + n fields)
def Node.bytes(arity: U32) -> U32:
  U32.add(8, U32.shln(arity, 3n))

# Pack a 64-bit immediate word: (payload << 3) | tag
def Val.pack_imm(payload: Word(64n), tag: U32) -> Word(64n):
  match tag:
    case U32{tw}:
      Word.or(64n, Word.shl(64n, Word.shl(64n, Word.shl(64n, payload))), Sd.Word.pad(32n, 32n, tw))

def Node.header.of(lo: U32, rc: U32) -> Word(64n):
  match lo rc:
    case U32{lw} U32{rw}:
      Sd.Word.cat(32n, 32n, lw, rw)

# Pack a 64-bit heap node header: (rc << 32) | (kind << 24) | (flags << 16) | arity
def Node.header(rc: U32, kind: NodeKind, flags: U32, arity: U32) -> Word(64n):
  Node.header.of(U32.or(U32.or(U32.shln(NodeKind.code(kind), 24n), U32.shln(flags, 16n)), arity), rc)

import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Native/impl.bend as Nt

# Words
# =====
#
# How a target machine has a word of Native in 64 bits, the low half first. The low half is a
# number, the bits of a Word, the address of a cell in bytes, the number of a label, or the place
# of a function in the code. The high half is 128 times the number of the word's kind, and flags: 0
# to 15, how many words the cell of a constructor, a pair or a list has; 16, Data; 32, a pointer;
# 64, one owner. The word none is all 1.
#
# The kind of a constructor is the number of its label, from 64 on. A flat array has the address of
# its version, and its kind is 2^24 more than Flat.code of its elements.

def Kind.rfl() -> U32:
  2

def Kind.opq() -> U32:
  3

def Kind.nil() -> U32:
  4

def Kind.lab() -> U32:
  5

# a pair of the quantity q
def Kind.pair(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      6
    case Bk.Quan.Q1{}:
      7
    case Bk.Quan.Q2{}:
      8

def Kind.con() -> U32:
  9

def Kind.fun() -> U32:
  10

def Kind.exp() -> U32:
  11

def Kind.frame() -> U32:
  12

def Kind.fwd() -> U32:
  13

def Kind.nat() -> U32:
  16

def Kind.u32() -> U32:
  17

# a Word of n bits
def Kind.word(n: Nat) -> U32:
  U32.add(18, U32.from_nat(n))

def Num.kind(t: Nt.Num) -> U32:
  match t:
    case Nt.Num.nat{}:
      Kind.nat()
    case Nt.Num.u32{}:
      Kind.u32()
    case Nt.Num.word{n}:
      Kind.word(n)

# the kind of the first label
def Kind.label() -> U32:
  64

# the kind of the first word of a cell of n words: 15 + 64n
def Kind.hdr(n: Nat) -> U32:
  U32.or(15, U32.shln(U32.from_nat(n), 6n))

# the kind of a flat array
def Flat.kind(s: Nat, k: Nat) -> U32:
  U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k)))

# the flag bits in the high half of a word
def Flag.data() -> U32:
  16

def Flag.ptr() -> U32:
  32

def Flag.unique() -> U32:
  64

# the flags of a pointer to a cell of n < 16 words, with Data bit d
def Ptr.flags(d: Bool, n: Nat) -> U32:
  match d:
    case False{}:
      U32.or(Flag.ptr(), U32.from_nat(n))
    case True{}:
      U32.or(48, U32.from_nat(n))

# the high half of a word
def High(kind: U32, flags: U32) -> U32:
  U32.or(U32.shln(kind, 7n), flags)

# the high half of the first word of a cell of n words
def High.hdr(n: Nat) -> U32:
  High(Kind.hdr(n), 0)

# the constructors False and True, which have the first two labels
def Word.false() -> U32:
  High(64, 16)

def Word.true() -> U32:
  High(65, 16)

import Base
import ../../../Shared/f32.bend as F32
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt

# Emission
# ========
#
# The Wasm code of a function of the low language (Native), which takes 64-bit
# words and gives one. The numbers of labels and functions depend on the whole
# program, so an instruction has their names: the object writes its bytes, and the
# linker the numbers, in a fixed room.
#
# A word in 64 bits. The low half is a number, the bits of a Word, the address
# of a cell in bytes, or the number of a label or a function. The high half is
# 64 times the number of the word's kind, and flags: how many words the cell of
# a constructor, a pair or a list has (0..15), Flag.data() and Flag.ptr(). The
# kind of a constructor is the number of its label. Wd.none{} is -1.
#
# A flat array has the address of its version in the low half. Its kind is larger than that
# of any label: its first three bits are 110, and the 23 others Flat.code of its elements.

# Instructions
# ------------

# an instruction whose words are all on the stack
type Opcode is Data:
  Opcode.unreachable{}
  Opcode.return{}
  # x, y, i: x when the i32 i is not 0, else y
  Opcode.select{}
  # on 64 bits
  Opcode.add{}
  Opcode.sub{}
  Opcode.mul{}
  Opcode.div{}
  Opcode.rem{}
  Opcode.and{}
  Opcode.or{}
  Opcode.xor{}
  Opcode.shl{}
  Opcode.shr{}
  # on 64 bits, of one word: its bits that are 1; the 0 bits below, above them
  Opcode.popcnt{}
  Opcode.ctz{}
  Opcode.clz{}
  # tests, which leave an i32; ge_s: of numbers with a sign
  Opcode.eq{}
  Opcode.lt{}
  Opcode.ge{}
  Opcode.ge_s{}
  Opcode.eqz{}
  # on 32 bits
  Opcode.add32{}
  Opcode.sub32{}
  Opcode.mul32{}
  Opcode.and32{}
  Opcode.or32{}
  Opcode.shl32{}
  Opcode.shr32{}
  Opcode.eqz32{}
  # the low half of a word; the word of an i32, and with its sign
  Opcode.wrap{}
  Opcode.extend{}
  Opcode.extend_s{}

# a constant of 64 bits that is negative
type Mask is Data:
  # Wd.none{}
  Mask.none{}
  # the bits of an address of 8 bytes
  Mask.aligned{}
  # the high half of a word; and without its bit Flag.data()
  Mask.high{}
  Mask.no_data{}
  # all bits but the one of one owner
  Mask.no_u{}

type Instr is Data:
  Instr.op{o: Opcode}
  # constants of 64 bits: one that is not negative, and a negative one
  Instr.i64{hi: U32, lo: U32}
  Instr.mask{m: Mask}
  # a word of the constructor k, whose flags and low half are given; the number of
  # the label k; the label k; a word of the high half hi for the function u of the
  # set s of the def k
  Instr.ctor{k: List<&2, Word(8n)>, flags: U32, lo: U32}
  Instr.kind{k: List<&2, Word(8n)>}
  Instr.lab{k: List<&2, Word(8n)>}
  Instr.ref{hi: U32, s: Nt.Side, k: List<&2, Word(8n)>, u: Nat}
  # a constant of 32 bits below 64
  Instr.i32{x: U32}
  # the local i, and the register i
  Instr.get{i: U32}
  Instr.set{i: U32}
  Instr.tee{i: U32}
  Instr.reg{i: U32}
  Instr.reg_set{i: U32}
  # the word at the i32 on the stack plus o bytes; the byte at this i32
  Instr.load{o: U32}
  Instr.store{o: U32}
  Instr.load8{}
  Instr.store8{}
  Instr.grow{}
  # the same for the memory of arrays
  Instr.flat_load{}
  Instr.flat_store{}
  Instr.flat_grow{}
  # the operation o on the low halves of the words on the stack, with the local t
  Instr.flo{o: F32.Flo, t: U32}
  # call the function u of the runtime; go on with the function f, or with the one
  # whose number is on the stack, of the type t
  Instr.call{u: U32}
  Instr.jump{f: Nt.Fn}
  Instr.goto{t: U32}
  # a when the i32 on the stack is not 0, else b: they leave a word; a when it is
  # not 0: it leaves none
  Instr.if{a: List<&2, Instr>, b: List<&2, Instr>}
  Instr.when{a: List<&2, Instr>}
  # a loop, of one result; and a branch to the start of the one that is d blocks out
  Instr.loop{a: List<&2, Instr>}
  Instr.br{d: U32}

def Put.op(o: Opcode, ps: List<&2, Instr>) -> List<&2, Instr>:
  Con{Instr.op{o}, ps}

# push a constant that is not negative
def I64(hi: U32, lo: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Con{Instr.i64{hi, lo}, ps}

def I32(x: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Con{Instr.i32{x}, ps}

def Put.mask(m: Mask, ps: List<&2, Instr>) -> List<&2, Instr>:
  Con{Instr.mask{m}, ps}

# push a word of the constructor k
def Put.ctor(k: List<&2, Word(8n)>, flags: U32, lo: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Con{Instr.ctor{k, flags, lo}, ps}

# push the word of the high half hi for the function f. The functions of the runtime
# have the first numbers in each program
def Ref.put(hi: U32, f: Nt.Fn, ps: List<&2, Instr>) -> List<&2, Instr>:
  match f:
    case Nt.Fn.def{s, k, u}:
      Con{Instr.ref{hi, s, k, u}, ps}
    case Nt.Fn.rt{u}:
      I64(hi, U32.from_nat(u), ps)

# Kinds
# -----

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

# the first word of a cell of n words: 15 + 128n
def Kind.hdr(n: Nat) -> U32:
  U32.or(15, U32.shln(U32.from_nat(n), 6n))

# from here on, the kinds of constructors
def Kind.nat() -> U32:
  16

def Kind.u32() -> U32:
  17

# a Word of n bits
def Kind.word(n: Nat) -> U32:
  U32.add(18, U32.from_nat(n))

# the bits of a word of n <= 32 bits
def Kind.mask(+n: Nat) -> U32:
  U32{Sd.Word.resize(n, 32n, Sd.Word.fill(n, True{}))}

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

def Flag.data() -> U32:
  16

def Flag.ptr() -> U32:
  32

# the high half of a word
def Hi(kind: U32, flags: U32) -> U32:
  U32.or(U32.shln(kind, 7n), flags)

# the kind of a flat array
def Flat.kind(s: Nat, k: Nat) -> U32:
  U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k)))

# Words
# -----

def Wd.ptr.flags(d: Bool, n: Nat) -> U32:
  match d:
    case False{}:
      U32.or(Flag.ptr(), U32.from_nat(n))
    case True{}:
      U32.or(48, U32.from_nat(n))

# the same, for a word with the bit of one owner
def Ptr.owned(t: Nt.Cell, d: Bool, a: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match t:
    case Nt.Cell.ctor{k, n}:
      Put.ctor(k, U32.or(64, Wd.ptr.flags(d, n)), a, ps)
    case Nt.Cell.pair{q}:
      I64(Hi(Kind.pair(q), U32.or(64, Wd.ptr.flags(d, 2n))), a, ps)
    case Nt.Cell.con{}:
      I64(Hi(Kind.con(), U32.or(64, Wd.ptr.flags(d, 2n))), a, ps)
    case Nt.Cell.fun{}:
      I64(Hi(Kind.fun(), U32.or(64, Wd.ptr.flags(d, 0n))), a, ps)
    case Nt.Cell.exp{}:
      I64(Hi(Kind.exp(), U32.or(64, Wd.ptr.flags(d, 0n))), a, ps)
    case Nt.Cell.frame{}:
      I64(Hi(Kind.frame(), U32.or(64, Wd.ptr.flags(d, 0n))), a, ps)

# the same, for a word without that bit
def Ptr.shared(t: Nt.Cell, d: Bool, a: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match t:
    case Nt.Cell.ctor{k, n}:
      Put.ctor(k, Wd.ptr.flags(d, n), a, ps)
    case Nt.Cell.pair{q}:
      I64(Hi(Kind.pair(q), Wd.ptr.flags(d, 2n)), a, ps)
    case Nt.Cell.con{}:
      I64(Hi(Kind.con(), Wd.ptr.flags(d, 2n)), a, ps)
    case Nt.Cell.fun{}:
      I64(Hi(Kind.fun(), Wd.ptr.flags(d, 0n)), a, ps)
    case Nt.Cell.exp{}:
      I64(Hi(Kind.exp(), Wd.ptr.flags(d, 0n)), a, ps)
    case Nt.Cell.frame{}:
      I64(Hi(Kind.frame(), Wd.ptr.flags(d, 0n)), a, ps)

# push a pointer to a cell of the kind t at the address a, in bytes; u: with the
# bit of one owner
def Ptr.put(t: Nt.Cell, d: Bool, u: Bool, a: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match u:
    case False{}:
      Ptr.shared(t, d, a, ps)
    case True{}:
      Ptr.owned(t, d, a, ps)

# 8 times the number n
def Eight(n: Nat) -> U32:
  U32.shln(U32.from_nat(n), 3n)

# push it, when 32 bits may not hold it
def Eight.put(n: Nat, ps: List<&2, Instr>) -> List<&2, Instr>:
  +x = U32.from_nat(n)
  I64(U32.shrn(x, 29n), U32.shln(x, 3n), ps)

# push the word w
# push the flat array of the kind (s, k) at the address a, in bytes; u: with the bit of
# one owner
def Arr.put(s: Nat, k: Nat, u: Bool, a: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match u:
    case False{}:
      I64(Hi(Flat.kind(s, k), Flag.data()), a, ps)
    case True{}:
      I64(Hi(Flat.kind(s, k), U32.or(64, Flag.data())), a, ps)

def Wd.put(w: Nt.Wd, ps: List<&2, Instr>) -> List<&2, Instr>:
  match w:
    case Nt.Wd.ptr{t, d, a, u}:
      Ptr.put(t, d, u, Eight(a), ps)
    case Nt.Wd.ctor{k}:
      Put.ctor(k, Flag.data(), 0, ps)
    case Nt.Wd.odd{k}:
      Put.ctor(k, 0, 0, ps)
    case Nt.Wd.lab{k}:
      Con{Instr.lab{k}, ps}
    case Nt.Wd.rfl{}:
      I64(Hi(Kind.rfl(), Flag.data()), 0, ps)
    case Nt.Wd.opq{}:
      I64(Hi(Kind.opq(), 0), 0, ps)
    case Nt.Wd.nil{}:
      I64(Hi(Kind.nil(), 0), 0, ps)
    case Nt.Wd.nat{n}:
      I64(Hi(Kind.nat(), Flag.data()), U32.from_nat(n), ps)
    case Nt.Wd.word{+n, w0}:
      I64(Hi(Kind.word(n), Flag.data()), U32{Sd.Word.resize(n, 32n, w0)}, ps)
    case Nt.Wd.u32{w0}:
      I64(Hi(Kind.u32(), Flag.data()), U32{w0}, ps)
    case Nt.Wd.fun{f}:
      Ref.put(Hi(Kind.fun(), 0), f, ps)
    case Nt.Wd.exp{f}:
      Ref.put(Hi(Kind.exp(), 0), f, ps)
    case Nt.Wd.none{}:
      Put.mask(Mask.none{}, ps)
    case Nt.Wd.hdr{n, f}:
      Ref.put(Hi(Kind.hdr(n), 0), f, ps)
    case Nt.Wd.fwd{a}:
      I64(Hi(Kind.fwd(), 0), Eight(a), ps)
    case Nt.Wd.adr{a}:
      Eight.put(a, ps)
    case Nt.Wd.num{n}:
      I64(0, U32.from_nat(n), ps)
    case Nt.Wd.slot{a, n}:
      I64(U32.from_nat(n), Eight(a), ps)
    case Nt.Wd.raw{_}:
      I64(0, 0, ps)
    case Nt.Wd.arr{a, s, k, u}:
      Arr.put(s, k, u, Eight(a), ps)
    case Nt.Wd.flat{_, _}:
      I64(0, 0, ps)

# Short codes
# -----------
#
# Each of these is some code, then ps.

def Put.add(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.op(Opcode.add{}, ps)

def Put.sub(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.op(Opcode.sub{}, ps)

def Put.and(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.op(Opcode.and{}, ps)

def Put.or(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.op(Opcode.or{}, ps)

# shift by n < 64 bits
def Put.shl(n: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  I64(0, n, Put.op(Opcode.shl{}, ps))

def Put.shr(n: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  I64(0, n, Put.op(Opcode.shr{}, ps))

def Put.eq(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.op(Opcode.eq{}, ps)

def Put.lt(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.op(Opcode.lt{}, ps)

def Put.extend(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.op(Opcode.extend{}, ps)

def Put.wrap(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.op(Opcode.wrap{}, ps)

# one of two tests holds; both do
def Put.either(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.op(Opcode.or32{}, ps)

def Put.both(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.op(Opcode.and32{}, ps)

# x, y, i: x when the i32 i is not 0, else y
def Put.select(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.op(Opcode.select{}, ps)

def Put.get(i: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Con{Instr.get{i}, ps}

def Put.set(i: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Con{Instr.set{i}, ps}

def Put.tee(i: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Con{Instr.tee{i}, ps}

def Put.if(a: List<&2, Instr>, b: List<&2, Instr>, ps: List<&2, Instr>) -> List<&2, Instr>:
  Con{Instr.if{a, b}, ps}

# the word i of the cell that the word on the stack points to
def Put.load(i: Nat, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.wrap(Con{Instr.load{Eight(i)}, ps})

# the low half of a word; its high half, where it is
def Put.low(ps: List<&2, Instr>) -> List<&2, Instr>:
  I64(0, 4294967295, Put.and(ps))

def Put.high(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.mask(Mask.high{}, Put.and(ps))

# whether the word on the stack is of the kind; or of one of the n kinds from
# the kind on
def Is.kind(kind: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.shr(39, I64(0, kind, Put.eq(ps)))

def Is.kinds(kind: U32, n: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.shr(39, I64(0, kind, Put.sub(I64(0, n, Put.lt(ps)))))

# whether its kind is the label k
def Is.label(k: List<&2, Word(8n)>, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.shr(39, Con{Instr.kind{k}, Put.eq(ps)})

# whether it is the word w
def Is.word(w: Nt.Wd, ps: List<&2, Instr>) -> List<&2, Instr>:
  Wd.put(w, Put.eq(ps))

# whether the first bit of the word on the stack is set; its bit i
def Is.odd(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.wrap(I32(1, Put.both(ps)))

def Is.set(i: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.shr(i, Is.odd(ps))

# no: the test of a word that no word passes
def Is.never(ps: List<&2, Instr>) -> List<&2, Instr>:
  I64(0, 0, Put.lt(ps))

# whether it, a constructor, has n fields. No cell has 16 or more
def Is.count.if(few: Bool, n: Nat, ps: List<&2, Instr>) -> List<&2, Instr>:
  match few:
    case True{}:
      Put.shr(32, I64(0, 47, Put.and(I64(0, U32.or(Flag.ptr(), U32.from_nat(n)), Put.eq(ps)))))
    case False{}:
      Is.never(ps)

def Is.count(n: Nat, ps: List<&2, Instr>) -> List<&2, Instr>:
  match n:
    case 0n:
      Put.shr(32, I64(0, 63, Put.and(I64(0, Flag.data(), Put.eq(ps)))))
    case 1n+(+p):
      Is.count.if(Nat.is_lt(p, 15n), 1n+p, ps)

# whether it is a constructor with no cell that has fields: a number or a Word
def Is.packed(ps: List<&2, Instr>) -> List<&2, Instr>:
  I64(Hi(Kind.label(), 0), 0, Put.lt(ps))

# whether it is a flat array: the first bit of its kind, which is 2^25 or more. Wd.none{} has it too,
# but Native tests no kind of it
def Is.arr(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.shr(63, I64(0, 1, Put.eq(ps)))

# Special constructors
# --------------------
#
# A Nat, a Word and a U32 are constructors with no cell, but such a constructor
# may have a cell too, when its field is not a value of its type. So the code
# of a test or a field looks for both. It keeps the word in the local t.

# or whether the word in the local t is a constructor of the label k
def Or.label(k: List<&2, Word(8n)>, t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.get(t, Is.label(k, Put.either(ps)))

# whether the word on the stack is the constructor k
def Is.ctor(s: Nt.Special, k: List<&2, Word(8n)>, +t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match s:
    case Nt.Special.zero{}:
      Put.tee(t, Is.word(Nt.Wd.nat{0n}, Or.label(k, t, ps)))
    case Nt.Special.succ{}:
      Put.tee(t, I64(Hi(Kind.nat(), Flag.data()), 1, Put.sub(I64(0, 4294967295, Put.lt(Or.label(k, t, ps))))))
    case Nt.Special.wnil{}:
      Put.tee(t, Is.word(Nt.Wd.word{0n, WNil{}}, Or.label(k, t, ps)))
    case Nt.Special.wcon{}:
      Put.tee(t, Is.kinds(Kind.word(1n), 32, Or.label(k, t, ps)))
    case Nt.Special.u32{}:
      Put.tee(t, Is.kind(Kind.u32(), Or.label(k, t, ps)))
    case Nt.Special.none{}:
      Is.label(k, ps)

# how many fields such a constructor has
def Special.count(s: Nt.Special) -> Nat:
  match s:
    case Nt.Special.succ{}:
      1n
    case Nt.Special.wcon{}:
      2n
    case Nt.Special.u32{}:
      1n
    case _:
      0n

def Is.fields.if(same: Bool, n: Nat, +t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match same:
    case True{}:
      Put.tee(t, Is.packed(Put.get(t, Is.count(n, Put.either(ps)))))
    case False{}:
      Put.tee(t, Is.packed(Put.op(Opcode.eqz32{}, Put.get(t, Is.count(n, Put.both(ps))))))

# whether the constructor on the stack, of the label s, has n fields
def Is.fields(s: Nt.Special, +n: Nat, t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match s:
    case Nt.Special.none{}:
      Is.count(n, ps)
    case +s0:
      Is.fields.if(Nat.is_eq(Special.count(s0), n), n, t, ps)

# whether the word on the stack is the constructor k with a cell of n fields
def Is.cell.if(few: Bool, n: Nat, k: List<&2, Word(8n)>, ps: List<&2, Instr>) -> List<&2, Instr>:
  match few:
    case True{}:
      Put.mask(Mask.no_data{}, Put.and(Put.ctor(k, U32.or(Flag.ptr(), U32.from_nat(n)), 0, Put.eq(ps))))
    case False{}:
      Is.never(ps)

def Is.cell(n: Nat, k: List<&2, Word(8n)>, ps: List<&2, Instr>) -> List<&2, Instr>:
  match n:
    case 0n:
      Put.ctor(k, Flag.data(), 0, Put.eq(ps))
    case 1n+(+p):
      Is.cell.if(Nat.is_lt(p, 15n), 1n+p, k, ps)

def Is.exact.if(same: Bool, s: Nt.Special, +k: List<&2, Word(8n)>, n: Nat, +t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match same:
    case True{}:
      Is.ctor(s, k, t, Put.get(t, Is.packed(Put.get(t, Is.cell(n, k, Put.either(Put.both(ps)))))))
    case False{}:
      Is.cell(n, k, ps)

# whether it is the constructor k, of the label s, with n fields
def Is.exact(s: Nt.Special, k: List<&2, Word(8n)>, +n: Nat, t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match s:
    case Nt.Special.none{}:
      Is.cell(n, k, ps)
    case +s0:
      Is.exact.if(Nat.is_eq(Special.count(s0), n), s0, k, n, t, ps)

# the field i of a number or a Word in the local t, where the word is
def Special.field(s: Nt.Special, i: Nat, +t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match s i:
    case Nt.Special.succ{} _:
      Put.get(t, I64(0, 1, Put.sub(ps)))
    case Nt.Special.wcon{} 0n:
      Wd.put(Nt.Wd.ctor{Nt.Name.bool(True{})}, Wd.put(Nt.Wd.ctor{Nt.Name.bool(False{})}, Put.get(t, Is.odd(Put.select(ps)))))
    case Nt.Special.wcon{} _:
      Put.get(t, Put.high(I64(Hi(1, 0), 0, Put.sub(Put.get(t, Put.low(Put.shr(1, Put.or(ps))))))))
    case _ _:
      Put.get(t, I64(Hi(33, 0), 0, Put.add(ps)))

# the field i of the constructor on the stack, of the label s
def Field.put(s: Nt.Special, +i: Nat, +t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match s:
    case Nt.Special.none{}:
      Put.load(i, ps)
    case +s0:
      Put.tee(t, Is.packed(Put.if(Special.field(s0, i, t, Nil{}), Put.get(t, Put.load(i, Nil{})), ps)))

# Tests
# -----
#
# A test leaves an i32. Its code comes after that of the word x (Test.mid) and
# after that of the word y (Test.fin).

def Test.is_two(o: Nt.Test) -> Bool:
  match o:
    case Nt.Test.rel{r}:
      Nt.Rel.is_two(r)
    case Nt.Test.eq{}:
      True{}
    case Nt.Test.lt{}:
      True{}
    case Nt.Test.same{}:
      True{}
    case Nt.Test.bits{}:
      True{}
    case _:
      False{}

# whether the word on the stack is a Bool
def Is.bool(+t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.tee(t, Is.word(Nt.Wd.ctor{Nt.Name.bool(True{})}, Put.get(t, Is.word(Nt.Wd.ctor{Nt.Name.bool(False{})}, Put.either(ps)))))

def Test.mid(o: Nt.Test, t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match o:
    case Nt.Test.bits{}:
      Is.bool(t, ps)
    case _:
      ps

def Rel.fin(r: Nt.Rel, ps: List<&2, Instr>) -> List<&2, Instr>:
  match r:
    case Nt.Rel.eq{}:
      Put.eq(ps)
    case Nt.Rel.lt{}:
      Put.lt(ps)
    case Nt.Rel.bit{}:
      Is.set(0, ps)

def Test.fin(o: Nt.Test, t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match o:
    case Nt.Test.rel{r}:
      Rel.fin(r, ps)
    case Nt.Test.num{u}:
      Is.kind(Num.kind(u), ps)
    case Nt.Test.eq{}:
      Put.eq(ps)
    case Nt.Test.lt{}:
      Put.lt(ps)
    case Nt.Test.is_ctor{}:
      I64(Hi(Kind.nat(), 0), 0, Put.op(Opcode.ge{}, ps))
    case Nt.Test.ctor{+k}:
      Is.ctor(Nt.Special.of(k), k, t, ps)
    case Nt.Test.count{k, n}:
      Is.fields(Nt.Special.of(k), n, t, ps)
    case Nt.Test.exact{+k, n}:
      Is.exact(Nt.Special.of(k), k, n, t, ps)
    case Nt.Test.is_pair{}:
      Is.kinds(Kind.pair(Bk.Quan.Q0{}), 3, ps)
    case Nt.Test.pair{q}:
      Is.kind(Kind.pair(q), ps)
    case Nt.Test.live{}:
      Is.kinds(Kind.pair(Bk.Quan.Q1{}), 2, ps)
    case Nt.Test.fun{}:
      Is.kind(Kind.fun(), ps)
    case Nt.Test.exp{}:
      Is.kind(Kind.exp(), ps)
    case Nt.Test.is_lab{}:
      Is.kind(Kind.lab(), ps)
    case Nt.Test.lab{k}:
      Is.word(Nt.Wd.lab{k}, ps)
    case Nt.Test.same{}:
      Put.eq(ps)
    case Nt.Test.rfl{}:
      Is.word(Nt.Wd.rfl{}, ps)
    case Nt.Test.nil{}:
      Is.word(Nt.Wd.nil{}, ps)
    case Nt.Test.con{}:
      Is.kind(Kind.con(), ps)
    case Nt.Test.none{}:
      Is.word(Nt.Wd.none{}, ps)
    case Nt.Test.small{}:
      I64(Hi(Kind.nat(), Flag.data()), 0, Put.sub(I64(0, 4294967295, Put.lt(ps))))
    case Nt.Test.bits{}:
      Is.kinds(Kind.word(0n), 32, Put.both(ps))
    case Nt.Test.ptr{}:
      Is.set(37, ps)
    case Nt.Test.data{}:
      Is.set(36, ps)
    case Nt.Test.fwd{}:
      Is.kind(Kind.fwd(), ps)
    case Nt.Test.arr{}:
      Is.arr(ps)
    case Nt.Test.unique{}:
      Is.set(38, ps)

# Arithmetic
# ----------
#
# In two parts, like a test: the words are numbers of the right kinds. The
# result of an operation of 32 bits is on the stack as an i32 when Low.u32
# comes.

# the word of a U32, from its bits; the same for a Nat, from its low half
def Low.u32(ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.extend(I64(Hi(Kind.u32(), Flag.data()), 0, Put.or(ps)))

def High.nat(ps: List<&2, Instr>) -> List<&2, Instr>:
  I64(Hi(Kind.nat(), Flag.data()), 0, Put.or(ps))

# the word of another kind of number with the same bits: d kinds up or down
def Kind.up(d: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  I64(Hi(d, 0), 0, Put.add(ps))

def Kind.down(d: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  I64(Hi(d, 0), 0, Put.sub(ps))

def Prim.mid(p: Nt.Prim, ps: List<&2, Instr>) -> List<&2, Instr>:
  match p:
    case Nt.Prim.nat_mul{}:
      Put.low(ps)
    case Nt.Prim.nat_div{}:
      Put.low(ps)
    case Nt.Prim.nat_mod{}:
      Put.low(ps)
    case Nt.Prim.u32_div{}:
      Put.low(ps)
    case Nt.Prim.u32_mod{}:
      Put.low(ps)
    case Nt.Prim.u32_add{}:
      Put.wrap(ps)
    case Nt.Prim.u32_sub{}:
      Put.wrap(ps)
    case Nt.Prim.u32_mul{}:
      Put.wrap(ps)
    case Nt.Prim.u32_shln{}:
      Put.low(ps)
    case Nt.Prim.u32_shrn{}:
      Put.low(ps)
    case _:
      ps

# the sum of a word of a Nat and a number below 2^32: none when it is too big
def Sum.nat(+t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.add(Put.tee(t, Put.mask(Mask.none{}, Put.get(t, Put.shr(32, I64(0, Hi(Kind.nat(), Flag.data()), Put.eq(Put.select(ps))))))))

# the number x shifted by the Nat y with the instruction o, which looks at 6
# bits of y: 0 when y is 64 or more
def Shift.put(o: Opcode, +t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.tee(t, Put.op(o, I64(0, 0, Put.get(t, Put.low(I64(0, 64, Put.lt(Put.select(Put.wrap(Low.u32(ps))))))))))

# what the instruction o, a division, gives for a number below 2^32 and the low half of a word,
# as a number of the kind k. For 0 it divides by 2^32: the quotient is 0 then, and the
# remainder the first number, as Base says
def Div.put(o: Opcode, k: U32, +t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.tee(t, Put.low(I64(1, 0, Put.get(t, Put.wrap(Put.op(Opcode.eqz32{}, Put.op(Opcode.eqz32{}, Put.select(Put.op(o, I64(Hi(k, Flag.data()), 0, Put.or(ps)))))))))))

# ps, and then the number of the bits of a U32 that c counts
def Count.put(c: Nt.Count, ps: List<&2, Instr>) -> List<&2, Instr>:
  match c:
    case Nt.Count.ones{}:
      I64(Hi(Kind.u32(), Flag.data()), 0, Put.op(Opcode.xor{}, Put.op(Opcode.popcnt{}, I64(Hi(Kind.nat(), Flag.data()), 0, Put.or(ps)))))
    case Nt.Count.zeros{}:
      I64(U32.inc(Hi(Kind.u32(), Flag.data())), 0, Put.op(Opcode.xor{}, Put.op(Opcode.ctz{}, I64(Hi(Kind.nat(), Flag.data()), 0, Put.or(ps)))))
    case Nt.Count.log{}:
      I64(Hi(Kind.u32(), Flag.data()), 0, Put.op(Opcode.xor{}, I64(0, 1, Put.or(Put.op(Opcode.clz{}, I64(Hi(Kind.nat(), Flag.data()), 63, Put.op(Opcode.xor{}, ps)))))))

def Prim.fin(p: Nt.Prim, +t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match p:
    case Nt.Prim.nat_add{}:
      Put.low(Sum.nat(t, ps))
    case Nt.Prim.nat_double{}:
      Put.tee(t, Put.get(t, Put.low(Sum.nat(t, ps))))
    case Nt.Prim.nat_pred{}:
      I64(0, 1, Put.sub(ps))
    case Nt.Prim.nat_sub{}:
      Put.sub(Put.tee(t, I64(0, 0, Put.get(t, I64(0, 0, Put.op(Opcode.ge_s{}, Put.select(High.nat(ps))))))))
    case Nt.Prim.nat_mul{}:
      Put.low(Put.op(Opcode.mul{}, Put.tee(t, High.nat(Put.mask(Mask.none{}, Put.get(t, Put.shr(32, Put.op(Opcode.eqz{}, Put.select(ps)))))))))
    case Nt.Prim.u32_add{}:
      Put.wrap(Put.op(Opcode.add32{}, Low.u32(ps)))
    case Nt.Prim.u32_sub{}:
      Put.wrap(Put.op(Opcode.sub32{}, Low.u32(ps)))
    case Nt.Prim.u32_mul{}:
      Put.wrap(Put.op(Opcode.mul32{}, Low.u32(ps)))
    case Nt.Prim.u32_div{}:
      Div.put(Opcode.div{}, Kind.u32(), t, ps)
    case Nt.Prim.u32_mod{}:
      Div.put(Opcode.rem{}, Kind.u32(), t, ps)
    case Nt.Prim.nat_div{}:
      Div.put(Opcode.div{}, Kind.nat(), t, ps)
    case Nt.Prim.nat_mod{}:
      Div.put(Opcode.rem{}, Kind.nat(), t, ps)
    case Nt.Prim.u32_and{}:
      Put.and(ps)
    case Nt.Prim.u32_or{}:
      Put.or(ps)
    case Nt.Prim.u32_xor{}:
      Put.op(Opcode.xor{}, I64(Hi(Kind.u32(), Flag.data()), 0, Put.or(ps)))
    case Nt.Prim.u32_not{}:
      I64(0, 4294967295, Put.op(Opcode.xor{}, ps))
    case Nt.Prim.u32_inc{}:
      Put.wrap(I32(1, Put.op(Opcode.add32{}, Low.u32(ps))))
    case Nt.Prim.u32_shl{}:
      Put.wrap(I32(1, Put.op(Opcode.shl32{}, Low.u32(ps))))
    case Nt.Prim.u32_shr{}:
      Put.wrap(I32(1, Put.op(Opcode.shr32{}, Low.u32(ps))))
    case Nt.Prim.u32_shln{}:
      Shift.put(Opcode.shl{}, t, ps)
    case Nt.Prim.u32_shrn{}:
      Shift.put(Opcode.shr{}, t, ps)
    case Nt.Prim.u32_to_nat{}:
      Kind.down(1, ps)
    case Nt.Prim.u32_count{c}:
      Count.put(c, ps)
    case Nt.Prim.u32_from_nat{}:
      Kind.up(1, ps)
    case Nt.Prim.u32_fit{+n}:
      I64(0, Kind.mask(n), Put.and(I64(Hi(Kind.word(n), Flag.data()), 0, Put.or(ps))))
    case Nt.Prim.word_u32{n}:
      Kind.down(U32.add(1, U32.from_nat(n)), ps)
    case Nt.Prim.word_nat{n}:
      Kind.down(U32.add(2, U32.from_nat(n)), ps)
    case Nt.Prim.u32_word{}:
      Kind.up(33, ps)
    case Nt.Prim.word_tail{+n}:
      Put.low(Put.shr(1, I64(Hi(Kind.word(n), Flag.data()), 0, Put.or(ps))))
    case Nt.Prim.f32{o}:
      Con{Instr.flo{o, t}, I64(Hi(Kind.word(32n), Flag.data()), 0, Put.or(ps))}

# the U32 on the stack shifted by the constant n < 32 with the instruction o
def Shift.by(ok: Bool, o: Opcode, n: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match ok:
    case True{}:
      Put.wrap(I32(n, Put.op(o, Low.u32(ps))))
    case False{}:
      I64(0, 0, Put.and(Put.wrap(Low.u32(ps))))

# Operations
# ----------
#
# In two parts, like a test.

def Op.is_two(o: Nt.Op) -> Bool:
  match o:
    case Nt.Op.keep{}:
      True{}
    case Nt.Op.own{}:
      True{}
    case Nt.Op.prim{p}:
      Nt.Prim.is_two(p)
    case Nt.Op.cons{}:
      True{}
    case Nt.Op.snoc{}:
      True{}
    case Nt.Op.build{}:
      True{}
    case Nt.Op.move{}:
      True{}
    case Nt.Op.size{}:
      True{}
    case Nt.Op.plus{}:
      True{}
    case Nt.Op.minus{}:
      True{}
    case Nt.Op.at{}:
      True{}
    case Nt.Op.span{}:
      True{}
    case Nt.Op.add{}:
      True{}
    case Nt.Op.sub{}:
      True{}
    case Nt.Op.slot{}:
      True{}
    case Nt.Op.arr{}:
      True{}
    case Nt.Op.mul{}:
      True{}
    case _:
      False{}

# the bit that the Bool on the stack is
def Put.bit(ps: List<&2, Instr>) -> List<&2, Instr>:
  Is.word(Nt.Wd.ctor{Nt.Name.bool(True{})}, Put.extend(ps))

def Op.mid(o: Nt.Op, ps: List<&2, Instr>) -> List<&2, Instr>:
  match o:
    case Nt.Op.prim{p}:
      Prim.mid(p, ps)
    case Nt.Op.cons{}:
      Put.bit(ps)
    case Nt.Op.snoc{}:
      Put.bit(ps)
    case Nt.Op.build{}:
      Put.shl(39, ps)
    case Nt.Op.move{}:
      Put.high(ps)
    case Nt.Op.size{}:
      Put.shr(45, ps)
    case _:
      ps

# Flat.code of the flat array in the local t, with bits before it that do not matter
def Flat.code(t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.get(t, Put.shr(39, ps))

# the same without its last bit that is set; and only this bit
def Flat.rest(+t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Flat.code(t, Flat.code(t, I64(0, 1, Put.sub(Put.and(ps)))))

def Flat.last(+t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Flat.code(t, Flat.rest(t, Put.sub(ps)))

def Op.fin(o: Nt.Op, +t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match o:
    case Nt.Op.prim{p}:
      Prim.fin(p, t, ps)
    case Nt.Op.q1{}:
      I64(63, 4294967295, Put.and(I64(Hi(Kind.pair(Bk.Quan.Q1{}), 0), 0, Put.or(ps))))
    case Nt.Op.succ{}:
      I64(0, 1, Put.add(ps))
    case Nt.Op.cons{}:
      Put.tee(t, Put.add(Put.get(t, Put.low(Put.add(I64(Hi(1, 0), 0, Put.add(ps)))))))
    case Nt.Op.snoc{}:
      Put.tee(t, Put.shr(39, I64(0, Kind.word(0n), Put.sub(Put.op(Opcode.shl{}, Put.get(t, Put.add(I64(Hi(1, 0), 0, Put.add(ps)))))))))
    case Nt.Op.to_u32{}:
      I64(Hi(33, 0), 0, Put.sub(ps))
    case Nt.Op.label{}:
      Put.shr(39, I64(Hi(Kind.lab(), Flag.data()), 0, Put.or(ps)))
    case Nt.Op.build{}:
      Put.tee(t, Put.shl(32, Put.or(I64(Flag.data(), 0, I64(Flag.ptr(), 0, Put.get(t, Put.op(Opcode.eqz{}, Put.select(Put.or(ps)))))))))
    case Nt.Op.odd{}:
      Put.shl(39, ps)
    case Nt.Op.data{}:
      I64(Flag.data(), 0, Put.or(ps))
    case Nt.Op.move{}:
      Put.or(ps)
    case Nt.Op.adr{}:
      Put.low(ps)
    case Nt.Op.fwd{}:
      I64(Hi(Kind.fwd(), 0), 0, Put.or(ps))
    case Nt.Op.size{}:
      Put.shr(32, I64(0, 15, Put.and(Put.tee(t, Put.get(t, Put.op(Opcode.eqz{}, Put.select(ps)))))))
    case Nt.Op.plus{}:
      Put.shl(3, Put.add(ps))
    case Nt.Op.minus{}:
      Put.shl(3, Put.sub(ps))
    case Nt.Op.at{}:
      Put.add(Put.mask(Mask.aligned{}, Put.and(ps)))
    case Nt.Op.span{}:
      Put.sub(Put.shr(3, ps))
    case Nt.Op.add{}:
      Put.add(ps)
    case Nt.Op.sub{}:
      Put.sub(ps)
    case Nt.Op.half{}:
      Put.shr(1, ps)
    case Nt.Op.words{}:
      I64(0, 7, Put.add(Put.shr(3, ps)))
    case Nt.Op.slot{}:
      Put.shl(32, Put.or(ps))
    case Nt.Op.left{}:
      Put.tee(t, Flat.last(t, Put.shl(38, Put.sub(Put.mask(Mask.no_u{}, Put.and(ps))))))
    case Nt.Op.right{}:
      Put.tee(t, Flat.last(t, Put.shl(38, Put.add(Put.mask(Mask.no_u{}, Put.and(ps))))))
    case Nt.Op.from{}:
      Put.shr(39, Put.tee(t, Put.get(t, I64(0, 1, Put.sub(Put.and(Put.shr(1, I64(0, 8388607, Put.and(ps)))))))))
    case Nt.Op.count{}:
      Put.shr(39, Put.tee(t, Put.get(t, Put.get(t, I64(0, 1, Put.sub(Put.and(Put.sub(I64(Hi(Kind.u32(), Flag.data()), 0, Put.or(ps))))))))))
    case Nt.Op.arr{}:
      I64(0, 16777216, Put.or(Put.shl(39, Put.or(I64(U32.or(64, Flag.data()), 0, Put.or(ps))))))
    case Nt.Op.num{}:
      Put.low(ps)
    case Nt.Op.mul{}:
      Put.op(Opcode.mul{}, ps)
    case Nt.Op.u32_of_num{}:
      I64(Hi(Kind.u32(), Flag.data()), 0, Put.or(ps))
    case Nt.Op.share{}:
      Put.mask(Mask.no_u{}, Put.and(ps))
    case Nt.Op.keep{}:
      Put.mask(Mask.no_u{}, Put.or(Put.and(ps)))
    case Nt.Op.own{}:
      I64(64, 0, Put.and(Put.or(ps)))
    case Nt.Op.fresh{}:
      I64(64, 0, Put.or(ps))

# Expressions
# -----------

# where the code of a function finds what it needs besides its locals: a local
# for a word that a test or an operation uses twice; and the register hp. A
# function that makes cells keeps it in the local h, less the bytes n of the
# cells that the code has made since the last call. Its global has the same word
# as the local: so before a call and at the end, the code gives it the register
# only when n is not 0.
type Hp is Data:
  Hp.global{}
  Hp.local{h: U32, n: U32}

type At is Data:
  At{t: U32, hp: Hp}

def At.tmp(at: At) -> U32:
  match at:
    case At{t, _}:
      t

def At.hp(at: At) -> Hp:
  match at:
    case At{_, hp}:
      hp

# add n
def Put.more.if(zero: Bool, n: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match zero:
    case True{}:
      ps
    case False{}:
      I64(0, n, Put.add(ps))

def Put.more(+n: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.more.if(U32.is_zero(n), n, ps)

def Hp.get(hp: Hp, ps: List<&2, Instr>) -> List<&2, Instr>:
  match hp:
    case Hp.global{}:
      Con{Instr.reg{0}, ps}
    case Hp.local{h, n}:
      Put.get(h, Put.more(n, ps))

def Reg.put(i: Nat, hp: Hp, ps: List<&2, Instr>) -> List<&2, Instr>:
  match i:
    case 0n:
      Hp.get(hp, ps)
    case 1n+p:
      Con{Instr.reg{U32.inc(U32.from_nat(p))}, ps}

# the second word, when the test or the operation looks at it
def Second.put(is_two: Bool, y: List<&2, Instr> -> List<&2, Instr>, ps: List<&2, Instr>) -> List<&2, Instr>:
  match is_two:
    case True{}:
      y(ps)
    case False{}:
      ps

# push the word of e
def Exp.put(e: Nt.Exp, +at: At, ps: List<&2, Instr>) -> List<&2, Instr>:
  match e:
    case Nt.Exp.loc{i}:
      Put.get(U32.from_nat(i), ps)
    case Nt.Exp.imm{w}:
      Wd.put(w, ps)
    case Nt.Exp.reg{i}:
      Reg.put(i, At.hp(at), ps)
    case Nt.Exp.load{x, i}:
      Exp.put(x, at, Put.load(i, ps))
    case Nt.Exp.field{k, x, i}:
      Exp.put(x, at, Field.put(Nt.Special.of(k), i, At.tmp(at), ps))
    case Nt.Exp.byte{x, y}:
      Exp.put(x, at, Exp.put(y, at, Put.add(Put.wrap(Con{Instr.load8{}, I64(Hi(Kind.word(8n), Flag.data()), 0, Put.or(ps))}))))
    case Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.num{n}}}:
      Exp.put(x, at, Eight.put(n, Put.add(ps)))
    case Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.num{n}}}:
      Exp.put(x, at, Eight.put(n, Put.sub(ps)))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nat{+n}}}:
      Exp.put(x, at, Shift.by(Nat.is_lt(n, 32n), Opcode.shl32{}, U32.from_nat(n), ps))
    case Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nat{+n}}}:
      Exp.put(x, at, Shift.by(Nat.is_lt(n, 32n), Opcode.shr32{}, U32.from_nat(n), ps))
    case Nt.Exp.op{+o, x, y}:
      Exp.put(x, at, Op.mid(o, Second.put(Op.is_two(o), qs => Exp.put(y, at, qs), Op.fin(o, At.tmp(at), ps))))
    case Nt.Exp.if{+o, x, y, a, b}:
      Exp.put(x, at, Test.mid(o, At.tmp(at), Second.put(Test.is_two(o), qs => Exp.put(y, at, qs), Test.fin(o, At.tmp(at),
        Put.if(Exp.put(a, at, Nil{}), Exp.put(b, at, Nil{}), ps)))))

def Exp.puts(es: List<&2, Nt.Exp>, +at: At, ps: List<&2, Instr>) -> List<&2, Instr>:
  match es:
    case Nil{}:
      ps
    case Con{e, rest}:
      Exp.put(e, at, Exp.puts(rest, at, ps))

def Test.put(+o: Nt.Test, x: Nt.Exp, +y: Nt.Exp, +at: At, ps: List<&2, Instr>) -> List<&2, Instr>:
  Exp.put(x, at, Test.mid(o, At.tmp(at), Second.put(Test.is_two(o), qs => Exp.put(y, at, qs), Test.fin(o, At.tmp(at), ps))))

# Cells
# -----

# the constant that the words es of a new cell make its Data flag: whether
# they are Data, but for those that only a run knows
type Known is Data:
  # one is not; all are; all that are known are
  Known.no{}
  Known.yes{}
  Known.part{}

def Known.and(a: Known, b: Known) -> Known:
  match a b:
    case Known.no{} _:
      Known.no{}
    case _ Known.no{}:
      Known.no{}
    case Known.yes{} b0:
      b0
    case Known.part{} _:
      Known.part{}

def Known.if(b: Bool) -> Known:
  match b:
    case True{}:
      Known.yes{}
    case False{}:
      Known.no{}

def Exp.known(e: Nt.Exp) -> Known:
  match e:
    case Nt.Exp.imm{w}:
      Known.if(Nt.Wd.is_data(w))
    case _:
      Known.part{}

def Exps.known(es: List<&2, Nt.Exp>) -> Known:
  match es:
    case Nil{}:
      Known.yes{}
    case Con{e, rest}:
      Known.and(Exp.known(e), Exps.known(rest))

# the words of a cell of the kind t that its Data flag looks at
def Cell.seen(t: Nt.Cell, es: List<&2, Nt.Exp>) -> Known:
  match t es:
    case Nt.Cell.ctor{_, _} es0:
      Exps.known(es0)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{_, rest}:
      Exps.known(rest)
    case Nt.Cell.pair{_} es0:
      Exps.known(es0)
    case _ _:
      Known.no{}

# the words es of the new cell, from the byte i of the room for cells on: each
# one that only a run knows, and'ed to the flag on the stack
def Flags.put(es: List<&2, Nt.Exp>, +h: U32, +i: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match es:
    case Nil{}:
      ps
    case Con{Nt.Exp.imm{_}, rest}:
      Flags.put(rest, h, U32.add(i, 8), ps)
    case Con{Nt.Exp.loc{j}, rest}:
      Put.get(U32.from_nat(j), Put.and(Flags.put(rest, h, U32.add(i, 8), ps)))
    case Con{_, rest}:
      Put.get(h, Put.wrap(Con{Instr.load{i}, Put.and(Flags.put(rest, h, U32.add(i, 8), ps))}))

def Flags.of(t: Nt.Cell, es: List<&2, Nt.Exp>, +h: U32, +i: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{_, rest}:
      Flags.put(rest, h, U32.add(i, 8), ps)
    case _ es0:
      Flags.put(es0, h, i, ps)

# push the pointer to the new cell of the kind t with the words es, at the
# byte i of the room for cells
def New.put(k: Known, +t: Nt.Cell, es: List<&2, Nt.Exp>, +h: U32, +i: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match k:
    case Known.no{}:
      Put.get(h, Ptr.put(t, False{}, True{}, i, Put.add(ps)))
    case Known.yes{}:
      Put.get(h, Ptr.put(t, True{}, True{}, i, Put.add(ps)))
    case Known.part{}:
      Put.get(h, Ptr.put(t, False{}, True{}, i, Put.add(I64(Flag.data(), 0, Flags.of(t, es, h, i, Put.or(ps))))))

# the words es on the stack, each after the address h
def Args.put(es: List<&2, Nt.Exp>, +h: U32, +at: At, ps: List<&2, Instr>) -> List<&2, Instr>:
  match es:
    case Nil{}:
      ps
    case Con{e, rest}:
      Put.get(h, Put.wrap(Exp.put(e, at, Args.put(rest, h, at, ps))))

# store the words of es, the last one first: the first one goes i bytes past
# its address
def Stores.put(es: List<&2, Nt.Exp>, +i: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match es:
    case Nil{}:
      ps
    case Con{_, rest}:
      Stores.put(rest, U32.add(i, 8), Con{Instr.store{i}, ps})

def Cell.put.of(hp: Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +at: At, ps: List<&2, Instr>) -> List<&2, Instr>:
  match hp:
    case Hp.global{}:
      Put.op(Opcode.unreachable{}, ps)
    case Hp.local{+h, +i}:
      Args.put(es, h, at, Stores.put(es, i, New.put(Cell.seen(t, es), t, es, h, i, ps)))

# push a new cell of the kind t with the words es
def Cell.put(t: Nt.Cell, es: List<&2, Nt.Exp>, +at: At, ps: List<&2, Instr>) -> List<&2, Instr>:
  Cell.put.of(At.hp(at), t, es, at, ps)

def Hp.past(hp: Hp, n: Nat) -> Hp:
  match hp:
    case Hp.global{}:
      Hp.global{}
    case Hp.local{h, i}:
      Hp.local{h, U32.add(i, Eight(n))}

# where the code after a new cell of n words finds things
def At.past(at: At, n: Nat) -> At:
  match at:
    case At{t, hp}:
      At{t, Hp.past(hp, n)}

def Hp.whole(hp: Hp) -> Hp:
  match hp:
    case Hp.global{}:
      Hp.global{}
    case Hp.local{h, _}:
      Hp.local{h, 0}

# where it does once the local has all of the register hp
def At.whole(at: At) -> At:
  match at:
    case At{t, hp}:
      At{t, Hp.whole(hp)}

# Functions
# ---------

# put the register hp in its global
def Hp.save.if(zero: Bool, h: U32, n: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match zero:
    case True{}:
      ps
    case False{}:
      Put.get(h, I64(0, n, Put.add(Con{Instr.reg_set{0}, ps})))

def Hp.save(hp: Hp, ps: List<&2, Instr>) -> List<&2, Instr>:
  match hp:
    case Hp.global{}:
      ps
    case Hp.local{h, +n}:
      Hp.save.if(U32.is_zero(n), h, n, ps)

# take it back from there
def Hp.load(hp: Hp, ps: List<&2, Instr>) -> List<&2, Instr>:
  match hp:
    case Hp.global{}:
      ps
    case Hp.local{h, _}:
      Con{Instr.reg{0}, Put.set(h, ps)}

# give it the word on the stack
def Hp.set(hp: Hp, ps: List<&2, Instr>) -> List<&2, Instr>:
  match hp:
    case Hp.global{}:
      Con{Instr.reg_set{0}, ps}
    case Hp.local{h, _}:
      Put.tee(h, Con{Instr.reg_set{0}, ps})

# put all of it in the local, and in its global
def Hp.fill.if(zero: Bool, +h: U32, n: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  match zero:
    case True{}:
      ps
    case False{}:
      Put.get(h, I64(0, n, Put.add(Put.tee(h, Con{Instr.reg_set{0}, ps}))))

def Hp.fill(hp: Hp, ps: List<&2, Instr>) -> List<&2, Instr>:
  match hp:
    case Hp.global{}:
      ps
    case Hp.local{h, +n}:
      Hp.fill.if(U32.is_zero(n), h, n, ps)

# call the function u of the runtime with the words es; push what it gives
def Call.put(u: Nat, es: List<&2, Nt.Exp>, +at: At, ps: List<&2, Instr>) -> List<&2, Instr>:
  +hp = At.hp(at)
  Hp.save(hp, Exp.puts(es, at, Con{Instr.call{U32.from_nat(u)}, Hp.load(hp, ps)}))

# the type of the functions of n words, after those of the two exports
def Type.words(n: Nat) -> U32:
  U32.add(2, U32.from_nat(n))

# the word on the stack, once it is not none: with none, the function ends
def Need.put(+t: U32, ps: List<&2, Instr>) -> List<&2, Instr>:
  Put.tee(t, Is.word(Nt.Wd.none{}, Con{Instr.when{Wd.put(Nt.Status.none(), Put.op(Opcode.return{}, Nil{}))}, Put.get(t, ps)}))

# whether a jump of the code can go on in the code: that is so in the function f of k words, whose
# code is in a loop, d blocks out
type Self is Data:
  Self.none{}
  Self.loop{f: Nt.Fn, k: Nat, d: Nat}

# a jump from inside more than 100 blocks is a call
def Self.if(is_near: Bool, f: Nt.Fn, k: Nat, d: Nat) -> Self:
  match is_near:
    case True{}:
      Self.loop{f, k, d}
    case False{}:
      Self.none{}

# the same in a block
def Self.in(me: Self) -> Self:
  match me:
    case Self.none{}:
      Self.none{}
    case Self.loop{f, k, +d}:
      Self.if(Nat.is_lt(d, 100n), f, k, 1n+d)

# whether e is the word of the local i
def Loc.is(e: Nt.Exp, i: Nat) -> Bool:
  match e:
    case Nt.Exp.loc{j}:
      Nat.is_eq(j, i)
    case _:
      False{}

def New.push(is_old: Bool, e: Nt.Exp, +at: At, ps: List<&2, Instr>) -> List<&2, Instr>:
  match is_old:
    case True{}:
      ps
    case False{}:
      Exp.put(e, at, ps)

# push the words es for the locals from i on, but for each one that is there
def News.push(es: List<&2, Nt.Exp>, +i: Nat, +at: At, ps: List<&2, Instr>) -> List<&2, Instr>:
  match es:
    case Nil{}:
      ps
    case Con{+e, rest}:
      New.push(Loc.is(e, i), e, at, News.push(rest, 1n+i, at, ps))

def New.set(is_old: Bool, i: Nat, ps: List<&2, Instr>) -> List<&2, Instr>:
  match is_old:
    case True{}:
      ps
    case False{}:
      Put.set(U32.from_nat(i), ps)

# put them there
def News.set(es: List<&2, Nt.Exp>, +i: Nat, ps: List<&2, Instr>) -> List<&2, Instr>:
  match es:
    case Nil{}:
      ps
    case Con{e, rest}:
      News.set(rest, 1n+i, New.set(Loc.is(e, i), i, ps))

# whether to go on with g and n words is to start f, of k words, again
def Self.is(f: Nt.Fn, k: Nat, g: Nt.Fn, n: Nat) -> Bool:
  Nat.is_eq(k, n) && Nt.Fn.is_eq(f, g)

def Jump.if(is_self: Bool, f: Nt.Fn, +es: List<&2, Nt.Exp>, d: Nat, +at: At) -> List<&2, Instr>:
  match is_self:
    case True{}:
      News.push(es, 0n, at, News.set(es, 0n, Con{Instr.br{U32.from_nat(d)}, Nil{}}))
    case False{}:
      Exp.puts(es, at, Con{Instr.jump{f}, Nil{}})

# go on with f and the words es
def Jump.put(me: Self, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +at: At) -> List<&2, Instr>:
  match me:
    case Self.none{}:
      Exp.puts(es, at, Con{Instr.jump{f}, Nil{}})
    case Self.loop{g, k, d}:
      Jump.if(Self.is(g, k, f, List.length(&2, Nt.Exp, es)), f, es, d, at)

# the code c, whose next local is n; me: where a jump goes that starts the function again
def Ins.code(c: Nt.Ins, +n: U32, +at: At, +me: Self) -> List<&2, Instr>:
  match c:
    case Nt.Ins.let{e, c2}:
      Exp.put(e, at, Put.set(n, Ins.code(c2, U32.inc(n), at, me)))
    case Nt.Ins.if{o, x, y, h, m}:
      Test.put(o, x, y, at, Put.if(Ins.code(h, n, at, Self.in(me)), Ins.code(m, n, at, Self.in(me)), Nil{}))
    case Nt.Ins.cell{t, +es, c2}:
      Cell.put(t, es, at, Put.set(n, Ins.code(c2, U32.inc(n), At.past(at, List.length(&2, Nt.Exp, es)), me)))
    case Nt.Ins.call{u, es, c2}:
      Call.put(u, es, at, Put.set(n, Ins.code(c2, U32.inc(n), At.whole(at), me)))
    case Nt.Ins.fix{o, x, y, a, u, es, c2}:
      Test.put(o, x, y, at, Put.if(Exp.put(a, at, Hp.fill(At.hp(at), Nil{})), Call.put(u, es, at, Need.put(At.tmp(at), Nil{})),
        Put.set(n, Ins.code(c2, U32.inc(n), At.whole(at), me))))
    case Nt.Ins.store{a, i, e, c2}:
      Exp.put(a, at, Put.wrap(Exp.put(e, at, Con{Instr.store{Eight(i)}, Ins.code(c2, n, at, me)})))
    case Nt.Ins.set{0n, e, c2}:
      Exp.put(e, at, Hp.set(At.hp(at), Ins.code(c2, n, At.whole(at), me)))
    case Nt.Ins.set{i, e, c2}:
      Exp.put(e, at, Con{Instr.reg_set{U32.from_nat(i)}, Ins.code(c2, n, at, me)})
    case Nt.Ins.put{a, x, e, c2}:
      Exp.put(a, at, Exp.put(x, at, Put.add(Put.wrap(Exp.put(e, at, Con{Instr.store8{}, Ins.code(c2, n, at, me)})))))
    case Nt.Ins.grow{e, c2}:
      Exp.put(e, at, Put.wrap(Con{Instr.grow{}, Put.op(Opcode.extend_s{}, Put.set(n, Ins.code(c2, U32.inc(n), at, me)))}))
    case Nt.Ins.flat_get{e, c2}:
      Exp.put(e, at, Put.wrap(Con{Instr.flat_load{}, Put.set(n, Ins.code(c2, U32.inc(n), at, me))}))
    case Nt.Ins.flat_set{a, e, c2}:
      Exp.put(a, at, Put.wrap(Exp.put(e, at, Con{Instr.flat_store{}, Ins.code(c2, n, at, me)})))
    case Nt.Ins.flat_grow{e, c2}:
      Exp.put(e, at, Put.wrap(Con{Instr.flat_grow{}, Put.op(Opcode.extend_s{}, Put.set(n, Ins.code(c2, U32.inc(n), at, me)))}))
    case Nt.Ins.jump{f, es}:
      Hp.save(At.hp(at), Jump.put(me, f, es, at))
    case Nt.Ins.goto{e, +es}:
      Hp.save(At.hp(at), Exp.puts(es, at, Exp.put(e, at, Put.wrap(Con{Instr.goto{Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))))
    case Nt.Ins.ret{e}:
      Hp.save(At.hp(at), Exp.put(e, at, Nil{}))
    case Nt.Ins.trap{}:
      Put.op(Opcode.unreachable{}, Nil{})

# the same where each jump is a call
def Ins.put(c: Nt.Ins, n: U32, at: At) -> List<&2, Instr>:
  Ins.code(c, n, at, Self.none{})

# what the code of a function holds: how many locals, and whether it makes
# cells
type Seen is Data:
  Seen{locals: U32, cells: Bool}

def Seen.with(r: Seen, n: U32) -> Seen:
  match r:
    case Seen{m, cells}:
      Seen{U32.max(n, m), cells}

def Seen.cell(r: Seen) -> Seen:
  match r:
    case Seen{m, _}:
      Seen{m, True{}}

# what the code c holds, whose next local is n, besides r
def Ins.seen(c: Nt.Ins, +n: U32, r: Seen) -> Seen:
  match c:
    case Nt.Ins.let{_, c2}:
      Ins.seen(c2, U32.inc(n), r)
    case Nt.Ins.if{_, _, _, h, m}:
      Ins.seen(m, n, Ins.seen(h, n, r))
    case Nt.Ins.cell{_, _, c2}:
      Ins.seen(c2, U32.inc(n), Seen.cell(r))
    case Nt.Ins.call{_, _, c2}:
      Ins.seen(c2, U32.inc(n), r)
    case Nt.Ins.fix{_, _, _, _, _, _, c2}:
      Ins.seen(c2, U32.inc(n), r)
    case Nt.Ins.store{_, _, _, c2}:
      Ins.seen(c2, n, r)
    case Nt.Ins.set{_, _, c2}:
      Ins.seen(c2, n, r)
    case Nt.Ins.put{_, _, _, c2}:
      Ins.seen(c2, n, r)
    case Nt.Ins.grow{_, c2}:
      Ins.seen(c2, U32.inc(n), r)
    case Nt.Ins.flat_get{_, c2}:
      Ins.seen(c2, U32.inc(n), r)
    case Nt.Ins.flat_set{_, _, c2}:
      Ins.seen(c2, n, r)
    case Nt.Ins.flat_grow{_, c2}:
      Ins.seen(c2, U32.inc(n), r)
    case _:
      Seen.with(r, n)

# whether the code c starts the function f, of k words, again
def Ins.again(c: Nt.Ins, +f: Nt.Fn, +k: Nat) -> Bool:
  match c:
    case Nt.Ins.let{_, c2}:
      Ins.again(c2, f, k)
    case Nt.Ins.if{_, _, _, h, m}:
      Bool.or(Ins.again(h, f, k), Ins.again(m, f, k))
    case Nt.Ins.cell{_, _, c2}:
      Ins.again(c2, f, k)
    case Nt.Ins.call{_, _, c2}:
      Ins.again(c2, f, k)
    case Nt.Ins.fix{_, _, _, _, _, _, c2}:
      Ins.again(c2, f, k)
    case Nt.Ins.store{_, _, _, c2}:
      Ins.again(c2, f, k)
    case Nt.Ins.set{_, _, c2}:
      Ins.again(c2, f, k)
    case Nt.Ins.put{_, _, _, c2}:
      Ins.again(c2, f, k)
    case Nt.Ins.grow{_, c2}:
      Ins.again(c2, f, k)
    case Nt.Ins.flat_get{_, c2}:
      Ins.again(c2, f, k)
    case Nt.Ins.flat_set{_, _, c2}:
      Ins.again(c2, f, k)
    case Nt.Ins.flat_grow{_, c2}:
      Ins.again(c2, f, k)
    case Nt.Ins.jump{g, es}:
      Self.is(f, k, g, List.length(&2, Nt.Exp, es))
    case _:
      False{}

# whether the function f of k words may be a loop. Plain code has none, so that few bytes are
# enough for it (README 3.1); and one that has only a frame does not start itself again
def Fn.loops(f: Nt.Fn, k: Nat) -> Bool:
  match f k:
    case Nt.Fn.def{Nt.Side.tree{}, _, _} _:
      False{}
    case Nt.Fn.def{_, _, _} 1n+(1n+_):
      True{}
    case Nt.Fn.rt{_} _:
      True{}
    case _ _:
      False{}

# a function: the number of its type; how many locals it has besides its words; and
# its code
type Body is Data:
  Body{t: U32, ls: Maybe<&2, U32>, xs: List<&2, Instr>}

# the function whose code c holds r
def Fun.body(r: Seen, t: U32, +n: U32, c: Nt.Ins) -> Body:
  match r:
    case Seen{+m, False{}}:
      Body{t, Some{U32.add(2, U32.sub(m, n))}, Ins.put(c, n, At{m, Hp.global{}})}
    case Seen{+m, True{}}:
      +h = U32.inc(m)
      Body{t, Some{U32.add(2, U32.sub(m, n))}, Con{Instr.reg{0}, Put.set(h, Ins.put(c, n, At{m, Hp.local{h, 0}}))}}

# the same when the code is a loop. Each round takes the register hp from its global
def Loop.body(r: Seen, t: U32, +n: U32, c: Nt.Ins, me: Self) -> Body:
  match r:
    case Seen{+m, False{}}:
      Body{t, Some{U32.add(2, U32.sub(m, n))}, Con{Instr.loop{Ins.code(c, n, At{m, Hp.global{}}, me)}, Nil{}}}
    case Seen{+m, True{}}:
      +h = U32.inc(m)
      Body{t, Some{U32.add(2, U32.sub(m, n))}, Con{Instr.loop{Con{Instr.reg{0}, Put.set(h, Ins.code(c, n, At{m, Hp.local{h, 0}}, me))}}, Nil{}}}

# the function f of k words, which are the first n locals
def Fun.of(is_loop: Bool, f: Nt.Fn, +k: Nat, +n: U32, +c: Nt.Ins) -> Body:
  match is_loop:
    case True{}:
      Loop.body(Ins.seen(c, n, Seen{0, False{}}), Type.words(k), n, c, Self.loop{f, k, 0n})
    case False{}:
      Fun.body(Ins.seen(c, n, Seen{0, False{}}), Type.words(k), n, c)

def Fun.put(f: Nt.Fun) -> Body:
  match f:
    case Nt.Fun{+f0, +n, +c}:
      Fun.of(Fn.loops(f0, n) && Ins.again(c, f0, n), f0, n, U32.from_nat(n), c)

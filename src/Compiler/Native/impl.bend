import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ../../Shared/f32.bend as F

# Native
# ======
#
# The compiler's low language: functions on words, with a heap of cells and a
# few registers. Labels and functions have names here; the linker gives them
# numbers, and Wasm gets 64 bits for each word. A function's code has no loop:
# a loop is a function that ends with a call of itself. Each value that a code
# binds is a new local, the next one.

# Numbers
# -------
#
# A Nat, a U32 and a Word are data in Bend: chains of constructors. A word holds
# them as numbers, and an operation on them does what the function of Base with
# its name does.

# a kind of number
type Num is Data:
  Num.nat{}
  Num.u32{}
  Num.word{n: Nat}

type Number is Data:
  Number.nat{n: Nat}
  Number.u32{x: U32}
  Number.word{n: Nat, w: Word(n)}

# what is counted in a U32: its bits that are 1; the 0 bits below them, 32 at 0; the
# bits below the highest one, 0 at 0
type Count is Data:
  Count.ones{}
  Count.zeros{}
  Count.log{}

# an operation on one number or two
type Prim is Data:
  Prim.nat_add{}
  Prim.nat_sub{}
  Prim.nat_mul{}
  Prim.nat_double{}
  # the Nat before one that is not 0
  Prim.nat_pred{}
  # what Nat.divmod gives: the quotient and the remainder
  Prim.nat_div{}
  Prim.nat_mod{}
  Prim.u32_add{}
  Prim.u32_sub{}
  Prim.u32_mul{}
  Prim.u32_div{}
  Prim.u32_mod{}
  Prim.u32_and{}
  Prim.u32_or{}
  Prim.u32_xor{}
  Prim.u32_not{}
  Prim.u32_inc{}
  Prim.u32_shl{}
  Prim.u32_shr{}
  # of a U32 and a Nat
  Prim.u32_shln{}
  Prim.u32_shrn{}
  Prim.u32_to_nat{}
  # how many bits of a U32 are so
  Prim.u32_count{c: Count}
  Prim.u32_from_nat{}
  # the low n <= 32 bits of a U32; the U32 of n bits
  Prim.u32_fit{n: Nat}
  Prim.word_u32{n: Nat}
  # the Nat of n bits; the bits of a U32; the bits of 1 + n after the first
  Prim.word_nat{n: Nat}
  Prim.u32_word{}
  Prim.word_tail{n: Nat}
  # on the 32 bits of floats
  Prim.f32{o: F.Flo}

# what a test asks of two numbers of one kind; or of the first bit of the first
# number, which is a Word
type Rel is Data:
  Rel.eq{}
  Rel.lt{}
  Rel.bit{}

# Words
# -----

# the sets of functions that come from a def. One that is no function has only
# the first set, which is its code
type Side is Data:
  # what runs its calls
  Side.call{}
  # what it is as a value
  Side.value{}
  # its plain code, for any number of arguments
  Side.tree{}

# a function of the program
type Fn is Data:
  # the function u of the set s of the def k
  Fn.def{s: Side, k: List<&2, Word(8n)>, u: Nat}
  # the runtime
  Fn.rt{u: Nat}

# what runs the calls of k, which give the arguments that Face says; or the code
# of k, which is no function
def Fn.call(k: List<&2, Word(8n)>) -> Fn:
  Fn.def{Side.call{}, k, 0n}

# the function that k is with its first i arguments, which it captured
def Fn.value(k: List<&2, Word(8n)>, i: Nat) -> Fn:
  Fn.def{Side.value{}, k, i}

# the code of the function k, which takes the list of its arguments
def Fn.tree(k: List<&2, Word(8n)>) -> Fn:
  Fn.def{Side.tree{}, k, 0n}

# where functions come from
type Home is Data:
  Home.def{s: Side, k: List<&2, Word(8n)>}
  Home.rt{}

# the function u of h
def Home.fn(h: Home, u: Nat) -> Fn:
  match h:
    case Home.def{s, k}:
      Fn.def{s, k, u}
    case Home.rt{}:
      Fn.rt{u}

# a kind of cell
type Cell is Data:
  # the constructor k with its n fields
  Cell.ctor{k: List<&2, Word(8n)>, n: Nat}
  Cell.pair{q: Bk.Quan}
  # a list of two values or more: its head and its tail. A list of one value is
  # this value
  Cell.con{}
  # a header, then the values that the code captured
  Cell.fun{}
  Cell.exp{}
  # a header, the frame below, then the values
  Cell.frame{}

type Wd is Data:
  # a pointer to a cell at the address a; d: the value is Data
  # u: no other live word points to the cell
  Wd.ptr{t: Cell, d: Bool, a: Nat, u: Bool}
  # the constructor k with no fields; and with fields that fit no test
  Wd.ctor{k: List<&2, Word(8n)>}
  Wd.odd{k: List<&2, Word(8n)>}
  Wd.lab{k: List<&2, Word(8n)>}
  Wd.rfl{}
  Wd.opq{}
  Wd.nil{}
  # a Nat, a Word of n <= 32 bits and a U32: constructors with no cell
  Wd.nat{n: Nat}
  Wd.word{n: Nat, w: Word(n)}
  Wd.u32{w: Word(32n)}
  # a function and a thunk that captured no value
  Wd.fun{f: Fn}
  Wd.exp{f: Fn}
  # no value: what a helper gives when it fails
  Wd.none{}
  # the first word of a cell of n words, whose code is f
  Wd.hdr{n: Nat, f: Fn}
  # the mark of a cell that the collector moved to a
  Wd.fwd{a: Nat}
  # an address and a number
  Wd.adr{a: Nat}
  Wd.num{n: Nat}
  # 2^k elements of a flat array from the element s on, as the version at the address a of
  # the memory of arrays has them; and that memory, with its pages, which only the word 1 of
  # the memory can be
  # u: no other live word points to the block
  Wd.arr{a: Nat, s: Nat, k: Nat, u: Bool}
  Wd.flat{ws: List<&2, Wd>, pages: Nat}
  # an address of bytes and how many there are: what a run gives the host
  Wd.slot{a: Nat, n: Nat}
  # eight bytes of the host, of which these are the first ones; with none, any
  # word at all
  Wd.raw{bs: List<&2, Word(8n)>}

def Wd.is_data(w: Wd) -> Bool:
  match w:
    case Wd.ptr{_, d, _, _}:
      d
    case Wd.ctor{_}:
      True{}
    case Wd.lab{_}:
      True{}
    case Wd.rfl{}:
      True{}
    case Wd.nat{_}:
      True{}
    case Wd.word{_, _}:
      True{}
    case Wd.u32{_}:
      True{}
    case Wd.arr{_, _, _, _}:
      True{}
    case _:
      False{}

# whether w has the bit of one owner: only a pointer or a flat array can
def Wd.u(w: Wd) -> Bool:
  match w:
    case Wd.ptr{_, _, _, u}:
      u
    case Wd.arr{_, _, _, u}:
      u
    case _:
      False{}

# w with the bit b of one owner, when it has room for it
def Wd.with_u(w: Wd, b: Bool) -> Wd:
  match w:
    case Wd.ptr{t, d, a, _}:
      Wd.ptr{t, d, a, b}
    case Wd.arr{a, s, k, _}:
      Wd.arr{a, s, k, b}
    case w0:
      w0

def Wd.is_none(w: Wd) -> Bool:
  match w:
    case Wd.none{}:
      True{}
    case _:
      False{}

def Wd.all_data(ws: List<&2, Wd>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{w, rest}:
      Wd.is_data(w) && Wd.all_data(rest)

# whether a cell of the words ws is Data
def Cell.is_data(t: Cell, ws: List<&2, Wd>) -> Bool:
  match t ws:
    case Cell.ctor{_, _} ws0:
      Wd.all_data(ws0)
    case Cell.pair{Bk.Quan.Q0{}} Con{_, rest}:
      Wd.all_data(rest)
    case Cell.pair{_} ws0:
      Wd.all_data(ws0)
    case _ _:
      False{}

# Code
# ----

# a test of the words x and y; most look only at x
type Test is Data:
  # of two addresses or of two numbers
  Test.eq{}
  Test.lt{}
  # x is a constructor; the constructor k; k, with n fields, when it is k; k
  # with n fields
  Test.is_ctor{}
  Test.ctor{k: List<&2, Word(8n)>}
  Test.count{k: List<&2, Word(8n)>, n: Nat}
  Test.exact{k: List<&2, Word(8n)>, n: Nat}
  # x is a pair; of the quantity q; of a live first component
  Test.is_pair{}
  Test.pair{q: Bk.Quan}
  Test.live{}
  # x is a function; a thunk
  Test.fun{}
  Test.exp{}
  # x is a label; the label k; x and y are the same label, when both are labels
  Test.is_lab{}
  Test.lab{k: List<&2, Word(8n)>}
  Test.same{}
  Test.rfl{}
  Test.nil{}
  # x is a list of two values or more, which has a cell
  Test.con{}
  Test.none{}
  # x is a Nat and not the largest one; x is a Bool and y a Word that has room
  # for it
  Test.small{}
  Test.bits{}
  # x is a number of the kind t; x and y are numbers that are so
  Test.num{t: Num}
  Test.rel{r: Rel}
  # x is a pointer; Data; the mark of a cell that moved
  Test.ptr{}
  Test.data{}
  Test.fwd{}
  # x is a flat array
  Test.arr{}
  # x is a pointer or a flat array with the bit of one owner
  Test.unique{}

# an operation on the words x and y; some use only x
type Op is Data:
  # the pair x, of the quantity Q1
  Op.q1{}
  # the Nat after x; the Word of the first bit x and the others y; the Word y,
  # then the last bit x; the U32 of the Word x
  Op.succ{}
  Op.cons{}
  Op.snoc{}
  Op.to_u32{}
  # the label of the constructor x, when x is no Nat, Word or U32; and the
  # constructor of the label x with y < 16 fields, at no address
  Op.label{}
  Op.build{}
  # the constructor of the label x whose fields fit no test; the pointer x, as
  # Data
  Op.odd{}
  Op.data{}
  # the number that p gives, or none when it is a Nat that no word holds
  Op.prim{p: Prim}
  # the pointer x with the address y; the address of a pointer or a mark
  Op.move{}
  Op.adr{}
  # the mark of the address x
  Op.fwd{}
  # the number of words of the cell of the pointer y, whose first word is x
  Op.size{}
  # an address and a number: x + y, x - y; the address of the byte y from x on
  Op.plus{}
  Op.minus{}
  Op.at{}
  # x - y of two addresses
  Op.span{}
  # numbers: x + y, x - y, half of x, the words of x bytes
  Op.add{}
  Op.sub{}
  Op.half{}
  Op.words{}
  # the address x of y bytes
  Op.slot{}
  # the two halves of the flat array x; its first element; how many it has, a U32
  Op.left{}
  Op.right{}
  Op.from{}
  Op.count{}
  # the version at the address x, of y elements; the number that the U32 x is; x * y of
  # two numbers
  Op.arr{}
  Op.num{}
  Op.mul{}
  # the U32 that the number x is, when it has 32 bits
  Op.u32_of_num{}
  # x without the bit of one owner; x with it when x and y have it; x with it when
  # x or y has it
  Op.share{}
  Op.keep{}
  Op.own{}
  # x with the bit of one owner: the pointer to a cell that was just made
  Op.fresh{}

# an expression: it changes nothing
type Exp is Data:
  Exp.loc{i: Nat}
  Exp.imm{w: Wd}
  # the register i
  Exp.reg{i: Nat}
  # the word i of the cell that e, a pointer or an address, points to
  Exp.load{e: Exp, i: Nat}
  # the field i of e, the constructor k
  Exp.field{k: List<&2, Word(8n)>, e: Exp, i: Nat}
  # the byte x from the address e on, as a Word
  Exp.byte{e: Exp, x: Exp}
  Exp.op{o: Op, x: Exp, y: Exp}
  Exp.if{o: Test, x: Exp, y: Exp, a: Exp, b: Exp}

type Ins is Data:
  # bind the word of e
  Ins.let{e: Exp, c: Ins}
  Ins.if{o: Test, x: Exp, y: Exp, h: Ins, m: Ins}
  # bind a new cell of the words es
  Ins.cell{t: Cell, es: List<&2, Exp>, c: Ins}
  # bind the word that the function u of the runtime gives
  Ins.call{u: Nat, es: List<&2, Exp>, c: Ins}
  # bind the word of a when the test holds, else what u gives; when that is
  # none, end with the status that says that the program has no result
  Ins.fix{o: Test, x: Exp, y: Exp, a: Exp, u: Nat, es: List<&2, Exp>, c: Ins}
  # put e in the word i of the cell at the address a; in the register i
  Ins.store{a: Exp, i: Nat, e: Exp, c: Ins}
  Ins.set{i: Nat, e: Exp, c: Ins}
  # put the Word e of 8 bits in the byte x from the address a on, after the
  # bytes before it
  Ins.put{a: Exp, x: Exp, e: Exp, c: Ins}
  # add so many pages to the memory; bind the number of pages before, or none
  Ins.grow{e: Exp, c: Ins}
  # the same for the memory of arrays: bind the word at the address e; put e at the address a
  Ins.flat_get{e: Exp, c: Ins}
  Ins.flat_set{a: Exp, e: Exp, c: Ins}
  Ins.flat_grow{e: Exp, c: Ins}
  # go on with the function f, or with the one that the word i names, which
  # traps when it takes another number of words
  Ins.jump{f: Fn, es: List<&2, Exp>}
  Ins.goto{i: Exp, es: List<&2, Exp>}
  Ins.ret{e: Exp}
  Ins.trap{}

# a function of n words
type Fun is Data:
  Fun{f: Fn, n: Nat, c: Ins}

# Registers
# ---------

# the address of the next cell, and the end of the room for cells
def Reg.hp() -> Nat:
  0n

def Reg.lim() -> Nat:
  1n

# the region that a collection moves the cells of. Between collections: where the
# young part of the old space starts, and how far it may grow before it is moved
def Reg.from() -> Nat:
  2n

def Reg.to() -> Nat:
  3n

# the end of the old space, how far it may grow before a collection moves it
# too, and the end of the memory
def Reg.top() -> Nat:
  4n

def Reg.full() -> Nat:
  5n

def Reg.end() -> Nat:
  6n

# the function that takes the next input of the host; nil at first
def Reg.next() -> Nat:
  7n

# Names
# -----

def Name.zero() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(90), Sd.Byte.from_u32(101), Sd.Byte.from_u32(114), Sd.Byte.from_u32(111)]

def Name.succ() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(83), Sd.Byte.from_u32(117), Sd.Byte.from_u32(99), Sd.Byte.from_u32(99)]

def Name.u32() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(85), Sd.Byte.from_u32(51), Sd.Byte.from_u32(50)]

# LT, EQ and GT
def Name.lt() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(76), Sd.Byte.from_u32(84)]

def Name.eq() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(69), Sd.Byte.from_u32(81)]

def Name.gt() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(71), Sd.Byte.from_u32(84)]

# Tuple, the constructor of a pair
def Name.tuple() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(84), Sd.Byte.from_u32(117), Sd.Byte.from_u32(112), Sd.Byte.from_u32(108), Sd.Byte.from_u32(101)]

def Name.bool(b: Bool) -> List<&2, Word(8n)>:
  match b:
    case True{}:
      Pg.Program.name.true()
    case False{}:
      Pg.Program.name.false()

# the constructors that can be numbers
type Special is Data:
  Special.zero{}
  Special.succ{}
  Special.wnil{}
  Special.wcon{}
  Special.u32{}
  # any other label
  Special.none{}

def Special.if(hit: Bool, s: Special, rest: Unit -> Special) -> Special:
  match hit:
    case True{}:
      s
    case False{}:
      rest(Unit{})

# whether the first byte of k is one from S to Z, as it is in the five names
def Special.may(k: List<&2, Word(8n)>) -> Bool:
  match k:
    case Nil{}:
      False{}
    case Con{b, _}:
      U32.is_lt(U32.sub(Sd.Byte.to_u32(b), 83), 8)

def Special.pick(may: Bool, +k: List<&2, Word(8n)>) -> Special:
  match may:
    case False{}:
      Special.none{}
    case True{}:
      Special.if(Nm.Name.same(k, Name.zero()), Special.zero{}, u =>
      Special.if(Nm.Name.same(k, Name.succ()), Special.succ{}, u =>
        Special.if(Nm.Name.same(k, Pg.Program.name.wnil()), Special.wnil{}, u =>
          Special.if(Nm.Name.same(k, Pg.Program.name.wcon()), Special.wcon{}, u =>
            Special.if(Nm.Name.same(k, Name.u32()), Special.u32{}, u => Special.none{})))))

# the compiler asks this for each label again and again, and nearly all are none of these
def Special.of(+k: List<&2, Word(8n)>) -> Special:
  Special.pick(Special.may(k), k)

# Statuses
# --------

# the status of a run: a result, no more memory, no result, a request
def Status.ok() -> Wd:
  Wd.num{0n}

def Status.memory() -> Wd:
  Wd.num{1n}

def Status.none() -> Wd:
  Wd.num{2n}

def Status.more() -> Wd:
  Wd.num{3n}

# Meaning of the tests and operations
# -----------------------------------
#
# None{}: no code of the compiler does this.

# a word holds the Nat n: 32 bits give it back. A proof can not unfold a comparison
# with the largest one
def Nat.fits(+n: Nat) -> Bool:
  Nat.is_eq(U32.to_nat(U32.from_nat(n)), n)

# a word holds 8 times n
def Nat.fits8(n: Nat) -> Bool:
  Nat.fits(Nat.double(Nat.double(Nat.double(n))))

# n is the largest Nat that a word holds
def Nat.is_top(+n: Nat) -> Bool:
  Nat.fits(n) && Bool.not(Nat.fits(1n+n))

# the constructor that a word is, when it is one
def Wd.label(w: Wd) -> Maybe<&2, List<&2, Word(8n)>>:
  match w:
    case Wd.ptr{Cell.ctor{k, _}, _, _, _}:
      Some{k}
    case Wd.ctor{k}:
      Some{k}
    case Wd.odd{k}:
      Some{k}
    case Wd.nat{0n}:
      Some{Name.zero()}
    case Wd.nat{1n+_}:
      Some{Name.succ()}
    case Wd.word{0n, _}:
      Some{Pg.Program.name.wnil()}
    case Wd.word{1n+_, _}:
      Some{Pg.Program.name.wcon()}
    case Wd.u32{_}:
      Some{Name.u32()}
    case _:
      None{}

# how many fields it has
def Wd.count(w: Wd) -> Nat:
  match w:
    case Wd.ptr{Cell.ctor{_, n}, _, _, _}:
      n
    case Wd.nat{1n+_}:
      1n
    case Wd.word{1n+_, _}:
      2n
    case Wd.u32{_}:
      1n
    case _:
      0n

# the field i of a constructor with no cell
def Wd.part(w: Wd, i: Nat) -> Maybe<&2, Wd>:
  match w i:
    case Wd.nat{1n+n} 0n:
      Some{Wd.nat{n}}
    case Wd.word{1n+_, WCon{b, _}} 0n:
      Some{Wd.ctor{Name.bool(b)}}
    case Wd.word{1n+n, WCon{_, t}} 1n:
      Some{Wd.word{n, t}}
    case Wd.u32{x} 0n:
      Some{Wd.word{32n, x}}
    case _ _:
      None{}

def Label.is(k: Maybe<&2, List<&2, Word(8n)>>, j: List<&2, Word(8n)>) -> Bool:
  match k:
    case Some{h}:
      Sd.Name.is_eq(h, j)
    case None{}:
      False{}

def Quan.is_eq(p: Bk.Quan, q: Bk.Quan) -> Bool:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      True{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      True{}
    case _ _:
      False{}

def Bool.is_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def Wd.bit(w: Wd) -> Maybe<&2, Bool>:
  match w:
    case Wd.ctor{k}:
      Pg.Program.unbit(k)
    case _:
      None{}

def Test.count.if(ok: Bool, n: Nat, m: Nat) -> Maybe<&2, Bool>:
  match ok:
    case True{}:
      Some{Nat.is_eq(n, m)}
    case False{}:
      None{}

# how a word may be tested
type Sort is Data:
  # the value of a term
  Sort.value{}
  # none{}, the first word of a cell, a number or an address, bytes of the host
  Sort.none{}
  Sort.head{}
  Sort.other{}
  Sort.raw{}

def Wd.sort(w: Wd) -> Sort:
  match w:
    case Wd.none{}:
      Sort.none{}
    case Wd.hdr{_, _}:
      Sort.head{}
    case Wd.fwd{_}:
      Sort.head{}
    case Wd.adr{_}:
      Sort.other{}
    case Wd.num{_}:
      Sort.other{}
    case Wd.slot{_, _}:
      Sort.other{}
    case Wd.raw{_}:
      Sort.raw{}
    case Wd.flat{_, _}:
      Sort.raw{}
    case _:
      Sort.value{}

# whether a word of the sort s, which is no Word, has room for a Bool: we know it only
# of values
def Sort.bits(s: Sort) -> Maybe<&2, Bool>:
  match s:
    case Sort.value{}:
      Some{False{}}
    case _:
      None{}

# a word of the sort s may take the test o
def Test.is_ok(o: Test, s: Sort) -> Bool:
  match o s:
    case Test.eq{} Sort.other{}:
      True{}
    case Test.eq{} _:
      False{}
    case Test.lt{} Sort.other{}:
      True{}
    case Test.lt{} _:
      False{}
    case _ Sort.value{}:
      True{}
    case Test.ptr{} Sort.head{}:
      True{}
    case Test.fwd{} Sort.head{}:
      True{}
    case Test.arr{} Sort.head{}:
      True{}
    case Test.none{} Sort.none{}:
      True{}
    case Test.none{} Sort.other{}:
      True{}
    case Test.ctor{_} Sort.none{}:
      True{}
    case Test.is_pair{} Sort.none{}:
      True{}
    case Test.pair{_} Sort.none{}:
      True{}
    case Test.live{} Sort.none{}:
      True{}
    case _ _:
      False{}

def Num.of(x: Number) -> Num:
  match x:
    case Number.nat{_}:
      Num.nat{}
    case Number.u32{_}:
      Num.u32{}
    case Number.word{n, _}:
      Num.word{n}

# the kind of the number that p gives
def Prim.num(p: Prim) -> Num:
  match p:
    case Prim.nat_add{}:
      Num.nat{}
    case Prim.nat_sub{}:
      Num.nat{}
    case Prim.nat_mul{}:
      Num.nat{}
    case Prim.nat_double{}:
      Num.nat{}
    case Prim.nat_pred{}:
      Num.nat{}
    case Prim.nat_div{}:
      Num.nat{}
    case Prim.nat_mod{}:
      Num.nat{}
    case Prim.u32_to_nat{}:
      Num.nat{}
    case Prim.u32_count{_}:
      Num.nat{}
    case Prim.word_nat{_}:
      Num.nat{}
    case Prim.u32_fit{n}:
      Num.word{n}
    case Prim.u32_word{}:
      Num.word{32n}
    case Prim.word_tail{n}:
      Num.word{n}
    case Prim.f32{_}:
      Num.word{32n}
    case _:
      Num.u32{}

def Num.is_eq(t: Num, u: Num) -> Bool:
  match t u:
    case Num.nat{} Num.nat{}:
      True{}
    case Num.u32{} Num.u32{}:
      True{}
    case Num.word{n} Num.word{m}:
      Nat.is_eq(n, m)
    case _ _:
      False{}

def Number.if(ok: Bool, x: Number) -> Maybe<&2, Number>:
  match ok:
    case True{}:
      Some{x}
    case False{}:
      None{}

def Count.get(c: Count, a: U32) -> Nat:
  match c:
    case Count.ones{}:
      U32.popcount(a)
    case Count.zeros{}:
      U32.ctz(a)
    case Count.log{}:
      U32.log2(a)

def Float.if(ok: Bool, w: Word(32n)) -> Maybe<&2, Word(32n)>:
  match ok:
    case True{}:
      Some{w}
    case False{}:
      None{}

# the bits of the float x
def Number.float(x: Number) -> Maybe<&2, Word(32n)>:
  match x:
    case Number.word{+n, w}:
      Float.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, w))
    case _:
      None{}

# the operation o on x and y; one that takes a single float does not read y
def Flo.number(two: Bool, o: F.Flo, x: Maybe<&2, Word(32n)>, y: Maybe<&2, Word(32n)>) -> Maybe<&2, Number>:
  match two x y:
    case True{} Some{a} Some{b}:
      Some{Number.word{32n, F.Flo.run(o, a, b)}}
    case False{} Some{+a} _:
      Some{Number.word{32n, F.Flo.run(o, a, a)}}
    case _ _ _:
      None{}

# the number that a word is, when it is one
def Wd.number(w: Wd) -> Maybe<&2, Number>:
  match w:
    case Wd.nat{n}:
      Some{Number.nat{n}}
    case Wd.u32{x}:
      Some{Number.u32{U32{x}}}
    case Wd.word{n, x}:
      Some{Number.word{n, x}}
    case _:
      None{}

# The operands of an operation
# ----------------------------

# what an operation takes: a word of one shape, any word, or no word
type Arg is Data:
  Arg.none{}
  Arg.any{}
  Arg.nat{}
  Arg.u32{}
  Arg.word{}
  Arg.number{}
  Arg.adr{}
  Arg.num{}
  Arg.lab{}
  Arg.ptr{}
  Arg.arr{}

# what such a word has
type Ptr is Data:
  Ptr{t: Cell, d: Bool, a: Nat, u: Bool}

type Arr is Data:
  Arr{a: Nat, s: Nat, k: Nat, u: Bool}

type Bits is Data:
  Bits{n: Nat, w: Word(n)}

def Arg.Of(t: Arg) -> Data:
  match t:
    case Arg.none{}:
      Unit
    case Arg.any{}:
      Wd
    case Arg.nat{}:
      Nat
    case Arg.u32{}:
      U32
    case Arg.word{}:
      Bits
    case Arg.number{}:
      Number
    case Arg.adr{}:
      Nat
    case Arg.num{}:
      Nat
    case Arg.lab{}:
      List<&2, Word(8n)>
    case Arg.ptr{}:
      Ptr
    case Arg.arr{}:
      Arr

# the word w as a t, and the word of the t v: w when a t is no word
def Wd.as(t: Arg, w: Wd) -> Maybe<&2, Arg.Of(t)>:
  match t w:
    case Arg.none{} _:
      Some{Unit{}}
    case Arg.any{} w0:
      Some{w0}
    case Arg.nat{} Wd.nat{n}:
      Some{n}
    case Arg.u32{} Wd.u32{x}:
      Some{U32{x}}
    case Arg.word{} Wd.word{n, x}:
      Some{Bits{n, x}}
    case Arg.number{} w0:
      Wd.number(w0)
    case Arg.adr{} Wd.adr{a}:
      Some{a}
    case Arg.num{} Wd.num{n}:
      Some{n}
    case Arg.lab{} Wd.lab{k}:
      Some{k}
    case Arg.ptr{} Wd.ptr{t0, d, a, u}:
      Some{Ptr{t0, d, a, u}}
    case Arg.arr{} Wd.arr{a, s, k, u}:
      Some{Arr{a, s, k, u}}
    case _ _:
      None{}

# the word of a number, which 64 bits may not hold
def Number.raw(x: Number) -> Wd:
  match x:
    case Number.nat{n}:
      Wd.nat{n}
    case Number.u32{U32{w}}:
      Wd.u32{w}
    case Number.word{n, w}:
      Wd.word{n, w}

def Ptr.wd(p: Ptr) -> Wd:
  match p:
    case Ptr{t, d, a, u}:
      Wd.ptr{t, d, a, u}

def Arr.wd(r: Arr) -> Wd:
  match r:
    case Arr{a, s, k, u}:
      Wd.arr{a, s, k, u}

def Bits.wd(b: Bits) -> Wd:
  match b:
    case Bits{n, w}:
      Wd.word{n, w}

def Arg.wd(t: Arg, v: Arg.Of(t), w: Wd) -> Wd:
  match t v:
    case Arg.none{} _:
      w
    case Arg.any{} x:
      x
    case Arg.nat{} n:
      Wd.nat{n}
    case Arg.u32{} U32{x}:
      Wd.u32{x}
    case Arg.word{} b:
      Bits.wd(b)
    case Arg.number{} x:
      Number.raw(x)
    case Arg.adr{} a:
      Wd.adr{a}
    case Arg.num{} n:
      Wd.num{n}
    case Arg.lab{} k:
      Wd.lab{k}
    case Arg.ptr{} p:
      Ptr.wd(p)
    case Arg.arr{} r:
      Arr.wd(r)

# the first operand of p, and the second one
def Prim.first(p: Prim) -> Arg:
  match p:
    case Prim.nat_add{}:
      Arg.nat{}
    case Prim.nat_sub{}:
      Arg.nat{}
    case Prim.nat_mul{}:
      Arg.nat{}
    case Prim.nat_div{}:
      Arg.nat{}
    case Prim.nat_mod{}:
      Arg.nat{}
    case Prim.nat_double{}:
      Arg.nat{}
    case Prim.nat_pred{}:
      Arg.nat{}
    case Prim.u32_from_nat{}:
      Arg.nat{}
    case Prim.word_u32{_}:
      Arg.word{}
    case Prim.word_nat{_}:
      Arg.word{}
    case Prim.word_tail{_}:
      Arg.word{}
    case Prim.f32{_}:
      Arg.number{}
    case _:
      Arg.u32{}

def Prim.second(p: Prim) -> Arg:
  match p:
    case Prim.nat_add{}:
      Arg.nat{}
    case Prim.nat_sub{}:
      Arg.nat{}
    case Prim.nat_mul{}:
      Arg.nat{}
    case Prim.nat_div{}:
      Arg.nat{}
    case Prim.nat_mod{}:
      Arg.nat{}
    case Prim.u32_shln{}:
      Arg.nat{}
    case Prim.u32_shrn{}:
      Arg.nat{}
    case Prim.u32_add{}:
      Arg.u32{}
    case Prim.u32_sub{}:
      Arg.u32{}
    case Prim.u32_mul{}:
      Arg.u32{}
    case Prim.u32_div{}:
      Arg.u32{}
    case Prim.u32_mod{}:
      Arg.u32{}
    case Prim.u32_and{}:
      Arg.u32{}
    case Prim.u32_or{}:
      Arg.u32{}
    case Prim.u32_xor{}:
      Arg.u32{}
    case Prim.f32{o}:
      Bool.pick(Arg, F.Flo.is_two(o), Arg.number{}, Arg.none{})
    case _:
      Arg.none{}

# whether a t is a word
def Arg.is_word(t: Arg) -> Bool:
  match t:
    case Arg.none{}:
      False{}
    case _:
      True{}

def Prim.is_two(p: Prim) -> Bool:
  Arg.is_word(Prim.second(p))

# the float operation o on x and y; one that takes a single float does not read y
def Flo.value(two: Bool, o: F.Flo, x: Number, y: Arg.Of(Bool.pick(Arg, two, Arg.number{}, Arg.none{}))) -> Maybe<&2, Number>:
  match two y:
    case True{} y0:
      Flo.number(True{}, o, Number.float(x), Number.float(y0))
    case False{} _:
      Flo.number(False{}, o, Number.float(x), None{})

# what p gives for its operands
def Prim.value(p: Prim, a: Arg.Of(Prim.first(p)), b: Arg.Of(Prim.second(p))) -> Maybe<&2, Number>:
  match p a b:
    case Prim.nat_add{} a b:
      Some{Number.nat{Nat.add(a, b)}}
    case Prim.nat_sub{} a b:
      Some{Number.nat{Nat.sub(a, b)}}
    case Prim.nat_mul{} a b:
      Some{Number.nat{Nat.mul(a, b)}}
    case Prim.nat_double{} a _:
      Some{Number.nat{Nat.double(a)}}
    case Prim.nat_pred{} 0n _:
      None{}
    case Prim.nat_pred{} 1n+a _:
      Some{Number.nat{a}}
    case Prim.nat_div{} a b:
      Some{Number.nat{Nat.div(a, b)}}
    case Prim.nat_mod{} a b:
      Some{Number.nat{Nat.mod(a, b)}}
    case Prim.u32_add{} a b:
      Some{Number.u32{U32.add(a, b)}}
    case Prim.u32_sub{} a b:
      Some{Number.u32{U32.sub(a, b)}}
    case Prim.u32_mul{} a b:
      Some{Number.u32{U32.mul(a, b)}}
    case Prim.u32_div{} a b:
      Some{Number.u32{U32.div(a, b)}}
    case Prim.u32_mod{} a b:
      Some{Number.u32{U32.mod(a, b)}}
    case Prim.u32_and{} a b:
      Some{Number.u32{U32.and(a, b)}}
    case Prim.u32_or{} a b:
      Some{Number.u32{U32.or(a, b)}}
    case Prim.u32_xor{} a b:
      Some{Number.u32{U32.xor(a, b)}}
    case Prim.u32_not{} a _:
      Some{Number.u32{U32.not(a)}}
    case Prim.u32_inc{} a _:
      Some{Number.u32{U32.inc(a)}}
    case Prim.u32_shl{} a _:
      Some{Number.u32{U32.shl(a)}}
    case Prim.u32_shr{} a _:
      Some{Number.u32{U32.shr(a)}}
    case Prim.u32_shln{} a n:
      Some{Number.u32{U32.shln(a, n)}}
    case Prim.u32_shrn{} a n:
      Some{Number.u32{U32.shrn(a, n)}}
    case Prim.u32_to_nat{} a _:
      Some{Number.nat{U32.to_nat(a)}}
    case Prim.u32_count{c} a _:
      Some{Number.nat{Count.get(c, a)}}
    case Prim.u32_from_nat{} a _:
      Some{Number.u32{U32.from_nat(a)}}
    case Prim.u32_fit{+m} U32{w} _:
      Number.if(Nat.is_le(m, 32n), Number.word{m, Sd.Word.resize(32n, m, w)})
    case Prim.word_u32{m} Bits{+n, w} _:
      Number.if(Nat.is_eq(m, n), Number.u32{U32{Sd.Word.resize(n, 32n, w)}})
    case Prim.word_nat{m} Bits{+n, w} _:
      Number.if(Nat.is_eq(m, n), Number.nat{Word.to_nat(n, w)})
    case Prim.u32_word{} U32{w} _:
      Some{Number.word{32n, w}}
    case Prim.word_tail{_} Bits{0n, _} _:
      None{}
    case Prim.word_tail{m} Bits{1n+(+n), WCon{_, w}} _:
      Number.if(Nat.is_eq(m, n), Number.word{n, w})
    case Prim.f32{+o} x y:
      Flo.value(F.Flo.is_two(o), o, x, y)

# the number x as a t
def Number.as(t: Arg, x: Number) -> Maybe<&2, Arg.Of(t)>:
  match t x:
    case Arg.none{} _:
      Some{Unit{}}
    case Arg.any{} y:
      Some{Number.raw(y)}
    case Arg.number{} y:
      Some{y}
    case Arg.nat{} Number.nat{n}:
      Some{n}
    case Arg.u32{} Number.u32{u}:
      Some{u}
    case Arg.word{} Number.word{n, w}:
      Some{Bits{n, w}}
    case _ _:
      None{}

def Prim.run(+p: Prim, x: Number, y: Number) -> Maybe<&2, Number>:
  Maybe.bind(&2, Arg.Of(Prim.first(p)), Number, Number.as(Prim.first(p), x), a => Maybe.bind(&2, Arg.Of(Prim.second(p)), Number, Number.as(Prim.second(p), y), b => Prim.value(p, a, b)))

# whether the numbers a and b, which stand for x and y, are so
def Rel.nat(r: Rel, a: Nat, b: Nat) -> Maybe<&2, Bool>:
  match r:
    case Rel.eq{}:
      Some{Nat.is_eq(a, b)}
    case Rel.lt{}:
      Some{Nat.is_lt(a, b)}
    case Rel.bit{}:
      None{}

def Rel.u32(r: Rel, a: U32, b: U32) -> Maybe<&2, Bool>:
  match r:
    case Rel.eq{}:
      Some{U32.is_eq(a, b)}
    case Rel.lt{}:
      Some{U32.is_lt(a, b)}
    case Rel.bit{}:
      None{}

def Rel.word(same: Bool, r: Rel, a: Nat, b: Nat) -> Maybe<&2, Bool>:
  match same:
    case True{}:
      Rel.nat(r, a, b)
    case False{}:
      None{}

def Rel.run(r: Rel, x: Number, y: Number) -> Maybe<&2, Bool>:
  match r x y:
    case Rel.bit{} Number.word{1n+_, WCon{b, _}} _:
      Some{b}
    case r0 Number.nat{a} Number.nat{b}:
      Rel.nat(r0, a, b)
    case r0 Number.u32{a} Number.u32{b}:
      Rel.u32(r0, a, b)
    case r0 Number.word{+n, w} Number.word{+m, v}:
      Rel.word(Nat.is_eq(n, m), r0, Word.to_nat(n, w), Word.to_nat(m, v))
    case _ _ _:
      None{}

def Wd.nat.if(ok: Bool, n: Nat) -> Wd:
  match ok:
    case True{}:
      Wd.nat{n}
    case False{}:
      Wd.none{}

# the word of a number, or none when there is no such word
def Number.wd(x: Number) -> Wd:
  match x:
    case Number.nat{+n}:
      Wd.nat.if(Nat.fits(n), n)
    case Number.u32{U32{w}}:
      Wd.u32{w}
    case Number.word{n, w}:
      Wd.word{n, w}

# the word of a number that there may be. It is no Maybe.map: our solver refuses a premise that applies an argument
def Number.some(x: Maybe<&2, Number>) -> Maybe<&2, Wd>:
  match x:
    case Some{r}:
      Some{Number.wd(r)}
    case None{}:
      None{}

def Number.has(x: Maybe<&2, Number>, t: Num) -> Bool:
  match x:
    case Some{x0}:
      Num.is_eq(Num.of(x0), t)
    case None{}:
      False{}

# whether a relation or an operation looks at its second number
def Rel.is_two(r: Rel) -> Bool:
  match r:
    case Rel.bit{}:
      False{}
    case _:
      True{}

# the second number: x in place of one that nothing looks at
def Number.second(is_two: Bool, x: Number, y: Maybe<&2, Number>) -> Maybe<&2, Number>:
  match is_two:
    case True{}:
      y
    case False{}:
      Some{x}

def Rel.maybe(+r: Rel, x: Maybe<&2, Number>, y: Maybe<&2, Number>) -> Maybe<&2, Bool>:
  Maybe.bind(&2, Number, Bool, x, +a => Maybe.bind(&2, Number, Bool, Number.second(Rel.is_two(r), a, y), b => Rel.run(r, a, b)))

def Test.calc(o: Test, x: Wd, y: Wd) -> Maybe<&2, Bool>:
  match o x y:
    case Test.eq{} Wd.adr{a} Wd.adr{b}:
      Some{Nat.is_eq(a, b)}
    case Test.eq{} Wd.num{a} Wd.num{b}:
      Some{Nat.is_eq(a, b)}
    case Test.eq{} _ _:
      None{}
    case Test.lt{} Wd.adr{a} Wd.adr{b}:
      Some{Nat.is_lt(a, b)}
    case Test.lt{} Wd.num{a} Wd.num{b}:
      Some{Nat.is_lt(a, b)}
    case Test.lt{} _ _:
      None{}
    case Test.is_ctor{} Wd.arr{_, _, _, _} _:
      Some{True{}}
    case Test.is_ctor{} w _:
      Some{Maybe.is_some(&2, List<&2, Word(8n)>, Wd.label(w))}
    case Test.ctor{k} w _:
      Some{Label.is(Wd.label(w), k)}
    case Test.count{_, _} Wd.odd{_} _:
      Some{False{}}
    case Test.count{k, n} +w _:
      Test.count.if(Label.is(Wd.label(w), k), n, Wd.count(w))
    case Test.exact{_, _} Wd.odd{_} _:
      Some{False{}}
    case Test.exact{k, n} +w _:
      Some{Label.is(Wd.label(w), k) && Nat.is_eq(n, Wd.count(w))}
    case Test.is_pair{} Wd.ptr{Cell.pair{_}, _, _, _} _:
      Some{True{}}
    case Test.pair{q} Wd.ptr{Cell.pair{p}, _, _, _} _:
      Some{Quan.is_eq(p, q)}
    case Test.live{} Wd.ptr{Cell.pair{p}, _, _, _} _:
      Some{El.Quan.live(p)}
    case Test.fun{} Wd.ptr{Cell.fun{}, _, _, _} _:
      Some{True{}}
    case Test.fun{} Wd.fun{_} _:
      Some{True{}}
    case Test.exp{} Wd.ptr{Cell.exp{}, _, _, _} _:
      Some{True{}}
    case Test.exp{} Wd.exp{_} _:
      Some{True{}}
    case Test.is_lab{} Wd.lab{_} _:
      Some{True{}}
    case Test.lab{k} Wd.lab{j} _:
      Some{Sd.Name.is_eq(j, k)}
    case Test.same{} Wd.lab{j} Wd.lab{k}:
      Some{Sd.Name.is_eq(j, k)}
    case Test.same{} _ _:
      None{}
    case Test.rfl{} Wd.rfl{} _:
      Some{True{}}
    case Test.nil{} Wd.nil{} _:
      Some{True{}}
    case Test.con{} Wd.ptr{Cell.con{}, _, _, _} _:
      Some{True{}}
    case Test.none{} Wd.none{} _:
      Some{True{}}
    case Test.small{} Wd.nat{n} _:
      Some{Bool.not(Nat.is_top(n))}
    case Test.bits{} w Wd.word{n, _}:
      Some{Maybe.is_some(&2, Bool, Wd.bit(w)) && Nat.is_lt(n, 32n)}
    case Test.bits{} _ v:
      Sort.bits(Wd.sort(v))
    case Test.num{t} w _:
      Some{Number.has(Wd.number(w), t)}
    case Test.rel{r} w v:
      Rel.maybe(r, Wd.number(w), Wd.number(v))
    case Test.ptr{} Wd.ptr{_, _, _, _} _:
      Some{True{}}
    case Test.data{} w _:
      Some{Wd.is_data(w)}
    case Test.fwd{} Wd.fwd{_} _:
      Some{True{}}
    case Test.arr{} Wd.arr{_, _, _, _} _:
      Some{True{}}
    case Test.unique{} w _:
      Some{Wd.u(w)}
    case _ _ _:
      Some{False{}}

def Nat.half(n: Nat) -> Nat:
  match n:
    case 2n+m:
      1n+Nat.half(m)
    case _:
      0n

# 2^k
def Flat.size(k: Nat) -> Nat:
  match k:
    case 0n:
      1n
    case 1n+p:
      Nat.double(Flat.size(p))

# the exponent of the largest flat array
def Flat.depth() -> Nat:
  23n

# the number that says that there are 2^k elements from the element s on, when s is a multiple
# of 2^k: 2 * s + 2^k. Its last bit that is set is 2^k
def Flat.code(s: Nat, k: Nat) -> Nat:
  Nat.add(Flat.size(k), Nat.double(s))

# whether s is a multiple of 2^k
def Flat.is_at(k: Nat, +s: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Nat.is_eq(Nat.double(Nat.half(s)), s) && Flat.is_at(p, Nat.half(s))

# whether a word holds 2^k elements from the element s on
def Flat.fits(+s: Nat, +k: Nat) -> Bool:
  Nat.is_le(k, Flat.depth()) && Flat.is_at(k, s) && U32.is_lt(U32.from_nat(Flat.code(s, k)), 16777216) && Nat.fits(Flat.code(s, k))

def Flat.log.if(one: Bool, even: Bool, rest: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match one even:
    case True{} _:
      Some{0n}
    case False{} True{}:
      Maybe.map(&2, Nat, Nat, k => 1n+k, rest)
    case False{} False{}:
      None{}

# the exponent of n, when it is one of the first m powers of 2
def Flat.log(m: Nat, +n: Nat) -> Maybe<&2, Nat>:
  match m:
    case 0n:
      None{}
    case 1n+p:
      Flat.log.if(Nat.is_eq(n, 1n), Nat.is_eq(Nat.double(Nat.half(n)), n), Flat.log(p, Nat.half(n)))

# the array of n elements in the block at a
def Flat.whole(a: Nat, n: Nat) -> Maybe<&2, Wd>:
  Maybe.map(&2, Nat, Wd, k => Wd.arr{a, 0n, k, True{}}, Flat.log(1n+Flat.depth(), n))

def Sort.is_value(s: Sort) -> Bool:
  match s:
    case Sort.value{}:
      True{}
    case _:
      False{}

# whether w is the value of a term: then its bit 38 is the bit u
def Wd.is_value(w: Wd) -> Bool:
  Sort.is_value(Wd.sort(w))

# whether w has room for the bit u: a pointer or a flat array
def Wd.has_room(w: Wd) -> Bool:
  match w:
    case Wd.ptr{_, _, _, _}:
      True{}
    case Wd.arr{_, _, _, _}:
      True{}
    case _:
      False{}

def Op.fit(ok: Bool, w: Wd) -> Maybe<&2, Wd>:
  match ok:
    case True{}:
      Some{w}
    case False{}:
      None{}

def Op.build.of(k: List<&2, Word(8n)>, n: Nat) -> Maybe<&2, Wd>:
  match n:
    case 0n:
      Some{Wd.ctor{k}}
    case 1n+(+p):
      Op.fit(Nat.is_lt(p, 15n), Wd.ptr{Cell.ctor{k, 1n+p}, False{}, 0n, False{}})

# the word of the bit b and the word w
def Op.cons.of(b: Maybe<&2, Bool>, n: Nat, w: Word(n)) -> Maybe<&2, Wd>:
  match b:
    case Some{c}:
      Some{Wd.word{1n+n, WCon{c, w}}}
    case None{}:
      None{}

def Test.run.if(ok: Bool, r: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match ok:
    case True{}:
      r
    case False{}:
      None{}

def Test.run(+o: Test, +x: Wd, y: Wd) -> Maybe<&2, Bool>:
  Test.run.if(Test.is_ok(o, Wd.sort(x)), Test.calc(o, x, y))

# the word w, then the bit b
def Word.snoc(n: Nat, w: Word(n), b: Bool) -> Word(1n+n):
  match n w:
    case 0n WNil{}:
      WCon{b, WNil{}}
    case 1n+p WCon{c, t}:
      WCon{c, Word.snoc(p, t, b)}

def Op.snoc.of(b: Maybe<&2, Bool>, +n: Nat, w: Word(n)) -> Maybe<&2, Wd>:
  match b:
    case Some{c}:
      Some{Wd.word{1n+n, Word.snoc(n, w, c)}}
    case None{}:
      None{}

# the number of words of the cell of the kind t whose first word is x
def Hdr.size(x: Wd) -> Maybe<&2, Wd>:
  match x:
    case Wd.hdr{n, _}:
      Some{Wd.num{n}}
    case _:
      None{}

def Op.size.of(t: Cell, x: Wd) -> Maybe<&2, Wd>:
  match t:
    case Cell.ctor{_, n}:
      Some{Wd.num{n}}
    case Cell.pair{_}:
      Some{Wd.num{2n}}
    case Cell.con{}:
      Some{Wd.num{2n}}
    case _:
      Hdr.size(x)

# the U32 u, when ok
def Op.u32.of(ok: Bool, u: U32) -> Maybe<&2, Wd>:
  match ok u:
    case True{} U32{w}:
      Some{Wd.u32{w}}
    case False{} _:
      None{}

def Op.to_u32.if(ok: Bool, w: Word(32n)) -> Maybe<&2, Wd>:
  match ok:
    case True{}:
      Some{Wd.u32{w}}
    case False{}:
      None{}

# the byte i of the word at the address a
type Place is Data:
  Place{a: Nat, i: Nat}

# the byte x from the address a on
def Place.of(x: Nat, a: Nat) -> Place:
  match x:
    case 8n+p:
      Place.of(p, 1n+a)
    case i:
      Place{a, i}

def Place.adr(p: Place) -> Wd:
  match p:
    case Place{a, _}:
      Wd.adr{a}

# the words that n bytes take
def Byte.words(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 8n+p:
      1n+Byte.words(p)
    case _:
      1n

# w, when 64 bits can hold it: an address counts 8 bytes for each word
def Wd.fit(+w: Wd) -> Maybe<&2, Wd>:
  match w:
    case Wd.ptr{t, d, +a, u}:
      Op.fit(Nat.fits8(a), Wd.ptr{t, d, a, u})
    case Wd.nat{+n}:
      Op.fit(Nat.fits(n), Wd.nat{n})
    case Wd.word{+n, w0}:
      Op.fit(Nat.is_le(n, 32n), Wd.word{n, w0})
    case Wd.num{+n}:
      Op.fit(Nat.fits(n), Wd.num{n})
    case Wd.adr{+a}:
      Op.fit(Nat.fits(a), Wd.adr{a})
    case Wd.slot{+a, +n}:
      Op.fit(Nat.fits8(a) && Nat.fits(n), Wd.slot{a, n})
    case Wd.fwd{+a}:
      Op.fit(Nat.fits8(a), Wd.fwd{a})
    case Wd.arr{+a, +s, +k, u}:
      Op.fit(Nat.fits8(a) && Flat.fits(s, k), Wd.arr{a, s, k, u})
    case w0:
      Some{w0}

# the first operand of o, and the second one
def Op.first(o: Op) -> Arg:
  match o:
    case Op.prim{p}:
      Prim.first(p)
    case Op.q1{}:
      Arg.ptr{}
    case Op.data{}:
      Arg.ptr{}
    case Op.succ{}:
      Arg.nat{}
    case Op.to_u32{}:
      Arg.word{}
    case Op.build{}:
      Arg.lab{}
    case Op.odd{}:
      Arg.lab{}
    case Op.fwd{}:
      Arg.adr{}
    case Op.plus{}:
      Arg.adr{}
    case Op.minus{}:
      Arg.adr{}
    case Op.at{}:
      Arg.adr{}
    case Op.span{}:
      Arg.adr{}
    case Op.slot{}:
      Arg.adr{}
    case Op.arr{}:
      Arg.adr{}
    case Op.add{}:
      Arg.num{}
    case Op.mul{}:
      Arg.num{}
    case Op.sub{}:
      Arg.num{}
    case Op.half{}:
      Arg.num{}
    case Op.words{}:
      Arg.num{}
    case Op.u32_of_num{}:
      Arg.num{}
    case Op.left{}:
      Arg.arr{}
    case Op.right{}:
      Arg.arr{}
    case Op.from{}:
      Arg.arr{}
    case Op.count{}:
      Arg.arr{}
    case Op.num{}:
      Arg.u32{}
    case _:
      Arg.any{}

def Op.second(o: Op) -> Arg:
  match o:
    case Op.prim{p}:
      Prim.second(p)
    case Op.cons{}:
      Arg.word{}
    case Op.snoc{}:
      Arg.word{}
    case Op.move{}:
      Arg.adr{}
    case Op.span{}:
      Arg.adr{}
    case Op.size{}:
      Arg.ptr{}
    case Op.build{}:
      Arg.num{}
    case Op.plus{}:
      Arg.num{}
    case Op.minus{}:
      Arg.num{}
    case Op.at{}:
      Arg.num{}
    case Op.add{}:
      Arg.num{}
    case Op.mul{}:
      Arg.num{}
    case Op.sub{}:
      Arg.num{}
    case Op.slot{}:
      Arg.num{}
    case Op.arr{}:
      Arg.num{}
    case Op.keep{}:
      Arg.any{}
    case Op.own{}:
      Arg.any{}
    case _:
      Arg.none{}

# the name of the constructor w
def Wd.name(w: Wd) -> Maybe<&2, List<&2, Word(8n)>>:
  match w:
    case Wd.ptr{Cell.ctor{k, _}, _, _, _}:
      Some{k}
    case Wd.ctor{k}:
      Some{k}
    case _:
      None{}

# the address in w, and w with the address a
def Wd.at(w: Wd) -> Maybe<&2, Nat>:
  match w:
    case Wd.ptr{_, _, a, _}:
      Some{a}
    case Wd.fwd{a}:
      Some{a}
    case Wd.arr{a, _, _, _}:
      Some{a}
    case _:
      None{}

def Wd.move(w: Wd, a: Nat) -> Maybe<&2, Wd>:
  match w:
    case Wd.ptr{t, d, _, u}:
      Some{Wd.ptr{t, d, a, u}}
    case Wd.arr{_, s, k, u}:
      Some{Wd.arr{a, s, k, u}}
    case _:
      None{}

def Cell.q1(t: Cell, d: Bool, a: Nat) -> Maybe<&2, Wd>:
  match t:
    case Cell.pair{_}:
      Some{Wd.ptr{Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}}
    case _:
      None{}

# the half of the array r: the second one when up
def Arr.half(up: Bool, r: Arr) -> Maybe<&2, Wd>:
  match up r:
    case False{} Arr{a, s, 1n+k, _}:
      Some{Wd.arr{a, s, k, False{}}}
    case True{} Arr{a, s, 1n+(+k), _}:
      Some{Wd.arr{a, Nat.add(Flat.size(k), s), k, False{}}}
    case _ _:
      None{}

# whether o has a second operand
def Op.is_two(o: Op) -> Bool:
  Arg.is_word(Op.second(o))

# what o gives for its operands
def Op.value(o: Op, a: Arg.Of(Op.first(o)), b: Arg.Of(Op.second(o))) -> Maybe<&2, Wd>:
  match o a b:
    case Op.prim{p} a b:
      Number.some(Prim.value(p, a, b))
    case Op.q1{} Ptr{t, d, a, _} _:
      Cell.q1(t, d, a)
    case Op.data{} Ptr{t, _, a, u} _:
      Some{Wd.ptr{t, True{}, a, u}}
    case Op.succ{} n _:
      Some{Wd.nat{1n+n}}
    case Op.cons{} w Bits{n, x}:
      Op.cons.of(Wd.bit(w), n, x)
    case Op.snoc{} w Bits{n, x}:
      Op.snoc.of(Wd.bit(w), n, x)
    case Op.to_u32{} Bits{+n, w} _:
      Op.to_u32.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, w))
    case Op.label{} w _:
      Maybe.map(&2, List<&2, Word(8n)>, Wd, k => Wd.lab{k}, Wd.name(w))
    case Op.build{} k n:
      Op.build.of(k, n)
    case Op.odd{} k _:
      Some{Wd.odd{k}}
    case Op.move{} w a:
      Wd.move(w, a)
    case Op.adr{} w _:
      Maybe.map(&2, Nat, Wd, a => Wd.adr{a}, Wd.at(w))
    case Op.fwd{} a _:
      Some{Wd.fwd{a}}
    case Op.size{} w Ptr{t, _, _, _}:
      Op.size.of(t, w)
    case Op.plus{} a n:
      Some{Wd.adr{Nat.add(n, a)}}
    case Op.minus{} +a +n:
      Op.fit(Nat.is_le(n, a), Wd.adr{Nat.sub(a, n)})
    case Op.at{} a n:
      Some{Place.adr(Place.of(n, a))}
    case Op.span{} +a +b:
      Op.fit(Nat.is_le(b, a), Wd.num{Nat.sub(a, b)})
    case Op.add{} a n:
      Some{Wd.num{Nat.add(n, a)}}
    case Op.mul{} a n:
      Some{Wd.num{Nat.mul(n, a)}}
    case Op.sub{} +a +n:
      Op.fit(Nat.is_le(n, a), Wd.num{Nat.sub(a, n)})
    case Op.half{} a _:
      Some{Wd.num{Nat.half(a)}}
    case Op.words{} a _:
      Some{Wd.num{Byte.words(a)}}
    case Op.slot{} a n:
      Some{Wd.slot{a, n}}
    case Op.left{} r _:
      Arr.half(False{}, r)
    case Op.right{} r _:
      Arr.half(True{}, r)
    case Op.from{} Arr{_, s, _, _} _:
      Some{Wd.num{s}}
    case Op.count{} Arr{_, _, k, _} _:
      Some{Number.wd(Number.u32{U32.from_nat(Flat.size(k))})}
    case Op.arr{} a n:
      Flat.whole(a, n)
    case Op.num{} x _:
      Some{Wd.num{U32.to_nat(x)}}
    case Op.u32_of_num{} +n _:
      Op.u32.of(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), U32.from_nat(n))
    case Op.share{} +w _:
      Op.fit(Wd.is_value(w), Wd.with_u(w, False{}))
    case Op.keep{} +w +v:
      Op.fit(Wd.is_value(w) && Wd.is_value(v), Wd.with_u(w, Wd.u(w) && Wd.u(v)))
    case Op.own{} +w +v:
      Op.fit(Wd.has_room(w) && Wd.is_value(v), Wd.with_u(w, Wd.u(w) || Wd.u(v)))
    case Op.fresh{} +w _:
      Op.fit(Wd.has_room(w), Wd.with_u(w, True{}))

def Op.calc(+o: Op, x: Wd, y: Wd) -> Maybe<&2, Wd>:
  Maybe.bind(&2, Arg.Of(Op.first(o)), Wd, Wd.as(Op.first(o), x), a => Maybe.bind(&2, Arg.Of(Op.second(o)), Wd, Wd.as(Op.second(o), y), b => Op.value(o, a, b)))

def Op.run(+o: Op, x: Wd, y: Wd) -> Maybe<&2, Wd>:
  Maybe.bind(&2, Wd, Wd, Op.calc(o, x, y), w => Wd.fit(w))

# Memory
# ------

def Wds.get(ws: List<&2, Wd>, i: Nat) -> Maybe<&2, Wd>:
  match ws i:
    case Nil{} _:
      None{}
    case Con{w, _} 0n:
      Some{w}
    case Con{_, rest} 1n+p:
      Wds.get(rest, p)

def Wds.snoc(ws: List<&2, Wd>, w: Wd) -> List<&2, Wd>:
  match ws:
    case Nil{}:
      [w]
    case Con{x, rest}:
      Con{x, Wds.snoc(rest, w)}

def Wds.set(ws: List<&2, Wd>, i: Nat, w: Wd) -> List<&2, Wd>:
  match ws i:
    case Nil{} 0n:
      [w]
    case Nil{} 1n+p:
      Con{Wd.raw{Nil{}}, Wds.set(Nil{}, p, w)}
    case Con{_, rest} 0n:
      Con{w, rest}
    case Con{x, rest} 1n+p:
      Con{x, Wds.set(rest, p, w)}

# the word at an address: any word where nothing was written
def Mem.get(m: List<&2, Wd>, i: Nat) -> Wd:
  Maybe.default(&2, Wd, Wds.get(m, i), Wd.raw{Nil{}})

# m with the words ws from the address a on
def Mem.put(ws: List<&2, Wd>, m: List<&2, Wd>, +a: Nat) -> List<&2, Wd>:
  match ws:
    case Nil{}:
      m
    case Con{w, rest}:
      Mem.put(rest, Wds.set(m, a, w), 1n+a)

# the words of a page
def Page.words() -> Nat:
  8192n

# a is the address of a word of a memory of so many pages
def Mem.has(+a: Nat, pages: Nat) -> Bool:
  Nat.is_lt(a, Nat.mul(pages, Page.words()))

def Mem.load.if(ok: Bool, m: List<&2, Wd>, a: Nat) -> Maybe<&2, Wd>:
  match ok:
    case True{}:
      Some{Mem.get(m, a)}
    case False{}:
      None{}

def Mem.load(m: List<&2, Wd>, pages: Nat, w: Wd, i: Nat) -> Maybe<&2, Wd>:
  match w:
    case Wd.ptr{_, _, a, _}:
      +b = Nat.add(i, a)
      Mem.load.if(Mem.has(b, pages), m, b)
    case Wd.adr{a}:
      +b = Nat.add(i, a)
      Mem.load.if(Mem.has(b, pages), m, b)
    case _:
      None{}

# the byte i of the word w of a memory
def Raw.get(w: Maybe<&2, Wd>, i: Nat) -> Maybe<&2, Wd>:
  match w:
    case Some{Wd.raw{bs}}:
      Maybe.map(&2, Word(8n), Wd, b => Wd.word{8n, b}, List.get(&2, Word(8n), bs, i))
    case _:
      None{}

def Mem.byte(m: List<&2, Wd>, pages: Nat, p: Place) -> Maybe<&2, Wd>:
  match p:
    case Place{a, i}:
      Raw.get(Mem.load(m, pages, Wd.adr{a}, 0n), i)

def Raw.put.if(ok: Bool, bs: List<&2, Word(8n)>, b: Word(8n)) -> Maybe<&2, Wd>:
  match ok:
    case True{}:
      Some{Wd.raw{List.append(&2, Word(8n), bs, [b])}}
    case False{}:
      None{}

# the word w with the byte b in the place i, after the i bytes before it
def Raw.put(i: Nat, w: Wd, b: Word(8n)) -> Maybe<&2, Wd>:
  match i w:
    case 0n _:
      Some{Wd.raw{[b]}}
    case 1n+j Wd.raw{+bs}:
      Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+j), bs, b)
    case _ _:
      None{}

# Expressions
# -----------

def Exp.op.run(o: Op, x: Maybe<&2, Wd>, y: Maybe<&2, Wd>) -> Maybe<&2, Wd>:
  match x y:
    case Some{a} Some{b}:
      Op.run(o, a, b)
    case _ _:
      None{}

def Exp.test.run(o: Test, x: Maybe<&2, Wd>, y: Maybe<&2, Wd>) -> Maybe<&2, Bool>:
  match x y:
    case Some{a} Some{b}:
      Test.run(o, a, b)
    case _ _:
      None{}

def Exp.if.run(t: Maybe<&2, Bool>, a: Maybe<&2, Wd>, b: Maybe<&2, Wd>) -> Maybe<&2, Wd>:
  match t:
    case Some{True{}}:
      a
    case Some{False{}}:
      b
    case None{}:
      None{}

def Exp.load.run(m: List<&2, Wd>, pages: Nat, w: Maybe<&2, Wd>, i: Nat) -> Maybe<&2, Wd>:
  match w:
    case Some{x}:
      Mem.load(m, pages, x, i)
    case None{}:
      None{}

def Exp.field.if(ok: Bool, m: List<&2, Wd>, pages: Nat, w: Wd, i: Nat) -> Maybe<&2, Wd>:
  match ok w:
    case True{} Wd.ptr{t, d, a, u}:
      Mem.load(m, pages, Wd.ptr{t, d, a, u}, i)
    case True{} w0:
      Wd.part(w0, i)
    case False{} _:
      None{}

def Exp.field.run(m: List<&2, Wd>, pages: Nat, k: List<&2, Word(8n)>, w: Maybe<&2, Wd>, +i: Nat) -> Maybe<&2, Wd>:
  match w:
    case Some{+x}:
      Exp.field.if(Label.is(Wd.label(x), k) && Nat.is_lt(i, Wd.count(x)), m, pages, x, i)
    case None{}:
      None{}

def Exp.byte.run(m: List<&2, Wd>, pages: Nat, a: Maybe<&2, Wd>, x: Maybe<&2, Wd>) -> Maybe<&2, Wd>:
  match a x:
    case Some{Wd.adr{b}} Some{Wd.num{n}}:
      Mem.byte(m, pages, Place.of(n, b))
    case _ _:
      None{}

# the word of e, with the locals ls, the memory m of so many pages and the
# registers gs
def Exp.run(e: Exp, +ls: List<&2, Wd>, +m: List<&2, Wd>, +gs: List<&2, Wd>, +pages: Nat) -> Maybe<&2, Wd>:
  match e:
    case Exp.loc{i}:
      Wds.get(ls, i)
    case Exp.imm{w}:
      Some{w}
    case Exp.reg{i}:
      Wds.get(gs, i)
    case Exp.load{x, i}:
      Exp.load.run(m, pages, Exp.run(x, ls, m, gs, pages), i)
    case Exp.field{k, x, i}:
      Exp.field.run(m, pages, k, Exp.run(x, ls, m, gs, pages), i)
    case Exp.byte{x, y}:
      Exp.byte.run(m, pages, Exp.run(x, ls, m, gs, pages), Exp.run(y, ls, m, gs, pages))
    case Exp.op{o, x, y}:
      Exp.op.run(o, Exp.run(x, ls, m, gs, pages), Exp.run(y, ls, m, gs, pages))
    case Exp.if{o, x, y, a, b}:
      Exp.if.run(Exp.test.run(o, Exp.run(x, ls, m, gs, pages), Exp.run(y, ls, m, gs, pages)),
        Exp.run(a, ls, m, gs, pages), Exp.run(b, ls, m, gs, pages))

def Wds.cons(w: Maybe<&2, Wd>, ws: Maybe<&2, List<&2, Wd>>) -> Maybe<&2, List<&2, Wd>>:
  match w ws:
    case Some{x} Some{xs}:
      Some{Con{x, xs}}
    case _ _:
      None{}

# the words of the expressions es
def Exp.runs(es: List<&2, Exp>, +ls: List<&2, Wd>, +m: List<&2, Wd>, +gs: List<&2, Wd>, +pages: Nat) -> Maybe<&2, List<&2, Wd>>:
  match es:
    case Nil{}:
      Some{Nil{}}
    case Con{e, rest}:
      Wds.cons(Exp.run(e, ls, m, gs, pages), Exp.runs(rest, ls, m, gs, pages))

# States
# ------

# the state of a run: the words of the memory, the registers (the register 0
# is the address of the next cell), the memory's pages and the most that it may
# have, and the engine's next answers to grows
type State is Data:
  State{m: List<&2, Wd>, gs: List<&2, Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>}

def State.exp(s: State, e: Exp, ls: List<&2, Wd>) -> Maybe<&2, Wd>:
  match s:
    case State{m, gs, pages, _, _}:
      Exp.run(e, ls, m, gs, pages)

def State.exps(s: State, es: List<&2, Exp>, ls: List<&2, Wd>) -> Maybe<&2, List<&2, Wd>>:
  match s:
    case State{m, gs, pages, _, _}:
      Exp.runs(es, ls, m, gs, pages)

def State.test(+s: State, o: Test, x: Exp, y: Exp, +ls: List<&2, Wd>) -> Maybe<&2, Bool>:
  Exp.test.run(o, State.exp(s, x, ls), State.exp(s, y, ls))

# the word that is the memory of arrays
def Flat.at() -> Nat:
  1n

# a word and the state after it
type Made is Data:
  Made{w: Wd, s: State}
  Made.wrong{}

# the most words that the first word of a cell can count
def Cell.limit() -> Nat:
  262143n

# the bit of the word w that says that a value is Data says whether w is
def Wd.is_flagged(w: Wd) -> Bool:
  match w:
    case Wd.none{}:
      False{}
    case Wd.slot{_, _}:
      False{}
    case Wd.raw{_}:
      False{}
    case Wd.flat{_, _}:
      False{}
    case _:
      True{}

def Wd.all_flagged(ws: List<&2, Wd>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{w, rest}:
      Wd.is_flagged(w) && Wd.all_flagged(rest)

# whether the words ws, n of them, are those of a cell of the kind t. The code
# that makes the cell asks those bits whether it is Data (Cell.is_data)
def Cell.fits(t: Cell, +n: Nat, ws: List<&2, Wd>) -> Bool:
  match t ws:
    case Cell.ctor{_, m} ws0:
      Nat.is_eq(m, n) && Nat.is_lt(0n, n) && Nat.is_lt(n, 16n) && Wd.all_flagged(ws0)
    case Cell.pair{Bk.Quan.Q0{}} Con{_, rest}:
      Nat.is_eq(n, 2n) && Wd.all_flagged(rest)
    case Cell.pair{_} ws0:
      Nat.is_eq(n, 2n) && Wd.all_flagged(ws0)
    case Cell.con{} _:
      Nat.is_eq(n, 2n)
    case _ Con{Wd.hdr{m, _}, _}:
      Nat.is_eq(m, n) && Nat.is_lt(1n, n) && Nat.is_le(n, Cell.limit())
    case _ _:
      False{}

def State.cell.if(ok: Bool, +t: Cell, +ws: List<&2, Wd>, +h: Nat, m: List<&2, Wd>, gs: List<&2, Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>) -> Made:
  match ok:
    case True{}:
      Made{Wd.ptr{t, Cell.is_data(t, ws), h, True{}}, State{Mem.put(ws, m, h), Con{Wd.adr{Nat.add(List.length(&2, Wd, ws), h)}, gs}, pages, max, oks}}
    case False{}:
      Made.wrong{}

# a new cell of the words ws. No cell is at the address 0 or Flat.at
def State.cell(s: State, +t: Cell, +ws: List<&2, Wd>) -> Made:
  match s:
    case State{m, Con{Wd.adr{+h}, gs}, +pages, max, oks}:
      +n = List.length(&2, Wd, ws)
      State.cell.if(Nat.is_lt(Flat.at(), h) && Nat.is_le(Nat.add(n, h), Nat.mul(pages, Page.words())) && Cell.fits(t, n, ws), t, ws, h, m, gs, pages, max, oks)
    case _:
      Made.wrong{}

def State.store.if(ok: Bool, a: Nat, w: Wd, m: List<&2, Wd>, gs: List<&2, Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>) -> Maybe<&2, State>:
  match ok:
    case True{}:
      Some{State{Wds.set(m, a, w), gs, pages, max, oks}}
    case False{}:
      None{}

# s with the word w at the address a
def State.store(s: State, +a: Nat, w: Wd) -> Maybe<&2, State>:
  match s:
    case State{m, gs, +pages, max, oks}:
      State.store.if(Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Flat.at())), a, w, m, gs, pages, max, oks)

def State.get(s: State, a: Nat) -> Wd:
  match s:
    case State{m, _, _, _, _}:
      Mem.get(m, a)

def State.put.of(w: Maybe<&2, Wd>, s: State, a: Nat) -> Maybe<&2, State>:
  match w:
    case Some{x}:
      State.store(s, a, x)
    case None{}:
      None{}

# s with the byte b in the place i of the word at the address a
def State.put(+s: State, p: Place, b: Word(8n)) -> Maybe<&2, State>:
  match p:
    case Place{+a, i}:
      State.put.of(Raw.put(i, State.get(s, a), b), s, a)

def State.set(s: State, i: Nat, w: Wd) -> State:
  match s:
    case State{m, gs, pages, max, oks}:
      State{m, Wds.set(gs, i, w), pages, max, oks}

def State.grow.ok(ok: Bool, n: Nat, m: List<&2, Wd>, gs: List<&2, Wd>, +pages: Nat, max: Nat, oks: List<&2, Bool>) -> Made:
  match ok:
    case True{}:
      Made{Wd.num{pages}, State{m, gs, Nat.add(n, pages), max, oks}}
    case False{}:
      Made{Wd.none{}, State{m, gs, pages, max, oks}}

def State.grow.if(in: Bool, n: Nat, m: List<&2, Wd>, gs: List<&2, Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>) -> Made:
  match in oks:
    case True{} Con{ok, rest}:
      State.grow.ok(ok, n, m, gs, pages, max, rest)
    case True{} Nil{}:
      State.grow.ok(True{}, n, m, gs, pages, max, Nil{})
    case False{} oks0:
      Made{Wd.none{}, State{m, gs, pages, max, oks0}}

# the memory of n pages more: the engine grants it within the limit
def State.grow(s: State, +n: Nat) -> Made:
  match s:
    case State{m, gs, +pages, +max, oks}:
      State.grow.if(Nat.is_le(Nat.add(n, pages), max), n, m, gs, pages, max, oks)

# The memory of arrays
# --------------------

# its words are 0 at first
def Flat.word() -> Wd:
  Wd.num{0n}

# its words and its pages. It starts with one page
def Flat.ws(w: Wd) -> List<&2, Wd>:
  match w:
    case Wd.flat{ws, _}:
      ws
    case _:
      Nil{}

def Flat.pages(w: Wd) -> Nat:
  match w:
    case Wd.flat{_, pages}:
      pages
    case _:
      1n

def Flat.sets(ws: List<&2, Wd>, i: Nat, w: Wd) -> List<&2, Wd>:
  match ws i:
    case Nil{} 0n:
      [w]
    case Nil{} 1n+p:
      Con{Flat.word(), Flat.sets(Nil{}, p, w)}
    case Con{_, rest} 0n:
      Con{w, rest}
    case Con{x, rest} 1n+p:
      Con{x, Flat.sets(rest, p, w)}

def Flat.get.if(ok: Bool, m: Wd, a: Nat) -> Maybe<&2, Wd>:
  match ok:
    case True{}:
      Some{Maybe.default(&2, Wd, Wds.get(Flat.ws(m), a), Flat.word())}
    case False{}:
      None{}

def Flat.get(+m: Wd, a: Maybe<&2, Wd>) -> Maybe<&2, Wd>:
  match a:
    case Some{Wd.adr{+b}}:
      Flat.get.if(Mem.has(b, Flat.pages(m)), m, b)
    case _:
      None{}

def Flat.set.if(ok: Bool, +m: Wd, a: Nat, w: Wd) -> Maybe<&2, Wd>:
  match ok:
    case True{}:
      Some{Wd.flat{Flat.sets(Flat.ws(m), a, w), Flat.pages(m)}}
    case False{}:
      None{}

def Flat.set(+m: Wd, a: Maybe<&2, Wd>, w: Wd) -> Maybe<&2, Wd>:
  match a:
    case Some{Wd.adr{+b}}:
      Flat.set.if(Mem.has(b, Flat.pages(m)), m, b, w)
    case _:
      None{}

def State.flat(s: State) -> Wd:
  match s:
    case State{m, _, _, _, _}:
      Mem.get(m, Flat.at())

def State.flat.of(w: Maybe<&2, Wd>, s: State) -> Maybe<&2, State>:
  match w s:
    case Some{x} State{m, gs, pages, max, oks}:
      Some{State{Wds.set(m, Flat.at(), x), gs, pages, max, oks}}
    case None{} _:
      None{}

def State.flat.grow.ok(ok: Bool, n: Nat, +f: Wd, m: List<&2, Wd>, gs: List<&2, Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>) -> Made:
  match ok:
    case True{}:
      +p = Flat.pages(f)
      Made{Wd.num{p}, State{Wds.set(m, Flat.at(), Wd.flat{Flat.ws(f), Nat.add(n, p)}), gs, pages, max, oks}}
    case False{}:
      Made{Wd.none{}, State{m, gs, pages, max, oks}}

def State.flat.grow.if(in: Bool, n: Nat, f: Wd, m: List<&2, Wd>, gs: List<&2, Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>) -> Made:
  match in oks:
    case True{} Con{ok, rest}:
      State.flat.grow.ok(ok, n, f, m, gs, pages, max, rest)
    case True{} Nil{}:
      State.flat.grow.ok(True{}, n, f, m, gs, pages, max, Nil{})
    case False{} oks0:
      Made{Wd.none{}, State{m, gs, pages, max, oks0}}

def State.flat.grow(s: State, +n: Nat) -> Made:
  match s:
    case State{+m, gs, pages, +max, oks}:
      +f = Mem.get(m, Flat.at())
      State.flat.grow.if(Nat.is_le(Nat.add(n, Flat.pages(f)), max), n, f, m, gs, pages, max, oks)

# Runs
# ----

type Res is Data:
  # the function's word
  Res.ret{w: Wd, s: State}
  # the run ends with no result
  Res.trap{}
  # no code of the compiler does this
  Res.wrong{}
  # it takes more steps
  Res.more{}

def Res.word(w: Maybe<&2, Wd>, f: Wd -> Res) -> Res:
  match w:
    case Some{x}:
      f(x)
    case None{}:
      Res.wrong{}

def Res.words(ws: Maybe<&2, List<&2, Wd>>, f: List<&2, Wd> -> Res) -> Res:
  match ws:
    case Some{xs}:
      f(xs)
    case None{}:
      Res.wrong{}

def Res.if(b: Maybe<&2, Bool>, f: Unit -> Res, g: Unit -> Res) -> Res:
  match b:
    case Some{True{}}:
      f(Unit{})
    case Some{False{}}:
      g(Unit{})
    case None{}:
      Res.wrong{}

def Res.made(r: Made, f: Wd -> State -> Res) -> Res:
  match r:
    case Made{w, s}:
      f(w, s)
    case Made.wrong{}:
      Res.wrong{}

def Res.state(s: Maybe<&2, State>, f: State -> Res) -> Res:
  match s:
    case Some{t}:
      f(t)
    case None{}:
      Res.wrong{}

# go on with the word that a function gave
def Res.then(r: Res, f: Wd -> State -> Res) -> Res:
  match r:
    case Res.ret{w, s}:
      f(w, s)
    case r0:
      r0

def Side.is_eq(s: Side, t: Side) -> Bool:
  match s t:
    case Side.call{} Side.call{}:
      True{}
    case Side.value{} Side.value{}:
      True{}
    case Side.tree{} Side.tree{}:
      True{}
    case _ _:
      False{}

# the functions of a program
def Fn.is_eq(f: Fn, g: Fn) -> Bool:
  match f g:
    case Fn.def{s, k, i} Fn.def{t, h, j}:
      Side.is_eq(s, t) && Sd.Name.is_eq(k, h) && Nat.is_eq(i, j)
    case Fn.rt{i} Fn.rt{j}:
      Nat.is_eq(i, j)
    case _ _:
      False{}

def Fun.find.if(hit: Bool, d: Fun, rest: Unit -> Maybe<&2, Fun>) -> Maybe<&2, Fun>:
  match hit:
    case True{}:
      Some{d}
    case False{}:
      rest(Unit{})

def Fun.is_at(d: Fun, f: Fn) -> Bool:
  match d:
    case Fun{g, _, _}:
      Fn.is_eq(g, f)

def Fun.find(fs: List<&2, Fun>, +f: Fn) -> Maybe<&2, Fun>:
  match fs:
    case Nil{}:
      None{}
    case Con{+d, rest}:
      Fun.find.if(Fun.is_at(d, f), d, u => Fun.find(rest, f))

def Fun.code.if(ok: Bool, c: Ins) -> Maybe<&2, Ins>:
  match ok:
    case True{}:
      Some{c}
    case False{}:
      None{}

# the code of the function f, when it takes n words
def Fun.code(d: Maybe<&2, Fun>, n: Nat) -> Maybe<&2, Ins>:
  match d:
    case Some{Fun{_, m, c}}:
      Fun.code.if(Nat.is_eq(m, n), c)
    case None{}:
      None{}

def Res.code(c: Maybe<&2, Ins>, f: Ins -> Res) -> Res:
  match c:
    case Some{x}:
      f(x)
    case None{}:
      Res.wrong{}

# the function that a word names
def Wd.fn(w: Wd) -> Maybe<&2, Fn>:
  match w:
    case Wd.hdr{_, f}:
      Some{f}
    case Wd.fun{f}:
      Some{f}
    case Wd.exp{f}:
      Some{f}
    case _:
      None{}

def Fun.named(fs: List<&2, Fun>, f: Maybe<&2, Fn>) -> Maybe<&2, Fun>:
  match f:
    case Some{g}:
      Fun.find(fs, g)
    case None{}:
      None{}

def Res.goto.if(ok: Bool, c: Ins, f: Ins -> Res) -> Res:
  match ok:
    case True{}:
      f(c)
    case False{}:
      Res.trap{}

# go on with the code of the function d, which gets n words: a trap when it
# takes another number of them
def Res.goto(d: Maybe<&2, Fun>, n: Nat, f: Ins -> Res) -> Res:
  match d:
    case Some{Fun{_, m, c}}:
      Res.goto.if(Nat.is_eq(m, n), c, f)
    case None{}:
      Res.wrong{}

def Res.byte(w: Maybe<&2, Wd>, f: Word(8n) -> Res) -> Res:
  match w:
    case Some{Wd.word{8n, b}}:
      f(b)
    case _:
      Res.wrong{}

def Wd.place(a: Maybe<&2, Wd>, x: Maybe<&2, Wd>) -> Maybe<&2, Place>:
  match a x:
    case Some{Wd.adr{b}} Some{Wd.num{n}}:
      Some{Place.of(n, b)}
    case _ _:
      None{}

def Res.place(p: Maybe<&2, Place>, f: Place -> Res) -> Res:
  match p:
    case Some{x}:
      f(x)
    case None{}:
      Res.wrong{}

def Res.num(w: Maybe<&2, Wd>, f: Nat -> Res) -> Res:
  match w:
    case Some{Wd.num{n}}:
      f(n)
    case _:
      Res.wrong{}

def Wd.plus(w: Maybe<&2, Wd>, i: Nat) -> Maybe<&2, Nat>:
  match w:
    case Some{Wd.adr{a}}:
      Some{Nat.add(i, a)}
    case Some{Wd.ptr{_, _, a, _}}:
      Some{Nat.add(i, a)}
    case _:
      None{}

def Res.adr(a: Maybe<&2, Nat>, f: Nat -> Res) -> Res:
  match a:
    case Some{x}:
      f(x)
    case None{}:
      Res.wrong{}

def Res.need.if(none: Maybe<&2, Bool>, w: Wd, s: State, f: Wd -> State -> Res) -> Res:
  match none:
    case Some{True{}}:
      Res.ret{Status.none(), s}
    case Some{False{}}:
      f(w, s)
    case None{}:
      Res.wrong{}

# the same, but the word none ends the run
def Res.need(r: Res, f: Wd -> State -> Res) -> Res:
  match r:
    case Res.ret{+w, s}:
      Res.need.if(Test.run(Test.none{}, w, w), w, s, f)
    case r0:
      r0

def Res.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Wd>, f: Wd -> Res, g: Unit -> Res) -> Res:
  match b:
    case Some{True{}}:
      Res.word(w, f)
    case Some{False{}}:
      g(Unit{})
    case None{}:
      Res.wrong{}

# what the code c gives, with the locals ls, in a program fs. n bounds how
# deep its calls go, where a function that goes on with another one is deeper
def Ins.run(n: Nat, c: Ins, +ls: List<&2, Wd>, +s: State, +fs: List<&2, Fun>) -> Res:
  match n c:
    case +n0 Ins.let{e, d}:
      Res.word(State.exp(s, e, ls), w => Ins.run(n0, d, Wds.snoc(ls, w), s, fs))
    case +n0 Ins.if{o, x, y, h, m}:
      Res.if(State.test(s, o, x, y, ls), u => Ins.run(n0, h, ls, s, fs), u => Ins.run(n0, m, ls, s, fs))
    case +n0 Ins.cell{t, es, d}:
      Res.words(State.exps(s, es, ls), ws => Res.made(State.cell(s, t, ws), w => s2 => Ins.run(n0, d, Wds.snoc(ls, w), s2, fs)))
    case +n0 Ins.store{a, i, e, d}:
      Res.adr(Wd.plus(State.exp(s, a, ls), i), b => Res.word(State.exp(s, e, ls), w =>
        Res.state(State.store(s, b, w), s2 => Ins.run(n0, d, ls, s2, fs))))
    case +n0 Ins.set{i, e, d}:
      Res.word(State.exp(s, e, ls), w => Ins.run(n0, d, ls, State.set(s, i, w), fs))
    case +n0 Ins.put{a, x, e, d}:
      Res.place(Wd.place(State.exp(s, a, ls), State.exp(s, x, ls)), p => Res.byte(State.exp(s, e, ls), b =>
        Res.state(State.put(s, p, b), s2 => Ins.run(n0, d, ls, s2, fs))))
    case +n0 Ins.grow{e, d}:
      Res.num(State.exp(s, e, ls), k => Res.made(State.grow(s, k), w => s2 => Ins.run(n0, d, Wds.snoc(ls, w), s2, fs)))
    case +n0 Ins.flat_get{e, d}:
      Res.word(Flat.get(State.flat(s), State.exp(s, e, ls)), w => Ins.run(n0, d, Wds.snoc(ls, w), s, fs))
    case +n0 Ins.flat_set{a, e, d}:
      Res.word(State.exp(s, e, ls), w => Res.state(State.flat.of(Flat.set(State.flat(s), State.exp(s, a, ls), w), s), s2 => Ins.run(n0, d, ls, s2, fs)))
    case +n0 Ins.flat_grow{e, d}:
      Res.num(State.exp(s, e, ls), k => Res.made(State.flat.grow(s, k), w => s2 => Ins.run(n0, d, Wds.snoc(ls, w), s2, fs)))
    case 0n Ins.call{_, _, _}:
      Res.more{}
    case 1n+(+p) Ins.call{f, es, +d}:
      Res.words(State.exps(s, es, ls), +ws => Res.code(Fun.code(Fun.find(fs, Fn.rt{f}), List.length(&2, Wd, ws)), b =>
        Res.then(Ins.run(p, b, ws, s, fs), w => s2 => Ins.run(1n+p, d, Wds.snoc(ls, w), s2, fs))))
    case 0n Ins.fix{o, x, y, a, _, _, d}:
      Res.fix(State.test(s, o, x, y, ls), State.exp(s, a, ls), w => Ins.run(0n, d, Wds.snoc(ls, w), s, fs), u => Res.more{})
    case 1n+(+p) Ins.fix{o, x, y, a, f, es, +d}:
      Res.fix(State.test(s, o, x, y, ls), State.exp(s, a, ls), w => Ins.run(1n+p, d, Wds.snoc(ls, w), s, fs), u =>
        Res.words(State.exps(s, es, ls), +ws => Res.code(Fun.code(Fun.find(fs, Fn.rt{f}), List.length(&2, Wd, ws)), b =>
          Res.need(Ins.run(p, b, ws, s, fs), w => s2 => Ins.run(1n+p, d, Wds.snoc(ls, w), s2, fs)))))
    case 0n Ins.jump{_, _}:
      Res.more{}
    case 1n+p Ins.jump{f, es}:
      Res.words(State.exps(s, es, ls), +ws => Res.code(Fun.code(Fun.find(fs, f), List.length(&2, Wd, ws)), b => Ins.run(p, b, ws, s, fs)))
    case 0n Ins.goto{_, _}:
      Res.more{}
    case 1n+p Ins.goto{i, es}:
      Res.words(State.exps(s, es, ls), +ws => Res.word(State.exp(s, i, ls), x =>
        Res.goto(Fun.named(fs, Wd.fn(x)), List.length(&2, Wd, ws), b => Ins.run(p, b, ws, s, fs))))
    case _ Ins.ret{e}:
      Res.word(State.exp(s, e, ls), w => Res.ret{w, s})
    case _ Ins.trap{}:
      Res.trap{}

# Programs
# --------

# the functions that come from h, in the order of their numbers
type Part is Data:
  Part{h: Home, fs: List<&2, Fun>}

type Program is Data:
  Program{
    # the first part is the runtime
    ps: List<&2, Part>,
    # the functions of the runtime that the host calls, by their numbers
    alloc: Nat, run: Nat,
    # the registers and the pages that it starts with
    gs: List<&2, Wd>, pages: Nat}

def Parts.funs(ps: List<&2, Part>) -> List<&2, Fun>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Part{_, fs}, rest}:
      List.append(&2, Fun, fs, Parts.funs(rest))

# Turns
# -----
#
# How the host uses a program. In a turn it calls alloc with the number of bytes of
# its input, puts them at the address that alloc gives, and calls run with this
# address and this number. Run gives the status. After a result or a request, the
# word 0 says where its bytes are. The answer to a request is the next turn's input.

type Turn is Data:
  # a result
  Turn.halt{out: List<&2, Word(8n)>}
  # a request, and the state that the next turn starts from
  Turn.ask{req: List<&2, Word(8n)>, s: State}
  Turn.memory{}
  Turn.none{}
  Turn.trap{}
  # no program of the compiler does this
  Turn.wrong{}
  # it takes more steps
  Turn.more{}

# the words that the bytes bs are in
def Bytes.words(bs: List<&2, Word(8n)>) -> List<&2, Wd>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, rest}}}}}}}}:
      Con{Wd.raw{[a, b, c, d, e, f, g, h]}, Bytes.words(rest)}
    case bs0:
      [Wd.raw{bs0}]

# a memory of so many pages has n bytes from the address a on
def Mem.has_bytes(+a: Nat, n: Nat, pages: Nat) -> Bool:
  Nat.fits8(a) && Nat.is_le(Nat.add(Byte.words(n), a), Nat.mul(pages, Page.words()))

def Bytes.con(w: Maybe<&2, Wd>, bs: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match w bs:
    case Some{Wd.word{8n, b}} Some{rest}:
      Some{Con{b, rest}}
    case _ _:
      None{}

# n bytes, from the byte x after the address a on
def Mem.bytes(n: Nat, +x: Nat, +a: Nat, +m: List<&2, Wd>, +pages: Nat) -> Maybe<&2, List<&2, Word(8n)>>:
  match n:
    case 0n:
      Some{Nil{}}
    case 1n+p:
      Bytes.con(Mem.byte(m, pages, Place.of(x, a)), Mem.bytes(p, 1n+x, a, m, pages))

def State.write.if(ok: Bool, s: State) -> Maybe<&2, State>:
  match ok:
    case True{}:
      Some{s}
    case False{}:
      None{}

# s with the bytes bs from the address a on, which is after Flat.at
def State.write(s: State, +a: Nat, +bs: List<&2, Word(8n)>) -> Maybe<&2, State>:
  match s:
    case State{m, gs, +pages, max, oks}:
      State.write.if(Nat.is_lt(Flat.at(), a) && Mem.has_bytes(a, List.length(&2, Word(8n), bs), pages), State{Mem.put(Bytes.words(bs), m, a), gs, pages, max, oks})

def State.read.if(ok: Bool, bs: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ok:
    case True{}:
      bs
    case False{}:
      None{}

def Mem.read(m: List<&2, Wd>, +pages: Nat, w: Wd) -> Maybe<&2, List<&2, Word(8n)>>:
  match w:
    case Wd.slot{+a, +n}:
      State.read.if(Mem.has_bytes(a, n, pages), Mem.bytes(n, 0n, a, m, pages))
    case _:
      None{}

# the bytes that the word 0 of the memory names
def State.read(s: State) -> Maybe<&2, List<&2, Word(8n)>>:
  match s:
    case State{+m, _, pages, _, _}:
      Mem.read(m, pages, Mem.get(m, 0n))

def Turn.read(bs: Maybe<&2, List<&2, Word(8n)>>, f: List<&2, Word(8n)> -> Turn) -> Turn:
  match bs:
    case Some{bs0}:
      f(bs0)
    case None{}:
      Turn.wrong{}

# the end of a turn with the status w
def Turn.status(w: Wd, +s: State) -> Turn:
  match w:
    case Wd.num{0n}:
      Turn.read(State.read(s), bs => Turn.halt{bs})
    case Wd.num{1n}:
      Turn.memory{}
    case Wd.num{2n}:
      Turn.none{}
    case Wd.num{3n}:
      Turn.read(State.read(s), bs => Turn.ask{bs, s})
    case _:
      Turn.wrong{}

def Turn.then(r: Res, f: Wd -> State -> Turn) -> Turn:
  match r:
    case Res.ret{w, s}:
      f(w, s)
    case Res.trap{}:
      Turn.trap{}
    case Res.wrong{}:
      Turn.wrong{}
    case Res.more{}:
      Turn.more{}

# go on with what the function u of the runtime gives for the words ws
def Turn.call(n: Nat, u: Nat, +ws: List<&2, Wd>, s: State, +fs: List<&2, Fun>, f: Wd -> State -> Turn) -> Turn:
  Turn.then(Res.code(Fun.code(Fun.find(fs, Fn.rt{u}), List.length(&2, Wd, ws)), c => Ins.run(n, c, ws, s, fs)), f)

def Turn.state(s: Maybe<&2, State>, f: State -> Turn) -> Turn:
  match s:
    case Some{t}:
      f(t)
    case None{}:
      Turn.wrong{}

# go on with the address w that alloc gave
def Turn.alloced(w: Wd, f: Nat -> Turn) -> Turn:
  match w:
    case Wd.none{}:
      Turn.memory{}
    case Wd.adr{a}:
      f(a)
    case _:
      Turn.wrong{}

def Turn.sized(ok: Bool, f: Unit -> Turn) -> Turn:
  match ok:
    case True{}:
      f(Unit{})
    case False{}:
      Turn.memory{}

# the turn of p with the input i. n: as in Ins.run, for each of the two calls
def Program.turn(+n: Nat, p: Program, +i: List<&2, Word(8n)>, s: State) -> Turn:
  match p:
    case Program{+ps, alloc, +run, _, _}:
      +fs = Parts.funs(ps)
      +k = List.length(&2, Word(8n), i)
      Turn.sized(Nat.fits(k), u => Turn.call(n, alloc, [Wd.num{k}], s, fs, w => t => Turn.alloced(w, +a =>
        Turn.state(State.write(t, a, i), t2 => Turn.call(n, run, [Wd.adr{a}, Wd.num{k}], t2, fs, st => t3 => Turn.status(st, t3))))))

# Ends
# ----

# how a run of a program ends
type End is Data:
  # the result out, after the requests reqs
  End.halt{reqs: List<&2, List<&2, Word(8n)>>, out: List<&2, Word(8n)>}
  # the requests reqs, the last one with no answer
  End.yield{reqs: List<&2, List<&2, Word(8n)>>}
  End.memory{}
  End.none{}
  End.trap{}
  End.wrong{}
  End.more{}

def End.after(req: List<&2, Word(8n)>, e: End) -> End:
  match e:
    case End.halt{reqs, out}:
      End.halt{Con{req, reqs}, out}
    case End.yield{reqs}:
      End.yield{Con{req, reqs}}
    case e0:
      e0

# how a run ends whose turn ended with t. rs: the answers that the host still has
def Program.turns(rs: List<&2, List<&2, Word(8n)>>, t: Turn, +n: Nat, +p: Program) -> End:
  match rs t:
    case _ Turn.halt{out}:
      End.halt{Nil{}, out}
    case Nil{} Turn.ask{req, _}:
      End.yield{[req]}
    case Con{r, rest} Turn.ask{req, s}:
      End.after(req, Program.turns(rest, Program.turn(n, p, r, s), n, p))
    case _ Turn.memory{}:
      End.memory{}
    case _ Turn.none{}:
      End.none{}
    case _ Turn.trap{}:
      End.trap{}
    case _ Turn.wrong{}:
      End.wrong{}
    case _ Turn.more{}:
      End.more{}

def Program.run.if(ok: Bool, f: Unit -> End) -> End:
  match ok:
    case True{}:
      f(Unit{})
    case False{}:
      End.memory{}

# the run of p with the input i and the answers rs to its requests, on an engine that
# gives a memory at most max pages and has the answers oks to grows
def Program.run(+n: Nat, +p: Program, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, +max: Nat, oks: List<&2, Bool>) -> End:
  match p:
    case Program{ps, alloc, run, gs, +pages}:
      Program.run.if(Nat.is_le(pages, max), u => Program.turns(rs, Program.turn(n, p, i, State{Nil{}, gs, pages, max, oks}), n, p))

# Valid programs
# --------------
#
# What a program needs besides, so that its module does what its run says. It
# concerns code that never runs too: an engine looks at a module before it runs it.

# a code may have the constant w
def Wd.is_const(w: Wd) -> Bool:
  match w:
    case Wd.ptr{Cell.ctor{_, +n}, _, a, _}:
      Nat.is_lt(0n, n) && Nat.is_lt(n, 16n) && Nat.fits8(a)
    case Wd.hdr{n, _}:
      Nat.is_le(n, Cell.limit())
    case Wd.slot{_, _}:
      False{}
    case Wd.raw{_}:
      False{}
    case Wd.arr{_, _, _, _}:
      False{}
    case Wd.flat{_, _}:
      False{}
    case w0:
      Maybe.is_some(&2, Wd, Wd.fit(w0))

def Num.is_valid(t: Num) -> Bool:
  match t:
    case Num.word{n}:
      Nat.is_le(n, 32n)
    case _:
      True{}

def Test.is_valid(o: Test) -> Bool:
  match o:
    case Test.num{t}:
      Num.is_valid(t)
    case _:
      True{}

def Op.is_valid(o: Op) -> Bool:
  match o:
    case Op.prim{Prim.u32_fit{n}}:
      Nat.is_le(n, 32n)
    case Op.prim{Prim.word_u32{n}}:
      Nat.is_le(n, 32n)
    case Op.prim{Prim.word_nat{n}}:
      Nat.is_le(n, 32n)
    case Op.prim{Prim.word_tail{n}}:
      Nat.is_le(n, 32n)
    case _:
      True{}

# e, in a code that has bound n locals
def Exp.is_valid(e: Exp, +n: Nat) -> Bool:
  match e:
    case Exp.loc{i}:
      Nat.is_lt(i, n)
    case Exp.imm{w}:
      Wd.is_const(w)
    case Exp.reg{i}:
      Nat.is_lt(i, 8n)
    case Exp.load{x, _}:
      Exp.is_valid(x, n)
    case Exp.field{_, x, _}:
      Exp.is_valid(x, n)
    case Exp.byte{x, y}:
      Exp.is_valid(x, n) && Exp.is_valid(y, n)
    case Exp.op{o, x, y}:
      Op.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n)
    case Exp.if{o, x, y, a, b}:
      Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n) && Exp.is_valid(a, n) && Exp.is_valid(b, n)

def Exp.all_valid(es: List<&2, Exp>, +n: Nat) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Exp.is_valid(e, n) && Exp.all_valid(rest, n)

# the function f is in fs, and takes n words
def Fun.is_in(fs: List<&2, Fun>, f: Fn, n: Nat) -> Bool:
  Maybe.is_some(&2, Ins, Fun.code(Fun.find(fs, f), n))

# a function of fs takes n words or more
def Fun.any_takes(fs: List<&2, Fun>, +n: Nat) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Fun{_, m, _}, rest}:
      Bool.or(Nat.is_le(n, m), Fun.any_takes(rest, n))

# how many calls a function may be in, one in the other. The stack holds
# Program.frames() frames, also those of the export and of the function that it calls
def Call.limit() -> Nat:
  Nat.sub(Pg.Program.frames(), 2n)

# a bound of this for the function f. ds has those of the runtime, by their numbers;
# any other function gets the largest one
def Fn.depth(f: Fn, ds: List<&2, Nat>) -> Nat:
  match f:
    case Fn.rt{u}:
      Nat.min(Maybe.default(&2, Nat, List.get(&2, Nat, ds, u), Call.limit()), Call.limit())
    case _:
      Call.limit()

# the call of the function u of the runtime with n words, in a function of the bound d
def Call.is_valid(+u: Nat, n: Nat, fs: List<&2, Fun>, ds: List<&2, Nat>, d: Nat) -> Bool:
  Fun.is_in(fs, Fn.rt{u}, n) && Nat.is_lt(Fn.depth(Fn.rt{u}, ds), d)

# c, which has bound n locals, in a function of the bound d of the program fs. A
# word can name any function, so only a function of the largest bound may go on with
# one that a word names
def Ins.is_valid(c: Ins, +n: Nat, +fs: List<&2, Fun>, +ds: List<&2, Nat>, +d: Nat) -> Bool:
  match c:
    case Ins.let{e, c2}:
      Exp.is_valid(e, n) && Ins.is_valid(c2, 1n+n, fs, ds, d)
    case Ins.if{o, x, y, h, m}:
      Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n) && Ins.is_valid(h, n, fs, ds, d) && Ins.is_valid(m, n, fs, ds, d)
    case Ins.cell{_, es, c2}:
      Exp.all_valid(es, n) && Ins.is_valid(c2, 1n+n, fs, ds, d)
    case Ins.call{u, +es, c2}:
      Exp.all_valid(es, n) && Call.is_valid(u, List.length(&2, Exp, es), fs, ds, d) && Ins.is_valid(c2, 1n+n, fs, ds, d)
    case Ins.fix{o, x, y, a, u, +es, c2}:
      Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n) && Exp.is_valid(a, n) &&
        Exp.all_valid(es, n) && Call.is_valid(u, List.length(&2, Exp, es), fs, ds, d) && Ins.is_valid(c2, 1n+n, fs, ds, d)
    case Ins.store{a, _, e, c2}:
      Exp.is_valid(a, n) && Exp.is_valid(e, n) && Ins.is_valid(c2, n, fs, ds, d)
    case Ins.set{i, e, c2}:
      Nat.is_lt(i, 8n) && Exp.is_valid(e, n) && Ins.is_valid(c2, n, fs, ds, d)
    case Ins.put{a, x, e, c2}:
      Exp.is_valid(a, n) && Exp.is_valid(x, n) && Exp.is_valid(e, n) && Ins.is_valid(c2, n, fs, ds, d)
    case Ins.grow{e, c2}:
      Exp.is_valid(e, n) && Ins.is_valid(c2, 1n+n, fs, ds, d)
    case Ins.flat_get{e, c2}:
      Exp.is_valid(e, n) && Ins.is_valid(c2, 1n+n, fs, ds, d)
    case Ins.flat_set{a, e, c2}:
      Exp.is_valid(a, n) && Exp.is_valid(e, n) && Ins.is_valid(c2, n, fs, ds, d)
    case Ins.flat_grow{e, c2}:
      Exp.is_valid(e, n) && Ins.is_valid(c2, 1n+n, fs, ds, d)
    case Ins.jump{+f, +es}:
      Exp.all_valid(es, n) && Fun.is_in(fs, f, List.length(&2, Exp, es)) && Nat.is_le(Fn.depth(f, ds), d)
    case Ins.goto{e, +es}:
      Exp.is_valid(e, n) && Exp.all_valid(es, n) && Fun.any_takes(fs, List.length(&2, Exp, es)) && Nat.is_le(Call.limit(), d)
    case Ins.ret{e}:
      Exp.is_valid(e, n)
    case Ins.trap{}:
      True{}

# each function takes fewer words than this: a module has a type for each number of
# words up to the largest one, and all of them together take its square in bytes
def Fun.limit() -> Nat:
  32768n

# the functions gs of the program fs
def Fun.all_valid(gs: List<&2, Fun>, +fs: List<&2, Fun>, +ds: List<&2, Nat>) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{Fun{f, +n, c}, rest}:
      Nat.is_lt(n, Fun.limit()) && Ins.is_valid(c, n, fs, ds, Fn.depth(f, ds)) && Fun.all_valid(rest, fs, ds)

def Home.is_eq(h: Home, g: Home) -> Bool:
  Fn.is_eq(Home.fn(h, 0n), Home.fn(g, 0n))

def Parts.has(ps: List<&2, Part>, +h: Home) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{Part{g, _}, rest}:
      Bool.or(Home.is_eq(g, h), Parts.has(rest, h))

# the functions fs are those of h from the number u on
def Fun.are_of(fs: List<&2, Fun>, +h: Home, +u: Nat) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Fun{f, _, _}, rest}:
      Fn.is_eq(f, Home.fn(h, u)) && Fun.are_of(rest, h, 1n+u)

# each home is there once, and each function has the name of its place
def Parts.are_named(ps: List<&2, Part>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Part{+h, fs}, +rest}:
      Bool.not(Parts.has(rest, h)) && Fun.are_of(fs, h, 0n) && Parts.are_named(rest)

def Program.is_valid(p: Program, +ds: List<&2, Nat>) -> Bool:
  match p:
    case Program{+ps, alloc, run, _, _}:
      +fs = Parts.funs(ps)
      Parts.are_named(ps) && Fun.is_in(fs, Fn.rt{alloc}, 1n) && Fun.is_in(fs, Fn.rt{run}, 2n) && Fun.all_valid(fs, fs, ds)

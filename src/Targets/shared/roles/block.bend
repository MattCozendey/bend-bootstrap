import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Runtime/impl.bend as Rt
import ./names.bend as Nm
import ./codec.bend as Cd
import ./array.bend as Ar

# Blocks
# ======
#
# A value as a row of words of 8 bytes. Each word takes the values before it that it needs, so
# one pass with a stack writes a row, and one reads it. The low half of a word is a number or a
# name; the high half is its tag, and 256 times a count.

def Tag.lab() -> U32:
  0

def Tag.rfl() -> U32:
  1

def Tag.opq() -> U32:
  2

def Tag.pair(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      3
    case Bk.Quan.Q1{}:
      4
    case Bk.Quan.Q2{}:
      5

def Tag.ctor() -> U32:
  6

def Tag.nat() -> U32:
  7

def Tag.u32() -> U32:
  8

def Tag.word(n: Nat) -> U32:
  U32.add(9, U32.mul(256, U32.from_nat(n)))

def Tag.fun() -> U32:
  10

def Tag.nil() -> U32:
  12

def Tag.con() -> U32:
  13

def Tag.odd() -> U32:
  14

# the call that waits under a frame: the function of the frame, and its values
def Tag.offer() -> U32:
  15

# the value of another block, by its place in the children of this one
def Tag.child() -> U32:
  17

# a value of an offer that does not go over
def Tag.hole() -> U32:
  18

# Labels
# ------

# the number of the label at the local 0, when it is one of the first n of ks; then the
# function u looks at the others
def Label.tests(n: Nat, ks: List<&2, Nm.Name()>, +ns: Nm.Names, +u: Nat) -> Nt.Ins:
  match n ks:
    case _ Nil{}:
      Rt.Ret(Nt.Wd.none{})
    case 0n _:
      Rt.Go(u, [Rt.L(0n)])
    case 1n+p Con{+k, rest}:
      Rt.If1(Nt.Test.lab{k}, Rt.L(0n), Nt.Ins.ret{Cd.Exp.u32(Nm.Names.label(ns, k))}, Label.tests(p, rest, ns, u))

def Names.drop(n: Nat, ks: List<&2, Nm.Name()>) -> List<&2, Nm.Name()>:
  match n ks:
    case 1n+p Con{_, rest}:
      Names.drop(p, rest)
    case _ rest:
      rest

# how many labels one function looks at
def Label.most() -> Nat:
  32n

# left: as long as ks at least
def Label.funs(left: List<&2, Nm.Name()>, +ks: List<&2, Nm.Name()>, +ns: Nm.Names, +u: Nat) -> List<&2, Nt.Fun>:
  match left:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      Bool.pick(List<&2, Nt.Fun>, List.is_empty(&2, Nm.Name(), ks), Nil{},
        Con{Rt.Def(u, 1n, Label.tests(Label.most(), ks, ns, 1n+u)), Label.funs(rest, Names.drop(Label.most(), ks), ns, 1n+u)})

# the function u gives the number of its label, or none when it is not one of ks
def Label.all(ks: List<&2, Nm.Name()>, +ns: Nm.Names, +u: Nat) -> List<&2, Nt.Fun>:
  match ks:
    case Nil{}:
      [Rt.Def(u, 1n, Rt.Ret(Nt.Wd.none{}))]
    case Con{+k, +rest}:
      Label.funs(Con{k, rest}, Con{k, rest}, ns, u)

# The writer
# ----------
#
# Its stack has entries of two words: a value, and 0 when it is still to be written, or 1 when
# its fields are written and its own word is next. Each entry gives a word of the row, so m, how
# many more words there may be, bounds both. An entry can also be a word of
# the row that is known: its low half, and 2 more than its high half.

def Code.next(b: Nat) -> Nat:
  b

def Code.push(b: Nat) -> Nat:
  Nat.add(1n, b)

def Code.last(b: Nat) -> Nat:
  Nat.add(2n, b)

def Code.name(b: Nat) -> Nat:
  Nat.add(3n, b)

def Code.read(b: Nat) -> Nat:
  Nat.add(4n, b)

def Code.ctor(b: Nat) -> Nat:
  Nat.add(5n, b)

def Code.bits(b: Nat) -> Nat:
  Nat.add(6n, b)

def Code.array(b: Nat) -> Nat:
  Nat.add(7n, b)

def Code.label(b: Nat) -> Nat:
  Nat.add(Ar.Code.count(), Code.array(b))

def Code.arrays(+b: Nat) -> Ar.Codes:
  Ar.Codes{Code.array(b), Code.next(b), Code.read(b), Code.label(b), Code.name(b)}

def No() -> Nt.Ins:
  Rt.Ret(Nt.Wd.none{})

# put a word, whose halves only look at locals, and go on. The locals 0 to 4 are those of
# Fun.next, and 5 is the stack without the entry
def Leaf.at(+b: Nat, +x: Nt.Exp, lo: Nt.Exp, hi: Nt.Exp) -> Nt.Ins:
  Cd.Word.put(Rt.L(0n), x, lo, hi, Rt.Go(Code.next(b), [Rt.L(0n), Cd.Exp.skip(x, 8n), Rt.L(5n), Rt.L(3n), Rt.L(4n)]))

def Leaf(b: Nat, lo: Nt.Exp, hi: Nt.Exp) -> Nt.Ins:
  Leaf.at(b, Rt.L(1n), lo, hi)

def Leaf.pair(b: Nat, q: Bk.Quan) -> Nt.Ins:
  Leaf(b, Cd.Exp.u32(0), Cd.Exp.u32(Tag.pair(q)))

# the same for the number of the label e, which goes to the local n
def Leaf.label(+b: Nat, e: Nt.Exp, +n: Nat, hi: Nt.Exp) -> Nt.Ins:
  Nt.Ins.call{Code.label(b), [e], Rt.If1(Nt.Test.none{}, Rt.L(n), No(), Leaf(b, Rt.L(n), hi))}

# the U32 of the number e of the kind that p takes
def Low(p: Nt.Prim, e: Nt.Exp) -> Nt.Exp:
  Rt.Op.u32(p, e, Sl.Exp.any())

# the Word e of fewer than n bits
def Words.put(n: Nat, +b: Nat, +e: Nt.Exp) -> Nt.Ins:
  match n:
    case 0n:
      No()
    case 1n+(+p):
      Rt.If1(Nt.Test.num{Nt.Num.word{p}}, e, Leaf(b, Low(Nt.Prim.word_u32{p}, e), Cd.Exp.u32(Tag.word(p))), Words.put(p, b, e))

# a when w is a list whose tail is its last value, with no cell of its own for it; else c
def Exp.last(+w: Nt.Exp, a: Nt.Exp, +c: Nt.Exp) -> Nt.Exp:
  +tail = {Nt.Exp.if{Nt.Test.con{}, w, Sl.Exp.any(), Nt.Exp.load{w, 1n}, w} : Nt.Exp}
  Nt.Exp.if{Nt.Test.con{}, w, Sl.Exp.any(), Nt.Exp.if{Nt.Test.con{}, tail, Sl.Exp.any(), c, a}, c}

# a value with a cell, at the local 6: its word comes after its fields. The end of a list has
# two words more
def Fields.first(+b: Nat) -> Nt.Ins:
  +w = Rt.L(6n)
  +n = Rt.L(8n)
  Nt.Ins.let{Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{w, 0n}, w}, Nt.Ins.let{Exp.last(w, Rt.N(4n), n), Rt.Lt(Rt.L(4n), Rt.L(9n), No(),
    Nt.Ins.store{Rt.L(5n), 1n, Rt.N(1n), Rt.Go(Code.push(b), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.Sub(Rt.L(4n), Rt.L(9n)), Rt.Op1(Nt.Op.adr{}, w), n])})}}

# a value with no cell, at the local 6. A constructor that is not Data here fits no test
def Leaf.value(+b: Nat) -> Nt.Ins:
  +w = Rt.L(6n)
  +zero = Cd.Exp.u32(0)
  +ctor = {Rt.If1(Nt.Test.data{}, w, Leaf.label(b, Rt.Op1(Nt.Op.label{}, w), 8n, Cd.Exp.u32(Tag.ctor())), No()) : Nt.Ins}
  +rest = {Rt.If1(Nt.Test.rfl{}, w, Leaf(b, zero, Cd.Exp.u32(Tag.rfl())),
    Rt.If1(Nt.Test.fun{}, w, No(), Rt.If1(Nt.Test.exp{}, w, No(), Leaf(b, zero, Cd.Exp.u32(Tag.opq()))))) : Nt.Ins}
  Rt.If1(Nt.Test.num{Nt.Num.u32{}}, w, Leaf(b, w, Cd.Exp.u32(Tag.u32())),
    Rt.If1(Nt.Test.num{Nt.Num.nat{}}, w, Leaf(b, Low(Nt.Prim.u32_from_nat{}, w), Cd.Exp.u32(Tag.nat())),
      Rt.If1(Nt.Test.nil{}, w, Leaf(b, zero, Cd.Exp.u32(Tag.nil())),
        Rt.If1(Nt.Test.is_lab{}, w, Leaf.label(b, w, 8n, Cd.Exp.u32(Tag.lab())),
          Nt.Ins.if{Nt.Test.bits{}, Rt.W(Nt.Wd.ctor{Nt.Name.bool(True{})}), w, Words.put(32n, b, w),
            Rt.If1(Nt.Test.num{Nt.Num.word{32n}}, w, Leaf(b, Low(Nt.Prim.word_u32{32n}, w), Cd.Exp.u32(Tag.word(32n))),
              Rt.If1(Nt.Test.arr{}, w, Rt.Go(Ar.Code.write(Code.arrays(b)), [Rt.L(0n), Rt.L(1n), Rt.L(5n), Rt.L(3n), Rt.L(4n), w]), Rt.If1(Nt.Test.is_ctor{}, w, ctor, rest)))}))))

# p, x, s, z, m: the row of the entries from z to s goes to the place x from the address p on.
# Gives the place after it; or none when it has a value that does not go over or too many words
def Fun.next(+b: Nat) -> Nt.Fun:
  +w = Rt.L(6n)
  +cell = {Rt.If1(Nt.Test.fun{}, w, No(), Rt.If1(Nt.Test.exp{}, w, No(), Fields.first(b))) : Nt.Ins}
  Rt.Def(Code.next(b), 5n, Rt.Eq(Rt.L(2n), Rt.L(3n), Nt.Ins.ret{Rt.L(1n)},
    Nt.Ins.let{Nt.Exp.op{Nt.Op.minus{}, Rt.L(2n), Rt.N(2n)}, Nt.Ins.let{Nt.Exp.load{Rt.L(5n), 0n}, Nt.Ins.let{Nt.Exp.load{Rt.L(5n), 1n},
      Rt.Eq(Rt.L(7n), Rt.N(1n), Rt.Go(Code.last(b), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n), w]),
        Rt.Eq(Rt.L(7n), Rt.N(0n), Rt.If1(Nt.Test.none{}, w, Leaf(b, Cd.Exp.u32(0), Cd.Exp.u32(Tag.hole())),
          Rt.If1(Nt.Test.ptr{}, w, cell, Leaf.value(b))),
          Leaf(b, w, Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Rt.L(7n), Rt.N(2n))))))}}}))

# p, x, s, z, m, a, i: the first i words at a are entries, the first one on top
def Fun.push(+b: Nat) -> Nt.Fun:
  +i = Rt.L(6n)
  Rt.Def(Code.push(b), 7n, Rt.Eq(i, Rt.N(0n), Rt.Go(Code.next(b), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n)]),
    Nt.Ins.let{Rt.Sub(i, Rt.N(1n)), Nt.Ins.store{Rt.L(2n), 0n, Nt.Exp.load{Rt.Plus(Rt.L(5n), Rt.L(7n)), 0n}, Nt.Ins.store{Rt.L(2n), 1n, Rt.N(0n),
      Rt.Go(Code.push(b), [Rt.L(0n), Rt.L(1n), Rt.Plus(Rt.L(2n), Rt.N(2n)), Rt.L(3n), Rt.L(4n), Rt.L(5n), Rt.L(7n)])}}}))

# p, x, s, z, m, t, w: the word of w, whose fields are written; t: the stack without w
def Fun.last(+b: Nat) -> Nt.Fun:
  +w = Rt.L(6n)
  +zero = Cd.Exp.u32(0)
  +count = Rt.Op1(Nt.Op.u32_of_num{}, Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{w, 0n}, w})
  +con = {Cd.Exp.u32(Tag.con()) : Nt.Exp}
  +end = {Cd.Word.put(Rt.L(0n), Rt.L(1n), zero, Cd.Exp.u32(Tag.nil()), Cd.Word.put(Rt.L(0n), Cd.Exp.skip(Rt.L(1n), 8n), zero, con,
    Leaf.at(b, Cd.Exp.skip(Rt.L(1n), 16n), zero, con))) : Nt.Ins}
  Rt.Def(Code.last(b), 7n, Rt.If1(Nt.Test.con{}, w, Rt.If1(Nt.Test.con{}, Nt.Exp.load{w, 1n}, Leaf(b, zero, con), end),
    Rt.If1(Nt.Test.is_pair{}, w, Rt.If1(Nt.Test.pair{Bk.Quan.Q0{}}, w, Leaf.pair(b, Bk.Quan.Q0{}), Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, w, Leaf.pair(b, Bk.Quan.Q1{}), Leaf.pair(b, Bk.Quan.Q2{}))),
      Leaf.label(b, Rt.Op1(Nt.Op.label{}, w), 7n, Cd.Exp.add(Cd.Exp.u32(Tag.ctor()), Cd.Exp.mul(Cd.Exp.u32(256), count))))))

# the entry of a child, and of an offer of n values, after its low half
def Entry.child() -> Nt.Exp:
  Rt.N(19n)

def Entry.offer(n: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.add{}, Rt.N(17n), Nt.Exp.op{Nt.Op.mul{}, Rt.N(256n), n}}

# bind the place after the row of the value w, of at most 1 + m words, from the address p on. It
# takes 3 + 3m words of the memory there
def Block.write(b: Nat, +p: Nt.Exp, w: Nt.Exp, +m: Nat, c: Nt.Ins) -> Nt.Ins:
  +z = Rt.Plus(p, Rt.N(1n+m))
  Nt.Ins.store{z, 0n, w, Nt.Ins.store{z, 1n, Rt.N(0n), Nt.Ins.call{Code.next(b), [p, Rt.N(0n), Rt.Plus(z, Rt.N(2n)), z, Rt.N(m)], c}}}

# The reader
# ----------
#
# Its stack has one word for each value. Each word of the row gives at most one word of a cell
# and one of the stack, so a row of n words takes room for n words at Reg.hp, and n words for the
# stack after them. The values of its children are in the words from the address at Kids.at on.

def Kids.at() -> Nat:
  29n

type Numbered is Data:
  Numbered{n: U32, k: Nm.Name()}

def Names.numbered(ks: List<&2, Nm.Name()>, +ns: Nm.Names) -> List<&2, Numbered>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Con{Numbered{Nm.Names.label(ns, k), k}, Names.numbered(rest, ns)}

# those whose number has the bit, or those that do not
def Numbered.with(ks: List<&2, Numbered>, +bit: U32, +set: Bool) -> List<&2, Numbered>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{Numbered{+n, k}, rest}:
      +more = Numbered.with(rest, bit, set)
      Bool.pick(List<&2, Numbered>, Bool.xor(U32.is_eq(U32.and(n, bit), 0), set), Con{Numbered{n, k}, more}, more)

def Name.test(n: U32, k: Nm.Name()) -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(0n), Cd.Exp.u32(n), Rt.Ret(Nt.Wd.lab{k}), No())

# the label whose number is at the local 0; m: how many bits from bit on can tell them apart. When no bit is left, all of
# ks are the same label
def Name.tests(m: Nat, +bit: U32, ks: List<&2, Numbered>) -> Nt.Ins:
  match m ks:
    case _ Nil{}:
      No()
    case _ Con{Numbered{n, k}, Nil{}}:
      Name.test(n, k)
    case 0n Con{Numbered{n, k}, _}:
      Name.test(n, k)
    case 1n+(+p) +more:
      Rt.If.rel(Nt.Rel.eq{}, Cd.Exp.and(Rt.L(0n), Cd.Exp.u32(bit)), Cd.Exp.u32(0),
        Name.tests(p, U32.shl(bit), Numbered.with(more, bit, False{})), Name.tests(p, U32.shl(bit), Numbered.with(more, bit, True{})))

# go on after a word, where the value e is on the stack from the address s on
def Read.push(+b: Nat, +s: Nt.Exp, e: Nt.Exp) -> Nt.Ins:
  Nt.Ins.store{s, 0n, e, Rt.Go(Code.read(b), [Rt.L(0n), Cd.Exp.skip(Rt.L(1n), 8n), Rt.L(2n), Rt.Plus(s, Rt.N(1n))])}

def Read.top(n: Nat) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.minus{}, Rt.L(3n), Rt.N(n)}

# a cell of the two values on top
def Read.two(+b: Nat, t: Nt.Cell) -> Nt.Ins:
  Nt.Ins.cell{t, [Nt.Exp.load{Read.top(2n), 0n}, Nt.Exp.load{Read.top(1n), 0n}], Read.push(b, Read.top(2n), Rt.L(7n))}

# what c gives for the label with the number at the local 4, in the local 7
def Read.name(b: Nat, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.call{Code.name(b), [Rt.L(4n)], Rt.If1(Nt.Test.none{}, Rt.L(7n), No(), c)}

def Tag.is(t: U32, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(5n), Cd.Exp.u32(t), h, m)

def Tag.below(t: U32, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  Rt.If.rel(Nt.Rel.lt{}, Rt.L(5n), Cd.Exp.u32(t), h, m)

# a list of one value is this value
def Read.con(+b: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Nt.Exp.load{Read.top(1n), 0n}, Read.push(b, Read.top(2n), Nt.Exp.load{Read.top(2n), 0n}), Read.two(b, Nt.Cell.con{}))

def Read.ctor(+b: Nat) -> Nt.Ins:
  +n = Rt.Op1(Nt.Op.num{}, Rt.L(6n))
  Read.name(b, Rt.Eq(n, Rt.N(0n), Read.push(b, Rt.L(3n), Nt.Exp.op{Nt.Op.build{}, Rt.L(7n), Rt.N(0n)}),
    Rt.Lt(n, Rt.N(16n), Rt.Go(Code.ctor(b), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Nt.Exp.op{Nt.Op.minus{}, Rt.L(3n), n}, Nt.Exp.op{Nt.Op.build{}, Rt.L(7n), n}, n, Rt.N(0n), Rt.N(1n)]), No())))

# p, x, e, s: the value of the row from the place x to e from the address p on, after the
# values below s; or none, when the row has no meaning here
def Fun.read(+b: Nat, offer: Nt.Ins) -> Nt.Fun:
  +pair = {Tag.is(3, Read.two(b, Nt.Cell.pair{Bk.Quan.Q0{}}), Tag.is(4, Read.two(b, Nt.Cell.pair{Bk.Quan.Q1{}}), Read.two(b, Nt.Cell.pair{Bk.Quan.Q2{}}))) : Nt.Ins}
  +one = {Tag.is(0, Read.name(b, Read.push(b, Rt.L(3n), Rt.L(7n))), Tag.is(1, Read.push(b, Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Read.push(b, Rt.L(3n), Rt.W(Nt.Wd.opq{})))) : Nt.Ins}
  +num = {Tag.is(7, Read.push(b, Rt.L(3n), Low(Nt.Prim.u32_to_nat{}, Rt.L(4n))), Tag.is(8, Read.push(b, Rt.L(3n), Rt.L(4n)),
    Rt.Go(Code.bits(b), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(6n)]))) : Nt.Ins}
  +rest = {Tag.is(Tag.nil(), Read.push(b, Rt.L(3n), Rt.W(Nt.Wd.nil{})), Tag.is(Tag.con(), Read.con(b),
    Tag.is(Tag.odd(), Read.name(b, Read.push(b, Rt.L(3n), Rt.Op1(Nt.Op.odd{}, Rt.L(7n)))), Tag.is(Tag.hole(), Read.push(b, Rt.L(3n), Rt.W(Nt.Wd.opq{})),
      Tag.is(Tag.child(), Read.push(b, Rt.L(3n), Rt.Op1(Nt.Op.share{}, Nt.Exp.load{Rt.Plus(Nt.Exp.load{Rt.A(Kids.at()), 0n}, Rt.Op1(Nt.Op.num{}, Rt.L(4n))), 0n})), Tag.is(Tag.offer(), offer, Tag.is(Ar.Tag.array(), Rt.Go(Ar.Code.read(Code.arrays(b)), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(6n)]), No()))))))) : Nt.Ins}
  Rt.Def(Code.read(b), 4n, Rt.Eq(Rt.L(1n), Rt.L(2n), Nt.Ins.ret{Nt.Exp.load{Read.top(1n), 0n}},
    Nt.Ins.let{Cd.Half.get(Rt.L(0n), Rt.L(1n)), Nt.Ins.let{Cd.Byte.get(Rt.L(0n), Cd.Exp.skip(Rt.L(1n), 4n)), Nt.Ins.let{Cd.Exp.right(Cd.Half.get(Rt.L(0n), Cd.Exp.skip(Rt.L(1n), 4n)), 8n),
      Tag.is(Tag.ctor(), Read.ctor(b), Tag.below(Tag.ctor(), Tag.below(3, one, pair), Tag.below(Tag.fun(), num, rest)))}}}))

# p, x, e, s, w, n, i, d: the constructor w of the n values from s on, of which the first i are
# in its cell at Reg.hp. d: whether those are Data, 1 or 0
def Fun.ctor(+b: Nat) -> Nt.Fun:
  +s = Rt.L(3n)
  +n = Rt.L(5n)
  +i = Rt.L(6n)
  +hp = Rt.Reg(Nt.Reg.hp())
  Rt.Def(Code.ctor(b), 8n, Rt.Lt(i, n,
    Nt.Ins.let{Nt.Exp.load{Rt.Plus(s, i), 0n}, Nt.Ins.store{Rt.Plus(hp, i), 0n, Rt.L(8n),
      Rt.Go(Code.ctor(b), [Rt.L(0n), Rt.L(1n), Rt.L(2n), s, Rt.L(4n), n, Cd.Exp.skip(i, 1n), Nt.Exp.if{Nt.Test.data{}, Rt.L(8n), Sl.Exp.any(), Rt.L(7n), Rt.N(0n)}])}},
    Nt.Ins.let{Rt.Op1(Nt.Op.fresh{}, Nt.Exp.op{Nt.Op.move{}, Rt.L(4n), hp}), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(hp, n),
      Read.push(b, s, Nt.Exp.if{Nt.Test.eq{}, Rt.L(7n), Rt.N(1n), Rt.Op1(Nt.Op.data{}, Rt.L(8n)), Rt.L(8n)})}}))

# the Word of n bits, for an n below m
def Bits.tests(m: Nat, +b: Nat) -> Nt.Ins:
  match m:
    case 0n:
      No()
    case 1n+(+n):
      Rt.If.rel(Nt.Rel.eq{}, Rt.L(5n), Cd.Exp.u32(U32.from_nat(n)), Read.push(b, Rt.L(3n), Low(Nt.Prim.u32_fit{n}, Rt.L(4n))), Bits.tests(n, b))

# p, x, e, s, lo, n: go on with the Word of the low n bits of lo
def Fun.bits(+b: Nat) -> Nt.Fun:
  Rt.Def(Code.bits(b), 6n, Rt.If.rel(Nt.Rel.eq{}, Rt.L(5n), Cd.Exp.u32(8), Read.push(b, Rt.L(3n), Low(Nt.Prim.u32_fit{8n}, Rt.L(4n))), Bits.tests(33n, b)))

# offer: what the reader does at the word of an offer, with the locals of Fun.read, and 4 to 6 the
# name, the tag and the count of the word
def Block.funs(+b: Nat, +ns: Nm.Names, offer: Nt.Ins) -> List<&2, Nt.Fun>:
  match ns:
    case Nm.Names{_, _, +ks, _}:
      Con{Fun.next(b), Con{Fun.push(b), Con{Fun.last(b), Con{Rt.Def(Code.name(b), 1n, Name.tests(24n, 1, Names.numbered(ks, ns))),
        Con{Fun.read(b, offer), Con{Fun.ctor(b), Con{Fun.bits(b), List.append(&2, Nt.Fun, Ar.Array.funs(Code.arrays(b)), Label.all(ks, ns, Code.label(b)))}}}}}}}

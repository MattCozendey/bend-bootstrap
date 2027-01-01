import Base
import ../../../Shared/f32.bend as F32
import ../Shader/impl.bend as Sh
import ../../shared/word.bend as Wo

# The machine
# ===========
#
# The shader that each program has: it runs the code of the buffer 3, one instruction in a turn.
# So a driver compiles the same small module for each program, whatever its size.
#
# Control, in words of 64 bits: 0 to 2 are the host's, 3 to 5 what the machine keeps between two
# dispatches, from 8 on the registers, from 32 on the calls that have not returned (the place of
# the call, and its frame), and from 64 on the frames. At each depth of calls there are two frames
# of the same size: a jump writes its words in the one that is not in use, and changes to it.
#
# An instruction has four words: the operation (8 bits), where its two operands are (2 bits
# each) and e (20 bits); the operands a and b; and d. An operand is
#   0  the local a
#   1  the constant that is a words after the instruction
#   2  the word e of the cell that the local a points to
#   3  the word a of control: a register
# The code starts with an instruction, and then the size of the two frames of a depth. A function
# starts with a word that says how many words it takes. All that a function has of its own is at a
# distance from the instruction that names it, so its code is the same at each place.

# the operations
# --------------
#
# x and y are the operands. A test goes on with the next instruction when it holds, else d words
# after itself; Op.no is the test that holds when this one does not. What an operation gives goes to
# the local d.

type Op is Data:
  # on the floats of the low halves of x and y
  Op.flo{o: F32.Flo}
  # x is y; x is less than y
  Op.eq{}
  Op.lt{}
  # the kind of x is one of the high half of y, from its low half on
  Op.kind{}
  # the bits of the low half of y are the high half of y: in the high half of x; in its low half
  Op.high{}
  Op.low{}
  # x is y or up to 2^32 - 2 more
  Op.near{}
  Op.no{o: Op}
  Op.move{}
  # on the low halves, with the high half of x. x / 0 is 0 and x % 0 is x; a shift by 32 or more
  # gives 0
  Op.add{}
  Op.sub{}
  Op.mul{}
  Op.div{}
  Op.mod{}
  Op.and{}
  Op.or{}
  Op.xor{}
  Op.shl{}
  Op.shr{}
  # of the low half of x, with the high half of y: its bits that are 1; the 0 bits below them, 32
  # at 0; the bits below the highest one, 0 at 0
  Op.ones{}
  Op.zeros{}
  Op.log{}
  # of two Nats: none when the result is too big; and 0 when it is less than 0
  Op.nat_add{}
  Op.nat_mul{}
  Op.nat_sub{}
  # the high half of x, only with the bits of the low half of y, plus the high half of y; and
  # the same with half of x
  Op.tag{}
  Op.half{}
  # the high half of x with the low half of y; the low halves of x and y
  Op.with_low{}
  Op.slot{}
  # x and 8 times y more or less; how many words y is before x; the word that has the byte y from
  # x on; the words of x bytes
  Op.plus{}
  Op.minus{}
  Op.span{}
  Op.at{}
  Op.words{}
  # x without the bit of one owner when y has none; with it when y has it
  Op.keep{}
  Op.own{}
  # the Word of the first bit x, a Bool, and the others y; the Word y and then the bit x; the
  # Bool that the first bit of x is
  Op.cons{}
  Op.snoc{}
  Op.bool{}
  # the label of the constructor x; the constructor of the label x with y fields; and with
  # fields that fit no test
  Op.label{}
  Op.build{}
  Op.odd{}
  # how many words the cell of the pointer y has, whose first word is x
  Op.size{}
  # the word y of the cell x; the byte y from x on, as a Word; the word x of the arrays
  Op.load{}
  Op.byte{}
  Op.flat_get{}
  # the two halves of the flat array x; its first element; how many it has; the version x of y
  # elements
  Op.left{}
  Op.right{}
  Op.from{}
  Op.count{}
  Op.arr{}
  # the pointer to the new cell, which takes the low half of y in bytes: its high half is the one
  # of y, and the bits of x that all the words of Op.cell have
  Op.new{}
  # x and y in the locals d and d + 1
  Op.move_two{}
  # x, or x and y, in the words d and d + 1 of the frame that a jump, or a call, goes to
  Op.arg{}
  Op.arg_two{}
  Op.call_arg{}
  Op.call_arg_two{}
  # y in the word d of the cell x; the byte y at x; y in the word x of the arrays; x in the word d
  # of control
  Op.store{}
  Op.put{}
  Op.flat_set{}
  Op.set{}
  # x, or x and y, in the words d and d + 1 of the new cell
  Op.cell{}
  Op.cell_two{}
  # go on d words after it
  Op.go{}
  # go on with the function at d, whose words from e on are none, x, or x and y
  Op.jump{}
  Op.jump_one{}
  Op.jump_two{}
  # the same with the function that x names, which takes d words, of which e is y: one that takes
  # another number of them has no result
  Op.goto{}
  Op.goto_one{}
  # call the function that y names, whose word e is x: its result goes to the local d
  Op.call{}
  Op.call_one{}
  # give x to the call
  Op.return{}
  # end the dispatch with the status d for x and y
  Op.host{}

# their numbers: the place in Ops.all, for Op.no 128 more, and those on floats after the others
def Ops.all() -> List<&2, Op>:
  [Op.eq{}, Op.lt{}, Op.kind{}, Op.high{}, Op.low{}, Op.near{}, Op.move{}, Op.add{}, Op.sub{}, Op.mul{}, Op.div{}, Op.mod{}, Op.and{}, Op.or{}, Op.xor{}, Op.shl{}, Op.shr{}, Op.ones{}, Op.zeros{}, Op.log{}, Op.nat_add{}, Op.nat_mul{}, Op.nat_sub{}, Op.tag{}, Op.half{}, Op.with_low{}, Op.slot{}, Op.plus{}, Op.minus{}, Op.span{}, Op.at{}, Op.words{}, Op.keep{}, Op.own{}, Op.cons{}, Op.snoc{}, Op.bool{}, Op.label{}, Op.build{}, Op.odd{}, Op.size{}, Op.load{}, Op.byte{}, Op.flat_get{}, Op.left{}, Op.right{}, Op.from{}, Op.count{}, Op.arr{}, Op.new{}, Op.move_two{}, Op.arg{}, Op.arg_two{}, Op.call_arg{}, Op.call_arg_two{}, Op.store{}, Op.put{}, Op.flat_set{}, Op.set{}, Op.cell{}, Op.cell_two{}, Op.go{}, Op.jump{}, Op.jump_one{}, Op.jump_two{}, Op.goto{}, Op.goto_one{}, Op.call{}, Op.call_one{}, Op.return{}, Op.host{}]

def Flo.number(f: F32.Flo) -> U32:
  match f:
    case F32.Flo.add{}:
      0
    case F32.Flo.sub{}:
      1
    case F32.Flo.mul{}:
      2
    case F32.Flo.div{}:
      3
    case F32.Flo.sqrt{}:
      4
    case F32.Flo.floor{}:
      5
    case F32.Flo.ceil{}:
      6
    case F32.Flo.trunc{}:
      7
    case F32.Flo.convert{}:
      8

def Op.number(o: Op) -> U32:
  match o:
    case Op.eq{}:
      0
    case Op.lt{}:
      1
    case Op.kind{}:
      2
    case Op.high{}:
      3
    case Op.low{}:
      4
    case Op.near{}:
      5
    case Op.move{}:
      6
    case Op.add{}:
      7
    case Op.sub{}:
      8
    case Op.mul{}:
      9
    case Op.div{}:
      10
    case Op.mod{}:
      11
    case Op.and{}:
      12
    case Op.or{}:
      13
    case Op.xor{}:
      14
    case Op.shl{}:
      15
    case Op.shr{}:
      16
    case Op.ones{}:
      17
    case Op.zeros{}:
      18
    case Op.log{}:
      19
    case Op.nat_add{}:
      20
    case Op.nat_mul{}:
      21
    case Op.nat_sub{}:
      22
    case Op.tag{}:
      23
    case Op.half{}:
      24
    case Op.with_low{}:
      25
    case Op.slot{}:
      26
    case Op.plus{}:
      27
    case Op.minus{}:
      28
    case Op.span{}:
      29
    case Op.at{}:
      30
    case Op.words{}:
      31
    case Op.keep{}:
      32
    case Op.own{}:
      33
    case Op.cons{}:
      34
    case Op.snoc{}:
      35
    case Op.bool{}:
      36
    case Op.label{}:
      37
    case Op.build{}:
      38
    case Op.odd{}:
      39
    case Op.size{}:
      40
    case Op.load{}:
      41
    case Op.byte{}:
      42
    case Op.flat_get{}:
      43
    case Op.left{}:
      44
    case Op.right{}:
      45
    case Op.from{}:
      46
    case Op.count{}:
      47
    case Op.arr{}:
      48
    case Op.new{}:
      49
    case Op.move_two{}:
      50
    case Op.arg{}:
      51
    case Op.arg_two{}:
      52
    case Op.call_arg{}:
      53
    case Op.call_arg_two{}:
      54
    case Op.store{}:
      55
    case Op.put{}:
      56
    case Op.flat_set{}:
      57
    case Op.set{}:
      58
    case Op.cell{}:
      59
    case Op.cell_two{}:
      60
    case Op.go{}:
      61
    case Op.jump{}:
      62
    case Op.jump_one{}:
      63
    case Op.jump_two{}:
      64
    case Op.goto{}:
      65
    case Op.goto_one{}:
      66
    case Op.call{}:
      67
    case Op.call_one{}:
      68
    case Op.return{}:
      69
    case Op.host{}:
      70
    case Op.no{p}:
      U32.or(128, Op.number(p))
    case Op.flo{f}:
      U32.add(71, Flo.number(f))

# The state
# ---------

def K(x: U32) -> Sh.Exp:
  Sh.Exp.k{x}

def V(i: U32) -> Sh.Exp:
  Sh.Exp.var{i}

# whether there is a next turn, and how many there are after it
def Run() -> U32:
  0

def Left() -> U32:
  1

# the place of the instruction, and of the next one
def Pc() -> U32:
  2

def Next() -> U32:
  3

# the frame in use, the other one of this depth, how many calls have not returned, and the size of the two frames
def Fp() -> U32:
  4

def Alt() -> U32:
  5

def Sp() -> U32:
  6

def Two() -> U32:
  7

# the bits that all the words of the new cell have
def Acc() -> U32:
  8

# the words of the instruction: the first one, then its operation; e; a, b and d
def Code() -> U32:
  9

def PE() -> U32:
  10

def PA() -> U32:
  11

def PB() -> U32:
  12

def PD() -> U32:
  13

# the operands
def XL() -> U32:
  14

def XHi() -> U32:
  15

def YL() -> U32:
  16

def YHi() -> U32:
  17

# what the operation gives; how many words it gives, from the local d of the frame To on: the second one is y
def RL() -> U32:
  18

def RH() -> U32:
  19

def Many.var() -> U32:
  20

def To() -> U32:
  21

# whether the test holds
def Ok() -> U32:
  22

# for a while
def U() -> U32:
  23

def W() -> U32:
  24

# a float: its sign, in the first bit; its exponent; and its other digits
def FS() -> U32:
  25

def FE() -> U32:
  26

def FM() -> U32:
  27

def Vars.count() -> U32:
  28

def X() -> Sh.Exp:
  V(XL())

def XH() -> Sh.Exp:
  V(XHi())

def Y() -> Sh.Exp:
  V(YL())

def YH() -> Sh.Exp:
  V(YHi())

# Expressions
# -----------

def Add(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.add{}, x, y}

def Sub(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.sub{}, x, y}

def Mul(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.mul{}, x, y}

def Div(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.div{}, x, y}

def Mod(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.mod{}, x, y}

def And(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.and{}, x, y}

def Join(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.or{}, x, y}

def Xor(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.xor{}, x, y}

def Eq(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.eq{}, x, y}

def Ne(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.ne{}, x, y}

def Lt(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.lt{}, x, y}

def Ge(x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.ge{}, x, y}

# by a constant below 32
def Shl(x: Sh.Exp, n: U32) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.shl{}, x, K(n)}

def Shr(x: Sh.Exp, n: U32) -> Sh.Exp:
  Sh.Exp.op{Sh.Bin.shr{}, x, K(n)}

# by the last 5 bits of y
def Shift(o: Sh.Bin, x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.op{o, x, And(y, K(31))}

def Pick(c: Sh.Exp, x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Sh.Exp.pick{c, x, y}

# x when c is not 0, else 0; and c, or 1 when it is 0
def Or0(c: Sh.Exp, x: Sh.Exp) -> Sh.Exp:
  Pick(c, x, K(0))

def Or1(+c: Sh.Exp) -> Sh.Exp:
  Pick(c, c, K(1))

# where the frames of the depth n start
def Deep(n: Sh.Exp) -> Sh.Exp:
  Add(K(64), Mul(n, V(Two())))

# Code
# ----

def End() -> Sh.Code:
  Sh.Code.end{}

def Let(i: U32, e: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Sh.Code.set{i, e, c}

def Put(b: U32, i: Sh.Exp, e: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Sh.Code.put{b, i, e, c}

def Flag(e: Sh.Exp) -> Sh.Code:
  Let(Ok(), e, End())

# give n words; one; and one whose low half, or high half, or both are these, and else those of x
def Many(n: Sh.Exp) -> Sh.Code:
  Let(Many.var(), n, End())

def Give() -> Sh.Code:
  Many(K(1))

def Low(e: Sh.Exp) -> Sh.Code:
  Let(RL(), e, Give())

def High(e: Sh.Exp) -> Sh.Code:
  Let(RH(), e, Give())

def Both(l: Sh.Exp, h: Sh.Exp) -> Sh.Code:
  Let(RL(), l, High(h))

# the Nat U when the test holds, else none
def Fits(+t: Sh.Exp) -> Sh.Code:
  Both(Pick(t, V(U()), K(4294967295)), Pick(t, XH(), K(4294967295)))

def Stop(status: Sh.Exp) -> Sh.Code:
  Put(0, K(0), status, Let(Run(), K(0), End()))

# go on with the function at the place f in the other frame, with n words from e on
def Jump(f: Sh.Exp, n: Sh.Exp) -> Sh.Code:
  Let(Next(), Add(f, K(1)), Let(To(), V(Alt()), Let(Alt(), V(Fp()), Let(Fp(), V(To()), Let(PD(), V(PE()), Many(n))))))

def Goto(n: Sh.Exp) -> Sh.Code:
  Sh.Code.if{Eq(Sh.Exp.at{3, X()}, V(PD())), Let(RL(), Y(), Let(RH(), YH(), Jump(X(), n))), Stop(K(6)), End()}

def Call(n: Sh.Exp) -> Sh.Code:
  Let(U(), Add(Shl(V(Sp()), 1), K(64)), Put(0, V(U()), V(Pc()), Put(0, Add(V(U()), K(1)), V(Fp()), Let(Sp(), Add(V(Sp()), K(1)),
    Let(Fp(), Deep(V(Sp())), Let(Alt(), Add(V(Fp()), Shr(V(Two()), 1)), Let(To(), V(Fp()), Let(PD(), V(PE()), Let(Next(), Add(Y(), K(1)), Many(n))))))))))

def Op.code(o: Op) -> Sh.Code:
  match o:
    case Op.eq{}:
      Flag(And(Eq(X(), Y()), Eq(XH(), YH())))
    case Op.lt{}:
      Flag(Join(Lt(XH(), YH()), And(Eq(XH(), YH()), Lt(X(), Y()))))
    case Op.kind{}:
      Flag(Lt(Sub(Shr(XH(), 7), Y()), YH()))
    case Op.high{}:
      Flag(Eq(And(XH(), Y()), YH()))
    case Op.low{}:
      Flag(Eq(And(X(), Y()), YH()))
    case Op.near{}:
      Flag(And(Eq(Sub(Sub(XH(), YH()), Lt(X(), Y())), K(0)), Ne(Sub(X(), Y()), K(4294967295))))
    case Op.move{}:
      Give()
    case Op.add{}:
      Low(Add(X(), Y()))
    case Op.sub{}:
      Low(Sub(X(), Y()))
    case Op.mul{}:
      Low(Mul(X(), Y()))
    case Op.div{}:
      Low(Or0(Y(), Div(X(), Or1(Y()))))
    case Op.mod{}:
      Low(Pick(Y(), Mod(X(), Or1(Y())), X()))
    case Op.and{}:
      Low(And(X(), Y()))
    case Op.or{}:
      Low(Join(X(), Y()))
    case Op.xor{}:
      Low(Xor(X(), Y()))
    case Op.shl{}:
      Low(Or0(Lt(Y(), K(32)), Shift(Sh.Bin.shl{}, X(), Y())))
    case Op.shr{}:
      Low(Or0(Lt(Y(), K(32)), Shift(Sh.Bin.shr{}, X(), Y())))
    case Op.ones{}:
      Both(Sh.Exp.ones{X()}, YH())
    case Op.zeros{}:
      Both(Sh.Exp.ones{Sub(And(X(), Sub(K(0), X())), K(1))}, YH())
    case Op.log{}:
      Let(U(), Join(X(), Shr(X(), 1)), Let(U(), Join(V(U()), Shr(V(U()), 2)), Let(U(), Join(V(U()), Shr(V(U()), 4)), Let(U(), Join(V(U()), Shr(V(U()), 8)),
        Let(U(), Join(V(U()), Shr(V(U()), 16)), Both(Sh.Exp.ones{Shr(V(U()), 1)}, YH()))))))
    case Op.nat_add{}:
      Let(U(), Add(X(), Y()), Fits(Ge(V(U()), X())))
    case Op.nat_mul{}:
      Let(U(), Mul(X(), Y()), Fits(Join(Eq(X(), K(0)), Eq(Div(V(U()), Or1(X())), Y()))))
    case Op.nat_sub{}:
      Low(Or0(Ge(X(), Y()), Sub(X(), Y())))
    case Op.tag{}:
      Both(X(), Add(And(XH(), Y()), YH()))
    case Op.half{}:
      Both(Shr(X(), 1), Add(And(XH(), Y()), YH()))
    case Op.with_low{}:
      Low(Y())
    case Op.slot{}:
      Both(X(), Y())
    case Op.plus{}:
      Let(U(), Add(X(), Shl(Y(), 3)), Both(V(U()), Add(Add(XH(), Shr(Y(), 29)), Lt(V(U()), X()))))
    case Op.minus{}:
      Let(U(), Sub(X(), Shl(Y(), 3)), Both(V(U()), Sub(Sub(XH(), Shr(Y(), 29)), Lt(X(), V(U())))))
    case Op.span{}:
      Let(U(), Sub(Sub(XH(), YH()), Lt(X(), Y())), Both(Join(Shr(Sub(X(), Y()), 3), Shl(V(U()), 29)), Shr(V(U()), 3)))
    case Op.at{}:
      Let(U(), Add(X(), Y()), Both(And(V(U()), K(4294967288)), Add(XH(), Lt(V(U()), X()))))
    case Op.words{}:
      Let(U(), Add(X(), K(7)), Both(Join(Shr(V(U()), 3), Shl(Lt(V(U()), K(7)), 29)), K(0)))
    case Op.keep{}:
      High(And(XH(), Join(YH(), K(4294967231))))
    case Op.own{}:
      High(Join(XH(), And(YH(), K(64))))
    case Op.cons{}:
      Both(Join(Shl(Y(), 1), Eq(XH(), K(Wo.Word.true()))), Add(YH(), K(128)))
    case Op.snoc{}:
      Both(Join(Y(), Shift(Sh.Bin.shl{}, Eq(XH(), K(Wo.Word.true())), Sub(Shr(YH(), 7), K(Wo.Kind.word(0n))))), Add(YH(), K(128)))
    case Op.bool{}:
      Both(K(0), Pick(And(X(), K(1)), K(Wo.Word.true()), K(Wo.Word.false())))
    case Op.label{}:
      Both(Shr(XH(), 7), K(Wo.High(Wo.Kind.lab(), 16)))
    case Op.build{}:
      Both(K(0), Add(Shl(X(), 7), Pick(Y(), Join(Y(), K(32)), K(16))))
    case Op.odd{}:
      Both(K(0), Shl(X(), 7))
    case Op.size{}:
      Let(U(), And(YH(), K(15)), Both(Pick(V(U()), V(U()), Shr(XH(), 13)), K(0)))
    case Op.load{}:
      Let(U(), Add(Shr(X(), 2), Shl(Y(), 1)), Both(Sh.Exp.at{1, V(U())}, Sh.Exp.at{1, Add(V(U()), K(1))}))
    case Op.byte{}:
      Let(U(), Add(X(), Y()), Both(And(Shift(Sh.Bin.shr{}, Sh.Exp.at{1, Shr(V(U()), 2)}, Shl(V(U()), 3)), K(255)), K(Wo.High(Wo.Kind.word(8n), 16))))
    case Op.flat_get{}:
      Let(U(), Shr(X(), 2), Both(Sh.Exp.at{2, V(U())}, Sh.Exp.at{2, Add(V(U()), K(1))}))
    case Op.left{}:
      Let(U(), And(Shr(XH(), 7), K(16777215)), High(And(Sub(XH(), Shl(And(V(U()), Sub(K(0), V(U()))), 6)), K(4294967231))))
    case Op.right{}:
      Let(U(), And(Shr(XH(), 7), K(16777215)), High(And(Add(XH(), Shl(And(V(U()), Sub(K(0), V(U()))), 6)), K(4294967231))))
    case Op.from{}:
      Let(U(), And(Shr(XH(), 7), K(16777215)), Both(Shr(And(V(U()), Sub(V(U()), K(1))), 1), K(0)))
    case Op.count{}:
      Let(U(), And(Shr(XH(), 7), K(16777215)), Both(And(V(U()), Sub(K(0), V(U()))), K(Wo.High(Wo.Kind.u32(), 16))))
    case Op.arr{}:
      High(Add(Shl(Join(Y(), K(16777216)), 7), K(80)))
    case Op.new{}:
      Let(U(), Sh.Exp.at{0, K(16)}, Let(RL(), V(U()), Let(RH(), Add(YH(), And(V(Acc()), X())), Put(0, K(16), Add(V(U()), Y()), Let(Acc(), K(4294967295), Give())))))
    case Op.move_two{}:
      Many(K(2))
    case Op.arg{}:
      Let(To(), V(Alt()), Give())
    case Op.arg_two{}:
      Let(To(), V(Alt()), Many(K(2)))
    case Op.call_arg{}:
      Let(To(), Deep(Add(V(Sp()), K(1))), Give())
    case Op.call_arg_two{}:
      Let(To(), Deep(Add(V(Sp()), K(1))), Many(K(2)))
    case Op.store{}:
      Let(U(), Add(Shr(X(), 2), Shl(V(PD()), 1)), Put(1, V(U()), Y(), Put(1, Add(V(U()), K(1)), YH(), End())))
    case Op.put{}:
      Let(U(), Shr(X(), 2), Let(W(), Shl(X(), 3), Put(1, V(U()), Join(And(Sh.Exp.at{1, V(U())}, Xor(Shift(Sh.Bin.shl{}, K(255), V(W())), K(4294967295))),
        Shift(Sh.Bin.shl{}, Y(), V(W()))), End())))
    case Op.flat_set{}:
      Let(U(), Shr(X(), 2), Put(2, V(U()), Y(), Put(2, Add(V(U()), K(1)), YH(), End())))
    case Op.set{}:
      Let(U(), Shl(V(PD()), 1), Put(0, V(U()), X(), Put(0, Add(V(U()), K(1)), XH(), End())))
    case Op.cell{}:
      Let(U(), Add(Shr(Sh.Exp.at{0, K(16)}, 2), Shl(V(PD()), 1)), Put(1, V(U()), X(), Put(1, Add(V(U()), K(1)), XH(), Let(Acc(), And(V(Acc()), XH()), End()))))
    case Op.cell_two{}:
      Let(U(), Add(Shr(Sh.Exp.at{0, K(16)}, 2), Shl(V(PD()), 1)), Put(1, V(U()), X(), Put(1, Add(V(U()), K(1)), XH(), Put(1, Add(V(U()), K(2)), Y(), Put(1, Add(V(U()), K(3)), YH(),
        Let(Acc(), And(V(Acc()), And(XH(), YH())), End()))))))
    case Op.go{}:
      Let(Next(), Add(V(Pc()), V(PD())), End())
    case Op.jump{}:
      Jump(V(PD()), K(0))
    case Op.jump_one{}:
      Jump(V(PD()), K(1))
    case Op.jump_two{}:
      Jump(V(PD()), K(2))
    case Op.goto{}:
      Goto(K(0))
    case Op.goto_one{}:
      Goto(K(1))
    case Op.call{}:
      Call(K(0))
    case Op.call_one{}:
      Call(K(1))
    case Op.return{}:
      Let(Sp(), Sub(V(Sp()), K(1)), Let(U(), Add(Shl(V(Sp()), 1), K(64)), Let(Next(), Sh.Exp.at{0, V(U())}, Let(Fp(), Sh.Exp.at{0, Add(V(U()), K(1))},
        Let(Alt(), Sub(Add(Shl(Deep(V(Sp())), 1), Shr(V(Two()), 1)), V(Fp())), Let(To(), V(Fp()), Let(PD(), Sh.Exp.at{3, Add(V(Next()), K(3))},
          Let(Next(), Add(V(Next()), K(4)), Give()))))))))
    case Op.host{}:
      Put(0, K(3), X(), Put(0, K(4), Y(), Stop(V(PD()))))
    case Op.no{_}:
      End()
    case Op.flo{_}:
      End()

def Ops.cases(os: List<&2, Op>) -> Sh.Code:
  match os:
    case Nil{}:
      End()
    case Con{o, rest}:
      Sh.Code.case{Op.code(o), Ops.cases(rest)}

# Floats
# ------
#
# On integers, so that each driver gives the same bits. The sign FS, the exponent FE and the digits
# FM are the number FM * 2^(FE - 158), whose last digit is also 1 when digits after it are lost.

def Sign() -> Sh.Exp:
  K(2147483648)

def Inf() -> Sh.Exp:
  K(2139095040)

# x without its sign
def Abs(x: Sh.Exp) -> Sh.Exp:
  And(x, K(2147483647))

# put how many bits the variable v needs in U
def Length(+v: U32, c: Sh.Code) -> Sh.Code:
  Let(U(), Join(V(v), Shr(V(v), 1)), Let(U(), Join(V(U()), Shr(V(U()), 2)), Let(U(), Join(V(U()), Shr(V(U()), 4)), Let(U(), Join(V(U()), Shr(V(U()), 8)),
    Let(U(), Sh.Exp.ones{Join(V(U()), Shr(V(U()), 16))}, c)))))

# the digits v without the last n, of which 31 are as good as more
def Lose(+v: U32, n: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Let(U(), n, Let(U(), Pick(Lt(V(U()), K(31)), V(U()), K(31)), Let(W(), Shift(Sh.Bin.shr{}, V(v), V(U())),
    Let(v, Join(V(W()), Ne(Shift(Sh.Bin.shl{}, V(W()), V(U())), V(v))), c))))

# the float that is nearest to the number; of two, the even one
def Float.round() -> Sh.Code:
  Sh.Code.if{V(FM()),
    Length(FM(), Let(U(), Sub(K(32), V(U())), Let(FM(), Shift(Sh.Bin.shl{}, V(FM()), V(U())), Let(FE(), Sub(Sub(V(FE()), V(U())), K(1)),
      Sh.Code.if{Ge(V(FE()), Sign()), Lose(FM(), Sub(K(0), V(FE())), Let(FE(), K(0), End())), End(),
        Let(RL(), Pick(Lt(V(FE()), K(254)),
          Add(Add(Shl(V(FE()), 23), Shr(V(FM()), 8)), Lt(K(128), Add(And(V(FM()), K(255)), And(Shr(V(FM()), 8), K(1))))), Inf()), End())})))),
    Let(RL(), K(0), End()), Let(RL(), Join(V(RL()), V(FS())), End())}

def Float.nan() -> Sh.Code:
  Let(RL(), K(2143289344), End())

def Float.inf() -> Sh.Code:
  Let(FE(), K(1000), Let(FM(), K(1), Float.round()))

# the exponent of the float v, in e, and its digits, in v
def Digits(+v: U32, +e: U32, c: Sh.Code) -> Sh.Code:
  Let(e, And(Shr(V(v), 23), K(255)), Let(v, Join(And(V(v), K(8388607)), Shl(Ne(V(e), K(0)), 23)), Let(e, Or1(V(e)), c)))

# the same with 24 digits
def Digits.all(+v: U32, +e: U32, c: Sh.Code) -> Sh.Code:
  Digits(v, e, Length(v, Let(U(), Sub(K(24), V(U())), Let(v, Shift(Sh.Bin.shl{}, V(v), V(U())), Let(e, Sub(V(e), V(U())), c)))))

# x + y; the greater one goes to x
def Float.add() -> Sh.Code:
  Let(U(), Lt(Shl(X(), 1), Shl(Y(), 1)), Let(W(), X(), Let(XL(), Pick(V(U()), Y(), X()), Let(YL(), Pick(V(U()), V(W()), Y()),
    Let(FS(), And(X(), Sign()),
      Sh.Code.if{Lt(Abs(X()), Inf()),
        Let(XHi(), Shr(Xor(X(), Y()), 31), Digits(XL(), FE(), Digits(YL(), YHi(), Let(YL(), Shl(Y(), 6), Lose(YL(), Sub(V(FE()), YH()),
          Let(FM(), Pick(XH(), Sub(Shl(X(), 6), Y()), Add(Shl(X(), 6), Y())), Let(FE(), Add(V(FE()), K(2)), Let(FS(), Pick(Join(V(FM()), Eq(XH(), K(0))), V(FS()), K(0)), Float.round())))))))),
        Sh.Code.if{Join(Lt(Inf(), Abs(X())), And(Eq(Abs(Y()), Inf()), Ne(X(), Y()))), Float.nan(), Float.inf(), End()}, End()})))))

# x * y, on their digits: 8 of the second one at a time
def Digits.mul() -> Sh.Code:
  Let(U(), Mul(X(), And(Y(), K(255))), Let(W(), Add(Shr(V(U()), 8), Mul(X(), And(Shr(Y(), 8), K(255)))),
    Let(FM(), Join(Add(Shr(V(W()), 8), Mul(X(), Shr(Y(), 16))), Ne(And(Join(V(U()), V(W())), K(255)), K(0))), Let(FE(), Sub(Add(XH(), YH()), K(126)), End()))))

# n more digits of the quotient FM, whose rest is x
def Digits.next(+n: U32, c: Sh.Code) -> Sh.Code:
  Let(U(), Shl(X(), n), Let(FM(), Add(Shl(V(FM()), n), Div(V(U()), Y())), Let(XL(), Mod(V(U()), Y()), c)))

def Digits.div() -> Sh.Code:
  Let(FM(), K(0), Digits.next(0, Digits.next(8, Digits.next(8, Digits.next(8, Digits.next(2,
    Let(FM(), Join(V(FM()), Ne(X(), K(0))), Let(FE(), Add(Sub(XH(), YH()), K(132)), End()))))))))

# x * y, or x / y when d is not 0: by 0 it is as by the infinity, and by that as by 0
def Float.times(+d: Sh.Exp) -> Sh.Code:
  Let(FS(), And(Xor(X(), Y()), Sign()), Let(XL(), Abs(X()), Let(YL(), Abs(Y()), Let(YL(), Pick(And(d, Eq(Y(), K(0))), Inf(), Pick(And(d, Eq(Y(), Inf())), K(0), Y())),
    Sh.Code.if{Join(Lt(Inf(), X()), Join(Lt(Inf(), Y()), Join(And(Eq(X(), Inf()), Eq(Y(), K(0))), And(Eq(X(), K(0)), Eq(Y(), Inf()))))), Float.nan(),
      Sh.Code.if{Join(Eq(X(), Inf()), Eq(Y(), Inf())), Float.inf(),
        Sh.Code.if{And(Ne(X(), K(0)), Ne(Y(), K(0))), Digits.all(XL(), XHi(), Digits.all(YL(), YHi(), Sh.Code.if{d, Digits.div(), Digits.mul(), Float.round()})),
          Let(RL(), V(FS()), End()), End()}, End()}, End()}))))

# the digits of the root FM from r on, the next lower one half of it, when 2 * x is the rest
def Digits.root(n: Nat, +r: U32, c: Sh.Code) -> Sh.Code:
  match n:
    case 0n:
      c
    case 1n+p:
      Let(XL(), Shl(X(), 1), Let(U(), Add(Shl(V(FM()), 1), K(r)), Let(W(), Ge(X(), V(U())), Let(XL(), Sub(X(), Or0(V(W()), V(U()))), Let(FM(), Add(V(FM()), Or0(V(W()), K(r))),
        Digits.root(p, U32.shrn(r, 1n), c))))))

def Float.root() -> Sh.Code:
  Sh.Code.if{Eq(Abs(X()), K(0)), End(),
    Sh.Code.if{Lt(Inf(), X()), Float.nan(),
      Sh.Code.if{Eq(X(), Inf()), End(),
        Digits.all(XL(), XHi(), Let(XHi(), Add(XH(), K(873)), Let(XL(), Shift(Sh.Bin.shl{}, X(), And(XH(), K(1))), Let(FM(), K(0), Let(FS(), K(0),
          Digits.root(25n, 16777216, Let(FM(), Join(Shl(V(FM()), 1), Ne(X(), K(0))), Let(FE(), Sub(Shr(XH(), 1), K(367)), Float.round())))))))), End()}, End()}, End()}

# x with no digits after the point: away is not 0 when a digit that is lost adds 1 to the others
def Float.whole(+away: Sh.Exp) -> Sh.Code:
  Sh.Code.if{Lt(Abs(X()), K(1258291200)),
    Sh.Code.if{Lt(Abs(X()), K(1065353216)), Let(RL(), Join(And(X(), Sign()), Or0(And(away, Ne(Abs(X()), K(0))), K(1065353216))), End()),
      Let(U(), Shift(Sh.Bin.shl{}, K(1), Sub(K(150), And(Shr(X(), 23), K(255)))), Let(W(), And(X(), Sub(V(U()), K(1))),
        Let(RL(), Add(Sub(X(), V(W())), Or0(And(away, Ne(V(W()), K(0))), V(U()))), End()))), End()},
    Sh.Code.if{Lt(Inf(), Abs(X())), Float.nan(), End(), End()}, End()}

def Float.nat() -> Sh.Code:
  Let(FS(), K(0), Let(FE(), K(158), Let(FM(), X(), Float.round())))

# whether the operation is the one with the number n of those on floats, or one before it
def Until(n: U32) -> Sh.Exp:
  Lt(And(V(Code()), K(127)), K(U32.add(72, n)))

# the operation on floats; what it gives is x so far
def Floats() -> Sh.Code:
  Sh.Code.if{Until(1), Let(YL(), Xor(Y(), Shl(Eq(V(Code()), K(72)), 31)), Float.add()),
    Sh.Code.if{Until(3), Float.times(Eq(V(Code()), K(74))),
      Sh.Code.if{Until(4), Float.root(),
        Sh.Code.if{Until(7), Float.whole(Eq(V(Code()), Sub(K(77), Shr(X(), 31)))), Float.nat(), End()}, End()}, End()}, Give()}

# A turn
# ------

# put the words i and i + 1 of the buffer b in the variables l and h
def Load(+b: U32, +i: U32, l: U32, h: U32) -> Sh.Code:
  Let(l, Sh.Exp.at{b, V(i)}, Let(h, Sh.Exp.at{b, Add(V(i), K(1))}, End()))

# the operand a, which is where the two bits m say, in the variables l and h
def Operand(m: Sh.Exp, +a: U32, +l: U32, +h: U32, c: Sh.Code) -> Sh.Code:
  Let(W(), And(m, K(3)), Sh.Code.if{Eq(V(W()), K(1)), Let(U(), Add(V(Pc()), V(a)), Load(3, U(), l, h)),
    Sh.Code.if{Eq(V(W()), K(2)),
      Let(U(), Add(Shr(Sh.Exp.at{0, Shl(Add(V(Fp()), V(a)), 1)}, 2), Shl(V(PE()), 1)), Load(1, U(), l, h)),
      Let(U(), Shl(Add(V(a), Pick(V(W()), K(0), V(Fp()))), 1), Load(0, U(), l, h)), End()}, c})

# put what the operation gives in its place
def Given() -> Sh.Code:
  Sh.Code.if{V(Many.var()), Let(U(), Shl(Add(V(To()), V(PD())), 1), Put(0, V(U()), V(RL()), Put(0, Add(V(U()), K(1)), V(RH()),
    Sh.Code.if{Eq(V(Many.var()), K(2)), Put(0, Add(V(U()), K(2)), Y(), Put(0, Add(V(U()), K(3)), YH(), End())), End(), End()}))), End(), End()}

# whether the test of the instruction holds, else go on at d
def Tested(c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Lt(And(V(Code()), K(127)), K(6)), Sh.Code.if{Eq(V(Ok()), Shr(V(Code()), 7)), Let(Next(), Add(V(Pc()), V(PD())), End()), End(), End()},
    Sh.Code.if{Lt(And(V(Code()), K(127)), K(71)), End(), Floats(), Given()}, c}

def Turn() -> Sh.Code:
  Let(Code(), Sh.Exp.at{3, V(Pc())}, Let(PA(), Sh.Exp.at{3, Add(V(Pc()), K(1))}, Let(PB(), Sh.Exp.at{3, Add(V(Pc()), K(2))}, Let(PD(), Sh.Exp.at{3, Add(V(Pc()), K(3))},
    Let(PE(), Shr(V(Code()), 12), Let(Next(), Add(V(Pc()), K(4)), Let(To(), V(Fp()), Let(Many.var(), K(0),
      Operand(Shr(V(Code()), 8), PA(), XL(), XHi(), Operand(Shr(V(Code()), 10), PB(), YL(), YHi(),
        Let(RL(), X(), Let(RH(), XH(), Let(Code(), And(V(Code()), K(255)),
          Sh.Code.switch{And(V(Code()), K(127)), Ops.cases(Ops.all()),
            Tested(Let(Pc(), V(Next()), Sh.Code.if{V(Left()), Let(Left(), Sub(V(Left()), K(1)), End()), Let(Run(), K(0), End()), End()}))})))))))))))))

# Dispatches
# ----------

# the word i of control that a dispatch starts with; the first dispatch has 0 there, for x
def Kept(i: U32, x: Sh.Exp) -> Sh.Exp:
  Pick(V(U()), Sh.Exp.at{0, K(i)}, x)

# one lane runs the code
def Machine.resume(turns: Sh.Exp) -> Sh.Code:
  Let(Run(), K(1), Let(Left(), turns, Let(Two(), Sh.Exp.at{3, K(4)}, Let(U(), Sh.Exp.at{0, K(7)}, Let(Pc(), Sh.Exp.at{0, K(6)}, Let(Fp(), Kept(7, K(64)),
    Let(Alt(), Kept(8, Add(K(64), Shr(V(Two()), 1))), Let(Sp(), Sh.Exp.at{0, K(9)}, Let(Acc(), Kept(10, K(4294967295)), End())))))))))

def Machine.save() -> Sh.Code:
  Put(0, K(6), V(Pc()), Put(0, K(7), V(Fp()), Put(0, K(8), V(Alt()), Put(0, K(9), V(Sp()), Put(0, K(10), V(Acc()), End())))))

def Machine.shader() -> Sh.Shader:
  Sh.Shader{Vars.count(),
    Sh.Code.if{Sh.Exp.lane{}, End(), Machine.resume(Sh.Exp.at{0, K(2)}), End()},
    V(Run()), Turn(),
    Sh.Code.if{Sh.Exp.lane{}, End(), Machine.save(), End()}}

def Machine.words() -> List<&2, U32>:
  Sh.Shader.words(Machine.shader())

# Per-lane stacks
# ---------------
#
# A stack alone needs four saved words, 32 calls and 16 pairs of frames.
# The first 28 qwords in a single machine include its host and runtime registers.
# Independent sessions also need private copies of those registers.

def Lane.stride(two: Nat) -> Nat:
  Nat.add(36n, Nat.mul(16n, two))

def Lane.base(l: Nat, two: Nat) -> Nat:
  Nat.mul(l, Lane.stride(two))

def Lane.call_at(l: Nat, two: Nat, sp: Nat) -> Nat:
  Nat.add(32n, Nat.add(Lane.base(l, two), sp))

def Lane.deep(l: Nat, +two: Nat, d: Nat) -> Nat:
  Nat.add(64n, Nat.add(Lane.base(l, two), Nat.mul(d, two)))

def Lane.saved_q(l: Nat, two: Nat) -> Nat:
  Nat.add(28n, Lane.base(l, two))

def Frames.qwords(lanes: Nat, two: Nat) -> Nat:
  Nat.add(28n, Nat.mul(lanes, Lane.stride(two)))

def Frames.pages.lanes(lanes: U32, n: U32) -> U32:
  U32.inc(U32.shrn(U32.add(27, U32.mul(lanes, U32.add(36, U32.mul(32, n)))), 13n))

# A batch runs independent sessions of the same code. Each writable buffer
# has one equally large slice per session. Control words 11 and 12 lie between
# the saved state and the registers. The host sets them once in slice zero.
def Lane.pitch() -> U32:
  11

def Lane.count() -> U32:
  12

def Lane.base_var() -> U32:
  Vars.count()

def Lane.idle_var() -> U32:
  U32.inc(Lane.base_var())

def Lane.offset() -> Sh.Exp:
  Mul(Sh.Exp.lane{}, Sh.Exp.at{0, K(Lane.pitch())})

def Lane.index(b: U32, i: Sh.Exp) -> Sh.Exp:
  match b:
    case 3:
      i
    case _:
      Add(V(Lane.base_var()), i)

# Relocate accesses, including accesses inside addresses. The program's
# pointers, frame positions and saved registers remain relative to its slice.
def Lane.exp(~index: U32 -> Sh.Exp -> Sh.Exp, e: Sh.Exp) -> Sh.Exp:
  match e:
    case Sh.Exp.at{+b, i}:
      Sh.Exp.at{b, index(b, Lane.exp(~index, i))}
    case Sh.Exp.op{o, x, y}:
      Sh.Exp.op{o, Lane.exp(~index, x), Lane.exp(~index, y)}
    case Sh.Exp.ones{x}:
      Sh.Exp.ones{Lane.exp(~index, x)}
    case Sh.Exp.pick{c, x, y}:
      Sh.Exp.pick{Lane.exp(~index, c), Lane.exp(~index, x), Lane.exp(~index, y)}
    case Sh.Exp.lane{}:
      V(Lane.idle_var())
    case x:
      x

def Lane.code(~index: U32 -> Sh.Exp -> Sh.Exp, c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.end{}:
      End()
    case Sh.Code.set{v, e, d}:
      Let(v, Lane.exp(~index, e), Lane.code(~index, d))
    case Sh.Code.put{+b, i, e, d}:
      Put(b, index(b, Lane.exp(~index, i)), Lane.exp(~index, e), Lane.code(~index, d))
    case Sh.Code.if{t, a, b, d}:
      Sh.Code.if{Lane.exp(~index, t), Lane.code(~index, a), Lane.code(~index, b), Lane.code(~index, d)}
    case Sh.Code.switch{e, cs, d}:
      Sh.Code.switch{Lane.exp(~index, e), Lane.code(~index, cs), Lane.code(~index, d)}
    case Sh.Code.case{a, cs}:
      Sh.Code.case{Lane.code(~index, a), Lane.code(~index, cs)}

# The original shader skips nonzero lanes at entry and exit. Here it skips
# sessions which had already stopped at entry, even if another lane resumes.
def Lane.shader(s: Sh.Shader) -> Sh.Shader:
  match s:
    case Sh.Shader{_, a, t, b, c}:
      +outside = Ge(Sh.Exp.lane{}, Or1(Sh.Exp.at{0, K(Lane.count())}))
      Sh.Shader{U32.inc(Lane.idle_var()),
        Sh.Code.if{outside, End(), Let(Lane.base_var(), Lane.offset(),
          Let(Lane.idle_var(), Sh.Exp.at{0, V(Lane.base_var())}, Lane.code(~(b => i => Lane.index(b, i)), a))), End()},
        Lane.exp(~(b => i => Lane.index(b, i)), t), Lane.code(~(b => i => Lane.index(b, i)), b), Sh.Code.if{outside, End(), Lane.code(~(b => i => Lane.index(b, i)), c), End()}}

def Machine.lanes.shader() -> Sh.Shader:
  Lane.shader(Machine.shader())

def Machine.lanes.words(wg: U32) -> List<&2, U32>:
  Sh.Shader.words.group(wg, Machine.lanes.shader())

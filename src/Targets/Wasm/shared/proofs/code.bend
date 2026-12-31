# Facts about Wasm: code
# ======================
#
# As is the code of a function as the emitter writes it: the instructions, and
# the form of the numbers in them. As.bytes is what the linker writes for it,
# As.code what the model runs. The decoder reads the one as the other (reads,
# expr), whatever bytes follow.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Shared/f32.bend as F32
import ../flo.bend as Fo
import ./blind.bend as Bl
import ../../../../Shared/proofs/half.bend as H
import ./leb.bend as L
import ./fixed.bend as Fx
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

# Operations of one byte
# ----------------------

type Op is Data:
  Op.unreachable{}
  Op.return{}
  Op.drop{}
  Op.select{}
  # on numbers of 64 bits
  Op.eqz{}
  Op.un{o: Sx.Wasm.Unop}
  Op.bin{o: Sx.Wasm.Binop}
  Op.rel{o: Sx.Wasm.Relop}
  # of 32 bits
  Op.eqz32{}
  Op.bin32{o: Sx.Wasm.Binop}
  Op.rel32{o: Sx.Wasm.Relop}
  # from 64 bits to 32, and back
  Op.wrap{}
  Op.extend{s: Bool}

def Un.byte(o: Sx.Wasm.Unop) -> Maybe<&2, U32>:
  match o:
    case Sx.Wasm.Unop.clz{}:
      Some{121}
    case Sx.Wasm.Unop.ctz{}:
      Some{122}
    case Sx.Wasm.Unop.popcnt{}:
      Some{123}
    case _:
      None{}

def Bin.byte(o: Sx.Wasm.Binop) -> Maybe<&2, U32>:
  match o:
    case Sx.Wasm.Binop.add{}:
      Some{124}
    case Sx.Wasm.Binop.sub{}:
      Some{125}
    case Sx.Wasm.Binop.mul{}:
      Some{126}
    case Sx.Wasm.Binop.div{True{}}:
      Some{127}
    case Sx.Wasm.Binop.div{False{}}:
      Some{128}
    case Sx.Wasm.Binop.rem{True{}}:
      Some{129}
    case Sx.Wasm.Binop.rem{False{}}:
      Some{130}
    case Sx.Wasm.Binop.and{}:
      Some{131}
    case Sx.Wasm.Binop.or{}:
      Some{132}
    case Sx.Wasm.Binop.xor{}:
      Some{133}
    case Sx.Wasm.Binop.shl{}:
      Some{134}
    case Sx.Wasm.Binop.shr{True{}}:
      Some{135}
    case Sx.Wasm.Binop.shr{False{}}:
      Some{136}
    case Sx.Wasm.Binop.rotl{}:
      Some{137}
    case Sx.Wasm.Binop.rotr{}:
      Some{138}
    case _:
      None{}

def Bin32.byte(o: Sx.Wasm.Binop) -> Maybe<&2, U32>:
  match o:
    case Sx.Wasm.Binop.add{}:
      Some{106}
    case Sx.Wasm.Binop.sub{}:
      Some{107}
    case Sx.Wasm.Binop.mul{}:
      Some{108}
    case Sx.Wasm.Binop.div{True{}}:
      Some{109}
    case Sx.Wasm.Binop.div{False{}}:
      Some{110}
    case Sx.Wasm.Binop.rem{True{}}:
      Some{111}
    case Sx.Wasm.Binop.rem{False{}}:
      Some{112}
    case Sx.Wasm.Binop.and{}:
      Some{113}
    case Sx.Wasm.Binop.or{}:
      Some{114}
    case Sx.Wasm.Binop.xor{}:
      Some{115}
    case Sx.Wasm.Binop.shl{}:
      Some{116}
    case Sx.Wasm.Binop.shr{True{}}:
      Some{117}
    case Sx.Wasm.Binop.shr{False{}}:
      Some{118}
    case Sx.Wasm.Binop.rotl{}:
      Some{119}
    case Sx.Wasm.Binop.rotr{}:
      Some{120}
    case _:
      None{}

def Rel.byte(o: Sx.Wasm.Relop) -> Maybe<&2, U32>:
  match o:
    case Sx.Wasm.Relop.eq{}:
      Some{81}
    case Sx.Wasm.Relop.ne{}:
      Some{82}
    case Sx.Wasm.Relop.lt{True{}}:
      Some{83}
    case Sx.Wasm.Relop.lt{False{}}:
      Some{84}
    case Sx.Wasm.Relop.gt{True{}}:
      Some{85}
    case Sx.Wasm.Relop.gt{False{}}:
      Some{86}
    case Sx.Wasm.Relop.le{True{}}:
      Some{87}
    case Sx.Wasm.Relop.le{False{}}:
      Some{88}
    case Sx.Wasm.Relop.ge{True{}}:
      Some{89}
    case Sx.Wasm.Relop.ge{False{}}:
      Some{90}
    case _:
      None{}

def Rel32.byte(o: Sx.Wasm.Relop) -> Maybe<&2, U32>:
  match o:
    case Sx.Wasm.Relop.eq{}:
      Some{70}
    case Sx.Wasm.Relop.ne{}:
      Some{71}
    case Sx.Wasm.Relop.lt{True{}}:
      Some{72}
    case Sx.Wasm.Relop.lt{False{}}:
      Some{73}
    case Sx.Wasm.Relop.gt{True{}}:
      Some{74}
    case Sx.Wasm.Relop.gt{False{}}:
      Some{75}
    case Sx.Wasm.Relop.le{True{}}:
      Some{76}
    case Sx.Wasm.Relop.le{False{}}:
      Some{77}
    case Sx.Wasm.Relop.ge{True{}}:
      Some{78}
    case Sx.Wasm.Relop.ge{False{}}:
      Some{79}
    case _:
      None{}

# the opcode; None{} for an operation on floats
def Op.byte(o: Op) -> Maybe<&2, U32>:
  match o:
    case Op.unreachable{}:
      Some{0}
    case Op.return{}:
      Some{15}
    case Op.drop{}:
      Some{26}
    case Op.select{}:
      Some{27}
    case Op.eqz{}:
      Some{80}
    case Op.un{x}:
      Un.byte(x)
    case Op.bin{x}:
      Bin.byte(x)
    case Op.rel{x}:
      Rel.byte(x)
    case Op.eqz32{}:
      Some{69}
    case Op.bin32{x}:
      Bin32.byte(x)
    case Op.rel32{x}:
      Rel32.byte(x)
    case Op.wrap{}:
      Some{167}
    case Op.extend{True{}}:
      Some{172}
    case Op.extend{False{}}:
      Some{173}

def Op.instr(o: Op) -> Sx.Wasm.Instr:
  match o:
    case Op.unreachable{}:
      Sx.Wasm.Instr.unreachable{}
    case Op.return{}:
      Sx.Wasm.Instr.return{}
    case Op.drop{}:
      Sx.Wasm.Instr.drop{}
    case Op.select{}:
      Sx.Wasm.Instr.select{None{}}
    case Op.eqz{}:
      Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}
    case Op.un{x}:
      Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.i64{}, x}
    case Op.bin{x}:
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, x}
    case Op.rel{x}:
      Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, x}
    case Op.eqz32{}:
      Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}
    case Op.bin32{x}:
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, x}
    case Op.rel32{x}:
      Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, x}
    case Op.wrap{}:
      Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}
    case Op.extend{s}:
      Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{s}, Sx.Wasm.Numtype.i32{}}

# Code
# ----

# a constant that is negative as a number of 64 bits
type Mask is Data:
  # -1; -8; the high half
  Mask.ones{}
  Mask.aligned{}
  Mask.high{}
  # the high half but for its bits 4 and 6; and all bits but the bit 38
  Mask.no_data{}
  Mask.no_u{}

def Mask.bytes(m: Mask, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match m:
    case Mask.ones{}:
      U321.Put(127, r)
    case Mask.aligned{}:
      U321.Put(120, r)
    case Mask.high{}:
      U321.Put(128, U321.Put(128, U321.Put(128, U321.Put(128, U321.Put(112, r)))))
    case Mask.no_data{}:
      U321.Put(128, U321.Put(128, U321.Put(128, U321.Put(128, U321.Put(240, U321.Put(117, r))))))
    case Mask.no_u{}:
      U321.Put(255, U321.Put(255, U321.Put(255, U321.Put(255, U321.Put(255, U321.Put(119, r))))))

def Mask.word(m: Mask) -> Word(Nu.n64()):
  match m:
    case Mask.ones{}:
      H.W64(4294967295, 4294967295)
    case Mask.aligned{}:
      H.W64(4294967295, 4294967288)
    case Mask.high{}:
      H.W64(4294967295, 0)
    case Mask.no_data{}:
      H.W64(4294967215, 0)
    case Mask.no_u{}:
      H.W64(4294967231, 4294967295)

type As is Data:
  As.op{o: Op}
  # constants: 32 bits, below 64; 64 bits that are not negative; any in 10 bytes; one
  # with a low half below 2^28 in 4 bytes, and a high half whose 3 lowest bits are 0;
  # below 2^27 in 4 bytes; and a mask
  As.i32{x: U32}
  As.i64{hi: U32, lo: U32}
  As.ten{hi: U32, lo: U32}
  As.low{hi: U32, lo: U32}
  As.four{x: U32}
  As.mask{m: Mask}
  # the local i
  As.get{i: U32}
  As.set{i: U32}
  As.tee{i: U32}
  # the global i < 128
  As.reg{i: U32}
  As.reg_set{i: U32}
  # 8 bytes at the address on the stack plus o; 1 byte at the address
  As.load{o: U32}
  As.store{o: U32}
  As.load8{}
  As.store8{}
  As.grow{}
  # 8 bytes of the second memory, the arrays', at the address on the stack; its growth
  As.far_load{}
  As.far_store{}
  As.far_grow{}
  # call the function f; go on with it: its number is below 2^27 and takes 4 bytes
  # when long; go on with the function whose number is on the stack, of the type t
  As.call{f: U32}
  As.tail{long: Bool, f: U32}
  As.goto{t: U32}
  # if, of one result of 64 bits; and of none, with no else
  As.if{a: List<&2, As>, b: List<&2, As>}
  As.when{a: List<&2, As>}
  # a loop, of no words and one result of 64 bits; go on from its start, out of d blocks
  As.loop{a: List<&2, As>}
  As.br{d: U32}
  # the operation o on floats, with the local t (blind.bend)
  As.flo{o: F32.Flo, t: U32}

def Op.put(b: Maybe<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match b:
    case Some{x}:
      U321.Put(x, r)
    case None{}:
      r

# the number of a function, in 4 bytes when long
def Num.put(long: Bool, f: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match long:
    case True{}:
      Fx.Four(f, r)
    case False{}:
      L.Uleb(f, r)

def Num.fits(long: Bool, f: U32) -> Bool:
  match long:
    case True{}:
      Fx.small(f)
    case False{}:
      True{}

# the bytes of the code js with the local t, then r
def Is.bytes(js: List<&2, Fo.Is>, +t: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match js:
    case Nil{}:
      r
    case Con{Fo.Is.op{o}, rest}:
      U321.Put(Fo.Flo.byte(o), Is.bytes(rest, t, r))
    case Con{Fo.Is.wrap{}, rest}:
      U321.Put(167, Is.bytes(rest, t, r))
    case Con{Fo.Is.from{}, rest}:
      U321.Put(190, Is.bytes(rest, t, r))
    case Con{Fo.Is.bits{}, rest}:
      U321.Put(188, Is.bytes(rest, t, r))
    case Con{Fo.Is.wide{}, rest}:
      U321.Put(173, Is.bytes(rest, t, r))
    case Con{Fo.Is.set{}, rest}:
      U321.Put(33, L.Uleb(t, Is.bytes(rest, t, r)))
    case Con{Fo.Is.tee{}, rest}:
      U321.Put(34, L.Uleb(t, Is.bytes(rest, t, r)))
    case Con{Fo.Is.get{}, rest}:
      U321.Put(32, L.Uleb(t, Is.bytes(rest, t, r)))
    case Con{Fo.Is.num{hi, lo}, rest}:
      U321.Put(66, L.Sleb(hi, lo, Is.bytes(rest, t, r)))
    case Con{Fo.Is.and{}, rest}:
      U321.Put(131, Is.bytes(rest, t, r))
    case Con{Fo.Is.less{}, rest}:
      U321.Put(84, Is.bytes(rest, t, r))
    case Con{Fo.Is.pick{}, rest}:
      U321.Put(27, Is.bytes(rest, t, r))

# the bytes of the code xs, then r
def As.bytes(xs: List<&2, As>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      r
    case Con{As.op{o}, rest}:
      Op.put(Op.byte(o), As.bytes(rest, r))
    case Con{As.i32{x}, rest}:
      U321.Put(65, U321.Put(x, As.bytes(rest, r)))
    case Con{As.i64{hi, lo}, rest}:
      U321.Put(66, L.Sleb(hi, lo, As.bytes(rest, r)))
    case Con{As.ten{+hi, lo}, rest}:
      U321.Put(66, Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), As.bytes(rest, r)))
    case Con{As.low{hi, lo}, rest}:
      U321.Put(66, Fx.Low(hi, lo, As.bytes(rest, r)))
    case Con{As.four{x}, rest}:
      U321.Put(66, Fx.Four(x, As.bytes(rest, r)))
    case Con{As.mask{m}, rest}:
      U321.Put(66, Mask.bytes(m, As.bytes(rest, r)))
    case Con{As.get{i}, rest}:
      U321.Put(32, L.Uleb(i, As.bytes(rest, r)))
    case Con{As.set{i}, rest}:
      U321.Put(33, L.Uleb(i, As.bytes(rest, r)))
    case Con{As.tee{i}, rest}:
      U321.Put(34, L.Uleb(i, As.bytes(rest, r)))
    case Con{As.reg{i}, rest}:
      U321.Put(35, U321.Put(i, As.bytes(rest, r)))
    case Con{As.reg_set{i}, rest}:
      U321.Put(36, U321.Put(i, As.bytes(rest, r)))
    case Con{As.load{o}, rest}:
      U321.Put(41, U321.Put(3, L.Uleb(o, As.bytes(rest, r))))
    case Con{As.store{o}, rest}:
      U321.Put(55, U321.Put(3, L.Uleb(o, As.bytes(rest, r))))
    case Con{As.load8{}, rest}:
      U321.Put(49, U321.Put(0, U321.Put(0, As.bytes(rest, r))))
    case Con{As.store8{}, rest}:
      U321.Put(60, U321.Put(0, U321.Put(0, As.bytes(rest, r))))
    case Con{As.grow{}, rest}:
      U321.Put(64, U321.Put(0, As.bytes(rest, r)))
    case Con{As.far_load{}, rest}:
      U321.Put(41, U321.Put(67, U321.Put(1, U321.Put(0, As.bytes(rest, r)))))
    case Con{As.far_store{}, rest}:
      U321.Put(55, U321.Put(67, U321.Put(1, U321.Put(0, As.bytes(rest, r)))))
    case Con{As.far_grow{}, rest}:
      U321.Put(64, U321.Put(1, As.bytes(rest, r)))
    case Con{As.call{f}, rest}:
      U321.Put(16, L.Uleb(f, As.bytes(rest, r)))
    case Con{As.tail{long, f}, rest}:
      U321.Put(18, Num.put(long, f, As.bytes(rest, r)))
    case Con{As.goto{t}, rest}:
      U321.Put(19, L.Uleb(t, U321.Put(0, As.bytes(rest, r))))
    case Con{As.if{a, b}, rest}:
      U321.Put(4, U321.Put(126, As.bytes(a, U321.Put(5, As.bytes(b, U321.Put(11, As.bytes(rest, r)))))))
    case Con{As.when{a}, rest}:
      U321.Put(4, U321.Put(64, As.bytes(a, U321.Put(11, As.bytes(rest, r)))))
    case Con{As.loop{a}, rest}:
      U321.Put(3, U321.Put(126, As.bytes(a, U321.Put(11, As.bytes(rest, r)))))
    case Con{As.br{d}, rest}:
      U321.Put(12, L.Uleb(d, As.bytes(rest, r)))
    case Con{As.flo{o, t}, rest}:
      Is.bytes(Fo.Flo.code(o), t, As.bytes(rest, r))

def i64() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}

# an address of 8 bytes and one of 1
def arg8(o: U32) -> Sx.Wasm.Memarg:
  Sx.Wasm.Memarg{0, 3, H.W64(0, o)}

def arg1() -> Sx.Wasm.Memarg:
  Sx.Wasm.Memarg{0, 0, H.W64(0, 0)}

# 8 bytes of the second memory
def arg.far() -> Sx.Wasm.Memarg:
  Sx.Wasm.Memarg{1, 3, H.W64(0, 0)}

# the instructions of the code xs, then k
def As.code(xs: List<&2, As>, k: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  match xs:
    case Nil{}:
      k
    case Con{As.op{o}, rest}:
      Con{Op.instr(o), As.code(rest, k)}
    case Con{As.i32{x}, rest}:
      Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x}}, As.code(rest, k)}
    case Con{As.i64{hi, lo}, rest}:
      Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, As.code(rest, k)}
    case Con{As.ten{hi, lo}, rest}:
      Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, As.code(rest, k)}
    case Con{As.low{hi, lo}, rest}:
      Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}, As.code(rest, k)}
    case Con{As.four{x}, rest}:
      Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(0, x)}}, As.code(rest, k)}
    case Con{As.mask{m}, rest}:
      Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Mask.word(m)}}, As.code(rest, k)}
    case Con{As.get{i}, rest}:
      Con{Sx.Wasm.Instr.local_get{i}, As.code(rest, k)}
    case Con{As.set{i}, rest}:
      Con{Sx.Wasm.Instr.local_set{i}, As.code(rest, k)}
    case Con{As.tee{i}, rest}:
      Con{Sx.Wasm.Instr.local_tee{i}, As.code(rest, k)}
    case Con{As.reg{i}, rest}:
      Con{Sx.Wasm.Instr.global_get{i}, As.code(rest, k)}
    case Con{As.reg_set{i}, rest}:
      Con{Sx.Wasm.Instr.global_set{i}, As.code(rest, k)}
    case Con{As.load{o}, rest}:
      Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, arg8(o)}, As.code(rest, k)}
    case Con{As.store{o}, rest}:
      Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, arg8(o)}, As.code(rest, k)}
    case Con{As.load8{}, rest}:
      Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, arg1()}, As.code(rest, k)}
    case Con{As.store8{}, rest}:
      Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, arg1()}, As.code(rest, k)}
    case Con{As.grow{}, rest}:
      Con{Sx.Wasm.Instr.memory_grow{0}, As.code(rest, k)}
    case Con{As.far_load{}, rest}:
      Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, arg.far()}, As.code(rest, k)}
    case Con{As.far_store{}, rest}:
      Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, arg.far()}, As.code(rest, k)}
    case Con{As.far_grow{}, rest}:
      Con{Sx.Wasm.Instr.memory_grow{1}, As.code(rest, k)}
    case Con{As.call{f}, rest}:
      Con{Sx.Wasm.Instr.call{f}, As.code(rest, k)}
    case Con{As.tail{_, f}, rest}:
      Con{Sx.Wasm.Instr.return_call{f}, As.code(rest, k)}
    case Con{As.goto{t}, rest}:
      Con{Sx.Wasm.Instr.return_call_indirect{0, t}, As.code(rest, k)}
    case Con{As.if{a, b}, rest}:
      Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{i64()}, As.code(a, Nil{}), As.code(b, Nil{})}, As.code(rest, k)}
    case Con{As.when{a}, rest}:
      Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, As.code(a, Nil{}), Nil{}}, As.code(rest, k)}
    case Con{As.loop{a}, rest}:
      Con{Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.value{i64()}, As.code(a, Nil{})}, As.code(rest, k)}
    case Con{As.br{d}, rest}:
      Con{Sx.Wasm.Instr.br{d}, As.code(rest, k)}
    case Con{As.flo{o, t}, rest}:
      Bl.Is.code(Fo.Flo.code(o), t, As.code(rest, k))

# whether the numbers of an instruction fit its form
def As.fits(x: As) -> Bool:
  match x:
    case As.op{o}:
      Maybe.is_some(&2, U32, Op.byte(o))
    case As.i32{y}:
      U32.is_lt(y, 64)
    case As.i64{hi, _}:
      Bool.not(H.sign(hi))
    case As.low{hi, lo}:
      Fx.High(hi) && Fx.is_cut(lo)
    case As.four{y}:
      Fx.small(y)
    case As.reg{i}:
      U32.is_lt(i, 128)
    case As.reg_set{i}:
      U32.is_lt(i, 128)
    case As.tail{long, f}:
      Num.fits(long, f)
    case _:
      True{}

def As.ok(xs: List<&2, As>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{As.if{a, b}, rest}:
      As.ok(a) && As.ok(b) && As.ok(rest)
    case Con{As.when{a}, rest}:
      As.ok(a) && As.ok(rest)
    case Con{As.loop{a}, rest}:
      As.ok(a) && As.ok(rest)
    case Con{x, rest}:
      As.fits(x) && As.ok(rest)

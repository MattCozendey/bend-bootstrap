# Link: the code of Emit with the numbers of a module
# ===================================================
#
# Low.code gives each name in a code its number. The facts about Wasm (shared/wasm) are
# about code of this form.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/func.bend as F
import ./nums.bend as Nu

# Code
# ----
#
# A constant can name a function that the module does not have. Its number is then any
# number, and the linker writes 28 bits of it (Fx.Cut).

def Low.op(o: Em.Opcode) -> C.Op:
  match o:
    case Em.Opcode.unreachable{}:
      C.Op.unreachable{}
    case Em.Opcode.return{}:
      C.Op.return{}
    case Em.Opcode.select{}:
      C.Op.select{}
    case Em.Opcode.add{}:
      C.Op.bin{Sx.Wasm.Binop.add{}}
    case Em.Opcode.sub{}:
      C.Op.bin{Sx.Wasm.Binop.sub{}}
    case Em.Opcode.mul{}:
      C.Op.bin{Sx.Wasm.Binop.mul{}}
    case Em.Opcode.div{}:
      C.Op.bin{Sx.Wasm.Binop.div{False{}}}
    case Em.Opcode.rem{}:
      C.Op.bin{Sx.Wasm.Binop.rem{False{}}}
    case Em.Opcode.and{}:
      C.Op.bin{Sx.Wasm.Binop.and{}}
    case Em.Opcode.or{}:
      C.Op.bin{Sx.Wasm.Binop.or{}}
    case Em.Opcode.xor{}:
      C.Op.bin{Sx.Wasm.Binop.xor{}}
    case Em.Opcode.shl{}:
      C.Op.bin{Sx.Wasm.Binop.shl{}}
    case Em.Opcode.shr{}:
      C.Op.bin{Sx.Wasm.Binop.shr{False{}}}
    case Em.Opcode.popcnt{}:
      C.Op.un{Sx.Wasm.Unop.popcnt{}}
    case Em.Opcode.ctz{}:
      C.Op.un{Sx.Wasm.Unop.ctz{}}
    case Em.Opcode.clz{}:
      C.Op.un{Sx.Wasm.Unop.clz{}}
    case Em.Opcode.eq{}:
      C.Op.rel{Sx.Wasm.Relop.eq{}}
    case Em.Opcode.lt{}:
      C.Op.rel{Sx.Wasm.Relop.lt{False{}}}
    case Em.Opcode.ge{}:
      C.Op.rel{Sx.Wasm.Relop.ge{False{}}}
    case Em.Opcode.ge_s{}:
      C.Op.rel{Sx.Wasm.Relop.ge{True{}}}
    case Em.Opcode.eqz{}:
      C.Op.eqz{}
    case Em.Opcode.add32{}:
      C.Op.bin32{Sx.Wasm.Binop.add{}}
    case Em.Opcode.sub32{}:
      C.Op.bin32{Sx.Wasm.Binop.sub{}}
    case Em.Opcode.mul32{}:
      C.Op.bin32{Sx.Wasm.Binop.mul{}}
    case Em.Opcode.and32{}:
      C.Op.bin32{Sx.Wasm.Binop.and{}}
    case Em.Opcode.or32{}:
      C.Op.bin32{Sx.Wasm.Binop.or{}}
    case Em.Opcode.shl32{}:
      C.Op.bin32{Sx.Wasm.Binop.shl{}}
    case Em.Opcode.shr32{}:
      C.Op.bin32{Sx.Wasm.Binop.shr{False{}}}
    case Em.Opcode.eqz32{}:
      C.Op.eqz32{}
    case Em.Opcode.wrap{}:
      C.Op.wrap{}
    case Em.Opcode.extend{}:
      C.Op.extend{False{}}
    case Em.Opcode.extend_s{}:
      C.Op.extend{True{}}

def Low.mask(m: Em.Mask) -> C.Mask:
  match m:
    case Em.Mask.none{}:
      C.Mask.ones{}
    case Em.Mask.aligned{}:
      C.Mask.aligned{}
    case Em.Mask.high{}:
      C.Mask.high{}
    case Em.Mask.no_data{}:
      C.Mask.no_data{}
    case Em.Mask.no_u{}:
      C.Mask.no_u{}

# go on with the function f
def Low.jump(f: Nt.Fn, +n: Nu.Nums) -> C.As:
  match f:
    case Nt.Fn.def{s, k, u}:
      C.As.tail{True{}, Nu.Fun(n, s, k, u)}
    case Nt.Fn.rt{u}:
      C.As.tail{False{}, U32.from_nat(u)}

def Low.code(xs: List<&2, Em.Instr>, +n: Nu.Nums) -> List<&2, C.As>:
  match xs:
    case Nil{}:
      xs
    case Con{Em.Instr.op{o}, rest}:
      Con{C.As.op{Low.op(o)}, Low.code(rest, n)}
    case Con{Em.Instr.i64{hi, lo}, rest}:
      Con{C.As.i64{hi, lo}, Low.code(rest, n)}
    case Con{Em.Instr.mask{m}, rest}:
      Con{C.As.mask{Low.mask(m)}, Low.code(rest, n)}
    case Con{Em.Instr.ctor{k, flags, lo}, rest}:
      Con{C.As.ten{Em.Hi(Nu.Lab(n, k), flags), lo}, Low.code(rest, n)}
    case Con{Em.Instr.kind{k}, rest}:
      Con{C.As.four{Nu.Lab(n, k)}, Low.code(rest, n)}
    case Con{Em.Instr.lab{k}, rest}:
      Con{C.As.low{Em.Hi(Em.Kind.lab(), Em.Flag.data()), Fx.Cut(Nu.Lab(n, k))}, Low.code(rest, n)}
    case Con{Em.Instr.ref{hi, s, k, u}, rest}:
      Con{C.As.low{hi, Fx.Cut(Nu.Fun(n, s, k, u))}, Low.code(rest, n)}
    case Con{Em.Instr.i32{x}, rest}:
      Con{C.As.i32{x}, Low.code(rest, n)}
    case Con{Em.Instr.get{i}, rest}:
      Con{C.As.get{i}, Low.code(rest, n)}
    case Con{Em.Instr.set{i}, rest}:
      Con{C.As.set{i}, Low.code(rest, n)}
    case Con{Em.Instr.tee{i}, rest}:
      Con{C.As.tee{i}, Low.code(rest, n)}
    case Con{Em.Instr.reg{i}, rest}:
      Con{C.As.reg{i}, Low.code(rest, n)}
    case Con{Em.Instr.reg_set{i}, rest}:
      Con{C.As.reg_set{i}, Low.code(rest, n)}
    case Con{Em.Instr.load{o}, rest}:
      Con{C.As.load{o}, Low.code(rest, n)}
    case Con{Em.Instr.store{o}, rest}:
      Con{C.As.store{o}, Low.code(rest, n)}
    case Con{Em.Instr.load8{}, rest}:
      Con{C.As.load8{}, Low.code(rest, n)}
    case Con{Em.Instr.store8{}, rest}:
      Con{C.As.store8{}, Low.code(rest, n)}
    case Con{Em.Instr.grow{}, rest}:
      Con{C.As.grow{}, Low.code(rest, n)}
    case Con{Em.Instr.call{u}, rest}:
      Con{C.As.call{u}, Low.code(rest, n)}
    case Con{Em.Instr.loop{a}, rest}:
      Con{C.As.loop{Low.code(a, n)}, Low.code(rest, n)}
    case Con{Em.Instr.br{d}, rest}:
      Con{C.As.br{d}, Low.code(rest, n)}
    case Con{Em.Instr.jump{f}, rest}:
      Con{Low.jump(f, n), Low.code(rest, n)}
    case Con{Em.Instr.goto{t}, rest}:
      Con{C.As.goto{t}, Low.code(rest, n)}
    case Con{Em.Instr.if{a, b}, rest}:
      Con{C.As.if{Low.code(a, n), Low.code(b, n)}, Low.code(rest, n)}
    case Con{Em.Instr.when{a}, rest}:
      Con{C.As.when{Low.code(a, n)}, Low.code(rest, n)}
    case Con{Em.Instr.flo{o, t}, rest}:
      Con{C.As.flo{o, t}, Low.code(rest, n)}
    case Con{Em.Instr.flat_grow{}, rest}:
      Con{C.As.far_grow{}, Low.code(rest, n)}
    case Con{Em.Instr.flat_store{}, rest}:
      Con{C.As.far_store{}, Low.code(rest, n)}
    case Con{Em.Instr.flat_load{}, rest}:
      Con{C.As.far_load{}, Low.code(rest, n)}

def code.code(ps: List<&2, Em.Instr>, n: Nu.Nums) -> List<&2, Sx.Wasm.Instr>:
  C.As.code(Low.code(ps, n), Nil{})


# Functions
# ---------

def Low.fn(b: Em.Body, +n: Nu.Nums) -> F.Fn:
  match b:
    case Em.Body{t, ls, xs}:
      F.Fn{t, ls, Low.code(xs, n)}

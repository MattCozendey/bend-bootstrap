import Base
import ./word.bend as W

# X86-64 Subset Syntax
# ====================
#
# Abstract syntax of the portable baseline x86-64 instruction subset
# modeled after Rattle x86-model (X86/Syntax).

type Width is Data:
  Width.w8{}
  Width.w32{}
  Width.w64{}

# Effective address: RIP-relative or [base + idx*scale + disp]
type Ea is Data:
  Ea.rip{disp: Word(64n)}
  Ea.mem{base: Maybe<&2, U32>, idx: Maybe<&2, U32>, scale: U32, disp: Word(64n)}

# Register (0..15) or memory operand
type Op is Data:
  Op.reg{r: U32}
  Op.mem{ea: Ea}

type AluOp is Data:
  AluOp.add{}
  AluOp.sub{}
  AluOp.and{}
  AluOp.or{}
  AluOp.xor{}
  AluOp.cmp{}
  AluOp.test{}

type ShiftOp is Data:
  ShiftOp.shl{}
  ShiftOp.shr{}
  ShiftOp.sar{}

type Instr is Data:
  Instr.mov{w: Width, dst: Op, src: Op}
  Instr.mov_imm{w: Width, dst: Op, imm: Word(64n)}
  Instr.movzx8{w: Width, dst: U32, src: Op}
  Instr.movsxd{dst: U32, src: Op}
  Instr.lea{dst: U32, ea: Ea}
  Instr.cmov{cc: W.Cond, dst: U32, src: Op}
  Instr.push{r: U32}
  Instr.pop{r: U32}
  Instr.alu{op: AluOp, w: Width, dst: Op, src: Op}
  Instr.alu_imm{op: AluOp, w: Width, dst: Op, imm: Word(64n)}
  Instr.inc{dst: Op}
  Instr.imul2{w: Width, dst: U32, src: Op}
  Instr.cqo{}
  Instr.div{signed: Bool, src: Op}
  Instr.shift_imm{w: Width, op: ShiftOp, dst: Op, imm: U32}
  Instr.shift_cl{w: Width, op: ShiftOp, dst: Op}
  Instr.setcc{cc: W.Cond, dst: Op}
  Instr.jmp_rel{disp: Word(64n)}
  Instr.jmp_rm{target: Op}
  Instr.jcc_rel{cc: W.Cond, disp: Word(64n)}
  Instr.call_rel{disp: Word(64n)}
  Instr.call_rm{target: Op}
  Instr.ret{}
  Instr.syscall{}
  Instr.ud2{}

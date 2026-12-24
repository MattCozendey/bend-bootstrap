import Base
import ../../Shared/shared.bend as Sd
import ./word.bend as W
import ./syntax.bend as S

# X86-64 Subset Decoder
# =====================
#
# Decodes up to 15 bytes from rip into our portable baseline x86-64 instruction
# subset (matching Rattle x86-model X86/Decode in .long64 mode).
# Any unmodelled prefix, opcode, or addressing mode returns None (unsupported).

type Rex is Data:
  Rex{has: Bool, w: Bool, r: Bool, x: Bool, b: Bool}

type Decoded is Data:
  Decoded{len: Nat, instr: S.Instr}

type ModrmRes is Data:
  ModrmRes{reg: U32, op: S.Op, len: Nat, rest: List<&2, Word(8n)>}

type ImmRes is Data:
  ImmRes{val: Word(64n), len: Nat, rest: List<&2, Word(8n)>}

# Helpers
# -------

def If.maybe(~A: Data, c: Bool, t: Unit -> Maybe<&2, A>, f: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      f(Unit{})

def If.u32(c: Bool, t: U32, f: U32) -> U32:
  match c:
    case True{}:
      t
    case False{}:
      f

def Rex.none() -> Rex:
  Rex{False{}, False{}, False{}, False{}, False{}}

def Rex.bit(b: Bool) -> U32:
  If.u32(b, 8, 0)

def Rex.width(w: Bool) -> S.Width:
  match w:
    case True{}:
      S.Width.w64{}
    case False{}:
      S.Width.w32{}

def Bit.test(x: U32, mask: U32) -> Bool:
  U32.is_ne(U32.and(x, mask), 0)

def Cond.of(+n: U32) -> Maybe<&2, W.Cond>:
  If.maybe(~W.Cond, U32.is_eq(n, 4), u => Some{W.Cond.e{}}, u =>
  If.maybe(~W.Cond, U32.is_eq(n, 5), u => Some{W.Cond.ne{}}, u =>
  If.maybe(~W.Cond, U32.is_eq(n, 2), u => Some{W.Cond.b{}}, u =>
  If.maybe(~W.Cond, U32.is_eq(n, 6), u => Some{W.Cond.be{}}, u =>
  If.maybe(~W.Cond, U32.is_eq(n, 7), u => Some{W.Cond.a{}}, u =>
  If.maybe(~W.Cond, U32.is_eq(n, 3), u => Some{W.Cond.ae{}}, u =>
  If.maybe(~W.Cond, U32.is_eq(n, 12), u => Some{W.Cond.l{}}, u =>
  If.maybe(~W.Cond, U32.is_eq(n, 14), u => Some{W.Cond.le{}}, u =>
  If.maybe(~W.Cond, U32.is_eq(n, 15), u => Some{W.Cond.g{}}, u =>
  If.maybe(~W.Cond, U32.is_eq(n, 13), u => Some{W.Cond.ge{}}, u => None{}))))))))))

def Alu.of(+ext: U32) -> Maybe<&2, S.AluOp>:
  If.maybe(~S.AluOp, U32.is_eq(ext, 0), u => Some{S.AluOp.add{}}, u =>
  If.maybe(~S.AluOp, U32.is_eq(ext, 1), u => Some{S.AluOp.or{}}, u =>
  If.maybe(~S.AluOp, U32.is_eq(ext, 4), u => Some{S.AluOp.and{}}, u =>
  If.maybe(~S.AluOp, U32.is_eq(ext, 5), u => Some{S.AluOp.sub{}}, u =>
  If.maybe(~S.AluOp, U32.is_eq(ext, 6), u => Some{S.AluOp.xor{}}, u =>
  If.maybe(~S.AluOp, U32.is_eq(ext, 7), u => Some{S.AluOp.cmp{}}, u => None{}))))))

def Shift.of(+ext: U32) -> Maybe<&2, S.ShiftOp>:
  If.maybe(~S.ShiftOp, U32.is_eq(ext, 4), u => Some{S.ShiftOp.shl{}}, u =>
  If.maybe(~S.ShiftOp, U32.is_eq(ext, 5), u => Some{S.ShiftOp.shr{}}, u =>
  If.maybe(~S.ShiftOp, U32.is_eq(ext, 7), u => Some{S.ShiftOp.sar{}}, u => None{})))

# Immediate readers
# -----------------

def Read.imm8(bs: List<&2, Word(8n)>) -> Maybe<&2, ImmRes>:
  match bs:
    case Con{b0, rest}:
      Some{ImmRes{W.U64.sext8(b0), 1n, rest}}
    case Nil{}:
      None{}

def Read.u8(bs: List<&2, Word(8n)>) -> Maybe<&2, ImmRes>:
  match bs:
    case Con{b0, rest}:
      Some{ImmRes{W.U64.of_u8(b0), 1n, rest}}
    case Nil{}:
      None{}

def Read.imm32(bs: List<&2, Word(8n)>) -> Maybe<&2, ImmRes>:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, rest}}}}:
      Some{ImmRes{W.U64.sext32(W.U64.of_bytes4(b0, b1, b2, b3)), 4n, rest}}
    case _:
      None{}

def Read.u32(bs: List<&2, Word(8n)>) -> Maybe<&2, ImmRes>:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, rest}}}}:
      Some{ImmRes{Sd.Word.pad(32n, 32n, W.U64.of_bytes4(b0, b1, b2, b3)), 4n, rest}}
    case _:
      None{}

def Read.imm64(bs: List<&2, Word(8n)>) -> Maybe<&2, ImmRes>:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}:
      Some{ImmRes{W.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7), 8n, rest}}
    case _:
      None{}

# ModRM + SIB + displacement decoder
# ----------------------------------

def Scale.of(+ss: U32) -> U32:
  If.u32(U32.is_eq(ss, 0), 1,
  If.u32(U32.is_eq(ss, 1), 2,
  If.u32(U32.is_eq(ss, 2), 4, 8)))

def Modrm.with_disp(reg: U32, base: Maybe<&2, U32>, idx: Maybe<&2, U32>, scale: U32, used: Nat, m: Maybe<&2, ImmRes>) -> Maybe<&2, ModrmRes>:
  match m:
    case Some{ImmRes{v, l, rs}}:
      Some{ModrmRes{reg, S.Op.mem{S.Ea.mem{base, idx, scale, v}}, Nat.add(used, l), rs}}
    case None{}:
      None{}

def Modrm.disp(+reg: U32, +base: Maybe<&2, U32>, +idx: Maybe<&2, U32>, +scale: U32, +used: Nat, +md: U32, +bs: List<&2, Word(8n)>) -> Maybe<&2, ModrmRes>:
  If.maybe(~ModrmRes, U32.is_eq(md, 0),
    u => Some{ModrmRes{reg, S.Op.mem{S.Ea.mem{base, idx, scale, W.U64.zero()}}, used, bs}},
    u => If.maybe(~ModrmRes, U32.is_eq(md, 1),
      u => Modrm.with_disp(reg, base, idx, scale, used, Read.imm8(bs)),
      u => Modrm.with_disp(reg, base, idx, scale, used, Read.imm32(bs))))

def Modrm.sib(+reg: U32, +md: U32, rx: Bool, rb: Bool, bs: List<&2, Word(8n)>) -> Maybe<&2, ModrmRes>:
  match bs:
    case Nil{}:
      None{}
    case Con{sb, +rest}:
      +s = Sd.Byte.to_u32(sb)
      +ss = U32.shrn(s, 6n)
      +ix_low = U32.and(U32.shrn(s, 3n), 7)
      +bs_low = U32.and(s, 7)
      +ix_reg = U32.add(Rex.bit(rx), ix_low)
      +bs_reg = U32.add(Rex.bit(rb), bs_low)
      +idx: Maybe<&2, U32> = If.maybe(~U32, U32.is_eq(ix_reg, 4), u => None{}, u => Some{ix_reg})
      +scale = Scale.of(ss)
      If.maybe(~ModrmRes, Bool.and(U32.is_eq(md, 0), U32.is_eq(bs_low, 5)),
        u => Modrm.with_disp(reg, None{}, idx, scale, 2n, Read.imm32(rest)),
        u => Modrm.disp(reg, Some{bs_reg}, idx, scale, 2n, md, rest))

def Modrm.rip.of(reg: U32, m: Maybe<&2, ImmRes>) -> Maybe<&2, ModrmRes>:
  match m:
    case Some{ImmRes{v, l, rs}}:
      Some{ModrmRes{reg, S.Op.mem{S.Ea.rip{v}}, Nat.add(1n, l), rs}}
    case None{}:
      None{}

def Modrm.decode(rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, ModrmRes>:
  match rex bs:
    case Rex{_, _, +rr, +rx, +rb} Con{mb, +rest}:
      +m = Sd.Byte.to_u32(mb)
      +md = U32.shrn(m, 6n)
      +reg = U32.add(Rex.bit(rr), U32.and(U32.shrn(m, 3n), 7))
      +rm_low = U32.and(m, 7)
      +rm = U32.add(Rex.bit(rb), rm_low)
      If.maybe(~ModrmRes, U32.is_eq(md, 3),
        u => Some{ModrmRes{reg, S.Op.reg{rm}, 1n, rest}},
        u => If.maybe(~ModrmRes, U32.is_eq(rm_low, 4),
          u => Modrm.sib(reg, md, rx, rb, rest),
          u => If.maybe(~ModrmRes, Bool.and(U32.is_eq(md, 0), U32.is_eq(rm_low, 5)),
            u => Modrm.rip.of(reg, Read.imm32(rest)),
            u => Modrm.disp(reg, Some{rm}, None{}, 1, 1n, md, rest))))
    case _ Nil{}:
      None{}

# Unpacking combinators (avoiding matches inside lambdas)
# -------------------------------------------------------

def Finish.ok(+pre: Nat, +used: Nat, ins: S.Instr) -> Maybe<&2, Decoded>:
  +total = Nat.add(pre, used)
  If.maybe(~Decoded, Nat.is_le(total, 15n), u => Some{Decoded{total, ins}}, u => None{})

def With.modrm.of(m: Maybe<&2, ModrmRes>, f: U32 -> S.Op -> Nat -> List<&2, Word(8n)> -> Maybe<&2, Decoded>) -> Maybe<&2, Decoded>:
  match m:
    case Some{ModrmRes{reg, op, l, rs}}:
      f(reg, op, l, rs)
    case None{}:
      None{}

def With.modrm(rex: Rex, bs: List<&2, Word(8n)>, f: U32 -> S.Op -> Nat -> List<&2, Word(8n)> -> Maybe<&2, Decoded>) -> Maybe<&2, Decoded>:
  With.modrm.of(Modrm.decode(rex, bs), f)

def With.imm(pre: Nat, m: Maybe<&2, ImmRes>, f: Word(64n) -> Nat -> Maybe<&2, Decoded>) -> Maybe<&2, Decoded>:
  match m:
    case Some{ImmRes{v, l, _}}:
      f(v, Nat.add(pre, l))
    case None{}:
      None{}

# 2-byte 0F xx opcodes
# --------------------

def Decode.ext.cmov(+pre: Nat, rex: Rex, +cc_nib: U32, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match rex:
    case Rex{_, True{}, +rr, +rx, +rb}:
      Maybe.bind(&2, W.Cond, Decoded, Cond.of(cc_nib), cc =>
        With.modrm(Rex{True{}, True{}, rr, rx, rb}, bs, reg => op => l => rs => Finish.ok(pre, l, S.Instr.cmov{cc, reg, op})))
    case _:
      None{}

def Decode.ext.jcc(+pre: Nat, +cc_nib: U32, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  Maybe.bind(&2, W.Cond, Decoded, Cond.of(cc_nib), cc =>
    With.imm(pre, Read.imm32(bs), v => l => Finish.ok(0n, l, S.Instr.jcc_rel{cc, v})))

def Decode.ext.setcc(+pre: Nat, rex: Rex, +cc_nib: U32, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  Maybe.bind(&2, W.Cond, Decoded, Cond.of(cc_nib), cc =>
    With.modrm(rex, bs, reg => op => l => rs => Finish.ok(pre, l, S.Instr.setcc{cc, op})))

def Decode.ext.imul(+pre: Nat, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match rex:
    case Rex{+h, +w, +rr, +rx, +rb}:
      With.modrm(Rex{h, w, rr, rx, rb}, bs, reg => op => l => rs => Finish.ok(pre, l, S.Instr.imul2{Rex.width(w), reg, op}))

def Decode.ext.movzx8(+pre: Nat, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match rex:
    case Rex{+h, +w, +rr, +rx, +rb}:
      With.modrm(Rex{h, w, rr, rx, rb}, bs, reg => op => l => rs => Finish.ok(pre, l, S.Instr.movzx8{Rex.width(w), reg, op}))

def Decode.ext(+pre: Nat, +rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match bs:
    case Nil{}:
      None{}
    case Con{b2, +rest}:
      +op2 = Sd.Byte.to_u32(b2)
      +p = Nat.add(pre, 1n)
      If.maybe(~Decoded, U32.is_eq(op2, 5), u => Finish.ok(p, 0n, S.Instr.syscall{}), u =>
      If.maybe(~Decoded, U32.is_eq(op2, 11), u => Finish.ok(p, 0n, S.Instr.ud2{}), u =>
      If.maybe(~Decoded, U32.is_eq(op2, 175), u => Decode.ext.imul(p, rex, rest), u =>
      If.maybe(~Decoded, U32.is_eq(op2, 182), u => Decode.ext.movzx8(p, rex, rest), u =>
      If.maybe(~Decoded, Bool.and(U32.is_ge(op2, 64), U32.is_le(op2, 79)), u => Decode.ext.cmov(p, rex, U32.sub(op2, 64), rest), u =>
      If.maybe(~Decoded, Bool.and(U32.is_ge(op2, 128), U32.is_le(op2, 143)), u => Decode.ext.jcc(p, U32.sub(op2, 128), rest), u =>
      If.maybe(~Decoded, Bool.and(U32.is_ge(op2, 144), U32.is_le(op2, 159)), u => Decode.ext.setcc(p, rex, U32.sub(op2, 144), rest), u =>
      None{})))))))

# 1-byte opcodes
# --------------

def Decode.alu_rm_r(+pre: Nat, op: S.AluOp, w: S.Width, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  With.modrm(rex, bs, reg => rm => l => rs => Finish.ok(pre, l, S.Instr.alu{op, w, rm, S.Op.reg{reg}}))

def Decode.alu_r_rm(+pre: Nat, op: S.AluOp, w: S.Width, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  With.modrm(rex, bs, reg => rm => l => rs => Finish.ok(pre, l, S.Instr.alu{op, w, S.Op.reg{reg}, rm}))

def Decode.alu_imm.read(is_imm8: Bool, rs: List<&2, Word(8n)>) -> Maybe<&2, ImmRes>:
  match is_imm8:
    case True{}:
      Read.imm8(rs)
    case False{}:
      Read.imm32(rs)

def Decode.alu_imm(+pre: Nat, w: S.Width, is_imm8: Bool, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  With.modrm(rex, bs, reg => rm => l => rs =>
    Maybe.bind(&2, S.AluOp, Decoded, Alu.of(U32.and(reg, 7)), aop =>
      With.imm(Nat.add(pre, l), Decode.alu_imm.read(is_imm8, rs),
        v => tot => Finish.ok(0n, tot, S.Instr.alu_imm{aop, w, rm, v}))))

def Decode.mov_rm_r(+pre: Nat, w: S.Width, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  With.modrm(rex, bs, reg => rm => l => rs => Finish.ok(pre, l, S.Instr.mov{w, rm, S.Op.reg{reg}}))

def Decode.mov_r_rm(+pre: Nat, w: S.Width, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  With.modrm(rex, bs, reg => rm => l => rs => Finish.ok(pre, l, S.Instr.mov{w, S.Op.reg{reg}, rm}))

def Decode.mov_rm_imm(+pre: Nat, w: S.Width, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  With.modrm(rex, bs, reg => rm => l => rs =>
    If.maybe(~Decoded, U32.is_eq(U32.and(reg, 7), 0),
      u => With.imm(Nat.add(pre, l), Read.imm32(rs), v => tot => Finish.ok(0n, tot, S.Instr.mov_imm{w, rm, v})),
      u => None{}))

def Decode.mov_r_imm(+pre: Nat, rw: Bool, rb: Bool, +reg_low: U32, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match rw:
    case True{}:
      +reg = U32.add(Rex.bit(rb), reg_low)
      With.imm(pre, Read.imm64(bs), v => tot => Finish.ok(0n, tot, S.Instr.mov_imm{S.Width.w64{}, S.Op.reg{reg}, v}))
    case False{}:
      +reg = U32.add(Rex.bit(rb), reg_low)
      With.imm(pre, Read.u32(bs), v => tot => Finish.ok(0n, tot, S.Instr.mov_imm{S.Width.w32{}, S.Op.reg{reg}, v}))

def Decode.lea.op(pre: Nat, reg: U32, op: S.Op, l: Nat) -> Maybe<&2, Decoded>:
  match op:
    case S.Op.mem{ea}:
      Finish.ok(pre, l, S.Instr.lea{reg, ea})
    case S.Op.reg{_}:
      None{}

def Decode.lea(+pre: Nat, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match rex:
    case Rex{_, True{}, +rr, +rx, +rb}:
      With.modrm(Rex{True{}, True{}, rr, rx, rb}, bs, reg => op => l => rs => Decode.lea.op(pre, reg, op, l))
    case _:
      None{}

def Decode.movsxd(+pre: Nat, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match rex:
    case Rex{_, True{}, +rr, +rx, +rb}:
      With.modrm(Rex{True{}, True{}, rr, rx, rb}, bs, reg => rm => l => rs => Finish.ok(pre, l, S.Instr.movsxd{reg, rm}))
    case _:
      None{}

def Decode.shift_imm(+pre: Nat, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match rex:
    case Rex{+h, +w, +rr, +rx, +rb}:
      With.modrm(Rex{h, w, rr, rx, rb}, bs, reg => rm => l => rs =>
        Maybe.bind(&2, S.ShiftOp, Decoded, Shift.of(U32.and(reg, 7)), sop =>
          With.imm(Nat.add(pre, l), Read.u8(rs), v => tot => Finish.ok(0n, tot, S.Instr.shift_imm{Rex.width(w), sop, rm, U32.from_nat(Word.to_nat(64n, v))}))))

def Decode.shift_cl(+pre: Nat, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match rex:
    case Rex{+h, +w, +rr, +rx, +rb}:
      With.modrm(Rex{h, w, rr, rx, rb}, bs, reg => rm => l => rs =>
        Maybe.bind(&2, S.ShiftOp, Decoded, Shift.of(U32.and(reg, 7)), sop =>
          Finish.ok(pre, l, S.Instr.shift_cl{Rex.width(w), sop, rm})))

def Decode.f7.ext(+pre: Nat, +ext: U32, +rm: S.Op, +l: Nat) -> Maybe<&2, Decoded>:
  If.maybe(~Decoded, U32.is_eq(ext, 6), u => Finish.ok(pre, l, S.Instr.div{False{}, rm}), u =>
  If.maybe(~Decoded, U32.is_eq(ext, 7), u => Finish.ok(pre, l, S.Instr.div{True{}, rm}), u => None{}))

def Decode.f7(+pre: Nat, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match rex:
    case Rex{_, True{}, +rr, +rx, +rb}:
      With.modrm(Rex{True{}, True{}, rr, rx, rb}, bs, reg => rm => l => rs => Decode.f7.ext(pre, U32.and(reg, 7), rm, l))
    case _:
      None{}

def Decode.ff.ext(+pre: Nat, w: Bool, +ext: U32, +rm: S.Op, +l: Nat) -> Maybe<&2, Decoded>:
  If.maybe(~Decoded, Bool.and(w, U32.is_eq(ext, 0)), u => Finish.ok(pre, l, S.Instr.inc{rm}), u =>
  If.maybe(~Decoded, U32.is_eq(ext, 2), u => Finish.ok(pre, l, S.Instr.call_rm{rm}), u =>
  If.maybe(~Decoded, U32.is_eq(ext, 4), u => Finish.ok(pre, l, S.Instr.jmp_rm{rm}), u => None{})))

def Decode.ff(+pre: Nat, rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match rex:
    case Rex{+h, +w, +rr, +rx, +rb}:
      With.modrm(Rex{h, w, rr, rx, rb}, bs, reg => rm => l => rs => Decode.ff.ext(pre, w, U32.and(reg, 7), rm, l))

def Decode.jcc8(+pre: Nat, +cc_nib: U32, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  Maybe.bind(&2, W.Cond, Decoded, Cond.of(cc_nib), cc =>
    With.imm(pre, Read.imm8(bs), v => tot => Finish.ok(0n, tot, S.Instr.jcc_rel{cc, v})))

def Decode.op(+pre: Nat, rex: Rex, +op: U32, +bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match rex:
    case Rex{+h, +w, +rr, +rx, +rb}:
      +rx0: Rex = Rex{h, w, rr, rx, rb}
      +wd = Rex.width(w)
      If.maybe(~Decoded, U32.is_eq(op, 15), u => Decode.ext(pre, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 1), u => Decode.alu_rm_r(pre, S.AluOp.add{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 3), u => Decode.alu_r_rm(pre, S.AluOp.add{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 9), u => Decode.alu_rm_r(pre, S.AluOp.or{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 11), u => Decode.alu_r_rm(pre, S.AluOp.or{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 33), u => Decode.alu_rm_r(pre, S.AluOp.and{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 35), u => Decode.alu_r_rm(pre, S.AluOp.and{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 41), u => Decode.alu_rm_r(pre, S.AluOp.sub{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 43), u => Decode.alu_r_rm(pre, S.AluOp.sub{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 49), u => Decode.alu_rm_r(pre, S.AluOp.xor{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 51), u => Decode.alu_r_rm(pre, S.AluOp.xor{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 57), u => Decode.alu_rm_r(pre, S.AluOp.cmp{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 59), u => Decode.alu_r_rm(pre, S.AluOp.cmp{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 61), u => With.imm(pre, Read.imm32(bs), v => tot => Finish.ok(0n, tot, S.Instr.alu_imm{S.AluOp.cmp{}, wd, S.Op.reg{0}, v})), u =>
      If.maybe(~Decoded, Bool.and(U32.is_ge(op, 80), U32.is_le(op, 87)), u => Finish.ok(pre, 0n, S.Instr.push{U32.add(Rex.bit(rb), U32.sub(op, 80))}), u =>
      If.maybe(~Decoded, Bool.and(U32.is_ge(op, 88), U32.is_le(op, 95)), u => Finish.ok(pre, 0n, S.Instr.pop{U32.add(Rex.bit(rb), U32.sub(op, 88))}), u =>
      If.maybe(~Decoded, U32.is_eq(op, 99), u => Decode.movsxd(pre, rx0, bs), u =>
      If.maybe(~Decoded, Bool.and(U32.is_ge(op, 112), U32.is_le(op, 127)), u => Decode.jcc8(pre, U32.sub(op, 112), bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 129), u => Decode.alu_imm(pre, wd, False{}, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 131), u => Decode.alu_imm(pre, wd, True{}, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 133), u => Decode.alu_rm_r(pre, S.AluOp.test{}, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 136), u => Decode.mov_rm_r(pre, S.Width.w8{}, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 137), u => Decode.mov_rm_r(pre, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 138), u => Decode.mov_r_rm(pre, S.Width.w8{}, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 139), u => Decode.mov_r_rm(pre, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 141), u => Decode.lea(pre, rx0, bs), u =>
      If.maybe(~Decoded, Bool.and(w, U32.is_eq(op, 153)), u => Finish.ok(pre, 0n, S.Instr.cqo{}), u =>
      If.maybe(~Decoded, Bool.and(U32.is_ge(op, 184), U32.is_le(op, 191)), u => Decode.mov_r_imm(pre, w, rb, U32.sub(op, 184), bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 193), u => Decode.shift_imm(pre, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 195), u => Finish.ok(pre, 0n, S.Instr.ret{}), u =>
      If.maybe(~Decoded, U32.is_eq(op, 199), u => Decode.mov_rm_imm(pre, wd, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 211), u => Decode.shift_cl(pre, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 232), u => With.imm(pre, Read.imm32(bs), v => tot => Finish.ok(0n, tot, S.Instr.call_rel{v})), u =>
      If.maybe(~Decoded, U32.is_eq(op, 233), u => With.imm(pre, Read.imm32(bs), v => tot => Finish.ok(0n, tot, S.Instr.jmp_rel{v})), u =>
      If.maybe(~Decoded, U32.is_eq(op, 235), u => With.imm(pre, Read.imm8(bs), v => tot => Finish.ok(0n, tot, S.Instr.jmp_rel{v})), u =>
      If.maybe(~Decoded, U32.is_eq(op, 247), u => Decode.f7(pre, rx0, bs), u =>
      If.maybe(~Decoded, U32.is_eq(op, 255), u => Decode.ff(pre, rx0, bs), u =>
      None{})))))))))))))))))))))))))))))))))))))

def Decode.after_rex(rex: Rex, bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match bs:
    case Nil{}:
      None{}
    case Con{b, rest}:
      Decode.op(2n, rex, Sd.Byte.to_u32(b), rest)

def Decode.bytes(bs: List<&2, Word(8n)>) -> Maybe<&2, Decoded>:
  match bs:
    case Nil{}:
      None{}
    case Con{b0, +rest}:
      +x = Sd.Byte.to_u32(b0)
      If.maybe(~Decoded, Bool.and(U32.is_ge(x, 64), U32.is_le(x, 79)),
        u => Decode.after_rex(Rex{True{}, Bit.test(x, 8), Bit.test(x, 4), Bit.test(x, 2), Bit.test(x, 1)}, rest),
        u => Decode.op(1n, Rex.none(), x, rest))

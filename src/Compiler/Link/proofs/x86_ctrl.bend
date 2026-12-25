# Link: X86 control flow & grow stubs (Out.jmp, Out.je, branch test, __grow, __flat_grow)
# =======================================================================================
#
# Proves:
# 1. Control-flow branches: step.lea_rip_r11, step.jmp_r11, step.jne_rel8_23,
#    step.out_jmp, step.out_je, step.branch_test (for Em.Instr.if and Em.Instr.when)
# 2. __grow & __flat_grow runtime stubs + Em.Instr.grow{} & Em.Instr.flat_grow{}
#    matching Wasm.grow32 bit-for-bit

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../Wasm/shared/exec.bend as Ex
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/syntax.bend as XS
import ../../../X86/shared/decode.bend as XD
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/exec.bend as XE
import ../../../X86/shared/elf.bend as XEl
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/x86/word.bend as X
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/step.bend as XSt
import ../../shared/x86/decode.bend as Dc
import ../../shared/x86/elf_num.bend as En
import ./x86_emit.bend as Xe
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc
import ./x86_op.bend as Op
import ./x86_instr.bend as In

def Bs() -> Data:
  List<&2, Word(8n)>

# 1. Control-flow micro-steps & Out.jmp / Out.je / branch test
# ------------------------------------------------------------

# 4C 8D 1D 10 00 00 00: lea r11, [rip+16] (7B -> r11 = rip + 23, rip' = rip + 7)
def step.lea_rip_r11_16(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o), Xe.pure.bytes([76, 141, 29, 16, 0, 0, 0])),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), 11,
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(23n))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(7n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(76),
    [Sd.Byte.from_u32(141), Sd.Byte.from_u32(29), Sd.Byte.from_u32(16), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0)],
    8n, 7n, XS.Instr.lea{11, XS.Ea.rip{XW.U64.from_nat(16n)}}, {==}, cs, hc, +tail => {==})
  +eaddr: {Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(16n)) == Word.add(64n, rip, XW.U64.from_nat(23n)) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(16n)),
      Word.add(64n, rip1, XW.U64.from_nat(16n)), Word.add(64n, rip, XW.U64.from_nat(23n)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(16n)), XE.Regs.rip(rs1), rip1, Mc.regs.rip.set_rip(rs, rip1)),
      Mc.add.rip.assoc(rip, 7n, 16n))
  +rs2_raw = XE.Regs.set(rs1, 11, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(16n)))
  +rs2 = XE.Regs.set(rs1, 11, Word.add(64n, rip, XW.U64.from_nat(23n)))
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs2_raw)},
      XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs2_raw), Mc.StateOf(e, rs2, xbytes, bits),
        Equal.trans(XE.State, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs2_raw),
          Mc.StateOf(e, rs2_raw, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits),
          Mc.state.with_r(e, rs, rs2_raw, xbytes, bits),
          Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set(rs1, 11, z), xbytes, bits),
            Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(16n)), Word.add(64n, rip, XW.U64.from_nat(23n)), eaddr))))
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), e2)

# 4C 8D 1D 04 00 00 00: lea r11, [rip+4] (7B -> r11 = rip + 11, rip' = rip + 7)
def step.lea_rip_r11_4(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0], o), Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0])),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), 11,
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(7n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(76),
    [Sd.Byte.from_u32(141), Sd.Byte.from_u32(29), Sd.Byte.from_u32(4), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0)],
    8n, 7n, XS.Instr.lea{11, XS.Ea.rip{XW.U64.from_nat(4n)}}, {==}, cs, hc, +tail => {==})
  +eaddr: {Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)) == Word.add(64n, rip, XW.U64.from_nat(11n)) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)),
      Word.add(64n, rip1, XW.U64.from_nat(4n)), Word.add(64n, rip, XW.U64.from_nat(11n)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs1), rip1, Mc.regs.rip.set_rip(rs, rip1)),
      Mc.add.rip.assoc(rip, 7n, 4n))
  +rs2_raw = XE.Regs.set(rs1, 11, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)))
  +rs2 = XE.Regs.set(rs1, 11, Word.add(64n, rip, XW.U64.from_nat(11n)))
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs2_raw)},
      XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs2_raw), Mc.StateOf(e, rs2, xbytes, bits),
        Equal.trans(XE.State, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs2_raw),
          Mc.StateOf(e, rs2_raw, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits),
          Mc.state.with_r(e, rs, rs2_raw, xbytes, bits),
          Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set(rs1, 11, z), xbytes, bits),
            Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n)), Word.add(64n, rip, XW.U64.from_nat(11n)), eaddr))))
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), e2)

# 41 FF E3: jmp r11 (3B -> rip' = XE.Regs.get(rs, 11))
def step.jmp_r11(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Out.bytes([65, 255, 227], o), Xe.pure.bytes([65, 255, 227])),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, XE.Regs.get(rs, 11)), xbytes, bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(65), [Sd.Byte.from_u32(255), Sd.Byte.from_u32(227)],
    12n, 3n, XS.Instr.jmp_rm{XS.Op.reg{11}}, {==}, cs, hc, +tail => {==})
  +ers: {XE.Regs.set_rip(rs1, XE.Regs.get(rs1, 11)) == XE.Regs.set_rip(rs, XE.Regs.get(rs, 11)) : XE.Regs} =
    Equal.trans(XE.Regs, XE.Regs.set_rip(rs1, XE.Regs.get(rs1, 11)), XE.Regs.set_rip(rs1, XE.Regs.get(rs, 11)),
      XE.Regs.set_rip(rs, XE.Regs.get(rs, 11)),
      Equal.cong(Word(64n), XE.Regs, z => XE.Regs.set_rip(rs1, z), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, rip1)),
      Mc.regs.set_rip.set_rip(rs, rip1, XE.Regs.get(rs, 11)))
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, XE.Regs.get(rs, 11)), xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs1, XE.Regs.get(rs1, 11)))},
      XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, XE.Regs.get(rs, 11)), xbytes, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs1, XE.Regs.get(rs1, 11))),
        Mc.StateOf(e, XE.Regs.set_rip(rs, XE.Regs.get(rs, 11)), xbytes, bits),
        Equal.trans(XE.State,
          XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs1, XE.Regs.get(rs1, 11))),
          Mc.StateOf(e, XE.Regs.set_rip(rs1, XE.Regs.get(rs1, 11)), xbytes, bits),
          Mc.StateOf(e, XE.Regs.set_rip(rs, XE.Regs.get(rs, 11)), xbytes, bits),
          Mc.state.with_r(e, rs, XE.Regs.set_rip(rs1, XE.Regs.get(rs1, 11)), xbytes, bits),
          Equal.cong(XE.Regs, XE.State, z => Mc.StateOf(e, z, xbytes, bits),
            XE.Regs.set_rip(rs1, XE.Regs.get(rs1, 11)), XE.Regs.set_rip(rs, XE.Regs.get(rs, 11)), ers))))
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, XE.Regs.set_rip(rs, XE.Regs.get(rs, 11)), xbytes, bits), e2)

def cond.ne.of_e(fl: XW.Flags, b: Bool, h: {XW.Cond.holds(XW.Cond.e{}, fl) == b : Bool}) ->
  {XW.Cond.holds(XW.Cond.ne{}, fl) == Bool.not(b) : Bool}:
  match fl h:
    case XW.Flags{zf, _, _, _} h0: Equal.cong(Bool, Bool, z => Bool.not(z), zf, b, h0)

def dec.op.add(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(1)), bs) ==
   XD.Decode.alu_rm_r(pre, XS.AluOp.add{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

# 75 17: jne +23 (2B -> rip + 25 if zf == False, rip + 2 if zf == True)
def step.jne_rel8_23.if(zf: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ezf: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)) == zf : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Out.bytes([117, 23], o), Xe.pure.bytes([117, 23])),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Bool.pick(Nat, zf, 2n, 25n)))), xbytes, bits)):
  match zf ezf:
    case True{} ezf_t:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xbytes, bits,
        Sd.Byte.from_u32(117), [Sd.Byte.from_u32(23)],
        13n, 2n, XS.Instr.jcc_rel{XW.Cond.ne{}, XW.U64.from_nat(23n)}, {==}, cs, hc, +tail => {==})
      +efl: {XE.Regs.flags(rs1) == XE.Regs.flags(rs) : XW.Flags} = St.regs.flags.set_rip(rs, rip1)
      +ec_t: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)) == False{} : Bool} =
        (%Equal.sym(XW.Flags, XE.Regs.flags(rs1), XE.Regs.flags(rs), efl) : {XW.Cond.holds(XW.Cond.ne{}, _) == False{} : Bool};
         cond.ne.of_e(XE.Regs.flags(rs), True{}, ezf_t))
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs1, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(23n)),
          XE.Step.next{Mc.StateOf(e, rs1, xbytes, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), False{}, ec_t) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(23n)) == XE.Step.next{Mc.StateOf(e, rs1, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs1), Mc.StateOf(e, rs1, xbytes, bits), Mc.state.with_r(e, rs, rs1, xbytes, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), e2)
    case False{} ezf_f:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xbytes, bits,
        Sd.Byte.from_u32(117), [Sd.Byte.from_u32(23)],
        13n, 2n, XS.Instr.jcc_rel{XW.Cond.ne{}, XW.U64.from_nat(23n)}, {==}, cs, hc, +tail => {==})
      +efl: {XE.Regs.flags(rs1) == XE.Regs.flags(rs) : XW.Flags} = St.regs.flags.set_rip(rs, rip1)
      +ec_f: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)) == True{} : Bool} =
        (%Equal.sym(XW.Flags, XE.Regs.flags(rs1), XE.Regs.flags(rs), efl) : {XW.Cond.holds(XW.Cond.ne{}, _) == True{} : Bool};
         cond.ne.of_e(XE.Regs.flags(rs), False{}, ezf_f))
      +rip2 = Word.add(64n, rip, XW.U64.from_nat(25n))
      +erip2: {Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n)) == rip2 : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n)), Word.add(64n, rip1, XW.U64.from_nat(23n)), rip2,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(23n)), XE.Regs.rip(rs1), rip1, Mc.regs.rip.set_rip(rs, rip1)),
          Mc.add.rip.assoc(rip, 2n, 23n))
      +ers2: {XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n))) == XE.Regs.set_rip(rs, rip2) : XE.Regs} =
        Equal.trans(XE.Regs, XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n))), XE.Regs.set_rip(rs1, rip2), XE.Regs.set_rip(rs, rip2),
          Equal.cong(Word(64n), XE.Regs, z => XE.Regs.set_rip(rs1, z), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n)), rip2, erip2),
          Mc.regs.set_rip.set_rip(rs, rip1, rip2))
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(23n)),
          XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), True{}, ec_f) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(23n)) == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
             XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n)))),
             Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits),
             Equal.trans(XE.State,
               XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n)))),
               Mc.StateOf(e, XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n))), xbytes, bits),
               Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits),
               Mc.state.with_r(e, rs, XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n))), xbytes, bits),
               Equal.cong(XE.Regs, XE.State, z => Mc.StateOf(e, z, xbytes, bits),
                 XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n))), XE.Regs.set_rip(rs, rip2), ers2)))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits), e2)

# Far-jump core (23B): lea r11, [rip+16]; mov rbx, off; add r11, rbx; jmp r11
def BranchOk(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +target: Word(64n), +stk: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 5n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)),
    K.P2({XE.Regs.rip(rs2) == target : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
         Iv.StackRel(rs2, xbytes, rbp, ctx, stk))))))>>

def FarJmpOk(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +target: Word(64n), +stk: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2(XSt.Steps(4n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)),
    K.P2({XE.Regs.rip(rs2) == target : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
         Iv.StackRel(rs2, xbytes, rbp, ctx, stk))))>

def use_far_jmp(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +target: Word(64n), +stk: List<&2, Sx.Wasm.Value>,
  -R: Data, p: FarJmpOk(e, rs, xbytes, bits, rsp, rbp, ctx, target, stk),
  f: @+rs2: XE.Regs -> XSt.Steps(4n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)) ->
    {XE.Regs.rip(rs2) == target : Word(64n)} -> Iv.PinnedRegs(rs2, rsp, rbp) -> Iv.StackRel(rs2, xbytes, rbp, ctx, stk) -> R) -> R:
  (+rs2, (hs, (erip, (hp, hstk)))) = p
  f(rs2, hs, erip, hp, hstk)

def far_jmp.bs(+off: Nat) -> Bs():
  Xe.pure.bs(
    o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o))),
    Xe.pure.then(o => Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o),
      o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o)),
      Xe.pure.bytes([76, 141, 29, 16, 0, 0, 0]),
      Xe.pure.then(o => Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o), o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], o),
        Xe.pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off)), Xe.pure.bytes([73, 1, 219, 65, 255, 227]))))

def step.far_jmp(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +off: Nat, +stk: List<&2, Sx.Wasm.Value>,
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(far_jmp.bs(off), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  FarJmpOk(e, rs, xbytes, bits, rsp, rbp, ctx, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(23n)), XW.U64.from_nat(off)), stk):
  +rip0 = XE.Regs.rip(rs)
  +bs1 = Xe.pure.bs(o => Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o), Xe.pure.bytes([76, 141, 29, 16, 0, 0, 0]))
  +bs2 = Xe.pure.bs(o => Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o), Xe.pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off)))
  +bs3 = Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3))
  +bs4 = Xe.pure.bs(o => Ob.Out.bytes([65, 255, 227], o), Xe.pure.bytes([65, 255, 227]))
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(7n))
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(10n))
  +eb1: {far_jmp.bs(off) == K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))) : Bs()} = {==}
  +hcs = In.code_span.split4(far_jmp.bs(off), bs1, bs2, bs3, bs4, eb1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +rip12 = Word.add(64n, rip0, XW.U64.from_nat(17n))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(3n))))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(3n))))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(3n)))), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(3n)))), hcs234)
  +hc3 = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(3n))), hcs34)
  +hc4 = Op.p2.snd(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(3n))), hcs34)
  # Step 1: lea r11, [rip+16]
  +hs1 = step.lea_rip_r11_16(e, rs, xbytes, bits, cs, hc1)
  +rs1_r = XE.Regs.set_rip(rs, rip1)
  +rs1 = XE.Regs.set(rs1_r, 11, Word.add(64n, rip0, XW.U64.from_nat(23n)))
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set(rs1_r, 11, Word.add(64n, rip0, XW.U64.from_nat(23n)), {==}), Mc.regs.rip.set_rip(rs, rip1))
  +er11_1: {XE.Regs.get(rs1, 11) == Word.add(64n, rip0, XW.U64.from_nat(23n)) : Word(64n)} =
    St.regs.get.set.eq(rs1_r, 11, Word.add(64n, rip0, XW.U64.from_nat(23n)), {==})
  +hp1 = Iv.pinned.set_reg_other(rs1_r, rsp, rbp, 11, Word.add(64n, rip0, XW.U64.from_nat(23n)), Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +hstk1 = Op.stack_rel.set_reserved(rs1_r, xbytes, rbp, ctx, stk, 11, Word.add(64n, rip0, XW.U64.from_nat(23n)), {==}, {==}, Op.stack_rel.set_rip(rs, xbytes, rbp, ctx, stk, rip1, hstk))
  # Step 2: mov rbx, imm64(off)
  +hs2 = Mc.step.imm64(e, rs1, xbytes, bits, 3, U32.from_nat(off), Ob.Nat.hi32(off), {==}, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2))
  +rip2_raw = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(10n))
  +rs2_r = XE.Regs.set_rip(rs1, rip2_raw)
  +w_off = H.W64(Ob.Nat.hi32(off), U32.from_nat(off))
  +rs2 = XE.Regs.set(rs2_r, 3, w_off)
  +erip2: {XE.Regs.rip(rs2) == rip12 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, rip12,
      Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2_raw, rip2,
        Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs2_r), rip2_raw, St.regs.rip.set(rs2_r, 3, w_off, {==}), Mc.regs.rip.set_rip(rs1, rip2_raw)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(10n)), XE.Regs.rip(rs1), rip1, erip1)),
      Mc.add.rip.assoc(rip0, 7n, 10n))
  +er11_2: {XE.Regs.get(rs2, 11) == Word.add(64n, rip0, XW.U64.from_nat(23n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 11), XE.Regs.get(rs2_r, 11), Word.add(64n, rip0, XW.U64.from_nat(23n)),
      St.regs.get.set.ne(rs2_r, 3, 11, w_off, {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs2_r, 11), XE.Regs.get(rs1, 11), Word.add(64n, rip0, XW.U64.from_nat(23n)),
        St.regs.get.set_rip(rs1, 11, rip2_raw), er11_1))
  +er3_2: {XE.Regs.get(rs2, 3) == XW.U64.from_nat(off) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 3), w_off, XW.U64.from_nat(off), St.regs.get.set.eq(rs2_r, 3, w_off, {==}), En.hi32.cat(off))
  +hp2 = Iv.pinned.set_reg_other(rs2_r, rsp, rbp, 3, w_off, Iv.pinned.set_rip(rs1, rsp, rbp, rip2_raw, hp1), {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +hstk2 = Op.stack_rel.set_reserved(rs2_r, xbytes, rbp, ctx, stk, 3, w_off, {==}, {==}, Op.stack_rel.set_rip(rs1, xbytes, rbp, ctx, stk, rip2_raw, hstk1))
  # Step 3: add r11, rbx
  +rip3_raw = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(3n))
  +rs3_r = XE.Regs.set_rip(rs2, rip3_raw)
  +sum3 = Word.add(64n, XE.Regs.get(rs2, 11), XE.Regs.get(rs2, 3))
  +fl3 = XW.Flags.add(64n, XE.Regs.get(rs2, 11), XE.Regs.get(rs2, 3), sum3)
  +hs3 = Op.step.alu64.w(e, rs2, xbytes, bits, 1, XS.AluOp.add{}, 11, 3, sum3, fl3, dec.op.add, {==}, {==}, {==}, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip12, erip2) : Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3))
  +rs3_f = XE.Regs.set_flags(rs3_r, fl3)
  +rs3 = XE.Regs.set(rs3_f, 11, sum3)
  +rip123 = Word.add(64n, rip12, XW.U64.from_nat(3n))
  +erip3: {XE.Regs.rip(rs3) == rip123 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3_raw, rip123,
      Equal.trans(Word(64n), XE.Regs.rip(rs3), XE.Regs.rip(rs3_f), rip3_raw, St.regs.rip.set(rs3_f, 11, sum3, {==}),
        Equal.trans(Word(64n), XE.Regs.rip(rs3_f), XE.Regs.rip(rs3_r), rip3_raw, St.regs.rip.set_flags(rs3_r, fl3), Mc.regs.rip.set_rip(rs2, rip3_raw))),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs2), rip12, erip2))
  +target = Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(23n)), XW.U64.from_nat(off))
  +er11_3: {XE.Regs.get(rs3, 11) == target : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3, 11), sum3, target, St.regs.get.set.eq(rs3_f, 11, sum3, {==}),
      (%Equal.sym(Word(64n), XE.Regs.get(rs2, 11), Word.add(64n, rip0, XW.U64.from_nat(23n)), er11_2) : {Word.add(64n, _, XE.Regs.get(rs2, 3)) == target : Word(64n)};
       %Equal.sym(Word(64n), XE.Regs.get(rs2, 3), XW.U64.from_nat(off), er3_2) : {Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(23n)), _) == target : Word(64n)}; {==}))
  +hp3 = Iv.pinned.set_reg_other(rs3_f, rsp, rbp, 11, sum3, Iv.pinned.set_flags(rs3_r, rsp, rbp, fl3, Iv.pinned.set_rip(rs2, rsp, rbp, rip3_raw, hp2)), {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +hstk3 = Op.stack_rel.set_reserved(rs3_f, xbytes, rbp, ctx, stk, 11, sum3, {==}, {==},
    Op.stack_rel.set_flags(rs3_r, xbytes, rbp, ctx, stk, fl3, Op.stack_rel.set_rip(rs2, xbytes, rbp, ctx, stk, rip3_raw, hstk2)))
  # Step 4: jmp r11
  +hs4 = step.jmp_r11(e, rs3, xbytes, bits, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip123, erip3) : Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4))
  +rs4 = XE.Regs.set_rip(rs3, XE.Regs.get(rs3, 11))
  +hs12 = XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), hs1, hs2)
  +hs13 = XSt.steps.trans(2n, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), hs12, hs3)
  +hs14 = XSt.steps.trans(3n, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits), hs13, hs4)
  (rs4, (hs14,
    (Equal.trans(Word(64n), XE.Regs.rip(rs4), XE.Regs.get(rs3, 11), target, Mc.regs.rip.set_rip(rs3, XE.Regs.get(rs3, 11)), er11_3),
    (Iv.pinned.set_rip(rs3, rsp, rbp, XE.Regs.get(rs3, 11), hp3),
     Op.stack_rel.set_rip(rs3, xbytes, rbp, ctx, stk, XE.Regs.get(rs3, 11), hstk3)))))

# Helper: when Ob.Jmp.short(off) == True{}, sext32(H.bits(U32.from_nat(off))) == XW.U64.from_nat(off)
def and.l(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a h:
    case True{} _:
      {==}
    case False{} hf:
      K.ff({False{} == True{} : Bool}, hf)

def and.r(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a h:
    case True{} ht:
      ht
    case False{} hf:
      K.ff({b == True{} : Bool}, hf)

def sext32.from_nat.short(+off: Nat, +hlt: {Ob.Jmp.short(off) == True{} : Bool}) ->
  {XW.U64.sext32(H.bits(U32.from_nat(off))) == XW.U64.from_nat(off) : Word(64n)}:
  +hhi = and.l(U32.is_eq(Ob.Nat.hi32(off), 0), U32.is_lt(U32.from_nat(off), 2147483648), hlt)
  +hlo = and.r(U32.is_eq(Ob.Nat.hi32(off), 0), U32.is_lt(U32.from_nat(off), 2147483648), hlt)
  +ehi = Q.eq.of(Ob.Nat.hi32(off), 0, hhi)
  Equal.trans(Word(64n), XW.U64.sext32(H.bits(U32.from_nat(off))), H.W64(0, U32.from_nat(off)), XW.U64.from_nat(off),
    In.sext32.pos(U32.from_nat(off), hlo),
    Equal.trans(Word(64n), H.W64(0, U32.from_nat(off)), H.W64(Ob.Nat.hi32(off), U32.from_nat(off)), XW.U64.from_nat(off),
      Equal.cong(U32, Word(64n), z => H.W64(z, U32.from_nat(off)), 0, Ob.Nat.hi32(off), Equal.sym(U32, Ob.Nat.hi32(off), 0, ehi)),
      En.hi32.cat(off)))

# Unified Out.jmp simulation (short and far)
def step.out_jmp.if(sh: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +off: Nat, +stk: List<&2, Sx.Wasm.Value>,
  +esh: {Ob.Jmp.short(off) == sh : Bool},
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Out.jmp(off, o), Xe.pure.jmp(off)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  BranchOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.jmp(off, o), Xe.pure.jmp(off))))), XW.U64.from_nat(off)), stk):
  match sh esh:
    case True{} hlt:
      +bs_jmp = Xe.pure.bs(o => Ob.Out.jmp(off, o), Xe.pure.jmp(off))
      +eb: {bs_jmp == Xe.pure.bs(o => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o)), Xe.pure.then(o => Ob.Out.byte(233, o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.byte(233), Xe.pure.u32(U32.from_nat(off)))) : Bs()} =
        (%Equal.sym(Bool, Ob.Jmp.short(off), True{}, hlt) :
          {Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o1))), o),
            Xe.pure.if(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o1))),
              Xe.pure.then(o => Ob.Out.byte(233, o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.byte(233), Xe.pure.u32(U32.from_nat(off))),
              Xe.pure.then(o => Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o),
                o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o)),
                Xe.pure.bytes([76, 141, 29, 16, 0, 0, 0]),
                Xe.pure.then(o => Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o), o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], o),
                  Xe.pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off)), Xe.pure.bytes([73, 1, 219, 65, 255, 227]))))) ==
           Xe.pure.bs(o => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o)), Xe.pure.then(o => Ob.Out.byte(233, o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.byte(233), Xe.pure.u32(U32.from_nat(off)))) : Bs()}; {==})
      +elen: {List.length(&2, Word(8n), bs_jmp) == 5n : Nat} =
        Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_jmp,
          Xe.pure.bs(o => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o)), Xe.pure.then(o => Ob.Out.byte(233, o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.byte(233), Xe.pure.u32(U32.from_nat(off)))), eb)
      +hc_s: Mc.CodeSpan(Con{Sd.Byte.from_u32(233), Ob.Four(U32.from_nat(off), Nil{})}, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      +hs1 = Mc.step.jmp_rel32(e, rs, xbytes, bits, U32.from_nat(off), cs, hc_s)
      +rip1 = Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(5n)), XW.U64.sext32(H.bits(U32.from_nat(off))))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +erip1: {XE.Regs.rip(rs1) == Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_jmp))), XW.U64.from_nat(off)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1,
          Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_jmp))), XW.U64.from_nat(off)),
          Mc.regs.rip.set_rip(rs, rip1),
          (%Equal.sym(Nat, List.length(&2, Word(8n), bs_jmp), 5n, elen) : {Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(5n)), XW.U64.sext32(H.bits(U32.from_nat(off)))) == Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)), XW.U64.from_nat(off)) : Word(64n)};
           Equal.cong(Word(64n), Word(64n), z => Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(5n)), z),
             XW.U64.sext32(H.bits(U32.from_nat(off))), XW.U64.from_nat(off), sext32.from_nat.short(off, hlt))))
      (1n, (rs1, ({==}, ({==}, (hs1, (erip1, (Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), Op.stack_rel.set_rip(rs, xbytes, rbp, ctx, stk, rip1, hstk))))))))
    case False{} hge:
      +bs_jmp = Xe.pure.bs(o => Ob.Out.jmp(off, o), Xe.pure.jmp(off))
      +eb: {bs_jmp == far_jmp.bs(off) : Bs()} =
        (%Equal.sym(Bool, Ob.Jmp.short(off), False{}, hge) :
          {Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o1))), o),
            Xe.pure.if(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o1))),
              Xe.pure.then(o => Ob.Out.byte(233, o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.byte(233), Xe.pure.u32(U32.from_nat(off))),
              Xe.pure.then(o => Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o),
                o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o)),
                Xe.pure.bytes([76, 141, 29, 16, 0, 0, 0]),
                Xe.pure.then(o => Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o), o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], o),
                  Xe.pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off)), Xe.pure.bytes([73, 1, 219, 65, 255, 227]))))) == far_jmp.bs(off) : Bs()}; {==})
      +elen: {List.length(&2, Word(8n), bs_jmp) == 23n : Nat} =
        Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_jmp, far_jmp.bs(off), eb)
      %Equal.sym(Nat, List.length(&2, Word(8n), bs_jmp), 23n, elen) :
        BranchOk(e, rs, xbytes, bits, rsp, rbp, ctx, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)), XW.U64.from_nat(off)), stk)
      use_far_jmp(e, rs, xbytes, bits, rsp, rbp, ctx, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(23n)), XW.U64.from_nat(off)), stk,
        BranchOk(e, rs, xbytes, bits, rsp, rbp, ctx, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(23n)), XW.U64.from_nat(off)), stk),
        step.far_jmp(e, rs, xbytes, bits, rsp, rbp, ctx, off, stk, hp, hstk, cs,
          (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)),
        +rs4 => hs4 => erip4 => hp4 => hstk4 => (4n, (rs4, ({==}, ({==}, (hs4, (erip4, (hp4, hstk4))))))))

def step.out_jmp(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +off: Nat, +stk: List<&2, Sx.Wasm.Value>,
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Out.jmp(off, o), Xe.pure.jmp(off)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  BranchOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.jmp(off, o), Xe.pure.jmp(off))))), XW.U64.from_nat(off)), stk):
  step.out_jmp.if(Ob.Jmp.short(off), e, rs, xbytes, bits, rsp, rbp, ctx, off, stk, {==}, hp, hstk, cs, hc)

# Length of Out.jmp(off) equals Ob.Jmp.len(off)
def len.out_jmp.if(sh: Bool, +off: Nat, +esh: {Ob.Jmp.short(off) == sh : Bool}) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.jmp(off, o), Xe.pure.jmp(off))) == Ob.Jmp.len(off) : Nat}:
  match sh esh:
    case True{} hlt:
      %Equal.sym(Bool, Ob.Jmp.short(off), True{}, hlt) :
        {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o1))), o),
          Xe.pure.if(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o1))),
            Xe.pure.then(o => Ob.Out.byte(233, o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.byte(233), Xe.pure.u32(U32.from_nat(off))),
            Xe.pure.then(o => Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o),
              o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o)),
              Xe.pure.bytes([76, 141, 29, 16, 0, 0, 0]),
              Xe.pure.then(o => Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o), o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], o),
                Xe.pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off)), Xe.pure.bytes([73, 1, 219, 65, 255, 227])))))) == Bool.pick(Nat, _, 5n, 23n) : Nat}
      {==}
    case False{} hge:
      %Equal.sym(Bool, Ob.Jmp.short(off), False{}, hge) :
        {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o1))), o),
          Xe.pure.if(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o1))),
            Xe.pure.then(o => Ob.Out.byte(233, o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.byte(233), Xe.pure.u32(U32.from_nat(off))),
            Xe.pure.then(o => Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o),
              o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o)),
              Xe.pure.bytes([76, 141, 29, 16, 0, 0, 0]),
              Xe.pure.then(o => Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o), o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], o),
                Xe.pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off)), Xe.pure.bytes([73, 1, 219, 65, 255, 227])))))) == Bool.pick(Nat, _, 5n, 23n) : Nat}
      {==}

def len.out_jmp(+off: Nat) ->
  {List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.jmp(off, o), Xe.pure.jmp(off))) == Ob.Jmp.len(off) : Nat}:
  len.out_jmp.if(Ob.Jmp.short(off), off, {==})

# Unified Out.je simulation (short and far, both zf=True and zf=False)
def step.out_je.far(zf: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +off: Nat, +stk: List<&2, Sx.Wasm.Value>,
  +ezf: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)) == zf : Bool},
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(K.app(Word(8n), Xe.pure.bs(o => Ob.Out.bytes([117, 23], o), Xe.pure.bytes([117, 23])), far_jmp.bs(off)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  BranchOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Bool.pick(Word(64n), zf, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(25n)), XW.U64.from_nat(off)),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(25n))), stk):
  match zf ezf:
    case False{} ezf_f:
      +rip0 = XE.Regs.rip(rs)
      +bs_jne = Xe.pure.bs(o => Ob.Out.bytes([117, 23], o), Xe.pure.bytes([117, 23]))
      +hp_cs = Mc.code_span.split_k(bs_jne, far_jmp.bs(off), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
      +hc1 = Op.p2.fst(Mc.CodeSpan(bs_jne, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
        Mc.CodeSpan(far_jmp.bs(off), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(2n))), hp_cs)
      +hs1 = step.jne_rel8_23.if(False{}, e, rs, xbytes, bits, ezf_f, cs, hc1)
      +rip_end = Word.add(64n, rip0, XW.U64.from_nat(25n))
      +rs1 = XE.Regs.set_rip(rs, rip_end)
      (1n, (rs1, ({==}, ({==}, (hs1, (Mc.regs.rip.set_rip(rs, rip_end),
        (Iv.pinned.set_rip(rs, rsp, rbp, rip_end, hp), Op.stack_rel.set_rip(rs, xbytes, rbp, ctx, stk, rip_end, hstk))))))))
    case True{} ezf_t:
      +rip0 = XE.Regs.rip(rs)
      +bs_jne = Xe.pure.bs(o => Ob.Out.bytes([117, 23], o), Xe.pure.bytes([117, 23]))
      +hp_cs = Mc.code_span.split_k(bs_jne, far_jmp.bs(off), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
      +hc1 = Op.p2.fst(Mc.CodeSpan(bs_jne, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
        Mc.CodeSpan(far_jmp.bs(off), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(2n))), hp_cs)
      +hc2 = Op.p2.snd(Mc.CodeSpan(bs_jne, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
        Mc.CodeSpan(far_jmp.bs(off), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(2n))), hp_cs)
      +hs1 = step.jne_rel8_23.if(True{}, e, rs, xbytes, bits, ezf_t, cs, hc1)
      +rip1 = Word.add(64n, rip0, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +erip1 = Mc.regs.rip.set_rip(rs, rip1)
      +hp1 = Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp)
      +hstk1 = Op.stack_rel.set_rip(rs, xbytes, rbp, ctx, stk, rip1, hstk)
      +hc2_r: Mc.CodeSpan(far_jmp.bs(off), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(far_jmp.bs(off), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2)
      +e25: {Word.add(64n, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n)), XW.U64.from_nat(off)) == Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(25n)), XW.U64.from_nat(off)) : Word(64n)} =
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(off)),
          Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n)), Word.add(64n, rip0, XW.U64.from_nat(25n)),
          Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n)), Word.add(64n, rip1, XW.U64.from_nat(23n)), Word.add(64n, rip0, XW.U64.from_nat(25n)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(23n)), XE.Regs.rip(rs1), rip1, erip1),
            Mc.add.rip.assoc(rip0, 2n, 23n)))
      use_far_jmp(e, rs1, xbytes, bits, rsp, rbp, ctx, Word.add(64n, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n)), XW.U64.from_nat(off)), stk,
        BranchOk(e, rs, xbytes, bits, rsp, rbp, ctx, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(25n)), XW.U64.from_nat(off)), stk),
        step.far_jmp(e, rs1, xbytes, bits, rsp, rbp, ctx, off, stk, hp1, hstk1, cs, hc2_r),
        +rs2 => hs2 => erip2 => hp2 => hstk2 =>
          (5n, (rs2, ({==}, ({==}, (XSt.steps.trans(1n, 4n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), hs1, hs2),
            (Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(23n)), XW.U64.from_nat(off)),
              Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(25n)), XW.U64.from_nat(off)), erip2, e25),
            (hp2, hstk2))))))))

def step.out_je.if(sh: Bool, +zf: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +off: Nat, +stk: List<&2, Sx.Wasm.Value>,
  +esh: {Ob.Jmp.short(off) == sh : Bool},
  +ezf: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)) == zf : Bool},
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Out.je(off, o), Xe.pure.je(off)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  BranchOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Bool.pick(Word(64n), zf,
      Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.je(off, o), Xe.pure.je(off))))), XW.U64.from_nat(off)),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.je(off, o), Xe.pure.je(off)))))), stk):
  match sh esh:
    case True{} hlt:
      +bs_je = Xe.pure.bs(o => Ob.Out.je(off, o), Xe.pure.je(off))
      +eb: {bs_je == Xe.pure.bs(o => Ob.Out.u32(U32.from_nat(off), Ob.Out.bytes([15, 132], o)), Xe.pure.then(o => Ob.Out.bytes([15, 132], o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.bytes([15, 132]), Xe.pure.u32(U32.from_nat(off)))) : Bs()} =
        (%Equal.sym(Bool, Ob.Jmp.short(off), True{}, hlt) :
          {Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.bytes([15, 132], o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o1))), o),
            Xe.pure.if(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.bytes([15, 132], o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o1))),
              Xe.pure.then(o => Ob.Out.bytes([15, 132], o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.bytes([15, 132]), Xe.pure.u32(U32.from_nat(off))),
              Xe.pure.then(o => Ob.Out.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o),
                o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o)),
                Xe.pure.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0]),
                Xe.pure.then(o => Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o), o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], o),
                  Xe.pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off)), Xe.pure.bytes([73, 1, 219, 65, 255, 227]))))) ==
           Xe.pure.bs(o => Ob.Out.u32(U32.from_nat(off), Ob.Out.bytes([15, 132], o)), Xe.pure.then(o => Ob.Out.bytes([15, 132], o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.bytes([15, 132]), Xe.pure.u32(U32.from_nat(off)))) : Bs()}; {==})
      +elen: {List.length(&2, Word(8n), bs_je) == 6n : Nat} =
        Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_je,
          Xe.pure.bs(o => Ob.Out.u32(U32.from_nat(off), Ob.Out.bytes([15, 132], o)), Xe.pure.then(o => Ob.Out.bytes([15, 132], o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.bytes([15, 132]), Xe.pure.u32(U32.from_nat(off)))), eb)
      +hc_s: Mc.CodeSpan(Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(132), Ob.Four(U32.from_nat(off), Nil{})}}, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      +hs1 = Mc.step.je_rel32.if(zf, e, rs, xbytes, bits, U32.from_nat(off), ezf, cs, hc_s)
      +rip_next = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(6n))
      +rip1 = Mc.Je.rip(rs, U32.from_nat(off))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +e_je_rip: {rip1 == Bool.pick(Word(64n), zf, Word.add(64n, rip_next, XW.U64.sext32(H.bits(U32.from_nat(off)))), rip_next) : Word(64n)} =
        Equal.cong(Bool, Word(64n), z => Bool.pick(Word(64n), z, Word.add(64n, rip_next, XW.U64.sext32(H.bits(U32.from_nat(off)))), rip_next),
          XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), zf, ezf)
      +erip1: {XE.Regs.rip(rs1) == Bool.pick(Word(64n), zf,
          Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_je))), XW.U64.from_nat(off)),
          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_je)))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1,
          Bool.pick(Word(64n), zf,
            Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_je))), XW.U64.from_nat(off)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_je)))),
          Mc.regs.rip.set_rip(rs, rip1),
          Equal.trans(Word(64n), rip1, Bool.pick(Word(64n), zf, Word.add(64n, rip_next, XW.U64.sext32(H.bits(U32.from_nat(off)))), rip_next),
            Bool.pick(Word(64n), zf,
              Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_je))), XW.U64.from_nat(off)),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_je)))), e_je_rip,
            (%Equal.sym(Nat, List.length(&2, Word(8n), bs_je), 6n, elen) : {Bool.pick(Word(64n), zf, Word.add(64n, rip_next, XW.U64.sext32(H.bits(U32.from_nat(off)))), rip_next) ==
              Bool.pick(Word(64n), zf, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)), XW.U64.from_nat(off)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_))) : Word(64n)};
             Equal.cong(Word(64n), Word(64n), z => Bool.pick(Word(64n), zf, Word.add(64n, rip_next, z), rip_next),
               XW.U64.sext32(H.bits(U32.from_nat(off))), XW.U64.from_nat(off), sext32.from_nat.short(off, hlt)))))
      (1n, (rs1, ({==}, ({==}, (hs1, (erip1, (Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), Op.stack_rel.set_rip(rs, xbytes, rbp, ctx, stk, rip1, hstk))))))))
    case False{} hge:
      +bs_je = Xe.pure.bs(o => Ob.Out.je(off, o), Xe.pure.je(off))
      +eb: {bs_je == K.app(Word(8n), Xe.pure.bs(o => Ob.Out.bytes([117, 23], o), Xe.pure.bytes([117, 23])), far_jmp.bs(off)) : Bs()} =
        (%Equal.sym(Bool, Ob.Jmp.short(off), False{}, hge) :
          {Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.bytes([15, 132], o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o1))), o),
            Xe.pure.if(_, o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.bytes([15, 132], o1)), o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o1))),
              Xe.pure.then(o => Ob.Out.bytes([15, 132], o), o => Ob.Out.u32(U32.from_nat(off), o), Xe.pure.bytes([15, 132]), Xe.pure.u32(U32.from_nat(off))),
              Xe.pure.then(o => Ob.Out.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o),
                o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o)),
                Xe.pure.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0]),
                Xe.pure.then(o => Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o), o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], o),
                  Xe.pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off)), Xe.pure.bytes([73, 1, 219, 65, 255, 227]))))) ==
           K.app(Word(8n), Xe.pure.bs(o => Ob.Out.bytes([117, 23], o), Xe.pure.bytes([117, 23])), far_jmp.bs(off)) : Bs()}; {==})
      +elen: {List.length(&2, Word(8n), bs_je) == 25n : Nat} =
        Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_je,
          K.app(Word(8n), Xe.pure.bs(o => Ob.Out.bytes([117, 23], o), Xe.pure.bytes([117, 23])), far_jmp.bs(off)), eb)
      %Equal.sym(Nat, List.length(&2, Word(8n), bs_je), 25n, elen) :
        BranchOk(e, rs, xbytes, bits, rsp, rbp, ctx,
          Bool.pick(Word(64n), zf, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)), XW.U64.from_nat(off)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_))), stk)
      step.out_je.far(zf, e, rs, xbytes, bits, rsp, rbp, ctx, off, stk, ezf, hp, hstk, cs,
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))

def step.out_je(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +off: Nat, +stk: List<&2, Sx.Wasm.Value>,
  +zf: Bool, +ezf: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)) == zf : Bool},
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Out.je(off, o), Xe.pure.je(off)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  BranchOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Bool.pick(Word(64n), zf,
      Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.je(off, o), Xe.pure.je(off))))), XW.U64.from_nat(off)),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Out.je(off, o), Xe.pure.je(off)))))), stk):
  step.out_je.if(Ob.Jmp.short(off), zf, e, rs, xbytes, bits, rsp, rbp, ctx, off, stk, {==}, ezf, hp, hstk, cs, hc)

# Branch test preamble for if{a,b} and when{a}: Load.slot(ctx, d0, 11) + X.rr32(133, 11, 11)
def BranchTestOk(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs: Bs(), +c: U32, +rest: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 3n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2({XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs2)) == U32.is_zero(c) : Bool},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
         Iv.StackRel(rs2, xbytes, rbp, ctx, rest)))))))>>

def u32.is_zero.bits(c: U32) -> {Sd.Word.is_zero(32n, H.bits(c)) == U32.is_zero(c) : Bool}:
  match c:
    case U32{_}: {==}

def step.branch_test(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d0: U32, +rsp: Word(64n), +rbp: Word(64n),
  +c: U32, +rest: List<&2, Sx.Wasm.Value>,
  +ed0: {U32.to_nat(d0) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{c}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, d0, 11, o)),
      Xe.pure.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  BranchTestOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, d0, 11, o)),
      Xe.pure.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11))),
    c, rest):
  (_, (+hhi, (+hle, _))) = hfs
  (_, (+erbp, _)) = hp
  (+ev_raw, +hstk_r) = hstk
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, d0, 11, o), Xe.pure.load_slot(ctx, d0, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, o), Xe.pure.rr32(133, 11, 11))
  +bs_all = Xe.pure.bs(o => Ob.X.rr32(133, 11, 11, Ob.Load.slot(ctx, d0, 11, o)),
    Xe.pure.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11)))
  +eb = Xe.pure.bs.then(o => Ob.Load.slot(ctx, d0, 11, o), o => Ob.X.rr32(133, 11, 11, o), Xe.pure.load_slot(ctx, d0, 11), Xe.pure.rr32(133, 11, 11))
  +hcs = Mc.code_span.split_k(bs1, bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs),
    (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), hcs)
  +hc2 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), hcs)
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == d0 : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(d0)), d0,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(d0), Equal.sym(Nat, U32.to_nat(d0), List.length(&2, Sx.Wasm.Value, rest), ed0)),
      Op.u32.from_to_nat(d0))
  +ev: {Iv.SlotVal(rs, xbytes, rbp, ctx, d0) == St.Val64(Sx.Wasm.Value.i32{c}) : Word(64n)} =
    (%ed : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{c}) : Word(64n)}; ev_raw)
  +rs1_r = XE.Regs.set_rip(rs, rip1)
  +val1 = Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, d0)
  +rs1 = XE.Regs.set(rs1_r, 11, val1)
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set(rs1_r, 11, val1, {==}), Mc.regs.rip.set_rip(rs, rip1))
  +ev1: {XE.Regs.get(rs1, 11) == H.W64(0, c) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 11), val1, H.W64(0, c), St.regs.get.set.eq(rs1_r, 11, val1, {==}),
      Equal.trans(Word(64n), val1, St.Val64(Sx.Wasm.Value.i32{c}), H.W64(0, c),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {Iv.SlotVal(rs, xbytes, _, ctx, d0) == St.Val64(Sx.Wasm.Value.i32{c}) : Word(64n)}; ev),
        Equal.sym(Word(64n), H.W64(0, c), St.Val64(Sx.Wasm.Value.i32{c}), In.val64.i32_h(c))))
  +hp1 = Iv.pinned.set_reg_other(rs1_r, rsp, rbp, 11, val1, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +hstk1 = Op.stack_rel.set_reserved(rs1_r, xbytes, rbp, ctx, rest, 11, val1, {==}, {==}, Op.stack_rel.set_rip(rs, xbytes, rbp, ctx, rest, rip1, hstk_r))
  Op.use_load(e, rs, xbytes, bits, ctx, d0, 11, BranchTestOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, c, rest),
    Op.step.load_slot(e, rs, xbytes, bits, ctx, d0, 11, {==}, {==}, {==},
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle), cs, hc1),
    +k1 => hle1 => hs1 =>
      +lo11 = XW.U64.lo32(XE.Regs.get(rs1, 11))
      +and11 = Word.and(32n, lo11, lo11)
      +fl2 = XW.Flags.logic(32n, and11)
      +hs2 = Op.step.alu32.f(e, rs1, xbytes, bits, 133, XS.AluOp.test{}, 11, 11, Sd.Word.pad(32n, 32n, lo11), fl2, Op.dec.op.test, {==}, {==}, {==}, {==}, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2))
      +rip2 = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))
      +rs2_r = XE.Regs.set_rip(rs1, rip2)
      +rs2 = XE.Regs.set_flags(rs2_r, fl2)
      +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip1, XW.U64.from_nat(3n)),
          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
          Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, Word.add(64n, rip1, XW.U64.from_nat(3n)),
            Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs2_r), rip2, St.regs.rip.set_flags(rs2_r, fl2), Mc.regs.rip.set_rip(rs1, rip2)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs1), rip1, erip1)),
          Equal.trans(Word(64n), Word.add(64n, rip1, XW.U64.from_nat(3n)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs1), 3n))),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
            Mc.add.rip.assoc(XE.Regs.rip(rs), List.length(&2, Word(8n), bs1), 3n),
            Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)),
              Nat.add(List.length(&2, Word(8n), bs1), 3n), List.length(&2, Word(8n), bs_all),
              Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), bs1), 3n), List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), List.length(&2, Word(8n), bs_all),
                Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), Nat.add(List.length(&2, Word(8n), bs1), 3n), Op.list.len.kapp(Word(8n), bs1, bs2)),
                Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), K.app(Word(8n), bs1, bs2), bs_all, Equal.sym(Bs(), bs_all, K.app(Word(8n), bs1, bs2), eb))))))
      +elo11: {lo11 == H.bits(c) : Word(32n)} =
        Equal.trans(Word(32n), lo11, XW.U64.lo32(H.W64(0, c)), H.bits(c),
          Equal.cong(Word(64n), Word(32n), z => XW.U64.lo32(z), XE.Regs.get(rs1, 11), H.W64(0, c), ev1),
          Equal.cong(U32, Word(32n), z => H.bits(z), St.Lo(H.W64(0, c)), c, H.lo.of(0, c)))
      +ezf2: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs2)) == U32.is_zero(c) : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs2)), Sd.Word.is_zero(32n, and11), U32.is_zero(c),
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.e{}, z), XE.Regs.flags(rs2), fl2, Op.regs.flags.set_flags(rs2_r, fl2)),
          Equal.trans(Bool, Sd.Word.is_zero(32n, and11), Sd.Word.is_zero(32n, lo11), U32.is_zero(c),
            Equal.cong(Word(32n), Bool, z => Sd.Word.is_zero(32n, z), and11, lo11, Op.word.and.self(32n, lo11)),
            Equal.trans(Bool, Sd.Word.is_zero(32n, lo11), Sd.Word.is_zero(32n, H.bits(c)), U32.is_zero(c),
              Equal.cong(Word(32n), Bool, z => Sd.Word.is_zero(32n, z), lo11, H.bits(c), elo11),
              u32.is_zero.bits(c))))
      (Nat.add(k1, 1n), (rs2,
        (Op.nat.ge1.add_r(k1, 1n, {==}),
        (Op.nat.le.add(k1, 2n, 1n, 1n, hle1, {==}),
        (XSt.steps.trans(k1, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), hs1, hs2),
        (erip2, (ezf2,
        (Iv.pinned.set_flags(rs2_r, rsp, rbp, fl2, Iv.pinned.set_rip(rs1, rsp, rbp, rip2, hp1)),
         Op.stack_rel.set_flags(rs2_r, xbytes, rbp, ctx, rest, fl2, Op.stack_rel.set_rip(rs1, xbytes, rbp, ctx, rest, rip2, hstk1)))))))))))

# 2A. Grow-stub micro-steps & Mc.Env helpers
# ------------------------------------------

def Env.p0(e: Mc.Env) -> Word(64n):
  match e:
    case Mc.Env{_, _, _, _, _, p0, _, _, _, _, _, _, _, _, _}: p0

def Env.p1(e: Mc.Env) -> Word(64n):
  match e:
    case Mc.Env{_, _, _, _, _, _, p1, _, _, _, _, _, _, _, _}: p1

def Env.pages(e: Mc.Env) -> Word(64n):
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, pages, _, _, _, _, _}: pages

def Env.grows(e: Mc.Env) -> List<&2, Bool>:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, grows, _, _, _, _}: grows

def Env.with_grow(e: Mc.Env, is_flat: Bool, +p_new: Word(64n), grows2: List<&2, Bool>) -> Mc.Env:
  match e is_flat:
    case Mc.Env{bss, lo, hi, m0, batch, _, p1, nxt, depth, pages, _, calls, stdin, stdout, mode} False{}:
      Mc.Env{bss, lo, hi, m0, batch, p_new, p1, nxt, depth, pages, grows2, calls, stdin, stdout, mode}
    case Mc.Env{bss, lo, hi, m0, batch, p0, _, nxt, depth, pages, _, calls, stdin, stdout, mode} True{}:
      Mc.Env{bss, lo, hi, m0, batch, p0, p_new, nxt, depth, pages, grows2, calls, stdin, stdout, mode}

def Env.with_grows(e: Mc.Env, grows2: List<&2, Bool>) -> Mc.Env:
  match e:
    case Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, _, calls, stdin, stdout, mode}:
      Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, grows2, calls, stdin, stdout, mode}

# 48 8D 14 07: lea rdx, [rdi + rax*1] (4B -> rdx = rdi + rax, rip' = rip + 4)
def step.lea_rdx_rdi_rax(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(141), Sd.Byte.from_u32(20), Sd.Byte.from_u32(7)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), 2,
      Word.add(64n, XE.Regs.get(rs, 7), XE.Regs.get(rs, 0))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +ea: XS.Ea = XS.Ea.mem{Some{7}, Some{0}, 1, XW.U64.zero()}
  +es = Mc.step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(72), [Sd.Byte.from_u32(141), Sd.Byte.from_u32(20), Sd.Byte.from_u32(7)],
    11n, 4n, XS.Instr.lea{2, ea}, {==}, cs, hc, +tail => {==})
  +sum = Word.add(64n, XE.Regs.get(rs, 7), XE.Regs.get(rs, 0))
  +eaddr: {XE.Ea.addr(rs1, ea) == sum : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 7), XE.Regs.get(rs1, 0)), XW.U64.zero()), sum,
      Mc.ea.base_idx(rs1, 7, 0, XW.U64.zero()),
      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 7), XE.Regs.get(rs1, 0)), XW.U64.zero()),
        Word.add(64n, XE.Regs.get(rs1, 7), XE.Regs.get(rs1, 0)), sum,
        W.adc.zero(64n, Word.add(64n, XE.Regs.get(rs1, 7), XE.Regs.get(rs1, 0))),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 7), XE.Regs.get(rs, 7), St.regs.get.set_rip(rs, 7, rip1)) : {Word.add(64n, _, XE.Regs.get(rs1, 0)) == sum : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 0), XE.Regs.get(rs, 0), St.regs.get.set_rip(rs, 0, rip1)) : {Word.add(64n, XE.Regs.get(rs, 7), _) == sum : Word(64n)}; {==})))
  +rs2 = XE.Regs.set(rs1, 2, sum)
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, 2, XE.Ea.addr(rs1, ea)))},
      XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, 2, XE.Ea.addr(rs1, ea))),
        Mc.StateOf(e, rs2, xbytes, bits),
        (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), sum, eaddr) : {XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, 2, _)) == Mc.StateOf(e, rs2, xbytes, bits) : XE.State};
         Mc.state.with_r(e, rs, rs2, xbytes, bits))))
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), e2)

# 48 81 FA 00 00 01 00: cmp rdx, 0x10000 (7B)
def step.cmp_rdx_65536(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(129), Sd.Byte.from_u32(250), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(1), Sd.Byte.from_u32(0)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
      XW.Flags.sub(64n, XE.Regs.get(rs, 2), H.W64(0, 65536), Word.sub(64n, XE.Regs.get(rs, 2), H.W64(0, 65536)))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(7n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(72), [Sd.Byte.from_u32(129), Sd.Byte.from_u32(250), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(1), Sd.Byte.from_u32(0)],
    8n, 7n, XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{2}, H.W64(0, 65536)}, {==}, cs, hc, +tail => {==})
  +fl = XW.Flags.sub(64n, XE.Regs.get(rs, 2), H.W64(0, 65536), Word.sub(64n, XE.Regs.get(rs, 2), H.W64(0, 65536)))
  +rs2 = XE.Regs.set_flags(rs1, fl)
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs1, 2), H.W64(0, 65536), Word.sub(64n, XE.Regs.get(rs1, 2), H.W64(0, 65536)))))},
      XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs1, 2), H.W64(0, 65536), Word.sub(64n, XE.Regs.get(rs1, 2), H.W64(0, 65536))))),
        Mc.StateOf(e, rs2, xbytes, bits),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 2), XE.Regs.get(rs, 2), St.regs.get.set_rip(rs, 2, rip1)) :
          {XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_flags(rs1, XW.Flags.sub(64n, _, H.W64(0, 65536), Word.sub(64n, _, H.W64(0, 65536))))) == Mc.StateOf(e, rs2, xbytes, bits) : XE.State};
         Mc.state.with_r(e, rs, rs2, xbytes, bits))))
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), e2)

# 77 38: ja +56 (2B -> if a then rip+58 else rip+2)
def step.ja_rel8_56.if(ca: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +eca: {XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs)) == ca : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(119), Sd.Byte.from_u32(56)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, Bool.pick(Word(64n), ca, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(58n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(2n)))), xbytes, bits)):
  match ca eca:
    case True{} eca_t:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(119), [Sd.Byte.from_u32(56)], 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.a{}, XW.U64.from_nat(56n)}, {==}, cs, hc, +tail => {==})
      +econd: {XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs1)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs)), True{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.a{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), eca_t)
      +rip2 = Word.add(64n, rip, XW.U64.from_nat(58n))
      +erip2: {Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(56n)) == rip2 : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(56n)), Word.add(64n, rip1, XW.U64.from_nat(56n)), rip2,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(56n)), XE.Regs.rip(rs1), rip1, Mc.regs.rip.set_rip(rs, rip1)),
          Mc.add.rip.assoc(rip, 2n, 56n))
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(56n)),
          XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs1)), True{}, econd) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(56n)) == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step};
           %Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(56n)), rip2, erip2) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs1, _))} == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step};
           %Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, rip2), XE.Regs.set_rip(rs, rip2), Mc.regs.set_rip.set_rip(rs, rip1, rip2)) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), _)} == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs, rip2)),
             Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits), Mc.state.with_r(e, rs, XE.Regs.set_rip(rs, rip2), xbytes, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits), e2)
    case False{} eca_f:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(119), [Sd.Byte.from_u32(56)], 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.a{}, XW.U64.from_nat(56n)}, {==}, cs, hc, +tail => {==})
      +econd: {XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs1)) == False{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs)), False{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.a{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), eca_f)
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs1, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(56n)),
          XE.Step.next{Mc.StateOf(e, rs1, xbytes, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs1)), False{}, econd) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(56n)) == XE.Step.next{Mc.StateOf(e, rs1, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs1),
             Mc.StateOf(e, rs1, xbytes, bits), Mc.state.with_r(e, rs, rs1, xbytes, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), e2)

# 48 C1 E6 10: shl rsi, 16 (4B -> rsi = Shl16(rsi), consumes bits for flags)
def step.shl_rsi_16.go(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +fl: XW.Flags, +bits2: List<&2, Bool>, efb: {XW.Bits.flags(bits) == (fl, bits2) : XW.Flags & List<&2, Bool>},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(230), Sd.Byte.from_u32(16)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl), 6,
      XMm.Shl16(XE.Regs.get(rs, 6))), xbytes, bits2)):
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(72), [Sd.Byte.from_u32(193), Sd.Byte.from_u32(230), Sd.Byte.from_u32(16)],
    11n, 4n, XS.Instr.shift_imm{XS.Width.w64{}, XS.ShiftOp.shl{}, XS.Op.reg{6}, 16}, {==}, cs, hc, +tail => {==})
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, fl), 6, XMm.Shl16(XE.Regs.get(rs, 6)))
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits2)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Exec.shift.fb(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{6}, XMm.Shl16(XE.Regs.get(rs1, 6)), XW.Bits.flags(bits)),
      XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits2)}, es,
      (%Equal.sym(XW.Flags & List<&2, Bool>, XW.Bits.flags(bits), (fl, bits2), efb) :
        {XE.Exec.shift.fb(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{6}, XMm.Shl16(XE.Regs.get(rs1, 6)), _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits2)} : XE.Step};
       %Equal.sym(Word(64n), XE.Regs.get(rs1, 6), XE.Regs.get(rs, 6), St.regs.get.set_rip(rs, 6, rip1)) :
        {XE.Step.next{XE.State.with_rmb(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set(XE.Regs.set_flags(rs1, fl), 6, XMm.Shl16(_)), Mc.Env.mem(e, xbytes), bits2)} == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits2)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rmb(Mc.StateOf(e, rs, xbytes, bits), rs2, Mc.Env.mem(e, xbytes), bits2),
         Mc.StateOf(e, rs2, xbytes, bits2), Mc.state.with_rmb(e, rs, rs2, xbytes, xbytes, bits, bits2))))
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits2), e2)

def step.shl_rsi_16.aux(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  fb: XW.Flags & List<&2, Bool>, efb: {XW.Bits.flags(bits) == fb : XW.Flags & List<&2, Bool>},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(230), Sd.Byte.from_u32(16)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl), 6,
        XMm.Shl16(XE.Regs.get(rs, 6))), xbytes, bits2))>>:
  (+fl, +bits2) = fb
  (fl, (bits2, step.shl_rsi_16.go(e, rs, xbytes, bits, fl, bits2, efb, cs, hc)))

def step.shl_rsi_16(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(230), Sd.Byte.from_u32(16)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl), 6,
        XMm.Shl16(XE.Regs.get(rs, 6))), xbytes, bits2))>>:
  step.shl_rsi_16.aux(e, rs, xbytes, bits, XW.Bits.flags(bits), {==}, cs, hc)

# 48 C1 E2 10: shl rdx, 16 (4B -> rdx = Shl16(rdx), consumes bits for flags)
def step.shl_rdx_16.go(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +fl: XW.Flags, +bits2: List<&2, Bool>, efb: {XW.Bits.flags(bits) == (fl, bits2) : XW.Flags & List<&2, Bool>},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(226), Sd.Byte.from_u32(16)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl), 2,
      XMm.Shl16(XE.Regs.get(rs, 2))), xbytes, bits2)):
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(72), [Sd.Byte.from_u32(193), Sd.Byte.from_u32(226), Sd.Byte.from_u32(16)],
    11n, 4n, XS.Instr.shift_imm{XS.Width.w64{}, XS.ShiftOp.shl{}, XS.Op.reg{2}, 16}, {==}, cs, hc, +tail => {==})
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, fl), 2, XMm.Shl16(XE.Regs.get(rs, 2)))
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits2)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Exec.shift.fb(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{2}, XMm.Shl16(XE.Regs.get(rs1, 2)), XW.Bits.flags(bits)),
      XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits2)}, es,
      (%Equal.sym(XW.Flags & List<&2, Bool>, XW.Bits.flags(bits), (fl, bits2), efb) :
        {XE.Exec.shift.fb(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{2}, XMm.Shl16(XE.Regs.get(rs1, 2)), _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits2)} : XE.Step};
       %Equal.sym(Word(64n), XE.Regs.get(rs1, 2), XE.Regs.get(rs, 2), St.regs.get.set_rip(rs, 2, rip1)) :
        {XE.Step.next{XE.State.with_rmb(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set(XE.Regs.set_flags(rs1, fl), 2, XMm.Shl16(_)), Mc.Env.mem(e, xbytes), bits2)} == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits2)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rmb(Mc.StateOf(e, rs, xbytes, bits), rs2, Mc.Env.mem(e, xbytes), bits2),
         Mc.StateOf(e, rs2, xbytes, bits2), Mc.state.with_rmb(e, rs, rs2, xbytes, xbytes, bits, bits2))))
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits2), e2)

def step.shl_rdx_16.aux(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  fb: XW.Flags & List<&2, Bool>, efb: {XW.Bits.flags(bits) == fb : XW.Flags & List<&2, Bool>},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(226), Sd.Byte.from_u32(16)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl), 2,
        XMm.Shl16(XE.Regs.get(rs, 2))), xbytes, bits2))>>:
  (+fl, +bits2) = fb
  (fl, (bits2, step.shl_rdx_16.go(e, rs, xbytes, bits, fl, bits2, efb, cs, hc)))

def step.shl_rdx_16(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(226), Sd.Byte.from_u32(16)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl), 2,
        XMm.Shl16(XE.Regs.get(rs, 2))), xbytes, bits2))>>:
  step.shl_rdx_16.aux(e, rs, xbytes, bits, XW.Bits.flags(bits), {==}, cs, hc)

# 48 3D 01 F0 FF FF: cmp rax, 0xfffffffffffff001 (6B)
def Err.thresh() -> Word(64n):
  H.W64(4294967295, 4294963201)

def step.cmp_rax_err(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(61), Sd.Byte.from_u32(1), Sd.Byte.from_u32(240), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(6n))),
      XW.Flags.sub(64n, XE.Regs.get(rs, 0), Err.thresh(), Word.sub(64n, XE.Regs.get(rs, 0), Err.thresh()))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(6n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(72), [Sd.Byte.from_u32(61), Sd.Byte.from_u32(1), Sd.Byte.from_u32(240), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255)],
    9n, 6n, XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{0}, Err.thresh()}, {==}, cs, hc, +tail => {==})
  +fl = XW.Flags.sub(64n, XE.Regs.get(rs, 0), Err.thresh(), Word.sub(64n, XE.Regs.get(rs, 0), Err.thresh()))
  +rs2 = XE.Regs.set_flags(rs1, fl)
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs1, 0), Err.thresh(), Word.sub(64n, XE.Regs.get(rs1, 0), Err.thresh()))))},
      XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs1, 0), Err.thresh(), Word.sub(64n, XE.Regs.get(rs1, 0), Err.thresh())))),
        Mc.StateOf(e, rs2, xbytes, bits),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 0), XE.Regs.get(rs, 0), St.regs.get.set_rip(rs, 0, rip1)) :
          {XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_flags(rs1, XW.Flags.sub(64n, _, Err.thresh(), Word.sub(64n, _, Err.thresh())))) == Mc.StateOf(e, rs2, xbytes, bits) : XE.State};
         Mc.state.with_r(e, rs, rs2, xbytes, bits))))
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), e2)

# 73 15: jae +21 (2B -> if ae then rip+23 else rip+2)
def step.jae_rel8_21.if(cae: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ecae: {XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs)) == cae : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(115), Sd.Byte.from_u32(21)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, Bool.pick(Word(64n), cae, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(23n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(2n)))), xbytes, bits)):
  match cae ecae:
    case True{} ecae_t:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(115), [Sd.Byte.from_u32(21)], 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.ae{}, XW.U64.from_nat(21n)}, {==}, cs, hc, +tail => {==})
      +econd: {XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs1)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs)), True{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.ae{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), ecae_t)
      +rip2 = Word.add(64n, rip, XW.U64.from_nat(23n))
      +erip2: {Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(21n)) == rip2 : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(21n)), Word.add(64n, rip1, XW.U64.from_nat(21n)), rip2,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(21n)), XE.Regs.rip(rs1), rip1, Mc.regs.rip.set_rip(rs, rip1)),
          Mc.add.rip.assoc(rip, 2n, 21n))
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(21n)),
          XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs1)), True{}, econd) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(21n)) == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step};
           %Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(21n)), rip2, erip2) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs1, _))} == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step};
           %Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, rip2), XE.Regs.set_rip(rs, rip2), Mc.regs.set_rip.set_rip(rs, rip1, rip2)) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), _)} == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs, rip2)),
             Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits), Mc.state.with_r(e, rs, XE.Regs.set_rip(rs, rip2), xbytes, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits), e2)
    case False{} ecae_f:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(115), [Sd.Byte.from_u32(21)], 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.ae{}, XW.U64.from_nat(21n)}, {==}, cs, hc, +tail => {==})
      +econd: {XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs1)) == False{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs)), False{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.ae{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), ecae_f)
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs1, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(21n)),
          XE.Step.next{Mc.StateOf(e, rs1, xbytes, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs1)), False{}, econd) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xbytes, bits), rs1, XW.U64.from_nat(21n)) == XE.Step.next{Mc.StateOf(e, rs1, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs1),
             Mc.StateOf(e, rs1, xbytes, bits), Mc.state.with_r(e, rs, rs1, xbytes, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), e2)

# EB 05: jmp +5 (2B -> rip' = rip + 7)
def step.jmp_rel8_5(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(235), Sd.Byte.from_u32(5)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +rip2 = Word.add(64n, rip, XW.U64.from_nat(7n))
  +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(235), [Sd.Byte.from_u32(5)], 13n, 2n,
    XS.Instr.jmp_rel{XW.U64.from_nat(5n)}, {==}, cs, hc, +tail => {==})
  +erip2: {Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(5n)) == rip2 : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(5n)), Word.add(64n, rip1, XW.U64.from_nat(5n)), rip2,
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(5n)), XE.Regs.rip(rs1), rip1, Mc.regs.rip.set_rip(rs, rip1)),
      Mc.add.rip.assoc(rip, 2n, 5n))
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(5n))))},
      XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)}, es,
      (%Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(5n)), rip2, erip2) :
        {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs1, _))} == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step};
       %Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, rip2), XE.Regs.set_rip(rs, rip2), Mc.regs.set_rip.set_rip(rs, rip1, rip2)) :
        {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), _)} == XE.Step.next{Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs, rip2)),
         Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits), Mc.state.with_r(e, rs, XE.Regs.set_rip(rs, rip2), xbytes, bits))))
  XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, XE.Regs.set_rip(rs, rip2), xbytes, bits), e2)

# Helper: Data VMA covers H.W64(256, off) for off in {64, 72, 96, 104}
def vmas.can.data_small(+e: Mc.Env, +off: U32, +nr: Bool, +nw: Bool,
  hhi: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  hnc: {H.carry(off, 8) == False{} : Bool},
  hle: {U32.is_le(U32.add(off, 8), 1048576) == True{} : Bool}) ->
  {XM.Vmas.can(Mc.Env.vmas(e), H.W64(256, off), XW.U64.from_nat(8n), nr, nw, False{}) == True{} : Bool}:
  match e hhi:
    case Mc.Env{+bss, +lo, +hi, _, +batch, +p0, +p1, _, _, _, _, _, _, _, _} hb:
      XMm.vmas.can.data(batch, p0, p1, bss, lo, hi, off, 8, nr, nw, hnc,
        Op.u32.le.trans(U32.add(off, 8), 1048576, bss, hle, Op.u32.ge.to_le(bss, 1048576, hb)))

# 49 8B 7F (64|72): mov rdi, [r15+64/72] (4B)
def step.load_rdi_r15(is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(127), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 72, 64))],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), 7,
      St.Bytes.load64(xbytes, H.W64(256, Bool.pick(U32, is_flat, 72, 64)))), xbytes, bits)):
  match is_flat hc:
    case False{} hc0:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.from_nat(64n)}
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(73), [Sd.Byte.from_u32(139), Sd.Byte.from_u32(127), Sd.Byte.from_u32(64)],
        11n, 4n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{7}, XS.Op.mem{ea}}, {==}, cs, hc0, +tail => {==})
      +addr = H.W64(256, 64)
      +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
        Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.from_nat(64n)), addr,
          Mc.ea.base(rs1, 15, XW.U64.from_nat(64n)),
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15)) :
            {Word.add(64n, _, XW.U64.from_nat(64n)) == addr : Word(64n)}; {==}))
      +val = St.Bytes.load64(xbytes, addr)
      +eld: {XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{val} : Maybe<&2, Word(64n)>} =
        Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e, xbytes), addr), Some{val},
          Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
          Mc.mem.load_u64.ok(e, xbytes, addr, vmas.can.data_small(e, 64, True{}, False{}, hbss, {==}, {==})))
      +rs2 = XE.Regs.set(rs1, 7, val)
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.mov.of(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{7}, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
          XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
          (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{val}, eld) :
            {XE.Exec.mov.of(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{7}, _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xbytes, bits), rs2, Mc.Env.mem(e, xbytes)),
             Mc.StateOf(e, rs2, xbytes, bits), Mc.state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), e2)
    case True{} hc1:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.from_nat(72n)}
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(73), [Sd.Byte.from_u32(139), Sd.Byte.from_u32(127), Sd.Byte.from_u32(72)],
        11n, 4n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{7}, XS.Op.mem{ea}}, {==}, cs, hc1, +tail => {==})
      +addr = H.W64(256, 72)
      +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
        Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.from_nat(72n)), addr,
          Mc.ea.base(rs1, 15, XW.U64.from_nat(72n)),
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15)) :
            {Word.add(64n, _, XW.U64.from_nat(72n)) == addr : Word(64n)}; {==}))
      +val = St.Bytes.load64(xbytes, addr)
      +eld: {XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{val} : Maybe<&2, Word(64n)>} =
        Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e, xbytes), addr), Some{val},
          Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
          Mc.mem.load_u64.ok(e, xbytes, addr, vmas.can.data_small(e, 72, True{}, False{}, hbss, {==}, {==})))
      +rs2 = XE.Regs.set(rs1, 7, val)
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.mov.of(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{7}, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
          XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
          (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{val}, eld) :
            {XE.Exec.mov.of(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{7}, _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xbytes, bits), rs2, Mc.Env.mem(e, xbytes)),
             Mc.StateOf(e, rs2, xbytes, bits), Mc.state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), e2)

# 49 8B 47 (64|72): mov rax, [r15+64/72] (4B)
def step.load_rax_r15(is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(71), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 72, 64))],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), 0,
      St.Bytes.load64(xbytes, H.W64(256, Bool.pick(U32, is_flat, 72, 64)))), xbytes, bits)):
  match is_flat hc:
    case False{} hc0:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.from_nat(64n)}
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(73), [Sd.Byte.from_u32(139), Sd.Byte.from_u32(71), Sd.Byte.from_u32(64)],
        11n, 4n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{0}, XS.Op.mem{ea}}, {==}, cs, hc0, +tail => {==})
      +addr = H.W64(256, 64)
      +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
        Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.from_nat(64n)), addr,
          Mc.ea.base(rs1, 15, XW.U64.from_nat(64n)),
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15)) :
            {Word.add(64n, _, XW.U64.from_nat(64n)) == addr : Word(64n)}; {==}))
      +val = St.Bytes.load64(xbytes, addr)
      +eld: {XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{val} : Maybe<&2, Word(64n)>} =
        Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e, xbytes), addr), Some{val},
          Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
          Mc.mem.load_u64.ok(e, xbytes, addr, vmas.can.data_small(e, 64, True{}, False{}, hbss, {==}, {==})))
      +rs2 = XE.Regs.set(rs1, 0, val)
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.mov.of(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{0}, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
          XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
          (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{val}, eld) :
            {XE.Exec.mov.of(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{0}, _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xbytes, bits), rs2, Mc.Env.mem(e, xbytes)),
             Mc.StateOf(e, rs2, xbytes, bits), Mc.state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), e2)
    case True{} hc1:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.from_nat(72n)}
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(73), [Sd.Byte.from_u32(139), Sd.Byte.from_u32(71), Sd.Byte.from_u32(72)],
        11n, 4n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{0}, XS.Op.mem{ea}}, {==}, cs, hc1, +tail => {==})
      +addr = H.W64(256, 72)
      +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
        Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.from_nat(72n)), addr,
          Mc.ea.base(rs1, 15, XW.U64.from_nat(72n)),
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15)) :
            {Word.add(64n, _, XW.U64.from_nat(72n)) == addr : Word(64n)}; {==}))
      +val = St.Bytes.load64(xbytes, addr)
      +eld: {XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{val} : Maybe<&2, Word(64n)>} =
        Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e, xbytes), addr), Some{val},
          Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
          Mc.mem.load_u64.ok(e, xbytes, addr, vmas.can.data_small(e, 72, True{}, False{}, hbss, {==}, {==})))
      +rs2 = XE.Regs.set(rs1, 0, val)
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.mov.of(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{0}, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
          XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
          (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{val}, eld) :
            {XE.Exec.mov.of(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{0}, _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xbytes, bits), rs2, Mc.Env.mem(e, xbytes)),
             Mc.StateOf(e, rs2, xbytes, bits), Mc.state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), e2)

# 49 89 57 (64|72): mov [r15+64/72], rdx (4B)
def step.store_r15_rdx(is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(87), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 72, 64))],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))),
      St.Bytes.store64(xbytes, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), XE.Regs.get(rs, 2)), bits)):
  match is_flat hc:
    case False{} hc0:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.from_nat(64n)}
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(73), [Sd.Byte.from_u32(137), Sd.Byte.from_u32(87), Sd.Byte.from_u32(64)],
        11n, 4n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{ea}, XS.Op.reg{2}}, {==}, cs, hc0, +tail => {==})
      +addr = H.W64(256, 64)
      +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
        Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.from_nat(64n)), addr,
          Mc.ea.base(rs1, 15, XW.U64.from_nat(64n)),
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15)) :
            {Word.add(64n, _, XW.U64.from_nat(64n)) == addr : Word(64n)}; {==}))
      +v = XE.Regs.get(rs, 2)
      +xb2 = St.Bytes.store64(xbytes, addr, v)
      +est: {XM.Mem.store_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 2)) == Some{Mc.Env.mem(e, xb2)} : Maybe<&2, XM.Mem>} =
        (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), addr, eaddr) : {XM.Mem.store_u64(Mc.Env.mem(e, xbytes), _, XE.Regs.get(rs1, 2)) == Some{Mc.Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 2), v, St.regs.get.set_rip(rs, 2, rip1)) : {XM.Mem.store_u64(Mc.Env.mem(e, xbytes), addr, _) == Some{Mc.Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
         Mc.mem.store_u64.ok(e, xbytes, addr, v, vmas.can.data_small(e, 64, False{}, True{}, hbss, {==}, {==})))
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs1, xb2, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Step.of_write(Mc.StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, XM.Mem.store_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 2)))),
          XE.Step.next{Mc.StateOf(e, rs1, xb2, bits)}, es,
          (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 2)), Some{Mc.Env.mem(e, xb2)}, est) :
            {XE.Step.of_write(Mc.StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, _)) == XE.Step.next{Mc.StateOf(e, rs1, xb2, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xb2)),
             Mc.StateOf(e, rs1, xb2, bits), Mc.state.with_rm(e, rs, rs1, xbytes, xb2, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xb2, bits), e2)
    case True{} hc1:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.from_nat(72n)}
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(73), [Sd.Byte.from_u32(137), Sd.Byte.from_u32(87), Sd.Byte.from_u32(72)],
        11n, 4n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{ea}, XS.Op.reg{2}}, {==}, cs, hc1, +tail => {==})
      +addr = H.W64(256, 72)
      +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
        Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.from_nat(72n)), addr,
          Mc.ea.base(rs1, 15, XW.U64.from_nat(72n)),
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15)) :
            {Word.add(64n, _, XW.U64.from_nat(72n)) == addr : Word(64n)}; {==}))
      +v = XE.Regs.get(rs, 2)
      +xb2 = St.Bytes.store64(xbytes, addr, v)
      +est: {XM.Mem.store_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 2)) == Some{Mc.Env.mem(e, xb2)} : Maybe<&2, XM.Mem>} =
        (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), addr, eaddr) : {XM.Mem.store_u64(Mc.Env.mem(e, xbytes), _, XE.Regs.get(rs1, 2)) == Some{Mc.Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 2), v, St.regs.get.set_rip(rs, 2, rip1)) : {XM.Mem.store_u64(Mc.Env.mem(e, xbytes), addr, _) == Some{Mc.Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
         Mc.mem.store_u64.ok(e, xbytes, addr, v, vmas.can.data_small(e, 72, False{}, True{}, hbss, {==}, {==})))
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs1, xb2, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Step.of_write(Mc.StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, XM.Mem.store_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 2)))),
          XE.Step.next{Mc.StateOf(e, rs1, xb2, bits)}, es,
          (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 2)), Some{Mc.Env.mem(e, xb2)}, est) :
            {XE.Step.of_write(Mc.StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, _)) == XE.Step.next{Mc.StateOf(e, rs1, xb2, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xbytes, bits), rs1, Mc.Env.mem(e, xb2)),
             Mc.StateOf(e, rs1, xb2, bits), Mc.state.with_rm(e, rs, rs1, xbytes, xb2, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xb2, bits), e2)

# 41 FF 67 (96|104): jmp qword [r15+96/104] (4B -> rip' = [r15+96/104])
def step.jmp_r15(is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(103), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 104, 96))],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, St.Bytes.load64(xbytes, H.W64(256, Bool.pick(U32, is_flat, 104, 96)))), xbytes, bits)):
  match is_flat hc:
    case False{} hc0:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.from_nat(96n)}
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(65), [Sd.Byte.from_u32(255), Sd.Byte.from_u32(103), Sd.Byte.from_u32(96)],
        11n, 4n, XS.Instr.jmp_rm{XS.Op.mem{ea}}, {==}, cs, hc0, +tail => {==})
      +addr = H.W64(256, 96)
      +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
        Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.from_nat(96n)), addr,
          Mc.ea.base(rs1, 15, XW.U64.from_nat(96n)),
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15)) :
            {Word.add(64n, _, XW.U64.from_nat(96n)) == addr : Word(64n)}; {==}))
      +tgt = St.Bytes.load64(xbytes, addr)
      +eld: {XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{tgt} : Maybe<&2, Word(64n)>} =
        Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e, xbytes), addr), Some{tgt},
          Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
          Mc.mem.load_u64.ok(e, xbytes, addr, vmas.can.data_small(e, 96, True{}, False{}, hbss, {==}, {==})))
      +rs2 = XE.Regs.set_rip(rs, tgt)
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.jmp_rm.of(Mc.StateOf(e, rs, xbytes, bits), rs1, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
          XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
          (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{tgt}, eld) :
            {XE.Exec.jmp_rm.of(Mc.StateOf(e, rs, xbytes, bits), rs1, _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
           %Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, tgt), rs2, Mc.regs.set_rip.set_rip(rs, rip1, tgt)) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), _)} == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs2),
             Mc.StateOf(e, rs2, xbytes, bits), Mc.state.with_r(e, rs, rs2, xbytes, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), e2)
    case True{} hc1:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.from_nat(104n)}
      +es = Mc.step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(65), [Sd.Byte.from_u32(255), Sd.Byte.from_u32(103), Sd.Byte.from_u32(104)],
        11n, 4n, XS.Instr.jmp_rm{XS.Op.mem{ea}}, {==}, cs, hc1, +tail => {==})
      +addr = H.W64(256, 104)
      +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
        Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.from_nat(104n)), addr,
          Mc.ea.base(rs1, 15, XW.U64.from_nat(104n)),
          (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15)) :
            {Word.add(64n, _, XW.U64.from_nat(104n)) == addr : Word(64n)}; {==}))
      +tgt = St.Bytes.load64(xbytes, addr)
      +eld: {XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{tgt} : Maybe<&2, Word(64n)>} =
        Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e, xbytes), addr), Some{tgt},
          Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
          Mc.mem.load_u64.ok(e, xbytes, addr, vmas.can.data_small(e, 104, True{}, False{}, hbss, {==}, {==})))
      +rs2 = XE.Regs.set_rip(rs, tgt)
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xbytes, bits)),
          XE.Exec.jmp_rm.of(Mc.StateOf(e, rs, xbytes, bits), rs1, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
          XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)}, es,
          (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{tgt}, eld) :
            {XE.Exec.jmp_rm.of(Mc.StateOf(e, rs, xbytes, bits), rs1, _) == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
           %Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, tgt), rs2, Mc.regs.set_rip.set_rip(rs, rip1, tgt)) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), _)} == XE.Step.next{Mc.StateOf(e, rs2, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xbytes, bits), rs2),
             Mc.StateOf(e, rs2, xbytes, bits), Mc.state.with_r(e, rs, rs2, xbytes, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), e2)

# 2B. Arithmetic & mremap <-> Wasm.grow32 correspondence
# ------------------------------------------------------

def cond.a.cmp(c: Cmp) -> {Bool.and(Bool.not(Cmp.is_lt(c)), Bool.not(Cmp.is_eq(c))) == Bool.not(Cmp.is_le(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def cond.a.sub(+a: Word(64n), +b: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.a{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))) == Bool.not(XW.U64.le_u(a, b)) : Bool}:
  +fl = XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))
  +eb: {XW.Cond.holds(XW.Cond.b{}, fl) == Cmp.is_lt(Word.cmp(64n, a, b)) : Bool} = X.cond.b.sub(64n, a, b)
  +ee: {XW.Cond.holds(XW.Cond.e{}, fl) == Cmp.is_eq(Word.cmp(64n, a, b)) : Bool} =
    Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, fl), Sd.Word.is_zero(64n, Word.sub(64n, a, b)), Cmp.is_eq(Word.cmp(64n, a, b)),
      X.cond.e.sub(64n, a, b), Op.cmp.eq(64n, a, b))
  (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.b{}, fl), Cmp.is_lt(Word.cmp(64n, a, b)), eb) :
    {Bool.and(Bool.not(_), Bool.not(XW.Cond.holds(XW.Cond.e{}, fl))) == Bool.not(XW.U64.le_u(a, b)) : Bool};
   %Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, fl), Cmp.is_eq(Word.cmp(64n, a, b)), ee) :
    {Bool.and(Bool.not(Cmp.is_lt(Word.cmp(64n, a, b))), Bool.not(_)) == Bool.not(XW.U64.le_u(a, b)) : Bool};
   cond.a.cmp(Word.cmp(64n, a, b)))

# Clean induction: if carry out of (a + b + c) is True, then (a + b + c) mod 2^n < a (for c=False)
def add_carry.cmp_ok(c: Bool, r: Cmp) -> Bool:
  match c:
    case False{}: Cmp.is_lt(r)
    case True{}: Cmp.is_le(r)

def cmp_fin.carry_ok.f(y: Bool, c: Bool, cr: Cmp,
  h: {add_carry.cmp_ok(Bool.and(y, c), cr) == True{} : Bool}) ->
  {add_carry.cmp_ok(c, Word.cmp.fin(Bool.xor(y, c), False{}, cr)) == True{} : Bool}:
  match y c cr h:
    case False{} False{} LT{} _: {==}
    case False{} False{} EQ{} hf: K.ff({False{} == True{} : Bool}, hf)
    case False{} False{} GT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case False{} True{} LT{} _: {==}
    case False{} True{} EQ{} hf: K.ff({False{} == True{} : Bool}, hf)
    case False{} True{} GT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} False{} LT{} _: {==}
    case True{} False{} EQ{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} False{} GT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} True{} LT{} _: {==}
    case True{} True{} EQ{} _: {==}
    case True{} True{} GT{} hf: K.ff({False{} == True{} : Bool}, hf)

def cmp_fin.carry_ok.t(y: Bool, c: Bool, cr: Cmp,
  h: {add_carry.cmp_ok(Bool.or(y, c), cr) == True{} : Bool}) ->
  {add_carry.cmp_ok(c, Word.cmp.fin(Bool.not(Bool.xor(y, c)), True{}, cr)) == True{} : Bool}:
  match y c cr h:
    case False{} False{} LT{} _: {==}
    case False{} False{} EQ{} hf: K.ff({False{} == True{} : Bool}, hf)
    case False{} False{} GT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case False{} True{} LT{} _: {==}
    case False{} True{} EQ{} _: {==}
    case False{} True{} GT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} False{} LT{} _: {==}
    case True{} False{} EQ{} _: {==}
    case True{} False{} GT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} True{} LT{} _: {==}
    case True{} True{} EQ{} _: {==}
    case True{} True{} GT{} hf: K.ff({False{} == True{} : Bool}, hf)

def add_carry.cmp(n: Nat, a: Word(n), b: Word(n), +c: Bool,
  h: {W.out(n, a, b, False{}, c) == True{} : Bool}) ->
  {add_carry.cmp_ok(c, Word.cmp(n, Word.adc(n, a, b, False{}, c), a)) == True{} : Bool}:
  match n a b c h:
    case 0n WNil{} WNil{} False{} hf:
      K.ff({False{} == True{} : Bool}, hf)
    case 0n WNil{} WNil{} True{} _:
      {==}
    case 1n++p WCon{False{}, +ta} WCon{+y, +tb} +c0 h0:
      cmp_fin.carry_ok.f(y, c0, Word.cmp(p, Word.adc(p, ta, tb, False{}, Bool.and(y, c0)), ta),
        add_carry.cmp(p, ta, tb, Bool.and(y, c0), h0))
    case 1n++p WCon{True{}, +ta} WCon{+y, +tb} +c0 h0:
      cmp_fin.carry_ok.t(y, c0, Word.cmp(p, Word.adc(p, ta, tb, False{}, Bool.or(y, c0)), ta),
        add_carry.cmp(p, ta, tb, Bool.or(y, c0), h0))

def cmp.ge_false_of_lt(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_ge(c) == False{} : Bool}:
  match c h:
    case LT{} _: {==}
    case EQ{} hf: K.ff({True{} == False{} : Bool}, hf)
    case GT{} hf: K.ff({True{} == False{} : Bool}, hf)

def u32.add.ge_false_of_carry(p: U32, d: U32, hc: {H.carry(p, d) == True{} : Bool}) ->
  {U32.is_ge(U32.add(p, d), p) == False{} : Bool}:
  match p d hc:
    case U32{+wp} U32{+wd} h:
      cmp.ge_false_of_lt(Word.cmp(32n, Word.adc(32n, wp, wd, False{}, False{}), wp),
        add_carry.cmp(32n, wp, wd, False{}, h))

def cmp.fin_tf_le(c: Cmp, h: {Cmp.is_le(Word.cmp.fin(True{}, False{}, c)) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c h:
    case LT{} _: {==}
    case EQ{} hf: K.ff({True{} == True{} : Bool}, hf)
    case GT{} hf: K.ff({False{} == True{} : Bool}, hf)

def word.le_zero.eq(n: Nat, w: Word(n), +h: {Cmp.is_le(Word.cmp(n, w, Word.zero(n))) == True{} : Bool}) ->
  {w == Word.zero(n) : Word(n)}:
  match n w h:
    case 0n WNil{} _: {==}
    case 1n++p WCon{False{}, +t} h0:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, t, Word.zero(p),
        word.le_zero.eq(p, t, (%Q.fin.same(False{}, Word.cmp(p, t, Word.zero(p))) : {Cmp.is_le(_) == True{} : Bool}; h0)))
    case 1n++p WCon{True{}, +t} +h0:
      +et = word.le_zero.eq(p, t, cmp.fin_tf_le(Word.cmp(p, t, Word.zero(p)), h0))
      +ec: {Cmp.is_le(Word.cmp.fin(True{}, False{}, Word.cmp(p, t, Word.zero(p)))) == False{} : Bool} =
        (%Equal.sym(Word(p), t, Word.zero(p), et) : {Cmp.is_le(Word.cmp.fin(True{}, False{}, Word.cmp(p, _, Word.zero(p)))) == False{} : Bool};
         %Equal.sym(Cmp, Word.cmp(p, Word.zero(p), Word.zero(p)), EQ{}, X.cmp.refl(p, Word.zero(p))) : {Cmp.is_le(Word.cmp.fin(True{}, False{}, _)) == False{} : Bool}; {==})
      K.ff({WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)},
        Equal.trans(Bool, False{}, Cmp.is_le(Word.cmp.fin(True{}, False{}, Word.cmp(p, t, Word.zero(p)))), True{},
          Equal.sym(Bool, Cmp.is_le(Word.cmp.fin(True{}, False{}, Word.cmp(p, t, Word.zero(p)))), False{}, ec), h0))

def u32.le0.eq(u: U32, h: {U32.is_le(u, 0) == True{} : Bool}) -> {u == 0 : U32}:
  match u h:
    case U32{+w} h0:
      Equal.cong(Word(32n), U32, z => U32{z}, w, Word.zero(32n), word.le_zero.eq(32n, w, h0))

# Wasm.limit32(pages, None{}) <= 65536 and Sys.limit_bytes(pages) == Shl16(H.W64(0, Wasm.limit32(pages, None{})))
def wasm_limit32.le_65536.if(b: Bool, +pages: Word(64n), +eb: {XW.U64.le_u(pages, H.W64(0, 65536)) == b : Bool}) ->
  {U32.is_le(Ex.Wasm.limit32(pages, None{}), 65536) == True{} : Bool}:
  match b eb:
    case True{} +ht:
      %Equal.sym(Bool, XW.U64.le_u(pages, H.W64(0, 65536)), True{}, ht) :
        {U32.is_le(Bool.pick(U32, _, Ex.Wasm.u32(pages), 65536), 65536) == True{} : Bool}
      +hcmp: {Cmp.is_le(W.seq(U32.cmp(St.Hi(pages), 0), U32.cmp(St.Lo(pages), 65536))) == True{} : Bool} =
        (%XMm.w64.cmp.hi(pages, H.W64(0, 65536)) : {Cmp.is_le(_) == True{} : Bool}; ht)
      +hhi0: {U32.is_le(St.Hi(pages), 0) == True{} : Bool} = Iv.seq.le.hi(U32.cmp(St.Hi(pages), 0), U32.cmp(St.Lo(pages), 65536), hcmp)
      +ehi: {St.Hi(pages) == 0 : U32} = u32.le0.eq(St.Hi(pages), hhi0)
      %ehi : {Cmp.is_le(W.seq(U32.cmp(_, 0), U32.cmp(St.Lo(pages), 65536))) == True{} : Bool}
      hcmp
    case False{} hf:
      %Equal.sym(Bool, XW.U64.le_u(pages, H.W64(0, 65536)), False{}, hf) :
        {U32.is_le(Bool.pick(U32, _, Ex.Wasm.u32(pages), 65536), 65536) == True{} : Bool}
      {==}

def wasm_limit32.le_65536(+pages: Word(64n)) -> {U32.is_le(Ex.Wasm.limit32(pages, None{}), 65536) == True{} : Bool}:
  wasm_limit32.le_65536.if(XW.U64.le_u(pages, H.W64(0, 65536)), pages, {==})

def limit_cap.eq.if(b: Bool, +pages: Word(64n), +eb: {XW.U64.le_u(pages, H.W64(0, 65536)) == b : Bool}) ->
  {XE.If.u64(XW.U64.le_u(pages, H.W64(0, 65536)), pages, u => H.W64(0, 65536)) == H.W64(0, Ex.Wasm.limit32(pages, None{})) : Word(64n)}:
  match b eb:
    case True{} +ht:
      %Equal.sym(Bool, XW.U64.le_u(pages, H.W64(0, 65536)), True{}, ht) :
        {XE.If.u64(_, pages, u => H.W64(0, 65536)) == H.W64(0, Bool.pick(U32, _, Ex.Wasm.u32(pages), 65536)) : Word(64n)}
      +hcmp: {Cmp.is_le(W.seq(U32.cmp(St.Hi(pages), 0), U32.cmp(St.Lo(pages), 65536))) == True{} : Bool} =
        (%XMm.w64.cmp.hi(pages, H.W64(0, 65536)) : {Cmp.is_le(_) == True{} : Bool}; ht)
      +hhi0: {U32.is_le(St.Hi(pages), 0) == True{} : Bool} = Iv.seq.le.hi(U32.cmp(St.Hi(pages), 0), U32.cmp(St.Lo(pages), 65536), hcmp)
      +ehi: {St.Hi(pages) == 0 : U32} = u32.le0.eq(St.Hi(pages), hhi0)
      Equal.trans(Word(64n), pages, H.W64(St.Hi(pages), St.Lo(pages)), H.W64(0, St.Lo(pages)),
        Equal.sym(Word(64n), H.W64(St.Hi(pages), St.Lo(pages)), pages, W.cat.eta(32n, 32n, pages)),
        Equal.cong(U32, Word(64n), z => H.W64(z, St.Lo(pages)), St.Hi(pages), 0, ehi))
    case False{} hf:
      %Equal.sym(Bool, XW.U64.le_u(pages, H.W64(0, 65536)), False{}, hf) :
        {XE.If.u64(_, pages, u => H.W64(0, 65536)) == H.W64(0, Bool.pick(U32, _, Ex.Wasm.u32(pages), 65536)) : Word(64n)}
      {==}

def limit_bytes.eq(+pages: Word(64n)) ->
  {XE.Sys.limit_bytes(pages) == XMm.Shl16(H.W64(0, Ex.Wasm.limit32(pages, None{}))) : Word(64n)}:
  Equal.cong(Word(64n), Word(64n), z => XMm.Shl16(z),
    XE.If.u64(XW.U64.le_u(pages, H.W64(0, 65536)), pages, u => H.W64(0, 65536)),
    H.W64(0, Ex.Wasm.limit32(pages, None{})),
    limit_cap.eq.if(XW.U64.le_u(pages, H.W64(0, 65536)), pages, {==}))

# Shl16 properties for PagesOk(H.W64(0, n))
def pages_ok.of_u32(+n: U32, h: {U32.is_le(n, 65536) == True{} : Bool}) -> XMm.PagesOk(H.W64(0, n)):
  (%Equal.sym(Cmp, Word.cmp(64n, H.W64(0, n), H.W64(0, 65536)), W.seq(EQ{}, U32.cmp(n, 65536)), H.cmp(0, n, 0, 65536)) :
    {Cmp.is_le(_) == True{} : Bool}; h)

def seq.eq_r(c: Cmp) -> {W.seq(c, EQ{}) == c : Cmp}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def cmp.shl16.pages(+a: Word(64n), +b: Word(64n), ha: XMm.PagesOk(a), hb: XMm.PagesOk(b)) ->
  {Word.cmp(64n, XMm.Shl16(a), XMm.Shl16(b)) == Word.cmp(64n, a, b) : Cmp}:
  +a17 = Sd.Word.low(17n, 47n, a)
  +b17 = Sd.Word.low(17n, 47n, b)
  +ea = XMm.pages_ok.decomp(a, ha)
  +eb = XMm.pages_ok.decomp(b, hb)
  +es_a: {XMm.Shl16(a) == Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, a17, Word.zero(31n))) : Word(64n)} =
    Equal.trans(Word(64n), XMm.Shl16(a), XMm.Shl16(Sd.Word.cat(17n, 47n, a17, Word.zero(47n))),
      Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, a17, Word.zero(31n))),
      Equal.cong(Word(64n), Word(64n), z => XMm.Shl16(z), a, Sd.Word.cat(17n, 47n, a17, Word.zero(47n)), ea),
      XMm.shl16.zero47(a17))
  +es_b: {XMm.Shl16(b) == Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, b17, Word.zero(31n))) : Word(64n)} =
    Equal.trans(Word(64n), XMm.Shl16(b), XMm.Shl16(Sd.Word.cat(17n, 47n, b17, Word.zero(47n))),
      Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, b17, Word.zero(31n))),
      Equal.cong(Word(64n), Word(64n), z => XMm.Shl16(z), b, Sd.Word.cat(17n, 47n, b17, Word.zero(47n)), eb),
      XMm.shl16.zero47(b17))
  +c1: {Word.cmp(64n, XMm.Shl16(a), XMm.Shl16(b)) == Word.cmp(17n, a17, b17) : Cmp} =
    (%Equal.sym(Word(64n), XMm.Shl16(a), Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, a17, Word.zero(31n))), es_a) : {Word.cmp(64n, _, XMm.Shl16(b)) == Word.cmp(17n, a17, b17) : Cmp};
     %Equal.sym(Word(64n), XMm.Shl16(b), Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, b17, Word.zero(31n))), es_b) : {Word.cmp(64n, Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, a17, Word.zero(31n))), _) == Word.cmp(17n, a17, b17) : Cmp};
     Equal.trans(Cmp,
       Word.cmp(64n, Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, a17, Word.zero(31n))), Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, b17, Word.zero(31n)))),
       W.seq(Word.cmp(48n, Sd.Word.cat(17n, 31n, a17, Word.zero(31n)), Sd.Word.cat(17n, 31n, b17, Word.zero(31n))), EQ{}),
       Word.cmp(17n, a17, b17),
       W.cmp.cat(16n, 48n, Word.zero(16n), Word.zero(16n), Sd.Word.cat(17n, 31n, a17, Word.zero(31n)), Sd.Word.cat(17n, 31n, b17, Word.zero(31n))),
       Equal.trans(Cmp,
         W.seq(Word.cmp(48n, Sd.Word.cat(17n, 31n, a17, Word.zero(31n)), Sd.Word.cat(17n, 31n, b17, Word.zero(31n))), EQ{}),
         Word.cmp(48n, Sd.Word.cat(17n, 31n, a17, Word.zero(31n)), Sd.Word.cat(17n, 31n, b17, Word.zero(31n))),
         Word.cmp(17n, a17, b17),
         seq.eq_r(Word.cmp(48n, Sd.Word.cat(17n, 31n, a17, Word.zero(31n)), Sd.Word.cat(17n, 31n, b17, Word.zero(31n)))),
         W.cmp.cat(17n, 31n, a17, b17, Word.zero(31n), Word.zero(31n)))))
  +c2: {Word.cmp(64n, a, b) == Word.cmp(17n, a17, b17) : Cmp} =
    (%Equal.sym(Word(64n), a, Sd.Word.cat(17n, 47n, a17, Word.zero(47n)), ea) : {Word.cmp(64n, _, b) == Word.cmp(17n, a17, b17) : Cmp};
     %Equal.sym(Word(64n), b, Sd.Word.cat(17n, 47n, b17, Word.zero(47n)), eb) : {Word.cmp(64n, Sd.Word.cat(17n, 47n, a17, Word.zero(47n)), _) == Word.cmp(17n, a17, b17) : Cmp};
     W.cmp.cat(17n, 47n, a17, b17, Word.zero(47n), Word.zero(47n)))
  Equal.trans(Cmp, Word.cmp(64n, XMm.Shl16(a), XMm.Shl16(b)), Word.cmp(17n, a17, b17), Word.cmp(64n, a, b), c1, Equal.sym(Cmp, Word.cmp(64n, a, b), Word.cmp(17n, a17, b17), c2))

def shl16.le_u.u32(+n: U32, +lim: U32, hn: {U32.is_le(n, 65536) == True{} : Bool}, hlim: {U32.is_le(lim, 65536) == True{} : Bool}) ->
  {XW.U64.le_u(XMm.Shl16(H.W64(0, n)), XMm.Shl16(H.W64(0, lim))) == U32.is_le(n, lim) : Bool}:
  Equal.trans(Bool, XW.U64.le_u(XMm.Shl16(H.W64(0, n)), XMm.Shl16(H.W64(0, lim))),
    XW.U64.le_u(H.W64(0, n), H.W64(0, lim)), U32.is_le(n, lim),
    Equal.cong(Cmp, Bool, z => Cmp.is_le(z), Word.cmp(64n, XMm.Shl16(H.W64(0, n)), XMm.Shl16(H.W64(0, lim))),
      Word.cmp(64n, H.W64(0, n), H.W64(0, lim)), cmp.shl16.pages(H.W64(0, n), H.W64(0, lim), pages_ok.of_u32(n, hn), pages_ok.of_u32(lim, hlim))),
    Equal.cong(Cmp, Bool, z => Cmp.is_le(z), Word.cmp(64n, H.W64(0, n), H.W64(0, lim)), W.seq(EQ{}, U32.cmp(n, lim)), H.cmp(0, n, 0, lim)))

# Page.round4k(Shl16(p)) == Shl16(p) for PagesOk(p)
def round4k.shl16(+p: Word(64n), hp: XMm.PagesOk(p)) -> {XM.Page.round4k(XMm.Shl16(p)) == XMm.Shl16(p) : Word(64n)}:
  +p17 = Sd.Word.low(17n, 47n, p)
  +ep = XMm.pages_ok.decomp(p, hp)
  +es: {XMm.Shl16(p) == Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n))) : Word(64n)} =
    Equal.trans(Word(64n), XMm.Shl16(p), XMm.Shl16(Sd.Word.cat(17n, 47n, p17, Word.zero(47n))),
      Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n))),
      Equal.cong(Word(64n), Word(64n), z => XMm.Shl16(z), p, Sd.Word.cat(17n, 47n, p17, Word.zero(47n)), ep),
      XMm.shl16.zero47(p17))
  +hi52 = Sd.Word.cat(4n, 48n, Word.zero(4n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n)))
  +es2: {XMm.Shl16(p) == Sd.Word.cat(12n, 52n, Word.zero(12n), hi52) : Word(64n)} = es
  %Equal.sym(Word(64n), XMm.Shl16(p), Sd.Word.cat(12n, 52n, Word.zero(12n), hi52), es2) : {XM.Page.round4k(_) == _ : Word(64n)}
  Equal.trans(Word(64n), XM.Page.round4k(Sd.Word.cat(12n, 52n, Word.zero(12n), hi52)),
    Sd.Word.cat(12n, 52n, Word.zero(12n), Word.adc(52n, hi52, Word.zero(52n), False{}, False{})),
    Sd.Word.cat(12n, 52n, Word.zero(12n), hi52),
    En.round4k.parts(Word.zero(12n), hi52),
    Equal.cong(Word(52n), Word(64n), z => Sd.Word.cat(12n, 52n, Word.zero(12n), z),
      Word.adc(52n, hi52, Word.zero(52n), False{}, False{}), hi52, X.adc.zero(52n, hi52)))

# Shl16(H.W64(0, n)) > 0 when n >= 1 and n <= 65536
def cmp.gt_of_swap_lt(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_gt(XMm.cmp.flip(c)) == True{} : Bool}:
  match c h:
    case LT{} _: {==}
    case EQ{} hf: K.ff({False{} == True{} : Bool}, hf)
    case GT{} hf: K.ff({False{} == True{} : Bool}, hf)

def shl16.gt_zero(n: U32, hge1: {U32.is_ge(n, 1) == True{} : Bool}, hn: {U32.is_le(n, 65536) == True{} : Bool}) ->
  {XW.U64.gt_u(XMm.Shl16(H.W64(0, n)), XW.U64.zero()) == True{} : Bool}:
  match n hge1 hn:
    case U32{+wn} h1 h2:
      +h0: {XMm.Shl16(XW.U64.zero()) == XW.U64.zero() : Word(64n)} = {==}
      %h0 : {XW.U64.gt_u(XMm.Shl16(H.W64(0, U32{wn})), _) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(64n, XMm.Shl16(H.W64(0, U32{wn})), XMm.Shl16(XW.U64.zero())), Word.cmp(64n, H.W64(0, U32{wn}), XW.U64.zero()),
        cmp.shl16.pages(H.W64(0, U32{wn}), XW.U64.zero(), pages_ok.of_u32(U32{wn}, h2), {==})) : {Cmp.is_gt(_) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(64n, H.W64(0, U32{wn}), H.W64(0, 0)), W.seq(EQ{}, Word.cmp(32n, wn, H.bits(0))), H.cmp(0, U32{wn}, 0, 0)) : {Cmp.is_gt(_) == True{} : Bool}
      +hlt: {Cmp.is_lt(Word.cmp(32n, H.bits(0), wn)) == True{} : Bool} = Q.lt.le.trans(0, 1, U32{wn}, {==}, Op.u32.ge.to_le(U32{wn}, 1, h1))
      %Equal.sym(Cmp, Word.cmp(32n, wn, H.bits(0)), XMm.cmp.flip(Word.cmp(32n, H.bits(0), wn)), XMm.cmp.swap(32n, wn, H.bits(0))) : {Cmp.is_gt(_) == True{} : Bool}
      cmp.gt_of_swap_lt(Word.cmp(32n, H.bits(0), wn), hlt)

# Shl16(H.W64(0, n)) <= Mmap.stride() (H.W64(2, 0)) when n <= 65536
def shl16.le_stride(+n: U32, hn: {U32.is_le(n, 65536) == True{} : Bool}) ->
  {XW.U64.le_u(XMm.Shl16(H.W64(0, n)), XM.Mmap.stride()) == True{} : Bool}:
  XMm.u64.le.of_hi_lt(XMm.Shl16(H.W64(0, n)), XM.Mmap.stride(),
    XMm.cmp.trans.le_lt(32n, H.bits(St.Hi(XMm.Shl16(H.W64(0, n)))), H.bits(1), H.bits(2),
      XMm.shl16.hi_le1(H.W64(0, n), pages_ok.of_u32(n, hn)), {==}))

# Mem.mremap succeeds for Heap/Flat with Shl16(H.W64(0, n)) when 1 <= n <= 65536
def mem.mremap.ok(is_flat: Bool, +e: Mc.Env, +xbytes: XM.Bytes, +n: U32,
  hge1: {U32.is_ge(n, 1) == True{} : Bool}, +hn: {U32.is_le(n, 65536) == True{} : Bool}) ->
  {XM.Mem.mremap(Mc.Env.mem(e, xbytes), Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()), XMm.Shl16(H.W64(0, n))) ==
    Some{Mc.Env.mem(Env.with_grow(e, is_flat, H.W64(0, n), Env.grows(e)), xbytes)} : Maybe<&2, XM.Mem>}:
  match is_flat e:
    case False{} Mc.Env{+bss, +lo, +hi, _, +batch, +p0, +p1, +nxt, _, _, _, _, _, _, _}:
      +sz = XMm.Shl16(H.W64(0, n))
      +er = round4k.shl16(H.W64(0, n), pages_ok.of_u32(n, hn))
      +hgt = shl16.gt_zero(n, hge1, hn)
      +hle = shl16.le_stride(n, hn)
      +eok: {Bool.and(XW.U64.gt_u(XM.Page.round4k(sz), XW.U64.zero()), XW.U64.le_u(XM.Page.round4k(sz), XM.Mmap.stride())) == True{} : Bool} =
        (%Equal.sym(Word(64n), XM.Page.round4k(sz), sz, er) : {Bool.and(XW.U64.gt_u(_, XW.U64.zero()), XW.U64.le_u(_, XM.Mmap.stride())) == True{} : Bool};
         %Equal.sym(Bool, XW.U64.gt_u(sz, XW.U64.zero()), True{}, hgt) : {Bool.and(_, XW.U64.le_u(sz, XM.Mmap.stride())) == True{} : Bool}; hle)
      +ev: {XM.Vmas.resize(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), St.Heap.va(), XM.Page.round4k(sz)) == Some{XMm.Vmas.of(batch, H.W64(0, n), p1, bss, lo, hi)} : Maybe<&2, List<&2, XM.Vma>>} =
        (%Equal.sym(Word(64n), XM.Page.round4k(sz), sz, er) : {XM.Vmas.resize(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), St.Heap.va(), _) == Some{XMm.Vmas.of(batch, H.W64(0, n), p1, bss, lo, hi)} : Maybe<&2, List<&2, XM.Vma>>};
         XMm.vmas.resize.heap(batch, p0, H.W64(0, n), p1, bss, lo, hi))
      %Equal.sym(Bool, Bool.and(XW.U64.gt_u(XM.Page.round4k(sz), XW.U64.zero()), XW.U64.le_u(XM.Page.round4k(sz), XM.Mmap.stride())), True{}, eok) :
        {XM.Mem.mremap.if(_, XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt, St.Heap.va(), XM.Page.round4k(sz)) == Some{XM.Mem{XMm.Vmas.of(batch, H.W64(0, n), p1, bss, lo, hi), xbytes, nxt}} : Maybe<&2, XM.Mem>}
      %Equal.sym(Maybe<&2, List<&2, XM.Vma>>, XM.Vmas.resize(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), St.Heap.va(), XM.Page.round4k(sz)), Some{XMm.Vmas.of(batch, H.W64(0, n), p1, bss, lo, hi)}, ev) :
        {XM.Mem.mremap.of(_, xbytes, nxt) == Some{XM.Mem{XMm.Vmas.of(batch, H.W64(0, n), p1, bss, lo, hi), xbytes, nxt}} : Maybe<&2, XM.Mem>}
      {==}
    case True{} Mc.Env{+bss, +lo, +hi, _, +batch, +p0, +p1, +nxt, _, _, _, _, _, _, _}:
      +sz = XMm.Shl16(H.W64(0, n))
      +er = round4k.shl16(H.W64(0, n), pages_ok.of_u32(n, hn))
      +hgt = shl16.gt_zero(n, hge1, hn)
      +hle = shl16.le_stride(n, hn)
      +eok: {Bool.and(XW.U64.gt_u(XM.Page.round4k(sz), XW.U64.zero()), XW.U64.le_u(XM.Page.round4k(sz), XM.Mmap.stride())) == True{} : Bool} =
        (%Equal.sym(Word(64n), XM.Page.round4k(sz), sz, er) : {Bool.and(XW.U64.gt_u(_, XW.U64.zero()), XW.U64.le_u(_, XM.Mmap.stride())) == True{} : Bool};
         %Equal.sym(Bool, XW.U64.gt_u(sz, XW.U64.zero()), True{}, hgt) : {Bool.and(_, XW.U64.le_u(sz, XM.Mmap.stride())) == True{} : Bool}; hle)
      +ev: {XM.Vmas.resize(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), St.Flat.va(), XM.Page.round4k(sz)) == Some{XMm.Vmas.of(batch, p0, H.W64(0, n), bss, lo, hi)} : Maybe<&2, List<&2, XM.Vma>>} =
        (%Equal.sym(Word(64n), XM.Page.round4k(sz), sz, er) : {XM.Vmas.resize(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), St.Flat.va(), _) == Some{XMm.Vmas.of(batch, p0, H.W64(0, n), bss, lo, hi)} : Maybe<&2, List<&2, XM.Vma>>};
         XMm.vmas.resize.flat(batch, p0, p1, H.W64(0, n), bss, lo, hi))
      %Equal.sym(Bool, Bool.and(XW.U64.gt_u(XM.Page.round4k(sz), XW.U64.zero()), XW.U64.le_u(XM.Page.round4k(sz), XM.Mmap.stride())), True{}, eok) :
        {XM.Mem.mremap.if(_, XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt, St.Flat.va(), XM.Page.round4k(sz)) == Some{XM.Mem{XMm.Vmas.of(batch, p0, H.W64(0, n), bss, lo, hi), xbytes, nxt}} : Maybe<&2, XM.Mem>}
      %Equal.sym(Maybe<&2, List<&2, XM.Vma>>, XM.Vmas.resize(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), St.Flat.va(), XM.Page.round4k(sz)), Some{XMm.Vmas.of(batch, p0, H.W64(0, n), bss, lo, hi)}, ev) :
        {XM.Mem.mremap.of(_, xbytes, nxt) == Some{XM.Mem{XMm.Vmas.of(batch, p0, H.W64(0, n), bss, lo, hi), xbytes, nxt}} : Maybe<&2, XM.Mem>}
      {==}

def list.drop0(xs: List<&2, Bool>) -> {List.drop(&2, Bool, xs, 0n) == xs : List<&2, Bool>}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

# 0F 05: syscall mremap (2B) — unified across all 3 outcomes (fits=False, fits=True & grants=False, fits=True & grants=True)
def step.syscall_mremap.body(fits: Bool, gs: List<&2, Bool>, is_flat: Bool,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +nxt: Word(64n),
  +depth: Nat, +pages: Word(64n), +calls: List<&2, Nat>, +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +rs1: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>, +n: U32,
  +hge1: {U32.is_ge(n, 1) == True{} : Bool}, +hn: {U32.is_le(n, 65536) == True{} : Bool}) ->
  {XE.Sys.mremap.fit(fits,
    XE.State{rs1, XM.Mem{XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt}, depth, pages, gs, calls, bits, stdin, stdout, mode},
    rs1, XM.Mem{XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt},
    Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()), XMm.Shl16(H.W64(0, n)), gs) ==
   XE.Step.next{Mc.StateOf(
     Bool.pick(Mc.Env, Bool.and(fits, Ex.Wasm.grants(gs)),
       Env.with_grow(Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, gs, calls, stdin, stdout, mode}, is_flat, H.W64(0, n), List.drop(&2, Bool, gs, 1n)),
       Env.with_grows(Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, gs, calls, stdin, stdout, mode}, Bool.pick(List<&2, Bool>, fits, List.drop(&2, Bool, gs, 1n), gs))),
     XE.Sys.clobber(rs1, Bool.pick(Word(64n), Bool.and(fits, Ex.Wasm.grants(gs)), Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()), XE.Err.enomem())),
     xbytes, bits)} : XE.Step}:
  match fits gs is_flat:
    case False{} _ _:
      {==}
    case True{} Nil{} False{}:
      +e: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, Nil{}, calls, stdin, stdout, mode}
      +em = mem.mremap.ok(False{}, e, xbytes, n, hge1, hn)
      %Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.mremap(Mc.Env.mem(e, xbytes), St.Heap.va(), XMm.Shl16(H.W64(0, n))), Some{Mc.Env.mem(Env.with_grow(e, False{}, H.W64(0, n), Nil{}), xbytes)}, em) :
        {XE.Sys.mremap.done(Mc.StateOf(e, rs1, xbytes, bits), rs1, St.Heap.va(), Nil{}, _) ==
         XE.Step.next{Mc.StateOf(Env.with_grow(e, False{}, H.W64(0, n), Nil{}), XE.Sys.clobber(rs1, St.Heap.va()), xbytes, bits)} : XE.Step}
      {==}
    case True{} Nil{} True{}:
      +e: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, Nil{}, calls, stdin, stdout, mode}
      +em = mem.mremap.ok(True{}, e, xbytes, n, hge1, hn)
      %Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.mremap(Mc.Env.mem(e, xbytes), St.Flat.va(), XMm.Shl16(H.W64(0, n))), Some{Mc.Env.mem(Env.with_grow(e, True{}, H.W64(0, n), Nil{}), xbytes)}, em) :
        {XE.Sys.mremap.done(Mc.StateOf(e, rs1, xbytes, bits), rs1, St.Flat.va(), Nil{}, _) ==
         XE.Step.next{Mc.StateOf(Env.with_grow(e, True{}, H.W64(0, n), Nil{}), XE.Sys.clobber(rs1, St.Flat.va()), xbytes, bits)} : XE.Step}
      {==}
    case True{} Con{True{}, +gs2} False{}:
      +e: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, Con{True{}, gs2}, calls, stdin, stdout, mode}
      +em = mem.mremap.ok(False{}, e, xbytes, n, hge1, hn)
      %Equal.sym(List<&2, Bool>, List.drop(&2, Bool, gs2, 0n), gs2, list.drop0(gs2)) :
        {XE.Sys.mremap.done(Mc.StateOf(e, rs1, xbytes, bits), rs1, St.Heap.va(), gs2, XM.Mem.mremap(Mc.Env.mem(e, xbytes), St.Heap.va(), XMm.Shl16(H.W64(0, n)))) ==
         XE.Step.next{Mc.StateOf(Env.with_grow(e, False{}, H.W64(0, n), _), XE.Sys.clobber(rs1, St.Heap.va()), xbytes, bits)} : XE.Step}
      %Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.mremap(Mc.Env.mem(e, xbytes), St.Heap.va(), XMm.Shl16(H.W64(0, n))), Some{Mc.Env.mem(Env.with_grow(e, False{}, H.W64(0, n), Con{True{}, gs2}), xbytes)}, em) :
        {XE.Sys.mremap.done(Mc.StateOf(e, rs1, xbytes, bits), rs1, St.Heap.va(), gs2, _) ==
         XE.Step.next{Mc.StateOf(Env.with_grow(e, False{}, H.W64(0, n), gs2), XE.Sys.clobber(rs1, St.Heap.va()), xbytes, bits)} : XE.Step}
      {==}
    case True{} Con{True{}, +gs2} True{}:
      +e: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, Con{True{}, gs2}, calls, stdin, stdout, mode}
      +em = mem.mremap.ok(True{}, e, xbytes, n, hge1, hn)
      %Equal.sym(List<&2, Bool>, List.drop(&2, Bool, gs2, 0n), gs2, list.drop0(gs2)) :
        {XE.Sys.mremap.done(Mc.StateOf(e, rs1, xbytes, bits), rs1, St.Flat.va(), gs2, XM.Mem.mremap(Mc.Env.mem(e, xbytes), St.Flat.va(), XMm.Shl16(H.W64(0, n)))) ==
         XE.Step.next{Mc.StateOf(Env.with_grow(e, True{}, H.W64(0, n), _), XE.Sys.clobber(rs1, St.Flat.va()), xbytes, bits)} : XE.Step}
      %Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.mremap(Mc.Env.mem(e, xbytes), St.Flat.va(), XMm.Shl16(H.W64(0, n))), Some{Mc.Env.mem(Env.with_grow(e, True{}, H.W64(0, n), Con{True{}, gs2}), xbytes)}, em) :
        {XE.Sys.mremap.done(Mc.StateOf(e, rs1, xbytes, bits), rs1, St.Flat.va(), gs2, _) ==
         XE.Step.next{Mc.StateOf(Env.with_grow(e, True{}, H.W64(0, n), gs2), XE.Sys.clobber(rs1, St.Flat.va()), xbytes, bits)} : XE.Step}
      {==}
    case True{} Con{False{}, +gs2} _:
      %Equal.sym(List<&2, Bool>, List.drop(&2, Bool, gs2, 0n), gs2, list.drop0(gs2)) :
        {XE.Step.next{XE.State{XE.Sys.clobber(rs1, XE.Err.enomem()), XM.Mem{XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt}, depth, pages, gs2, calls, bits, stdin, stdout, mode}} ==
         XE.Step.next{XE.State{XE.Sys.clobber(rs1, XE.Err.enomem()), XM.Mem{XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt}, depth, pages, _, calls, bits, stdin, stdout, mode}} : XE.Step}
      {==}

def step.syscall_mremap(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +n: U32, +hge1: {U32.is_ge(n, 1) == True{} : Bool}, +hn: {U32.is_le(n, 65536) == True{} : Bool},
  +erax: {XE.Regs.get(rs, 0) == XW.U64.from_nat(25n) : Word(64n)},
  +erdi: {XE.Regs.get(rs, 7) == Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()) : Word(64n)},
  +erdx: {XE.Regs.get(rs, 2) == XMm.Shl16(H.W64(0, n)) : Word(64n)},
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(15), Sd.Byte.from_u32(5)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(
      Bool.pick(Mc.Env, Bool.and(U32.is_le(n, Ex.Wasm.limit32(Env.pages(e), None{})), Ex.Wasm.grants(Env.grows(e))),
        Env.with_grow(e, is_flat, H.W64(0, n), List.drop(&2, Bool, Env.grows(e), 1n)),
        Env.with_grows(e, Bool.pick(List<&2, Bool>, U32.is_le(n, Ex.Wasm.limit32(Env.pages(e), None{})), List.drop(&2, Bool, Env.grows(e), 1n), Env.grows(e)))),
      XE.Sys.clobber(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(2n))),
        Bool.pick(Word(64n), Bool.and(U32.is_le(n, Ex.Wasm.limit32(Env.pages(e), None{})), Ex.Wasm.grants(Env.grows(e))),
          Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()), XE.Err.enomem())),
      xbytes, bits)):
  match e cs hc:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +gs, +calls, +stdin, +stdout, +mode} cs0 hc0:
      +e0: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, gs, calls, stdin, stdout, mode}
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +addr = Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va())
      +es = Mc.step.of(e0, rs, xbytes, bits, Sd.Byte.from_u32(15), [Sd.Byte.from_u32(5)], 13n, 2n, XS.Instr.syscall{}, {==}, cs0, hc0, +tail => {==})
      +er0: {XE.Regs.get(rs1, 0) == XW.U64.from_nat(25n) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 0), XE.Regs.get(rs, 0), XW.U64.from_nat(25n), St.regs.get.set_rip(rs, 0, rip1), erax)
      +er7: {XE.Regs.get(rs1, 7) == addr : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 7), XE.Regs.get(rs, 7), addr, St.regs.get.set_rip(rs, 7, rip1), erdi)
      +er2: {XE.Regs.get(rs1, 2) == XMm.Shl16(H.W64(0, n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 2), XE.Regs.get(rs, 2), XMm.Shl16(H.W64(0, n)), St.regs.get.set_rip(rs, 2, rip1), erdx)
      +lim = Ex.Wasm.limit32(pages, None{})
      +efits: {XW.U64.le_u(XMm.Shl16(H.W64(0, n)), XE.Sys.limit_bytes(pages)) == U32.is_le(n, lim) : Bool} =
        Equal.trans(Bool, XW.U64.le_u(XMm.Shl16(H.W64(0, n)), XE.Sys.limit_bytes(pages)),
          XW.U64.le_u(XMm.Shl16(H.W64(0, n)), XMm.Shl16(H.W64(0, lim))), U32.is_le(n, lim),
          Equal.cong(Word(64n), Bool, z => XW.U64.le_u(XMm.Shl16(H.W64(0, n)), z), XE.Sys.limit_bytes(pages), XMm.Shl16(H.W64(0, lim)), limit_bytes.eq(pages)),
          shl16.le_u.u32(n, lim, hn, wasm_limit32.le_65536(pages)))
      +st_end = Mc.StateOf(
        Bool.pick(Mc.Env, Bool.and(U32.is_le(n, lim), Ex.Wasm.grants(gs)),
          Env.with_grow(e0, is_flat, H.W64(0, n), List.drop(&2, Bool, gs, 1n)),
          Env.with_grows(e0, Bool.pick(List<&2, Bool>, U32.is_le(n, lim), List.drop(&2, Bool, gs, 1n), gs))),
        XE.Sys.clobber(rs1, Bool.pick(Word(64n), Bool.and(U32.is_le(n, lim), Ex.Wasm.grants(gs)), addr, XE.Err.enomem())),
        xbytes, bits)
      +e_sys: {XE.Exec.syscall(Mc.StateOf(e0, rs, xbytes, bits), rs1) == XE.Step.next{st_end} : XE.Step} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 0), XW.U64.from_nat(25n), er0) :
          {XE.Sys.if(XW.U64.eq(_, XW.U64.zero()),
             u => XE.Sys.read.if(XW.U64.eq(XE.Regs.get(rs1, 7), XW.U64.zero()), Mc.StateOf(e0, rs1, xbytes, bits), rs1, Mc.Env.mem(e0, xbytes), stdin, XE.Regs.get(rs1, 6), Word.to_nat(64n, XE.Regs.get(rs1, 2))),
           u => XE.Sys.if(XW.U64.eq(_, XW.U64.one()),
             u => XE.Sys.write.if(XW.U64.eq(XE.Regs.get(rs1, 7), XW.U64.one()), Mc.StateOf(e0, rs1, xbytes, bits), rs1, Mc.Env.mem(e0, xbytes), XE.Regs.get(rs1, 6), Word.to_nat(64n, XE.Regs.get(rs1, 2))),
           u => XE.Sys.if(XW.U64.eq(_, XW.U64.from_nat(9n)),
             u => XE.Sys.mmap.if(Bool.and(XW.U64.eq(XE.Regs.get(rs1, 7), XW.U64.zero()), Bool.and(XW.U64.eq(XE.Regs.get(rs1, 2), XW.U64.from_nat(3n)), XW.U64.eq(XE.Regs.get(rs1, 10), XW.U64.from_nat(34n)))),
               Mc.StateOf(e0, rs1, xbytes, bits), rs1, Mc.Env.mem(e0, xbytes), pages, XE.Regs.get(rs1, 6)),
           u => XE.Sys.if(XW.U64.eq(_, XW.U64.from_nat(11n)),
             u => XE.Step.next{XE.State.with_rm(Mc.StateOf(e0, rs1, xbytes, bits), XE.Sys.clobber(rs1, XW.U64.zero()), XM.Mem.munmap(Mc.Env.mem(e0, xbytes), XE.Regs.get(rs1, 7)))},
           u => XE.Sys.if(XW.U64.eq(_, XW.U64.from_nat(25n)),
             u => XE.Sys.mremap.fit(XW.U64.le_u(XE.Regs.get(rs1, 2), XE.Sys.limit_bytes(pages)), Mc.StateOf(e0, rs1, xbytes, bits), rs1, Mc.Env.mem(e0, xbytes), XE.Regs.get(rs1, 7), XE.Regs.get(rs1, 2), gs),
           u => XE.Sys.if(XW.U64.eq(_, XW.U64.from_nat(231n)),
             u => XE.Step.exit{XE.Regs.get(rs1, 7), stdout, mode},
           u => XE.Step.unsupported{})))))) == XE.Step.next{st_end} : XE.Step};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 7), addr, er7) :
          {XE.Sys.mremap.fit(XW.U64.le_u(XE.Regs.get(rs1, 2), XE.Sys.limit_bytes(pages)), Mc.StateOf(e0, rs1, xbytes, bits), rs1, Mc.Env.mem(e0, xbytes), _, XE.Regs.get(rs1, 2), gs) == XE.Step.next{st_end} : XE.Step};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 2), XMm.Shl16(H.W64(0, n)), er2) :
          {XE.Sys.mremap.fit(XW.U64.le_u(_, XE.Sys.limit_bytes(pages)), Mc.StateOf(e0, rs1, xbytes, bits), rs1, Mc.Env.mem(e0, xbytes), addr, _, gs) == XE.Step.next{st_end} : XE.Step};
         %Equal.sym(Bool, XW.U64.le_u(XMm.Shl16(H.W64(0, n)), XE.Sys.limit_bytes(pages)), U32.is_le(n, lim), efits) :
          {XE.Sys.mremap.fit(_, Mc.StateOf(e0, rs1, xbytes, bits), rs1, Mc.Env.mem(e0, xbytes), addr, XMm.Shl16(H.W64(0, n)), gs) == XE.Step.next{st_end} : XE.Step};
         step.syscall_mremap.body(U32.is_le(n, lim), gs, is_flat, bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, calls, stdin, stdout, mode, rs1, xbytes, bits, n, hge1, hn))
      XSt.steps.one(Mc.StateOf(e0, rs, xbytes, bits), st_end,
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e0, rs, xbytes, bits)), XE.Exec.syscall(Mc.StateOf(e0, rs, xbytes, bits), rs1),
          XE.Step.next{st_end}, es, e_sys))

# 2C. Generic multi-register push/pop (reusable for Save.regs/Restore.regs) & grow epilogue
# -----------------------------------------------------------------------------------------

def word.sub.sub_nat(+a: Word(64n), +n1: Nat, +n2: Nat) ->
  {Word.sub(64n, Word.sub(64n, a, XW.U64.from_nat(n1)), XW.U64.from_nat(n2)) == Word.sub(64n, a, XW.U64.from_nat(Nat.add(n1, n2))) : Word(64n)}:
  +x = Word.sub(64n, a, XW.U64.from_nat(Nat.add(n1, n2)))
  +ea: {Word.add(64n, Word.add(64n, x, XW.U64.from_nat(n2)), XW.U64.from_nat(n1)) == a : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, Word.add(64n, x, XW.U64.from_nat(n2)), XW.U64.from_nat(n1)),
      Word.add(64n, x, XW.U64.from_nat(Nat.add(n2, n1))), a,
      Mc.add.rip.assoc(x, n2, n1),
      (%Equal.sym(Nat, Nat.add(n2, n1), Nat.add(n1, n2), K.add.comm(n2, n1)) : {Word.add(64n, x, XW.U64.from_nat(_)) == a : Word(64n)};
       N.sub.add(64n, a, XW.U64.from_nat(Nat.add(n1, n2)), True{})))
  +ex: {Word.add(64n, x, XW.U64.from_nat(n2)) == Word.sub(64n, a, XW.U64.from_nat(n1)) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, x, XW.U64.from_nat(n2)),
      Word.sub(64n, Word.add(64n, Word.add(64n, x, XW.U64.from_nat(n2)), XW.U64.from_nat(n1)), XW.U64.from_nat(n1)),
      Word.sub(64n, a, XW.U64.from_nat(n1)),
      Equal.sym(Word(64n), Word.sub(64n, Word.add(64n, Word.add(64n, x, XW.U64.from_nat(n2)), XW.U64.from_nat(n1)), XW.U64.from_nat(n1)),
        Word.add(64n, x, XW.U64.from_nat(n2)), N.add.sub(64n, Word.add(64n, x, XW.U64.from_nat(n2)), XW.U64.from_nat(n1), False{})),
      Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(n1)), Word.add(64n, Word.add(64n, x, XW.U64.from_nat(n2)), XW.U64.from_nat(n1)), a, ea))
  Equal.trans(Word(64n), Word.sub(64n, Word.sub(64n, a, XW.U64.from_nat(n1)), XW.U64.from_nat(n2)),
    Word.sub(64n, Word.add(64n, x, XW.U64.from_nat(n2)), XW.U64.from_nat(n2)), x,
    Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(n2)), Word.sub(64n, a, XW.U64.from_nat(n1)), Word.add(64n, x, XW.U64.from_nat(n2)),
      Equal.sym(Word(64n), Word.add(64n, x, XW.U64.from_nat(n2)), Word.sub(64n, a, XW.U64.from_nat(n1)), ex)),
    N.add.sub(64n, x, XW.U64.from_nat(n2), False{}))

def word.sub.add_nat(+a: Word(64n), +n1: Nat, +n2: Nat) ->
  {Word.add(64n, Word.sub(64n, a, XW.U64.from_nat(Nat.add(n1, n2))), XW.U64.from_nat(n2)) == Word.sub(64n, a, XW.U64.from_nat(n1)) : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, Word.sub(64n, a, XW.U64.from_nat(Nat.add(n1, n2))), XW.U64.from_nat(n2)),
    Word.add(64n, Word.sub(64n, Word.sub(64n, a, XW.U64.from_nat(n1)), XW.U64.from_nat(n2)), XW.U64.from_nat(n2)),
    Word.sub(64n, a, XW.U64.from_nat(n1)),
    Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(n2)),
      Word.sub(64n, a, XW.U64.from_nat(Nat.add(n1, n2))), Word.sub(64n, Word.sub(64n, a, XW.U64.from_nat(n1)), XW.U64.from_nat(n2)),
      Equal.sym(Word(64n), Word.sub(64n, Word.sub(64n, a, XW.U64.from_nat(n1)), XW.U64.from_nat(n2)), Word.sub(64n, a, XW.U64.from_nat(Nat.add(n1, n2))), word.sub.sub_nat(a, n1, n2))),
    N.sub.add(64n, Word.sub(64n, a, XW.U64.from_nat(n1)), XW.U64.from_nat(n2), True{}))

def aligned8.sub(a: Word(64n), b: Word(64n), ha: St.Aligned8(a), hb: St.Aligned8(b)) -> St.Aligned8(Word.sub(64n, a, b)):
  match a b ha hb:
    case WCon{+a0, WCon{+a1, WCon{+a2, +at}}} WCon{+b0, WCon{+b1, WCon{+b2, +bt}}} pa pb:
      (ea0, (ea1, ea2)) = pa
      (eb0, (eb1, eb2)) = pb
      %Equal.sym(Bool, a0, False{}, ea0) : St.Aligned8(Word.sub(64n, WCon{_, WCon{a1, WCon{a2, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, a1, False{}, ea1) : St.Aligned8(Word.sub(64n, WCon{False{}, WCon{_, WCon{a2, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, a2, False{}, ea2) : St.Aligned8(Word.sub(64n, WCon{False{}, WCon{False{}, WCon{_, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, b0, False{}, eb0) : St.Aligned8(Word.sub(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{_, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, b1, False{}, eb1) : St.Aligned8(Word.sub(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{False{}, WCon{_, WCon{b2, bt}}}))
      %Equal.sym(Bool, b2, False{}, eb2) : St.Aligned8(Word.sub(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{False{}, WCon{False{}, WCon{_, bt}}}))
      ({==}, ({==}, {==}))

def aligned8.add(a: Word(64n), b: Word(64n), ha: St.Aligned8(a), hb: St.Aligned8(b)) -> St.Aligned8(Word.add(64n, a, b)):
  match a b ha hb:
    case WCon{+a0, WCon{+a1, WCon{+a2, +at}}} WCon{+b0, WCon{+b1, WCon{+b2, +bt}}} pa pb:
      (ea0, (ea1, ea2)) = pa
      (eb0, (eb1, eb2)) = pb
      %Equal.sym(Bool, a0, False{}, ea0) : St.Aligned8(Word.add(64n, WCon{_, WCon{a1, WCon{a2, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, a1, False{}, ea1) : St.Aligned8(Word.add(64n, WCon{False{}, WCon{_, WCon{a2, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, a2, False{}, ea2) : St.Aligned8(Word.add(64n, WCon{False{}, WCon{False{}, WCon{_, at}}}, WCon{b0, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, b0, False{}, eb0) : St.Aligned8(Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{_, WCon{b1, WCon{b2, bt}}}))
      %Equal.sym(Bool, b1, False{}, eb1) : St.Aligned8(Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{False{}, WCon{_, WCon{b2, bt}}}))
      %Equal.sym(Bool, b2, False{}, eb2) : St.Aligned8(Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{False{}, WCon{False{}, WCon{_, bt}}}))
      ({==}, ({==}, {==}))

def aligned8.from_nat_add8(+k: Nat, hk: St.Aligned8(XW.U64.from_nat(k))) -> St.Aligned8(XW.U64.from_nat(Nat.add(k, 8n))):
  %N.add(k, 8n, 64n) : St.Aligned8(_)
  aligned8.add(XW.U64.from_nat(k), XW.U64.from_nat(8n), hk, ({==}, ({==}, {==})))

def nat.mul.succ.r(a: Nat, +b: Nat) -> {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n++p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(b, Nat.mul(p, 1n+b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
        Equal.trans(Nat, Nat.add(b, Nat.mul(p, 1n+b)), Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
          Equal.cong(Nat, Nat, z => Nat.add(b, z), Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), nat.mul.succ.r(p, b)),
          Equal.trans(Nat, Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
            Equal.sym(Nat, Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(b, Nat.add(p, Nat.mul(p, b))), K.add.assoc(b, p, Nat.mul(p, b))),
            Equal.trans(Nat, Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(Nat.add(p, b), Nat.mul(p, b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
              Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(p, b)), Nat.add(b, p), Nat.add(p, b), K.add.comm(b, p)),
              K.add.assoc(p, b, Nat.mul(p, b))))))

def aligned8.from_nat_mul8(n: Nat) -> St.Aligned8(XW.U64.from_nat(Nat.mul(8n, n))):
  match n:
    case 0n: ({==}, ({==}, {==}))
    case 1n++p:
      +eq: {Nat.mul(8n, 1n+p) == Nat.add(Nat.mul(8n, p), 8n) : Nat} =
        Equal.trans(Nat, Nat.mul(8n, 1n+p), Nat.add(8n, Nat.mul(8n, p)), Nat.add(Nat.mul(8n, p), 8n),
          nat.mul.succ.r(8n, p), K.add.comm(8n, Nat.mul(8n, p)))
      %Equal.sym(Nat, Nat.mul(8n, 1n+p), Nat.add(Nat.mul(8n, p), 8n), eq) : St.Aligned8(XW.U64.from_nat(_))
      aligned8.from_nat_add8(Nat.mul(8n, p), aligned8.from_nat_mul8(p))

def cat.zero_pad(w: Nat, +k: Nat, x: Word(w)) -> {W.cat(w, k, x, Word.zero(k)) == Sd.Word.pad(w, k, x) : Word(Nat.add(w, k))}:
  match w x:
    case 0n WNil{}: {==}
    case 1n++p WCon{+b, +t}:
      Equal.cong(Word(Nat.add(p, k)), Word(1n+Nat.add(p, k)), z => WCon{b, z},
        W.cat(p, k, t, Word.zero(k)), Sd.Word.pad(p, k, t), cat.zero_pad(p, k, t))

def u64_from_nat.eq_w64(+k: Nat, hk: {N.fits(32n, k) == True{} : Bool}) ->
  {XW.U64.from_nat(k) == H.W64(0, U32.from_nat(k)) : Word(64n)}:
  Equal.trans(Word(64n), N.from(64n, k), Sd.Word.pad(32n, 32n, N.from(32n, k)), H.W64(0, U32.from_nat(k)),
    Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, N.from(32n, k)), N.from(64n, k), N.pad(k, 32n, 32n, hk)),
    Equal.trans(Word(64n), Sd.Word.pad(32n, 32n, N.from(32n, k)), W.cat(32n, 32n, N.from(32n, k), Word.zero(32n)), H.W64(0, U32.from_nat(k)),
      Equal.sym(Word(64n), W.cat(32n, 32n, N.from(32n, k), Word.zero(32n)), Sd.Word.pad(32n, 32n, N.from(32n, k)), cat.zero_pad(32n, 32n, N.from(32n, k))),
      Equal.cong(U32, Word(64n), z => H.W64(0, z), U32{N.from(32n, k)}, U32.from_nat(k), Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)))))

def sub_nat.stack_range(+a: Word(64n), +k: Nat,
  +hhi: {U32.is_ge(St.Hi(a), 28673) == True{} : Bool},
  +hle: {XW.U64.le_u(a, XEl.Stack.rsp()) == True{} : Bool},
  hk: {Nat.is_le(k, 128n) == True{} : Bool}) ->
  K.P2(Iv.StackRange(Word.sub(64n, a, XW.U64.from_nat(k))), {XW.U64.le_u(Word.sub(64n, a, XW.U64.from_nat(k)), a) == True{} : Bool}):
  +eq = u64_from_nat.eq_w64(k, N.fits.le(32n, k, 128n, hk, {==}))
  %Equal.sym(Word(64n), XW.U64.from_nat(k), H.W64(0, U32.from_nat(k)), eq) :
    K.P2(Iv.StackRange(Word.sub(64n, a, _)), {XW.U64.le_u(Word.sub(64n, a, _), a) == True{} : Bool})
  Op.sub_small.stack_range(a, U32.from_nat(k), hhi, hle)

def nat.lt.to_le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n++_ _: {==}
    case 1n++pa 0n hf: K.ff({False{} == True{} : Bool}, hf)
    case 1n++pa 1n++pb h0: nat.lt.to_le(pa, pb, h0)

def sub_nat.lt_of_gt(+a: Word(64n), +k1: Nat, +k2: Nat,
  +hhi: {U32.is_ge(St.Hi(a), 28673) == True{} : Bool},
  +hlt: {Nat.is_lt(k1, k2) == True{} : Bool}, +hk2: {Nat.is_le(k2, 160n) == True{} : Bool}) ->
  {XW.U64.lt_u(Word.sub(64n, a, XW.U64.from_nat(k2)), Word.sub(64n, a, XW.U64.from_nat(k1))) == True{} : Bool}:
  +hf2 = N.fits.le(32n, k2, 160n, hk2, {==})
  +hf1 = N.fits.le(32n, k1, 160n, K.le.trans(k1, k2, 160n, nat.lt.to_le(k1, k2, hlt), hk2), {==})
  +hk2_le_a: {XW.U64.le_u(XW.U64.from_nat(k2), a) == True{} : Bool} =
    (%Equal.sym(Word(64n), XW.U64.from_nat(k2), H.W64(0, U32.from_nat(k2)), u64_from_nat.eq_w64(k2, hf2)) : {XW.U64.le_u(_, a) == True{} : Bool};
     XMm.u64.le.of_hi_lt(H.W64(0, U32.from_nat(k2)), a,
       (%Equal.sym(U32, St.Hi(H.W64(0, U32.from_nat(k2))), 0, H.hi.of(0, U32.from_nat(k2))) : {U32.is_lt(_, St.Hi(a)) == True{} : Bool};
        Q.lt.le.trans(0, 28673, St.Hi(a), {==}, Op.u32.ge.to_le(St.Hi(a), 28673, hhi)))))
  +hk12: {XW.U64.lt_u(XW.U64.from_nat(k1), XW.U64.from_nat(k2)) == True{} : Bool} =
    (%Equal.sym(Cmp, Word.cmp(64n, XW.U64.from_nat(k1), XW.U64.from_nat(k2)), Nat.cmp(N.to(64n, XW.U64.from_nat(k1)), N.to(64n, XW.U64.from_nat(k2))),
        Q.cmp.to(64n, XW.U64.from_nat(k1), XW.U64.from_nat(k2))) : {Cmp.is_lt(_) == True{} : Bool};
     %Equal.sym(Nat, N.to(64n, XW.U64.from_nat(k1)), k1, N.fits.eq(64n, k1, N.fits.more(32n, 32n, k1, hf1))) : {Cmp.is_lt(Nat.cmp(_, N.to(64n, XW.U64.from_nat(k2)))) == True{} : Bool};
     %Equal.sym(Nat, N.to(64n, XW.U64.from_nat(k2)), k2, N.fits.eq(64n, k2, N.fits.more(32n, 32n, k2, hf2))) : {Cmp.is_lt(Nat.cmp(k1, _)) == True{} : Bool};
     hlt)
  Op.word.sub.lt_r(64n, a, XW.U64.from_nat(k1), XW.U64.from_nat(k2), hk12, hk2_le_a)

def nat.lt.add8(+k: Nat) -> {Nat.is_lt(Nat.add(k, 8n), Nat.add(k, 16n)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n++p: nat.lt.add8(p)

def nat.le.add_l(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(Nat.add(a, b), c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  K.le.trans(a, Nat.add(a, b), c, K.le.add(a, b), h)

def nat.le.add8_r(a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, 8n), Nat.add(b, 8n)) == True{} : Bool}:
  match a b h:
    case 0n _ _:
      %Equal.sym(Nat, Nat.add(b, 8n), Nat.add(8n, b), K.add.comm(b, 8n)) : {Nat.is_le(8n, _) == True{} : Bool}
      K.le.add(8n, b)
    case 1n++pa 0n hf: K.ff({Nat.is_le(1n+Nat.add(pa, 8n), 8n) == True{} : Bool}, hf)
    case 1n++pa 1n++pb h0: nat.le.add8_r(pa, pb, h0)

def PushRegs.bs(regs: List<&2, U32>) -> Bs():
  match regs:
    case Nil{}: Nil{}
    case Con{r, rest}: K.app(Word(8n), Xe.pure.bs(o => Ob.X.push(r, o), Xe.pure.push(r)), PushRegs.bs(rest))

def PopRegs.bs(regs: List<&2, U32>) -> Bs():
  match regs:
    case Nil{}: Nil{}
    case Con{r, rest}: K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(r, o), Xe.pure.pop(r)), PopRegs.bs(rest))

def RegsOk(regs: List<&2, U32>) -> Data:
  match regs:
    case Nil{}: Unit
    case Con{r, rest}: K.P2({U32.is_lt(r, 16) == True{} : Bool}, K.P2({U32.is_eq(r, 4) == False{} : Bool}, RegsOk(rest)))

def reg_in(+r: U32, regs: List<&2, U32>) -> Bool:
  match regs:
    case Nil{}: False{}
    case Con{h, rest}: Bool.or(U32.is_eq(r, h), reg_in(r, rest))

# Data-valued 15-register equality (all regs 0..15 except rsp=4)
def Regs15Eq(+rs2: XE.Regs, +rs: XE.Regs) -> Data:
  K.P2({XE.Regs.get(rs2, 0) == XE.Regs.get(rs, 0) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 1) == XE.Regs.get(rs, 1) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 2) == XE.Regs.get(rs, 2) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 3) == XE.Regs.get(rs, 3) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 6) == XE.Regs.get(rs, 6) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 7) == XE.Regs.get(rs, 7) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 8) == XE.Regs.get(rs, 8) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 9) == XE.Regs.get(rs, 9) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 10) == XE.Regs.get(rs, 10) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 11) == XE.Regs.get(rs, 11) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)},
       {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)}))))))))))))))

def regs15.refl(+rs: XE.Regs) -> Regs15Eq(rs, rs):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))))))))))

def regs15.trans(+rs2: XE.Regs, +rs1: XE.Regs, +rs0: XE.Regs, h21: Regs15Eq(rs2, rs1), h10: Regs15Eq(rs1, rs0)) -> Regs15Eq(rs2, rs0):
  (a0, (a1, (a2, (a3, (a5, (a6, (a7, (a8, (a9, (a10, (a11, (a12, (a13, (a14, a15)))))))))))))) = h21
  (b0, (b1, (b2, (b3, (b5, (b6, (b7, (b8, (b9, (b10, (b11, (b12, (b13, (b14, b15)))))))))))))) = h10
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 0), XE.Regs.get(rs1, 0), XE.Regs.get(rs0, 0), a0, b0),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 1), XE.Regs.get(rs1, 1), XE.Regs.get(rs0, 1), a1, b1),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 2), XE.Regs.get(rs1, 2), XE.Regs.get(rs0, 2), a2, b2),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 3), XE.Regs.get(rs1, 3), XE.Regs.get(rs0, 3), a3, b3),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), XE.Regs.get(rs0, 5), a5, b5),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 6), XE.Regs.get(rs1, 6), XE.Regs.get(rs0, 6), a6, b6),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 7), XE.Regs.get(rs1, 7), XE.Regs.get(rs0, 7), a7, b7),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 8), XE.Regs.get(rs1, 8), XE.Regs.get(rs0, 8), a8, b8),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 9), XE.Regs.get(rs1, 9), XE.Regs.get(rs0, 9), a9, b9),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 10), XE.Regs.get(rs1, 10), XE.Regs.get(rs0, 10), a10, b10),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 11), XE.Regs.get(rs1, 11), XE.Regs.get(rs0, 11), a11, b11),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), XE.Regs.get(rs0, 12), a12, b12),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), XE.Regs.get(rs0, 13), a13, b13),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), XE.Regs.get(rs0, 14), a14, b14),
   Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), XE.Regs.get(rs0, 15), a15, b15)))))))))))))))

def regs15.of_set4.one(+rs: XE.Regs, +rip1: Word(64n), +v: Word(64n), +q: U32, hq16: {U32.is_lt(q, 16) == True{} : Bool}, h: {U32.is_eq(4, q) == False{} : Bool}) ->
  {XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip1), 4, v), q) == XE.Regs.get(rs, q) : Word(64n)}:
  +rs1_r = XE.Regs.set_rip(rs, rip1)
  Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs1_r, 4, v), q), XE.Regs.get(rs1_r, q), XE.Regs.get(rs, q),
    St.regs.get.set.ne(rs1_r, 4, q, v, {==}, hq16, h), St.regs.get.set_rip(rs, q, rip1))

def regs15.of_set4(+rs: XE.Regs, +rip1: Word(64n), +v: Word(64n)) ->
  Regs15Eq(XE.Regs.set(XE.Regs.set_rip(rs, rip1), 4, v), rs):
  (regs15.of_set4.one(rs, rip1, v, 0, {==}, {==}), (regs15.of_set4.one(rs, rip1, v, 1, {==}, {==}), (regs15.of_set4.one(rs, rip1, v, 2, {==}, {==}),
  (regs15.of_set4.one(rs, rip1, v, 3, {==}, {==}), (regs15.of_set4.one(rs, rip1, v, 5, {==}, {==}), (regs15.of_set4.one(rs, rip1, v, 6, {==}, {==}),
  (regs15.of_set4.one(rs, rip1, v, 7, {==}, {==}), (regs15.of_set4.one(rs, rip1, v, 8, {==}, {==}), (regs15.of_set4.one(rs, rip1, v, 9, {==}, {==}),
  (regs15.of_set4.one(rs, rip1, v, 10, {==}, {==}), (regs15.of_set4.one(rs, rip1, v, 11, {==}, {==}), (regs15.of_set4.one(rs, rip1, v, 12, {==}, {==}),
  (regs15.of_set4.one(rs, rip1, v, 13, {==}, {==}), (regs15.of_set4.one(rs, rip1, v, 14, {==}, {==}), regs15.of_set4.one(rs, rip1, v, 15, {==}, {==})))))))))))))))

def regs15.get.go(+rs2: XE.Regs, +rs: XE.Regs, h: Regs15Eq(rs2, rs), b0: Bool, b1: Bool, b2: Bool, b3: Bool,
  hne4: {U32.is_eq(Dc.Reg4(b0, b1, b2, b3), 4) == False{} : Bool}) ->
  {XE.Regs.get(rs2, Dc.Reg4(b0, b1, b2, b3)) == XE.Regs.get(rs, Dc.Reg4(b0, b1, b2, b3)) : Word(64n)}:
  (a0, (a1, (a2, (a3, (a5, (a6, (a7, (a8, (a9, (a10, (a11, (a12, (a13, (a14, a15)))))))))))))) = h
  match b0 b1 b2 b3 hne4:
    case False{} False{} False{} False{} _: a0
    case True{}  False{} False{} False{} _: a1
    case False{} True{}  False{} False{} _: a2
    case True{}  True{}  False{} False{} _: a3
    case False{} False{} True{}  False{} hf: K.ff({XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)}, Equal.sym(Bool, True{}, False{}, hf))
    case True{}  False{} True{}  False{} _: a5
    case False{} True{}  True{}  False{} _: a6
    case True{}  True{}  True{}  False{} _: a7
    case False{} False{} False{} True{}  _: a8
    case True{}  False{} False{} True{}  _: a9
    case False{} True{}  False{} True{}  _: a10
    case True{}  True{}  False{} True{}  _: a11
    case False{} False{} True{}  True{}  _: a12
    case True{}  False{} True{}  True{}  _: a13
    case False{} True{}  True{}  True{}  _: a14
    case True{}  True{}  True{}  True{}  _: a15

def regs15.get(+rs2: XE.Regs, +rs: XE.Regs, +q: U32, h16: {U32.is_lt(q, 16) == True{} : Bool},
  hne4: {U32.is_eq(q, 4) == False{} : Bool}, h: Regs15Eq(rs2, rs)) ->
  {XE.Regs.get(rs2, q) == XE.Regs.get(rs, q) : Word(64n)}:
  Dc.reg.elim(u => {U32.is_eq(u, 4) == False{} : Bool} -> {XE.Regs.get(rs2, u) == XE.Regs.get(rs, u) : Word(64n)},
    q, h16, b0 => b1 => b2 => b3 => hn => regs15.get.go(rs2, rs, h, b0, b1, b2, b3, hn), hne4)

# Data-valued 15-register pop postcondition (all regs 0..15 except rsp=4)
def Regs15Pop(+rs2: XE.Regs, +rs0: XE.Regs, +rs: XE.Regs, +regs: List<&2, U32>) -> Data:
  K.P2({XE.Regs.get(rs2, 0) == Bool.pick(Word(64n), reg_in(0, regs), XE.Regs.get(rs0, 0), XE.Regs.get(rs, 0)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 1) == Bool.pick(Word(64n), reg_in(1, regs), XE.Regs.get(rs0, 1), XE.Regs.get(rs, 1)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 2) == Bool.pick(Word(64n), reg_in(2, regs), XE.Regs.get(rs0, 2), XE.Regs.get(rs, 2)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 3) == Bool.pick(Word(64n), reg_in(3, regs), XE.Regs.get(rs0, 3), XE.Regs.get(rs, 3)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 5) == Bool.pick(Word(64n), reg_in(5, regs), XE.Regs.get(rs0, 5), XE.Regs.get(rs, 5)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 6) == Bool.pick(Word(64n), reg_in(6, regs), XE.Regs.get(rs0, 6), XE.Regs.get(rs, 6)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 7) == Bool.pick(Word(64n), reg_in(7, regs), XE.Regs.get(rs0, 7), XE.Regs.get(rs, 7)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 8) == Bool.pick(Word(64n), reg_in(8, regs), XE.Regs.get(rs0, 8), XE.Regs.get(rs, 8)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 9) == Bool.pick(Word(64n), reg_in(9, regs), XE.Regs.get(rs0, 9), XE.Regs.get(rs, 9)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 10) == Bool.pick(Word(64n), reg_in(10, regs), XE.Regs.get(rs0, 10), XE.Regs.get(rs, 10)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 11) == Bool.pick(Word(64n), reg_in(11, regs), XE.Regs.get(rs0, 11), XE.Regs.get(rs, 11)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 12) == Bool.pick(Word(64n), reg_in(12, regs), XE.Regs.get(rs0, 12), XE.Regs.get(rs, 12)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 13) == Bool.pick(Word(64n), reg_in(13, regs), XE.Regs.get(rs0, 13), XE.Regs.get(rs, 13)) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 14) == Bool.pick(Word(64n), reg_in(14, regs), XE.Regs.get(rs0, 14), XE.Regs.get(rs, 14)) : Word(64n)},
       {XE.Regs.get(rs2, 15) == Bool.pick(Word(64n), reg_in(15, regs), XE.Regs.get(rs0, 15), XE.Regs.get(rs, 15)) : Word(64n)}))))))))))))))

def SavedAt(+xb: XM.Bytes, +rsp0: Word(64n), +k: Nat, regs: List<&2, U32>, +rs0: XE.Regs) -> Data:
  match regs:
    case Nil{}: Unit
    case Con{r, rest}:
      K.P2({St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k, 8n)))) == XE.Regs.get(rs0, r) : Word(64n)},
           SavedAt(xb, rsp0, Nat.add(k, 8n), rest, rs0))

def saved_at.regs_eq(regs: List<&2, U32>, +xb: XM.Bytes, +rsp0: Word(64n), +k: Nat, +rs1: XE.Regs, +rs2: XE.Regs,
  hregs: RegsOk(regs), +heq: Regs15Eq(rs1, rs2),
  hs: SavedAt(xb, rsp0, k, regs, rs1)) -> SavedAt(xb, rsp0, k, regs, rs2):
  match regs hregs hs:
    case Nil{} _ _: Unit{}
    case Con{+r, +rest} pr ps:
      (hr16, (hne4, hrr)) = pr
      (h0, hr) = ps
      (Equal.trans(Word(64n), St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k, 8n)))), XE.Regs.get(rs1, r), XE.Regs.get(rs2, r), h0, regs15.get(rs1, rs2, r, hr16, hne4, heq)),
       saved_at.regs_eq(rest, xb, rsp0, Nat.add(k, 8n), rs1, rs2, hrr, heq, hr))

def PushAllOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +k: Nat, +regs: List<&2, U32>) -> Data:
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2(XSt.Steps(List.length(&2, U32, regs), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), PushRegs.bs(regs)))) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k, Nat.mul(8n, List.length(&2, U32, regs))))) : Word(64n)},
    K.P2({XE.Regs.flags(rs2) == XE.Regs.flags(rs) : XW.Flags},
    K.P2(Op.BelowEq(xb, xb2, Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k, 8n)))),
    K.P2(SavedAt(xb2, rsp0, k, regs, rs),
         Regs15Eq(rs2, rs)))))))>>

def use_push_all(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +k: Nat, +regs: List<&2, U32>,
  p: PushAllOk(e, rs, xb, bits, rsp0, k, regs), A: Type,
  f: @+rs2: XE.Regs -> @+xb2: XM.Bytes ->
    XSt.Steps(List.length(&2, U32, regs), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), PushRegs.bs(regs)))) : Word(64n)} ->
    {XE.Regs.get(rs2, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k, Nat.mul(8n, List.length(&2, U32, regs))))) : Word(64n)} ->
    {XE.Regs.flags(rs2) == XE.Regs.flags(rs) : XW.Flags} ->
    Op.BelowEq(xb, xb2, Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k, 8n)))) ->
    SavedAt(xb2, rsp0, k, regs, rs) ->
    Regs15Eq(rs2, rs) -> A) -> A:
  (+rs2, (+xb2, (hs, (erip, (ersp, (efl, (hb, (hsav, eget)))))))) = p
  f(rs2, xb2, hs, erip, ersp, efl, hb, hsav, eget)

def push_all.k_shift(+k: Nat, +len: Nat) ->
  {Nat.add(Nat.add(k, 8n), Nat.mul(8n, len)) == Nat.add(k, Nat.mul(8n, 1n+len)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(k, 8n), Nat.mul(8n, len)), Nat.add(k, Nat.add(8n, Nat.mul(8n, len))), Nat.add(k, Nat.mul(8n, 1n+len)),
    K.add.assoc(k, 8n, Nat.mul(8n, len)),
    Equal.cong(Nat, Nat, z => Nat.add(k, z), Nat.add(8n, Nat.mul(8n, len)), Nat.mul(8n, 1n+len),
      Equal.sym(Nat, Nat.mul(8n, 1n+len), Nat.add(8n, Nat.mul(8n, len)), nat.mul.succ.r(8n, len))))

def regs_ok.dup.use(+regs: List<&2, U32>, p: K.P2(RegsOk(regs), RegsOk(regs)), A: Type,
  f: RegsOk(regs) -> RegsOk(regs) -> A) -> A:
  (h1, h2) = p
  f(h1, h2)

def regs_ok.dup(regs: List<&2, U32>, h: RegsOk(regs)) -> K.P2(RegsOk(regs), RegsOk(regs)):
  match regs h:
    case Nil{} _: (Unit{}, Unit{})
    case Con{+r, +rest} p:
      (+h16, (+h4, hrr)) = p
      regs_ok.dup.use(rest, regs_ok.dup(rest, hrr), K.P2(RegsOk(Con{r, rest}), RegsOk(Con{r, rest})),
        h1 => h2 => ((h16, (h4, h1)), (h16, (h4, h2))))

def step.push_all(regs: List<&2, U32>, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +k: Nat,
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(k)) : Word(64n)},
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  +hk_al: St.Aligned8(XW.U64.from_nat(k)), +hk_le: {Nat.is_le(Nat.add(k, Nat.mul(8n, List.length(&2, U32, regs))), 128n) == True{} : Bool},
  hregs: RegsOk(regs), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(PushRegs.bs(regs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PushAllOk(e, rs, xb, bits, rsp0, k, regs):
  match regs hregs hk_le hc:
    case Nil{} _ _ _:
      +erip: {XE.Regs.rip(rs) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(0n)) : Word(64n)} =
        Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)), XE.Regs.rip(rs), X.adc.zero(64n, XE.Regs.rip(rs)))
      +ersp0: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k, 0n))) : Word(64n)} =
        (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(_)) : Word(64n)}; ersp)
      (rs, (xb, (XSt.steps.refl(Mc.StateOf(e, rs, xb, bits)), (erip, (ersp0, ({==}, (Op.below.refl(xb, Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k, 8n)))), (Unit{}, regs15.refl(rs)))))))))
    case Con{+r, +rest} pr hk_le0 hc0:
      (hr16, (_, hrr)) = pr
      regs_ok.dup.use(rest, regs_ok.dup(rest, hrr), PushAllOk(e, rs, xb, bits, rsp0, k, Con{r, rest}), hrr1 => hrr2 =>
      +bs1 = Xe.pure.bs(o => Ob.X.push(r, o), Xe.pure.push(r))
      +bs2 = PushRegs.bs(rest)
      +hsp = Mc.code_span.split_k(bs1, bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc0)
      +hc1 = K.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))), hsp)
      +hc2_raw = K.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))), hsp)
      +k1 = Nat.add(k, 8n)
      +hk_sh = push_all.k_shift(k, List.length(&2, U32, rest))
      +hk_le_rest: {Nat.is_le(Nat.add(k1, Nat.mul(8n, List.length(&2, U32, rest))), 128n) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(k1, Nat.mul(8n, List.length(&2, U32, rest))), Nat.add(k, Nat.mul(8n, 1n+List.length(&2, U32, rest))), hk_sh) : {Nat.is_le(_, 128n) == True{} : Bool}; hk_le0)
      +hk1_le: {Nat.is_le(k1, 128n) == True{} : Bool} = nat.le.add_l(k1, Nat.mul(8n, List.length(&2, U32, rest)), 128n, hk_le_rest)
      +a1 = Word.sub(64n, rsp0, XW.U64.from_nat(k1))
      +ea1: {Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)) == a1 : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)),
          Word.sub(64n, Word.sub(64n, rsp0, XW.U64.from_nat(k)), XW.U64.from_nat(8n)), a1,
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs, 4), Word.sub(64n, rsp0, XW.U64.from_nat(k)), ersp),
          word.sub.sub_nat(rsp0, k, 8n))
      +hr1 = K.p2.fst(Iv.StackRange(a1), {XW.U64.le_u(a1, rsp0) == True{} : Bool}, sub_nat.stack_range(rsp0, k1, hhi, hle, hk1_le))
      +hk1_al = aligned8.from_nat_add8(k, hk_al)
      +hal1 = aligned8.sub(rsp0, XW.U64.from_nat(k1), hal, hk1_al)
      +hcan1: {XM.Vmas.can(Mc.Env.vmas(e), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), a1, ea1) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
         Op.vmas.can.stack(e, a1, 8, False{}, True{}, hr1, {==}))
      +len1 = Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n)
      +elen1: {List.length(&2, Word(8n), bs1) == len1 : Nat} = Op.len.push(r)
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len1))
      +rs1_r = XE.Regs.set_rip(rs, rip1)
      +rs1 = XE.Regs.set(rs1_r, 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)))
      +xb1 = St.Bytes.store64(xb, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XE.Regs.get(rs, r))
      +hs1 = Mc.step.push(e, rs, xb, bits, r, hr16, hcan1, cs, hc1)
      +erip1: {XE.Regs.rip(rs1) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))),
          Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set(rs1_r, 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), {==}), Mc.regs.rip.set_rip(rs, rip1)),
          Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), len1, List.length(&2, Word(8n), bs1), Equal.sym(Nat, List.length(&2, Word(8n), bs1), len1, elen1)))
      +ersp1: {XE.Regs.get(rs1, 4) == a1 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 4), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), a1,
          St.regs.get.set.eq(rs1_r, 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), {==}), ea1)
      +efl1: {XE.Regs.flags(rs1) == XE.Regs.flags(rs) : XW.Flags} =
        Equal.trans(XW.Flags, XE.Regs.flags(rs1), XE.Regs.flags(rs1_r), XE.Regs.flags(rs),
          St.regs.flags.set(rs1_r, 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), {==}),
          St.regs.flags.set_rip(rs, rip1))
      +eget1: Regs15Eq(rs1, rs) = regs15.of_set4(rs, rip1, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)))
      +hb1: Op.BelowEq(xb, xb1, a1) =
        (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), a1, ea1) : Op.BelowEq(xb, St.Bytes.store64(xb, _, XE.Regs.get(rs, r)), a1);
         Op.below.store(xb, xb, a1, a1, XE.Regs.get(rs, r), Op.below.refl(xb, a1), hal1, hr1,
           (%Equal.sym(Cmp, Word.cmp(64n, a1, a1), EQ{}, X.cmp.refl(64n, a1)) : {Cmp.is_le(_) == True{} : Bool}; {==})))
      +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), a1, cs, hb1)
      +hc2: Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))), erip1) :
          Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_raw)
      use_push_all(e, rs1, xb1, bits, rsp0, k1, rest,
        step.push_all(rest, e, rs1, xb1, bits, rsp0, k1, ersp1, hal, hhi, hle, hk1_al, hk_le_rest, hrr1, cs1, hc2),
        PushAllOk(e, rs, xb, bits, rsp0, k, Con{r, rest}),
        +rs2 => +xb2 => hs2 => erip2 => ersp2 => efl2 => +hb2 => hsav2 => eget2 =>
          +hs12 = XSt.steps.trans(1n, List.length(&2, U32, rest), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb1, bits), Mc.StateOf(e, rs2, xb2, bits), hs1, hs2)
          +erip12: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))), erip2,
              Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
                Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))), XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
                Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))),
                Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), bs2))), XE.Regs.rip(rs1),
                  Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))), erip1),
                Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))), XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
                  Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)))),
                  Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))),
                  Mc.add.rip.assoc(XE.Regs.rip(rs), List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)),
                  Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)),
                    Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)), List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)),
                    Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)), K.len.app(Word(8n), bs1, bs2))))))
          +ersp12: {XE.Regs.get(rs2, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k, Nat.mul(8n, 1n+List.length(&2, U32, rest))))) : Word(64n)} =
            (%hk_sh : {XE.Regs.get(rs2, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(_)) : Word(64n)}; ersp2)
          +a2 = Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k1, 8n)))
          +ea2_16: {Nat.add(k1, 8n) == Nat.add(k, 16n) : Nat} = K.add.assoc(k, 8n, 8n)
          +hlt_a2_a1: {XW.U64.lt_u(a2, a1) == True{} : Bool} =
            sub_nat.lt_of_gt(rsp0, k1, Nat.add(k1, 8n), hhi,
              (%Equal.sym(Nat, Nat.add(k1, 8n), Nat.add(k, 16n), ea2_16) : {Nat.is_lt(k1, _) == True{} : Bool}; nat.lt.add8(k)),
              K.le.trans(Nat.add(k1, 8n), 136n, 160n, nat.le.add8_r(k1, 128n, hk1_le), {==}))
          +hb12 = Op.below.trans(xb, xb1, xb2, a1, hb1, Op.below.widen(xb1, xb2, a2, a1, Iv.cmp.lt.le(Word.cmp(64n, a2, a1), hlt_a2_a1), hb2))
          +eld1: {St.Bytes.load64(xb1, a1) == XE.Regs.get(rs, r) : Word(64n)} =
            (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), a1, ea1) : {St.Bytes.load64(St.Bytes.store64(xb, _, XE.Regs.get(rs, r)), a1) == XE.Regs.get(rs, r) : Word(64n)};
             St.load64.store64.eq(xb, a1, XE.Regs.get(rs, r)))
          +eld2: {St.Bytes.load64(xb2, a1) == XE.Regs.get(rs, r) : Word(64n)} =
            Equal.trans(Word(64n), St.Bytes.load64(xb2, a1), St.Bytes.load64(xb1, a1), XE.Regs.get(rs, r),
              Op.below.load64_gt(xb1, xb2, a2, a1, hal1, hlt_a2_a1, hb2), eld1)
          +hsav_rest = saved_at.regs_eq(rest, xb2, rsp0, k1, rs1, rs, hrr2, eget1, hsav2)
          +efl12 = Equal.trans(XW.Flags, XE.Regs.flags(rs2), XE.Regs.flags(rs1), XE.Regs.flags(rs), efl2, efl1)
          +eget12 = regs15.trans(rs2, rs1, rs, eget2, eget1)
          (rs2, (xb2, (hs12, (erip12, (ersp12, (efl12, (hb12, ((eld2, hsav_rest), eget12))))))))))

# Generic multi-register pop
def SavedRev(+xb: XM.Bytes, +rsp0: Word(64n), +k: Nat, regs: List<&2, U32>, +rs0: XE.Regs) -> Data:
  match regs:
    case Nil{}: Unit
    case Con{r, rest}:
      K.P2({St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k, Nat.mul(8n, 1n+List.length(&2, U32, rest)))))) == XE.Regs.get(rs0, r) : Word(64n)},
           SavedRev(xb, rsp0, k, rest, rs0))

def PopAllOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +k: Nat, +regs: List<&2, U32>, +rs0: XE.Regs) -> Data:
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2(XSt.Steps(List.length(&2, U32, regs), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), PopRegs.bs(regs)))) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(k)) : Word(64n)},
    K.P2({XE.Regs.flags(rs2) == XE.Regs.flags(rs) : XW.Flags},
         Regs15Pop(rs2, rs0, rs, regs)))))>

def use_pop_all(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +k: Nat, +regs: List<&2, U32>, +rs0: XE.Regs,
  p: PopAllOk(e, rs, xb, bits, rsp0, k, regs, rs0), A: Type,
  f: @+rs2: XE.Regs ->
    XSt.Steps(List.length(&2, U32, regs), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), PopRegs.bs(regs)))) : Word(64n)} ->
    {XE.Regs.get(rs2, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(k)) : Word(64n)} ->
    {XE.Regs.flags(rs2) == XE.Regs.flags(rs) : XW.Flags} ->
    Regs15Pop(rs2, rs0, rs, regs) -> A) -> A:
  (+rs2, (hs, (erip, (ersp, (efl, eget))))) = p
  f(rs2, hs, erip, ersp, efl, eget)

def pop_all.k_step(+k: Nat, +len: Nat) ->
  {Nat.add(k, Nat.mul(8n, 1n+len)) == Nat.add(Nat.add(k, Nat.mul(8n, len)), 8n) : Nat}:
  Equal.trans(Nat, Nat.add(k, Nat.mul(8n, 1n+len)), Nat.add(k, Nat.add(Nat.mul(8n, len), 8n)), Nat.add(Nat.add(k, Nat.mul(8n, len)), 8n),
    Equal.cong(Nat, Nat, z => Nat.add(k, z), Nat.mul(8n, 1n+len), Nat.add(Nat.mul(8n, len), 8n),
      Equal.trans(Nat, Nat.mul(8n, 1n+len), Nat.add(8n, Nat.mul(8n, len)), Nat.add(Nat.mul(8n, len), 8n),
        nat.mul.succ.r(8n, len), K.add.comm(8n, Nat.mul(8n, len)))),
    Equal.sym(Nat, Nat.add(Nat.add(k, Nat.mul(8n, len)), 8n), Nat.add(k, Nat.add(Nat.mul(8n, len), 8n)), K.add.assoc(k, Nat.mul(8n, len), 8n)))

def pop_all.get_step(eq_qr: Bool, in_rest: Bool, +rs: XE.Regs, +rs1: XE.Regs, +rs2: XE.Regs, +rs0: XE.Regs, +r: U32, +q: U32,
  eeq: {U32.is_eq(q, r) == eq_qr : Bool},
  eget2: {XE.Regs.get(rs2, q) == Bool.pick(Word(64n), in_rest, XE.Regs.get(rs0, q), XE.Regs.get(rs1, q)) : Word(64n)},
  er_eq: {XE.Regs.get(rs1, r) == XE.Regs.get(rs0, r) : Word(64n)},
  er_ne: {U32.is_eq(q, r) == False{} : Bool} -> {XE.Regs.get(rs1, q) == XE.Regs.get(rs, q) : Word(64n)}) ->
  {XE.Regs.get(rs2, q) == Bool.pick(Word(64n), Bool.or(eq_qr, in_rest), XE.Regs.get(rs0, q), XE.Regs.get(rs, q)) : Word(64n)}:
  match eq_qr in_rest eeq eget2:
    case True{} True{} _ eg2: eg2
    case True{} False{} hqr eg2:
      +eqr = Q.eq.of(q, r, hqr)
      Equal.trans(Word(64n), XE.Regs.get(rs2, q), XE.Regs.get(rs1, q), XE.Regs.get(rs0, q), eg2,
        (%Equal.sym(U32, q, r, eqr) : {XE.Regs.get(rs1, _) == XE.Regs.get(rs0, _) : Word(64n)}; er_eq))
    case False{} True{} _ eg2: eg2
    case False{} False{} hne eg2:
      Equal.trans(Word(64n), XE.Regs.get(rs2, q), XE.Regs.get(rs1, q), XE.Regs.get(rs, q), eg2, er_ne(hne))

def pop_all.get_comb(+rs: XE.Regs, +rs1: XE.Regs, +rs2: XE.Regs, +rs0: XE.Regs, +r: U32, +rest: List<&2, U32>, +q: U32,
  eget2: {XE.Regs.get(rs2, q) == Bool.pick(Word(64n), reg_in(q, rest), XE.Regs.get(rs0, q), XE.Regs.get(rs1, q)) : Word(64n)},
  er_eq: {XE.Regs.get(rs1, r) == XE.Regs.get(rs0, r) : Word(64n)},
  er_ne: {U32.is_eq(q, r) == False{} : Bool} -> {XE.Regs.get(rs1, q) == XE.Regs.get(rs, q) : Word(64n)}) ->
  {XE.Regs.get(rs2, q) == Bool.pick(Word(64n), Bool.or(U32.is_eq(q, r), reg_in(q, rest)), XE.Regs.get(rs0, q), XE.Regs.get(rs, q)) : Word(64n)}:
  pop_all.get_step(U32.is_eq(q, r), reg_in(q, rest), rs, rs1, rs2, rs0, r, q, {==}, eget2, er_eq, er_ne)

def regs15_pop.nil(+rs: XE.Regs, +rs0: XE.Regs) -> Regs15Pop(rs, rs0, rs, Nil{}):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))))))))))

def regs15_pop.cons.one(+rs: XE.Regs, +rs1_r: XE.Regs, +rs1_sp: XE.Regs, +rs1: XE.Regs, +rs2: XE.Regs, +rs0: XE.Regs,
  +rip1: Word(64n), +sp1: Word(64n), +val: Word(64n), +r: U32, +rest: List<&2, U32>, +q: U32,
  +hr16: {U32.is_lt(r, 16) == True{} : Bool}, +hq16: {U32.is_lt(q, 16) == True{} : Bool}, hq4: {U32.is_eq(4, q) == False{} : Bool},
  +ers1_r: {rs1_r == XE.Regs.set_rip(rs, rip1) : XE.Regs},
  +ers1_sp: {rs1_sp == XE.Regs.set(rs1_r, 4, sp1) : XE.Regs},
  +ers1: {rs1 == XE.Regs.set(rs1_sp, r, val) : XE.Regs},
  +er1_eq: {XE.Regs.get(rs1, r) == XE.Regs.get(rs0, r) : Word(64n)},
  gq: {XE.Regs.get(rs2, q) == Bool.pick(Word(64n), reg_in(q, rest), XE.Regs.get(rs0, q), XE.Regs.get(rs1, q)) : Word(64n)}) ->
  {XE.Regs.get(rs2, q) == Bool.pick(Word(64n), Bool.or(U32.is_eq(q, r), reg_in(q, rest)), XE.Regs.get(rs0, q), XE.Regs.get(rs, q)) : Word(64n)}:
  pop_all.get_comb(rs, rs1, rs2, rs0, r, rest, q, gq, er1_eq,
    hne =>
      %Equal.sym(XE.Regs, rs1, XE.Regs.set(rs1_sp, r, val), ers1) : {XE.Regs.get(_, q) == XE.Regs.get(rs, q) : Word(64n)}
      Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs1_sp, r, val), q), XE.Regs.get(rs1_sp, q), XE.Regs.get(rs, q),
        St.regs.get.set.ne(rs1_sp, r, q, val, hr16, hq16, Q.eq.sym(q, r, False{}, hne)),
        (%Equal.sym(XE.Regs, rs1_sp, XE.Regs.set(rs1_r, 4, sp1), ers1_sp) : {XE.Regs.get(_, q) == XE.Regs.get(rs, q) : Word(64n)};
         Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(rs1_r, 4, sp1), q), XE.Regs.get(rs1_r, q), XE.Regs.get(rs, q),
           St.regs.get.set.ne(rs1_r, 4, q, sp1, {==}, hq16, hq4),
           (%Equal.sym(XE.Regs, rs1_r, XE.Regs.set_rip(rs, rip1), ers1_r) : {XE.Regs.get(_, q) == XE.Regs.get(rs, q) : Word(64n)};
            St.regs.get.set_rip(rs, q, rip1))))))

def regs15_pop.cons(+rs: XE.Regs, +rs1_r: XE.Regs, +rs1_sp: XE.Regs, +rs1: XE.Regs, +rs2: XE.Regs, +rs0: XE.Regs,
  +rip1: Word(64n), +sp1: Word(64n), +val: Word(64n), +r: U32, +rest: List<&2, U32>,
  +hr16: {U32.is_lt(r, 16) == True{} : Bool},
  +ers1_r: {rs1_r == XE.Regs.set_rip(rs, rip1) : XE.Regs},
  +ers1_sp: {rs1_sp == XE.Regs.set(rs1_r, 4, sp1) : XE.Regs},
  +ers1: {rs1 == XE.Regs.set(rs1_sp, r, val) : XE.Regs},
  +er1_eq: {XE.Regs.get(rs1, r) == XE.Regs.get(rs0, r) : Word(64n)},
  h2: Regs15Pop(rs2, rs0, rs1, rest)) -> Regs15Pop(rs2, rs0, rs, Con{r, rest}):
  (g0, (g1, (g2, (g3, (g5, (g6, (g7, (g8, (g9, (g10, (g11, (g12, (g13, (g14, g15)))))))))))))) = h2
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 0, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g0),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 1, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g1),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 2, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g2),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 3, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g3),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 5, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g5),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 6, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g6),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 7, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g7),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 8, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g8),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 9, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g9),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 10, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g10),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 11, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g11),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 12, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g12),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 13, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g13),
  (regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 14, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g14),
   regs15_pop.cons.one(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val, r, rest, 15, hr16, {==}, {==}, ers1_r, ers1_sp, ers1, er1_eq, g15)))))))))))))))

def step.pop_all(regs: List<&2, U32>, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +k: Nat, +rs0: XE.Regs,
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k, Nat.mul(8n, List.length(&2, U32, regs))))) : Word(64n)},
  +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  +hk_le: {Nat.is_le(Nat.add(k, Nat.mul(8n, List.length(&2, U32, regs))), 128n) == True{} : Bool},
  hregs: RegsOk(regs), hsav: SavedRev(xb, rsp0, k, regs, rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(PopRegs.bs(regs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PopAllOk(e, rs, xb, bits, rsp0, k, regs, rs0):
  match regs hregs hsav hk_le ersp hc:
    case Nil{} _ _ _ ersp0 _:
      +erip: {XE.Regs.rip(rs) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(0n)) : Word(64n)} =
        Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)), XE.Regs.rip(rs), X.adc.zero(64n, XE.Regs.rip(rs)))
      +ersp_k: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(k)) : Word(64n)} =
        (%K.add.zero(k) : {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(_)) : Word(64n)}; ersp0)
      (rs, (XSt.steps.refl(Mc.StateOf(e, rs, xb, bits)), (erip, (ersp_k, ({==}, regs15_pop.nil(rs, rs0))))))
    case Con{+r, +rest} pr ps hk_le0 ersp0 hc0:
      (+hr16, (hr4, hrr)) = pr
      (hval0, hsr) = ps
      +bs1 = Xe.pure.bs(o => Ob.X.pop(r, o), Xe.pure.pop(r))
      +bs2 = PopRegs.bs(rest)
      +hsp = Mc.code_span.split_k(bs1, bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc0)
      +hc1 = K.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))), hsp)
      +hc2_raw = K.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))), hsp)
      +k_cur = Nat.add(k, Nat.mul(8n, 1n+List.length(&2, U32, rest)))
      +k_nxt = Nat.add(k, Nat.mul(8n, List.length(&2, U32, rest)))
      +ek_step: {k_cur == Nat.add(k_nxt, 8n) : Nat} = pop_all.k_step(k, List.length(&2, U32, rest))
      +hk_nxt_le: {Nat.is_le(k_nxt, 128n) == True{} : Bool} =
        nat.le.add_l(k_nxt, 8n, 128n, (%ek_step : {Nat.is_le(_, 128n) == True{} : Bool}; hk_le0))
      +a_cur = Word.sub(64n, rsp0, XW.U64.from_nat(k_cur))
      +hr_cur = K.p2.fst(Iv.StackRange(a_cur), {XW.U64.le_u(a_cur, rsp0) == True{} : Bool}, sub_nat.stack_range(rsp0, k_cur, hhi, hle, hk_le0))
      +hcan1: {XM.Vmas.can(Mc.Env.vmas(e), XE.Regs.get(rs, 4), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 4), a_cur, ersp0) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
         Op.vmas.can.stack(e, a_cur, 8, True{}, False{}, hr_cur, {==}))
      +len1 = Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n)
      +elen1: {List.length(&2, Word(8n), bs1) == len1 : Nat} = Op.len.pop(r)
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len1))
      +rs1_r = XE.Regs.set_rip(rs, rip1)
      +sp1 = Word.add(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))
      +rs1_sp = XE.Regs.set(rs1_r, 4, sp1)
      +val1 = St.Bytes.load64(xb, XE.Regs.get(rs, 4))
      +rs1 = XE.Regs.set(rs1_sp, r, val1)
      +hs1 = Mc.step.pop(e, rs, xb, bits, r, hr16, hcan1, cs, hc1)
      +erip1: {XE.Regs.rip(rs1) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))),
          Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_sp), rip1,
            St.regs.rip.set(rs1_sp, r, val1, hr16),
            Equal.trans(Word(64n), XE.Regs.rip(rs1_sp), XE.Regs.rip(rs1_r), rip1,
              St.regs.rip.set(rs1_r, 4, sp1, {==}), Mc.regs.rip.set_rip(rs, rip1))),
          Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), len1, List.length(&2, Word(8n), bs1), Equal.sym(Nat, List.length(&2, Word(8n), bs1), len1, elen1)))
      +ea_nxt: {sp1 == Word.sub(64n, rsp0, XW.U64.from_nat(k_nxt)) : Word(64n)} =
        Equal.trans(Word(64n), sp1,
          Word.add(64n, Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k_nxt, 8n))), XW.U64.from_nat(8n)),
          Word.sub(64n, rsp0, XW.U64.from_nat(k_nxt)),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs, 4), Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k_nxt, 8n))),
            Equal.trans(Word(64n), XE.Regs.get(rs, 4), a_cur, Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(k_nxt, 8n))), ersp0,
              Equal.cong(Nat, Word(64n), z => Word.sub(64n, rsp0, XW.U64.from_nat(z)), k_cur, Nat.add(k_nxt, 8n), ek_step))),
          word.sub.add_nat(rsp0, k_nxt, 8n))
      +ersp1: {XE.Regs.get(rs1, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(k_nxt)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 4), XE.Regs.get(rs1_sp, 4), Word.sub(64n, rsp0, XW.U64.from_nat(k_nxt)),
          St.regs.get.set.ne(rs1_sp, r, 4, val1, hr16, {==}, hr4),
          Equal.trans(Word(64n), XE.Regs.get(rs1_sp, 4), sp1, Word.sub(64n, rsp0, XW.U64.from_nat(k_nxt)),
            St.regs.get.set.eq(rs1_r, 4, sp1, {==}), ea_nxt))
      +efl1: {XE.Regs.flags(rs1) == XE.Regs.flags(rs) : XW.Flags} =
        Equal.trans(XW.Flags, XE.Regs.flags(rs1), XE.Regs.flags(rs1_sp), XE.Regs.flags(rs),
          St.regs.flags.set(rs1_sp, r, val1, hr16),
          Equal.trans(XW.Flags, XE.Regs.flags(rs1_sp), XE.Regs.flags(rs1_r), XE.Regs.flags(rs),
            St.regs.flags.set(rs1_r, 4, sp1, {==}),
            St.regs.flags.set_rip(rs, rip1)))
      +er1_eq: {XE.Regs.get(rs1, r) == XE.Regs.get(rs0, r) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, r), val1, XE.Regs.get(rs0, r),
          St.regs.get.set.eq(rs1_sp, r, val1, hr16),
          Equal.trans(Word(64n), val1, St.Bytes.load64(xb, a_cur), XE.Regs.get(rs0, r),
            Equal.cong(Word(64n), Word(64n), z => St.Bytes.load64(xb, z), XE.Regs.get(rs, 4), a_cur, ersp0), hval0))
      +hc2: Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))), erip1) :
          Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_raw)
      use_pop_all(e, rs1, xb, bits, rsp0, k, rest, rs0,
        step.pop_all(rest, e, rs1, xb, bits, rsp0, k, rs0, ersp1, hhi, hle, hk_nxt_le, hrr, hsr, cs, hc2),
        PopAllOk(e, rs, xb, bits, rsp0, k, Con{r, rest}, rs0),
        +rs2 => hs2 => erip2 => ersp2 => efl2 => eget2 =>
          +hs12 = XSt.steps.trans(1n, List.length(&2, U32, rest), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2)
          +erip12: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))), erip2,
              Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
                Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))), XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
                Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))),
                Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), bs2))), XE.Regs.rip(rs1),
                  Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))), erip1),
                Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1))), XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
                  Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)))),
                  Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))),
                  Mc.add.rip.assoc(XE.Regs.rip(rs), List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)),
                  Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)),
                    Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)), List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)),
                    Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)), K.len.app(Word(8n), bs1, bs2))))))
          +efl12 = Equal.trans(XW.Flags, XE.Regs.flags(rs2), XE.Regs.flags(rs1), XE.Regs.flags(rs), efl2, efl1)
          +eget12 = regs15_pop.cons(rs, rs1_r, rs1_sp, rs1, rs2, rs0, rip1, sp1, val1, r, rest, hr16, {==}, {==}, {==}, er1_eq, eget2)
          (rs2, (hs12, (erip12, (ersp2, (efl12, eget12))))))

# Grow epilogue: .Ldone (pop9 + jmp r11) = 16B, 10 steps -> rip = rs0[11], rsp = rsp0, rbx = rs[3], pinned + slot regs restored!
def GrowRegs.push() -> List<&2, U32>:
  [0, 1, 2, 6, 7, 8, 9, 10, 11]

def GrowRegs.pop() -> List<&2, U32>:
  [11, 10, 9, 8, 7, 6, 2, 1, 0]

def GrowEpi.bs() -> Bs():
  K.app(Word(8n), PopRegs.bs(GrowRegs.pop()), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(227)])

def saved_at_to_rev9(+xb: XM.Bytes, +rsp0: Word(64n), +rs0: XE.Regs,
  hs: SavedAt(xb, rsp0, 0n, GrowRegs.push(), rs0)) -> SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0):
  (h0, (h1, (h2, (h6, (h7, (h8, (h9, (h10, (h11, _))))))))) = hs
  (h11, (h10, (h9, (h8, (h7, (h6, (h2, (h1, (h0, Unit{})))))))))

def saved_rev.pres_data(+xb: XM.Bytes, +rsp0: Word(64n), +off: U32, +w: Word(64n), +k: Nat,
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  +hnc7: {H.carry(off, 7) == False{} : Bool}, hkl: {Nat.is_le(k, 128n) == True{} : Bool}, hkal: St.Aligned8(XW.U64.from_nat(k))) ->
  {St.Bytes.load64(St.Bytes.store64(xb, H.W64(256, off), w), Word.sub(64n, rsp0, XW.U64.from_nat(k))) ==
   St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(k))) : Word(64n)}:
  +ak = Word.sub(64n, rsp0, XW.U64.from_nat(k))
  +hrk = K.p2.fst(Iv.StackRange(ak), {XW.U64.le_u(ak, rsp0) == True{} : Bool}, sub_nat.stack_range(rsp0, k, hhi, hle, hkl))
  Iv.load64.store64.no_carry_hi_ne(xb, 256, off, ak, w, hnc7, aligned8.sub(rsp0, XW.U64.from_nat(k), hal, hkal),
    Q.eq.sym(St.Hi(ak), 256, False{}, Op.stack_hi.ne_lt28672(ak, 256, hrk, {==})))

def saved_rev9.store64_data(+xb: XM.Bytes, +rsp0: Word(64n), +rs0: XE.Regs, +off: U32, +w: Word(64n),
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  +hnc7: {H.carry(off, 7) == False{} : Bool},
  hs: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0)) -> SavedRev(St.Bytes.store64(xb, H.W64(256, off), w), rsp0, 0n, GrowRegs.pop(), rs0):
  (h11, (h10, (h9, (h8, (h7, (h6, (h2, (h1, (h0, _))))))))) = hs
  +xb2 = St.Bytes.store64(xb, H.W64(256, off), w)
  (Equal.trans(Word(64n), St.Bytes.load64(xb2, Word.sub(64n, rsp0, XW.U64.from_nat(72n))), St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(72n))), XE.Regs.get(rs0, 11), saved_rev.pres_data(xb, rsp0, off, w, 72n, hal, hhi, hle, hnc7, {==}, ({==}, ({==}, {==}))), h11),
  (Equal.trans(Word(64n), St.Bytes.load64(xb2, Word.sub(64n, rsp0, XW.U64.from_nat(64n))), St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(64n))), XE.Regs.get(rs0, 10), saved_rev.pres_data(xb, rsp0, off, w, 64n, hal, hhi, hle, hnc7, {==}, ({==}, ({==}, {==}))), h10),
  (Equal.trans(Word(64n), St.Bytes.load64(xb2, Word.sub(64n, rsp0, XW.U64.from_nat(56n))), St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(56n))), XE.Regs.get(rs0, 9), saved_rev.pres_data(xb, rsp0, off, w, 56n, hal, hhi, hle, hnc7, {==}, ({==}, ({==}, {==}))), h9),
  (Equal.trans(Word(64n), St.Bytes.load64(xb2, Word.sub(64n, rsp0, XW.U64.from_nat(48n))), St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(48n))), XE.Regs.get(rs0, 8), saved_rev.pres_data(xb, rsp0, off, w, 48n, hal, hhi, hle, hnc7, {==}, ({==}, ({==}, {==}))), h8),
  (Equal.trans(Word(64n), St.Bytes.load64(xb2, Word.sub(64n, rsp0, XW.U64.from_nat(40n))), St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(40n))), XE.Regs.get(rs0, 7), saved_rev.pres_data(xb, rsp0, off, w, 40n, hal, hhi, hle, hnc7, {==}, ({==}, ({==}, {==}))), h7),
  (Equal.trans(Word(64n), St.Bytes.load64(xb2, Word.sub(64n, rsp0, XW.U64.from_nat(32n))), St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(32n))), XE.Regs.get(rs0, 6), saved_rev.pres_data(xb, rsp0, off, w, 32n, hal, hhi, hle, hnc7, {==}, ({==}, ({==}, {==}))), h6),
  (Equal.trans(Word(64n), St.Bytes.load64(xb2, Word.sub(64n, rsp0, XW.U64.from_nat(24n))), St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(24n))), XE.Regs.get(rs0, 2), saved_rev.pres_data(xb, rsp0, off, w, 24n, hal, hhi, hle, hnc7, {==}, ({==}, ({==}, {==}))), h2),
  (Equal.trans(Word(64n), St.Bytes.load64(xb2, Word.sub(64n, rsp0, XW.U64.from_nat(16n))), St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(16n))), XE.Regs.get(rs0, 1), saved_rev.pres_data(xb, rsp0, off, w, 16n, hal, hhi, hle, hnc7, {==}, ({==}, ({==}, {==}))), h1),
  (Equal.trans(Word(64n), St.Bytes.load64(xb2, Word.sub(64n, rsp0, XW.U64.from_nat(8n))), St.Bytes.load64(xb, Word.sub(64n, rsp0, XW.U64.from_nat(8n))), XE.Regs.get(rs0, 0), saved_rev.pres_data(xb, rsp0, off, w, 8n, hal, hhi, hle, hnc7, {==}, ({==}, ({==}, {==}))), h0),
   Unit{})))))))))

def GrowEpiOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +res: Word(64n)) -> Data:
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2(XSt.Steps(10n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)),
    K.P2({XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp0, rbp),
    K.P2({XE.Regs.get(rs2, 3) == res : Word(64n)},
         Op.SlotRegsEx(rs0, rs2, 3)))))>

def reg_eq.set_rip(+rs1: XE.Regs, +rs0: XE.Regs, +tgt: Word(64n), +q: U32,
  gq: {XE.Regs.get(rs1, q) == XE.Regs.get(rs0, q) : Word(64n)}) ->
  {XE.Regs.get(XE.Regs.set_rip(rs1, tgt), q) == XE.Regs.get(rs0, q) : Word(64n)}:
  Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs1, tgt), q), XE.Regs.get(rs1, q), XE.Regs.get(rs0, q),
    St.regs.get.set_rip(rs1, q, tgt), gq)

def grow_epi.finish(+e: Mc.Env, +rs: XE.Regs, +rs1: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +res: Word(64n),
  +erbx: {XE.Regs.get(rs, 3) == res : Word(64n)},
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  hs1: XSt.Steps(9n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits)),
  erip1: {XE.Regs.rip(rs1) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), PopRegs.bs(GrowRegs.pop())))) : Word(64n)},
  ersp1_raw: {XE.Regs.get(rs1, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(0n)) : Word(64n)},
  eget1: Regs15Pop(rs1, rs0, rs, GrowRegs.pop()),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc_jmp_raw: Mc.CodeSpan([Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(227)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), PopRegs.bs(GrowRegs.pop())))))) ->
  GrowEpiOk(e, rs, xb, bits, rsp0, rbp, rs0, res):
  (g0, (g1, (g2, (g3, (g5, (g6, (g7, (g8, (g9, (g10, (g11, (g12, (g13, (g14, g15)))))))))))))) = eget1
  +ersp1: {XE.Regs.get(rs1, 4) == rsp0 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 4), Word.sub(64n, rsp0, Word.zero(64n)), rsp0, ersp1_raw, W.sbc.zero(64n, rsp0))
  +hc_jmp: Mc.CodeSpan([Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(227)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), PopRegs.bs(GrowRegs.pop())))), erip1) :
      Mc.CodeSpan([Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(227)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_jmp_raw)
  +hs2 = step.jmp_r11(e, rs1, xb, bits, cs, hc_jmp)
  +tgt = XE.Regs.get(rs1, 11)
  +rs2 = XE.Regs.set_rip(rs1, tgt)
  +hs12 = XSt.steps.trans(9n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2)
  +erip2: {XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), tgt, XE.Regs.get(rs0, 11),
      Mc.regs.rip.set_rip(rs1, tgt), g11)
  +hp1: Iv.PinnedRegs(rs1, rsp0, rbp) =
    (ersp1,
    (Equal.trans(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), rbp, g5, erbp),
    (Equal.trans(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.Heap.va(), g12, er12),
    (Equal.trans(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), St.Flat.va(), g13, er13),
    (Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), g14, er14),
     Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), g15, er15))))))
  +hp2 = Iv.pinned.set_rip(rs1, rsp0, rbp, tgt, hp1)
  +erbx2: {XE.Regs.get(rs2, 3) == res : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 3), XE.Regs.get(rs1, 3), res,
      St.regs.get.set_rip(rs1, 3, tgt),
      Equal.trans(Word(64n), XE.Regs.get(rs1, 3), XE.Regs.get(rs, 3), res, g3, erbx))
  +hslots: Op.SlotRegsEx(rs0, rs2, 3) =
    (reg_eq.set_rip(rs1, rs0, tgt, 0, g0),
    (reg_eq.set_rip(rs1, rs0, tgt, 1, g1),
    (reg_eq.set_rip(rs1, rs0, tgt, 2, g2),
    (reg_eq.set_rip(rs1, rs0, tgt, 6, g6),
    (reg_eq.set_rip(rs1, rs0, tgt, 7, g7),
    (reg_eq.set_rip(rs1, rs0, tgt, 8, g8),
    (reg_eq.set_rip(rs1, rs0, tgt, 9, g9),
     reg_eq.set_rip(rs1, rs0, tgt, 10, g10))))))))
  (rs2, (hs12, (erip2, (hp2, (erbx2, hslots)))))

def step.grow_epilogue(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +res: Word(64n),
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)},
  +erbx: {XE.Regs.get(rs, 3) == res : Word(64n)},
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  GrowEpiOk(e, rs, xb, bits, rsp0, rbp, rs0, res):
  +hsp = Mc.code_span.split_k(PopRegs.bs(GrowRegs.pop()), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(227)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +hc_pop = K.p2.fst(Mc.CodeSpan(PopRegs.bs(GrowRegs.pop()), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan([Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(227)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), PopRegs.bs(GrowRegs.pop()))))), hsp)
  +hc_jmp_raw = K.p2.snd(Mc.CodeSpan(PopRegs.bs(GrowRegs.pop()), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan([Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(227)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), PopRegs.bs(GrowRegs.pop()))))), hsp)
  +hregs: RegsOk(GrowRegs.pop()) =
    (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))
  use_pop_all(e, rs, xb, bits, rsp0, 0n, GrowRegs.pop(), rs0,
    step.pop_all(GrowRegs.pop(), e, rs, xb, bits, rsp0, 0n, rs0, ersp, hhi, hle, {==}, hregs, hsav, cs, hc_pop),
    GrowEpiOk(e, rs, xb, bits, rsp0, rbp, rs0, res),
    +rs1 => hs1 => erip1 => ersp1_raw => _ => eget1 =>
      grow_epi.finish(e, rs, rs1, xb, bits, rsp0, rbp, rs0, res, erbx, erbp, er12, er13, er14, er15, hs1, erip1, ersp1_raw, eget1, cs, hc_jmp_raw))




# 2D. __grow / __flat_grow full stub & Em.Instr.grow / Em.Instr.flat_grow
# -----------------------------------------------------------------------

# Arithmetic: no-carry addition => a + b >= a (unsigned)
def nc_cmp_ok(c: Bool, r: Cmp) -> Bool:
  match c:
    case False{}: Cmp.is_ge(r)
    case True{}: Cmp.is_gt(r)

def cmp_fin.nc_ok.f(y: Bool, c: Bool, cr: Cmp,
  h: {nc_cmp_ok(Bool.and(y, c), cr) == True{} : Bool}) ->
  {nc_cmp_ok(c, Word.cmp.fin(Bool.xor(y, c), False{}, cr)) == True{} : Bool}:
  match y c cr h:
    case False{} False{} LT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case False{} False{} EQ{} _: {==}
    case False{} False{} GT{} _: {==}
    case False{} True{} LT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case False{} True{} EQ{} _: {==}
    case False{} True{} GT{} _: {==}
    case True{} False{} LT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} False{} EQ{} _: {==}
    case True{} False{} GT{} _: {==}
    case True{} True{} LT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} True{} EQ{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} True{} GT{} _: {==}

def cmp_fin.nc_ok.t(y: Bool, c: Bool, cr: Cmp,
  h: {nc_cmp_ok(Bool.or(y, c), cr) == True{} : Bool}) ->
  {nc_cmp_ok(c, Word.cmp.fin(Bool.not(Bool.xor(y, c)), True{}, cr)) == True{} : Bool}:
  match y c cr h:
    case False{} False{} LT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case False{} False{} EQ{} _: {==}
    case False{} False{} GT{} _: {==}
    case False{} True{} LT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case False{} True{} EQ{} hf: K.ff({False{} == True{} : Bool}, hf)
    case False{} True{} GT{} _: {==}
    case True{} False{} LT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} False{} EQ{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} False{} GT{} _: {==}
    case True{} True{} LT{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} True{} EQ{} hf: K.ff({False{} == True{} : Bool}, hf)
    case True{} True{} GT{} _: {==}

def add_nc.cmp(n: Nat, a: Word(n), b: Word(n), +c: Bool,
  hnc: {W.out(n, a, b, False{}, c) == False{} : Bool}) ->
  {nc_cmp_ok(c, Word.cmp(n, Word.adc(n, a, b, False{}, c), a)) == True{} : Bool}:
  match n a b c hnc:
    case 0n WNil{} WNil{} False{} _: {==}
    case 0n WNil{} WNil{} True{} hf: K.ff({nc_cmp_ok(True{}, EQ{}) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hf))
    case 1n++p WCon{False{}, +at} WCon{+y, +bt} +c0 h1:
      cmp_fin.nc_ok.f(y, c0, Word.cmp(p, Word.adc(p, at, bt, False{}, Bool.and(y, c0)), at),
        add_nc.cmp(p, at, bt, Bool.and(y, c0), h1))
    case 1n++p WCon{True{}, +at} WCon{+y, +bt} +c0 h1:
      cmp_fin.nc_ok.t(y, c0, Word.cmp(p, Word.adc(p, at, bt, False{}, Bool.or(y, c0)), at),
        add_nc.cmp(p, at, bt, Bool.or(y, c0), h1))

def u32.add.ge_true_of_no_carry(+p: U32, +d: U32, hnc: {H.carry(p, d) == False{} : Bool}) ->
  {U32.is_ge(U32.add(p, d), p) == True{} : Bool}:
  match p d hnc:
    case U32{+wp} U32{+wd} h0:
      add_nc.cmp(32n, wp, wd, False{}, h0)

def u32.ge.trans(+a: U32, +b: U32, +c: U32, hab: {U32.is_ge(a, b) == True{} : Bool}, hbc: {U32.is_ge(b, c) == True{} : Bool}) ->
  {U32.is_ge(a, c) == True{} : Bool}:
  Op.u32.le.to_ge(a, c, Op.u32.le.trans(c, b, a, Op.u32.ge.to_le(b, c, hbc), Op.u32.ge.to_le(a, b, hab)))

def u32.le_false_of_gt65536.if(b: Bool, +n: U32, +lim: U32,
  eb: {U32.is_le(n, lim) == b : Bool},
  hgt: {U32.is_le(n, 65536) == False{} : Bool}, hlim: {U32.is_le(lim, 65536) == True{} : Bool}) ->
  {b == False{} : Bool}:
  match b eb:
    case False{} _: {==}
    case True{} ht:
      Equal.trans(Bool, True{}, U32.is_le(n, 65536), False{},
        Equal.sym(Bool, U32.is_le(n, 65536), True{}, Op.u32.le.trans(n, lim, 65536, ht, hlim)), hgt)

def u32.le_false_of_gt65536(+n: U32, +lim: U32,
  hgt: {U32.is_le(n, 65536) == False{} : Bool}, hlim: {U32.is_le(lim, 65536) == True{} : Bool}) ->
  {U32.is_le(n, lim) == False{} : Bool}:
  u32.le_false_of_gt65536.if(U32.is_le(n, lim), n, lim, {==}, hgt, hlim)

def add_w64_0.carry(+p: U32, +d: U32, hc: {H.carry(p, d) == True{} : Bool}) ->
  {Word.add(64n, H.W64(0, p), H.W64(0, d)) == H.W64(1, U32.add(p, d)) : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, H.W64(0, p), H.W64(0, d)),
    H.W64(H.plus(0, 0, H.carry(p, d)), U32.add(p, d)),
    H.W64(1, U32.add(p, d)),
    H.add(0, p, 0, d),
    %Equal.sym(Bool, H.carry(p, d), True{}, hc) :
      {H.W64(H.plus(0, 0, _), U32.add(p, d)) == H.W64(1, U32.add(p, d)) : Word(64n)};
    {==})

def add_w64_0.comm_nc(+p: U32, +d: U32, hnc: {H.carry(p, d) == False{} : Bool}) ->
  {Word.add(64n, H.W64(0, d), H.W64(0, p)) == H.W64(0, U32.add(p, d)) : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, H.W64(0, d), H.W64(0, p)), Word.add(64n, H.W64(0, p), H.W64(0, d)), H.W64(0, U32.add(p, d)),
    St.adc.comm(64n, H.W64(0, d), H.W64(0, p), False{}),
    In.add_w64_0.nc(p, d, hnc))

def u64.le_65536.w64_0(+n: U32) -> {XW.U64.le_u(H.W64(0, n), H.W64(0, 65536)) == U32.is_le(n, 65536) : Bool}:
  Equal.cong(Cmp, Bool, z => Cmp.is_le(z), Word.cmp(64n, H.W64(0, n), H.W64(0, 65536)), U32.cmp(n, 65536), H.cmp(0, n, 0, 65536))

def u64.le_65536.w64_1(+n: U32) -> {XW.U64.le_u(H.W64(1, n), H.W64(0, 65536)) == False{} : Bool}:
  Equal.cong(Cmp, Bool, z => Cmp.is_le(z), Word.cmp(64n, H.W64(1, n), H.W64(0, 65536)), GT{}, H.cmp(1, n, 0, 65536))

# Sys.clobber register lemmas
def sys_clobber.rip(+rs: XE.Regs, +ret: Word(64n)) -> {XE.Regs.rip(XE.Sys.clobber(rs, ret)) == XE.Regs.rip(rs) : Word(64n)}:
  +r0 = XE.Regs.set(rs, 0, ret)
  +r1 = XE.Regs.set(r0, 1, XE.Regs.rip(rs))
  Equal.trans(Word(64n), XE.Regs.rip(XE.Regs.set(r1, 11, XW.U64.zero())), XE.Regs.rip(r1), XE.Regs.rip(rs),
    St.regs.rip.set(r1, 11, XW.U64.zero(), {==}),
    Equal.trans(Word(64n), XE.Regs.rip(r1), XE.Regs.rip(r0), XE.Regs.rip(rs),
      St.regs.rip.set(r0, 1, XE.Regs.rip(rs), {==}),
      St.regs.rip.set(rs, 0, ret, {==})))

def sys_clobber.get.rax(+rs: XE.Regs, +ret: Word(64n)) -> {XE.Regs.get(XE.Sys.clobber(rs, ret), 0) == ret : Word(64n)}:
  +r0 = XE.Regs.set(rs, 0, ret)
  +r1 = XE.Regs.set(r0, 1, XE.Regs.rip(rs))
  Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(r1, 11, XW.U64.zero()), 0), XE.Regs.get(r1, 0), ret,
    St.regs.get.set.ne(r1, 11, 0, XW.U64.zero(), {==}, {==}, {==}),
    Equal.trans(Word(64n), XE.Regs.get(r1, 0), XE.Regs.get(r0, 0), ret,
      St.regs.get.set.ne(r0, 1, 0, XE.Regs.rip(rs), {==}, {==}, {==}),
      St.regs.get.set.eq(rs, 0, ret, {==})))

def sys_clobber.get.ne(+rs: XE.Regs, +ret: Word(64n), +q: U32,
  +hq16: {U32.is_lt(q, 16) == True{} : Bool}, h0: {U32.is_eq(0, q) == False{} : Bool},
  h1: {U32.is_eq(1, q) == False{} : Bool}, h11: {U32.is_eq(11, q) == False{} : Bool}) ->
  {XE.Regs.get(XE.Sys.clobber(rs, ret), q) == XE.Regs.get(rs, q) : Word(64n)}:
  +r0 = XE.Regs.set(rs, 0, ret)
  +r1 = XE.Regs.set(r0, 1, XE.Regs.rip(rs))
  Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(r1, 11, XW.U64.zero()), q), XE.Regs.get(r1, q), XE.Regs.get(rs, q),
    St.regs.get.set.ne(r1, 11, q, XW.U64.zero(), {==}, hq16, h11),
    Equal.trans(Word(64n), XE.Regs.get(r1, q), XE.Regs.get(r0, q), XE.Regs.get(rs, q),
      St.regs.get.set.ne(r0, 1, q, XE.Regs.rip(rs), {==}, hq16, h1),
      St.regs.get.set.ne(rs, 0, q, ret, {==}, hq16, h0)))

# Helper: extract reg value from Regs15Eq
def regs15.r3(+r1: XE.Regs, +r2: XE.Regs, h: Regs15Eq(r1, r2)) -> {XE.Regs.get(r1, 3) == XE.Regs.get(r2, 3) : Word(64n)}:
  (_, (_, (_, (g3, _)))) = h
  g3

def regs15.r5(+r1: XE.Regs, +r2: XE.Regs, h: Regs15Eq(r1, r2)) -> {XE.Regs.get(r1, 5) == XE.Regs.get(r2, 5) : Word(64n)}:
  (_, (_, (_, (_, (g5, _))))) = h
  g5

def regs15.r12(+r1: XE.Regs, +r2: XE.Regs, h: Regs15Eq(r1, r2)) -> {XE.Regs.get(r1, 12) == XE.Regs.get(r2, 12) : Word(64n)}:
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (g12, _)))))))))))) = h
  g12

def regs15.r13(+r1: XE.Regs, +r2: XE.Regs, h: Regs15Eq(r1, r2)) -> {XE.Regs.get(r1, 13) == XE.Regs.get(r2, 13) : Word(64n)}:
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (g13, _))))))))))))) = h
  g13

def regs15.r14(+r1: XE.Regs, +r2: XE.Regs, h: Regs15Eq(r1, r2)) -> {XE.Regs.get(r1, 14) == XE.Regs.get(r2, 14) : Word(64n)}:
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (g14, _)))))))))))))) = h
  g14

def regs15.r15(+r1: XE.Regs, +r2: XE.Regs, h: Regs15Eq(r1, r2)) -> {XE.Regs.get(r1, 15) == XE.Regs.get(r2, 15) : Word(64n)}:
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, g15)))))))))))))) = h
  g15

def span.shift_add(+bs: Bs(), +e: Mc.Env, +base: Word(64n), +n1: Nat, +n2: Nat,
  hc: Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, base, XW.U64.from_nat(n1)), XW.U64.from_nat(n2)))) ->
  Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(Nat.add(n1, n2)))):
  %Mc.add.rip.assoc(base, n1, n2) : Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _)
  hc

# Grow stub byte blocks (109B total: 13 + 19 + 35 + 21 + 5 + 16 = 109)
def Grow.b_push() -> Bs():
  PushRegs.bs(GrowRegs.push())

def Grow.b_chk(+is_flat: Bool) -> Bs():
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov32(0, 3, o), Xe.pure.mov32(0, 3)),
  K.app(Word(8n), [Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(127), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 72, 64))],
  K.app(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(141), Sd.Byte.from_u32(20), Sd.Byte.from_u32(7)],
  K.app(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(129), Sd.Byte.from_u32(250), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(1), Sd.Byte.from_u32(0)],
                  [Sd.Byte.from_u32(119), Sd.Byte.from_u32(56)]))))

def Grow.b_sys(+is_flat: Bool) -> Bs():
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov64(6, 7, o), Xe.pure.mov64(6, 7)),
  K.app(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(230), Sd.Byte.from_u32(16)],
  K.app(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(226), Sd.Byte.from_u32(16)],
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov64(7, Bool.pick(U32, is_flat, 13, 12), o), Xe.pure.mov64(7, Bool.pick(U32, is_flat, 13, 12))),
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(10, 1, o), Xe.pure.imm32(10, 1)),
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(0, 25, o), Xe.pure.imm32(0, 25)),
  K.app(Word(8n), [Sd.Byte.from_u32(15), Sd.Byte.from_u32(5)],
  K.app(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(61), Sd.Byte.from_u32(1), Sd.Byte.from_u32(240), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255)],
                  [Sd.Byte.from_u32(115), Sd.Byte.from_u32(21)]))))))))

def Grow.b_ok(+is_flat: Bool) -> Bs():
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov64(Bool.pick(U32, is_flat, 13, 12), 0, o), Xe.pure.mov64(Bool.pick(U32, is_flat, 13, 12), 0)),
  K.app(Word(8n), [Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(71), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 72, 64))],
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov32(2, 3, o), Xe.pure.mov32(2, 3)),
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.rr64(1, 2, 0, o), Xe.pure.rr64(1, 2, 0)),
  K.app(Word(8n), [Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(87), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 72, 64))],
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov64(3, 0, o), Xe.pure.mov64(3, 0)),
                  [Sd.Byte.from_u32(235), Sd.Byte.from_u32(5)]))))))

def Grow.b_fail() -> Bs():
  Xe.pure.bs(o => Ob.X.imm32(3, 4294967295, o), Xe.pure.imm32(3, 4294967295))

def Grow.bytes(+is_flat: Bool) -> Bs():
  K.app(Word(8n), Grow.b_push(),
  K.app(Word(8n), Grow.b_chk(is_flat),
  K.app(Word(8n), Grow.b_sys(is_flat),
  K.app(Word(8n), Grow.b_ok(is_flat),
  K.app(Word(8n), Grow.b_fail(),
                  GrowEpi.bs())))))

def GrowSpan(+is_flat: Bool, +e: Mc.Env, +base: Word(64n)) -> Data:
  K.P2(Mc.CodeSpan(Grow.b_push(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), base),
  K.P2(Mc.CodeSpan(Grow.b_chk(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(13n))),
  K.P2(Mc.CodeSpan(Grow.b_sys(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(32n))),
  K.P2(Mc.CodeSpan(Grow.b_ok(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(67n))),
  K.P2(Mc.CodeSpan(Grow.b_fail(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(88n))),
       Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(93n))))))))

def grow_span.of_bytes(is_flat: Bool, +e: Mc.Env, +base: Word(64n),
  +hc: Mc.CodeSpan(Grow.bytes(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), base)) ->
  GrowSpan(is_flat, e, base):
  match is_flat hc:
    case False{} hc0:
      +b0 = Grow.b_push()
      +b1 = Grow.b_chk(False{})
      +b2 = Grow.b_sys(False{})
      +b3 = Grow.b_ok(False{})
      +b4 = Grow.b_fail()
      +b5 = GrowEpi.bs()
      +r1 = Word.add(64n, base, XW.U64.from_nat(13n))
      +r2 = Word.add(64n, base, XW.U64.from_nat(32n))
      +r3 = Word.add(64n, base, XW.U64.from_nat(67n))
      +r4 = Word.add(64n, base, XW.U64.from_nat(88n))
      +p0 = Mc.code_span.split_k(b0, K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5)))),
        Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), base, hc0)
      +h0 = K.p2.fst(Mc.CodeSpan(b0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), base),
        Mc.CodeSpan(K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), p0)
      +hr1 = K.p2.snd(Mc.CodeSpan(b0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), base),
        Mc.CodeSpan(K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), p0)
      +p1 = Mc.code_span.split_k(b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5))),
        Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1, hr1)
      +h1 = K.p2.fst(Mc.CodeSpan(b1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1),
        Mc.CodeSpan(K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(19n))), p1)
      +hr2 = span.shift_add(K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5))), e, base, 13n, 19n,
        K.p2.snd(Mc.CodeSpan(b1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1),
          Mc.CodeSpan(K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(19n))), p1))
      +p2 = Mc.code_span.split_k(b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5)),
        Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2, hr2)
      +h2 = K.p2.fst(Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2),
        Mc.CodeSpan(K.app(Word(8n), b3, K.app(Word(8n), b4, b5)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(35n))), p2)
      +hr3 = span.shift_add(K.app(Word(8n), b3, K.app(Word(8n), b4, b5)), e, base, 32n, 35n,
        K.p2.snd(Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2),
          Mc.CodeSpan(K.app(Word(8n), b3, K.app(Word(8n), b4, b5)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(35n))), p2))
      +p3 = Mc.code_span.split_k(b3, K.app(Word(8n), b4, b5),
        Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3, hr3)
      +h3 = K.p2.fst(Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3),
        Mc.CodeSpan(K.app(Word(8n), b4, b5), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(21n))), p3)
      +hr4 = span.shift_add(K.app(Word(8n), b4, b5), e, base, 67n, 21n,
        K.p2.snd(Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3),
          Mc.CodeSpan(K.app(Word(8n), b4, b5), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(21n))), p3))
      +p4 = Mc.code_span.split_k(b4, b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4, hr4)
      +h4 = K.p2.fst(Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4),
        Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(5n))), p4)
      +h5 = span.shift_add(b5, e, base, 88n, 5n,
        K.p2.snd(Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4),
          Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(5n))), p4))
      (h0, (h1, (h2, (h3, (h4, h5)))))
    case True{} hc1:
      +b0 = Grow.b_push()
      +b1 = Grow.b_chk(True{})
      +b2 = Grow.b_sys(True{})
      +b3 = Grow.b_ok(True{})
      +b4 = Grow.b_fail()
      +b5 = GrowEpi.bs()
      +r1 = Word.add(64n, base, XW.U64.from_nat(13n))
      +r2 = Word.add(64n, base, XW.U64.from_nat(32n))
      +r3 = Word.add(64n, base, XW.U64.from_nat(67n))
      +r4 = Word.add(64n, base, XW.U64.from_nat(88n))
      +p0 = Mc.code_span.split_k(b0, K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5)))),
        Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), base, hc1)
      +h0 = K.p2.fst(Mc.CodeSpan(b0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), base),
        Mc.CodeSpan(K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), p0)
      +hr1 = K.p2.snd(Mc.CodeSpan(b0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), base),
        Mc.CodeSpan(K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), p0)
      +p1 = Mc.code_span.split_k(b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5))),
        Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1, hr1)
      +h1 = K.p2.fst(Mc.CodeSpan(b1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1),
        Mc.CodeSpan(K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(19n))), p1)
      +hr2 = span.shift_add(K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5))), e, base, 13n, 19n,
        K.p2.snd(Mc.CodeSpan(b1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1),
          Mc.CodeSpan(K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(19n))), p1))
      +p2 = Mc.code_span.split_k(b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5)),
        Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2, hr2)
      +h2 = K.p2.fst(Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2),
        Mc.CodeSpan(K.app(Word(8n), b3, K.app(Word(8n), b4, b5)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(35n))), p2)
      +hr3 = span.shift_add(K.app(Word(8n), b3, K.app(Word(8n), b4, b5)), e, base, 32n, 35n,
        K.p2.snd(Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2),
          Mc.CodeSpan(K.app(Word(8n), b3, K.app(Word(8n), b4, b5)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(35n))), p2))
      +p3 = Mc.code_span.split_k(b3, K.app(Word(8n), b4, b5),
        Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3, hr3)
      +h3 = K.p2.fst(Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3),
        Mc.CodeSpan(K.app(Word(8n), b4, b5), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(21n))), p3)
      +hr4 = span.shift_add(K.app(Word(8n), b4, b5), e, base, 67n, 21n,
        K.p2.snd(Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3),
          Mc.CodeSpan(K.app(Word(8n), b4, b5), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(21n))), p3))
      +p4 = Mc.code_span.split_k(b4, b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4, hr4)
      +h4 = K.p2.fst(Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4),
        Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(5n))), p4)
      +h5 = span.shift_add(b5, e, base, 88n, 5n,
        K.p2.snd(Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4),
          Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(5n))), p4))
      (h0, (h1, (h2, (h3, (h4, h5)))))

# Helper: extract GrowEpiOk via continuation
def use_grow_epi(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +res: Word(64n),
  p: GrowEpiOk(e, rs, xb, bits, rsp0, rbp, rs0, res), A: Type,
  f: @+rs2: XE.Regs ->
    XSt.Steps(10n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)) ->
    {XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp0, rbp) ->
    {XE.Regs.get(rs2, 3) == res : Word(64n)} ->
    Op.SlotRegsEx(rs0, rs2, 3) -> A) -> A:
  (+rs2, (hs, (erip, (hp, (erbx, hsl))))) = p
  f(rs2, hs, erip, hp, erbx, hsl)

# Block 1: .Lfail (base+88 -> 11 steps -> return -1)
def GrowFailOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs) -> Data:
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2(XSt.Steps(11n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)),
    K.P2({XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp0, rbp),
    K.P2({XE.Regs.get(rs2, 3) == H.W64(0, 4294967295) : Word(64n)},
         Op.SlotRegsEx(rs0, rs2, 3)))))>

def step.grow.fail_block(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs,
  +erip: {XE.Regs.rip(rs) == Word.add(64n, base, XW.U64.from_nat(88n)) : Word(64n)},
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)},
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc_f: Mc.CodeSpan(Grow.b_fail(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(88n))),
  +hc_e: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(93n)))) ->
  GrowFailOk(e, rs, xb, bits, rsp0, rbp, rs0):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(5n))
  +rs1_r = XE.Regs.set_rip(rs, rip1)
  +rs1 = XE.Regs.set(rs1_r, 3, H.W64(0, 4294967295))
  +hs1 = Mc.step.imm32(e, rs, xb, bits, 3, 4294967295, {==}, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs), Word.add(64n, base, XW.U64.from_nat(88n)), erip) :
      Mc.CodeSpan(Grow.b_fail(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_f))
  +erip1: {XE.Regs.rip(rs1) == Word.add(64n, base, XW.U64.from_nat(93n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1, Word.add(64n, base, XW.U64.from_nat(93n)),
      Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set(rs1_r, 3, H.W64(0, 4294967295), {==}), Mc.regs.rip.set_rip(rs, rip1)),
      Equal.trans(Word(64n), rip1, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(88n)), XW.U64.from_nat(5n)), Word.add(64n, base, XW.U64.from_nat(93n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(5n)), XE.Regs.rip(rs), Word.add(64n, base, XW.U64.from_nat(88n)), erip),
        Mc.add.rip.assoc(base, 88n, 5n)))
  +ersp1: {XE.Regs.get(rs1, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 4), XE.Regs.get(rs1_r, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)),
      St.regs.get.set.ne(rs1_r, 3, 4, H.W64(0, 4294967295), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs1_r, 4), XE.Regs.get(rs, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), St.regs.get.set_rip(rs, 4, rip1), ersp))
  +erbx1: {XE.Regs.get(rs1, 3) == H.W64(0, 4294967295) : Word(64n)} = St.regs.get.set.eq(rs1_r, 3, H.W64(0, 4294967295), {==})
  +erbp1: {XE.Regs.get(rs1, 5) == rbp : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs1_r, 5), rbp,
      St.regs.get.set.ne(rs1_r, 3, 5, H.W64(0, 4294967295), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs1_r, 5), XE.Regs.get(rs, 5), rbp, St.regs.get.set_rip(rs, 5, rip1), erbp))
  +er12_1: {XE.Regs.get(rs1, 12) == St.Heap.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs1_r, 12), St.Heap.va(),
      St.regs.get.set.ne(rs1_r, 3, 12, H.W64(0, 4294967295), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs1_r, 12), XE.Regs.get(rs, 12), St.Heap.va(), St.regs.get.set_rip(rs, 12, rip1), er12))
  +er13_1: {XE.Regs.get(rs1, 13) == St.Flat.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs1_r, 13), St.Flat.va(),
      St.regs.get.set.ne(rs1_r, 3, 13, H.W64(0, 4294967295), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs1_r, 13), XE.Regs.get(rs, 13), St.Flat.va(), St.regs.get.set_rip(rs, 13, rip1), er13))
  +er14_1: {XE.Regs.get(rs1, 14) == St.FnTab.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs1_r, 14), St.FnTab.va(),
      St.regs.get.set.ne(rs1_r, 3, 14, H.W64(0, 4294967295), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs1_r, 14), XE.Regs.get(rs, 14), St.FnTab.va(), St.regs.get.set_rip(rs, 14, rip1), er14))
  +er15_1: {XE.Regs.get(rs1, 15) == St.Data.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs1_r, 15), St.Data.va(),
      St.regs.get.set.ne(rs1_r, 3, 15, H.W64(0, 4294967295), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs1_r, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15))
  +hc_e1: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), Word.add(64n, base, XW.U64.from_nat(93n)), erip1) :
      Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_e)
  use_grow_epi(e, rs1, xb, bits, rsp0, rbp, rs0, H.W64(0, 4294967295),
    step.grow_epilogue(e, rs1, xb, bits, rsp0, rbp, rs0, H.W64(0, 4294967295), ersp1, erbx1, erbp1, er12_1, er13_1, er14_1, er15_1, hhi, hle, hsav, cs, hc_e1),
    GrowFailOk(e, rs, xb, bits, rsp0, rbp, rs0),
    +rs2 => hs2 => erip2 => hp2 => erbx2 => hsl2 =>
      (rs2, (XSt.steps.trans(1n, 10n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2),
        (erip2, (hp2, (erbx2, hsl2))))))

# Helper: single-reg preserve across set(set_rip(rs, rip1), dst, v)
def get_other.set_rip_set(+rs: XE.Regs, +rip1: Word(64n), +dst: U32, +v: Word(64n), +q: U32,
  +hd: {U32.is_lt(dst, 16) == True{} : Bool}, +hq: {U32.is_lt(q, 16) == True{} : Bool},
  hne: {U32.is_eq(dst, q) == False{} : Bool}) ->
  {XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip1), dst, v), q) == XE.Regs.get(rs, q) : Word(64n)}:
  Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip1), dst, v), q), XE.Regs.get(XE.Regs.set_rip(rs, rip1), q), XE.Regs.get(rs, q),
    St.regs.get.set.ne(XE.Regs.set_rip(rs, rip1), dst, q, v, hd, hq, hne),
    St.regs.get.set_rip(rs, q, rip1))

def get_other.set_rip_fl_set(+rs: XE.Regs, +rip1: Word(64n), +fl: XW.Flags, +dst: U32, +v: Word(64n), +q: U32,
  +hd: {U32.is_lt(dst, 16) == True{} : Bool}, +hq: {U32.is_lt(q, 16) == True{} : Bool},
  hne: {U32.is_eq(dst, q) == False{} : Bool}) ->
  {XE.Regs.get(XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl), dst, v), q) == XE.Regs.get(rs, q) : Word(64n)}:
  +r1 = XE.Regs.set_rip(rs, rip1)
  +r2 = XE.Regs.set_flags(r1, fl)
  Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(r2, dst, v), q), XE.Regs.get(r2, q), XE.Regs.get(rs, q),
    St.regs.get.set.ne(r2, dst, q, v, hd, hq, hne),
    Equal.trans(Word(64n), XE.Regs.get(r2, q), XE.Regs.get(r1, q), XE.Regs.get(rs, q),
      St.regs.get.set_flags(r1, q, fl), St.regs.get.set_rip(rs, q, rip1)))

def rip.set_rip_set(+rs: XE.Regs, +rip1: Word(64n), +dst: U32, +v: Word(64n),
  +hd: {U32.is_lt(dst, 16) == True{} : Bool}) ->
  {XE.Regs.rip(XE.Regs.set(XE.Regs.set_rip(rs, rip1), dst, v)) == rip1 : Word(64n)}:
  Equal.trans(Word(64n), XE.Regs.rip(XE.Regs.set(XE.Regs.set_rip(rs, rip1), dst, v)), XE.Regs.rip(XE.Regs.set_rip(rs, rip1)), rip1,
    St.regs.rip.set(XE.Regs.set_rip(rs, rip1), dst, v, hd), Mc.regs.rip.set_rip(rs, rip1))

def rip.set_rip_fl_set(+rs: XE.Regs, +rip1: Word(64n), +fl: XW.Flags, +dst: U32, +v: Word(64n),
  +hd: {U32.is_lt(dst, 16) == True{} : Bool}) ->
  {XE.Regs.rip(XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl), dst, v)) == rip1 : Word(64n)}:
  +r1 = XE.Regs.set_rip(rs, rip1)
  +r2 = XE.Regs.set_flags(r1, fl)
  Equal.trans(Word(64n), XE.Regs.rip(XE.Regs.set(r2, dst, v)), XE.Regs.rip(r2), rip1,
    St.regs.rip.set(r2, dst, v, hd),
    Equal.trans(Word(64n), XE.Regs.rip(r2), XE.Regs.rip(r1), rip1,
      St.regs.rip.set_flags(r1, fl), Mc.regs.rip.set_rip(rs, rip1)))

# Block 2: .Lok (base+67 -> 17 steps -> updates [r15+64/72] = n, returns p)
def GrowOkBlockOk(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32) -> Data:
  +xb_new = St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d)))
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2(XSt.Steps(17n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb_new, bits)),
    K.P2({XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp0, rbp),
    K.P2({XE.Regs.get(rs2, 3) == H.W64(0, p) : Word(64n)},
         Op.SlotRegsEx(rs0, rs2, 3)))))>

def GrowOkSpan(+is_flat: Bool, +e: Mc.Env, +base: Word(64n)) -> Data:
  K.P2(Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(Bool.pick(U32, is_flat, 13, 12), 0, o), Xe.pure.mov64(Bool.pick(U32, is_flat, 13, 12), 0)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(67n))),
  K.P2(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(71), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 72, 64))], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(70n))),
  K.P2(Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov32(2, 3, o), Xe.pure.mov32(2, 3)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(74n))),
  K.P2(Mc.CodeSpan(Xe.pure.bs(o => Ob.X.rr64(1, 2, 0, o), Xe.pure.rr64(1, 2, 0)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(76n))),
  K.P2(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(87), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 72, 64))], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(79n))),
  K.P2(Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(3, 0, o), Xe.pure.mov64(3, 0)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(83n))),
       Mc.CodeSpan([Sd.Byte.from_u32(235), Sd.Byte.from_u32(5)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(86n)))))))))

def split.b_ok(is_flat: Bool, +e: Mc.Env, +base: Word(64n),
  +hc: Mc.CodeSpan(Grow.b_ok(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(67n)))) ->
  GrowOkSpan(is_flat, e, base):
  match is_flat hc:
    case False{} hc0:
      +c0 = Xe.pure.bs(o => Ob.X.mov64(12, 0, o), Xe.pure.mov64(12, 0))
      +c1: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(71), Sd.Byte.from_u32(64)]
      +c2 = Xe.pure.bs(o => Ob.X.mov32(2, 3, o), Xe.pure.mov32(2, 3))
      +c3 = Xe.pure.bs(o => Ob.X.rr64(1, 2, 0, o), Xe.pure.rr64(1, 2, 0))
      +c4: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(87), Sd.Byte.from_u32(64)]
      +c5 = Xe.pure.bs(o => Ob.X.mov64(3, 0, o), Xe.pure.mov64(3, 0))
      +c6: Bs() = [Sd.Byte.from_u32(235), Sd.Byte.from_u32(5)]
      +r0 = Word.add(64n, base, XW.U64.from_nat(67n))
      +r1 = Word.add(64n, base, XW.U64.from_nat(70n))
      +r2 = Word.add(64n, base, XW.U64.from_nat(74n))
      +r3 = Word.add(64n, base, XW.U64.from_nat(76n))
      +r4 = Word.add(64n, base, XW.U64.from_nat(79n))
      +r5 = Word.add(64n, base, XW.U64.from_nat(83n))
      +p0 = Mc.code_span.split_k(c0, K.app(Word(8n), c1, K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0, hc0)
      +h0 = K.p2.fst(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(K.app(Word(8n), c1, K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(3n))), p0)
      +hr1 = span.shift_add(K.app(Word(8n), c1, K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))))), e, base, 67n, 3n,
        K.p2.snd(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(K.app(Word(8n), c1, K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(3n))), p0))
      +p1 = Mc.code_span.split_k(c1, K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1, hr1)
      +h1 = K.p2.fst(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1)
      +hr2 = span.shift_add(K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6)))), e, base, 70n, 4n,
        K.p2.snd(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1))
      +p2 = Mc.code_span.split_k(c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2, hr2)
      +h2 = K.p2.fst(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(2n))), p2)
      +hr3 = span.shift_add(K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))), e, base, 74n, 2n,
        K.p2.snd(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(2n))), p2))
      +p3 = Mc.code_span.split_k(c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3, hr3)
      +h3 = K.p2.fst(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(K.app(Word(8n), c4, K.app(Word(8n), c5, c6)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(3n))), p3)
      +hr4 = span.shift_add(K.app(Word(8n), c4, K.app(Word(8n), c5, c6)), e, base, 76n, 3n,
        K.p2.snd(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(K.app(Word(8n), c4, K.app(Word(8n), c5, c6)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(3n))), p3))
      +p4 = Mc.code_span.split_k(c4, K.app(Word(8n), c5, c6), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4, hr4)
      +h4 = K.p2.fst(Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4), Mc.CodeSpan(K.app(Word(8n), c5, c6), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(4n))), p4)
      +hr5 = span.shift_add(K.app(Word(8n), c5, c6), e, base, 79n, 4n,
        K.p2.snd(Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4), Mc.CodeSpan(K.app(Word(8n), c5, c6), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(4n))), p4))
      +p5 = Mc.code_span.split_k(c5, c6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5, hr5)
      +h5 = K.p2.fst(Mc.CodeSpan(c5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5), Mc.CodeSpan(c6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r5, XW.U64.from_nat(3n))), p5)
      +h6 = span.shift_add(c6, e, base, 83n, 3n,
        K.p2.snd(Mc.CodeSpan(c5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5), Mc.CodeSpan(c6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r5, XW.U64.from_nat(3n))), p5))
      (h0, (h1, (h2, (h3, (h4, (h5, h6))))))
    case True{} hc1:
      +c0 = Xe.pure.bs(o => Ob.X.mov64(13, 0, o), Xe.pure.mov64(13, 0))
      +c1: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(71), Sd.Byte.from_u32(72)]
      +c2 = Xe.pure.bs(o => Ob.X.mov32(2, 3, o), Xe.pure.mov32(2, 3))
      +c3 = Xe.pure.bs(o => Ob.X.rr64(1, 2, 0, o), Xe.pure.rr64(1, 2, 0))
      +c4: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(87), Sd.Byte.from_u32(72)]
      +c5 = Xe.pure.bs(o => Ob.X.mov64(3, 0, o), Xe.pure.mov64(3, 0))
      +c6: Bs() = [Sd.Byte.from_u32(235), Sd.Byte.from_u32(5)]
      +r0 = Word.add(64n, base, XW.U64.from_nat(67n))
      +r1 = Word.add(64n, base, XW.U64.from_nat(70n))
      +r2 = Word.add(64n, base, XW.U64.from_nat(74n))
      +r3 = Word.add(64n, base, XW.U64.from_nat(76n))
      +r4 = Word.add(64n, base, XW.U64.from_nat(79n))
      +r5 = Word.add(64n, base, XW.U64.from_nat(83n))
      +p0 = Mc.code_span.split_k(c0, K.app(Word(8n), c1, K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0, hc1)
      +h0 = K.p2.fst(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(K.app(Word(8n), c1, K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(3n))), p0)
      +hr1 = span.shift_add(K.app(Word(8n), c1, K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))))), e, base, 67n, 3n,
        K.p2.snd(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(K.app(Word(8n), c1, K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(3n))), p0))
      +p1 = Mc.code_span.split_k(c1, K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1, hr1)
      +h1 = K.p2.fst(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1)
      +hr2 = span.shift_add(K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6)))), e, base, 70n, 4n,
        K.p2.snd(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(K.app(Word(8n), c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1))
      +p2 = Mc.code_span.split_k(c2, K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2, hr2)
      +h2 = K.p2.fst(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(2n))), p2)
      +hr3 = span.shift_add(K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))), e, base, 74n, 2n,
        K.p2.snd(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(K.app(Word(8n), c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(2n))), p2))
      +p3 = Mc.code_span.split_k(c3, K.app(Word(8n), c4, K.app(Word(8n), c5, c6)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3, hr3)
      +h3 = K.p2.fst(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(K.app(Word(8n), c4, K.app(Word(8n), c5, c6)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(3n))), p3)
      +hr4 = span.shift_add(K.app(Word(8n), c4, K.app(Word(8n), c5, c6)), e, base, 76n, 3n,
        K.p2.snd(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(K.app(Word(8n), c4, K.app(Word(8n), c5, c6)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(3n))), p3))
      +p4 = Mc.code_span.split_k(c4, K.app(Word(8n), c5, c6), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4, hr4)
      +h4 = K.p2.fst(Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4), Mc.CodeSpan(K.app(Word(8n), c5, c6), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(4n))), p4)
      +hr5 = span.shift_add(K.app(Word(8n), c5, c6), e, base, 79n, 4n,
        K.p2.snd(Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4), Mc.CodeSpan(K.app(Word(8n), c5, c6), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(4n))), p4))
      +p5 = Mc.code_span.split_k(c5, c6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5, hr5)
      +h5 = K.p2.fst(Mc.CodeSpan(c5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5), Mc.CodeSpan(c6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r5, XW.U64.from_nat(3n))), p5)
      +h6 = span.shift_add(c6, e, base, 83n, 3n,
        K.p2.snd(Mc.CodeSpan(c5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5), Mc.CodeSpan(c6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r5, XW.U64.from_nat(3n))), p5))
      (h0, (h1, (h2, (h3, (h4, (h5, h6))))))

def grow_dst_lt(is_flat: Bool) -> {U32.is_lt(Bool.pick(U32, is_flat, 13, 12), 16) == True{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def grow_dst_ne3(is_flat: Bool) -> {U32.is_eq(Bool.pick(U32, is_flat, 13, 12), 3) == False{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def grow_dst_ne4(is_flat: Bool) -> {U32.is_eq(Bool.pick(U32, is_flat, 13, 12), 4) == False{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def grow_dst_ne5(is_flat: Bool) -> {U32.is_eq(Bool.pick(U32, is_flat, 13, 12), 5) == False{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def grow_dst_ne14(is_flat: Bool) -> {U32.is_eq(Bool.pick(U32, is_flat, 13, 12), 14) == False{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def grow_dst_ne15(is_flat: Bool) -> {U32.is_eq(Bool.pick(U32, is_flat, 13, 12), 15) == False{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def grow_off_nc7(is_flat: Bool) -> {H.carry(Bool.pick(U32, is_flat, 72, 64), 7) == False{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def ok_block.r12(is_flat: Bool, +rs: XE.Regs, +rip1: Word(64n),
  erax: {XE.Regs.get(rs, 0) == Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()) : Word(64n)},
  er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)}) ->
  {XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip1), Bool.pick(U32, is_flat, 13, 12), XE.Regs.get(rs, 0)), 12) == St.Heap.va() : Word(64n)}:
  match is_flat erax:
    case False{} ea0: Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip1), 12, XE.Regs.get(rs, 0)), 12), XE.Regs.get(rs, 0), St.Heap.va(), St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), 12, XE.Regs.get(rs, 0), {==}), ea0)
    case True{} _: Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip1), 13, XE.Regs.get(rs, 0)), 12), XE.Regs.get(rs, 12), St.Heap.va(), get_other.set_rip_set(rs, rip1, 13, XE.Regs.get(rs, 0), 12, {==}, {==}, {==}), er12)

def ok_block.r13(is_flat: Bool, +rs: XE.Regs, +rip1: Word(64n),
  erax: {XE.Regs.get(rs, 0) == Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()) : Word(64n)},
  er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)}) ->
  {XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip1), Bool.pick(U32, is_flat, 13, 12), XE.Regs.get(rs, 0)), 13) == St.Flat.va() : Word(64n)}:
  match is_flat erax:
    case False{} _: Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip1), 12, XE.Regs.get(rs, 0)), 13), XE.Regs.get(rs, 13), St.Flat.va(), get_other.set_rip_set(rs, rip1, 12, XE.Regs.get(rs, 0), 13, {==}, {==}, {==}), er13)
    case True{} ea1: Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip1), 13, XE.Regs.get(rs, 0)), 13), XE.Regs.get(rs, 0), St.Flat.va(), St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), 13, XE.Regs.get(rs, 0), {==}), ea1)

def grow_dst_ne0(is_flat: Bool) -> {U32.is_eq(Bool.pick(U32, is_flat, 13, 12), 0) == False{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def step.mov64_ne(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32,
  +hne: {U32.is_eq(dst, src) == False{} : Bool},
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(dst, src, o), Xe.pure.mov64(dst, src)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), dst, XE.Regs.get(rs, src)), xb, bits)):
  %hne :
    XSt.Steps(Bool.pick(Nat, _, 0n, 1n), Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, Bool.pick(XE.Regs, _, rs, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), dst, XE.Regs.get(rs, src))), xb, bits))
  Mc.step.mov64(e, rs, xb, bits, dst, src, hd, hs, cs, hc)

def step.grow.ok_block.go(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  +hnc: {H.carry(p, d) == False{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +erip: {XE.Regs.rip(rs) == Word.add(64n, base, XW.U64.from_nat(67n)) : Word(64n)},
  +erax: {XE.Regs.get(rs, 0) == Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()) : Word(64n)},
  +erbx: {XE.Regs.get(rs, 3) == H.W64(0, d) : Word(64n)},
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)},
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hsp: GrowOkSpan(is_flat, e, base),
  +hc_e: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(93n)))) ->
  GrowOkBlockOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d):
  (h0, (h1, (h2, (h3, (h4, (h5, h6)))))) = hsp
  +n = U32.add(p, d)
  +dst_r = Bool.pick(U32, is_flat, 13, 12)
  +off = Bool.pick(U32, is_flat, 72, 64)
  +hdst_lt = grow_dst_lt(is_flat)
  +hdst_ne3 = grow_dst_ne3(is_flat)
  +hdst_ne4 = grow_dst_ne4(is_flat)
  +hdst_ne5 = grow_dst_ne5(is_flat)
  +hdst_ne14 = grow_dst_ne14(is_flat)
  +hdst_ne15 = grow_dst_ne15(is_flat)
  +hnc7_off = grow_off_nc7(is_flat)
  # Step 1: mov r12/r13, rax (3B: 67 -> 70)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))
  +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), dst_r, XE.Regs.get(rs, 0))
  +hs1 = step.mov64_ne(e, rs, xb, bits, dst_r, 0, grow_dst_ne0(is_flat), hdst_lt, {==}, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs), Word.add(64n, base, XW.U64.from_nat(67n)), erip) :
      Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(dst_r, 0, o), Xe.pure.mov64(dst_r, 0)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h0))
  +erip1: {XE.Regs.rip(rs1) == Word.add(64n, base, XW.U64.from_nat(70n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1, Word.add(64n, base, XW.U64.from_nat(70n)),
      rip.set_rip_set(rs, rip1, dst_r, XE.Regs.get(rs, 0), hdst_lt),
      Equal.trans(Word(64n), rip1, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(67n)), XW.U64.from_nat(3n)), Word.add(64n, base, XW.U64.from_nat(70n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs), Word.add(64n, base, XW.U64.from_nat(67n)), erip),
        Mc.add.rip.assoc(base, 67n, 3n)))
  +erbx1: {XE.Regs.get(rs1, 3) == H.W64(0, d) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 3), XE.Regs.get(rs, 3), H.W64(0, d), get_other.set_rip_set(rs, rip1, dst_r, XE.Regs.get(rs, 0), 3, hdst_lt, {==}, hdst_ne3), erbx)
  +ersp1: {XE.Regs.get(rs1, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_set(rs, rip1, dst_r, XE.Regs.get(rs, 0), 4, hdst_lt, {==}, hdst_ne4), ersp)
  +erbp1: {XE.Regs.get(rs1, 5) == rbp : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), rbp, get_other.set_rip_set(rs, rip1, dst_r, XE.Regs.get(rs, 0), 5, hdst_lt, {==}, hdst_ne5), erbp)
  +er12_1 = ok_block.r12(is_flat, rs, rip1, erax, er12)
  +er13_1 = ok_block.r13(is_flat, rs, rip1, erax, er13)
  +er14_1: {XE.Regs.get(rs1, 14) == St.FnTab.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), get_other.set_rip_set(rs, rip1, dst_r, XE.Regs.get(rs, 0), 14, hdst_lt, {==}, hdst_ne14), er14)
  +er15_1: {XE.Regs.get(rs1, 15) == St.Data.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), get_other.set_rip_set(rs, rip1, dst_r, XE.Regs.get(rs, 0), 15, hdst_lt, {==}, hdst_ne15), er15)
  # Step 2: mov rax, [r15+64/72] (4B: 70 -> 74)
  +rip2 = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))
  +p_val = St.Bytes.load64(xb, H.W64(256, off))
  +rs2 = XE.Regs.set(XE.Regs.set_rip(rs1, rip2), 0, p_val)
  +hs2 = step.load_rax_r15(is_flat, e, rs1, xb, bits, er15_1, hbss, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), Word.add(64n, base, XW.U64.from_nat(70n)), erip1) :
      Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(71), Sd.Byte.from_u32(off)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h1))
  +erip2: {XE.Regs.rip(rs2) == Word.add(64n, base, XW.U64.from_nat(74n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, Word.add(64n, base, XW.U64.from_nat(74n)),
      rip.set_rip_set(rs1, rip2, 0, p_val, {==}),
      Equal.trans(Word(64n), rip2, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(70n)), XW.U64.from_nat(4n)), Word.add(64n, base, XW.U64.from_nat(74n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs1), Word.add(64n, base, XW.U64.from_nat(70n)), erip1),
        Mc.add.rip.assoc(base, 70n, 4n)))
  +erax2: {XE.Regs.get(rs2, 0) == H.W64(0, p) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 0), p_val, H.W64(0, p), St.regs.get.set.eq(XE.Regs.set_rip(rs1, rip2), 0, p_val, {==}), hp_mem)
  +erbx2: {XE.Regs.get(rs2, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 3), XE.Regs.get(rs1, 3), H.W64(0, d), get_other.set_rip_set(rs1, rip2, 0, p_val, 3, {==}, {==}, {==}), erbx1)
  +ersp2: {XE.Regs.get(rs2, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 4), XE.Regs.get(rs1, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_set(rs1, rip2, 0, p_val, 4, {==}, {==}, {==}), ersp1)
  +erbp2: {XE.Regs.get(rs2, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), rbp, get_other.set_rip_set(rs1, rip2, 0, p_val, 5, {==}, {==}, {==}), erbp1)
  +er12_2: {XE.Regs.get(rs2, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), St.Heap.va(), get_other.set_rip_set(rs1, rip2, 0, p_val, 12, {==}, {==}, {==}), er12_1)
  +er13_2: {XE.Regs.get(rs2, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), St.Flat.va(), get_other.set_rip_set(rs1, rip2, 0, p_val, 13, {==}, {==}, {==}), er13_1)
  +er14_2: {XE.Regs.get(rs2, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), St.FnTab.va(), get_other.set_rip_set(rs1, rip2, 0, p_val, 14, {==}, {==}, {==}), er14_1)
  +er15_2: {XE.Regs.get(rs2, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), St.Data.va(), get_other.set_rip_set(rs1, rip2, 0, p_val, 15, {==}, {==}, {==}), er15_1)
  # Step 3: mov edx, ebx (2B: 74 -> 76)
  +rip3 = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(2n))
  +d_z = XW.U64.zext32(XE.Regs.get(rs2, 3))
  +rs3 = XE.Regs.set(XE.Regs.set_rip(rs2, rip3), 2, d_z)
  +hs3 = Mc.step.mov32(e, rs2, xb, bits, 2, 3, {==}, {==}, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, base, XW.U64.from_nat(74n)), erip2) :
      Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov32(2, 3, o), Xe.pure.mov32(2, 3)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h2))
  +erip3: {XE.Regs.rip(rs3) == Word.add(64n, base, XW.U64.from_nat(76n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3, Word.add(64n, base, XW.U64.from_nat(76n)),
      rip.set_rip_set(rs2, rip3, 2, d_z, {==}),
      Equal.trans(Word(64n), rip3, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(74n)), XW.U64.from_nat(2n)), Word.add(64n, base, XW.U64.from_nat(76n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs2), Word.add(64n, base, XW.U64.from_nat(74n)), erip2),
        Mc.add.rip.assoc(base, 74n, 2n)))
  +erax3: {XE.Regs.get(rs3, 0) == H.W64(0, p) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 0), XE.Regs.get(rs2, 0), H.W64(0, p), get_other.set_rip_set(rs2, rip3, 2, d_z, 0, {==}, {==}, {==}), erax2)
  +erdx3: {XE.Regs.get(rs3, 2) == H.W64(0, d) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3, 2), d_z, H.W64(0, d), St.regs.get.set.eq(XE.Regs.set_rip(rs2, rip3), 2, d_z, {==}),
      Equal.trans(Word(64n), d_z, XW.U64.zext32(H.W64(0, d)), H.W64(0, d), Equal.cong(Word(64n), Word(64n), z => XW.U64.zext32(z), XE.Regs.get(rs2, 3), H.W64(0, d), erbx2), In.zext32.w64_0(d)))
  +ersp3: {XE.Regs.get(rs3, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 4), XE.Regs.get(rs2, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_set(rs2, rip3, 2, d_z, 4, {==}, {==}, {==}), ersp2)
  +erbp3: {XE.Regs.get(rs3, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), rbp, get_other.set_rip_set(rs2, rip3, 2, d_z, 5, {==}, {==}, {==}), erbp2)
  +er12_3: {XE.Regs.get(rs3, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 12), XE.Regs.get(rs2, 12), St.Heap.va(), get_other.set_rip_set(rs2, rip3, 2, d_z, 12, {==}, {==}, {==}), er12_2)
  +er13_3: {XE.Regs.get(rs3, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 13), XE.Regs.get(rs2, 13), St.Flat.va(), get_other.set_rip_set(rs2, rip3, 2, d_z, 13, {==}, {==}, {==}), er13_2)
  +er14_3: {XE.Regs.get(rs3, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), St.FnTab.va(), get_other.set_rip_set(rs2, rip3, 2, d_z, 14, {==}, {==}, {==}), er14_2)
  +er15_3: {XE.Regs.get(rs3, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), St.Data.va(), get_other.set_rip_set(rs2, rip3, 2, d_z, 15, {==}, {==}, {==}), er15_2)
  # Step 4: add rdx, rax (3B: 76 -> 79)
  +rip4 = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(3n))
  +sum4 = Word.add(64n, XE.Regs.get(rs3, 2), XE.Regs.get(rs3, 0))
  +fl4 = XW.Flags.add(64n, XE.Regs.get(rs3, 2), XE.Regs.get(rs3, 0), sum4)
  +rs4 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs3, rip4), fl4), 2, sum4)
  +hs4 = Op.step.alu64.w(e, rs3, xb, bits, 1, XS.AluOp.add{}, 2, 0, sum4, fl4,
    dec.op.add, {==}, {==}, {==}, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs3), Word.add(64n, base, XW.U64.from_nat(76n)), erip3) :
      Mc.CodeSpan(Xe.pure.bs(o => Ob.X.rr64(1, 2, 0, o), Xe.pure.rr64(1, 2, 0)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h3))
  +erip4: {XE.Regs.rip(rs4) == Word.add(64n, base, XW.U64.from_nat(79n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4, Word.add(64n, base, XW.U64.from_nat(79n)),
      rip.set_rip_fl_set(rs3, rip4, fl4, 2, sum4, {==}),
      Equal.trans(Word(64n), rip4, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(76n)), XW.U64.from_nat(3n)), Word.add(64n, base, XW.U64.from_nat(79n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs3), Word.add(64n, base, XW.U64.from_nat(76n)), erip3),
        Mc.add.rip.assoc(base, 76n, 3n)))
  +erax4: {XE.Regs.get(rs4, 0) == H.W64(0, p) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 0), XE.Regs.get(rs3, 0), H.W64(0, p), get_other.set_rip_fl_set(rs3, rip4, fl4, 2, sum4, 0, {==}, {==}, {==}), erax3)
  +erdx4: {XE.Regs.get(rs4, 2) == H.W64(0, n) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 2), sum4, H.W64(0, n), St.regs.get.set.eq(XE.Regs.set_flags(XE.Regs.set_rip(rs3, rip4), fl4), 2, sum4, {==}),
      (%Equal.sym(Word(64n), XE.Regs.get(rs3, 2), H.W64(0, d), erdx3) : {Word.add(64n, _, XE.Regs.get(rs3, 0)) == H.W64(0, n) : Word(64n)};
       %Equal.sym(Word(64n), XE.Regs.get(rs3, 0), H.W64(0, p), erax3) : {Word.add(64n, H.W64(0, d), _) == H.W64(0, n) : Word(64n)};
       add_w64_0.comm_nc(p, d, hnc)))
  +ersp4: {XE.Regs.get(rs4, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 4), XE.Regs.get(rs3, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_fl_set(rs3, rip4, fl4, 2, sum4, 4, {==}, {==}, {==}), ersp3)
  +erbp4: {XE.Regs.get(rs4, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(rs3, 5), rbp, get_other.set_rip_fl_set(rs3, rip4, fl4, 2, sum4, 5, {==}, {==}, {==}), erbp3)
  +er12_4: {XE.Regs.get(rs4, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(rs3, 12), St.Heap.va(), get_other.set_rip_fl_set(rs3, rip4, fl4, 2, sum4, 12, {==}, {==}, {==}), er12_3)
  +er13_4: {XE.Regs.get(rs4, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(rs3, 13), St.Flat.va(), get_other.set_rip_fl_set(rs3, rip4, fl4, 2, sum4, 13, {==}, {==}, {==}), er13_3)
  +er14_4: {XE.Regs.get(rs4, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(rs3, 14), St.FnTab.va(), get_other.set_rip_fl_set(rs3, rip4, fl4, 2, sum4, 14, {==}, {==}, {==}), er14_3)
  +er15_4: {XE.Regs.get(rs4, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(rs3, 15), St.Data.va(), get_other.set_rip_fl_set(rs3, rip4, fl4, 2, sum4, 15, {==}, {==}, {==}), er15_3)
  # Step 5: mov [r15+64/72], rdx (4B: 79 -> 83)
  +rip5 = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(4n))
  +rs5 = XE.Regs.set_rip(rs4, rip5)
  +xb_new = St.Bytes.store64(xb, H.W64(256, off), H.W64(0, n))
  +hs5_raw = step.store_r15_rdx(is_flat, e, rs4, xb, bits, er15_4, hbss, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs4), Word.add(64n, base, XW.U64.from_nat(79n)), erip4) :
      Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(87), Sd.Byte.from_u32(off)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h4))
  +hs5: XSt.Steps(1n, Mc.StateOf(e, rs4, xb, bits), Mc.StateOf(e, rs5, xb_new, bits)) =
    (%erdx4 : XSt.Steps(1n, Mc.StateOf(e, rs4, xb, bits), Mc.StateOf(e, rs5, St.Bytes.store64(xb, H.W64(256, off), _), bits)); hs5_raw)
  +cs_new = Iv.code_same.store64.no_carry(xb, Mc.Env.m0(e), 256, off, H.W64(0, n), cs, hnc7_off, {==})
  +hsav_new = saved_rev9.store64_data(xb, rsp0, rs0, off, H.W64(0, n), hal, hhi, hle, hnc7_off, hsav)
  +erip5: {XE.Regs.rip(rs5) == Word.add(64n, base, XW.U64.from_nat(83n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5, Word.add(64n, base, XW.U64.from_nat(83n)),
      Mc.regs.rip.set_rip(rs4, rip5),
      Equal.trans(Word(64n), rip5, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(79n)), XW.U64.from_nat(4n)), Word.add(64n, base, XW.U64.from_nat(83n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs4), Word.add(64n, base, XW.U64.from_nat(79n)), erip4),
        Mc.add.rip.assoc(base, 79n, 4n)))
  +erax5: {XE.Regs.get(rs5, 0) == H.W64(0, p) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 0), XE.Regs.get(rs4, 0), H.W64(0, p), St.regs.get.set_rip(rs4, 0, rip5), erax4)
  +ersp5: {XE.Regs.get(rs5, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 4), XE.Regs.get(rs4, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), St.regs.get.set_rip(rs4, 4, rip5), ersp4)
  +erbp5: {XE.Regs.get(rs5, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 5), XE.Regs.get(rs4, 5), rbp, St.regs.get.set_rip(rs4, 5, rip5), erbp4)
  +er12_5: {XE.Regs.get(rs5, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 12), XE.Regs.get(rs4, 12), St.Heap.va(), St.regs.get.set_rip(rs4, 12, rip5), er12_4)
  +er13_5: {XE.Regs.get(rs5, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 13), XE.Regs.get(rs4, 13), St.Flat.va(), St.regs.get.set_rip(rs4, 13, rip5), er13_4)
  +er14_5: {XE.Regs.get(rs5, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 14), XE.Regs.get(rs4, 14), St.FnTab.va(), St.regs.get.set_rip(rs4, 14, rip5), er14_4)
  +er15_5: {XE.Regs.get(rs5, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 15), XE.Regs.get(rs4, 15), St.Data.va(), St.regs.get.set_rip(rs4, 15, rip5), er15_4)
  # Step 6: mov rbx, rax (3B: 83 -> 86)
  +rip6 = Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(3n))
  +rs6 = XE.Regs.set(XE.Regs.set_rip(rs5, rip6), 3, XE.Regs.get(rs5, 0))
  +hs6 = Mc.step.mov64(e, rs5, xb_new, bits, 3, 0, {==}, {==}, cs_new,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs5), Word.add(64n, base, XW.U64.from_nat(83n)), erip5) :
      Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(3, 0, o), Xe.pure.mov64(3, 0)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h5))
  +erip6: {XE.Regs.rip(rs6) == Word.add(64n, base, XW.U64.from_nat(86n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs6), rip6, Word.add(64n, base, XW.U64.from_nat(86n)),
      rip.set_rip_set(rs5, rip6, 3, XE.Regs.get(rs5, 0), {==}),
      Equal.trans(Word(64n), rip6, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(83n)), XW.U64.from_nat(3n)), Word.add(64n, base, XW.U64.from_nat(86n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs5), Word.add(64n, base, XW.U64.from_nat(83n)), erip5),
        Mc.add.rip.assoc(base, 83n, 3n)))
  +erbx6: {XE.Regs.get(rs6, 3) == H.W64(0, p) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs6, 3), XE.Regs.get(rs5, 0), H.W64(0, p), St.regs.get.set.eq(XE.Regs.set_rip(rs5, rip6), 3, XE.Regs.get(rs5, 0), {==}), erax5)
  +ersp6: {XE.Regs.get(rs6, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 4), XE.Regs.get(rs5, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_set(rs5, rip6, 3, XE.Regs.get(rs5, 0), 4, {==}, {==}, {==}), ersp5)
  +erbp6: {XE.Regs.get(rs6, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 5), XE.Regs.get(rs5, 5), rbp, get_other.set_rip_set(rs5, rip6, 3, XE.Regs.get(rs5, 0), 5, {==}, {==}, {==}), erbp5)
  +er12_6: {XE.Regs.get(rs6, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 12), XE.Regs.get(rs5, 12), St.Heap.va(), get_other.set_rip_set(rs5, rip6, 3, XE.Regs.get(rs5, 0), 12, {==}, {==}, {==}), er12_5)
  +er13_6: {XE.Regs.get(rs6, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 13), XE.Regs.get(rs5, 13), St.Flat.va(), get_other.set_rip_set(rs5, rip6, 3, XE.Regs.get(rs5, 0), 13, {==}, {==}, {==}), er13_5)
  +er14_6: {XE.Regs.get(rs6, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 14), XE.Regs.get(rs5, 14), St.FnTab.va(), get_other.set_rip_set(rs5, rip6, 3, XE.Regs.get(rs5, 0), 14, {==}, {==}, {==}), er14_5)
  +er15_6: {XE.Regs.get(rs6, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 15), XE.Regs.get(rs5, 15), St.Data.va(), get_other.set_rip_set(rs5, rip6, 3, XE.Regs.get(rs5, 0), 15, {==}, {==}, {==}), er15_5)
  # Step 7: jmp +5 (2B: 86 -> 93)
  +rip7 = Word.add(64n, XE.Regs.rip(rs6), XW.U64.from_nat(7n))
  +rs7 = XE.Regs.set_rip(rs6, rip7)
  +hs7 = step.jmp_rel8_5(e, rs6, xb_new, bits, cs_new,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs6), Word.add(64n, base, XW.U64.from_nat(86n)), erip6) :
      Mc.CodeSpan([Sd.Byte.from_u32(235), Sd.Byte.from_u32(5)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h6))
  +erip7: {XE.Regs.rip(rs7) == Word.add(64n, base, XW.U64.from_nat(93n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs7), rip7, Word.add(64n, base, XW.U64.from_nat(93n)),
      Mc.regs.rip.set_rip(rs6, rip7),
      Equal.trans(Word(64n), rip7, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(86n)), XW.U64.from_nat(7n)), Word.add(64n, base, XW.U64.from_nat(93n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(7n)), XE.Regs.rip(rs6), Word.add(64n, base, XW.U64.from_nat(86n)), erip6),
        Mc.add.rip.assoc(base, 86n, 7n)))
  +erbx7: {XE.Regs.get(rs7, 3) == H.W64(0, p) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 3), XE.Regs.get(rs6, 3), H.W64(0, p), St.regs.get.set_rip(rs6, 3, rip7), erbx6)
  +ersp7: {XE.Regs.get(rs7, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 4), XE.Regs.get(rs6, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), St.regs.get.set_rip(rs6, 4, rip7), ersp6)
  +erbp7: {XE.Regs.get(rs7, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 5), XE.Regs.get(rs6, 5), rbp, St.regs.get.set_rip(rs6, 5, rip7), erbp6)
  +er12_7: {XE.Regs.get(rs7, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 12), XE.Regs.get(rs6, 12), St.Heap.va(), St.regs.get.set_rip(rs6, 12, rip7), er12_6)
  +er13_7: {XE.Regs.get(rs7, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 13), XE.Regs.get(rs6, 13), St.Flat.va(), St.regs.get.set_rip(rs6, 13, rip7), er13_6)
  +er14_7: {XE.Regs.get(rs7, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 14), XE.Regs.get(rs6, 14), St.FnTab.va(), St.regs.get.set_rip(rs6, 14, rip7), er14_6)
  +er15_7: {XE.Regs.get(rs7, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 15), XE.Regs.get(rs6, 15), St.Data.va(), St.regs.get.set_rip(rs6, 15, rip7), er15_6)
  # Combine 1..7 then epilogue (10 steps)
  +hs12 = XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2)
  +hs13 = XSt.steps.trans(2n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), Mc.StateOf(e, rs3, xb, bits), hs12, hs3)
  +hs14 = XSt.steps.trans(3n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs3, xb, bits), Mc.StateOf(e, rs4, xb, bits), hs13, hs4)
  +hs15 = XSt.steps.trans(4n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs4, xb, bits), Mc.StateOf(e, rs5, xb_new, bits), hs14, hs5)
  +hs16 = XSt.steps.trans(5n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs5, xb_new, bits), Mc.StateOf(e, rs6, xb_new, bits), hs15, hs6)
  +hs17 = XSt.steps.trans(6n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs6, xb_new, bits), Mc.StateOf(e, rs7, xb_new, bits), hs16, hs7)
  +hc_e7: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs7)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs7), Word.add(64n, base, XW.U64.from_nat(93n)), erip7) :
      Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_e)
  use_grow_epi(e, rs7, xb_new, bits, rsp0, rbp, rs0, H.W64(0, p),
    step.grow_epilogue(e, rs7, xb_new, bits, rsp0, rbp, rs0, H.W64(0, p), ersp7, erbx7, erbp7, er12_7, er13_7, er14_7, er15_7, hhi, hle, hsav_new, cs_new, hc_e7),
    GrowOkBlockOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d),
    +rs8 => hs8 => erip8 => hp8 => erbx8 => hsl8 =>
      (rs8, (XSt.steps.trans(7n, 10n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs7, xb_new, bits), Mc.StateOf(e, rs8, xb_new, bits), hs17, hs8),
        (erip8, (hp8, (erbx8, hsl8))))))

def step.grow.ok_block(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  +hnc: {H.carry(p, d) == False{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +erip: {XE.Regs.rip(rs) == Word.add(64n, base, XW.U64.from_nat(67n)) : Word(64n)},
  +erax: {XE.Regs.get(rs, 0) == Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()) : Word(64n)},
  +erbx: {XE.Regs.get(rs, 3) == H.W64(0, d) : Word(64n)},
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)},
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc_ok: Mc.CodeSpan(Grow.b_ok(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(67n))),
  +hc_e: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(93n)))) ->
  GrowOkBlockOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d):
  step.grow.ok_block.go(is_flat, e, rs, xb, bits, base, rsp0, rbp, rs0, p, d, hnc, hbss, erip, erax, erbx, ersp, erbp, er12, er13, er14, er15, hp_mem, hal, hhi, hle, hsav, cs, split.b_ok(is_flat, e, base, hc_ok), hc_e)

# Helper: Env.with_grow & Env.with_grows preserve bss/lo/hi/m0
def env_with_grow.code_span(+bs: Bs(), +e: Mc.Env, +is_flat: Bool, +p_new: Word(64n), +gs2: List<&2, Bool>, +va: Word(64n),
  hc: Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), va)) ->
  Mc.CodeSpan(bs, Mc.Env.bss(Env.with_grow(e, is_flat, p_new, gs2)), Mc.Env.lo(Env.with_grow(e, is_flat, p_new, gs2)),
    Mc.Env.hi(Env.with_grow(e, is_flat, p_new, gs2)), Mc.Env.m0(Env.with_grow(e, is_flat, p_new, gs2)), va):
  match e is_flat hc:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} h0: h0
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} h1: h1

def env_with_grow.bss(+e: Mc.Env, +is_flat: Bool, +p_new: Word(64n), +gs2: List<&2, Bool>) ->
  {Mc.Env.bss(Env.with_grow(e, is_flat, p_new, gs2)) == Mc.Env.bss(e) : U32}:
  match e is_flat:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{}: {==}
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{}: {==}

def env_with_grow.m0(+e: Mc.Env, +is_flat: Bool, +p_new: Word(64n), +gs2: List<&2, Bool>) ->
  {Mc.Env.m0(Env.with_grow(e, is_flat, p_new, gs2)) == Mc.Env.m0(e) : XM.Bytes}:
  match e is_flat:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{}: {==}
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{}: {==}

def env_with_grows.code_span(+bs: Bs(), +e: Mc.Env, +gs2: List<&2, Bool>, +va: Word(64n),
  hc: Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), va)) ->
  Mc.CodeSpan(bs, Mc.Env.bss(Env.with_grows(e, gs2)), Mc.Env.lo(Env.with_grows(e, gs2)),
    Mc.Env.hi(Env.with_grows(e, gs2)), Mc.Env.m0(Env.with_grows(e, gs2)), va):
  match e hc:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} h0: h0

def env_with_grows.m0(+e: Mc.Env, +gs2: List<&2, Bool>) ->
  {Mc.Env.m0(Env.with_grows(e, gs2)) == Mc.Env.m0(e) : XM.Bytes}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_with_grows.same(e: Mc.Env) -> {Env.with_grows(e, Env.grows(e)) == e : Mc.Env}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

# Helper: BelowEq preserves Data load64
def below_trace.load64_data(+x0: XM.Bytes, +off: U32, +b: Word(64n), +hal: St.Aligned8(H.W64(256, off)),
  t: Op.BelowTrace<x0, b>) ->
  {St.Bytes.load64(Op.BelowTrace.m(x0, b, t), H.W64(256, off)) == St.Bytes.load64(x0, H.W64(256, off)) : Word(64n)}:
  match t:
    case Op.BelowTrace.refl{}: {==}
    case Op.BelowTrace.store{+addr, +w, ha, hr, _, +prev}:
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(Op.BelowTrace.m(x0, b, prev), addr, w), H.W64(256, off)),
        St.Bytes.load64(Op.BelowTrace.m(x0, b, prev), H.W64(256, off)),
        St.Bytes.load64(x0, H.W64(256, off)),
        Iv.load64.store64.hi_ne(Op.BelowTrace.m(x0, b, prev), addr, H.W64(256, off), w, ha, hal,
          (%Equal.sym(U32, St.Hi(H.W64(256, off)), 256, H.hi.of(256, off)) : {U32.is_eq(St.Hi(addr), _) == False{} : Bool};
           Op.stack_hi.ne_lt28672(addr, 256, hr, {==}))),
        below_trace.load64_data(x0, off, b, hal, prev))

def below.load64_data(+x0: XM.Bytes, +x1: XM.Bytes, +off: U32, +b: Word(64n),
  +hal: St.Aligned8(H.W64(256, off)), hb: Op.BelowEq(x0, x1, b)) ->
  {St.Bytes.load64(x1, H.W64(256, off)) == St.Bytes.load64(x0, H.W64(256, off)) : Word(64n)}:
  (+t, e) = hb
  %e : {St.Bytes.load64(_, H.W64(256, off)) == St.Bytes.load64(x0, H.W64(256, off)) : Word(64n)}
  below_trace.load64_data(x0, off, b, hal, t)

def grow_off_al8(is_flat: Bool) -> St.Aligned8(H.W64(256, Bool.pick(U32, is_flat, 72, 64))):
  match is_flat:
    case False{}: ({==}, ({==}, {==}))
    case True{}: ({==}, ({==}, {==}))

def grow_src_ne7(is_flat: Bool) -> {U32.is_eq(7, Bool.pick(U32, is_flat, 13, 12)) == False{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def grow_ae_va_err(is_flat: Bool) ->
  {XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()), Err.thresh(),
    Word.sub(64n, Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()), Err.thresh()))) == False{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def grow_rdi_va(is_flat: Bool, +rs: XE.Regs,
  er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)}) ->
  {XE.Regs.get(rs, Bool.pick(U32, is_flat, 13, 12)) == Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()) : Word(64n)}:
  match is_flat:
    case False{}: er12
    case True{}: er13

# Helpers: shl_rsi_16 / shl_rdx_16 / fail_block / ok_block continuations
def use_shl_rsi_16(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  p: Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl), 6,
        XMm.Shl16(XE.Regs.get(rs, 6))), xb, bits2))>>,
  A: Type,
  f: @+fl: XW.Flags -> @+bits2: List<&2, Bool> ->
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl), 6,
        XMm.Shl16(XE.Regs.get(rs, 6))), xb, bits2)) -> A) -> A:
  (+fl, (+bits2, hs)) = p
  f(fl, bits2, hs)

def use_shl_rdx_16(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  p: Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl), 2,
        XMm.Shl16(XE.Regs.get(rs, 2))), xb, bits2))>>,
  A: Type,
  f: @+fl: XW.Flags -> @+bits2: List<&2, Bool> ->
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl), 2,
        XMm.Shl16(XE.Regs.get(rs, 2))), xb, bits2)) -> A) -> A:
  (+fl, (+bits2, hs)) = p
  f(fl, bits2, hs)

def use_grow_fail(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs,
  p: GrowFailOk(e, rs, xb, bits, rsp0, rbp, rs0), A: Type,
  f: @+rs2: XE.Regs ->
    XSt.Steps(11n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)) ->
    {XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp0, rbp) ->
    {XE.Regs.get(rs2, 3) == H.W64(0, 4294967295) : Word(64n)} ->
    Op.SlotRegsEx(rs0, rs2, 3) -> A) -> A:
  (+rs2, (hs, (erip, (hp, (erbx, hsl))))) = p
  f(rs2, hs, erip, hp, erbx, hsl)

def use_grow_ok_block(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  q: GrowOkBlockOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d), A: Type,
  f: @+rs2: XE.Regs ->
    XSt.Steps(17n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), bits)) ->
    {XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp0, rbp) ->
    {XE.Regs.get(rs2, 3) == H.W64(0, p) : Word(64n)} ->
    Op.SlotRegsEx(rs0, rs2, 3) -> A) -> A:
  (+rs2, (hs, (erip, (hp, (erbx, hsl))))) = q
  f(rs2, hs, erip, hp, erbx, hsl)

# Grow outcome helpers (matching Wasm.grow32 bit-for-bit)
def Grow.in_lim(+e: Mc.Env, +p: U32, +d: U32) -> Bool:
  +n = U32.add(p, d)
  Bool.and(U32.is_ge(n, p), U32.is_le(n, Ex.Wasm.limit32(Env.pages(e), None{})))

def Grow.granted(+e: Mc.Env, +p: U32, +d: U32) -> Bool:
  Bool.and(Grow.in_lim(e, p, d), Ex.Wasm.grants(Env.grows(e)))

def Grow.grows_next(+e: Mc.Env, +p: U32, +d: U32) -> List<&2, Bool>:
  Bool.pick(List<&2, Bool>, Grow.in_lim(e, p, d), List.drop(&2, Bool, Env.grows(e), 1n), Env.grows(e))

def Grow.env_next(+is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32) -> Mc.Env:
  +g2 = Grow.grows_next(e, p, d)
  Bool.pick(Mc.Env, Grow.granted(e, p, d),
    Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), g2),
    Env.with_grows(e, g2))

def Grow.bytes_next(+is_flat: Bool, +e: Mc.Env, +xb_p: XM.Bytes, +p: U32, +d: U32) -> XM.Bytes:
  Bool.pick(XM.Bytes, Grow.granted(e, p, d),
    St.Bytes.store64(xb_p, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))),
    xb_p)

def Grow.res_u32(+e: Mc.Env, +p: U32, +d: U32) -> U32:
  Bool.pick(U32, Grow.granted(e, p, d), p, 4294967295)

# Block 3: .Lsys (base+32 -> 20 or 26 steps -> syscall mremap + branch to .Lok / .Lfail)
def GrowSysOk(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32) -> Data:
  +e2 = Grow.env_next(is_flat, e, p, d)
  +xb2 = Grow.bytes_next(is_flat, e, xb, p, d)
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2({Nat.is_le(k, 26n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e2, rs2, xb2, bits2)),
    K.P2({XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp0, rbp),
    K.P2({XE.Regs.get(rs2, 3) == H.W64(0, Grow.res_u32(e, p, d)) : Word(64n)},
         Op.SlotRegsEx(rs0, rs2, 3))))))>>>

def GrowSysSpan(+is_flat: Bool, +e: Mc.Env, +base: Word(64n)) -> Data:
  +src_r = Bool.pick(U32, is_flat, 13, 12)
  K.P2(Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(6, 7, o), Xe.pure.mov64(6, 7)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(32n))),
  K.P2(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(230), Sd.Byte.from_u32(16)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(35n))),
  K.P2(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(226), Sd.Byte.from_u32(16)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(39n))),
  K.P2(Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(7, src_r, o), Xe.pure.mov64(7, src_r)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(43n))),
  K.P2(Mc.CodeSpan(Xe.pure.bs(o => Ob.X.imm32(10, 1, o), Xe.pure.imm32(10, 1)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(46n))),
  K.P2(Mc.CodeSpan(Xe.pure.bs(o => Ob.X.imm32(0, 25, o), Xe.pure.imm32(0, 25)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(52n))),
  K.P2(Mc.CodeSpan([Sd.Byte.from_u32(15), Sd.Byte.from_u32(5)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(57n))),
  K.P2(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(61), Sd.Byte.from_u32(1), Sd.Byte.from_u32(240), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(59n))),
       Mc.CodeSpan([Sd.Byte.from_u32(115), Sd.Byte.from_u32(21)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(65n)))))))))))

def split.b_sys(is_flat: Bool, +e: Mc.Env, +base: Word(64n),
  +hc: Mc.CodeSpan(Grow.b_sys(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(32n)))) ->
  GrowSysSpan(is_flat, e, base):
  match is_flat hc:
    case False{} hc0:
      +c0 = Xe.pure.bs(o => Ob.X.mov64(6, 7, o), Xe.pure.mov64(6, 7))
      +c1: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(230), Sd.Byte.from_u32(16)]
      +c2: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(226), Sd.Byte.from_u32(16)]
      +c3 = Xe.pure.bs(o => Ob.X.mov64(7, 12, o), Xe.pure.mov64(7, 12))
      +c4 = Xe.pure.bs(o => Ob.X.imm32(10, 1, o), Xe.pure.imm32(10, 1))
      +c5 = Xe.pure.bs(o => Ob.X.imm32(0, 25, o), Xe.pure.imm32(0, 25))
      +c6: Bs() = [Sd.Byte.from_u32(15), Sd.Byte.from_u32(5)]
      +c7: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(61), Sd.Byte.from_u32(1), Sd.Byte.from_u32(240), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255)]
      +c8: Bs() = [Sd.Byte.from_u32(115), Sd.Byte.from_u32(21)]
      +r0 = Word.add(64n, base, XW.U64.from_nat(32n))
      +r1 = Word.add(64n, base, XW.U64.from_nat(35n))
      +r2 = Word.add(64n, base, XW.U64.from_nat(39n))
      +r3 = Word.add(64n, base, XW.U64.from_nat(43n))
      +r4 = Word.add(64n, base, XW.U64.from_nat(46n))
      +r5 = Word.add(64n, base, XW.U64.from_nat(52n))
      +r6 = Word.add(64n, base, XW.U64.from_nat(57n))
      +r7 = Word.add(64n, base, XW.U64.from_nat(59n))
      +t7 = K.app(Word(8n), c7, c8)
      +t6 = K.app(Word(8n), c6, t7)
      +t5 = K.app(Word(8n), c5, t6)
      +t4 = K.app(Word(8n), c4, t5)
      +t3 = K.app(Word(8n), c3, t4)
      +t2 = K.app(Word(8n), c2, t3)
      +t1 = K.app(Word(8n), c1, t2)
      +p0 = Mc.code_span.split_k(c0, t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0, hc0)
      +h0 = K.p2.fst(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(3n))), p0)
      +hr1 = span.shift_add(t1, e, base, 32n, 3n, K.p2.snd(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(3n))), p0))
      +p1 = Mc.code_span.split_k(c1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1, hr1)
      +h1 = K.p2.fst(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1)
      +hr2 = span.shift_add(t2, e, base, 35n, 4n, K.p2.snd(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1))
      +p2 = Mc.code_span.split_k(c2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2, hr2)
      +h2 = K.p2.fst(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(4n))), p2)
      +hr3 = span.shift_add(t3, e, base, 39n, 4n, K.p2.snd(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(4n))), p2))
      +p3 = Mc.code_span.split_k(c3, t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3, hr3)
      +h3 = K.p2.fst(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(3n))), p3)
      +hr4 = span.shift_add(t4, e, base, 43n, 3n, K.p2.snd(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(3n))), p3))
      +p4 = Mc.code_span.split_k(c4, t5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4, hr4)
      +h4 = K.p2.fst(Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4), Mc.CodeSpan(t5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(6n))), p4)
      +hr5 = span.shift_add(t5, e, base, 46n, 6n, K.p2.snd(Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4), Mc.CodeSpan(t5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(6n))), p4))
      +p5 = Mc.code_span.split_k(c5, t6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5, hr5)
      +h5 = K.p2.fst(Mc.CodeSpan(c5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5), Mc.CodeSpan(t6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r5, XW.U64.from_nat(5n))), p5)
      +hr6 = span.shift_add(t6, e, base, 52n, 5n, K.p2.snd(Mc.CodeSpan(c5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5), Mc.CodeSpan(t6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r5, XW.U64.from_nat(5n))), p5))
      +p6 = Mc.code_span.split_k(c6, t7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r6, hr6)
      +h6 = K.p2.fst(Mc.CodeSpan(c6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r6), Mc.CodeSpan(t7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r6, XW.U64.from_nat(2n))), p6)
      +hr7 = span.shift_add(t7, e, base, 57n, 2n, K.p2.snd(Mc.CodeSpan(c6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r6), Mc.CodeSpan(t7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r6, XW.U64.from_nat(2n))), p6))
      +p7 = Mc.code_span.split_k(c7, c8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r7, hr7)
      +h7 = K.p2.fst(Mc.CodeSpan(c7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r7), Mc.CodeSpan(c8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r7, XW.U64.from_nat(6n))), p7)
      +h8 = span.shift_add(c8, e, base, 59n, 6n, K.p2.snd(Mc.CodeSpan(c7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r7), Mc.CodeSpan(c8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r7, XW.U64.from_nat(6n))), p7))
      (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, h8))))))))
    case True{} hc1:
      +c0 = Xe.pure.bs(o => Ob.X.mov64(6, 7, o), Xe.pure.mov64(6, 7))
      +c1: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(230), Sd.Byte.from_u32(16)]
      +c2: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(226), Sd.Byte.from_u32(16)]
      +c3 = Xe.pure.bs(o => Ob.X.mov64(7, 13, o), Xe.pure.mov64(7, 13))
      +c4 = Xe.pure.bs(o => Ob.X.imm32(10, 1, o), Xe.pure.imm32(10, 1))
      +c5 = Xe.pure.bs(o => Ob.X.imm32(0, 25, o), Xe.pure.imm32(0, 25))
      +c6: Bs() = [Sd.Byte.from_u32(15), Sd.Byte.from_u32(5)]
      +c7: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(61), Sd.Byte.from_u32(1), Sd.Byte.from_u32(240), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255)]
      +c8: Bs() = [Sd.Byte.from_u32(115), Sd.Byte.from_u32(21)]
      +r0 = Word.add(64n, base, XW.U64.from_nat(32n))
      +r1 = Word.add(64n, base, XW.U64.from_nat(35n))
      +r2 = Word.add(64n, base, XW.U64.from_nat(39n))
      +r3 = Word.add(64n, base, XW.U64.from_nat(43n))
      +r4 = Word.add(64n, base, XW.U64.from_nat(46n))
      +r5 = Word.add(64n, base, XW.U64.from_nat(52n))
      +r6 = Word.add(64n, base, XW.U64.from_nat(57n))
      +r7 = Word.add(64n, base, XW.U64.from_nat(59n))
      +t7 = K.app(Word(8n), c7, c8)
      +t6 = K.app(Word(8n), c6, t7)
      +t5 = K.app(Word(8n), c5, t6)
      +t4 = K.app(Word(8n), c4, t5)
      +t3 = K.app(Word(8n), c3, t4)
      +t2 = K.app(Word(8n), c2, t3)
      +t1 = K.app(Word(8n), c1, t2)
      +p0 = Mc.code_span.split_k(c0, t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0, hc1)
      +h0 = K.p2.fst(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(3n))), p0)
      +hr1 = span.shift_add(t1, e, base, 32n, 3n, K.p2.snd(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(3n))), p0))
      +p1 = Mc.code_span.split_k(c1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1, hr1)
      +h1 = K.p2.fst(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1)
      +hr2 = span.shift_add(t2, e, base, 35n, 4n, K.p2.snd(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1))
      +p2 = Mc.code_span.split_k(c2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2, hr2)
      +h2 = K.p2.fst(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(4n))), p2)
      +hr3 = span.shift_add(t3, e, base, 39n, 4n, K.p2.snd(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(4n))), p2))
      +p3 = Mc.code_span.split_k(c3, t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3, hr3)
      +h3 = K.p2.fst(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(3n))), p3)
      +hr4 = span.shift_add(t4, e, base, 43n, 3n, K.p2.snd(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(3n))), p3))
      +p4 = Mc.code_span.split_k(c4, t5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4, hr4)
      +h4 = K.p2.fst(Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4), Mc.CodeSpan(t5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(6n))), p4)
      +hr5 = span.shift_add(t5, e, base, 46n, 6n, K.p2.snd(Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r4), Mc.CodeSpan(t5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r4, XW.U64.from_nat(6n))), p4))
      +p5 = Mc.code_span.split_k(c5, t6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5, hr5)
      +h5 = K.p2.fst(Mc.CodeSpan(c5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5), Mc.CodeSpan(t6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r5, XW.U64.from_nat(5n))), p5)
      +hr6 = span.shift_add(t6, e, base, 52n, 5n, K.p2.snd(Mc.CodeSpan(c5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r5), Mc.CodeSpan(t6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r5, XW.U64.from_nat(5n))), p5))
      +p6 = Mc.code_span.split_k(c6, t7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r6, hr6)
      +h6 = K.p2.fst(Mc.CodeSpan(c6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r6), Mc.CodeSpan(t7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r6, XW.U64.from_nat(2n))), p6)
      +hr7 = span.shift_add(t7, e, base, 57n, 2n, K.p2.snd(Mc.CodeSpan(c6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r6), Mc.CodeSpan(t7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r6, XW.U64.from_nat(2n))), p6))
      +p7 = Mc.code_span.split_k(c7, c8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r7, hr7)
      +h7 = K.p2.fst(Mc.CodeSpan(c7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r7), Mc.CodeSpan(c8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r7, XW.U64.from_nat(6n))), p7)
      +h8 = span.shift_add(c8, e, base, 59n, 6n, K.p2.snd(Mc.CodeSpan(c7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r7), Mc.CodeSpan(c8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r7, XW.U64.from_nat(6n))), p7))
      (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, h8))))))))

def step.grow.sys_branch(ok: Bool, +is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +rs7_pre: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +bits2: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  +hnc: {H.carry(p, d) == False{} : Bool},
  +hge_np: {U32.is_ge(U32.add(p, d), p) == True{} : Bool},
  +eok: {Bool.and(U32.is_le(U32.add(p, d), Ex.Wasm.limit32(Env.pages(e), None{})), Ex.Wasm.grants(Env.grows(e))) == ok : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +erip7: {XE.Regs.rip(rs7_pre) == Word.add(64n, base, XW.U64.from_nat(59n)) : Word(64n)},
  +erbx7: {XE.Regs.get(rs7_pre, 3) == H.W64(0, d) : Word(64n)},
  +ersp7: {XE.Regs.get(rs7_pre, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)},
  +erbp7: {XE.Regs.get(rs7_pre, 5) == rbp : Word(64n)},
  +er12_7: {XE.Regs.get(rs7_pre, 12) == St.Heap.va() : Word(64n)},
  +er13_7: {XE.Regs.get(rs7_pre, 13) == St.Flat.va() : Word(64n)},
  +er14_7: {XE.Regs.get(rs7_pre, 14) == St.FnTab.va() : Word(64n)},
  +er15_7: {XE.Regs.get(rs7_pre, 15) == St.Data.va() : Word(64n)},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hs17: XSt.Steps(7n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(
      Bool.pick(Mc.Env, Bool.and(U32.is_le(U32.add(p, d), Ex.Wasm.limit32(Env.pages(e), None{})), Ex.Wasm.grants(Env.grows(e))),
        Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), List.drop(&2, Bool, Env.grows(e), 1n)),
        Env.with_grows(e, Bool.pick(List<&2, Bool>, U32.is_le(U32.add(p, d), Ex.Wasm.limit32(Env.pages(e), None{})), List.drop(&2, Bool, Env.grows(e), 1n), Env.grows(e)))),
      XE.Sys.clobber(rs7_pre,
        Bool.pick(Word(64n), Bool.and(U32.is_le(U32.add(p, d), Ex.Wasm.limit32(Env.pages(e), None{})), Ex.Wasm.grants(Env.grows(e))),
          Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()), XE.Err.enomem())),
      xb, bits2)),
  +h7: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(61), Sd.Byte.from_u32(1), Sd.Byte.from_u32(240), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(59n))),
  +h8: Mc.CodeSpan([Sd.Byte.from_u32(115), Sd.Byte.from_u32(21)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(65n))),
  +hc_ok: Mc.CodeSpan(Grow.b_ok(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(67n))),
  +hc_f: Mc.CodeSpan(Grow.b_fail(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(88n))),
  +hc_e: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(93n)))) ->
  GrowSysOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d):
  match ok eok:
    case True{} eok_t:
      +n = U32.add(p, d)
      +lim = Ex.Wasm.limit32(Env.pages(e), None{})
      +gs = Env.grows(e)
      +e_in: {Grow.in_lim(e, p, d) == U32.is_le(n, lim) : Bool} =
        (%Equal.sym(Bool, U32.is_ge(n, p), True{}, hge_np) : {Bool.and(_, U32.is_le(n, lim)) == U32.is_le(n, lim) : Bool}; {==})
      +egr_t: {Grow.granted(e, p, d) == True{} : Bool} =
        (%Equal.sym(Bool, Grow.in_lim(e, p, d), U32.is_le(n, lim), e_in) : {Bool.and(_, Ex.Wasm.grants(gs)) == True{} : Bool}; eok_t)
      +va = Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va())
      +e_le_t: {U32.is_le(n, lim) == True{} : Bool} = and.l(U32.is_le(n, lim), Ex.Wasm.grants(gs), eok_t)
      +e_g2: {Grow.grows_next(e, p, d) == List.drop(&2, Bool, gs, 1n) : List<&2, Bool>} =
        (%Equal.sym(Bool, Grow.in_lim(e, p, d), U32.is_le(n, lim), e_in) : {Bool.pick(List<&2, Bool>, _, List.drop(&2, Bool, gs, 1n), gs) == List.drop(&2, Bool, gs, 1n) : List<&2, Bool>};
         %Equal.sym(Bool, U32.is_le(n, lim), True{}, e_le_t) : {Bool.pick(List<&2, Bool>, _, List.drop(&2, Bool, gs, 1n), gs) == List.drop(&2, Bool, gs, 1n) : List<&2, Bool>}; {==})
      +e_sys = Env.with_grow(e, is_flat, H.W64(0, n), List.drop(&2, Bool, gs, 1n))
      +rs7 = XE.Sys.clobber(rs7_pre, va)
      +hs17_t: XSt.Steps(7n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e_sys, rs7, xb, bits2)) =
        (%eok_t : XSt.Steps(7n, Mc.StateOf(e, rs, xb, bits),
          Mc.StateOf(Bool.pick(Mc.Env, _, e_sys, Env.with_grows(e, Bool.pick(List<&2, Bool>, U32.is_le(n, lim), List.drop(&2, Bool, gs, 1n), gs))),
            XE.Sys.clobber(rs7_pre, Bool.pick(Word(64n), _, va, XE.Err.enomem())), xb, bits2)); hs17)
      +cs_sys: St.CodeSame(xb, Mc.Env.m0(e_sys)) =
        (%Equal.sym(XM.Bytes, Mc.Env.m0(e_sys), Mc.Env.m0(e), env_with_grow.m0(e, is_flat, H.W64(0, n), List.drop(&2, Bool, gs, 1n))) : St.CodeSame(xb, _); cs)
      +hbss_sys: {U32.is_ge(Mc.Env.bss(e_sys), 1048576) == True{} : Bool} =
        (%Equal.sym(U32, Mc.Env.bss(e_sys), Mc.Env.bss(e), env_with_grow.bss(e, is_flat, H.W64(0, n), List.drop(&2, Bool, gs, 1n))) : {U32.is_ge(_, 1048576) == True{} : Bool}; hbss)
      +erip7_c: {XE.Regs.rip(rs7) == Word.add(64n, base, XW.U64.from_nat(59n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs7), XE.Regs.rip(rs7_pre), Word.add(64n, base, XW.U64.from_nat(59n)), sys_clobber.rip(rs7_pre, va), erip7)
      +erax7_c: {XE.Regs.get(rs7, 0) == va : Word(64n)} = sys_clobber.get.rax(rs7_pre, va)
      +erbx7_c: {XE.Regs.get(rs7, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 3), XE.Regs.get(rs7_pre, 3), H.W64(0, d), sys_clobber.get.ne(rs7_pre, va, 3, {==}, {==}, {==}, {==}), erbx7)
      +ersp7_c: {XE.Regs.get(rs7, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 4), XE.Regs.get(rs7_pre, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), sys_clobber.get.ne(rs7_pre, va, 4, {==}, {==}, {==}, {==}), ersp7)
      +erbp7_c: {XE.Regs.get(rs7, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 5), XE.Regs.get(rs7_pre, 5), rbp, sys_clobber.get.ne(rs7_pre, va, 5, {==}, {==}, {==}, {==}), erbp7)
      +er12_7c: {XE.Regs.get(rs7, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 12), XE.Regs.get(rs7_pre, 12), St.Heap.va(), sys_clobber.get.ne(rs7_pre, va, 12, {==}, {==}, {==}, {==}), er12_7)
      +er13_7c: {XE.Regs.get(rs7, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 13), XE.Regs.get(rs7_pre, 13), St.Flat.va(), sys_clobber.get.ne(rs7_pre, va, 13, {==}, {==}, {==}, {==}), er13_7)
      +er14_7c: {XE.Regs.get(rs7, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 14), XE.Regs.get(rs7_pre, 14), St.FnTab.va(), sys_clobber.get.ne(rs7_pre, va, 14, {==}, {==}, {==}, {==}), er14_7)
      +er15_7c: {XE.Regs.get(rs7, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 15), XE.Regs.get(rs7_pre, 15), St.Data.va(), sys_clobber.get.ne(rs7_pre, va, 15, {==}, {==}, {==}, {==}), er15_7)
      # Step 8: cmp rax, Err.thresh() (6B: 59 -> 65)
      +rip8 = Word.add(64n, XE.Regs.rip(rs7), XW.U64.from_nat(6n))
      +fl8 = XW.Flags.sub(64n, XE.Regs.get(rs7, 0), Err.thresh(), Word.sub(64n, XE.Regs.get(rs7, 0), Err.thresh()))
      +rs8 = XE.Regs.set_flags(XE.Regs.set_rip(rs7, rip8), fl8)
      +hs8 = step.cmp_rax_err(e_sys, rs7, xb, bits2, cs_sys,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs7), Word.add(64n, base, XW.U64.from_nat(59n)), erip7_c) :
          Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(61), Sd.Byte.from_u32(1), Sd.Byte.from_u32(240), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255)], Mc.Env.bss(e_sys), Mc.Env.lo(e_sys), Mc.Env.hi(e_sys), Mc.Env.m0(e_sys), _);
         env_with_grow.code_span([Sd.Byte.from_u32(72), Sd.Byte.from_u32(61), Sd.Byte.from_u32(1), Sd.Byte.from_u32(240), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255)], e, is_flat, H.W64(0, n), List.drop(&2, Bool, gs, 1n), Word.add(64n, base, XW.U64.from_nat(59n)), h7)))
      +erip8: {XE.Regs.rip(rs8) == Word.add(64n, base, XW.U64.from_nat(65n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs8), rip8, Word.add(64n, base, XW.U64.from_nat(65n)),
          Equal.trans(Word(64n), XE.Regs.rip(rs8), XE.Regs.rip(XE.Regs.set_rip(rs7, rip8)), rip8, St.regs.rip.set_flags(XE.Regs.set_rip(rs7, rip8), fl8), Mc.regs.rip.set_rip(rs7, rip8)),
          Equal.trans(Word(64n), rip8, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(59n)), XW.U64.from_nat(6n)), Word.add(64n, base, XW.U64.from_nat(65n)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(6n)), XE.Regs.rip(rs7), Word.add(64n, base, XW.U64.from_nat(59n)), erip7_c),
            Mc.add.rip.assoc(base, 59n, 6n)))
      +eae8: {XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs8)) == False{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs8)), XW.Cond.holds(XW.Cond.ae{}, fl8), False{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.ae{}, z), XE.Regs.flags(rs8), fl8, Op.regs.flags.set_flags(XE.Regs.set_rip(rs7, rip8), fl8)),
          (%Equal.sym(Word(64n), XE.Regs.get(rs7, 0), va, erax7_c) :
            {XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, _, Err.thresh(), Word.sub(64n, _, Err.thresh()))) == False{} : Bool};
           grow_ae_va_err(is_flat)))
      # Step 9: jae +21 NOT taken (2B: 65 -> 67)
      +rip9 = Word.add(64n, XE.Regs.rip(rs8), XW.U64.from_nat(2n))
      +rs9 = XE.Regs.set_rip(rs8, rip9)
      +hs9 = step.jae_rel8_21.if(False{}, e_sys, rs8, xb, bits2, eae8, cs_sys,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs8), Word.add(64n, base, XW.U64.from_nat(65n)), erip8) :
          Mc.CodeSpan([Sd.Byte.from_u32(115), Sd.Byte.from_u32(21)], Mc.Env.bss(e_sys), Mc.Env.lo(e_sys), Mc.Env.hi(e_sys), Mc.Env.m0(e_sys), _);
         env_with_grow.code_span([Sd.Byte.from_u32(115), Sd.Byte.from_u32(21)], e, is_flat, H.W64(0, n), List.drop(&2, Bool, gs, 1n), Word.add(64n, base, XW.U64.from_nat(65n)), h8)))
      +erip9: {XE.Regs.rip(rs9) == Word.add(64n, base, XW.U64.from_nat(67n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs9), rip9, Word.add(64n, base, XW.U64.from_nat(67n)),
          Mc.regs.rip.set_rip(rs8, rip9),
          Equal.trans(Word(64n), rip9, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(65n)), XW.U64.from_nat(2n)), Word.add(64n, base, XW.U64.from_nat(67n)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs8), Word.add(64n, base, XW.U64.from_nat(65n)), erip8),
            Mc.add.rip.assoc(base, 65n, 2n)))
      +erax9: {XE.Regs.get(rs9, 0) == va : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 0), XE.Regs.get(rs8, 0), va, St.regs.get.set_rip(rs8, 0, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 0), XE.Regs.get(rs7, 0), va,
            Equal.trans(Word(64n), XE.Regs.get(rs8, 0), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 0), XE.Regs.get(rs7, 0), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 0, fl8), St.regs.get.set_rip(rs7, 0, rip8)), erax7_c))
      +erbx9: {XE.Regs.get(rs9, 3) == H.W64(0, d) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 3), XE.Regs.get(rs8, 3), H.W64(0, d), St.regs.get.set_rip(rs8, 3, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 3), XE.Regs.get(rs7, 3), H.W64(0, d),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 3), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 3), XE.Regs.get(rs7, 3), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 3, fl8), St.regs.get.set_rip(rs7, 3, rip8)), erbx7_c))
      +ersp9: {XE.Regs.get(rs9, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 4), XE.Regs.get(rs8, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), St.regs.get.set_rip(rs8, 4, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 4), XE.Regs.get(rs7, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 4), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 4), XE.Regs.get(rs7, 4), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 4, fl8), St.regs.get.set_rip(rs7, 4, rip8)), ersp7_c))
      +erbp9: {XE.Regs.get(rs9, 5) == rbp : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 5), XE.Regs.get(rs8, 5), rbp, St.regs.get.set_rip(rs8, 5, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 5), XE.Regs.get(rs7, 5), rbp,
            Equal.trans(Word(64n), XE.Regs.get(rs8, 5), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 5), XE.Regs.get(rs7, 5), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 5, fl8), St.regs.get.set_rip(rs7, 5, rip8)), erbp7_c))
      +er12_9: {XE.Regs.get(rs9, 12) == St.Heap.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 12), XE.Regs.get(rs8, 12), St.Heap.va(), St.regs.get.set_rip(rs8, 12, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 12), XE.Regs.get(rs7, 12), St.Heap.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 12), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 12), XE.Regs.get(rs7, 12), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 12, fl8), St.regs.get.set_rip(rs7, 12, rip8)), er12_7c))
      +er13_9: {XE.Regs.get(rs9, 13) == St.Flat.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 13), XE.Regs.get(rs8, 13), St.Flat.va(), St.regs.get.set_rip(rs8, 13, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 13), XE.Regs.get(rs7, 13), St.Flat.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 13), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 13), XE.Regs.get(rs7, 13), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 13, fl8), St.regs.get.set_rip(rs7, 13, rip8)), er13_7c))
      +er14_9: {XE.Regs.get(rs9, 14) == St.FnTab.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 14), XE.Regs.get(rs8, 14), St.FnTab.va(), St.regs.get.set_rip(rs8, 14, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 14), XE.Regs.get(rs7, 14), St.FnTab.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 14), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 14), XE.Regs.get(rs7, 14), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 14, fl8), St.regs.get.set_rip(rs7, 14, rip8)), er14_7c))
      +er15_9: {XE.Regs.get(rs9, 15) == St.Data.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 15), XE.Regs.get(rs8, 15), St.Data.va(), St.regs.get.set_rip(rs8, 15, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 15), XE.Regs.get(rs7, 15), St.Data.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 15), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 15), XE.Regs.get(rs7, 15), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 15, fl8), St.regs.get.set_rip(rs7, 15, rip8)), er15_7c))
      +hs18 = XSt.steps.trans(7n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e_sys, rs7, xb, bits2), Mc.StateOf(e_sys, rs8, xb, bits2), hs17_t, hs8)
      +hs19 = XSt.steps.trans(8n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e_sys, rs8, xb, bits2), Mc.StateOf(e_sys, rs9, xb, bits2), hs18, hs9)
      +hc_ok_s = env_with_grow.code_span(Grow.b_ok(is_flat), e, is_flat, H.W64(0, n), List.drop(&2, Bool, gs, 1n), Word.add(64n, base, XW.U64.from_nat(67n)), hc_ok)
      +hc_e_s = env_with_grow.code_span(GrowEpi.bs(), e, is_flat, H.W64(0, n), List.drop(&2, Bool, gs, 1n), Word.add(64n, base, XW.U64.from_nat(93n)), hc_e)
      use_grow_ok_block(is_flat, e_sys, rs9, xb, bits2, rsp0, rbp, rs0, p, d,
        step.grow.ok_block(is_flat, e_sys, rs9, xb, bits2, base, rsp0, rbp, rs0, p, d, hnc, hbss_sys, erip9, erax9, erbx9, ersp9, erbp9, er12_9, er13_9, er14_9, er15_9, hp_mem, hal, hhi, hle, hsav, cs_sys, hc_ok_s, hc_e_s),
        GrowSysOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d),
        +rs_end => hs_ok => erip_end => hp_end => erbx_end => hsl_end =>
          +e_env: {Grow.env_next(is_flat, e, p, d) == e_sys : Mc.Env} =
            (%Equal.sym(Bool, Grow.granted(e, p, d), True{}, egr_t) : {Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, n), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d))) == e_sys : Mc.Env};
             %Equal.sym(List<&2, Bool>, Grow.grows_next(e, p, d), List.drop(&2, Bool, gs, 1n), e_g2) : {Env.with_grow(e, is_flat, H.W64(0, n), _) == e_sys : Mc.Env}; {==})
          +e_xb: {Grow.bytes_next(is_flat, e, xb, p, d) == St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, n)) : XM.Bytes} =
            (%Equal.sym(Bool, Grow.granted(e, p, d), True{}, egr_t) : {Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, n)), xb) == St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, n)) : XM.Bytes}; {==})
          +e_res: {Grow.res_u32(e, p, d) == p : U32} =
            (%Equal.sym(Bool, Grow.granted(e, p, d), True{}, egr_t) : {Bool.pick(U32, _, p, 4294967295) == p : U32}; {==})
          +hs_all = XSt.steps.trans(9n, 17n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e_sys, rs9, xb, bits2), Mc.StateOf(e_sys, rs_end, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, n)), bits2), hs19, hs_ok)
          (26n, (rs_end, (bits2, ({==},
            ((%Equal.sym(Mc.Env, Grow.env_next(is_flat, e, p, d), e_sys, e_env) : XSt.Steps(26n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(_, rs_end, Grow.bytes_next(is_flat, e, xb, p, d), bits2));
              %Equal.sym(XM.Bytes, Grow.bytes_next(is_flat, e, xb, p, d), St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, n)), e_xb) : XSt.Steps(26n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e_sys, rs_end, _, bits2)); hs_all),
            (erip_end, (hp_end,
            ((%Equal.sym(U32, Grow.res_u32(e, p, d), p, e_res) : {XE.Regs.get(rs_end, 3) == H.W64(0, _) : Word(64n)}; erbx_end),
             hsl_end)))))))))
    case False{} eok_f:
      +n = U32.add(p, d)
      +lim = Ex.Wasm.limit32(Env.pages(e), None{})
      +gs = Env.grows(e)
      +e_in: {Grow.in_lim(e, p, d) == U32.is_le(n, lim) : Bool} =
        (%Equal.sym(Bool, U32.is_ge(n, p), True{}, hge_np) : {Bool.and(_, U32.is_le(n, lim)) == U32.is_le(n, lim) : Bool}; {==})
      +egr_f: {Grow.granted(e, p, d) == False{} : Bool} =
        (%Equal.sym(Bool, Grow.in_lim(e, p, d), U32.is_le(n, lim), e_in) : {Bool.and(_, Ex.Wasm.grants(gs)) == False{} : Bool}; eok_f)
      +gs_sys = Bool.pick(List<&2, Bool>, U32.is_le(n, lim), List.drop(&2, Bool, gs, 1n), gs)
      +e_sys = Env.with_grows(e, gs_sys)
      +rs7 = XE.Sys.clobber(rs7_pre, XE.Err.enomem())
      +hs17_f: XSt.Steps(7n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e_sys, rs7, xb, bits2)) =
        (%eok_f : XSt.Steps(7n, Mc.StateOf(e, rs, xb, bits),
          Mc.StateOf(Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, n), List.drop(&2, Bool, gs, 1n)), e_sys),
            XE.Sys.clobber(rs7_pre, Bool.pick(Word(64n), _, Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()), XE.Err.enomem())), xb, bits2)); hs17)
      +cs_sys: St.CodeSame(xb, Mc.Env.m0(e_sys)) =
        (%Equal.sym(XM.Bytes, Mc.Env.m0(e_sys), Mc.Env.m0(e), env_with_grows.m0(e, gs_sys)) : St.CodeSame(xb, _); cs)
      +erip7_c: {XE.Regs.rip(rs7) == Word.add(64n, base, XW.U64.from_nat(59n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs7), XE.Regs.rip(rs7_pre), Word.add(64n, base, XW.U64.from_nat(59n)), sys_clobber.rip(rs7_pre, XE.Err.enomem()), erip7)
      +erax7_c: {XE.Regs.get(rs7, 0) == XE.Err.enomem() : Word(64n)} = sys_clobber.get.rax(rs7_pre, XE.Err.enomem())
      +ersp7_c: {XE.Regs.get(rs7, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 4), XE.Regs.get(rs7_pre, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), sys_clobber.get.ne(rs7_pre, XE.Err.enomem(), 4, {==}, {==}, {==}, {==}), ersp7)
      +erbp7_c: {XE.Regs.get(rs7, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 5), XE.Regs.get(rs7_pre, 5), rbp, sys_clobber.get.ne(rs7_pre, XE.Err.enomem(), 5, {==}, {==}, {==}, {==}), erbp7)
      +er12_7c: {XE.Regs.get(rs7, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 12), XE.Regs.get(rs7_pre, 12), St.Heap.va(), sys_clobber.get.ne(rs7_pre, XE.Err.enomem(), 12, {==}, {==}, {==}, {==}), er12_7)
      +er13_7c: {XE.Regs.get(rs7, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 13), XE.Regs.get(rs7_pre, 13), St.Flat.va(), sys_clobber.get.ne(rs7_pre, XE.Err.enomem(), 13, {==}, {==}, {==}, {==}), er13_7)
      +er14_7c: {XE.Regs.get(rs7, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 14), XE.Regs.get(rs7_pre, 14), St.FnTab.va(), sys_clobber.get.ne(rs7_pre, XE.Err.enomem(), 14, {==}, {==}, {==}, {==}), er14_7)
      +er15_7c: {XE.Regs.get(rs7, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7, 15), XE.Regs.get(rs7_pre, 15), St.Data.va(), sys_clobber.get.ne(rs7_pre, XE.Err.enomem(), 15, {==}, {==}, {==}, {==}), er15_7)
      # Step 8: cmp rax, Err.thresh() (6B: 59 -> 65)
      +rip8 = Word.add(64n, XE.Regs.rip(rs7), XW.U64.from_nat(6n))
      +fl8 = XW.Flags.sub(64n, XE.Regs.get(rs7, 0), Err.thresh(), Word.sub(64n, XE.Regs.get(rs7, 0), Err.thresh()))
      +rs8 = XE.Regs.set_flags(XE.Regs.set_rip(rs7, rip8), fl8)
      +hs8 = step.cmp_rax_err(e_sys, rs7, xb, bits2, cs_sys,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs7), Word.add(64n, base, XW.U64.from_nat(59n)), erip7_c) :
          Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(61), Sd.Byte.from_u32(1), Sd.Byte.from_u32(240), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255)], Mc.Env.bss(e_sys), Mc.Env.lo(e_sys), Mc.Env.hi(e_sys), Mc.Env.m0(e_sys), _);
         env_with_grows.code_span([Sd.Byte.from_u32(72), Sd.Byte.from_u32(61), Sd.Byte.from_u32(1), Sd.Byte.from_u32(240), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255)], e, gs_sys, Word.add(64n, base, XW.U64.from_nat(59n)), h7)))
      +erip8: {XE.Regs.rip(rs8) == Word.add(64n, base, XW.U64.from_nat(65n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs8), rip8, Word.add(64n, base, XW.U64.from_nat(65n)),
          Equal.trans(Word(64n), XE.Regs.rip(rs8), XE.Regs.rip(XE.Regs.set_rip(rs7, rip8)), rip8, St.regs.rip.set_flags(XE.Regs.set_rip(rs7, rip8), fl8), Mc.regs.rip.set_rip(rs7, rip8)),
          Equal.trans(Word(64n), rip8, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(59n)), XW.U64.from_nat(6n)), Word.add(64n, base, XW.U64.from_nat(65n)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(6n)), XE.Regs.rip(rs7), Word.add(64n, base, XW.U64.from_nat(59n)), erip7_c),
            Mc.add.rip.assoc(base, 59n, 6n)))
      +eae8: {XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs8)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.ae{}, XE.Regs.flags(rs8)), XW.Cond.holds(XW.Cond.ae{}, fl8), True{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.ae{}, z), XE.Regs.flags(rs8), fl8, Op.regs.flags.set_flags(XE.Regs.set_rip(rs7, rip8), fl8)),
          (%Equal.sym(Word(64n), XE.Regs.get(rs7, 0), XE.Err.enomem(), erax7_c) :
            {XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, _, Err.thresh(), Word.sub(64n, _, Err.thresh()))) == True{} : Bool}; {==}))
      # Step 9: jae +21 TAKEN (2B: 65 -> 88)
      +rip9 = Word.add(64n, XE.Regs.rip(rs8), XW.U64.from_nat(23n))
      +rs9 = XE.Regs.set_rip(rs8, rip9)
      +hs9 = step.jae_rel8_21.if(True{}, e_sys, rs8, xb, bits2, eae8, cs_sys,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs8), Word.add(64n, base, XW.U64.from_nat(65n)), erip8) :
          Mc.CodeSpan([Sd.Byte.from_u32(115), Sd.Byte.from_u32(21)], Mc.Env.bss(e_sys), Mc.Env.lo(e_sys), Mc.Env.hi(e_sys), Mc.Env.m0(e_sys), _);
         env_with_grows.code_span([Sd.Byte.from_u32(115), Sd.Byte.from_u32(21)], e, gs_sys, Word.add(64n, base, XW.U64.from_nat(65n)), h8)))
      +erip9: {XE.Regs.rip(rs9) == Word.add(64n, base, XW.U64.from_nat(88n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs9), rip9, Word.add(64n, base, XW.U64.from_nat(88n)),
          Mc.regs.rip.set_rip(rs8, rip9),
          Equal.trans(Word(64n), rip9, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(65n)), XW.U64.from_nat(23n)), Word.add(64n, base, XW.U64.from_nat(88n)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(23n)), XE.Regs.rip(rs8), Word.add(64n, base, XW.U64.from_nat(65n)), erip8),
            Mc.add.rip.assoc(base, 65n, 23n)))
      +ersp9: {XE.Regs.get(rs9, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 4), XE.Regs.get(rs8, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), St.regs.get.set_rip(rs8, 4, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 4), XE.Regs.get(rs7, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 4), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 4), XE.Regs.get(rs7, 4), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 4, fl8), St.regs.get.set_rip(rs7, 4, rip8)), ersp7_c))
      +erbp9: {XE.Regs.get(rs9, 5) == rbp : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 5), XE.Regs.get(rs8, 5), rbp, St.regs.get.set_rip(rs8, 5, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 5), XE.Regs.get(rs7, 5), rbp,
            Equal.trans(Word(64n), XE.Regs.get(rs8, 5), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 5), XE.Regs.get(rs7, 5), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 5, fl8), St.regs.get.set_rip(rs7, 5, rip8)), erbp7_c))
      +er12_9: {XE.Regs.get(rs9, 12) == St.Heap.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 12), XE.Regs.get(rs8, 12), St.Heap.va(), St.regs.get.set_rip(rs8, 12, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 12), XE.Regs.get(rs7, 12), St.Heap.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 12), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 12), XE.Regs.get(rs7, 12), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 12, fl8), St.regs.get.set_rip(rs7, 12, rip8)), er12_7c))
      +er13_9: {XE.Regs.get(rs9, 13) == St.Flat.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 13), XE.Regs.get(rs8, 13), St.Flat.va(), St.regs.get.set_rip(rs8, 13, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 13), XE.Regs.get(rs7, 13), St.Flat.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 13), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 13), XE.Regs.get(rs7, 13), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 13, fl8), St.regs.get.set_rip(rs7, 13, rip8)), er13_7c))
      +er14_9: {XE.Regs.get(rs9, 14) == St.FnTab.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 14), XE.Regs.get(rs8, 14), St.FnTab.va(), St.regs.get.set_rip(rs8, 14, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 14), XE.Regs.get(rs7, 14), St.FnTab.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 14), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 14), XE.Regs.get(rs7, 14), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 14, fl8), St.regs.get.set_rip(rs7, 14, rip8)), er14_7c))
      +er15_9: {XE.Regs.get(rs9, 15) == St.Data.va() : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs9, 15), XE.Regs.get(rs8, 15), St.Data.va(), St.regs.get.set_rip(rs8, 15, rip9),
          Equal.trans(Word(64n), XE.Regs.get(rs8, 15), XE.Regs.get(rs7, 15), St.Data.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 15), XE.Regs.get(XE.Regs.set_rip(rs7, rip8), 15), XE.Regs.get(rs7, 15), St.regs.get.set_flags(XE.Regs.set_rip(rs7, rip8), 15, fl8), St.regs.get.set_rip(rs7, 15, rip8)), er15_7c))
      +hs18 = XSt.steps.trans(7n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e_sys, rs7, xb, bits2), Mc.StateOf(e_sys, rs8, xb, bits2), hs17_f, hs8)
      +hs19 = XSt.steps.trans(8n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e_sys, rs8, xb, bits2), Mc.StateOf(e_sys, rs9, xb, bits2), hs18, hs9)
      +hc_f_s = env_with_grows.code_span(Grow.b_fail(), e, gs_sys, Word.add(64n, base, XW.U64.from_nat(88n)), hc_f)
      +hc_e_s = env_with_grows.code_span(GrowEpi.bs(), e, gs_sys, Word.add(64n, base, XW.U64.from_nat(93n)), hc_e)
      use_grow_fail(e_sys, rs9, xb, bits2, rsp0, rbp, rs0,
        step.grow.fail_block(e_sys, rs9, xb, bits2, base, rsp0, rbp, rs0, erip9, ersp9, erbp9, er12_9, er13_9, er14_9, er15_9, hhi, hle, hsav, cs_sys, hc_f_s, hc_e_s),
        GrowSysOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d),
        +rs_end => hs_fail => erip_end => hp_end => erbx_end => hsl_end =>
          +e_g2: {Grow.grows_next(e, p, d) == gs_sys : List<&2, Bool>} =
            (%Equal.sym(Bool, Grow.in_lim(e, p, d), U32.is_le(n, lim), e_in) : {Bool.pick(List<&2, Bool>, _, List.drop(&2, Bool, gs, 1n), gs) == gs_sys : List<&2, Bool>}; {==})
          +e_env: {Grow.env_next(is_flat, e, p, d) == e_sys : Mc.Env} =
            (%Equal.sym(Bool, Grow.granted(e, p, d), False{}, egr_f) : {Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, n), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d))) == e_sys : Mc.Env};
             %Equal.sym(List<&2, Bool>, Grow.grows_next(e, p, d), gs_sys, e_g2) : {Env.with_grows(e, _) == e_sys : Mc.Env}; {==})
          +e_xb: {Grow.bytes_next(is_flat, e, xb, p, d) == xb : XM.Bytes} =
            (%Equal.sym(Bool, Grow.granted(e, p, d), False{}, egr_f) : {Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, n)), xb) == xb : XM.Bytes}; {==})
          +e_res: {Grow.res_u32(e, p, d) == 4294967295 : U32} =
            (%Equal.sym(Bool, Grow.granted(e, p, d), False{}, egr_f) : {Bool.pick(U32, _, p, 4294967295) == 4294967295 : U32}; {==})
          +hs_all = XSt.steps.trans(9n, 11n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e_sys, rs9, xb, bits2), Mc.StateOf(e_sys, rs_end, xb, bits2), hs19, hs_fail)
          (20n, (rs_end, (bits2, ({==},
            ((%Equal.sym(Mc.Env, Grow.env_next(is_flat, e, p, d), e_sys, e_env) : XSt.Steps(20n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(_, rs_end, Grow.bytes_next(is_flat, e, xb, p, d), bits2));
              %Equal.sym(XM.Bytes, Grow.bytes_next(is_flat, e, xb, p, d), xb, e_xb) : XSt.Steps(20n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e_sys, rs_end, _, bits2)); hs_all),
            (erip_end, (hp_end,
            ((%Equal.sym(U32, Grow.res_u32(e, p, d), 4294967295, e_res) : {XE.Regs.get(rs_end, 3) == H.W64(0, _) : Word(64n)}; erbx_end),
             hsl_end)))))))))

def step.grow.sys_block.go(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  +hnc: {H.carry(p, d) == False{} : Bool},
  +hge1_p: {U32.is_ge(p, 1) == True{} : Bool},
  +hle_65536: {U32.is_le(U32.add(p, d), 65536) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +erip: {XE.Regs.rip(rs) == Word.add(64n, base, XW.U64.from_nat(32n)) : Word(64n)},
  +erdx: {XE.Regs.get(rs, 2) == H.W64(0, U32.add(p, d)) : Word(64n)},
  +erbx: {XE.Regs.get(rs, 3) == H.W64(0, d) : Word(64n)},
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)},
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hsp: GrowSysSpan(is_flat, e, base),
  +hc_ok: Mc.CodeSpan(Grow.b_ok(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(67n))),
  +hc_f: Mc.CodeSpan(Grow.b_fail(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(88n))),
  +hc_e: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(93n)))) ->
  GrowSysOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d):
  (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, h8)))))))) = hsp
  +n = U32.add(p, d)
  +src_r = Bool.pick(U32, is_flat, 13, 12)
  +hsrc_lt = grow_dst_lt(is_flat)
  +hge_np = u32.add.ge_true_of_no_carry(p, d, hnc)
  +hge1_n = u32.ge.trans(n, p, 1, hge_np, hge1_p)
  # Step 1: mov rsi, rdi (3B: 32 -> 35)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))
  +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), 6, XE.Regs.get(rs, 7))
  +hs1 = Mc.step.mov64(e, rs, xb, bits, 6, 7, {==}, {==}, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs), Word.add(64n, base, XW.U64.from_nat(32n)), erip) :
      Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(6, 7, o), Xe.pure.mov64(6, 7)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h0))
  +erip1: {XE.Regs.rip(rs1) == Word.add(64n, base, XW.U64.from_nat(35n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1, Word.add(64n, base, XW.U64.from_nat(35n)),
      rip.set_rip_set(rs, rip1, 6, XE.Regs.get(rs, 7), {==}),
      Equal.trans(Word(64n), rip1, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(32n)), XW.U64.from_nat(3n)), Word.add(64n, base, XW.U64.from_nat(35n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs), Word.add(64n, base, XW.U64.from_nat(32n)), erip),
        Mc.add.rip.assoc(base, 32n, 3n)))
  +erdx1: {XE.Regs.get(rs1, 2) == H.W64(0, n) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 2), XE.Regs.get(rs, 2), H.W64(0, n), get_other.set_rip_set(rs, rip1, 6, XE.Regs.get(rs, 7), 2, {==}, {==}, {==}), erdx)
  +erbx1: {XE.Regs.get(rs1, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 3), XE.Regs.get(rs, 3), H.W64(0, d), get_other.set_rip_set(rs, rip1, 6, XE.Regs.get(rs, 7), 3, {==}, {==}, {==}), erbx)
  +ersp1: {XE.Regs.get(rs1, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_set(rs, rip1, 6, XE.Regs.get(rs, 7), 4, {==}, {==}, {==}), ersp)
  +erbp1: {XE.Regs.get(rs1, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), rbp, get_other.set_rip_set(rs, rip1, 6, XE.Regs.get(rs, 7), 5, {==}, {==}, {==}), erbp)
  +er12_1: {XE.Regs.get(rs1, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.Heap.va(), get_other.set_rip_set(rs, rip1, 6, XE.Regs.get(rs, 7), 12, {==}, {==}, {==}), er12)
  +er13_1: {XE.Regs.get(rs1, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), St.Flat.va(), get_other.set_rip_set(rs, rip1, 6, XE.Regs.get(rs, 7), 13, {==}, {==}, {==}), er13)
  +er14_1: {XE.Regs.get(rs1, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), get_other.set_rip_set(rs, rip1, 6, XE.Regs.get(rs, 7), 14, {==}, {==}, {==}), er14)
  +er15_1: {XE.Regs.get(rs1, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), get_other.set_rip_set(rs, rip1, 6, XE.Regs.get(rs, 7), 15, {==}, {==}, {==}), er15)
  # Step 2: shl rsi, 16 (4B: 35 -> 39)
  +h1_c: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(230), Sd.Byte.from_u32(16)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), Word.add(64n, base, XW.U64.from_nat(35n)), erip1) :
      Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(230), Sd.Byte.from_u32(16)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h1)
  use_shl_rsi_16(e, rs1, xb, bits, step.shl_rsi_16(e, rs1, xb, bits, cs, h1_c),
    GrowSysOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d),
    +fl2 => +bits1 => hs2 =>
      +rip2 = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))
      +sh2 = XMm.Shl16(XE.Regs.get(rs1, 6))
      +rs2 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs1, rip2), fl2), 6, sh2)
      +erip2: {XE.Regs.rip(rs2) == Word.add(64n, base, XW.U64.from_nat(39n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, Word.add(64n, base, XW.U64.from_nat(39n)),
          rip.set_rip_fl_set(rs1, rip2, fl2, 6, sh2, {==}),
          Equal.trans(Word(64n), rip2, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(35n)), XW.U64.from_nat(4n)), Word.add(64n, base, XW.U64.from_nat(39n)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs1), Word.add(64n, base, XW.U64.from_nat(35n)), erip1),
            Mc.add.rip.assoc(base, 35n, 4n)))
      +erdx2: {XE.Regs.get(rs2, 2) == H.W64(0, n) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 2), XE.Regs.get(rs1, 2), H.W64(0, n), get_other.set_rip_fl_set(rs1, rip2, fl2, 6, sh2, 2, {==}, {==}, {==}), erdx1)
      +erbx2: {XE.Regs.get(rs2, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 3), XE.Regs.get(rs1, 3), H.W64(0, d), get_other.set_rip_fl_set(rs1, rip2, fl2, 6, sh2, 3, {==}, {==}, {==}), erbx1)
      +ersp2: {XE.Regs.get(rs2, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 4), XE.Regs.get(rs1, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_fl_set(rs1, rip2, fl2, 6, sh2, 4, {==}, {==}, {==}), ersp1)
      +erbp2: {XE.Regs.get(rs2, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), rbp, get_other.set_rip_fl_set(rs1, rip2, fl2, 6, sh2, 5, {==}, {==}, {==}), erbp1)
      +er12_2: {XE.Regs.get(rs2, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), St.Heap.va(), get_other.set_rip_fl_set(rs1, rip2, fl2, 6, sh2, 12, {==}, {==}, {==}), er12_1)
      +er13_2: {XE.Regs.get(rs2, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), St.Flat.va(), get_other.set_rip_fl_set(rs1, rip2, fl2, 6, sh2, 13, {==}, {==}, {==}), er13_1)
      +er14_2: {XE.Regs.get(rs2, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), St.FnTab.va(), get_other.set_rip_fl_set(rs1, rip2, fl2, 6, sh2, 14, {==}, {==}, {==}), er14_1)
      +er15_2: {XE.Regs.get(rs2, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), St.Data.va(), get_other.set_rip_fl_set(rs1, rip2, fl2, 6, sh2, 15, {==}, {==}, {==}), er15_1)
      # Step 3: shl rdx, 16 (4B: 39 -> 43)
      +h2_c: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(226), Sd.Byte.from_u32(16)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, base, XW.U64.from_nat(39n)), erip2) :
          Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(193), Sd.Byte.from_u32(226), Sd.Byte.from_u32(16)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h2)
      use_shl_rdx_16(e, rs2, xb, bits1, step.shl_rdx_16(e, rs2, xb, bits1, cs, h2_c),
        GrowSysOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d),
        +fl3 => +bits2 => hs3 =>
          +rip3 = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(4n))
          +sh3 = XMm.Shl16(XE.Regs.get(rs2, 2))
          +rs3 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3), fl3), 2, sh3)
          +erip3: {XE.Regs.rip(rs3) == Word.add(64n, base, XW.U64.from_nat(43n)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3, Word.add(64n, base, XW.U64.from_nat(43n)),
              rip.set_rip_fl_set(rs2, rip3, fl3, 2, sh3, {==}),
              Equal.trans(Word(64n), rip3, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(39n)), XW.U64.from_nat(4n)), Word.add(64n, base, XW.U64.from_nat(43n)),
                Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs2), Word.add(64n, base, XW.U64.from_nat(39n)), erip2),
                Mc.add.rip.assoc(base, 39n, 4n)))
          +erdx3: {XE.Regs.get(rs3, 2) == XMm.Shl16(H.W64(0, n)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 2), sh3, XMm.Shl16(H.W64(0, n)),
              St.regs.get.set.eq(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3), fl3), 2, sh3, {==}),
              Equal.cong(Word(64n), Word(64n), z => XMm.Shl16(z), XE.Regs.get(rs2, 2), H.W64(0, n), erdx2))
          +erbx3: {XE.Regs.get(rs3, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 3), XE.Regs.get(rs2, 3), H.W64(0, d), get_other.set_rip_fl_set(rs2, rip3, fl3, 2, sh3, 3, {==}, {==}, {==}), erbx2)
          +ersp3: {XE.Regs.get(rs3, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 4), XE.Regs.get(rs2, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_fl_set(rs2, rip3, fl3, 2, sh3, 4, {==}, {==}, {==}), ersp2)
          +erbp3: {XE.Regs.get(rs3, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), rbp, get_other.set_rip_fl_set(rs2, rip3, fl3, 2, sh3, 5, {==}, {==}, {==}), erbp2)
          +er12_3: {XE.Regs.get(rs3, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 12), XE.Regs.get(rs2, 12), St.Heap.va(), get_other.set_rip_fl_set(rs2, rip3, fl3, 2, sh3, 12, {==}, {==}, {==}), er12_2)
          +er13_3: {XE.Regs.get(rs3, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 13), XE.Regs.get(rs2, 13), St.Flat.va(), get_other.set_rip_fl_set(rs2, rip3, fl3, 2, sh3, 13, {==}, {==}, {==}), er13_2)
          +er14_3: {XE.Regs.get(rs3, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), St.FnTab.va(), get_other.set_rip_fl_set(rs2, rip3, fl3, 2, sh3, 14, {==}, {==}, {==}), er14_2)
          +er15_3: {XE.Regs.get(rs3, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), St.Data.va(), get_other.set_rip_fl_set(rs2, rip3, fl3, 2, sh3, 15, {==}, {==}, {==}), er15_2)
          # Step 4: mov rdi, r12/r13 (3B: 43 -> 46)
          +rip4 = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(3n))
          +rs4 = XE.Regs.set(XE.Regs.set_rip(rs3, rip4), 7, XE.Regs.get(rs3, src_r))
          +hs4 = step.mov64_ne(e, rs3, xb, bits2, 7, src_r, grow_src_ne7(is_flat), {==}, hsrc_lt, cs,
            (%Equal.sym(Word(64n), XE.Regs.rip(rs3), Word.add(64n, base, XW.U64.from_nat(43n)), erip3) :
              Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov64(7, src_r, o), Xe.pure.mov64(7, src_r)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h3))
          +erip4: {XE.Regs.rip(rs4) == Word.add(64n, base, XW.U64.from_nat(46n)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4, Word.add(64n, base, XW.U64.from_nat(46n)),
              rip.set_rip_set(rs3, rip4, 7, XE.Regs.get(rs3, src_r), {==}),
              Equal.trans(Word(64n), rip4, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(43n)), XW.U64.from_nat(3n)), Word.add(64n, base, XW.U64.from_nat(46n)),
                Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs3), Word.add(64n, base, XW.U64.from_nat(43n)), erip3),
                Mc.add.rip.assoc(base, 43n, 3n)))
          +erdi4: {XE.Regs.get(rs4, 7) == Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs4, 7), XE.Regs.get(rs3, src_r), Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()),
              St.regs.get.set.eq(XE.Regs.set_rip(rs3, rip4), 7, XE.Regs.get(rs3, src_r), {==}), grow_rdi_va(is_flat, rs3, er12_3, er13_3))
          +erdx4: {XE.Regs.get(rs4, 2) == XMm.Shl16(H.W64(0, n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 2), XE.Regs.get(rs3, 2), XMm.Shl16(H.W64(0, n)), get_other.set_rip_set(rs3, rip4, 7, XE.Regs.get(rs3, src_r), 2, {==}, {==}, {==}), erdx3)
          +erbx4: {XE.Regs.get(rs4, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 3), XE.Regs.get(rs3, 3), H.W64(0, d), get_other.set_rip_set(rs3, rip4, 7, XE.Regs.get(rs3, src_r), 3, {==}, {==}, {==}), erbx3)
          +ersp4: {XE.Regs.get(rs4, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 4), XE.Regs.get(rs3, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_set(rs3, rip4, 7, XE.Regs.get(rs3, src_r), 4, {==}, {==}, {==}), ersp3)
          +erbp4: {XE.Regs.get(rs4, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(rs3, 5), rbp, get_other.set_rip_set(rs3, rip4, 7, XE.Regs.get(rs3, src_r), 5, {==}, {==}, {==}), erbp3)
          +er12_4: {XE.Regs.get(rs4, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(rs3, 12), St.Heap.va(), get_other.set_rip_set(rs3, rip4, 7, XE.Regs.get(rs3, src_r), 12, {==}, {==}, {==}), er12_3)
          +er13_4: {XE.Regs.get(rs4, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(rs3, 13), St.Flat.va(), get_other.set_rip_set(rs3, rip4, 7, XE.Regs.get(rs3, src_r), 13, {==}, {==}, {==}), er13_3)
          +er14_4: {XE.Regs.get(rs4, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(rs3, 14), St.FnTab.va(), get_other.set_rip_set(rs3, rip4, 7, XE.Regs.get(rs3, src_r), 14, {==}, {==}, {==}), er14_3)
          +er15_4: {XE.Regs.get(rs4, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(rs3, 15), St.Data.va(), get_other.set_rip_set(rs3, rip4, 7, XE.Regs.get(rs3, src_r), 15, {==}, {==}, {==}), er15_3)
          # Step 5: mov r10d, 1 (6B: 46 -> 52)
          +rip5 = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(6n))
          +rs5 = XE.Regs.set(XE.Regs.set_rip(rs4, rip5), 10, H.W64(0, 1))
          +hs5 = Mc.step.imm32(e, rs4, xb, bits2, 10, 1, {==}, cs,
            (%Equal.sym(Word(64n), XE.Regs.rip(rs4), Word.add(64n, base, XW.U64.from_nat(46n)), erip4) :
              Mc.CodeSpan(Xe.pure.bs(o => Ob.X.imm32(10, 1, o), Xe.pure.imm32(10, 1)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h4))
          +erip5: {XE.Regs.rip(rs5) == Word.add(64n, base, XW.U64.from_nat(52n)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5, Word.add(64n, base, XW.U64.from_nat(52n)),
              rip.set_rip_set(rs4, rip5, 10, H.W64(0, 1), {==}),
              Equal.trans(Word(64n), rip5, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(46n)), XW.U64.from_nat(6n)), Word.add(64n, base, XW.U64.from_nat(52n)),
                Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(6n)), XE.Regs.rip(rs4), Word.add(64n, base, XW.U64.from_nat(46n)), erip4),
                Mc.add.rip.assoc(base, 46n, 6n)))
          +erdi5: {XE.Regs.get(rs5, 7) == Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 7), XE.Regs.get(rs4, 7), Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()), get_other.set_rip_set(rs4, rip5, 10, H.W64(0, 1), 7, {==}, {==}, {==}), erdi4)
          +erdx5: {XE.Regs.get(rs5, 2) == XMm.Shl16(H.W64(0, n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 2), XE.Regs.get(rs4, 2), XMm.Shl16(H.W64(0, n)), get_other.set_rip_set(rs4, rip5, 10, H.W64(0, 1), 2, {==}, {==}, {==}), erdx4)
          +erbx5: {XE.Regs.get(rs5, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 3), XE.Regs.get(rs4, 3), H.W64(0, d), get_other.set_rip_set(rs4, rip5, 10, H.W64(0, 1), 3, {==}, {==}, {==}), erbx4)
          +ersp5: {XE.Regs.get(rs5, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 4), XE.Regs.get(rs4, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_set(rs4, rip5, 10, H.W64(0, 1), 4, {==}, {==}, {==}), ersp4)
          +erbp5: {XE.Regs.get(rs5, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 5), XE.Regs.get(rs4, 5), rbp, get_other.set_rip_set(rs4, rip5, 10, H.W64(0, 1), 5, {==}, {==}, {==}), erbp4)
          +er12_5: {XE.Regs.get(rs5, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 12), XE.Regs.get(rs4, 12), St.Heap.va(), get_other.set_rip_set(rs4, rip5, 10, H.W64(0, 1), 12, {==}, {==}, {==}), er12_4)
          +er13_5: {XE.Regs.get(rs5, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 13), XE.Regs.get(rs4, 13), St.Flat.va(), get_other.set_rip_set(rs4, rip5, 10, H.W64(0, 1), 13, {==}, {==}, {==}), er13_4)
          +er14_5: {XE.Regs.get(rs5, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 14), XE.Regs.get(rs4, 14), St.FnTab.va(), get_other.set_rip_set(rs4, rip5, 10, H.W64(0, 1), 14, {==}, {==}, {==}), er14_4)
          +er15_5: {XE.Regs.get(rs5, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 15), XE.Regs.get(rs4, 15), St.Data.va(), get_other.set_rip_set(rs4, rip5, 10, H.W64(0, 1), 15, {==}, {==}, {==}), er15_4)
          # Step 6: mov eax, 25 (5B: 52 -> 57)
          +rip6 = Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(5n))
          +rs6 = XE.Regs.set(XE.Regs.set_rip(rs5, rip6), 0, H.W64(0, 25))
          +hs6 = Mc.step.imm32(e, rs5, xb, bits2, 0, 25, {==}, cs,
            (%Equal.sym(Word(64n), XE.Regs.rip(rs5), Word.add(64n, base, XW.U64.from_nat(52n)), erip5) :
              Mc.CodeSpan(Xe.pure.bs(o => Ob.X.imm32(0, 25, o), Xe.pure.imm32(0, 25)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h5))
          +erip6: {XE.Regs.rip(rs6) == Word.add(64n, base, XW.U64.from_nat(57n)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs6), rip6, Word.add(64n, base, XW.U64.from_nat(57n)),
              rip.set_rip_set(rs5, rip6, 0, H.W64(0, 25), {==}),
              Equal.trans(Word(64n), rip6, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(52n)), XW.U64.from_nat(5n)), Word.add(64n, base, XW.U64.from_nat(57n)),
                Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(5n)), XE.Regs.rip(rs5), Word.add(64n, base, XW.U64.from_nat(52n)), erip5),
                Mc.add.rip.assoc(base, 52n, 5n)))
          +erax6: {XE.Regs.get(rs6, 0) == XW.U64.from_nat(25n) : Word(64n)} = St.regs.get.set.eq(XE.Regs.set_rip(rs5, rip6), 0, H.W64(0, 25), {==})
          +erdi6: {XE.Regs.get(rs6, 7) == Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 7), XE.Regs.get(rs5, 7), Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()), get_other.set_rip_set(rs5, rip6, 0, H.W64(0, 25), 7, {==}, {==}, {==}), erdi5)
          +erdx6: {XE.Regs.get(rs6, 2) == XMm.Shl16(H.W64(0, n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 2), XE.Regs.get(rs5, 2), XMm.Shl16(H.W64(0, n)), get_other.set_rip_set(rs5, rip6, 0, H.W64(0, 25), 2, {==}, {==}, {==}), erdx5)
          +erbx6: {XE.Regs.get(rs6, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 3), XE.Regs.get(rs5, 3), H.W64(0, d), get_other.set_rip_set(rs5, rip6, 0, H.W64(0, 25), 3, {==}, {==}, {==}), erbx5)
          +ersp6: {XE.Regs.get(rs6, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 4), XE.Regs.get(rs5, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_set(rs5, rip6, 0, H.W64(0, 25), 4, {==}, {==}, {==}), ersp5)
          +erbp6: {XE.Regs.get(rs6, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 5), XE.Regs.get(rs5, 5), rbp, get_other.set_rip_set(rs5, rip6, 0, H.W64(0, 25), 5, {==}, {==}, {==}), erbp5)
          +er12_6: {XE.Regs.get(rs6, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 12), XE.Regs.get(rs5, 12), St.Heap.va(), get_other.set_rip_set(rs5, rip6, 0, H.W64(0, 25), 12, {==}, {==}, {==}), er12_5)
          +er13_6: {XE.Regs.get(rs6, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 13), XE.Regs.get(rs5, 13), St.Flat.va(), get_other.set_rip_set(rs5, rip6, 0, H.W64(0, 25), 13, {==}, {==}, {==}), er13_5)
          +er14_6: {XE.Regs.get(rs6, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 14), XE.Regs.get(rs5, 14), St.FnTab.va(), get_other.set_rip_set(rs5, rip6, 0, H.W64(0, 25), 14, {==}, {==}, {==}), er14_5)
          +er15_6: {XE.Regs.get(rs6, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs6, 15), XE.Regs.get(rs5, 15), St.Data.va(), get_other.set_rip_set(rs5, rip6, 0, H.W64(0, 25), 15, {==}, {==}, {==}), er15_5)
          # Step 7: syscall mremap (2B: 57 -> 59)
          +rip7 = Word.add(64n, XE.Regs.rip(rs6), XW.U64.from_nat(2n))
          +rs7_pre = XE.Regs.set_rip(rs6, rip7)
          +hs7 = step.syscall_mremap(is_flat, e, rs6, xb, bits2, n, hge1_n, hle_65536, erax6, erdi6, erdx6, cs,
            (%Equal.sym(Word(64n), XE.Regs.rip(rs6), Word.add(64n, base, XW.U64.from_nat(57n)), erip6) :
              Mc.CodeSpan([Sd.Byte.from_u32(15), Sd.Byte.from_u32(5)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h6))
          +erip7: {XE.Regs.rip(rs7_pre) == Word.add(64n, base, XW.U64.from_nat(59n)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs7_pre), rip7, Word.add(64n, base, XW.U64.from_nat(59n)),
              Mc.regs.rip.set_rip(rs6, rip7),
              Equal.trans(Word(64n), rip7, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(57n)), XW.U64.from_nat(2n)), Word.add(64n, base, XW.U64.from_nat(59n)),
                Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs6), Word.add(64n, base, XW.U64.from_nat(57n)), erip6),
                Mc.add.rip.assoc(base, 57n, 2n)))
          +erbx7: {XE.Regs.get(rs7_pre, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7_pre, 3), XE.Regs.get(rs6, 3), H.W64(0, d), St.regs.get.set_rip(rs6, 3, rip7), erbx6)
          +ersp7: {XE.Regs.get(rs7_pre, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7_pre, 4), XE.Regs.get(rs6, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), St.regs.get.set_rip(rs6, 4, rip7), ersp6)
          +erbp7: {XE.Regs.get(rs7_pre, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7_pre, 5), XE.Regs.get(rs6, 5), rbp, St.regs.get.set_rip(rs6, 5, rip7), erbp6)
          +er12_7: {XE.Regs.get(rs7_pre, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7_pre, 12), XE.Regs.get(rs6, 12), St.Heap.va(), St.regs.get.set_rip(rs6, 12, rip7), er12_6)
          +er13_7: {XE.Regs.get(rs7_pre, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7_pre, 13), XE.Regs.get(rs6, 13), St.Flat.va(), St.regs.get.set_rip(rs6, 13, rip7), er13_6)
          +er14_7: {XE.Regs.get(rs7_pre, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7_pre, 14), XE.Regs.get(rs6, 14), St.FnTab.va(), St.regs.get.set_rip(rs6, 14, rip7), er14_6)
          +er15_7: {XE.Regs.get(rs7_pre, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs7_pre, 15), XE.Regs.get(rs6, 15), St.Data.va(), St.regs.get.set_rip(rs6, 15, rip7), er15_6)
          +hs12 = XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits1), hs1, hs2)
          +hs13 = XSt.steps.trans(2n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits1), Mc.StateOf(e, rs3, xb, bits2), hs12, hs3)
          +hs14 = XSt.steps.trans(3n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs3, xb, bits2), Mc.StateOf(e, rs4, xb, bits2), hs13, hs4)
          +hs15 = XSt.steps.trans(4n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs4, xb, bits2), Mc.StateOf(e, rs5, xb, bits2), hs14, hs5)
          +hs16 = XSt.steps.trans(5n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs5, xb, bits2), Mc.StateOf(e, rs6, xb, bits2), hs15, hs6)
          +ok_b = Bool.and(U32.is_le(n, Ex.Wasm.limit32(Env.pages(e), None{})), Ex.Wasm.grants(Env.grows(e)))
          +hs17 = XSt.steps.trans(6n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs6, xb, bits2),
            Mc.StateOf(
              Bool.pick(Mc.Env, ok_b, Env.with_grow(e, is_flat, H.W64(0, n), List.drop(&2, Bool, Env.grows(e), 1n)),
                Env.with_grows(e, Bool.pick(List<&2, Bool>, U32.is_le(n, Ex.Wasm.limit32(Env.pages(e), None{})), List.drop(&2, Bool, Env.grows(e), 1n), Env.grows(e)))),
              XE.Sys.clobber(rs7_pre, Bool.pick(Word(64n), ok_b, Bool.pick(Word(64n), is_flat, St.Flat.va(), St.Heap.va()), XE.Err.enomem())),
              xb, bits2), hs16, hs7)
          step.grow.sys_branch(ok_b, is_flat, e, rs, rs7_pre, xb, bits, bits2, base, rsp0, rbp, rs0, p, d,
            hnc, hge_np, {==}, hbss, erip7, erbx7, ersp7, erbp7, er12_7, er13_7, er14_7, er15_7,
            hp_mem, hal, hhi, hle, hsav, cs, hs17, h7, h8, hc_ok, hc_f, hc_e)))

def step.grow.sys_block(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  +hnc: {H.carry(p, d) == False{} : Bool},
  +hge1_p: {U32.is_ge(p, 1) == True{} : Bool},
  +hle_65536: {U32.is_le(U32.add(p, d), 65536) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +erip: {XE.Regs.rip(rs) == Word.add(64n, base, XW.U64.from_nat(32n)) : Word(64n)},
  +erdx: {XE.Regs.get(rs, 2) == H.W64(0, U32.add(p, d)) : Word(64n)},
  +erbx: {XE.Regs.get(rs, 3) == H.W64(0, d) : Word(64n)},
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)},
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc_sys: Mc.CodeSpan(Grow.b_sys(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(32n))),
  +hc_ok: Mc.CodeSpan(Grow.b_ok(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(67n))),
  +hc_f: Mc.CodeSpan(Grow.b_fail(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(88n))),
  +hc_e: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(93n)))) ->
  GrowSysOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d):
  step.grow.sys_block.go(is_flat, e, rs, xb, bits, base, rsp0, rbp, rs0, p, d, hnc, hge1_p, hle_65536, hbss, erip, erdx, erbx, ersp, erbp, er12, er13, er14, er15, hp_mem, hal, hhi, hle, hsav, cs, split.b_sys(is_flat, e, base, hc_sys), hc_ok, hc_f, hc_e)

# Block 4: .Lchk (base+13 -> 16/25/31 steps -> overflow & <=65536 check + branch to .Lfail / .Lsys)
def GrowChkOk(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32) -> Data:
  +e2 = Grow.env_next(is_flat, e, p, d)
  +xb2 = Grow.bytes_next(is_flat, e, xb, p, d)
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2({Nat.is_le(k, 31n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e2, rs2, xb2, bits2)),
    K.P2({XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp0, rbp),
    K.P2({XE.Regs.get(rs2, 3) == H.W64(0, Grow.res_u32(e, p, d)) : Word(64n)},
         Op.SlotRegsEx(rs0, rs2, 3))))))>>>

def use_grow_sys(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  q: GrowSysOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d), A: Type,
  f: @+k: Nat -> @+rs2: XE.Regs -> @+bits2: List<&2, Bool> ->
    {Nat.is_le(k, 26n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Grow.env_next(is_flat, e, p, d), rs2, Grow.bytes_next(is_flat, e, xb, p, d), bits2)) ->
    {XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp0, rbp) ->
    {XE.Regs.get(rs2, 3) == H.W64(0, Grow.res_u32(e, p, d)) : Word(64n)} ->
    Op.SlotRegsEx(rs0, rs2, 3) -> A) -> A:
  (+k, (+rs2, (+bits2, (hle, (hs, (erip, (hp, (erbx, hsl)))))))) = q
  f(k, rs2, bits2, hle, hs, erip, hp, erbx, hsl)

def GrowChkSpan(+is_flat: Bool, +e: Mc.Env, +base: Word(64n)) -> Data:
  K.P2(Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov32(0, 3, o), Xe.pure.mov32(0, 3)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(13n))),
  K.P2(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(127), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 72, 64))], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(15n))),
  K.P2(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(141), Sd.Byte.from_u32(20), Sd.Byte.from_u32(7)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(19n))),
  K.P2(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(129), Sd.Byte.from_u32(250), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(1), Sd.Byte.from_u32(0)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(23n))),
       Mc.CodeSpan([Sd.Byte.from_u32(119), Sd.Byte.from_u32(56)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(30n)))))))

def split.b_chk(is_flat: Bool, +e: Mc.Env, +base: Word(64n),
  +hc: Mc.CodeSpan(Grow.b_chk(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(13n)))) ->
  GrowChkSpan(is_flat, e, base):
  match is_flat hc:
    case False{} hc0:
      +c0 = Xe.pure.bs(o => Ob.X.mov32(0, 3, o), Xe.pure.mov32(0, 3))
      +c1: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(127), Sd.Byte.from_u32(64)]
      +c2: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(141), Sd.Byte.from_u32(20), Sd.Byte.from_u32(7)]
      +c3: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(129), Sd.Byte.from_u32(250), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(1), Sd.Byte.from_u32(0)]
      +c4: Bs() = [Sd.Byte.from_u32(119), Sd.Byte.from_u32(56)]
      +r0 = Word.add(64n, base, XW.U64.from_nat(13n))
      +r1 = Word.add(64n, base, XW.U64.from_nat(15n))
      +r2 = Word.add(64n, base, XW.U64.from_nat(19n))
      +r3 = Word.add(64n, base, XW.U64.from_nat(23n))
      +t3 = K.app(Word(8n), c3, c4)
      +t2 = K.app(Word(8n), c2, t3)
      +t1 = K.app(Word(8n), c1, t2)
      +p0 = Mc.code_span.split_k(c0, t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0, hc0)
      +h0 = K.p2.fst(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(2n))), p0)
      +hr1 = span.shift_add(t1, e, base, 13n, 2n, K.p2.snd(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(2n))), p0))
      +p1 = Mc.code_span.split_k(c1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1, hr1)
      +h1 = K.p2.fst(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1)
      +hr2 = span.shift_add(t2, e, base, 15n, 4n, K.p2.snd(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1))
      +p2 = Mc.code_span.split_k(c2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2, hr2)
      +h2 = K.p2.fst(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(4n))), p2)
      +hr3 = span.shift_add(t3, e, base, 19n, 4n, K.p2.snd(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(4n))), p2))
      +p3 = Mc.code_span.split_k(c3, c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3, hr3)
      +h3 = K.p2.fst(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(7n))), p3)
      +h4 = span.shift_add(c4, e, base, 23n, 7n, K.p2.snd(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(7n))), p3))
      (h0, (h1, (h2, (h3, h4))))
    case True{} hc1:
      +c0 = Xe.pure.bs(o => Ob.X.mov32(0, 3, o), Xe.pure.mov32(0, 3))
      +c1: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(127), Sd.Byte.from_u32(72)]
      +c2: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(141), Sd.Byte.from_u32(20), Sd.Byte.from_u32(7)]
      +c3: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(129), Sd.Byte.from_u32(250), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(1), Sd.Byte.from_u32(0)]
      +c4: Bs() = [Sd.Byte.from_u32(119), Sd.Byte.from_u32(56)]
      +r0 = Word.add(64n, base, XW.U64.from_nat(13n))
      +r1 = Word.add(64n, base, XW.U64.from_nat(15n))
      +r2 = Word.add(64n, base, XW.U64.from_nat(19n))
      +r3 = Word.add(64n, base, XW.U64.from_nat(23n))
      +t3 = K.app(Word(8n), c3, c4)
      +t2 = K.app(Word(8n), c2, t3)
      +t1 = K.app(Word(8n), c1, t2)
      +p0 = Mc.code_span.split_k(c0, t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0, hc1)
      +h0 = K.p2.fst(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(2n))), p0)
      +hr1 = span.shift_add(t1, e, base, 13n, 2n, K.p2.snd(Mc.CodeSpan(c0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r0), Mc.CodeSpan(t1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r0, XW.U64.from_nat(2n))), p0))
      +p1 = Mc.code_span.split_k(c1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1, hr1)
      +h1 = K.p2.fst(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1)
      +hr2 = span.shift_add(t2, e, base, 15n, 4n, K.p2.snd(Mc.CodeSpan(c1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r1), Mc.CodeSpan(t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r1, XW.U64.from_nat(4n))), p1))
      +p2 = Mc.code_span.split_k(c2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2, hr2)
      +h2 = K.p2.fst(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(4n))), p2)
      +hr3 = span.shift_add(t3, e, base, 19n, 4n, K.p2.snd(Mc.CodeSpan(c2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r2), Mc.CodeSpan(t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r2, XW.U64.from_nat(4n))), p2))
      +p3 = Mc.code_span.split_k(c3, c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3, hr3)
      +h3 = K.p2.fst(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(7n))), p3)
      +h4 = span.shift_add(c4, e, base, 23n, 7n, K.p2.snd(Mc.CodeSpan(c3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), r3), Mc.CodeSpan(c4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, r3, XW.U64.from_nat(7n))), p3))
      (h0, (h1, (h2, (h3, h4))))

def step.grow.chk_fast_fail(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +rs4: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  +e_in_f: {Grow.in_lim(e, p, d) == False{} : Bool},
  +eca: {XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)) == True{} : Bool},
  +erip4: {XE.Regs.rip(rs4) == Word.add(64n, base, XW.U64.from_nat(30n)) : Word(64n)},
  +ersp4: {XE.Regs.get(rs4, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)},
  +erbp4: {XE.Regs.get(rs4, 5) == rbp : Word(64n)},
  +er12_4: {XE.Regs.get(rs4, 12) == St.Heap.va() : Word(64n)},
  +er13_4: {XE.Regs.get(rs4, 13) == St.Flat.va() : Word(64n)},
  +er14_4: {XE.Regs.get(rs4, 14) == St.FnTab.va() : Word(64n)},
  +er15_4: {XE.Regs.get(rs4, 15) == St.Data.va() : Word(64n)},
  +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hs14: XSt.Steps(4n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs4, xb, bits)),
  +h4: Mc.CodeSpan([Sd.Byte.from_u32(119), Sd.Byte.from_u32(56)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(30n))),
  +hc_f: Mc.CodeSpan(Grow.b_fail(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(88n))),
  +hc_e: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(93n)))) ->
  GrowChkOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d):
  +rip5 = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(58n))
  +rs5 = XE.Regs.set_rip(rs4, rip5)
  +hs5 = step.ja_rel8_56.if(True{}, e, rs4, xb, bits, eca, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs4), Word.add(64n, base, XW.U64.from_nat(30n)), erip4) :
      Mc.CodeSpan([Sd.Byte.from_u32(119), Sd.Byte.from_u32(56)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h4))
  +erip5: {XE.Regs.rip(rs5) == Word.add(64n, base, XW.U64.from_nat(88n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5, Word.add(64n, base, XW.U64.from_nat(88n)),
      Mc.regs.rip.set_rip(rs4, rip5),
      Equal.trans(Word(64n), rip5, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(30n)), XW.U64.from_nat(58n)), Word.add(64n, base, XW.U64.from_nat(88n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(58n)), XE.Regs.rip(rs4), Word.add(64n, base, XW.U64.from_nat(30n)), erip4),
        Mc.add.rip.assoc(base, 30n, 58n)))
  +ersp5: {XE.Regs.get(rs5, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 4), XE.Regs.get(rs4, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), St.regs.get.set_rip(rs4, 4, rip5), ersp4)
  +erbp5: {XE.Regs.get(rs5, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 5), XE.Regs.get(rs4, 5), rbp, St.regs.get.set_rip(rs4, 5, rip5), erbp4)
  +er12_5: {XE.Regs.get(rs5, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 12), XE.Regs.get(rs4, 12), St.Heap.va(), St.regs.get.set_rip(rs4, 12, rip5), er12_4)
  +er13_5: {XE.Regs.get(rs5, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 13), XE.Regs.get(rs4, 13), St.Flat.va(), St.regs.get.set_rip(rs4, 13, rip5), er13_4)
  +er14_5: {XE.Regs.get(rs5, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 14), XE.Regs.get(rs4, 14), St.FnTab.va(), St.regs.get.set_rip(rs4, 14, rip5), er14_4)
  +er15_5: {XE.Regs.get(rs5, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 15), XE.Regs.get(rs4, 15), St.Data.va(), St.regs.get.set_rip(rs4, 15, rip5), er15_4)
  +hs15 = XSt.steps.trans(4n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs4, xb, bits), Mc.StateOf(e, rs5, xb, bits), hs14, hs5)
  use_grow_fail(e, rs5, xb, bits, rsp0, rbp, rs0,
    step.grow.fail_block(e, rs5, xb, bits, base, rsp0, rbp, rs0, erip5, ersp5, erbp5, er12_5, er13_5, er14_5, er15_5, hhi, hle, hsav, cs, hc_f, hc_e),
    GrowChkOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d),
    +rs_end => hs_f => erip_end => hp_end => erbx_end => hsl_end =>
      +e_gr_f: {Grow.granted(e, p, d) == False{} : Bool} =
        (%Equal.sym(Bool, Grow.in_lim(e, p, d), False{}, e_in_f) : {Bool.and(_, Ex.Wasm.grants(Env.grows(e))) == False{} : Bool}; {==})
      +e_g2: {Grow.grows_next(e, p, d) == Env.grows(e) : List<&2, Bool>} =
        (%Equal.sym(Bool, Grow.in_lim(e, p, d), False{}, e_in_f) : {Bool.pick(List<&2, Bool>, _, List.drop(&2, Bool, Env.grows(e), 1n), Env.grows(e)) == Env.grows(e) : List<&2, Bool>}; {==})
      +e_env: {Grow.env_next(is_flat, e, p, d) == e : Mc.Env} =
        (%Equal.sym(Bool, Grow.granted(e, p, d), False{}, e_gr_f) : {Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d))) == e : Mc.Env};
         %Equal.sym(List<&2, Bool>, Grow.grows_next(e, p, d), Env.grows(e), e_g2) : {Env.with_grows(e, _) == e : Mc.Env};
         env_with_grows.same(e))
      +e_xb: {Grow.bytes_next(is_flat, e, xb, p, d) == xb : XM.Bytes} =
        (%Equal.sym(Bool, Grow.granted(e, p, d), False{}, e_gr_f) : {Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), xb) == xb : XM.Bytes}; {==})
      +e_res: {Grow.res_u32(e, p, d) == 4294967295 : U32} =
        (%Equal.sym(Bool, Grow.granted(e, p, d), False{}, e_gr_f) : {Bool.pick(U32, _, p, 4294967295) == 4294967295 : U32}; {==})
      +hs_all = XSt.steps.trans(5n, 11n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs5, xb, bits), Mc.StateOf(e, rs_end, xb, bits), hs15, hs_f)
      (16n, (rs_end, (bits, ({==},
        ((%Equal.sym(Mc.Env, Grow.env_next(is_flat, e, p, d), e, e_env) : XSt.Steps(16n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(_, rs_end, Grow.bytes_next(is_flat, e, xb, p, d), bits));
          %Equal.sym(XM.Bytes, Grow.bytes_next(is_flat, e, xb, p, d), xb, e_xb) : XSt.Steps(16n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_end, _, bits)); hs_all),
        (erip_end, (hp_end,
        ((%Equal.sym(U32, Grow.res_u32(e, p, d), 4294967295, e_res) : {XE.Regs.get(rs_end, 3) == H.W64(0, _) : Word(64n)}; erbx_end),
         hsl_end)))))))))

def step.grow.chk_branch(cy: Bool, le65: Bool, +is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +rs4: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  +ecy: {H.carry(p, d) == cy : Bool}, +ele65: {U32.is_le(U32.add(p, d), 65536) == le65 : Bool},
  +hge1_p: {U32.is_ge(p, 1) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +erip4: {XE.Regs.rip(rs4) == Word.add(64n, base, XW.U64.from_nat(30n)) : Word(64n)},
  +erdx4: {XE.Regs.get(rs4, 2) == Word.add(64n, H.W64(0, p), H.W64(0, d)) : Word(64n)},
  +efl4: {XE.Regs.flags(rs4) == XW.Flags.sub(64n, Word.add(64n, H.W64(0, p), H.W64(0, d)), H.W64(0, 65536), Word.sub(64n, Word.add(64n, H.W64(0, p), H.W64(0, d)), H.W64(0, 65536))) : XW.Flags},
  +erbx4: {XE.Regs.get(rs4, 3) == H.W64(0, d) : Word(64n)},
  +ersp4: {XE.Regs.get(rs4, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)},
  +erbp4: {XE.Regs.get(rs4, 5) == rbp : Word(64n)},
  +er12_4: {XE.Regs.get(rs4, 12) == St.Heap.va() : Word(64n)},
  +er13_4: {XE.Regs.get(rs4, 13) == St.Flat.va() : Word(64n)},
  +er14_4: {XE.Regs.get(rs4, 14) == St.FnTab.va() : Word(64n)},
  +er15_4: {XE.Regs.get(rs4, 15) == St.Data.va() : Word(64n)},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hs14: XSt.Steps(4n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs4, xb, bits)),
  +h4: Mc.CodeSpan([Sd.Byte.from_u32(119), Sd.Byte.from_u32(56)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(30n))),
  +hc_sys: Mc.CodeSpan(Grow.b_sys(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(32n))),
  +hc_ok: Mc.CodeSpan(Grow.b_ok(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(67n))),
  +hc_f: Mc.CodeSpan(Grow.b_fail(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(88n))),
  +hc_e: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(93n)))) ->
  GrowChkOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d):
  match cy le65 ecy ele65:
    case True{} _ hcy _:
      +n = U32.add(p, d)
      +sum = Word.add(64n, H.W64(0, p), H.W64(0, d))
      +eca_base: {XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)) == Bool.not(XW.U64.le_u(sum, H.W64(0, 65536))) : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)),
          XW.Cond.holds(XW.Cond.a{}, XW.Flags.sub(64n, sum, H.W64(0, 65536), Word.sub(64n, sum, H.W64(0, 65536)))),
          Bool.not(XW.U64.le_u(sum, H.W64(0, 65536))),
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.a{}, z), XE.Regs.flags(rs4), XW.Flags.sub(64n, sum, H.W64(0, 65536), Word.sub(64n, sum, H.W64(0, 65536))), efl4),
          cond.a.sub(sum, H.W64(0, 65536)))
      +esum = add_w64_0.carry(p, d, hcy)
      +eca: {XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)), Bool.not(XW.U64.le_u(sum, H.W64(0, 65536))), True{}, eca_base,
          (%Equal.sym(Word(64n), sum, H.W64(1, n), esum) : {Bool.not(XW.U64.le_u(_, H.W64(0, 65536))) == True{} : Bool};
           %Equal.sym(Bool, XW.U64.le_u(H.W64(1, n), H.W64(0, 65536)), False{}, u64.le_65536.w64_1(n)) : {Bool.not(_) == True{} : Bool}; {==}))
      +e_in_f: {Grow.in_lim(e, p, d) == False{} : Bool} =
        (%Equal.sym(Bool, U32.is_ge(n, p), False{}, u32.add.ge_false_of_carry(p, d, hcy)) : {Bool.and(_, U32.is_le(n, Ex.Wasm.limit32(Env.pages(e), None{}))) == False{} : Bool}; {==})
      step.grow.chk_fast_fail(is_flat, e, rs, rs4, xb, bits, base, rsp0, rbp, rs0, p, d, e_in_f, eca, erip4, ersp4, erbp4, er12_4, er13_4, er14_4, er15_4, hhi, hle, hsav, cs, hs14, h4, hc_f, hc_e)
    case False{} False{} hnc hgt:
      +n = U32.add(p, d)
      +sum = Word.add(64n, H.W64(0, p), H.W64(0, d))
      +eca_base: {XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)) == Bool.not(XW.U64.le_u(sum, H.W64(0, 65536))) : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)),
          XW.Cond.holds(XW.Cond.a{}, XW.Flags.sub(64n, sum, H.W64(0, 65536), Word.sub(64n, sum, H.W64(0, 65536)))),
          Bool.not(XW.U64.le_u(sum, H.W64(0, 65536))),
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.a{}, z), XE.Regs.flags(rs4), XW.Flags.sub(64n, sum, H.W64(0, 65536), Word.sub(64n, sum, H.W64(0, 65536))), efl4),
          cond.a.sub(sum, H.W64(0, 65536)))
      +esum = In.add_w64_0.nc(p, d, hnc)
      +eca: {XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)), Bool.not(XW.U64.le_u(sum, H.W64(0, 65536))), True{}, eca_base,
          (%Equal.sym(Word(64n), sum, H.W64(0, n), esum) : {Bool.not(XW.U64.le_u(_, H.W64(0, 65536))) == True{} : Bool};
           %Equal.sym(Bool, XW.U64.le_u(H.W64(0, n), H.W64(0, 65536)), U32.is_le(n, 65536), u64.le_65536.w64_0(n)) : {Bool.not(_) == True{} : Bool};
           %Equal.sym(Bool, U32.is_le(n, 65536), False{}, hgt) : {Bool.not(_) == True{} : Bool}; {==}))
      +e_le_f = u32.le_false_of_gt65536(n, Ex.Wasm.limit32(Env.pages(e), None{}), hgt, wasm_limit32.le_65536(Env.pages(e)))
      +e_in_f: {Grow.in_lim(e, p, d) == False{} : Bool} =
        (%Equal.sym(Bool, U32.is_ge(n, p), True{}, u32.add.ge_true_of_no_carry(p, d, hnc)) : {Bool.and(_, U32.is_le(n, Ex.Wasm.limit32(Env.pages(e), None{}))) == False{} : Bool}; e_le_f)
      step.grow.chk_fast_fail(is_flat, e, rs, rs4, xb, bits, base, rsp0, rbp, rs0, p, d, e_in_f, eca, erip4, ersp4, erbp4, er12_4, er13_4, er14_4, er15_4, hhi, hle, hsav, cs, hs14, h4, hc_f, hc_e)
    case False{} True{} hnc hle65:
      +n = U32.add(p, d)
      +sum = Word.add(64n, H.W64(0, p), H.W64(0, d))
      +eca_base: {XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)) == Bool.not(XW.U64.le_u(sum, H.W64(0, 65536))) : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)),
          XW.Cond.holds(XW.Cond.a{}, XW.Flags.sub(64n, sum, H.W64(0, 65536), Word.sub(64n, sum, H.W64(0, 65536)))),
          Bool.not(XW.U64.le_u(sum, H.W64(0, 65536))),
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.a{}, z), XE.Regs.flags(rs4), XW.Flags.sub(64n, sum, H.W64(0, 65536), Word.sub(64n, sum, H.W64(0, 65536))), efl4),
          cond.a.sub(sum, H.W64(0, 65536)))
      +esum = In.add_w64_0.nc(p, d, hnc)
      +eca: {XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)) == False{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.a{}, XE.Regs.flags(rs4)), Bool.not(XW.U64.le_u(sum, H.W64(0, 65536))), False{}, eca_base,
          (%Equal.sym(Word(64n), sum, H.W64(0, n), esum) : {Bool.not(XW.U64.le_u(_, H.W64(0, 65536))) == False{} : Bool};
           %Equal.sym(Bool, XW.U64.le_u(H.W64(0, n), H.W64(0, 65536)), U32.is_le(n, 65536), u64.le_65536.w64_0(n)) : {Bool.not(_) == False{} : Bool};
           %Equal.sym(Bool, U32.is_le(n, 65536), True{}, hle65) : {Bool.not(_) == False{} : Bool}; {==}))
      # Step 5: ja +56 NOT taken (2B: 30 -> 32)
      +rip5 = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(2n))
      +rs5 = XE.Regs.set_rip(rs4, rip5)
      +hs5 = step.ja_rel8_56.if(False{}, e, rs4, xb, bits, eca, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs4), Word.add(64n, base, XW.U64.from_nat(30n)), erip4) :
          Mc.CodeSpan([Sd.Byte.from_u32(119), Sd.Byte.from_u32(56)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h4))
      +erip5: {XE.Regs.rip(rs5) == Word.add(64n, base, XW.U64.from_nat(32n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5, Word.add(64n, base, XW.U64.from_nat(32n)),
          Mc.regs.rip.set_rip(rs4, rip5),
          Equal.trans(Word(64n), rip5, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(30n)), XW.U64.from_nat(2n)), Word.add(64n, base, XW.U64.from_nat(32n)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs4), Word.add(64n, base, XW.U64.from_nat(30n)), erip4),
            Mc.add.rip.assoc(base, 30n, 2n)))
      +erdx5: {XE.Regs.get(rs5, 2) == H.W64(0, n) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs5, 2), XE.Regs.get(rs4, 2), H.W64(0, n), St.regs.get.set_rip(rs4, 2, rip5),
          Equal.trans(Word(64n), XE.Regs.get(rs4, 2), sum, H.W64(0, n), erdx4, esum))
      +erbx5: {XE.Regs.get(rs5, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 3), XE.Regs.get(rs4, 3), H.W64(0, d), St.regs.get.set_rip(rs4, 3, rip5), erbx4)
      +ersp5: {XE.Regs.get(rs5, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 4), XE.Regs.get(rs4, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), St.regs.get.set_rip(rs4, 4, rip5), ersp4)
      +erbp5: {XE.Regs.get(rs5, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 5), XE.Regs.get(rs4, 5), rbp, St.regs.get.set_rip(rs4, 5, rip5), erbp4)
      +er12_5: {XE.Regs.get(rs5, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 12), XE.Regs.get(rs4, 12), St.Heap.va(), St.regs.get.set_rip(rs4, 12, rip5), er12_4)
      +er13_5: {XE.Regs.get(rs5, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 13), XE.Regs.get(rs4, 13), St.Flat.va(), St.regs.get.set_rip(rs4, 13, rip5), er13_4)
      +er14_5: {XE.Regs.get(rs5, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 14), XE.Regs.get(rs4, 14), St.FnTab.va(), St.regs.get.set_rip(rs4, 14, rip5), er14_4)
      +er15_5: {XE.Regs.get(rs5, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs5, 15), XE.Regs.get(rs4, 15), St.Data.va(), St.regs.get.set_rip(rs4, 15, rip5), er15_4)
      +hs15 = XSt.steps.trans(4n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs4, xb, bits), Mc.StateOf(e, rs5, xb, bits), hs14, hs5)
      use_grow_sys(is_flat, e, rs5, xb, bits, rsp0, rbp, rs0, p, d,
        step.grow.sys_block(is_flat, e, rs5, xb, bits, base, rsp0, rbp, rs0, p, d, hnc, hge1_p, hle65, hbss, erip5, erdx5, erbx5, ersp5, erbp5, er12_5, er13_5, er14_5, er15_5, hp_mem, hal, hhi, hle, hsav, cs, hc_sys, hc_ok, hc_f, hc_e),
        GrowChkOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d),
        +ks => +rs_end => +bits2 => hle_ks => hs_sys => erip_end => hp_end => erbx_end => hsl_end =>
          (Nat.add(5n, ks), (rs_end, (bits2,
            (Op.nat.le.add(5n, 5n, ks, 26n, {==}, hle_ks),
            (XSt.steps.trans(5n, ks, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs5, xb, bits), Mc.StateOf(Grow.env_next(is_flat, e, p, d), rs_end, Grow.bytes_next(is_flat, e, xb, p, d), bits2), hs15, hs_sys),
            (erip_end, (hp_end, (erbx_end, hsl_end)))))))))

def step.grow.chk_block.go(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  +hge1_p: {U32.is_ge(p, 1) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +erip: {XE.Regs.rip(rs) == Word.add(64n, base, XW.U64.from_nat(13n)) : Word(64n)},
  +erbx: {XE.Regs.get(rs, 3) == H.W64(0, d) : Word(64n)},
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)},
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hsp: GrowChkSpan(is_flat, e, base),
  +hc_sys: Mc.CodeSpan(Grow.b_sys(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(32n))),
  +hc_ok: Mc.CodeSpan(Grow.b_ok(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(67n))),
  +hc_f: Mc.CodeSpan(Grow.b_fail(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(88n))),
  +hc_e: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(93n)))) ->
  GrowChkOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d):
  (h0, (h1, (h2, (h3, h4)))) = hsp
  +off = Bool.pick(U32, is_flat, 72, 64)
  # Step 1: mov eax, ebx (2B: 13 -> 15)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(2n))
  +d_z = XW.U64.zext32(XE.Regs.get(rs, 3))
  +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), 0, d_z)
  +hs1 = Mc.step.mov32(e, rs, xb, bits, 0, 3, {==}, {==}, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs), Word.add(64n, base, XW.U64.from_nat(13n)), erip) :
      Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov32(0, 3, o), Xe.pure.mov32(0, 3)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h0))
  +erip1: {XE.Regs.rip(rs1) == Word.add(64n, base, XW.U64.from_nat(15n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1, Word.add(64n, base, XW.U64.from_nat(15n)),
      rip.set_rip_set(rs, rip1, 0, d_z, {==}),
      Equal.trans(Word(64n), rip1, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(13n)), XW.U64.from_nat(2n)), Word.add(64n, base, XW.U64.from_nat(15n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs), Word.add(64n, base, XW.U64.from_nat(13n)), erip),
        Mc.add.rip.assoc(base, 13n, 2n)))
  +erax1: {XE.Regs.get(rs1, 0) == H.W64(0, d) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 0), d_z, H.W64(0, d), St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), 0, d_z, {==}),
      Equal.trans(Word(64n), d_z, XW.U64.zext32(H.W64(0, d)), H.W64(0, d), Equal.cong(Word(64n), Word(64n), z => XW.U64.zext32(z), XE.Regs.get(rs, 3), H.W64(0, d), erbx), In.zext32.w64_0(d)))
  +erbx1: {XE.Regs.get(rs1, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 3), XE.Regs.get(rs, 3), H.W64(0, d), get_other.set_rip_set(rs, rip1, 0, d_z, 3, {==}, {==}, {==}), erbx)
  +ersp1: {XE.Regs.get(rs1, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_set(rs, rip1, 0, d_z, 4, {==}, {==}, {==}), ersp)
  +erbp1: {XE.Regs.get(rs1, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), rbp, get_other.set_rip_set(rs, rip1, 0, d_z, 5, {==}, {==}, {==}), erbp)
  +er12_1: {XE.Regs.get(rs1, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.Heap.va(), get_other.set_rip_set(rs, rip1, 0, d_z, 12, {==}, {==}, {==}), er12)
  +er13_1: {XE.Regs.get(rs1, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), St.Flat.va(), get_other.set_rip_set(rs, rip1, 0, d_z, 13, {==}, {==}, {==}), er13)
  +er14_1: {XE.Regs.get(rs1, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), get_other.set_rip_set(rs, rip1, 0, d_z, 14, {==}, {==}, {==}), er14)
  +er15_1: {XE.Regs.get(rs1, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), get_other.set_rip_set(rs, rip1, 0, d_z, 15, {==}, {==}, {==}), er15)
  # Step 2: mov rdi, [r15+64/72] (4B: 15 -> 19)
  +rip2 = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(4n))
  +p_val = St.Bytes.load64(xb, H.W64(256, off))
  +rs2 = XE.Regs.set(XE.Regs.set_rip(rs1, rip2), 7, p_val)
  +hs2 = step.load_rdi_r15(is_flat, e, rs1, xb, bits, er15_1, hbss, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), Word.add(64n, base, XW.U64.from_nat(15n)), erip1) :
      Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(127), Sd.Byte.from_u32(off)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h1))
  +erip2: {XE.Regs.rip(rs2) == Word.add(64n, base, XW.U64.from_nat(19n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, Word.add(64n, base, XW.U64.from_nat(19n)),
      rip.set_rip_set(rs1, rip2, 7, p_val, {==}),
      Equal.trans(Word(64n), rip2, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(15n)), XW.U64.from_nat(4n)), Word.add(64n, base, XW.U64.from_nat(19n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs1), Word.add(64n, base, XW.U64.from_nat(15n)), erip1),
        Mc.add.rip.assoc(base, 15n, 4n)))
  +erax2: {XE.Regs.get(rs2, 0) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 0), XE.Regs.get(rs1, 0), H.W64(0, d), get_other.set_rip_set(rs1, rip2, 7, p_val, 0, {==}, {==}, {==}), erax1)
  +erdi2: {XE.Regs.get(rs2, 7) == H.W64(0, p) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 7), p_val, H.W64(0, p), St.regs.get.set.eq(XE.Regs.set_rip(rs1, rip2), 7, p_val, {==}), hp_mem)
  +erbx2: {XE.Regs.get(rs2, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 3), XE.Regs.get(rs1, 3), H.W64(0, d), get_other.set_rip_set(rs1, rip2, 7, p_val, 3, {==}, {==}, {==}), erbx1)
  +ersp2: {XE.Regs.get(rs2, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 4), XE.Regs.get(rs1, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_set(rs1, rip2, 7, p_val, 4, {==}, {==}, {==}), ersp1)
  +erbp2: {XE.Regs.get(rs2, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), rbp, get_other.set_rip_set(rs1, rip2, 7, p_val, 5, {==}, {==}, {==}), erbp1)
  +er12_2: {XE.Regs.get(rs2, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), St.Heap.va(), get_other.set_rip_set(rs1, rip2, 7, p_val, 12, {==}, {==}, {==}), er12_1)
  +er13_2: {XE.Regs.get(rs2, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), St.Flat.va(), get_other.set_rip_set(rs1, rip2, 7, p_val, 13, {==}, {==}, {==}), er13_1)
  +er14_2: {XE.Regs.get(rs2, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), St.FnTab.va(), get_other.set_rip_set(rs1, rip2, 7, p_val, 14, {==}, {==}, {==}), er14_1)
  +er15_2: {XE.Regs.get(rs2, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), St.Data.va(), get_other.set_rip_set(rs1, rip2, 7, p_val, 15, {==}, {==}, {==}), er15_1)
  # Step 3: lea rdx, [rdi + rax*1] (4B: 19 -> 23)
  +rip3 = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(4n))
  +sum3 = Word.add(64n, XE.Regs.get(rs2, 7), XE.Regs.get(rs2, 0))
  +rs3 = XE.Regs.set(XE.Regs.set_rip(rs2, rip3), 2, sum3)
  +hs3 = step.lea_rdx_rdi_rax(e, rs2, xb, bits, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, base, XW.U64.from_nat(19n)), erip2) :
      Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(141), Sd.Byte.from_u32(20), Sd.Byte.from_u32(7)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h2))
  +erip3: {XE.Regs.rip(rs3) == Word.add(64n, base, XW.U64.from_nat(23n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3, Word.add(64n, base, XW.U64.from_nat(23n)),
      rip.set_rip_set(rs2, rip3, 2, sum3, {==}),
      Equal.trans(Word(64n), rip3, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(19n)), XW.U64.from_nat(4n)), Word.add(64n, base, XW.U64.from_nat(23n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs2), Word.add(64n, base, XW.U64.from_nat(19n)), erip2),
        Mc.add.rip.assoc(base, 19n, 4n)))
  +erdx3: {XE.Regs.get(rs3, 2) == Word.add(64n, H.W64(0, p), H.W64(0, d)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3, 2), sum3, Word.add(64n, H.W64(0, p), H.W64(0, d)),
      St.regs.get.set.eq(XE.Regs.set_rip(rs2, rip3), 2, sum3, {==}),
      (%Equal.sym(Word(64n), XE.Regs.get(rs2, 7), H.W64(0, p), erdi2) : {Word.add(64n, _, XE.Regs.get(rs2, 0)) == Word.add(64n, H.W64(0, p), H.W64(0, d)) : Word(64n)};
       %Equal.sym(Word(64n), XE.Regs.get(rs2, 0), H.W64(0, d), erax2) : {Word.add(64n, H.W64(0, p), _) == Word.add(64n, H.W64(0, p), H.W64(0, d)) : Word(64n)}; {==}))
  +erbx3: {XE.Regs.get(rs3, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 3), XE.Regs.get(rs2, 3), H.W64(0, d), get_other.set_rip_set(rs2, rip3, 2, sum3, 3, {==}, {==}, {==}), erbx2)
  +ersp3: {XE.Regs.get(rs3, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 4), XE.Regs.get(rs2, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)), get_other.set_rip_set(rs2, rip3, 2, sum3, 4, {==}, {==}, {==}), ersp2)
  +erbp3: {XE.Regs.get(rs3, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), rbp, get_other.set_rip_set(rs2, rip3, 2, sum3, 5, {==}, {==}, {==}), erbp2)
  +er12_3: {XE.Regs.get(rs3, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 12), XE.Regs.get(rs2, 12), St.Heap.va(), get_other.set_rip_set(rs2, rip3, 2, sum3, 12, {==}, {==}, {==}), er12_2)
  +er13_3: {XE.Regs.get(rs3, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 13), XE.Regs.get(rs2, 13), St.Flat.va(), get_other.set_rip_set(rs2, rip3, 2, sum3, 13, {==}, {==}, {==}), er13_2)
  +er14_3: {XE.Regs.get(rs3, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), St.FnTab.va(), get_other.set_rip_set(rs2, rip3, 2, sum3, 14, {==}, {==}, {==}), er14_2)
  +er15_3: {XE.Regs.get(rs3, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), St.Data.va(), get_other.set_rip_set(rs2, rip3, 2, sum3, 15, {==}, {==}, {==}), er15_2)
  # Step 4: cmp rdx, 65536 (7B: 23 -> 30)
  +rip4 = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(7n))
  +fl4 = XW.Flags.sub(64n, XE.Regs.get(rs3, 2), H.W64(0, 65536), Word.sub(64n, XE.Regs.get(rs3, 2), H.W64(0, 65536)))
  +rs4 = XE.Regs.set_flags(XE.Regs.set_rip(rs3, rip4), fl4)
  +hs4 = step.cmp_rdx_65536(e, rs3, xb, bits, cs,
    (%Equal.sym(Word(64n), XE.Regs.rip(rs3), Word.add(64n, base, XW.U64.from_nat(23n)), erip3) :
      Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(129), Sd.Byte.from_u32(250), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(1), Sd.Byte.from_u32(0)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h3))
  +erip4: {XE.Regs.rip(rs4) == Word.add(64n, base, XW.U64.from_nat(30n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4, Word.add(64n, base, XW.U64.from_nat(30n)),
      Equal.trans(Word(64n), XE.Regs.rip(rs4), XE.Regs.rip(XE.Regs.set_rip(rs3, rip4)), rip4, St.regs.rip.set_flags(XE.Regs.set_rip(rs3, rip4), fl4), Mc.regs.rip.set_rip(rs3, rip4)),
      Equal.trans(Word(64n), rip4, Word.add(64n, Word.add(64n, base, XW.U64.from_nat(23n)), XW.U64.from_nat(7n)), Word.add(64n, base, XW.U64.from_nat(30n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(7n)), XE.Regs.rip(rs3), Word.add(64n, base, XW.U64.from_nat(23n)), erip3),
        Mc.add.rip.assoc(base, 23n, 7n)))
  +erdx4: {XE.Regs.get(rs4, 2) == Word.add(64n, H.W64(0, p), H.W64(0, d)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 2), XE.Regs.get(rs3, 2), Word.add(64n, H.W64(0, p), H.W64(0, d)),
      Equal.trans(Word(64n), XE.Regs.get(rs4, 2), XE.Regs.get(XE.Regs.set_rip(rs3, rip4), 2), XE.Regs.get(rs3, 2), St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4), 2, fl4), St.regs.get.set_rip(rs3, 2, rip4)), erdx3)
  +efl4: {XE.Regs.flags(rs4) == XW.Flags.sub(64n, Word.add(64n, H.W64(0, p), H.W64(0, d)), H.W64(0, 65536), Word.sub(64n, Word.add(64n, H.W64(0, p), H.W64(0, d)), H.W64(0, 65536))) : XW.Flags} =
    Equal.trans(XW.Flags, XE.Regs.flags(rs4), fl4,
      XW.Flags.sub(64n, Word.add(64n, H.W64(0, p), H.W64(0, d)), H.W64(0, 65536), Word.sub(64n, Word.add(64n, H.W64(0, p), H.W64(0, d)), H.W64(0, 65536))),
      Op.regs.flags.set_flags(XE.Regs.set_rip(rs3, rip4), fl4),
      Equal.cong(Word(64n), XW.Flags, z => XW.Flags.sub(64n, z, H.W64(0, 65536), Word.sub(64n, z, H.W64(0, 65536))), XE.Regs.get(rs3, 2), Word.add(64n, H.W64(0, p), H.W64(0, d)), erdx3))
  +erbx4: {XE.Regs.get(rs4, 3) == H.W64(0, d) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 3), XE.Regs.get(rs3, 3), H.W64(0, d),
      Equal.trans(Word(64n), XE.Regs.get(rs4, 3), XE.Regs.get(XE.Regs.set_rip(rs3, rip4), 3), XE.Regs.get(rs3, 3), St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4), 3, fl4), St.regs.get.set_rip(rs3, 3, rip4)), erbx3)
  +ersp4: {XE.Regs.get(rs4, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 4), XE.Regs.get(rs3, 4), Word.sub(64n, rsp0, XW.U64.from_nat(72n)),
      Equal.trans(Word(64n), XE.Regs.get(rs4, 4), XE.Regs.get(XE.Regs.set_rip(rs3, rip4), 4), XE.Regs.get(rs3, 4), St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4), 4, fl4), St.regs.get.set_rip(rs3, 4, rip4)), ersp3)
  +erbp4: {XE.Regs.get(rs4, 5) == rbp : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(rs3, 5), rbp,
      Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(XE.Regs.set_rip(rs3, rip4), 5), XE.Regs.get(rs3, 5), St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4), 5, fl4), St.regs.get.set_rip(rs3, 5, rip4)), erbp3)
  +er12_4: {XE.Regs.get(rs4, 12) == St.Heap.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(rs3, 12), St.Heap.va(),
      Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(XE.Regs.set_rip(rs3, rip4), 12), XE.Regs.get(rs3, 12), St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4), 12, fl4), St.regs.get.set_rip(rs3, 12, rip4)), er12_3)
  +er13_4: {XE.Regs.get(rs4, 13) == St.Flat.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(rs3, 13), St.Flat.va(),
      Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(XE.Regs.set_rip(rs3, rip4), 13), XE.Regs.get(rs3, 13), St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4), 13, fl4), St.regs.get.set_rip(rs3, 13, rip4)), er13_3)
  +er14_4: {XE.Regs.get(rs4, 14) == St.FnTab.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(rs3, 14), St.FnTab.va(),
      Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(XE.Regs.set_rip(rs3, rip4), 14), XE.Regs.get(rs3, 14), St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4), 14, fl4), St.regs.get.set_rip(rs3, 14, rip4)), er14_3)
  +er15_4: {XE.Regs.get(rs4, 15) == St.Data.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(rs3, 15), St.Data.va(),
      Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(XE.Regs.set_rip(rs3, rip4), 15), XE.Regs.get(rs3, 15), St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4), 15, fl4), St.regs.get.set_rip(rs3, 15, rip4)), er15_3)
  +hs12 = XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2)
  +hs13 = XSt.steps.trans(2n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), Mc.StateOf(e, rs3, xb, bits), hs12, hs3)
  +hs14 = XSt.steps.trans(3n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs3, xb, bits), Mc.StateOf(e, rs4, xb, bits), hs13, hs4)
  step.grow.chk_branch(H.carry(p, d), U32.is_le(U32.add(p, d), 65536), is_flat, e, rs, rs4, xb, bits, base, rsp0, rbp, rs0, p, d,
    {==}, {==}, hge1_p, hbss, erip4, erdx4, efl4, erbx4, ersp4, erbp4, er12_4, er13_4, er14_4, er15_4, hp_mem, hal, hhi, hle, hsav, cs, hs14, h4, hc_sys, hc_ok, hc_f, hc_e)

def step.grow.chk_block(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  +hge1_p: {U32.is_ge(p, 1) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +erip: {XE.Regs.rip(rs) == Word.add(64n, base, XW.U64.from_nat(13n)) : Word(64n)},
  +erbx: {XE.Regs.get(rs, 3) == H.W64(0, d) : Word(64n)},
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(72n)) : Word(64n)},
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: SavedRev(xb, rsp0, 0n, GrowRegs.pop(), rs0), +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc_chk: Mc.CodeSpan(Grow.b_chk(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(13n))),
  +hc_sys: Mc.CodeSpan(Grow.b_sys(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(32n))),
  +hc_ok: Mc.CodeSpan(Grow.b_ok(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(67n))),
  +hc_f: Mc.CodeSpan(Grow.b_fail(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(88n))),
  +hc_e: Mc.CodeSpan(GrowEpi.bs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, base, XW.U64.from_nat(93n)))) ->
  GrowChkOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d):
  step.grow.chk_block.go(is_flat, e, rs, xb, bits, base, rsp0, rbp, rs0, p, d, hge1_p, hbss, erip, erbx, ersp, erbp, er12, er13, er14, er15, hp_mem, hal, hhi, hle, hsav, cs, split.b_chk(is_flat, e, base, hc_chk), hc_sys, hc_ok, hc_f, hc_e)

# Full __grow / __flat_grow stub theorem
def GrowStubOk(+is_flat: Bool, +e: Mc.Env, +rs0: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +p: U32, +d: U32) -> Data:
  +e2 = Grow.env_next(is_flat, e, p, d)
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb_p =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 40n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs0, xb, bits), Mc.StateOf(e2, rs2, Grow.bytes_next(is_flat, e, xb_p, p, d), bits2)),
    K.P2({XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp0, rbp),
    K.P2({XE.Regs.get(rs2, 3) == H.W64(0, Grow.res_u32(e, p, d)) : Word(64n)},
    K.P2(Op.SlotRegsEx(rs0, rs2, 3),
         Op.BelowEq(xb, xb_p, Word.sub(64n, rsp0, XW.U64.from_nat(8n))))))))))>>>>

def use_grow_chk(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +rs0: XE.Regs, +p: U32, +d: U32,
  q: GrowChkOk(is_flat, e, rs, xb, bits, rsp0, rbp, rs0, p, d), A: Type,
  f: @+k: Nat -> @+rs2: XE.Regs -> @+bits2: List<&2, Bool> ->
    {Nat.is_le(k, 31n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Grow.env_next(is_flat, e, p, d), rs2, Grow.bytes_next(is_flat, e, xb, p, d), bits2)) ->
    {XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp0, rbp) ->
    {XE.Regs.get(rs2, 3) == H.W64(0, Grow.res_u32(e, p, d)) : Word(64n)} ->
    Op.SlotRegsEx(rs0, rs2, 3) -> A) -> A:
  (+k, (+rs2, (+bits2, (hle, (hs, (erip, (hp, (erbx, hsl)))))))) = q
  f(k, rs2, bits2, hle, hs, erip, hp, erbx, hsl)

def step.grow_stub.go(+is_flat: Bool, +e: Mc.Env, +rs0: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +p: U32, +d: U32,
  +hge1_p: {U32.is_ge(p, 1) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +erip0: {XE.Regs.rip(rs0) == base : Word(64n)},
  +erbx0: {XE.Regs.get(rs0, 3) == H.W64(0, d) : Word(64n)},
  +hp0: Iv.PinnedRegs(rs0, rsp0, rbp),
  +hp_mem0: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hsp: GrowSpan(is_flat, e, base)) ->
  GrowStubOk(is_flat, e, rs0, xb, bits, rsp0, rbp, p, d):
  (+ersp0, (+erbp0, (+er12_0, (+er13_0, (+er14_0, +er15_0))))) = hp0
  (h_push, (h_chk, (h_sys, (h_ok, (h_fail, h_epi))))) = hsp
  +ersp0_sub: {XE.Regs.get(rs0, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(0n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs0, 4), rsp0, Word.sub(64n, rsp0, Word.zero(64n)),
      ersp0, Equal.sym(Word(64n), Word.sub(64n, rsp0, Word.zero(64n)), rsp0, W.sbc.zero(64n, rsp0)))
  +hregs: RegsOk(GrowRegs.push()) =
    (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))
  +h_push0: Mc.CodeSpan(PushRegs.bs(GrowRegs.push()), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs0)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs0), base, erip0) : Mc.CodeSpan(PushRegs.bs(GrowRegs.push()), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); h_push)
  use_push_all(e, rs0, xb, bits, rsp0, 0n, GrowRegs.push(),
    step.push_all(GrowRegs.push(), e, rs0, xb, bits, rsp0, 0n, ersp0_sub, hal, hhi, hle, ({==}, ({==}, {==})), {==}, hregs, cs, h_push0),
    GrowStubOk(is_flat, e, rs0, xb, bits, rsp0, rbp, p, d),
    +rs1 => +xb_p => hs_p => erip1_raw => ersp1 => _ => +hb_p => hsav_p => +eget1 =>
      +erip1: {XE.Regs.rip(rs1) == Word.add(64n, base, XW.U64.from_nat(13n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(13n)), Word.add(64n, base, XW.U64.from_nat(13n)),
          erip1_raw, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(13n)), XE.Regs.rip(rs0), base, erip0))
      +erbx1: {XE.Regs.get(rs1, 3) == H.W64(0, d) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 3), XE.Regs.get(rs0, 3), H.W64(0, d), regs15.r3(rs1, rs0, eget1), erbx0)
      +erbp1: {XE.Regs.get(rs1, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs0, 5), rbp, regs15.r5(rs1, rs0, eget1), erbp0)
      +er12_1: {XE.Regs.get(rs1, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs0, 12), St.Heap.va(), regs15.r12(rs1, rs0, eget1), er12_0)
      +er13_1: {XE.Regs.get(rs1, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs0, 13), St.Flat.va(), regs15.r13(rs1, rs0, eget1), er13_0)
      +er14_1: {XE.Regs.get(rs1, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs0, 14), St.FnTab.va(), regs15.r14(rs1, rs0, eget1), er14_0)
      +er15_1: {XE.Regs.get(rs1, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs0, 15), St.Data.va(), regs15.r15(rs1, rs0, eget1), er15_0)
      +cs1 = Op.below.code_same(xb, xb_p, Mc.Env.m0(e), Word.sub(64n, rsp0, XW.U64.from_nat(8n)), cs, hb_p)
      +hp_mem1: {St.Bytes.load64(xb_p, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)} =
        Equal.trans(Word(64n), St.Bytes.load64(xb_p, H.W64(256, Bool.pick(U32, is_flat, 72, 64))),
          St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))), H.W64(0, p),
          below.load64_data(xb, xb_p, Bool.pick(U32, is_flat, 72, 64), Word.sub(64n, rsp0, XW.U64.from_nat(8n)), grow_off_al8(is_flat), hb_p), hp_mem0)
      +hsav_rev = saved_at_to_rev9(xb_p, rsp0, rs0, hsav_p)
      use_grow_chk(is_flat, e, rs1, xb_p, bits, rsp0, rbp, rs0, p, d,
        step.grow.chk_block(is_flat, e, rs1, xb_p, bits, base, rsp0, rbp, rs0, p, d, hge1_p, hbss, erip1, erbx1, ersp1, erbp1, er12_1, er13_1, er14_1, er15_1, hp_mem1, hal, hhi, hle, hsav_rev, cs1, h_chk, h_sys, h_ok, h_fail, h_epi),
        GrowStubOk(is_flat, e, rs0, xb, bits, rsp0, rbp, p, d),
        +kc => +rs2 => +bits2 => hle_kc => hs_chk => erip2 => hp2 => erbx2 => hsl2 =>
          (Nat.add(9n, kc), (rs2, (xb_p, (bits2,
            ({==},
            (Op.nat.le.add(9n, 9n, kc, 31n, {==}, hle_kc),
            (XSt.steps.trans(9n, kc, Mc.StateOf(e, rs0, xb, bits), Mc.StateOf(e, rs1, xb_p, bits), Mc.StateOf(Grow.env_next(is_flat, e, p, d), rs2, Grow.bytes_next(is_flat, e, xb_p, p, d), bits2), hs_p, hs_chk),
            (erip2, (hp2, (erbx2, (hsl2, hb_p)))))))))))))

def step.grow_stub(+is_flat: Bool, +e: Mc.Env, +rs0: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: Word(64n), +rsp0: Word(64n), +rbp: Word(64n), +p: U32, +d: U32,
  +hge1_p: {U32.is_ge(p, 1) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +erip0: {XE.Regs.rip(rs0) == base : Word(64n)},
  +erbx0: {XE.Regs.get(rs0, 3) == H.W64(0, d) : Word(64n)},
  +hp0: Iv.PinnedRegs(rs0, rsp0, rbp),
  +hp_mem0: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Grow.bytes(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), base)) ->
  GrowStubOk(is_flat, e, rs0, xb, bits, rsp0, rbp, p, d):
  step.grow_stub.go(is_flat, e, rs0, xb, bits, base, rsp0, rbp, p, d, hge1_p, hbss, erip0, erbx0, hp0, hp_mem0, hal, hhi, hle, cs, grow_span.of_bytes(is_flat, e, base, hc))
# ---------------------------------------------------------------------------
# 2D Part 3: Grow.bytes_next / GrowBytesRel preservation & step.instr.grow_gen
# ---------------------------------------------------------------------------

def grow_env.code_span.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32, +bs: Bs(), +va: Word(64n),
  +egr: {Grow.granted(e, p, d) == gr : Bool},
  hc: Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), va)) ->
  Mc.CodeSpan(bs, Mc.Env.bss(Grow.env_next(is_flat, e, p, d)), Mc.Env.lo(Grow.env_next(is_flat, e, p, d)),
    Mc.Env.hi(Grow.env_next(is_flat, e, p, d)), Mc.Env.m0(Grow.env_next(is_flat, e, p, d)), va):
  match gr:
    case True{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), True{}, egr) :
        Mc.CodeSpan(bs, Mc.Env.bss(Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d)))),
          Mc.Env.lo(Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d)))),
          Mc.Env.hi(Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d)))),
          Mc.Env.m0(Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d)))), va)
      env_with_grow.code_span(bs, e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d), va, hc)
    case False{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), False{}, egr) :
        Mc.CodeSpan(bs, Mc.Env.bss(Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d)))),
          Mc.Env.lo(Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d)))),
          Mc.Env.hi(Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d)))),
          Mc.Env.m0(Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d)))), va)
      env_with_grows.code_span(bs, e, Grow.grows_next(e, p, d), va, hc)

def grow_env.code_span(+is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32, +bs: Bs(), +va: Word(64n),
  hc: Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), va)) ->
  Mc.CodeSpan(bs, Mc.Env.bss(Grow.env_next(is_flat, e, p, d)), Mc.Env.lo(Grow.env_next(is_flat, e, p, d)),
    Mc.Env.hi(Grow.env_next(is_flat, e, p, d)), Mc.Env.m0(Grow.env_next(is_flat, e, p, d)), va):
  grow_env.code_span.if(Grow.granted(e, p, d), is_flat, e, p, d, bs, va, {==}, hc)

def grow_env.m0.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32,
  +egr: {Grow.granted(e, p, d) == gr : Bool}) ->
  {Mc.Env.m0(Grow.env_next(is_flat, e, p, d)) == Mc.Env.m0(e) : XM.Bytes}:
  match gr:
    case True{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), True{}, egr) :
        {Mc.Env.m0(Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d)))) == Mc.Env.m0(e) : XM.Bytes}
      env_with_grow.m0(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d))
    case False{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), False{}, egr) :
        {Mc.Env.m0(Bool.pick(Mc.Env, _, Env.with_grow(e, is_flat, H.W64(0, U32.add(p, d)), Grow.grows_next(e, p, d)), Env.with_grows(e, Grow.grows_next(e, p, d)))) == Mc.Env.m0(e) : XM.Bytes}
      env_with_grows.m0(e, Grow.grows_next(e, p, d))

def grow_env.m0(+is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32) ->
  {Mc.Env.m0(Grow.env_next(is_flat, e, p, d)) == Mc.Env.m0(e) : XM.Bytes}:
  grow_env.m0.if(Grow.granted(e, p, d), is_flat, e, p, d, {==})

def grow_bytes.code_same.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +egr: {Grow.granted(e, p, d) == gr : Bool},
  cs: St.CodeSame(xb, Mc.Env.m0(e))) ->
  St.CodeSame(Grow.bytes_next(is_flat, e, xb, p, d), Mc.Env.m0(e)):
  match gr:
    case True{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), True{}, egr) :
        St.CodeSame(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), xb), Mc.Env.m0(e))
      Iv.code_same.store64.no_carry(xb, Mc.Env.m0(e), 256, Bool.pick(U32, is_flat, 72, 64), H.W64(0, U32.add(p, d)), cs, grow_off_nc7(is_flat), {==})
    case False{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), False{}, egr) :
        St.CodeSame(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), xb), Mc.Env.m0(e))
      cs

def grow_bytes.code_same(+is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  cs: St.CodeSame(xb, Mc.Env.m0(e))) ->
  St.CodeSame(Grow.bytes_next(is_flat, e, xb, p, d), Mc.Env.m0(Grow.env_next(is_flat, e, p, d))):
  %Equal.sym(XM.Bytes, Mc.Env.m0(Grow.env_next(is_flat, e, p, d)), Mc.Env.m0(e), grow_env.m0(is_flat, e, p, d)) :
    St.CodeSame(Grow.bytes_next(is_flat, e, xb, p, d), _)
  grow_bytes.code_same.if(Grow.granted(e, p, d), is_flat, e, xb, p, d, {==}, cs)

def grow_bytes.mem_bytes.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +hi_base: U32, +wbytes: WmM.Wasm.Bytes,
  +egr: {Grow.granted(e, p, d) == gr : Bool},
  +hne: {U32.is_eq(256, hi_base) == False{} : Bool},
  mb: St.MemBytes(xb, hi_base, wbytes)) ->
  St.MemBytes(Grow.bytes_next(is_flat, e, xb, p, d), hi_base, wbytes):
  match gr:
    case True{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), True{}, egr) :
        St.MemBytes(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), xb), hi_base, wbytes)
      Iv.mem_bytes.store64.no_carry_other(xb, 256, Bool.pick(U32, is_flat, 72, 64), hi_base, wbytes, H.W64(0, U32.add(p, d)), mb, grow_off_nc7(is_flat), hne)
    case False{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), False{}, egr) :
        St.MemBytes(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), xb), hi_base, wbytes)
      mb

def grow_bytes.mem_bytes(+is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +hi_base: U32, +wbytes: WmM.Wasm.Bytes,
  +hne: {U32.is_eq(256, hi_base) == False{} : Bool},
  mb: St.MemBytes(xb, hi_base, wbytes)) ->
  St.MemBytes(Grow.bytes_next(is_flat, e, xb, p, d), hi_base, wbytes):
  grow_bytes.mem_bytes.if(Grow.granted(e, p, d), is_flat, e, xb, p, d, hi_base, wbytes, {==}, hne, mb)

def grow_bytes.load64_stack.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +egr: {Grow.granted(e, p, d) == gr : Bool},
  +c: Word(64n), hc: St.Aligned8(c), hge: {U32.is_ge(St.Hi(c), 28673) == True{} : Bool}) ->
  {St.Bytes.load64(Grow.bytes_next(is_flat, e, xb, p, d), c) == St.Bytes.load64(xb, c) : Word(64n)}:
  match gr:
    case True{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), True{}, egr) :
        {St.Bytes.load64(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), xb), c) == St.Bytes.load64(xb, c) : Word(64n)}
      In.load64.store64.no_carry.stack(xb, 256, Bool.pick(U32, is_flat, 72, 64), H.W64(0, U32.add(p, d)), grow_off_nc7(is_flat), {==}, c, hc, hge)
    case False{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), False{}, egr) :
        {St.Bytes.load64(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), xb), c) == St.Bytes.load64(xb, c) : Word(64n)}
      {==}

def grow_bytes.load64_stack(+is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +c: Word(64n), hc: St.Aligned8(c), hge: {U32.is_ge(St.Hi(c), 28673) == True{} : Bool}) ->
  {St.Bytes.load64(Grow.bytes_next(is_flat, e, xb, p, d), c) == St.Bytes.load64(xb, c) : Word(64n)}:
  grow_bytes.load64_stack.if(Grow.granted(e, p, d), is_flat, e, xb, p, d, {==}, c, hc, hge)

def grow_bytes.locals_rel(+is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>, +i: U32,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  hl: Iv.LocalsRel(xb, rbp, i, locs)) ->
  Iv.LocalsRel(Grow.bytes_next(is_flat, e, xb, p, d), rbp, i, locs):
  match locs hl:
    case Nil{} _: Unit{}
    case Con{v, rest} p0:
      (hv, hr) = p0
      +addr = Iv.SlotAddr(rbp, Ob.Local.slot(i))
      (Equal.trans(Word(64n), St.Bytes.load64(Grow.bytes_next(is_flat, e, xb, p, d), addr), St.Bytes.load64(xb, addr), St.Val64(v),
         grow_bytes.load64_stack(is_flat, e, xb, p, d, addr, Iv.slot_addr.aligned8(rbp, Ob.Local.slot(i), hal), Op.slot_addr.hi_ge(rbp, Ob.Local.slot(i), hhi)), hv),
       grow_bytes.locals_rel(is_flat, e, xb, p, d, rbp, rest, U32.inc(i), hal, hhi, hr))

def grow_bytes.slot_val.if(lt: Bool, +is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +rs: XE.Regs, +rbp: Word(64n), +ctx: Ob.Ctx, +k: U32,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}) ->
  {Bool.pick(Word(64n), lt, XE.Regs.get(rs, Ob.Slot.reg(k)), St.Bytes.load64(Grow.bytes_next(is_flat, e, xb, p, d), Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, k)))) ==
   Bool.pick(Word(64n), lt, XE.Regs.get(rs, Ob.Slot.reg(k)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, k)))) : Word(64n)}:
  match lt:
    case True{}: {==}
    case False{}:
      grow_bytes.load64_stack(is_flat, e, xb, p, d, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, k)),
        Iv.slot_addr.aligned8(rbp, Ob.Spill.slot(ctx, k), hal), Op.slot_addr.hi_ge(rbp, Ob.Spill.slot(ctx, k), hhi))

def grow_bytes.stack_rel(+is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +rs: XE.Regs, +rbp: Word(64n), +ctx: Ob.Ctx, stk: List<&2, Sx.Wasm.Value>,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  hs: Iv.StackRel(rs, xb, rbp, ctx, stk)) ->
  Iv.StackRel(rs, Grow.bytes_next(is_flat, e, xb, p, d), rbp, ctx, stk):
  match stk hs:
    case Nil{} _: Unit{}
    case Con{v, +rest} p0:
      (hv, hr) = p0
      +k = U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))
      (Equal.trans(Word(64n), Iv.SlotVal(rs, Grow.bytes_next(is_flat, e, xb, p, d), rbp, ctx, k), Iv.SlotVal(rs, xb, rbp, ctx, k), St.Val64(v),
         grow_bytes.slot_val.if(U32.is_lt(k, 8), is_flat, e, xb, p, d, rs, rbp, ctx, k, hal, hhi), hv),
       grow_bytes.stack_rel(is_flat, e, xb, p, d, rs, rbp, ctx, rest, hal, hhi, hr))

def Grow.p0_next(+is_flat: Bool, +e: Mc.Env, +p0: Word(64n), +p: U32, +d: U32) -> Word(64n):
  Bool.pick(Word(64n), Bool.and(Bool.not(is_flat), Grow.granted(e, p, d)), H.W64(0, U32.add(p, d)), p0)

def Grow.p1_next(+is_flat: Bool, +e: Mc.Env, +p1: Word(64n), +p: U32, +d: U32) -> Word(64n):
  Bool.pick(Word(64n), Bool.and(is_flat, Grow.granted(e, p, d)), H.W64(0, U32.add(p, d)), p1)

def glob_rel.store_p0(+xb: XM.Bytes, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  +w: Word(64n), hg: Iv.GlobRel(xb, gls, p0, p1, nf, argc)) ->
  Iv.GlobRel(St.Bytes.store64(xb, H.W64(256, 64), w), gls, w, p1, nf, argc):
  (g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, (_, (gp1, (gnf, (gac, (gg, gfg))))))))))))) = hg
  +a = H.W64(256, 64)
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 0)), St.Bytes.load64(xb, H.W64(256, 0)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 0)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 0), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g0),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 8)), St.Bytes.load64(xb, H.W64(256, 8)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 1)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 8), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g1),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 16)), St.Bytes.load64(xb, H.W64(256, 16)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 2)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 16), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g2),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 24)), St.Bytes.load64(xb, H.W64(256, 24)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 3)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 24), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g3),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 32)), St.Bytes.load64(xb, H.W64(256, 32)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 4)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 32), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g4),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 40)), St.Bytes.load64(xb, H.W64(256, 40)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 5)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 40), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g5),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 48)), St.Bytes.load64(xb, H.W64(256, 48)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 6)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 48), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g6),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 56)), St.Bytes.load64(xb, H.W64(256, 56)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 7)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 56), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g7),
  (St.load64.store64.eq(xb, a, w),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 72)), St.Bytes.load64(xb, H.W64(256, 72)), p1, St.load64.store64.ne_aligned(xb, a, H.W64(256, 72), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), gp1),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 80)), St.Bytes.load64(xb, H.W64(256, 80)), H.W64(0, nf), St.load64.store64.ne_aligned(xb, a, H.W64(256, 80), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), gnf),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 88)), St.Bytes.load64(xb, H.W64(256, 88)), argc, St.load64.store64.ne_aligned(xb, a, H.W64(256, 88), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), gac),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 96)), St.Bytes.load64(xb, H.W64(256, 96)), St.Grow.va(), St.load64.store64.ne_aligned(xb, a, H.W64(256, 96), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), gg),
   Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 104)), St.Bytes.load64(xb, H.W64(256, 104)), St.FlatGrow.va(), St.load64.store64.ne_aligned(xb, a, H.W64(256, 104), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), gfg))))))))))))))

def glob_rel.store_p1(+xb: XM.Bytes, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  +w: Word(64n), hg: Iv.GlobRel(xb, gls, p0, p1, nf, argc)) ->
  Iv.GlobRel(St.Bytes.store64(xb, H.W64(256, 72), w), gls, p0, w, nf, argc):
  (g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, (gp0, (_, (gnf, (gac, (gg, gfg))))))))))))) = hg
  +a = H.W64(256, 72)
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 0)), St.Bytes.load64(xb, H.W64(256, 0)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 0)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 0), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g0),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 8)), St.Bytes.load64(xb, H.W64(256, 8)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 1)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 8), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g1),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 16)), St.Bytes.load64(xb, H.W64(256, 16)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 2)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 16), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g2),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 24)), St.Bytes.load64(xb, H.W64(256, 24)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 3)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 24), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g3),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 32)), St.Bytes.load64(xb, H.W64(256, 32)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 4)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 32), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g4),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 40)), St.Bytes.load64(xb, H.W64(256, 40)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 5)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 40), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g5),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 48)), St.Bytes.load64(xb, H.W64(256, 48)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 6)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 48), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g6),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 56)), St.Bytes.load64(xb, H.W64(256, 56)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 7)), St.load64.store64.ne_aligned(xb, a, H.W64(256, 56), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), g7),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 64)), St.Bytes.load64(xb, H.W64(256, 64)), p0, St.load64.store64.ne_aligned(xb, a, H.W64(256, 64), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), gp0),
  (St.load64.store64.eq(xb, a, w),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 80)), St.Bytes.load64(xb, H.W64(256, 80)), H.W64(0, nf), St.load64.store64.ne_aligned(xb, a, H.W64(256, 80), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), gnf),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 88)), St.Bytes.load64(xb, H.W64(256, 88)), argc, St.load64.store64.ne_aligned(xb, a, H.W64(256, 88), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), gac),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 96)), St.Bytes.load64(xb, H.W64(256, 96)), St.Grow.va(), St.load64.store64.ne_aligned(xb, a, H.W64(256, 96), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), gg),
   Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, a, w), H.W64(256, 104)), St.Bytes.load64(xb, H.W64(256, 104)), St.FlatGrow.va(), St.load64.store64.ne_aligned(xb, a, H.W64(256, 104), w, ({==}, ({==}, {==})), ({==}, ({==}, {==})), {==}), gfg))))))))))))))

def grow_bytes.glob_rel.if(is_flat: Bool, gr: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  +egr: {Grow.granted(e, p, d) == gr : Bool},
  hg: Iv.GlobRel(xb, gls, p0, p1, nf, argc)) ->
  Iv.GlobRel(Grow.bytes_next(is_flat, e, xb, p, d), gls, Grow.p0_next(is_flat, e, p0, p, d), Grow.p1_next(is_flat, e, p1, p, d), nf, argc):
  match is_flat gr:
    case False{} True{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), True{}, egr) :
        Iv.GlobRel(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, 64), H.W64(0, U32.add(p, d))), xb), gls,
          Bool.pick(Word(64n), Bool.and(True{}, _), H.W64(0, U32.add(p, d)), p0),
          Bool.pick(Word(64n), Bool.and(False{}, _), H.W64(0, U32.add(p, d)), p1), nf, argc)
      glob_rel.store_p0(xb, gls, p0, p1, nf, argc, H.W64(0, U32.add(p, d)), hg)
    case True{} True{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), True{}, egr) :
        Iv.GlobRel(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, 72), H.W64(0, U32.add(p, d))), xb), gls,
          Bool.pick(Word(64n), Bool.and(False{}, _), H.W64(0, U32.add(p, d)), p0),
          Bool.pick(Word(64n), Bool.and(True{}, _), H.W64(0, U32.add(p, d)), p1), nf, argc)
      glob_rel.store_p1(xb, gls, p0, p1, nf, argc, H.W64(0, U32.add(p, d)), hg)
    case False{} False{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), False{}, egr) :
        Iv.GlobRel(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, 64), H.W64(0, U32.add(p, d))), xb), gls,
          Bool.pick(Word(64n), Bool.and(True{}, _), H.W64(0, U32.add(p, d)), p0),
          Bool.pick(Word(64n), Bool.and(False{}, _), H.W64(0, U32.add(p, d)), p1), nf, argc)
      hg
    case True{} False{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), False{}, egr) :
        Iv.GlobRel(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, 72), H.W64(0, U32.add(p, d))), xb), gls,
          Bool.pick(Word(64n), Bool.and(False{}, _), H.W64(0, U32.add(p, d)), p0),
          Bool.pick(Word(64n), Bool.and(True{}, _), H.W64(0, U32.add(p, d)), p1), nf, argc)
      hg

def grow_bytes.glob_rel(+is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  hg: Iv.GlobRel(xb, gls, p0, p1, nf, argc)) ->
  Iv.GlobRel(Grow.bytes_next(is_flat, e, xb, p, d), gls, Grow.p0_next(is_flat, e, p0, p, d), Grow.p1_next(is_flat, e, p1, p, d), nf, argc):
  grow_bytes.glob_rel.if(is_flat, Grow.granted(e, p, d), e, xb, p, d, gls, p0, p1, nf, argc, {==}, hg)

def w64.ne_of_lo_ne(+hi: U32, +a: U32, +b: U32, hne: {U32.is_eq(a, b) == False{} : Bool}) ->
  {XW.U64.eq(H.W64(hi, a), H.W64(hi, b)) == False{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, H.W64(hi, a), H.W64(hi, b)), W.seq(U32.cmp(hi, hi), U32.cmp(a, b)), H.cmp(hi, a, hi, b)) :
    {Cmp.is_eq(_) == False{} : Bool}
  %Equal.sym(Cmp, U32.cmp(hi, hi), EQ{},
    Equal.trans(Cmp, U32.cmp(hi, hi), Word.cmp(32n, H.bits(hi), H.bits(hi)), EQ{}, Op.u32.cmp.bits(hi, hi), W.cmp.same(32n, H.bits(hi)))) :
    {Cmp.is_eq(W.seq(_, U32.cmp(a, b))) == False{} : Bool}
  hne

def grow_off_lt_1m(is_flat: Bool) -> {U32.is_lt(Bool.pick(U32, is_flat, 72, 64), 1048576) == True{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def fn_entry.store_grow(+is_flat: Bool, +xb: XM.Bytes, +i: U32, +va: Word(64n), +ar: U32, +w: Word(64n),
  +hge1: {U32.is_ge(U32.add(1048576, U32.shln(i, 4n)), 1048576) == True{} : Bool},
  +hge2: {U32.is_ge(U32.add(1048576, U32.add(U32.shln(i, 4n), 8)), 1048576) == True{} : Bool},
  hf: Iv.FnEntry(xb, i, va, ar)) ->
  Iv.FnEntry(St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), w), i, va, ar):
  (h1, h2) = hf
  +off = U32.shln(i, 4n)
  +g = Bool.pick(U32, is_flat, 72, 64)
  +a1 = H.W64(256, U32.add(1048576, off))
  +a2 = H.W64(256, U32.add(1048576, U32.add(off, 8)))
  +al_off = Op.u32.aligned8.shl4(i)
  +al1 = Op.u32.aligned8.add(1048576, off, ({==}, ({==}, {==})), al_off)
  +al2 = Op.u32.aligned8.add(1048576, U32.add(off, 8), ({==}, ({==}, {==})), Op.u32.aligned8.add(off, 8, al_off, ({==}, ({==}, {==}))))
  +hne1 = w64.ne_of_lo_ne(256, g, U32.add(1048576, off), In.u32.ne_of_lt_ge(g, U32.add(1048576, off), 1048576, grow_off_lt_1m(is_flat), hge1))
  +hne2 = w64.ne_of_lo_ne(256, g, U32.add(1048576, U32.add(off, 8)), In.u32.ne_of_lt_ge(g, U32.add(1048576, U32.add(off, 8)), 1048576, grow_off_lt_1m(is_flat), hge2))
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, H.W64(256, g), w), a1), St.Bytes.load64(xb, a1), va,
     St.load64.store64.ne_aligned(xb, H.W64(256, g), a1, w, grow_off_al8(is_flat), al1, hne1), h1),
   Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, H.W64(256, g), w), a2), St.Bytes.load64(xb, a2), H.W64(0, ar),
     St.load64.store64.ne_aligned(xb, H.W64(256, g), a2, w, grow_off_al8(is_flat), al2, hne2), h2))

def grow_bytes.fn_entry.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +i: U32, +va: Word(64n), +ar: U32,
  +egr: {Grow.granted(e, p, d) == gr : Bool},
  +hge1: {U32.is_ge(U32.add(1048576, U32.shln(i, 4n)), 1048576) == True{} : Bool},
  +hge2: {U32.is_ge(U32.add(1048576, U32.add(U32.shln(i, 4n), 8)), 1048576) == True{} : Bool},
  hf: Iv.FnEntry(xb, i, va, ar)) ->
  Iv.FnEntry(Grow.bytes_next(is_flat, e, xb, p, d), i, va, ar):
  match gr:
    case True{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), True{}, egr) :
        Iv.FnEntry(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), xb), i, va, ar)
      fn_entry.store_grow(is_flat, xb, i, va, ar, H.W64(0, U32.add(p, d)), hge1, hge2, hf)
    case False{}:
      %Equal.sym(Bool, Grow.granted(e, p, d), False{}, egr) :
        Iv.FnEntry(Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), xb), i, va, ar)
      hf

def grow_bytes.fn_entry(+is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32,
  +i: U32, +va: Word(64n), +ar: U32,
  +hge1: {U32.is_ge(U32.add(1048576, U32.shln(i, 4n)), 1048576) == True{} : Bool},
  +hge2: {U32.is_ge(U32.add(1048576, U32.add(U32.shln(i, 4n), 8)), 1048576) == True{} : Bool},
  hf: Iv.FnEntry(xb, i, va, ar)) ->
  Iv.FnEntry(Grow.bytes_next(is_flat, e, xb, p, d), i, va, ar):
  grow_bytes.fn_entry.if(Grow.granted(e, p, d), is_flat, e, xb, p, d, i, va, ar, {==}, hge1, hge2, hf)

# Unified memory transition relation for Em.Instr.grow / flat_grow
def GrowBytesRel(+is_flat: Bool, +e: Mc.Env, +xb0: XM.Bytes, +xb_end: XM.Bytes, +p: U32, +d: U32, +b: Word(64n)) -> Data:
  Sigma<&2, &2, XM.Bytes, xb_p =>
    K.P2(Op.BelowEq(xb0, xb_p, b),
         Op.BelowEq(Grow.bytes_next(is_flat, e, xb_p, p, d), xb_end, b))>

def grow_rel.code_same(+is_flat: Bool, +e: Mc.Env, +xb0: XM.Bytes, +xb_end: XM.Bytes, +p: U32, +d: U32, +b: Word(64n),
  cs0: St.CodeSame(xb0, Mc.Env.m0(e)), hr: GrowBytesRel(is_flat, e, xb0, xb_end, p, d, b)) ->
  St.CodeSame(xb_end, Mc.Env.m0(Grow.env_next(is_flat, e, p, d))):
  (+xb_p, (hb1, hb2)) = hr
  +cs1 = Op.below.code_same(xb0, xb_p, Mc.Env.m0(e), b, cs0, hb1)
  +cs2 = grow_bytes.code_same(is_flat, e, xb_p, p, d, cs1)
  Op.below.code_same(Grow.bytes_next(is_flat, e, xb_p, p, d), xb_end, Mc.Env.m0(Grow.env_next(is_flat, e, p, d)), b, cs2, hb2)

def grow_rel.mem_bytes(+is_flat: Bool, +e: Mc.Env, +xb0: XM.Bytes, +xb_end: XM.Bytes, +p: U32, +d: U32, +b: Word(64n),
  +hi_base: U32, +wbytes: WmM.Wasm.Bytes,
  +hlt: {U32.is_lt(hi_base, 28672) == True{} : Bool},
  +hne: {U32.is_eq(256, hi_base) == False{} : Bool},
  mb0: St.MemBytes(xb0, hi_base, wbytes), hr: GrowBytesRel(is_flat, e, xb0, xb_end, p, d, b)) ->
  St.MemBytes(xb_end, hi_base, wbytes):
  (+xb_p, (hb1, hb2)) = hr
  +mb1 = Op.below.mem_bytes(xb0, xb_p, hi_base, wbytes, b, hlt, mb0, hb1)
  +mb2 = grow_bytes.mem_bytes(is_flat, e, xb_p, p, d, hi_base, wbytes, hne, mb1)
  Op.below.mem_bytes(Grow.bytes_next(is_flat, e, xb_p, p, d), xb_end, hi_base, wbytes, b, hlt, mb2, hb2)

def grow_rel.glob_rel(+is_flat: Bool, +e: Mc.Env, +xb0: XM.Bytes, +xb_end: XM.Bytes, +p: U32, +d: U32, +b: Word(64n),
  +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  hg0: Iv.GlobRel(xb0, gls, p0, p1, nf, argc), hr: GrowBytesRel(is_flat, e, xb0, xb_end, p, d, b)) ->
  Iv.GlobRel(xb_end, gls, Grow.p0_next(is_flat, e, p0, p, d), Grow.p1_next(is_flat, e, p1, p, d), nf, argc):
  (+xb_p, (hb1, hb2)) = hr
  +hg1 = Op.below.glob_rel(xb0, xb_p, gls, p0, p1, nf, argc, b, hg0, hb1)
  +hg2 = grow_bytes.glob_rel(is_flat, e, xb_p, p, d, gls, p0, p1, nf, argc, hg1)
  Op.below.glob_rel(Grow.bytes_next(is_flat, e, xb_p, p, d), xb_end, gls, Grow.p0_next(is_flat, e, p0, p, d), Grow.p1_next(is_flat, e, p1, p, d), nf, argc, b, hg2, hb2)

def grow_rel.fn_entry(+is_flat: Bool, +e: Mc.Env, +xb0: XM.Bytes, +xb_end: XM.Bytes, +p: U32, +d: U32, +b: Word(64n),
  +i: U32, +va: Word(64n), +ar: U32,
  +hge1: {U32.is_ge(U32.add(1048576, U32.shln(i, 4n)), 1048576) == True{} : Bool},
  +hge2: {U32.is_ge(U32.add(1048576, U32.add(U32.shln(i, 4n), 8)), 1048576) == True{} : Bool},
  hf0: Iv.FnEntry(xb0, i, va, ar), hr: GrowBytesRel(is_flat, e, xb0, xb_end, p, d, b)) ->
  Iv.FnEntry(xb_end, i, va, ar):
  (+xb_p, (hb1, hb2)) = hr
  +hf1 = Op.below.fn_entry(xb0, xb_p, i, va, ar, b, hf0, hb1)
  +hf2 = grow_bytes.fn_entry(is_flat, e, xb_p, p, d, i, va, ar, hge1, hge2, hf1)
  Op.below.fn_entry(Grow.bytes_next(is_flat, e, xb_p, p, d), xb_end, i, va, ar, b, hf2, hb2)

def grow_rel.locals_rel(+is_flat: Bool, +e: Mc.Env, +xb0: XM.Bytes, +xb_end: XM.Bytes, +p: U32, +d: U32,
  +rbp: Word(64n), +m: U32, +locs: List<&2, Sx.Wasm.Value>, +i: U32,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hlt: {U32.is_lt(m, 4294967295) == True{} : Bool},
  +hf: Op.LocalsFit(i, locs, m),
  hl0: Iv.LocalsRel(xb0, rbp, i, locs), hr: GrowBytesRel(is_flat, e, xb0, xb_end, p, d, Iv.SlotAddr(rbp, U32.inc(m)))) ->
  Iv.LocalsRel(xb_end, rbp, i, locs):
  (+xb_p, (hb1, hb2)) = hr
  +hl1 = Op.below.locals_rel(xb0, xb_p, rbp, m, locs, i, hal, hhi, hlt, hf, hl0, hb1)
  +hl2 = grow_bytes.locals_rel(is_flat, e, xb_p, p, d, rbp, locs, i, hal, hhi, hl1)
  Op.below.locals_rel(Grow.bytes_next(is_flat, e, xb_p, p, d), xb_end, rbp, m, locs, i, hal, hhi, hlt, hf, hl2, hb2)

def grow_rel.load64_gt(+is_flat: Bool, +e: Mc.Env, +xb0: XM.Bytes, +xb_end: XM.Bytes, +p: U32, +d: U32, +b: Word(64n),
  +c: Word(64n), +hc: St.Aligned8(c), +hhi: {U32.is_ge(St.Hi(c), 28673) == True{} : Bool},
  +hgt: {XW.U64.lt_u(b, c) == True{} : Bool},
  hr: GrowBytesRel(is_flat, e, xb0, xb_end, p, d, b)) ->
  {St.Bytes.load64(xb_end, c) == St.Bytes.load64(xb0, c) : Word(64n)}:
  (+xb_p, (hb1, hb2)) = hr
  +xb2 = Grow.bytes_next(is_flat, e, xb_p, p, d)
  Equal.trans(Word(64n), St.Bytes.load64(xb_end, c), St.Bytes.load64(xb2, c), St.Bytes.load64(xb0, c),
    Op.below.load64_gt(xb2, xb_end, b, c, hc, hgt, hb2),
    Equal.trans(Word(64n), St.Bytes.load64(xb2, c), St.Bytes.load64(xb_p, c), St.Bytes.load64(xb0, c),
      grow_bytes.load64_stack(is_flat, e, xb_p, p, d, c, hc, hhi),
      Op.below.load64_gt(xb0, xb_p, b, c, hc, hgt, hb1)))

# Instruction bytes for Em.Instr.grow{} (False) and Em.Instr.flat_grow{} (True)
def Grow.instr_bs(is_flat: Bool, +ctx: Ob.Ctx, +a: U32) -> Bs():
  match is_flat:
    case False{}:
      Xe.pure.bs(o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o))), Xe.pure.grow(ctx, a))
    case True{}:
      Xe.pure.bs(o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o))), Xe.pure.flat_grow(ctx, a))

def GrowInstrSpan(+is_flat: Bool, +e: Mc.Env, +ctx: Ob.Ctx, +a: U32, +rip0: Word(64n)) -> Data:
  +bs_ld = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 3, o), Xe.pure.load_slot(ctx, a, 3))
  +bs_lea = Xe.pure.bs(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0], o), Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0]))
  +bs_jmp: Bs() = [Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(103), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 104, 96))]
  +bs_st = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_ld)))
  K.P2(Mc.CodeSpan(bs_ld, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
  K.P2(Mc.CodeSpan(bs_lea, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
  K.P2(Mc.CodeSpan(bs_jmp, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(7n))),
  K.P2(Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(11n))),
       {Word.add(64n, Word.add(64n, rip1, XW.U64.from_nat(11n)), XW.U64.from_nat(List.length(&2, Word(8n), bs_st))) ==
        Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Grow.instr_bs(is_flat, ctx, a)))) : Word(64n)}))))

def grow_instr.split(is_flat: Bool, +e: Mc.Env, +ctx: Ob.Ctx, +a: U32, +rip0: Word(64n),
  hc: Mc.CodeSpan(Grow.instr_bs(is_flat, ctx, a), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0)) ->
  GrowInstrSpan(is_flat, e, ctx, a, rip0):
  match is_flat hc:
    case False{} hc0:
      +bs_ld = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 3, o), Xe.pure.load_slot(ctx, a, 3))
      +bs_mid = Xe.pure.bs(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], o), Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96]))
      +bs_lea = Xe.pure.bs(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0], o), Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0]))
      +bs_jmp = {[Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(103), Sd.Byte.from_u32(96)] : Bs()}
      +bs_st = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))
      +bs_rest = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], o)),
        Xe.pure.then(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], o), o => Ob.Store.slot(ctx, a, 3, o),
          Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96]), Xe.pure.store_slot(ctx, a, 3)))
      +rip1 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_ld)))
      +e_all = Xe.pure.bs.then(o => Ob.Load.slot(ctx, a, 3, o),
        o => Ob.Store.slot(ctx, a, 3, Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], o)),
        Xe.pure.load_slot(ctx, a, 3),
        Xe.pure.then(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], o), o => Ob.Store.slot(ctx, a, 3, o),
          Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96]), Xe.pure.store_slot(ctx, a, 3)))
      +hc_k1: Mc.CodeSpan(K.app(Word(8n), bs_ld, bs_rest), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0) =
        (%e_all : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0); hc0)
      +sp1 = Mc.code_span.split_k(bs_ld, bs_rest, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_k1)
      +hc_ld = Op.p2.fst(Mc.CodeSpan(bs_ld, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
        Mc.CodeSpan(bs_rest, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
      +hc_rest = Op.p2.snd(Mc.CodeSpan(bs_ld, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
        Mc.CodeSpan(bs_rest, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
      +e_rest = Xe.pure.bs.then(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], o), o => Ob.Store.slot(ctx, a, 3, o),
        Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96]), Xe.pure.store_slot(ctx, a, 3))
      +hc_k2: Mc.CodeSpan(K.app(Word(8n), bs_mid, bs_st), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1) =
        (%e_rest : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1); hc_rest)
      +sp2 = Mc.code_span.split_k(bs_mid, bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_k2)
      +hc_mid = Op.p2.fst(Mc.CodeSpan(bs_mid, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(11n))), sp2)
      +hc_st = Op.p2.snd(Mc.CodeSpan(bs_mid, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(11n))), sp2)
      +sp3 = Mc.code_span.split_k(bs_lea, bs_jmp, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_mid)
      +hc_lea = Op.p2.fst(Mc.CodeSpan(bs_lea, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs_jmp, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(7n))), sp3)
      +hc_jmp = Op.p2.snd(Mc.CodeSpan(bs_lea, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs_jmp, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(7n))), sp3)
      +el_rest: {List.length(&2, Word(8n), bs_rest) == Nat.add(11n, List.length(&2, Word(8n), bs_st)) : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), bs_rest), List.length(&2, Word(8n), K.app(Word(8n), bs_mid, bs_st)), Nat.add(11n, List.length(&2, Word(8n), bs_st)),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_rest, K.app(Word(8n), bs_mid, bs_st), e_rest),
          Op.list.len.kapp(Word(8n), bs_mid, bs_st))
      +el_all: {List.length(&2, Word(8n), Grow.instr_bs(False{}, ctx, a)) == Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))) : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), Grow.instr_bs(False{}, ctx, a)),
          List.length(&2, Word(8n), K.app(Word(8n), bs_ld, bs_rest)),
          Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), Grow.instr_bs(False{}, ctx, a), K.app(Word(8n), bs_ld, bs_rest), e_all),
          Equal.trans(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs_ld, bs_rest)),
            Nat.add(List.length(&2, Word(8n), bs_ld), List.length(&2, Word(8n), bs_rest)),
            Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))),
            Op.list.len.kapp(Word(8n), bs_ld, bs_rest),
            Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, Word(8n), bs_ld), z), List.length(&2, Word(8n), bs_rest), Nat.add(11n, List.length(&2, Word(8n), bs_st)), el_rest)))
      +erip_end: {Word.add(64n, Word.add(64n, rip1, XW.U64.from_nat(11n)), XW.U64.from_nat(List.length(&2, Word(8n), bs_st))) ==
                  Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Grow.instr_bs(False{}, ctx, a)))) : Word(64n)} =
        Equal.trans(Word(64n),
          Word.add(64n, Word.add(64n, rip1, XW.U64.from_nat(11n)), XW.U64.from_nat(List.length(&2, Word(8n), bs_st))),
          Word.add(64n, rip1, XW.U64.from_nat(Nat.add(11n, List.length(&2, Word(8n), bs_st)))),
          Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Grow.instr_bs(False{}, ctx, a)))),
          Mc.add.rip.assoc(rip1, 11n, List.length(&2, Word(8n), bs_st)),
          Equal.trans(Word(64n),
            Word.add(64n, rip1, XW.U64.from_nat(Nat.add(11n, List.length(&2, Word(8n), bs_st)))),
            Word.add(64n, rip0, XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))))),
            Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Grow.instr_bs(False{}, ctx, a)))),
            Mc.add.rip.assoc(rip0, List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))),
            Equal.cong(Nat, Word(64n), z => Word.add(64n, rip0, XW.U64.from_nat(z)),
              Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))),
              List.length(&2, Word(8n), Grow.instr_bs(False{}, ctx, a)),
              Equal.sym(Nat, List.length(&2, Word(8n), Grow.instr_bs(False{}, ctx, a)), Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))), el_all))))
      (hc_ld, (hc_lea, (hc_jmp, (hc_st, erip_end))))
    case True{} hc1:
      +bs_ld = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 3, o), Xe.pure.load_slot(ctx, a, 3))
      +bs_mid = Xe.pure.bs(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], o), Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104]))
      +bs_lea = Xe.pure.bs(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0], o), Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0]))
      +bs_jmp = {[Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(103), Sd.Byte.from_u32(104)] : Bs()}
      +bs_st = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))
      +bs_rest = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], o)),
        Xe.pure.then(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], o), o => Ob.Store.slot(ctx, a, 3, o),
          Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104]), Xe.pure.store_slot(ctx, a, 3)))
      +rip1 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_ld)))
      +e_all = Xe.pure.bs.then(o => Ob.Load.slot(ctx, a, 3, o),
        o => Ob.Store.slot(ctx, a, 3, Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], o)),
        Xe.pure.load_slot(ctx, a, 3),
        Xe.pure.then(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], o), o => Ob.Store.slot(ctx, a, 3, o),
          Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104]), Xe.pure.store_slot(ctx, a, 3)))
      +hc_k1: Mc.CodeSpan(K.app(Word(8n), bs_ld, bs_rest), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0) =
        (%e_all : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0); hc1)
      +sp1 = Mc.code_span.split_k(bs_ld, bs_rest, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_k1)
      +hc_ld = Op.p2.fst(Mc.CodeSpan(bs_ld, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
        Mc.CodeSpan(bs_rest, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
      +hc_rest = Op.p2.snd(Mc.CodeSpan(bs_ld, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
        Mc.CodeSpan(bs_rest, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), sp1)
      +e_rest = Xe.pure.bs.then(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], o), o => Ob.Store.slot(ctx, a, 3, o),
        Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104]), Xe.pure.store_slot(ctx, a, 3))
      +hc_k2: Mc.CodeSpan(K.app(Word(8n), bs_mid, bs_st), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1) =
        (%e_rest : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1); hc_rest)
      +sp2 = Mc.code_span.split_k(bs_mid, bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_k2)
      +hc_mid = Op.p2.fst(Mc.CodeSpan(bs_mid, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(11n))), sp2)
      +hc_st = Op.p2.snd(Mc.CodeSpan(bs_mid, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(11n))), sp2)
      +sp3 = Mc.code_span.split_k(bs_lea, bs_jmp, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_mid)
      +hc_lea = Op.p2.fst(Mc.CodeSpan(bs_lea, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs_jmp, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(7n))), sp3)
      +hc_jmp = Op.p2.snd(Mc.CodeSpan(bs_lea, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs_jmp, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(7n))), sp3)
      +el_rest: {List.length(&2, Word(8n), bs_rest) == Nat.add(11n, List.length(&2, Word(8n), bs_st)) : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), bs_rest), List.length(&2, Word(8n), K.app(Word(8n), bs_mid, bs_st)), Nat.add(11n, List.length(&2, Word(8n), bs_st)),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_rest, K.app(Word(8n), bs_mid, bs_st), e_rest),
          Op.list.len.kapp(Word(8n), bs_mid, bs_st))
      +el_all: {List.length(&2, Word(8n), Grow.instr_bs(True{}, ctx, a)) == Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))) : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), Grow.instr_bs(True{}, ctx, a)),
          List.length(&2, Word(8n), K.app(Word(8n), bs_ld, bs_rest)),
          Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), Grow.instr_bs(True{}, ctx, a), K.app(Word(8n), bs_ld, bs_rest), e_all),
          Equal.trans(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs_ld, bs_rest)),
            Nat.add(List.length(&2, Word(8n), bs_ld), List.length(&2, Word(8n), bs_rest)),
            Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))),
            Op.list.len.kapp(Word(8n), bs_ld, bs_rest),
            Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, Word(8n), bs_ld), z), List.length(&2, Word(8n), bs_rest), Nat.add(11n, List.length(&2, Word(8n), bs_st)), el_rest)))
      +erip_end: {Word.add(64n, Word.add(64n, rip1, XW.U64.from_nat(11n)), XW.U64.from_nat(List.length(&2, Word(8n), bs_st))) ==
                  Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Grow.instr_bs(True{}, ctx, a)))) : Word(64n)} =
        Equal.trans(Word(64n),
          Word.add(64n, Word.add(64n, rip1, XW.U64.from_nat(11n)), XW.U64.from_nat(List.length(&2, Word(8n), bs_st))),
          Word.add(64n, rip1, XW.U64.from_nat(Nat.add(11n, List.length(&2, Word(8n), bs_st)))),
          Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Grow.instr_bs(True{}, ctx, a)))),
          Mc.add.rip.assoc(rip1, 11n, List.length(&2, Word(8n), bs_st)),
          Equal.trans(Word(64n),
            Word.add(64n, rip1, XW.U64.from_nat(Nat.add(11n, List.length(&2, Word(8n), bs_st)))),
            Word.add(64n, rip0, XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))))),
            Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Grow.instr_bs(True{}, ctx, a)))),
            Mc.add.rip.assoc(rip0, List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))),
            Equal.cong(Nat, Word(64n), z => Word.add(64n, rip0, XW.U64.from_nat(z)),
              Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))),
              List.length(&2, Word(8n), Grow.instr_bs(True{}, ctx, a)),
              Equal.sym(Nat, List.length(&2, Word(8n), Grow.instr_bs(True{}, ctx, a)), Nat.add(List.length(&2, Word(8n), bs_ld), Nat.add(11n, List.length(&2, Word(8n), bs_st))), el_all))))
      (hc_ld, (hc_lea, (hc_jmp, (hc_st, erip_end))))

def use_grow_stub(+is_flat: Bool, +e: Mc.Env, +rs0: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +p: U32, +d: U32,
  q: GrowStubOk(is_flat, e, rs0, xb, bits, rsp0, rbp, p, d), A: Type,
  f: @+k: Nat -> @+rs2: XE.Regs -> @+xb_p: XM.Bytes -> @+bits2: List<&2, Bool> ->
    {Nat.is_ge(k, 1n) == True{} : Bool} ->
    {Nat.is_le(k, 40n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs0, xb, bits), Mc.StateOf(Grow.env_next(is_flat, e, p, d), rs2, Grow.bytes_next(is_flat, e, xb_p, p, d), bits2)) ->
    {XE.Regs.rip(rs2) == XE.Regs.get(rs0, 11) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp0, rbp) ->
    {XE.Regs.get(rs2, 3) == H.W64(0, Grow.res_u32(e, p, d)) : Word(64n)} ->
    Op.SlotRegsEx(rs0, rs2, 3) ->
    Op.BelowEq(xb, xb_p, Word.sub(64n, rsp0, XW.U64.from_nat(8n))) -> A) -> A:
  (+k, (+rs2, (+xb_p, (+bits2, (hge, (hle, (hs, (erip, (hp, (erbx, (hsl, hb))))))))))) = q
  f(k, rs2, xb_p, bits2, hge, hle, hs, erip, hp, erbx, hsl, hb)

def use_load_slot(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +dst: U32,
  q: Sigma<&2, &2, Nat, k =>
    K.P2({Nat.is_le(k, 2n) == True{} : Bool},
      XSt.Steps(k, Mc.StateOf(e, rs, xb, bits),
        Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, dst, o), Xe.pure.load_slot(ctx, a, dst)))))),
          dst, Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, a)), xb, bits)))>,
  A: Type,
  f: @+k: Nat -> {Nat.is_le(k, 2n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, dst, o), Xe.pure.load_slot(ctx, a, dst)))))),
        dst, Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, a)), xb, bits)) -> A) -> A:
  (+k, (hle, hs)) = q
  f(k, hle, hs)

def use_store_slot(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +src: U32, +rsp: Word(64n), +rbp: Word(64n),
  +stk: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value,
  q: Sigma<&2, &2, Nat, k =>
    Sigma<&2, &2, XE.Regs, rs2 =>
    Sigma<&2, &2, XM.Bytes, xb2 =>
      K.P2({Nat.is_le(k, 2n) == True{} : Bool},
      K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)),
      K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Store.slot(ctx, a, src, o), Xe.pure.store_slot(ctx, a, src))))) : Word(64n)},
      K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
      K.P2(Op.BelowEq(xb, xb2, Iv.SlotAddr(rbp, U32.inc(Op.Ctx.m(ctx)))),
           Iv.StackRel(rs2, xb2, rbp, ctx, Con{v, stk}))))))>>>,
  A: Type,
  f: @+k: Nat -> @+rs2: XE.Regs -> @+xb2: XM.Bytes ->
    {Nat.is_le(k, 2n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Store.slot(ctx, a, src, o), Xe.pure.store_slot(ctx, a, src))))) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp, rbp) ->
    Op.BelowEq(xb, xb2, Iv.SlotAddr(rbp, U32.inc(Op.Ctx.m(ctx)))) ->
    Iv.StackRel(rs2, xb2, rbp, ctx, Con{v, stk}) -> A) -> A:
  (+k, (+rs2, (+xb2, (hle, (hs, (erip, (hp, (hb, hstk)))))))) = q
  f(k, rs2, xb2, hle, hs, erip, hp, hb, hstk)

def GrowInstrOk(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +a: U32, +p: U32, +d: U32, +rest: List<&2, Sx.Wasm.Value>) -> Data:
  +e2 = Grow.env_next(is_flat, e, p, d)
  +bs_all = Grow.instr_bs(is_flat, ctx, a)
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 46n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e2, rs2, xb2, bits2)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2(GrowBytesRel(is_flat, e, xb, xb2, p, d, Iv.SlotAddr(rbp, U32.inc(Op.Ctx.m(ctx)))),
         Iv.StackRel(rs2, xb2, rbp, ctx, Con{Sx.Wasm.Value.i32{Grow.res_u32(e, p, d)}, rest})))))))>>>>

def nat.ge1.succ(x: Nat) -> {Nat.is_ge(1n+x, 1n) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def nat.ge1.add_r(a: Nat, b: Nat, hb: {Nat.is_ge(b, 1n) == True{} : Bool}) -> {Nat.is_ge(Nat.add(a, b), 1n) == True{} : Bool}:
  match a:
    case 0n: hb
    case 1n+p: nat.ge1.succ(Nat.add(p, b))

def nat.ge1.add_l(a: Nat, b: Nat, ha: {Nat.is_ge(a, 1n) == True{} : Bool}) -> {Nat.is_ge(Nat.add(a, b), 1n) == True{} : Bool}:
  match a:
    case 0n: K.ff({Nat.is_ge(b, 1n) == True{} : Bool}, ha)
    case 1n+p: nat.ge1.succ(Nat.add(p, b))

def step.instr.grow_gen.go(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +d_stk: U32, +p: U32, +d: U32, +rest: List<&2, Sx.Wasm.Value>,
  +hge1_p: {U32.is_ge(p, 1) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hptr: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 104, 96))) == Bool.pick(Word(64n), is_flat, St.FlatGrow.va(), St.Grow.va()) : Word(64n)},
  +hd_len: {U32.to_nat(d_stk) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hsf: Op.SpillsFit(ctx, d_stk),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{d}, rest}),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc_stub: Mc.CodeSpan(Grow.bytes(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Bool.pick(Word(64n), is_flat, St.FlatGrow.va(), St.Grow.va())),
  hsp: GrowInstrSpan(is_flat, e, ctx, U32.sub(d_stk, 1), XE.Regs.rip(rs))) ->
  GrowInstrOk(is_flat, e, rs, xb, bits, rsp, rbp, ctx, U32.sub(d_stk, 1), p, d, rest):
  (+hal_rbp, (+hhi_rbp, (+hle_rbp, +ersp_fs))) = hfs
  (+hnc_ms, (+hlt_ms, _)) = hsf
  (_, (+erbp, (_, (_, (_, _))))) = hp
  (+hd_val_raw, +hstk_rest) = hstk
  (hc_ld, (hc_lea, (hc_jmp, (hc_st, erip_end)))) = hsp
  +a = U32.sub(d_stk, 1)
  +rip0 = XE.Regs.rip(rs)
  +bs_ld = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 3, o), Xe.pure.load_slot(ctx, a, 3))
  +bs_st = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 3, o), Xe.pure.store_slot(ctx, a, 3))
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_ld)))
  +s1 = Op.u32.sub1.nat(d_stk, List.length(&2, Sx.Wasm.Value, rest), hd_len)
  +ea_nat = Op.p2.fst({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
    K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, d_stk) == True{} : Bool}), s1)
  +ed = Op.p2.fst({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, d_stk) == True{} : Bool},
    Op.p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
      K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, d_stk) == True{} : Bool}), s1))
  +ha_lt = Op.p2.snd({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, d_stk) == True{} : Bool},
    Op.p2.snd({U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
      K.P2({U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32}, {U32.is_lt(a, d_stk) == True{} : Bool}), s1))
  +hlen_a: {Nat.is_le(List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_nat) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, rest), _) == True{} : Bool};
     K.le.refl(List.length(&2, Sx.Wasm.Value, rest)))
  +hlen_d: {Nat.is_le(List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(d_stk)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d_stk), 1n+List.length(&2, Sx.Wasm.Value, rest), hd_len) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, rest), _) == True{} : Bool};
     K.le.succ(List.length(&2, Sx.Wasm.Value, rest), List.length(&2, Sx.Wasm.Value, rest), K.le.refl(List.length(&2, Sx.Wasm.Value, rest))))
  +hok = Op.spills_fit.slot(ctx, d_stk, a, ha_lt, hsf)
  +hhi_rbp_r: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi_rbp)
  +hle_rbp_r: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle_rbp)
  +hal_rsp: St.Aligned8(rsp) =
    (%Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp_fs) : St.Aligned8(_);
     Iv.slot_addr.aligned8(rbp, Ob.Frame.slots(ctx), hal_rbp))
  +hhi_rsp: {U32.is_ge(St.Hi(rsp), 28673) == True{} : Bool} =
    (%Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp_fs) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool};
     Op.slot_addr.hi_ge(rbp, Ob.Frame.slots(ctx), hhi_rbp))
  +hle_rsp: {XW.U64.le_u(rsp, XEl.Stack.rsp()) == True{} : Bool} =
    Iv.cmp.trans.le(64n, rsp, rbp, XEl.Stack.rsp(),
      (%Equal.sym(Word(64n), rsp, Iv.SlotAddr(rbp, Ob.Frame.slots(ctx)), ersp_fs) : {XW.U64.le_u(_, rbp) == True{} : Bool};
       Op.slot_addr.le_rbp(rbp, Ob.Frame.slots(ctx), hhi_rbp)), hle_rbp)
  +hlt_sub8: {XW.U64.lt_u(Word.sub(64n, rsp, XW.U64.from_nat(8n)), rsp) == True{} : Bool} =
    Op.sub_small.lt(rsp, 8, hhi_rsp, {==})
  +hle_m1: {XW.U64.le_u(Word.sub(64n, rsp, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp, U32.inc(Op.Ctx.m(ctx)))) == True{} : Bool} =
    Op.rsp_sub8.le_m1(rbp, rsp, ctx, hhi_rbp, ersp_fs, hnc_ms, hlt_ms)
  use_load_slot(e, rs, xb, bits, ctx, a, 3,
    Op.step.load_slot(e, rs, xb, bits, ctx, a, 3, {==}, {==}, {==}, hhi_rbp_r, hle_rbp_r, cs, hc_ld),
    GrowInstrOk(is_flat, e, rs, xb, bits, rsp, rbp, ctx, a, p, d, rest),
    +k_ld => hle_ld => hs_ld =>
      +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), 3, Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, a))
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(XE.Regs.set_rip(rs, rip1)), rip1,
          St.regs.rip.set(XE.Regs.set_rip(rs, rip1), 3, Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, a), {==}),
          Mc.regs.rip.set_rip(rs, rip1))
      +ev_slot: {Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, a) == H.W64(0, d) : Word(64n)} =
        Equal.trans(Word(64n), Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, a), St.Val64(Sx.Wasm.Value.i32{d}), H.W64(0, d),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {Iv.SlotVal(rs, xb, _, ctx, a) == St.Val64(Sx.Wasm.Value.i32{d}) : Word(64n)};
           %ed : {Iv.SlotVal(rs, xb, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{d}) : Word(64n)}; hd_val_raw),
          Equal.sym(Word(64n), H.W64(0, d), St.Val64(Sx.Wasm.Value.i32{d}), In.val64.i32_h(d)))
      +erbx1: {XE.Regs.get(rs1, 3) == H.W64(0, d) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 3), Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, a), H.W64(0, d),
          St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), 3, Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, a), {==}), ev_slot)
      +hp1 = Iv.pinned.set_reg_other(XE.Regs.set_rip(rs, rip1), rsp, rbp, 3, Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, a),
        Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), {==}, {==}, {==}, {==}, {==}, {==}, {==})
      +hsl1: Op.SlotRegsEx(rs, rs1, 3) =
        Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs, rip1), 3, Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, a),
          {==}, {==}, Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs)))
      +hc_lea1: Mc.CodeSpan(Xe.pure.bs(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0], o), Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0])), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(Xe.pure.bs(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0], o), Xe.pure.bytes([76, 141, 29, 4, 0, 0, 0])), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_lea)
      +hs_lea = step.lea_rip_r11_4(e, rs1, xb, bits, cs, hc_lea1)
      +rs2 = XE.Regs.set(XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(7n))), 11, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(11n)))
      +erip2: {XE.Regs.rip(rs2) == Word.add(64n, rip1, XW.U64.from_nat(7n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(7n)), Word.add(64n, rip1, XW.U64.from_nat(7n)),
          rip.set_rip_set(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(7n)), 11, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(11n)), {==}),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(7n)), XE.Regs.rip(rs1), rip1, erip1))
      +er11_2: {XE.Regs.get(rs2, 11) == Word.add(64n, rip1, XW.U64.from_nat(11n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 11), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(11n)), Word.add(64n, rip1, XW.U64.from_nat(11n)),
          St.regs.get.set.eq(XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(7n))), 11, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(11n)), {==}),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(11n)), XE.Regs.rip(rs1), rip1, erip1))
      +erbx2: {XE.Regs.get(rs2, 3) == H.W64(0, d) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 3), XE.Regs.get(rs1, 3), H.W64(0, d),
          get_other.set_rip_set(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(7n)), 11, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(11n)), 3, {==}, {==}, {==}), erbx1)
      +hp2 = Iv.pinned.set_reg_other(XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(7n))), rsp, rbp, 11, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(11n)),
        Iv.pinned.set_rip(rs1, rsp, rbp, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(7n)), hp1), {==}, {==}, {==}, {==}, {==}, {==}, {==})
      +er15_2 = Op.p2.snd({XE.Regs.get(rs2, 14) == St.FnTab.va() : Word(64n)}, {XE.Regs.get(rs2, 15) == St.Data.va() : Word(64n)},
        Op.p2.snd({XE.Regs.get(rs2, 13) == St.Flat.va() : Word(64n)}, K.P2({XE.Regs.get(rs2, 14) == St.FnTab.va() : Word(64n)}, {XE.Regs.get(rs2, 15) == St.Data.va() : Word(64n)}),
        Op.p2.snd({XE.Regs.get(rs2, 12) == St.Heap.va() : Word(64n)}, K.P2({XE.Regs.get(rs2, 13) == St.Flat.va() : Word(64n)}, K.P2({XE.Regs.get(rs2, 14) == St.FnTab.va() : Word(64n)}, {XE.Regs.get(rs2, 15) == St.Data.va() : Word(64n)})),
        Op.p2.snd({XE.Regs.get(rs2, 5) == rbp : Word(64n)}, K.P2({XE.Regs.get(rs2, 12) == St.Heap.va() : Word(64n)}, K.P2({XE.Regs.get(rs2, 13) == St.Flat.va() : Word(64n)}, K.P2({XE.Regs.get(rs2, 14) == St.FnTab.va() : Word(64n)}, {XE.Regs.get(rs2, 15) == St.Data.va() : Word(64n)}))),
        Op.p2.snd({XE.Regs.get(rs2, 4) == rsp : Word(64n)}, K.P2({XE.Regs.get(rs2, 5) == rbp : Word(64n)}, K.P2({XE.Regs.get(rs2, 12) == St.Heap.va() : Word(64n)}, K.P2({XE.Regs.get(rs2, 13) == St.Flat.va() : Word(64n)}, K.P2({XE.Regs.get(rs2, 14) == St.FnTab.va() : Word(64n)}, {XE.Regs.get(rs2, 15) == St.Data.va() : Word(64n)})))), hp2)))))
      +hsl2 = Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(7n))), 11, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(11n)),
        {==}, {==}, Op.slot_regs_eq.set_rip(rs, rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(7n)), hsl1))
      +hc_jmp2: Mc.CodeSpan([Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(103), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 104, 96))], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip1, XW.U64.from_nat(7n)), erip2) :
          Mc.CodeSpan([Sd.Byte.from_u32(65), Sd.Byte.from_u32(255), Sd.Byte.from_u32(103), Sd.Byte.from_u32(Bool.pick(U32, is_flat, 104, 96))], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_jmp)
      +hs_jmp = step.jmp_r15(is_flat, e, rs2, xb, bits, er15_2, hbss, cs, hc_jmp2)
      +tgt = St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 104, 96)))
      +rs3 = XE.Regs.set_rip(rs2, tgt)
      +erip3: {XE.Regs.rip(rs3) == Bool.pick(Word(64n), is_flat, St.FlatGrow.va(), St.Grow.va()) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs3), tgt, Bool.pick(Word(64n), is_flat, St.FlatGrow.va(), St.Grow.va()),
          Mc.regs.rip.set_rip(rs2, tgt), hptr)
      +er11_3: {XE.Regs.get(rs3, 11) == Word.add(64n, rip1, XW.U64.from_nat(11n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 11), XE.Regs.get(rs2, 11), Word.add(64n, rip1, XW.U64.from_nat(11n)),
          St.regs.get.set_rip(rs2, 11, tgt), er11_2)
      +erbx3: {XE.Regs.get(rs3, 3) == H.W64(0, d) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 3), XE.Regs.get(rs2, 3), H.W64(0, d),
          St.regs.get.set_rip(rs2, 3, tgt), erbx2)
      +hp3 = Iv.pinned.set_rip(rs2, rsp, rbp, tgt, hp2)
      +hsl3 = Op.slot_regs_eq.set_rip(rs, rs2, tgt, hsl2)
      use_grow_stub(is_flat, e, rs3, xb, bits, rsp, rbp, p, d,
        step.grow_stub(is_flat, e, rs3, xb, bits, Bool.pick(Word(64n), is_flat, St.FlatGrow.va(), St.Grow.va()), rsp, rbp, p, d,
          hge1_p, hbss, erip3, erbx3, hp3, hp_mem, hal_rsp, hhi_rsp, hle_rsp, cs, hc_stub),
        GrowInstrOk(is_flat, e, rs, xb, bits, rsp, rbp, ctx, a, p, d, rest),
        +k_s => +rs4 => +xb_p => +bits2 => hge_s => hle_s => hs_stub => erip4_raw => hp4 => erbx4 => hsl34 => +hb_p =>
          +e2 = Grow.env_next(is_flat, e, p, d)
          +xb2 = Grow.bytes_next(is_flat, e, xb_p, p, d)
          +erip4: {XE.Regs.rip(rs4) == Word.add(64n, rip1, XW.U64.from_nat(11n)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs4), XE.Regs.get(rs3, 11), Word.add(64n, rip1, XW.U64.from_nat(11n)), erip4_raw, er11_3)
          +hsl04 = Op.slot_regs_ex.trans_same(rs, rs3, rs4, 3, hsl3, hsl34)
          +habove = Op.above_spill.of_lt_rsp(Word.sub(64n, rsp, XW.U64.from_nat(8n)), rbp, rsp, ctx, d_stk, rest, hhi_rbp, ersp_fs, hlt_sub8, hsf, hlen_d)
          +hstk_r1 = Op.stack_rel.of_regs(rs, rs4, xb, rbp, ctx, rest, hsl04, hstk_rest)
          +hstk_r2 = Op.stack_rel.below(rs4, xb, xb_p, rbp, ctx, rest, Word.sub(64n, rsp, XW.U64.from_nat(8n)), hal_rbp, habove, hb_p, hstk_r1)
          +hstk_r3 = grow_bytes.stack_rel(is_flat, e, xb_p, p, d, rs4, rbp, ctx, rest, hal_rbp, hhi_rbp, hstk_r2)
          +cs_p = Op.below.code_same(xb, xb_p, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb_p)
          +cs2 = grow_bytes.code_same(is_flat, e, xb_p, p, d, cs_p)
          +hc_st2: Mc.CodeSpan(bs_st, Mc.Env.bss(e2), Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), XE.Regs.rip(rs4)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs4), Word.add(64n, rip1, XW.U64.from_nat(11n)), erip4) : Mc.CodeSpan(bs_st, Mc.Env.bss(e2), Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), _);
             grow_env.code_span(is_flat, e, p, d, bs_st, Word.add(64n, rip1, XW.U64.from_nat(11n)), hc_st))
          +res_v: Sx.Wasm.Value = Sx.Wasm.Value.i32{Grow.res_u32(e, p, d)}
          +erbx4_v: {XE.Regs.get(rs4, 3) == St.Val64(res_v) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs4, 3), H.W64(0, Grow.res_u32(e, p, d)), St.Val64(res_v),
              erbx4, In.val64.i32_h(Grow.res_u32(e, p, d)))
          use_store_slot(e2, rs4, xb2, bits2, ctx, a, 3, rsp, rbp, rest, res_v,
            Op.step.store_slot(e2, rs4, xb2, bits2, ctx, a, 3, rsp, rbp, rest, res_v,
              {==}, ed, hlen_a, erbx4_v, hfs, hok, hp4, hstk_r3, cs2, hc_st2),
            GrowInstrOk(is_flat, e, rs, xb, bits, rsp, rbp, ctx, a, p, d, rest),
            +k_st => +rs5 => +xb5 => hle_st => hs_st => erip5_raw => hp5 => hb_st => hstk5 =>
              +erip5: {XE.Regs.rip(rs5) == Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Grow.instr_bs(is_flat, ctx, a)))) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs5),
                  Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(List.length(&2, Word(8n), bs_st))),
                  Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Grow.instr_bs(is_flat, ctx, a)))),
                  erip5_raw,
                  Equal.trans(Word(64n),
                    Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(List.length(&2, Word(8n), bs_st))),
                    Word.add(64n, Word.add(64n, rip1, XW.U64.from_nat(11n)), XW.U64.from_nat(List.length(&2, Word(8n), bs_st))),
                    Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Grow.instr_bs(is_flat, ctx, a)))),
                    Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), bs_st))), XE.Regs.rip(rs4), Word.add(64n, rip1, XW.U64.from_nat(11n)), erip4),
                    erip_end))
              +hb_p_m1 = Op.below.widen(xb, xb_p, Word.sub(64n, rsp, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp, U32.inc(Op.Ctx.m(ctx))), hle_m1, hb_p)
              +hs_pre = XSt.steps.trans(k_ld, 2n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs3, xb, bits),
                hs_ld, XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), Mc.StateOf(e, rs3, xb, bits), hs_lea, hs_jmp))
              +hs_mid = XSt.steps.trans(Nat.add(k_ld, 2n), k_s, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs3, xb, bits), Mc.StateOf(e2, rs4, xb2, bits2), hs_pre, hs_stub)
              +hs_all = XSt.steps.trans(Nat.add(Nat.add(k_ld, 2n), k_s), k_st, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e2, rs4, xb2, bits2), Mc.StateOf(e2, rs5, xb5, bits2), hs_mid, hs_st)
              +hle_pre = Op.nat.le.add(k_ld, 2n, 2n, 2n, hle_ld, {==})
              +hle_mid = Op.nat.le.add(Nat.add(k_ld, 2n), 4n, k_s, 40n, hle_pre, hle_s)
              +hle_all = Op.nat.le.add(Nat.add(Nat.add(k_ld, 2n), k_s), 44n, k_st, 2n, hle_mid, hle_st)
              +hge_all = nat.ge1.add_l(Nat.add(Nat.add(k_ld, 2n), k_s), k_st, nat.ge1.add_r(Nat.add(k_ld, 2n), k_s, hge_s))
              (Nat.add(Nat.add(Nat.add(k_ld, 2n), k_s), k_st), (rs5, (xb5, (bits2,
                (hge_all,
                (hle_all,
                (hs_all,
                (erip5,
                (hp5,
                ((xb_p, (hb_p_m1, hb_st)), hstk5)))))))))))))

def step.instr.grow_gen(+is_flat: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +d_stk: U32, +p: U32, +d: U32, +rest: List<&2, Sx.Wasm.Value>,
  +hge1_p: {U32.is_ge(p, 1) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64))) == H.W64(0, p) : Word(64n)},
  +hptr: {St.Bytes.load64(xb, H.W64(256, Bool.pick(U32, is_flat, 104, 96))) == Bool.pick(Word(64n), is_flat, St.FlatGrow.va(), St.Grow.va()) : Word(64n)},
  +hd_len: {U32.to_nat(d_stk) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hsf: Op.SpillsFit(ctx, d_stk),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{d}, rest}),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc_stub: Mc.CodeSpan(Grow.bytes(is_flat), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Bool.pick(Word(64n), is_flat, St.FlatGrow.va(), St.Grow.va())),
  +hc: Mc.CodeSpan(Grow.instr_bs(is_flat, ctx, U32.sub(d_stk, 1)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  GrowInstrOk(is_flat, e, rs, xb, bits, rsp, rbp, ctx, U32.sub(d_stk, 1), p, d, rest):
  step.instr.grow_gen.go(is_flat, e, rs, xb, bits, rsp, rbp, ctx, d_stk, p, d, rest,
    hge1_p, hbss, hp_mem, hptr, hd_len, hfs, hsf, hp, hstk, cs, hc_stub,
    grow_instr.split(is_flat, e, ctx, U32.sub(d_stk, 1), XE.Regs.rip(rs), hc))

def step.instr.grow(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +d_stk: U32, +p: U32, +d: U32, +rest: List<&2, Sx.Wasm.Value>,
  +hge1_p: {U32.is_ge(p, 1) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, 64)) == H.W64(0, p) : Word(64n)},
  +hptr: {St.Bytes.load64(xb, H.W64(256, 96)) == St.Grow.va() : Word(64n)},
  +hd_len: {U32.to_nat(d_stk) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hsf: Op.SpillsFit(ctx, d_stk),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{d}, rest}),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc_stub: Mc.CodeSpan(Grow.bytes(False{}), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), St.Grow.va()),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, U32.sub(d_stk, 1), Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, U32.sub(d_stk, 1), Ob.R.rbx(), o))), Xe.pure.grow(ctx, U32.sub(d_stk, 1))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  GrowInstrOk(False{}, e, rs, xb, bits, rsp, rbp, ctx, U32.sub(d_stk, 1), p, d, rest):
  step.instr.grow_gen(False{}, e, rs, xb, bits, rsp, rbp, ctx, d_stk, p, d, rest,
    hge1_p, hbss, hp_mem, hptr, hd_len, hfs, hsf, hp, hstk, cs, hc_stub, hc)

def step.instr.flat_grow(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +d_stk: U32, +p: U32, +d: U32, +rest: List<&2, Sx.Wasm.Value>,
  +hge1_p: {U32.is_ge(p, 1) == True{} : Bool},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +hp_mem: {St.Bytes.load64(xb, H.W64(256, 72)) == H.W64(0, p) : Word(64n)},
  +hptr: {St.Bytes.load64(xb, H.W64(256, 104)) == St.FlatGrow.va() : Word(64n)},
  +hd_len: {U32.to_nat(d_stk) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hsf: Op.SpillsFit(ctx, d_stk),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xb, rbp, ctx, Con{Sx.Wasm.Value.i32{d}, rest}),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc_stub: Mc.CodeSpan(Grow.bytes(True{}), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), St.FlatGrow.va()),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, U32.sub(d_stk, 1), Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, U32.sub(d_stk, 1), Ob.R.rbx(), o))), Xe.pure.flat_grow(ctx, U32.sub(d_stk, 1))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  GrowInstrOk(True{}, e, rs, xb, bits, rsp, rbp, ctx, U32.sub(d_stk, 1), p, d, rest):
  step.instr.grow_gen(True{}, e, rs, xb, bits, rsp, rbp, ctx, d_stk, p, d, rest,
    hge1_p, hbss, hp_mem, hptr, hd_len, hfs, hsf, hp, hstk, cs, hc_stub, hc)

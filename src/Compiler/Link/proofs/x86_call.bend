# Link: X86 function prologue, call, jump, and goto proofs
# ========================================================
#
# Proves:
# 1. Call/prologue/jump/goto micro-steps (Frame.sub, Pad, shl r11,4, call/jmp [r14+r11],
#    goto bounds & arity checks, Lea.rbp.rcx)
# 2. Out.prologue (push rbp; mov rbp, rsp; Frame.sub; Prologue.regs; Prologue.over)
#    + GhostLocals / LocalsAgree
# 3. Copy.args.over, Shift.args, Shift.if, Save.regs, Restore.regs
# 4. Emit.call (fast & slow enter/oos/resume), Emit.jump, Emit.goto (ok & trap)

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
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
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
import ./nums.bend as Nu
import ./x86_emit.bend as Xe
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc
import ./x86_op.bend as Op
import ./x86_instr.bend as In
import ./x86_ctrl.bend as Ct

def Bs() -> Data:
  List<&2, Word(8n)>

# 1. Env helpers & call/prologue/jump/goto micro-steps
# ----------------------------------------------------

def Env.calls(e: Mc.Env) -> List<&2, Nat>:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, calls, _, _, _}: calls

def Env.with_call(e: Mc.Env) -> Mc.Env:
  match e:
    case Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, grows, calls, stdin, stdout, mode}:
      Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, 1n+depth, pages, grows, XE.Calls.tail(calls), stdin, stdout, mode}

def env_with_call.code_span(+bs: Bs(), +e: Mc.Env, +va: Word(64n),
  hc: Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), va)) ->
  Mc.CodeSpan(bs, Mc.Env.bss(Env.with_call(e)), Mc.Env.lo(Env.with_call(e)), Mc.Env.hi(Env.with_call(e)), Mc.Env.m0(Env.with_call(e)), va):
  match e hc:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} hc0: hc0

def env_with_call.m0(e: Mc.Env) -> {Mc.Env.m0(Env.with_call(e)) == Mc.Env.m0(e) : XM.Bytes}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_with_call.bss(e: Mc.Env) -> {Mc.Env.bss(Env.with_call(e)) == Mc.Env.bss(e) : U32}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_with_call.vmas(e: Mc.Env) -> {Mc.Env.vmas(Env.with_call(e)) == Mc.Env.vmas(e) : List<&2, XM.Vma>}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_with_depth.code_span(+bs: Bs(), +e: Mc.Env, +d: Nat, +va: Word(64n),
  hc: Mc.CodeSpan(bs, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), va)) ->
  Mc.CodeSpan(bs, Mc.Env.bss(Mc.Env.with_depth(e, d)), Mc.Env.lo(Mc.Env.with_depth(e, d)), Mc.Env.hi(Mc.Env.with_depth(e, d)), Mc.Env.m0(Mc.Env.with_depth(e, d)), va):
  match e hc:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} hc0: hc0

def env_with_depth.m0(e: Mc.Env, +d: Nat) -> {Mc.Env.m0(Mc.Env.with_depth(e, d)) == Mc.Env.m0(e) : XM.Bytes}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_with_depth.bss(e: Mc.Env, +d: Nat) -> {Mc.Env.bss(Mc.Env.with_depth(e, d)) == Mc.Env.bss(e) : U32}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

# Vmas.can for arbitrary data offset [r15 + off .. r15 + off + sz)
def vmas.can.data_at(e: Mc.Env, +off: U32, +sz: U32, +nr: Bool, +nw: Bool,
  +hnc: {H.carry(off, sz) == False{} : Bool},
  +hle: {U32.is_le(U32.add(off, sz), Mc.Env.bss(e)) == True{} : Bool}) ->
  {XM.Vmas.can(Mc.Env.vmas(e), H.W64(256, off), H.W64(0, sz), nr, nw, False{}) == True{} : Bool}:
  match e hle:
    case Mc.Env{bss, lo, hi, _, batch, p0, p1, _, _, _, _, _, _, _, _} hle0:
      XMm.vmas.can.data(batch, p0, p1, bss, lo, hi, off, sz, nr, nw, hnc, hle0)

# For slots < 2^28: sext32(shln(slots, 3)) == Op.SlotOff(slots)
def shl3_sext.cat28(l28: Word(28n)) ->
  {XW.U64.sext32(H.bits(U32.shln(U32{W.cat(28n, 4n, l28, Word.zero(4n))}, 3n))) ==
   Op.SlotOff(U32{W.cat(28n, 4n, l28, Word.zero(4n))}) : Word(64n)}:
  match l28:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}

def shl3_sext.of_lt28(s: U32, h: {U32.is_lt(s, 268435456) == True{} : Bool}) ->
  {XW.U64.sext32(H.bits(U32.shln(s, 3n))) == Op.SlotOff(s) : Word(64n)}:
  match s h:
    case U32{+w} h0:
      +l28 = Sd.Word.low(28n, 4n, w)
      +eh4 = Mc.lt28.hi4(w, h0)
      +ew: {w == W.cat(28n, 4n, l28, Word.zero(4n)) : Word(32n)} =
        Equal.trans(Word(32n), w, W.cat(28n, 4n, l28, Sd.Word.high(28n, 4n, w)), W.cat(28n, 4n, l28, Word.zero(4n)),
          Equal.sym(Word(32n), W.cat(28n, 4n, l28, Sd.Word.high(28n, 4n, w)), w, W.cat.eta(28n, 4n, w)),
          Equal.cong(Word(4n), Word(32n), z => W.cat(28n, 4n, l28, z), Sd.Word.high(28n, 4n, w), Word.zero(4n), eh4))
      %Equal.sym(Word(32n), w, W.cat(28n, 4n, l28, Word.zero(4n)), ew) :
        {XW.U64.sext32(H.bits(U32.shln(U32{_}, 3n))) == Op.SlotOff(U32{_}) : Word(64n)}
      shl3_sext.cat28(l28)

# 48 81 EC <u32(imm)>: sub rsp, sext64(imm) (7B -> 1 step)
def step.sub_rsp_imm32(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +imm: U32,
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(K.app(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(129), Sd.Byte.from_u32(236)], Ob.Four(imm, Nil{})),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), fl),
        4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm)))), xb, bits))>:
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +imm64 = XW.U64.sext32(H.bits(imm))
  +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(72),
    K.app(Word(8n), [Sd.Byte.from_u32(129), Sd.Byte.from_u32(236)], Ob.Four(imm, Nil{})),
    8n, 7n, XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{4}, imm64},
    {==}, cs, hc,
    +tail =>
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(imm, tail)), Some{XD.ImmRes{imm64, 4n, tail}}, Dc.read.imm32.four(imm, tail)) :
        {XD.With.imm(3n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{4}, v})) ==
         Some{XD.Decoded{7n, XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{4}, imm64}}} : Maybe<&2, XD.Decoded>}
      {==})
  +rsp_eq: {XE.Regs.get(rs1, 4) == XE.Regs.get(rs, 4) : Word(64n)} = St.regs.get.set_rip(rs, 4, rip1)
  +diff = Word.sub(64n, XE.Regs.get(rs, 4), imm64)
  +fl = XW.Flags.sub(64n, XE.Regs.get(rs, 4), imm64, diff)
  +rs2_raw = XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs1, 4), imm64, Word.sub(64n, XE.Regs.get(rs1, 4), imm64))), 4, Word.sub(64n, XE.Regs.get(rs1, 4), imm64))
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, fl), 4, diff)
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Step.next{XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb))},
      XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb)), Mc.StateOf(e, rs2, xb, bits),
        Equal.trans(XE.State, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb)), Mc.StateOf(e, rs2_raw, xb, bits), Mc.StateOf(e, rs2, xb, bits),
          Mc.state.with_rm(e, rs, rs2_raw, xb, xb, bits),
          Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.sub(64n, z, imm64, Word.sub(64n, z, imm64))), 4, Word.sub(64n, z, imm64)), xb, bits),
            XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4), rsp_eq))))
  (fl, XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), e2))

# Ob.Frame.sub(slots): sub rsp, 8*slots (1 or 2 steps)
def FrameSubOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +slots: U32) -> Data:
  +bs = Xe.pure.bs(o => Ob.Frame.sub(slots, o), Xe.pure.frame_sub(slots))
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 2n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 4) == Word.sub(64n, XE.Regs.get(rs, 4), Op.SlotOff(slots)) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)},
         Op.SlotRegsEx(rs, rs2, 3)))))))))))>>

def use_sub_rsp_imm32(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +imm: U32,
  q: Sigma<&2, &2, XW.Flags, fl =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), fl),
        4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm)))), xb, bits))>,
  A: Type,
  f: @+fl: XW.Flags ->
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), fl),
        4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm)))), xb, bits)) -> A) -> A:
  (+fl, hs) = q
  f(fl, hs)

def dec.op.sub(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(41)), bs) == XD.Decode.alu_rm_r(pre, XS.AluOp.sub{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

def dec.op.add(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(1)), bs) == XD.Decode.alu_rm_r(pre, XS.AluOp.add{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

def step.frame_sub.if(sh: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +slots: U32,
  +esh: {U32.is_lt(slots, 268435456) == sh : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Frame.sub(slots, o), Xe.pure.frame_sub(slots)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  FrameSubOk(e, rs, xb, bits, slots):
  match sh esh:
    case True{} hlt:
      +bs_all = Xe.pure.bs(o => Ob.Frame.sub(slots, o), Xe.pure.frame_sub(slots))
      +imm = U32.shln(slots, 3n)
      +bs_t: Bs() = K.app(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(129), Sd.Byte.from_u32(236)], Ob.Four(imm, Nil{}))
      +et_raw: {bs_all == Xe.pure.bs(o => Ob.Out.u32(imm, Ob.Out.bytes([72, 129, 236], o)),
        Xe.pure.then(o => Ob.Out.bytes([72, 129, 236], o), o => Ob.Out.u32(imm, o), Xe.pure.bytes([72, 129, 236]), Xe.pure.u32(imm))) : Bs()} =
        (%Equal.sym(Bool, U32.is_lt(slots, 268435456), True{}, hlt) :
          {Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.Out.u32(imm, Ob.Out.bytes([72, 129, 236], o1)), o1 => Ob.Out.bytes([76, 41, 220], Ob.X.imm64(11, imm, U32.shrn(slots, 29n), o1)), o),
            Xe.pure.if(_, o1 => Ob.Out.u32(imm, Ob.Out.bytes([72, 129, 236], o1)), o1 => Ob.Out.bytes([76, 41, 220], Ob.X.imm64(11, imm, U32.shrn(slots, 29n), o1)),
              Xe.pure.then(o => Ob.Out.bytes([72, 129, 236], o), o => Ob.Out.u32(imm, o), Xe.pure.bytes([72, 129, 236]), Xe.pure.u32(imm)),
              Xe.pure.then(o => Ob.X.imm64(11, imm, U32.shrn(slots, 29n), o), o => Ob.Out.bytes([76, 41, 220], o), Xe.pure.imm64(11, imm, U32.shrn(slots, 29n)), Xe.pure.bytes([76, 41, 220])))) ==
           Xe.pure.bs(o => Ob.Out.u32(imm, Ob.Out.bytes([72, 129, 236], o)),
            Xe.pure.then(o => Ob.Out.bytes([72, 129, 236], o), o => Ob.Out.u32(imm, o), Xe.pure.bytes([72, 129, 236]), Xe.pure.u32(imm))) : Bs()}; {==})
      +et_th = Xe.pure.bs.then(o => Ob.Out.bytes([72, 129, 236], o), o => Ob.Out.u32(imm, o), Xe.pure.bytes([72, 129, 236]), Xe.pure.u32(imm))
      +et: {bs_all == bs_t : Bs()} =
        Equal.trans(Bs(), bs_all, Xe.pure.bs(o => Ob.Out.u32(imm, Ob.Out.bytes([72, 129, 236], o)),
          Xe.pure.then(o => Ob.Out.bytes([72, 129, 236], o), o => Ob.Out.u32(imm, o), Xe.pure.bytes([72, 129, 236]), Xe.pure.u32(imm))),
          bs_t, et_raw, Equal.trans(Bs(), Xe.pure.bs(o => Ob.Out.u32(imm, Ob.Out.bytes([72, 129, 236], o)),
          Xe.pure.then(o => Ob.Out.bytes([72, 129, 236], o), o => Ob.Out.u32(imm, o), Xe.pure.bytes([72, 129, 236]), Xe.pure.u32(imm))),
            K.app(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(129), Sd.Byte.from_u32(236)], Xe.pure.bs(o => Ob.Out.u32(imm, o), Xe.pure.u32(imm))),
            bs_t, et_th,
            Equal.cong(Bs(), Bs(), z => K.app(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(129), Sd.Byte.from_u32(236)], z),
              Xe.pure.bs(o => Ob.Out.u32(imm, o), Xe.pure.u32(imm)), Ob.Four(imm, Nil{}), {==})))
      +hc_t: Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%et : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      +elen: {List.length(&2, Word(8n), bs_all) == 7n : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), bs_all), List.length(&2, Word(8n), bs_t), 7n,
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, bs_t, et),
          Equal.trans(Nat, List.length(&2, Word(8n), bs_t), Nat.add(3n, List.length(&2, Word(8n), Ob.Four(imm, Nil{}))), 7n,
            Op.list.len.kapp(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(129), Sd.Byte.from_u32(236)], Ob.Four(imm, Nil{})), {==}))
      +eimm: {XW.U64.sext32(H.bits(imm)) == Op.SlotOff(slots) : Word(64n)} = shl3_sext.of_lt28(slots, hlt)
      use_sub_rsp_imm32(e, rs, xb, bits, imm, step.sub_rsp_imm32(e, rs, xb, bits, imm, cs, hc_t),
        FrameSubOk(e, rs, xb, bits, slots),
        +fl => hs =>
          +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))
          +rs2 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl), 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm))))
          +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs2), rip1, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
              Ct.rip.set_rip_fl_set(rs, rip1, fl, 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm))), {==}),
              Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), 7n, List.length(&2, Word(8n), bs_all), Equal.sym(Nat, List.length(&2, Word(8n), bs_all), 7n, elen)))
          +ersp2: {XE.Regs.get(rs2, 4) == Word.sub(64n, XE.Regs.get(rs, 4), Op.SlotOff(slots)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm))), Word.sub(64n, XE.Regs.get(rs, 4), Op.SlotOff(slots)),
              St.regs.get.set.eq(XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl), 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm))), {==}),
              Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, XE.Regs.get(rs, 4), z), XW.U64.sext32(H.bits(imm)), Op.SlotOff(slots), eimm))
          +hsl2 = Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl), 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm))), {==}, {==},
            Op.slot_regs_eq.set_flags(rs, XE.Regs.set_rip(rs, rip1), fl, Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs))))
          (1n, (rs2, ({==}, ({==}, (hs, (erip2, (ersp2,
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm))), 5, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm))), 12, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm))), 13, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm))), 14, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm))), 15, {==}, {==}, {==}),
             hsl2)))))))))))))
    case False{} hge:
      +bs_all = Xe.pure.bs(o => Ob.Frame.sub(slots, o), Xe.pure.frame_sub(slots))
      +lo = U32.shln(slots, 3n)
      +hi = U32.shrn(slots, 29n)
      +bs1 = Xe.pure.bs(o => Ob.X.imm64(11, lo, hi, o), Xe.pure.imm64(11, lo, hi))
      +bs2: Bs() = [Sd.Byte.from_u32(76), Sd.Byte.from_u32(41), Sd.Byte.from_u32(220)]
      +ef_raw: {bs_all == Xe.pure.bs(o => Ob.Out.bytes([76, 41, 220], Ob.X.imm64(11, lo, hi, o)),
        Xe.pure.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.Out.bytes([76, 41, 220], o), Xe.pure.imm64(11, lo, hi), Xe.pure.bytes([76, 41, 220]))) : Bs()} =
        (%Equal.sym(Bool, U32.is_lt(slots, 268435456), False{}, hge) :
          {Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.Out.u32(lo, Ob.Out.bytes([72, 129, 236], o1)), o1 => Ob.Out.bytes([76, 41, 220], Ob.X.imm64(11, lo, hi, o1)), o),
            Xe.pure.if(_, o1 => Ob.Out.u32(lo, Ob.Out.bytes([72, 129, 236], o1)), o1 => Ob.Out.bytes([76, 41, 220], Ob.X.imm64(11, lo, hi, o1)),
              Xe.pure.then(o => Ob.Out.bytes([72, 129, 236], o), o => Ob.Out.u32(lo, o), Xe.pure.bytes([72, 129, 236]), Xe.pure.u32(lo)),
              Xe.pure.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.Out.bytes([76, 41, 220], o), Xe.pure.imm64(11, lo, hi), Xe.pure.bytes([76, 41, 220])))) ==
           Xe.pure.bs(o => Ob.Out.bytes([76, 41, 220], Ob.X.imm64(11, lo, hi, o)),
            Xe.pure.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.Out.bytes([76, 41, 220], o), Xe.pure.imm64(11, lo, hi), Xe.pure.bytes([76, 41, 220]))) : Bs()}; {==})
      +ef_th = Xe.pure.bs.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.Out.bytes([76, 41, 220], o), Xe.pure.imm64(11, lo, hi), Xe.pure.bytes([76, 41, 220]))
      +ef: {bs_all == K.app(Word(8n), bs1, bs2) : Bs()} =
        Equal.trans(Bs(), bs_all, Xe.pure.bs(o => Ob.Out.bytes([76, 41, 220], Ob.X.imm64(11, lo, hi, o)),
          Xe.pure.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.Out.bytes([76, 41, 220], o), Xe.pure.imm64(11, lo, hi), Xe.pure.bytes([76, 41, 220]))),
          K.app(Word(8n), bs1, bs2), ef_raw, ef_th)
      +hc_k: Mc.CodeSpan(K.app(Word(8n), bs1, bs2), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%ef : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      +sp = Mc.code_span.split_k(bs1, bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc_k)
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))
      +elen1: {List.length(&2, Word(8n), bs1) == 10n : Nat} = {==}
      +elen: {List.length(&2, Word(8n), bs_all) == 13n : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), bs_all), List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), 13n,
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs1, bs2), ef),
          Equal.trans(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), Nat.add(List.length(&2, Word(8n), bs1), 3n), 13n,
            Op.list.len.kapp(Word(8n), bs1, bs2),
            Equal.cong(Nat, Nat, z => Nat.add(z, 3n), List.length(&2, Word(8n), bs1), 10n, elen1)))
      +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))), sp)
      +hc2_raw = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))), sp)
      +hs1 = Mc.step.imm64(e, rs, xb, bits, 11, lo, hi, {==}, cs, hc1)
      +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), 11, H.W64(hi, lo))
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} = Ct.rip.set_rip_set(rs, rip1, 11, H.W64(hi, lo), {==})
      +hc2: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.rr64(41, 4, 11, o), Xe.pure.rr64(41, 4, 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _);
         %elen1 : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_))); hc2_raw)
      +fl = XW.Flags.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11), Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)))
      +hs2 = Op.step.alu64.w(e, rs1, xb, bits, 41, XS.AluOp.sub{}, 4, 11, Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)), fl, dec.op.sub, {==}, {==}, {==}, cs, hc2)
      +rip2_raw = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))
      +rs2 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs1, rip2_raw), fl), 4, Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)))
      +erip2_13: {rip2_raw == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(13n)) : Word(64n)} =
        Equal.trans(Word(64n), rip2_raw, Word.add(64n, rip1, XW.U64.from_nat(3n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(13n)),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs1), rip1, erip1),
          Mc.add.rip.assoc(XE.Regs.rip(rs), 10n, 3n))
      +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2_raw, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
          Ct.rip.set_rip_fl_set(rs1, rip2_raw, fl, 4, Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)), {==}),
          Equal.trans(Word(64n), rip2_raw, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(13n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
            erip2_13, Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), 13n, List.length(&2, Word(8n), bs_all), Equal.sym(Nat, List.length(&2, Word(8n), bs_all), 13n, elen))))
      +ersp1: {XE.Regs.get(rs1, 4) == XE.Regs.get(rs, 4) : Word(64n)} = Ct.get_other.set_rip_set(rs, rip1, 11, H.W64(hi, lo), 4, {==}, {==}, {==})
      +er11_1: {XE.Regs.get(rs1, 11) == Op.SlotOff(slots) : Word(64n)} = St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), 11, H.W64(hi, lo), {==})
      +ersp2: {XE.Regs.get(rs2, 4) == Word.sub(64n, XE.Regs.get(rs, 4), Op.SlotOff(slots)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)), Word.sub(64n, XE.Regs.get(rs, 4), Op.SlotOff(slots)),
          St.regs.get.set.eq(XE.Regs.set_flags(XE.Regs.set_rip(rs1, rip2_raw), fl), 4, Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)), {==}),
          Equal.trans(Word(64n), Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)), Word.sub(64n, XE.Regs.get(rs, 4), XE.Regs.get(rs1, 11)), Word.sub(64n, XE.Regs.get(rs, 4), Op.SlotOff(slots)),
            Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XE.Regs.get(rs1, 11)), XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4), ersp1),
            Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, XE.Regs.get(rs, 4), z), XE.Regs.get(rs1, 11), Op.SlotOff(slots), er11_1)))
      +hsl1 = Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs, rip1), 11, H.W64(hi, lo), {==}, {==}, Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs)))
      +hsl2 = Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_flags(XE.Regs.set_rip(rs1, rip2_raw), fl), 4, Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)), {==}, {==},
        Op.slot_regs_eq.set_flags(rs, XE.Regs.set_rip(rs1, rip2_raw), fl, Op.slot_regs_eq.set_rip(rs, rs1, rip2_raw, hsl1)))
      (2n, (rs2, ({==}, ({==},
        (XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2),
        (erip2, (ersp2,
        (Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), Ct.get_other.set_rip_fl_set(rs1, rip2_raw, fl, 4, Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)), 5, {==}, {==}, {==}), Ct.get_other.set_rip_set(rs, rip1, 11, H.W64(hi, lo), 5, {==}, {==}, {==})),
        (Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), Ct.get_other.set_rip_fl_set(rs1, rip2_raw, fl, 4, Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)), 12, {==}, {==}, {==}), Ct.get_other.set_rip_set(rs, rip1, 11, H.W64(hi, lo), 12, {==}, {==}, {==})),
        (Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), Ct.get_other.set_rip_fl_set(rs1, rip2_raw, fl, 4, Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)), 13, {==}, {==}, {==}), Ct.get_other.set_rip_set(rs, rip1, 11, H.W64(hi, lo), 13, {==}, {==}, {==})),
        (Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), Ct.get_other.set_rip_fl_set(rs1, rip2_raw, fl, 4, Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)), 14, {==}, {==}, {==}), Ct.get_other.set_rip_set(rs, rip1, 11, H.W64(hi, lo), 14, {==}, {==}, {==})),
        (Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), Ct.get_other.set_rip_fl_set(rs1, rip2_raw, fl, 4, Word.sub(64n, XE.Regs.get(rs1, 4), XE.Regs.get(rs1, 11)), 15, {==}, {==}, {==}), Ct.get_other.set_rip_set(rs, rip1, 11, H.W64(hi, lo), 15, {==}, {==}, {==})),
         hsl2))))))))))))

def step.frame_sub(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +slots: U32,
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Frame.sub(slots, o), Xe.pure.frame_sub(slots)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  FrameSubOk(e, rs, xb, bits, slots):
  step.frame_sub.if(U32.is_lt(slots, 268435456), e, rs, xb, bits, slots, {==}, cs, hc)

# 48 83 EC 08 (sub rsp, 8) and 48 83 C4 08 (add rsp, 8)
def step.sub_rsp_8(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(236), Sd.Byte.from_u32(8)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl),
        4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), xb, bits))>:
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(72), [Sd.Byte.from_u32(131), Sd.Byte.from_u32(236), Sd.Byte.from_u32(8)],
    11n, 4n, XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{4}, XW.U64.from_nat(8n)}, {==}, cs, hc, +tail => {==})
  +diff = Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))
  +fl = XW.Flags.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n), diff)
  +rs2_raw = XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)))), 4, Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)))
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, fl), 4, diff)
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Step.next{XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb))}, XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb)), Mc.StateOf(e, rs2, xb, bits),
        Equal.trans(XE.State, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb)), Mc.StateOf(e, rs2_raw, xb, bits), Mc.StateOf(e, rs2, xb, bits),
          Mc.state.with_rm(e, rs, rs2_raw, xb, xb, bits),
          Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.sub(64n, z, XW.U64.from_nat(8n), Word.sub(64n, z, XW.U64.from_nat(8n)))), 4, Word.sub(64n, z, XW.U64.from_nat(8n))), xb, bits),
            XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4), St.regs.get.set_rip(rs, 4, rip1)))))
  (fl, XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), e2))

def step.add_rsp_8(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(196), Sd.Byte.from_u32(8)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl),
        4, Word.add(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), xb, bits))>:
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(72), [Sd.Byte.from_u32(131), Sd.Byte.from_u32(196), Sd.Byte.from_u32(8)],
    11n, 4n, XS.Instr.alu_imm{XS.AluOp.add{}, XS.Width.w64{}, XS.Op.reg{4}, XW.U64.from_nat(8n)}, {==}, cs, hc, +tail => {==})
  +sum = Word.add(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))
  +fl = XW.Flags.add(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n), sum)
  +rs2_raw = XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n), Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)))), 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)))
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, fl), 4, sum)
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Step.next{XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb))}, XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb)), Mc.StateOf(e, rs2, xb, bits),
        Equal.trans(XE.State, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb)), Mc.StateOf(e, rs2_raw, xb, bits), Mc.StateOf(e, rs2, xb, bits),
          Mc.state.with_rm(e, rs, rs2_raw, xb, xb, bits),
          Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.add(64n, z, XW.U64.from_nat(8n), Word.add(64n, z, XW.U64.from_nat(8n)))), 4, Word.add(64n, z, XW.U64.from_nat(8n))), xb, bits),
            XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4), St.regs.get.set_rip(rs, 4, rip1)))))
  (fl, XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), e2))

# 49 C1 E3 04: shl r11, 4 (4B -> 1 step; when u < 2^28, shl6(H.W64(0,u), 4) == H.W64(0, U32.shln(u, 4n)))
def shl4.cat28(l28: Word(28n)) ->
  {XW.U64.shl6(H.W64(0, U32{W.cat(28n, 4n, l28, Word.zero(4n))}), XW.U64.from_nat(4n)) ==
   H.W64(0, U32.shln(U32{W.cat(28n, 4n, l28, Word.zero(4n))}, 4n)) : Word(64n)}:
  match l28:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}

def shl4.w64_zero(u: U32, h: {U32.is_lt(u, 268435456) == True{} : Bool}) ->
  {XW.U64.shl6(H.W64(0, u), XW.U64.from_nat(4n)) == H.W64(0, U32.shln(u, 4n)) : Word(64n)}:
  match u h:
    case U32{+w} h0:
      +l28 = Sd.Word.low(28n, 4n, w)
      +eh4 = Mc.lt28.hi4(w, h0)
      +ew: {w == W.cat(28n, 4n, l28, Word.zero(4n)) : Word(32n)} =
        Equal.trans(Word(32n), w, W.cat(28n, 4n, l28, Sd.Word.high(28n, 4n, w)), W.cat(28n, 4n, l28, Word.zero(4n)),
          Equal.sym(Word(32n), W.cat(28n, 4n, l28, Sd.Word.high(28n, 4n, w)), w, W.cat.eta(28n, 4n, w)),
          Equal.cong(Word(4n), Word(32n), z => W.cat(28n, 4n, l28, z), Sd.Word.high(28n, 4n, w), Word.zero(4n), eh4))
      %Equal.sym(Word(32n), w, W.cat(28n, 4n, l28, Word.zero(4n)), ew) :
        {XW.U64.shl6(H.W64(0, U32{_}), XW.U64.from_nat(4n)) == H.W64(0, U32.shln(U32{_}, 4n)) : Word(64n)}
      shl4.cat28(l28)

def step.shl_r11_4.go(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +fl: XW.Flags, +bits2: List<&2, Bool>,
  ef: {XW.Bits.flags(bits) == (fl, bits2) : XW.Flags & List<&2, Bool>}) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl),
      11, XW.U64.shl6(XE.Regs.get(rs, 11), XW.U64.from_nat(4n))), xb, bits2)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(73), [Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)],
    11n, 4n, XS.Instr.shift_imm{XS.Width.w64{}, XS.ShiftOp.shl{}, XS.Op.reg{11}, 4}, {==}, cs, hc, +tail => {==})
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, fl), 11, XW.U64.shl6(XE.Regs.get(rs, 11), XW.U64.from_nat(4n)))
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits2)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Exec.shift.fb(Mc.StateOf(e, rs, xb, bits), rs1, Mc.Env.mem(e, xb), XS.Width.w64{}, XS.Op.reg{11}, XW.U64.shl6(XE.Regs.get(rs1, 11), XW.U64.from_nat(4n)), XW.Bits.flags(bits)),
      XE.Step.next{Mc.StateOf(e, rs2, xb, bits2)}, es,
      (%Equal.sym(XW.Flags & List<&2, Bool>, XW.Bits.flags(bits), (fl, bits2), ef) :
        {XE.Exec.shift.fb(Mc.StateOf(e, rs, xb, bits), rs1, Mc.Env.mem(e, xb), XS.Width.w64{}, XS.Op.reg{11}, XW.U64.shl6(XE.Regs.get(rs1, 11), XW.U64.from_nat(4n)), _) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits2)} : XE.Step};
       %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, rip1)) :
        {XE.Step.next{XE.State.with_rmb(Mc.StateOf(e, rs, xb, bits), XE.Regs.set(XE.Regs.set_flags(rs1, fl), 11, XW.U64.shl6(_, XW.U64.from_nat(4n))), Mc.Env.mem(e, xb), bits2)} == XE.Step.next{Mc.StateOf(e, rs2, xb, bits2)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rmb(Mc.StateOf(e, rs, xb, bits), rs2, Mc.Env.mem(e, xb), bits2), Mc.StateOf(e, rs2, xb, bits2),
         Mc.state.with_rmb(e, rs, rs2, xb, xb, bits, bits2))))
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits2), e2)

def step.shl_r11_4.aux(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  p: XW.Flags & List<&2, Bool>, ef: {XW.Bits.flags(bits) == p : XW.Flags & List<&2, Bool>}) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl),
        11, XW.U64.shl6(XE.Regs.get(rs, 11), XW.U64.from_nat(4n))), xb, bits2))>>:
  match p ef:
    case (+fl, +bits2) ef0:
      (fl, (bits2, step.shl_r11_4.go(e, rs, xb, bits, cs, hc, fl, bits2, ef0)))

def step.shl_r11_4(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl),
        11, XW.U64.shl6(XE.Regs.get(rs, 11), XW.U64.from_nat(4n))), xb, bits2))>>:
  step.shl_r11_4.aux(e, rs, xb, bits, cs, hc, XW.Bits.flags(bits), {==})

# Ea [r14 + r11] = H.W64(256, 1048576 + off)
def ea_fntab.addr(+rs: XE.Regs, +off: U32,
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er11: {XE.Regs.get(rs, 11) == H.W64(0, off) : Word(64n)},
  +hnc: {H.carry(1048576, off) == False{} : Bool}) ->
  {XE.Ea.addr(rs, XS.Ea.mem{Some{14}, Some{11}, 1, Word.zero(64n)}) == H.W64(256, U32.add(1048576, off)) : Word(64n)}:
  +ea: XS.Ea = XS.Ea.mem{Some{14}, Some{11}, 1, Word.zero(64n)}
  +e1: {XE.Ea.addr(rs, ea) == Word.add(64n, Word.add(64n, St.FnTab.va(), H.W64(0, off)), Word.zero(64n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs, 14), XE.Regs.get(rs, 11)), Word.zero(64n)),
      Word.add(64n, Word.add(64n, St.FnTab.va(), H.W64(0, off)), Word.zero(64n)),
      Mc.ea.base_idx(rs, 14, 11, Word.zero(64n)),
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 14), St.FnTab.va(), er14) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs, 11)), Word.zero(64n)) == Word.add(64n, Word.add(64n, St.FnTab.va(), H.W64(0, off)), Word.zero(64n)) : Word(64n)};
       %Equal.sym(Word(64n), XE.Regs.get(rs, 11), H.W64(0, off), er11) : {Word.add(64n, Word.add(64n, St.FnTab.va(), _), Word.zero(64n)) == Word.add(64n, Word.add(64n, St.FnTab.va(), H.W64(0, off)), Word.zero(64n)) : Word(64n)}; {==}))
  Equal.trans(Word(64n), XE.Ea.addr(rs, ea), Word.add(64n, St.FnTab.va(), H.W64(0, off)), H.W64(256, U32.add(1048576, off)),
    Equal.trans(Word(64n), XE.Ea.addr(rs, ea), Word.add(64n, Word.add(64n, St.FnTab.va(), H.W64(0, off)), Word.zero(64n)), Word.add(64n, St.FnTab.va(), H.W64(0, off)),
      e1, W.adc.zero(64n, Word.add(64n, St.FnTab.va(), H.W64(0, off)))),
    Equal.trans(Word(64n), Word.add(64n, H.W64(256, 1048576), H.W64(0, off)), H.W64(H.plus(256, 0, H.carry(1048576, off)), U32.add(1048576, off)), H.W64(256, U32.add(1048576, off)),
      H.add(256, 1048576, 0, off),
      (%Equal.sym(Bool, H.carry(1048576, off), False{}, hnc) : {H.W64(H.plus(256, 0, _), U32.add(1048576, off)) == H.W64(256, U32.add(1048576, off)) : Word(64n)}; {==})))

# 43 FF 14 1E: call qword [r14 + r11] (4B -> granted: 1 step; refused: out_of_stack)
def step.call_fn.ok.go(e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +off: U32,
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er11: {XE.Regs.get(rs, 11) == H.W64(0, off) : Word(64n)},
  +hnc: {H.carry(1048576, off) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, off), 8) == False{} : Bool},
  +hle_bss: {U32.is_le(U32.add(U32.add(1048576, off), 8), Mc.Env.bss(e)) == True{} : Bool},
  +hr_rsp1: Iv.StackRange(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))),
  +hgr: {XE.Calls.grant(Env.calls(e), 1n+Mc.Env.depth(e)) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(Env.with_call(e),
      XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), 4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))),
        St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off)))),
      St.Bytes.store64(xb, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), bits)):
  match e hle_bss hgr cs hc:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +grows, +calls, +stdin, +stdout, +mode} hle0 hgr0 cs0 hc0:
      +e0: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, grows, calls, stdin, stdout, mode}
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +ea: XS.Ea = XS.Ea.mem{Some{14}, Some{11}, 1, Word.zero(64n)}
      +es = Mc.step.of(e0, rs, xb, bits, Sd.Byte.from_u32(67), [Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
        11n, 4n, XS.Instr.call_rm{XS.Op.mem{ea}}, {==}, cs0, hc0, +tail => {==})
      +addr = H.W64(256, U32.add(1048576, off))
      +eaddr = ea_fntab.addr(rs1, off,
        Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), St.regs.get.set_rip(rs, 14, rip1), er14),
        Equal.trans(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), H.W64(0, off), St.regs.get.set_rip(rs, 11, rip1), er11), hnc)
      +tgt = St.Bytes.load64(xb, addr)
      +eld: {XM.Mem.load_u64(Mc.Env.mem(e0, xb), XE.Ea.addr(rs1, ea)) == Some{tgt} : Maybe<&2, Word(64n)>} =
        Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e0, xb), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e0, xb), addr), Some{tgt},
          Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e0, xb), z), XE.Ea.addr(rs1, ea), addr, eaddr),
          Mc.mem.load_u64.ok(e0, xb, addr, vmas.can.data_at(e0, U32.add(1048576, off), 8, True{}, False{}, hnc8, hle0)))
      +rsp1 = Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))
      +ersp1: {Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)) == rsp1 : Word(64n)} =
        Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4), St.regs.get.set_rip(rs, 4, rip1))
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} = Mc.regs.rip.set_rip(rs, rip1)
      +xb2 = St.Bytes.store64(xb, rsp1, rip1)
      +est: {XM.Mem.store_u64(Mc.Env.mem(e0, xb), rsp1, rip1) == Some{Mc.Env.mem(e0, xb2)} : Maybe<&2, XM.Mem>} =
        Mc.mem.store_u64.ok(e0, xb, rsp1, rip1, Op.vmas.can.stack(e0, rsp1, 8, False{}, True{}, hr_rsp1, {==}))
      +rs2 = XE.Regs.set_rip(XE.Regs.set(rs1, 4, rsp1), tgt)
      +e2: {XE.Exec.step(Mc.StateOf(e0, rs, xb, bits)) == XE.Step.next{Mc.StateOf(Env.with_call(e0), rs2, xb2, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e0, rs, xb, bits)),
          XE.Exec.call_rm.of(Mc.StateOf(e0, rs, xb, bits), rs1, Mc.Env.mem(e0, xb), XM.Mem.load_u64(Mc.Env.mem(e0, xb), XE.Ea.addr(rs1, ea))),
          XE.Step.next{Mc.StateOf(Env.with_call(e0), rs2, xb2, bits)}, es,
          (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e0, xb), XE.Ea.addr(rs1, ea)), Some{tgt}, eld) :
            {XE.Exec.call_rm.of(Mc.StateOf(e0, rs, xb, bits), rs1, Mc.Env.mem(e0, xb), _) == XE.Step.next{Mc.StateOf(Env.with_call(e0), rs2, xb2, bits)} : XE.Step};
           %Equal.sym(Bool, XE.Calls.grant(calls, 1n+depth), True{}, hgr0) :
            {XE.Exec.call.if(_, rs1, Mc.Env.mem(e0, xb), tgt, depth, pages, grows, calls, bits, stdin, stdout, mode) == XE.Step.next{Mc.StateOf(Env.with_call(e0), rs2, xb2, bits)} : XE.Step};
           %Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), rsp1, ersp1) :
            {XE.Exec.call.store(XM.Mem.store_u64(Mc.Env.mem(e0, xb), _, XE.Regs.rip(rs1)), XE.Regs.set_rip(XE.Regs.set(rs1, 4, _), tgt), depth, pages, grows, XE.Calls.tail(calls), bits, stdin, stdout, mode) == XE.Step.next{Mc.StateOf(Env.with_call(e0), rs2, xb2, bits)} : XE.Step};
           %Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) :
            {XE.Exec.call.store(XM.Mem.store_u64(Mc.Env.mem(e0, xb), rsp1, _), rs2, depth, pages, grows, XE.Calls.tail(calls), bits, stdin, stdout, mode) == XE.Step.next{Mc.StateOf(Env.with_call(e0), rs2, xb2, bits)} : XE.Step};
           %Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Mc.Env.mem(e0, xb), rsp1, rip1), Some{Mc.Env.mem(e0, xb2)}, est) :
            {XE.Exec.call.store(_, rs2, depth, pages, grows, XE.Calls.tail(calls), bits, stdin, stdout, mode) == XE.Step.next{Mc.StateOf(Env.with_call(e0), rs2, xb2, bits)} : XE.Step}; {==}))
      XSt.steps.one(Mc.StateOf(e0, rs, xb, bits), Mc.StateOf(Env.with_call(e0), rs2, xb2, bits), e2)

def step.call_fn.oos(e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +off: U32,
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er11: {XE.Regs.get(rs, 11) == H.W64(0, off) : Word(64n)},
  +hnc: {H.carry(1048576, off) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, off), 8) == False{} : Bool},
  +hle_bss: {U32.is_le(U32.add(U32.add(1048576, off), 8), Mc.Env.bss(e)) == True{} : Bool},
  +hgr: {XE.Calls.grant(Env.calls(e), 1n+Mc.Env.depth(e)) == False{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.out_of_stack{} : XE.Step}:
  match e hle_bss hgr cs hc:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +grows, +calls, +stdin, +stdout, +mode} hle0 hgr0 cs0 hc0:
      +e0: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, grows, calls, stdin, stdout, mode}
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +ea: XS.Ea = XS.Ea.mem{Some{14}, Some{11}, 1, Word.zero(64n)}
      +es = Mc.step.of(e0, rs, xb, bits, Sd.Byte.from_u32(67), [Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
        11n, 4n, XS.Instr.call_rm{XS.Op.mem{ea}}, {==}, cs0, hc0, +tail => {==})
      +addr = H.W64(256, U32.add(1048576, off))
      +eaddr = ea_fntab.addr(rs1, off,
        Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), St.regs.get.set_rip(rs, 14, rip1), er14),
        Equal.trans(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), H.W64(0, off), St.regs.get.set_rip(rs, 11, rip1), er11), hnc)
      +tgt = St.Bytes.load64(xb, addr)
      +eld: {XM.Mem.load_u64(Mc.Env.mem(e0, xb), XE.Ea.addr(rs1, ea)) == Some{tgt} : Maybe<&2, Word(64n)>} =
        Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e0, xb), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e0, xb), addr), Some{tgt},
          Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e0, xb), z), XE.Ea.addr(rs1, ea), addr, eaddr),
          Mc.mem.load_u64.ok(e0, xb, addr, vmas.can.data_at(e0, U32.add(1048576, off), 8, True{}, False{}, hnc8, hle0)))
      Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e0, rs, xb, bits)),
        XE.Exec.call_rm.of(Mc.StateOf(e0, rs, xb, bits), rs1, Mc.Env.mem(e0, xb), XM.Mem.load_u64(Mc.Env.mem(e0, xb), XE.Ea.addr(rs1, ea))),
        XE.Step.out_of_stack{}, es,
        (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e0, xb), XE.Ea.addr(rs1, ea)), Some{tgt}, eld) :
          {XE.Exec.call_rm.of(Mc.StateOf(e0, rs, xb, bits), rs1, Mc.Env.mem(e0, xb), _) == XE.Step.out_of_stack{} : XE.Step};
         %Equal.sym(Bool, XE.Calls.grant(calls, 1n+depth), False{}, hgr0) :
          {XE.Exec.call.if(_, rs1, Mc.Env.mem(e0, xb), tgt, depth, pages, grows, calls, bits, stdin, stdout, mode) == XE.Step.out_of_stack{} : XE.Step}; {==}))

# 43 FF 24 1E: jmp qword [r14 + r11] (4B -> 1 step)
def step.jmp_fn(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +off: U32,
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er11: {XE.Regs.get(rs, 11) == H.W64(0, off) : Word(64n)},
  +hnc: {H.carry(1048576, off) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, off), 8) == False{} : Bool},
  +hle_bss: {U32.is_le(U32.add(U32.add(1048576, off), 8), Mc.Env.bss(e)) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off)))), xb, bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +ea: XS.Ea = XS.Ea.mem{Some{14}, Some{11}, 1, Word.zero(64n)}
  +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(67), [Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)],
    11n, 4n, XS.Instr.jmp_rm{XS.Op.mem{ea}}, {==}, cs, hc, +tail => {==})
  +addr = H.W64(256, U32.add(1048576, off))
  +eaddr = ea_fntab.addr(rs1, off,
    Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), St.regs.get.set_rip(rs, 14, rip1), er14),
    Equal.trans(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), H.W64(0, off), St.regs.get.set_rip(rs, 11, rip1), er11), hnc)
  +tgt = St.Bytes.load64(xb, addr)
  +eld: {XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)) == Some{tgt} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e, xb), addr), Some{tgt},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e, xb), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      Mc.mem.load_u64.ok(e, xb, addr, vmas.can.data_at(e, U32.add(1048576, off), 8, True{}, False{}, hnc8, hle_bss)))
  +rs2 = XE.Regs.set_rip(rs, tgt)
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Exec.jmp_rm.of(Mc.StateOf(e, rs, xb, bits), rs1, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea))),
      XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)), Some{tgt}, eld) :
        {XE.Exec.jmp_rm.of(Mc.StateOf(e, rs, xb, bits), rs1, _) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
       %Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, tgt), rs2, Mc.regs.set_rip.set_rip(rs, rip1, tgt)) :
        {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), _)} == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2), Mc.StateOf(e, rs2, xb, bits),
         Mc.state.with_r(e, rs, rs2, xb, bits))))
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), e2)

# 48 89 EC 5D 43 FF 24 1E: mov rsp, rbp; pop rbp; jmp qword [r14 + r11] (8B -> 3 steps)
def step.tail_epilogue(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +off: U32, +rbp: Word(64n),
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er11: {XE.Regs.get(rs, 11) == H.W64(0, off) : Word(64n)},
  +hr_rbp: Iv.StackRange(rbp),
  +hnc: {H.carry(1048576, off) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, off), 8) == False{} : Bool},
  +hle_bss: {U32.is_le(U32.add(U32.add(1048576, off), 8), Mc.Env.bss(e)) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
                    Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XE.Regs, rs3 =>
    K.P2(XSt.Steps(3n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs3, xb, bits)),
    K.P2({XE.Regs.rip(rs3) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)},
    K.P2({XE.Regs.get(rs3, 4) == Word.add(64n, rbp, XW.U64.from_nat(8n)) : Word(64n)},
    K.P2({XE.Regs.get(rs3, 5) == St.Bytes.load64(xb, rbp) : Word(64n)},
    K.P2({XE.Regs.get(rs3, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs3, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs3, 14) == St.FnTab.va() : Word(64n)},
    K.P2({XE.Regs.get(rs3, 15) == XE.Regs.get(rs, 15) : Word(64n)},
         Op.SlotRegsEx(rs, rs3, 3)))))))))>:
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(3n))
  +rip2 = Word.add(64n, rip, XW.U64.from_nat(4n))
  +bs1: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236)]
  +bs23: Bs() = [Sd.Byte.from_u32(93), Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)]
  +bs3: Bs() = [Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)]
  +hc1 = Mc.code_span.l(bs1, bs23, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip, hc)
  +hc23 = Mc.code_span.r(bs1, bs23, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip, hc)
  +hc2 = Mc.code_span.l([Sd.Byte.from_u32(93)], bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc23)
  +hc3_a = Mc.code_span.r([Sd.Byte.from_u32(93)], bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc23)
  +hc3: Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2) =
    (%Mc.add.rip.assoc(rip, 3n, 1n) : Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_a)
  # 1. mov rsp, rbp
  +hs1 = Mc.step.rr64.mov(e, rs, xb, bits, 4, 5, {==}, {==}, cs, hc1)
  +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), 4, XE.Regs.get(rs, 5))
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} = Ct.rip.set_rip_set(rs, rip1, 4, XE.Regs.get(rs, 5), {==})
  +ersp1: {XE.Regs.get(rs1, 4) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 4), XE.Regs.get(rs, 5), rbp, St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), 4, XE.Regs.get(rs, 5), {==}), erbp)
  # 2. pop rbp
  +hc2_r: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.pop(5, o), Xe.pure.pop(5)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan([Sd.Byte.from_u32(93)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2)
  +hcan: {XM.Vmas.can(Mc.Env.vmas(e), XE.Regs.get(rs1, 4), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, 4), rbp, ersp1) : {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
     Op.vmas.can.stack(e, rbp, 8, True{}, False{}, hr_rbp, {==}))
  +hs2 = Mc.step.pop(e, rs1, xb, bits, 5, {==}, hcan, cs, hc2_r)
  +rip2_1 = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(1n))
  +rs2 = XE.Regs.set(XE.Regs.set(XE.Regs.set_rip(rs1, rip2_1), 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n))), 5, St.Bytes.load64(xb, XE.Regs.get(rs1, 4)))
  +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2_1, rip2,
      Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(XE.Regs.set(XE.Regs.set_rip(rs1, rip2_1), 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)))), rip2_1,
        St.regs.rip.set(XE.Regs.set(XE.Regs.set_rip(rs1, rip2_1), 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n))), 5, St.Bytes.load64(xb, XE.Regs.get(rs1, 4)), {==}),
        Ct.rip.set_rip_set(rs1, rip2_1, 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), {==})),
      Equal.trans(Word(64n), rip2_1, Word.add(64n, rip1, XW.U64.from_nat(1n)), rip2,
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(1n)), XE.Regs.rip(rs1), rip1, erip1), Mc.add.rip.assoc(rip, 3n, 1n)))
  +rs2_a = XE.Regs.set(XE.Regs.set_rip(rs1, rip2_1), 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)))
  +er14_2: {XE.Regs.get(rs2, 14) == St.FnTab.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs2_a, 14), St.FnTab.va(),
      St.regs.get.set.ne(rs2_a, 5, 14, St.Bytes.load64(xb, XE.Regs.get(rs1, 4)), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs2_a, 14), XE.Regs.get(rs1, 14), St.FnTab.va(),
        Ct.get_other.set_rip_set(rs1, rip2_1, 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), 14, {==}, {==}, {==}),
        Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), Ct.get_other.set_rip_set(rs, rip1, 4, XE.Regs.get(rs, 5), 14, {==}, {==}, {==}), er14)))
  +er11_2: {XE.Regs.get(rs2, 11) == H.W64(0, off) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 11), XE.Regs.get(rs2_a, 11), H.W64(0, off),
      St.regs.get.set.ne(rs2_a, 5, 11, St.Bytes.load64(xb, XE.Regs.get(rs1, 4)), {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs2_a, 11), XE.Regs.get(rs1, 11), H.W64(0, off),
        Ct.get_other.set_rip_set(rs1, rip2_1, 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), 11, {==}, {==}, {==}),
        Equal.trans(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), H.W64(0, off), Ct.get_other.set_rip_set(rs, rip1, 4, XE.Regs.get(rs, 5), 11, {==}, {==}, {==}), er11)))
  # 3. jmp qword [r14 + r11]
  +hc3_r: Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3)
  +hs3 = step.jmp_fn(e, rs2, xb, bits, off, er14_2, er11_2, hnc, hnc8, hle_bss, cs, hc3_r)
  +tgt = St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off)))
  +rs3 = XE.Regs.set_rip(rs2, tgt)
  +hsl1 = Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs, rip1), 4, XE.Regs.get(rs, 5), {==}, {==}, Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs)))
  +hsl2 = Op.slot_regs_eq.set_reserved(rs, rs2_a, 5, St.Bytes.load64(xb, XE.Regs.get(rs1, 4)), {==}, {==},
    Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs1, rip2_1), 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), {==}, {==},
      Op.slot_regs_eq.set_rip(rs, rs1, rip2_1, hsl1)))
  +hsl3 = Op.slot_regs_eq.set_rip(rs, rs2, tgt, hsl2)
  (rs3,
    (XSt.steps.trans(2n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), Mc.StateOf(e, rs3, xb, bits),
       XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2), hs3),
    (Mc.regs.rip.set_rip(rs2, tgt),
    (Equal.trans(Word(64n), XE.Regs.get(rs3, 4), XE.Regs.get(rs2, 4), Word.add(64n, rbp, XW.U64.from_nat(8n)), St.regs.get.set_rip(rs2, 4, tgt),
      Equal.trans(Word(64n), XE.Regs.get(rs2, 4), XE.Regs.get(rs2_a, 4), Word.add(64n, rbp, XW.U64.from_nat(8n)),
        St.regs.get.set.ne(rs2_a, 5, 4, St.Bytes.load64(xb, XE.Regs.get(rs1, 4)), {==}, {==}, {==}),
        Equal.trans(Word(64n), XE.Regs.get(rs2_a, 4), Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), Word.add(64n, rbp, XW.U64.from_nat(8n)),
          St.regs.get.set.eq(XE.Regs.set_rip(rs1, rip2_1), 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), {==}),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs1, 4), rbp, ersp1)))),
    (Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), St.Bytes.load64(xb, rbp), St.regs.get.set_rip(rs2, 5, tgt),
      Equal.trans(Word(64n), XE.Regs.get(rs2, 5), St.Bytes.load64(xb, XE.Regs.get(rs1, 4)), St.Bytes.load64(xb, rbp),
        St.regs.get.set.eq(rs2_a, 5, St.Bytes.load64(xb, XE.Regs.get(rs1, 4)), {==}),
        Equal.cong(Word(64n), Word(64n), z => St.Bytes.load64(xb, z), XE.Regs.get(rs1, 4), rbp, ersp1))),
    (Equal.trans(Word(64n), XE.Regs.get(rs3, 12), XE.Regs.get(rs2, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs2, 12, tgt),
      Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs2_a, 12), XE.Regs.get(rs, 12), St.regs.get.set.ne(rs2_a, 5, 12, St.Bytes.load64(xb, XE.Regs.get(rs1, 4)), {==}, {==}, {==}),
        Equal.trans(Word(64n), XE.Regs.get(rs2_a, 12), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), Ct.get_other.set_rip_set(rs1, rip2_1, 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), 12, {==}, {==}, {==}), Ct.get_other.set_rip_set(rs, rip1, 4, XE.Regs.get(rs, 5), 12, {==}, {==}, {==})))),
    (Equal.trans(Word(64n), XE.Regs.get(rs3, 13), XE.Regs.get(rs2, 13), XE.Regs.get(rs, 13), St.regs.get.set_rip(rs2, 13, tgt),
      Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs2_a, 13), XE.Regs.get(rs, 13), St.regs.get.set.ne(rs2_a, 5, 13, St.Bytes.load64(xb, XE.Regs.get(rs1, 4)), {==}, {==}, {==}),
        Equal.trans(Word(64n), XE.Regs.get(rs2_a, 13), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), Ct.get_other.set_rip_set(rs1, rip2_1, 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), 13, {==}, {==}, {==}), Ct.get_other.set_rip_set(rs, rip1, 4, XE.Regs.get(rs, 5), 13, {==}, {==}, {==})))),
    (Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), St.FnTab.va(), St.regs.get.set_rip(rs2, 14, tgt), er14_2),
    (Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), XE.Regs.get(rs, 15), St.regs.get.set_rip(rs2, 15, tgt),
      Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs2_a, 15), XE.Regs.get(rs, 15), St.regs.get.set.ne(rs2_a, 5, 15, St.Bytes.load64(xb, XE.Regs.get(rs1, 4)), {==}, {==}, {==}),
        Equal.trans(Word(64n), XE.Regs.get(rs2_a, 15), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), Ct.get_other.set_rip_set(rs1, rip2_1, 4, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), 15, {==}, {==}, {==}), Ct.get_other.set_rip_set(rs, rip1, 4, XE.Regs.get(rs, 5), 15, {==}, {==}, {==})))),
     hsl3)))))))))

# 4D 3B 5F 50: cmp r11, [r15 + 80] (4B -> 1 step)
def step.cmp_r11_nf(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hbss: {U32.is_ge(Mc.Env.bss(e), 1048576) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(77), Sd.Byte.from_u32(59), Sd.Byte.from_u32(95), Sd.Byte.from_u32(80)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))),
      XW.Flags.sub(64n, XE.Regs.get(rs, 11), St.Bytes.load64(xb, H.W64(256, 80)),
        Word.sub(64n, XE.Regs.get(rs, 11), St.Bytes.load64(xb, H.W64(256, 80))))), xb, bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.from_nat(80n)}
  +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(77), [Sd.Byte.from_u32(59), Sd.Byte.from_u32(95), Sd.Byte.from_u32(80)],
    11n, 4n, XS.Instr.alu{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{11}, XS.Op.mem{ea}}, {==}, cs, hc, +tail => {==})
  +addr = H.W64(256, 80)
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.from_nat(80n)), addr,
      Mc.ea.base(rs1, 15, XW.U64.from_nat(80n)),
      (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15)) :
        {Word.add(64n, _, XW.U64.from_nat(80n)) == addr : Word(64n)}; {==}))
  +nfv = St.Bytes.load64(xb, addr)
  +eld: {XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)) == Some{nfv} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e, xb), addr), Some{nfv},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e, xb), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      Mc.mem.load_u64.ok(e, xb, addr, Ct.vmas.can.data_small(e, 80, True{}, False{}, hbss, {==}, {==})))
  +rs2_raw = XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs1, 11), nfv, Word.sub(64n, XE.Regs.get(rs1, 11), nfv)))
  +rs2 = XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs, 11), nfv, Word.sub(64n, XE.Regs.get(rs, 11), nfv)))
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Exec.alu2.of(Mc.StateOf(e, rs, xb, bits), rs1, Mc.Env.mem(e, xb), XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{11}, Some{XE.Regs.get(rs1, 11)}, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea))),
      XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)), Some{nfv}, eld) :
        {XE.Exec.alu2.of(Mc.StateOf(e, rs, xb, bits), rs1, Mc.Env.mem(e, xb), XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{11}, Some{XE.Regs.get(rs1, 11)}, _) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw), Mc.StateOf(e, rs2, xb, bits),
         Equal.trans(XE.State, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw), Mc.StateOf(e, rs2_raw, xb, bits), Mc.StateOf(e, rs2, xb, bits),
           Mc.state.with_r(e, rs, rs2_raw, xb, bits),
           Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set_flags(rs1, XW.Flags.sub(64n, z, nfv, Word.sub(64n, z, nfv))), xb, bits),
             XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, rip1))))))
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), e2)

# 72 02: jb +2 (2B -> if CF==True rip+4 else rip+2)
def step.jb_rel8_2.if(take: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +et: {XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs)) == take : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(114), Sd.Byte.from_u32(2)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Bool.pick(Nat, take, 4n, 2n)))), xb, bits)):
  match take et:
    case True{} et1:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(114), [Sd.Byte.from_u32(2)],
        13n, 2n, XS.Instr.jcc_rel{XW.Cond.b{}, XW.U64.from_nat(2n)}, {==}, cs, hc, +tail => {==})
      +efl1: {XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs1)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs)), True{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.b{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), et1)
      +rs2 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(4n)))
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xb, bits), rs1, XW.U64.from_nat(2n)),
          XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs1)), True{}, efl1) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xb, bits), rs1, XW.U64.from_nat(2n)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
           %Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(2n)), Word.add(64n, rip, XW.U64.from_nat(4n)),
             Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(2n)), Word.add(64n, rip1, XW.U64.from_nat(2n)), Word.add(64n, rip, XW.U64.from_nat(4n)),
               Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs1), rip1, Mc.regs.rip.set_rip(rs, rip1)), Mc.add.rip.assoc(rip, 2n, 2n))) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), XE.Regs.set_rip(rs1, _))} == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
           %Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, Word.add(64n, rip, XW.U64.from_nat(4n))), rs2, Mc.regs.set_rip.set_rip(rs, rip1, Word.add(64n, rip, XW.U64.from_nat(4n)))) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), _)} == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2), Mc.StateOf(e, rs2, xb, bits), Mc.state.with_r(e, rs, rs2, xb, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), e2)
    case False{} et0:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(114), [Sd.Byte.from_u32(2)],
        13n, 2n, XS.Instr.jcc_rel{XW.Cond.b{}, XW.U64.from_nat(2n)}, {==}, cs, hc, +tail => {==})
      +efl0: {XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs1)) == False{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs)), False{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.b{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), et0)
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs1, xb, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xb, bits), rs1, XW.U64.from_nat(2n)),
          XE.Step.next{Mc.StateOf(e, rs1, xb, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs1)), False{}, efl0) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xb, bits), rs1, XW.U64.from_nat(2n)) == XE.Step.next{Mc.StateOf(e, rs1, xb, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs1), Mc.StateOf(e, rs1, xb, bits), Mc.state.with_r(e, rs, rs1, xb, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), e2)

# 74 02: je +2 (2B -> if ZF==True rip+4 else rip+2)
def step.je_rel8_2.if(take: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +et: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)) == take : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Bool.pick(Nat, take, 4n, 2n)))), xb, bits)):
  match take et:
    case True{} et1:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(116), [Sd.Byte.from_u32(2)],
        13n, 2n, XS.Instr.jcc_rel{XW.Cond.e{}, XW.U64.from_nat(2n)}, {==}, cs, hc, +tail => {==})
      +efl1: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), True{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.e{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), et1)
      +rs2 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(4n)))
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xb, bits), rs1, XW.U64.from_nat(2n)),
          XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), True{}, efl1) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xb, bits), rs1, XW.U64.from_nat(2n)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
           %Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(2n)), Word.add(64n, rip, XW.U64.from_nat(4n)),
             Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(2n)), Word.add(64n, rip1, XW.U64.from_nat(2n)), Word.add(64n, rip, XW.U64.from_nat(4n)),
               Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs1), rip1, Mc.regs.rip.set_rip(rs, rip1)), Mc.add.rip.assoc(rip, 2n, 2n))) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), XE.Regs.set_rip(rs1, _))} == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
           %Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, Word.add(64n, rip, XW.U64.from_nat(4n))), rs2, Mc.regs.set_rip.set_rip(rs, rip1, Word.add(64n, rip, XW.U64.from_nat(4n)))) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), _)} == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2), Mc.StateOf(e, rs2, xb, bits), Mc.state.with_r(e, rs, rs2, xb, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), e2)
    case False{} et0:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(116), [Sd.Byte.from_u32(2)],
        13n, 2n, XS.Instr.jcc_rel{XW.Cond.e{}, XW.U64.from_nat(2n)}, {==}, cs, hc, +tail => {==})
      +efl0: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)) == False{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), False{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.e{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), et0)
      +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs1, xb, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xb, bits), rs1, XW.U64.from_nat(2n)),
          XE.Step.next{Mc.StateOf(e, rs1, xb, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), False{}, efl0) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xb, bits), rs1, XW.U64.from_nat(2n)) == XE.Step.next{Mc.StateOf(e, rs1, xb, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs1), Mc.StateOf(e, rs1, xb, bits), Mc.state.with_r(e, rs, rs1, xb, bits))))
      XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), e2)

# 4B 81 7C 1E 08 <u32(t)>: cmp qword [r14 + r11 + 8], sext64(t) (9B -> 1 step)
def ea_fntab8.addr(+rs: XE.Regs, +off: U32,
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er11: {XE.Regs.get(rs, 11) == H.W64(0, off) : Word(64n)},
  +hnc: {H.carry(1048576, off) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, off), 8) == False{} : Bool}) ->
  {XE.Ea.addr(rs, XS.Ea.mem{Some{14}, Some{11}, 1, XW.U64.from_nat(8n)}) == H.W64(256, U32.add(U32.add(1048576, off), 8)) : Word(64n)}:
  +ea: XS.Ea = XS.Ea.mem{Some{14}, Some{11}, 1, XW.U64.from_nat(8n)}
  +e1: {XE.Ea.addr(rs, ea) == Word.add(64n, Word.add(64n, St.FnTab.va(), H.W64(0, off)), XW.U64.from_nat(8n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs, 14), XE.Regs.get(rs, 11)), XW.U64.from_nat(8n)),
      Word.add(64n, Word.add(64n, St.FnTab.va(), H.W64(0, off)), XW.U64.from_nat(8n)),
      Mc.ea.base_idx(rs, 14, 11, XW.U64.from_nat(8n)),
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 14), St.FnTab.va(), er14) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs, 11)), XW.U64.from_nat(8n)) == Word.add(64n, Word.add(64n, St.FnTab.va(), H.W64(0, off)), XW.U64.from_nat(8n)) : Word(64n)};
       %Equal.sym(Word(64n), XE.Regs.get(rs, 11), H.W64(0, off), er11) : {Word.add(64n, Word.add(64n, St.FnTab.va(), _), XW.U64.from_nat(8n)) == Word.add(64n, Word.add(64n, St.FnTab.va(), H.W64(0, off)), XW.U64.from_nat(8n)) : Word(64n)}; {==}))
  +e_base: {Word.add(64n, St.FnTab.va(), H.W64(0, off)) == H.W64(256, U32.add(1048576, off)) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, H.W64(256, 1048576), H.W64(0, off)), H.W64(H.plus(256, 0, H.carry(1048576, off)), U32.add(1048576, off)), H.W64(256, U32.add(1048576, off)),
      H.add(256, 1048576, 0, off),
      (%Equal.sym(Bool, H.carry(1048576, off), False{}, hnc) : {H.W64(H.plus(256, 0, _), U32.add(1048576, off)) == H.W64(256, U32.add(1048576, off)) : Word(64n)}; {==}))
  Equal.trans(Word(64n), XE.Ea.addr(rs, ea), Word.add(64n, H.W64(256, U32.add(1048576, off)), H.W64(0, 8)), H.W64(256, U32.add(U32.add(1048576, off), 8)),
    Equal.trans(Word(64n), XE.Ea.addr(rs, ea), Word.add(64n, Word.add(64n, St.FnTab.va(), H.W64(0, off)), XW.U64.from_nat(8n)), Word.add(64n, H.W64(256, U32.add(1048576, off)), H.W64(0, 8)),
      e1, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), Word.add(64n, St.FnTab.va(), H.W64(0, off)), H.W64(256, U32.add(1048576, off)), e_base)),
    Equal.trans(Word(64n), Word.add(64n, H.W64(256, U32.add(1048576, off)), H.W64(0, 8)), H.W64(H.plus(256, 0, H.carry(U32.add(1048576, off), 8)), U32.add(U32.add(1048576, off), 8)), H.W64(256, U32.add(U32.add(1048576, off), 8)),
      H.add(256, U32.add(1048576, off), 0, 8),
      (%Equal.sym(Bool, H.carry(U32.add(1048576, off), 8), False{}, hnc8) : {H.W64(H.plus(256, 0, _), U32.add(U32.add(1048576, off), 8)) == H.W64(256, U32.add(U32.add(1048576, off), 8)) : Word(64n)}; {==})))

def step.cmp_fn_arity(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +off: U32, +t: U32,
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er11: {XE.Regs.get(rs, 11) == H.W64(0, off) : Word(64n)},
  +hnc: {H.carry(1048576, off) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, off), 8) == False{} : Bool},
  +hnc16: {H.carry(U32.add(U32.add(1048576, off), 8), 8) == False{} : Bool},
  +hle_bss: {U32.is_le(U32.add(U32.add(U32.add(1048576, off), 8), 8), Mc.Env.bss(e)) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(K.app(Word(8n), [Sd.Byte.from_u32(75), Sd.Byte.from_u32(129), Sd.Byte.from_u32(124), Sd.Byte.from_u32(30), Sd.Byte.from_u32(8)], Ob.Four(t, Nil{})),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(9n))),
      XW.Flags.sub(64n, St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, off), 8))), XW.U64.sext32(H.bits(t)),
        Word.sub(64n, St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, off), 8))), XW.U64.sext32(H.bits(t))))), xb, bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(9n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +ea: XS.Ea = XS.Ea.mem{Some{14}, Some{11}, 1, XW.U64.from_nat(8n)}
  +t64 = XW.U64.sext32(H.bits(t))
  +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(75),
    K.app(Word(8n), [Sd.Byte.from_u32(129), Sd.Byte.from_u32(124), Sd.Byte.from_u32(30), Sd.Byte.from_u32(8)], Ob.Four(t, Nil{})),
    6n, 9n, XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{ea}, t64},
    {==}, cs, hc,
    +tail =>
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(t, tail)), Some{XD.ImmRes{t64, 4n, tail}}, Dc.read.imm32.four(t, tail)) :
        {XD.With.imm(5n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{ea}, v})) ==
         Some{XD.Decoded{9n, XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{ea}, t64}}} : Maybe<&2, XD.Decoded>}
      {==})
  +addr = H.W64(256, U32.add(U32.add(1048576, off), 8))
  +eaddr = ea_fntab8.addr(rs1, off,
    Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), St.regs.get.set_rip(rs, 14, rip1), er14),
    Equal.trans(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), H.W64(0, off), St.regs.get.set_rip(rs, 11, rip1), er11), hnc, hnc8)
  +arv = St.Bytes.load64(xb, addr)
  +eld: {XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)) == Some{arv} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e, xb), addr), Some{arv},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e, xb), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      Mc.mem.load_u64.ok(e, xb, addr, vmas.can.data_at(e, U32.add(U32.add(1048576, off), 8), 8, True{}, False{}, hnc16, hle_bss)))
  +rs2 = XE.Regs.set_flags(rs1, XW.Flags.sub(64n, arv, t64, Word.sub(64n, arv, t64)))
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Exec.alu1.of(Mc.StateOf(e, rs, xb, bits), rs1, Mc.Env.mem(e, xb), XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{ea}, t64, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea))),
      XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)), Some{arv}, eld) :
        {XE.Exec.alu1.of(Mc.StateOf(e, rs, xb, bits), rs1, Mc.Env.mem(e, xb), XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{ea}, t64, _) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2), Mc.StateOf(e, rs2, xb, bits), Mc.state.with_r(e, rs, rs2, xb, bits))))
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), e2)

# Condition evaluation lemmas for jb (b) and je (e) on Flags.sub
def cond.b.sub(+a: Word(64n), +b: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.b{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))) == XW.U64.lt_u(a, b) : Bool}:
  X.cond.b.sub(64n, a, b)

def cond.e.sub(+a: Word(64n), +b: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.e{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))) == XW.U64.eq(a, b) : Bool}:
  Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))),
    Sd.Word.is_zero(64n, Word.sub(64n, a, b)), XW.U64.eq(a, b),
    X.cond.e.sub(64n, a, b), Op.cmp.eq(64n, a, b))

# Ob.Lea.rbp.rcx(slot): rcx = Iv.SlotAddr(rbp, slot) (1 or 3 steps)
def step.lea_rbp_rcx_short(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +slot: U32,
  +hlt: {U32.is_lt(slot, 268435456) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(K.app(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(141), Sd.Byte.from_u32(141)], Ob.Four(Ob.Neg8.lo(slot), Nil{})),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot)), xb, bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +disp = XW.U64.sext32(H.bits(Ob.Neg8.lo(slot)))
  +ea: XS.Ea = XS.Ea.mem{Some{5}, None{}, 1, disp}
  +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(72),
    K.app(Word(8n), [Sd.Byte.from_u32(141), Sd.Byte.from_u32(141)], Ob.Four(Ob.Neg8.lo(slot), Nil{})),
    8n, 7n, XS.Instr.lea{1, ea}, {==}, cs, hc,
    +tail =>
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(Ob.Neg8.lo(slot), tail)), Some{XD.ImmRes{disp, 4n, tail}}, Dc.read.imm32.four(Ob.Neg8.lo(slot), tail)) :
        {XD.With.modrm.of(XD.Modrm.with_disp(1, Some{5}, None{}, 1, 1n, _), reg => op => l => rs => XD.Decode.lea.op(2n, reg, op, l)) ==
         Some{XD.Decoded{7n, XS.Instr.lea{1, ea}}} : Maybe<&2, XD.Decoded>}
      {==})
  +edisp: {disp == Iv.Neg8(slot) : Word(64n)} = Mc.neg8.sext32(slot, hlt)
  +eaddr: {XE.Ea.addr(rs1, ea) == Iv.SlotAddr(XE.Regs.get(rs, 5), slot) : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs, 5), Iv.Neg8(slot)), Iv.SlotAddr(XE.Regs.get(rs, 5), slot),
      Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 5), disp), Word.add(64n, XE.Regs.get(rs, 5), Iv.Neg8(slot)),
        Mc.ea.base(rs1, 5, disp),
        Equal.trans(Word(64n), Word.add(64n, XE.Regs.get(rs1, 5), disp), Word.add(64n, XE.Regs.get(rs, 5), disp), Word.add(64n, XE.Regs.get(rs, 5), Iv.Neg8(slot)),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, disp), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), St.regs.get.set_rip(rs, 5, rip1)),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, XE.Regs.get(rs, 5), z), disp, Iv.Neg8(slot), edisp))),
      Mc.add.neg8(XE.Regs.get(rs, 5), slot))
  +rs2_raw = XE.Regs.set(rs1, 1, XE.Ea.addr(rs1, ea))
  +rs2 = XE.Regs.set(rs1, 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot))
  +e2: {XE.Exec.step(Mc.StateOf(e, rs, xb, bits)) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw)}, XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw), Mc.StateOf(e, rs2, xb, bits),
        Equal.trans(XE.State, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw), Mc.StateOf(e, rs2_raw, xb, bits), Mc.StateOf(e, rs2, xb, bits),
          Mc.state.with_r(e, rs, rs2_raw, xb, bits),
          Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set(rs1, 1, z), xb, bits), XE.Ea.addr(rs1, ea), Iv.SlotAddr(XE.Regs.get(rs, 5), slot), eaddr))))
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), e2)

# Lea.rbp.rcx far & unified
def LeaRbpRcxOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +slot: U32) -> Data:
  +bs = Xe.pure.bs(o => Ob.Lea.rbp.rcx(slot, o), Xe.pure.lea_rbp_rcx(slot))
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 3n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 1) == Iv.SlotAddr(XE.Regs.get(rs, 5), slot) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)},
         Op.SlotRegsEx(rs, rs2, 1))))))))))))>>

def step.lea_rbp_rcx.if(sh: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +slot: U32,
  +esh: {U32.is_lt(slot, 268435456) == sh : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Lea.rbp.rcx(slot, o), Xe.pure.lea_rbp_rcx(slot)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  LeaRbpRcxOk(e, rs, xb, bits, slot):
  match sh esh:
    case True{} hlt:
      +bs_all = Xe.pure.bs(o => Ob.Lea.rbp.rcx(slot, o), Xe.pure.lea_rbp_rcx(slot))
      +lo = Ob.Neg8.lo(slot)
      +bs_t: Bs() = K.app(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(141), Sd.Byte.from_u32(141)], Ob.Four(lo, Nil{}))
      +et_raw: {bs_all == Xe.pure.bs(o => Ob.Out.u32(lo, Ob.Out.bytes([72, 141, 141], o)),
        Xe.pure.then(o => Ob.Out.bytes([72, 141, 141], o), o => Ob.Out.u32(lo, o), Xe.pure.bytes([72, 141, 141]), Xe.pure.u32(lo))) : Bs()} =
        (%Equal.sym(Bool, U32.is_lt(slot, 268435456), True{}, hlt) :
          {Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.Out.u32(lo, Ob.Out.bytes([72, 141, 141], o1)),
              o1 => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, Ob.X.imm64(11, lo, Ob.Neg8.hi(slot), o1))), o),
            Xe.pure.if(_, o1 => Ob.Out.u32(lo, Ob.Out.bytes([72, 141, 141], o1)),
              o1 => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, Ob.X.imm64(11, lo, Ob.Neg8.hi(slot), o1))),
              Xe.pure.then(o => Ob.Out.bytes([72, 141, 141], o), o => Ob.Out.u32(lo, o), Xe.pure.bytes([72, 141, 141]), Xe.pure.u32(lo)),
              Xe.pure.then(o => Ob.X.imm64(11, lo, Ob.Neg8.hi(slot), o), o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, o)),
                Xe.pure.imm64(11, lo, Ob.Neg8.hi(slot)),
                Xe.pure.then(o => Ob.X.mov64(1, 5, o), o => Ob.X.rr64(1, 1, 11, o), Xe.pure.mov64(1, 5), Xe.pure.rr64(1, 1, 11))))) ==
           Xe.pure.bs(o => Ob.Out.u32(lo, Ob.Out.bytes([72, 141, 141], o)),
            Xe.pure.then(o => Ob.Out.bytes([72, 141, 141], o), o => Ob.Out.u32(lo, o), Xe.pure.bytes([72, 141, 141]), Xe.pure.u32(lo))) : Bs()}; {==})
      +et: {bs_all == bs_t : Bs()} =
        Equal.trans(Bs(), bs_all, Xe.pure.bs(o => Ob.Out.u32(lo, Ob.Out.bytes([72, 141, 141], o)),
          Xe.pure.then(o => Ob.Out.bytes([72, 141, 141], o), o => Ob.Out.u32(lo, o), Xe.pure.bytes([72, 141, 141]), Xe.pure.u32(lo))),
          bs_t, et_raw, Xe.pure.bs.then(o => Ob.Out.bytes([72, 141, 141], o), o => Ob.Out.u32(lo, o), Xe.pure.bytes([72, 141, 141]), Xe.pure.u32(lo)))
      +hc_t: Mc.CodeSpan(bs_t, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%et : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      +elen: {List.length(&2, Word(8n), bs_all) == 7n : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), bs_all), List.length(&2, Word(8n), bs_t), 7n,
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, bs_t, et),
          Equal.trans(Nat, List.length(&2, Word(8n), bs_t), Nat.add(3n, List.length(&2, Word(8n), Ob.Four(lo, Nil{}))), 7n,
            Op.list.len.kapp(Word(8n), [Sd.Byte.from_u32(72), Sd.Byte.from_u32(141), Sd.Byte.from_u32(141)], Ob.Four(lo, Nil{})), {==}))
      +hs = step.lea_rbp_rcx_short(e, rs, xb, bits, slot, hlt, cs, hc_t)
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))
      +rs2 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot))
      +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), rip1, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
          Ct.rip.set_rip_set(rs, rip1, 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), {==}),
          Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), 7n, List.length(&2, Word(8n), bs_all), Equal.sym(Nat, List.length(&2, Word(8n), bs_all), 7n, elen)))
      (1n, (rs2, ({==}, ({==}, (hs, (erip2,
        (St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), {==}),
        (Ct.get_other.set_rip_set(rs, rip1, 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), 4, {==}, {==}, {==}),
        (Ct.get_other.set_rip_set(rs, rip1, 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), 5, {==}, {==}, {==}),
        (Ct.get_other.set_rip_set(rs, rip1, 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), 12, {==}, {==}, {==}),
        (Ct.get_other.set_rip_set(rs, rip1, 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), 13, {==}, {==}, {==}),
        (Ct.get_other.set_rip_set(rs, rip1, 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), 14, {==}, {==}, {==}),
        (Ct.get_other.set_rip_set(rs, rip1, 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), 15, {==}, {==}, {==}),
         Op.slot_regs_ex.of_set(rs, XE.Regs.set_rip(rs, rip1), 1, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), {==},
           Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs))))))))))))))))
    case False{} hge:
      +bs_all = Xe.pure.bs(o => Ob.Lea.rbp.rcx(slot, o), Xe.pure.lea_rbp_rcx(slot))
      +lo = Ob.Neg8.lo(slot)
      +hi = Ob.Neg8.hi(slot)
      +bs1 = Xe.pure.bs(o => Ob.X.imm64(11, lo, hi, o), Xe.pure.imm64(11, lo, hi))
      +bs2 = Xe.pure.bs(o => Ob.X.mov64(1, 5, o), Xe.pure.mov64(1, 5))
      +bs3 = Xe.pure.bs(o => Ob.X.rr64(1, 1, 11, o), Xe.pure.rr64(1, 1, 11))
      +ef_raw: {bs_all == Xe.pure.bs(o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, Ob.X.imm64(11, lo, hi, o))),
        Xe.pure.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, o)), Xe.pure.imm64(11, lo, hi),
          Xe.pure.then(o => Ob.X.mov64(1, 5, o), o => Ob.X.rr64(1, 1, 11, o), Xe.pure.mov64(1, 5), Xe.pure.rr64(1, 1, 11)))) : Bs()} =
        (%Equal.sym(Bool, U32.is_lt(slot, 268435456), False{}, hge) :
          {Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.Out.u32(lo, Ob.Out.bytes([72, 141, 141], o1)),
              o1 => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, Ob.X.imm64(11, lo, hi, o1))), o),
            Xe.pure.if(_, o1 => Ob.Out.u32(lo, Ob.Out.bytes([72, 141, 141], o1)),
              o1 => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, Ob.X.imm64(11, lo, hi, o1))),
              Xe.pure.then(o => Ob.Out.bytes([72, 141, 141], o), o => Ob.Out.u32(lo, o), Xe.pure.bytes([72, 141, 141]), Xe.pure.u32(lo)),
              Xe.pure.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, o)), Xe.pure.imm64(11, lo, hi),
                Xe.pure.then(o => Ob.X.mov64(1, 5, o), o => Ob.X.rr64(1, 1, 11, o), Xe.pure.mov64(1, 5), Xe.pure.rr64(1, 1, 11))))) ==
           Xe.pure.bs(o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, Ob.X.imm64(11, lo, hi, o))),
            Xe.pure.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, o)), Xe.pure.imm64(11, lo, hi),
              Xe.pure.then(o => Ob.X.mov64(1, 5, o), o => Ob.X.rr64(1, 1, 11, o), Xe.pure.mov64(1, 5), Xe.pure.rr64(1, 1, 11)))) : Bs()}; {==})
      +ef23 = Xe.pure.bs.then(o => Ob.X.mov64(1, 5, o), o => Ob.X.rr64(1, 1, 11, o), Xe.pure.mov64(1, 5), Xe.pure.rr64(1, 1, 11))
      +ef1_23 = Xe.pure.bs.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, o)), Xe.pure.imm64(11, lo, hi),
        Xe.pure.then(o => Ob.X.mov64(1, 5, o), o => Ob.X.rr64(1, 1, 11, o), Xe.pure.mov64(1, 5), Xe.pure.rr64(1, 1, 11)))
      +ef: {bs_all == K.app(Word(8n), bs1, K.app(Word(8n), bs2, bs3)) : Bs()} =
        Equal.trans(Bs(), bs_all, Xe.pure.bs(o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, Ob.X.imm64(11, lo, hi, o))),
          Xe.pure.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, o)), Xe.pure.imm64(11, lo, hi),
            Xe.pure.then(o => Ob.X.mov64(1, 5, o), o => Ob.X.rr64(1, 1, 11, o), Xe.pure.mov64(1, 5), Xe.pure.rr64(1, 1, 11)))),
          K.app(Word(8n), bs1, K.app(Word(8n), bs2, bs3)), ef_raw,
          Equal.trans(Bs(), Xe.pure.bs(o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, Ob.X.imm64(11, lo, hi, o))),
            Xe.pure.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, o)), Xe.pure.imm64(11, lo, hi),
              Xe.pure.then(o => Ob.X.mov64(1, 5, o), o => Ob.X.rr64(1, 1, 11, o), Xe.pure.mov64(1, 5), Xe.pure.rr64(1, 1, 11)))),
            K.app(Word(8n), bs1, Xe.pure.bs(o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, o)),
              Xe.pure.then(o => Ob.X.mov64(1, 5, o), o => Ob.X.rr64(1, 1, 11, o), Xe.pure.mov64(1, 5), Xe.pure.rr64(1, 1, 11)))),
            K.app(Word(8n), bs1, K.app(Word(8n), bs2, bs3)), ef1_23,
            Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs1, z),
              Xe.pure.bs(o => Ob.X.rr64(1, 1, 11, Ob.X.mov64(1, 5, o)),
                Xe.pure.then(o => Ob.X.mov64(1, 5, o), o => Ob.X.rr64(1, 1, 11, o), Xe.pure.mov64(1, 5), Xe.pure.rr64(1, 1, 11))),
              K.app(Word(8n), bs2, bs3), ef23)))
      +elen: {List.length(&2, Word(8n), bs_all) == 16n : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), bs_all), List.length(&2, Word(8n), K.app(Word(8n), bs1, K.app(Word(8n), bs2, bs3))), 16n,
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs1, K.app(Word(8n), bs2, bs3)), ef),
          Equal.trans(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs1, K.app(Word(8n), bs2, bs3))),
            Nat.add(10n, List.length(&2, Word(8n), K.app(Word(8n), bs2, bs3))), 16n,
            Op.list.len.kapp(Word(8n), bs1, K.app(Word(8n), bs2, bs3)), {==}))
      +hc_k: Mc.CodeSpan(K.app(Word(8n), bs1, K.app(Word(8n), bs2, bs3)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%ef : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      +sp1_23 = Mc.code_span.split_k(bs1, K.app(Word(8n), bs2, bs3), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc_k)
      +hc1 = K.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(K.app(Word(8n), bs2, bs3), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), sp1_23)
      +hc23 = K.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(K.app(Word(8n), bs2, bs3), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), sp1_23)
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))
      +sp2_3 = Mc.code_span.split_k(bs2, bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc23)
      +hc2_raw = K.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(3n))), sp2_3)
      +hc3_raw = K.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(3n))), sp2_3)
      +hs1 = Mc.step.imm64(e, rs, xb, bits, 11, lo, hi, {==}, cs, hc1)
      +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), 11, Iv.Neg8(slot))
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} = Ct.rip.set_rip_set(rs, rip1, 11, Iv.Neg8(slot), {==})
      +hc2: Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_raw)
      +rip2 = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))
      +hs2 = Mc.step.mov64(e, rs1, xb, bits, 1, 5, {==}, {==}, cs, hc2)
      +rs2 = XE.Regs.set(XE.Regs.set_rip(rs1, rip2), 1, XE.Regs.get(rs1, 5))
      +erip2_r1: {rip2 == Word.add(64n, rip1, XW.U64.from_nat(3n)) : Word(64n)} =
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs1), rip1, erip1)
      +erip2_13: {rip2 == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(13n)) : Word(64n)} =
        Equal.trans(Word(64n), rip2, Word.add(64n, rip1, XW.U64.from_nat(3n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(13n)),
          erip2_r1, Mc.add.rip.assoc(XE.Regs.rip(rs), 10n, 3n))
      +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(13n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(13n)),
          Ct.rip.set_rip_set(rs1, rip2, 1, XE.Regs.get(rs1, 5), {==}), erip2_13)
      +hc3: Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip1, XW.U64.from_nat(3n)),
           Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, Word.add(64n, rip1, XW.U64.from_nat(3n)),
             Ct.rip.set_rip_set(rs1, rip2, 1, XE.Regs.get(rs1, 5), {==}), erip2_r1)) :
          Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_raw)
      +sum3 = Word.add(64n, XE.Regs.get(rs2, 1), XE.Regs.get(rs2, 11))
      +fl3 = XW.Flags.add(64n, XE.Regs.get(rs2, 1), XE.Regs.get(rs2, 11), sum3)
      +hs3 = Op.step.alu64.w(e, rs2, xb, bits, 1, XS.AluOp.add{}, 1, 11, sum3, fl3, dec.op.add, {==}, {==}, {==}, cs, hc3)
      +rip3 = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(3n))
      +rs3 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3), fl3), 1, sum3)
      +erip3: {XE.Regs.rip(rs3) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
          Ct.rip.set_rip_fl_set(rs2, rip3, fl3, 1, sum3, {==}),
          Equal.trans(Word(64n), rip3, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(16n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
            Equal.trans(Word(64n), rip3, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(13n)), XW.U64.from_nat(3n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(16n)),
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(13n)), erip2),
              Mc.add.rip.assoc(XE.Regs.rip(rs), 13n, 3n)),
            Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), 16n, List.length(&2, Word(8n), bs_all), Equal.sym(Nat, List.length(&2, Word(8n), bs_all), 16n, elen))))
      +ercx2: {XE.Regs.get(rs2, 1) == XE.Regs.get(rs, 5) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 1), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5),
          St.regs.get.set.eq(XE.Regs.set_rip(rs1, rip2), 1, XE.Regs.get(rs1, 5), {==}),
          Ct.get_other.set_rip_set(rs, rip1, 11, Iv.Neg8(slot), 5, {==}, {==}, {==}))
      +er11_2: {XE.Regs.get(rs2, 11) == Iv.Neg8(slot) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 11), XE.Regs.get(rs1, 11), Iv.Neg8(slot),
          Ct.get_other.set_rip_set(rs1, rip2, 1, XE.Regs.get(rs1, 5), 11, {==}, {==}, {==}),
          St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), 11, Iv.Neg8(slot), {==}))
      +ercx3: {XE.Regs.get(rs3, 1) == Iv.SlotAddr(XE.Regs.get(rs, 5), slot) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 1), sum3, Iv.SlotAddr(XE.Regs.get(rs, 5), slot),
          St.regs.get.set.eq(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3), fl3), 1, sum3, {==}),
          Equal.trans(Word(64n), sum3, Word.add(64n, XE.Regs.get(rs, 5), Iv.Neg8(slot)), Iv.SlotAddr(XE.Regs.get(rs, 5), slot),
            (%Equal.sym(Word(64n), XE.Regs.get(rs2, 1), XE.Regs.get(rs, 5), ercx2) : {Word.add(64n, _, XE.Regs.get(rs2, 11)) == Word.add(64n, XE.Regs.get(rs, 5), Iv.Neg8(slot)) : Word(64n)};
             %Equal.sym(Word(64n), XE.Regs.get(rs2, 11), Iv.Neg8(slot), er11_2) : {Word.add(64n, XE.Regs.get(rs, 5), _) == Word.add(64n, XE.Regs.get(rs, 5), Iv.Neg8(slot)) : Word(64n)}; {==}),
            Mc.add.neg8(XE.Regs.get(rs, 5), slot)))
      +hsl1 = Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs, rip1), 11, Iv.Neg8(slot), {==}, {==},
        Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs)))
      +hsl2 = Op.slot_regs_ex.of_set(rs, XE.Regs.set_rip(rs1, rip2), 1, XE.Regs.get(rs1, 5), {==},
        Op.slot_regs_eq.set_rip(rs, rs1, rip2, hsl1))
      +hsl23 = Op.slot_regs_ex.of_set(rs2, XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3), fl3), 1, sum3, {==},
        Op.slot_regs_eq.set_flags(rs2, XE.Regs.set_rip(rs2, rip3), fl3, Op.slot_regs_eq.set_rip(rs2, rs2, rip3, Op.slot_regs_eq.refl(rs2))))
      +hsl3: Op.SlotRegsEx(rs, rs3, 1) =
        (Equal.trans(Word(64n), XE.Regs.get(rs3, 0), XE.Regs.get(rs2, 0), XE.Regs.get(rs, 0), Op.slot_regs_ex.get(rs2, rs3, 1, 0, {==}, {==}, hsl23), Op.slot_regs_ex.get(rs, rs2, 1, 0, {==}, {==}, hsl2)),
        (Unit{},
        (Equal.trans(Word(64n), XE.Regs.get(rs3, 2), XE.Regs.get(rs2, 2), XE.Regs.get(rs, 2), Op.slot_regs_ex.get(rs2, rs3, 1, 2, {==}, {==}, hsl23), Op.slot_regs_ex.get(rs, rs2, 1, 2, {==}, {==}, hsl2)),
        (Equal.trans(Word(64n), XE.Regs.get(rs3, 6), XE.Regs.get(rs2, 6), XE.Regs.get(rs, 6), Op.slot_regs_ex.get(rs2, rs3, 1, 3, {==}, {==}, hsl23), Op.slot_regs_ex.get(rs, rs2, 1, 3, {==}, {==}, hsl2)),
        (Equal.trans(Word(64n), XE.Regs.get(rs3, 7), XE.Regs.get(rs2, 7), XE.Regs.get(rs, 7), Op.slot_regs_ex.get(rs2, rs3, 1, 4, {==}, {==}, hsl23), Op.slot_regs_ex.get(rs, rs2, 1, 4, {==}, {==}, hsl2)),
        (Equal.trans(Word(64n), XE.Regs.get(rs3, 8), XE.Regs.get(rs2, 8), XE.Regs.get(rs, 8), Op.slot_regs_ex.get(rs2, rs3, 1, 5, {==}, {==}, hsl23), Op.slot_regs_ex.get(rs, rs2, 1, 5, {==}, {==}, hsl2)),
        (Equal.trans(Word(64n), XE.Regs.get(rs3, 9), XE.Regs.get(rs2, 9), XE.Regs.get(rs, 9), Op.slot_regs_ex.get(rs2, rs3, 1, 6, {==}, {==}, hsl23), Op.slot_regs_ex.get(rs, rs2, 1, 6, {==}, {==}, hsl2)),
         Equal.trans(Word(64n), XE.Regs.get(rs3, 10), XE.Regs.get(rs2, 10), XE.Regs.get(rs, 10), Op.slot_regs_ex.get(rs2, rs3, 1, 7, {==}, {==}, hsl23), Op.slot_regs_ex.get(rs, rs2, 1, 7, {==}, {==}, hsl2)))))))))
      +g4: {XE.Regs.get(rs3, 4) == XE.Regs.get(rs, 4) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 4), XE.Regs.get(rs2, 4), XE.Regs.get(rs, 4),
          Ct.get_other.set_rip_fl_set(rs2, rip3, fl3, 1, sum3, 4, {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs2, 4), XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4),
            Ct.get_other.set_rip_set(rs1, rip2, 1, XE.Regs.get(rs1, 5), 4, {==}, {==}, {==}),
            Ct.get_other.set_rip_set(rs, rip1, 11, Iv.Neg8(slot), 4, {==}, {==}, {==})))
      +g5: {XE.Regs.get(rs3, 5) == XE.Regs.get(rs, 5) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), XE.Regs.get(rs, 5),
          Ct.get_other.set_rip_fl_set(rs2, rip3, fl3, 1, sum3, 5, {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5),
            Ct.get_other.set_rip_set(rs1, rip2, 1, XE.Regs.get(rs1, 5), 5, {==}, {==}, {==}),
            Ct.get_other.set_rip_set(rs, rip1, 11, Iv.Neg8(slot), 5, {==}, {==}, {==})))
      +g12: {XE.Regs.get(rs3, 12) == XE.Regs.get(rs, 12) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 12), XE.Regs.get(rs2, 12), XE.Regs.get(rs, 12),
          Ct.get_other.set_rip_fl_set(rs2, rip3, fl3, 1, sum3, 12, {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12),
            Ct.get_other.set_rip_set(rs1, rip2, 1, XE.Regs.get(rs1, 5), 12, {==}, {==}, {==}),
            Ct.get_other.set_rip_set(rs, rip1, 11, Iv.Neg8(slot), 12, {==}, {==}, {==})))
      +g13: {XE.Regs.get(rs3, 13) == XE.Regs.get(rs, 13) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 13), XE.Regs.get(rs2, 13), XE.Regs.get(rs, 13),
          Ct.get_other.set_rip_fl_set(rs2, rip3, fl3, 1, sum3, 13, {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13),
            Ct.get_other.set_rip_set(rs1, rip2, 1, XE.Regs.get(rs1, 5), 13, {==}, {==}, {==}),
            Ct.get_other.set_rip_set(rs, rip1, 11, Iv.Neg8(slot), 13, {==}, {==}, {==})))
      +g14: {XE.Regs.get(rs3, 14) == XE.Regs.get(rs, 14) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), XE.Regs.get(rs, 14),
          Ct.get_other.set_rip_fl_set(rs2, rip3, fl3, 1, sum3, 14, {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14),
            Ct.get_other.set_rip_set(rs1, rip2, 1, XE.Regs.get(rs1, 5), 14, {==}, {==}, {==}),
            Ct.get_other.set_rip_set(rs, rip1, 11, Iv.Neg8(slot), 14, {==}, {==}, {==})))
      +g15: {XE.Regs.get(rs3, 15) == XE.Regs.get(rs, 15) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), XE.Regs.get(rs, 15),
          Ct.get_other.set_rip_fl_set(rs2, rip3, fl3, 1, sum3, 15, {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15),
            Ct.get_other.set_rip_set(rs1, rip2, 1, XE.Regs.get(rs1, 5), 15, {==}, {==}, {==}),
            Ct.get_other.set_rip_set(rs, rip1, 11, Iv.Neg8(slot), 15, {==}, {==}, {==})))
      (3n, (rs3, ({==}, ({==},
        (XSt.steps.trans(2n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits), Mc.StateOf(e, rs3, xb, bits),
           XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2), hs3),
        (erip3, (ercx3, (g4, (g5, (g12, (g13, (g14, (g15, hsl3)))))))))))))

def step.lea_rbp_rcx(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +slot: U32,
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Lea.rbp.rcx(slot, o), Xe.pure.lea_rbp_rcx(slot)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  LeaRbpRcxOk(e, rs, xb, bits, slot):
  step.lea_rbp_rcx.if(U32.is_lt(slot, 268435456), e, rs, xb, bits, slot, {==}, cs, hc)

# Pad.push(odd) and Pad.pop(odd)
def PadPushOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +odd: Bool) -> Data:
  +bs = Xe.pure.bs(o => Ob.Pad.push(odd, o), Xe.pure.pad_push(odd))
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_le(k, 1n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 4) == Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(Bool.pick(Nat, odd, 8n, 0n))) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)},
         Op.SlotRegsEx(rs, rs2, 3))))))))))>>

def use_sub_rsp_8(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  q: Sigma<&2, &2, XW.Flags, fl =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl),
        4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), xb, bits))>,
  A: Type,
  f: @+fl: XW.Flags -> XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl),
      4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), xb, bits)) -> A) -> A:
  (+fl, hs) = q
  f(fl, hs)

def use_add_rsp_8(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  q: Sigma<&2, &2, XW.Flags, fl =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl),
        4, Word.add(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), xb, bits))>,
  A: Type,
  f: @+fl: XW.Flags -> XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl),
      4, Word.add(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), xb, bits)) -> A) -> A:
  (+fl, hs) = q
  f(fl, hs)

def step.pad_push(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +odd: Bool,
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Pad.push(odd, o), Xe.pure.pad_push(odd)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PadPushOk(e, rs, xb, bits, odd):
  match odd hc:
    case False{} _:
      +erip: {XE.Regs.rip(rs) == Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)) : Word(64n)} =
        Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)), XE.Regs.rip(rs), X.adc.zero(64n, XE.Regs.rip(rs)))
      +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, XE.Regs.get(rs, 4), Word.zero(64n)) : Word(64n)} =
        Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs, 4), Word.zero(64n)), XE.Regs.get(rs, 4),
          Equal.trans(Word(64n), Word.sub(64n, XE.Regs.get(rs, 4), Word.zero(64n)),
            Word.sub(64n, Word.add(64n, XE.Regs.get(rs, 4), Word.zero(64n)), Word.zero(64n)), XE.Regs.get(rs, 4),
            Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, Word.zero(64n)), XE.Regs.get(rs, 4), Word.add(64n, XE.Regs.get(rs, 4), Word.zero(64n)),
              Equal.sym(Word(64n), Word.add(64n, XE.Regs.get(rs, 4), Word.zero(64n)), XE.Regs.get(rs, 4), X.adc.zero(64n, XE.Regs.get(rs, 4)))),
            N.add.sub(64n, XE.Regs.get(rs, 4), Word.zero(64n), False{})))
      (0n, (rs, ({==}, (XSt.steps.refl(Mc.StateOf(e, rs, xb, bits)), (erip, (ersp, ({==}, ({==}, ({==}, ({==}, ({==}, Op.slot_regs_eq.refl(rs))))))))))))
    case True{} hc1:
      use_sub_rsp_8(e, rs, xb, bits, step.sub_rsp_8(e, rs, xb, bits, cs, hc1), PadPushOk(e, rs, xb, bits, True{}),
        +fl => hs =>
          +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
          +sp1 = Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))
          +rs2 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl), 4, sp1)
          (1n, (rs2, ({==}, (hs, (Ct.rip.set_rip_fl_set(rs, rip1, fl, 4, sp1, {==}),
            (St.regs.get.set.eq(XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl), 4, sp1, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, sp1, 5, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, sp1, 12, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, sp1, 13, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, sp1, 14, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, sp1, 15, {==}, {==}, {==}),
             Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl), 4, sp1, {==}, {==},
               Op.slot_regs_eq.set_flags(rs, XE.Regs.set_rip(rs, rip1), fl, Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs))))))))))))))))

def PadPopOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +odd: Bool) -> Data:
  +bs = Xe.pure.bs(o => Ob.Pad.pop(odd, o), Xe.pure.pad_pop(odd))
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_le(k, 1n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 4) == Word.add(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(Bool.pick(Nat, odd, 8n, 0n))) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 3) == XE.Regs.get(rs, 3) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)},
         Op.SlotRegsEx(rs, rs2, 3)))))))))))>>

def step.pad_pop(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +odd: Bool,
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Pad.pop(odd, o), Xe.pure.pad_pop(odd)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PadPopOk(e, rs, xb, bits, odd):
  match odd hc:
    case False{} _:
      +erip: {XE.Regs.rip(rs) == Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)) : Word(64n)} =
        Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)), XE.Regs.rip(rs), X.adc.zero(64n, XE.Regs.rip(rs)))
      +ersp: {XE.Regs.get(rs, 4) == Word.add(64n, XE.Regs.get(rs, 4), Word.zero(64n)) : Word(64n)} =
        Equal.sym(Word(64n), Word.add(64n, XE.Regs.get(rs, 4), Word.zero(64n)), XE.Regs.get(rs, 4), X.adc.zero(64n, XE.Regs.get(rs, 4)))
      (0n, (rs, ({==}, (XSt.steps.refl(Mc.StateOf(e, rs, xb, bits)), (erip, (ersp, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Op.slot_regs_eq.refl(rs)))))))))))))
    case True{} hc1:
      use_add_rsp_8(e, rs, xb, bits, step.add_rsp_8(e, rs, xb, bits, cs, hc1), PadPopOk(e, rs, xb, bits, True{}),
        +fl => hs =>
          +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
          +sp1 = Word.add(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))
          +rs2 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl), 4, sp1)
          (1n, (rs2, ({==}, (hs, (Ct.rip.set_rip_fl_set(rs, rip1, fl, 4, sp1, {==}),
            (St.regs.get.set.eq(XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl), 4, sp1, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, sp1, 3, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, sp1, 5, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, sp1, 12, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, sp1, 13, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, sp1, 14, {==}, {==}, {==}),
            (Ct.get_other.set_rip_fl_set(rs, rip1, fl, 4, sp1, 15, {==}, {==}, {==}),
             Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_flags(XE.Regs.set_rip(rs, rip1), fl), 4, sp1, {==}, {==},
               Op.slot_regs_eq.set_flags(rs, XE.Regs.set_rip(rs, rip1), fl, Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs)))))))))))))))))

# OverEq: writes restricted to aligned8 slots in [Data.va() + 128 .. Data.va() + 1048576)
def cmp.lt.ne(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c h:
    case LT{} _: {==}
    case EQ{} hf: K.ff({True{} == False{} : Bool}, hf)
    case GT{} _: {==}

def cmp.is_lt.eq(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c h:
    case LT{} _: {==}
    case EQ{} hf: K.ff({EQ{} == LT{} : Cmp}, hf)
    case GT{} hf: K.ff({GT{} == LT{} : Cmp}, hf)

def u32.lt_le(a: U32, b: U32, c: U32,
  hab: {U32.is_lt(a, b) == True{} : Bool}, hbc: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  match a b c hab hbc:
    case U32{wa} U32{wb} U32{wc} h1 h2:
      Iv.cmp.trans.lt_le(32n, wa, wb, wc, h1, h2)

def cmp.flip(c: Cmp) -> Cmp:
  match c:
    case LT{}: GT{}
    case EQ{}: EQ{}
    case GT{}: LT{}

def cmp.flip.fin(a: Bool, b: Bool, c: Cmp) -> {Word.cmp.fin(b, a, cmp.flip(c)) == cmp.flip(Word.cmp.fin(a, b, c)) : Cmp}:
  match a b c:
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

def word.cmp.flip(n: Nat, a: Word(n), b: Word(n)) -> {Word.cmp(n, b, a) == cmp.flip(Word.cmp(n, a, b)) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n++p WCon{+ha, +ta} WCon{+hb, +tb}:
      Equal.trans(Cmp, Word.cmp.fin(hb, ha, Word.cmp(p, tb, ta)),
        Word.cmp.fin(hb, ha, cmp.flip(Word.cmp(p, ta, tb))),
        cmp.flip(Word.cmp.fin(ha, hb, Word.cmp(p, ta, tb))),
        Equal.cong(Cmp, Cmp, z => Word.cmp.fin(hb, ha, z), Word.cmp(p, tb, ta), cmp.flip(Word.cmp(p, ta, tb)), word.cmp.flip(p, ta, tb)),
        cmp.flip.fin(ha, hb, Word.cmp(p, ta, tb)))

def cmp.ge_to_le(c: Cmp, h: {Cmp.is_ge(cmp.flip(c)) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c h:
    case LT{} _: {==}
    case EQ{} _: {==}
    case GT{} hf: hf

def u32.ge_to_le(a: U32, b: U32, h: {U32.is_ge(b, a) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  match a b h:
    case U32{+wa} U32{+wb} h0:
      cmp.ge_to_le(Word.cmp(32n, wa, wb),
        (%word.cmp.flip(32n, wa, wb) : {Cmp.is_ge(_) == True{} : Bool}; h0))

def aligned8.add_u32_8(+hi: U32, off: U32, hal: St.Aligned8(H.W64(hi, off))) -> St.Aligned8(H.W64(hi, U32.add(off, 8))):
  match off hal:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +t}}}} p:
      (e0, (e1, e2)) = p
      %Equal.sym(Bool, b0, False{}, e0) : St.Aligned8(H.W64(hi, U32.add(U32{WCon{_, WCon{b1, WCon{b2, t}}}}, 8)))
      %Equal.sym(Bool, b1, False{}, e1) : St.Aligned8(H.W64(hi, U32.add(U32{WCon{False{}, WCon{_, WCon{b2, t}}}}, 8)))
      %Equal.sym(Bool, b2, False{}, e2) : St.Aligned8(H.W64(hi, U32.add(U32{WCon{False{}, WCon{False{}, WCon{_, t}}}}, 8)))
      ({==}, ({==}, {==}))

type OverTrace<-x0: XM.Bytes> is Data:
  OverTrace.refl{}
  OverTrace.store{off: U32, w: Word(64n),
    hal: St.Aligned8(H.W64(256, off)),
    hge: {U32.is_ge(off, 128) == True{} : Bool},
    hlt: {U32.is_lt(off, 1048576) == True{} : Bool},
    prev: OverTrace<x0>}

def OverTrace.m(+x0: XM.Bytes, t: OverTrace<x0>) -> XM.Bytes:
  match t:
    case OverTrace.refl{}: x0
    case OverTrace.store{off, w, _, _, _, prev}: St.Bytes.store64(OverTrace.m(x0, prev), H.W64(256, off), w)

def OverEq(+x0: XM.Bytes, +x1: XM.Bytes) -> Data:
  Sigma<&2, &2, OverTrace<x0>, t => {OverTrace.m(x0, t) == x1 : XM.Bytes}>

def over.refl(+x0: XM.Bytes) -> OverEq(x0, x0):
  (OverTrace.refl{}, {==})

def over.store(+x0: XM.Bytes, +x1: XM.Bytes, +off: U32, +w: Word(64n),
  ho: OverEq(x0, x1), hal: St.Aligned8(H.W64(256, off)),
  hge: {U32.is_ge(off, 128) == True{} : Bool}, hlt: {U32.is_lt(off, 1048576) == True{} : Bool}) ->
  OverEq(x0, St.Bytes.store64(x1, H.W64(256, off), w)):
  (t, e) = ho
  (OverTrace.store{off, w, hal, hge, hlt, t},
   Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, H.W64(256, off), w), OverTrace.m(x0, t), x1, e))

def over.cmp_hi256(a: U32, b: U32) -> {Word.cmp(64n, H.W64(256, a), H.W64(256, b)) == Word.cmp(32n, H.bits(a), H.bits(b)) : Cmp}:
  Equal.trans(Cmp, Word.cmp(64n, H.W64(256, a), H.W64(256, b)),
    W.seq(Word.cmp(32n, H.bits(256), H.bits(256)), Word.cmp(32n, H.bits(a), H.bits(b))),
    Word.cmp(32n, H.bits(a), H.bits(b)),
    W.cmp.cat(32n, 32n, H.bits(a), H.bits(b), H.bits(256), H.bits(256)), {==})

def over.u64_ne_of_lt(a: U32, b: U32, hlt: {U32.is_lt(a, b) == True{} : Bool}) ->
  {XW.U64.eq(H.W64(256, a), H.W64(256, b)) == False{} : Bool}:
  match a b hlt:
    case U32{+wa} U32{+wb} h0:
      %Equal.sym(Cmp, Word.cmp(64n, H.W64(256, U32{wa}), H.W64(256, U32{wb})), Word.cmp(32n, wa, wb), over.cmp_hi256(U32{wa}, U32{wb})) :
        {Cmp.is_eq(_) == False{} : Bool}
      cmp.lt.ne(Word.cmp(32n, wa, wb), h0)

def over.u64_ne_of_gt(a: U32, b: U32, hlt: {U32.is_lt(b, a) == True{} : Bool}) ->
  {XW.U64.eq(H.W64(256, a), H.W64(256, b)) == False{} : Bool}:
  match a b hlt:
    case U32{+wa} U32{+wb} h0:
      +hgt: {Word.cmp(32n, wa, wb) == GT{} : Cmp} =
        Equal.trans(Cmp, Word.cmp(32n, wa, wb), cmp.flip(Word.cmp(32n, wb, wa)), GT{},
          word.cmp.flip(32n, wb, wa),
          (%Equal.sym(Cmp, Word.cmp(32n, wb, wa), LT{}, cmp.is_lt.eq(Word.cmp(32n, wb, wa), h0)) : {cmp.flip(_) == GT{} : Cmp}; {==}))
      %Equal.sym(Cmp, Word.cmp(64n, H.W64(256, U32{wa}), H.W64(256, U32{wb})), Word.cmp(32n, wa, wb), over.cmp_hi256(U32{wa}, U32{wb})) :
        {Cmp.is_eq(_) == False{} : Bool}
      %Equal.sym(Cmp, Word.cmp(32n, wa, wb), GT{}, hgt) : {Cmp.is_eq(_) == False{} : Bool}
      {==}

def over_trace.code_same(+x0: XM.Bytes, +m0: XM.Bytes, t: OverTrace<x0>, cs: St.CodeSame(x0, m0)) ->
  St.CodeSame(OverTrace.m(x0, t), m0):
  match t:
    case OverTrace.refl{}: cs
    case OverTrace.store{+off, +w, hal, _, _, +prev}:
      Iv.code_same.store64.aligned(OverTrace.m(x0, prev), m0, H.W64(256, off), w,
        over_trace.code_same(x0, m0, prev, cs), hal,
        (%Equal.sym(U32, St.Hi(H.W64(256, off)), 256, H.hi.of(256, off)) : {U32.is_le(256, _) == True{} : Bool}; {==}))

def over.code_same(+x0: XM.Bytes, +x1: XM.Bytes, +m0: XM.Bytes, ho: OverEq(x0, x1), cs: St.CodeSame(x0, m0)) ->
  St.CodeSame(x1, m0):
  (+t, e) = ho
  %e : St.CodeSame(_, m0)
  over_trace.code_same(x0, m0, t, cs)

def over_trace.mem_bytes(+x0: XM.Bytes, +hb: U32, +wb: WmM.Wasm.Bytes, t: OverTrace<x0>,
  mb: St.MemBytes(x0, hb, wb), +hne: {U32.is_eq(256, hb) == False{} : Bool}) ->
  St.MemBytes(OverTrace.m(x0, t), hb, wb):
  match t:
    case OverTrace.refl{}: mb
    case OverTrace.store{+off, +w, hal, _, _, +prev}:
      Iv.mem_bytes.store64.aligned_other(OverTrace.m(x0, prev), hb, wb, H.W64(256, off), w,
        over_trace.mem_bytes(x0, hb, wb, prev, mb, hne), hal,
        (%Equal.sym(U32, St.Hi(H.W64(256, off)), 256, H.hi.of(256, off)) : {U32.is_eq(_, hb) == False{} : Bool}; hne))

def over.mem_bytes(+x0: XM.Bytes, +x1: XM.Bytes, +hb: U32, +wb: WmM.Wasm.Bytes, ho: OverEq(x0, x1),
  mb: St.MemBytes(x0, hb, wb), hne: {U32.is_eq(256, hb) == False{} : Bool}) ->
  St.MemBytes(x1, hb, wb):
  (+t, e) = ho
  %e : St.MemBytes(_, hb, wb)
  over_trace.mem_bytes(x0, hb, wb, t, mb, hne)

def over_trace.load64_lt128(+x0: XM.Bytes, +g: U32, t: OverTrace<x0>,
  +hga: St.Aligned8(H.W64(256, g)), +hglt: {U32.is_lt(g, 128) == True{} : Bool}) ->
  {St.Bytes.load64(OverTrace.m(x0, t), H.W64(256, g)) == St.Bytes.load64(x0, H.W64(256, g)) : Word(64n)}:
  match t:
    case OverTrace.refl{}: {==}
    case OverTrace.store{+off, +w, hal, hge, _, +prev}:
      +hlt = u32.lt_le(g, 128, off, hglt, u32.ge_to_le(128, off, hge))
      Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(OverTrace.m(x0, prev), H.W64(256, off), w), H.W64(256, g)),
        St.Bytes.load64(OverTrace.m(x0, prev), H.W64(256, g)), St.Bytes.load64(x0, H.W64(256, g)),
        St.load64.store64.ne_aligned(OverTrace.m(x0, prev), H.W64(256, off), H.W64(256, g), w, hal, hga, over.u64_ne_of_gt(off, g, hlt)),
        over_trace.load64_lt128(x0, g, prev, hga, hglt))

def over.glob_one(+x0: XM.Bytes, +t: OverTrace<x0>, +g: U32, +v: Word(64n),
  hga: St.Aligned8(H.W64(256, g)), hglt: {U32.is_lt(g, 128) == True{} : Bool},
  h: {St.Bytes.load64(x0, H.W64(256, g)) == v : Word(64n)}) ->
  {St.Bytes.load64(OverTrace.m(x0, t), H.W64(256, g)) == v : Word(64n)}:
  Equal.trans(Word(64n), St.Bytes.load64(OverTrace.m(x0, t), H.W64(256, g)), St.Bytes.load64(x0, H.W64(256, g)), v,
    over_trace.load64_lt128(x0, g, t, hga, hglt), h)

def over.glob_rel(+x0: XM.Bytes, +x1: XM.Bytes, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  ho: OverEq(x0, x1), hg: Iv.GlobRel(x0, gls, p0, p1, nf, argc)) ->
  Iv.GlobRel(x1, gls, p0, p1, nf, argc):
  (+t, e) = ho
  (g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, (gp0, (gp1, (gnf, (ga, (gg, gfg))))))))))))) = hg
  %e : Iv.GlobRel(_, gls, p0, p1, nf, argc)
  (over.glob_one(x0, t, 0, Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 0)), ({==}, ({==}, {==})), {==}, g0),
  (over.glob_one(x0, t, 8, Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 1)), ({==}, ({==}, {==})), {==}, g1),
  (over.glob_one(x0, t, 16, Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 2)), ({==}, ({==}, {==})), {==}, g2),
  (over.glob_one(x0, t, 24, Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 3)), ({==}, ({==}, {==})), {==}, g3),
  (over.glob_one(x0, t, 32, Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 4)), ({==}, ({==}, {==})), {==}, g4),
  (over.glob_one(x0, t, 40, Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 5)), ({==}, ({==}, {==})), {==}, g5),
  (over.glob_one(x0, t, 48, Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 6)), ({==}, ({==}, {==})), {==}, g6),
  (over.glob_one(x0, t, 56, Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 7)), ({==}, ({==}, {==})), {==}, g7),
  (over.glob_one(x0, t, 64, p0, ({==}, ({==}, {==})), {==}, gp0),
  (over.glob_one(x0, t, 72, p1, ({==}, ({==}, {==})), {==}, gp1),
  (over.glob_one(x0, t, 80, H.W64(0, nf), ({==}, ({==}, {==})), {==}, gnf),
  (over.glob_one(x0, t, 88, argc, ({==}, ({==}, {==})), {==}, ga),
  (over.glob_one(x0, t, 96, St.Grow.va(), ({==}, ({==}, {==})), {==}, gg),
   over.glob_one(x0, t, 104, St.FlatGrow.va(), ({==}, ({==}, {==})), {==}, gfg))))))))))))))

def over_trace.load64_ge1m(+x0: XM.Bytes, +a: U32, t: OverTrace<x0>,
  +ha: St.Aligned8(H.W64(256, a)), +hge: {U32.is_ge(a, 1048576) == True{} : Bool}) ->
  {St.Bytes.load64(OverTrace.m(x0, t), H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}:
  match t:
    case OverTrace.refl{}: {==}
    case OverTrace.store{+off, +w, hal, _, hlt, +prev}:
      +hlta = u32.lt_le(off, 1048576, a, hlt, u32.ge_to_le(1048576, a, hge))
      Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(OverTrace.m(x0, prev), H.W64(256, off), w), H.W64(256, a)),
        St.Bytes.load64(OverTrace.m(x0, prev), H.W64(256, a)), St.Bytes.load64(x0, H.W64(256, a)),
        St.load64.store64.ne_aligned(OverTrace.m(x0, prev), H.W64(256, off), H.W64(256, a), w, hal, ha, over.u64_ne_of_lt(off, a, hlta)),
        over_trace.load64_ge1m(x0, a, prev, ha, hge))

def over.fn_entry(+x0: XM.Bytes, +x1: XM.Bytes, +i: U32, +va: Word(64n), +ar: U32,
  +hnc1: {H.carry(1048576, U32.shln(i, 4n)) == False{} : Bool},
  +hnc2: {H.carry(1048576, U32.add(U32.shln(i, 4n), 8)) == False{} : Bool},
  +ha1: St.Aligned8(H.W64(256, U32.add(1048576, U32.shln(i, 4n)))),
  +ha2: St.Aligned8(H.W64(256, U32.add(1048576, U32.add(U32.shln(i, 4n), 8)))),
  ho: OverEq(x0, x1), hf: Iv.FnEntry(x0, i, va, ar)) -> Iv.FnEntry(x1, i, va, ar):
  (+t, e) = ho
  (h1, h2) = hf
  %e : Iv.FnEntry(_, i, va, ar)
  +off = U32.shln(i, 4n)
  (Equal.trans(Word(64n), St.Bytes.load64(OverTrace.m(x0, t), H.W64(256, U32.add(1048576, off))),
     St.Bytes.load64(x0, H.W64(256, U32.add(1048576, off))), va,
     over_trace.load64_ge1m(x0, U32.add(1048576, off), t, ha1, XMm.u32.add.ge_l(1048576, off, hnc1)), h1),
   Equal.trans(Word(64n), St.Bytes.load64(OverTrace.m(x0, t), H.W64(256, U32.add(1048576, U32.add(off, 8)))),
     St.Bytes.load64(x0, H.W64(256, U32.add(1048576, U32.add(off, 8)))), H.W64(0, ar),
     over_trace.load64_ge1m(x0, U32.add(1048576, U32.add(off, 8)), t, ha2, XMm.u32.add.ge_l(1048576, U32.add(off, 8), hnc2)), h2))

def over_trace.load64_hi_ne(+x0: XM.Bytes, +c: Word(64n), t: OverTrace<x0>,
  +hc: St.Aligned8(c), +hne: {U32.is_eq(256, St.Hi(c)) == False{} : Bool}) ->
  {St.Bytes.load64(OverTrace.m(x0, t), c) == St.Bytes.load64(x0, c) : Word(64n)}:
  match t:
    case OverTrace.refl{}: {==}
    case OverTrace.store{+off, +w, hal, _, _, +prev}:
      Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(OverTrace.m(x0, prev), H.W64(256, off), w), c),
        St.Bytes.load64(OverTrace.m(x0, prev), c), St.Bytes.load64(x0, c),
        Iv.load64.store64.hi_ne(OverTrace.m(x0, prev), H.W64(256, off), c, w, hal, hc,
          (%Equal.sym(U32, St.Hi(H.W64(256, off)), 256, H.hi.of(256, off)) : {U32.is_eq(_, St.Hi(c)) == False{} : Bool}; hne)),
        over_trace.load64_hi_ne(x0, c, prev, hc, hne))

def over.load64_hi_ne(+x0: XM.Bytes, +x1: XM.Bytes, +c: Word(64n), ho: OverEq(x0, x1),
  hc: St.Aligned8(c), hne: {U32.is_eq(256, St.Hi(c)) == False{} : Bool}) ->
  {St.Bytes.load64(x1, c) == St.Bytes.load64(x0, c) : Word(64n)}:
  (+t, e) = ho
  %e : {St.Bytes.load64(_, c) == St.Bytes.load64(x0, c) : Word(64n)}
  over_trace.load64_hi_ne(x0, c, t, hc, hne)

def u32.lt_to_ne(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  match a b h:
    case U32{wa} U32{wb} h0: cmp.lt.ne(Word.cmp(32n, wa, wb), h0)

def over.stack_ne256(+c: Word(64n), hge: {U32.is_ge(St.Hi(c), 28672) == True{} : Bool}) ->
  {U32.is_eq(256, St.Hi(c)) == False{} : Bool}:
  u32.lt_to_ne(256, St.Hi(c), u32.lt_le(256, 28672, St.Hi(c), {==}, u32.ge_to_le(28672, St.Hi(c), hge)))

def below_trace.load64_data(+x0: XM.Bytes, +b: Word(64n), +off: U32, t: Op.BelowTrace<x0, b>,
  +hal: St.Aligned8(H.W64(256, off))) ->
  {St.Bytes.load64(Op.BelowTrace.m(x0, b, t), H.W64(256, off)) == St.Bytes.load64(x0, H.W64(256, off)) : Word(64n)}:
  match t:
    case Op.BelowTrace.refl{}: {==}
    case Op.BelowTrace.store{+addr, +w, ha, hr, _, +prev}:
      (hge, _) = hr
      +hne_rev: {U32.is_eq(256, St.Hi(addr)) == False{} : Bool} = over.stack_ne256(addr, hge)
      +hne: {U32.is_eq(St.Hi(addr), St.Hi(H.W64(256, off))) == False{} : Bool} =
        (%Equal.sym(U32, St.Hi(H.W64(256, off)), 256, H.hi.of(256, off)) : {U32.is_eq(St.Hi(addr), _) == False{} : Bool};
         Q.eq.sym(256, St.Hi(addr), False{}, hne_rev))
      Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(Op.BelowTrace.m(x0, b, prev), addr, w), H.W64(256, off)),
        St.Bytes.load64(Op.BelowTrace.m(x0, b, prev), H.W64(256, off)), St.Bytes.load64(x0, H.W64(256, off)),
        Iv.load64.store64.hi_ne(Op.BelowTrace.m(x0, b, prev), addr, H.W64(256, off), w, ha, hal, hne),
        below_trace.load64_data(x0, b, off, prev, hal))

def below.load64_data(+x0: XM.Bytes, +x1: XM.Bytes, +b: Word(64n), +off: U32,
  hb: Op.BelowEq(x0, x1, b), hal: St.Aligned8(H.W64(256, off))) ->
  {St.Bytes.load64(x1, H.W64(256, off)) == St.Bytes.load64(x0, H.W64(256, off)) : Word(64n)}:
  (+t, e) = hb
  %e : {St.Bytes.load64(_, H.W64(256, off)) == St.Bytes.load64(x0, H.W64(256, off)) : Word(64n)}
  below_trace.load64_data(x0, b, off, t, hal)

# Overflow argument buffer predicate: OverArgs(xb, off, vs) means [Data.va() + off + 8*j] == Val64(vs[j])
def OverArgs(+xb: XM.Bytes, +off: U32, vs: List<&2, Sx.Wasm.Value>) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{v, rest}:
      K.P2({St.Bytes.load64(xb, H.W64(256, off)) == St.Val64(v) : Word(64n)},
           OverArgs(xb, U32.add(off, 8), rest))

def over_args.below(vs: List<&2, Sx.Wasm.Value>, +x0: XM.Bytes, +x1: XM.Bytes, +b: Word(64n), +off: U32,
  +hal: St.Aligned8(H.W64(256, off)), +hb: Op.BelowEq(x0, x1, b), ho: OverArgs(x0, off, vs)) ->
  OverArgs(x1, off, vs):
  match vs ho:
    case Nil{} _: Unit{}
    case Con{+v, +rest} p:
      (h0, hr) = p
      +e0 = below.load64_data(x0, x1, b, off, hb, hal)
      +hal8 = aligned8.add_u32_8(256, off, hal)
      (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, off)), St.Bytes.load64(x0, H.W64(256, off)), St.Val64(v), e0, h0),
       over_args.below(rest, x0, x1, b, U32.add(off, 8), hal8, hb, hr))

# Loop micro-steps for Copy.args.over and Prologue.over
# -----------------------------------------------------

# 49 8D 97 80 00 00 00: lea rdx, [r15 + 128] (7B -> 1 step)
def step.lea_rdx_over(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(141), Sd.Byte.from_u32(151), Sd.Byte.from_u32(128), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), 2, H.W64(256, 128)), xb, bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.from_nat(128n)}
  +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(73),
    [Sd.Byte.from_u32(141), Sd.Byte.from_u32(151), Sd.Byte.from_u32(128), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0)],
    8n, 7n, XS.Instr.lea{2, ea}, {==}, cs, hc, +tail => {==})
  +eaddr: {XE.Ea.addr(rs1, ea) == H.W64(256, 128) : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.from_nat(128n)), H.W64(256, 128),
      Mc.ea.base(rs1, 15, XW.U64.from_nat(128n)),
      (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(),
         Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15)) :
        {Word.add(64n, _, XW.U64.from_nat(128n)) == H.W64(256, 128) : Word(64n)}; {==}))
  +rs2_raw = XE.Regs.set(rs1, 2, XE.Ea.addr(rs1, ea))
  +rs2 = XE.Regs.set(rs1, 2, H.W64(256, 128))
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits),
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw)}, XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw), Mc.StateOf(e, rs2, xb, bits),
        Equal.trans(XE.State, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw), Mc.StateOf(e, rs2_raw, xb, bits), Mc.StateOf(e, rs2, xb, bits),
          Mc.state.with_r(e, rs, rs2_raw, xb, bits),
          Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set(rs1, 2, z), xb, bits), XE.Ea.addr(rs1, ea), H.W64(256, 128), eaddr)))))

# 4D 8D 97 80 00 00 00: lea r10, [r15 + 128] (7B -> 1 step)
def step.lea_r10_over(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(77), Sd.Byte.from_u32(141), Sd.Byte.from_u32(151), Sd.Byte.from_u32(128), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), 10, H.W64(256, 128)), xb, bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.from_nat(128n)}
  +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(77),
    [Sd.Byte.from_u32(141), Sd.Byte.from_u32(151), Sd.Byte.from_u32(128), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0)],
    8n, 7n, XS.Instr.lea{10, ea}, {==}, cs, hc, +tail => {==})
  +eaddr: {XE.Ea.addr(rs1, ea) == H.W64(256, 128) : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.from_nat(128n)), H.W64(256, 128),
      Mc.ea.base(rs1, 15, XW.U64.from_nat(128n)),
      (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(),
         Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, rip1), er15)) :
        {Word.add(64n, _, XW.U64.from_nat(128n)) == H.W64(256, 128) : Word(64n)}; {==}))
  +rs2_raw = XE.Regs.set(rs1, 10, XE.Ea.addr(rs1, ea))
  +rs2 = XE.Regs.set(rs1, 10, H.W64(256, 128))
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits),
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw)}, XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw), Mc.StateOf(e, rs2, xb, bits),
        Equal.trans(XE.State, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw), Mc.StateOf(e, rs2_raw, xb, bits), Mc.StateOf(e, rs2, xb, bits),
          Mc.state.with_r(e, rs, rs2_raw, xb, bits),
          Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set(rs1, 10, z), xb, bits), XE.Ea.addr(rs1, ea), H.W64(256, 128), eaddr)))))

# 4C 8D 4D B8: lea r9, [rbp - 72] (4B -> 1 step; -72 = Neg8(9) = Neg8(Local.slot(8)))
def step.lea_r9_rbp_m72(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(76), Sd.Byte.from_u32(141), Sd.Byte.from_u32(77), Sd.Byte.from_u32(184)],
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), 9, Iv.SlotAddr(XE.Regs.get(rs, 5), Ob.Local.slot(8))), xb, bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +disp = XW.U64.sext8(Sd.Byte.from_u32(184))
  +ea: XS.Ea = XS.Ea.mem{Some{5}, None{}, 1, disp}
  +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(76), [Sd.Byte.from_u32(141), Sd.Byte.from_u32(77), Sd.Byte.from_u32(184)],
    11n, 4n, XS.Instr.lea{9, ea}, {==}, cs, hc, +tail => {==})
  +eaddr: {XE.Ea.addr(rs1, ea) == Iv.SlotAddr(XE.Regs.get(rs, 5), Ob.Local.slot(8)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs, 5), Iv.Neg8(9)), Iv.SlotAddr(XE.Regs.get(rs, 5), 9),
      Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 5), disp), Word.add(64n, XE.Regs.get(rs, 5), Iv.Neg8(9)),
        Mc.ea.base(rs1, 5, disp),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, disp), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), St.regs.get.set_rip(rs, 5, rip1))),
      Mc.add.neg8(XE.Regs.get(rs, 5), 9))
  +rs2_raw = XE.Regs.set(rs1, 9, XE.Ea.addr(rs1, ea))
  +rs2 = XE.Regs.set(rs1, 9, Iv.SlotAddr(XE.Regs.get(rs, 5), Ob.Local.slot(8)))
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits),
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw)}, XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw), Mc.StateOf(e, rs2, xb, bits),
        Equal.trans(XE.State, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2_raw), Mc.StateOf(e, rs2_raw, xb, bits), Mc.StateOf(e, rs2, xb, bits),
          Mc.state.with_r(e, rs, rs2_raw, xb, bits),
          Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set(rs1, 9, z), xb, bits), XE.Ea.addr(rs1, ea), Iv.SlotAddr(XE.Regs.get(rs, 5), Ob.Local.slot(8)), eaddr)))))

# Generic load/store indirect for loop body: mov rbx, [src_reg] and mov [dst_reg], rbx
def step.mov_rbx_ind(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +base: U32,
  +hb16: {U32.is_lt(base, 16) == True{} : Bool},
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{b0, Con{b1, Con{b2, tail}}}) ==
    Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{3}, XS.Op.mem{XS.Ea.mem{Some{base}, None{}, 1, Word.zero(64n)}}}}} : Maybe<&2, XD.Decoded>},
  +hcan: {XM.Vmas.can(Mc.Env.vmas(e), XE.Regs.get(rs, base), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([b0, b1, b2], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), 3, St.Bytes.load64(xb, XE.Regs.get(rs, base))), xb, bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +ea: XS.Ea = XS.Ea.mem{Some{base}, None{}, 1, Word.zero(64n)}
  +es = Mc.step.of(e, rs, xb, bits, b0, [b1, b2], 12n, 3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{3}, XS.Op.mem{ea}}, {==}, cs, hc, hdec)
  +eaddr: {XE.Ea.addr(rs1, ea) == XE.Regs.get(rs, base) : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, base), Word.zero(64n)), XE.Regs.get(rs, base),
      Mc.ea.base(rs1, base, Word.zero(64n)),
      Equal.trans(Word(64n), Word.add(64n, XE.Regs.get(rs1, base), Word.zero(64n)), XE.Regs.get(rs1, base), XE.Regs.get(rs, base),
        X.adc.zero(64n, XE.Regs.get(rs1, base)), St.regs.get.set_rip(rs, base, rip1)))
  +val = St.Bytes.load64(xb, XE.Regs.get(rs, base))
  +eld: {XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)) == Some{val} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Regs.get(rs, base)), Some{val},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Mc.Env.mem(e, xb), z), XE.Ea.addr(rs1, ea), XE.Regs.get(rs, base), eaddr),
      Mc.mem.load_u64.ok(e, xb, XE.Regs.get(rs, base), hcan))
  +rs2 = XE.Regs.set(rs1, 3, val)
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits),
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Exec.mov.of(Mc.StateOf(e, rs, xb, bits), rs1, Mc.Env.mem(e, xb), XS.Width.w64{}, XS.Op.reg{3}, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea))),
      XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea)), Some{val}, eld) :
        {XE.Exec.mov.of(Mc.StateOf(e, rs, xb, bits), rs1, Mc.Env.mem(e, xb), XS.Width.w64{}, XS.Op.reg{3}, _) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2, Mc.Env.mem(e, xb)), Mc.StateOf(e, rs2, xb, bits),
         Mc.state.with_rm(e, rs, rs2, xb, xb, bits)))))

def step.mov_ind_rbx(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +base: U32,
  +hb16: {U32.is_lt(base, 16) == True{} : Bool},
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{b0, Con{b1, Con{b2, tail}}}) ==
    Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{base}, None{}, 1, Word.zero(64n)}}, XS.Op.reg{3}}}} : Maybe<&2, XD.Decoded>},
  +hcan: {XM.Vmas.can(Mc.Env.vmas(e), XE.Regs.get(rs, base), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([b0, b1, b2], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), St.Bytes.store64(xb, XE.Regs.get(rs, base), XE.Regs.get(rs, 3)), bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +ea: XS.Ea = XS.Ea.mem{Some{base}, None{}, 1, Word.zero(64n)}
  +es = Mc.step.of(e, rs, xb, bits, b0, [b1, b2], 12n, 3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{ea}, XS.Op.reg{3}}, {==}, cs, hc, hdec)
  +eaddr: {XE.Ea.addr(rs1, ea) == XE.Regs.get(rs, base) : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, base), Word.zero(64n)), XE.Regs.get(rs, base),
      Mc.ea.base(rs1, base, Word.zero(64n)),
      Equal.trans(Word(64n), Word.add(64n, XE.Regs.get(rs1, base), Word.zero(64n)), XE.Regs.get(rs1, base), XE.Regs.get(rs, base),
        X.adc.zero(64n, XE.Regs.get(rs1, base)), St.regs.get.set_rip(rs, base, rip1)))
  +xb2 = St.Bytes.store64(xb, XE.Regs.get(rs, base), XE.Regs.get(rs, 3))
  +est: {XM.Mem.store_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)) == Some{Mc.Env.mem(e, xb2)} : Maybe<&2, XM.Mem>} =
    Equal.trans(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)),
      XM.Mem.store_u64(Mc.Env.mem(e, xb), XE.Regs.get(rs, base), XE.Regs.get(rs, 3)), Some{Mc.Env.mem(e, xb2)},
      (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), XE.Regs.get(rs, base), eaddr) :
        {XM.Mem.store_u64(Mc.Env.mem(e, xb), _, XE.Regs.get(rs1, 3)) == XM.Mem.store_u64(Mc.Env.mem(e, xb), XE.Regs.get(rs, base), XE.Regs.get(rs, 3)) : Maybe<&2, XM.Mem>};
       %Equal.sym(Word(64n), XE.Regs.get(rs1, 3), XE.Regs.get(rs, 3), St.regs.get.set_rip(rs, 3, rip1)) :
        {XM.Mem.store_u64(Mc.Env.mem(e, xb), XE.Regs.get(rs, base), _) == XM.Mem.store_u64(Mc.Env.mem(e, xb), XE.Regs.get(rs, base), XE.Regs.get(rs, 3)) : Maybe<&2, XM.Mem>}; {==}),
      Mc.mem.store_u64.ok(e, xb, XE.Regs.get(rs, base), XE.Regs.get(rs, 3), hcan))
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb2, bits),
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Step.of_write(Mc.StateOf(e, rs, xb, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, XM.Mem.store_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)))),
      XE.Step.next{Mc.StateOf(e, rs1, xb2, bits)}, es,
      (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Mc.Env.mem(e, xb), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)), Some{Mc.Env.mem(e, xb2)}, est) :
        {XE.Step.of_write(Mc.StateOf(e, rs, xb, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, _)) == XE.Step.next{Mc.StateOf(e, rs1, xb2, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs1, Mc.Env.mem(e, xb2)), Mc.StateOf(e, rs1, xb2, bits),
         Mc.state.with_rm(e, rs, rs1, xb, xb2, bits)))))

# Generic add/sub reg, imm8 (4B -> 1 step)
def step.add_reg_imm8(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +reg: U32, +imm: Word(64n),
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{b0, Con{b1, Con{b2, Con{b3, tail}}}}) ==
    Some{XD.Decoded{4n, XS.Instr.alu_imm{XS.AluOp.add{}, XS.Width.w64{}, XS.Op.reg{reg}, imm}}} : Maybe<&2, XD.Decoded>},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([b0, b1, b2, b3], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))),
      XW.Flags.add(64n, XE.Regs.get(rs, reg), imm, Word.add(64n, XE.Regs.get(rs, reg), imm))), reg, Word.add(64n, XE.Regs.get(rs, reg), imm)), xb, bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xb, bits, b0, [b1, b2, b3], 11n, 4n, XS.Instr.alu_imm{XS.AluOp.add{}, XS.Width.w64{}, XS.Op.reg{reg}, imm}, {==}, cs, hc, hdec)
  +rs2_raw = XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.add(64n, XE.Regs.get(rs1, reg), imm, Word.add(64n, XE.Regs.get(rs1, reg), imm))), reg, Word.add(64n, XE.Regs.get(rs1, reg), imm))
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.add(64n, XE.Regs.get(rs, reg), imm, Word.add(64n, XE.Regs.get(rs, reg), imm))), reg, Word.add(64n, XE.Regs.get(rs, reg), imm))
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits),
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Step.next{XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb))}, XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb)), Mc.StateOf(e, rs2, xb, bits),
        Equal.trans(XE.State, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb)), Mc.StateOf(e, rs2_raw, xb, bits), Mc.StateOf(e, rs2, xb, bits),
          Mc.state.with_rm(e, rs, rs2_raw, xb, xb, bits),
          Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.add(64n, z, imm, Word.add(64n, z, imm))), reg, Word.add(64n, z, imm)), xb, bits),
            XE.Regs.get(rs1, reg), XE.Regs.get(rs, reg), St.regs.get.set_rip(rs, reg, rip1))))))

def step.sub_reg_imm8(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +reg: U32, +imm: Word(64n),
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{b0, Con{b1, Con{b2, Con{b3, tail}}}}) ==
    Some{XD.Decoded{4n, XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{reg}, imm}}} : Maybe<&2, XD.Decoded>},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([b0, b1, b2, b3], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))),
      XW.Flags.sub(64n, XE.Regs.get(rs, reg), imm, Word.sub(64n, XE.Regs.get(rs, reg), imm))), reg, Word.sub(64n, XE.Regs.get(rs, reg), imm)), xb, bits)):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +es = Mc.step.of(e, rs, xb, bits, b0, [b1, b2, b3], 11n, 4n, XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{reg}, imm}, {==}, cs, hc, hdec)
  +rs2_raw = XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs1, reg), imm, Word.sub(64n, XE.Regs.get(rs1, reg), imm))), reg, Word.sub(64n, XE.Regs.get(rs1, reg), imm))
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs, reg), imm, Word.sub(64n, XE.Regs.get(rs, reg), imm))), reg, Word.sub(64n, XE.Regs.get(rs, reg), imm))
  XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits),
    Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
      XE.Step.next{XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb))}, XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb)), Mc.StateOf(e, rs2, xb, bits),
        Equal.trans(XE.State, XE.State.with_rm(Mc.StateOf(e, rs, xb, bits), rs2_raw, Mc.Env.mem(e, xb)), Mc.StateOf(e, rs2_raw, xb, bits), Mc.StateOf(e, rs2, xb, bits),
          Mc.state.with_rm(e, rs, rs2_raw, xb, xb, bits),
          Equal.cong(Word(64n), XE.State, z => Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.sub(64n, z, imm, Word.sub(64n, z, imm))), reg, Word.sub(64n, z, imm)), xb, bits),
            XE.Regs.get(rs1, reg), XE.Regs.get(rs, reg), St.regs.get.set_rip(rs, reg, rip1))))))

# 75 EC: jne -20 (2B -> if NE then rip+2-20 = rip-18 else rip+2)
def add_20_m20(+a: Word(64n)) ->
  {Word.add(64n, Word.add(64n, a, XW.U64.from_nat(20n)), XW.U64.sext8(Sd.Byte.from_u32(236))) == a : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, Word.add(64n, a, XW.U64.from_nat(20n)), Word.sub(64n, Word.zero(64n), XW.U64.from_nat(20n))),
    Word.sub(64n, Word.add(64n, a, XW.U64.from_nat(20n)), XW.U64.from_nat(20n)), a,
    Iv.add.neg.is_sub(64n, Word.add(64n, a, XW.U64.from_nat(20n)), XW.U64.from_nat(20n)),
    N.add.sub(64n, a, XW.U64.from_nat(20n), False{}))

def step.jne_m20.if(take: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +rip0: Word(64n),
  +erip: {XE.Regs.rip(rs) == Word.add(64n, rip0, XW.U64.from_nat(18n)) : Word(64n)},
  +et: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs)) == take : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, Bool.pick(Word(64n), take, rip0, Word.add(64n, rip0, XW.U64.from_nat(20n)))), xb, bits)):
  match take et:
    case True{} et1:
      +disp = XW.U64.sext8(Sd.Byte.from_u32(236))
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(2n))
      +erip20: {rip1 == Word.add(64n, rip0, XW.U64.from_nat(20n)) : Word(64n)} =
        Equal.trans(Word(64n), rip1, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(18n)), XW.U64.from_nat(2n)), Word.add(64n, rip0, XW.U64.from_nat(20n)),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs), Word.add(64n, rip0, XW.U64.from_nat(18n)), erip),
          Mc.add.rip.assoc(rip0, 18n, 2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(117), [Sd.Byte.from_u32(236)], 13n, 2n, XS.Instr.jcc_rel{XW.Cond.ne{}, disp}, {==}, cs, hc, +tail => {==})
      +efl1: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs)), True{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.ne{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), et1)
      +eb: {Word.add(64n, XE.Regs.rip(rs1), disp) == rip0 : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), disp), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(20n)), disp), rip0,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, disp), XE.Regs.rip(rs1), Word.add(64n, rip0, XW.U64.from_nat(20n)),
            Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1, Word.add(64n, rip0, XW.U64.from_nat(20n)), Mc.regs.rip.set_rip(rs, rip1), erip20)),
          add_20_m20(rip0))
      +rs2 = XE.Regs.set_rip(rs, rip0)
      XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits),
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xb, bits), rs1, disp),
          XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), True{}, efl1) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xb, bits), rs1, disp) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
           %Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs1), disp), rip0, eb) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), XE.Regs.set_rip(rs1, _))} == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
           %Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, rip0), rs2, Mc.regs.set_rip.set_rip(rs, rip1, rip0)) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), _)} == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2), Mc.StateOf(e, rs2, xb, bits), Mc.state.with_r(e, rs, rs2, xb, bits)))))
    case False{} et0:
      +disp = XW.U64.sext8(Sd.Byte.from_u32(236))
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(2n))
      +erip20: {rip1 == Word.add(64n, rip0, XW.U64.from_nat(20n)) : Word(64n)} =
        Equal.trans(Word(64n), rip1, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(18n)), XW.U64.from_nat(2n)), Word.add(64n, rip0, XW.U64.from_nat(20n)),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs), Word.add(64n, rip0, XW.U64.from_nat(18n)), erip),
          Mc.add.rip.assoc(rip0, 18n, 2n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +es = Mc.step.of(e, rs, xb, bits, Sd.Byte.from_u32(117), [Sd.Byte.from_u32(236)], 13n, 2n, XS.Instr.jcc_rel{XW.Cond.ne{}, disp}, {==}, cs, hc, +tail => {==})
      +efl0: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)) == False{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs)), False{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.ne{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), et0)
      +rs2 = XE.Regs.set_rip(rs, Word.add(64n, rip0, XW.U64.from_nat(20n)))
      XSt.steps.one(Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits),
        Equal.trans(XE.Step, XE.Exec.step(Mc.StateOf(e, rs, xb, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), Mc.StateOf(e, rs, xb, bits), rs1, disp),
          XE.Step.next{Mc.StateOf(e, rs2, xb, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs1)), False{}, efl0) :
            {XE.Exec.jcc.if(_, Mc.StateOf(e, rs, xb, bits), rs1, disp) == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
           %Equal.sym(Word(64n), rip1, Word.add(64n, rip0, XW.U64.from_nat(20n)), erip20) :
            {XE.Step.next{XE.State.with_r(Mc.StateOf(e, rs, xb, bits), XE.Regs.set_rip(rs, _))} == XE.Step.next{Mc.StateOf(e, rs2, xb, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(Mc.StateOf(e, rs, xb, bits), rs2), Mc.StateOf(e, rs2, xb, bits), Mc.state.with_r(e, rs, rs2, xb, bits)))))

# 2. Function prologue (Out.prologue) & GhostLocals / LocalsAgree
# ---------------------------------------------------------------

def RegArgs(+rs: XE.Regs, +i: U32, vs: List<&2, Sx.Wasm.Value>) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{v, rest}:
      K.P2({XE.Regs.get(rs, Ob.Slot.reg(i)) == St.Val64(v) : Word(64n)},
           RegArgs(rs, U32.inc(i), rest))

def reg_args.set_rip(vs: List<&2, Sx.Wasm.Value>, +rs: XE.Regs, +i: U32, +rip: Word(64n), h: RegArgs(rs, i, vs)) ->
  RegArgs(XE.Regs.set_rip(rs, rip), i, vs):
  match vs h:
    case Nil{} _: Unit{}
    case Con{+v, +rest} p:
      (h0, hr) = p
      (Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set_rip(rs, rip), Ob.Slot.reg(i)), XE.Regs.get(rs, Ob.Slot.reg(i)), St.Val64(v),
         St.regs.get.set_rip(rs, Ob.Slot.reg(i), rip), h0),
       reg_args.set_rip(rest, rs, U32.inc(i), rip, hr))

def reg_args.of_slot_eq(vs: List<&2, Sx.Wasm.Value>, +rs0: XE.Regs, +rs1: XE.Regs, +i: U32,
  hfit: Op.LocalsFit(i, vs, 8), +heq: Op.SlotRegsEx(rs0, rs1, 3), h: RegArgs(rs0, i, vs)) ->
  RegArgs(rs1, i, vs):
  match vs hfit h:
    case Nil{} _ _: Unit{}
    case Con{+v, +rest} pf p:
      (+hi8, pf_r) = pf
      (h0, hr) = p
      (Equal.trans(Word(64n), XE.Regs.get(rs1, Ob.Slot.reg(i)), XE.Regs.get(rs0, Ob.Slot.reg(i)), St.Val64(v),
         Op.slot_regs_ex.get(rs0, rs1, 3, i, hi8, St.slot_reg.ne_reserved(i, 3, hi8, {==}), heq), h0),
       reg_args.of_slot_eq(rest, rs0, rs1, U32.inc(i), pf_r, heq, hr))

def slot_reg.lt16.go(b0: Bool, b1: Bool, b2: Bool) ->
  {U32.is_lt(Ob.Slot.reg(Dc.Reg4(b0, b1, b2, False{})), 16) == True{} : Bool}:
  match b0 b1 b2:
    case False{} False{} False{}: {==}
    case True{}  False{} False{}: {==}
    case False{} True{}  False{}: {==}
    case True{}  True{}  False{}: {==}
    case False{} False{} True{}:  {==}
    case True{}  False{} True{}:  {==}
    case False{} True{}  True{}:  {==}
    case True{}  True{}  True{}:  {==}

def slot_reg.lt16(+i: U32, h: {U32.is_lt(i, 8) == True{} : Bool}) -> {U32.is_lt(Ob.Slot.reg(i), 16) == True{} : Bool}:
  St.slot8.elim(u => {U32.is_lt(Ob.Slot.reg(u), 16) == True{} : Bool}, i, h, b0 => b1 => b2 => slot_reg.lt16.go(b0, b1, b2))

def ProlRegsOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +rbp: Word(64n), +i: U32, vs: List<&2, Sx.Wasm.Value>) -> Data:
  +n = List.length(&2, Sx.Wasm.Value, vs)
  +bs = Xe.pure.bs(o => Ob.Prologue.regs(n, i, o), Xe.pure.prologue_regs(n, i))
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2(XSt.Steps(n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs)))), xb2, bits)),
    K.P2(Op.BelowEq(xb, xb2, Iv.SlotAddr(rbp, Ob.Local.slot(i))),
         Iv.LocalsRel(xb2, rbp, i, vs)))>

def use_prol_regs_ih(+e: Mc.Env, +rs: XE.Regs, +rs1: XE.Regs, +xb: XM.Bytes, +xb1: XM.Bytes, +bits: List<&2, Bool>,
  +rbp: Word(64n), +i: U32, +v: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +hi8: {U32.is_lt(i, 8) == True{} : Bool}, +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +et: {Xe.pure.bs(o => Ob.Prologue.regs(1n+List.length(&2, Sx.Wasm.Value, rest), i, o), Xe.pure.prologue_regs(1n+List.length(&2, Sx.Wasm.Value, rest), i)) ==
        K.app(Word(8n), Xe.pure.bs(o => Ob.X.store_base(5, Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i), o), Xe.pure.store_base(5, Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i))),
          Xe.pure.bs(o => Ob.Prologue.regs(List.length(&2, Sx.Wasm.Value, rest), U32.inc(i), o), Xe.pure.prologue_regs(List.length(&2, Sx.Wasm.Value, rest), U32.inc(i)))) : Bs()},
  +ers1: {rs1 == XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))) : XE.Regs},
  +exb1: {xb1 == St.Bytes.store64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(i)), St.Val64(v)) : XM.Bytes},
  hs1: XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb1, bits)),
  hb1: Op.BelowEq(xb, xb1, Iv.SlotAddr(rbp, Ob.Local.slot(i))),
  ih: ProlRegsOk(e, rs1, xb1, bits, rbp, U32.inc(i), rest)) ->
  ProlRegsOk(e, rs, xb, bits, rbp, i, Con{v, rest}):
  (+xb2, (hs2, (+hb2, hloc2))) = ih
  +nr = List.length(&2, Sx.Wasm.Value, rest)
  +bs_all = Xe.pure.bs(o => Ob.Prologue.regs(1n+nr, i, o), Xe.pure.prologue_regs(1n+nr, i))
  +bs1 = Xe.pure.bs(o => Ob.X.store_base(5, Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i), o), Xe.pure.store_base(5, Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i)))
  +bs2 = Xe.pure.bs(o => Ob.Prologue.regs(nr, U32.inc(i), o), Xe.pure.prologue_regs(nr, U32.inc(i)))
  +elen: {List.length(&2, Word(8n), bs_all) == Nat.add(7n, List.length(&2, Word(8n), bs2)) : Nat} =
    Equal.trans(Nat, List.length(&2, Word(8n), bs_all), List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), Nat.add(7n, List.length(&2, Word(8n), bs2)),
      Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs1, bs2), et),
      Op.list.len.kapp(Word(8n), bs1, bs2))
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))
  +erip_tot: {Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs2))) ==
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(7n, List.length(&2, Word(8n), bs2)))),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
      Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
        Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
        Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(7n, List.length(&2, Word(8n), bs2)))),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), bs2))), XE.Regs.rip(rs1), rip1,
          Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(XE.Regs.set_rip(rs, rip1)), rip1,
            Equal.cong(XE.Regs, Word(64n), z => XE.Regs.rip(z), rs1, XE.Regs.set_rip(rs, rip1), ers1), Mc.regs.rip.set_rip(rs, rip1))),
        Mc.add.rip.assoc(XE.Regs.rip(rs), 7n, List.length(&2, Word(8n), bs2))),
      Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)),
        Nat.add(7n, List.length(&2, Word(8n), bs2)), List.length(&2, Word(8n), bs_all),
        Equal.sym(Nat, List.length(&2, Word(8n), bs_all), Nat.add(7n, List.length(&2, Word(8n), bs2)), elen)))
  +ers_tot: {XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs2)))) ==
             XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all)))) : XE.Regs} =
    Equal.trans(XE.Regs, XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs2)))),
      XE.Regs.set_rip(XE.Regs.set_rip(rs, rip1), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all)))),
      XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all)))),
      (%Equal.sym(XE.Regs, rs1, XE.Regs.set_rip(rs, rip1), ers1) :
        {XE.Regs.set_rip(_, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs2)))) ==
         XE.Regs.set_rip(XE.Regs.set_rip(rs, rip1), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all)))) : XE.Regs};
       Equal.cong(Word(64n), XE.Regs, z => XE.Regs.set_rip(XE.Regs.set_rip(rs, rip1), z),
         Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
         Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), erip_tot)),
      Mc.regs.set_rip.set_rip(rs, rip1, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all)))))
  +hlt_inc: {U32.is_lt(Ob.Local.slot(i), Ob.Local.slot(U32.inc(i))) == True{} : Bool} =
    Op.u32.lt_inc(Ob.Local.slot(i), u32.lt_le(Ob.Local.slot(i), 9, 4294967295, XMm.u32.lt.inc_lt(i, 8, hi8, {==}), {==}))
  +hgt = Op.slot_addr.lt_of_gt(rbp, Ob.Local.slot(i), Ob.Local.slot(U32.inc(i)), hhi, hlt_inc)
  +hle_a = Iv.cmp.lt.le(Word.cmp(64n, Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))), Iv.SlotAddr(rbp, Ob.Local.slot(i))), hgt)
  +hb_tot = Op.below.trans(xb, xb1, xb2, Iv.SlotAddr(rbp, Ob.Local.slot(i)), hb1,
    Op.below.widen(xb1, xb2, Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))), Iv.SlotAddr(rbp, Ob.Local.slot(i)), hle_a, hb2))
  +hv0: {St.Bytes.load64(xb2, Iv.SlotAddr(rbp, Ob.Local.slot(i))) == St.Val64(v) : Word(64n)} =
    Equal.trans(Word(64n), St.Bytes.load64(xb2, Iv.SlotAddr(rbp, Ob.Local.slot(i))), St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Local.slot(i))), St.Val64(v),
      Op.below.load64_gt(xb1, xb2, Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))), Iv.SlotAddr(rbp, Ob.Local.slot(i)),
        Iv.slot_addr.aligned8(rbp, Ob.Local.slot(i), hal), hgt, hb2),
      Equal.trans(Word(64n), St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Local.slot(i))),
        St.Bytes.load64(St.Bytes.store64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(i)), St.Val64(v)), Iv.SlotAddr(rbp, Ob.Local.slot(i))), St.Val64(v),
        Equal.cong(XM.Bytes, Word(64n), z => St.Bytes.load64(z, Iv.SlotAddr(rbp, Ob.Local.slot(i))), xb1,
          St.Bytes.store64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(i)), St.Val64(v)), exb1),
        St.load64.store64.eq(xb, Iv.SlotAddr(rbp, Ob.Local.slot(i)), St.Val64(v))))
  +hs_tot = XSt.steps.trans(1n, nr, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb1, bits),
    Mc.StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all)))), xb2, bits),
    hs1, (%ers_tot : XSt.Steps(nr, Mc.StateOf(e, rs1, xb1, bits), Mc.StateOf(e, _, xb2, bits)); hs2))
  (xb2, (hs_tot, (hb_tot, (hv0, hloc2))))

def step.prol_regs(vs: List<&2, Sx.Wasm.Value>, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +rbp: Word(64n), +i: U32,
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, +hle: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool},
  hfit: Op.LocalsFit(i, vs, 8), hreg: RegArgs(rs, i, vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Prologue.regs(List.length(&2, Sx.Wasm.Value, vs), i, o), Xe.pure.prologue_regs(List.length(&2, Sx.Wasm.Value, vs), i)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  ProlRegsOk(e, rs, xb, bits, rbp, i, vs):
  match vs hfit hreg hc:
    case Nil{} _ _ _:
      +erip: {Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)) == XE.Regs.rip(rs) : Word(64n)} = X.adc.zero(64n, XE.Regs.rip(rs))
      +ers: {XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), Word.zero(64n))) == rs : XE.Regs} =
        Equal.trans(XE.Regs, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), Word.zero(64n))), XE.Regs.set_rip(rs, XE.Regs.rip(rs)), rs,
          Equal.cong(Word(64n), XE.Regs, z => XE.Regs.set_rip(rs, z), Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)), XE.Regs.rip(rs), erip),
          Op.regs.set_rip.self(rs))
      (xb,
        ((%Equal.sym(XE.Regs, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), Word.zero(64n))), rs, ers) : XSt.Steps(0n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, _, xb, bits)); XSt.steps.refl(Mc.StateOf(e, rs, xb, bits))),
        (Op.below.refl(xb, Iv.SlotAddr(rbp, Ob.Local.slot(i))), Unit{})))
    case Con{+v, +rest} pf pr hc0:
      (+hi8, pf_r) = pf
      (hr0, pr_r) = pr
      +nr = List.length(&2, Sx.Wasm.Value, rest)
      +bs1 = Xe.pure.bs(o => Ob.X.store_base(5, Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i), o),
        Xe.pure.store_base(5, Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i)))
      +bs2 = Xe.pure.bs(o => Ob.Prologue.regs(nr, U32.inc(i), o), Xe.pure.prologue_regs(nr, U32.inc(i)))
      +et = Xe.pure.bs.then(o => Ob.X.store_base(5, Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i), o), o => Ob.Prologue.regs(nr, U32.inc(i), o),
        Xe.pure.store_base(5, Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i)), Xe.pure.prologue_regs(nr, U32.inc(i)))
      +hc_k: Mc.CodeSpan(K.app(Word(8n), bs1, bs2), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%et : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc0)
      +sp = Mc.code_span.split_k(bs1, bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc_k)
      +hc1 = K.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))), sp)
      +hc2_raw = K.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))), sp)
      +hi28: {U32.is_lt(Ob.Local.slot(i), 268435456) == True{} : Bool} =
        u32.lt_le(Ob.Local.slot(i), 9, 268435456, XMm.u32.lt.inc_lt(i, 8, hi8, {==}), {==})
      +addr = Iv.SlotAddr(rbp, Ob.Local.slot(i))
      +eaddr: {Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(Ob.Local.slot(i))))) == addr : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(Ob.Local.slot(i))))),
          Word.add(64n, rbp, Iv.Neg8(Ob.Local.slot(i))), addr,
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {Word.add(64n, _, XW.U64.sext32(H.bits(Ob.Neg8.lo(Ob.Local.slot(i))))) == Word.add(64n, rbp, Iv.Neg8(Ob.Local.slot(i))) : Word(64n)};
           Equal.cong(Word(64n), Word(64n), z => Word.add(64n, rbp, z), XW.U64.sext32(H.bits(Ob.Neg8.lo(Ob.Local.slot(i)))), Iv.Neg8(Ob.Local.slot(i)), Mc.neg8.sext32(Ob.Local.slot(i), hi28))),
          Mc.add.neg8(rbp, Ob.Local.slot(i)))
      +hsr = Op.slot_addr.stack_range(rbp, Ob.Local.slot(i), hhi, hle)
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(Ob.Local.slot(i))))), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(Ob.Local.slot(i))))), addr, eaddr) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
         Op.vmas.can.stack(e, addr, 8, False{}, True{}, hsr, {==}))
      +hs1_raw = Mc.step.store_base.rbp(e, rs, xb, bits, Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i), slot_reg.lt16(i, hi8), hcan, cs, hc1)
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +xb1 = St.Bytes.store64(xb, addr, St.Val64(v))
      +exb1: {St.Bytes.store64(xb, Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(Ob.Local.slot(i))))), XE.Regs.get(rs, Ob.Slot.reg(i))) == xb1 : XM.Bytes} =
        (%Equal.sym(Word(64n), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(Ob.Local.slot(i))))), addr, eaddr) :
          {St.Bytes.store64(xb, _, XE.Regs.get(rs, Ob.Slot.reg(i))) == xb1 : XM.Bytes};
         Equal.cong(Word(64n), XM.Bytes, z => St.Bytes.store64(xb, addr, z), XE.Regs.get(rs, Ob.Slot.reg(i)), St.Val64(v), hr0))
      +hs1: XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb1, bits)) =
        (%exb1 : XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, _, bits)); hs1_raw)
      +hb1: Op.BelowEq(xb, xb1, addr) =
        Op.below.store(xb, xb, addr, addr, St.Val64(v), Op.below.refl(xb, addr), Iv.slot_addr.aligned8(rbp, Ob.Local.slot(i), hal), hsr,
          (%Equal.sym(Cmp, Word.cmp(64n, addr, addr), EQ{}, W.cmp.same(64n, addr)) : {Cmp.is_le(_) == True{} : Bool}; {==}))
      +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), addr, cs, hb1)
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} = Mc.regs.rip.set_rip(rs, rip1)
      +hc2: Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_raw)
      +ih = step.prol_regs(rest, e, rs1, xb1, bits, rbp, U32.inc(i),
        Equal.trans(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), rbp, St.regs.get.set_rip(rs, 5, rip1), erbp),
        hal, hhi, hle, pf_r, reg_args.set_rip(rest, rs, U32.inc(i), rip1, pr_r), cs1, hc2)
      use_prol_regs_ih(e, rs, rs1, xb, xb1, bits, rbp, i, v, rest, hi8, hal, hhi, et, {==}, {==}, hs1, hb1, ih)

# 2B. Prologue.over, Out.prologue, GhostLocals, LocalsAgree
# ---------------------------------------------------------

def cmp.is_eq.eq(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c h:
    case EQ{} _: {==}
    case LT{} h0: K.ff({LT{} == EQ{} : Cmp}, h0)
    case GT{} h0: K.ff({GT{} == EQ{} : Cmp}, h0)

def word.is_zero.to_nat0(+n: Nat, +w: Word(n), h: {Sd.Word.is_zero(n, w) == True{} : Bool}) -> {N.to(n, w) == 0n : Nat}:
  +ew: {w == Word.zero(n) : Word(n)} = X.cmp.eq(n, w, Word.zero(n), cmp.is_eq.eq(Word.cmp(n, w, Word.zero(n)), h))
  Equal.trans(Nat, N.to(n, w), N.to(n, Word.zero(n)), 0n,
    Equal.cong(Word(n), Nat, z => N.to(n, z), w, Word.zero(n), ew), N.to.zero(n))

def word.is_zero.false_of_succ.if(z: Bool, +n: Nat, +w: Word(n), +q: Nat,
  +ez: {Sd.Word.is_zero(n, w) == z : Bool}, +e: {N.to(n, w) == 1n+q : Nat}) -> {z == False{} : Bool}:
  match z ez:
    case False{} _: {==}
    case True{} hz:
      K.zero.succ({True{} == False{} : Bool}, q,
        Equal.trans(Nat, 0n, N.to(n, w), 1n+q, Equal.sym(Nat, N.to(n, w), 0n, word.is_zero.to_nat0(n, w, hz)), e))

def word.is_zero.false_of_succ(+n: Nat, +w: Word(n), +q: Nat, e: {N.to(n, w) == 1n+q : Nat}) ->
  {Sd.Word.is_zero(n, w) == False{} : Bool}:
  word.is_zero.false_of_succ.if(Sd.Word.is_zero(n, w), n, w, q, {==}, e)

def u64.sub1(+q: Nat) -> {Word.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n)) == XW.U64.from_nat(q) : Word(64n)}:
  %K.add.comm(q, 1n) : {Word.sub(64n, N.from(64n, _), N.from(64n, 1n)) == N.from(64n, q) : Word(64n)}
  N.sub(q, 1n, 64n)

def cond.ne.sub1_zero(+a: Word(64n), +b: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, a, b, Word.zero(64n))) == False{} : Bool}:
  {==}

def cond.ne.sub1_succ(+a: Word(64n), +b: Word(64n), +q: Nat, hfit: {N.fits(64n, 1n+q) == True{} : Bool}) ->
  {XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, a, b, XW.U64.from_nat(1n+q))) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => Bool.not(z), Sd.Word.is_zero(64n, XW.U64.from_nat(1n+q)), False{},
    word.is_zero.false_of_succ(64n, XW.U64.from_nat(1n+q), q, N.fits.eq(64n, 1n+q, hfit)))

def u32.to_nat.fits32(u: U32) -> {N.fits(32n, U32.to_nat(u)) == True{} : Bool}:
  match u:
    case U32{+w}:
      N.eq.fits(32n, N.to(32n, w),
        Equal.cong(Word(32n), Nat, z => N.to(32n, z), N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w)))

def w64_0.eq_from_nat(u: U32) -> {H.W64(0, u) == XW.U64.from_nat(U32.to_nat(u)) : Word(64n)}:
  match u:
    case U32{+w}:
      +ew: {w == N.from(32n, N.to(32n, w)) : Word(32n)} = Equal.sym(Word(32n), N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w))
      Equal.trans(Word(64n), H.W64(0, U32{w}), Sd.Word.pad(32n, 32n, N.from(32n, N.to(32n, w))), N.from(64n, N.to(32n, w)),
        Equal.trans(Word(64n), W.cat(32n, 32n, w, Word.zero(32n)), W.cat(32n, 32n, N.from(32n, N.to(32n, w)), Word.zero(32n)),
          Sd.Word.pad(32n, 32n, N.from(32n, N.to(32n, w))),
          Equal.cong(Word(32n), Word(64n), z => W.cat(32n, 32n, z, Word.zero(32n)), w, N.from(32n, N.to(32n, w)), ew),
          Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, N.from(32n, N.to(32n, w))), W.cat(32n, 32n, N.from(32n, N.to(32n, w)), Word.zero(32n)),
            W.pad.cat(32n, 32n, N.from(32n, N.to(32n, w))))),
        N.pad(N.to(32n, w), 32n, 32n, u32.to_nat.fits32(U32{w})))

def u32.to_nat.inj(a: U32, b: U32, h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  match a b h:
    case U32{+wa} U32{+wb} h0:
      Equal.cong(Word(32n), U32, z => U32{z}, wa, wb, Op.word.to.inj(32n, wa, wb, h0))

def u32.from_nat.succ(+k: Nat) -> {U32.from_nat(1n+k) == U32.inc(U32.from_nat(k)) : U32}:
  Equal.trans(U32, U32.from_nat(1n+k), U32{Word.inc(32n, N.from(32n, k))}, U32.inc(U32.from_nat(k)),
    N.u32.from(1n+k),
    Equal.cong(U32, U32, z => U32.inc(z), U32{N.from(32n, k)}, U32.from_nat(k), Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k))))

def word.add.as_from(+n: Nat, +a: Word(n), +b: Word(n)) -> {Word.add(n, a, b) == N.from(n, Nat.add(N.to(n, a), N.to(n, b))) : Word(n)}:
  %Q.inc.to(n, a) : {Word.add(n, _, b) == N.from(n, Nat.add(N.to(n, a), N.to(n, b))) : Word(n)}
  %Q.inc.to(n, b) : {Word.add(n, N.from(n, N.to(n, a)), _) == N.from(n, Nat.add(N.to(n, a), N.to(n, b))) : Word(n)}
  N.add(N.to(n, a), N.to(n, b), n)

def word.add.comm(+n: Nat, +a: Word(n), +b: Word(n)) -> {Word.add(n, a, b) == Word.add(n, b, a) : Word(n)}:
  Equal.trans(Word(n), Word.add(n, a, b), N.from(n, Nat.add(N.to(n, a), N.to(n, b))), Word.add(n, b, a),
    word.add.as_from(n, a, b),
    Equal.trans(Word(n), N.from(n, Nat.add(N.to(n, a), N.to(n, b))), N.from(n, Nat.add(N.to(n, b), N.to(n, a))), Word.add(n, b, a),
      Equal.cong(Nat, Word(n), z => N.from(n, z), Nat.add(N.to(n, a), N.to(n, b)), Nat.add(N.to(n, b), N.to(n, a)), K.add.comm(N.to(n, a), N.to(n, b))),
      Equal.sym(Word(n), Word.add(n, b, a), N.from(n, Nat.add(N.to(n, b), N.to(n, a))), word.add.as_from(n, b, a))))

def u32.add.inc_l_r(a: U32, b: U32) -> {U32.add(U32.inc(a), b) == U32.add(a, U32.inc(b)) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.add(32n, Word.inc(32n, wa), wb), Word.add(32n, wa, Word.inc(32n, wb)),
        Equal.trans(Word(32n), Word.add(32n, Word.inc(32n, wa), wb), Word.inc(32n, Word.add(32n, wa, wb)), Word.add(32n, wa, Word.inc(32n, wb)),
          N.inc.add(32n, wa, wb),
          Equal.trans(Word(32n), Word.inc(32n, Word.add(32n, wa, wb)), Word.inc(32n, Word.add(32n, wb, wa)), Word.add(32n, wa, Word.inc(32n, wb)),
            Equal.cong(Word(32n), Word(32n), z => Word.inc(32n, z), Word.add(32n, wa, wb), Word.add(32n, wb, wa), word.add.comm(32n, wa, wb)),
            Equal.trans(Word(32n), Word.inc(32n, Word.add(32n, wb, wa)), Word.add(32n, Word.inc(32n, wb), wa), Word.add(32n, wa, Word.inc(32n, wb)),
              Equal.sym(Word(32n), Word.add(32n, Word.inc(32n, wb), wa), Word.inc(32n, Word.add(32n, wb, wa)), N.inc.add(32n, wb, wa)),
              word.add.comm(32n, Word.inc(32n, wb), wa)))))

def u32.sub_add(a: U32, b: U32) -> {U32.add(U32.sub(b, a), a) == b : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.add(32n, Word.sub(32n, wb, wa), wa), wb, N.sub.add(32n, wb, wa, True{}))

def u32.zero_add(a: U32) -> {U32.add(0, a) == a : U32}:
  match a:
    case U32{wa}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.add(32n, Word.zero(32n), wa), wa, N.zero.add(32n, wa))

def u32.sub.ne0.if(eq0: Bool, +a: U32, +b: U32, +hlt: {U32.is_lt(a, b) == True{} : Bool},
  +heq: {U32.is_eq(U32.sub(b, a), 0) == eq0 : Bool}) -> {eq0 == False{} : Bool}:
  match eq0 heq:
    case False{} _: {==}
    case True{} h0:
      +es0: {U32.sub(b, a) == 0 : U32} = Q.eq.of(U32.sub(b, a), 0, h0)
      +eb_a: {b == a : U32} =
        Equal.trans(U32, b, U32.add(U32.sub(b, a), a), a,
          Equal.sym(U32, U32.add(U32.sub(b, a), a), b, u32.sub_add(a, b)),
          Equal.trans(U32, U32.add(U32.sub(b, a), a), U32.add(0, a), a,
            Equal.cong(U32, U32, z => U32.add(z, a), U32.sub(b, a), 0, es0), u32.zero_add(a)))
      +hne = u32.lt_to_ne(a, b, hlt)
      Equal.trans(Bool, True{}, U32.is_eq(a, b), False{},
        Equal.sym(Bool, U32.is_eq(a, b), True{}, (%Equal.sym(U32, b, a, eb_a) : {U32.is_eq(a, _) == True{} : Bool}; Q.eq.same(a))), hne)

def u32.sub.ne0(+a: U32, +b: U32, hlt: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_eq(U32.sub(b, a), 0) == False{} : Bool}:
  u32.sub.ne0.if(U32.is_eq(U32.sub(b, a), 0), a, b, hlt, {==})

def u32.lt.false_inc.if(lt: Bool, +i: U32, +p: U32, +hi_nc: {U32.is_lt(i, 4294967295) == True{} : Bool},
  +hge: {U32.is_lt(i, p) == False{} : Bool}, +elt: {U32.is_lt(U32.inc(i), p) == lt : Bool}) -> {lt == False{} : Bool}:
  match lt elt:
    case False{} _: {==}
    case True{} ht:
      +hi_lt_p: {U32.is_lt(i, p) == True{} : Bool} =
        u32.lt_le(i, U32.inc(i), p, Op.u32.lt_inc(i, hi_nc), Iv.cmp.lt.le(U32.cmp(U32.inc(i), p), ht))
      Equal.trans(Bool, True{}, U32.is_lt(i, p), False{}, Equal.sym(Bool, U32.is_lt(i, p), True{}, hi_lt_p), hge)

def u32.lt.false_inc(+i: U32, +p: U32, hi_nc: {U32.is_lt(i, 4294967295) == True{} : Bool},
  hge: {U32.is_lt(i, p) == False{} : Bool}) -> {U32.is_lt(U32.inc(i), p) == False{} : Bool}:
  u32.lt.false_inc.if(U32.is_lt(U32.inc(i), p), i, p, hi_nc, hge, {==})

def OverFit(+off: U32, vs: List<&2, Sx.Wasm.Value>) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{_, rest}:
      K.P2({U32.is_ge(off, 128) == True{} : Bool},
      K.P2({H.carry(off, 8) == False{} : Bool},
      K.P2({U32.is_le(U32.add(off, 8), 1048576) == True{} : Bool},
           OverFit(U32.add(off, 8), rest))))

def ProlOverLoopBs() -> Bs():
  [Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(26),
   Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(25),
   Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
   Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
   Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
   Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)]

def ProlOverOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rbp: Word(64n), +i: U32, +rip_end: Word(64n), +vs: List<&2, Sx.Wasm.Value>, +k: Nat) -> Data:
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == rip_end : Word(64n)},
    K.P2({XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)},
    K.P2(Op.BelowEq(xb, xb2, Iv.SlotAddr(rbp, Ob.Local.slot(i))),
         Iv.LocalsRel(xb2, rbp, i, vs))))))))))>>

def use_prol_over_ok(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rbp: Word(64n), +i: U32, +rip_end: Word(64n), +vs: List<&2, Sx.Wasm.Value>, +k: Nat,
  p: ProlOverOk(e, rs, xb, bits, rbp, i, rip_end, vs, k), A: Type,
  f: @+rs2: XE.Regs -> @+xb2: XM.Bytes ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)) ->
    {XE.Regs.rip(rs2) == rip_end : Word(64n)} ->
    {XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)} ->
    {XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
    {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)} ->
    {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)} ->
    Op.BelowEq(xb, xb2, Iv.SlotAddr(rbp, Ob.Local.slot(i))) ->
    Iv.LocalsRel(xb2, rbp, i, vs) -> A) -> A:
  (+rs2, (+xb2, (hs, (erip, (er4, (er5, (er12, (er13, (er14, (er15, (hb, hloc))))))))))) = p
  f(rs2, xb2, hs, erip, er4, er5, er12, er13, er14, er15, hb, hloc)

def prol_over_iter.keep(+rs: XE.Regs, +rs1_r: XE.Regs, +rs1: XE.Regs, +rs2: XE.Regs, +rs3: XE.Regs, +rs4: XE.Regs, +rs5: XE.Regs, +rs6: XE.Regs,
  +rip1_r: Word(64n), +rip2_r: Word(64n), +rip3_r: Word(64n), +rip4_r: Word(64n), +rip5_r: Word(64n), +rip6: Word(64n),
  +fl3: XW.Flags, +fl4: XW.Flags, +fl5: XW.Flags, +val: Word(64n), +v10: Word(64n), +v9: Word(64n), +v11: Word(64n),
  +ers1_r: {rs1_r == XE.Regs.set_rip(rs, rip1_r) : XE.Regs},
  +ers1: {rs1 == XE.Regs.set(rs1_r, 3, val) : XE.Regs},
  +ers2: {rs2 == XE.Regs.set_rip(rs1, rip2_r) : XE.Regs},
  +ers3: {rs3 == XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3_r), fl3), 10, v10) : XE.Regs},
  +ers4: {rs4 == XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs3, rip4_r), fl4), 9, v9) : XE.Regs},
  +ers5: {rs5 == XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs4, rip5_r), fl5), 11, v11) : XE.Regs},
  +ers6: {rs6 == XE.Regs.set_rip(rs5, rip6) : XE.Regs},
  +r: U32, +hr16: {U32.is_lt(r, 16) == True{} : Bool},
  hn3: {U32.is_eq(3, r) == False{} : Bool}, hn9: {U32.is_eq(9, r) == False{} : Bool},
  hn10: {U32.is_eq(10, r) == False{} : Bool}, hn11: {U32.is_eq(11, r) == False{} : Bool}) ->
  {XE.Regs.get(rs6, r) == XE.Regs.get(rs, r) : Word(64n)}:
  Equal.trans(Word(64n), XE.Regs.get(rs6, r), XE.Regs.get(rs5, r), XE.Regs.get(rs, r),
    (%Equal.sym(XE.Regs, rs6, XE.Regs.set_rip(rs5, rip6), ers6) : {XE.Regs.get(_, r) == XE.Regs.get(rs5, r) : Word(64n)};
     St.regs.get.set_rip(rs5, r, rip6)),
    Equal.trans(Word(64n), XE.Regs.get(rs5, r), XE.Regs.get(rs4, r), XE.Regs.get(rs, r),
      (%Equal.sym(XE.Regs, rs5, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs4, rip5_r), fl5), 11, v11), ers5) : {XE.Regs.get(_, r) == XE.Regs.get(rs4, r) : Word(64n)};
       Ct.get_other.set_rip_fl_set(rs4, rip5_r, fl5, 11, v11, r, {==}, hr16, hn11)),
      Equal.trans(Word(64n), XE.Regs.get(rs4, r), XE.Regs.get(rs3, r), XE.Regs.get(rs, r),
        (%Equal.sym(XE.Regs, rs4, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs3, rip4_r), fl4), 9, v9), ers4) : {XE.Regs.get(_, r) == XE.Regs.get(rs3, r) : Word(64n)};
         Ct.get_other.set_rip_fl_set(rs3, rip4_r, fl4, 9, v9, r, {==}, hr16, hn9)),
        Equal.trans(Word(64n), XE.Regs.get(rs3, r), XE.Regs.get(rs2, r), XE.Regs.get(rs, r),
          (%Equal.sym(XE.Regs, rs3, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3_r), fl3), 10, v10), ers3) : {XE.Regs.get(_, r) == XE.Regs.get(rs2, r) : Word(64n)};
           Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl3, 10, v10, r, {==}, hr16, hn10)),
          Equal.trans(Word(64n), XE.Regs.get(rs2, r), XE.Regs.get(rs1, r), XE.Regs.get(rs, r),
            (%Equal.sym(XE.Regs, rs2, XE.Regs.set_rip(rs1, rip2_r), ers2) : {XE.Regs.get(_, r) == XE.Regs.get(rs1, r) : Word(64n)};
             St.regs.get.set_rip(rs1, r, rip2_r)),
            Equal.trans(Word(64n), XE.Regs.get(rs1, r), XE.Regs.get(rs1_r, r), XE.Regs.get(rs, r),
              (%Equal.sym(XE.Regs, rs1, XE.Regs.set(rs1_r, 3, val), ers1) : {XE.Regs.get(_, r) == XE.Regs.get(rs1_r, r) : Word(64n)};
               St.regs.get.set.ne(rs1_r, 3, r, val, {==}, hr16, hn3)),
              (%Equal.sym(XE.Regs, rs1_r, XE.Regs.set_rip(rs, rip1_r), ers1_r) : {XE.Regs.get(_, r) == XE.Regs.get(rs, r) : Word(64n)};
               St.regs.get.set_rip(rs, r, rip1_r))))))))

# One iteration of Prologue.over loop body (6 steps, 20 bytes)
def step.prol_over_iter(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rip0: Word(64n), +rbp: Word(64n), +off: U32, +i: U32, +v: Sx.Wasm.Value, +q: Nat, +take: Bool,
  +erip: {XE.Regs.rip(rs) == rip0 : Word(64n)},
  +er10: {XE.Regs.get(rs, 10) == H.W64(256, off) : Word(64n)},
  +er9: {XE.Regs.get(rs, 9) == Iv.SlotAddr(rbp, Ob.Local.slot(i)) : Word(64n)},
  +er11: {XE.Regs.get(rs, 11) == XW.U64.from_nat(1n+q) : Word(64n)},
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, +hle: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool},
  +hi_nc: {U32.is_lt(Ob.Local.slot(i), 4294967295) == True{} : Bool},
  +hnc_off: {H.carry(off, 8) == False{} : Bool},
  +hle_off: {U32.is_le(U32.add(off, 8), Mc.Env.bss(e)) == True{} : Bool},
  +hv: {St.Bytes.load64(xb, H.W64(256, off)) == St.Val64(v) : Word(64n)},
  +etake: {XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n), XW.U64.from_nat(q))) == take : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(ProlOverLoopBs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0)) ->
  Sigma<&2, &2, XE.Regs, rs6 =>
    K.P2(XSt.Steps(6n, Mc.StateOf(e, rs, xb, bits),
           Mc.StateOf(e, rs6, St.Bytes.store64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(i)), St.Val64(v)), bits)),
    K.P2({XE.Regs.rip(rs6) == Bool.pick(Word(64n), take, rip0, Word.add(64n, rip0, XW.U64.from_nat(20n))) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 10) == H.W64(256, U32.add(off, 8)) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 9) == Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 11) == XW.U64.from_nat(q) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 4) == XE.Regs.get(rs, 4) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 14) == XE.Regs.get(rs, 14) : Word(64n)},
         {XE.Regs.get(rs6, 15) == XE.Regs.get(rs, 15) : Word(64n)}))))))))))>:
  +s1 = Mc.code_span.split_k([Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(26)],
    [Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(25),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +hc1_0 = K.p2.fst(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(26)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(25),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(3n))), s1)
  +hc_r1 = K.p2.snd(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(26)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(25),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(3n))), s1)
  +s2 = Mc.code_span.split_k([Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(25)],
    [Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(3n)), hc_r1)
  +hc2_0 = K.p2.fst(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(25)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(3n))),
    Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(3n)), XW.U64.from_nat(3n))), s2)
  +hc_r2 = K.p2.snd(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(25)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(3n))),
    Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(3n)), XW.U64.from_nat(3n))), s2)
  +hc_r2b: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(6n))) =
    (%Mc.add.rip.assoc(rip0, 3n, 3n) : Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_r2)
  +s3 = Mc.code_span.split_k([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8)],
    [Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(6n)), hc_r2b)
  +hc3_0 = K.p2.fst(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(6n))),
    Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(6n)), XW.U64.from_nat(4n))), s3)
  +hc_r3 = K.p2.snd(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(6n))),
    Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(6n)), XW.U64.from_nat(4n))), s3)
  +hc_r3b: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(10n))) =
    (%Mc.add.rip.assoc(rip0, 6n, 4n) : Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_r3)
  +s4 = Mc.code_span.split_k([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8)],
    [Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(10n)), hc_r3b)
  +hc4_0 = K.p2.fst(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(10n))),
    Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(10n)), XW.U64.from_nat(4n))), s4)
  +hc_r4 = K.p2.snd(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(10n))),
    Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(10n)), XW.U64.from_nat(4n))), s4)
  +hc_r4b: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(14n))) =
    (%Mc.add.rip.assoc(rip0, 10n, 4n) : Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_r4)
  +s5 = Mc.code_span.split_k([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1)],
    [Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(14n)), hc_r4b)
  +hc5_0 = K.p2.fst(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(14n))),
    Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(14n)), XW.U64.from_nat(4n))), s5)
  +hc6_raw = K.p2.snd(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(14n))),
    Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(14n)), XW.U64.from_nat(4n))), s5)
  +hc6_0: Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(18n))) =
    (%Mc.add.rip.assoc(rip0, 14n, 4n) : Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc6_raw)
  # Step 1: mov rbx, [r10]
  +hcan1: {XM.Vmas.can(Mc.Env.vmas(e), XE.Regs.get(rs, 10), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs, 10), H.W64(256, off), er10) : {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
     vmas.can.data_at(e, off, 8, True{}, False{}, hnc_off, hle_off))
  +hc1: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(26)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs), rip0, erip) : Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(26)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc1_0)
  +hs1 = step.mov_rbx_ind(e, rs, xb, bits, Sd.Byte.from_u32(73), Sd.Byte.from_u32(139), Sd.Byte.from_u32(26), 10, {==}, +tail => {==}, hcan1, cs, hc1)
  +rip1_r = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))
  +rs1_r = XE.Regs.set_rip(rs, rip1_r)
  +val = St.Bytes.load64(xb, XE.Regs.get(rs, 10))
  +rs1 = XE.Regs.set(rs1_r, 3, val)
  +eval: {val == St.Val64(v) : Word(64n)} =
    Equal.trans(Word(64n), val, St.Bytes.load64(xb, H.W64(256, off)), St.Val64(v),
      Equal.cong(Word(64n), Word(64n), z => St.Bytes.load64(xb, z), XE.Regs.get(rs, 10), H.W64(256, off), er10), hv)
  +erip1: {XE.Regs.rip(rs1) == Word.add(64n, rip0, XW.U64.from_nat(3n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1_r, Word.add(64n, rip0, XW.U64.from_nat(3n)),
      Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1_r, St.regs.rip.set(rs1_r, 3, val, {==}), Mc.regs.rip.set_rip(rs, rip1_r)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs), rip0, erip))
  +er1_9: {XE.Regs.get(rs1, 9) == Iv.SlotAddr(rbp, Ob.Local.slot(i)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 9), XE.Regs.get(rs, 9), Iv.SlotAddr(rbp, Ob.Local.slot(i)),
      Equal.trans(Word(64n), XE.Regs.get(rs1, 9), XE.Regs.get(rs1_r, 9), XE.Regs.get(rs, 9), St.regs.get.set.ne(rs1_r, 3, 9, val, {==}, {==}, {==}), St.regs.get.set_rip(rs, 9, rip1_r)), er9)
  +er1_3: {XE.Regs.get(rs1, 3) == St.Val64(v) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 3), val, St.Val64(v), St.regs.get.set.eq(rs1_r, 3, val, {==}), eval)
  # Step 2: mov [r9], rbx
  +addr = Iv.SlotAddr(rbp, Ob.Local.slot(i))
  +hsr = Op.slot_addr.stack_range(rbp, Ob.Local.slot(i), hhi, hle)
  +hcan2: {XM.Vmas.can(Mc.Env.vmas(e), XE.Regs.get(rs1, 9), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, 9), addr, er1_9) : {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
     Op.vmas.can.stack(e, addr, 8, False{}, True{}, hsr, {==}))
  +hc2: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(25)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), Word.add(64n, rip0, XW.U64.from_nat(3n)), erip1) :
      Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(25)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_0)
  +hs2_raw = step.mov_ind_rbx(e, rs1, xb, bits, Sd.Byte.from_u32(73), Sd.Byte.from_u32(137), Sd.Byte.from_u32(25), 9, {==}, +tail => {==}, hcan2, cs, hc2)
  +rip2_r = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))
  +rs2 = XE.Regs.set_rip(rs1, rip2_r)
  +xb1 = St.Bytes.store64(xb, addr, St.Val64(v))
  +exb1: {St.Bytes.store64(xb, XE.Regs.get(rs1, 9), XE.Regs.get(rs1, 3)) == xb1 : XM.Bytes} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, 9), addr, er1_9) : {St.Bytes.store64(xb, _, XE.Regs.get(rs1, 3)) == xb1 : XM.Bytes};
     Equal.cong(Word(64n), XM.Bytes, z => St.Bytes.store64(xb, addr, z), XE.Regs.get(rs1, 3), St.Val64(v), er1_3))
  +hs2: XSt.Steps(1n, Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb1, bits)) =
    (%exb1 : XSt.Steps(1n, Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, _, bits)); hs2_raw)
  +hb1: Op.BelowEq(xb, xb1, addr) =
    Op.below.store(xb, xb, addr, addr, St.Val64(v), Op.below.refl(xb, addr), Iv.slot_addr.aligned8(rbp, Ob.Local.slot(i), hal), hsr,
      (%Equal.sym(Cmp, Word.cmp(64n, addr, addr), EQ{}, W.cmp.same(64n, addr)) : {Cmp.is_le(_) == True{} : Bool}; {==}))
  +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), addr, cs, hb1)
  +erip2: {XE.Regs.rip(rs2) == Word.add(64n, rip0, XW.U64.from_nat(6n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2_r, Word.add(64n, rip0, XW.U64.from_nat(6n)),
      Mc.regs.rip.set_rip(rs1, rip2_r),
      Equal.trans(Word(64n), rip2_r, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(3n)), XW.U64.from_nat(3n)), Word.add(64n, rip0, XW.U64.from_nat(6n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs1), Word.add(64n, rip0, XW.U64.from_nat(3n)), erip1),
        Mc.add.rip.assoc(rip0, 3n, 3n)))
  # Step 3: add r10, 8
  +hc3: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip0, XW.U64.from_nat(6n)), erip2) :
      Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_0)
  +hs3 = step.add_reg_imm8(e, rs2, xb1, bits, Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8), 10, XW.U64.from_nat(8n), +tail => {==}, cs1, hc3)
  +rip3_r = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(4n))
  +fl3 = XW.Flags.add(64n, XE.Regs.get(rs2, 10), XW.U64.from_nat(8n), Word.add(64n, XE.Regs.get(rs2, 10), XW.U64.from_nat(8n)))
  +rs3_f = XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3_r), fl3)
  +v10 = Word.add(64n, XE.Regs.get(rs2, 10), XW.U64.from_nat(8n))
  +rs3 = XE.Regs.set(rs3_f, 10, v10)
  +erip3: {XE.Regs.rip(rs3) == Word.add(64n, rip0, XW.U64.from_nat(10n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3_r, Word.add(64n, rip0, XW.U64.from_nat(10n)),
      Ct.rip.set_rip_fl_set(rs2, rip3_r, fl3, 10, v10, {==}),
      Equal.trans(Word(64n), rip3_r, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(6n)), XW.U64.from_nat(4n)), Word.add(64n, rip0, XW.U64.from_nat(10n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs2), Word.add(64n, rip0, XW.U64.from_nat(6n)), erip2),
        Mc.add.rip.assoc(rip0, 6n, 4n)))
  # Step 4: sub r9, 8
  +hc4: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs3), Word.add(64n, rip0, XW.U64.from_nat(10n)), erip3) :
      Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4_0)
  +hs4 = step.sub_reg_imm8(e, rs3, xb1, bits, Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8), 9, XW.U64.from_nat(8n), +tail => {==}, cs1, hc4)
  +rip4_r = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(4n))
  +fl4 = XW.Flags.sub(64n, XE.Regs.get(rs3, 9), XW.U64.from_nat(8n), Word.sub(64n, XE.Regs.get(rs3, 9), XW.U64.from_nat(8n)))
  +rs4_f = XE.Regs.set_flags(XE.Regs.set_rip(rs3, rip4_r), fl4)
  +v9 = Word.sub(64n, XE.Regs.get(rs3, 9), XW.U64.from_nat(8n))
  +rs4 = XE.Regs.set(rs4_f, 9, v9)
  +erip4: {XE.Regs.rip(rs4) == Word.add(64n, rip0, XW.U64.from_nat(14n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4_r, Word.add(64n, rip0, XW.U64.from_nat(14n)),
      Ct.rip.set_rip_fl_set(rs3, rip4_r, fl4, 9, v9, {==}),
      Equal.trans(Word(64n), rip4_r, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(10n)), XW.U64.from_nat(4n)), Word.add(64n, rip0, XW.U64.from_nat(14n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs3), Word.add(64n, rip0, XW.U64.from_nat(10n)), erip3),
        Mc.add.rip.assoc(rip0, 10n, 4n)))
  # Step 5: sub r11, 1
  +hc5: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs4)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs4), Word.add(64n, rip0, XW.U64.from_nat(14n)), erip4) :
      Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc5_0)
  +hs5 = step.sub_reg_imm8(e, rs4, xb1, bits, Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1), 11, XW.U64.from_nat(1n), +tail => {==}, cs1, hc5)
  +rip5_r = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(4n))
  +fl5 = XW.Flags.sub(64n, XE.Regs.get(rs4, 11), XW.U64.from_nat(1n), Word.sub(64n, XE.Regs.get(rs4, 11), XW.U64.from_nat(1n)))
  +rs5_f = XE.Regs.set_flags(XE.Regs.set_rip(rs4, rip5_r), fl5)
  +v11 = Word.sub(64n, XE.Regs.get(rs4, 11), XW.U64.from_nat(1n))
  +rs5 = XE.Regs.set(rs5_f, 11, v11)
  +erip5: {XE.Regs.rip(rs5) == Word.add(64n, rip0, XW.U64.from_nat(18n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5_r, Word.add(64n, rip0, XW.U64.from_nat(18n)),
      Ct.rip.set_rip_fl_set(rs4, rip5_r, fl5, 11, v11, {==}),
      Equal.trans(Word(64n), rip5_r, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(14n)), XW.U64.from_nat(4n)), Word.add(64n, rip0, XW.U64.from_nat(18n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs4), Word.add(64n, rip0, XW.U64.from_nat(14n)), erip4),
        Mc.add.rip.assoc(rip0, 14n, 4n)))
  # Track r11 into rs4 and flags of rs5
  +er4_11: {XE.Regs.get(rs4, 11) == XW.U64.from_nat(1n+q) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 11), XE.Regs.get(rs3, 11), XW.U64.from_nat(1n+q),
      Ct.get_other.set_rip_fl_set(rs3, rip4_r, fl4, 9, v9, 11, {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs3, 11), XE.Regs.get(rs2, 11), XW.U64.from_nat(1n+q),
        Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl3, 10, v10, 11, {==}, {==}, {==}),
        Equal.trans(Word(64n), XE.Regs.get(rs2, 11), XE.Regs.get(rs1, 11), XW.U64.from_nat(1n+q),
          St.regs.get.set_rip(rs1, 11, rip2_r),
          Equal.trans(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), XW.U64.from_nat(1n+q),
            Equal.trans(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs1_r, 11), XE.Regs.get(rs, 11),
              St.regs.get.set.ne(rs1_r, 3, 11, val, {==}, {==}, {==}), St.regs.get.set_rip(rs, 11, rip1_r)), er11))))
  +ev11: {v11 == XW.U64.from_nat(q) : Word(64n)} =
    Equal.trans(Word(64n), v11, Word.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n)), XW.U64.from_nat(q),
      Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(1n)), XE.Regs.get(rs4, 11), XW.U64.from_nat(1n+q), er4_11),
      u64.sub1(q))
  +efl5: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs5)) == take : Bool} =
    Equal.trans(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs5)),
      XW.Cond.holds(XW.Cond.ne{}, fl5), take,
      Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.ne{}, z), XE.Regs.flags(rs5), fl5,
        Equal.trans(XW.Flags, XE.Regs.flags(rs5), XE.Regs.flags(rs5_f), fl5,
          St.regs.flags.set(rs5_f, 11, v11, {==}), Op.regs.flags.set_flags(XE.Regs.set_rip(rs4, rip5_r), fl5))),
      Equal.trans(Bool, XW.Cond.holds(XW.Cond.ne{}, fl5),
        XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n), XW.U64.from_nat(q))), take,
        (%Equal.sym(Word(64n), XE.Regs.get(rs4, 11), XW.U64.from_nat(1n+q), er4_11) :
          {XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, _, XW.U64.from_nat(1n), Word.sub(64n, _, XW.U64.from_nat(1n)))) ==
           XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n), XW.U64.from_nat(q))) : Bool};
         Equal.cong(Word(64n), Bool, z => XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n), z)),
           Word.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n)), XW.U64.from_nat(q), u64.sub1(q))),
        etake))
  # Step 6: jne -20
  +hc6: Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs5)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs5), Word.add(64n, rip0, XW.U64.from_nat(18n)), erip5) :
      Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc6_0)
  +hs6 = step.jne_m20.if(take, e, rs5, xb1, bits, rip0, erip5, efl5, cs1, hc6)
  +rip6 = Bool.pick(Word(64n), take, rip0, Word.add(64n, rip0, XW.U64.from_nat(20n)))
  +rs6 = XE.Regs.set_rip(rs5, rip6)
  +hs_all = XSt.steps.trans(1n, 5n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs6, xb1, bits), hs1,
    XSt.steps.trans(1n, 4n, Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(e, rs6, xb1, bits), hs2,
      XSt.steps.trans(1n, 3n, Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(e, rs3, xb1, bits), Mc.StateOf(e, rs6, xb1, bits), hs3,
        XSt.steps.trans(1n, 2n, Mc.StateOf(e, rs3, xb1, bits), Mc.StateOf(e, rs4, xb1, bits), Mc.StateOf(e, rs6, xb1, bits), hs4,
          XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs4, xb1, bits), Mc.StateOf(e, rs5, xb1, bits), Mc.StateOf(e, rs6, xb1, bits), hs5, hs6)))))
  # Final register equalities
  +er2_10: {XE.Regs.get(rs2, 10) == H.W64(256, off) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 10), XE.Regs.get(rs1, 10), H.W64(256, off), St.regs.get.set_rip(rs1, 10, rip2_r),
      Equal.trans(Word(64n), XE.Regs.get(rs1, 10), XE.Regs.get(rs, 10), H.W64(256, off),
        Equal.trans(Word(64n), XE.Regs.get(rs1, 10), XE.Regs.get(rs1_r, 10), XE.Regs.get(rs, 10),
          St.regs.get.set.ne(rs1_r, 3, 10, val, {==}, {==}, {==}), St.regs.get.set_rip(rs, 10, rip1_r)), er10))
  +er3_10: {XE.Regs.get(rs3, 10) == H.W64(256, U32.add(off, 8)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3, 10), v10, H.W64(256, U32.add(off, 8)), St.regs.get.set.eq(rs3_f, 10, v10, {==}),
      Equal.trans(Word(64n), v10, Word.add(64n, H.W64(256, off), XW.U64.from_nat(8n)), H.W64(256, U32.add(off, 8)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs2, 10), H.W64(256, off), er2_10),
        Iv.w64.add_k.no_carry(256, off, 8, hnc_off)))
  +er6_10: {XE.Regs.get(rs6, 10) == H.W64(256, U32.add(off, 8)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs6, 10), XE.Regs.get(rs5, 10), H.W64(256, U32.add(off, 8)), St.regs.get.set_rip(rs5, 10, rip6),
      Equal.trans(Word(64n), XE.Regs.get(rs5, 10), XE.Regs.get(rs4, 10), H.W64(256, U32.add(off, 8)),
        Ct.get_other.set_rip_fl_set(rs4, rip5_r, fl5, 11, v11, 10, {==}, {==}, {==}),
        Equal.trans(Word(64n), XE.Regs.get(rs4, 10), XE.Regs.get(rs3, 10), H.W64(256, U32.add(off, 8)),
          Ct.get_other.set_rip_fl_set(rs3, rip4_r, fl4, 9, v9, 10, {==}, {==}, {==}), er3_10)))
  +er3_9: {XE.Regs.get(rs3, 9) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3, 9), XE.Regs.get(rs2, 9), addr,
      Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl3, 10, v10, 9, {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs2, 9), XE.Regs.get(rs1, 9), addr, St.regs.get.set_rip(rs1, 9, rip2_r), er1_9))
  +er4_9: {XE.Regs.get(rs4, 9) == Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 9), v9, Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))), St.regs.get.set.eq(rs4_f, 9, v9, {==}),
      Equal.trans(Word(64n), v9, Word.sub(64n, addr, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))),
        Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs3, 9), addr, er3_9),
        Op.slot_addr.sub8(rbp, Ob.Local.slot(i), hhi, hi_nc)))
  +er6_9: {XE.Regs.get(rs6, 9) == Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs6, 9), XE.Regs.get(rs5, 9), Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))), St.regs.get.set_rip(rs5, 9, rip6),
      Equal.trans(Word(64n), XE.Regs.get(rs5, 9), XE.Regs.get(rs4, 9), Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))),
        Ct.get_other.set_rip_fl_set(rs4, rip5_r, fl5, 11, v11, 9, {==}, {==}, {==}), er4_9))
  +er6_11: {XE.Regs.get(rs6, 11) == XW.U64.from_nat(q) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs6, 11), XE.Regs.get(rs5, 11), XW.U64.from_nat(q), St.regs.get.set_rip(rs5, 11, rip6),
      Equal.trans(Word(64n), XE.Regs.get(rs5, 11), v11, XW.U64.from_nat(q), St.regs.get.set.eq(rs5_f, 11, v11, {==}), ev11))
  (rs6, (hs_all, (Mc.regs.rip.set_rip(rs5, rip6), (er6_10, (er6_9, (er6_11,
    (prol_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v10, v9, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 4, {==}, {==}, {==}, {==}, {==}),
    (prol_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v10, v9, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 5, {==}, {==}, {==}, {==}, {==}),
    (prol_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v10, v9, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 12, {==}, {==}, {==}, {==}, {==}),
    (prol_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v10, v9, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 13, {==}, {==}, {==}, {==}, {==}),
    (prol_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v10, v9, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 14, {==}, {==}, {==}, {==}, {==}),
     prol_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v10, v9, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 15, {==}, {==}, {==}, {==}, {==}))))))))))))

def use_prol_over_iter(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rip0: Word(64n), +rbp: Word(64n), +off: U32, +i: U32, +v: Sx.Wasm.Value, +q: Nat, +take: Bool,
  p: Sigma<&2, &2, XE.Regs, rs6 =>
    K.P2(XSt.Steps(6n, Mc.StateOf(e, rs, xb, bits),
           Mc.StateOf(e, rs6, St.Bytes.store64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(i)), St.Val64(v)), bits)),
    K.P2({XE.Regs.rip(rs6) == Bool.pick(Word(64n), take, rip0, Word.add(64n, rip0, XW.U64.from_nat(20n))) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 10) == H.W64(256, U32.add(off, 8)) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 9) == Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 11) == XW.U64.from_nat(q) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 4) == XE.Regs.get(rs, 4) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 14) == XE.Regs.get(rs, 14) : Word(64n)},
         {XE.Regs.get(rs6, 15) == XE.Regs.get(rs, 15) : Word(64n)}))))))))))>,
  A: Type,
  f: @+rs6: XE.Regs ->
    XSt.Steps(6n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs6, St.Bytes.store64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(i)), St.Val64(v)), bits)) ->
    {XE.Regs.rip(rs6) == Bool.pick(Word(64n), take, rip0, Word.add(64n, rip0, XW.U64.from_nat(20n))) : Word(64n)} ->
    {XE.Regs.get(rs6, 10) == H.W64(256, U32.add(off, 8)) : Word(64n)} ->
    {XE.Regs.get(rs6, 9) == Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))) : Word(64n)} ->
    {XE.Regs.get(rs6, 11) == XW.U64.from_nat(q) : Word(64n)} ->
    {XE.Regs.get(rs6, 4) == XE.Regs.get(rs, 4) : Word(64n)} ->
    {XE.Regs.get(rs6, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
    {XE.Regs.get(rs6, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs6, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs6, 14) == XE.Regs.get(rs, 14) : Word(64n)} ->
    {XE.Regs.get(rs6, 15) == XE.Regs.get(rs, 15) : Word(64n)} -> A) -> A:
  (+rs6, (hs6, (erip6, (er6_10, (er6_9, (er6_11, (er4, (er5, (er12, (er13, (er14, er15))))))))))) = p
  f(rs6, hs6, erip6, er6_10, er6_9, er6_11, er4, er5, er12, er13, er14, er15)

def step.prol_over_loop(vs: List<&2, Sx.Wasm.Value>, +v0: Sx.Wasm.Value,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rip0: Word(64n), +rbp: Word(64n), +off: U32, +i: U32,
  +erip: {XE.Regs.rip(rs) == rip0 : Word(64n)},
  +er10: {XE.Regs.get(rs, 10) == H.W64(256, off) : Word(64n)},
  +er9: {XE.Regs.get(rs, 9) == Iv.SlotAddr(rbp, Ob.Local.slot(i)) : Word(64n)},
  +er11: {XE.Regs.get(rs, 11) == XW.U64.from_nat(1n+List.length(&2, Sx.Wasm.Value, vs)) : Word(64n)},
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, +hle: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hof_al: St.Aligned8(H.W64(256, off)),
  +hfit64: {N.fits(64n, 1n+List.length(&2, Sx.Wasm.Value, vs)) == True{} : Bool},
  hloc_fit: Op.LocalsFit(i, Con{v0, vs}, 4294967294),
  hov_fit: OverFit(off, Con{v0, vs}),
  hov: OverArgs(xb, off, Con{v0, vs}),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(ProlOverLoopBs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0)) ->
  ProlOverOk(e, rs, xb, bits, rbp, i, Word.add(64n, rip0, XW.U64.from_nat(20n)), Con{v0, vs}, Nat.mul(6n, 1n+List.length(&2, Sx.Wasm.Value, vs))):
  match vs hloc_fit hov_fit hov er11 hfit64:
    case Nil{} hlf0 hof0 hov0 er11_0 _:
      (+hi_lt, _) = hlf0
      (_, (+hnc_off, (+hle1m, _))) = hof0
      (hv0, _) = hov0
      +hi_nc: {U32.is_lt(Ob.Local.slot(i), 4294967295) == True{} : Bool} = XMm.u32.lt.inc_lt(i, 4294967294, hi_lt, {==})
      +hle_off = Op.u32.le.trans(U32.add(off, 8), 1048576, Mc.Env.bss(e), hle1m, hbss)
      +addr = Iv.SlotAddr(rbp, Ob.Local.slot(i))
      +xb1 = St.Bytes.store64(xb, addr, St.Val64(v0))
      +hsr = Op.slot_addr.stack_range(rbp, Ob.Local.slot(i), hhi, hle)
      +hb1: Op.BelowEq(xb, xb1, addr) =
        Op.below.store(xb, xb, addr, addr, St.Val64(v0), Op.below.refl(xb, addr), Iv.slot_addr.aligned8(rbp, Ob.Local.slot(i), hal), hsr,
          (%Equal.sym(Cmp, Word.cmp(64n, addr, addr), EQ{}, W.cmp.same(64n, addr)) : {Cmp.is_le(_) == True{} : Bool}; {==}))
      use_prol_over_iter(e, rs, xb, bits, rip0, rbp, off, i, v0, 0n, False{},
        step.prol_over_iter(e, rs, xb, bits, rip0, rbp, off, i, v0, 0n, False{}, erip, er10, er9, er11_0,
          hal, hhi, hle, hi_nc, hnc_off, hle_off, hv0, cond.ne.sub1_zero(XW.U64.from_nat(1n), XW.U64.from_nat(1n)), cs, hc),
        ProlOverOk(e, rs, xb, bits, rbp, i, Word.add(64n, rip0, XW.U64.from_nat(20n)), Con{v0, Nil{}}, 6n),
        +rs6 => hs6 => erip6 => _ => _ => _ => er4 => er5 => er12 => er13 => er14 => er15 =>
          +hl0: {St.Bytes.load64(xb1, addr) == St.Val64(v0) : Word(64n)} = St.load64.store64.eq(xb, addr, St.Val64(v0))
          (rs6, (xb1, (hs6, (erip6, (er4, (er5, (er12, (er13, (er14, (er15, (hb1, (hl0, Unit{})))))))))))))
    case Con{+v1, +rest} hlf0 hof0 hov0 er11_1 hfit64_1:
      (+hi_lt, hlf1) = hlf0
      (_, (+hnc_off, (+hle1m, hof1))) = hof0
      (hv0, hov1) = hov0
      +hi_nc: {U32.is_lt(Ob.Local.slot(i), 4294967295) == True{} : Bool} = XMm.u32.lt.inc_lt(i, 4294967294, hi_lt, {==})
      +hle_off = Op.u32.le.trans(U32.add(off, 8), 1048576, Mc.Env.bss(e), hle1m, hbss)
      +addr = Iv.SlotAddr(rbp, Ob.Local.slot(i))
      +xb1 = St.Bytes.store64(xb, addr, St.Val64(v0))
      +hsr = Op.slot_addr.stack_range(rbp, Ob.Local.slot(i), hhi, hle)
      +hb1: Op.BelowEq(xb, xb1, addr) =
        Op.below.store(xb, xb, addr, addr, St.Val64(v0), Op.below.refl(xb, addr), Iv.slot_addr.aligned8(rbp, Ob.Local.slot(i), hal), hsr,
          (%Equal.sym(Cmp, Word.cmp(64n, addr, addr), EQ{}, W.cmp.same(64n, addr)) : {Cmp.is_le(_) == True{} : Bool}; {==}))
      +nr = List.length(&2, Sx.Wasm.Value, rest)
      +hfit_next: {N.fits(64n, 1n+nr) == True{} : Bool} = N.fits.pred(64n, 1n+nr, hfit64_1)
      use_prol_over_iter(e, rs, xb, bits, rip0, rbp, off, i, v0, 1n+nr, True{},
        step.prol_over_iter(e, rs, xb, bits, rip0, rbp, off, i, v0, 1n+nr, True{}, erip, er10, er9, er11_1,
          hal, hhi, hle, hi_nc, hnc_off, hle_off, hv0, cond.ne.sub1_succ(XW.U64.from_nat(2n+nr), XW.U64.from_nat(1n), nr, hfit_next), cs, hc),
        ProlOverOk(e, rs, xb, bits, rbp, i, Word.add(64n, rip0, XW.U64.from_nat(20n)), Con{v0, Con{v1, rest}}, Nat.mul(6n, 2n+nr)),
        +rs6 => hs6 => erip6 => er6_10 => er6_9 => er6_11 => er4 => er5 => er12 => er13 => er14 => er15 =>
          +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), addr, cs, hb1)
          +hof_al1 = aligned8.add_u32_8(256, off, hof_al)
          +hov1_b = over_args.below(Con{v1, rest}, xb, xb1, addr, U32.add(off, 8), hof_al1, hb1, hov1)
          +ih = step.prol_over_loop(rest, v1, e, rs6, xb1, bits, rip0, rbp, U32.add(off, 8), U32.inc(i),
            erip6, er6_10, er6_9, er6_11, hal, hhi, hle, hbss, hof_al1, hfit_next, hlf1, hof1, hov1_b, cs1, hc)
          use_prol_over_ok(e, rs6, xb1, bits, rbp, U32.inc(i), Word.add(64n, rip0, XW.U64.from_nat(20n)), Con{v1, rest}, Nat.mul(6n, 1n+nr), ih,
            ProlOverOk(e, rs, xb, bits, rbp, i, Word.add(64n, rip0, XW.U64.from_nat(20n)), Con{v0, Con{v1, rest}}, Nat.mul(6n, 2n+nr)),
            +rs_end => +xb_end => hs_r => erip_e => er4_e => er5_e => er12_e => er13_e => er14_e => er15_e => +hb_r => hloc_r =>
              +ek: {Nat.add(6n, Nat.mul(6n, 1n+nr)) == Nat.mul(6n, 2n+nr) : Nat} =
                Equal.sym(Nat, Nat.mul(6n, 2n+nr), Nat.add(6n, Nat.mul(6n, 1n+nr)), Ct.nat.mul.succ.r(6n, 1n+nr))
              +hs_tot: XSt.Steps(Nat.mul(6n, 2n+nr), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_end, xb_end, bits)) =
                (%ek : XSt.Steps(_, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_end, xb_end, bits));
                 XSt.steps.trans(6n, Nat.mul(6n, 1n+nr), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs6, xb1, bits), Mc.StateOf(e, rs_end, xb_end, bits), hs6, hs_r))
              +hlt_inc: {U32.is_lt(Ob.Local.slot(i), Ob.Local.slot(U32.inc(i))) == True{} : Bool} = Op.u32.lt_inc(Ob.Local.slot(i), hi_nc)
              +hgt = Op.slot_addr.lt_of_gt(rbp, Ob.Local.slot(i), Ob.Local.slot(U32.inc(i)), hhi, hlt_inc)
              +hle_a = Iv.cmp.lt.le(Word.cmp(64n, Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))), addr), hgt)
              +hb_tot = Op.below.trans(xb, xb1, xb_end, addr, hb1, Op.below.widen(xb1, xb_end, Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))), addr, hle_a, hb_r))
              +hl0: {St.Bytes.load64(xb_end, addr) == St.Val64(v0) : Word(64n)} =
                Equal.trans(Word(64n), St.Bytes.load64(xb_end, addr), St.Bytes.load64(xb1, addr), St.Val64(v0),
                  Op.below.load64_gt(xb1, xb_end, Iv.SlotAddr(rbp, Ob.Local.slot(U32.inc(i))), addr, Iv.slot_addr.aligned8(rbp, Ob.Local.slot(i), hal), hgt, hb_r),
                  St.load64.store64.eq(xb, addr, St.Val64(v0)))
              (rs_end, (xb_end, (hs_tot, (erip_e,
                (Equal.trans(Word(64n), XE.Regs.get(rs_end, 4), XE.Regs.get(rs6, 4), XE.Regs.get(rs, 4), er4_e, er4),
                (Equal.trans(Word(64n), XE.Regs.get(rs_end, 5), XE.Regs.get(rs6, 5), XE.Regs.get(rs, 5), er5_e, er5),
                (Equal.trans(Word(64n), XE.Regs.get(rs_end, 12), XE.Regs.get(rs6, 12), XE.Regs.get(rs, 12), er12_e, er12),
                (Equal.trans(Word(64n), XE.Regs.get(rs_end, 13), XE.Regs.get(rs6, 13), XE.Regs.get(rs, 13), er13_e, er13),
                (Equal.trans(Word(64n), XE.Regs.get(rs_end, 14), XE.Regs.get(rs6, 14), XE.Regs.get(rs, 14), er14_e, er14),
                (Equal.trans(Word(64n), XE.Regs.get(rs_end, 15), XE.Regs.get(rs6, 15), XE.Regs.get(rs, 15), er15_e, er15),
                (hb_tot, (hl0, hloc_r))))))))))))))

def ProlOverSteps(p: U32, vs: List<&2, Sx.Wasm.Value>) -> Nat:
  Bool.pick(Nat, U32.is_lt(8, p), Nat.add(3n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, vs))), 0n)

def prol_over_setup.keep(+rs: XE.Regs, +rs_a: XE.Regs, +rs_b: XE.Regs, +rs_c: XE.Regs,
  +rip_a: Word(64n), +rip_b_r: Word(64n), +rip_c_r: Word(64n), +u: U32,
  +era: {rs_a == XE.Regs.set(XE.Regs.set_rip(rs, rip_a), 10, H.W64(256, 128)) : XE.Regs},
  +erb: {rs_b == XE.Regs.set(XE.Regs.set_rip(rs_a, rip_b_r), 9, Iv.SlotAddr(XE.Regs.get(rs_a, 5), Ob.Local.slot(8))) : XE.Regs},
  +erc: {rs_c == XE.Regs.set(XE.Regs.set_rip(rs_b, rip_c_r), 11, H.W64(0, u)) : XE.Regs},
  +r: U32, +hr16: {U32.is_lt(r, 16) == True{} : Bool},
  hn9: {U32.is_eq(9, r) == False{} : Bool}, hn10: {U32.is_eq(10, r) == False{} : Bool}, hn11: {U32.is_eq(11, r) == False{} : Bool}) ->
  {XE.Regs.get(rs_c, r) == XE.Regs.get(rs, r) : Word(64n)}:
  Equal.trans(Word(64n), XE.Regs.get(rs_c, r), XE.Regs.get(rs_b, r), XE.Regs.get(rs, r),
    (%Equal.sym(XE.Regs, rs_c, XE.Regs.set(XE.Regs.set_rip(rs_b, rip_c_r), 11, H.W64(0, u)), erc) : {XE.Regs.get(_, r) == XE.Regs.get(rs_b, r) : Word(64n)};
     Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs_b, rip_c_r), 11, H.W64(0, u)), r), XE.Regs.get(XE.Regs.set_rip(rs_b, rip_c_r), r), XE.Regs.get(rs_b, r),
       St.regs.get.set.ne(XE.Regs.set_rip(rs_b, rip_c_r), 11, r, H.W64(0, u), {==}, hr16, hn11), St.regs.get.set_rip(rs_b, r, rip_c_r))),
    Equal.trans(Word(64n), XE.Regs.get(rs_b, r), XE.Regs.get(rs_a, r), XE.Regs.get(rs, r),
      (%Equal.sym(XE.Regs, rs_b, XE.Regs.set(XE.Regs.set_rip(rs_a, rip_b_r), 9, Iv.SlotAddr(XE.Regs.get(rs_a, 5), Ob.Local.slot(8))), erb) : {XE.Regs.get(_, r) == XE.Regs.get(rs_a, r) : Word(64n)};
       Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs_a, rip_b_r), 9, Iv.SlotAddr(XE.Regs.get(rs_a, 5), Ob.Local.slot(8))), r), XE.Regs.get(XE.Regs.set_rip(rs_a, rip_b_r), r), XE.Regs.get(rs_a, r),
         St.regs.get.set.ne(XE.Regs.set_rip(rs_a, rip_b_r), 9, r, Iv.SlotAddr(XE.Regs.get(rs_a, 5), Ob.Local.slot(8)), {==}, hr16, hn9), St.regs.get.set_rip(rs_a, r, rip_b_r))),
      (%Equal.sym(XE.Regs, rs_a, XE.Regs.set(XE.Regs.set_rip(rs, rip_a), 10, H.W64(256, 128)), era) : {XE.Regs.get(_, r) == XE.Regs.get(rs, r) : Word(64n)};
       Equal.trans(Word(64n), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip_a), 10, H.W64(256, 128)), r), XE.Regs.get(XE.Regs.set_rip(rs, rip_a), r), XE.Regs.get(rs, r),
         St.regs.get.set.ne(XE.Regs.set_rip(rs, rip_a), 10, r, H.W64(256, 128), {==}, hr16, hn10), St.regs.get.set_rip(rs, r, rip_a)))))

def step.prol_over.if(gt8: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rbp: Word(64n), +p: U32, vs: List<&2, Sx.Wasm.Value>,
  +egt8: {U32.is_lt(8, p) == gt8 : Bool},
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, +hle: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +evlen: Bool.pick(Data, gt8, {List.length(&2, Sx.Wasm.Value, vs) == U32.to_nat(U32.sub(p, 8)) : Nat}, {vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hloc_fit: Op.LocalsFit(8, vs, 4294967294),
  hov_fit: OverFit(128, vs),
  hov: OverArgs(xb, 128, vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Prologue.over(p, o), Xe.pure.prologue_over(p)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  ProlOverOk(e, rs, xb, bits, rbp, 8,
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Prologue.over(p, o), Xe.pure.prologue_over(p))))),
    vs, ProlOverSteps(p, vs)):
  match gt8 vs egt8 evlen hloc_fit hov_fit hov:
    case False{} +vs0 hle8 ev_nil _ _ _:
      +bs_all = Xe.pure.bs(o => Ob.Prologue.over(p, o), Xe.pure.prologue_over(p))
      +ep_nil: {bs_all == Nil{} : Bs()} =
        (%Equal.sym(Bool, U32.is_lt(8, p), False{}, hle8) :
          {Xe.pure.bs(o => Ob.If.out(_,
            o1 => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236],
              Ob.Out.u32(U32.sub(p, 8), Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o1))), o1 => o1, o),
            Xe.pure.if(_,
              o1 => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236],
                Ob.Out.u32(U32.sub(p, 8), Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o1))), o1 => o1,
              Xe.pure.then(o => Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o),
                o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], Ob.Out.u32(U32.sub(p, 8), o)),
                Xe.pure.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187]),
                Xe.pure.then(o => Ob.Out.u32(U32.sub(p, 8), o), o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], o),
                  Xe.pure.u32(U32.sub(p, 8)), Xe.pure.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236]))),
              Xe.pure.id())) == Nil{} : Bs()}; {==})
      +erip_end: {XE.Regs.rip(rs) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        (%Equal.sym(Bs(), bs_all, Nil{}, ep_nil) : {XE.Regs.rip(rs) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), _))) : Word(64n)};
         Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)), XE.Regs.rip(rs), X.adc.zero(64n, XE.Regs.rip(rs))))
      %Equal.sym(Bool, U32.is_lt(8, p), False{}, hle8) :
        ProlOverOk(e, rs, xb, bits, rbp, 8, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), vs0,
          Bool.pick(Nat, _, Nat.add(3n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, vs0))), 0n))
      %Equal.sym(List<&2, Sx.Wasm.Value>, vs0, Nil{}, ev_nil) :
        ProlOverOk(e, rs, xb, bits, rbp, 8, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), _, 0n)
      (rs, (xb, (XSt.steps.refl(Mc.StateOf(e, rs, xb, bits)), (erip_end, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (Op.below.refl(xb, Iv.SlotAddr(rbp, 9)), Unit{})))))))))))
    case True{} Nil{} hgt8 ev0 _ _ _:
      +bs_all = Xe.pure.bs(o => Ob.Prologue.over(p, o), Xe.pure.prologue_over(p))
      +u = U32.sub(p, 8)
      +hu_ne: {U32.is_eq(u, 0) == False{} : Bool} = u32.sub.ne0(8, p, hgt8)
      +eu0: {u == 0 : U32} = u32.to_nat.inj(u, 0, Equal.sym(Nat, 0n, U32.to_nat(u), ev0))
      K.ff(ProlOverOk(e, rs, xb, bits, rbp, 8, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), Nil{}, ProlOverSteps(p, Nil{})),
        Equal.trans(Bool, False{}, U32.is_eq(u, 0), True{}, Equal.sym(Bool, U32.is_eq(u, 0), False{}, hu_ne),
          (%Equal.sym(U32, u, 0, eu0) : {U32.is_eq(_, 0) == True{} : Bool}; {==})))
    case True{} Con{+v0, +rest} hgt8 ev1 hlf1 hof1 hov1:
      +bs_all = Xe.pure.bs(o => Ob.Prologue.over(p, o), Xe.pure.prologue_over(p))
      +u = U32.sub(p, 8)
      +bs_pre: Bs() = [Sd.Byte.from_u32(77), Sd.Byte.from_u32(141), Sd.Byte.from_u32(151), Sd.Byte.from_u32(128), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0),
                       Sd.Byte.from_u32(76), Sd.Byte.from_u32(141), Sd.Byte.from_u32(77), Sd.Byte.from_u32(184), Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)]
      +bs_t: Bs() = K.app(Word(8n), bs_pre, K.app(Word(8n), Ob.Four(u, Nil{}), ProlOverLoopBs()))
      +et_raw: {bs_all == Xe.pure.bs(
          o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236],
            Ob.Out.u32(u, Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o))),
          Xe.pure.then(o => Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o),
            o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], Ob.Out.u32(u, o)),
            Xe.pure.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187]),
            Xe.pure.then(o => Ob.Out.u32(u, o), o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], o),
              Xe.pure.u32(u), Xe.pure.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236])))) : Bs()} =
        (%Equal.sym(Bool, U32.is_lt(8, p), True{}, hgt8) :
          {Xe.pure.bs(o => Ob.If.out(_,
            o1 => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236],
              Ob.Out.u32(u, Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o1))), o1 => o1, o),
            Xe.pure.if(_,
              o1 => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236],
                Ob.Out.u32(u, Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o1))), o1 => o1,
              Xe.pure.then(o => Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o),
                o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], Ob.Out.u32(u, o)),
                Xe.pure.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187]),
                Xe.pure.then(o => Ob.Out.u32(u, o), o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], o),
                  Xe.pure.u32(u), Xe.pure.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236]))),
              Xe.pure.id())) ==
           Xe.pure.bs(
             o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236],
               Ob.Out.u32(u, Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o))),
             Xe.pure.then(o => Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o),
               o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], Ob.Out.u32(u, o)),
               Xe.pure.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187]),
               Xe.pure.then(o => Ob.Out.u32(u, o), o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], o),
                 Xe.pure.u32(u), Xe.pure.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236])))) : Bs()}; {==})
      +et1 = Xe.pure.bs.then(o => Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o),
        o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], Ob.Out.u32(u, o)),
        Xe.pure.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187]),
        Xe.pure.then(o => Ob.Out.u32(u, o), o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], o),
          Xe.pure.u32(u), Xe.pure.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236])))
      +et2 = Xe.pure.bs.then(o => Ob.Out.u32(u, o), o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], o),
        Xe.pure.u32(u), Xe.pure.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236]))
      +bs_mid1 = Xe.pure.bs(o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236],
        Ob.Out.u32(u, Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o))),
        Xe.pure.then(o => Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o),
          o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], Ob.Out.u32(u, o)),
          Xe.pure.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187]),
          Xe.pure.then(o => Ob.Out.u32(u, o), o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], o),
            Xe.pure.u32(u), Xe.pure.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236]))))
      +bs_mid2 = Xe.pure.bs(o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], Ob.Out.u32(u, o)),
        Xe.pure.then(o => Ob.Out.u32(u, o), o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], o),
          Xe.pure.u32(u), Xe.pure.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236])))
      +et: {bs_all == bs_t : Bs()} =
        Equal.trans(Bs(), bs_all, K.app(Word(8n), bs_pre, bs_mid2), bs_t,
          Equal.trans(Bs(), bs_all, bs_mid1, K.app(Word(8n), bs_pre, bs_mid2), et_raw, et1),
          Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs_pre, z), bs_mid2, K.app(Word(8n), Ob.Four(u, Nil{}), ProlOverLoopBs()), et2))
      +bs_lea10: Bs() = [Sd.Byte.from_u32(77), Sd.Byte.from_u32(141), Sd.Byte.from_u32(151), Sd.Byte.from_u32(128), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0)]
      +bs_lea9: Bs() = [Sd.Byte.from_u32(76), Sd.Byte.from_u32(141), Sd.Byte.from_u32(77), Sd.Byte.from_u32(184)]
      +bs_imm: Bs() = Xe.pure.bs(o => Ob.X.imm32(11, u, o), Xe.pure.imm32(11, u))
      +eimm_bs: {bs_imm == K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})) : Bs()} = {==}
      +bs_re: Bs() = K.app(Word(8n), bs_lea10, K.app(Word(8n), bs_lea9, K.app(Word(8n), bs_imm, ProlOverLoopBs())))
      +ere: {bs_t == bs_re : Bs()} =
        Equal.trans(Bs(), bs_t,
          K.app(Word(8n), bs_lea10, K.app(Word(8n), bs_lea9, K.app(Word(8n), K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})), ProlOverLoopBs()))),
          bs_re,
          Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs_lea10, K.app(Word(8n), bs_lea9, z)),
            K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], K.app(Word(8n), Ob.Four(u, Nil{}), ProlOverLoopBs())),
            K.app(Word(8n), K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})), ProlOverLoopBs()),
            Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})), ProlOverLoopBs()),
              K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], K.app(Word(8n), Ob.Four(u, Nil{}), ProlOverLoopBs())),
              K.app.assoc(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{}), ProlOverLoopBs()))),
          Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs_lea10, K.app(Word(8n), bs_lea9, K.app(Word(8n), z, ProlOverLoopBs()))),
            K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})), bs_imm, Equal.sym(Bs(), bs_imm, K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})), eimm_bs)))
      +et_re = Equal.trans(Bs(), bs_all, bs_t, bs_re, et, ere)
      +elen: {List.length(&2, Word(8n), bs_all) == 37n : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), bs_all), List.length(&2, Word(8n), bs_t), 37n,
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, bs_t, et),
          Equal.trans(Nat, List.length(&2, Word(8n), bs_t), Nat.add(13n, List.length(&2, Word(8n), K.app(Word(8n), Ob.Four(u, Nil{}), ProlOverLoopBs()))), 37n,
            Op.list.len.kapp(Word(8n), bs_pre, K.app(Word(8n), Ob.Four(u, Nil{}), ProlOverLoopBs())),
            Equal.cong(Nat, Nat, z => Nat.add(13n, z), List.length(&2, Word(8n), K.app(Word(8n), Ob.Four(u, Nil{}), ProlOverLoopBs())), 24n,
              Op.list.len.kapp(Word(8n), Ob.Four(u, Nil{}), ProlOverLoopBs()))))
      +hc_re: Mc.CodeSpan(bs_re, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%et_re : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      +p1 = Mc.code_span.split_k(bs_lea10, K.app(Word(8n), bs_lea9, K.app(Word(8n), bs_imm, ProlOverLoopBs())), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc_re)
      +hc_lea10 = K.p2.fst(Mc.CodeSpan(bs_lea10, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(K.app(Word(8n), bs_lea9, K.app(Word(8n), bs_imm, ProlOverLoopBs())), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), p1)
      +hc_a1 = K.p2.snd(Mc.CodeSpan(bs_lea10, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(K.app(Word(8n), bs_lea9, K.app(Word(8n), bs_imm, ProlOverLoopBs())), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), p1)
      +p2 = Mc.code_span.split_k(bs_lea9, K.app(Word(8n), bs_imm, ProlOverLoopBs()), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n)), hc_a1)
      +hc_lea9 = K.p2.fst(Mc.CodeSpan(bs_lea9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
        Mc.CodeSpan(K.app(Word(8n), bs_imm, ProlOverLoopBs()), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n)), XW.U64.from_nat(4n))), p2)
      +hc_a2_raw = K.p2.snd(Mc.CodeSpan(bs_lea9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
        Mc.CodeSpan(K.app(Word(8n), bs_imm, ProlOverLoopBs()), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n)), XW.U64.from_nat(4n))), p2)
      +hc_a2: Mc.CodeSpan(K.app(Word(8n), bs_imm, ProlOverLoopBs()), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n))) =
        (%Mc.add.rip.assoc(XE.Regs.rip(rs), 7n, 4n) : Mc.CodeSpan(K.app(Word(8n), bs_imm, ProlOverLoopBs()), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_a2_raw)
      +p3 = Mc.code_span.split_k(bs_imm, ProlOverLoopBs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)), hc_a2)
      +hc_imm = K.p2.fst(Mc.CodeSpan(bs_imm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n))),
        Mc.CodeSpan(ProlOverLoopBs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)), XW.U64.from_nat(List.length(&2, Word(8n), bs_imm)))), p3)
      +hc_lp_raw = K.p2.snd(Mc.CodeSpan(bs_imm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n))),
        Mc.CodeSpan(ProlOverLoopBs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)), XW.U64.from_nat(List.length(&2, Word(8n), bs_imm)))), p3)
      +elen_imm: {List.length(&2, Word(8n), bs_imm) == 6n : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), bs_imm), Nat.add(2n, List.length(&2, Word(8n), Ob.Four(u, Nil{}))), 6n,
          Op.list.len.kapp(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})), {==})
      +rip_lp = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(17n))
      +hc_lp: Mc.CodeSpan(ProlOverLoopBs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip_lp) =
        (%Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)), XW.U64.from_nat(List.length(&2, Word(8n), bs_imm))),
            Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)), XW.U64.from_nat(6n)), rip_lp,
            Equal.cong(Nat, Word(64n), z => Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)), XW.U64.from_nat(z)), List.length(&2, Word(8n), bs_imm), 6n, elen_imm),
            Mc.add.rip.assoc(XE.Regs.rip(rs), 11n, 6n)) :
          Mc.CodeSpan(ProlOverLoopBs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_lp_raw)
      +hs_a = step.lea_r10_over(e, rs, xb, bits, er15, cs, hc_lea10)
      +rip_a = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))
      +rs_a = XE.Regs.set(XE.Regs.set_rip(rs, rip_a), 10, H.W64(256, 128))
      +erip_a: {XE.Regs.rip(rs_a) == rip_a : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs_a), XE.Regs.rip(XE.Regs.set_rip(rs, rip_a)), rip_a, St.regs.rip.set(XE.Regs.set_rip(rs, rip_a), 10, H.W64(256, 128), {==}), Mc.regs.rip.set_rip(rs, rip_a))
      +hc_lea9_a: Mc.CodeSpan(bs_lea9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs_a)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs_a), rip_a, erip_a) : Mc.CodeSpan(bs_lea9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_lea9)
      +hs_b = step.lea_r9_rbp_m72(e, rs_a, xb, bits, cs, hc_lea9_a)
      +rip_b_r = Word.add(64n, XE.Regs.rip(rs_a), XW.U64.from_nat(4n))
      +rs_b = XE.Regs.set(XE.Regs.set_rip(rs_a, rip_b_r), 9, Iv.SlotAddr(XE.Regs.get(rs_a, 5), Ob.Local.slot(8)))
      +erip_b: {XE.Regs.rip(rs_b) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs_b), rip_b_r, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)),
          Equal.trans(Word(64n), XE.Regs.rip(rs_b), XE.Regs.rip(XE.Regs.set_rip(rs_a, rip_b_r)), rip_b_r,
            St.regs.rip.set(XE.Regs.set_rip(rs_a, rip_b_r), 9, Iv.SlotAddr(XE.Regs.get(rs_a, 5), Ob.Local.slot(8)), {==}), Mc.regs.rip.set_rip(rs_a, rip_b_r)),
          Equal.trans(Word(64n), rip_b_r, Word.add(64n, rip_a, XW.U64.from_nat(4n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs_a), rip_a, erip_a),
            Mc.add.rip.assoc(XE.Regs.rip(rs), 7n, 4n)))
      +hc_imm_b: Mc.CodeSpan(bs_imm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs_b)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs_b), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)), erip_b) :
          Mc.CodeSpan(bs_imm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_imm)
      +hs_c = Mc.step.imm32(e, rs_b, xb, bits, 11, u, {==}, cs, hc_imm_b)
      +rip_c_r = Word.add(64n, XE.Regs.rip(rs_b), XW.U64.from_nat(6n))
      +rs_c = XE.Regs.set(XE.Regs.set_rip(rs_b, rip_c_r), 11, H.W64(0, u))
      +erip_c: {XE.Regs.rip(rs_c) == rip_lp : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs_c), rip_c_r, rip_lp,
          Equal.trans(Word(64n), XE.Regs.rip(rs_c), XE.Regs.rip(XE.Regs.set_rip(rs_b, rip_c_r)), rip_c_r,
            St.regs.rip.set(XE.Regs.set_rip(rs_b, rip_c_r), 11, H.W64(0, u), {==}), Mc.regs.rip.set_rip(rs_b, rip_c_r)),
          Equal.trans(Word(64n), rip_c_r, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)), XW.U64.from_nat(6n)), rip_lp,
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(6n)), XE.Regs.rip(rs_b), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(11n)), erip_b),
            Mc.add.rip.assoc(XE.Regs.rip(rs), 11n, 6n)))
      +hs_abc = XSt.steps.trans(1n, 2n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_a, xb, bits), Mc.StateOf(e, rs_c, xb, bits), hs_a,
        XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs_a, xb, bits), Mc.StateOf(e, rs_b, xb, bits), Mc.StateOf(e, rs_c, xb, bits), hs_b, hs_c))
      +er_a5: {XE.Regs.get(rs_a, 5) == rbp : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs_a, 5), XE.Regs.get(rs, 5), rbp,
          Equal.trans(Word(64n), XE.Regs.get(rs_a, 5), XE.Regs.get(XE.Regs.set_rip(rs, rip_a), 5), XE.Regs.get(rs, 5),
            St.regs.get.set.ne(XE.Regs.set_rip(rs, rip_a), 10, 5, H.W64(256, 128), {==}, {==}, {==}), St.regs.get.set_rip(rs, 5, rip_a)), erbp)
      +erc_10: {XE.Regs.get(rs_c, 10) == H.W64(256, 128) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs_c, 10), XE.Regs.get(rs_b, 10), H.W64(256, 128),
          Equal.trans(Word(64n), XE.Regs.get(rs_c, 10), XE.Regs.get(XE.Regs.set_rip(rs_b, rip_c_r), 10), XE.Regs.get(rs_b, 10),
            St.regs.get.set.ne(XE.Regs.set_rip(rs_b, rip_c_r), 11, 10, H.W64(0, u), {==}, {==}, {==}), St.regs.get.set_rip(rs_b, 10, rip_c_r)),
          Equal.trans(Word(64n), XE.Regs.get(rs_b, 10), XE.Regs.get(rs_a, 10), H.W64(256, 128),
            Equal.trans(Word(64n), XE.Regs.get(rs_b, 10), XE.Regs.get(XE.Regs.set_rip(rs_a, rip_b_r), 10), XE.Regs.get(rs_a, 10),
              St.regs.get.set.ne(XE.Regs.set_rip(rs_a, rip_b_r), 9, 10, Iv.SlotAddr(XE.Regs.get(rs_a, 5), Ob.Local.slot(8)), {==}, {==}, {==}), St.regs.get.set_rip(rs_a, 10, rip_b_r)),
            St.regs.get.set.eq(XE.Regs.set_rip(rs, rip_a), 10, H.W64(256, 128), {==})))
      +erc_9: {XE.Regs.get(rs_c, 9) == Iv.SlotAddr(rbp, Ob.Local.slot(8)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs_c, 9), XE.Regs.get(rs_b, 9), Iv.SlotAddr(rbp, Ob.Local.slot(8)),
          Equal.trans(Word(64n), XE.Regs.get(rs_c, 9), XE.Regs.get(XE.Regs.set_rip(rs_b, rip_c_r), 9), XE.Regs.get(rs_b, 9),
            St.regs.get.set.ne(XE.Regs.set_rip(rs_b, rip_c_r), 11, 9, H.W64(0, u), {==}, {==}, {==}), St.regs.get.set_rip(rs_b, 9, rip_c_r)),
          Equal.trans(Word(64n), XE.Regs.get(rs_b, 9), Iv.SlotAddr(XE.Regs.get(rs_a, 5), Ob.Local.slot(8)), Iv.SlotAddr(rbp, Ob.Local.slot(8)),
            St.regs.get.set.eq(XE.Regs.set_rip(rs_a, rip_b_r), 9, Iv.SlotAddr(XE.Regs.get(rs_a, 5), Ob.Local.slot(8)), {==}),
            Equal.cong(Word(64n), Word(64n), z => Iv.SlotAddr(z, Ob.Local.slot(8)), XE.Regs.get(rs_a, 5), rbp, er_a5)))
      +erc_11_u: {XE.Regs.get(rs_c, 11) == XW.U64.from_nat(U32.to_nat(u)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs_c, 11), H.W64(0, u), XW.U64.from_nat(U32.to_nat(u)),
          St.regs.get.set.eq(XE.Regs.set_rip(rs_b, rip_c_r), 11, H.W64(0, u), {==}), w64_0.eq_from_nat(u))
      +erip_tot: {Word.add(64n, rip_lp, XW.U64.from_nat(20n)) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, rip_lp, XW.U64.from_nat(20n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(37n)),
          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
          Mc.add.rip.assoc(XE.Regs.rip(rs), 17n, 20n),
          Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), 37n, List.length(&2, Word(8n), bs_all),
            Equal.sym(Nat, List.length(&2, Word(8n), bs_all), 37n, elen)))
      +nr = List.length(&2, Sx.Wasm.Value, rest)
      +erc_11: {XE.Regs.get(rs_c, 11) == XW.U64.from_nat(1n+nr) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs_c, 11), XW.U64.from_nat(U32.to_nat(u)), XW.U64.from_nat(1n+nr),
          erc_11_u, Equal.cong(Nat, Word(64n), z => XW.U64.from_nat(z), U32.to_nat(u), 1n+nr, Equal.sym(Nat, 1n+nr, U32.to_nat(u), ev1)))
      +hfit64: {N.fits(64n, 1n+nr) == True{} : Bool} =
        (%Equal.sym(Nat, 1n+nr, U32.to_nat(u), ev1) : {N.fits(64n, _) == True{} : Bool};
         N.fits.more(32n, 32n, U32.to_nat(u), u32.to_nat.fits32(u)))
      +lp = step.prol_over_loop(rest, v0, e, rs_c, xb, bits, rip_lp, rbp, 128, 8,
        erip_c, erc_10, erc_9, erc_11, hal, hhi, hle, hbss, ({==}, ({==}, {==})), hfit64, hlf1, hof1, hov1, cs, hc_lp)
      %Equal.sym(Bool, U32.is_lt(8, p), True{}, hgt8) :
        ProlOverOk(e, rs, xb, bits, rbp, 8, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), Con{v0, rest},
          Bool.pick(Nat, _, Nat.add(3n, Nat.mul(6n, 1n+nr)), 0n))
      use_prol_over_ok(e, rs_c, xb, bits, rbp, 8, Word.add(64n, rip_lp, XW.U64.from_nat(20n)), Con{v0, rest}, Nat.mul(6n, 1n+nr), lp,
        ProlOverOk(e, rs, xb, bits, rbp, 8, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), Con{v0, rest}, Nat.add(3n, Nat.mul(6n, 1n+nr))),
        +rs_e => +xb_e => hs_lp => erip_e => er4_e => er5_e => er12_e => er13_e => er14_e => er15_e => hb_e => hloc_e =>
          (rs_e, (xb_e,
            (XSt.steps.trans(3n, Nat.mul(6n, 1n+nr), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_c, xb, bits), Mc.StateOf(e, rs_e, xb_e, bits), hs_abc, hs_lp),
            (Equal.trans(Word(64n), XE.Regs.rip(rs_e), Word.add(64n, rip_lp, XW.U64.from_nat(20n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), erip_e, erip_tot),
            (Equal.trans(Word(64n), XE.Regs.get(rs_e, 4), XE.Regs.get(rs_c, 4), XE.Regs.get(rs, 4), er4_e, prol_over_setup.keep(rs, rs_a, rs_b, rs_c, rip_a, rip_b_r, rip_c_r, u, {==}, {==}, {==}, 4, {==}, {==}, {==}, {==})),
            (Equal.trans(Word(64n), XE.Regs.get(rs_e, 5), XE.Regs.get(rs_c, 5), XE.Regs.get(rs, 5), er5_e, prol_over_setup.keep(rs, rs_a, rs_b, rs_c, rip_a, rip_b_r, rip_c_r, u, {==}, {==}, {==}, 5, {==}, {==}, {==}, {==})),
            (Equal.trans(Word(64n), XE.Regs.get(rs_e, 12), XE.Regs.get(rs_c, 12), XE.Regs.get(rs, 12), er12_e, prol_over_setup.keep(rs, rs_a, rs_b, rs_c, rip_a, rip_b_r, rip_c_r, u, {==}, {==}, {==}, 12, {==}, {==}, {==}, {==})),
            (Equal.trans(Word(64n), XE.Regs.get(rs_e, 13), XE.Regs.get(rs_c, 13), XE.Regs.get(rs, 13), er13_e, prol_over_setup.keep(rs, rs_a, rs_b, rs_c, rip_a, rip_b_r, rip_c_r, u, {==}, {==}, {==}, 13, {==}, {==}, {==}, {==})),
            (Equal.trans(Word(64n), XE.Regs.get(rs_e, 14), XE.Regs.get(rs_c, 14), XE.Regs.get(rs, 14), er14_e, prol_over_setup.keep(rs, rs_a, rs_b, rs_c, rip_a, rip_b_r, rip_c_r, u, {==}, {==}, {==}, 14, {==}, {==}, {==}, {==})),
            (Equal.trans(Word(64n), XE.Regs.get(rs_e, 15), XE.Regs.get(rs_c, 15), XE.Regs.get(rs, 15), er15_e, prol_over_setup.keep(rs, rs_a, rs_b, rs_c, rip_a, rip_b_r, rip_c_r, u, {==}, {==}, {==}, 15, {==}, {==}, {==}, {==})),
            (hb_e, hloc_e))))))))))))

def step.prol_over(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rbp: Word(64n), +p: U32, vs: List<&2, Sx.Wasm.Value>,
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, +hle: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +evlen: Bool.pick(Data, U32.is_lt(8, p), {List.length(&2, Sx.Wasm.Value, vs) == U32.to_nat(U32.sub(p, 8)) : Nat}, {vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hloc_fit: Op.LocalsFit(8, vs, 4294967294),
  hov_fit: OverFit(128, vs),
  hov: OverArgs(xb, 128, vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Prologue.over(p, o), Xe.pure.prologue_over(p)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  ProlOverOk(e, rs, xb, bits, rbp, 8,
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Prologue.over(p, o), Xe.pure.prologue_over(p))))),
    vs, ProlOverSteps(p, vs)):
  step.prol_over.if(U32.is_lt(8, p), e, rs, xb, bits, rbp, p, vs, {==}, erbp, er15, hal, hhi, hle, hbss, evlen, hloc_fit, hov_fit, hov, cs, hc)

# LocalsRel append + GhostLocals + LocalsAgree
# --------------------------------------------

def locals_rel.app(a: List<&2, Sx.Wasm.Value>, +b: List<&2, Sx.Wasm.Value>, +xb: XM.Bytes, +rbp: Word(64n), +i: U32, +j: U32,
  +eij: {U32.add(i, U32.from_nat(List.length(&2, Sx.Wasm.Value, a))) == j : U32},
  ha: Iv.LocalsRel(xb, rbp, i, a), hb: Iv.LocalsRel(xb, rbp, j, b)) ->
  Iv.LocalsRel(xb, rbp, i, K.app(Sx.Wasm.Value, a, b)):
  match a eij ha:
    case Nil{} e0 _:
      +e1: {i == j : U32} = Equal.trans(U32, i, U32.add(i, 0), j, Equal.sym(U32, U32.add(i, 0), i, H.u32.add.zero(i)), e0)
      %Equal.sym(U32, i, j, e1) : Iv.LocalsRel(xb, rbp, _, b)
      hb
    case Con{+v, +rest} e1 ha1:
      (h0, hr) = ha1
      +e_inc: {U32.add(U32.inc(i), U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))) == j : U32} =
        Equal.trans(U32, U32.add(U32.inc(i), U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))),
          U32.add(i, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest))), j,
          Equal.trans(U32, U32.add(U32.inc(i), U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))),
            U32.add(i, U32.inc(U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)))),
            U32.add(i, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest))),
            u32.add.inc_l_r(i, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))),
            Equal.cong(U32, U32, z => U32.add(i, z), U32.inc(U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))),
              U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)), Equal.sym(U32, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)), U32.inc(U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))), u32.from_nat.succ(List.length(&2, Sx.Wasm.Value, rest))))),
          e1)
      (h0, locals_rel.app(rest, b, xb, rbp, U32.inc(i), j, e_inc, hr, hb))

def GhostLocals(n: Nat, +xb: XM.Bytes, +rbp: Word(64n), +i: U32) -> List<&2, Sx.Wasm.Value>:
  match n:
    case 0n: Nil{}
    case 1n+q: Con{Sx.Wasm.Value.i64{St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(i)))}, GhostLocals(q, xb, rbp, U32.inc(i))}

def ghost_locals.rel(n: Nat, +xb: XM.Bytes, +rbp: Word(64n), +i: U32) ->
  Iv.LocalsRel(xb, rbp, i, GhostLocals(n, xb, rbp, i)):
  match n:
    case 0n: Unit{}
    case 1n+q: ({==}, ghost_locals.rel(q, xb, rbp, U32.inc(i)))

def ghost_locals.len(n: Nat, +xb: XM.Bytes, +rbp: Word(64n), +i: U32) ->
  {List.length(&2, Sx.Wasm.Value, GhostLocals(n, xb, rbp, i)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+q: Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, GhostLocals(q, xb, rbp, U32.inc(i))), q, ghost_locals.len(q, xb, rbp, U32.inc(i)))

def RepeatBool(n: Nat, +b: Bool) -> List<&2, Bool>:
  match n:
    case 0n: Nil{}
    case 1n+q: Con{b, RepeatBool(q, b)}

def LocalsAgree(a: List<&2, Sx.Wasm.Value>, b: List<&2, Sx.Wasm.Value>, init: List<&2, Bool>) -> Data:
  match a b init:
    case Nil{} Nil{} Nil{}: Unit
    case Con{va, ra} Con{vb, rb} Con{True{}, ri}:
      K.P2({va == vb : Sx.Wasm.Value}, LocalsAgree(ra, rb, ri))
    case Con{_, ra} Con{_, rb} Con{False{}, ri}:
      LocalsAgree(ra, rb, ri)
    case _ _ _: Empty

def locals_agree.refl(xs: List<&2, Sx.Wasm.Value>, init: List<&2, Bool>,
  hlen: {List.length(&2, Sx.Wasm.Value, xs) == List.length(&2, Bool, init) : Nat}) ->
  LocalsAgree(xs, xs, init):
  match xs init hlen:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, ri} h: K.zero.succ(Empty, List.length(&2, Bool, ri), h)
    case Con{_, rx} Nil{} h: K.zero.succ(Empty, List.length(&2, Sx.Wasm.Value, rx), Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, rx), 0n, h))
    case Con{_, rx} Con{True{}, ri} h: ({==}, locals_agree.refl(rx, ri, K.succ.inj(List.length(&2, Sx.Wasm.Value, rx), List.length(&2, Bool, ri), h)))
    case Con{_, rx} Con{False{}, ri} h: locals_agree.refl(rx, ri, K.succ.inj(List.length(&2, Sx.Wasm.Value, rx), List.length(&2, Bool, ri), h))

def locals_agree.uninit(a: List<&2, Sx.Wasm.Value>, b: List<&2, Sx.Wasm.Value>,
  hlen: {List.length(&2, Sx.Wasm.Value, a) == List.length(&2, Sx.Wasm.Value, b) : Nat}) ->
  LocalsAgree(a, b, RepeatBool(List.length(&2, Sx.Wasm.Value, a), False{})):
  match a b hlen:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, rb} h: K.zero.succ(Empty, List.length(&2, Sx.Wasm.Value, rb), h)
    case Con{_, ra} Nil{} h: K.zero.succ(Empty, List.length(&2, Sx.Wasm.Value, ra), Equal.sym(Nat, 1n+List.length(&2, Sx.Wasm.Value, ra), 0n, h))
    case Con{_, ra} Con{_, rb} h: locals_agree.uninit(ra, rb, K.succ.inj(List.length(&2, Sx.Wasm.Value, ra), List.length(&2, Sx.Wasm.Value, rb), h))

def locals_agree.app(a1: List<&2, Sx.Wasm.Value>, b1: List<&2, Sx.Wasm.Value>, i1: List<&2, Bool>,
  +a2: List<&2, Sx.Wasm.Value>, +b2: List<&2, Sx.Wasm.Value>, +i2: List<&2, Bool>,
  h1: LocalsAgree(a1, b1, i1), h2: LocalsAgree(a2, b2, i2)) ->
  LocalsAgree(K.app(Sx.Wasm.Value, a1, a2), K.app(Sx.Wasm.Value, b1, b2), K.app(Bool, i1, i2)):
  match a1 b1 i1 h1:
    case Nil{} Nil{} Nil{} _: h2
    case Con{_, ra} Con{_, rb} Con{True{}, ri} p:
      (e0, hr) = p
      (e0, locals_agree.app(ra, rb, ri, a2, b2, i2, hr, h2))
    case Con{_, ra} Con{_, rb} Con{False{}, ri} hr:
      locals_agree.app(ra, rb, ri, a2, b2, i2, hr, h2)
    case Nil{} Nil{} Con{bi, ri} em: Empty.absurd(LocalsAgree(a2, b2, Con{bi, K.app(Bool, ri, i2)}), em)
    case Nil{} Con{vb, rb} Nil{} em: Empty.absurd(LocalsAgree(a2, Con{vb, K.app(Sx.Wasm.Value, rb, b2)}, i2), em)
    case Nil{} Con{vb, rb} Con{bi, ri} em: Empty.absurd(LocalsAgree(a2, Con{vb, K.app(Sx.Wasm.Value, rb, b2)}, Con{bi, K.app(Bool, ri, i2)}), em)
    case Con{va, ra} Nil{} Nil{} em: Empty.absurd(LocalsAgree(Con{va, K.app(Sx.Wasm.Value, ra, a2)}, b2, i2), em)
    case Con{va, ra} Nil{} Con{bi, ri} em: Empty.absurd(LocalsAgree(Con{va, K.app(Sx.Wasm.Value, ra, a2)}, b2, Con{bi, K.app(Bool, ri, i2)}), em)
    case Con{va, ra} Con{vb, rb} Nil{} em: Empty.absurd(LocalsAgree(Con{va, K.app(Sx.Wasm.Value, ra, a2)}, Con{vb, K.app(Sx.Wasm.Value, rb, b2)}, i2), em)

# Full Ob.Out.prologue(p, ctx): push rbp; mov rbp, rsp; Frame.sub; Prologue.regs; Prologue.over
def PrologueOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +p: U32, +ctx: Ob.Ctx, +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>) -> Data:
  +bs = Xe.pure.bs(o => Ob.Out.prologue(p, ctx, o), Xe.pure.prologue(p, ctx))
  +rbp1 = Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2({Nat.is_ge(k, 3n) == True{} : Bool},
    K.P2({Nat.is_le(k, Nat.add(4n, Nat.add(List.length(&2, Sx.Wasm.Value, reg_vs), ProlOverSteps(p, over_vs)))) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 5) == rbp1 : Word(64n)},
    K.P2({XE.Regs.get(rs2, 4) == Iv.SlotAddr(rbp1, Ob.Frame.slots(ctx)) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)},
    K.P2(Op.BelowEq(xb, xb2, rbp1),
    K.P2({St.Bytes.load64(xb2, rbp1) == XE.Regs.get(rs, 5) : Word(64n)},
         Iv.LocalsRel(xb2, rbp1, 0, K.app(Sx.Wasm.Value, reg_vs, over_vs))))))))))))))>>>

def maybe_bool(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case None{}: False{}
    case Some{b}: b

def locals_agree.at.if(z: Bool, +va: Sx.Wasm.Value, +vb: Sx.Wasm.Value, +bi: Bool,
  +ra: List<&2, Sx.Wasm.Value>, +rb: List<&2, Sx.Wasm.Value>, +ri: List<&2, Bool>, +i: U32,
  +ez: {U32.is_zero(i) == z : Bool},
  h0: Bool.pick(Data, bi, {va == vb : Sx.Wasm.Value}, Unit),
  hinit: {Ex.Wasm.at.if(Bool, z, bi, u => Ex.Wasm.at(Bool, ri, U32.sub(i, 1))) == Some{True{}} : Maybe<&2, Bool>},
  ih: {Ex.Wasm.at(Bool, ri, U32.sub(i, 1)) == Some{True{}} : Maybe<&2, Bool>} ->
      {Ex.Wasm.at(Sx.Wasm.Value, ra, U32.sub(i, 1)) == Ex.Wasm.at(Sx.Wasm.Value, rb, U32.sub(i, 1)) : Maybe<&2, Sx.Wasm.Value>}) ->
  {Ex.Wasm.at.if(Sx.Wasm.Value, z, va, u => Ex.Wasm.at(Sx.Wasm.Value, ra, U32.sub(i, 1))) ==
   Ex.Wasm.at.if(Sx.Wasm.Value, z, vb, u => Ex.Wasm.at(Sx.Wasm.Value, rb, U32.sub(i, 1))) : Maybe<&2, Sx.Wasm.Value>}:
  match z bi h0 hinit:
    case True{} True{} ev _:
      Equal.cong(Sx.Wasm.Value, Maybe<&2, Sx.Wasm.Value>, x => Some{x}, va, vb, ev)
    case True{} False{} _ hf:
      K.ff({Some{va} == Some{vb} : Maybe<&2, Sx.Wasm.Value>},
        Equal.cong(Maybe<&2, Bool>, Bool, m => maybe_bool(m), Some{False{}}, Some{True{}}, hf))
    case False{} _ _ hi:
      ih(hi)

def locals_agree.at(a: List<&2, Sx.Wasm.Value>, b: List<&2, Sx.Wasm.Value>, init: List<&2, Bool>, +i: U32,
  h: LocalsAgree(a, b, init), hinit: {Ex.Wasm.at(Bool, init, i) == Some{True{}} : Maybe<&2, Bool>}) ->
  {Ex.Wasm.at(Sx.Wasm.Value, a, i) == Ex.Wasm.at(Sx.Wasm.Value, b, i) : Maybe<&2, Sx.Wasm.Value>}:
  match a b init h hinit:
    case Nil{} Nil{} Nil{} _ _: {==}
    case Con{+va, +ra} Con{+vb, +rb} Con{True{}, +ri} p hi:
      (ev, hr) = p
      locals_agree.at.if(U32.is_zero(i), va, vb, True{}, ra, rb, ri, i, {==}, ev, hi,
        hi2 => locals_agree.at(ra, rb, ri, U32.sub(i, 1), hr, hi2))
    case Con{+va, +ra} Con{+vb, +rb} Con{False{}, +ri} hr hi:
      locals_agree.at.if(U32.is_zero(i), va, vb, False{}, ra, rb, ri, i, {==}, Unit{}, hi,
        hi2 => locals_agree.at(ra, rb, ri, U32.sub(i, 1), hr, hi2))
    case Nil{} Nil{} Con{_, _} em _: Empty.absurd({None{} == None{} : Maybe<&2, Sx.Wasm.Value>}, em)
    case Nil{} Con{vb, rb} Nil{} em _: Empty.absurd({None{} == Ex.Wasm.at(Sx.Wasm.Value, Con{vb, rb}, i) : Maybe<&2, Sx.Wasm.Value>}, em)
    case Nil{} Con{vb, rb} Con{_, _} em _: Empty.absurd({None{} == Ex.Wasm.at(Sx.Wasm.Value, Con{vb, rb}, i) : Maybe<&2, Sx.Wasm.Value>}, em)
    case Con{va, ra} Nil{} Nil{} em _: Empty.absurd({Ex.Wasm.at(Sx.Wasm.Value, Con{va, ra}, i) == None{} : Maybe<&2, Sx.Wasm.Value>}, em)
    case Con{va, ra} Nil{} Con{_, _} em _: Empty.absurd({Ex.Wasm.at(Sx.Wasm.Value, Con{va, ra}, i) == None{} : Maybe<&2, Sx.Wasm.Value>}, em)
    case Con{va, ra} Con{vb, rb} Nil{} em _: Empty.absurd({Ex.Wasm.at(Sx.Wasm.Value, Con{va, ra}, i) == Ex.Wasm.at(Sx.Wasm.Value, Con{vb, rb}, i) : Maybe<&2, Sx.Wasm.Value>}, em)

def locals_agree.put.if(z: Bool, +va: Sx.Wasm.Value, +vb: Sx.Wasm.Value, +bi: Bool,
  +ra: List<&2, Sx.Wasm.Value>, +rb: List<&2, Sx.Wasm.Value>, +ri: List<&2, Bool>, +i: U32, +v: Sx.Wasm.Value,
  h0: Bool.pick(Data, bi, {va == vb : Sx.Wasm.Value}, Unit),
  hr: LocalsAgree(ra, rb, ri),
  ih: LocalsAgree(ra, rb, ri) ->
      LocalsAgree(Ex.Wasm.put(Sx.Wasm.Value, ra, U32.sub(i, 1), v), Ex.Wasm.put(Sx.Wasm.Value, rb, U32.sub(i, 1), v), Ex.Wasm.put(Bool, ri, U32.sub(i, 1), True{}))) ->
  LocalsAgree(
    Ex.Wasm.put.if(Sx.Wasm.Value, z, va, v, ra, u => Ex.Wasm.put(Sx.Wasm.Value, ra, U32.sub(i, 1), v)),
    Ex.Wasm.put.if(Sx.Wasm.Value, z, vb, v, rb, u => Ex.Wasm.put(Sx.Wasm.Value, rb, U32.sub(i, 1), v)),
    Ex.Wasm.put.if(Bool, z, bi, True{}, ri, u => Ex.Wasm.put(Bool, ri, U32.sub(i, 1), True{}))):
  match z bi h0:
    case True{} _ _: ({==}, hr)
    case False{} True{} ev: (ev, ih(hr))
    case False{} False{} _: ih(hr)

def locals_agree.put(a: List<&2, Sx.Wasm.Value>, b: List<&2, Sx.Wasm.Value>, init: List<&2, Bool>, +i: U32, +v: Sx.Wasm.Value,
  h: LocalsAgree(a, b, init)) ->
  LocalsAgree(Ex.Wasm.put(Sx.Wasm.Value, a, i, v), Ex.Wasm.put(Sx.Wasm.Value, b, i, v), Ex.Wasm.put(Bool, init, i, True{})):
  match a b init h:
    case Nil{} Nil{} Nil{} _: Unit{}
    case Con{+va, +ra} Con{+vb, +rb} Con{True{}, +ri} p:
      (ev, hr) = p
      locals_agree.put.if(U32.is_zero(i), va, vb, True{}, ra, rb, ri, i, v, ev, hr,
        hr2 => locals_agree.put(ra, rb, ri, U32.sub(i, 1), v, hr2))
    case Con{+va, +ra} Con{+vb, +rb} Con{False{}, +ri} hr:
      locals_agree.put.if(U32.is_zero(i), va, vb, False{}, ra, rb, ri, i, v, Unit{}, hr,
        hr2 => locals_agree.put(ra, rb, ri, U32.sub(i, 1), v, hr2))
    case Nil{} Nil{} Con{bi, ri} em: Empty.absurd(LocalsAgree(Nil{}, Nil{}, Ex.Wasm.put(Bool, Con{bi, ri}, i, True{})), em)
    case Nil{} Con{vb, rb} Nil{} em: Empty.absurd(LocalsAgree(Nil{}, Ex.Wasm.put(Sx.Wasm.Value, Con{vb, rb}, i, v), Nil{}), em)
    case Nil{} Con{vb, rb} Con{bi, ri} em: Empty.absurd(LocalsAgree(Nil{}, Ex.Wasm.put(Sx.Wasm.Value, Con{vb, rb}, i, v), Ex.Wasm.put(Bool, Con{bi, ri}, i, True{})), em)
    case Con{va, ra} Nil{} Nil{} em: Empty.absurd(LocalsAgree(Ex.Wasm.put(Sx.Wasm.Value, Con{va, ra}, i, v), Nil{}, Nil{}), em)
    case Con{va, ra} Nil{} Con{bi, ri} em: Empty.absurd(LocalsAgree(Ex.Wasm.put(Sx.Wasm.Value, Con{va, ra}, i, v), Nil{}, Ex.Wasm.put(Bool, Con{bi, ri}, i, True{})), em)
    case Con{va, ra} Con{vb, rb} Nil{} em: Empty.absurd(LocalsAgree(Ex.Wasm.put(Sx.Wasm.Value, Con{va, ra}, i, v), Ex.Wasm.put(Sx.Wasm.Value, Con{vb, rb}, i, v), Nil{}), em)

def use_frame_sub(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +slots: U32,
  p: FrameSubOk(e, rs, xb, bits, slots), A: Type,
  f: @+k: Nat -> @+rs2: XE.Regs ->
    {Nat.is_ge(k, 1n) == True{} : Bool} -> {Nat.is_le(k, 2n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Frame.sub(slots, o), Xe.pure.frame_sub(slots))))) : Word(64n)} ->
    {XE.Regs.get(rs2, 4) == Word.sub(64n, XE.Regs.get(rs, 4), Op.SlotOff(slots)) : Word(64n)} ->
    {XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
    {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)} ->
    @+e15: {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)} ->
    Op.SlotRegsEx(rs, rs2, 3) -> A) -> A:
  (+k, (+rs2, (hge, (hle, (hs, (erip, (er4, (er5, (er12, (er13, (er14, (+er15, hsl)))))))))))) = p
  f(k, rs2, hge, hle, hs, erip, er4, er5, er12, er13, er14, er15, hsl)

def use_prol_regs(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rbp: Word(64n), +i: U32, +vs: List<&2, Sx.Wasm.Value>,
  p: ProlRegsOk(e, rs, xb, bits, rbp, i, vs), A: Type,
  f: @+xb2: XM.Bytes ->
    XSt.Steps(List.length(&2, Sx.Wasm.Value, vs), Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Prologue.regs(List.length(&2, Sx.Wasm.Value, vs), i, o), Xe.pure.prologue_regs(List.length(&2, Sx.Wasm.Value, vs), i)))))), xb2, bits)) ->
    Op.BelowEq(xb, xb2, Iv.SlotAddr(rbp, Ob.Local.slot(i))) ->
    Iv.LocalsRel(xb2, rbp, i, vs) -> A) -> A:
  (+xb2, (hs, (hb, hloc))) = p
  f(xb2, hs, hb, hloc)

def slot_addr.zero(+rbp: Word(64n)) -> {Iv.SlotAddr(rbp, 0) == rbp : Word(64n)}:
  Equal.trans(Word(64n), Word.sub(64n, rbp, Word.zero(64n)),
    Word.sub(64n, Word.add(64n, rbp, Word.zero(64n)), Word.zero(64n)), rbp,
    Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, Word.zero(64n)), rbp, Word.add(64n, rbp, Word.zero(64n)),
      Equal.sym(Word(64n), Word.add(64n, rbp, Word.zero(64n)), rbp, X.adc.zero(64n, rbp))),
    N.add.sub(64n, rbp, Word.zero(64n), False{}))

def nat.ge0(n: Nat) -> {Nat.is_ge(n, 0n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def nat.le0(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def nat.ge3_add(kf: Nat, +x: Nat, hge: {Nat.is_ge(kf, 1n) == True{} : Bool}) ->
  {Nat.is_ge(Nat.add(2n, Nat.add(kf, x)), 3n) == True{} : Bool}:
  match kf hge:
    case 0n h0: K.ff({Nat.is_ge(Nat.add(2n, Nat.add(0n, x)), 3n) == True{} : Bool}, h0)
    case 1n+q _: nat.ge0(Nat.add(q, x))

def nat.le.add_left(x: Nat, +b: Nat) -> {Nat.is_le(x, Nat.add(b, x)) == True{} : Bool}:
  match x:
    case 0n: nat.le0(Nat.add(b, 0n))
    case 1n++p:
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), K.add.succ(b, p)) : {Nat.is_le(1n+p, _) == True{} : Bool}
      nat.le.add_left(p, b)

def nat.le_add_r(a: Nat, b: Nat, +x: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, x), Nat.add(b, x)) == True{} : Bool}:
  match a b h:
    case 0n _ _: nat.le.add_left(x, b)
    case 1n+p 0n h0: K.ff({Nat.is_le(1n+Nat.add(p, x), x) == True{} : Bool}, h0)
    case 1n+p 1n+q h0: nat.le_add_r(p, q, x, h0)

def prol_join_locals(gt8: Bool, +xb: XM.Bytes, +rbp: Word(64n), +p: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  +egt8: {U32.is_lt(8, p) == gt8 : Bool},
  +eolen: Bool.pick(Data, gt8, {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(p, 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  +erlen8: Bool.pick(Data, gt8, {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  hreg: Iv.LocalsRel(xb, rbp, 0, reg_vs), hov: Iv.LocalsRel(xb, rbp, 8, over_vs)) ->
  Iv.LocalsRel(xb, rbp, 0, K.app(Sx.Wasm.Value, reg_vs, over_vs)):
  match gt8 eolen erlen8:
    case False{} enil _:
      %Equal.sym(List<&2, Sx.Wasm.Value>, over_vs, Nil{}, enil) : Iv.LocalsRel(xb, rbp, 0, K.app(Sx.Wasm.Value, reg_vs, _))
      %Equal.sym(List<&2, Sx.Wasm.Value>, K.app(Sx.Wasm.Value, reg_vs, Nil{}), reg_vs, K.app.nil(Sx.Wasm.Value, reg_vs)) : Iv.LocalsRel(xb, rbp, 0, _)
      hreg
    case True{} _ er8:
      +e08: {U32.add(0, U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs))) == 8 : U32} =
        Equal.trans(U32, U32.add(0, U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs))), U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)), 8,
          u32.zero_add(U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs))), er8)
      locals_rel.app(reg_vs, over_vs, xb, rbp, 0, 8, e08, hreg, hov)

def step.prologue(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +p: U32, +ctx: Ob.Ctx, +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hal_sp: St.Aligned8(XE.Regs.get(rs, 4)),
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hle_rbp1: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +erlen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(p, 8)) : Nat},
  +eolen: Bool.pick(Data, U32.is_lt(8, p), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(p, 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  +erlen8: Bool.pick(Data, U32.is_lt(8, p), {U32.from_nat(List.length(&2, Sx.Wasm.Value, reg_vs)) == 8 : U32}, Unit),
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8), hreg: RegArgs(rs, 0, reg_vs),
  hov_loc: Op.LocalsFit(8, over_vs, 4294967294), hov_fit: OverFit(128, over_vs), hov: OverArgs(xb, 128, over_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Out.prologue(p, ctx, o), Xe.pure.prologue(p, ctx)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PrologueOk(e, rs, xb, bits, p, ctx, reg_vs, over_vs):
  +slots = Ob.Frame.slots(ctx)
  +nr = List.length(&2, Sx.Wasm.Value, reg_vs)
  +bs_all = Xe.pure.bs(o => Ob.Out.prologue(p, ctx, o), Xe.pure.prologue(p, ctx))
  +bs0: Bs() = [Sd.Byte.from_u32(85), Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(229)]
  +bs_f = Xe.pure.bs(o => Ob.Frame.sub(slots, o), Xe.pure.frame_sub(slots))
  +bs_r = Xe.pure.bs(o => Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o), Xe.pure.prologue_regs(U32.to_nat(U32.min(p, 8)), 0))
  +bs_o = Xe.pure.bs(o => Ob.Prologue.over(p, o), Xe.pure.prologue_over(p))
  +bs_r_nr = Xe.pure.bs(o => Ob.Prologue.regs(nr, 0, o), Xe.pure.prologue_regs(nr, 0))
  +er_bs: {bs_r == bs_r_nr : Bs()} =
    Equal.cong(Nat, Bs(), z => Xe.pure.bs(o => Ob.Prologue.regs(z, 0, o), Xe.pure.prologue_regs(z, 0)), U32.to_nat(U32.min(p, 8)), nr, Equal.sym(Nat, nr, U32.to_nat(U32.min(p, 8)), erlen))
  +et1 = Xe.pure.bs.then(o => Ob.Out.bytes([85, 72, 137, 229], o),
    o => Ob.Prologue.over(p, Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, Ob.Frame.sub(slots, o))),
    Xe.pure.bytes([85, 72, 137, 229]),
    Xe.pure.then(o => Ob.Frame.sub(slots, o), o => Ob.Prologue.over(p, Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o)),
      Xe.pure.frame_sub(slots), Xe.pure.then(o => Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o), o => Ob.Prologue.over(p, o),
        Xe.pure.prologue_regs(U32.to_nat(U32.min(p, 8)), 0), Xe.pure.prologue_over(p))))
  +et2 = Xe.pure.bs.then(o => Ob.Frame.sub(slots, o), o => Ob.Prologue.over(p, Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o)),
    Xe.pure.frame_sub(slots), Xe.pure.then(o => Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o), o => Ob.Prologue.over(p, o),
      Xe.pure.prologue_regs(U32.to_nat(U32.min(p, 8)), 0), Xe.pure.prologue_over(p)))
  +et3 = Xe.pure.bs.then(o => Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o), o => Ob.Prologue.over(p, o),
    Xe.pure.prologue_regs(U32.to_nat(U32.min(p, 8)), 0), Xe.pure.prologue_over(p))
  +bs_flat = K.app(Word(8n), bs0, K.app(Word(8n), bs_f, K.app(Word(8n), bs_r, bs_o)))
  +bs_m1 = Xe.pure.bs(o => Ob.Prologue.over(p, Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, Ob.Frame.sub(slots, o))),
    Xe.pure.then(o => Ob.Frame.sub(slots, o), o => Ob.Prologue.over(p, Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o)),
      Xe.pure.frame_sub(slots), Xe.pure.then(o => Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o), o => Ob.Prologue.over(p, o),
        Xe.pure.prologue_regs(U32.to_nat(U32.min(p, 8)), 0), Xe.pure.prologue_over(p))))
  +bs_m2 = Xe.pure.bs(o => Ob.Prologue.over(p, Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o)),
    Xe.pure.then(o => Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o), o => Ob.Prologue.over(p, o),
      Xe.pure.prologue_regs(U32.to_nat(U32.min(p, 8)), 0), Xe.pure.prologue_over(p)))
  +eflat: {bs_all == bs_flat : Bs()} =
    Equal.trans(Bs(), bs_all, K.app(Word(8n), bs0, bs_m1), bs_flat, et1,
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs0, z), bs_m1, K.app(Word(8n), bs_f, K.app(Word(8n), bs_r, bs_o)),
        Equal.trans(Bs(), bs_m1, K.app(Word(8n), bs_f, bs_m2), K.app(Word(8n), bs_f, K.app(Word(8n), bs_r, bs_o)), et2,
          Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs_f, z), bs_m2, K.app(Word(8n), bs_r, bs_o), et3))))
  +lf = List.length(&2, Word(8n), bs_f)
  +lr = List.length(&2, Word(8n), bs_r)
  +lo = List.length(&2, Word(8n), bs_o)
  +elen_all: {List.length(&2, Word(8n), bs_all) == Nat.add(4n, Nat.add(lf, Nat.add(lr, lo))) : Nat} =
    Equal.trans(Nat, List.length(&2, Word(8n), bs_all), List.length(&2, Word(8n), bs_flat), Nat.add(4n, Nat.add(lf, Nat.add(lr, lo))),
      Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, bs_flat, eflat),
      Equal.trans(Nat, List.length(&2, Word(8n), bs_flat), Nat.add(4n, List.length(&2, Word(8n), K.app(Word(8n), bs_f, K.app(Word(8n), bs_r, bs_o)))),
        Nat.add(4n, Nat.add(lf, Nat.add(lr, lo))),
        Op.list.len.kapp(Word(8n), bs0, K.app(Word(8n), bs_f, K.app(Word(8n), bs_r, bs_o))),
        Equal.cong(Nat, Nat, z => Nat.add(4n, z), List.length(&2, Word(8n), K.app(Word(8n), bs_f, K.app(Word(8n), bs_r, bs_o))), Nat.add(lf, Nat.add(lr, lo)),
          Equal.trans(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs_f, K.app(Word(8n), bs_r, bs_o))),
            Nat.add(lf, List.length(&2, Word(8n), K.app(Word(8n), bs_r, bs_o))), Nat.add(lf, Nat.add(lr, lo)),
            Op.list.len.kapp(Word(8n), bs_f, K.app(Word(8n), bs_r, bs_o)),
            Equal.cong(Nat, Nat, z => Nat.add(lf, z), List.length(&2, Word(8n), K.app(Word(8n), bs_r, bs_o)), Nat.add(lr, lo), Op.list.len.kapp(Word(8n), bs_r, bs_o))))))
  # Split CodeSpan: push rbp (1B), mov rbp rsp (3B), bs_f, bs_r, bs_o
  +hc_flat: Mc.CodeSpan(bs_flat, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
    (%eflat : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
  +sp0 = Mc.code_span.split_k(bs0, K.app(Word(8n), bs_f, K.app(Word(8n), bs_r, bs_o)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc_flat)
  +hc0 = K.p2.fst(Mc.CodeSpan(bs0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(K.app(Word(8n), bs_f, K.app(Word(8n), bs_r, bs_o)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), sp0)
  +hc_after0 = K.p2.snd(Mc.CodeSpan(bs0, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(K.app(Word(8n), bs_f, K.app(Word(8n), bs_r, bs_o)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), sp0)
  +sp01 = Mc.code_span.split_k([Sd.Byte.from_u32(85)], [Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(229)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc0)
  +hc_push = K.p2.fst(Mc.CodeSpan([Sd.Byte.from_u32(85)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(229)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(1n))), sp01)
  +hc_mov = K.p2.snd(Mc.CodeSpan([Sd.Byte.from_u32(85)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(229)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(1n))), sp01)
  +sp_f = Mc.code_span.split_k(bs_f, K.app(Word(8n), bs_r, bs_o), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)), hc_after0)
  +hc_f = K.p2.fst(Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))),
    Mc.CodeSpan(K.app(Word(8n), bs_r, bs_o), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)), XW.U64.from_nat(lf))), sp_f)
  +hc_after_f = K.p2.snd(Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))),
    Mc.CodeSpan(K.app(Word(8n), bs_r, bs_o), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)), XW.U64.from_nat(lf))), sp_f)
  +rip_f_end = Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)), XW.U64.from_nat(lf))
  +sp_r = Mc.code_span.split_k(bs_r, bs_o, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip_f_end, hc_after_f)
  +hc_r = K.p2.fst(Mc.CodeSpan(bs_r, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip_f_end),
    Mc.CodeSpan(bs_o, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip_f_end, XW.U64.from_nat(lr))), sp_r)
  +hc_o = K.p2.snd(Mc.CodeSpan(bs_r, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip_f_end),
    Mc.CodeSpan(bs_o, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip_f_end, XW.U64.from_nat(lr))), sp_r)
  # Step 1: push rbp
  +rbp1 = Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))
  +hal_rbp1: St.Aligned8(rbp1) = Iv.slot_addr.aligned8(XE.Regs.get(rs, 4), 1, hal_sp)
  +hhi_rbp1_g = Op.u32.le.to_ge(St.Hi(rbp1), 28672, Op.u32.le.trans(28672, 28681, St.Hi(rbp1), {==}, u32.ge_to_le(28681, St.Hi(rbp1), hhi_rbp1)))
  +hsr_rbp1: Iv.StackRange(rbp1) = (hhi_rbp1_g, hle_rbp1)
  +hcan_push = Op.vmas.can.stack(e, rbp1, 8, False{}, True{}, hsr_rbp1, {==})
  +hs1 = Mc.step.push(e, rs, xb, bits, 5, {==}, hcan_push, cs, hc_push)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(1n))
  +rs1_r = XE.Regs.set_rip(rs, rip1)
  +rs1 = XE.Regs.set(rs1_r, 4, rbp1)
  +xb1 = St.Bytes.store64(xb, rbp1, XE.Regs.get(rs, 5))
  +hb1: Op.BelowEq(xb, xb1, rbp1) =
    Op.below.store(xb, xb, rbp1, rbp1, XE.Regs.get(rs, 5), Op.below.refl(xb, rbp1), hal_rbp1, hsr_rbp1,
      (%Equal.sym(Cmp, Word.cmp(64n, rbp1, rbp1), EQ{}, W.cmp.same(64n, rbp1)) : {Cmp.is_le(_) == True{} : Bool}; {==}))
  +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), rbp1, cs, hb1)
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set(rs1_r, 4, rbp1, {==}), Mc.regs.rip.set_rip(rs, rip1))
  # Step 2: mov rbp, rsp
  +hc_mov1: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(229)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(229)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_mov)
  +hs2 = Mc.step.mov64(e, rs1, xb1, bits, 5, 4, {==}, {==}, cs1, hc_mov1)
  +rip2_r = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))
  +rs2_r = XE.Regs.set_rip(rs1, rip2_r)
  +rs2 = XE.Regs.set(rs2_r, 5, XE.Regs.get(rs1, 4))
  +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2_r, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)),
      Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs2_r), rip2_r, St.regs.rip.set(rs2_r, 5, XE.Regs.get(rs1, 4), {==}), Mc.regs.rip.set_rip(rs1, rip2_r)),
      Equal.trans(Word(64n), rip2_r, Word.add(64n, rip1, XW.U64.from_nat(3n)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs1), rip1, erip1),
        Mc.add.rip.assoc(XE.Regs.rip(rs), 1n, 3n)))
  +ers1_4: {XE.Regs.get(rs1, 4) == rbp1 : Word(64n)} = St.regs.get.set.eq(rs1_r, 4, rbp1, {==})
  +ers2_5: {XE.Regs.get(rs2, 5) == rbp1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 4), rbp1, St.regs.get.set.eq(rs2_r, 5, XE.Regs.get(rs1, 4), {==}), ers1_4)
  +ers2_4: {XE.Regs.get(rs2, 4) == rbp1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 4), XE.Regs.get(rs1, 4), rbp1,
      Equal.trans(Word(64n), XE.Regs.get(rs2, 4), XE.Regs.get(rs2_r, 4), XE.Regs.get(rs1, 4), St.regs.get.set.ne(rs2_r, 5, 4, XE.Regs.get(rs1, 4), {==}, {==}, {==}), St.regs.get.set_rip(rs1, 4, rip2_r)), ers1_4)
  +hsl2: Op.SlotRegsEx(rs, rs2, 3) =
    Op.slot_regs_eq.set_reserved(rs, rs2_r, 5, XE.Regs.get(rs1, 4), {==}, {==},
      Op.slot_regs_eq.set_rip(rs, rs1, rip2_r,
        Op.slot_regs_eq.set_reserved(rs, rs1_r, 4, rbp1, {==}, {==},
          Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs)))))
  +hreg2 = reg_args.of_slot_eq(reg_vs, rs, rs2, 0, hreg_fit, hsl2, hreg)
  # Step 3: Frame.sub(slots)
  +hc_f2: Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)), erip2) :
      Mc.CodeSpan(bs_f, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_f)
  use_frame_sub(e, rs2, xb1, bits, slots, step.frame_sub(e, rs2, xb1, bits, slots, cs1, hc_f2),
    PrologueOk(e, rs, xb, bits, p, ctx, reg_vs, over_vs),
    +kf => +rs3 => hge_f => hle_f => hs3 => erip3_rel => er3_4_rel => er3_5_rel => er3_12_rel => er3_13_rel => er3_14_rel => +er3_15_rel => hsl3 =>
      +erip3: {XE.Regs.rip(rs3) == rip_f_end : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs3), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(lf)), rip_f_end, erip3_rel,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(lf)), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)), erip2))
      +er3_4: {XE.Regs.get(rs3, 4) == Iv.SlotAddr(rbp1, slots) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 4), Word.sub(64n, XE.Regs.get(rs2, 4), Op.SlotOff(slots)), Iv.SlotAddr(rbp1, slots), er3_4_rel,
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, Op.SlotOff(slots)), XE.Regs.get(rs2, 4), rbp1, ers2_4))
      +er3_5: {XE.Regs.get(rs3, 5) == rbp1 : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), rbp1, er3_5_rel, ers2_5)
      +hreg3 = reg_args.of_slot_eq(reg_vs, rs2, rs3, 0, hreg_fit, hsl3, hreg2)
      # Step 4: Prologue.regs
      +hc_r3: Mc.CodeSpan(bs_r_nr, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
        (%er_bs : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3));
         %Equal.sym(Word(64n), XE.Regs.rip(rs3), rip_f_end, erip3) : Mc.CodeSpan(bs_r, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_r)
      use_prol_regs(e, rs3, xb1, bits, rbp1, 0, reg_vs,
        step.prol_regs(reg_vs, e, rs3, xb1, bits, rbp1, 0, er3_5, hal_rbp1, hhi_rbp1, hle_rbp1, hreg_fit, hreg3, cs1, hc_r3),
        PrologueOk(e, rs, xb, bits, p, ctx, reg_vs, over_vs),
        +xb2 => hs4 => +hb2 => hloc_reg2 =>
          +rip4_r = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(List.length(&2, Word(8n), bs_r_nr)))
          +rs4 = XE.Regs.set_rip(rs3, rip4_r)
          +erip4: {XE.Regs.rip(rs4) == Word.add(64n, rip_f_end, XW.U64.from_nat(lr)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4_r, Word.add(64n, rip_f_end, XW.U64.from_nat(lr)), Mc.regs.rip.set_rip(rs3, rip4_r),
              (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip_f_end, erip3) : {Word.add(64n, _, XW.U64.from_nat(List.length(&2, Word(8n), bs_r_nr))) == Word.add(64n, rip_f_end, XW.U64.from_nat(lr)) : Word(64n)};
               Equal.cong(Bs(), Word(64n), z => Word.add(64n, rip_f_end, XW.U64.from_nat(List.length(&2, Word(8n), z))), bs_r_nr, bs_r, Equal.sym(Bs(), bs_r, bs_r_nr, er_bs))))
          +cs2 = Op.below.code_same(xb1, xb2, Mc.Env.m0(e), Iv.SlotAddr(rbp1, 1), cs1, hb2)
          +er2_12: {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12),
              Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs2_r, 12), XE.Regs.get(rs1, 12), St.regs.get.set.ne(rs2_r, 5, 12, XE.Regs.get(rs1, 4), {==}, {==}, {==}), St.regs.get.set_rip(rs1, 12, rip2_r)),
              Equal.trans(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs1_r, 12), XE.Regs.get(rs, 12), St.regs.get.set.ne(rs1_r, 4, 12, rbp1, {==}, {==}, {==}), St.regs.get.set_rip(rs, 12, rip1)))
          +er2_13: {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13),
              Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs2_r, 13), XE.Regs.get(rs1, 13), St.regs.get.set.ne(rs2_r, 5, 13, XE.Regs.get(rs1, 4), {==}, {==}, {==}), St.regs.get.set_rip(rs1, 13, rip2_r)),
              Equal.trans(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs1_r, 13), XE.Regs.get(rs, 13), St.regs.get.set.ne(rs1_r, 4, 13, rbp1, {==}, {==}, {==}), St.regs.get.set_rip(rs, 13, rip1)))
          +er2_14: {XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14),
              Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs2_r, 14), XE.Regs.get(rs1, 14), St.regs.get.set.ne(rs2_r, 5, 14, XE.Regs.get(rs1, 4), {==}, {==}, {==}), St.regs.get.set_rip(rs1, 14, rip2_r)),
              Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs1_r, 14), XE.Regs.get(rs, 14), St.regs.get.set.ne(rs1_r, 4, 14, rbp1, {==}, {==}, {==}), St.regs.get.set_rip(rs, 14, rip1)))
          +er2_15: {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15),
              Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs2_r, 15), XE.Regs.get(rs1, 15), St.regs.get.set.ne(rs2_r, 5, 15, XE.Regs.get(rs1, 4), {==}, {==}, {==}), St.regs.get.set_rip(rs1, 15, rip2_r)),
              Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs1_r, 15), XE.Regs.get(rs, 15), St.regs.get.set.ne(rs1_r, 4, 15, rbp1, {==}, {==}, {==}), St.regs.get.set_rip(rs, 15, rip1)))
          +er4_15: {XE.Regs.get(rs4, 15) == St.Data.va() : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(rs3, 15), St.Data.va(), St.regs.get.set_rip(rs3, 15, rip4_r),
              Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), St.Data.va(), er3_15_rel,
                Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs, 15), St.Data.va(), er2_15, er15)))
          +er4_5: {XE.Regs.get(rs4, 5) == rbp1 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(rs3, 5), rbp1, St.regs.get.set_rip(rs3, 5, rip4_r), er3_5)
          +hlt1_0: {XW.U64.lt_u(Iv.SlotAddr(rbp1, 1), rbp1) == True{} : Bool} =
            (%slot_addr.zero(rbp1) : {XW.U64.lt_u(Iv.SlotAddr(rbp1, 1), _) == True{} : Bool};
             Op.slot_addr.lt_of_gt(rbp1, 0, 1, hhi_rbp1, {==}))
          +hle1_0 = Iv.cmp.lt.le(Word.cmp(64n, Iv.SlotAddr(rbp1, 1), rbp1), hlt1_0)
          +hb12: Op.BelowEq(xb, xb2, rbp1) = Op.below.trans(xb, xb1, xb2, rbp1, hb1, Op.below.widen(xb1, xb2, Iv.SlotAddr(rbp1, 1), rbp1, hle1_0, hb2))
          +hov2 = over_args.below(over_vs, xb, xb2, rbp1, 128, ({==}, ({==}, {==})), hb12, hov)
          +hc_o4: Mc.CodeSpan(bs_o, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs4)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs4), Word.add(64n, rip_f_end, XW.U64.from_nat(lr)), erip4) :
              Mc.CodeSpan(bs_o, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_o)
          # Step 5: Prologue.over
          +ko = ProlOverSteps(p, over_vs)
          use_prol_over_ok(e, rs4, xb2, bits, rbp1, 8, Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(lo)), over_vs, ko,
            step.prol_over(e, rs4, xb2, bits, rbp1, p, over_vs, er4_5, er4_15, hal_rbp1, hhi_rbp1, hle_rbp1, hbss, eolen, hov_loc, hov_fit, hov2, cs2, hc_o4),
            PrologueOk(e, rs, xb, bits, p, ctx, reg_vs, over_vs),
            +rs5 => +xb3 => hs5 => erip5_rel => er5_4_rel => er5_5_rel => er5_12_rel => er5_13_rel => er5_14_rel => er5_15_rel => +hb3 => hloc_ov3 =>
              +ktot = Nat.add(2n, Nat.add(kf, Nat.add(nr, ko)))
              +hs_tot = XSt.steps.trans(1n, Nat.add(1n, Nat.add(kf, Nat.add(nr, ko))), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb1, bits), Mc.StateOf(e, rs5, xb3, bits), hs1,
                XSt.steps.trans(1n, Nat.add(kf, Nat.add(nr, ko)), Mc.StateOf(e, rs1, xb1, bits), Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(e, rs5, xb3, bits), hs2,
                  XSt.steps.trans(kf, Nat.add(nr, ko), Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(e, rs3, xb1, bits), Mc.StateOf(e, rs5, xb3, bits), hs3,
                    XSt.steps.trans(nr, ko, Mc.StateOf(e, rs3, xb1, bits), Mc.StateOf(e, rs4, xb2, bits), Mc.StateOf(e, rs5, xb3, bits), hs4, hs5))))
              +erip5: {XE.Regs.rip(rs5) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs5), Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(lo)),
                  Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), erip5_rel,
                  Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(lo)),
                    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(4n, Nat.add(lf, Nat.add(lr, lo))))),
                    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
                    Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(lo)),
                      Word.add(64n, Word.add(64n, rip_f_end, XW.U64.from_nat(lr)), XW.U64.from_nat(lo)),
                      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(4n, Nat.add(lf, Nat.add(lr, lo))))),
                      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(lo)), XE.Regs.rip(rs4), Word.add(64n, rip_f_end, XW.U64.from_nat(lr)), erip4),
                      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, rip_f_end, XW.U64.from_nat(lr)), XW.U64.from_nat(lo)),
                        Word.add(64n, rip_f_end, XW.U64.from_nat(Nat.add(lr, lo))),
                        Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(4n, Nat.add(lf, Nat.add(lr, lo))))),
                        Mc.add.rip.assoc(rip_f_end, lr, lo),
                        Equal.trans(Word(64n), Word.add(64n, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)), XW.U64.from_nat(lf)), XW.U64.from_nat(Nat.add(lr, lo))),
                          Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)), XW.U64.from_nat(Nat.add(lf, Nat.add(lr, lo)))),
                          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(4n, Nat.add(lf, Nat.add(lr, lo))))),
                          Mc.add.rip.assoc(Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)), lf, Nat.add(lr, lo)),
                          Mc.add.rip.assoc(XE.Regs.rip(rs), 4n, Nat.add(lf, Nat.add(lr, lo)))))),
                    Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), Nat.add(4n, Nat.add(lf, Nat.add(lr, lo))), List.length(&2, Word(8n), bs_all),
                      Equal.sym(Nat, List.length(&2, Word(8n), bs_all), Nat.add(4n, Nat.add(lf, Nat.add(lr, lo))), elen_all))))
              +hlt9_1 = Op.slot_addr.lt_of_gt(rbp1, 1, 9, hhi_rbp1, {==})
              +hle9_1 = Iv.cmp.lt.le(Word.cmp(64n, Iv.SlotAddr(rbp1, 9), Iv.SlotAddr(rbp1, 1)), hlt9_1)
              +hb23: Op.BelowEq(xb1, xb3, Iv.SlotAddr(rbp1, 1)) =
                Op.below.trans(xb1, xb2, xb3, Iv.SlotAddr(rbp1, 1), hb2, Op.below.widen(xb2, xb3, Iv.SlotAddr(rbp1, 9), Iv.SlotAddr(rbp1, 1), hle9_1, hb3))
              +hb_all: Op.BelowEq(xb, xb3, rbp1) =
                Op.below.trans(xb, xb1, xb3, rbp1, hb1, Op.below.widen(xb1, xb3, Iv.SlotAddr(rbp1, 1), rbp1, hle1_0, hb23))
              +esav_rbp: {St.Bytes.load64(xb3, rbp1) == XE.Regs.get(rs, 5) : Word(64n)} =
                Equal.trans(Word(64n), St.Bytes.load64(xb3, rbp1), St.Bytes.load64(xb1, rbp1), XE.Regs.get(rs, 5),
                  Op.below.load64_gt(xb1, xb3, Iv.SlotAddr(rbp1, 1), rbp1, hal_rbp1, hlt1_0, hb23),
                  St.load64.store64.eq(xb, rbp1, XE.Regs.get(rs, 5)))
              +hloc_reg3 = Op.below.locals_rel(xb2, xb3, rbp1, 8, reg_vs, 0, hal_rbp1, hhi_rbp1, {==}, hreg_fit, hloc_reg2, hb3)
              +hloc_all = prol_join_locals(U32.is_lt(8, p), xb3, rbp1, p, reg_vs, over_vs, {==}, eolen, erlen8, hloc_reg3, hloc_ov3)
              (ktot, (rs5, (xb3,
                (nat.ge3_add(kf, Nat.add(nr, ko), hge_f),
                (nat.le_add_r(kf, 2n, Nat.add(nr, ko), hle_f),
                (hs_tot, (erip5,
                (Equal.trans(Word(64n), XE.Regs.get(rs5, 5), XE.Regs.get(rs4, 5), rbp1, er5_5_rel, er4_5),
                (Equal.trans(Word(64n), XE.Regs.get(rs5, 4), XE.Regs.get(rs4, 4), Iv.SlotAddr(rbp1, slots), er5_4_rel,
                   Equal.trans(Word(64n), XE.Regs.get(rs4, 4), XE.Regs.get(rs3, 4), Iv.SlotAddr(rbp1, slots), St.regs.get.set_rip(rs3, 4, rip4_r), er3_4)),
                (Equal.trans(Word(64n), XE.Regs.get(rs5, 12), XE.Regs.get(rs4, 12), XE.Regs.get(rs, 12), er5_12_rel,
                   Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(rs3, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs3, 12, rip4_r),
                     Equal.trans(Word(64n), XE.Regs.get(rs3, 12), XE.Regs.get(rs2, 12), XE.Regs.get(rs, 12), er3_12_rel, er2_12))),
                (Equal.trans(Word(64n), XE.Regs.get(rs5, 13), XE.Regs.get(rs4, 13), XE.Regs.get(rs, 13), er5_13_rel,
                   Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(rs3, 13), XE.Regs.get(rs, 13), St.regs.get.set_rip(rs3, 13, rip4_r),
                     Equal.trans(Word(64n), XE.Regs.get(rs3, 13), XE.Regs.get(rs2, 13), XE.Regs.get(rs, 13), er3_13_rel, er2_13))),
                (Equal.trans(Word(64n), XE.Regs.get(rs5, 14), XE.Regs.get(rs4, 14), XE.Regs.get(rs, 14), er5_14_rel,
                   Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(rs3, 14), XE.Regs.get(rs, 14), St.regs.get.set_rip(rs3, 14, rip4_r),
                     Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), XE.Regs.get(rs, 14), er3_14_rel, er2_14))),
                (Equal.trans(Word(64n), XE.Regs.get(rs5, 15), XE.Regs.get(rs4, 15), XE.Regs.get(rs, 15), er5_15_rel,
                   Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(rs3, 15), XE.Regs.get(rs, 15), St.regs.get.set_rip(rs3, 15, rip4_r),
                     Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), XE.Regs.get(rs, 15), er3_15_rel, er2_15))),
                (hb_all, (esav_rbp, hloc_all))))))))))))))))))

# 3. Copy.args.over, Shift.args, Shift.if, Save.regs, Restore.regs
# ----------------------------------------------------------------

def SpillArgs(+xb: XM.Bytes, +rbp: Word(64n), +s: U32, vs: List<&2, Sx.Wasm.Value>) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{v, rest}:
      K.P2({St.Bytes.load64(xb, Iv.SlotAddr(rbp, s)) == St.Val64(v) : Word(64n)},
           SpillArgs(xb, rbp, U32.inc(s), rest))

def spill_args.over(vs: List<&2, Sx.Wasm.Value>, +x0: XM.Bytes, +x1: XM.Bytes, +rbp: Word(64n), +s: U32,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +ho: OverEq(x0, x1), hs: SpillArgs(x0, rbp, s, vs)) -> SpillArgs(x1, rbp, s, vs):
  match vs hs:
    case Nil{} _: Unit{}
    case Con{+v, +rest} p:
      (h0, hr) = p
      +addr = Iv.SlotAddr(rbp, s)
      +hge = Op.u32.le.to_ge(St.Hi(addr), 28672, Op.u32.le.trans(28672, 28673, St.Hi(addr), {==}, u32.ge_to_le(28673, St.Hi(addr), Op.slot_addr.hi_ge(rbp, s, hhi))))
      +e0 = over.load64_hi_ne(x0, x1, addr, ho, Iv.slot_addr.aligned8(rbp, s, hal), over.stack_ne256(addr, hge))
      (Equal.trans(Word(64n), St.Bytes.load64(x1, addr), St.Bytes.load64(x0, addr), St.Val64(v), e0, h0),
       spill_args.over(rest, x0, x1, rbp, U32.inc(s), hal, hhi, ho, hr))

def w64.lt.trans(+a: Word(64n), +b: Word(64n), +c: Word(64n),
  hab: {XW.U64.lt_u(a, b) == True{} : Bool}, hbc: {XW.U64.lt_u(b, c) == True{} : Bool}) -> {XW.U64.lt_u(a, c) == True{} : Bool}:
  Iv.cmp.trans.lt_le(64n, a, b, c, hab, Op.u64.lt.to_le(b, c, hbc))

def w64.lt_add_step(+off: U32, +k: U32, +hnc: {H.carry(k, 1) == False{} : Bool}) ->
  {XW.U64.lt_u(Word.add(64n, H.W64(0, off), H.W64(0, k)), Word.add(64n, H.W64(0, off), H.W64(0, U32.add(k, 1)))) == True{} : Bool}:
  +s = Word.add(64n, H.W64(0, off), H.W64(0, k))
  +e_inc: {Word.inc(64n, s) == Word.add(64n, H.W64(0, off), H.W64(0, U32.add(k, 1))) : Word(64n)} =
    Equal.trans(Word(64n), Word.inc(64n, s), Word.add(64n, s, XW.U64.one()), Word.add(64n, H.W64(0, off), H.W64(0, U32.add(k, 1))),
      Equal.sym(Word(64n), Word.add(64n, s, XW.U64.one()), Word.inc(64n, s), St.add.one.is_inc(s)),
      XMm.sum3.eq(off, k, 1, hnc))
  %e_inc : {Cmp.is_lt(Word.cmp(64n, s, _)) == True{} : Bool}
  Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Word.cmp(64n, s, Word.inc(64n, s)), LT{},
    XMm.word.lt.inc(64n, s, Iv.full64.false_of_hi_le1(s, XMm.sum2.hi_le1(off, k))))

def u32.lt_add8(off: U32, hnc: {H.carry(off, 8) == False{} : Bool}) -> {U32.is_lt(off, U32.add(off, 8)) == True{} : Bool}:
  match off hnc:
    case U32{+wo} hnc0:
      +o: U32 = U32{wo}
      +s0 = Word.add(64n, H.W64(0, o), H.W64(0, 0))
      +s1 = Word.add(64n, H.W64(0, o), H.W64(0, 1))
      +s2 = Word.add(64n, H.W64(0, o), H.W64(0, 2))
      +s3 = Word.add(64n, H.W64(0, o), H.W64(0, 3))
      +s4 = Word.add(64n, H.W64(0, o), H.W64(0, 4))
      +s5 = Word.add(64n, H.W64(0, o), H.W64(0, 5))
      +s6 = Word.add(64n, H.W64(0, o), H.W64(0, 6))
      +s7 = Word.add(64n, H.W64(0, o), H.W64(0, 7))
      +s8 = Word.add(64n, H.W64(0, o), H.W64(0, 8))
      +hlt08: {XW.U64.lt_u(s0, s8) == True{} : Bool} =
        w64.lt.trans(s0, s1, s8, w64.lt_add_step(o, 0, {==}),
          w64.lt.trans(s1, s2, s8, w64.lt_add_step(o, 1, {==}),
            w64.lt.trans(s2, s3, s8, w64.lt_add_step(o, 2, {==}),
              w64.lt.trans(s3, s4, s8, w64.lt_add_step(o, 3, {==}),
                w64.lt.trans(s4, s5, s8, w64.lt_add_step(o, 4, {==}),
                  w64.lt.trans(s5, s6, s8, w64.lt_add_step(o, 5, {==}),
                    w64.lt.trans(s6, s7, s8, w64.lt_add_step(o, 6, {==}),
                      w64.lt_add_step(o, 7, {==}))))))))
      +e0: {s0 == H.W64(0, o) : Word(64n)} = X.adc.zero(64n, H.W64(0, o))
      +e8: {s8 == H.W64(0, U32.add(o, 8)) : Word(64n)} = Iv.w64.add_k.no_carry(0, o, 8, hnc0)
      +hlt_w64: {Cmp.is_lt(Word.cmp(64n, H.W64(0, o), H.W64(0, U32.add(o, 8)))) == True{} : Bool} =
        (%e0 : {Cmp.is_lt(Word.cmp(64n, _, H.W64(0, U32.add(o, 8)))) == True{} : Bool};
         %e8 : {Cmp.is_lt(Word.cmp(64n, s0, _)) == True{} : Bool}; hlt08)
      +ecmp: {Word.cmp(64n, H.W64(0, o), H.W64(0, U32.add(o, 8))) == Word.cmp(32n, wo, H.bits(U32.add(o, 8))) : Cmp} =
        Equal.trans(Cmp, Word.cmp(64n, H.W64(0, o), H.W64(0, U32.add(o, 8))),
          W.seq(Word.cmp(32n, H.bits(0), H.bits(0)), Word.cmp(32n, wo, H.bits(U32.add(o, 8)))),
          Word.cmp(32n, wo, H.bits(U32.add(o, 8))),
          W.cmp.cat(32n, 32n, wo, H.bits(U32.add(o, 8)), H.bits(0), H.bits(0)), {==})
      (%ecmp : {Cmp.is_lt(_) == True{} : Bool}; hlt_w64)

def spill_args.below_ge(vs: List<&2, Sx.Wasm.Value>, +x0: XM.Bytes, +x1: XM.Bytes, +b: Word(64n), +rbp: Word(64n), +s: U32, +lim: U32,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hblt: {XW.U64.le_u(b, Iv.SlotAddr(rbp, lim)) == True{} : Bool},
  hfit: Op.LocalsFit(s, vs, lim), +hb: Op.BelowEq(x0, x1, b), hs: SpillArgs(x0, rbp, s, vs)) ->
  SpillArgs(x1, rbp, s, vs):
  match vs hfit hs:
    case Nil{} _ _: Unit{}
    case Con{+v, +rest} pf p:
      (hs_lt, pf_r) = pf
      (h0, hr) = p
      +addr = Iv.SlotAddr(rbp, s)
      +hgt_lim = Op.slot_addr.lt_of_gt(rbp, s, lim, hhi, hs_lt)
      +hb_lt_addr: {XW.U64.lt_u(b, addr) == True{} : Bool} =
        XMm.cmp.trans.le_lt(64n, b, Iv.SlotAddr(rbp, lim), addr, hblt, hgt_lim)
      +e0 = Op.below.load64_gt(x0, x1, b, addr, Iv.slot_addr.aligned8(rbp, s, hal), hb_lt_addr, hb)
      (Equal.trans(Word(64n), St.Bytes.load64(x1, addr), St.Bytes.load64(x0, addr), St.Val64(v), e0, h0),
       spill_args.below_ge(rest, x0, x1, b, rbp, U32.inc(s), lim, hal, hhi, hblt, pf_r, hb, hr))

def CopyOverLoopBs() -> Bs():
  [Sd.Byte.from_u32(72), Sd.Byte.from_u32(139), Sd.Byte.from_u32(25),
   Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(26),
   Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
   Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
   Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
   Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)]

# 12 registers preserved by CopyOverLoop: 0, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15
def Regs12CopyEq(+rs2: XE.Regs, +rs: XE.Regs) -> Data:
  K.P2({XE.Regs.get(rs2, 0) == XE.Regs.get(rs, 0) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 6) == XE.Regs.get(rs, 6) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 7) == XE.Regs.get(rs, 7) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 8) == XE.Regs.get(rs, 8) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 9) == XE.Regs.get(rs, 9) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 10) == XE.Regs.get(rs, 10) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)},
       {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)})))))))))))

def regs12.trans(+r2: XE.Regs, +r1: XE.Regs, +r0: XE.Regs, h21: Regs12CopyEq(r2, r1), h10: Regs12CopyEq(r1, r0)) -> Regs12CopyEq(r2, r0):
  (a0, (a4, (a5, (a6, (a7, (a8, (a9, (a10, (a12, (a13, (a14, a15))))))))))) = h21
  (b0, (b4, (b5, (b6, (b7, (b8, (b9, (b10, (b12, (b13, (b14, b15))))))))))) = h10
  (Equal.trans(Word(64n), XE.Regs.get(r2, 0), XE.Regs.get(r1, 0), XE.Regs.get(r0, 0), a0, b0),
  (Equal.trans(Word(64n), XE.Regs.get(r2, 4), XE.Regs.get(r1, 4), XE.Regs.get(r0, 4), a4, b4),
  (Equal.trans(Word(64n), XE.Regs.get(r2, 5), XE.Regs.get(r1, 5), XE.Regs.get(r0, 5), a5, b5),
  (Equal.trans(Word(64n), XE.Regs.get(r2, 6), XE.Regs.get(r1, 6), XE.Regs.get(r0, 6), a6, b6),
  (Equal.trans(Word(64n), XE.Regs.get(r2, 7), XE.Regs.get(r1, 7), XE.Regs.get(r0, 7), a7, b7),
  (Equal.trans(Word(64n), XE.Regs.get(r2, 8), XE.Regs.get(r1, 8), XE.Regs.get(r0, 8), a8, b8),
  (Equal.trans(Word(64n), XE.Regs.get(r2, 9), XE.Regs.get(r1, 9), XE.Regs.get(r0, 9), a9, b9),
  (Equal.trans(Word(64n), XE.Regs.get(r2, 10), XE.Regs.get(r1, 10), XE.Regs.get(r0, 10), a10, b10),
  (Equal.trans(Word(64n), XE.Regs.get(r2, 12), XE.Regs.get(r1, 12), XE.Regs.get(r0, 12), a12, b12),
  (Equal.trans(Word(64n), XE.Regs.get(r2, 13), XE.Regs.get(r1, 13), XE.Regs.get(r0, 13), a13, b13),
  (Equal.trans(Word(64n), XE.Regs.get(r2, 14), XE.Regs.get(r1, 14), XE.Regs.get(r0, 14), a14, b14),
   Equal.trans(Word(64n), XE.Regs.get(r2, 15), XE.Regs.get(r1, 15), XE.Regs.get(r0, 15), a15, b15))))))))))))

def copy_over_iter.keep(+rs: XE.Regs, +rs1_r: XE.Regs, +rs1: XE.Regs, +rs2: XE.Regs, +rs3: XE.Regs, +rs4: XE.Regs, +rs5: XE.Regs, +rs6: XE.Regs,
  +rip1_r: Word(64n), +rip2_r: Word(64n), +rip3_r: Word(64n), +rip4_r: Word(64n), +rip5_r: Word(64n), +rip6: Word(64n),
  +fl3: XW.Flags, +fl4: XW.Flags, +fl5: XW.Flags, +val: Word(64n), +v1: Word(64n), +v2: Word(64n), +v11: Word(64n),
  +ers1_r: {rs1_r == XE.Regs.set_rip(rs, rip1_r) : XE.Regs},
  +ers1: {rs1 == XE.Regs.set(rs1_r, 3, val) : XE.Regs},
  +ers2: {rs2 == XE.Regs.set_rip(rs1, rip2_r) : XE.Regs},
  +ers3: {rs3 == XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3_r), fl3), 1, v1) : XE.Regs},
  +ers4: {rs4 == XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs3, rip4_r), fl4), 2, v2) : XE.Regs},
  +ers5: {rs5 == XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs4, rip5_r), fl5), 11, v11) : XE.Regs},
  +ers6: {rs6 == XE.Regs.set_rip(rs5, rip6) : XE.Regs},
  +r: U32, +hr16: {U32.is_lt(r, 16) == True{} : Bool},
  hn1: {U32.is_eq(1, r) == False{} : Bool}, hn2: {U32.is_eq(2, r) == False{} : Bool},
  hn3: {U32.is_eq(3, r) == False{} : Bool}, hn11: {U32.is_eq(11, r) == False{} : Bool}) ->
  {XE.Regs.get(rs6, r) == XE.Regs.get(rs, r) : Word(64n)}:
  Equal.trans(Word(64n), XE.Regs.get(rs6, r), XE.Regs.get(rs5, r), XE.Regs.get(rs, r),
    (%Equal.sym(XE.Regs, rs6, XE.Regs.set_rip(rs5, rip6), ers6) : {XE.Regs.get(_, r) == XE.Regs.get(rs5, r) : Word(64n)};
     St.regs.get.set_rip(rs5, r, rip6)),
    Equal.trans(Word(64n), XE.Regs.get(rs5, r), XE.Regs.get(rs4, r), XE.Regs.get(rs, r),
      (%Equal.sym(XE.Regs, rs5, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs4, rip5_r), fl5), 11, v11), ers5) : {XE.Regs.get(_, r) == XE.Regs.get(rs4, r) : Word(64n)};
       Ct.get_other.set_rip_fl_set(rs4, rip5_r, fl5, 11, v11, r, {==}, hr16, hn11)),
      Equal.trans(Word(64n), XE.Regs.get(rs4, r), XE.Regs.get(rs3, r), XE.Regs.get(rs, r),
        (%Equal.sym(XE.Regs, rs4, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs3, rip4_r), fl4), 2, v2), ers4) : {XE.Regs.get(_, r) == XE.Regs.get(rs3, r) : Word(64n)};
         Ct.get_other.set_rip_fl_set(rs3, rip4_r, fl4, 2, v2, r, {==}, hr16, hn2)),
        Equal.trans(Word(64n), XE.Regs.get(rs3, r), XE.Regs.get(rs2, r), XE.Regs.get(rs, r),
          (%Equal.sym(XE.Regs, rs3, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3_r), fl3), 1, v1), ers3) : {XE.Regs.get(_, r) == XE.Regs.get(rs2, r) : Word(64n)};
           Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl3, 1, v1, r, {==}, hr16, hn1)),
          Equal.trans(Word(64n), XE.Regs.get(rs2, r), XE.Regs.get(rs1, r), XE.Regs.get(rs, r),
            (%Equal.sym(XE.Regs, rs2, XE.Regs.set_rip(rs1, rip2_r), ers2) : {XE.Regs.get(_, r) == XE.Regs.get(rs1, r) : Word(64n)};
             St.regs.get.set_rip(rs1, r, rip2_r)),
            Equal.trans(Word(64n), XE.Regs.get(rs1, r), XE.Regs.get(rs1_r, r), XE.Regs.get(rs, r),
              (%Equal.sym(XE.Regs, rs1, XE.Regs.set(rs1_r, 3, val), ers1) : {XE.Regs.get(_, r) == XE.Regs.get(rs1_r, r) : Word(64n)};
               St.regs.get.set.ne(rs1_r, 3, r, val, {==}, hr16, hn3)),
              (%Equal.sym(XE.Regs, rs1_r, XE.Regs.set_rip(rs, rip1_r), ers1_r) : {XE.Regs.get(_, r) == XE.Regs.get(rs, r) : Word(64n)};
               St.regs.get.set_rip(rs, r, rip1_r))))))))

def CopyOverLoopOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rip_end: Word(64n), +off: U32, +vs: List<&2, Sx.Wasm.Value>, +k: Nat) -> Data:
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == rip_end : Word(64n)},
    K.P2(Regs12CopyEq(rs2, rs),
    K.P2(OverEq(xb, xb2),
         OverArgs(xb2, off, vs)))))>>

def use_copy_over_loop(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rip_end: Word(64n), +off: U32, +vs: List<&2, Sx.Wasm.Value>, +k: Nat,
  p: CopyOverLoopOk(e, rs, xb, bits, rip_end, off, vs, k), A: Type,
  f: @+rs2: XE.Regs -> @+xb2: XM.Bytes ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)) ->
    {XE.Regs.rip(rs2) == rip_end : Word(64n)} ->
    Regs12CopyEq(rs2, rs) -> OverEq(xb, xb2) -> OverArgs(xb2, off, vs) -> A) -> A:
  (+rs2, (+xb2, (hs, (erip, (er12, (ho, hov)))))) = p
  f(rs2, xb2, hs, erip, er12, ho, hov)

# One iteration of Copy.args.over loop (6 steps, 20 bytes)
def step.copy_over_iter(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rip0: Word(64n), +rbp: Word(64n), +s: U32, +off: U32, +v: Sx.Wasm.Value, +q: Nat, +take: Bool,
  +erip: {XE.Regs.rip(rs) == rip0 : Word(64n)},
  +er1: {XE.Regs.get(rs, 1) == Iv.SlotAddr(rbp, s) : Word(64n)},
  +er2: {XE.Regs.get(rs, 2) == H.W64(256, off) : Word(64n)},
  +er11: {XE.Regs.get(rs, 11) == XW.U64.from_nat(1n+q) : Word(64n)},
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, +hle: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool},
  +hs_nc: {U32.is_lt(s, 4294967295) == True{} : Bool},
  +hnc_off: {H.carry(off, 8) == False{} : Bool},
  +hge_off: {U32.is_ge(off, 128) == True{} : Bool},
  +hle1m: {U32.is_le(U32.add(off, 8), 1048576) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hof_al: St.Aligned8(H.W64(256, off)),
  +hv: {St.Bytes.load64(xb, Iv.SlotAddr(rbp, s)) == St.Val64(v) : Word(64n)},
  +etake: {XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n), XW.U64.from_nat(q))) == take : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(CopyOverLoopBs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0)) ->
  Sigma<&2, &2, XE.Regs, rs6 =>
    K.P2(XSt.Steps(6n, Mc.StateOf(e, rs, xb, bits),
           Mc.StateOf(e, rs6, St.Bytes.store64(xb, H.W64(256, off), St.Val64(v)), bits)),
    K.P2({XE.Regs.rip(rs6) == Bool.pick(Word(64n), take, rip0, Word.add(64n, rip0, XW.U64.from_nat(20n))) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 1) == Iv.SlotAddr(rbp, U32.inc(s)) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 2) == H.W64(256, U32.add(off, 8)) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 11) == XW.U64.from_nat(q) : Word(64n)},
         Regs12CopyEq(rs6, rs))))))>:
  +s1 = Mc.code_span.split_k([Sd.Byte.from_u32(72), Sd.Byte.from_u32(139), Sd.Byte.from_u32(25)],
    [Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(26),
     Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +hc1_0 = K.p2.fst(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(139), Sd.Byte.from_u32(25)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(26),
     Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(3n))), s1)
  +hc_r1 = K.p2.snd(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(139), Sd.Byte.from_u32(25)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
    Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(26),
     Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(3n))), s1)
  +s2 = Mc.code_span.split_k([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(26)],
    [Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(3n)), hc_r1)
  +hc2_0 = K.p2.fst(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(26)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(3n))),
    Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(3n)), XW.U64.from_nat(3n))), s2)
  +hc_r2 = K.p2.snd(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(26)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(3n))),
    Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(3n)), XW.U64.from_nat(3n))), s2)
  +hc_r2b: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(6n))) =
    (%Mc.add.rip.assoc(rip0, 3n, 3n) : Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_r2)
  +s3 = Mc.code_span.split_k([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8)],
    [Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(6n)), hc_r2b)
  +hc3_0 = K.p2.fst(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(6n))),
    Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(6n)), XW.U64.from_nat(4n))), s3)
  +hc_r3 = K.p2.snd(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(6n))),
    Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(6n)), XW.U64.from_nat(4n))), s3)
  +hc_r3b: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(10n))) =
    (%Mc.add.rip.assoc(rip0, 6n, 4n) : Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8),
     Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_r3)
  +s4 = Mc.code_span.split_k([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8)],
    [Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(10n)), hc_r3b)
  +hc4_0 = K.p2.fst(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(10n))),
    Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(10n)), XW.U64.from_nat(4n))), s4)
  +hc_r4 = K.p2.snd(Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(10n))),
    Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(10n)), XW.U64.from_nat(4n))), s4)
  +hc_r4b: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(14n))) =
    (%Mc.add.rip.assoc(rip0, 10n, 4n) : Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1),
     Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc_r4)
  +s5 = Mc.code_span.split_k([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1)],
    [Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(14n)), hc_r4b)
  +hc5_0 = K.p2.fst(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(14n))),
    Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(14n)), XW.U64.from_nat(4n))), s5)
  +hc6_raw = K.p2.snd(Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(14n))),
    Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(14n)), XW.U64.from_nat(4n))), s5)
  +hc6_0: Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(18n))) =
    (%Mc.add.rip.assoc(rip0, 14n, 4n) : Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc6_raw)
  # Step 1: mov rbx, [rcx]
  +addr_s = Iv.SlotAddr(rbp, s)
  +hsr = Op.slot_addr.stack_range(rbp, s, hhi, hle)
  +hcan1: {XM.Vmas.can(Mc.Env.vmas(e), XE.Regs.get(rs, 1), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs, 1), addr_s, er1) : {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
     Op.vmas.can.stack(e, addr_s, 8, True{}, False{}, hsr, {==}))
  +hc1: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(139), Sd.Byte.from_u32(25)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs), rip0, erip) : Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(139), Sd.Byte.from_u32(25)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc1_0)
  +hs1 = step.mov_rbx_ind(e, rs, xb, bits, Sd.Byte.from_u32(72), Sd.Byte.from_u32(139), Sd.Byte.from_u32(25), 1, {==}, +tail => {==}, hcan1, cs, hc1)
  +rip1_r = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))
  +rs1_r = XE.Regs.set_rip(rs, rip1_r)
  +val = St.Bytes.load64(xb, XE.Regs.get(rs, 1))
  +rs1 = XE.Regs.set(rs1_r, 3, val)
  +eval: {val == St.Val64(v) : Word(64n)} =
    Equal.trans(Word(64n), val, St.Bytes.load64(xb, addr_s), St.Val64(v),
      Equal.cong(Word(64n), Word(64n), z => St.Bytes.load64(xb, z), XE.Regs.get(rs, 1), addr_s, er1), hv)
  +erip1: {XE.Regs.rip(rs1) == Word.add(64n, rip0, XW.U64.from_nat(3n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), rip1_r, Word.add(64n, rip0, XW.U64.from_nat(3n)),
      Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1_r, St.regs.rip.set(rs1_r, 3, val, {==}), Mc.regs.rip.set_rip(rs, rip1_r)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs), rip0, erip))
  +er1_2: {XE.Regs.get(rs1, 2) == H.W64(256, off) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 2), XE.Regs.get(rs, 2), H.W64(256, off),
      Equal.trans(Word(64n), XE.Regs.get(rs1, 2), XE.Regs.get(rs1_r, 2), XE.Regs.get(rs, 2), St.regs.get.set.ne(rs1_r, 3, 2, val, {==}, {==}, {==}), St.regs.get.set_rip(rs, 2, rip1_r)), er2)
  +er1_3: {XE.Regs.get(rs1, 3) == St.Val64(v) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 3), val, St.Val64(v), St.regs.get.set.eq(rs1_r, 3, val, {==}), eval)
  # Step 2: mov [rdx], rbx
  +hle_off = Op.u32.le.trans(U32.add(off, 8), 1048576, Mc.Env.bss(e), hle1m, hbss)
  +hcan2: {XM.Vmas.can(Mc.Env.vmas(e), XE.Regs.get(rs1, 2), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, 2), H.W64(256, off), er1_2) : {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
     vmas.can.data_at(e, off, 8, False{}, True{}, hnc_off, hle_off))
  +hc2: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(26)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), Word.add(64n, rip0, XW.U64.from_nat(3n)), erip1) :
      Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(26)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_0)
  +hs2_raw = step.mov_ind_rbx(e, rs1, xb, bits, Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(26), 2, {==}, +tail => {==}, hcan2, cs, hc2)
  +rip2_r = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))
  +rs2 = XE.Regs.set_rip(rs1, rip2_r)
  +xb1 = St.Bytes.store64(xb, H.W64(256, off), St.Val64(v))
  +exb1: {St.Bytes.store64(xb, XE.Regs.get(rs1, 2), XE.Regs.get(rs1, 3)) == xb1 : XM.Bytes} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, 2), H.W64(256, off), er1_2) : {St.Bytes.store64(xb, _, XE.Regs.get(rs1, 3)) == xb1 : XM.Bytes};
     Equal.cong(Word(64n), XM.Bytes, z => St.Bytes.store64(xb, H.W64(256, off), z), XE.Regs.get(rs1, 3), St.Val64(v), er1_3))
  +hs2: XSt.Steps(1n, Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb1, bits)) =
    (%exb1 : XSt.Steps(1n, Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, _, bits)); hs2_raw)
  +hlt1m: {U32.is_lt(off, 1048576) == True{} : Bool} =
    u32.lt_le(off, U32.add(off, 8), 1048576, u32.lt_add8(off, hnc_off), hle1m)
  +ho1: OverEq(xb, xb1) = over.store(xb, xb, off, St.Val64(v), over.refl(xb), hof_al, hge_off, hlt1m)
  +cs1 = over.code_same(xb, xb1, Mc.Env.m0(e), ho1, cs)
  +erip2: {XE.Regs.rip(rs2) == Word.add(64n, rip0, XW.U64.from_nat(6n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2_r, Word.add(64n, rip0, XW.U64.from_nat(6n)),
      Mc.regs.rip.set_rip(rs1, rip2_r),
      Equal.trans(Word(64n), rip2_r, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(3n)), XW.U64.from_nat(3n)), Word.add(64n, rip0, XW.U64.from_nat(6n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs1), Word.add(64n, rip0, XW.U64.from_nat(3n)), erip1),
        Mc.add.rip.assoc(rip0, 3n, 3n)))
  # Step 3: sub rcx, 8
  +hc3: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip0, XW.U64.from_nat(6n)), erip2) :
      Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_0)
  +hs3 = step.sub_reg_imm8(e, rs2, xb1, bits, Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8), 1, XW.U64.from_nat(8n), +tail => {==}, cs1, hc3)
  +rip3_r = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(4n))
  +fl3 = XW.Flags.sub(64n, XE.Regs.get(rs2, 1), XW.U64.from_nat(8n), Word.sub(64n, XE.Regs.get(rs2, 1), XW.U64.from_nat(8n)))
  +rs3_f = XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3_r), fl3)
  +v1 = Word.sub(64n, XE.Regs.get(rs2, 1), XW.U64.from_nat(8n))
  +rs3 = XE.Regs.set(rs3_f, 1, v1)
  +erip3: {XE.Regs.rip(rs3) == Word.add(64n, rip0, XW.U64.from_nat(10n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3_r, Word.add(64n, rip0, XW.U64.from_nat(10n)),
      Ct.rip.set_rip_fl_set(rs2, rip3_r, fl3, 1, v1, {==}),
      Equal.trans(Word(64n), rip3_r, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(6n)), XW.U64.from_nat(4n)), Word.add(64n, rip0, XW.U64.from_nat(10n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs2), Word.add(64n, rip0, XW.U64.from_nat(6n)), erip2),
        Mc.add.rip.assoc(rip0, 6n, 4n)))
  # Step 4: add rdx, 8
  +hc4: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs3), Word.add(64n, rip0, XW.U64.from_nat(10n)), erip3) :
      Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4_0)
  +hs4 = step.add_reg_imm8(e, rs3, xb1, bits, Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8), 2, XW.U64.from_nat(8n), +tail => {==}, cs1, hc4)
  +rip4_r = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(4n))
  +fl4 = XW.Flags.add(64n, XE.Regs.get(rs3, 2), XW.U64.from_nat(8n), Word.add(64n, XE.Regs.get(rs3, 2), XW.U64.from_nat(8n)))
  +rs4_f = XE.Regs.set_flags(XE.Regs.set_rip(rs3, rip4_r), fl4)
  +v2 = Word.add(64n, XE.Regs.get(rs3, 2), XW.U64.from_nat(8n))
  +rs4 = XE.Regs.set(rs4_f, 2, v2)
  +erip4: {XE.Regs.rip(rs4) == Word.add(64n, rip0, XW.U64.from_nat(14n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4_r, Word.add(64n, rip0, XW.U64.from_nat(14n)),
      Ct.rip.set_rip_fl_set(rs3, rip4_r, fl4, 2, v2, {==}),
      Equal.trans(Word(64n), rip4_r, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(10n)), XW.U64.from_nat(4n)), Word.add(64n, rip0, XW.U64.from_nat(14n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs3), Word.add(64n, rip0, XW.U64.from_nat(10n)), erip3),
        Mc.add.rip.assoc(rip0, 10n, 4n)))
  # Step 5: sub r11, 1
  +hc5: Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs4)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs4), Word.add(64n, rip0, XW.U64.from_nat(14n)), erip4) :
      Mc.CodeSpan([Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc5_0)
  +hs5 = step.sub_reg_imm8(e, rs4, xb1, bits, Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1), 11, XW.U64.from_nat(1n), +tail => {==}, cs1, hc5)
  +rip5_r = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(4n))
  +fl5 = XW.Flags.sub(64n, XE.Regs.get(rs4, 11), XW.U64.from_nat(1n), Word.sub(64n, XE.Regs.get(rs4, 11), XW.U64.from_nat(1n)))
  +rs5_f = XE.Regs.set_flags(XE.Regs.set_rip(rs4, rip5_r), fl5)
  +v11 = Word.sub(64n, XE.Regs.get(rs4, 11), XW.U64.from_nat(1n))
  +rs5 = XE.Regs.set(rs5_f, 11, v11)
  +erip5: {XE.Regs.rip(rs5) == Word.add(64n, rip0, XW.U64.from_nat(18n)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5_r, Word.add(64n, rip0, XW.U64.from_nat(18n)),
      Ct.rip.set_rip_fl_set(rs4, rip5_r, fl5, 11, v11, {==}),
      Equal.trans(Word(64n), rip5_r, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(14n)), XW.U64.from_nat(4n)), Word.add(64n, rip0, XW.U64.from_nat(18n)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs4), Word.add(64n, rip0, XW.U64.from_nat(14n)), erip4),
        Mc.add.rip.assoc(rip0, 14n, 4n)))
  +er4_11: {XE.Regs.get(rs4, 11) == XW.U64.from_nat(1n+q) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 11), XE.Regs.get(rs3, 11), XW.U64.from_nat(1n+q),
      Ct.get_other.set_rip_fl_set(rs3, rip4_r, fl4, 2, v2, 11, {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs3, 11), XE.Regs.get(rs2, 11), XW.U64.from_nat(1n+q),
        Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl3, 1, v1, 11, {==}, {==}, {==}),
        Equal.trans(Word(64n), XE.Regs.get(rs2, 11), XE.Regs.get(rs1, 11), XW.U64.from_nat(1n+q),
          St.regs.get.set_rip(rs1, 11, rip2_r),
          Equal.trans(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), XW.U64.from_nat(1n+q),
            Equal.trans(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs1_r, 11), XE.Regs.get(rs, 11),
              St.regs.get.set.ne(rs1_r, 3, 11, val, {==}, {==}, {==}), St.regs.get.set_rip(rs, 11, rip1_r)), er11))))
  +ev11: {v11 == XW.U64.from_nat(q) : Word(64n)} =
    Equal.trans(Word(64n), v11, Word.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n)), XW.U64.from_nat(q),
      Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(1n)), XE.Regs.get(rs4, 11), XW.U64.from_nat(1n+q), er4_11), u64.sub1(q))
  +efl5: {XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs5)) == take : Bool} =
    Equal.trans(Bool, XW.Cond.holds(XW.Cond.ne{}, XE.Regs.flags(rs5)), XW.Cond.holds(XW.Cond.ne{}, fl5), take,
      Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.ne{}, z), XE.Regs.flags(rs5), fl5,
        Equal.trans(XW.Flags, XE.Regs.flags(rs5), XE.Regs.flags(rs5_f), fl5,
          St.regs.flags.set(rs5_f, 11, v11, {==}), Op.regs.flags.set_flags(XE.Regs.set_rip(rs4, rip5_r), fl5))),
      Equal.trans(Bool, XW.Cond.holds(XW.Cond.ne{}, fl5),
        XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n), XW.U64.from_nat(q))), take,
        (%Equal.sym(Word(64n), XE.Regs.get(rs4, 11), XW.U64.from_nat(1n+q), er4_11) :
          {XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, _, XW.U64.from_nat(1n), Word.sub(64n, _, XW.U64.from_nat(1n)))) ==
           XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n), XW.U64.from_nat(q))) : Bool};
         Equal.cong(Word(64n), Bool, z => XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n), z)),
           Word.sub(64n, XW.U64.from_nat(1n+q), XW.U64.from_nat(1n)), XW.U64.from_nat(q), u64.sub1(q))), etake))
  # Step 6: jne -20
  +hc6: Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs5)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs5), Word.add(64n, rip0, XW.U64.from_nat(18n)), erip5) :
      Mc.CodeSpan([Sd.Byte.from_u32(117), Sd.Byte.from_u32(236)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc6_0)
  +hs6 = step.jne_m20.if(take, e, rs5, xb1, bits, rip0, erip5, efl5, cs1, hc6)
  +rip6 = Bool.pick(Word(64n), take, rip0, Word.add(64n, rip0, XW.U64.from_nat(20n)))
  +rs6 = XE.Regs.set_rip(rs5, rip6)
  +hs_all = XSt.steps.trans(1n, 5n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs6, xb1, bits), hs1,
    XSt.steps.trans(1n, 4n, Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(e, rs6, xb1, bits), hs2,
      XSt.steps.trans(1n, 3n, Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(e, rs3, xb1, bits), Mc.StateOf(e, rs6, xb1, bits), hs3,
        XSt.steps.trans(1n, 2n, Mc.StateOf(e, rs3, xb1, bits), Mc.StateOf(e, rs4, xb1, bits), Mc.StateOf(e, rs6, xb1, bits), hs4,
          XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs4, xb1, bits), Mc.StateOf(e, rs5, xb1, bits), Mc.StateOf(e, rs6, xb1, bits), hs5, hs6)))))
  # Final register equalities
  +er2_1: {XE.Regs.get(rs2, 1) == addr_s : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs2, 1), XE.Regs.get(rs1, 1), addr_s, St.regs.get.set_rip(rs1, 1, rip2_r),
      Equal.trans(Word(64n), XE.Regs.get(rs1, 1), XE.Regs.get(rs, 1), addr_s,
        Equal.trans(Word(64n), XE.Regs.get(rs1, 1), XE.Regs.get(rs1_r, 1), XE.Regs.get(rs, 1),
          St.regs.get.set.ne(rs1_r, 3, 1, val, {==}, {==}, {==}), St.regs.get.set_rip(rs, 1, rip1_r)), er1))
  +er3_1: {XE.Regs.get(rs3, 1) == Iv.SlotAddr(rbp, U32.inc(s)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3, 1), v1, Iv.SlotAddr(rbp, U32.inc(s)), St.regs.get.set.eq(rs3_f, 1, v1, {==}),
      Equal.trans(Word(64n), v1, Word.sub(64n, addr_s, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp, U32.inc(s)),
        Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs2, 1), addr_s, er2_1),
        Op.slot_addr.sub8(rbp, s, hhi, hs_nc)))
  +er6_1: {XE.Regs.get(rs6, 1) == Iv.SlotAddr(rbp, U32.inc(s)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs6, 1), XE.Regs.get(rs5, 1), Iv.SlotAddr(rbp, U32.inc(s)), St.regs.get.set_rip(rs5, 1, rip6),
      Equal.trans(Word(64n), XE.Regs.get(rs5, 1), XE.Regs.get(rs4, 1), Iv.SlotAddr(rbp, U32.inc(s)),
        Ct.get_other.set_rip_fl_set(rs4, rip5_r, fl5, 11, v11, 1, {==}, {==}, {==}),
        Equal.trans(Word(64n), XE.Regs.get(rs4, 1), XE.Regs.get(rs3, 1), Iv.SlotAddr(rbp, U32.inc(s)),
          Ct.get_other.set_rip_fl_set(rs3, rip4_r, fl4, 2, v2, 1, {==}, {==}, {==}), er3_1)))
  +er3_2: {XE.Regs.get(rs3, 2) == H.W64(256, off) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3, 2), XE.Regs.get(rs2, 2), H.W64(256, off),
      Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl3, 1, v1, 2, {==}, {==}, {==}),
      Equal.trans(Word(64n), XE.Regs.get(rs2, 2), XE.Regs.get(rs1, 2), H.W64(256, off), St.regs.get.set_rip(rs1, 2, rip2_r), er1_2))
  +er4_2: {XE.Regs.get(rs4, 2) == H.W64(256, U32.add(off, 8)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs4, 2), v2, H.W64(256, U32.add(off, 8)), St.regs.get.set.eq(rs4_f, 2, v2, {==}),
      Equal.trans(Word(64n), v2, Word.add(64n, H.W64(256, off), XW.U64.from_nat(8n)), H.W64(256, U32.add(off, 8)),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs3, 2), H.W64(256, off), er3_2),
        Iv.w64.add_k.no_carry(256, off, 8, hnc_off)))
  +er6_2: {XE.Regs.get(rs6, 2) == H.W64(256, U32.add(off, 8)) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs6, 2), XE.Regs.get(rs5, 2), H.W64(256, U32.add(off, 8)), St.regs.get.set_rip(rs5, 2, rip6),
      Equal.trans(Word(64n), XE.Regs.get(rs5, 2), XE.Regs.get(rs4, 2), H.W64(256, U32.add(off, 8)),
        Ct.get_other.set_rip_fl_set(rs4, rip5_r, fl5, 11, v11, 2, {==}, {==}, {==}), er4_2))
  +er6_11: {XE.Regs.get(rs6, 11) == XW.U64.from_nat(q) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs6, 11), XE.Regs.get(rs5, 11), XW.U64.from_nat(q), St.regs.get.set_rip(rs5, 11, rip6),
      Equal.trans(Word(64n), XE.Regs.get(rs5, 11), v11, XW.U64.from_nat(q), St.regs.get.set.eq(rs5_f, 11, v11, {==}), ev11))
  (rs6, (hs_all, (Mc.regs.rip.set_rip(rs5, rip6), (er6_1, (er6_2, (er6_11,
    (copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 0, {==}, {==}, {==}, {==}, {==}),
    (copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 4, {==}, {==}, {==}, {==}, {==}),
    (copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 5, {==}, {==}, {==}, {==}, {==}),
    (copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 6, {==}, {==}, {==}, {==}, {==}),
    (copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 7, {==}, {==}, {==}, {==}, {==}),
    (copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 8, {==}, {==}, {==}, {==}, {==}),
    (copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 9, {==}, {==}, {==}, {==}, {==}),
    (copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 10, {==}, {==}, {==}, {==}, {==}),
    (copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 12, {==}, {==}, {==}, {==}, {==}),
    (copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 13, {==}, {==}, {==}, {==}, {==}),
    (copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 14, {==}, {==}, {==}, {==}, {==}),
     copy_over_iter.keep(rs, rs1_r, rs1, rs2, rs3, rs4, rs5, rs6, rip1_r, rip2_r, rip3_r, rip4_r, rip5_r, rip6, fl3, fl4, fl5, val, v1, v2, v11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, 15, {==}, {==}, {==}, {==}, {==}))))))))))))))))))

def use_copy_over_iter(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rip0: Word(64n), +rbp: Word(64n), +s: U32, +off: U32, +v: Sx.Wasm.Value, +q: Nat, +take: Bool,
  p: Sigma<&2, &2, XE.Regs, rs6 =>
    K.P2(XSt.Steps(6n, Mc.StateOf(e, rs, xb, bits),
           Mc.StateOf(e, rs6, St.Bytes.store64(xb, H.W64(256, off), St.Val64(v)), bits)),
    K.P2({XE.Regs.rip(rs6) == Bool.pick(Word(64n), take, rip0, Word.add(64n, rip0, XW.U64.from_nat(20n))) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 1) == Iv.SlotAddr(rbp, U32.inc(s)) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 2) == H.W64(256, U32.add(off, 8)) : Word(64n)},
    K.P2({XE.Regs.get(rs6, 11) == XW.U64.from_nat(q) : Word(64n)},
         Regs12CopyEq(rs6, rs))))))>,
  A: Type,
  f: @+rs6: XE.Regs ->
    XSt.Steps(6n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs6, St.Bytes.store64(xb, H.W64(256, off), St.Val64(v)), bits)) ->
    {XE.Regs.rip(rs6) == Bool.pick(Word(64n), take, rip0, Word.add(64n, rip0, XW.U64.from_nat(20n))) : Word(64n)} ->
    {XE.Regs.get(rs6, 1) == Iv.SlotAddr(rbp, U32.inc(s)) : Word(64n)} ->
    {XE.Regs.get(rs6, 2) == H.W64(256, U32.add(off, 8)) : Word(64n)} ->
    {XE.Regs.get(rs6, 11) == XW.U64.from_nat(q) : Word(64n)} ->
    Regs12CopyEq(rs6, rs) -> A) -> A:
  (+rs6, (hs6, (erip6, (er1, (er2, (er11, er12)))))) = p
  f(rs6, hs6, erip6, er1, er2, er11, er12)

# Helper: OverEq restricted to offsets >= min_off preserves loads at off0 < min_off!
type OverFromTrace<-x0: XM.Bytes, -min_off: U32> is Data:
  OverFromTrace.refl{}
  OverFromTrace.store{off: U32, w: Word(64n),
    hal: St.Aligned8(H.W64(256, off)),
    hge: {U32.is_ge(off, min_off) == True{} : Bool},
    hlt: {U32.is_lt(off, 1048576) == True{} : Bool},
    prev: OverFromTrace<x0, min_off>}

def OverFromTrace.m(+x0: XM.Bytes, +min_off: U32, t: OverFromTrace<x0, min_off>) -> XM.Bytes:
  match t:
    case OverFromTrace.refl{}: x0
    case OverFromTrace.store{off, w, _, _, _, prev}:
      St.Bytes.store64(OverFromTrace.m(x0, min_off, prev), H.W64(256, off), w)

def OverFromEq(+x0: XM.Bytes, +x1: XM.Bytes, +min_off: U32) -> Data:
  Sigma<&2, &2, OverFromTrace<x0, min_off>, t => {OverFromTrace.m(x0, min_off, t) == x1 : XM.Bytes}>

def over_from.to_over_step(+x0: XM.Bytes, +min_off: U32, +off: U32, +w: Word(64n),
  hal: St.Aligned8(H.W64(256, off)), hge128: {U32.is_ge(off, 128) == True{} : Bool}, hlt: {U32.is_lt(off, 1048576) == True{} : Bool},
  +prev: OverFromTrace<x0, min_off>,
  ih: Sigma<&2, &2, OverTrace<x0>, t2 => {OverTrace.m(x0, t2) == OverFromTrace.m(x0, min_off, prev) : XM.Bytes}>) ->
  Sigma<&2, &2, OverTrace<x0>, t2 => {OverTrace.m(x0, t2) == St.Bytes.store64(OverFromTrace.m(x0, min_off, prev), H.W64(256, off), w) : XM.Bytes}>:
  (+t2, e2) = ih
  (OverTrace.store{off, w, hal, hge128, hlt, t2},
   Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, H.W64(256, off), w), OverTrace.m(x0, t2), OverFromTrace.m(x0, min_off, prev), e2))

def over_from.to_over_trace(+x0: XM.Bytes, +min_off: U32, +hmin: {U32.is_ge(min_off, 128) == True{} : Bool},
  t: OverFromTrace<x0, min_off>) ->
  Sigma<&2, &2, OverTrace<x0>, t2 => {OverTrace.m(x0, t2) == OverFromTrace.m(x0, min_off, t) : XM.Bytes}>:
  match t:
    case OverFromTrace.refl{}: (OverTrace.refl{}, {==})
    case OverFromTrace.store{+off, +w, hal, hge, hlt, +prev}:
      +hge128 = Op.u32.le.to_ge(off, 128, Op.u32.le.trans(128, min_off, off, u32.ge_to_le(128, min_off, hmin), u32.ge_to_le(min_off, off, hge)))
      over_from.to_over_step(x0, min_off, off, w, hal, hge128, hlt, prev, over_from.to_over_trace(x0, min_off, hmin, prev))

def over_from.to_over_fin(+x0: XM.Bytes, +x1: XM.Bytes, +min_off: U32, +t: OverFromTrace<x0, min_off>,
  e: {OverFromTrace.m(x0, min_off, t) == x1 : XM.Bytes},
  p: Sigma<&2, &2, OverTrace<x0>, t2 => {OverTrace.m(x0, t2) == OverFromTrace.m(x0, min_off, t) : XM.Bytes}>) -> OverEq(x0, x1):
  (+t2, e2) = p
  (t2, Equal.trans(XM.Bytes, OverTrace.m(x0, t2), OverFromTrace.m(x0, min_off, t), x1, e2, e))

def over_from.to_over(+x0: XM.Bytes, +x1: XM.Bytes, +min_off: U32,
  hmin: {U32.is_ge(min_off, 128) == True{} : Bool}, h: OverFromEq(x0, x1, min_off)) -> OverEq(x0, x1):
  (+t, e) = h
  over_from.to_over_fin(x0, x1, min_off, t, e, over_from.to_over_trace(x0, min_off, hmin, t))

def over_from.widen_step(+x0: XM.Bytes, +m0: U32, +m1: U32, +off: U32, +w: Word(64n),
  hal: St.Aligned8(H.W64(256, off)), hge0: {U32.is_ge(off, m0) == True{} : Bool}, hlt: {U32.is_lt(off, 1048576) == True{} : Bool},
  +prev: OverFromTrace<x0, m1>,
  ih: Sigma<&2, &2, OverFromTrace<x0, m0>, t2 => {OverFromTrace.m(x0, m0, t2) == OverFromTrace.m(x0, m1, prev) : XM.Bytes}>) ->
  Sigma<&2, &2, OverFromTrace<x0, m0>, t2 => {OverFromTrace.m(x0, m0, t2) == St.Bytes.store64(OverFromTrace.m(x0, m1, prev), H.W64(256, off), w) : XM.Bytes}>:
  (+t2, e2) = ih
  (OverFromTrace.store{off, w, hal, hge0, hlt, t2},
   Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, H.W64(256, off), w), OverFromTrace.m(x0, m0, t2), OverFromTrace.m(x0, m1, prev), e2))

def over_from.widen_trace(+x0: XM.Bytes, +m0: U32, +m1: U32, +hle: {U32.is_le(m0, m1) == True{} : Bool},
  t: OverFromTrace<x0, m1>) ->
  Sigma<&2, &2, OverFromTrace<x0, m0>, t2 => {OverFromTrace.m(x0, m0, t2) == OverFromTrace.m(x0, m1, t) : XM.Bytes}>:
  match t:
    case OverFromTrace.refl{}: (OverFromTrace.refl{}, {==})
    case OverFromTrace.store{+off, +w, hal, hge, hlt, +prev}:
      +hge0 = Op.u32.le.to_ge(off, m0, Op.u32.le.trans(m0, m1, off, hle, u32.ge_to_le(m1, off, hge)))
      over_from.widen_step(x0, m0, m1, off, w, hal, hge0, hlt, prev, over_from.widen_trace(x0, m0, m1, hle, prev))

def over_from.widen_fin(+x0: XM.Bytes, +x1: XM.Bytes, +m0: U32, +m1: U32, +tr: OverFromTrace<x0, m1>,
  er: {OverFromTrace.m(x0, m1, tr) == x1 : XM.Bytes},
  p: Sigma<&2, &2, OverFromTrace<x0, m0>, tw => {OverFromTrace.m(x0, m0, tw) == OverFromTrace.m(x0, m1, tr) : XM.Bytes}>) ->
  OverFromEq(x0, x1, m0):
  (+tw, ew) = p
  (tw, Equal.trans(XM.Bytes, OverFromTrace.m(x0, m0, tw), OverFromTrace.m(x0, m1, tr), x1, ew, er))

def over_from.widen(+x0: XM.Bytes, +x1: XM.Bytes, +m0: U32, +m1: U32,
  hle: {U32.is_le(m0, m1) == True{} : Bool}, h: OverFromEq(x0, x1, m1)) -> OverFromEq(x0, x1, m0):
  (+tr, er) = h
  over_from.widen_fin(x0, x1, m0, m1, tr, er, over_from.widen_trace(x0, m0, m1, hle, tr))

def over_from.trans_step(+x0: XM.Bytes, +x1: XM.Bytes, +min_off: U32, +off: U32, +w: Word(64n),
  hal: St.Aligned8(H.W64(256, off)), hge: {U32.is_ge(off, min_off) == True{} : Bool}, hlt: {U32.is_lt(off, 1048576) == True{} : Bool},
  +prev: OverFromTrace<x1, min_off>,
  ih: Sigma<&2, &2, OverFromTrace<x0, min_off>, t2 => {OverFromTrace.m(x0, min_off, t2) == OverFromTrace.m(x1, min_off, prev) : XM.Bytes}>) ->
  Sigma<&2, &2, OverFromTrace<x0, min_off>, t2 => {OverFromTrace.m(x0, min_off, t2) == St.Bytes.store64(OverFromTrace.m(x1, min_off, prev), H.W64(256, off), w) : XM.Bytes}>:
  (+t2, e2) = ih
  (OverFromTrace.store{off, w, hal, hge, hlt, t2},
   Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, H.W64(256, off), w), OverFromTrace.m(x0, min_off, t2), OverFromTrace.m(x1, min_off, prev), e2))

def over_from.trans_trace(+x0: XM.Bytes, +x1: XM.Bytes, +min_off: U32, t0: OverFromTrace<x0, min_off>,
  +e0: {OverFromTrace.m(x0, min_off, t0) == x1 : XM.Bytes}, t1: OverFromTrace<x1, min_off>) ->
  Sigma<&2, &2, OverFromTrace<x0, min_off>, t2 => {OverFromTrace.m(x0, min_off, t2) == OverFromTrace.m(x1, min_off, t1) : XM.Bytes}>:
  match t1:
    case OverFromTrace.refl{}: (t0, e0)
    case OverFromTrace.store{+off, +w, hal, hge, hlt, +prev}:
      over_from.trans_step(x0, x1, min_off, off, w, hal, hge, hlt, prev, over_from.trans_trace(x0, x1, min_off, t0, e0, prev))

def over_from.trans_fin(+x0: XM.Bytes, +x1: XM.Bytes, +x2: XM.Bytes, +min_off: U32, +t1: OverFromTrace<x1, min_off>,
  e1: {OverFromTrace.m(x1, min_off, t1) == x2 : XM.Bytes},
  p: Sigma<&2, &2, OverFromTrace<x0, min_off>, t2 => {OverFromTrace.m(x0, min_off, t2) == OverFromTrace.m(x1, min_off, t1) : XM.Bytes}>) ->
  OverFromEq(x0, x2, min_off):
  (+t2, e2) = p
  (t2, Equal.trans(XM.Bytes, OverFromTrace.m(x0, min_off, t2), OverFromTrace.m(x1, min_off, t1), x2, e2, e1))

def over_from.trans(+x0: XM.Bytes, +x1: XM.Bytes, +x2: XM.Bytes, +min_off: U32,
  h01: OverFromEq(x0, x1, min_off), h12: OverFromEq(x1, x2, min_off)) -> OverFromEq(x0, x2, min_off):
  (+t0, e0) = h01
  (+t1, e1) = h12
  over_from.trans_fin(x0, x1, x2, min_off, t1, e1, over_from.trans_trace(x0, x1, min_off, t0, e0, t1))

def over_from.load64_lt_trace(+x0: XM.Bytes, +min_off: U32, +off0: U32, t: OverFromTrace<x0, min_off>,
  +hal0: St.Aligned8(H.W64(256, off0)), +hlt0: {U32.is_lt(off0, min_off) == True{} : Bool}) ->
  {St.Bytes.load64(OverFromTrace.m(x0, min_off, t), H.W64(256, off0)) == St.Bytes.load64(x0, H.W64(256, off0)) : Word(64n)}:
  match t:
    case OverFromTrace.refl{}: {==}
    case OverFromTrace.store{+off, +w, hal, hge, _, +prev}:
      +h_lt: {U32.is_lt(off0, off) == True{} : Bool} = u32.lt_le(off0, min_off, off, hlt0, u32.ge_to_le(min_off, off, hge))
      +hne: {XW.U64.eq(H.W64(256, off), H.W64(256, off0)) == False{} : Bool} =
        over.u64_ne_of_gt(off, off0, h_lt)
      Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(OverFromTrace.m(x0, min_off, prev), H.W64(256, off), w), H.W64(256, off0)),
        St.Bytes.load64(OverFromTrace.m(x0, min_off, prev), H.W64(256, off0)), St.Bytes.load64(x0, H.W64(256, off0)),
        St.load64.store64.ne_aligned(OverFromTrace.m(x0, min_off, prev), H.W64(256, off), H.W64(256, off0), w, hal, hal0, hne),
        over_from.load64_lt_trace(x0, min_off, off0, prev, hal0, hlt0))

def over_from.load64_lt(+x0: XM.Bytes, +x1: XM.Bytes, +min_off: U32, +off0: U32,
  h: OverFromEq(x0, x1, min_off), hal0: St.Aligned8(H.W64(256, off0)), hlt0: {U32.is_lt(off0, min_off) == True{} : Bool}) ->
  {St.Bytes.load64(x1, H.W64(256, off0)) == St.Bytes.load64(x0, H.W64(256, off0)) : Word(64n)}:
  (+t, e) = h
  %e : {St.Bytes.load64(_, H.W64(256, off0)) == St.Bytes.load64(x0, H.W64(256, off0)) : Word(64n)}
  over_from.load64_lt_trace(x0, min_off, off0, t, hal0, hlt0)

def CopyOverFromOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rip_end: Word(64n), +off: U32, +vs: List<&2, Sx.Wasm.Value>, +k: Nat) -> Data:
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == rip_end : Word(64n)},
    K.P2(Regs12CopyEq(rs2, rs),
    K.P2(OverFromEq(xb, xb2, off),
         OverArgs(xb2, off, vs)))))>>

def use_copy_over_from(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rip_end: Word(64n), +off: U32, +vs: List<&2, Sx.Wasm.Value>, +k: Nat,
  p: CopyOverFromOk(e, rs, xb, bits, rip_end, off, vs, k), A: Type,
  f: @+rs2: XE.Regs -> @+xb2: XM.Bytes ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)) ->
    {XE.Regs.rip(rs2) == rip_end : Word(64n)} ->
    Regs12CopyEq(rs2, rs) -> OverFromEq(xb, xb2, off) -> OverArgs(xb2, off, vs) -> A) -> A:
  (+rs2, (+xb2, (hs, (erip, (er12, (ho, hov)))))) = p
  f(rs2, xb2, hs, erip, er12, ho, hov)

def step.copy_over_loop(vs: List<&2, Sx.Wasm.Value>, +v0: Sx.Wasm.Value,
  +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rip0: Word(64n), +rbp: Word(64n), +s: U32, +off: U32,
  +erip: {XE.Regs.rip(rs) == rip0 : Word(64n)},
  +er1: {XE.Regs.get(rs, 1) == Iv.SlotAddr(rbp, s) : Word(64n)},
  +er2: {XE.Regs.get(rs, 2) == H.W64(256, off) : Word(64n)},
  +er11: {XE.Regs.get(rs, 11) == XW.U64.from_nat(1n+List.length(&2, Sx.Wasm.Value, vs)) : Word(64n)},
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, +hle: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hof_al: St.Aligned8(H.W64(256, off)),
  +hfit64: {N.fits(64n, 1n+List.length(&2, Sx.Wasm.Value, vs)) == True{} : Bool},
  hs_fit: Op.LocalsFit(s, Con{v0, vs}, 4294967295),
  hov_fit: OverFit(off, Con{v0, vs}),
  hsp: SpillArgs(xb, rbp, s, Con{v0, vs}),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(CopyOverLoopBs(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0)) ->
  CopyOverFromOk(e, rs, xb, bits, Word.add(64n, rip0, XW.U64.from_nat(20n)), off, Con{v0, vs}, Nat.mul(6n, 1n+List.length(&2, Sx.Wasm.Value, vs))):
  match vs hs_fit hov_fit hsp er11 hfit64:
    case Nil{} hsf0 hof0 hsp0 er11_0 _:
      (+hs_nc, _) = hsf0
      (+hge128, (+hnc_off, (+hle1m, _))) = hof0
      (hv0, _) = hsp0
      +xb1 = St.Bytes.store64(xb, H.W64(256, off), St.Val64(v0))
      +hlt1m: {U32.is_lt(off, 1048576) == True{} : Bool} =
        u32.lt_le(off, U32.add(off, 8), 1048576, u32.lt_add8(off, hnc_off), hle1m)
      +hge_self: {U32.is_ge(off, off) == True{} : Bool} = Op.u32.le.to_ge(off, off, Op.u32.le.refl(off))
      +ho1: OverFromEq(xb, xb1, off) = (OverFromTrace.store{off, St.Val64(v0), hof_al, hge_self, hlt1m, OverFromTrace.refl{}}, {==})
      use_copy_over_iter(e, rs, xb, bits, rip0, rbp, s, off, v0, 0n, False{},
        step.copy_over_iter(e, rs, xb, bits, rip0, rbp, s, off, v0, 0n, False{}, erip, er1, er2, er11_0,
          hal, hhi, hle, hs_nc, hnc_off, hge128, hle1m, hbss, hof_al, hv0, cond.ne.sub1_zero(XW.U64.from_nat(1n), XW.U64.from_nat(1n)), cs, hc),
        CopyOverFromOk(e, rs, xb, bits, Word.add(64n, rip0, XW.U64.from_nat(20n)), off, Con{v0, Nil{}}, 6n),
        +rs6 => hs6 => erip6 => _ => _ => _ => er12 =>
          (rs6, (xb1, (hs6, (erip6, (er12, (ho1, (St.load64.store64.eq(xb, H.W64(256, off), St.Val64(v0)), Unit{}))))))))
    case Con{+v1, +rest} hsf0 hof0 hsp0 er11_1 hfit64_1:
      (+hs_nc, hsf1) = hsf0
      (+hge128, (+hnc_off, (+hle1m, hof1))) = hof0
      (hv0, hsp1) = hsp0
      +nr = List.length(&2, Sx.Wasm.Value, rest)
      +hfit_next: {N.fits(64n, 1n+nr) == True{} : Bool} = N.fits.pred(64n, 1n+nr, hfit64_1)
      +xb1 = St.Bytes.store64(xb, H.W64(256, off), St.Val64(v0))
      +hlt1m: {U32.is_lt(off, 1048576) == True{} : Bool} =
        u32.lt_le(off, U32.add(off, 8), 1048576, u32.lt_add8(off, hnc_off), hle1m)
      +hge_self: {U32.is_ge(off, off) == True{} : Bool} = Op.u32.le.to_ge(off, off, Op.u32.le.refl(off))
      +ho1: OverFromEq(xb, xb1, off) = (OverFromTrace.store{off, St.Val64(v0), hof_al, hge_self, hlt1m, OverFromTrace.refl{}}, {==})
      +ho1_o: OverEq(xb, xb1) = over.store(xb, xb, off, St.Val64(v0), over.refl(xb), hof_al, hge128, hlt1m)
      use_copy_over_iter(e, rs, xb, bits, rip0, rbp, s, off, v0, 1n+nr, True{},
        step.copy_over_iter(e, rs, xb, bits, rip0, rbp, s, off, v0, 1n+nr, True{}, erip, er1, er2, er11_1,
          hal, hhi, hle, hs_nc, hnc_off, hge128, hle1m, hbss, hof_al, hv0, cond.ne.sub1_succ(XW.U64.from_nat(2n+nr), XW.U64.from_nat(1n), nr, hfit_next), cs, hc),
        CopyOverFromOk(e, rs, xb, bits, Word.add(64n, rip0, XW.U64.from_nat(20n)), off, Con{v0, Con{v1, rest}}, Nat.mul(6n, 2n+nr)),
        +rs6 => hs6 => erip6 => er6_1 => er6_2 => er6_11 => er12_1 =>
          +cs1 = over.code_same(xb, xb1, Mc.Env.m0(e), ho1_o, cs)
          +hof_al1 = aligned8.add_u32_8(256, off, hof_al)
          +hsp1_o = spill_args.over(Con{v1, rest}, xb, xb1, rbp, U32.inc(s), hal, hhi, ho1_o, hsp1)
          +ih = step.copy_over_loop(rest, v1, e, rs6, xb1, bits, rip0, rbp, U32.inc(s), U32.add(off, 8),
            erip6, er6_1, er6_2, er6_11, hal, hhi, hle, hbss, hof_al1, hfit_next, hsf1, hof1, hsp1_o, cs1, hc)
          use_copy_over_from(e, rs6, xb1, bits, Word.add(64n, rip0, XW.U64.from_nat(20n)), U32.add(off, 8), Con{v1, rest}, Nat.mul(6n, 1n+nr), ih,
            CopyOverFromOk(e, rs, xb, bits, Word.add(64n, rip0, XW.U64.from_nat(20n)), off, Con{v0, Con{v1, rest}}, Nat.mul(6n, 2n+nr)),
            +rs_e => +xb_e => hs_r => erip_e => er12_2 => +ho_r => hov_r =>
              +ek: {Nat.add(6n, Nat.mul(6n, 1n+nr)) == Nat.mul(6n, 2n+nr) : Nat} =
                Equal.sym(Nat, Nat.mul(6n, 2n+nr), Nat.add(6n, Nat.mul(6n, 1n+nr)), Ct.nat.mul.succ.r(6n, 1n+nr))
              +hs_tot: XSt.Steps(Nat.mul(6n, 2n+nr), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_e, xb_e, bits)) =
                (%ek : XSt.Steps(_, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_e, xb_e, bits));
                 XSt.steps.trans(6n, Nat.mul(6n, 1n+nr), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs6, xb1, bits), Mc.StateOf(e, rs_e, xb_e, bits), hs6, hs_r))
              +hlt_off: {U32.is_lt(off, U32.add(off, 8)) == True{} : Bool} = u32.lt_add8(off, hnc_off)
              +hle_off: {U32.is_le(off, U32.add(off, 8)) == True{} : Bool} = Iv.cmp.lt.le(U32.cmp(off, U32.add(off, 8)), hlt_off)
              +ho_rw: OverFromEq(xb1, xb_e, off) = over_from.widen(xb1, xb_e, off, U32.add(off, 8), hle_off, ho_r)
              +ho_tot = over_from.trans(xb, xb1, xb_e, off, ho1, ho_rw)
              +hov0: {St.Bytes.load64(xb_e, H.W64(256, off)) == St.Val64(v0) : Word(64n)} =
                Equal.trans(Word(64n), St.Bytes.load64(xb_e, H.W64(256, off)), St.Bytes.load64(xb1, H.W64(256, off)), St.Val64(v0),
                  over_from.load64_lt(xb1, xb_e, U32.add(off, 8), off, ho_r, hof_al, hlt_off),
                  St.load64.store64.eq(xb, H.W64(256, off), St.Val64(v0)))
              (rs_e, (xb_e, (hs_tot, (erip_e, (regs12.trans(rs_e, rs6, rs, er12_2, er12_1), (ho_tot, (hov0, hov_r)))))))))

# 3B. Copy.args.over, Shift.args, Shift.if, Save.regs, Restore.regs
# ------------------------------------------------------------------

def use_lea_rbp_rcx(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +slot: U32,
  p: LeaRbpRcxOk(e, rs, xb, bits, slot), A: Type,
  f: @+k: Nat -> @+rs2: XE.Regs ->
    {Nat.is_ge(k, 1n) == True{} : Bool} -> {Nat.is_le(k, 3n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Lea.rbp.rcx(slot, o), Xe.pure.lea_rbp_rcx(slot))))) : Word(64n)} ->
    {XE.Regs.get(rs2, 1) == Iv.SlotAddr(XE.Regs.get(rs, 5), slot) : Word(64n)} ->
    {XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)} ->
    {XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
    {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)} ->
    {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)} ->
    Op.SlotRegsEx(rs, rs2, 1) -> A) -> A:
  (+k, (+rs2, (hge, (hle, (hs, (erip, (er1, (er4, (er5, (er12, (er13, (er14, (er15, hsl))))))))))))) = p
  f(k, rs2, hge, hle, hs, erip, er1, er4, er5, er12, er13, er14, er15, hsl)

def Word.ones(n: Nat) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p: WCon{True{}, Word.ones(p)}

def cmp.fin.le_true(a: Bool, c: Cmp, hc: {Cmp.is_le(c) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(a, True{}, c)) == True{} : Bool}:
  match a c hc:
    case False{} LT{} _: {==}
    case False{} EQ{} _: {==}
    case False{} GT{} hf: hf
    case True{} LT{} _: {==}
    case True{} EQ{} _: {==}
    case True{} GT{} hf: hf

def word.le_ones(n: Nat, a: Word(n)) -> {Cmp.is_le(Word.cmp(n, a, Word.ones(n))) == True{} : Bool}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{+b, +t}: cmp.fin.le_true(b, Word.cmp(p, t, Word.ones(p)), word.le_ones(p, t))

def u32.le_max(u: U32) -> {U32.is_le(u, 4294967295) == True{} : Bool}:
  match u:
    case U32{w}: word.le_ones(32n, w)

def locals_fit.widen(vs: List<&2, Sx.Wasm.Value>, +s: U32, +lim: U32,
  hfit: Op.LocalsFit(s, vs, lim)) -> Op.LocalsFit(s, vs, 4294967295):
  match vs hfit:
    case Nil{} _: Unit{}
    case Con{_, +rest} p:
      (hlt, hr) = p
      (u32.lt_le(s, lim, 4294967295, hlt, u32.le_max(lim)), locals_fit.widen(rest, U32.inc(s), lim, hr))

def nat.le.add_l_step(a: Nat, b: Nat, c: Nat, hab: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  match a b hab:
    case 0n _ _: nat.le.add_left(c, b)
    case 1n++p 0n hf: K.ff({Nat.is_le(1n+Nat.add(p, c), c) == True{} : Bool}, hf)
    case 1n++p 1n++q h0: nat.le.add_l_step(p, q, c, h0)

def CopyArgsOverOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +k: U32, +base: U32, +ctx: Ob.Ctx, +over_vs: List<&2, Sx.Wasm.Value>) -> Data:
  +bs = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb1 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2({Nat.is_le(steps, Nat.add(9n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Op.BelowEq(xb, xb1, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))),
    K.P2(OverEq(xb1, xb2),
    K.P2(OverArgs(xb2, 128, over_vs),
    K.P2({XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)},
         Op.SlotRegsEx(rs, rs2, 3)))))))))))))>>>>

def use_copy_args_over(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +k: U32, +base: U32, +ctx: Ob.Ctx, +over_vs: List<&2, Sx.Wasm.Value>,
  p: CopyArgsOverOk(e, rs, xb, bits, k, base, ctx, over_vs), A: Type,
  f: @+steps: Nat -> @+rs2: XE.Regs -> @+xb1: XM.Bytes -> @+xb2: XM.Bytes ->
    {Nat.is_le(steps, Nat.add(9n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))) == True{} : Bool} ->
    XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))))) : Word(64n)} ->
    Op.BelowEq(xb, xb1, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))) ->
    OverEq(xb1, xb2) ->
    OverArgs(xb2, 128, over_vs) ->
    {XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)} ->
    {XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
    {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)} ->
    {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)} ->
    Op.SlotRegsEx(rs, rs2, 3) -> A) -> A:
  (+steps, (+rs2, (+xb1, (+xb2, (hle, (hs, (erip, (hb, (ho, (hov, (er4, (er5, (er12, (er13, (er14, (er15, hsl)))))))))))))))) = p
  f(steps, rs2, xb1, xb2, hle, hs, erip, hb, ho, hov, er4, er5, er12, er13, er14, er15, hsl)

def saved_at_12.to_rev(+xb1: XM.Bytes, +xb2: XM.Bytes, +rsp: Word(64n), +rs: XE.Regs,
  +hal: St.Aligned8(rsp), +hhi: {U32.is_ge(St.Hi(rsp), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp, XEl.Stack.rsp()) == True{} : Bool},
  +ho: OverEq(xb1, xb2), hsav: Ct.SavedAt(xb1, rsp, 0n, [1, 2], rs)) ->
  Ct.SavedRev(xb2, rsp, 0n, [2, 1], rs):
  (h1, (h2, _)) = hsav
  +a1 = Word.sub(64n, rsp, XW.U64.from_nat(8n))
  +a2 = Word.sub(64n, rsp, XW.U64.from_nat(16n))
  +hr1 = K.p2.fst(Iv.StackRange(a1), {XW.U64.le_u(a1, rsp) == True{} : Bool}, Ct.sub_nat.stack_range(rsp, 8n, hhi, hle, {==}))
  +hr2 = K.p2.fst(Iv.StackRange(a2), {XW.U64.le_u(a2, rsp) == True{} : Bool}, Ct.sub_nat.stack_range(rsp, 16n, hhi, hle, {==}))
  +hge1 = K.p2.fst({U32.is_ge(St.Hi(a1), 28672) == True{} : Bool}, {XW.U64.le_u(a1, XEl.Stack.rsp()) == True{} : Bool}, hr1)
  +hge2 = K.p2.fst({U32.is_ge(St.Hi(a2), 28672) == True{} : Bool}, {XW.U64.le_u(a2, XEl.Stack.rsp()) == True{} : Bool}, hr2)
  +e2 = Equal.trans(Word(64n), St.Bytes.load64(xb2, a2), St.Bytes.load64(xb1, a2), XE.Regs.get(rs, 2),
    over.load64_hi_ne(xb1, xb2, a2, ho, Ct.aligned8.sub(rsp, XW.U64.from_nat(16n), hal, ({==}, ({==}, {==}))), over.stack_ne256(a2, hge2)), h2)
  +e1 = Equal.trans(Word(64n), St.Bytes.load64(xb2, a1), St.Bytes.load64(xb1, a1), XE.Regs.get(rs, 1),
    over.load64_hi_ne(xb1, xb2, a1, ho, Ct.aligned8.sub(rsp, XW.U64.from_nat(8n), hal, ({==}, ({==}, {==}))), over.stack_ne256(a1, hge1)), h1)
  (e2, (e1, Unit{}))

def copy_args_over.f_lp(o: Ob.Out) -> Ob.Out:
  Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89], o)

def copy_args_over.f_rdx(o: Ob.Out) -> Ob.Out:
  Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187], o)

def copy_args_over.p4(+u: U32) -> Xe.Pure(o => copy_args_over.f_lp(Ob.Out.u32(u, o))):
  Xe.pure.then(o => Ob.Out.u32(u, o), o => copy_args_over.f_lp(o),
    Xe.pure.u32(u), Xe.pure.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89]))

def copy_args_over.p3(+u: U32) -> Xe.Pure(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(o)))):
  Xe.pure.then(o => copy_args_over.f_rdx(o), o => copy_args_over.f_lp(Ob.Out.u32(u, o)),
    Xe.pure.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187]), copy_args_over.p4(u))

def copy_args_over.p2(+s0: U32, +u: U32) -> Xe.Pure(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, o))))):
  Xe.pure.then(o => Ob.Lea.rbp.rcx(s0, o), o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(o))),
    Xe.pure.lea_rbp_rcx(s0), copy_args_over.p3(u))

def copy_args_over.p1(+s0: U32, +u: U32) -> Xe.Pure(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, Ob.Out.bytes([81, 82], o)))))):
  Xe.pure.then(o => Ob.Out.bytes([81, 82], o), o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, o)))),
    Xe.pure.bytes([81, 82]), copy_args_over.p2(s0, u))

def copy_args_over.split_bs(+k: U32, +base: U32, +ctx: Ob.Ctx,
  hgt8: {U32.is_lt(8, k) == True{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx)) ==
   K.app(Word(8n), Ct.PushRegs.bs([1, 2]),
     K.app(Word(8n), Xe.pure.bs(o => Ob.Lea.rbp.rcx(Ob.Spill.slot(ctx, U32.add(base, 8)), o), Xe.pure.lea_rbp_rcx(Ob.Spill.slot(ctx, U32.add(base, 8)))),
       K.app(Word(8n), [Sd.Byte.from_u32(73), Sd.Byte.from_u32(141), Sd.Byte.from_u32(151), Sd.Byte.from_u32(128), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0)],
         K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(11, U32.sub(k, 8), o), Xe.pure.imm32(11, U32.sub(k, 8))),
           K.app(Word(8n), CopyOverLoopBs(), Ct.PopRegs.bs([2, 1])))))) : Bs()}:
  +s0 = Ob.Spill.slot(ctx, U32.add(base, 8))
  +u = U32.sub(k, 8)
  +e0: {Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx)) ==
        Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, Ob.Out.bytes([81, 82], o))))), copy_args_over.p1(s0, u)) : Bs()} =
    (%Equal.sym(Bool, U32.is_lt(8, k), True{}, hgt8) :
      {Xe.pure.bs(o => Ob.If.out(_, o1 => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, Ob.Out.bytes([81, 82], o1))))), o1 => o1, o),
         Xe.pure.if(_, o1 => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, Ob.Out.bytes([81, 82], o1))))), o1 => o1, copy_args_over.p1(s0, u), Xe.pure.id())) ==
       Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, Ob.Out.bytes([81, 82], o))))), copy_args_over.p1(s0, u)) : Bs()}; {==})
  +bs_lea = Xe.pure.bs(o => Ob.Lea.rbp.rcx(s0, o), Xe.pure.lea_rbp_rcx(s0))
  +bs_rdx9: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(141), Sd.Byte.from_u32(151), Sd.Byte.from_u32(128), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)]
  +bs_rdx7: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(141), Sd.Byte.from_u32(151), Sd.Byte.from_u32(128), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0)]
  +bs_lp22: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(139), Sd.Byte.from_u32(25), Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(26), Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(233), Sd.Byte.from_u32(8), Sd.Byte.from_u32(72), Sd.Byte.from_u32(131), Sd.Byte.from_u32(194), Sd.Byte.from_u32(8), Sd.Byte.from_u32(73), Sd.Byte.from_u32(131), Sd.Byte.from_u32(235), Sd.Byte.from_u32(1), Sd.Byte.from_u32(117), Sd.Byte.from_u32(236), Sd.Byte.from_u32(90), Sd.Byte.from_u32(89)]
  +bs_rhs: Bs() = K.app(Word(8n), bs_rdx7, K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(11, u, o), Xe.pure.imm32(11, u)), K.app(Word(8n), CopyOverLoopBs(), Ct.PopRegs.bs([2, 1]))))
  +e1 = Xe.pure.bs.then(o => Ob.Out.bytes([81, 82], o), o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, o)))),
    Xe.pure.bytes([81, 82]), copy_args_over.p2(s0, u))
  +e2 = Xe.pure.bs.then(o => Ob.Lea.rbp.rcx(s0, o), o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(o))),
    Xe.pure.lea_rbp_rcx(s0), copy_args_over.p3(u))
  +e3 = Xe.pure.bs.then(o => copy_args_over.f_rdx(o), o => copy_args_over.f_lp(Ob.Out.u32(u, o)),
    Xe.pure.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187]), copy_args_over.p4(u))
  +e4 = Xe.pure.bs.then(o => Ob.Out.u32(u, o), o => copy_args_over.f_lp(o),
    Xe.pure.u32(u), Xe.pure.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89]))
  +e_imm: {Xe.pure.bs(o => Ob.X.imm32(11, u, o), Xe.pure.imm32(11, u)) == K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})) : Bs()} = {==}
  +e_tail: {K.app(Word(8n), bs_rdx9, K.app(Word(8n), Ob.Four(u, Nil{}), bs_lp22)) == bs_rhs : Bs()} =
    Equal.trans(Bs(), K.app(Word(8n), bs_rdx9, K.app(Word(8n), Ob.Four(u, Nil{}), bs_lp22)),
      K.app(Word(8n), bs_rdx7, K.app(Word(8n), K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})), bs_lp22)),
      bs_rhs,
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs_rdx7, z),
        K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], K.app(Word(8n), Ob.Four(u, Nil{}), bs_lp22)),
        K.app(Word(8n), K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})), bs_lp22),
        Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})), bs_lp22),
          K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], K.app(Word(8n), Ob.Four(u, Nil{}), bs_lp22)),
          K.app.assoc(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{}), bs_lp22))),
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs_rdx7, K.app(Word(8n), z, bs_lp22)),
        K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})),
        Xe.pure.bs(o => Ob.X.imm32(11, u, o), Xe.pure.imm32(11, u)), Equal.sym(Bs(), Xe.pure.bs(o => Ob.X.imm32(11, u, o), Xe.pure.imm32(11, u)), K.app(Word(8n), [Sd.Byte.from_u32(65), Sd.Byte.from_u32(187)], Ob.Four(u, Nil{})), e_imm)))
  +e34: {Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(o))), copy_args_over.p3(u)) == bs_rhs : Bs()} =
    Equal.trans(Bs(), Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(o))), copy_args_over.p3(u)),
      K.app(Word(8n), bs_rdx9, K.app(Word(8n), Ob.Four(u, Nil{}), bs_lp22)), bs_rhs,
      Equal.trans(Bs(), Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(o))), copy_args_over.p3(u)),
        K.app(Word(8n), bs_rdx9, Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, o)), copy_args_over.p4(u))),
        K.app(Word(8n), bs_rdx9, K.app(Word(8n), Ob.Four(u, Nil{}), bs_lp22)),
        e3, Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs_rdx9, z),
          Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, o)), copy_args_over.p4(u)),
          K.app(Word(8n), Ob.Four(u, Nil{}), bs_lp22), e4)),
      e_tail)
  Equal.trans(Bs(), Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx)),
    Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, Ob.Out.bytes([81, 82], o))))), copy_args_over.p1(s0, u)),
    K.app(Word(8n), Ct.PushRegs.bs([1, 2]), K.app(Word(8n), bs_lea, bs_rhs)),
    e0,
    Equal.trans(Bs(), Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, Ob.Out.bytes([81, 82], o))))), copy_args_over.p1(s0, u)),
      K.app(Word(8n), Ct.PushRegs.bs([1, 2]), Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, o)))), copy_args_over.p2(s0, u))),
      K.app(Word(8n), Ct.PushRegs.bs([1, 2]), K.app(Word(8n), bs_lea, bs_rhs)),
      e1,
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), Ct.PushRegs.bs([1, 2]), z),
        Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, o)))), copy_args_over.p2(s0, u)),
        K.app(Word(8n), bs_lea, bs_rhs),
        Equal.trans(Bs(), Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(Ob.Lea.rbp.rcx(s0, o)))), copy_args_over.p2(s0, u)),
          K.app(Word(8n), bs_lea, Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(o))), copy_args_over.p3(u))),
          K.app(Word(8n), bs_lea, bs_rhs),
          e2, Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs_lea, z),
            Xe.pure.bs(o => copy_args_over.f_lp(Ob.Out.u32(u, copy_args_over.f_rdx(o))), copy_args_over.p3(u)), bs_rhs, e34)))))

def copy_args_over.keep_mid(+rs2: XE.Regs, +rs3: XE.Regs, +rs4: XE.Regs,
  +rip3: Word(64n), +rip4: Word(64n), +u: U32,
  +ers3: {rs3 == XE.Regs.set(XE.Regs.set_rip(rs2, rip3), 2, H.W64(256, 128)) : XE.Regs},
  +ers4: {rs4 == XE.Regs.set(XE.Regs.set_rip(rs3, rip4), 11, H.W64(0, u)) : XE.Regs},
  +r: U32, +hr16: {U32.is_lt(r, 16) == True{} : Bool}, +hne2: {U32.is_eq(2, r) == False{} : Bool}, +hne11: {U32.is_eq(11, r) == False{} : Bool}) ->
  {XE.Regs.get(rs4, r) == XE.Regs.get(rs2, r) : Word(64n)}:
  +e43: {XE.Regs.get(rs4, r) == XE.Regs.get(rs3, r) : Word(64n)} =
    (%Equal.sym(XE.Regs, rs4, XE.Regs.set(XE.Regs.set_rip(rs3, rip4), 11, H.W64(0, u)), ers4) : {XE.Regs.get(_, r) == XE.Regs.get(rs3, r) : Word(64n)};
     Ct.get_other.set_rip_set(rs3, rip4, 11, H.W64(0, u), r, {==}, hr16, hne11))
  +e32: {XE.Regs.get(rs3, r) == XE.Regs.get(rs2, r) : Word(64n)} =
    (%Equal.sym(XE.Regs, rs3, XE.Regs.set(XE.Regs.set_rip(rs2, rip3), 2, H.W64(256, 128)), ers3) : {XE.Regs.get(_, r) == XE.Regs.get(rs2, r) : Word(64n)};
     Ct.get_other.set_rip_set(rs2, rip3, 2, H.W64(256, 128), r, {==}, hr16, hne2))
  Equal.trans(Word(64n), XE.Regs.get(rs4, r), XE.Regs.get(rs3, r), XE.Regs.get(rs2, r), e43, e32)

def use_regs12_copy(+rs2: XE.Regs, +rs: XE.Regs, p: Regs12CopyEq(rs2, rs), A: Type,
  f: {XE.Regs.get(rs2, 0) == XE.Regs.get(rs, 0) : Word(64n)} ->
     {XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)} ->
     {XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
     {XE.Regs.get(rs2, 6) == XE.Regs.get(rs, 6) : Word(64n)} ->
     {XE.Regs.get(rs2, 7) == XE.Regs.get(rs, 7) : Word(64n)} ->
     {XE.Regs.get(rs2, 8) == XE.Regs.get(rs, 8) : Word(64n)} ->
     {XE.Regs.get(rs2, 9) == XE.Regs.get(rs, 9) : Word(64n)} ->
     {XE.Regs.get(rs2, 10) == XE.Regs.get(rs, 10) : Word(64n)} ->
     {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
     {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
     {XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)} ->
     {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)} -> A) -> A:
  (g0, (g4, (g5, (g6, (g7, (g8, (g9, (g10, (g12, (g13, (g14, g15))))))))))) = p
  f(g0, g4, g5, g6, g7, g8, g9, g10, g12, g13, g14, g15)

def use_regs15_pop_21(+rs2: XE.Regs, +rs0: XE.Regs, +rs: XE.Regs, p: Ct.Regs15Pop(rs2, rs0, rs, [2, 1]), A: Type,
  f: {XE.Regs.get(rs2, 0) == XE.Regs.get(rs, 0) : Word(64n)} ->
     {XE.Regs.get(rs2, 1) == XE.Regs.get(rs0, 1) : Word(64n)} ->
     {XE.Regs.get(rs2, 2) == XE.Regs.get(rs0, 2) : Word(64n)} ->
     {XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
     {XE.Regs.get(rs2, 6) == XE.Regs.get(rs, 6) : Word(64n)} ->
     {XE.Regs.get(rs2, 7) == XE.Regs.get(rs, 7) : Word(64n)} ->
     {XE.Regs.get(rs2, 8) == XE.Regs.get(rs, 8) : Word(64n)} ->
     {XE.Regs.get(rs2, 9) == XE.Regs.get(rs, 9) : Word(64n)} ->
     {XE.Regs.get(rs2, 10) == XE.Regs.get(rs, 10) : Word(64n)} ->
     {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
     {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
     {XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)} ->
     {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)} -> A) -> A:
  (g0, (g1, (g2, (_, (g5, (g6, (g7, (g8, (g9, (g10, (_, (g12, (g13, (g14, g15)))))))))))))) = p
  f(g0, g1, g2, g5, g6, g7, g8, g9, g10, g12, g13, g14, g15)

def word.sub_zero(k: Nat, a: Word(k)) -> {Word.adc(k, a, Word.zero(k), True{}, True{}) == a : Word(k)}:
  match k a:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: W.con.eq(p, False{}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, word.sub_zero(p, t))
    case 1n++p WCon{True{}, +t}: W.con.eq(p, True{}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, word.sub_zero(p, t))

def step.copy_args_over.if(gt8: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +k: U32, +base: U32, +ctx: Ob.Ctx, +lim: U32, over_vs: List<&2, Sx.Wasm.Value>,
  +egt8: {U32.is_lt(8, k) == gt8 : Bool},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28673) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hsp_lt_lim: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +evlen: Bool.pick(Data, gt8, {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hs_fit: Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  CopyArgsOverOk(e, rs, xb, bits, k, base, ctx, over_vs):
  match gt8 egt8 over_vs evlen hs_fit hov_fit hsp:
    case False{} hle8 Nil{} _ _ _ _:
      +bs_all = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
      +eb: {bs_all == Nil{} : Bs()} =
        (%Equal.sym(Bool, U32.is_lt(8, k), False{}, hle8) :
          {Xe.pure.bs(o => Ob.If.out(_,
              o1 => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89],
                Ob.Out.u32(U32.sub(k, 8), Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187],
                  Ob.Lea.rbp.rcx(Ob.Spill.slot(ctx, U32.add(base, 8)), Ob.Out.bytes([81, 82], o1))))),
              o1 => o1, o),
            Xe.pure.if(_,
              o1 => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89],
                Ob.Out.u32(U32.sub(k, 8), Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187],
                  Ob.Lea.rbp.rcx(Ob.Spill.slot(ctx, U32.add(base, 8)), Ob.Out.bytes([81, 82], o1))))),
              o1 => o1,
              Xe.pure.then(o => Ob.Out.bytes([81, 82], o),
                o => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89],
                  Ob.Out.u32(U32.sub(k, 8), Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187], Ob.Lea.rbp.rcx(Ob.Spill.slot(ctx, U32.add(base, 8)), o)))),
                Xe.pure.bytes([81, 82]),
                Xe.pure.then(o => Ob.Lea.rbp.rcx(Ob.Spill.slot(ctx, U32.add(base, 8)), o),
                  o => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89],
                    Ob.Out.u32(U32.sub(k, 8), Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187], o))),
                  Xe.pure.lea_rbp_rcx(Ob.Spill.slot(ctx, U32.add(base, 8))),
                  Xe.pure.then(o => Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187], o),
                    o => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89], Ob.Out.u32(U32.sub(k, 8), o)),
                    Xe.pure.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187]),
                    Xe.pure.then(o => Ob.Out.u32(U32.sub(k, 8), o), o => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89], o),
                      Xe.pure.u32(U32.sub(k, 8)), Xe.pure.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89]))))),
              Xe.pure.id())) == Nil{} : Bs()}; {==})
      +erip: {XE.Regs.rip(rs) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        (%Equal.sym(Bs(), bs_all, Nil{}, eb) : {XE.Regs.rip(rs) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), _))) : Word(64n)};
         Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)), XE.Regs.rip(rs), X.adc.zero(64n, XE.Regs.rip(rs))))
      (0n, (rs, (xb, (xb, ({==}, (XSt.steps.refl(Mc.StateOf(e, rs, xb, bits)), (erip,
        (Op.below.refl(xb, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))),
         (over.refl(xb), (Unit{}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Op.slot_regs_eq.refl(rs)))))))))))))))))
    case False{} _ Con{+v0, +rest} ev0 _ _ _:
      K.ff(CopyArgsOverOk(e, rs, xb, bits, k, base, ctx, Con{v0, rest}),
        Equal.cong(List<&2, Sx.Wasm.Value>, Bool, z => Nat.is_eq(List.length(&2, Sx.Wasm.Value, z), 0n), Con{v0, rest}, Nil{}, ev0))
    case True{} hgt8 Nil{} ev0 _ _ _:
      +u = U32.sub(k, 8)
      +eu0: {u == 0 : U32} = u32.to_nat.inj(u, 0, Equal.sym(Nat, 0n, U32.to_nat(u), ev0))
      +hu_ne: {U32.is_eq(u, 0) == False{} : Bool} = u32.sub.ne0(8, k, hgt8)
      K.ff(CopyArgsOverOk(e, rs, xb, bits, k, base, ctx, Nil{}),
        Equal.trans(Bool, False{}, U32.is_eq(u, 0), True{}, Equal.sym(Bool, U32.is_eq(u, 0), False{}, hu_ne),
          (%Equal.sym(U32, u, 0, eu0) : {U32.is_eq(_, 0) == True{} : Bool}; {==})))
    case True{} hgt8 Con{+v0, +rest} ev1 +hsf1 hof1 hsp1:
      +s0 = Ob.Spill.slot(ctx, U32.add(base, 8))
      +u = U32.sub(k, 8)
      +nr = List.length(&2, Sx.Wasm.Value, rest)
      +rsp = XE.Regs.get(rs, 4)
      +rbp = XE.Regs.get(rs, 5)
      +rip0 = XE.Regs.rip(rs)
      +bs_all = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
      +bs_push = Ct.PushRegs.bs([1, 2])
      +bs_lea = Xe.pure.bs(o => Ob.Lea.rbp.rcx(s0, o), Xe.pure.lea_rbp_rcx(s0))
      +bs_rdx: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(141), Sd.Byte.from_u32(151), Sd.Byte.from_u32(128), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0)]
      +bs_imm = Xe.pure.bs(o => Ob.X.imm32(11, u, o), Xe.pure.imm32(11, u))
      +bs_lp = CopyOverLoopBs()
      +bs_pop = Ct.PopRegs.bs([2, 1])
      +eb = copy_args_over.split_bs(k, base, ctx, hgt8)
      +hc_sp: Mc.CodeSpan(K.app(Word(8n), bs_push, K.app(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop))))),
        Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0) =
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0); hc)
      # Split CodeSpan into 6 chunks
      +len_lea = List.length(&2, Word(8n), bs_lea)
      +sp1 = Mc.code_span.split_k(bs_push, K.app(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_sp)
      +hc1 = K.p2.fst(Mc.CodeSpan(bs_push, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
        Mc.CodeSpan(K.app(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(2n))), sp1)
      +hc_r1 = K.p2.snd(Mc.CodeSpan(bs_push, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0),
        Mc.CodeSpan(K.app(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop)))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip0, XW.U64.from_nat(2n))), sp1)
      +rip1 = Word.add(64n, rip0, XW.U64.from_nat(2n))
      +sp2 = Mc.code_span.split_k(bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc_r1)
      +hc2 = K.p2.fst(Mc.CodeSpan(bs_lea, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(len_lea))), sp2)
      +hc_r2 = K.p2.snd(Mc.CodeSpan(bs_lea, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
        Mc.CodeSpan(K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop))), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip1, XW.U64.from_nat(len_lea))), sp2)
      +rip2 = Word.add(64n, rip1, XW.U64.from_nat(len_lea))
      +sp3 = Mc.code_span.split_k(bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hc_r2)
      +hc3 = K.p2.fst(Mc.CodeSpan(bs_rdx, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2),
        Mc.CodeSpan(K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip2, XW.U64.from_nat(7n))), sp3)
      +hc_r3 = K.p2.snd(Mc.CodeSpan(bs_rdx, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2),
        Mc.CodeSpan(K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip2, XW.U64.from_nat(7n))), sp3)
      +rip3 = Word.add(64n, rip2, XW.U64.from_nat(7n))
      +sp4 = Mc.code_span.split_k(bs_imm, K.app(Word(8n), bs_lp, bs_pop), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hc_r3)
      +hc4 = K.p2.fst(Mc.CodeSpan(bs_imm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3),
        Mc.CodeSpan(K.app(Word(8n), bs_lp, bs_pop), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip3, XW.U64.from_nat(6n))), sp4)
      +hc_r4 = K.p2.snd(Mc.CodeSpan(bs_imm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3),
        Mc.CodeSpan(K.app(Word(8n), bs_lp, bs_pop), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip3, XW.U64.from_nat(6n))), sp4)
      +rip4 = Word.add(64n, rip3, XW.U64.from_nat(6n))
      +sp5 = Mc.code_span.split_k(bs_lp, bs_pop, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hc_r4)
      +hc5 = K.p2.fst(Mc.CodeSpan(bs_lp, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4),
        Mc.CodeSpan(bs_pop, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip4, XW.U64.from_nat(20n))), sp5)
      +hc6 = K.p2.snd(Mc.CodeSpan(bs_lp, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4),
        Mc.CodeSpan(bs_pop, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip4, XW.U64.from_nat(20n))), sp5)
      +rip5 = Word.add(64n, rip4, XW.U64.from_nat(20n))
      +rip6 = Word.add(64n, rip5, XW.U64.from_nat(2n))
      # Total byte length equality: List.length(bs_all) == 2 + (len_lea + (7 + (6 + (20 + 2))))
      +elen_all: {List.length(&2, Word(8n), bs_all) == Nat.add(2n, Nat.add(len_lea, 35n)) : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), bs_all),
          List.length(&2, Word(8n), K.app(Word(8n), bs_push, K.app(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop)))))),
          Nat.add(2n, Nat.add(len_lea, 35n)),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all,
            K.app(Word(8n), bs_push, K.app(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop))))), eb),
          Equal.trans(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs_push, K.app(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop)))))),
            Nat.add(2n, List.length(&2, Word(8n), K.app(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop)))))),
            Nat.add(2n, Nat.add(len_lea, 35n)),
            Op.list.len.kapp(Word(8n), bs_push, K.app(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop))))),
            Equal.cong(Nat, Nat, z => Nat.add(2n, z),
              List.length(&2, Word(8n), K.app(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop))))),
              Nat.add(len_lea, 35n),
              Equal.trans(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop))))),
                Nat.add(len_lea, List.length(&2, Word(8n), K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop))))),
                Nat.add(len_lea, 35n),
                Op.list.len.kapp(Word(8n), bs_lea, K.app(Word(8n), bs_rdx, K.app(Word(8n), bs_imm, K.app(Word(8n), bs_lp, bs_pop)))), {==}))))
      +erip_tot: {rip6 == Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        Equal.trans(Word(64n), rip6, Word.add(64n, rip0, XW.U64.from_nat(Nat.add(2n, Nat.add(len_lea, 35n)))),
          Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
          Equal.trans(Word(64n), rip6, Word.add(64n, rip2, XW.U64.from_nat(35n)), Word.add(64n, rip0, XW.U64.from_nat(Nat.add(2n, Nat.add(len_lea, 35n)))),
            Equal.trans(Word(64n), rip6, Word.add(64n, rip4, XW.U64.from_nat(22n)), Word.add(64n, rip2, XW.U64.from_nat(35n)),
              Mc.add.rip.assoc(rip4, 20n, 2n),
              Equal.trans(Word(64n), Word.add(64n, rip4, XW.U64.from_nat(22n)), Word.add(64n, rip3, XW.U64.from_nat(28n)), Word.add(64n, rip2, XW.U64.from_nat(35n)),
                Mc.add.rip.assoc(rip3, 6n, 22n), Mc.add.rip.assoc(rip2, 7n, 28n))),
            Equal.trans(Word(64n), Word.add(64n, rip2, XW.U64.from_nat(35n)), Word.add(64n, rip1, XW.U64.from_nat(Nat.add(len_lea, 35n))),
              Word.add(64n, rip0, XW.U64.from_nat(Nat.add(2n, Nat.add(len_lea, 35n)))),
              Mc.add.rip.assoc(rip1, len_lea, 35n), Mc.add.rip.assoc(rip0, 2n, Nat.add(len_lea, 35n)))),
          Equal.cong(Nat, Word(64n), z => Word.add(64n, rip0, XW.U64.from_nat(z)), Nat.add(2n, Nat.add(len_lea, 35n)), List.length(&2, Word(8n), bs_all),
            Equal.sym(Nat, List.length(&2, Word(8n), bs_all), Nat.add(2n, Nat.add(len_lea, 35n)), elen_all)))
      # Step 1: push rcx; push rdx
      +ersp0: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp, XW.U64.from_nat(0n)) : Word(64n)} =
        Equal.sym(Word(64n), Word.sub(64n, rsp, Word.zero(64n)), rsp, word.sub_zero(64n, rsp))
      +p1 = Ct.step.push_all([1, 2], e, rs, xb, bits, rsp, 0n, ersp0, hsp_al, hsp_hi, hsp_le, ({==}, ({==}, {==})), {==}, (({==}, ({==}, ({==}, ({==}, Unit{}))))), cs, hc1)
      Ct.use_push_all(e, rs, xb, bits, rsp, 0n, [1, 2], p1, CopyArgsOverOk(e, rs, xb, bits, k, base, ctx, Con{v0, rest}),
        +rs1 => +xb1 => hs1 => +erip1 => ersp1 => _ => +hb1 => hsav1 => +er15_1 =>
          +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb1)
          +hsp1_b = spill_args.below_ge(Con{v0, rest}, xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rbp, s0, lim, hbp_al, hbp_hi, hsp_lt_lim, hsf1, hb1, hsp1)
          +hsf1_w = locals_fit.widen(Con{v0, rest}, s0, lim, hsf1)
          # Step 2: Lea.rbp.rcx(s0)
          +hc2_1: Mc.CodeSpan(bs_lea, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs_lea, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2)
          +p2 = step.lea_rbp_rcx(e, rs1, xb1, bits, s0, cs1, hc2_1)
          use_lea_rbp_rcx(e, rs1, xb1, bits, s0, p2, CopyArgsOverOk(e, rs, xb, bits, k, base, ctx, Con{v0, rest}),
            +k_lea => +rs2 => _ => hkle_3 => hs2 => erip2_rel => er2_1_rel => er2_4 => er2_5 => er2_12 => er2_13 => er2_14 => +er2_15 => +hsl2 =>
              +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(len_lea)), rip2, erip2_rel,
                  Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(len_lea)), XE.Regs.rip(rs1), rip1, erip1))
              +er1_5 = Ct.regs15.get(rs1, rs, 5, {==}, {==}, er15_1)
              +er1_15 = Ct.regs15.get(rs1, rs, 15, {==}, {==}, er15_1)
              +er2_1: {XE.Regs.get(rs2, 1) == Iv.SlotAddr(rbp, s0) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.get(rs2, 1), Iv.SlotAddr(XE.Regs.get(rs1, 5), s0), Iv.SlotAddr(rbp, s0), er2_1_rel,
                  Equal.cong(Word(64n), Word(64n), z => Iv.SlotAddr(z, s0), XE.Regs.get(rs1, 5), rbp, er1_5))
              +er2_15_va: {XE.Regs.get(rs2, 15) == St.Data.va() : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), St.Data.va(), er2_15,
                  Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), er1_15, er15))
              # Step 3: lea rdx, [r15+128]
              +hc3_2: Mc.CodeSpan(bs_rdx, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
                (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(bs_rdx, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3)
              +hs3 = step.lea_rdx_over(e, rs2, xb1, bits, er2_15_va, cs1, hc3_2)
              +rip3_r = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(7n))
              +rs3 = XE.Regs.set(XE.Regs.set_rip(rs2, rip3_r), 2, H.W64(256, 128))
              +erip3: {XE.Regs.rip(rs3) == rip3 : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3_r, rip3, Ct.rip.set_rip_set(rs2, rip3_r, 2, H.W64(256, 128), {==}),
                  Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(7n)), XE.Regs.rip(rs2), rip2, erip2))
              # Step 4: mov r11d, u
              +hc4_3: Mc.CodeSpan(bs_imm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
                (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3, erip3) : Mc.CodeSpan(bs_imm, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4)
              +hs4 = Mc.step.imm32(e, rs3, xb1, bits, 11, u, {==}, cs1, hc4_3)
              +rip4_r = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(6n))
              +rs4 = XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 11, H.W64(0, u))
              +erip4: {XE.Regs.rip(rs4) == rip4 : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4_r, rip4, Ct.rip.set_rip_set(rs3, rip4_r, 11, H.W64(0, u), {==}),
                  Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(6n)), XE.Regs.rip(rs3), rip3, erip3))
              +er4_1: {XE.Regs.get(rs4, 1) == Iv.SlotAddr(rbp, s0) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.get(rs4, 1), XE.Regs.get(rs2, 1), Iv.SlotAddr(rbp, s0),
                  copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 1, {==}, {==}, {==}), er2_1)
              +er4_2: {XE.Regs.get(rs4, 2) == H.W64(256, 128) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.get(rs4, 2), XE.Regs.get(rs3, 2), H.W64(256, 128),
                  Ct.get_other.set_rip_set(rs3, rip4_r, 11, H.W64(0, u), 2, {==}, {==}, {==}),
                  St.regs.get.set.eq(XE.Regs.set_rip(rs2, rip3_r), 2, H.W64(256, 128), {==}))
              +er4_11: {XE.Regs.get(rs4, 11) == XW.U64.from_nat(1n+nr) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.get(rs4, 11), H.W64(0, u), XW.U64.from_nat(1n+nr),
                  St.regs.get.set.eq(XE.Regs.set_rip(rs3, rip4_r), 11, H.W64(0, u), {==}),
                  Equal.trans(Word(64n), H.W64(0, u), XW.U64.from_nat(U32.to_nat(u)), XW.U64.from_nat(1n+nr),
                    w64_0.eq_from_nat(u), Equal.cong(Nat, Word(64n), z => XW.U64.from_nat(z), U32.to_nat(u), 1n+nr, Equal.sym(Nat, 1n+nr, U32.to_nat(u), ev1))))
              +hfit64: {N.fits(64n, 1n+nr) == True{} : Bool} =
                (%Equal.sym(Nat, 1n+nr, U32.to_nat(u), ev1) : {N.fits(64n, _) == True{} : Bool};
                 N.fits.more(32n, 32n, U32.to_nat(u), u32.to_nat.fits32(u)))
              # Step 5: copy_over_loop
              +p5 = step.copy_over_loop(rest, v0, e, rs4, xb1, bits, rip4, rbp, s0, 128,
                erip4, er4_1, er4_2, er4_11, hbp_al, hbp_hi, hbp_le, hbss, ({==}, ({==}, {==})), hfit64, hsf1_w, hof1, hsp1_b, cs1, hc5)
              use_copy_over_from(e, rs4, xb1, bits, rip5, 128, Con{v0, rest}, Nat.mul(6n, 1n+nr), p5,
                CopyArgsOverOk(e, rs, xb, bits, k, base, ctx, Con{v0, rest}),
                +rs5 => +xb2 => hs5 => +erip5 => er12_5 => ho_f => hov2 =>
                  use_regs12_copy(rs5, rs4, er12_5, CopyArgsOverOk(e, rs, xb, bits, k, base, ctx, Con{v0, rest}),
                  e5_0 => e5_4 => e5_5 => e5_6 => e5_7 => e5_8 => e5_9 => e5_10 => e5_12 => e5_13 => e5_14 => e5_15 =>
                  +ho2: OverEq(xb1, xb2) = over_from.to_over(xb1, xb2, 128, {==}, ho_f)
                  +cs2 = over.code_same(xb1, xb2, Mc.Env.m0(e), ho2, cs1)
                  +hsav2 = saved_at_12.to_rev(xb1, xb2, rsp, rs, hsp_al, hsp_hi, hsp_le, ho2, hsav1)
                  # Step 6: pop rdx; pop rcx
                  +ersp5: {XE.Regs.get(rs5, 4) == Word.sub(64n, rsp, XW.U64.from_nat(16n)) : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.get(rs5, 4), XE.Regs.get(rs4, 4), Word.sub(64n, rsp, XW.U64.from_nat(16n)), e5_4,
                      Equal.trans(Word(64n), XE.Regs.get(rs4, 4), XE.Regs.get(rs2, 4), Word.sub(64n, rsp, XW.U64.from_nat(16n)),
                        copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 4, {==}, {==}, {==}),
                        Equal.trans(Word(64n), XE.Regs.get(rs2, 4), XE.Regs.get(rs1, 4), Word.sub(64n, rsp, XW.U64.from_nat(16n)), er2_4, ersp1)))
                  +hc6_5: Mc.CodeSpan(bs_pop, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs5)) =
                    (%Equal.sym(Word(64n), XE.Regs.rip(rs5), rip5, erip5) : Mc.CodeSpan(bs_pop, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc6)
                  +p6 = Ct.step.pop_all([2, 1], e, rs5, xb2, bits, rsp, 0n, rs, ersp5, hsp_hi, hsp_le, {==},
                    (({==}, ({==}, ({==}, ({==}, Unit{}))))), hsav2, cs2, hc6_5)
                  Ct.use_pop_all(e, rs5, xb2, bits, rsp, 0n, [2, 1], rs, p6, CopyArgsOverOk(e, rs, xb, bits, k, base, ctx, Con{v0, rest}),
                    +rs6 => hs6 => erip6_rel => ersp6_sub => _ => er15_6 =>
                      use_regs15_pop_21(rs6, rs, rs5, er15_6, CopyArgsOverOk(e, rs, xb, bits, k, base, ctx, Con{v0, rest}),
                      g6_0 => g6_1 => g6_2 => g6_5 => g6_6 => g6_7 => g6_8 => g6_9 => g6_10 => g6_12 => g6_13 => g6_14 => g6_15 =>
                      +erip6: {XE.Regs.rip(rs6) == Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.rip(rs6), Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(2n)),
                          Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), erip6_rel,
                          Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(2n)), rip6,
                            Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
                            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs5), rip5, erip5), erip_tot))
                      +ersp6: {XE.Regs.get(rs6, 4) == rsp : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.get(rs6, 4), Word.sub(64n, rsp, Word.zero(64n)), rsp, ersp6_sub, word.sub_zero(64n, rsp))
                      +e6_5 = Equal.trans(Word(64n), XE.Regs.get(rs6, 5), XE.Regs.get(rs5, 5), rbp, g6_5,
                        Equal.trans(Word(64n), XE.Regs.get(rs5, 5), XE.Regs.get(rs4, 5), rbp, e5_5,
                          Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(rs2, 5), rbp,
                            copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 5, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), rbp, er2_5, er1_5))))
                      +e6_12 = Equal.trans(Word(64n), XE.Regs.get(rs6, 12), XE.Regs.get(rs5, 12), XE.Regs.get(rs, 12), g6_12,
                        Equal.trans(Word(64n), XE.Regs.get(rs5, 12), XE.Regs.get(rs4, 12), XE.Regs.get(rs, 12), e5_12,
                          Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(rs2, 12), XE.Regs.get(rs, 12),
                            copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 12, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), er2_12, Ct.regs15.get(rs1, rs, 12, {==}, {==}, er15_1)))))
                      +e6_13 = Equal.trans(Word(64n), XE.Regs.get(rs6, 13), XE.Regs.get(rs5, 13), XE.Regs.get(rs, 13), g6_13,
                        Equal.trans(Word(64n), XE.Regs.get(rs5, 13), XE.Regs.get(rs4, 13), XE.Regs.get(rs, 13), e5_13,
                          Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(rs2, 13), XE.Regs.get(rs, 13),
                            copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 13, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), er2_13, Ct.regs15.get(rs1, rs, 13, {==}, {==}, er15_1)))))
                      +e6_14 = Equal.trans(Word(64n), XE.Regs.get(rs6, 14), XE.Regs.get(rs5, 14), XE.Regs.get(rs, 14), g6_14,
                        Equal.trans(Word(64n), XE.Regs.get(rs5, 14), XE.Regs.get(rs4, 14), XE.Regs.get(rs, 14), e5_14,
                          Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(rs2, 14), XE.Regs.get(rs, 14),
                            copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 14, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), er2_14, Ct.regs15.get(rs1, rs, 14, {==}, {==}, er15_1)))))
                      +e6_15 = Equal.trans(Word(64n), XE.Regs.get(rs6, 15), XE.Regs.get(rs5, 15), XE.Regs.get(rs, 15), g6_15,
                        Equal.trans(Word(64n), XE.Regs.get(rs5, 15), XE.Regs.get(rs4, 15), XE.Regs.get(rs, 15), e5_15,
                          Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(rs2, 15), XE.Regs.get(rs, 15),
                            copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 15, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), er2_15, er1_15))))
                      # SlotRegsEx(rs, rs6, 3)
                      +s6_0 = Equal.trans(Word(64n), XE.Regs.get(rs6, 0), XE.Regs.get(rs5, 0), XE.Regs.get(rs, 0), g6_0,
                        Equal.trans(Word(64n), XE.Regs.get(rs5, 0), XE.Regs.get(rs4, 0), XE.Regs.get(rs, 0), e5_0,
                          Equal.trans(Word(64n), XE.Regs.get(rs4, 0), XE.Regs.get(rs2, 0), XE.Regs.get(rs, 0),
                            copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 0, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs2, 0), XE.Regs.get(rs1, 0), XE.Regs.get(rs, 0),
                              Op.slot_regs_ex.get(rs1, rs2, 1, 0, {==}, {==}, hsl2), Ct.regs15.get(rs1, rs, 0, {==}, {==}, er15_1)))))
                      +s6_1 = g6_1
                      +s6_2 = g6_2
                      +s6_6 = Equal.trans(Word(64n), XE.Regs.get(rs6, 6), XE.Regs.get(rs5, 6), XE.Regs.get(rs, 6), g6_6,
                        Equal.trans(Word(64n), XE.Regs.get(rs5, 6), XE.Regs.get(rs4, 6), XE.Regs.get(rs, 6), e5_6,
                          Equal.trans(Word(64n), XE.Regs.get(rs4, 6), XE.Regs.get(rs2, 6), XE.Regs.get(rs, 6),
                            copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 6, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs2, 6), XE.Regs.get(rs1, 6), XE.Regs.get(rs, 6),
                              Op.slot_regs_ex.get(rs1, rs2, 1, 3, {==}, {==}, hsl2), Ct.regs15.get(rs1, rs, 6, {==}, {==}, er15_1)))))
                      +s6_7 = Equal.trans(Word(64n), XE.Regs.get(rs6, 7), XE.Regs.get(rs5, 7), XE.Regs.get(rs, 7), g6_7,
                        Equal.trans(Word(64n), XE.Regs.get(rs5, 7), XE.Regs.get(rs4, 7), XE.Regs.get(rs, 7), e5_7,
                          Equal.trans(Word(64n), XE.Regs.get(rs4, 7), XE.Regs.get(rs2, 7), XE.Regs.get(rs, 7),
                            copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 7, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs2, 7), XE.Regs.get(rs1, 7), XE.Regs.get(rs, 7),
                              Op.slot_regs_ex.get(rs1, rs2, 1, 4, {==}, {==}, hsl2), Ct.regs15.get(rs1, rs, 7, {==}, {==}, er15_1)))))
                      +s6_8 = Equal.trans(Word(64n), XE.Regs.get(rs6, 8), XE.Regs.get(rs5, 8), XE.Regs.get(rs, 8), g6_8,
                        Equal.trans(Word(64n), XE.Regs.get(rs5, 8), XE.Regs.get(rs4, 8), XE.Regs.get(rs, 8), e5_8,
                          Equal.trans(Word(64n), XE.Regs.get(rs4, 8), XE.Regs.get(rs2, 8), XE.Regs.get(rs, 8),
                            copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 8, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs2, 8), XE.Regs.get(rs1, 8), XE.Regs.get(rs, 8),
                              Op.slot_regs_ex.get(rs1, rs2, 1, 5, {==}, {==}, hsl2), Ct.regs15.get(rs1, rs, 8, {==}, {==}, er15_1)))))
                      +s6_9 = Equal.trans(Word(64n), XE.Regs.get(rs6, 9), XE.Regs.get(rs5, 9), XE.Regs.get(rs, 9), g6_9,
                        Equal.trans(Word(64n), XE.Regs.get(rs5, 9), XE.Regs.get(rs4, 9), XE.Regs.get(rs, 9), e5_9,
                          Equal.trans(Word(64n), XE.Regs.get(rs4, 9), XE.Regs.get(rs2, 9), XE.Regs.get(rs, 9),
                            copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 9, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs2, 9), XE.Regs.get(rs1, 9), XE.Regs.get(rs, 9),
                              Op.slot_regs_ex.get(rs1, rs2, 1, 6, {==}, {==}, hsl2), Ct.regs15.get(rs1, rs, 9, {==}, {==}, er15_1)))))
                      +s6_10 = Equal.trans(Word(64n), XE.Regs.get(rs6, 10), XE.Regs.get(rs5, 10), XE.Regs.get(rs, 10), g6_10,
                        Equal.trans(Word(64n), XE.Regs.get(rs5, 10), XE.Regs.get(rs4, 10), XE.Regs.get(rs, 10), e5_10,
                          Equal.trans(Word(64n), XE.Regs.get(rs4, 10), XE.Regs.get(rs2, 10), XE.Regs.get(rs, 10),
                            copy_args_over.keep_mid(rs2, rs3, rs4, rip3_r, rip4_r, u, {==}, {==}, 10, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs2, 10), XE.Regs.get(rs1, 10), XE.Regs.get(rs, 10),
                              Op.slot_regs_ex.get(rs1, rs2, 1, 7, {==}, {==}, hsl2), Ct.regs15.get(rs1, rs, 10, {==}, {==}, er15_1)))))
                      # Combine steps: 2 + (k_lea + (1 + (1 + (6*(1+nr) + 2)))) = (6 + k_lea) + 6*(1+nr) <= 9 + 6*(1+nr)
                      +klp = Nat.mul(6n, 1n+nr)
                      +hs_3456 = XSt.steps.trans(1n, Nat.add(1n, Nat.add(klp, 2n)), Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(e, rs3, xb1, bits), Mc.StateOf(e, rs6, xb2, bits), hs3,
                        XSt.steps.trans(1n, Nat.add(klp, 2n), Mc.StateOf(e, rs3, xb1, bits), Mc.StateOf(e, rs4, xb1, bits), Mc.StateOf(e, rs6, xb2, bits), hs4,
                          XSt.steps.trans(klp, 2n, Mc.StateOf(e, rs4, xb1, bits), Mc.StateOf(e, rs5, xb2, bits), Mc.StateOf(e, rs6, xb2, bits), hs5, hs6)))
                      +hs_all_raw = XSt.steps.trans(2n, Nat.add(k_lea, Nat.add(1n, Nat.add(1n, Nat.add(klp, 2n)))),
                        Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb1, bits), Mc.StateOf(e, rs6, xb2, bits), hs1,
                        XSt.steps.trans(k_lea, Nat.add(1n, Nat.add(1n, Nat.add(klp, 2n))),
                          Mc.StateOf(e, rs1, xb1, bits), Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(e, rs6, xb2, bits), hs2, hs_3456))
                      +ktot = Nat.add(Nat.add(6n, k_lea), klp)
                      +ek_tot: {Nat.add(2n, Nat.add(k_lea, Nat.add(1n, Nat.add(1n, Nat.add(klp, 2n))))) == ktot : Nat} =
                        Equal.trans(Nat, Nat.add(2n, Nat.add(k_lea, Nat.add(2n, Nat.add(klp, 2n)))),
                          Nat.add(2n, Nat.add(k_lea, Nat.add(4n, klp))), ktot,
                          Equal.cong(Nat, Nat, z => Nat.add(2n, Nat.add(k_lea, z)), Nat.add(2n, Nat.add(klp, 2n)), Nat.add(4n, klp),
                            Equal.trans(Nat, Nat.add(2n, Nat.add(klp, 2n)), Nat.add(2n, Nat.add(2n, klp)), Nat.add(4n, klp),
                              Equal.cong(Nat, Nat, z => Nat.add(2n, z), Nat.add(klp, 2n), Nat.add(2n, klp), K.add.comm(klp, 2n)),
                              Equal.sym(Nat, Nat.add(4n, klp), Nat.add(2n, Nat.add(2n, klp)), K.add.assoc(2n, 2n, klp)))),
                          Equal.trans(Nat, Nat.add(2n, Nat.add(k_lea, Nat.add(4n, klp))), Nat.add(2n, Nat.add(Nat.add(k_lea, 4n), klp)), ktot,
                            Equal.cong(Nat, Nat, z => Nat.add(2n, z), Nat.add(k_lea, Nat.add(4n, klp)), Nat.add(Nat.add(k_lea, 4n), klp),
                              Equal.sym(Nat, Nat.add(Nat.add(k_lea, 4n), klp), Nat.add(k_lea, Nat.add(4n, klp)), K.add.assoc(k_lea, 4n, klp))),
                            Equal.trans(Nat, Nat.add(2n, Nat.add(Nat.add(k_lea, 4n), klp)), Nat.add(Nat.add(2n, Nat.add(k_lea, 4n)), klp), ktot,
                              Equal.sym(Nat, Nat.add(Nat.add(2n, Nat.add(k_lea, 4n)), klp), Nat.add(2n, Nat.add(Nat.add(k_lea, 4n), klp)), K.add.assoc(2n, Nat.add(k_lea, 4n), klp)),
                              Equal.cong(Nat, Nat, z => Nat.add(z, klp), Nat.add(2n, Nat.add(k_lea, 4n)), Nat.add(6n, k_lea),
                                Equal.trans(Nat, Nat.add(2n, Nat.add(k_lea, 4n)), Nat.add(2n, Nat.add(4n, k_lea)), Nat.add(6n, k_lea),
                                  Equal.cong(Nat, Nat, z => Nat.add(2n, z), Nat.add(k_lea, 4n), Nat.add(4n, k_lea), K.add.comm(k_lea, 4n)),
                                  Equal.sym(Nat, Nat.add(6n, k_lea), Nat.add(2n, Nat.add(4n, k_lea)), K.add.assoc(2n, 4n, k_lea)))))))
                      +hs_all: XSt.Steps(ktot, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs6, xb2, bits)) =
                        (%ek_tot : XSt.Steps(_, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs6, xb2, bits)); hs_all_raw)
                      +hbound: {Nat.is_le(ktot, Nat.add(9n, klp)) == True{} : Bool} =
                        nat.le.add_l_step(Nat.add(6n, k_lea), 9n, klp, hkle_3)
                      (ktot, (rs6, (xb1, (xb2, (hbound, (hs_all, (erip6, (hb1, (ho2, (hov2,
                        (ersp6, (e6_5, (e6_12, (e6_13, (e6_14, (e6_15, (s6_0, (s6_1, (s6_2, (s6_6, (s6_7, (s6_8, (s6_9, s6_10)))))))))))))))))))))))))))))

def step.copy_args_over(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +k: U32, +base: U32, +ctx: Ob.Ctx, +lim: U32, over_vs: List<&2, Sx.Wasm.Value>,
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28673) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hsp_lt_lim: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +evlen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hs_fit: Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  CopyArgsOverOk(e, rs, xb, bits, k, base, ctx, over_vs):
  step.copy_args_over.if(U32.is_lt(8, k), e, rs, xb, bits, k, base, ctx, lim, over_vs, {==}, er15, hsp_al, hsp_hi, hsp_le, hbp_al, hbp_hi, hbp_le, hbss, hsp_lt_lim, evlen, hs_fit, hov_fit, hsp, cs, hc)

# 3B.2. Shift.args & Shift.if
# ---------------------------

def u32.lt8.elim.go(P: U32 -> Type, b0: Bool, b1: Bool, b2: Bool, b3: Bool,
  p0: P(0), p1: P(1), p2: P(2), p3: P(3), p4: P(4), p5: P(5), p6: P(6), p7: P(7),
  hr: {U32.is_lt(Dc.Reg4(b0, b1, b2, b3), 8) == True{} : Bool}) -> P(Dc.Reg4(b0, b1, b2, b3)):
  match b0 b1 b2 b3 hr:
    case False{} False{} False{} False{} _: p0
    case True{}  False{} False{} False{} _: p1
    case False{} True{}  False{} False{} _: p2
    case True{}  True{}  False{} False{} _: p3
    case False{} False{} True{}  False{} _: p4
    case True{}  False{} True{}  False{} _: p5
    case False{} True{}  True{}  False{} _: p6
    case True{}  True{}  True{}  False{} _: p7
    case False{} False{} False{} True{}  hf: K.ff(P(8), hf)
    case True{}  False{} False{} True{}  hf: K.ff(P(9), hf)
    case False{} True{}  False{} True{}  hf: K.ff(P(10), hf)
    case True{}  True{}  False{} True{}  hf: K.ff(P(11), hf)
    case False{} False{} True{}  True{}  hf: K.ff(P(12), hf)
    case True{}  False{} True{}  True{}  hf: K.ff(P(13), hf)
    case False{} True{}  True{}  True{}  hf: K.ff(P(14), hf)
    case True{}  True{}  True{}  True{}  hf: K.ff(P(15), hf)

def u32.lt8.elim(P: U32 -> Type, +r: U32, +hr: {U32.is_lt(r, 8) == True{} : Bool},
  p0: P(0), p1: P(1), p2: P(2), p3: P(3), p4: P(4), p5: P(5), p6: P(6), p7: P(7)) -> P(r):
  Dc.reg.elim(u => {U32.is_lt(u, 8) == True{} : Bool} -> P(u), r,
    u32.lt_le(r, 8, 16, hr, {==}),
    b0 => b1 => b2 => b3 => h => u32.lt8.elim.go(P, b0, b1, b2, b3, p0, p1, p2, p3, p4, p5, p6, p7, h))(hr)

def u32.le8.elim.go(P: U32 -> Type, b0: Bool, b1: Bool, b2: Bool, b3: Bool,
  p0: P(0), p1: P(1), p2: P(2), p3: P(3), p4: P(4), p5: P(5), p6: P(6), p7: P(7), p8: P(8),
  hr: {U32.is_le(Dc.Reg4(b0, b1, b2, b3), 8) == True{} : Bool}) -> P(Dc.Reg4(b0, b1, b2, b3)):
  match b0 b1 b2 b3 hr:
    case False{} False{} False{} False{} _: p0
    case True{}  False{} False{} False{} _: p1
    case False{} True{}  False{} False{} _: p2
    case True{}  True{}  False{} False{} _: p3
    case False{} False{} True{}  False{} _: p4
    case True{}  False{} True{}  False{} _: p5
    case False{} True{}  True{}  False{} _: p6
    case True{}  True{}  True{}  False{} _: p7
    case False{} False{} False{} True{}  _: p8
    case True{}  False{} False{} True{}  hf: K.ff(P(9), hf)
    case False{} True{}  False{} True{}  hf: K.ff(P(10), hf)
    case True{}  True{}  False{} True{}  hf: K.ff(P(11), hf)
    case False{} False{} True{}  True{}  hf: K.ff(P(12), hf)
    case True{}  False{} True{}  True{}  hf: K.ff(P(13), hf)
    case False{} True{}  True{}  True{}  hf: K.ff(P(14), hf)
    case True{}  True{}  True{}  True{}  hf: K.ff(P(15), hf)

def u32.le8.elim(P: U32 -> Type, +r: U32, +hr: {U32.is_le(r, 8) == True{} : Bool},
  p0: P(0), p1: P(1), p2: P(2), p3: P(3), p4: P(4), p5: P(5), p6: P(6), p7: P(7), p8: P(8)) -> P(r):
  Dc.reg.elim(u => {U32.is_le(u, 8) == True{} : Bool} -> P(u), r,
    Q.le.lt.trans(r, 8, 16, hr, {==}),
    b0 => b1 => b2 => b3 => h => u32.le8.elim.go(P, b0, b1, b2, b3, p0, p1, p2, p3, p4, p5, p6, p7, p8, h))(hr)

def slot_reg.ne4(i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}) -> {U32.is_eq(Ob.Slot.reg(i), 4) == False{} : Bool}:
  u32.lt8.elim(u => {U32.is_eq(Ob.Slot.reg(u), 4) == False{} : Bool}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def slot_reg.ne5(i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}) -> {U32.is_eq(Ob.Slot.reg(i), 5) == False{} : Bool}:
  u32.lt8.elim(u => {U32.is_eq(Ob.Slot.reg(u), 5) == False{} : Bool}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def slot_reg.ne11(i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}) -> {U32.is_eq(Ob.Slot.reg(i), 11) == False{} : Bool}:
  u32.lt8.elim(u => {U32.is_eq(Ob.Slot.reg(u), 11) == False{} : Bool}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def slot_reg.ne12(i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}) -> {U32.is_eq(Ob.Slot.reg(i), 12) == False{} : Bool}:
  u32.lt8.elim(u => {U32.is_eq(Ob.Slot.reg(u), 12) == False{} : Bool}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def slot_reg.ne13(i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}) -> {U32.is_eq(Ob.Slot.reg(i), 13) == False{} : Bool}:
  u32.lt8.elim(u => {U32.is_eq(Ob.Slot.reg(u), 13) == False{} : Bool}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def slot_reg.ne14(i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}) -> {U32.is_eq(Ob.Slot.reg(i), 14) == False{} : Bool}:
  u32.lt8.elim(u => {U32.is_eq(Ob.Slot.reg(u), 14) == False{} : Bool}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def slot_reg.ne15(i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}) -> {U32.is_eq(Ob.Slot.reg(i), 15) == False{} : Bool}:
  u32.lt8.elim(u => {U32.is_eq(Ob.Slot.reg(u), 15) == False{} : Bool}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def Slot.inv(+r: U32) -> U32:
  Ob.If.u32(U32.is_eq(r, 0), _ => 0,
    _ => Ob.If.u32(U32.is_eq(r, 1), _ => 1,
      _ => Ob.If.u32(U32.is_eq(r, 2), _ => 2,
        _ => Ob.If.u32(U32.is_eq(r, 6), _ => 3,
          _ => Ob.If.u32(U32.is_eq(r, 7), _ => 4,
            _ => Ob.If.u32(U32.is_eq(r, 8), _ => 5,
              _ => Ob.If.u32(U32.is_eq(r, 9), _ => 6, _ => 7)))))))

def slot_reg.inv(i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}) -> {Slot.inv(Ob.Slot.reg(i)) == i : U32}:
  u32.lt8.elim(u => {Slot.inv(Ob.Slot.reg(u)) == u : U32}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def slot_reg.ne_of_ne.go(eq: Bool, +i: U32, +j: U32, +hi: {U32.is_lt(i, 8) == True{} : Bool}, +hj: {U32.is_lt(j, 8) == True{} : Bool},
  +hne: {U32.is_eq(i, j) == False{} : Bool}, heq: {U32.is_eq(Ob.Slot.reg(i), Ob.Slot.reg(j)) == eq : Bool}) -> {eq == False{} : Bool}:
  match eq heq:
    case False{} _: {==}
    case True{} ht:
      +er: {Ob.Slot.reg(i) == Ob.Slot.reg(j) : U32} = Q.eq.of(Ob.Slot.reg(i), Ob.Slot.reg(j), ht)
      +eij: {i == j : U32} =
        Equal.trans(U32, i, Slot.inv(Ob.Slot.reg(i)), j,
          Equal.sym(U32, Slot.inv(Ob.Slot.reg(i)), i, slot_reg.inv(i, hi)),
          Equal.trans(U32, Slot.inv(Ob.Slot.reg(i)), Slot.inv(Ob.Slot.reg(j)), j,
            Equal.cong(U32, U32, z => Slot.inv(z), Ob.Slot.reg(i), Ob.Slot.reg(j), er), slot_reg.inv(j, hj)))
      K.ff({True{} == False{} : Bool},
        Equal.trans(Bool, False{}, U32.is_eq(i, j), True{}, Equal.sym(Bool, U32.is_eq(i, j), False{}, hne),
          (%Equal.sym(U32, i, j, eij) : {U32.is_eq(_, j) == True{} : Bool}; Q.eq.same(j))))

def slot_reg.ne_of_lt(+i: U32, +j: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}, hj: {U32.is_lt(j, 8) == True{} : Bool},
  hlt: {U32.is_lt(i, j) == True{} : Bool}) -> {U32.is_eq(Ob.Slot.reg(i), Ob.Slot.reg(j)) == False{} : Bool}:
  slot_reg.ne_of_ne.go(U32.is_eq(Ob.Slot.reg(i), Ob.Slot.reg(j)), i, j, hi, hj, Q.lt.ne(i, j, hlt), {==})

def u32.add_inc_l(a: U32, b: U32) -> {U32.add(U32.inc(a), b) == U32.inc(U32.add(a, b)) : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.add(32n, Word.inc(32n, wa), wb), Word.inc(32n, Word.add(32n, wa, wb)), N.inc.add(32n, wa, wb))

def u32.lt_base_add_step(+base: U32, +j: U32, +lim: U32,
  hj_lt: {U32.is_lt(j, U32.add(base, j)) == True{} : Bool},
  +hbl: {U32.is_lt(U32.add(base, j), lim) == True{} : Bool},
  +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool}) ->
  K.P2({U32.is_lt(U32.inc(j), U32.add(base, U32.inc(j))) == True{} : Bool},
       {U32.is_lt(U32.add(base, U32.inc(j)), U32.inc(lim)) == True{} : Bool}):
  +einc: {U32.add(base, U32.inc(j)) == U32.inc(U32.add(base, j)) : U32} =
    Equal.sym(U32, U32.inc(U32.add(base, j)), U32.add(base, U32.inc(j)),
      Equal.trans(U32, U32.inc(U32.add(base, j)), U32.add(U32.inc(base), j), U32.add(base, U32.inc(j)),
        Equal.sym(U32, U32.add(U32.inc(base), j), U32.inc(U32.add(base, j)), u32.add_inc_l(base, j)),
        u32.add.inc_l_r(base, j)))
  +hlt_max: {U32.is_lt(U32.add(base, j), 4294967295) == True{} : Bool} = Q.lt.trans(U32.add(base, j), lim, 4294967295, hbl, hlim)
  ((%Equal.sym(U32, U32.add(base, U32.inc(j)), U32.inc(U32.add(base, j)), einc) : {U32.is_lt(U32.inc(j), _) == True{} : Bool};
    XMm.u32.lt.inc_lt(j, U32.add(base, j), hj_lt, hlt_max)),
   (%Equal.sym(U32, U32.add(base, U32.inc(j)), U32.inc(U32.add(base, j)), einc) : {U32.is_lt(_, U32.inc(lim)) == True{} : Bool};
    XMm.u32.lt.inc_lt(U32.add(base, j), lim, hbl, hlim)))

def u32.lt_base_add(+base: U32, j: U32,
  hpos: {U32.is_lt(0, base) == True{} : Bool},
  hlt2g: {U32.is_lt(base, 2147483648) == True{} : Bool},
  hj8: {U32.is_lt(j, 8) == True{} : Bool}) -> {U32.is_lt(j, U32.add(base, j)) == True{} : Bool}:
  +e0: {U32.add(base, 0) == base : U32} = H.u32.add.zero(base)
  +h0: {U32.is_lt(0, U32.add(base, 0)) == True{} : Bool} = (%Equal.sym(U32, U32.add(base, 0), base, e0) : {U32.is_lt(0, _) == True{} : Bool}; hpos)
  +b0: {U32.is_lt(U32.add(base, 0), 2147483648) == True{} : Bool} = (%Equal.sym(U32, U32.add(base, 0), base, e0) : {U32.is_lt(_, 2147483648) == True{} : Bool}; hlt2g)
  +p1 = u32.lt_base_add_step(base, 0, 2147483648, h0, b0, {==})
  +h1 = K.p2.fst({U32.is_lt(1, U32.add(base, 1)) == True{} : Bool}, {U32.is_lt(U32.add(base, 1), 2147483649) == True{} : Bool}, p1)
  +b1 = K.p2.snd({U32.is_lt(1, U32.add(base, 1)) == True{} : Bool}, {U32.is_lt(U32.add(base, 1), 2147483649) == True{} : Bool}, p1)
  +p2 = u32.lt_base_add_step(base, 1, 2147483649, h1, b1, {==})
  +h2 = K.p2.fst({U32.is_lt(2, U32.add(base, 2)) == True{} : Bool}, {U32.is_lt(U32.add(base, 2), 2147483650) == True{} : Bool}, p2)
  +b2 = K.p2.snd({U32.is_lt(2, U32.add(base, 2)) == True{} : Bool}, {U32.is_lt(U32.add(base, 2), 2147483650) == True{} : Bool}, p2)
  +p3 = u32.lt_base_add_step(base, 2, 2147483650, h2, b2, {==})
  +h3 = K.p2.fst({U32.is_lt(3, U32.add(base, 3)) == True{} : Bool}, {U32.is_lt(U32.add(base, 3), 2147483651) == True{} : Bool}, p3)
  +b3 = K.p2.snd({U32.is_lt(3, U32.add(base, 3)) == True{} : Bool}, {U32.is_lt(U32.add(base, 3), 2147483651) == True{} : Bool}, p3)
  +p4 = u32.lt_base_add_step(base, 3, 2147483651, h3, b3, {==})
  +h4 = K.p2.fst({U32.is_lt(4, U32.add(base, 4)) == True{} : Bool}, {U32.is_lt(U32.add(base, 4), 2147483652) == True{} : Bool}, p4)
  +b4 = K.p2.snd({U32.is_lt(4, U32.add(base, 4)) == True{} : Bool}, {U32.is_lt(U32.add(base, 4), 2147483652) == True{} : Bool}, p4)
  +p5 = u32.lt_base_add_step(base, 4, 2147483652, h4, b4, {==})
  +h5 = K.p2.fst({U32.is_lt(5, U32.add(base, 5)) == True{} : Bool}, {U32.is_lt(U32.add(base, 5), 2147483653) == True{} : Bool}, p5)
  +b5 = K.p2.snd({U32.is_lt(5, U32.add(base, 5)) == True{} : Bool}, {U32.is_lt(U32.add(base, 5), 2147483653) == True{} : Bool}, p5)
  +p6 = u32.lt_base_add_step(base, 5, 2147483653, h5, b5, {==})
  +h6 = K.p2.fst({U32.is_lt(6, U32.add(base, 6)) == True{} : Bool}, {U32.is_lt(U32.add(base, 6), 2147483654) == True{} : Bool}, p6)
  +b6 = K.p2.snd({U32.is_lt(6, U32.add(base, 6)) == True{} : Bool}, {U32.is_lt(U32.add(base, 6), 2147483654) == True{} : Bool}, p6)
  +p7 = u32.lt_base_add_step(base, 6, 2147483654, h6, b6, {==})
  +h7 = K.p2.fst({U32.is_lt(7, U32.add(base, 7)) == True{} : Bool}, {U32.is_lt(U32.add(base, 7), 2147483655) == True{} : Bool}, p7)
  u32.lt8.elim(u => {U32.is_lt(u, U32.add(base, u)) == True{} : Bool}, j, hj8, h0, h1, h2, h3, h4, h5, h6, h7)

def slot_val.set_reg_ne.if(in_reg: Bool, +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +d: U32, +dst: U32, +rip1: Word(64n), +val: Word(64n),
  +ein: {U32.is_lt(d, 8) == in_reg : Bool},
  +hdst16: {U32.is_lt(dst, 16) == True{} : Bool},
  hne: {U32.is_lt(d, 8) == True{} : Bool} -> {U32.is_eq(dst, Ob.Slot.reg(d)) == False{} : Bool}) ->
  {Iv.SlotVal(XE.Regs.set(XE.Regs.set_rip(rs, rip1), dst, val), xb, rbp, ctx, d) == Iv.SlotVal(rs, xb, rbp, ctx, d) : Word(64n)}:
  match in_reg ein:
    case True{} +hlt8:
      %Equal.sym(Bool, U32.is_lt(d, 8), True{}, hlt8) :
        {Bool.pick(Word(64n), _, XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip1), dst, val), Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      Ct.get_other.set_rip_set(rs, rip1, dst, val, Ob.Slot.reg(d), hdst16, slot_reg.lt16(d, hlt8), hne(hlt8))
    case False{} hge8:
      %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hge8) :
        {Bool.pick(Word(64n), _, XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip1), dst, val), Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      {==}

def ShiftArgs(+rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +base: U32, +i: U32, vs: List<&2, Sx.Wasm.Value>) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{v, rest}:
      K.P2({Iv.SlotVal(rs, xb, rbp, ctx, U32.add(base, i)) == St.Val64(v) : Word(64n)},
           ShiftArgs(rs, xb, rbp, ctx, base, U32.inc(i), rest))

def shift_args.set_lt(vs: List<&2, Sx.Wasm.Value>, +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +base: U32, +i0: U32, +j: U32, +rip1: Word(64n), +val: Word(64n),
  +hpos: {U32.is_lt(0, base) == True{} : Bool}, +hlt2g: {U32.is_lt(base, 2147483648) == True{} : Bool},
  +hi0_8: {U32.is_lt(i0, 8) == True{} : Bool}, +hi0_lt: {U32.is_lt(i0, j) == True{} : Bool},
  hfit: Op.LocalsFit(j, vs, 8), hsa: ShiftArgs(rs, xb, rbp, ctx, base, j, vs)) ->
  ShiftArgs(XE.Regs.set(XE.Regs.set_rip(rs, rip1), Ob.Slot.reg(i0), val), xb, rbp, ctx, base, j, vs):
  match vs hfit hsa:
    case Nil{} _ _: Unit{}
    case Con{+v, +rest} pf pa:
      (+hj8, pf_r) = pf
      (h0, pa_r) = pa
      +d = U32.add(base, j)
      +hlt_d: {U32.is_lt(i0, d) == True{} : Bool} = Q.lt.trans(i0, j, d, hi0_lt, u32.lt_base_add(base, j, hpos, hlt2g, hj8))
      +e0 = Equal.trans(Word(64n), Iv.SlotVal(XE.Regs.set(XE.Regs.set_rip(rs, rip1), Ob.Slot.reg(i0), val), xb, rbp, ctx, d),
        Iv.SlotVal(rs, xb, rbp, ctx, d), St.Val64(v),
        slot_val.set_reg_ne.if(U32.is_lt(d, 8), rs, xb, rbp, ctx, d, Ob.Slot.reg(i0), rip1, val, {==}, slot_reg.lt16(i0, hi0_8),
          hd8 => slot_reg.ne_of_lt(i0, d, hi0_8, hd8, hlt_d)), h0)
      +hi0_lt_inc: {U32.is_lt(i0, U32.inc(j)) == True{} : Bool} =
        Q.lt.trans(i0, j, U32.inc(j), hi0_lt, XMm.u32.lt.inc(j, Q.lt.trans(j, 8, 4294967295, hj8, {==})))
      (e0, shift_args.set_lt(rest, rs, xb, rbp, ctx, base, i0, U32.inc(j), rip1, val, hpos, hlt2g, hi0_8, hi0_lt_inc, pf_r, pa_r))

def RegAt(+rs2: XE.Regs, +rs0: XE.Regs, +sn: U32, +k: U32) -> Data:
  Bool.pick(Data, U32.is_lt(k, sn), {XE.Regs.get(rs2, Ob.Slot.reg(k)) == XE.Regs.get(rs0, Ob.Slot.reg(k)) : Word(64n)}, Unit)

def RegsPrefix(+rs2: XE.Regs, +rs0: XE.Regs, +sn: U32) -> Data:
  K.P2(RegAt(rs2, rs0, sn, 0),
  K.P2(RegAt(rs2, rs0, sn, 1),
  K.P2(RegAt(rs2, rs0, sn, 2),
  K.P2(RegAt(rs2, rs0, sn, 3),
  K.P2(RegAt(rs2, rs0, sn, 4),
  K.P2(RegAt(rs2, rs0, sn, 5),
  K.P2(RegAt(rs2, rs0, sn, 6),
       RegAt(rs2, rs0, sn, 7))))))))

def reg_at.refl.go(b: Bool, +rs: XE.Regs, +sn: U32, +k: U32, eb: {U32.is_lt(k, sn) == b : Bool}) -> RegAt(rs, rs, sn, k):
  match b eb:
    case True{} ht:
      %Equal.sym(Bool, U32.is_lt(k, sn), True{}, ht) : Bool.pick(Data, _, {XE.Regs.get(rs, Ob.Slot.reg(k)) == XE.Regs.get(rs, Ob.Slot.reg(k)) : Word(64n)}, Unit)
      {==}
    case False{} hf:
      %Equal.sym(Bool, U32.is_lt(k, sn), False{}, hf) : Bool.pick(Data, _, {XE.Regs.get(rs, Ob.Slot.reg(k)) == XE.Regs.get(rs, Ob.Slot.reg(k)) : Word(64n)}, Unit)
      Unit{}

def regs_prefix.refl(+rs: XE.Regs, +sn: U32) -> RegsPrefix(rs, rs, sn):
  (reg_at.refl.go(U32.is_lt(0, sn), rs, sn, 0, {==}),
  (reg_at.refl.go(U32.is_lt(1, sn), rs, sn, 1, {==}),
  (reg_at.refl.go(U32.is_lt(2, sn), rs, sn, 2, {==}),
  (reg_at.refl.go(U32.is_lt(3, sn), rs, sn, 3, {==}),
  (reg_at.refl.go(U32.is_lt(4, sn), rs, sn, 4, {==}),
  (reg_at.refl.go(U32.is_lt(5, sn), rs, sn, 5, {==}),
  (reg_at.refl.go(U32.is_lt(6, sn), rs, sn, 6, {==}),
   reg_at.refl.go(U32.is_lt(7, sn), rs, sn, 7, {==}))))))))

def reg_at.get(+rs2: XE.Regs, +rs0: XE.Regs, +sn: U32, +k: U32,
  hk: {U32.is_lt(k, sn) == True{} : Bool}, h: RegAt(rs2, rs0, sn, k)) ->
  {XE.Regs.get(rs2, Ob.Slot.reg(k)) == XE.Regs.get(rs0, Ob.Slot.reg(k)) : Word(64n)}:
  (%hk : Bool.pick(Data, _, {XE.Regs.get(rs2, Ob.Slot.reg(k)) == XE.Regs.get(rs0, Ob.Slot.reg(k)) : Word(64n)}, Unit); h)

def regs_prefix.get(+rs2: XE.Regs, +rs0: XE.Regs, +sn: U32, j: U32,
  hj_lt: {U32.is_lt(j, sn) == True{} : Bool}, hj8: {U32.is_lt(j, 8) == True{} : Bool},
  hp: RegsPrefix(rs2, rs0, sn)) ->
  {XE.Regs.get(rs2, Ob.Slot.reg(j)) == XE.Regs.get(rs0, Ob.Slot.reg(j)) : Word(64n)}:
  (p0, (p1, (p2, (p3, (p4, (p5, (p6, p7))))))) = hp
  u32.lt8.elim(u => {U32.is_lt(u, sn) == True{} : Bool} -> {XE.Regs.get(rs2, Ob.Slot.reg(u)) == XE.Regs.get(rs0, Ob.Slot.reg(u)) : Word(64n)},
    j, hj8,
    h => reg_at.get(rs2, rs0, sn, 0, h, p0),
    h => reg_at.get(rs2, rs0, sn, 1, h, p1),
    h => reg_at.get(rs2, rs0, sn, 2, h, p2),
    h => reg_at.get(rs2, rs0, sn, 3, h, p3),
    h => reg_at.get(rs2, rs0, sn, 4, h, p4),
    h => reg_at.get(rs2, rs0, sn, 5, h, p5),
    h => reg_at.get(rs2, rs0, sn, 6, h, p6),
    h => reg_at.get(rs2, rs0, sn, 7, h, p7))(hj_lt)

def reg_at.step.go(b: Bool, +rs2: XE.Regs, +rs1: XE.Regs, +rs: XE.Regs, +i: U32, +k: U32,
  +rip1: Word(64n), +val: Word(64n),
  +hi8: {U32.is_lt(i, 8) == True{} : Bool}, +hk8: {U32.is_lt(k, 8) == True{} : Bool},
  +ers1: {rs1 == XE.Regs.set(XE.Regs.set_rip(rs, rip1), Ob.Slot.reg(i), val) : XE.Regs},
  +eb: {U32.is_lt(k, i) == b : Bool}, hp: RegAt(rs2, rs1, U32.inc(i), k)) -> RegAt(rs2, rs, i, k):
  match b eb:
    case False{} hf:
      %Equal.sym(Bool, U32.is_lt(k, i), False{}, hf) : Bool.pick(Data, _, {XE.Regs.get(rs2, Ob.Slot.reg(k)) == XE.Regs.get(rs, Ob.Slot.reg(k)) : Word(64n)}, Unit)
      Unit{}
    case True{} ht:
      +hlt_inc: {U32.is_lt(k, U32.inc(i)) == True{} : Bool} =
        Q.lt.trans(k, i, U32.inc(i), ht, XMm.u32.lt.inc(i, Q.lt.trans(i, 8, 4294967295, hi8, {==})))
      +e21 = reg_at.get(rs2, rs1, U32.inc(i), k, hlt_inc, hp)
      +e10: {XE.Regs.get(rs1, Ob.Slot.reg(k)) == XE.Regs.get(rs, Ob.Slot.reg(k)) : Word(64n)} =
        (%Equal.sym(XE.Regs, rs1, XE.Regs.set(XE.Regs.set_rip(rs, rip1), Ob.Slot.reg(i), val), ers1) : {XE.Regs.get(_, Ob.Slot.reg(k)) == XE.Regs.get(rs, Ob.Slot.reg(k)) : Word(64n)};
         Ct.get_other.set_rip_set(rs, rip1, Ob.Slot.reg(i), val, Ob.Slot.reg(k), slot_reg.lt16(i, hi8), slot_reg.lt16(k, hk8),
           Q.eq.sym(Ob.Slot.reg(k), Ob.Slot.reg(i), False{}, slot_reg.ne_of_lt(k, i, hk8, hi8, ht))))
      %Equal.sym(Bool, U32.is_lt(k, i), True{}, ht) : Bool.pick(Data, _, {XE.Regs.get(rs2, Ob.Slot.reg(k)) == XE.Regs.get(rs, Ob.Slot.reg(k)) : Word(64n)}, Unit)
      Equal.trans(Word(64n), XE.Regs.get(rs2, Ob.Slot.reg(k)), XE.Regs.get(rs1, Ob.Slot.reg(k)), XE.Regs.get(rs, Ob.Slot.reg(k)), e21, e10)

def regs_prefix.step(+rs2: XE.Regs, +rs1: XE.Regs, +rs: XE.Regs, +i: U32,
  +rip1: Word(64n), +val: Word(64n), +hi8: {U32.is_lt(i, 8) == True{} : Bool},
  +ers1: {rs1 == XE.Regs.set(XE.Regs.set_rip(rs, rip1), Ob.Slot.reg(i), val) : XE.Regs},
  hp: RegsPrefix(rs2, rs1, U32.inc(i))) -> RegsPrefix(rs2, rs, i):
  (p0, (p1, (p2, (p3, (p4, (p5, (p6, p7))))))) = hp
  (reg_at.step.go(U32.is_lt(0, i), rs2, rs1, rs, i, 0, rip1, val, hi8, {==}, ers1, {==}, p0),
  (reg_at.step.go(U32.is_lt(1, i), rs2, rs1, rs, i, 1, rip1, val, hi8, {==}, ers1, {==}, p1),
  (reg_at.step.go(U32.is_lt(2, i), rs2, rs1, rs, i, 2, rip1, val, hi8, {==}, ers1, {==}, p2),
  (reg_at.step.go(U32.is_lt(3, i), rs2, rs1, rs, i, 3, rip1, val, hi8, {==}, ers1, {==}, p3),
  (reg_at.step.go(U32.is_lt(4, i), rs2, rs1, rs, i, 4, rip1, val, hi8, {==}, ers1, {==}, p4),
  (reg_at.step.go(U32.is_lt(5, i), rs2, rs1, rs, i, 5, rip1, val, hi8, {==}, ers1, {==}, p5),
  (reg_at.step.go(U32.is_lt(6, i), rs2, rs1, rs, i, 6, rip1, val, hi8, {==}, ers1, {==}, p6),
   reg_at.step.go(U32.is_lt(7, i), rs2, rs1, rs, i, 7, rip1, val, hi8, {==}, ers1, {==}, p7))))))))

def ShiftArgsOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +i: U32, +base: U32, +ctx: Ob.Ctx, +vs: List<&2, Sx.Wasm.Value>) -> Data:
  +n = List.length(&2, Sx.Wasm.Value, vs)
  +bs = Xe.pure.bs(o => Ob.Shift.args(n, i, base, ctx, o), Xe.pure.shift_args(n, i, base, ctx))
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_le(steps, Nat.mul(2n, n)) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(RegArgs(rs2, i, vs),
    K.P2({XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 11) == XE.Regs.get(rs, 11) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)},
         RegsPrefix(rs2, rs, i))))))))))))>>

def use_shift_args(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +i: U32, +base: U32, +ctx: Ob.Ctx, +vs: List<&2, Sx.Wasm.Value>,
  p: ShiftArgsOk(e, rs, xb, bits, i, base, ctx, vs), A: Type,
  f: @+steps: Nat -> @+rs2: XE.Regs ->
    {Nat.is_le(steps, Nat.mul(2n, List.length(&2, Sx.Wasm.Value, vs))) == True{} : Bool} ->
    XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Shift.args(List.length(&2, Sx.Wasm.Value, vs), i, base, ctx, o), Xe.pure.shift_args(List.length(&2, Sx.Wasm.Value, vs), i, base, ctx))))) : Word(64n)} ->
    RegArgs(rs2, i, vs) ->
    {XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)} ->
    {XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
    {XE.Regs.get(rs2, 11) == XE.Regs.get(rs, 11) : Word(64n)} ->
    {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)} ->
    {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)} ->
    RegsPrefix(rs2, rs, i) -> A) -> A:
  (+steps, (+rs2, (hle, (hs, (erip, (hreg, (e4, (e5, (e11, (e12, (e13, (e14, (e15, hkeep))))))))))))) = p
  f(steps, rs2, hle, hs, erip, hreg, e4, e5, e11, e12, e13, e14, e15, hkeep)

def use_load_slot(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +dst: U32,
  p: Sigma<&2, &2, Nat, k =>
       K.P2({Nat.is_le(k, 2n) == True{} : Bool},
         XSt.Steps(k, Mc.StateOf(e, rs, xb, bits),
           Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, d, dst, o), Xe.pure.load_slot(ctx, d, dst)))))),
             dst, Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, d)), xb, bits)))>,
  A: Type,
  f: @+k: Nat -> {Nat.is_le(k, 2n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, d, dst, o), Xe.pure.load_slot(ctx, d, dst)))))),
        dst, Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, d)), xb, bits)) -> A) -> A:
  (+k, (hle, hs)) = p
  f(k, hle, hs)

def nat.le.add_both(+a: Nat, +b: Nat, +c: Nat, +d: Nat,
  hab: {Nat.is_le(a, b) == True{} : Bool}, hcd: {Nat.is_le(c, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  K.le.trans(Nat.add(a, c), Nat.add(b, c), Nat.add(b, d), nat.le.add_l_step(a, b, c, hab),
    (%K.add.comm(c, b) : {Nat.is_le(_, Nat.add(b, d)) == True{} : Bool};
     %K.add.comm(d, b) : {Nat.is_le(Nat.add(c, b), _) == True{} : Bool};
     nat.le.add_l_step(c, d, b, hcd)))

def step.shift_args(vs: List<&2, Sx.Wasm.Value>, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +i: U32, +base: U32, +ctx: Ob.Ctx,
  +hpos: {U32.is_lt(0, base) == True{} : Bool}, +hlt2g: {U32.is_lt(base, 2147483648) == True{} : Bool},
  +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool},
  +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  hfit: Op.LocalsFit(i, vs, 8),
  hsa: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, base, i, vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Shift.args(List.length(&2, Sx.Wasm.Value, vs), i, base, ctx, o),
    Xe.pure.shift_args(List.length(&2, Sx.Wasm.Value, vs), i, base, ctx)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  ShiftArgsOk(e, rs, xb, bits, i, base, ctx, vs):
  match vs hfit hsa hc:
    case Nil{} _ _ _:
      +erip: {XE.Regs.rip(rs) == Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)) : Word(64n)} =
        Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)), XE.Regs.rip(rs), X.adc.zero(64n, XE.Regs.rip(rs)))
      (0n, (rs, ({==}, (XSt.steps.refl(Mc.StateOf(e, rs, xb, bits)), (erip, (Unit{}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, regs_prefix.refl(rs, i))))))))))))))
    case Con{+v, +rest} pf pa hc0:
      (+hi8, +pf_r) = pf
      (hv0, pa_r) = pa
      +nr = List.length(&2, Sx.Wasm.Value, rest)
      +dst = Ob.Slot.reg(i)
      +d = U32.add(base, i)
      +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, d, dst, o), Xe.pure.load_slot(ctx, d, dst))
      +bs2 = Xe.pure.bs(o => Ob.Shift.args(nr, U32.inc(i), base, ctx, o), Xe.pure.shift_args(nr, U32.inc(i), base, ctx))
      +bs_all = Xe.pure.bs(o => Ob.Shift.args(1n+nr, i, base, ctx, o), Xe.pure.shift_args(1n+nr, i, base, ctx))
      +esplit: {bs_all == K.app(Word(8n), bs1, bs2) : Bs()} =
        Xe.pure.bs.then(o => Ob.Load.slot(ctx, d, dst, o), o => Ob.Shift.args(nr, U32.inc(i), base, ctx, o),
          Xe.pure.load_slot(ctx, d, dst), Xe.pure.shift_args(nr, U32.inc(i), base, ctx))
      +len1 = List.length(&2, Word(8n), bs1)
      +len2 = List.length(&2, Word(8n), bs2)
      +elen: {List.length(&2, Word(8n), bs_all) == Nat.add(len1, len2) : Nat} =
        Equal.trans(Nat, List.length(&2, Word(8n), bs_all), List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), Nat.add(len1, len2),
          Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs1, bs2), esplit),
          Op.list.len.kapp(Word(8n), bs1, bs2))
      +hc_k: Mc.CodeSpan(K.app(Word(8n), bs1, bs2), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%esplit : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc0)
      +sp = Mc.code_span.split_k(bs1, bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc_k)
      +hc1 = K.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len1))), sp)
      +hc2_raw = K.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len1))), sp)
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len1))
      +val = Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, d)
      +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), dst, val)
      +hdst16 = slot_reg.lt16(i, hi8)
      +p1 = Op.step.load_slot(e, rs, xb, bits, ctx, d, dst, hdst16, slot_reg.ne4(i, hi8), slot_reg.ne5(i, hi8), hbp_hi, hbp_le, cs, hc1)
      use_load_slot(e, rs, xb, bits, ctx, d, dst, p1, ShiftArgsOk(e, rs, xb, bits, i, base, ctx, Con{v, rest}),
        +k1 => hk1 => hs1 =>
          +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} = Ct.rip.set_rip_set(rs, rip1, dst, val, hdst16)
          +er1_5: {XE.Regs.get(rs1, 5) == XE.Regs.get(rs, 5) : Word(64n)} = Ct.get_other.set_rip_set(rs, rip1, dst, val, 5, hdst16, {==}, slot_reg.ne5(i, hi8))
          +hbp_hi1: {U32.is_ge(St.Hi(XE.Regs.get(rs1, 5)), 28681) == True{} : Bool} =
            (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), er1_5) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hbp_hi)
          +hbp_le1: {XW.U64.le_u(XE.Regs.get(rs1, 5), XEl.Stack.rsp()) == True{} : Bool} =
            (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), er1_5) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hbp_le)
          +hc2: Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_raw)
          +hlt_inc: {U32.is_lt(i, U32.inc(i)) == True{} : Bool} = XMm.u32.lt.inc(i, Q.lt.trans(i, 8, 4294967295, hi8, {==}))
          +hsa1_raw = shift_args.set_lt(rest, rs, xb, XE.Regs.get(rs, 5), ctx, base, i, U32.inc(i), rip1, val, hpos, hlt2g, hi8, hlt_inc, pf_r, pa_r)
          +hsa1: ShiftArgs(rs1, xb, XE.Regs.get(rs1, 5), ctx, base, U32.inc(i), rest) =
            (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), er1_5) : ShiftArgs(rs1, xb, _, ctx, base, U32.inc(i), rest); hsa1_raw)
          +ih = step.shift_args(rest, e, rs1, xb, bits, U32.inc(i), base, ctx, hpos, hlt2g, hbp_hi1, hbp_le1, pf_r, hsa1, cs, hc2)
          use_shift_args(e, rs1, xb, bits, U32.inc(i), base, ctx, rest, ih, ShiftArgsOk(e, rs, xb, bits, i, base, ctx, Con{v, rest}),
            +k2 => +rs2 => hk2 => hs2 => erip2_rel => hreg2 => e2_4 => e2_5 => e2_11 => e2_12 => e2_13 => e2_14 => e2_15 => +hkeep2 =>
              +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(len2)),
                  Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), erip2_rel,
                  Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(len2)),
                    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(len1, len2))),
                    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
                    Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(len2)),
                      Word.add(64n, rip1, XW.U64.from_nat(len2)), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(len1, len2))),
                      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(len2)), XE.Regs.rip(rs1), rip1, erip1),
                      Mc.add.rip.assoc(XE.Regs.rip(rs), len1, len2)),
                    Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), Nat.add(len1, len2), List.length(&2, Word(8n), bs_all),
                      Equal.sym(Nat, List.length(&2, Word(8n), bs_all), Nat.add(len1, len2), elen))))
              +hreg0: {XE.Regs.get(rs2, dst) == St.Val64(v) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.get(rs2, dst), XE.Regs.get(rs1, dst), St.Val64(v),
                  regs_prefix.get(rs2, rs1, U32.inc(i), i, hlt_inc, hi8, hkeep2),
                  Equal.trans(Word(64n), XE.Regs.get(rs1, dst), val, St.Val64(v),
                    St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), dst, val, hdst16), hv0))
              +emul: {Nat.add(2n, Nat.mul(2n, nr)) == Nat.mul(2n, 1n+nr) : Nat} =
                Equal.sym(Nat, Nat.mul(2n, 1n+nr), Nat.add(2n, Nat.mul(2n, nr)), Ct.nat.mul.succ.r(2n, nr))
              +hbound: {Nat.is_le(Nat.add(k1, k2), Nat.mul(2n, 1n+nr)) == True{} : Bool} =
                (%emul : {Nat.is_le(Nat.add(k1, k2), _) == True{} : Bool}; nat.le.add_both(k1, 2n, k2, Nat.mul(2n, nr), hk1, hk2))
              (Nat.add(k1, k2), (rs2, (hbound,
                (XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), hs1, hs2),
                (erip2, ((hreg0, hreg2),
                (Equal.trans(Word(64n), XE.Regs.get(rs2, 4), XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4), e2_4, Ct.get_other.set_rip_set(rs, rip1, dst, val, 4, hdst16, {==}, slot_reg.ne4(i, hi8))),
                (Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), e2_5, er1_5),
                (Equal.trans(Word(64n), XE.Regs.get(rs2, 11), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), e2_11, Ct.get_other.set_rip_set(rs, rip1, dst, val, 11, hdst16, {==}, slot_reg.ne11(i, hi8))),
                (Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), e2_12, Ct.get_other.set_rip_set(rs, rip1, dst, val, 12, hdst16, {==}, slot_reg.ne12(i, hi8))),
                (Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), e2_13, Ct.get_other.set_rip_set(rs, rip1, dst, val, 13, hdst16, {==}, slot_reg.ne13(i, hi8))),
                (Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), e2_14, Ct.get_other.set_rip_set(rs, rip1, dst, val, 14, hdst16, {==}, slot_reg.ne14(i, hi8))),
                (Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), e2_15, Ct.get_other.set_rip_set(rs, rip1, dst, val, 15, hdst16, {==}, slot_reg.ne15(i, hi8))),
                 regs_prefix.step(rs2, rs1, rs, i, rip1, val, hi8, {==}, hkeep2))))))))))))))))

def shift_args.base0_to_reg(vs: List<&2, Sx.Wasm.Value>, +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +i: U32,
  hfit: Op.LocalsFit(i, vs, 8), hsa: ShiftArgs(rs, xb, rbp, ctx, 0, i, vs)) -> RegArgs(rs, i, vs):
  match vs hfit hsa:
    case Nil{} _ _: Unit{}
    case Con{+v, +rest} pf pa:
      (hi8, pf_r) = pf
      (h0, pa_r) = pa
      +ez: {U32.add(0, i) == i : U32} = u32.zero_add(i)
      +hv: {XE.Regs.get(rs, Ob.Slot.reg(i)) == St.Val64(v) : Word(64n)} =
        (%hi8 :
          {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(i)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, i)))) == St.Val64(v) : Word(64n)};
         (%ez : {Iv.SlotVal(rs, xb, rbp, ctx, _) == St.Val64(v) : Word(64n)}; h0))
      (hv, shift_args.base0_to_reg(rest, rs, xb, rbp, ctx, U32.inc(i), pf_r, pa_r))

def ShiftIfOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: U32, +k: U32, +ctx: Ob.Ctx, +reg_vs: List<&2, Sx.Wasm.Value>) -> Data:
  +bs = Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx))
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_le(steps, Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs))) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(RegArgs(rs2, 0, reg_vs),
    K.P2({XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 11) == XE.Regs.get(rs, 11) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)},
         {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)}))))))))))>>

def use_shift_if(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: U32, +k: U32, +ctx: Ob.Ctx, +reg_vs: List<&2, Sx.Wasm.Value>,
  p: ShiftIfOk(e, rs, xb, bits, base, k, ctx, reg_vs), A: Type,
  f: @+steps: Nat -> @+rs2: XE.Regs ->
    {Nat.is_le(steps, Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs))) == True{} : Bool} ->
    XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx))))) : Word(64n)} ->
    RegArgs(rs2, 0, reg_vs) ->
    {XE.Regs.get(rs2, 4) == XE.Regs.get(rs, 4) : Word(64n)} ->
    {XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
    {XE.Regs.get(rs2, 11) == XE.Regs.get(rs, 11) : Word(64n)} ->
    {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)} ->
    {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)} -> A) -> A:
  (+steps, (+rs2, (hle, (hs, (erip, (hreg, (e4, (e5, (e11, (e12, (e13, (e14, e15)))))))))))) = p
  f(steps, rs2, hle, hs, erip, hreg, e4, e5, e11, e12, e13, e14, e15)

def u32.eq_zero_of_is_zero(b: U32, h: {U32.is_zero(b) == True{} : Bool}) -> {b == 0 : U32}:
  match b h:
    case U32{+wb} hz:
      +e = X.cmp.eq(32n, wb, Word.zero(32n), cmp.is_eq.eq(Word.cmp(32n, wb, Word.zero(32n)), hz))
      Equal.cong(Word(32n), U32, z => U32{z}, wb, Word.zero(32n), e)

def cmp.fin.zero_le(b: Bool, c: Cmp, hc: {Cmp.is_le(c) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(False{}, b, c)) == True{} : Bool}:
  match b c hc:
    case False{} LT{} _: {==}
    case False{} EQ{} _: {==}
    case False{} GT{} hf: hf
    case True{}  LT{} _: {==}
    case True{}  EQ{} _: {==}
    case True{}  GT{} hf: hf

def word.zero_le(n: Nat, a: Word(n)) -> {Cmp.is_le(Word.cmp(n, Word.zero(n), a)) == True{} : Bool}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{+b, +t}: cmp.fin.zero_le(b, Word.cmp(p, Word.zero(p), t), word.zero_le(p, t))

def cmp.lt_of_le_ne(c: Cmp, hle: {Cmp.is_le(c) == True{} : Bool}, hne: {Cmp.is_eq(cmp.flip(c)) == False{} : Bool}) ->
  {Cmp.is_lt(c) == True{} : Bool}:
  match c hle hne:
    case LT{} _ _: {==}
    case EQ{} _ hf: K.ft({False{} == True{} : Bool}, hf)
    case GT{} hf _: hf

def u32.lt_zero_of_nz(b: U32, h: {U32.is_zero(b) == False{} : Bool}) -> {U32.is_lt(0, b) == True{} : Bool}:
  match b h:
    case U32{+wb} hnz:
      +hne: {Cmp.is_eq(cmp.flip(Word.cmp(32n, Word.zero(32n), wb))) == False{} : Bool} =
        (%word.cmp.flip(32n, Word.zero(32n), wb) : {Cmp.is_eq(_) == False{} : Bool}; hnz)
      cmp.lt_of_le_ne(Word.cmp(32n, Word.zero(32n), wb), word.zero_le(32n, wb), hne)

def step.shift_if.go(z: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: U32, +k: U32, +ctx: Ob.Ctx, +reg_vs: List<&2, Sx.Wasm.Value>,
  +ez: {U32.is_zero(base) == z : Bool},
  +hlt2g: {U32.is_lt(base, 2147483648) == True{} : Bool},
  +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool},
  +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +elen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(k, 8)) : Nat},
  hfit: Op.LocalsFit(0, reg_vs, 8),
  hsa: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, base, 0, reg_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  ShiftIfOk(e, rs, xb, bits, base, k, ctx, reg_vs):
  match z ez:
    case True{} hz:
      +bs_all = Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx))
      +eb: {bs_all == Nil{} : Bs()} =
        (%Equal.sym(Bool, U32.is_zero(base), True{}, hz) :
          {Xe.pure.bs(o => Ob.If.out(_, o1 => o1, o1 => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o1), o),
            Xe.pure.if(_, o1 => o1, o1 => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o1),
              Xe.pure.id(), Xe.pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx))) == Nil{} : Bs()}; {==})
      +erip: {XE.Regs.rip(rs) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        (%Equal.sym(Bs(), bs_all, Nil{}, eb) : {XE.Regs.rip(rs) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), _))) : Word(64n)};
         Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), Word.zero(64n)), XE.Regs.rip(rs), X.adc.zero(64n, XE.Regs.rip(rs))))
      +eb0: {base == 0 : U32} = u32.eq_zero_of_is_zero(base, hz)
      +hsa0: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, 0, 0, reg_vs) =
        (%eb0 : ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, _, 0, reg_vs); hsa)
      (0n, (rs, (nat.le0(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs))), (XSt.steps.refl(Mc.StateOf(e, rs, xb, bits)),
        (erip, (shift_args.base0_to_reg(reg_vs, rs, xb, XE.Regs.get(rs, 5), ctx, 0, hfit, hsa0),
        ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))))))))
    case False{} hnz:
      +bs_all = Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx))
      +bs_s = Xe.pure.bs(o => Ob.Shift.args(List.length(&2, Sx.Wasm.Value, reg_vs), 0, base, ctx, o),
        Xe.pure.shift_args(List.length(&2, Sx.Wasm.Value, reg_vs), 0, base, ctx))
      +eb1: {bs_all == Xe.pure.bs(o => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o),
        Xe.pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx)) : Bs()} =
        (%Equal.sym(Bool, U32.is_zero(base), False{}, hnz) :
          {Xe.pure.bs(o => Ob.If.out(_, o1 => o1, o1 => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o1), o),
            Xe.pure.if(_, o1 => o1, o1 => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o1),
              Xe.pure.id(), Xe.pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx))) ==
           Xe.pure.bs(o => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o),
            Xe.pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx)) : Bs()}; {==})
      +eb: {bs_all == bs_s : Bs()} =
        Equal.trans(Bs(), bs_all,
          Xe.pure.bs(o => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o), Xe.pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx)),
          bs_s, eb1,
          (%elen : {Xe.pure.bs(o => Ob.Shift.args(_, 0, base, ctx, o), Xe.pure.shift_args(_, 0, base, ctx)) == bs_s : Bs()}; {==}))
      +hc_s: Mc.CodeSpan(bs_s, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      +p = step.shift_args(reg_vs, e, rs, xb, bits, 0, base, ctx, u32.lt_zero_of_nz(base, hnz), hlt2g, hbp_hi, hbp_le, hfit, hsa, cs, hc_s)
      use_shift_args(e, rs, xb, bits, 0, base, ctx, reg_vs, p, ShiftIfOk(e, rs, xb, bits, base, k, ctx, reg_vs),
        +steps => +rs2 => hle => hs => erip => hreg => e4 => e5 => e11 => e12 => e13 => e14 => e15 => _ =>
          +erip_all: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_s))),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), erip,
              Equal.cong(Bs(), Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), z))), bs_s, bs_all,
                Equal.sym(Bs(), bs_all, bs_s, eb)))
          (steps, (rs2, (hle, (hs, (erip_all, (hreg, (e4, (e5, (e11, (e12, (e13, (e14, e15)))))))))))))

def step.shift_if(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +base: U32, +k: U32, +ctx: Ob.Ctx, +reg_vs: List<&2, Sx.Wasm.Value>,
  +hlt2g: {U32.is_lt(base, 2147483648) == True{} : Bool},
  +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool},
  +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +elen: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(k, 8)) : Nat},
  hfit: Op.LocalsFit(0, reg_vs, 8),
  hsa: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, base, 0, reg_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  ShiftIfOk(e, rs, xb, bits, base, k, ctx, reg_vs):
  step.shift_if.go(U32.is_zero(base), e, rs, xb, bits, base, k, ctx, reg_vs, {==}, hlt2g, hbp_hi, hbp_le, elen, hfit, hsa, cs, hc)

# 3B.3. Save.regs & Restore.regs (via Ct.step.push_all / Ct.step.pop_all)
# -----------------------------------------------------------------------

def SlotRegList(n: Nat, +i: U32) -> List<&2, U32>:
  match n:
    case 0n: Nil{}
    case 1n+p: Con{Ob.Slot.reg(i), SlotRegList(p, U32.inc(i))}

def SlotRegListRev(n: Nat, i: U32) -> List<&2, U32>:
  match n:
    case 0n: Nil{}
    case 1n+p:
      +j = U32.sub(i, 1)
      Con{Ob.Slot.reg(j), SlotRegListRev(p, j)}

def save_regs.bs_eq(n: Nat, +i: U32) ->
  {Xe.pure.bs(o => Ob.Save.regs(n, i, o), Xe.pure.save_regs(n, i)) == Ct.PushRegs.bs(SlotRegList(n, i)) : Bs()}:
  match n:
    case 0n: {==}
    case 1n++p:
      Equal.trans(Bs(),
        Xe.pure.bs(o => Ob.Save.regs(p, U32.inc(i), Ob.X.push(Ob.Slot.reg(i), o)),
          Xe.pure.then(o => Ob.X.push(Ob.Slot.reg(i), o), o => Ob.Save.regs(p, U32.inc(i), o), Xe.pure.push(Ob.Slot.reg(i)), Xe.pure.save_regs(p, U32.inc(i)))),
        K.app(Word(8n), Xe.pure.bs(o => Ob.X.push(Ob.Slot.reg(i), o), Xe.pure.push(Ob.Slot.reg(i))),
          Xe.pure.bs(o => Ob.Save.regs(p, U32.inc(i), o), Xe.pure.save_regs(p, U32.inc(i)))),
        K.app(Word(8n), Xe.pure.bs(o => Ob.X.push(Ob.Slot.reg(i), o), Xe.pure.push(Ob.Slot.reg(i))),
          Ct.PushRegs.bs(SlotRegList(p, U32.inc(i)))),
        Xe.pure.bs.then(o => Ob.X.push(Ob.Slot.reg(i), o), o => Ob.Save.regs(p, U32.inc(i), o), Xe.pure.push(Ob.Slot.reg(i)), Xe.pure.save_regs(p, U32.inc(i))),
        Equal.cong(Bs(), Bs(), z => K.app(Word(8n), Xe.pure.bs(o => Ob.X.push(Ob.Slot.reg(i), o), Xe.pure.push(Ob.Slot.reg(i))), z),
          Xe.pure.bs(o => Ob.Save.regs(p, U32.inc(i), o), Xe.pure.save_regs(p, U32.inc(i))),
          Ct.PushRegs.bs(SlotRegList(p, U32.inc(i))), save_regs.bs_eq(p, U32.inc(i))))

def restore_regs.bs_eq(n: Nat, +i: U32) ->
  {Xe.pure.bs(o => Ob.Restore.regs(n, i, o), Xe.pure.restore_regs(n, i)) == Ct.PopRegs.bs(SlotRegListRev(n, i)) : Bs()}:
  match n:
    case 0n: {==}
    case 1n++p:
      +j = U32.sub(i, 1)
      Equal.trans(Bs(),
        Xe.pure.bs(o => Ob.Restore.regs(p, j, Ob.X.pop(Ob.Slot.reg(j), o)),
          Xe.pure.then(o => Ob.X.pop(Ob.Slot.reg(j), o), o => Ob.Restore.regs(p, j, o), Xe.pure.pop(Ob.Slot.reg(j)), Xe.pure.restore_regs(p, j))),
        K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(Ob.Slot.reg(j), o), Xe.pure.pop(Ob.Slot.reg(j))),
          Xe.pure.bs(o => Ob.Restore.regs(p, j, o), Xe.pure.restore_regs(p, j))),
        K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(Ob.Slot.reg(j), o), Xe.pure.pop(Ob.Slot.reg(j))),
          Ct.PopRegs.bs(SlotRegListRev(p, j))),
        Xe.pure.bs.then(o => Ob.X.pop(Ob.Slot.reg(j), o), o => Ob.Restore.regs(p, j, o), Xe.pure.pop(Ob.Slot.reg(j)), Xe.pure.restore_regs(p, j)),
        Equal.cong(Bs(), Bs(), z => K.app(Word(8n), Xe.pure.bs(o => Ob.X.pop(Ob.Slot.reg(j), o), Xe.pure.pop(Ob.Slot.reg(j))), z),
          Xe.pure.bs(o => Ob.Restore.regs(p, j, o), Xe.pure.restore_regs(p, j)),
          Ct.PopRegs.bs(SlotRegListRev(p, j)), restore_regs.bs_eq(p, j)))

def slot_reg_list.len(n: Nat, +i: U32) -> {List.length(&2, U32, SlotRegList(n, i)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n++p: Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, SlotRegList(p, U32.inc(i))), p, slot_reg_list.len(p, U32.inc(i)))

def slot_reg_list_rev.len(n: Nat, +i: U32) -> {List.length(&2, U32, SlotRegListRev(n, i)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n++p: Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, SlotRegListRev(p, U32.sub(i, 1))), p, slot_reg_list_rev.len(p, U32.sub(i, 1)))

def slot_reg_list.ok(sn: U32, hle8: {U32.is_le(sn, 8) == True{} : Bool}) -> Ct.RegsOk(SlotRegList(U32.to_nat(sn), 0)):
  u32.le8.elim(u => Ct.RegsOk(SlotRegList(U32.to_nat(u), 0)), sn, hle8,
    Unit{},
    ({==}, ({==}, Unit{})),
    ({==}, ({==}, ({==}, ({==}, Unit{})))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))

def slot_reg_list_rev.ok(sn: U32, hle8: {U32.is_le(sn, 8) == True{} : Bool}) -> Ct.RegsOk(SlotRegListRev(U32.to_nat(sn), sn)):
  u32.le8.elim(+u => Ct.RegsOk(SlotRegListRev(U32.to_nat(u), u)), sn, hle8,
    Unit{},
    ({==}, ({==}, Unit{})),
    ({==}, ({==}, ({==}, ({==}, Unit{})))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))

def save_n.mul8_le128(sn: U32, hle8: {U32.is_le(sn, 8) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(8n, U32.to_nat(sn)), 128n) == True{} : Bool}:
  u32.le8.elim(u => {Nat.is_le(Nat.mul(8n, U32.to_nat(u)), 128n) == True{} : Bool}, sn, hle8,
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def sav_rev1(+xb: XM.Bytes, +rsp0: Word(64n), +rs0: XE.Regs,
  p: Ct.SavedAt(xb, rsp0, 0n, SlotRegList(1n, 0), rs0)) -> Ct.SavedRev(xb, rsp0, 0n, SlotRegListRev(1n, 1), rs0):
  (a0, _) = p
  (a0, Unit{})

def sav_rev2(+xb: XM.Bytes, +rsp0: Word(64n), +rs0: XE.Regs,
  p: Ct.SavedAt(xb, rsp0, 0n, SlotRegList(2n, 0), rs0)) -> Ct.SavedRev(xb, rsp0, 0n, SlotRegListRev(2n, 2), rs0):
  (a0, (a1, _)) = p
  (a1, (a0, Unit{}))

def sav_rev3(+xb: XM.Bytes, +rsp0: Word(64n), +rs0: XE.Regs,
  p: Ct.SavedAt(xb, rsp0, 0n, SlotRegList(3n, 0), rs0)) -> Ct.SavedRev(xb, rsp0, 0n, SlotRegListRev(3n, 3), rs0):
  (a0, (a1, (a2, _))) = p
  (a2, (a1, (a0, Unit{})))

def sav_rev4(+xb: XM.Bytes, +rsp0: Word(64n), +rs0: XE.Regs,
  p: Ct.SavedAt(xb, rsp0, 0n, SlotRegList(4n, 0), rs0)) -> Ct.SavedRev(xb, rsp0, 0n, SlotRegListRev(4n, 4), rs0):
  (a0, (a1, (a2, (a3, _)))) = p
  (a3, (a2, (a1, (a0, Unit{}))))

def sav_rev5(+xb: XM.Bytes, +rsp0: Word(64n), +rs0: XE.Regs,
  p: Ct.SavedAt(xb, rsp0, 0n, SlotRegList(5n, 0), rs0)) -> Ct.SavedRev(xb, rsp0, 0n, SlotRegListRev(5n, 5), rs0):
  (a0, (a1, (a2, (a3, (a4, _))))) = p
  (a4, (a3, (a2, (a1, (a0, Unit{})))))

def sav_rev6(+xb: XM.Bytes, +rsp0: Word(64n), +rs0: XE.Regs,
  p: Ct.SavedAt(xb, rsp0, 0n, SlotRegList(6n, 0), rs0)) -> Ct.SavedRev(xb, rsp0, 0n, SlotRegListRev(6n, 6), rs0):
  (a0, (a1, (a2, (a3, (a4, (a5, _)))))) = p
  (a5, (a4, (a3, (a2, (a1, (a0, Unit{}))))))

def sav_rev7(+xb: XM.Bytes, +rsp0: Word(64n), +rs0: XE.Regs,
  p: Ct.SavedAt(xb, rsp0, 0n, SlotRegList(7n, 0), rs0)) -> Ct.SavedRev(xb, rsp0, 0n, SlotRegListRev(7n, 7), rs0):
  (a0, (a1, (a2, (a3, (a4, (a5, (a6, _))))))) = p
  (a6, (a5, (a4, (a3, (a2, (a1, (a0, Unit{})))))))

def sav_rev8(+xb: XM.Bytes, +rsp0: Word(64n), +rs0: XE.Regs,
  p: Ct.SavedAt(xb, rsp0, 0n, SlotRegList(8n, 0), rs0)) -> Ct.SavedRev(xb, rsp0, 0n, SlotRegListRev(8n, 8), rs0):
  (a0, (a1, (a2, (a3, (a4, (a5, (a6, (a7, _)))))))) = p
  (a7, (a6, (a5, (a4, (a3, (a2, (a1, (a0, Unit{}))))))))

def saved_at_slot.to_rev(+xb: XM.Bytes, +rsp0: Word(64n), +rs0: XE.Regs, sn: U32,
  hle8: {U32.is_le(sn, 8) == True{} : Bool},
  hsav: Ct.SavedAt(xb, rsp0, 0n, SlotRegList(U32.to_nat(sn), 0), rs0)) ->
  Ct.SavedRev(xb, rsp0, 0n, SlotRegListRev(U32.to_nat(sn), sn), rs0):
  u32.le8.elim(u => Ct.SavedAt(xb, rsp0, 0n, SlotRegList(U32.to_nat(u), 0), rs0) -> Ct.SavedRev(xb, rsp0, 0n, SlotRegListRev(U32.to_nat(u), u), rs0),
    sn, hle8,
    _ => Unit{},
    p => sav_rev1(xb, rsp0, rs0, p),
    p => sav_rev2(xb, rsp0, rs0, p),
    p => sav_rev3(xb, rsp0, rs0, p),
    p => sav_rev4(xb, rsp0, rs0, p),
    p => sav_rev5(xb, rsp0, rs0, p),
    p => sav_rev6(xb, rsp0, rs0, p),
    p => sav_rev7(xb, rsp0, rs0, p),
    p => sav_rev8(xb, rsp0, rs0, p))(hsav)

def saved_at.over(regs: List<&2, U32>, +xb1: XM.Bytes, +xb2: XM.Bytes, +rsp0: Word(64n), +k: Nat, +rs0: XE.Regs,
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  +hk_al: St.Aligned8(XW.U64.from_nat(k)), +hk_le: {Nat.is_le(Nat.add(k, Nat.mul(8n, List.length(&2, U32, regs))), 128n) == True{} : Bool},
  +ho: OverEq(xb1, xb2), hsav: Ct.SavedAt(xb1, rsp0, k, regs, rs0)) -> Ct.SavedAt(xb2, rsp0, k, regs, rs0):
  match regs hk_le hsav:
    case Nil{} _ _: Unit{}
    case Con{+r, +rest} hle0 p:
      (h0, hr) = p
      +k1 = Nat.add(k, 8n)
      +nrest = List.length(&2, U32, rest)
      +esh = Ct.push_all.k_shift(k, nrest)
      +hle_rest: {Nat.is_le(Nat.add(k1, Nat.mul(8n, nrest)), 128n) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(k1, Nat.mul(8n, nrest)), Nat.add(k, Nat.mul(8n, 1n+nrest)), esh) : {Nat.is_le(_, 128n) == True{} : Bool}; hle0)
      +hk1_le: {Nat.is_le(k1, 128n) == True{} : Bool} = Ct.nat.le.add_l(k1, Nat.mul(8n, nrest), 128n, hle_rest)
      +hk1_al = Ct.aligned8.from_nat_add8(k, hk_al)
      +a1 = Word.sub(64n, rsp0, XW.U64.from_nat(k1))
      +hr1 = K.p2.fst(Iv.StackRange(a1), {XW.U64.le_u(a1, rsp0) == True{} : Bool}, Ct.sub_nat.stack_range(rsp0, k1, hhi, hle, hk1_le))
      +hge1 = K.p2.fst({U32.is_ge(St.Hi(a1), 28672) == True{} : Bool}, {XW.U64.le_u(a1, XEl.Stack.rsp()) == True{} : Bool}, hr1)
      +e0 = Equal.trans(Word(64n), St.Bytes.load64(xb2, a1), St.Bytes.load64(xb1, a1), XE.Regs.get(rs0, r),
        over.load64_hi_ne(xb1, xb2, a1, ho, Ct.aligned8.sub(rsp0, XW.U64.from_nat(k1), hal, hk1_al), over.stack_ne256(a1, hge1)), h0)
      (e0, saved_at.over(rest, xb1, xb2, rsp0, k1, rs0, hal, hhi, hle, hk1_al, hle_rest, ho, hr))

def RestoredOut(+rs2: XE.Regs, +rs0: XE.Regs, +rs_mid: XE.Regs, +sn: U32) -> Data:
  K.P2(RegsPrefix(rs2, rs0, sn),
  K.P2({XE.Regs.get(rs2, 3) == XE.Regs.get(rs_mid, 3) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 5) == XE.Regs.get(rs_mid, 5) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 12) == XE.Regs.get(rs_mid, 12) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 13) == XE.Regs.get(rs_mid, 13) : Word(64n)},
  K.P2({XE.Regs.get(rs2, 14) == XE.Regs.get(rs_mid, 14) : Word(64n)},
       {XE.Regs.get(rs2, 15) == XE.Regs.get(rs_mid, 15) : Word(64n)}))))))

def rpop_0(+rs2: XE.Regs, +rs0: XE.Regs, +rs_mid: XE.Regs, p: Ct.Regs15Pop(rs2, rs0, rs_mid, SlotRegListRev(0n, 0))) -> RestoredOut(rs2, rs0, rs_mid, 0):
  (_, (_, (_, (g3, (g5, (_, (_, (_, (_, (_, (_, (g12, (g13, (g14, g15)))))))))))))) = p
  ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))))), (g3, (g5, (g12, (g13, (g14, g15))))))

def rpop_1(+rs2: XE.Regs, +rs0: XE.Regs, +rs_mid: XE.Regs, p: Ct.Regs15Pop(rs2, rs0, rs_mid, SlotRegListRev(1n, 1))) -> RestoredOut(rs2, rs0, rs_mid, 1):
  (g0, (_, (_, (g3, (g5, (_, (_, (_, (_, (_, (_, (g12, (g13, (g14, g15)))))))))))))) = p
  ((g0, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))))), (g3, (g5, (g12, (g13, (g14, g15))))))

def rpop_2(+rs2: XE.Regs, +rs0: XE.Regs, +rs_mid: XE.Regs, p: Ct.Regs15Pop(rs2, rs0, rs_mid, SlotRegListRev(2n, 2))) -> RestoredOut(rs2, rs0, rs_mid, 2):
  (g0, (g1, (_, (g3, (g5, (_, (_, (_, (_, (_, (_, (g12, (g13, (g14, g15)))))))))))))) = p
  ((g0, (g1, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))))), (g3, (g5, (g12, (g13, (g14, g15))))))

def rpop_3(+rs2: XE.Regs, +rs0: XE.Regs, +rs_mid: XE.Regs, p: Ct.Regs15Pop(rs2, rs0, rs_mid, SlotRegListRev(3n, 3))) -> RestoredOut(rs2, rs0, rs_mid, 3):
  (g0, (g1, (g2, (g3, (g5, (_, (_, (_, (_, (_, (_, (g12, (g13, (g14, g15)))))))))))))) = p
  ((g0, (g1, (g2, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))))), (g3, (g5, (g12, (g13, (g14, g15))))))

def rpop_4(+rs2: XE.Regs, +rs0: XE.Regs, +rs_mid: XE.Regs, p: Ct.Regs15Pop(rs2, rs0, rs_mid, SlotRegListRev(4n, 4))) -> RestoredOut(rs2, rs0, rs_mid, 4):
  (g0, (g1, (g2, (g3, (g5, (g6, (_, (_, (_, (_, (_, (g12, (g13, (g14, g15)))))))))))))) = p
  ((g0, (g1, (g2, (g6, (Unit{}, (Unit{}, (Unit{}, Unit{}))))))), (g3, (g5, (g12, (g13, (g14, g15))))))

def rpop_5(+rs2: XE.Regs, +rs0: XE.Regs, +rs_mid: XE.Regs, p: Ct.Regs15Pop(rs2, rs0, rs_mid, SlotRegListRev(5n, 5))) -> RestoredOut(rs2, rs0, rs_mid, 5):
  (g0, (g1, (g2, (g3, (g5, (g6, (g7, (_, (_, (_, (_, (g12, (g13, (g14, g15)))))))))))))) = p
  ((g0, (g1, (g2, (g6, (g7, (Unit{}, (Unit{}, Unit{}))))))), (g3, (g5, (g12, (g13, (g14, g15))))))

def rpop_6(+rs2: XE.Regs, +rs0: XE.Regs, +rs_mid: XE.Regs, p: Ct.Regs15Pop(rs2, rs0, rs_mid, SlotRegListRev(6n, 6))) -> RestoredOut(rs2, rs0, rs_mid, 6):
  (g0, (g1, (g2, (g3, (g5, (g6, (g7, (g8, (_, (_, (_, (g12, (g13, (g14, g15)))))))))))))) = p
  ((g0, (g1, (g2, (g6, (g7, (g8, (Unit{}, Unit{}))))))), (g3, (g5, (g12, (g13, (g14, g15))))))

def rpop_7(+rs2: XE.Regs, +rs0: XE.Regs, +rs_mid: XE.Regs, p: Ct.Regs15Pop(rs2, rs0, rs_mid, SlotRegListRev(7n, 7))) -> RestoredOut(rs2, rs0, rs_mid, 7):
  (g0, (g1, (g2, (g3, (g5, (g6, (g7, (g8, (g9, (_, (_, (g12, (g13, (g14, g15)))))))))))))) = p
  ((g0, (g1, (g2, (g6, (g7, (g8, (g9, Unit{}))))))), (g3, (g5, (g12, (g13, (g14, g15))))))

def rpop_8(+rs2: XE.Regs, +rs0: XE.Regs, +rs_mid: XE.Regs, p: Ct.Regs15Pop(rs2, rs0, rs_mid, SlotRegListRev(8n, 8))) -> RestoredOut(rs2, rs0, rs_mid, 8):
  (g0, (g1, (g2, (g3, (g5, (g6, (g7, (g8, (g9, (g10, (_, (g12, (g13, (g14, g15)))))))))))))) = p
  ((g0, (g1, (g2, (g6, (g7, (g8, (g9, g10))))))), (g3, (g5, (g12, (g13, (g14, g15))))))

def regs15_pop.to_restored(+rs2: XE.Regs, +rs0: XE.Regs, +rs_mid: XE.Regs, sn: U32,
  hle8: {U32.is_le(sn, 8) == True{} : Bool},
  hpop: Ct.Regs15Pop(rs2, rs0, rs_mid, SlotRegListRev(U32.to_nat(sn), sn))) ->
  RestoredOut(rs2, rs0, rs_mid, sn):
  u32.le8.elim(u => Ct.Regs15Pop(rs2, rs0, rs_mid, SlotRegListRev(U32.to_nat(u), u)) -> RestoredOut(rs2, rs0, rs_mid, u),
    sn, hle8,
    p => rpop_0(rs2, rs0, rs_mid, p),
    p => rpop_1(rs2, rs0, rs_mid, p),
    p => rpop_2(rs2, rs0, rs_mid, p),
    p => rpop_3(rs2, rs0, rs_mid, p),
    p => rpop_4(rs2, rs0, rs_mid, p),
    p => rpop_5(rs2, rs0, rs_mid, p),
    p => rpop_6(rs2, rs0, rs_mid, p),
    p => rpop_7(rs2, rs0, rs_mid, p),
    p => rpop_8(rs2, rs0, rs_mid, p))(hpop)

def SaveRegsOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +sn: U32) -> Data:
  +n = U32.to_nat(sn)
  +bs = Xe.pure.bs(o => Ob.Save.regs(n, 0, o), Xe.pure.save_regs(n, 0))
  +rsp = XE.Regs.get(rs, 4)
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2(XSt.Steps(n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 4) == Word.sub(64n, rsp, XW.U64.from_nat(Nat.mul(8n, n))) : Word(64n)},
    K.P2(Op.BelowEq(xb, xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n))),
    K.P2(Ct.SavedAt(xb2, rsp, 0n, SlotRegList(n, 0), rs),
         Ct.Regs15Eq(rs2, rs))))))>>

def step.save_regs(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +sn: U32,
  +hle8: {U32.is_le(sn, 8) == True{} : Bool},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)),
  +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28673) == True{} : Bool},
  +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Save.regs(U32.to_nat(sn), 0, o), Xe.pure.save_regs(U32.to_nat(sn), 0)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  SaveRegsOk(e, rs, xb, bits, sn):
  +n = U32.to_nat(sn)
  +rsp = XE.Regs.get(rs, 4)
  +regs = SlotRegList(n, 0)
  +ebs = save_regs.bs_eq(n, 0)
  +elen = slot_reg_list.len(n, 0)
  +hc_p: Mc.CodeSpan(Ct.PushRegs.bs(regs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
    (%ebs : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
  +ersp0: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp, Word.zero(64n)) : Word(64n)} =
    Equal.sym(Word(64n), Word.sub(64n, rsp, Word.zero(64n)), rsp, word.sub_zero(64n, rsp))
  +hle128: {Nat.is_le(Nat.mul(8n, List.length(&2, U32, regs)), 128n) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, U32, regs), n, elen) : {Nat.is_le(Nat.mul(8n, _), 128n) == True{} : Bool};
     save_n.mul8_le128(sn, hle8))
  +p = Ct.step.push_all(regs, e, rs, xb, bits, rsp, 0n, ersp0, hsp_al, hsp_hi, hsp_le, ({==}, ({==}, {==})), hle128, slot_reg_list.ok(sn, hle8), cs, hc_p)
  Ct.use_push_all(e, rs, xb, bits, rsp, 0n, regs, p, SaveRegsOk(e, rs, xb, bits, sn),
    +rs2 => +xb2 => hs => erip => ersp => _ => hb => hsav => er15 =>
      +hs_n: XSt.Steps(n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)) =
        (%elen : XSt.Steps(_, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)); hs)
      +erip_n: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Save.regs(n, 0, o), Xe.pure.save_regs(n, 0))))) : Word(64n)} =
        (%Equal.sym(Bs(), Xe.pure.bs(o => Ob.Save.regs(n, 0, o), Xe.pure.save_regs(n, 0)), Ct.PushRegs.bs(regs), ebs) :
          {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), _))) : Word(64n)}; erip)
      +ersp_n: {XE.Regs.get(rs2, 4) == Word.sub(64n, rsp, XW.U64.from_nat(Nat.mul(8n, n))) : Word(64n)} =
        (%elen : {XE.Regs.get(rs2, 4) == Word.sub(64n, rsp, XW.U64.from_nat(Nat.mul(8n, _))) : Word(64n)}; ersp)
      (rs2, (xb2, (hs_n, (erip_n, (ersp_n, (hb, (hsav, er15))))))))

def RestoreRegsOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +rsp0: Word(64n), +rs0: XE.Regs, +sn: U32) -> Data:
  +n = U32.to_nat(sn)
  +bs = Xe.pure.bs(o => Ob.Restore.regs(n, sn, o), Xe.pure.restore_regs(n, sn))
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2(XSt.Steps(n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2({XE.Regs.get(rs2, 4) == rsp0 : Word(64n)},
         RestoredOut(rs2, rs0, rs, sn))))>

def step.restore_regs(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +rsp0: Word(64n), +rs0: XE.Regs, +sn: U32,
  +hle8: {U32.is_le(sn, 8) == True{} : Bool},
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(Nat.mul(8n, U32.to_nat(sn)))) : Word(64n)},
  +hsp_hi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool},
  +hsp_le: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  hsav: Ct.SavedAt(xb, rsp0, 0n, SlotRegList(U32.to_nat(sn), 0), rs0),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Restore.regs(U32.to_nat(sn), sn, o), Xe.pure.restore_regs(U32.to_nat(sn), sn)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  RestoreRegsOk(e, rs, xb, bits, rsp0, rs0, sn):
  +n = U32.to_nat(sn)
  +regs = SlotRegListRev(n, sn)
  +ebs = restore_regs.bs_eq(n, sn)
  +elen = slot_reg_list_rev.len(n, sn)
  +hc_p: Mc.CodeSpan(Ct.PopRegs.bs(regs), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
    (%ebs : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
  +ersp_p: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(Nat.mul(8n, List.length(&2, U32, regs)))) : Word(64n)} =
    (%Equal.sym(Nat, List.length(&2, U32, regs), n, elen) : {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(Nat.mul(8n, _))) : Word(64n)}; ersp)
  +hle128: {Nat.is_le(Nat.mul(8n, List.length(&2, U32, regs)), 128n) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, U32, regs), n, elen) : {Nat.is_le(Nat.mul(8n, _), 128n) == True{} : Bool};
     save_n.mul8_le128(sn, hle8))
  +p = Ct.step.pop_all(regs, e, rs, xb, bits, rsp0, 0n, rs0, ersp_p, hsp_hi, hsp_le, hle128, slot_reg_list_rev.ok(sn, hle8), saved_at_slot.to_rev(xb, rsp0, rs0, sn, hle8, hsav), cs, hc_p)
  Ct.use_pop_all(e, rs, xb, bits, rsp0, 0n, regs, rs0, p, RestoreRegsOk(e, rs, xb, bits, rsp0, rs0, sn),
    +rs2 => hs => erip => ersp2 => _ => er15 =>
      +hs_n: XSt.Steps(n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)) =
        (%elen : XSt.Steps(_, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)); hs)
      +erip_n: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Restore.regs(n, sn, o), Xe.pure.restore_regs(n, sn))))) : Word(64n)} =
        (%Equal.sym(Bs(), Xe.pure.bs(o => Ob.Restore.regs(n, sn, o), Xe.pure.restore_regs(n, sn)), Ct.PopRegs.bs(regs), ebs) :
          {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), _))) : Word(64n)}; erip)
      +ersp_0: {XE.Regs.get(rs2, 4) == rsp0 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.sub(64n, rsp0, Word.zero(64n)), rsp0, ersp2, word.sub_zero(64n, rsp0))
      (rs2, (hs_n, (erip_n, (ersp_0, regs15_pop.to_restored(rs2, rs0, rs, sn, hle8, er15))))))

# ==============================================================================
# 4. Emit.call (fast & slow), Emit.jump, and Emit.goto
# ==============================================================================

# 4.0. Shared CPS eliminators and Section 4 helpers
# -------------------------------------------------

def use_shl_r11_4(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  p: Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl),
        11, XW.U64.shl6(XE.Regs.get(rs, 11), XW.U64.from_nat(4n))), xb, bits2))>>,
  A: Type,
  f: @+fl: XW.Flags -> @+bits2: List<&2, Bool> ->
    XSt.Steps(1n, Mc.StateOf(e, rs, xb, bits),
      Mc.StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), fl),
        11, XW.U64.shl6(XE.Regs.get(rs, 11), XW.U64.from_nat(4n))), xb, bits2)) -> A) -> A:
  (+fl, (+bits2, hs)) = p
  f(fl, bits2, hs)

def use_pad_push(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +odd: Bool,
  p: PadPushOk(e, rs, xb, bits, odd), A: Type,
  f: @+k: Nat -> @+rs2: XE.Regs ->
    {Nat.is_le(k, 1n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Pad.push(odd, o), Xe.pure.pad_push(odd))))) : Word(64n)} ->
    {XE.Regs.get(rs2, 4) == Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(Bool.pick(Nat, odd, 8n, 0n))) : Word(64n)} ->
    {XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
    {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)} ->
    {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)} ->
    Op.SlotRegsEx(rs, rs2, 3) -> A) -> A:
  (+k, (+rs2, (hle, (hs, (erip, (e4, (e5, (e12, (e13, (e14, (e15, hsl))))))))))) = p
  f(k, rs2, hle, hs, erip, e4, e5, e12, e13, e14, e15, hsl)

def use_pad_pop(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +odd: Bool,
  p: PadPopOk(e, rs, xb, bits, odd), A: Type,
  f: @+k: Nat -> @+rs2: XE.Regs ->
    {Nat.is_le(k, 1n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Pad.pop(odd, o), Xe.pure.pad_pop(odd))))) : Word(64n)} ->
    {XE.Regs.get(rs2, 4) == Word.add(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(Bool.pick(Nat, odd, 8n, 0n))) : Word(64n)} ->
    {XE.Regs.get(rs2, 3) == XE.Regs.get(rs, 3) : Word(64n)} ->
    {XE.Regs.get(rs2, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
    {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs2, 14) == XE.Regs.get(rs, 14) : Word(64n)} ->
    {XE.Regs.get(rs2, 15) == XE.Regs.get(rs, 15) : Word(64n)} ->
    Op.SlotRegsEx(rs, rs2, 3) -> A) -> A:
  (+k, (+rs2, (hle, (hs, (erip, (e4, (e3, (e5, (e12, (e13, (e14, (e15, hsl)))))))))))) = p
  f(k, rs2, hle, hs, erip, e4, e3, e5, e12, e13, e14, e15, hsl)

def use_save_regs(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +sn: U32,
  p: SaveRegsOk(e, rs, xb, bits, sn), A: Type,
  f: @+rs2: XE.Regs -> @+xb2: XM.Bytes ->
    XSt.Steps(U32.to_nat(sn), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Save.regs(U32.to_nat(sn), 0, o), Xe.pure.save_regs(U32.to_nat(sn), 0))))) : Word(64n)} ->
    {XE.Regs.get(rs2, 4) == Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(Nat.mul(8n, U32.to_nat(sn)))) : Word(64n)} ->
    Op.BelowEq(xb, xb2, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))) ->
    Ct.SavedAt(xb2, XE.Regs.get(rs, 4), 0n, SlotRegList(U32.to_nat(sn), 0), rs) ->
    Ct.Regs15Eq(rs2, rs) -> A) -> A:
  (+rs2, (+xb2, (hs, (erip, (ersp, (hb, (hsav, er15))))))) = p
  f(rs2, xb2, hs, erip, ersp, hb, hsav, er15)

def use_restore_regs(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +rsp0: Word(64n), +rs0: XE.Regs, +sn: U32,
  p: RestoreRegsOk(e, rs, xb, bits, rsp0, rs0, sn), A: Type,
  f: @+rs2: XE.Regs ->
    XSt.Steps(U32.to_nat(sn), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Restore.regs(U32.to_nat(sn), sn, o), Xe.pure.restore_regs(U32.to_nat(sn), sn))))) : Word(64n)} ->
    {XE.Regs.get(rs2, 4) == rsp0 : Word(64n)} ->
    RestoredOut(rs2, rs0, rs, sn) -> A) -> A:
  (+rs2, (hs, (erip, (ersp, hrest)))) = p
  f(rs2, hs, erip, ersp, hrest)

def use_tail_epilogue(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +off: U32, +rbp: Word(64n),
  p: Sigma<&2, &2, XE.Regs, rs3 =>
    K.P2(XSt.Steps(3n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs3, xb, bits)),
    K.P2({XE.Regs.rip(rs3) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)},
    K.P2({XE.Regs.get(rs3, 4) == Word.add(64n, rbp, XW.U64.from_nat(8n)) : Word(64n)},
    K.P2({XE.Regs.get(rs3, 5) == St.Bytes.load64(xb, rbp) : Word(64n)},
    K.P2({XE.Regs.get(rs3, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs3, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs3, 14) == St.FnTab.va() : Word(64n)},
    K.P2({XE.Regs.get(rs3, 15) == XE.Regs.get(rs, 15) : Word(64n)},
         Op.SlotRegsEx(rs, rs3, 3)))))))))>,
  A: Type,
  f: @+rs3: XE.Regs ->
    XSt.Steps(3n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs3, xb, bits)) ->
    {XE.Regs.rip(rs3) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)} ->
    {XE.Regs.get(rs3, 4) == Word.add(64n, rbp, XW.U64.from_nat(8n)) : Word(64n)} ->
    {XE.Regs.get(rs3, 5) == St.Bytes.load64(xb, rbp) : Word(64n)} ->
    {XE.Regs.get(rs3, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs3, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs3, 14) == St.FnTab.va() : Word(64n)} ->
    {XE.Regs.get(rs3, 15) == XE.Regs.get(rs, 15) : Word(64n)} ->
    Op.SlotRegsEx(rs, rs3, 3) -> A) -> A:
  (+rs3, (hs, (erip, (e4, (e5, (e12, (e13, (e14, (e15, hsl))))))))) = p
  f(rs3, hs, erip, e4, e5, e12, e13, e14, e15, hsl)

def use_store_slot(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +src: U32, +rsp: Word(64n), +rbp: Word(64n), +stk: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value,
  p: Sigma<&2, &2, Nat, k =>
     Sigma<&2, &2, XE.Regs, rs2 =>
     Sigma<&2, &2, XM.Bytes, xb2 =>
       K.P2({Nat.is_le(k, 2n) == True{} : Bool},
       K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)),
       K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Store.slot(ctx, d, src, o), Xe.pure.store_slot(ctx, d, src))))) : Word(64n)},
       K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
       K.P2(Op.BelowEq(xb, xb2, Iv.SlotAddr(rbp, U32.inc(Op.Ctx.m(ctx)))),
            Iv.StackRel(rs2, xb2, rbp, ctx, Con{v, stk}))))))>>>,
  A: Type,
  f: @+k: Nat -> @+rs2: XE.Regs -> @+xb2: XM.Bytes ->
    {Nat.is_le(k, 2n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs2, xb2, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Store.slot(ctx, d, src, o), Xe.pure.store_slot(ctx, d, src))))) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp, rbp) ->
    Op.BelowEq(xb, xb2, Iv.SlotAddr(rbp, U32.inc(Op.Ctx.m(ctx)))) ->
    Iv.StackRel(rs2, xb2, rbp, ctx, Con{v, stk}) -> A) -> A:
  (+k, (+rs2, (+xb2, (hle, (hs, (erip, (hp, (hb, hstk)))))))) = p
  f(k, rs2, xb2, hle, hs, erip, hp, hb, hstk)

# Small arithmetic / preservation helpers for Section 4
def minus0.hi_ge28673(b: Bool, +h: U32, +hge: {U32.is_ge(h, 28674) == True{} : Bool}) ->
  {U32.is_ge(H.minus(h, 0, b), 28673) == True{} : Bool}:
  match b:
    case True{}:
      +h74 = Op.u32.ge.to_le(h, 28674, hge)
      %Equal.sym(U32, H.minus(h, 0, True{}), U32.sub(h, 0), H.minus.t(h, 0)) : {U32.is_ge(_, 28673) == True{} : Bool}
      Op.u32.sub_ge_nat(h, 0, 28673, Op.u32.le.trans(28673, 28674, h, {==}, h74), {==})
    case False{}:
      +h74 = Op.u32.ge.to_le(h, 28674, hge)
      %Equal.sym(U32, H.minus(h, 0, False{}), U32.sub(h, 1), Op.minus.f.eq(h, 0, {==})) : {U32.is_ge(_, 28673) == True{} : Bool}
      Op.u32.sub_ge_nat(h, 1, 28673, h74, {==})

def hi.sub_u32_ge28673(+a: Word(64n), +k: U32,
  +hhi: {U32.is_ge(St.Hi(a), 28674) == True{} : Bool}) ->
  {U32.is_ge(St.Hi(Word.sub(64n, a, H.W64(0, k))), 28673) == True{} : Bool}:
  +es: {Word.sub(64n, a, H.W64(0, k)) == H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), U32.sub(St.Lo(a), k)) : Word(64n)} =
    (%H.eta(a) : {Word.sub(64n, _, H.W64(0, k)) == H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), U32.sub(St.Lo(a), k)) : Word(64n)};
     H.sub(St.Hi(a), St.Lo(a), 0, k))
  +eh: {St.Hi(Word.sub(64n, a, H.W64(0, k))) == H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)) : U32} =
    Equal.trans(U32, St.Hi(Word.sub(64n, a, H.W64(0, k))),
      St.Hi(H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), U32.sub(St.Lo(a), k))),
      H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)),
      Equal.cong(Word(64n), U32, z => St.Hi(z), Word.sub(64n, a, H.W64(0, k)), H.W64(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), U32.sub(St.Lo(a), k)), es),
      H.hi.of(H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), U32.sub(St.Lo(a), k)))
  %Equal.sym(U32, St.Hi(Word.sub(64n, a, H.W64(0, k))), H.minus(St.Hi(a), 0, U32.is_ge(St.Lo(a), k)), eh) : {U32.is_ge(_, 28673) == True{} : Bool}
  minus0.hi_ge28673(U32.is_ge(St.Lo(a), k), St.Hi(a), hhi)

def hi.sub_nat_ge28673(+a: Word(64n), +k: Nat,
  +hhi: {U32.is_ge(St.Hi(a), 28674) == True{} : Bool},
  +hk: {Nat.is_le(k, 128n) == True{} : Bool}) ->
  {U32.is_ge(St.Hi(Word.sub(64n, a, XW.U64.from_nat(k))), 28673) == True{} : Bool}:
  +eq = Ct.u64_from_nat.eq_w64(k, N.fits.le(32n, k, 128n, hk, {==}))
  %Equal.sym(Word(64n), XW.U64.from_nat(k), H.W64(0, U32.from_nat(k)), eq) : {U32.is_ge(St.Hi(Word.sub(64n, a, _)), 28673) == True{} : Bool}
  hi.sub_u32_ge28673(a, U32.from_nat(k), hhi)

def u32.ge28674_to_28673(+h: U32, hge: {U32.is_ge(h, 28674) == True{} : Bool}) -> {U32.is_ge(h, 28673) == True{} : Bool}:
  Op.u32.le.to_ge(h, 28673, Op.u32.le.trans(28673, 28674, h, {==}, Op.u32.ge.to_le(h, 28674, hge)))

def nat.mul.succ_r(a: Nat, +b: Nat) -> {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n++p:
      Equal.trans(Nat, Nat.add(1n+b, Nat.mul(p, 1n+b)), Nat.add(1n+b, Nat.add(p, Nat.mul(p, b))),
        1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))),
        Equal.cong(Nat, Nat, z => Nat.add(1n+b, z), Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), nat.mul.succ_r(p, b)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
          Equal.trans(Nat, Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
            Equal.sym(Nat, Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(b, Nat.add(p, Nat.mul(p, b))), K.add.assoc(b, p, Nat.mul(p, b))),
            Equal.trans(Nat, Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(Nat.add(p, b), Nat.mul(p, b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
              Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(p, b)), Nat.add(b, p), Nat.add(p, b), K.add.comm(b, p)),
              K.add.assoc(p, b, Nat.mul(p, b))))))

def aligned8.from_nat_mul8(k: Nat) -> St.Aligned8(XW.U64.from_nat(Nat.mul(8n, k))):
  match k:
    case 0n: ({==}, ({==}, {==}))
    case 1n++p:
      +eq: {Nat.mul(8n, 1n+p) == Nat.add(Nat.mul(8n, p), 8n) : Nat} =
        Equal.trans(Nat, Nat.mul(8n, 1n+p), Nat.add(8n, Nat.mul(8n, p)), Nat.add(Nat.mul(8n, p), 8n),
          nat.mul.succ_r(8n, p), K.add.comm(8n, Nat.mul(8n, p)))
      %Equal.sym(Nat, Nat.mul(8n, 1n+p), Nat.add(Nat.mul(8n, p), 8n), eq) : St.Aligned8(XW.U64.from_nat(_))
      Ct.aligned8.from_nat_add8(Nat.mul(8n, p), aligned8.from_nat_mul8(p))

def aligned8.pad(odd: Bool) -> St.Aligned8(XW.U64.from_nat(Bool.pick(Nat, odd, 8n, 0n))):
  match odd:
    case True{}: ({==}, ({==}, {==}))
    case False{}: ({==}, ({==}, {==}))

def nat.le.mul_l(m: Nat, +a: Nat, +b: Nat, +hab: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(m, a), Nat.mul(m, b)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n++p: nat.le.add_both(a, b, Nat.mul(p, a), Nat.mul(p, b), hab, nat.le.mul_l(p, a, b, hab))

def nat.le_lt.trans(a: Nat, b: Nat, c: Nat,
  hab: {Nat.is_le(a, b) == True{} : Bool}, hbc: {Nat.is_lt(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c hab hbc:
    case 0n 0n 0n _ hf: K.ff({False{} == True{} : Bool}, hf)
    case 0n 1n++_ 0n _ hf: K.ff({False{} == True{} : Bool}, hf)
    case 0n _ 1n++_ _ _: {==}
    case 1n++pa 0n c0 hf _: K.ff({Nat.is_lt(1n+pa, c0) == True{} : Bool}, hf)
    case 1n++_ 1n++_ 0n _ hf: K.ff({False{} == True{} : Bool}, hf)
    case 1n++pa 1n++pb 1n++pc h1 h2: nat.le_lt.trans(pa, pb, pc, h1, h2)

def cmp.lt.to_le(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c h:
    case LT{} _: {==}
    case EQ{} hf: K.ff({True{} == True{} : Bool}, hf)
    case GT{} hf: K.ff({False{} == True{} : Bool}, hf)

def u32.lt.to_le(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  match a b h:
    case U32{wa} U32{wb} h0: cmp.lt.to_le(Word.cmp(32n, wa, wb), h0)

def u32.le.refl(a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  match a:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), Nat.cmp(N.to(32n, w), N.to(32n, w)), Q.cmp.to(32n, w, w)) : {Cmp.is_le(_) == True{} : Bool}
      K.le.refl(N.to(32n, w))

def u32.lt_of_to_nat_lt(a: U32, b: U32, h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  match a b h:
    case U32{+wa} U32{+wb} h0:
      %Equal.sym(Cmp, Word.cmp(32n, wa, wb), Nat.cmp(N.to(32n, wa), N.to(32n, wb)), Q.cmp.to(32n, wa, wb)) : {Cmp.is_lt(_) == True{} : Bool}
      h0

def sub_nat.sr_go(+a: Word(64n), +k: Nat,
  p: K.P2(Iv.StackRange(Word.sub(64n, a, XW.U64.from_nat(k))), {XW.U64.le_u(Word.sub(64n, a, XW.U64.from_nat(k)), a) == True{} : Bool})) ->
  Iv.StackRange(Word.sub(64n, a, XW.U64.from_nat(k))):
  (sr, _) = p
  sr

def sub_nat.sr(+a: Word(64n), +k: Nat,
  +hhi: {U32.is_ge(St.Hi(a), 28673) == True{} : Bool},
  +hle: {XW.U64.le_u(a, XEl.Stack.rsp()) == True{} : Bool},
  hk: {Nat.is_le(k, 128n) == True{} : Bool}) ->
  Iv.StackRange(Word.sub(64n, a, XW.U64.from_nat(k))):
  sub_nat.sr_go(a, k, Ct.sub_nat.stack_range(a, k, hhi, hle, hk))

def sub_nat.le_go(+a: Word(64n), +k: Nat,
  p: K.P2(Iv.StackRange(Word.sub(64n, a, XW.U64.from_nat(k))), {XW.U64.le_u(Word.sub(64n, a, XW.U64.from_nat(k)), a) == True{} : Bool})) ->
  {XW.U64.le_u(Word.sub(64n, a, XW.U64.from_nat(k)), a) == True{} : Bool}:
  (_, le) = p
  le

def sub_nat.le(+a: Word(64n), +k: Nat,
  +hhi: {U32.is_ge(St.Hi(a), 28673) == True{} : Bool},
  +hle: {XW.U64.le_u(a, XEl.Stack.rsp()) == True{} : Bool},
  hk: {Nat.is_le(k, 128n) == True{} : Bool}) ->
  {XW.U64.le_u(Word.sub(64n, a, XW.U64.from_nat(k)), a) == True{} : Bool}:
  sub_nat.le_go(a, k, Ct.sub_nat.stack_range(a, k, hhi, hle, hk))

def over_args.store64_stack(vs: List<&2, Sx.Wasm.Value>, +xb: XM.Bytes, +off: U32, +addr: Word(64n), +w: Word(64n),
  +ha: St.Aligned8(addr), +hr: Iv.StackRange(addr), +ho_al: St.Aligned8(H.W64(256, off)), hov: OverArgs(xb, off, vs)) ->
  OverArgs(St.Bytes.store64(xb, addr, w), off, vs):
  match vs hov:
    case Nil{} _: Unit{}
    case Con{+v, +rest} p:
      (h0, hr_v) = p
      +hne: {U32.is_eq(St.Hi(addr), 256) == False{} : Bool} = Op.stack_hi.ne_lt28672(addr, 256, hr, {==})
      +e0 = Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xb, addr, w), H.W64(256, off)), St.Bytes.load64(xb, H.W64(256, off)), St.Val64(v),
        Iv.load64.store64.hi_ne(xb, addr, H.W64(256, off), w, ha, ho_al,
          (%Equal.sym(U32, St.Hi(H.W64(256, off)), 256, H.hi.of(256, off)) : {U32.is_eq(St.Hi(addr), _) == False{} : Bool}; hne)), h0)
      (e0, over_args.store64_stack(rest, xb, U32.add(off, 8), addr, w, ha, hr, Op.u32.aligned8.add(off, 8, ho_al, ({==}, ({==}, {==}))), hr_v))

def over.load64_ge1048576.trace(+x0: XM.Bytes, +a: U32, t: OverTrace<x0>,
  +ha_al: St.Aligned8(H.W64(256, a)), +hge: {U32.is_le(1048576, a) == True{} : Bool}) ->
  {St.Bytes.load64(OverTrace.m(x0, t), H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}:
  match t:
    case OverTrace.refl{}: {==}
    case OverTrace.store{+off, +w, +ho_al, _, +ho_lt, +prev}:
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(OverTrace.m(x0, prev), H.W64(256, off), w), H.W64(256, a)),
        St.Bytes.load64(OverTrace.m(x0, prev), H.W64(256, a)),
        St.Bytes.load64(x0, H.W64(256, a)),
        St.load64.store64.ne_aligned(OverTrace.m(x0, prev), H.W64(256, off), H.W64(256, a), w, ho_al, ha_al,
          over.u64_ne_of_lt(off, a, Q.lt.le.trans(off, 1048576, a, ho_lt, hge))),
        over.load64_ge1048576.trace(x0, a, prev, ha_al, hge))

def over.load64_ge1048576(+x0: XM.Bytes, +x1: XM.Bytes, +a: U32,
  +ho: OverEq(x0, x1), +ha_al: St.Aligned8(H.W64(256, a)), +hge: {U32.is_le(1048576, a) == True{} : Bool}) ->
  {St.Bytes.load64(x1, H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}:
  (+t, e) = ho
  %e : {St.Bytes.load64(_, H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}
  over.load64_ge1048576.trace(x0, a, t, ha_al, hge)

def over.load64_lt128.trace(+x0: XM.Bytes, +a: U32, t: OverTrace<x0>,
  +ha_al: St.Aligned8(H.W64(256, a)), +hlt: {U32.is_lt(a, 128) == True{} : Bool}) ->
  {St.Bytes.load64(OverTrace.m(x0, t), H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}:
  match t:
    case OverTrace.refl{}: {==}
    case OverTrace.store{+off, +w, +ho_al, +ho_ge, _, +prev}:
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(OverTrace.m(x0, prev), H.W64(256, off), w), H.W64(256, a)),
        St.Bytes.load64(OverTrace.m(x0, prev), H.W64(256, a)),
        St.Bytes.load64(x0, H.W64(256, a)),
        St.load64.store64.ne_aligned(OverTrace.m(x0, prev), H.W64(256, off), H.W64(256, a), w, ho_al, ha_al,
          over.u64_ne_of_gt(off, a, Q.lt.le.trans(a, 128, off, hlt, Op.u32.ge.to_le(off, 128, ho_ge)))),
        over.load64_lt128.trace(x0, a, prev, ha_al, hlt))

def over.load64_lt128(+x0: XM.Bytes, +x1: XM.Bytes, +a: U32,
  +ho: OverEq(x0, x1), +ha_al: St.Aligned8(H.W64(256, a)), +hlt: {U32.is_lt(a, 128) == True{} : Bool}) ->
  {St.Bytes.load64(x1, H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}:
  (+t, e) = ho
  %e : {St.Bytes.load64(_, H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}
  over.load64_lt128.trace(x0, a, t, ha_al, hlt)

def below.load64_hi256.trace(+x0: XM.Bytes, +b: Word(64n), +a: U32, +ha_al: St.Aligned8(H.W64(256, a)), t: Op.BelowTrace<x0, b>) ->
  {St.Bytes.load64(Op.BelowTrace.m(x0, b, t), H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}:
  match t:
    case Op.BelowTrace.refl{}: {==}
    case Op.BelowTrace.store{+addr, +w, +ha, +hr, _, +prev}:
      +hne = Op.stack_hi.ne_lt28672(addr, 256, hr, {==})
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(Op.BelowTrace.m(x0, b, prev), addr, w), H.W64(256, a)),
        St.Bytes.load64(Op.BelowTrace.m(x0, b, prev), H.W64(256, a)),
        St.Bytes.load64(x0, H.W64(256, a)),
        Iv.load64.store64.hi_ne(Op.BelowTrace.m(x0, b, prev), addr, H.W64(256, a), w, ha, ha_al,
          (%Equal.sym(U32, St.Hi(H.W64(256, a)), 256, H.hi.of(256, a)) : {U32.is_eq(St.Hi(addr), _) == False{} : Bool}; hne)),
        below.load64_hi256.trace(x0, b, a, ha_al, prev))

def below.load64_hi256(+x0: XM.Bytes, +x1: XM.Bytes, +b: Word(64n), +a: U32,
  +ha_al: St.Aligned8(H.W64(256, a)), hb: Op.BelowEq(x0, x1, b)) ->
  {St.Bytes.load64(x1, H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}:
  (+t, e) = hb
  %e : {St.Bytes.load64(_, H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}
  below.load64_hi256.trace(x0, b, a, ha_al, t)

def saved_at.below(regs: List<&2, U32>, +xb1: XM.Bytes, +xb2: XM.Bytes, +rsp0: Word(64n), +k: Nat, +d_bound: Nat, +rs0: XE.Regs,
  +hsp_al: St.Aligned8(rsp0), +hk_al: St.Aligned8(XW.U64.from_nat(k)), +hsp_hi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool},
  +hd_le: {Nat.is_le(d_bound, 160n) == True{} : Bool},
  +hlt: {Nat.is_lt(Nat.add(k, Nat.mul(8n, List.length(&2, U32, regs))), d_bound) == True{} : Bool},
  +hb: Op.BelowEq(xb1, xb2, Word.sub(64n, rsp0, XW.U64.from_nat(d_bound))),
  hsav: Ct.SavedAt(xb1, rsp0, k, regs, rs0)) ->
  Ct.SavedAt(xb2, rsp0, k, regs, rs0):
  match regs hlt hsav:
    case Nil{} _ _: Unit{}
    case Con{+r, +rest} hlt1 p:
      (h0, hr) = p
      +off = Nat.add(k, 8n)
      +addr = Word.sub(64n, rsp0, XW.U64.from_nat(off))
      +eq_sum: {Nat.add(k, Nat.mul(8n, 1n+List.length(&2, U32, rest))) == Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest))) : Nat} =
        Equal.trans(Nat, Nat.add(k, Nat.mul(8n, 1n+List.length(&2, U32, rest))),
          Nat.add(k, Nat.add(8n, Nat.mul(8n, List.length(&2, U32, rest)))),
          Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest))),
          Equal.cong(Nat, Nat, z => Nat.add(k, z), Nat.mul(8n, 1n+List.length(&2, U32, rest)), Nat.add(8n, Nat.mul(8n, List.length(&2, U32, rest))),
            nat.mul.succ_r(8n, List.length(&2, U32, rest))),
          Equal.sym(Nat, Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest))), Nat.add(k, Nat.add(8n, Nat.mul(8n, List.length(&2, U32, rest)))),
            K.add.assoc(k, 8n, Nat.mul(8n, List.length(&2, U32, rest)))))
      +hlt_rest: {Nat.is_lt(Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest))), d_bound) == True{} : Bool} =
        (%eq_sum : {Nat.is_lt(_, d_bound) == True{} : Bool}; hlt1)
      +ho_le: {Nat.is_le(off, Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest)))) == True{} : Bool} =
        (%K.add.comm(Nat.mul(8n, List.length(&2, U32, rest)), off) : {Nat.is_le(off, _) == True{} : Bool};
         nat.le.add_left(off, Nat.mul(8n, List.length(&2, U32, rest))))
      +ho_lt: {Nat.is_lt(off, d_bound) == True{} : Bool} =
        nat.le_lt.trans(off, Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest))), d_bound, ho_le, hlt_rest)
      +hgt_addr: {XW.U64.lt_u(Word.sub(64n, rsp0, XW.U64.from_nat(d_bound)), addr) == True{} : Bool} =
        Ct.sub_nat.lt_of_gt(rsp0, off, d_bound, hsp_hi, ho_lt, hd_le)
      +hoff_al: St.Aligned8(XW.U64.from_nat(off)) = Ct.aligned8.from_nat_add8(k, hk_al)
      +ha_al: St.Aligned8(addr) = Ct.aligned8.sub(rsp0, XW.U64.from_nat(off), hsp_al, hoff_al)
      +e0 = Equal.trans(Word(64n), St.Bytes.load64(xb2, addr), St.Bytes.load64(xb1, addr), XE.Regs.get(rs0, r),
        Op.below.load64_gt(xb1, xb2, Word.sub(64n, rsp0, XW.U64.from_nat(d_bound)), addr, ha_al, hgt_addr, hb), h0)
      (e0, saved_at.below(rest, xb1, xb2, rsp0, off, d_bound, rs0, hsp_al, hoff_al, hsp_hi, hd_le, hlt_rest, hb, hr))

def u32.min.le_r.go(c: Bool, +x: Word(32n), +y: Word(32n), +ec: {U32.is_lt(U32{x}, U32{y}) == c : Bool}) ->
  {U32.is_le(U32.min(U32{x}, U32{y}), U32{y}) == True{} : Bool}:
  match c ec:
    case True{} ht:
      %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) : {U32.is_le(Bool.pick(U32, _, U32{x}, U32{y}), U32{y}) == True{} : Bool}
      u32.lt.to_le(U32{x}, U32{y}, ht)
    case False{} hf:
      %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {U32.is_le(Bool.pick(U32, _, U32{x}, U32{y}), U32{y}) == True{} : Bool}
      u32.le.refl(U32{y})

def u32.min.le_r(a: U32, b: U32) -> {U32.is_le(U32.min(a, b), b) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      u32.min.le_r.go(U32.is_lt(U32{x}, U32{y}), x, y, {==})

def u32.lt_min_of_lt.go(c: Bool, +i: U32, +x: Word(32n), +y: Word(32n), ec: {U32.is_lt(U32{x}, U32{y}) == c : Bool},
  ha: {U32.is_lt(i, U32{x}) == True{} : Bool}, hb: {U32.is_lt(i, U32{y}) == True{} : Bool}) ->
  {U32.is_lt(i, U32.min(U32{x}, U32{y})) == True{} : Bool}:
  match c ec:
    case True{} ht:
      %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) : {U32.is_lt(i, Bool.pick(U32, _, U32{x}, U32{y})) == True{} : Bool}
      ha
    case False{} hf:
      %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {U32.is_lt(i, Bool.pick(U32, _, U32{x}, U32{y})) == True{} : Bool}
      hb

def u32.lt_min_of_lt(+i: U32, a: U32, b: U32,
  ha: {U32.is_lt(i, a) == True{} : Bool}, hb: {U32.is_lt(i, b) == True{} : Bool}) ->
  {U32.is_lt(i, U32.min(a, b)) == True{} : Bool}:
  match a b ha hb:
    case U32{+x} U32{+y} ha0 hb0:
      u32.lt_min_of_lt.go(U32.is_lt(U32{x}, U32{y}), i, x, y, {==}, ha0, hb0)

def nat.le_succ_to_lt(a: Nat, b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b h:
    case 0n 0n hf: K.ff({False{} == True{} : Bool}, hf)
    case 0n 1n++_ _: {==}
    case 1n++pa 0n hf: K.ff({False{} == True{} : Bool}, hf)
    case 1n++pa 1n++pb h0: nat.le_succ_to_lt(pa, pb, h0)

def u32.to_nat.from_nat(+k: Nat, +h: {N.fits(32n, k) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(k)) == k : Nat}:
  %Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)) : {U32.to_nat(_) == k : Nat}
  N.fits.eq(32n, k, h)

def slot_val.of_regs_prefix.go(lt8: Bool, +rs2: XE.Regs, +rs0: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +i: U32, +base: U32, +elt8: {U32.is_lt(i, 8) == lt8 : Bool},
  hlt_b: {U32.is_lt(i, base) == True{} : Bool}, hpre: RegsPrefix(rs2, rs0, U32.min(base, 8))) ->
  {Iv.SlotVal(rs2, xb, rbp, ctx, i) == Iv.SlotVal(rs0, xb, rbp, ctx, i) : Word(64n)}:
  match lt8 elt8:
    case True{} ht:
      +hlt_sn = u32.lt_min_of_lt(i, base, 8, hlt_b, ht)
      %Equal.sym(Bool, U32.is_lt(i, 8), True{}, ht) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs2, Ob.Slot.reg(i)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, i)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs0, Ob.Slot.reg(i)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, i)))) : Word(64n)}
      regs_prefix.get(rs2, rs0, U32.min(base, 8), i, hlt_sn, ht, hpre)
    case False{} hf:
      %Equal.sym(Bool, U32.is_lt(i, 8), False{}, hf) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs2, Ob.Slot.reg(i)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, i)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs0, Ob.Slot.reg(i)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, i)))) : Word(64n)}
      {==}

def stack_rel.of_regs_prefix(stk: List<&2, Sx.Wasm.Value>, +rs2: XE.Regs, +rs0: XE.Regs, +xb: XM.Bytes,
  +rbp: Word(64n), +ctx: Ob.Ctx, +base: U32,
  +hlen: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(base)) == True{} : Bool},
  +hpre: RegsPrefix(rs2, rs0, U32.min(base, 8)), hstk: Iv.StackRel(rs0, xb, rbp, ctx, stk)) ->
  Iv.StackRel(rs2, xb, rbp, ctx, stk):
  match stk hlen hstk:
    case Nil{} _ _: Unit{}
    case Con{+v, +rest} hlen1 p:
      (h0, hr) = p
      +nr = List.length(&2, Sx.Wasm.Value, rest)
      +h_lt_nat: {Nat.is_lt(nr, U32.to_nat(base)) == True{} : Bool} = nat.le_succ_to_lt(nr, U32.to_nat(base), hlen1)
      +hf_nr: {N.fits(32n, nr) == True{} : Bool} =
        N.fits.le(32n, nr, U32.to_nat(base), Ct.nat.lt.to_le(nr, U32.to_nat(base), h_lt_nat), u32.to_nat.fits32(base))
      +i = U32.from_nat(nr)
      +ei: {U32.to_nat(i) == nr : Nat} = u32.to_nat.from_nat(nr, hf_nr)
      +hlt_b: {U32.is_lt(i, base) == True{} : Bool} =
        u32.lt_of_to_nat_lt(i, base,
          (%Equal.sym(Nat, U32.to_nat(i), nr, ei) : {Nat.is_lt(_, U32.to_nat(base)) == True{} : Bool}; h_lt_nat))
      +e0 = Equal.trans(Word(64n), Iv.SlotVal(rs2, xb, rbp, ctx, i), Iv.SlotVal(rs0, xb, rbp, ctx, i), St.Val64(v),
        slot_val.of_regs_prefix.go(U32.is_lt(i, 8), rs2, rs0, xb, rbp, ctx, i, base, {==}, hlt_b, hpre), h0)
      (e0, stack_rel.of_regs_prefix(rest, rs2, rs0, xb, rbp, ctx, base, Ct.nat.lt.to_le(nr, U32.to_nat(base), h_lt_nat), hpre, hr))

# 4.1. Emit.call fast path (base == 0)
# ------------------------------------

def CallFastEnterOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +u: U32, +k: U32, +ctx: Ob.Ctx, +d: U32, +over_vs: List<&2, Sx.Wasm.Value>) -> Data:
  +bs = Xe.pure.bs(o => Ob.Emit.call(u, k, ctx, d, o), Xe.pure.call(u, k, ctx, d))
  +rip_ret = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs)))
  +rsp = XE.Regs.get(rs, 4)
  +off = U32.shln(u, 4n)
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.Regs, rs_end =>
  Sigma<&2, &2, XM.Bytes, xb1 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2({Nat.is_ge(steps, 1n) == True{} : Bool},
    K.P2({Nat.is_le(steps, Nat.add(12n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Env.with_call(e), rs_end, St.Bytes.store64(xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rip_ret), bits2)),
    K.P2({XE.Regs.rip(rs_end) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 4) == Word.sub(64n, rsp, XW.U64.from_nat(8n)) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 14) == St.FnTab.va() : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 15) == St.Data.va() : Word(64n)},
    K.P2(Op.SlotRegsEx(rs, rs_end, 3),
    K.P2(Op.BelowEq(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n))),
    K.P2(OverEq(xb1, xb2),
         OverArgs(St.Bytes.store64(xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rip_ret), 128, over_vs))))))))))))))>>>>>

def CallOosOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +bound: Nat) -> Data:
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.State, s_pre =>
    K.P2({Nat.is_le(steps, bound) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), s_pre),
         {XE.Exec.step(s_pre) == XE.Step.out_of_stack{} : XE.Step}))>>

def call_fast.p_body(+u: U32, +k: U32, +ctx: Ob.Ctx) ->
  Xe.Pure(o1 => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Copy.args.over(k, 0, ctx, o1)))):
  Xe.pure.then(o => Ob.Copy.args.over(k, 0, ctx, o),
    o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)),
    Xe.pure.copy_args_over(k, 0, ctx),
    Xe.pure.then(o => Ob.X.imm32(Ob.R.r11(), u, o), o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o),
      Xe.pure.imm32(Ob.R.r11(), u), Xe.pure.bytes([73, 193, 227, 4, 67, 255, 20, 30])))

def call_fast.bs_eq(+u: U32, +k: U32, +ctx: Ob.Ctx, +d: U32,
  +ez: {U32.is_zero(U32.sub(d, k)) == True{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.call(u, k, ctx, d, o), Xe.pure.call(u, k, ctx, d)) ==
   K.app(Word(8n), Xe.pure.bs(o => Ob.Copy.args.over(k, 0, ctx, o), Xe.pure.copy_args_over(k, 0, ctx)),
     K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), u, o), Xe.pure.imm32(Ob.R.r11(), u)),
       K.app(Word(8n), [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)],
                       [Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)]))) : Bs()}:
  +base = U32.sub(d, k)
  +e1: {Xe.pure.bs(o => Ob.Emit.call(u, k, ctx, d, o), Xe.pure.call(u, k, ctx, d)) ==
        Xe.pure.bs(o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Copy.args.over(k, 0, ctx, o))), call_fast.p_body(u, k, ctx)) : Bs()} =
    (%Equal.sym(Bool, U32.is_zero(base), True{}, ez) :
      {Xe.pure.bs(o => Ob.If.out(_,
          o1 => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Copy.args.over(k, 0, ctx, o1))),
          o1 => Ob.Emit.call.slow(u, k, base, ctx, o1), o),
        Xe.pure.if(_,
          o1 => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Copy.args.over(k, 0, ctx, o1))),
          o1 => Ob.Emit.call.slow(u, k, base, ctx, o1), call_fast.p_body(u, k, ctx), Xe.pure.call.slow(u, k, base, ctx))) ==
       Xe.pure.bs(o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Copy.args.over(k, 0, ctx, o))), call_fast.p_body(u, k, ctx)) : Bs()}; {==})
  +bs_c = Xe.pure.bs(o => Ob.Copy.args.over(k, 0, ctx, o), Xe.pure.copy_args_over(k, 0, ctx))
  +bs_i = Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), u, o), Xe.pure.imm32(Ob.R.r11(), u))
  +bs_tail = Xe.pure.bs(o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o), Xe.pure.bytes([73, 193, 227, 4, 67, 255, 20, 30]))
  +e2 = Xe.pure.bs.then(o => Ob.Copy.args.over(k, 0, ctx, o),
    o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)),
    Xe.pure.copy_args_over(k, 0, ctx),
    Xe.pure.then(o => Ob.X.imm32(Ob.R.r11(), u, o), o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o),
      Xe.pure.imm32(Ob.R.r11(), u), Xe.pure.bytes([73, 193, 227, 4, 67, 255, 20, 30])))
  +e3 = Xe.pure.bs.then(o => Ob.X.imm32(Ob.R.r11(), u, o), o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o),
    Xe.pure.imm32(Ob.R.r11(), u), Xe.pure.bytes([73, 193, 227, 4, 67, 255, 20, 30]))
  Equal.trans(Bs(), Xe.pure.bs(o => Ob.Emit.call(u, k, ctx, d, o), Xe.pure.call(u, k, ctx, d)),
    K.app(Word(8n), bs_c, Xe.pure.bs(o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)),
      Xe.pure.then(o => Ob.X.imm32(Ob.R.r11(), u, o), o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o),
        Xe.pure.imm32(Ob.R.r11(), u), Xe.pure.bytes([73, 193, 227, 4, 67, 255, 20, 30])))),
    K.app(Word(8n), bs_c, K.app(Word(8n), bs_i,
      K.app(Word(8n), [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)],
                      [Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)]))),
    Equal.trans(Bs(), Xe.pure.bs(o => Ob.Emit.call(u, k, ctx, d, o), Xe.pure.call(u, k, ctx, d)),
      Xe.pure.bs(o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Copy.args.over(k, 0, ctx, o))), call_fast.p_body(u, k, ctx)),
      K.app(Word(8n), bs_c, Xe.pure.bs(o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)),
        Xe.pure.then(o => Ob.X.imm32(Ob.R.r11(), u, o), o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o),
          Xe.pure.imm32(Ob.R.r11(), u), Xe.pure.bytes([73, 193, 227, 4, 67, 255, 20, 30])))), e1, e2),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), bs_c, z),
      Xe.pure.bs(o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)),
        Xe.pure.then(o => Ob.X.imm32(Ob.R.r11(), u, o), o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o),
          Xe.pure.imm32(Ob.R.r11(), u), Xe.pure.bytes([73, 193, 227, 4, 67, 255, 20, 30]))),
      K.app(Word(8n), bs_i, bs_tail), e3))

def step.call_fast_enter(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +u: U32, +k: U32, +ctx: Ob.Ctx, +d: U32, +lim: U32, +over_vs: List<&2, Sx.Wasm.Value>,
  +ez: {U32.is_zero(U32.sub(d, k)) == True{} : Bool},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28673) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hu_lt: {U32.is_lt(u, 268435456) == True{} : Bool},
  +hnc: {H.carry(1048576, U32.shln(u, 4n)) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, U32.shln(u, 4n)), 8) == False{} : Bool},
  +hle_bss: {U32.is_le(U32.add(U32.add(1048576, U32.shln(u, 4n)), 8), Mc.Env.bss(e)) == True{} : Bool},
  +hgr: {XE.Calls.grant(Env.calls(e), 1n+Mc.Env.depth(e)) == True{} : Bool},
  +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +evlen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hfit: Op.LocalsFit(Ob.Spill.slot(ctx, 8), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp_args: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, 8), over_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.call(u, k, ctx, d, o), Xe.pure.call(u, k, ctx, d)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  CallFastEnterOk(e, rs, xb, bits, u, k, ctx, d, over_vs):
  +rip0 = XE.Regs.rip(rs)
  +rsp = XE.Regs.get(rs, 4)
  +off = U32.shln(u, 4n)
  +bs_all = Xe.pure.bs(o => Ob.Emit.call(u, k, ctx, d, o), Xe.pure.call(u, k, ctx, d))
  +bs_c = Xe.pure.bs(o => Ob.Copy.args.over(k, 0, ctx, o), Xe.pure.copy_args_over(k, 0, ctx))
  +bs_i = Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), u, o), Xe.pure.imm32(Ob.R.r11(), u))
  +bs_shl: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)]
  +bs_call: Bs() = [Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)]
  +ebs = call_fast.bs_eq(u, k, ctx, d, ez)
  +hc_sp: Mc.CodeSpan(K.app(Word(8n), bs_c, K.app(Word(8n), bs_i, K.app(Word(8n), bs_shl, bs_call))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0) =
    (%ebs : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0); hc)
  +hc1 = Mc.code_span.l(bs_c, K.app(Word(8n), bs_i, K.app(Word(8n), bs_shl, bs_call)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_sp)
  +hc234 = Mc.code_span.r(bs_c, K.app(Word(8n), bs_i, K.app(Word(8n), bs_shl, bs_call)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_sp)
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_c)))
  +hc2 = Mc.code_span.l(bs_i, K.app(Word(8n), bs_shl, bs_call), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc234)
  +hc34 = Mc.code_span.r(bs_i, K.app(Word(8n), bs_shl, bs_call), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc234)
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(6n))
  +hc3 = Mc.code_span.l(bs_shl, bs_call, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hc34)
  +hc4 = Mc.code_span.r(bs_shl, bs_call, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hc34)
  +rip3 = Word.add(64n, rip2, XW.U64.from_nat(4n))
  +rip4 = Word.add(64n, rip3, XW.U64.from_nat(4n))
  +rip_ret = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_all)))
  +elen_all: {List.length(&2, Word(8n), bs_all) == Nat.add(List.length(&2, Word(8n), bs_c), 14n) : Nat} =
    Equal.trans(Nat, List.length(&2, Word(8n), bs_all),
      List.length(&2, Word(8n), K.app(Word(8n), bs_c, K.app(Word(8n), bs_i, K.app(Word(8n), bs_shl, bs_call)))),
      Nat.add(List.length(&2, Word(8n), bs_c), 14n),
      Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), bs_all, K.app(Word(8n), bs_c, K.app(Word(8n), bs_i, K.app(Word(8n), bs_shl, bs_call))), ebs),
      Equal.trans(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs_c, K.app(Word(8n), bs_i, K.app(Word(8n), bs_shl, bs_call)))),
        Nat.add(List.length(&2, Word(8n), bs_c), List.length(&2, Word(8n), K.app(Word(8n), bs_i, K.app(Word(8n), bs_shl, bs_call)))),
        Nat.add(List.length(&2, Word(8n), bs_c), 14n),
        K.len.app(Word(8n), bs_c, K.app(Word(8n), bs_i, K.app(Word(8n), bs_shl, bs_call))), {==}))
  +erip_tot: {rip4 == rip_ret : Word(64n)} =
    Equal.trans(Word(64n), rip4, Word.add(64n, rip1, XW.U64.from_nat(14n)), rip_ret,
      Equal.trans(Word(64n), rip4, Word.add(64n, rip2, XW.U64.from_nat(8n)), Word.add(64n, rip1, XW.U64.from_nat(14n)),
        Mc.add.rip.assoc(rip2, 4n, 4n), Mc.add.rip.assoc(rip1, 6n, 8n)),
      Equal.trans(Word(64n), Word.add(64n, rip1, XW.U64.from_nat(14n)), Word.add(64n, rip0, XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs_c), 14n))), rip_ret,
        Mc.add.rip.assoc(rip0, List.length(&2, Word(8n), bs_c), 14n),
        Equal.cong(Nat, Word(64n), z => Word.add(64n, rip0, XW.U64.from_nat(z)), Nat.add(List.length(&2, Word(8n), bs_c), 14n), List.length(&2, Word(8n), bs_all),
          Equal.sym(Nat, List.length(&2, Word(8n), bs_all), Nat.add(List.length(&2, Word(8n), bs_c), 14n), elen_all))))
  +hr_sp1 = sub_nat.sr(rsp, 8n, hsp_hi, hsp_le, {==})
  # Step 1: Copy.args.over(k, 0, ctx)
  +p1 = step.copy_args_over(e, rs, xb, bits, k, 0, ctx, lim, over_vs, er15,
    hsp_al, hsp_hi, hsp_le, hbp_al, hbp_hi, hbp_le, hbss, hsp_below, evlen, hfit, hov_fit, hsp_args, cs, hc1)
  use_copy_args_over(e, rs, xb, bits, k, 0, ctx, over_vs, p1, CallFastEnterOk(e, rs, xb, bits, u, k, ctx, d, over_vs),
    +k1 => +rs1 => +xb1 => +xb2 => hk1_le => hs1 => +erip1 => +hb1 => +ho2 => hov2 => +e1_4 => +e1_5 => +e1_12 => +e1_13 => +e1_14 => +e1_15 => +hsl1 =>
      +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb1)
      +cs2 = over.code_same(xb1, xb2, Mc.Env.m0(e), ho2, cs1)
      # Step 2: imm32 r11, u
      +hc2_1: Mc.CodeSpan(bs_i, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs_i, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2)
      +hs2 = Mc.step.imm32(e, rs1, xb2, bits, 11, u, {==}, cs2, hc2_1)
      +rip2_r = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(6n))
      +rs2 = XE.Regs.set(XE.Regs.set_rip(rs1, rip2_r), 11, H.W64(0, u))
      +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2_r, rip2, Ct.rip.set_rip_set(rs1, rip2_r, 11, H.W64(0, u), {==}),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(6n)), XE.Regs.rip(rs1), rip1, erip1))
      # Step 3: shl r11, 4
      +hc3_2: Mc.CodeSpan(bs_shl, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(bs_shl, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3)
      use_shl_r11_4(e, rs2, xb2, bits, step.shl_r11_4(e, rs2, xb2, bits, cs2, hc3_2), CallFastEnterOk(e, rs, xb, bits, u, k, ctx, d, over_vs),
        +fl => +bits2 => hs3 =>
          +rip3_r = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(4n))
          +v11 = XW.U64.shl6(XE.Regs.get(rs2, 11), XW.U64.from_nat(4n))
          +rs3 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3_r), fl), 11, v11)
          +erip3: {XE.Regs.rip(rs3) == rip3 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3_r, rip3, Ct.rip.set_rip_fl_set(rs2, rip3_r, fl, 11, v11, {==}),
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs2), rip2, erip2))
          +e3_11: {XE.Regs.get(rs3, 11) == H.W64(0, off) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 11), v11, H.W64(0, off),
              St.regs.get.set.eq(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3_r), fl), 11, v11, {==}),
              Equal.trans(Word(64n), v11, XW.U64.shl6(H.W64(0, u), XW.U64.from_nat(4n)), H.W64(0, off),
                Equal.cong(Word(64n), Word(64n), z => XW.U64.shl6(z, XW.U64.from_nat(4n)), XE.Regs.get(rs2, 11), H.W64(0, u),
                  St.regs.get.set.eq(XE.Regs.set_rip(rs1, rip2_r), 11, H.W64(0, u), {==})),
                shl4.w64_zero(u, hu_lt)))
          +e3_4: {XE.Regs.get(rs3, 4) == rsp : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 4), XE.Regs.get(rs2, 4), rsp, Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl, 11, v11, 4, {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs2, 4), XE.Regs.get(rs1, 4), rsp, Ct.get_other.set_rip_set(rs1, rip2_r, 11, H.W64(0, u), 4, {==}, {==}, {==}), e1_4))
          +e3_5: {XE.Regs.get(rs3, 5) == XE.Regs.get(rs, 5) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), XE.Regs.get(rs, 5), Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl, 11, v11, 5, {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), Ct.get_other.set_rip_set(rs1, rip2_r, 11, H.W64(0, u), 5, {==}, {==}, {==}), e1_5))
          +e3_12: {XE.Regs.get(rs3, 12) == XE.Regs.get(rs, 12) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 12), XE.Regs.get(rs2, 12), XE.Regs.get(rs, 12), Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl, 11, v11, 12, {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), Ct.get_other.set_rip_set(rs1, rip2_r, 11, H.W64(0, u), 12, {==}, {==}, {==}), e1_12))
          +e3_13: {XE.Regs.get(rs3, 13) == XE.Regs.get(rs, 13) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 13), XE.Regs.get(rs2, 13), XE.Regs.get(rs, 13), Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl, 11, v11, 13, {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), Ct.get_other.set_rip_set(rs1, rip2_r, 11, H.W64(0, u), 13, {==}, {==}, {==}), e1_13))
          +e3_14: {XE.Regs.get(rs3, 14) == St.FnTab.va() : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), St.FnTab.va(), Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl, 11, v11, 14, {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), St.FnTab.va(), Ct.get_other.set_rip_set(rs1, rip2_r, 11, H.W64(0, u), 14, {==}, {==}, {==}),
                Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), e1_14, er14)))
          +e3_15: {XE.Regs.get(rs3, 15) == St.Data.va() : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), St.Data.va(), Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl, 11, v11, 15, {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), St.Data.va(), Ct.get_other.set_rip_set(rs1, rip2_r, 11, H.W64(0, u), 15, {==}, {==}, {==}),
                Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), e1_15, er15)))
          +hsl3: Op.SlotRegsEx(rs, rs3, 3) =
            Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3_r), fl), 11, v11, {==}, {==},
              Op.slot_regs_eq.set_flags(rs, XE.Regs.set_rip(rs2, rip3_r), fl,
                Op.slot_regs_eq.set_rip(rs, rs2, rip3_r,
                  Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs1, rip2_r), 11, H.W64(0, u), {==}, {==},
                    Op.slot_regs_eq.set_rip(rs, rs1, rip2_r, hsl1)))))
          # Step 4: call qword [r14 + r11]
          +hr_sp3: Iv.StackRange(Word.sub(64n, XE.Regs.get(rs3, 4), XW.U64.from_nat(8n))) =
            (%Equal.sym(Word(64n), XE.Regs.get(rs3, 4), rsp, e3_4) : Iv.StackRange(Word.sub(64n, _, XW.U64.from_nat(8n))); hr_sp1)
          +hc4_3: Mc.CodeSpan(bs_call, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3, erip3) : Mc.CodeSpan(bs_call, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4)
          +hs4_raw = step.call_fn.ok.go(e, rs3, xb2, bits2, off, e3_14, e3_11, hnc, hnc8, hle_bss, hr_sp3, hgr, cs2, hc4_3)
          +rip4_r = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(4n))
          +erip4_r: {rip4_r == rip_ret : Word(64n)} =
            Equal.trans(Word(64n), rip4_r, rip4, rip_ret,
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs3), rip3, erip3), erip_tot)
          +sp3_1 = Word.sub(64n, XE.Regs.get(rs3, 4), XW.U64.from_nat(8n))
          +esp3_1: {sp3_1 == Word.sub(64n, rsp, XW.U64.from_nat(8n)) : Word(64n)} =
            Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs3, 4), rsp, e3_4)
          +rs4 = XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off))))
          +xb3_raw = St.Bytes.store64(xb2, sp3_1, rip4_r)
          +xb3 = St.Bytes.store64(xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rip_ret)
          +exb3: {xb3_raw == xb3 : XM.Bytes} =
            (%Equal.sym(Word(64n), sp3_1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), esp3_1) : {St.Bytes.store64(xb2, _, rip4_r) == xb3 : XM.Bytes};
             %Equal.sym(Word(64n), rip4_r, rip_ret, erip4_r) : {St.Bytes.store64(xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n)), _) == xb3 : XM.Bytes}; {==})
          +hs4: XSt.Steps(1n, Mc.StateOf(e, rs3, xb2, bits2), Mc.StateOf(Env.with_call(e), rs4, xb3, bits2)) =
            (%exb3 : XSt.Steps(1n, Mc.StateOf(e, rs3, xb2, bits2), Mc.StateOf(Env.with_call(e), rs4, _, bits2)); hs4_raw)
          +hs_all_raw = XSt.steps.trans(k1, 3n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb2, bits), Mc.StateOf(Env.with_call(e), rs4, xb3, bits2), hs1,
            XSt.steps.trans(1n, 2n, Mc.StateOf(e, rs1, xb2, bits), Mc.StateOf(e, rs2, xb2, bits), Mc.StateOf(Env.with_call(e), rs4, xb3, bits2), hs2,
              XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs2, xb2, bits), Mc.StateOf(e, rs3, xb2, bits2), Mc.StateOf(Env.with_call(e), rs4, xb3, bits2), hs3, hs4)))
          +ktot = Nat.add(3n, k1)
          +hs_all: XSt.Steps(ktot, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Env.with_call(e), rs4, xb3, bits2)) =
            (%K.add.comm(k1, 3n) : XSt.Steps(_, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Env.with_call(e), rs4, xb3, bits2)); hs_all_raw)
          +hbound: {Nat.is_le(ktot, Nat.add(12n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))) == True{} : Bool} =
            (%K.add.assoc(3n, 9n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))) : {Nat.is_le(Nat.add(3n, k1), _) == True{} : Bool};
             nat.le.add_both(3n, 3n, k1, Nat.add(9n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))), {==}, hk1_le))
          # FnTab load64 unchanged from xb to xb2
          +hfn_al = Op.u32.aligned8.add(1048576, off, ({==}, ({==}, {==})), Op.u32.aligned8.shl4(u))
          +hfn_ge: {U32.is_le(1048576, U32.add(1048576, off)) == True{} : Bool} =
            Op.u32.ge.to_le(U32.add(1048576, off), 1048576, XMm.u32.add.ge_l(1048576, off, hnc))
          +etgt: {St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off))) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)} =
            Equal.trans(Word(64n), St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off))),
              St.Bytes.load64(xb1, H.W64(256, U32.add(1048576, off))),
              St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))),
              over.load64_ge1048576(xb1, xb2, U32.add(1048576, off), ho2, hfn_al, hfn_ge),
              below.load64_hi256(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), U32.add(1048576, off), hfn_al, hb1))
          +erip4: {XE.Regs.rip(rs4) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs4), St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off))),
              St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))),
              Mc.regs.rip.set_rip(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off)))), etgt)
          +e4_4: {XE.Regs.get(rs4, 4) == Word.sub(64n, rsp, XW.U64.from_nat(8n)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs4, 4), sp3_1, Word.sub(64n, rsp, XW.U64.from_nat(8n)),
              Equal.trans(Word(64n), XE.Regs.get(rs4, 4), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 4), sp3_1,
                St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 4, St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off)))),
                St.regs.get.set.eq(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1, {==})), esp3_1)
          +e4_5 = Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(rs3, 5), XE.Regs.get(rs, 5),
            Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 5), XE.Regs.get(rs3, 5),
              St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 5, St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off)))),
              Ct.get_other.set_rip_set(rs3, rip4_r, 4, sp3_1, 5, {==}, {==}, {==})), e3_5)
          +e4_12 = Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(rs3, 12), XE.Regs.get(rs, 12),
            Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 12), XE.Regs.get(rs3, 12),
              St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 12, St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off)))),
              Ct.get_other.set_rip_set(rs3, rip4_r, 4, sp3_1, 12, {==}, {==}, {==})), e3_12)
          +e4_13 = Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(rs3, 13), XE.Regs.get(rs, 13),
            Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 13), XE.Regs.get(rs3, 13),
              St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 13, St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off)))),
              Ct.get_other.set_rip_set(rs3, rip4_r, 4, sp3_1, 13, {==}, {==}, {==})), e3_13)
          +e4_14 = Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(rs3, 14), St.FnTab.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 14), XE.Regs.get(rs3, 14),
              St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 14, St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off)))),
              Ct.get_other.set_rip_set(rs3, rip4_r, 4, sp3_1, 14, {==}, {==}, {==})), e3_14)
          +e4_15 = Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(rs3, 15), St.Data.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 15), XE.Regs.get(rs3, 15),
              St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), 15, St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off)))),
              Ct.get_other.set_rip_set(rs3, rip4_r, 4, sp3_1, 15, {==}, {==}, {==})), e3_15)
          +hsl4: Op.SlotRegsEx(rs, rs4, 3) =
            Op.slot_regs_eq.set_rip(rs, XE.Regs.set(XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1), St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off))),
              Op.slot_regs_eq.set_reserved(rs, XE.Regs.set_rip(rs3, rip4_r), 4, sp3_1, {==}, {==},
                Op.slot_regs_eq.set_rip(rs, rs3, rip4_r, hsl3)))
          +hov3 = over_args.store64_stack(over_vs, xb2, 128, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rip_ret,
            Ct.aligned8.sub(rsp, XW.U64.from_nat(8n), hsp_al, ({==}, ({==}, {==}))), hr_sp1, ({==}, ({==}, {==})), hov2)
          (ktot, (rs4, (xb1, (xb2, (bits2, ({==}, (hbound, (hs_all, (erip4, (e4_4, (e4_5, (e4_12, (e4_13, (e4_14, (e4_15, (hsl4, (hb1, (ho2, hov3))))))))))))))))))))

def step.call_fast_oos(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +u: U32, +k: U32, +ctx: Ob.Ctx, +d: U32, +lim: U32, +over_vs: List<&2, Sx.Wasm.Value>,
  +ez: {U32.is_zero(U32.sub(d, k)) == True{} : Bool},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28673) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hu_lt: {U32.is_lt(u, 268435456) == True{} : Bool},
  +hnc: {H.carry(1048576, U32.shln(u, 4n)) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, U32.shln(u, 4n)), 8) == False{} : Bool},
  +hle_bss: {U32.is_le(U32.add(U32.add(1048576, U32.shln(u, 4n)), 8), Mc.Env.bss(e)) == True{} : Bool},
  +hgr: {XE.Calls.grant(Env.calls(e), 1n+Mc.Env.depth(e)) == False{} : Bool},
  +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +evlen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hfit: Op.LocalsFit(Ob.Spill.slot(ctx, 8), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp_args: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, 8), over_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.call(u, k, ctx, d, o), Xe.pure.call(u, k, ctx, d)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  CallOosOk(e, rs, xb, bits, Nat.add(11n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))):
  +bnd = Nat.add(11n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))
  +rip0 = XE.Regs.rip(rs)
  +rsp = XE.Regs.get(rs, 4)
  +off = U32.shln(u, 4n)
  +bs_c = Xe.pure.bs(o => Ob.Copy.args.over(k, 0, ctx, o), Xe.pure.copy_args_over(k, 0, ctx))
  +bs_i = Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), u, o), Xe.pure.imm32(Ob.R.r11(), u))
  +bs_shl: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)]
  +bs_call: Bs() = [Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)]
  +ebs = call_fast.bs_eq(u, k, ctx, d, ez)
  +hc_sp: Mc.CodeSpan(K.app(Word(8n), bs_c, K.app(Word(8n), bs_i, K.app(Word(8n), bs_shl, bs_call))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0) =
    (%ebs : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0); hc)
  +hc1 = Mc.code_span.l(bs_c, K.app(Word(8n), bs_i, K.app(Word(8n), bs_shl, bs_call)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_sp)
  +hc234 = Mc.code_span.r(bs_c, K.app(Word(8n), bs_i, K.app(Word(8n), bs_shl, bs_call)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_sp)
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_c)))
  +hc2 = Mc.code_span.l(bs_i, K.app(Word(8n), bs_shl, bs_call), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc234)
  +hc34 = Mc.code_span.r(bs_i, K.app(Word(8n), bs_shl, bs_call), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hc234)
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(6n))
  +hc3 = Mc.code_span.l(bs_shl, bs_call, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hc34)
  +hc4 = Mc.code_span.r(bs_shl, bs_call, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hc34)
  +rip3 = Word.add(64n, rip2, XW.U64.from_nat(4n))
  +p1 = step.copy_args_over(e, rs, xb, bits, k, 0, ctx, lim, over_vs, er15,
    hsp_al, hsp_hi, hsp_le, hbp_al, hbp_hi, hbp_le, hbss, hsp_below, evlen, hfit, hov_fit, hsp_args, cs, hc1)
  use_copy_args_over(e, rs, xb, bits, k, 0, ctx, over_vs, p1, CallOosOk(e, rs, xb, bits, bnd),
    +k1 => +rs1 => +xb1 => +xb2 => hk1_le => hs1 => +erip1 => +hb1 => +ho2 => _ => _ => _ => _ => _ => +e1_14 => _ => _ =>
      +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb1)
      +cs2 = over.code_same(xb1, xb2, Mc.Env.m0(e), ho2, cs1)
      +hc2_1: Mc.CodeSpan(bs_i, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs_i, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2)
      +hs2 = Mc.step.imm32(e, rs1, xb2, bits, 11, u, {==}, cs2, hc2_1)
      +rip2_r = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(6n))
      +rs2 = XE.Regs.set(XE.Regs.set_rip(rs1, rip2_r), 11, H.W64(0, u))
      +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2_r, rip2, Ct.rip.set_rip_set(rs1, rip2_r, 11, H.W64(0, u), {==}),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(6n)), XE.Regs.rip(rs1), rip1, erip1))
      +hc3_2: Mc.CodeSpan(bs_shl, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(bs_shl, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3)
      use_shl_r11_4(e, rs2, xb2, bits, step.shl_r11_4(e, rs2, xb2, bits, cs2, hc3_2), CallOosOk(e, rs, xb, bits, bnd),
        +fl => +bits2 => hs3 =>
          +rip3_r = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(4n))
          +v11 = XW.U64.shl6(XE.Regs.get(rs2, 11), XW.U64.from_nat(4n))
          +rs3 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3_r), fl), 11, v11)
          +erip3: {XE.Regs.rip(rs3) == rip3 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3_r, rip3, Ct.rip.set_rip_fl_set(rs2, rip3_r, fl, 11, v11, {==}),
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs2), rip2, erip2))
          +e3_11: {XE.Regs.get(rs3, 11) == H.W64(0, off) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 11), v11, H.W64(0, off),
              St.regs.get.set.eq(XE.Regs.set_flags(XE.Regs.set_rip(rs2, rip3_r), fl), 11, v11, {==}),
              Equal.trans(Word(64n), v11, XW.U64.shl6(H.W64(0, u), XW.U64.from_nat(4n)), H.W64(0, off),
                Equal.cong(Word(64n), Word(64n), z => XW.U64.shl6(z, XW.U64.from_nat(4n)), XE.Regs.get(rs2, 11), H.W64(0, u),
                  St.regs.get.set.eq(XE.Regs.set_rip(rs1, rip2_r), 11, H.W64(0, u), {==})),
                shl4.w64_zero(u, hu_lt)))
          +e3_14: {XE.Regs.get(rs3, 14) == St.FnTab.va() : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), St.FnTab.va(), Ct.get_other.set_rip_fl_set(rs2, rip3_r, fl, 11, v11, 14, {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), St.FnTab.va(), Ct.get_other.set_rip_set(rs1, rip2_r, 11, H.W64(0, u), 14, {==}, {==}, {==}),
                Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), e1_14, er14)))
          +hc4_3: Mc.CodeSpan(bs_call, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3, erip3) : Mc.CodeSpan(bs_call, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4)
          +hoos = step.call_fn.oos(e, rs3, xb2, bits2, off, e3_14, e3_11, hnc, hnc8, hle_bss, hgr, cs2, hc4_3)
          +hs_pre_raw = XSt.steps.trans(k1, 2n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb2, bits), Mc.StateOf(e, rs3, xb2, bits2), hs1,
            XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs1, xb2, bits), Mc.StateOf(e, rs2, xb2, bits), Mc.StateOf(e, rs3, xb2, bits2), hs2, hs3))
          +hs_pre: XSt.Steps(Nat.add(2n, k1), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs3, xb2, bits2)) =
            (%K.add.comm(k1, 2n) : XSt.Steps(_, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs3, xb2, bits2)); hs_pre_raw)
          +hbound: {Nat.is_le(Nat.add(2n, k1), bnd) == True{} : Bool} =
            (%K.add.assoc(2n, 9n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))) : {Nat.is_le(Nat.add(2n, k1), _) == True{} : Bool};
             nat.le.add_both(2n, 2n, k1, Nat.add(9n, Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))), {==}, hk1_le))
          (Nat.add(2n, k1), (Mc.StateOf(e, rs3, xb2, bits2), (hbound, (hs_pre, hoos))))))

# 4.2. Emit.call slow path (base > 0): enter, oos, and resume
# -----------------------------------------------------------

def slot_regs_ex.of_regs15(+rs0: XE.Regs, +rs1: XE.Regs, +h: Ct.Regs15Eq(rs1, rs0)) -> Op.SlotRegsEx(rs0, rs1, 3):
  (Ct.regs15.get(rs1, rs0, 0, {==}, {==}, h),
  (Ct.regs15.get(rs1, rs0, 1, {==}, {==}, h),
  (Ct.regs15.get(rs1, rs0, 2, {==}, {==}, h),
  (Ct.regs15.get(rs1, rs0, 6, {==}, {==}, h),
  (Ct.regs15.get(rs1, rs0, 7, {==}, {==}, h),
  (Ct.regs15.get(rs1, rs0, 8, {==}, {==}, h),
  (Ct.regs15.get(rs1, rs0, 9, {==}, {==}, h),
   Ct.regs15.get(rs1, rs0, 10, {==}, {==}, h))))))))

def slot_reg.ne3(i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}) -> {U32.is_eq(Ob.Slot.reg(i), 3) == False{} : Bool}:
  u32.lt8.elim(u => {U32.is_eq(Ob.Slot.reg(u), 3) == False{} : Bool}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def slot_val.of_slot_eq.go(lt8: Bool, +rs0: XE.Regs, +rs1: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +d: U32, +elt8: {U32.is_lt(d, 8) == lt8 : Bool}, +hsl: Op.SlotRegsEx(rs0, rs1, 3)) ->
  {Iv.SlotVal(rs1, xb, rbp, ctx, d) == Iv.SlotVal(rs0, xb, rbp, ctx, d) : Word(64n)}:
  match lt8 elt8:
    case True{} ht:
      %Equal.sym(Bool, U32.is_lt(d, 8), True{}, ht) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs1, Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs0, Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      Op.slot_regs_ex.get(rs0, rs1, 3, d, ht, slot_reg.ne3(d, ht), hsl)
    case False{} hf:
      %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hf) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs1, Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs0, Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      {==}

def aligned8.save_pad(sn: U32, hle8: {U32.is_le(sn, 8) == True{} : Bool}) ->
  St.Aligned8(XW.U64.from_nat(Nat.add(Nat.mul(8n, U32.to_nat(sn)), Bool.pick(Nat, U32.is_eq(U32.and(sn, 1), 1), 8n, 0n)))):
  u32.le8.elim(+u => St.Aligned8(XW.U64.from_nat(Nat.add(Nat.mul(8n, U32.to_nat(u)), Bool.pick(Nat, U32.is_eq(U32.and(u, 1), 1), 8n, 0n)))),
    sn, hle8,
    ({==}, ({==}, {==})), ({==}, ({==}, {==})), ({==}, ({==}, {==})),
    ({==}, ({==}, {==})), ({==}, ({==}, {==})), ({==}, ({==}, {==})),
    ({==}, ({==}, {==})), ({==}, ({==}, {==})), ({==}, ({==}, {==})))

def shift_args.of_slot_eq(vs: List<&2, Sx.Wasm.Value>, +rs0: XE.Regs, +rs1: XE.Regs, +xb: XM.Bytes,
  +rbp: Word(64n), +ctx: Ob.Ctx, +base: U32, +i: U32,
  +hsl: Op.SlotRegsEx(rs0, rs1, 3), hsa: ShiftArgs(rs0, xb, rbp, ctx, base, i, vs)) ->
  ShiftArgs(rs1, xb, rbp, ctx, base, i, vs):
  match vs hsa:
    case Nil{} _: Unit{}
    case Con{+v, +rest} p:
      (h0, hr) = p
      +d = U32.add(base, i)
      +e0 = Equal.trans(Word(64n), Iv.SlotVal(rs1, xb, rbp, ctx, d), Iv.SlotVal(rs0, xb, rbp, ctx, d), St.Val64(v),
        slot_val.of_slot_eq.go(U32.is_lt(d, 8), rs0, rs1, xb, rbp, ctx, d, {==}, hsl), h0)
      (e0, shift_args.of_slot_eq(rest, rs0, rs1, xb, rbp, ctx, base, U32.inc(i), hsl, hr))

def ShiftSpillFit(+ctx: Ob.Ctx, +base: U32, +i: U32, vs: List<&2, Sx.Wasm.Value>, +lim: U32) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{_, rest}:
      +d = U32.add(base, i)
      K.P2(Bool.pick(Data, U32.is_lt(d, 8), Unit, {U32.is_lt(Ob.Spill.slot(ctx, d), lim) == True{} : Bool}),
           ShiftSpillFit(ctx, base, U32.inc(i), rest, lim))

def slot_val.below.go(lt8: Bool, +rs: XE.Regs, +xb0: XM.Bytes, +xb1: XM.Bytes, +b: Word(64n),
  +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32, +lim: U32,
  +elt8: {U32.is_lt(d, 8) == lt8 : Bool},
  +hbp_al: St.Aligned8(rbp), +hbp_hi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hb_lt: {XW.U64.le_u(b, Iv.SlotAddr(rbp, lim)) == True{} : Bool},
  hfit: Bool.pick(Data, U32.is_lt(d, 8), Unit, {U32.is_lt(Ob.Spill.slot(ctx, d), lim) == True{} : Bool}),
  +hb: Op.BelowEq(xb0, xb1, b)) ->
  {Iv.SlotVal(rs, xb1, rbp, ctx, d) == Iv.SlotVal(rs, xb0, rbp, ctx, d) : Word(64n)}:
  match lt8 elt8:
    case True{} ht:
      %Equal.sym(Bool, U32.is_lt(d, 8), True{}, ht) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb0, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      {==}
    case False{} hf:
      +hs_lt: {U32.is_lt(Ob.Spill.slot(ctx, d), lim) == True{} : Bool} =
        (%hf : Bool.pick(Data, _, Unit, {U32.is_lt(Ob.Spill.slot(ctx, d), lim) == True{} : Bool}); hfit)
      +hgt_lim: {XW.U64.lt_u(Iv.SlotAddr(rbp, lim), Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d))) == True{} : Bool} =
        Op.slot_addr.lt_of_gt(rbp, Ob.Spill.slot(ctx, d), lim, hbp_hi, hs_lt)
      +hgt_b: {XW.U64.lt_u(b, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d))) == True{} : Bool} =
        XMm.cmp.trans.le_lt(64n, b, Iv.SlotAddr(rbp, lim), Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)), hb_lt, hgt_lim)
      %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hf) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb0, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      Op.below.load64_gt(xb0, xb1, b, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)), Iv.slot_addr.aligned8(rbp, Ob.Spill.slot(ctx, d), hbp_al), hgt_b, hb)

def shift_args.below(vs: List<&2, Sx.Wasm.Value>, +rs: XE.Regs, +xb0: XM.Bytes, +xb1: XM.Bytes, +b: Word(64n),
  +rbp: Word(64n), +ctx: Ob.Ctx, +base: U32, +i: U32, +lim: U32,
  +hbp_al: St.Aligned8(rbp), +hbp_hi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hb_lt: {XW.U64.le_u(b, Iv.SlotAddr(rbp, lim)) == True{} : Bool},
  hfit: ShiftSpillFit(ctx, base, i, vs, lim),
  +hb: Op.BelowEq(xb0, xb1, b), hsa: ShiftArgs(rs, xb0, rbp, ctx, base, i, vs)) ->
  ShiftArgs(rs, xb1, rbp, ctx, base, i, vs):
  match vs hfit hsa:
    case Nil{} _ _: Unit{}
    case Con{+v, +rest} pf pa:
      (hf0, pfr) = pf
      (h0, par) = pa
      +d = U32.add(base, i)
      +e0 = Equal.trans(Word(64n), Iv.SlotVal(rs, xb1, rbp, ctx, d), Iv.SlotVal(rs, xb0, rbp, ctx, d), St.Val64(v),
        slot_val.below.go(U32.is_lt(d, 8), rs, xb0, xb1, b, rbp, ctx, d, lim, {==}, hbp_al, hbp_hi, hb_lt, hf0, hb), h0)
      (e0, shift_args.below(rest, rs, xb0, xb1, b, rbp, ctx, base, U32.inc(i), lim, hbp_al, hbp_hi, hb_lt, pfr, hb, par))

def stack_range.hi(+a: Word(64n), hr: Iv.StackRange(a)) -> {U32.is_ge(St.Hi(a), 28672) == True{} : Bool}:
  (hge, _) = hr
  hge

def slot_val.over.go(lt8: Bool, +rs: XE.Regs, +xb0: XM.Bytes, +xb1: XM.Bytes,
  +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32,
  +elt8: {U32.is_lt(d, 8) == lt8 : Bool},
  +hbp_al: St.Aligned8(rbp), +hbp_hi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hbp_le: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool},
  +ho: OverEq(xb0, xb1)) ->
  {Iv.SlotVal(rs, xb1, rbp, ctx, d) == Iv.SlotVal(rs, xb0, rbp, ctx, d) : Word(64n)}:
  match lt8 elt8:
    case True{} ht:
      %Equal.sym(Bool, U32.is_lt(d, 8), True{}, ht) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb0, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      {==}
    case False{} hf:
      +c = Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d))
      +hge = stack_range.hi(c, Op.slot_addr.stack_range(rbp, Ob.Spill.slot(ctx, d), hbp_hi, hbp_le))
      %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hf) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb1, c)) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb0, c)) : Word(64n)}
      over.load64_hi_ne(xb0, xb1, c, ho, Iv.slot_addr.aligned8(rbp, Ob.Spill.slot(ctx, d), hbp_al), over.stack_ne256(c, hge))

def shift_args.over(vs: List<&2, Sx.Wasm.Value>, +rs: XE.Regs, +xb0: XM.Bytes, +xb1: XM.Bytes,
  +rbp: Word(64n), +ctx: Ob.Ctx, +base: U32, +i: U32,
  +hbp_al: St.Aligned8(rbp), +hbp_hi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hbp_le: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool},
  +ho: OverEq(xb0, xb1), hsa: ShiftArgs(rs, xb0, rbp, ctx, base, i, vs)) ->
  ShiftArgs(rs, xb1, rbp, ctx, base, i, vs):
  match vs hsa:
    case Nil{} _: Unit{}
    case Con{+v, +rest} p:
      (h0, par) = p
      +d = U32.add(base, i)
      +e0 = Equal.trans(Word(64n), Iv.SlotVal(rs, xb1, rbp, ctx, d), Iv.SlotVal(rs, xb0, rbp, ctx, d), St.Val64(v),
        slot_val.over.go(U32.is_lt(d, 8), rs, xb0, xb1, rbp, ctx, d, {==}, hbp_al, hbp_hi, hbp_le, ho), h0)
      (e0, shift_args.over(rest, rs, xb0, xb1, rbp, ctx, base, U32.inc(i), hbp_al, hbp_hi, hbp_le, ho, par))

def save_pad.le64(sn: U32, hle8: {U32.is_le(sn, 8) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(8n, U32.to_nat(sn)), Bool.pick(Nat, U32.is_eq(U32.and(sn, 1), 1), 8n, 0n)), 64n) == True{} : Bool}:
  u32.le8.elim(+u => {Nat.is_le(Nat.add(Nat.mul(8n, U32.to_nat(u)), Bool.pick(Nat, U32.is_eq(U32.and(u, 1), 1), 8n, 0n)), 64n) == True{} : Bool},
    sn, hle8, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def save_pad.mul8_lt_d(sn: U32, hle8: {U32.is_le(sn, 8) == True{} : Bool}) ->
  {Nat.is_lt(Nat.mul(8n, U32.to_nat(sn)), Nat.add(Nat.add(Nat.mul(8n, U32.to_nat(sn)), Bool.pick(Nat, U32.is_eq(U32.and(sn, 1), 1), 8n, 0n)), 8n)) == True{} : Bool}:
  u32.le8.elim(+u => {Nat.is_lt(Nat.mul(8n, U32.to_nat(u)), Nat.add(Nat.add(Nat.mul(8n, U32.to_nat(u)), Bool.pick(Nat, U32.is_eq(U32.and(u, 1), 1), 8n, 0n)), 8n)) == True{} : Bool},
    sn, hle8, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def save_n.to_nat_le8(sn: U32, hle8: {U32.is_le(sn, 8) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(sn), 8n) == True{} : Bool}:
  u32.le8.elim(u => {Nat.is_le(U32.to_nat(u), 8n) == True{} : Bool},
    sn, hle8, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def u64.lt_of_le_lt(+a: Word(64n), +b: Word(64n), +c: Word(64n),
  +hab: {XW.U64.le_u(a, b) == True{} : Bool}, +hbc: {XW.U64.lt_u(b, c) == True{} : Bool}) ->
  {XW.U64.lt_u(a, c) == True{} : Bool}:
  +h1: {Nat.is_le(N.to(64n, a), N.to(64n, b)) == True{} : Bool} =
    (%Q.cmp.to(64n, a, b) : {Cmp.is_le(_) == True{} : Bool}; hab)
  +h2: {Nat.is_lt(N.to(64n, b), N.to(64n, c)) == True{} : Bool} =
    (%Q.cmp.to(64n, b, c) : {Cmp.is_lt(_) == True{} : Bool}; hbc)
  %Equal.sym(Cmp, Word.cmp(64n, a, c), Nat.cmp(N.to(64n, a), N.to(64n, c)), Q.cmp.to(64n, a, c)) : {Cmp.is_lt(_) == True{} : Bool}
  nat.le_lt.trans(N.to(64n, a), N.to(64n, b), N.to(64n, c), h1, h2)

def w64.sub_lt_le(+rsp0: Word(64n), +d_pad: Nat,
  +hsp_hi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool},
  +hd_le: {Nat.is_le(d_pad, 64n) == True{} : Bool}) ->
  {XW.U64.le_u(Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(d_pad, 8n))), Word.sub(64n, rsp0, XW.U64.from_nat(8n))) == True{} : Bool}:
  match d_pad hd_le:
    case 0n _:
      %Equal.sym(Cmp, Word.cmp(64n, Word.sub(64n, rsp0, XW.U64.from_nat(8n)), Word.sub(64n, rsp0, XW.U64.from_nat(8n))),
        Nat.cmp(N.to(64n, Word.sub(64n, rsp0, XW.U64.from_nat(8n))), N.to(64n, Word.sub(64n, rsp0, XW.U64.from_nat(8n)))),
        Q.cmp.to(64n, Word.sub(64n, rsp0, XW.U64.from_nat(8n)), Word.sub(64n, rsp0, XW.U64.from_nat(8n)))) : {Cmp.is_le(_) == True{} : Bool}
      K.le.refl(N.to(64n, Word.sub(64n, rsp0, XW.U64.from_nat(8n))))
    case 1n++p hle1:
      +h8lt: {Nat.is_lt(8n, Nat.add(1n+p, 8n)) == True{} : Bool} =
        (%K.add.comm(8n, 1n+p) : {Nat.is_lt(8n, _) == True{} : Bool};
         nat.le_succ_to_lt(8n, Nat.add(8n, 1n+p),
           (%K.add.succ(8n, p) : {Nat.is_le(9n, _) == True{} : Bool};
            (%K.add.comm(p, 8n) : {Nat.is_le(9n, 1n+_) == True{} : Bool};
             nat.le.add_left(8n, p)))))
      +hd8_le: {Nat.is_le(Nat.add(1n+p, 8n), 160n) == True{} : Bool} =
        K.le.trans(Nat.add(1n+p, 8n), 72n, 160n, nat.le.add_both(1n+p, 64n, 8n, 8n, hle1, {==}), {==})
      +hlt = Ct.sub_nat.lt_of_gt(rsp0, 8n, Nat.add(1n+p, 8n), hsp_hi, h8lt, hd8_le)
      cmp.lt.to_le(Word.cmp(64n, Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(1n+p, 8n))), Word.sub(64n, rsp0, XW.U64.from_nat(8n))), hlt)

# Byte layout split for Emit.call.slow into enter_bs ++ resume_bs
def CallSlow.enter_bs(+u: U32, +k: U32, +base: U32, +ctx: Ob.Ctx) -> Bs():
  +sn = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  K.app(Word(8n), Xe.pure.bs(o => Ob.Save.regs(U32.to_nat(sn), 0, o), Xe.pure.save_regs(U32.to_nat(sn), 0)),
  K.app(Word(8n), Xe.pure.bs(o => Ob.Pad.push(odd, o), Xe.pure.pad_push(odd)),
  K.app(Word(8n), Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx)),
  K.app(Word(8n), Xe.pure.bs(o => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o), Xe.pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx)),
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), u, o), Xe.pure.imm32(Ob.R.r11(), u)),
  K.app(Word(8n), [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)],
                  [Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)]))))))

def CallSlow.resume_bs(+base: U32, +ctx: Ob.Ctx) -> Bs():
  +sn = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  K.app(Word(8n), Xe.pure.bs(o => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o), Xe.pure.mov64(Ob.R.rbx(), Ob.R.rax())),
  K.app(Word(8n), Xe.pure.bs(o => Ob.Pad.pop(odd, o), Xe.pure.pad_pop(odd)),
  K.app(Word(8n), Xe.pure.bs(o => Ob.Restore.regs(U32.to_nat(sn), sn, o), Xe.pure.restore_regs(U32.to_nat(sn), sn)),
                  Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), o), Xe.pure.store_slot(ctx, base, Ob.R.rbx())))))

def app_split6(+a1: Bs(), +a2: Bs(), +a3: Bs(), +a4: Bs(), +a5: Bs(), +a6: Bs(), +r: Bs()) ->
  {K.app(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, K.app(Word(8n), a6, r)))))) ==
   K.app(Word(8n), K.app(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6))))), r) : Bs()}:
  +s5 = Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), a5, a6), r), K.app(Word(8n), a5, K.app(Word(8n), a6, r)), K.app.assoc(Word(8n), a5, a6, r))
  +s4 = Equal.trans(Bs(), K.app(Word(8n), a4, K.app(Word(8n), a5, K.app(Word(8n), a6, r))),
    K.app(Word(8n), a4, K.app(Word(8n), K.app(Word(8n), a5, a6), r)),
    K.app(Word(8n), K.app(Word(8n), a4, K.app(Word(8n), a5, a6)), r),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), a4, z), K.app(Word(8n), a5, K.app(Word(8n), a6, r)), K.app(Word(8n), K.app(Word(8n), a5, a6), r), s5),
    Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), a4, K.app(Word(8n), a5, a6)), r), K.app(Word(8n), a4, K.app(Word(8n), K.app(Word(8n), a5, a6), r)), K.app.assoc(Word(8n), a4, K.app(Word(8n), a5, a6), r)))
  +s3 = Equal.trans(Bs(), K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, K.app(Word(8n), a6, r)))),
    K.app(Word(8n), a3, K.app(Word(8n), K.app(Word(8n), a4, K.app(Word(8n), a5, a6)), r)),
    K.app(Word(8n), K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6))), r),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), a3, z), K.app(Word(8n), a4, K.app(Word(8n), a5, K.app(Word(8n), a6, r))), K.app(Word(8n), K.app(Word(8n), a4, K.app(Word(8n), a5, a6)), r), s4),
    Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6))), r), K.app(Word(8n), a3, K.app(Word(8n), K.app(Word(8n), a4, K.app(Word(8n), a5, a6)), r)), K.app.assoc(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6)), r)))
  +s2 = Equal.trans(Bs(), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, K.app(Word(8n), a6, r))))),
    K.app(Word(8n), a2, K.app(Word(8n), K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6))), r)),
    K.app(Word(8n), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6)))), r),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), a2, z), K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, K.app(Word(8n), a6, r)))), K.app(Word(8n), K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6))), r), s3),
    Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6)))), r), K.app(Word(8n), a2, K.app(Word(8n), K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6))), r)), K.app.assoc(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6))), r)))
  Equal.trans(Bs(), K.app(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, K.app(Word(8n), a6, r)))))),
    K.app(Word(8n), a1, K.app(Word(8n), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6)))), r)),
    K.app(Word(8n), K.app(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6))))), r),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), a1, z), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, K.app(Word(8n), a6, r))))), K.app(Word(8n), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6)))), r), s2),
    Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6))))), r), K.app(Word(8n), a1, K.app(Word(8n), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6)))), r)), K.app.assoc(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, a6)))), r)))

def call_slow.p9(+base: U32, +ctx: Ob.Ctx) ->
  Xe.Pure(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(U32.min(base, 8)), U32.min(base, 8), o))):
  +sn = U32.min(base, 8)
  Xe.pure.then(o => Ob.Restore.regs(U32.to_nat(sn), sn, o), o => Ob.Store.slot(ctx, base, Ob.R.rbx(), o),
    Xe.pure.restore_regs(U32.to_nat(sn), sn), Xe.pure.store_slot(ctx, base, Ob.R.rbx()))

def call_slow.p8(+base: U32, +ctx: Ob.Ctx) ->
  Xe.Pure(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(U32.min(base, 8)), U32.min(base, 8), Ob.Pad.pop(U32.is_eq(U32.and(U32.min(base, 8), 1), 1), o)))):
  +sn = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  Xe.pure.then(o => Ob.Pad.pop(odd, o), o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, o)),
    Xe.pure.pad_pop(odd), call_slow.p9(base, ctx))

def call_slow.p7(+base: U32, +ctx: Ob.Ctx) ->
  Xe.Pure(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(U32.min(base, 8)), U32.min(base, 8), Ob.Pad.pop(U32.is_eq(U32.and(U32.min(base, 8), 1), 1), Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o))))):
  +sn = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  Xe.pure.then(o => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o),
    o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, o))),
    Xe.pure.mov64(Ob.R.rbx(), Ob.R.rax()), call_slow.p8(base, ctx))

def call_slow.p6(+base: U32, +ctx: Ob.Ctx) ->
  Xe.Pure(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(U32.min(base, 8)), U32.min(base, 8), Ob.Pad.pop(U32.is_eq(U32.and(U32.min(base, 8), 1), 1), Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o)))))):
  +sn = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  Xe.pure.then(o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o),
    o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o)))),
    Xe.pure.bytes([73, 193, 227, 4, 67, 255, 20, 30]), call_slow.p7(base, ctx))

def call_slow.p5(+u: U32, +base: U32, +ctx: Ob.Ctx) ->
  Xe.Pure(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(U32.min(base, 8)), U32.min(base, 8), Ob.Pad.pop(U32.is_eq(U32.and(U32.min(base, 8), 1), 1), Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o))))))):
  +sn = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  Xe.pure.then(o => Ob.X.imm32(Ob.R.r11(), u, o),
    o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o))))),
    Xe.pure.imm32(Ob.R.r11(), u), call_slow.p6(base, ctx))

def call_slow.p4(+u: U32, +k: U32, +base: U32, +ctx: Ob.Ctx) ->
  Xe.Pure(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(U32.min(base, 8)), U32.min(base, 8), Ob.Pad.pop(U32.is_eq(U32.and(U32.min(base, 8), 1), 1), Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o)))))))):
  +sn = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  Xe.pure.then(o => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o),
    o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)))))),
    Xe.pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx), call_slow.p5(u, base, ctx))

def call_slow.p3(+u: U32, +k: U32, +base: U32, +ctx: Ob.Ctx) ->
  Xe.Pure(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(U32.min(base, 8)), U32.min(base, 8), Ob.Pad.pop(U32.is_eq(U32.and(U32.min(base, 8), 1), 1), Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, o))))))))):
  +sn = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  Xe.pure.then(o => Ob.Copy.args.over(k, base, ctx, o),
    o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o))))))),
    Xe.pure.copy_args_over(k, base, ctx), call_slow.p4(u, k, base, ctx))

def call_slow.p2(+u: U32, +k: U32, +base: U32, +ctx: Ob.Ctx) ->
  Xe.Pure(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(U32.min(base, 8)), U32.min(base, 8), Ob.Pad.pop(U32.is_eq(U32.and(U32.min(base, 8), 1), 1), Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, Ob.Pad.push(U32.is_eq(U32.and(U32.min(base, 8), 1), 1), o)))))))))):
  +sn = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  Xe.pure.then(o => Ob.Pad.push(odd, o),
    o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, o)))))))),
    Xe.pure.pad_push(odd), call_slow.p3(u, k, base, ctx))

def call_slow.bs_eq_slow(+u: U32, +k: U32, +base: U32, +ctx: Ob.Ctx) ->
  {Xe.pure.bs(o => Ob.Emit.call.slow(u, k, base, ctx, o), Xe.pure.call.slow(u, k, base, ctx)) ==
   K.app(Word(8n), CallSlow.enter_bs(u, k, base, ctx), CallSlow.resume_bs(base, ctx)) : Bs()}:
  +sn = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  +b1 = Xe.pure.bs(o => Ob.Save.regs(U32.to_nat(sn), 0, o), Xe.pure.save_regs(U32.to_nat(sn), 0))
  +b2 = Xe.pure.bs(o => Ob.Pad.push(odd, o), Xe.pure.pad_push(odd))
  +b3 = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
  +b4 = Xe.pure.bs(o => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o), Xe.pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx))
  +b5 = Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), u, o), Xe.pure.imm32(Ob.R.r11(), u))
  +b6: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4),
               Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)]
  +b7 = Xe.pure.bs(o => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o), Xe.pure.mov64(Ob.R.rbx(), Ob.R.rax()))
  +b8 = Xe.pure.bs(o => Ob.Pad.pop(odd, o), Xe.pure.pad_pop(odd))
  +b9 = Xe.pure.bs(o => Ob.Restore.regs(U32.to_nat(sn), sn, o), Xe.pure.restore_regs(U32.to_nat(sn), sn))
  +b10 = Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), o), Xe.pure.store_slot(ctx, base, Ob.R.rbx()))
  +res = CallSlow.resume_bs(base, ctx)
  +e9 = Xe.pure.bs.then(o => Ob.Restore.regs(U32.to_nat(sn), sn, o), o => Ob.Store.slot(ctx, base, Ob.R.rbx(), o),
    Xe.pure.restore_regs(U32.to_nat(sn), sn), Xe.pure.store_slot(ctx, base, Ob.R.rbx()))
  +e8 = Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, o))), call_slow.p8(base, ctx)),
    K.app(Word(8n), b8, Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, o)), call_slow.p9(base, ctx))),
    K.app(Word(8n), b8, K.app(Word(8n), b9, b10)),
    Xe.pure.bs.then(o => Ob.Pad.pop(odd, o), o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, o)), Xe.pure.pad_pop(odd), call_slow.p9(base, ctx)),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b8, z),
      Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, o)), call_slow.p9(base, ctx)), K.app(Word(8n), b9, b10), e9))
  +e7 = Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o)))), call_slow.p7(base, ctx)),
    K.app(Word(8n), b7, Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, o))), call_slow.p8(base, ctx))),
    res,
    Xe.pure.bs.then(o => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o), o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, o))), Xe.pure.mov64(Ob.R.rbx(), Ob.R.rax()), call_slow.p8(base, ctx)),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b7, z),
      Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, o))), call_slow.p8(base, ctx)), K.app(Word(8n), b8, K.app(Word(8n), b9, b10)), e8))
  +e6 = Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o))))), call_slow.p6(base, ctx)),
    K.app(Word(8n), b6, Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o)))), call_slow.p7(base, ctx))),
    K.app(Word(8n), b6, res),
    Xe.pure.bs.then(o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o),
      o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o)))),
      Xe.pure.bytes([73, 193, 227, 4, 67, 255, 20, 30]), call_slow.p7(base, ctx)),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b6, z),
      Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o)))), call_slow.p7(base, ctx)), res, e7))
  +e5 = Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)))))), call_slow.p5(u, base, ctx)),
    K.app(Word(8n), b5, Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o))))), call_slow.p6(base, ctx))),
    K.app(Word(8n), b5, K.app(Word(8n), b6, res)),
    Xe.pure.bs.then(o => Ob.X.imm32(Ob.R.r11(), u, o),
      o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o))))),
      Xe.pure.imm32(Ob.R.r11(), u), call_slow.p6(base, ctx)),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b5, z),
      Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o))))), call_slow.p6(base, ctx)), K.app(Word(8n), b6, res), e6))
  +e4 = Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o))))))), call_slow.p4(u, k, base, ctx)),
    K.app(Word(8n), b4, Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)))))), call_slow.p5(u, base, ctx))),
    K.app(Word(8n), b4, K.app(Word(8n), b5, K.app(Word(8n), b6, res))),
    Xe.pure.bs.then(o => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o),
      o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)))))),
      Xe.pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx), call_slow.p5(u, base, ctx)),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b4, z),
      Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)))))), call_slow.p5(u, base, ctx)), K.app(Word(8n), b5, K.app(Word(8n), b6, res)), e5))
  +e3 = Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, o)))))))), call_slow.p3(u, k, base, ctx)),
    K.app(Word(8n), b3, Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o))))))), call_slow.p4(u, k, base, ctx))),
    K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, K.app(Word(8n), b6, res)))),
    Xe.pure.bs.then(o => Ob.Copy.args.over(k, base, ctx, o),
      o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o))))))),
      Xe.pure.copy_args_over(k, base, ctx), call_slow.p4(u, k, base, ctx)),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b3, z),
      Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o))))))), call_slow.p4(u, k, base, ctx)),
      K.app(Word(8n), b4, K.app(Word(8n), b5, K.app(Word(8n), b6, res))), e4))
  +e2 = Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, Ob.Pad.push(odd, o))))))))), call_slow.p2(u, k, base, ctx)),
    K.app(Word(8n), b2, Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, o)))))))), call_slow.p3(u, k, base, ctx))),
    K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, K.app(Word(8n), b6, res))))),
    Xe.pure.bs.then(o => Ob.Pad.push(odd, o),
      o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, o)))))))),
      Xe.pure.pad_push(odd), call_slow.p3(u, k, base, ctx)),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b2, z),
      Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, o)))))))), call_slow.p3(u, k, base, ctx)),
      K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, K.app(Word(8n), b6, res)))), e3))
  +e1 = Equal.trans(Bs(),
    Xe.pure.bs(o => Ob.Emit.call.slow(u, k, base, ctx, o), Xe.pure.call.slow(u, k, base, ctx)),
    K.app(Word(8n), b1, Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, Ob.Pad.push(odd, o))))))))), call_slow.p2(u, k, base, ctx))),
    K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, K.app(Word(8n), b6, res)))))),
    Xe.pure.bs.then(o => Ob.Save.regs(U32.to_nat(sn), 0, o),
      o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, Ob.Pad.push(odd, o))))))))),
      Xe.pure.save_regs(U32.to_nat(sn), 0), call_slow.p2(u, k, base, ctx)),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b1, z),
      Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(sn), sn, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, Ob.Pad.push(odd, o))))))))), call_slow.p2(u, k, base, ctx)),
      K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, K.app(Word(8n), b6, res))))), e2))
  Equal.trans(Bs(), Xe.pure.bs(o => Ob.Emit.call.slow(u, k, base, ctx, o), Xe.pure.call.slow(u, k, base, ctx)),
    K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, K.app(Word(8n), b6, res)))))),
    K.app(Word(8n), CallSlow.enter_bs(u, k, base, ctx), res),
    e1, app_split6(b1, b2, b3, b4, b5, b6, res))

def call_slow.bs_eq(+u: U32, +k: U32, +ctx: Ob.Ctx, +d: U32,
  +hnz: {U32.is_zero(U32.sub(d, k)) == False{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Emit.call(u, k, ctx, d, o), Xe.pure.call(u, k, ctx, d)) ==
   K.app(Word(8n), CallSlow.enter_bs(u, k, U32.sub(d, k), ctx), CallSlow.resume_bs(U32.sub(d, k), ctx)) : Bs()}:
  +base = U32.sub(d, k)
  +e1: {Xe.pure.bs(o => Ob.Emit.call(u, k, ctx, d, o), Xe.pure.call(u, k, ctx, d)) ==
        Xe.pure.bs(o => Ob.Emit.call.slow(u, k, base, ctx, o), Xe.pure.call.slow(u, k, base, ctx)) : Bs()} =
    (%Equal.sym(Bool, U32.is_zero(base), False{}, hnz) :
      {Xe.pure.bs(o => Ob.If.out(_,
          o1 => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Copy.args.over(k, 0, ctx, o1))),
          o1 => Ob.Emit.call.slow(u, k, base, ctx, o1), o),
        Xe.pure.if(_,
          o1 => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Copy.args.over(k, 0, ctx, o1))),
          o1 => Ob.Emit.call.slow(u, k, base, ctx, o1), call_fast.p_body(u, k, ctx), Xe.pure.call.slow(u, k, base, ctx))) ==
       Xe.pure.bs(o => Ob.Emit.call.slow(u, k, base, ctx, o), Xe.pure.call.slow(u, k, base, ctx)) : Bs()}; {==})
  Equal.trans(Bs(), Xe.pure.bs(o => Ob.Emit.call(u, k, ctx, d, o), Xe.pure.call(u, k, ctx, d)),
    Xe.pure.bs(o => Ob.Emit.call.slow(u, k, base, ctx, o), Xe.pure.call.slow(u, k, base, ctx)),
    K.app(Word(8n), CallSlow.enter_bs(u, k, base, ctx), CallSlow.resume_bs(base, ctx)),
    e1, call_slow.bs_eq_slow(u, k, base, ctx))

def CallSlowEnterOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +u: U32, +k: U32, +base: U32, +ctx: Ob.Ctx, +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>) -> Data:
  +sn = U32.min(base, 8)
  +n_sav = U32.to_nat(sn)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  +d_pad = Nat.add(Nat.mul(8n, n_sav), Bool.pick(Nat, odd, 8n, 0n))
  +d_call = Nat.add(d_pad, 8n)
  +bs = CallSlow.enter_bs(u, k, base, ctx)
  +rip_ret = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs)))
  +rsp = XE.Regs.get(rs, 4)
  +rsp_pad = Word.sub(64n, rsp, XW.U64.from_nat(d_pad))
  +rsp_call = Word.sub(64n, rsp, XW.U64.from_nat(d_call))
  +off = U32.shln(u, 4n)
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.Regs, rs_end =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
  Sigma<&2, &2, XM.Bytes, xb3 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2({Nat.is_ge(steps, 1n) == True{} : Bool},
    K.P2({Nat.is_le(steps, Nat.add(21n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Env.with_call(e), rs_end, St.Bytes.store64(xb3, rsp_call, rip_ret), bits2)),
    K.P2({XE.Regs.rip(rs_end) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 4) == rsp_call : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 5) == XE.Regs.get(rs, 5) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 14) == St.FnTab.va() : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 15) == St.Data.va() : Word(64n)},
    K.P2(RegArgs(rs_end, 0, reg_vs),
    K.P2(Op.BelowEq(xb, xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n))),
    K.P2(OverEq(xb2, xb3),
    K.P2(Ct.SavedAt(St.Bytes.store64(xb3, rsp_call, rip_ret), rsp, 0n, SlotRegList(n_sav, 0), rs),
         OverArgs(St.Bytes.store64(xb3, rsp_call, rip_ret), 128, over_vs)))))))))))))))>>>>>

def call_slow.step_sum_eq(+n_sav: Nat, +k_pp: Nat, +k_cov: Nat, +k_sh: Nat) ->
  {Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_cov, Nat.add(k_sh, 3n)))) ==
   Nat.add(3n, Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_sh, k_cov)))) : Nat}:
  +e1: {Nat.add(k_sh, 3n) == Nat.add(3n, k_sh) : Nat} = K.add.comm(k_sh, 3n)
  +e2: {Nat.add(k_cov, Nat.add(k_sh, 3n)) == Nat.add(3n, Nat.add(k_sh, k_cov)) : Nat} =
    Equal.trans(Nat, Nat.add(k_cov, Nat.add(k_sh, 3n)), Nat.add(k_cov, Nat.add(3n, k_sh)), Nat.add(3n, Nat.add(k_sh, k_cov)),
      Equal.cong(Nat, Nat, z => Nat.add(k_cov, z), Nat.add(k_sh, 3n), Nat.add(3n, k_sh), e1),
      Equal.trans(Nat, Nat.add(k_cov, Nat.add(3n, k_sh)), Nat.add(Nat.add(3n, k_sh), k_cov), Nat.add(3n, Nat.add(k_sh, k_cov)),
        K.add.comm(k_cov, Nat.add(3n, k_sh)), K.add.assoc(3n, k_sh, k_cov)))
  +e3: {Nat.add(k_pp, Nat.add(3n, Nat.add(k_sh, k_cov))) == Nat.add(3n, Nat.add(k_pp, Nat.add(k_sh, k_cov))) : Nat} =
    Equal.trans(Nat, Nat.add(k_pp, Nat.add(3n, Nat.add(k_sh, k_cov))), Nat.add(Nat.add(k_pp, 3n), Nat.add(k_sh, k_cov)), Nat.add(3n, Nat.add(k_pp, Nat.add(k_sh, k_cov))),
      Equal.sym(Nat, Nat.add(Nat.add(k_pp, 3n), Nat.add(k_sh, k_cov)), Nat.add(k_pp, Nat.add(3n, Nat.add(k_sh, k_cov))), K.add.assoc(k_pp, 3n, Nat.add(k_sh, k_cov))),
      Equal.trans(Nat, Nat.add(Nat.add(k_pp, 3n), Nat.add(k_sh, k_cov)), Nat.add(Nat.add(3n, k_pp), Nat.add(k_sh, k_cov)), Nat.add(3n, Nat.add(k_pp, Nat.add(k_sh, k_cov))),
        Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(k_sh, k_cov)), Nat.add(k_pp, 3n), Nat.add(3n, k_pp), K.add.comm(k_pp, 3n)),
        K.add.assoc(3n, k_pp, Nat.add(k_sh, k_cov))))
  +e4: {Nat.add(n_sav, Nat.add(3n, Nat.add(k_pp, Nat.add(k_sh, k_cov)))) == Nat.add(3n, Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_sh, k_cov)))) : Nat} =
    Equal.trans(Nat, Nat.add(n_sav, Nat.add(3n, Nat.add(k_pp, Nat.add(k_sh, k_cov)))), Nat.add(Nat.add(n_sav, 3n), Nat.add(k_pp, Nat.add(k_sh, k_cov))),
      Nat.add(3n, Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_sh, k_cov)))),
      Equal.sym(Nat, Nat.add(Nat.add(n_sav, 3n), Nat.add(k_pp, Nat.add(k_sh, k_cov))), Nat.add(n_sav, Nat.add(3n, Nat.add(k_pp, Nat.add(k_sh, k_cov)))), K.add.assoc(n_sav, 3n, Nat.add(k_pp, Nat.add(k_sh, k_cov)))),
      Equal.trans(Nat, Nat.add(Nat.add(n_sav, 3n), Nat.add(k_pp, Nat.add(k_sh, k_cov))), Nat.add(Nat.add(3n, n_sav), Nat.add(k_pp, Nat.add(k_sh, k_cov))),
        Nat.add(3n, Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_sh, k_cov)))),
        Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(k_pp, Nat.add(k_sh, k_cov))), Nat.add(n_sav, 3n), Nat.add(3n, n_sav), K.add.comm(n_sav, 3n)),
        K.add.assoc(3n, n_sav, Nat.add(k_pp, Nat.add(k_sh, k_cov)))))
  Equal.trans(Nat, Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_cov, Nat.add(k_sh, 3n)))),
    Nat.add(n_sav, Nat.add(3n, Nat.add(k_pp, Nat.add(k_sh, k_cov)))),
    Nat.add(3n, Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_sh, k_cov)))),
    Equal.cong(Nat, Nat, z => Nat.add(n_sav, z), Nat.add(k_pp, Nat.add(k_cov, Nat.add(k_sh, 3n))), Nat.add(3n, Nat.add(k_pp, Nat.add(k_sh, k_cov))),
      Equal.trans(Nat, Nat.add(k_pp, Nat.add(k_cov, Nat.add(k_sh, 3n))), Nat.add(k_pp, Nat.add(3n, Nat.add(k_sh, k_cov))), Nat.add(3n, Nat.add(k_pp, Nat.add(k_sh, k_cov))),
        Equal.cong(Nat, Nat, z => Nat.add(k_pp, z), Nat.add(k_cov, Nat.add(k_sh, 3n)), Nat.add(3n, Nat.add(k_sh, k_cov)), e2), e3)),
    e4)

def call_slow.step_bound(+n_sav: Nat, +k_pp: Nat, +k_sh: Nat, +k_cov: Nat, +nr: Nat, +no: Nat,
  h1: {Nat.is_le(n_sav, 8n) == True{} : Bool}, h2: {Nat.is_le(k_pp, 1n) == True{} : Bool},
  h3: {Nat.is_le(k_sh, nr) == True{} : Bool}, h4: {Nat.is_le(k_cov, Nat.add(9n, no)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(3n, Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_sh, k_cov)))), Nat.add(21n, Nat.add(nr, no))) == True{} : Bool}:
  +h34: {Nat.is_le(Nat.add(k_sh, k_cov), Nat.add(9n, Nat.add(nr, no))) == True{} : Bool} =
    (%Equal.trans(Nat, Nat.add(nr, Nat.add(9n, no)), Nat.add(Nat.add(nr, 9n), no), Nat.add(9n, Nat.add(nr, no)),
        Equal.sym(Nat, Nat.add(Nat.add(nr, 9n), no), Nat.add(nr, Nat.add(9n, no)), K.add.assoc(nr, 9n, no)),
        Equal.trans(Nat, Nat.add(Nat.add(nr, 9n), no), Nat.add(Nat.add(9n, nr), no), Nat.add(9n, Nat.add(nr, no)),
          Equal.cong(Nat, Nat, z => Nat.add(z, no), Nat.add(nr, 9n), Nat.add(9n, nr), K.add.comm(nr, 9n)),
          K.add.assoc(9n, nr, no))) : {Nat.is_le(Nat.add(k_sh, k_cov), _) == True{} : Bool};
     nat.le.add_both(k_sh, nr, k_cov, Nat.add(9n, no), h3, h4))
  +h234: {Nat.is_le(Nat.add(k_pp, Nat.add(k_sh, k_cov)), Nat.add(10n, Nat.add(nr, no))) == True{} : Bool} =
    (%K.add.assoc(1n, 9n, Nat.add(nr, no)) : {Nat.is_le(Nat.add(k_pp, Nat.add(k_sh, k_cov)), _) == True{} : Bool};
     nat.le.add_both(k_pp, 1n, Nat.add(k_sh, k_cov), Nat.add(9n, Nat.add(nr, no)), h2, h34))
  +h1234: {Nat.is_le(Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_sh, k_cov))), Nat.add(18n, Nat.add(nr, no))) == True{} : Bool} =
    (%K.add.assoc(8n, 10n, Nat.add(nr, no)) : {Nat.is_le(Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_sh, k_cov))), _) == True{} : Bool};
     nat.le.add_both(n_sav, 8n, Nat.add(k_pp, Nat.add(k_sh, k_cov)), Nat.add(10n, Nat.add(nr, no)), h1, h234))
  %K.add.assoc(3n, 18n, Nat.add(nr, no)) : {Nat.is_le(Nat.add(3n, Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_sh, k_cov)))), _) == True{} : Bool}
  nat.le.add_both(3n, 3n, Nat.add(n_sav, Nat.add(k_pp, Nat.add(k_sh, k_cov))), Nat.add(18n, Nat.add(nr, no)), {==}, h1234)

def rip_assoc_app(+r0: Word(64n), +a: Bs(), +b: Bs()) ->
  {Word.add(64n, Word.add(64n, r0, XW.U64.from_nat(List.length(&2, Word(8n), a))), XW.U64.from_nat(List.length(&2, Word(8n), b))) ==
   Word.add(64n, r0, XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), a, b)))) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.add(64n, Word.add(64n, r0, XW.U64.from_nat(List.length(&2, Word(8n), a))), XW.U64.from_nat(List.length(&2, Word(8n), b))),
    Word.add(64n, r0, XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), a), List.length(&2, Word(8n), b)))),
    Word.add(64n, r0, XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), a, b)))),
    Mc.add.rip.assoc(r0, List.length(&2, Word(8n), a), List.length(&2, Word(8n), b)),
    Equal.cong(Nat, Word(64n), z => Word.add(64n, r0, XW.U64.from_nat(z)),
      Nat.add(List.length(&2, Word(8n), a), List.length(&2, Word(8n), b)), List.length(&2, Word(8n), K.app(Word(8n), a, b)),
      Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), a, b)), Nat.add(List.length(&2, Word(8n), a), List.length(&2, Word(8n), b)), K.len.app(Word(8n), a, b))))

def step.call_slow_enter(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +u: U32, +k: U32, +base: U32, +ctx: Ob.Ctx, +lim: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  +hpos: {U32.is_lt(0, base) == True{} : Bool},
  +hlt2g: {U32.is_lt(base, 2147483648) == True{} : Bool},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28674) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hu_lt: {U32.is_lt(u, 268435456) == True{} : Bool},
  +hnc: {H.carry(1048576, U32.shln(u, 4n)) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, U32.shln(u, 4n)), 8) == False{} : Bool},
  +hle_bss: {U32.is_le(U32.add(U32.add(1048576, U32.shln(u, 4n)), 8), Mc.Env.bss(e)) == True{} : Bool},
  +hgr: {XE.Calls.grant(Env.calls(e), 1n+Mc.Env.depth(e)) == True{} : Bool},
  +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +evlen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  +hfit_ov: Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp_args: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs),
  +elen_reg: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(k, 8)) : Nat},
  +hfit_reg: Op.LocalsFit(0, reg_vs, 8),
  hfit_sh: ShiftSpillFit(ctx, base, 0, reg_vs, lim),
  hsa0: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, base, 0, reg_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(CallSlow.enter_bs(u, k, base, ctx),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  CallSlowEnterOk(e, rs, xb, bits, u, k, base, ctx, reg_vs, over_vs):
  +rip0 = XE.Regs.rip(rs)
  +rsp = XE.Regs.get(rs, 4)
  +rbp = XE.Regs.get(rs, 5)
  +sn = U32.min(base, 8)
  +n_sav = U32.to_nat(sn)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  +pad = Bool.pick(Nat, odd, 8n, 0n)
  +d_pad = Nat.add(Nat.mul(8n, n_sav), pad)
  +d_call = Nat.add(d_pad, 8n)
  +rsp_pad = Word.sub(64n, rsp, XW.U64.from_nat(d_pad))
  +rsp_call = Word.sub(64n, rsp, XW.U64.from_nat(d_call))
  +off = U32.shln(u, 4n)
  +hle8 = u32.min.le_r(base, 8)
  +hd_pad_le64 = save_pad.le64(sn, hle8)
  +hd_pad_le128 = K.le.trans(d_pad, 64n, 128n, hd_pad_le64, {==})
  +hd_call_le128 = K.le.trans(d_call, 72n, 128n, nat.le.add_both(d_pad, 64n, 8n, 8n, hd_pad_le64, {==}), {==})
  +hd_call_le160 = K.le.trans(d_call, 128n, 160n, hd_call_le128, {==})
  +hsp_hi73 = u32.ge28674_to_28673(St.Hi(rsp), hsp_hi)
  +hr_sp_pad = sub_nat.sr(rsp, d_pad, hsp_hi73, hsp_le, hd_pad_le128)
  +hle_sp_pad = sub_nat.le(rsp, d_pad, hsp_hi73, hsp_le, hd_pad_le128)
  +hsp_pad_le: {XW.U64.le_u(rsp_pad, XEl.Stack.rsp()) == True{} : Bool} = Iv.cmp.trans.le(64n, rsp_pad, rsp, XEl.Stack.rsp(), hle_sp_pad, hsp_le)
  +hsp_pad_hi = hi.sub_nat_ge28673(rsp, d_pad, hsp_hi, hd_pad_le128)
  +hsp_pad_al: St.Aligned8(rsp_pad) =
    Ct.aligned8.sub(rsp, XW.U64.from_nat(d_pad), hsp_al, aligned8.save_pad(sn, hle8))
  +hr_sp_call = sub_nat.sr(rsp, d_call, hsp_hi73, hsp_le, hd_call_le128)
  +ersp_call_eq: {Word.sub(64n, rsp_pad, XW.U64.from_nat(8n)) == rsp_call : Word(64n)} =
    Ct.word.sub.sub_nat(rsp, d_pad, 8n)
  +hsp_call_al: St.Aligned8(rsp_call) =
    (%ersp_call_eq : St.Aligned8(_); Ct.aligned8.sub(rsp_pad, XW.U64.from_nat(8n), hsp_pad_al, ({==}, ({==}, {==}))))
  +hsp_call_le_sp8: {XW.U64.le_u(rsp_call, Word.sub(64n, rsp, XW.U64.from_nat(8n))) == True{} : Bool} =
    w64.sub_lt_le(rsp, d_pad, hsp_hi73, hd_pad_le64)
  +hsp_call_below: {XW.U64.le_u(rsp_call, Iv.SlotAddr(rbp, lim)) == True{} : Bool} =
    Iv.cmp.trans.le(64n, rsp_call, Word.sub(64n, rsp, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp, lim), hsp_call_le_sp8, hsp_below)
  +hlt_sav_call: {Nat.is_lt(Nat.add(0n, Nat.mul(8n, List.length(&2, U32, SlotRegList(n_sav, 0)))), d_call) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, U32, SlotRegList(n_sav, 0)), n_sav, slot_reg_list.len(n_sav, 0)) : {Nat.is_lt(Nat.mul(8n, _), d_call) == True{} : Bool};
     save_pad.mul8_lt_d(sn, hle8))
  # Split CodeSpan across the 7 enter chunks
  +b1 = Xe.pure.bs(o => Ob.Save.regs(n_sav, 0, o), Xe.pure.save_regs(n_sav, 0))
  +b2 = Xe.pure.bs(o => Ob.Pad.push(odd, o), Xe.pure.pad_push(odd))
  +b3 = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
  +b4 = Xe.pure.bs(o => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o), Xe.pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx))
  +b4_r = Xe.pure.bs(o => Ob.Shift.args(List.length(&2, Sx.Wasm.Value, reg_vs), 0, base, ctx, o), Xe.pure.shift_args(List.length(&2, Sx.Wasm.Value, reg_vs), 0, base, ctx))
  +eb4: {b4_r == b4 : Bs()} = (%Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, reg_vs), U32.to_nat(U32.min(k, 8)), elen_reg) : {Xe.pure.bs(o => Ob.Shift.args(_, 0, base, ctx, o), Xe.pure.shift_args(_, 0, base, ctx)) == b4 : Bs()}; {==})
  +b5 = Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), u, o), Xe.pure.imm32(Ob.R.r11(), u))
  +b6: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)]
  +b7: Bs() = [Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)]
  +t6 = K.app(Word(8n), b6, b7)
  +t5 = K.app(Word(8n), b5, t6)
  +t4 = K.app(Word(8n), b4, t5)
  +t3 = K.app(Word(8n), b3, t4)
  +t2 = K.app(Word(8n), b2, t3)
  +hc1 = Mc.code_span.l(b1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +hct2 = Mc.code_span.r(b1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), b1)))
  +hc2 = Mc.code_span.l(b2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hct2)
  +hct3 = Mc.code_span.r(b2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hct2)
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), b2)))
  +hc3 = Mc.code_span.l(b3, t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hct3)
  +hct4 = Mc.code_span.r(b3, t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hct3)
  +rip3 = Word.add(64n, rip2, XW.U64.from_nat(List.length(&2, Word(8n), b3)))
  +hc4 = Mc.code_span.l(b4, t5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hct4)
  +hct5 = Mc.code_span.r(b4, t5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hct4)
  +rip4 = Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), b4)))
  +hc5 = Mc.code_span.l(b5, t6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hct5)
  +hct6 = Mc.code_span.r(b5, t6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hct5)
  +rip5 = Word.add(64n, rip4, XW.U64.from_nat(6n))
  +hc6 = Mc.code_span.l(b6, b7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5, hct6)
  +hc7 = Mc.code_span.r(b6, b7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5, hct6)
  +rip6 = Word.add(64n, rip5, XW.U64.from_nat(4n))
  +rip7 = Word.add(64n, rip6, XW.U64.from_nat(4n))
  +rip_ret = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), CallSlow.enter_bs(u, k, base, ctx))))
  +erip_tot: {rip7 == rip_ret : Word(64n)} =
    Equal.trans(Word(64n), rip7, Word.add(64n, rip5, XW.U64.from_nat(List.length(&2, Word(8n), t6))), rip_ret,
      rip_assoc_app(rip5, b6, b7),
      Equal.trans(Word(64n), Word.add(64n, rip5, XW.U64.from_nat(List.length(&2, Word(8n), t6))), Word.add(64n, rip4, XW.U64.from_nat(List.length(&2, Word(8n), t5))), rip_ret,
        rip_assoc_app(rip4, b5, t6),
        Equal.trans(Word(64n), Word.add(64n, rip4, XW.U64.from_nat(List.length(&2, Word(8n), t5))), Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), t4))), rip_ret,
          rip_assoc_app(rip3, b4, t5),
          Equal.trans(Word(64n), Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), t4))), Word.add(64n, rip2, XW.U64.from_nat(List.length(&2, Word(8n), t3))), rip_ret,
            rip_assoc_app(rip2, b3, t4),
            Equal.trans(Word(64n), Word.add(64n, rip2, XW.U64.from_nat(List.length(&2, Word(8n), t3))), Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), t2))), rip_ret,
              rip_assoc_app(rip1, b2, t3), rip_assoc_app(rip0, b1, t2))))))
  # Step 1: Save.regs(n_sav, 0)
  +p1 = step.save_regs(e, rs, xb, bits, sn, hle8, hsp_al, hsp_hi73, hsp_le, cs, hc1)
  use_save_regs(e, rs, xb, bits, sn, p1, CallSlowEnterOk(e, rs, xb, bits, u, k, base, ctx, reg_vs, over_vs),
    +rs1 => +xb1 => hs1 => +erip1 => +ersp1 => +hb1 => hsav1 => +er15_1 =>
      +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb1)
      # Step 2: Pad.push(odd)
      +hc2_1: Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2)
      +p2 = step.pad_push(e, rs1, xb1, bits, odd, cs1, hc2_1)
      use_pad_push(e, rs1, xb1, bits, odd, p2, CallSlowEnterOk(e, rs, xb, bits, u, k, base, ctx, reg_vs, over_vs),
        +k2 => +rs2 => hk2_le => hs2 => +erip2_r => +ersp2_r => +e2_5 => +e2_12 => +e2_13 => +e2_14 => +e2_15 => +hsl2 =>
          +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), b2))), rip2, erip2_r,
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b2))), XE.Regs.rip(rs1), rip1, erip1))
          +ersp2: {XE.Regs.get(rs2, 4) == rsp_pad : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.sub(64n, Word.sub(64n, rsp, XW.U64.from_nat(Nat.mul(8n, n_sav))), XW.U64.from_nat(pad)), rsp_pad,
              Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(pad)),
                Word.sub(64n, Word.sub(64n, rsp, XW.U64.from_nat(Nat.mul(8n, n_sav))), XW.U64.from_nat(pad)), ersp2_r,
                Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(pad)), XE.Regs.get(rs1, 4), Word.sub(64n, rsp, XW.U64.from_nat(Nat.mul(8n, n_sav))), ersp1)),
              Ct.word.sub.sub_nat(rsp, Nat.mul(8n, n_sav), pad))
          +er2_5: {XE.Regs.get(rs2, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), rbp, e2_5, Ct.regs15.get(rs1, rs, 5, {==}, {==}, er15_1))
          +er2_12: {XE.Regs.get(rs2, 12) == XE.Regs.get(rs, 12) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), e2_12, Ct.regs15.get(rs1, rs, 12, {==}, {==}, er15_1))
          +er2_13: {XE.Regs.get(rs2, 13) == XE.Regs.get(rs, 13) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), e2_13, Ct.regs15.get(rs1, rs, 13, {==}, {==}, er15_1))
          +er2_14: {XE.Regs.get(rs2, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), St.FnTab.va(), e2_14, Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), Ct.regs15.get(rs1, rs, 14, {==}, {==}, er15_1), er14))
          +er2_15: {XE.Regs.get(rs2, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), St.Data.va(), e2_15, Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), Ct.regs15.get(rs1, rs, 15, {==}, {==}, er15_1), er15))
          +hsl02: Op.SlotRegsEx(rs, rs2, 3) = Op.slot_regs_ex.trans_same(rs, rs1, rs2, 3, slot_regs_ex.of_regs15(rs, rs1, er15_1), hsl2)
          # Step 3: Copy.args.over(k, base, ctx)
          +hsp2_al: St.Aligned8(XE.Regs.get(rs2, 4)) = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 4), rsp_pad, ersp2) : St.Aligned8(_); hsp_pad_al)
          +hsp2_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs2, 4)), 28673) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 4), rsp_pad, ersp2) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool}; hsp_pad_hi)
          +hsp2_le: {XW.U64.le_u(XE.Regs.get(rs2, 4), XEl.Stack.rsp()) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 4), rsp_pad, ersp2) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hsp_pad_le)
          +hbp2_al: St.Aligned8(XE.Regs.get(rs2, 5)) = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, er2_5) : St.Aligned8(_); hbp_al)
          +hbp2_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs2, 5)), 28681) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, er2_5) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hbp_hi)
          +hbp2_le: {XW.U64.le_u(XE.Regs.get(rs2, 5), XEl.Stack.rsp()) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, er2_5) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hbp_le)
          +hsp2_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs2, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs2, 5), lim)) == True{} : Bool} =
            (%Equal.sym(Word(64n), XE.Regs.get(rs2, 4), rsp_pad, ersp2) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs2, 5), lim)) == True{} : Bool};
             %Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, er2_5) : {XW.U64.le_u(Word.sub(64n, rsp_pad, XW.U64.from_nat(8n)), Iv.SlotAddr(_, lim)) == True{} : Bool};
             %Equal.sym(Word(64n), Word.sub(64n, rsp_pad, XW.U64.from_nat(8n)), rsp_call, ersp_call_eq) : {XW.U64.le_u(_, Iv.SlotAddr(rbp, lim)) == True{} : Bool}; hsp_call_below)
          +hsp_args1: SpillArgs(xb1, XE.Regs.get(rs2, 5), Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs) =
            (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, er2_5) : SpillArgs(xb1, _, Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs);
             spill_args.below_ge(over_vs, xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rbp, Ob.Spill.slot(ctx, U32.add(base, 8)), lim, hbp_al, hbp_hi, hsp_below, hfit_ov, hb1, hsp_args))
          +hc3_2: Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3)
          +p3 = step.copy_args_over(e, rs2, xb1, bits, k, base, ctx, lim, over_vs, er2_15,
            hsp2_al, hsp2_hi, hsp2_le, hbp2_al, hbp2_hi, hbp2_le, hbss, hsp2_below, evlen, hfit_ov, hov_fit, hsp_args1, cs1, hc3_2)
          use_copy_args_over(e, rs2, xb1, bits, k, base, ctx, over_vs, p3, CallSlowEnterOk(e, rs, xb, bits, u, k, base, ctx, reg_vs, over_vs),
            +k3 => +rs3 => +xb2 => +xb3 => hk3_le => hs3 => +erip3_r => +hb2_raw => +ho3 => hov3 => +e3_4 => +e3_5 => +e3_12 => +e3_13 => +e3_14 => +e3_15 => +hsl3 =>
              +hb2_call: Op.BelowEq(xb1, xb2, rsp_call) =
                (%Equal.trans(Word(64n), Word.sub(64n, XE.Regs.get(rs2, 4), XW.U64.from_nat(8n)), Word.sub(64n, rsp_pad, XW.U64.from_nat(8n)), rsp_call,
                   Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs2, 4), rsp_pad, ersp2), ersp_call_eq) : Op.BelowEq(xb1, xb2, _); hb2_raw)
              +hb02: Op.BelowEq(xb, xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n))) =
                Op.below.trans(xb, xb1, xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n)), hb1,
                  Op.below.widen(xb1, xb2, rsp_call, Word.sub(64n, rsp, XW.U64.from_nat(8n)), hsp_call_le_sp8, hb2_call))
              +cs2 = Op.below.code_same(xb, xb2, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb02)
              +cs3 = over.code_same(xb2, xb3, Mc.Env.m0(e), ho3, cs2)
              +hsav2 = saved_at.below(SlotRegList(n_sav, 0), xb1, xb2, rsp, 0n, d_call, rs, hsp_al, ({==}, ({==}, {==})), hsp_hi73, hd_call_le160, hlt_sav_call, hb2_call, hsav1)
              +hsav3 = saved_at.over(SlotRegList(n_sav, 0), xb2, xb3, rsp, 0n, rs, hsp_al, hsp_hi73, hsp_le, ({==}, ({==}, {==})),
                (%Equal.sym(Nat, List.length(&2, U32, SlotRegList(n_sav, 0)), n_sav, slot_reg_list.len(n_sav, 0)) :
                  {Nat.is_le(Nat.add(0n, Nat.mul(8n, _)), 128n) == True{} : Bool}; save_n.mul8_le128(sn, hle8)), ho3, hsav2)
              +erip3: {XE.Regs.rip(rs3) == rip3 : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs3), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(List.length(&2, Word(8n), b3))), rip3, erip3_r,
                  Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b3))), XE.Regs.rip(rs2), rip2, erip2))
              +er3_4: {XE.Regs.get(rs3, 4) == rsp_pad : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 4), XE.Regs.get(rs2, 4), rsp_pad, e3_4, ersp2)
              +er3_5: {XE.Regs.get(rs3, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), rbp, e3_5, er2_5)
              +er3_12: {XE.Regs.get(rs3, 12) == XE.Regs.get(rs, 12) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 12), XE.Regs.get(rs2, 12), XE.Regs.get(rs, 12), e3_12, er2_12)
              +er3_13: {XE.Regs.get(rs3, 13) == XE.Regs.get(rs, 13) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 13), XE.Regs.get(rs2, 13), XE.Regs.get(rs, 13), e3_13, er2_13)
              +er3_14: {XE.Regs.get(rs3, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), St.FnTab.va(), e3_14, er2_14)
              +er3_15: {XE.Regs.get(rs3, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), St.Data.va(), e3_15, er2_15)
              +hsl03: Op.SlotRegsEx(rs, rs3, 3) = Op.slot_regs_ex.trans_same(rs, rs2, rs3, 3, hsl02, hsl3)
              # Step 4: Shift.args(len(reg_vs), 0, base, ctx)
              +hsa3: ShiftArgs(rs3, xb3, XE.Regs.get(rs3, 5), ctx, base, 0, reg_vs) =
                (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, er3_5) : ShiftArgs(rs3, xb3, _, ctx, base, 0, reg_vs);
                 shift_args.over(reg_vs, rs3, xb2, xb3, rbp, ctx, base, 0, hbp_al, hbp_hi, hbp_le, ho3,
                   shift_args.below(reg_vs, rs3, xb, xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rbp, ctx, base, 0, lim, hbp_al, hbp_hi, hsp_below, hfit_sh, hb02,
                     shift_args.of_slot_eq(reg_vs, rs, rs3, xb, rbp, ctx, base, 0, hsl03, hsa0))))
              +hbp3_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs3, 5)), 28681) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, er3_5) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hbp_hi)
              +hbp3_le: {XW.U64.le_u(XE.Regs.get(rs3, 5), XEl.Stack.rsp()) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, er3_5) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hbp_le)
              +hc4_3: Mc.CodeSpan(b4_r, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
                (%Equal.sym(Bs(), b4_r, b4, eb4) : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3));
                 %Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3, erip3) : Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4)
              +p4 = step.shift_args(reg_vs, e, rs3, xb3, bits, 0, base, ctx, hpos, hlt2g, hbp3_hi, hbp3_le, hfit_reg, hsa3, cs3, hc4_3)
              use_shift_args(e, rs3, xb3, bits, 0, base, ctx, reg_vs, p4, CallSlowEnterOk(e, rs, xb, bits, u, k, base, ctx, reg_vs, over_vs),
                +k4 => +rs4 => hk4_le => hs4 => +erip4_r => hreg4 => +e4_4 => +e4_5 => _ => +e4_12 => +e4_13 => +e4_14 => +e4_15 => _ =>
                  +erip4: {XE.Regs.rip(rs4) == rip4 : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(List.length(&2, Word(8n), b4_r))), rip4, erip4_r,
                      Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(List.length(&2, Word(8n), b4_r))),
                        Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), b4_r))), rip4,
                        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b4_r))), XE.Regs.rip(rs3), rip3, erip3),
                        Equal.cong(Bs(), Word(64n), z => Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), z))), b4_r, b4, eb4)))
                  # Step 5: imm32 r11, u
                  +hc5_4: Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs4)) =
                    (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip4, erip4) : Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc5)
                  +hs5 = Mc.step.imm32(e, rs4, xb3, bits, 11, u, {==}, cs3, hc5_4)
                  +rip5_r = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(6n))
                  +rs5 = XE.Regs.set(XE.Regs.set_rip(rs4, rip5_r), 11, H.W64(0, u))
                  +erip5: {XE.Regs.rip(rs5) == rip5 : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5_r, rip5, Ct.rip.set_rip_set(rs4, rip5_r, 11, H.W64(0, u), {==}),
                      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(6n)), XE.Regs.rip(rs4), rip4, erip4))
                  # Step 6: shl r11, 4
                  +hc6_5: Mc.CodeSpan(b6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs5)) =
                    (%Equal.sym(Word(64n), XE.Regs.rip(rs5), rip5, erip5) : Mc.CodeSpan(b6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc6)
                  use_shl_r11_4(e, rs5, xb3, bits, step.shl_r11_4(e, rs5, xb3, bits, cs3, hc6_5), CallSlowEnterOk(e, rs, xb, bits, u, k, base, ctx, reg_vs, over_vs),
                    +fl => +bits2 => hs6 =>
                      +rip6_r = Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(4n))
                      +v11 = XW.U64.shl6(XE.Regs.get(rs5, 11), XW.U64.from_nat(4n))
                      +rs6 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs5, rip6_r), fl), 11, v11)
                      +erip6: {XE.Regs.rip(rs6) == rip6 : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.rip(rs6), rip6_r, rip6, Ct.rip.set_rip_fl_set(rs5, rip6_r, fl, 11, v11, {==}),
                          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs5), rip5, erip5))
                      +e6_11: {XE.Regs.get(rs6, 11) == H.W64(0, off) : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.get(rs6, 11), v11, H.W64(0, off),
                          St.regs.get.set.eq(XE.Regs.set_flags(XE.Regs.set_rip(rs5, rip6_r), fl), 11, v11, {==}),
                          Equal.trans(Word(64n), v11, XW.U64.shl6(H.W64(0, u), XW.U64.from_nat(4n)), H.W64(0, off),
                            Equal.cong(Word(64n), Word(64n), z => XW.U64.shl6(z, XW.U64.from_nat(4n)), XE.Regs.get(rs5, 11), H.W64(0, u),
                              St.regs.get.set.eq(XE.Regs.set_rip(rs4, rip5_r), 11, H.W64(0, u), {==})),
                            shl4.w64_zero(u, hu_lt)))
                      +e6_4: {XE.Regs.get(rs6, 4) == rsp_pad : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.get(rs6, 4), XE.Regs.get(rs5, 4), rsp_pad, Ct.get_other.set_rip_fl_set(rs5, rip6_r, fl, 11, v11, 4, {==}, {==}, {==}),
                          Equal.trans(Word(64n), XE.Regs.get(rs5, 4), XE.Regs.get(rs4, 4), rsp_pad, Ct.get_other.set_rip_set(rs4, rip5_r, 11, H.W64(0, u), 4, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs4, 4), XE.Regs.get(rs3, 4), rsp_pad, e4_4, er3_4)))
                      +e6_5: {XE.Regs.get(rs6, 5) == rbp : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.get(rs6, 5), XE.Regs.get(rs5, 5), rbp, Ct.get_other.set_rip_fl_set(rs5, rip6_r, fl, 11, v11, 5, {==}, {==}, {==}),
                          Equal.trans(Word(64n), XE.Regs.get(rs5, 5), XE.Regs.get(rs4, 5), rbp, Ct.get_other.set_rip_set(rs4, rip5_r, 11, H.W64(0, u), 5, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(rs3, 5), rbp, e4_5, er3_5)))
                      +e6_12: {XE.Regs.get(rs6, 12) == XE.Regs.get(rs, 12) : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.get(rs6, 12), XE.Regs.get(rs5, 12), XE.Regs.get(rs, 12), Ct.get_other.set_rip_fl_set(rs5, rip6_r, fl, 11, v11, 12, {==}, {==}, {==}),
                          Equal.trans(Word(64n), XE.Regs.get(rs5, 12), XE.Regs.get(rs4, 12), XE.Regs.get(rs, 12), Ct.get_other.set_rip_set(rs4, rip5_r, 11, H.W64(0, u), 12, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(rs3, 12), XE.Regs.get(rs, 12), e4_12, er3_12)))
                      +e6_13: {XE.Regs.get(rs6, 13) == XE.Regs.get(rs, 13) : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.get(rs6, 13), XE.Regs.get(rs5, 13), XE.Regs.get(rs, 13), Ct.get_other.set_rip_fl_set(rs5, rip6_r, fl, 11, v11, 13, {==}, {==}, {==}),
                          Equal.trans(Word(64n), XE.Regs.get(rs5, 13), XE.Regs.get(rs4, 13), XE.Regs.get(rs, 13), Ct.get_other.set_rip_set(rs4, rip5_r, 11, H.W64(0, u), 13, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(rs3, 13), XE.Regs.get(rs, 13), e4_13, er3_13)))
                      +e6_14: {XE.Regs.get(rs6, 14) == St.FnTab.va() : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.get(rs6, 14), XE.Regs.get(rs5, 14), St.FnTab.va(), Ct.get_other.set_rip_fl_set(rs5, rip6_r, fl, 11, v11, 14, {==}, {==}, {==}),
                          Equal.trans(Word(64n), XE.Regs.get(rs5, 14), XE.Regs.get(rs4, 14), St.FnTab.va(), Ct.get_other.set_rip_set(rs4, rip5_r, 11, H.W64(0, u), 14, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(rs3, 14), St.FnTab.va(), e4_14, er3_14)))
                      +e6_15: {XE.Regs.get(rs6, 15) == St.Data.va() : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.get(rs6, 15), XE.Regs.get(rs5, 15), St.Data.va(), Ct.get_other.set_rip_fl_set(rs5, rip6_r, fl, 11, v11, 15, {==}, {==}, {==}),
                          Equal.trans(Word(64n), XE.Regs.get(rs5, 15), XE.Regs.get(rs4, 15), St.Data.va(), Ct.get_other.set_rip_set(rs4, rip5_r, 11, H.W64(0, u), 15, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(rs3, 15), St.Data.va(), e4_15, er3_15)))
                      +hsl46: Op.SlotRegsEx(rs4, rs6, 3) =
                        Op.slot_regs_eq.set_reserved(rs4, XE.Regs.set_flags(XE.Regs.set_rip(rs5, rip6_r), fl), 11, v11, {==}, {==},
                          Op.slot_regs_eq.set_flags(rs4, XE.Regs.set_rip(rs5, rip6_r), fl,
                            Op.slot_regs_eq.set_rip(rs4, rs5, rip6_r,
                              Op.slot_regs_eq.set_reserved(rs4, XE.Regs.set_rip(rs4, rip5_r), 11, H.W64(0, u), {==}, {==},
                                Op.slot_regs_eq.set_rip(rs4, rs4, rip5_r, Op.slot_regs_eq.refl(rs4))))))
                      # Step 7: call qword [r14 + r11]
                      +sp6_1 = Word.sub(64n, XE.Regs.get(rs6, 4), XW.U64.from_nat(8n))
                      +esp6_1: {sp6_1 == rsp_call : Word(64n)} =
                        Equal.trans(Word(64n), sp6_1, Word.sub(64n, rsp_pad, XW.U64.from_nat(8n)), rsp_call,
                          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs6, 4), rsp_pad, e6_4), ersp_call_eq)
                      +hr_sp6: Iv.StackRange(sp6_1) = (%Equal.sym(Word(64n), sp6_1, rsp_call, esp6_1) : Iv.StackRange(_); hr_sp_call)
                      +hc7_6: Mc.CodeSpan(b7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs6)) =
                        (%Equal.sym(Word(64n), XE.Regs.rip(rs6), rip6, erip6) : Mc.CodeSpan(b7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc7)
                      +hs7_raw = step.call_fn.ok.go(e, rs6, xb3, bits2, off, e6_14, e6_11, hnc, hnc8, hle_bss, hr_sp6, hgr, cs3, hc7_6)
                      +rip7_r = Word.add(64n, XE.Regs.rip(rs6), XW.U64.from_nat(4n))
                      +erip7_r: {rip7_r == rip_ret : Word(64n)} =
                        Equal.trans(Word(64n), rip7_r, rip7, rip_ret,
                          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs6), rip6, erip6), erip_tot)
                      +rs7 = XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off))))
                      +xb4_raw = St.Bytes.store64(xb3, sp6_1, rip7_r)
                      +xb4 = St.Bytes.store64(xb3, rsp_call, rip_ret)
                      +exb4: {xb4_raw == xb4 : XM.Bytes} =
                        (%Equal.sym(Word(64n), sp6_1, rsp_call, esp6_1) : {St.Bytes.store64(xb3, _, rip7_r) == xb4 : XM.Bytes};
                         %Equal.sym(Word(64n), rip7_r, rip_ret, erip7_r) : {St.Bytes.store64(xb3, rsp_call, _) == xb4 : XM.Bytes}; {==})
                      +hs7: XSt.Steps(1n, Mc.StateOf(e, rs6, xb3, bits2), Mc.StateOf(Env.with_call(e), rs7, xb4, bits2)) =
                        (%exb4 : XSt.Steps(1n, Mc.StateOf(e, rs6, xb3, bits2), Mc.StateOf(Env.with_call(e), rs7, _, bits2)); hs7_raw)
                      +hs_tail = XSt.steps.trans(k4, 3n, Mc.StateOf(e, rs3, xb3, bits), Mc.StateOf(e, rs4, xb3, bits), Mc.StateOf(Env.with_call(e), rs7, xb4, bits2), hs4,
                        XSt.steps.trans(1n, 2n, Mc.StateOf(e, rs4, xb3, bits), Mc.StateOf(e, rs5, xb3, bits), Mc.StateOf(Env.with_call(e), rs7, xb4, bits2), hs5,
                          XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs5, xb3, bits), Mc.StateOf(e, rs6, xb3, bits2), Mc.StateOf(Env.with_call(e), rs7, xb4, bits2), hs6, hs7)))
                      +hs_all_raw = XSt.steps.trans(n_sav, Nat.add(k2, Nat.add(k3, Nat.add(k4, 3n))),
                        Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb1, bits), Mc.StateOf(Env.with_call(e), rs7, xb4, bits2), hs1,
                        XSt.steps.trans(k2, Nat.add(k3, Nat.add(k4, 3n)),
                          Mc.StateOf(e, rs1, xb1, bits), Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(Env.with_call(e), rs7, xb4, bits2), hs2,
                          XSt.steps.trans(k3, Nat.add(k4, 3n),
                            Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(e, rs3, xb3, bits), Mc.StateOf(Env.with_call(e), rs7, xb4, bits2), hs3, hs_tail)))
                      +ktot = Nat.add(3n, Nat.add(n_sav, Nat.add(k2, Nat.add(k4, k3))))
                      +hs_all: XSt.Steps(ktot, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Env.with_call(e), rs7, xb4, bits2)) =
                        (%call_slow.step_sum_eq(n_sav, k2, k3, k4) : XSt.Steps(_, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(Env.with_call(e), rs7, xb4, bits2)); hs_all_raw)
                      +hbound = call_slow.step_bound(n_sav, k2, k4, k3, Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)),
                        save_n.to_nat_le8(sn, hle8), hk2_le, hk4_le, hk3_le)
                      # FnTab target unchanged from xb to xb3
                      +hfn_al = Op.u32.aligned8.add(1048576, off, ({==}, ({==}, {==})), Op.u32.aligned8.shl4(u))
                      +hfn_ge: {U32.is_le(1048576, U32.add(1048576, off)) == True{} : Bool} =
                        Op.u32.ge.to_le(U32.add(1048576, off), 1048576, XMm.u32.add.ge_l(1048576, off, hnc))
                      +etgt: {St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off))) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)} =
                        Equal.trans(Word(64n), St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off))),
                          St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off))),
                          St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))),
                          over.load64_ge1048576(xb2, xb3, U32.add(1048576, off), ho3, hfn_al, hfn_ge),
                          below.load64_hi256(xb, xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n)), U32.add(1048576, off), hfn_al, hb02))
                      +erip7: {XE.Regs.rip(rs7) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.rip(rs7), St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off))),
                          St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))),
                          Mc.regs.rip.set_rip(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off)))), etgt)
                      +e7_4: {XE.Regs.get(rs7, 4) == rsp_call : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.get(rs7, 4), sp6_1, rsp_call,
                          Equal.trans(Word(64n), XE.Regs.get(rs7, 4), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 4), sp6_1,
                            St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 4, St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off)))),
                            St.regs.get.set.eq(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1, {==})), esp6_1)
                      +e7_5 = Equal.trans(Word(64n), XE.Regs.get(rs7, 5), XE.Regs.get(rs6, 5), rbp,
                        Equal.trans(Word(64n), XE.Regs.get(rs7, 5), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 5), XE.Regs.get(rs6, 5),
                          St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 5, St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off)))),
                          Ct.get_other.set_rip_set(rs6, rip7_r, 4, sp6_1, 5, {==}, {==}, {==})), e6_5)
                      +e7_12 = Equal.trans(Word(64n), XE.Regs.get(rs7, 12), XE.Regs.get(rs6, 12), XE.Regs.get(rs, 12),
                        Equal.trans(Word(64n), XE.Regs.get(rs7, 12), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 12), XE.Regs.get(rs6, 12),
                          St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 12, St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off)))),
                          Ct.get_other.set_rip_set(rs6, rip7_r, 4, sp6_1, 12, {==}, {==}, {==})), e6_12)
                      +e7_13 = Equal.trans(Word(64n), XE.Regs.get(rs7, 13), XE.Regs.get(rs6, 13), XE.Regs.get(rs, 13),
                        Equal.trans(Word(64n), XE.Regs.get(rs7, 13), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 13), XE.Regs.get(rs6, 13),
                          St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 13, St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off)))),
                          Ct.get_other.set_rip_set(rs6, rip7_r, 4, sp6_1, 13, {==}, {==}, {==})), e6_13)
                      +e7_14 = Equal.trans(Word(64n), XE.Regs.get(rs7, 14), XE.Regs.get(rs6, 14), St.FnTab.va(),
                        Equal.trans(Word(64n), XE.Regs.get(rs7, 14), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 14), XE.Regs.get(rs6, 14),
                          St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 14, St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off)))),
                          Ct.get_other.set_rip_set(rs6, rip7_r, 4, sp6_1, 14, {==}, {==}, {==})), e6_14)
                      +e7_15 = Equal.trans(Word(64n), XE.Regs.get(rs7, 15), XE.Regs.get(rs6, 15), St.Data.va(),
                        Equal.trans(Word(64n), XE.Regs.get(rs7, 15), XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 15), XE.Regs.get(rs6, 15),
                          St.regs.get.set_rip(XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), 15, St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off)))),
                          Ct.get_other.set_rip_set(rs6, rip7_r, 4, sp6_1, 15, {==}, {==}, {==})), e6_15)
                      +hsl47: Op.SlotRegsEx(rs4, rs7, 3) =
                        Op.slot_regs_eq.set_rip(rs4, XE.Regs.set(XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1), St.Bytes.load64(xb3, H.W64(256, U32.add(1048576, off))),
                          Op.slot_regs_eq.set_reserved(rs4, XE.Regs.set_rip(rs6, rip7_r), 4, sp6_1, {==}, {==},
                            Op.slot_regs_eq.set_rip(rs4, rs6, rip7_r, hsl46)))
                      +hreg7 = reg_args.of_slot_eq(reg_vs, rs4, rs7, 0, hfit_reg, hsl47, hreg4)
                      +hb34: Op.BelowEq(xb3, xb4, rsp_call) =
                        Op.below.store(xb3, xb3, rsp_call, rsp_call, rip_ret, Op.below.refl(xb3, rsp_call), hsp_call_al, hr_sp_call,
                          (%Equal.sym(Cmp, Word.cmp(64n, rsp_call, rsp_call), Nat.cmp(N.to(64n, rsp_call), N.to(64n, rsp_call)), Q.cmp.to(64n, rsp_call, rsp_call)) : {Cmp.is_le(_) == True{} : Bool};
                           K.le.refl(N.to(64n, rsp_call))))
                      +hsav4 = saved_at.below(SlotRegList(n_sav, 0), xb3, xb4, rsp, 0n, d_call, rs, hsp_al, ({==}, ({==}, {==})), hsp_hi73, hd_call_le160, hlt_sav_call, hb34, hsav3)
                      +hov4 = over_args.store64_stack(over_vs, xb3, 128, rsp_call, rip_ret, hsp_call_al, hr_sp_call, ({==}, ({==}, {==})), hov3)
                      (ktot, (rs7, (xb2, (xb3, (bits2, ({==}, (hbound, (hs_all, (erip7, (e7_4, (e7_5, (e7_12, (e7_13, (e7_14, (e7_15, (hreg7, (hb02, (ho3, (hsav4, hov4))))))))))))))))))))))))

def step.call_slow_oos(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +u: U32, +k: U32, +base: U32, +ctx: Ob.Ctx, +lim: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  +hpos: {U32.is_lt(0, base) == True{} : Bool},
  +hlt2g: {U32.is_lt(base, 2147483648) == True{} : Bool},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28674) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hu_lt: {U32.is_lt(u, 268435456) == True{} : Bool},
  +hnc: {H.carry(1048576, U32.shln(u, 4n)) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, U32.shln(u, 4n)), 8) == False{} : Bool},
  +hle_bss: {U32.is_le(U32.add(U32.add(1048576, U32.shln(u, 4n)), 8), Mc.Env.bss(e)) == True{} : Bool},
  +hgr: {XE.Calls.grant(Env.calls(e), 1n+Mc.Env.depth(e)) == False{} : Bool},
  +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +evlen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  +hfit_ov: Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp_args: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs),
  +elen_reg: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(k, 8)) : Nat},
  hfit_reg: Op.LocalsFit(0, reg_vs, 8),
  hfit_sh: ShiftSpillFit(ctx, base, 0, reg_vs, lim),
  hsa0: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, base, 0, reg_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(CallSlow.enter_bs(u, k, base, ctx),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  CallOosOk(e, rs, xb, bits, Nat.add(21n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))):
  +bnd = Nat.add(21n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))
  +rip0 = XE.Regs.rip(rs)
  +rsp = XE.Regs.get(rs, 4)
  +rbp = XE.Regs.get(rs, 5)
  +sn = U32.min(base, 8)
  +n_sav = U32.to_nat(sn)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  +pad = Bool.pick(Nat, odd, 8n, 0n)
  +d_pad = Nat.add(Nat.mul(8n, n_sav), pad)
  +d_call = Nat.add(d_pad, 8n)
  +rsp_pad = Word.sub(64n, rsp, XW.U64.from_nat(d_pad))
  +rsp_call = Word.sub(64n, rsp, XW.U64.from_nat(d_call))
  +off = U32.shln(u, 4n)
  +hle8 = u32.min.le_r(base, 8)
  +hd_pad_le64 = save_pad.le64(sn, hle8)
  +hd_pad_le128 = K.le.trans(d_pad, 64n, 128n, hd_pad_le64, {==})
  +hsp_hi73 = u32.ge28674_to_28673(St.Hi(rsp), hsp_hi)
  +hle_sp_pad = sub_nat.le(rsp, d_pad, hsp_hi73, hsp_le, hd_pad_le128)
  +hsp_pad_le: {XW.U64.le_u(rsp_pad, XEl.Stack.rsp()) == True{} : Bool} = Iv.cmp.trans.le(64n, rsp_pad, rsp, XEl.Stack.rsp(), hle_sp_pad, hsp_le)
  +hsp_pad_hi = hi.sub_nat_ge28673(rsp, d_pad, hsp_hi, hd_pad_le128)
  +hsp_pad_al: St.Aligned8(rsp_pad) =
    Ct.aligned8.sub(rsp, XW.U64.from_nat(d_pad), hsp_al, aligned8.save_pad(sn, hle8))
  +ersp_call_eq: {Word.sub(64n, rsp_pad, XW.U64.from_nat(8n)) == rsp_call : Word(64n)} =
    Ct.word.sub.sub_nat(rsp, d_pad, 8n)
  +hsp_call_le_sp8: {XW.U64.le_u(rsp_call, Word.sub(64n, rsp, XW.U64.from_nat(8n))) == True{} : Bool} =
    w64.sub_lt_le(rsp, d_pad, hsp_hi73, hd_pad_le64)
  +hsp_call_below: {XW.U64.le_u(rsp_call, Iv.SlotAddr(rbp, lim)) == True{} : Bool} =
    Iv.cmp.trans.le(64n, rsp_call, Word.sub(64n, rsp, XW.U64.from_nat(8n)), Iv.SlotAddr(rbp, lim), hsp_call_le_sp8, hsp_below)
  +b1 = Xe.pure.bs(o => Ob.Save.regs(n_sav, 0, o), Xe.pure.save_regs(n_sav, 0))
  +b2 = Xe.pure.bs(o => Ob.Pad.push(odd, o), Xe.pure.pad_push(odd))
  +b3 = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
  +b4 = Xe.pure.bs(o => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o), Xe.pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx))
  +b4_r = Xe.pure.bs(o => Ob.Shift.args(List.length(&2, Sx.Wasm.Value, reg_vs), 0, base, ctx, o), Xe.pure.shift_args(List.length(&2, Sx.Wasm.Value, reg_vs), 0, base, ctx))
  +eb4: {b4_r == b4 : Bs()} = (%Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, reg_vs), U32.to_nat(U32.min(k, 8)), elen_reg) : {Xe.pure.bs(o => Ob.Shift.args(_, 0, base, ctx, o), Xe.pure.shift_args(_, 0, base, ctx)) == b4 : Bs()}; {==})
  +b5 = Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), u, o), Xe.pure.imm32(Ob.R.r11(), u))
  +b6: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)]
  +b7: Bs() = [Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)]
  +t6 = K.app(Word(8n), b6, b7)
  +t5 = K.app(Word(8n), b5, t6)
  +t4 = K.app(Word(8n), b4, t5)
  +t3 = K.app(Word(8n), b3, t4)
  +t2 = K.app(Word(8n), b2, t3)
  +hc1 = Mc.code_span.l(b1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +hct2 = Mc.code_span.r(b1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), b1)))
  +hc2 = Mc.code_span.l(b2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hct2)
  +hct3 = Mc.code_span.r(b2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hct2)
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), b2)))
  +hc3 = Mc.code_span.l(b3, t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hct3)
  +hct4 = Mc.code_span.r(b3, t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hct3)
  +rip3 = Word.add(64n, rip2, XW.U64.from_nat(List.length(&2, Word(8n), b3)))
  +hc4 = Mc.code_span.l(b4, t5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hct4)
  +hct5 = Mc.code_span.r(b4, t5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hct4)
  +rip4 = Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), b4)))
  +hc5 = Mc.code_span.l(b5, t6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hct5)
  +hct6 = Mc.code_span.r(b5, t6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip4, hct5)
  +rip5 = Word.add(64n, rip4, XW.U64.from_nat(6n))
  +hc6 = Mc.code_span.l(b6, b7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5, hct6)
  +hc7 = Mc.code_span.r(b6, b7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5, hct6)
  +rip6 = Word.add(64n, rip5, XW.U64.from_nat(4n))
  +p1 = step.save_regs(e, rs, xb, bits, sn, hle8, hsp_al, hsp_hi73, hsp_le, cs, hc1)
  use_save_regs(e, rs, xb, bits, sn, p1, CallOosOk(e, rs, xb, bits, bnd),
    +rs1 => +xb1 => hs1 => +erip1 => +ersp1 => +hb1 => _ => +er15_1 =>
      +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb1)
      +hc2_1: Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2)
      +p2 = step.pad_push(e, rs1, xb1, bits, odd, cs1, hc2_1)
      use_pad_push(e, rs1, xb1, bits, odd, p2, CallOosOk(e, rs, xb, bits, bnd),
        +k2 => +rs2 => hk2_le => hs2 => +erip2_r => +ersp2_r => +e2_5 => _ => _ => +e2_14 => +e2_15 => +hsl2 =>
          +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), b2))), rip2, erip2_r,
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b2))), XE.Regs.rip(rs1), rip1, erip1))
          +ersp2: {XE.Regs.get(rs2, 4) == rsp_pad : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.sub(64n, Word.sub(64n, rsp, XW.U64.from_nat(Nat.mul(8n, n_sav))), XW.U64.from_nat(pad)), rsp_pad,
              Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(pad)),
                Word.sub(64n, Word.sub(64n, rsp, XW.U64.from_nat(Nat.mul(8n, n_sav))), XW.U64.from_nat(pad)), ersp2_r,
                Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(pad)), XE.Regs.get(rs1, 4), Word.sub(64n, rsp, XW.U64.from_nat(Nat.mul(8n, n_sav))), ersp1)),
              Ct.word.sub.sub_nat(rsp, Nat.mul(8n, n_sav), pad))
          +er2_5: {XE.Regs.get(rs2, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), rbp, e2_5, Ct.regs15.get(rs1, rs, 5, {==}, {==}, er15_1))
          +er2_14: {XE.Regs.get(rs2, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), St.FnTab.va(), e2_14, Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), Ct.regs15.get(rs1, rs, 14, {==}, {==}, er15_1), er14))
          +er2_15: {XE.Regs.get(rs2, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), St.Data.va(), e2_15, Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), Ct.regs15.get(rs1, rs, 15, {==}, {==}, er15_1), er15))
          +hsl02: Op.SlotRegsEx(rs, rs2, 3) = Op.slot_regs_ex.trans_same(rs, rs1, rs2, 3, slot_regs_ex.of_regs15(rs, rs1, er15_1), hsl2)
          +hsp2_al: St.Aligned8(XE.Regs.get(rs2, 4)) = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 4), rsp_pad, ersp2) : St.Aligned8(_); hsp_pad_al)
          +hsp2_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs2, 4)), 28673) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 4), rsp_pad, ersp2) : {U32.is_ge(St.Hi(_), 28673) == True{} : Bool}; hsp_pad_hi)
          +hsp2_le: {XW.U64.le_u(XE.Regs.get(rs2, 4), XEl.Stack.rsp()) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 4), rsp_pad, ersp2) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hsp_pad_le)
          +hbp2_al: St.Aligned8(XE.Regs.get(rs2, 5)) = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, er2_5) : St.Aligned8(_); hbp_al)
          +hbp2_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs2, 5)), 28681) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, er2_5) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hbp_hi)
          +hbp2_le: {XW.U64.le_u(XE.Regs.get(rs2, 5), XEl.Stack.rsp()) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, er2_5) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hbp_le)
          +hsp2_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs2, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs2, 5), lim)) == True{} : Bool} =
            (%Equal.sym(Word(64n), XE.Regs.get(rs2, 4), rsp_pad, ersp2) : {XW.U64.le_u(Word.sub(64n, _, XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs2, 5), lim)) == True{} : Bool};
             %Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, er2_5) : {XW.U64.le_u(Word.sub(64n, rsp_pad, XW.U64.from_nat(8n)), Iv.SlotAddr(_, lim)) == True{} : Bool};
             %Equal.sym(Word(64n), Word.sub(64n, rsp_pad, XW.U64.from_nat(8n)), rsp_call, ersp_call_eq) : {XW.U64.le_u(_, Iv.SlotAddr(rbp, lim)) == True{} : Bool}; hsp_call_below)
          +hsp_args1: SpillArgs(xb1, XE.Regs.get(rs2, 5), Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs) =
            (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, er2_5) : SpillArgs(xb1, _, Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs);
             spill_args.below_ge(over_vs, xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rbp, Ob.Spill.slot(ctx, U32.add(base, 8)), lim, hbp_al, hbp_hi, hsp_below, hfit_ov, hb1, hsp_args))
          +hc3_2: Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3)
          +p3 = step.copy_args_over(e, rs2, xb1, bits, k, base, ctx, lim, over_vs, er2_15,
            hsp2_al, hsp2_hi, hsp2_le, hbp2_al, hbp2_hi, hbp2_le, hbss, hsp2_below, evlen, hfit_ov, hov_fit, hsp_args1, cs1, hc3_2)
          use_copy_args_over(e, rs2, xb1, bits, k, base, ctx, over_vs, p3, CallOosOk(e, rs, xb, bits, bnd),
            +k3 => +rs3 => +xb2 => +xb3 => hk3_le => hs3 => +erip3_r => +hb2_raw => +ho3 => _ => _ => +e3_5 => _ => _ => +e3_14 => _ => +hsl3 =>
              +hb2_call: Op.BelowEq(xb1, xb2, rsp_call) =
                (%Equal.trans(Word(64n), Word.sub(64n, XE.Regs.get(rs2, 4), XW.U64.from_nat(8n)), Word.sub(64n, rsp_pad, XW.U64.from_nat(8n)), rsp_call,
                   Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs2, 4), rsp_pad, ersp2), ersp_call_eq) : Op.BelowEq(xb1, xb2, _); hb2_raw)
              +hb02: Op.BelowEq(xb, xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n))) =
                Op.below.trans(xb, xb1, xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n)), hb1,
                  Op.below.widen(xb1, xb2, rsp_call, Word.sub(64n, rsp, XW.U64.from_nat(8n)), hsp_call_le_sp8, hb2_call))
              +cs2 = Op.below.code_same(xb, xb2, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb02)
              +cs3 = over.code_same(xb2, xb3, Mc.Env.m0(e), ho3, cs2)
              +erip3: {XE.Regs.rip(rs3) == rip3 : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs3), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(List.length(&2, Word(8n), b3))), rip3, erip3_r,
                  Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b3))), XE.Regs.rip(rs2), rip2, erip2))
              +er3_5: {XE.Regs.get(rs3, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), rbp, e3_5, er2_5)
              +er3_14: {XE.Regs.get(rs3, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), St.FnTab.va(), e3_14, er2_14)
              +hsl03: Op.SlotRegsEx(rs, rs3, 3) = Op.slot_regs_ex.trans_same(rs, rs2, rs3, 3, hsl02, hsl3)
              +hsa3: ShiftArgs(rs3, xb3, XE.Regs.get(rs3, 5), ctx, base, 0, reg_vs) =
                (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, er3_5) : ShiftArgs(rs3, xb3, _, ctx, base, 0, reg_vs);
                 shift_args.over(reg_vs, rs3, xb2, xb3, rbp, ctx, base, 0, hbp_al, hbp_hi, hbp_le, ho3,
                   shift_args.below(reg_vs, rs3, xb, xb2, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rbp, ctx, base, 0, lim, hbp_al, hbp_hi, hsp_below, hfit_sh, hb02,
                     shift_args.of_slot_eq(reg_vs, rs, rs3, xb, rbp, ctx, base, 0, hsl03, hsa0))))
              +hbp3_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs3, 5)), 28681) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, er3_5) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hbp_hi)
              +hbp3_le: {XW.U64.le_u(XE.Regs.get(rs3, 5), XEl.Stack.rsp()) == True{} : Bool} = (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, er3_5) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hbp_le)
              +hc4_3: Mc.CodeSpan(b4_r, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
                (%Equal.sym(Bs(), b4_r, b4, eb4) : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3));
                 %Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3, erip3) : Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4)
              +p4 = step.shift_args(reg_vs, e, rs3, xb3, bits, 0, base, ctx, hpos, hlt2g, hbp3_hi, hbp3_le, hfit_reg, hsa3, cs3, hc4_3)
              use_shift_args(e, rs3, xb3, bits, 0, base, ctx, reg_vs, p4, CallOosOk(e, rs, xb, bits, bnd),
                +k4 => +rs4 => hk4_le => hs4 => +erip4_r => _ => _ => _ => _ => _ => _ => +e4_14 => _ => _ =>
                  +erip4: {XE.Regs.rip(rs4) == rip4 : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(List.length(&2, Word(8n), b4_r))), rip4, erip4_r,
                      Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(List.length(&2, Word(8n), b4_r))),
                        Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), b4_r))), rip4,
                        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b4_r))), XE.Regs.rip(rs3), rip3, erip3),
                        Equal.cong(Bs(), Word(64n), z => Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), z))), b4_r, b4, eb4)))
                  +hc5_4: Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs4)) =
                    (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip4, erip4) : Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc5)
                  +hs5 = Mc.step.imm32(e, rs4, xb3, bits, 11, u, {==}, cs3, hc5_4)
                  +rip5_r = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(6n))
                  +rs5 = XE.Regs.set(XE.Regs.set_rip(rs4, rip5_r), 11, H.W64(0, u))
                  +erip5: {XE.Regs.rip(rs5) == rip5 : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5_r, rip5, Ct.rip.set_rip_set(rs4, rip5_r, 11, H.W64(0, u), {==}),
                      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(6n)), XE.Regs.rip(rs4), rip4, erip4))
                  +hc6_5: Mc.CodeSpan(b6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs5)) =
                    (%Equal.sym(Word(64n), XE.Regs.rip(rs5), rip5, erip5) : Mc.CodeSpan(b6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc6)
                  use_shl_r11_4(e, rs5, xb3, bits, step.shl_r11_4(e, rs5, xb3, bits, cs3, hc6_5), CallOosOk(e, rs, xb, bits, bnd),
                    +fl => +bits2 => hs6 =>
                      +rip6_r = Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(4n))
                      +v11 = XW.U64.shl6(XE.Regs.get(rs5, 11), XW.U64.from_nat(4n))
                      +rs6 = XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs5, rip6_r), fl), 11, v11)
                      +erip6: {XE.Regs.rip(rs6) == rip6 : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.rip(rs6), rip6_r, rip6, Ct.rip.set_rip_fl_set(rs5, rip6_r, fl, 11, v11, {==}),
                          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs5), rip5, erip5))
                      +e6_11: {XE.Regs.get(rs6, 11) == H.W64(0, off) : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.get(rs6, 11), v11, H.W64(0, off),
                          St.regs.get.set.eq(XE.Regs.set_flags(XE.Regs.set_rip(rs5, rip6_r), fl), 11, v11, {==}),
                          Equal.trans(Word(64n), v11, XW.U64.shl6(H.W64(0, u), XW.U64.from_nat(4n)), H.W64(0, off),
                            Equal.cong(Word(64n), Word(64n), z => XW.U64.shl6(z, XW.U64.from_nat(4n)), XE.Regs.get(rs5, 11), H.W64(0, u),
                              St.regs.get.set.eq(XE.Regs.set_rip(rs4, rip5_r), 11, H.W64(0, u), {==})),
                            shl4.w64_zero(u, hu_lt)))
                      +e6_14: {XE.Regs.get(rs6, 14) == St.FnTab.va() : Word(64n)} =
                        Equal.trans(Word(64n), XE.Regs.get(rs6, 14), XE.Regs.get(rs5, 14), St.FnTab.va(), Ct.get_other.set_rip_fl_set(rs5, rip6_r, fl, 11, v11, 14, {==}, {==}, {==}),
                          Equal.trans(Word(64n), XE.Regs.get(rs5, 14), XE.Regs.get(rs4, 14), St.FnTab.va(), Ct.get_other.set_rip_set(rs4, rip5_r, 11, H.W64(0, u), 14, {==}, {==}, {==}),
                            Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(rs3, 14), St.FnTab.va(), e4_14, er3_14)))
                      +hc7_6: Mc.CodeSpan(b7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs6)) =
                        (%Equal.sym(Word(64n), XE.Regs.rip(rs6), rip6, erip6) : Mc.CodeSpan(b7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc7)
                      +hoos = step.call_fn.oos(e, rs6, xb3, bits2, off, e6_14, e6_11, hnc, hnc8, hle_bss, hgr, cs3, hc7_6)
                      +hs_pre = XSt.steps.trans(n_sav, Nat.add(k2, Nat.add(k3, Nat.add(k4, 2n))),
                        Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb1, bits), Mc.StateOf(e, rs6, xb3, bits2), hs1,
                        XSt.steps.trans(k2, Nat.add(k3, Nat.add(k4, 2n)),
                          Mc.StateOf(e, rs1, xb1, bits), Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(e, rs6, xb3, bits2), hs2,
                          XSt.steps.trans(k3, Nat.add(k4, 2n),
                            Mc.StateOf(e, rs2, xb1, bits), Mc.StateOf(e, rs3, xb3, bits), Mc.StateOf(e, rs6, xb3, bits2), hs3,
                            XSt.steps.trans(k4, 2n, Mc.StateOf(e, rs3, xb3, bits), Mc.StateOf(e, rs4, xb3, bits), Mc.StateOf(e, rs6, xb3, bits2), hs4,
                              XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs4, xb3, bits), Mc.StateOf(e, rs5, xb3, bits), Mc.StateOf(e, rs6, xb3, bits2), hs5, hs6)))))
                      +hbound3 = call_slow.step_bound(n_sav, k2, k4, k3, Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)),
                        save_n.to_nat_le8(sn, hle8), hk2_le, hk4_le, hk3_le)
                      +h_lt3: {Nat.is_le(Nat.add(n_sav, Nat.add(k2, Nat.add(k3, Nat.add(k4, 2n)))), Nat.add(n_sav, Nat.add(k2, Nat.add(k3, Nat.add(k4, 3n))))) == True{} : Bool} =
                        K.le.mono(n_sav, Nat.add(k2, Nat.add(k3, Nat.add(k4, 2n))), Nat.add(k2, Nat.add(k3, Nat.add(k4, 3n))),
                          K.le.mono(k2, Nat.add(k3, Nat.add(k4, 2n)), Nat.add(k3, Nat.add(k4, 3n)),
                            K.le.mono(k3, Nat.add(k4, 2n), Nat.add(k4, 3n), K.le.mono(k4, 2n, 3n, {==}))))
                      +hbound: {Nat.is_le(Nat.add(n_sav, Nat.add(k2, Nat.add(k3, Nat.add(k4, 2n)))), bnd) == True{} : Bool} =
                        K.le.trans(Nat.add(n_sav, Nat.add(k2, Nat.add(k3, Nat.add(k4, 2n)))), Nat.add(n_sav, Nat.add(k2, Nat.add(k3, Nat.add(k4, 3n)))), bnd,
                          h_lt3, (%Equal.sym(Nat, Nat.add(n_sav, Nat.add(k2, Nat.add(k3, Nat.add(k4, 3n)))), Nat.add(3n, Nat.add(n_sav, Nat.add(k2, Nat.add(k4, k3)))), call_slow.step_sum_eq(n_sav, k2, k3, k4)) : {Nat.is_le(_, bnd) == True{} : Bool}; hbound3))
                      (Nat.add(n_sav, Nat.add(k2, Nat.add(k3, Nat.add(k4, 2n)))), (Mc.StateOf(e, rs6, xb3, bits2), (hbound, (hs_pre, hoos)))))))))

# Emit.call.slow resume (after callee returns to rip_ret with result in rax)
def CallSlowResumeOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rsp0: Word(64n), +rbp: Word(64n), +base: U32, +ctx: Ob.Ctx,
  +stk_rest: List<&2, Sx.Wasm.Value>, +v_ret: Sx.Wasm.Value) -> Data:
  +bs = CallSlow.resume_bs(base, ctx)
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.Regs, rs_end =>
  Sigma<&2, &2, XM.Bytes, xb_end =>
    K.P2({Nat.is_ge(steps, 1n) == True{} : Bool},
    K.P2({Nat.is_le(steps, 12n) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_end, xb_end, bits)),
    K.P2({XE.Regs.rip(rs_end) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs_end, rsp0, rbp),
    K.P2(Op.BelowEq(xb, xb_end, Iv.SlotAddr(rbp, U32.inc(Op.Ctx.m(ctx)))),
         Iv.StackRel(rs_end, xb_end, rbp, ctx, Con{v_ret, stk_rest})))))))>>>

def use_restored_out(+rs3: XE.Regs, +rs0: XE.Regs, +rs2: XE.Regs, +sn: U32,
  p: RestoredOut(rs3, rs0, rs2, sn), A: Type,
  f: RegsPrefix(rs3, rs0, sn) ->
     {XE.Regs.get(rs3, 3) == XE.Regs.get(rs2, 3) : Word(64n)} ->
     {XE.Regs.get(rs3, 5) == XE.Regs.get(rs2, 5) : Word(64n)} ->
     {XE.Regs.get(rs3, 12) == XE.Regs.get(rs2, 12) : Word(64n)} ->
     {XE.Regs.get(rs3, 13) == XE.Regs.get(rs2, 13) : Word(64n)} ->
     {XE.Regs.get(rs3, 14) == XE.Regs.get(rs2, 14) : Word(64n)} ->
     {XE.Regs.get(rs3, 15) == XE.Regs.get(rs2, 15) : Word(64n)} -> A) -> A:
  (hpre, (g3, (g5, (g12, (g13, (g14, g15)))))) = p
  f(hpre, g3, g5, g12, g13, g14, g15)

def step.call_slow_resume(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +rs0: XE.Regs, +rsp0: Word(64n), +rbp: Word(64n), +base: U32, +ctx: Ob.Ctx,
  +stk_rest: List<&2, Sx.Wasm.Value>, +v_ret: Sx.Wasm.Value,
  +erax: {XE.Regs.get(rs, 0) == St.Val64(v_ret) : Word(64n)},
  +ersp: {XE.Regs.get(rs, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(Nat.mul(8n, U32.to_nat(U32.min(base, 8))), Bool.pick(Nat, U32.is_eq(U32.and(U32.min(base, 8), 1), 1), 8n, 0n)))) : Word(64n)},
  +erbp: {XE.Regs.get(rs, 5) == rbp : Word(64n)},
  +er12: {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)},
  +er13: {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_hi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool},
  +hsp_le: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp0, ctx),
  +hok: Op.SlotOk(ctx, base),
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, stk_rest)) == base : U32},
  +hlen: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk_rest), U32.to_nat(base)) == True{} : Bool},
  hsav: Ct.SavedAt(xb, rsp0, 0n, SlotRegList(U32.to_nat(U32.min(base, 8)), 0), rs0),
  hstk0: Iv.StackRel(rs0, xb, rbp, ctx, stk_rest),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(CallSlow.resume_bs(base, ctx),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  CallSlowResumeOk(e, rs, xb, bits, rsp0, rbp, base, ctx, stk_rest, v_ret):
  +rip0 = XE.Regs.rip(rs)
  +sn = U32.min(base, 8)
  +n_sav = U32.to_nat(sn)
  +odd = U32.is_eq(U32.and(sn, 1), 1)
  +pad = Bool.pick(Nat, odd, 8n, 0n)
  +hle8 = u32.min.le_r(base, 8)
  +b1 = Xe.pure.bs(o => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o), Xe.pure.mov64(Ob.R.rbx(), Ob.R.rax()))
  +b2 = Xe.pure.bs(o => Ob.Pad.pop(odd, o), Xe.pure.pad_pop(odd))
  +b3 = Xe.pure.bs(o => Ob.Restore.regs(n_sav, sn, o), Xe.pure.restore_regs(n_sav, sn))
  +b4 = Xe.pure.bs(o => Ob.Store.slot(ctx, base, Ob.R.rbx(), o), Xe.pure.store_slot(ctx, base, Ob.R.rbx()))
  +t3 = K.app(Word(8n), b3, b4)
  +t2 = K.app(Word(8n), b2, t3)
  +hc1 = Mc.code_span.l(b1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +hct2 = Mc.code_span.r(b1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(3n))
  +hc2 = Mc.code_span.l(b2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hct2)
  +hct3 = Mc.code_span.r(b2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hct2)
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), b2)))
  +hc3 = Mc.code_span.l(b3, b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hct3)
  +hc4 = Mc.code_span.r(b3, b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hct3)
  +rip3 = Word.add(64n, rip2, XW.U64.from_nat(List.length(&2, Word(8n), b3)))
  +rip4 = Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), b4)))
  +rip_end = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), CallSlow.resume_bs(base, ctx))))
  +erip_tot: {rip4 == rip_end : Word(64n)} =
    Equal.trans(Word(64n), rip4, Word.add(64n, rip2, XW.U64.from_nat(List.length(&2, Word(8n), t3))), rip_end,
      rip_assoc_app(rip2, b3, b4),
      Equal.trans(Word(64n), Word.add(64n, rip2, XW.U64.from_nat(List.length(&2, Word(8n), t3))), Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), t2))), rip_end,
        rip_assoc_app(rip1, b2, t3), rip_assoc_app(rip0, b1, t2)))
  # Step 1: mov rbx, rax
  +hs1 = Mc.step.mov64(e, rs, xb, bits, 3, 0, {==}, {==}, cs, hc1)
  +rs1 = XE.Regs.set(XE.Regs.set_rip(rs, rip1), 3, XE.Regs.get(rs, 0))
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} = Ct.rip.set_rip_set(rs, rip1, 3, XE.Regs.get(rs, 0), {==})
  +e1_3: {XE.Regs.get(rs1, 3) == St.Val64(v_ret) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 3), XE.Regs.get(rs, 0), St.Val64(v_ret), St.regs.get.set.eq(XE.Regs.set_rip(rs, rip1), 3, XE.Regs.get(rs, 0), {==}), erax)
  +e1_4: {XE.Regs.get(rs1, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(Nat.mul(8n, n_sav), pad))) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4), Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(Nat.mul(8n, n_sav), pad))),
      Ct.get_other.set_rip_set(rs, rip1, 3, XE.Regs.get(rs, 0), 4, {==}, {==}, {==}), ersp)
  +e1_5: {XE.Regs.get(rs1, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5), rbp, Ct.get_other.set_rip_set(rs, rip1, 3, XE.Regs.get(rs, 0), 5, {==}, {==}, {==}), erbp)
  +e1_12: {XE.Regs.get(rs1, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.Heap.va(), Ct.get_other.set_rip_set(rs, rip1, 3, XE.Regs.get(rs, 0), 12, {==}, {==}, {==}), er12)
  +e1_13: {XE.Regs.get(rs1, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), St.Flat.va(), Ct.get_other.set_rip_set(rs, rip1, 3, XE.Regs.get(rs, 0), 13, {==}, {==}, {==}), er13)
  +e1_14: {XE.Regs.get(rs1, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), Ct.get_other.set_rip_set(rs, rip1, 3, XE.Regs.get(rs, 0), 14, {==}, {==}, {==}), er14)
  +e1_15: {XE.Regs.get(rs1, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), Ct.get_other.set_rip_set(rs, rip1, 3, XE.Regs.get(rs, 0), 15, {==}, {==}, {==}), er15)
  # Step 2: Pad.pop(odd)
  +hc2_1: Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2)
  +p2 = step.pad_pop(e, rs1, xb, bits, odd, cs, hc2_1)
  use_pad_pop(e, rs1, xb, bits, odd, p2, CallSlowResumeOk(e, rs, xb, bits, rsp0, rbp, base, ctx, stk_rest, v_ret),
    +k2 => +rs2 => hk2_le => hs2 => +erip2_r => +ersp2_r => +e2_3 => +e2_5 => +e2_12 => +e2_13 => +e2_14 => +e2_15 => _ =>
      +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), b2))), rip2, erip2_r,
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b2))), XE.Regs.rip(rs1), rip1, erip1))
      +ersp2: {XE.Regs.get(rs2, 4) == Word.sub(64n, rsp0, XW.U64.from_nat(Nat.mul(8n, n_sav))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.add(64n, Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(Nat.mul(8n, n_sav), pad))), XW.U64.from_nat(pad)),
          Word.sub(64n, rsp0, XW.U64.from_nat(Nat.mul(8n, n_sav))),
          Equal.trans(Word(64n), XE.Regs.get(rs2, 4), Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(pad)),
            Word.add(64n, Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(Nat.mul(8n, n_sav), pad))), XW.U64.from_nat(pad)), ersp2_r,
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(pad)), XE.Regs.get(rs1, 4), Word.sub(64n, rsp0, XW.U64.from_nat(Nat.add(Nat.mul(8n, n_sav), pad))), e1_4)),
          Ct.word.sub.add_nat(rsp0, Nat.mul(8n, n_sav), pad))
      # Step 3: Restore.regs(n_sav, sn)
      +hc3_2: Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3)
      +p3 = step.restore_regs(e, rs2, xb, bits, rsp0, rs0, sn, hle8, ersp2, hsp_hi, hsp_le, hsav, cs, hc3_2)
      use_restore_regs(e, rs2, xb, bits, rsp0, rs0, sn, p3, CallSlowResumeOk(e, rs, xb, bits, rsp0, rbp, base, ctx, stk_rest, v_ret),
        +rs3 => hs3 => +erip3_r => +ersp3 => hrest =>
          use_restored_out(rs3, rs0, rs2, sn, hrest, CallSlowResumeOk(e, rs, xb, bits, rsp0, rbp, base, ctx, stk_rest, v_ret),
            hpre => g3 => g5 => g12 => g13 => g14 => g15 =>
              +erip3: {XE.Regs.rip(rs3) == rip3 : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs3), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(List.length(&2, Word(8n), b3))), rip3, erip3_r,
                  Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b3))), XE.Regs.rip(rs2), rip2, erip2))
              +e3_3: {XE.Regs.get(rs3, 3) == St.Val64(v_ret) : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 3), XE.Regs.get(rs2, 3), St.Val64(v_ret), g3, Equal.trans(Word(64n), XE.Regs.get(rs2, 3), XE.Regs.get(rs1, 3), St.Val64(v_ret), e2_3, e1_3))
              +e3_5: {XE.Regs.get(rs3, 5) == rbp : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), rbp, g5, Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), rbp, e2_5, e1_5))
              +e3_12: {XE.Regs.get(rs3, 12) == St.Heap.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 12), XE.Regs.get(rs2, 12), St.Heap.va(), g12, Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), St.Heap.va(), e2_12, e1_12))
              +e3_13: {XE.Regs.get(rs3, 13) == St.Flat.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 13), XE.Regs.get(rs2, 13), St.Flat.va(), g13, Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), St.Flat.va(), e2_13, e1_13))
              +e3_14: {XE.Regs.get(rs3, 14) == St.FnTab.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), St.FnTab.va(), g14, Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), St.FnTab.va(), e2_14, e1_14))
              +e3_15: {XE.Regs.get(rs3, 15) == St.Data.va() : Word(64n)} = Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), St.Data.va(), g15, Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), St.Data.va(), e2_15, e1_15))
              +hp3: Iv.PinnedRegs(rs3, rsp0, rbp) = (ersp3, (e3_5, (e3_12, (e3_13, (e3_14, e3_15)))))
              +hstk3 = stack_rel.of_regs_prefix(stk_rest, rs3, rs0, xb, rbp, ctx, base, hlen, hpre, hstk0)
              # Step 4: Store.slot(ctx, base, rbx)
              +hc4_3: Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
                (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3, erip3) : Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4)
              +p4 = Op.step.store_slot(e, rs3, xb, bits, ctx, base, 3, rsp0, rbp, stk_rest, v_ret, {==}, ed, hlen, e3_3, hfs, hok, hp3, hstk3, cs, hc4_3)
              use_store_slot(e, rs3, xb, bits, ctx, base, 3, rsp0, rbp, stk_rest, v_ret, p4, CallSlowResumeOk(e, rs, xb, bits, rsp0, rbp, base, ctx, stk_rest, v_ret),
                +k4 => +rs4 => +xb4 => hk4_le => hs4 => +erip4_r => hp4 => hb4 => hstk4 =>
                  +erip4: {XE.Regs.rip(rs4) == rip_end : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4, rip_end,
                      Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(List.length(&2, Word(8n), b4))), rip4, erip4_r,
                        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b4))), XE.Regs.rip(rs3), rip3, erip3)),
                      erip_tot)
                  +hs_all = XSt.steps.trans(1n, Nat.add(k2, Nat.add(n_sav, k4)),
                    Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs4, xb4, bits), hs1,
                    XSt.steps.trans(k2, Nat.add(n_sav, k4),
                      Mc.StateOf(e, rs1, xb, bits), Mc.StateOf(e, rs2, xb, bits), Mc.StateOf(e, rs4, xb4, bits), hs2,
                      XSt.steps.trans(n_sav, k4, Mc.StateOf(e, rs2, xb, bits), Mc.StateOf(e, rs3, xb, bits), Mc.StateOf(e, rs4, xb4, bits), hs3, hs4)))
                  +hbound: {Nat.is_le(Nat.add(1n, Nat.add(k2, Nat.add(n_sav, k4))), 12n) == True{} : Bool} =
                    nat.le.add_both(1n, 1n, Nat.add(k2, Nat.add(n_sav, k4)), 11n, {==},
                      nat.le.add_both(k2, 1n, Nat.add(n_sav, k4), 10n, hk2_le,
                        nat.le.add_both(n_sav, 8n, k4, 2n, save_n.to_nat_le8(sn, hle8), hk4_le)))
                  (Nat.add(1n, Nat.add(k2, Nat.add(n_sav, k4))), (rs4, (xb4, (nat.ge0(Nat.add(k2, Nat.add(n_sav, k4))), (hbound, (hs_all, (erip4, (hp4, (hb4, hstk4)))))))))))))

# 4.3. Emit.jump (tail call to static function)
# ---------------------------------------------

def nat.ge1.add_r(a: Nat, +b: Nat, hb: {Nat.is_ge(b, 1n) == True{} : Bool}) ->
  {Nat.is_ge(Nat.add(a, b), 1n) == True{} : Bool}:
  match a:
    case 0n: hb
    case 1n++p: nat.ge0(Nat.add(p, b))

def nat.add_9_5_rearr(+a: Nat, +b: Nat) ->
  {Nat.add(Nat.add(9n, a), Nat.add(b, 5n)) == Nat.add(14n, Nat.add(b, a)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(9n, a), Nat.add(b, 5n)), Nat.add(Nat.add(9n, a), Nat.add(5n, b)), Nat.add(14n, Nat.add(b, a)),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(9n, a), z), Nat.add(b, 5n), Nat.add(5n, b), K.add.comm(b, 5n)),
    Equal.trans(Nat, Nat.add(Nat.add(9n, a), Nat.add(5n, b)), Nat.add(9n, Nat.add(a, Nat.add(5n, b))), Nat.add(14n, Nat.add(b, a)),
      K.add.assoc(9n, a, Nat.add(5n, b)),
      Equal.trans(Nat, Nat.add(9n, Nat.add(a, Nat.add(5n, b))), Nat.add(9n, Nat.add(5n, Nat.add(b, a))), Nat.add(14n, Nat.add(b, a)),
        Equal.cong(Nat, Nat, z => Nat.add(9n, z), Nat.add(a, Nat.add(5n, b)), Nat.add(5n, Nat.add(b, a)),
          Equal.trans(Nat, Nat.add(a, Nat.add(5n, b)), Nat.add(Nat.add(5n, b), a), Nat.add(5n, Nat.add(b, a)),
            K.add.comm(a, Nat.add(5n, b)), K.add.assoc(5n, b, a))),
        Equal.sym(Nat, Nat.add(14n, Nat.add(b, a)), Nat.add(9n, Nat.add(5n, Nat.add(b, a))), K.add.assoc(9n, 5n, Nat.add(b, a))))))

def jump.step_bound(+k1: Nat, +k2: Nat, +r: Nat, +ov: Nat,
  hk1: {Nat.is_le(k1, Nat.add(9n, Nat.mul(6n, ov))) == True{} : Bool},
  hk2: {Nat.is_le(k2, Nat.mul(2n, r)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(k1, Nat.add(k2, 5n)), Nat.add(14n, Nat.add(Nat.mul(2n, r), Nat.mul(6n, ov)))) == True{} : Bool}:
  %nat.add_9_5_rearr(Nat.mul(6n, ov), Nat.mul(2n, r)) : {Nat.is_le(Nat.add(k1, Nat.add(k2, 5n)), _) == True{} : Bool}
  nat.le.add_both(k1, Nat.add(9n, Nat.mul(6n, ov)), Nat.add(k2, 5n), Nat.add(Nat.mul(2n, r), 5n),
    hk1, nat.le.add_both(k2, Nat.mul(2n, r), 5n, 5n, hk2, {==}))

def slot_regs_eq.trans(+rs0: XE.Regs, +rs1: XE.Regs, +rs2: XE.Regs,
  h01: Op.SlotRegsEx(rs0, rs1, 3), h12: Op.SlotRegsEx(rs1, rs2, 3)) -> Op.SlotRegsEx(rs0, rs2, 3):
  (a0, (a1, (a2, (a6, (a7, (a8, (a9, a10))))))) = h01
  (b0, (b1, (b2, (b6, (b7, (b8, (b9, b10))))))) = h12
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 0), XE.Regs.get(rs1, 0), XE.Regs.get(rs0, 0), b0, a0),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 1), XE.Regs.get(rs1, 1), XE.Regs.get(rs0, 1), b1, a1),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 2), XE.Regs.get(rs1, 2), XE.Regs.get(rs0, 2), b2, a2),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 6), XE.Regs.get(rs1, 6), XE.Regs.get(rs0, 6), b6, a6),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 7), XE.Regs.get(rs1, 7), XE.Regs.get(rs0, 7), b7, a7),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 8), XE.Regs.get(rs1, 8), XE.Regs.get(rs0, 8), b8, a8),
  (Equal.trans(Word(64n), XE.Regs.get(rs2, 9), XE.Regs.get(rs1, 9), XE.Regs.get(rs0, 9), b9, a9),
   Equal.trans(Word(64n), XE.Regs.get(rs2, 10), XE.Regs.get(rs1, 10), XE.Regs.get(rs0, 10), b10, a10))))))))

def app_split5(+a1: Bs(), +a2: Bs(), +a3: Bs(), +a4: Bs(), +a5: Bs(), +r: Bs()) ->
  {K.app(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, r))))) ==
   K.app(Word(8n), K.app(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, a5)))), r) : Bs()}:
  +s4 = Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), a4, a5), r), K.app(Word(8n), a4, K.app(Word(8n), a5, r)), K.app.assoc(Word(8n), a4, a5, r))
  +s3 = Equal.trans(Bs(), K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, r))),
    K.app(Word(8n), a3, K.app(Word(8n), K.app(Word(8n), a4, a5), r)),
    K.app(Word(8n), K.app(Word(8n), a3, K.app(Word(8n), a4, a5)), r),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), a3, z), K.app(Word(8n), a4, K.app(Word(8n), a5, r)), K.app(Word(8n), K.app(Word(8n), a4, a5), r), s4),
    Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), a3, K.app(Word(8n), a4, a5)), r), K.app(Word(8n), a3, K.app(Word(8n), K.app(Word(8n), a4, a5), r)), K.app.assoc(Word(8n), a3, K.app(Word(8n), a4, a5), r)))
  +s2 = Equal.trans(Bs(), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, r)))),
    K.app(Word(8n), a2, K.app(Word(8n), K.app(Word(8n), a3, K.app(Word(8n), a4, a5)), r)),
    K.app(Word(8n), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, a5))), r),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), a2, z), K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, r))), K.app(Word(8n), K.app(Word(8n), a3, K.app(Word(8n), a4, a5)), r), s3),
    Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, a5))), r), K.app(Word(8n), a2, K.app(Word(8n), K.app(Word(8n), a3, K.app(Word(8n), a4, a5)), r)), K.app.assoc(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, a5)), r)))
  Equal.trans(Bs(), K.app(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, r))))),
    K.app(Word(8n), a1, K.app(Word(8n), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, a5))), r)),
    K.app(Word(8n), K.app(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, a5)))), r),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), a1, z), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, K.app(Word(8n), a5, r)))), K.app(Word(8n), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, a5))), r), s2),
    Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, a5)))), r), K.app(Word(8n), a1, K.app(Word(8n), K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, a5))), r)), K.app.assoc(Word(8n), a1, K.app(Word(8n), a2, K.app(Word(8n), a3, K.app(Word(8n), a4, a5))), r)))

def JumpFnId(f: Nt.Fn, +n: Nu.Nums) -> U32:
  match f:
    case Nt.Fn.rt{u}: U32.from_nat(u)
    case Nt.Fn.def{s, k, u}: Nu.Fun(n, s, k, u)

def Jump.bs(+f: Nt.Fn, +k: U32, +base: U32, +ctx: Ob.Ctx, +n: Nu.Nums) -> Bs():
  +b1 = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
  +b2 = Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx))
  +b3 = Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), JumpFnId(f, n), o), Xe.pure.imm32(Ob.R.r11(), JumpFnId(f, n)))
  +b4: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)]
  +b5: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
               Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)]
  K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5))))

def jump.fn_bytes_eq(f: Nt.Fn, +n: Nu.Nums, +r: Bs()) ->
  {Xe.Jump.fn.bytes(f, n, r) == K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), JumpFnId(f, n), o), Xe.pure.imm32(Ob.R.r11(), JumpFnId(f, n))), r) : Bs()}:
  match f:
    case Nt.Fn.rt{+u}:
      Xe.pure.bytes.of(o => Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), o), Xe.pure.imm32(Ob.R.r11(), U32.from_nat(u)), r)
    case Nt.Fn.def{+s, +k, +u}:
      {==}

def jump.p12(+k: U32, +base: U32, +ctx: Ob.Ctx) -> Xe.Pure(o => Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o))):
  Xe.pure.then(o => Ob.Copy.args.over(k, base, ctx, o), o => Ob.Shift.if(base, k, ctx, o),
    Xe.pure.copy_args_over(k, base, ctx), Xe.pure.shift_if(base, k, ctx))

def jump.code_bytes_eq(+f: Nt.Fn, +k: U32, +base: U32, +ctx: Ob.Ctx, +n: Nu.Nums, +r: Bs()) ->
  {Xe.Pure.bytes(o => Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o)),
     Xe.Jump.fn.bytes(f, n, Xe.Pure.bytes(o => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o), r))) ==
   K.app(Word(8n), Jump.bs(f, k, base, ctx, n), r) : Bs()}:
  +b1 = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
  +b2 = Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx))
  +b3 = Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), JumpFnId(f, n), o), Xe.pure.imm32(Ob.R.r11(), JumpFnId(f, n)))
  +b4: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)]
  +b5: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
               Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)]
  +tail_raw = Xe.Pure.bytes(o => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o), r)
  +e12 = Equal.trans(Bs(),
    Xe.Pure.bytes(o => Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o)), Xe.Jump.fn.bytes(f, n, tail_raw)),
    K.app(Word(8n), K.app(Word(8n), b1, b2), Xe.Jump.fn.bytes(f, n, tail_raw)),
    K.app(Word(8n), b1, K.app(Word(8n), b2, Xe.Jump.fn.bytes(f, n, tail_raw))),
    Equal.trans(Bs(),
      Xe.Pure.bytes(o => Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o)), Xe.Jump.fn.bytes(f, n, tail_raw)),
      K.app(Word(8n), Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o)), jump.p12(k, base, ctx)), Xe.Jump.fn.bytes(f, n, tail_raw)),
      K.app(Word(8n), K.app(Word(8n), b1, b2), Xe.Jump.fn.bytes(f, n, tail_raw)),
      Xe.pure.bytes.of(o => Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o)), jump.p12(k, base, ctx), Xe.Jump.fn.bytes(f, n, tail_raw)),
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), z, Xe.Jump.fn.bytes(f, n, tail_raw)),
        Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o)), jump.p12(k, base, ctx)), K.app(Word(8n), b1, b2),
        Xe.pure.bs.then(o => Ob.Copy.args.over(k, base, ctx, o), o => Ob.Shift.if(base, k, ctx, o),
          Xe.pure.copy_args_over(k, base, ctx), Xe.pure.shift_if(base, k, ctx)))),
    K.app.assoc(Word(8n), b1, b2, Xe.Jump.fn.bytes(f, n, tail_raw)))
  +e45: {tail_raw == K.app(Word(8n), b4, K.app(Word(8n), b5, r)) : Bs()} =
    Xe.pure.bytes.of(o => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o),
      Xe.pure.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30]), r)
  +e345: {Xe.Jump.fn.bytes(f, n, tail_raw) == K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, r))) : Bs()} =
    Equal.trans(Bs(), Xe.Jump.fn.bytes(f, n, tail_raw), K.app(Word(8n), b3, tail_raw),
      K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, r))),
      jump.fn_bytes_eq(f, n, tail_raw),
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b3, z), tail_raw, K.app(Word(8n), b4, K.app(Word(8n), b5, r)), e45))
  Equal.trans(Bs(),
    Xe.Pure.bytes(o => Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o)), Xe.Jump.fn.bytes(f, n, tail_raw)),
    K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, r))))),
    K.app(Word(8n), Jump.bs(f, k, base, ctx, n), r),
    Equal.trans(Bs(),
      Xe.Pure.bytes(o => Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o)), Xe.Jump.fn.bytes(f, n, tail_raw)),
      K.app(Word(8n), b1, K.app(Word(8n), b2, Xe.Jump.fn.bytes(f, n, tail_raw))),
      K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, r))))),
      e12,
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b1, K.app(Word(8n), b2, z)),
        Xe.Jump.fn.bytes(f, n, tail_raw), K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, r))), e345)),
    app_split5(b1, b2, b3, b4, b5, r))

def JumpEnterOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +fn_id: U32, +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>) -> Data:
  +rsp = XE.Regs.get(rs, 4)
  +rbp = XE.Regs.get(rs, 5)
  +off = U32.shln(fn_id, 4n)
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.Regs, rs_end =>
  Sigma<&2, &2, XM.Bytes, xb1 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2({Nat.is_ge(steps, 1n) == True{} : Bool},
    K.P2({Nat.is_le(steps, Nat.add(14n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_end, xb2, bits2)),
    K.P2({XE.Regs.rip(rs_end) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 4) == Word.add(64n, rbp, XW.U64.from_nat(8n)) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 5) == St.Bytes.load64(xb, rbp) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 14) == St.FnTab.va() : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 15) == St.Data.va() : Word(64n)},
    K.P2(RegArgs(rs_end, 0, reg_vs),
    K.P2(Op.BelowEq(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n))),
    K.P2(OverEq(xb1, xb2),
         OverArgs(xb2, 128, over_vs))))))))))))))>>>>>

def step.jump_enter(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +f: Nt.Fn, +k: U32, +base: U32, +ctx: Ob.Ctx, +n: Nu.Nums, +lim: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  +hlt2g: {U32.is_lt(base, 2147483648) == True{} : Bool},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28673) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hsp_lt_bp: {XW.U64.lt_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XE.Regs.get(rs, 5)) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hu_lt: {U32.is_lt(JumpFnId(f, n), 268435456) == True{} : Bool},
  +hnc: {H.carry(1048576, U32.shln(JumpFnId(f, n), 4n)) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, U32.shln(JumpFnId(f, n), 4n)), 8) == False{} : Bool},
  +hle_bss: {U32.is_le(U32.add(U32.add(1048576, U32.shln(JumpFnId(f, n), 4n)), 8), Mc.Env.bss(e)) == True{} : Bool},
  +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +evlen: Bool.pick(Data, U32.is_lt(8, k), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(k, 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hfit_ov: Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp_args: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, U32.add(base, 8)), over_vs),
  +elen_reg: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(k, 8)) : Nat},
  +hfit_reg: Op.LocalsFit(0, reg_vs, 8),
  hfit_sh: ShiftSpillFit(ctx, base, 0, reg_vs, lim),
  hsa0: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, base, 0, reg_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Jump.bs(f, k, base, ctx, n),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  JumpEnterOk(e, rs, xb, bits, JumpFnId(f, n), reg_vs, over_vs):
  +fn_id = JumpFnId(f, n)
  +off = U32.shln(fn_id, 4n)
  +rip0 = XE.Regs.rip(rs)
  +rsp = XE.Regs.get(rs, 4)
  +rbp = XE.Regs.get(rs, 5)
  +b1 = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
  +b2 = Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx))
  +b3 = Xe.pure.bs(o => Ob.X.imm32(Ob.R.r11(), fn_id, o), Xe.pure.imm32(Ob.R.r11(), fn_id))
  +b4: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)]
  +b5: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
               Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)]
  +t4 = K.app(Word(8n), b4, b5)
  +t3 = K.app(Word(8n), b3, t4)
  +t2 = K.app(Word(8n), b2, t3)
  +hc1 = Mc.code_span.l(b1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +hct2 = Mc.code_span.r(b1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), b1)))
  +hc2 = Mc.code_span.l(b2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hct2)
  +hct3 = Mc.code_span.r(b2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hct2)
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), b2)))
  +hc3 = Mc.code_span.l(b3, t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hct3)
  +hct4 = Mc.code_span.r(b3, t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hct3)
  +rip3 = Word.add(64n, rip2, XW.U64.from_nat(6n))
  +hc4 = Mc.code_span.l(b4, b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hct4)
  +hc5 = Mc.code_span.r(b4, b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hct4)
  +rip4 = Word.add(64n, rip3, XW.U64.from_nat(4n))
  # Step 1: Copy.args.over
  +p1 = step.copy_args_over(e, rs, xb, bits, k, base, ctx, lim, over_vs, er15,
    hsp_al, hsp_hi, hsp_le, hbp_al, hbp_hi, hbp_le, hbss, hsp_below, evlen, hfit_ov, hov_fit, hsp_args, cs, hc1)
  use_copy_args_over(e, rs, xb, bits, k, base, ctx, over_vs, p1, JumpEnterOk(e, rs, xb, bits, fn_id, reg_vs, over_vs),
    +k1 => +rs1 => +xb1 => +xb2 => hk1_le => hs1 => +erip1 => +hb1 => +ho2 => hov2 => +e1_4 => +e1_5 => +e1_12 => +e1_13 => +e1_14 => +e1_15 => +hsl1 =>
      +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb1)
      +cs2 = over.code_same(xb1, xb2, Mc.Env.m0(e), ho2, cs1)
      +er1_14 = Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), e1_14, er14)
      +er1_15 = Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), e1_15, er15)
      # Preserve ShiftArgs across Copy.args.over
      +hsa1a = shift_args.of_slot_eq(reg_vs, rs, rs1, xb, rbp, ctx, base, 0, hsl1, hsa0)
      +hsa1b = shift_args.below(reg_vs, rs1, xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rbp, ctx, base, 0, lim, hbp_al, hbp_hi, hsp_below, hfit_sh, hb1, hsa1a)
      +hsa1c = shift_args.over(reg_vs, rs1, xb1, xb2, rbp, ctx, base, 0, hbp_al, hbp_hi, hbp_le, ho2, hsa1b)
      +hsa1: ShiftArgs(rs1, xb2, XE.Regs.get(rs1, 5), ctx, base, 0, reg_vs) =
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, e1_5) : ShiftArgs(rs1, xb2, _, ctx, base, 0, reg_vs); hsa1c)
      +hbp_hi1: {U32.is_ge(St.Hi(XE.Regs.get(rs1, 5)), 28681) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, e1_5) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hbp_hi)
      +hbp_le1: {XW.U64.le_u(XE.Regs.get(rs1, 5), XEl.Stack.rsp()) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, e1_5) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hbp_le)
      +hc2_1: Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2)
      # Step 2: Shift.if
      +p2 = step.shift_if(e, rs1, xb2, bits, base, k, ctx, reg_vs, hlt2g, hbp_hi1, hbp_le1, elen_reg, hfit_reg, hsa1, cs2, hc2_1)
      use_shift_if(e, rs1, xb2, bits, base, k, ctx, reg_vs, p2, JumpEnterOk(e, rs, xb, bits, fn_id, reg_vs, over_vs),
        +k2 => +rs2 => hk2_le => hs2 => +erip2_r => hreg2 => +e2_4 => +e2_5 => _ => +e2_12 => +e2_13 => +e2_14 => +e2_15 =>
          +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), b2))), rip2, erip2_r,
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b2))), XE.Regs.rip(rs1), rip1, erip1))
          +er2_5 = Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), rbp, e2_5, e1_5)
          +er2_12 = Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), e2_12, e1_12)
          +er2_13 = Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), e2_13, e1_13)
          +er2_14 = Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), St.FnTab.va(), e2_14, er1_14)
          +er2_15 = Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), St.Data.va(), e2_15, er1_15)
          # Step 3: imm32 r11, fn_id
          +hc3_2: Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3)
          +hs3 = Mc.step.imm32(e, rs2, xb2, bits, 11, fn_id, {==}, cs2, hc3_2)
          +rip3_r = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(6n))
          +rs3 = XE.Regs.set(XE.Regs.set_rip(rs2, rip3_r), 11, H.W64(0, fn_id))
          +erip3: {XE.Regs.rip(rs3) == rip3 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3_r, rip3, Ct.rip.set_rip_set(rs2, rip3_r, 11, H.W64(0, fn_id), {==}),
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(6n)), XE.Regs.rip(rs2), rip2, erip2))
          +er3_5 = Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), rbp, Ct.get_other.set_rip_set(rs2, rip3_r, 11, H.W64(0, fn_id), 5, {==}, {==}, {==}), er2_5)
          +er3_11: {XE.Regs.get(rs3, 11) == H.W64(0, fn_id) : Word(64n)} = St.regs.get.set.eq(XE.Regs.set_rip(rs2, rip3_r), 11, H.W64(0, fn_id), {==})
          +er3_12 = Equal.trans(Word(64n), XE.Regs.get(rs3, 12), XE.Regs.get(rs2, 12), XE.Regs.get(rs, 12), Ct.get_other.set_rip_set(rs2, rip3_r, 11, H.W64(0, fn_id), 12, {==}, {==}, {==}), er2_12)
          +er3_13 = Equal.trans(Word(64n), XE.Regs.get(rs3, 13), XE.Regs.get(rs2, 13), XE.Regs.get(rs, 13), Ct.get_other.set_rip_set(rs2, rip3_r, 11, H.W64(0, fn_id), 13, {==}, {==}, {==}), er2_13)
          +er3_14 = Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), St.FnTab.va(), Ct.get_other.set_rip_set(rs2, rip3_r, 11, H.W64(0, fn_id), 14, {==}, {==}, {==}), er2_14)
          +er3_15 = Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), St.Data.va(), Ct.get_other.set_rip_set(rs2, rip3_r, 11, H.W64(0, fn_id), 15, {==}, {==}, {==}), er2_15)
          +hsl23: Op.SlotRegsEx(rs2, rs3, 3) =
            Op.slot_regs_eq.set_reserved(rs2, XE.Regs.set_rip(rs2, rip3_r), 11, H.W64(0, fn_id), {==}, {==},
              Op.slot_regs_eq.set_rip(rs2, rs2, rip3_r, Op.slot_regs_eq.refl(rs2)))
          # Step 4: shl r11, 4
          +hc4_3: Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3, erip3) : Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4)
          +p4 = step.shl_r11_4(e, rs3, xb2, bits, cs2, hc4_3)
          use_shl_r11_4(e, rs3, xb2, bits, p4, JumpEnterOk(e, rs, xb, bits, fn_id, reg_vs, over_vs),
            +fl4 => +bits2 => hs4 =>
              +rip4_r = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(4n))
              +rs4_pre = XE.Regs.set_flags(XE.Regs.set_rip(rs3, rip4_r), fl4)
              +rs4 = XE.Regs.set(rs4_pre, 11, XW.U64.shl6(XE.Regs.get(rs3, 11), XW.U64.from_nat(4n)))
              +erip4: {XE.Regs.rip(rs4) == rip4 : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4_r, rip4,
                  Equal.trans(Word(64n), XE.Regs.rip(rs4), XE.Regs.rip(rs4_pre), rip4_r,
                    St.regs.rip.set(rs4_pre, 11, XW.U64.shl6(XE.Regs.get(rs3, 11), XW.U64.from_nat(4n)), {==}),
                    Equal.trans(Word(64n), XE.Regs.rip(rs4_pre), XE.Regs.rip(XE.Regs.set_rip(rs3, rip4_r)), rip4_r,
                      St.regs.rip.set_flags(XE.Regs.set_rip(rs3, rip4_r), fl4), Mc.regs.rip.set_rip(rs3, rip4_r))),
                  Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs3), rip3, erip3))
              +er4_5 = Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(rs3, 5), rbp,
                Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(rs4_pre, 5), XE.Regs.get(rs3, 5),
                  St.regs.get.set.ne(rs4_pre, 11, 5, XW.U64.shl6(XE.Regs.get(rs3, 11), XW.U64.from_nat(4n)), {==}, {==}, {==}),
                  Equal.trans(Word(64n), XE.Regs.get(rs4_pre, 5), XE.Regs.get(XE.Regs.set_rip(rs3, rip4_r), 5), XE.Regs.get(rs3, 5),
                    St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4_r), 5, fl4), St.regs.get.set_rip(rs3, 5, rip4_r))), er3_5)
              +er4_11: {XE.Regs.get(rs4, 11) == H.W64(0, off) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.get(rs4, 11), XW.U64.shl6(XE.Regs.get(rs3, 11), XW.U64.from_nat(4n)), H.W64(0, off),
                  St.regs.get.set.eq(rs4_pre, 11, XW.U64.shl6(XE.Regs.get(rs3, 11), XW.U64.from_nat(4n)), {==}),
                  Equal.trans(Word(64n), XW.U64.shl6(XE.Regs.get(rs3, 11), XW.U64.from_nat(4n)), XW.U64.shl6(H.W64(0, fn_id), XW.U64.from_nat(4n)), H.W64(0, off),
                    Equal.cong(Word(64n), Word(64n), z => XW.U64.shl6(z, XW.U64.from_nat(4n)), XE.Regs.get(rs3, 11), H.W64(0, fn_id), er3_11),
                    shl4.w64_zero(fn_id, hu_lt)))
              +er4_12 = Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(rs3, 12), XE.Regs.get(rs, 12),
                Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(rs4_pre, 12), XE.Regs.get(rs3, 12),
                  St.regs.get.set.ne(rs4_pre, 11, 12, XW.U64.shl6(XE.Regs.get(rs3, 11), XW.U64.from_nat(4n)), {==}, {==}, {==}),
                  Equal.trans(Word(64n), XE.Regs.get(rs4_pre, 12), XE.Regs.get(XE.Regs.set_rip(rs3, rip4_r), 12), XE.Regs.get(rs3, 12),
                    St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4_r), 12, fl4), St.regs.get.set_rip(rs3, 12, rip4_r))), er3_12)
              +er4_13 = Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(rs3, 13), XE.Regs.get(rs, 13),
                Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(rs4_pre, 13), XE.Regs.get(rs3, 13),
                  St.regs.get.set.ne(rs4_pre, 11, 13, XW.U64.shl6(XE.Regs.get(rs3, 11), XW.U64.from_nat(4n)), {==}, {==}, {==}),
                  Equal.trans(Word(64n), XE.Regs.get(rs4_pre, 13), XE.Regs.get(XE.Regs.set_rip(rs3, rip4_r), 13), XE.Regs.get(rs3, 13),
                    St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4_r), 13, fl4), St.regs.get.set_rip(rs3, 13, rip4_r))), er3_13)
              +er4_14 = Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(rs3, 14), St.FnTab.va(),
                Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(rs4_pre, 14), XE.Regs.get(rs3, 14),
                  St.regs.get.set.ne(rs4_pre, 11, 14, XW.U64.shl6(XE.Regs.get(rs3, 11), XW.U64.from_nat(4n)), {==}, {==}, {==}),
                  Equal.trans(Word(64n), XE.Regs.get(rs4_pre, 14), XE.Regs.get(XE.Regs.set_rip(rs3, rip4_r), 14), XE.Regs.get(rs3, 14),
                    St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4_r), 14, fl4), St.regs.get.set_rip(rs3, 14, rip4_r))), er3_14)
              +er4_15 = Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(rs3, 15), St.Data.va(),
                Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(rs4_pre, 15), XE.Regs.get(rs3, 15),
                  St.regs.get.set.ne(rs4_pre, 11, 15, XW.U64.shl6(XE.Regs.get(rs3, 11), XW.U64.from_nat(4n)), {==}, {==}, {==}),
                  Equal.trans(Word(64n), XE.Regs.get(rs4_pre, 15), XE.Regs.get(XE.Regs.set_rip(rs3, rip4_r), 15), XE.Regs.get(rs3, 15),
                    St.regs.get.set_flags(XE.Regs.set_rip(rs3, rip4_r), 15, fl4), St.regs.get.set_rip(rs3, 15, rip4_r))), er3_15)
              +hsl24: Op.SlotRegsEx(rs2, rs4, 3) =
                Op.slot_regs_eq.set_reserved(rs2, rs4_pre, 11, XW.U64.shl6(XE.Regs.get(rs3, 11), XW.U64.from_nat(4n)), {==}, {==},
                  Op.slot_regs_eq.set_flags(rs2, XE.Regs.set_rip(rs3, rip4_r), fl4, Op.slot_regs_eq.set_rip(rs2, rs3, rip4_r, hsl23)))
              # Step 5: tail_epilogue (mov rsp, rbp; pop rbp; jmp qword [r14+r11])
              +hbp_ge72: {U32.is_ge(St.Hi(rbp), 28672) == True{} : Bool} =
                Op.u32.le.to_ge(St.Hi(rbp), 28672, Op.u32.le.trans(28672, 28681, St.Hi(rbp), {==}, Op.u32.ge.to_le(St.Hi(rbp), 28681, hbp_hi)))
              +hr_rbp: Iv.StackRange(rbp) = (hbp_ge72, hbp_le)
              +hc5_4: Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs4)) =
                (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip4, erip4) : Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc5)
              +p5 = step.tail_epilogue(e, rs4, xb2, bits2, off, rbp, er4_5, er4_14, er4_11, hr_rbp, hnc, hnc8, hle_bss, cs2, hc5_4)
              use_tail_epilogue(e, rs4, xb2, bits2, off, rbp, p5, JumpEnterOk(e, rs, xb, bits, fn_id, reg_vs, over_vs),
                +rs5 => hs5 => erip5_r => er5_4 => er5_5_r => e5_12 => e5_13 => er5_14 => e5_15 => hsl45 =>
                  # Load target VA & saved rbp back to xb
                  +ha_al: St.Aligned8(H.W64(256, U32.add(1048576, off))) =
                    Op.u32.aligned8.add(1048576, off, ({==}, ({==}, {==})), Op.u32.aligned8.shl4(fn_id))
                  +hge_a: {U32.is_le(1048576, U32.add(1048576, off)) == True{} : Bool} =
                    Op.u32.ge.to_le(U32.add(1048576, off), 1048576, XMm.u32.add.ge_l(1048576, off, hnc))
                  +erip5: {XE.Regs.rip(rs5) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.rip(rs5), St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off))), St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))), erip5_r,
                      Equal.trans(Word(64n), St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off))), St.Bytes.load64(xb1, H.W64(256, U32.add(1048576, off))), St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))),
                        over.load64_ge1048576(xb1, xb2, U32.add(1048576, off), ho2, ha_al, hge_a),
                        below.load64_hi256(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), U32.add(1048576, off), ha_al, hb1)))
                  +er5_5: {XE.Regs.get(rs5, 5) == St.Bytes.load64(xb, rbp) : Word(64n)} =
                    Equal.trans(Word(64n), XE.Regs.get(rs5, 5), St.Bytes.load64(xb2, rbp), St.Bytes.load64(xb, rbp), er5_5_r,
                      Equal.trans(Word(64n), St.Bytes.load64(xb2, rbp), St.Bytes.load64(xb1, rbp), St.Bytes.load64(xb, rbp),
                        over.load64_hi_ne(xb1, xb2, rbp, ho2, hbp_al, over.stack_ne256(rbp, hbp_ge72)),
                        Op.below.load64_gt(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rbp, hbp_al, hsp_lt_bp, hb1)))
                  +er5_12 = Equal.trans(Word(64n), XE.Regs.get(rs5, 12), XE.Regs.get(rs4, 12), XE.Regs.get(rs, 12), e5_12, er4_12)
                  +er5_13 = Equal.trans(Word(64n), XE.Regs.get(rs5, 13), XE.Regs.get(rs4, 13), XE.Regs.get(rs, 13), e5_13, er4_13)
                  +er5_15 = Equal.trans(Word(64n), XE.Regs.get(rs5, 15), XE.Regs.get(rs4, 15), St.Data.va(), e5_15, er4_15)
                  +hsl25 = slot_regs_eq.trans(rs2, rs4, rs5, hsl24, hsl45)
                  +hreg5 = reg_args.of_slot_eq(reg_vs, rs2, rs5, 0, hfit_reg, hsl25, hreg2)
                  +ktot = Nat.add(k1, Nat.add(k2, 5n))
                  +hs_all = XSt.steps.trans(k1, Nat.add(k2, 5n), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb2, bits), Mc.StateOf(e, rs5, xb2, bits2), hs1,
                    XSt.steps.trans(k2, 5n, Mc.StateOf(e, rs1, xb2, bits), Mc.StateOf(e, rs2, xb2, bits), Mc.StateOf(e, rs5, xb2, bits2), hs2,
                      XSt.steps.trans(1n, 4n, Mc.StateOf(e, rs2, xb2, bits), Mc.StateOf(e, rs3, xb2, bits), Mc.StateOf(e, rs5, xb2, bits2), hs3,
                        XSt.steps.trans(1n, 3n, Mc.StateOf(e, rs3, xb2, bits), Mc.StateOf(e, rs4, xb2, bits2), Mc.StateOf(e, rs5, xb2, bits2), hs4, hs5))))
                  +hge1 = nat.ge1.add_r(k1, Nat.add(k2, 5n), nat.ge1.add_r(k2, 5n, {==}))
                  +hbound = jump.step_bound(k1, k2, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), hk1_le, hk2_le)
                  (ktot, (rs5, (xb1, (xb2, (bits2, (hge1, (hbound, (hs_all, (erip5, (er5_4, (er5_5, (er5_12, (er5_13, (er5_14, (er5_15, (hreg5, (hb1, (ho2, hov2))))))))))))))))))))))

# 4.4. Emit.goto (indirect tail call: ok, bad_idx trap, bad_arity trap)
# ---------------------------------------------------------------------

def w64.cmp_hi0(a: U32, b: U32) -> {Word.cmp(64n, H.W64(0, a), H.W64(0, b)) == Word.cmp(32n, H.bits(a), H.bits(b)) : Cmp}:
  Equal.trans(Cmp, Word.cmp(64n, H.W64(0, a), H.W64(0, b)),
    W.seq(Word.cmp(32n, H.bits(0), H.bits(0)), Word.cmp(32n, H.bits(a), H.bits(b))),
    Word.cmp(32n, H.bits(a), H.bits(b)),
    W.cmp.cat(32n, 32n, H.bits(a), H.bits(b), H.bits(0), H.bits(0)), {==})

def u64.lt_u.w64_0(a: U32, b: U32) -> {XW.U64.lt_u(H.W64(0, a), H.W64(0, b)) == U32.is_lt(a, b) : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c),
        Word.cmp(64n, H.W64(0, U32{wa}), H.W64(0, U32{wb})), Word.cmp(32n, wa, wb),
        w64.cmp_hi0(U32{wa}, U32{wb}))

def u64.eq.w64_0(a: U32, b: U32) -> {XW.U64.eq(H.W64(0, a), H.W64(0, b)) == U32.is_eq(a, b) : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c),
        Word.cmp(64n, H.W64(0, U32{wa}), H.W64(0, U32{wb})), Word.cmp(32n, wa, wb),
        w64.cmp_hi0(U32{wa}, U32{wb}))

def slot_val.set_r11.go(lt8: Bool, +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +d: U32, +rip: Word(64n), +w: Word(64n), +elt8: {U32.is_lt(d, 8) == lt8 : Bool}) ->
  {Iv.SlotVal(XE.Regs.set(XE.Regs.set_rip(rs, rip), 11, w), xb, rbp, ctx, d) == Iv.SlotVal(rs, xb, rbp, ctx, d) : Word(64n)}:
  match lt8 elt8:
    case True{} ht:
      %Equal.sym(Bool, U32.is_lt(d, 8), True{}, ht) :
        {Bool.pick(Word(64n), _, XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip), 11, w), Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      Ct.get_other.set_rip_set(rs, rip, 11, w, Ob.Slot.reg(d), {==}, slot_reg.lt16(d, ht), Op.u32.ne.sym(Ob.Slot.reg(d), 11, slot_reg.ne11(d, ht)))
    case False{} hf:
      %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hf) :
        {Bool.pick(Word(64n), _, XE.Regs.get(XE.Regs.set(XE.Regs.set_rip(rs, rip), 11, w), Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      {==}

def shift_args.set_r11(vs: List<&2, Sx.Wasm.Value>, +rs: XE.Regs, +xb: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +base: U32, +i: U32, +rip: Word(64n), +w: Word(64n),
  hsa: ShiftArgs(rs, xb, rbp, ctx, base, i, vs)) ->
  ShiftArgs(XE.Regs.set(XE.Regs.set_rip(rs, rip), 11, w), xb, rbp, ctx, base, i, vs):
  match vs hsa:
    case Nil{} _: Unit{}
    case Con{+v, +rest} p:
      (h0, par) = p
      +d = U32.add(base, i)
      +e0 = Equal.trans(Word(64n), Iv.SlotVal(XE.Regs.set(XE.Regs.set_rip(rs, rip), 11, w), xb, rbp, ctx, d), Iv.SlotVal(rs, xb, rbp, ctx, d), St.Val64(v),
        slot_val.set_r11.go(U32.is_lt(d, 8), rs, xb, rbp, ctx, d, rip, w, {==}), h0)
      (e0, shift_args.set_r11(rest, rs, xb, rbp, ctx, base, U32.inc(i), rip, w, par))

def regs.flags.set_flags(rs: XE.Regs, +fl: XW.Flags) -> {XE.Regs.flags(XE.Regs.set_flags(rs, fl)) == fl : XW.Flags}:
  match rs:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def Goto.pre_bs(+t: U32, +ctx: Ob.Ctx, +d: U32) -> Bs():
  +k = U32.sub(t, 2)
  +d1 = U32.sub(d, 1)
  +base = U32.sub(d1, k)
  +b1 = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
  +b2 = Xe.pure.bs(o => Ob.Load.slot(ctx, d1, Ob.R.r11(), o), Xe.pure.load_slot(ctx, d1, Ob.R.r11()))
  +b3 = Xe.pure.bs(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o), Xe.pure.mov32(Ob.R.r11(), Ob.R.r11()))
  +b4 = Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx))
  +b5: Bs() = [Sd.Byte.from_u32(77), Sd.Byte.from_u32(59), Sd.Byte.from_u32(95), Sd.Byte.from_u32(80)]
  K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, b5))))

def Goto.post_bs(+t: U32) -> Bs():
  +b6: Bs() = [Sd.Byte.from_u32(114), Sd.Byte.from_u32(2)]
  +b7: Bs() = [Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)]
  +b8: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)]
  +b9: Bs() = K.app(Word(8n), [Sd.Byte.from_u32(75), Sd.Byte.from_u32(129), Sd.Byte.from_u32(124), Sd.Byte.from_u32(30), Sd.Byte.from_u32(8)], Ob.Four(t, Nil{}))
  +b10: Bs() = [Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)]
  +b11: Bs() = [Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)]
  +b12: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
                Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)]
  K.app(Word(8n), b6, K.app(Word(8n), b7, K.app(Word(8n), b8, K.app(Word(8n), b9, K.app(Word(8n), b10, K.app(Word(8n), b11, b12))))))

def goto.p5(+t: U32) ->
  Xe.Pure(o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
    Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], o)))):
  Xe.pure.then(o => Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], o),
    o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], Ob.Out.u32(t, o)),
    Xe.pure.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8]),
    Xe.pure.then(o => Ob.Out.u32(t, o), o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], o),
      Xe.pure.u32(t), Xe.pure.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30])))

def goto.p4(+t: U32, +ctx: Ob.Ctx, +d: U32) ->
  Xe.Pure(o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
    Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8],
      Ob.Shift.if(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), U32.sub(t, 2), ctx, o))))):
  +k = U32.sub(t, 2)
  +base = U32.sub(U32.sub(d, 1), k)
  Xe.pure.then(o => Ob.Shift.if(base, k, ctx, o),
    o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
      Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], o))),
    Xe.pure.shift_if(base, k, ctx), goto.p5(t))

def goto.p3(+t: U32, +ctx: Ob.Ctx, +d: U32) ->
  Xe.Pure(o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
    Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8],
      Ob.Shift.if(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), U32.sub(t, 2), ctx, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o)))))):
  +k = U32.sub(t, 2)
  +base = U32.sub(U32.sub(d, 1), k)
  Xe.pure.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o),
    o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
      Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8],
        Ob.Shift.if(base, k, ctx, o)))),
    Xe.pure.mov32(Ob.R.r11(), Ob.R.r11()), goto.p4(t, ctx, d))

def goto.p2(+t: U32, +ctx: Ob.Ctx, +d: U32) ->
  Xe.Pure(o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
    Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8],
      Ob.Shift.if(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), U32.sub(t, 2), ctx, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, U32.sub(d, 1), Ob.R.r11(), o))))))):
  +k = U32.sub(t, 2)
  +base = U32.sub(U32.sub(d, 1), k)
  Xe.pure.then(o => Ob.Load.slot(ctx, U32.sub(d, 1), Ob.R.r11(), o),
    o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
      Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8],
        Ob.Shift.if(base, k, ctx, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))))),
    Xe.pure.load_slot(ctx, U32.sub(d, 1), Ob.R.r11()), goto.p3(t, ctx, d))

def goto.bs_eq(+t: U32, +ctx: Ob.Ctx, +d: U32) ->
  {Xe.pure.bs(o => Ob.Emit.goto(t, ctx, d, o), Xe.pure.goto(t, ctx, d)) ==
   K.app(Word(8n), Goto.pre_bs(t, ctx, d), Goto.post_bs(t)) : Bs()}:
  +k = U32.sub(t, 2)
  +d1 = U32.sub(d, 1)
  +base = U32.sub(d1, k)
  +b1 = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
  +b2 = Xe.pure.bs(o => Ob.Load.slot(ctx, d1, Ob.R.r11(), o), Xe.pure.load_slot(ctx, d1, Ob.R.r11()))
  +b3 = Xe.pure.bs(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o), Xe.pure.mov32(Ob.R.r11(), Ob.R.r11()))
  +b4 = Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx))
  +b5: Bs() = [Sd.Byte.from_u32(77), Sd.Byte.from_u32(59), Sd.Byte.from_u32(95), Sd.Byte.from_u32(80)]
  +r5 = Xe.pure.bs(o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], o))), goto.p5(t))
  +r4 = Xe.pure.bs(o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], Ob.Shift.if(base, k, ctx, o)))), goto.p4(t, ctx, d))
  +r3 = Xe.pure.bs(o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], Ob.Shift.if(base, k, ctx, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))))), goto.p3(t, ctx, d))
  +r2 = Xe.pure.bs(o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], Ob.Shift.if(base, k, ctx, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d1, Ob.R.r11(), o)))))), goto.p2(t, ctx, d))
  +e5: {r5 == K.app(Word(8n), b5, Goto.post_bs(t)) : Bs()} = {==}
  +e4: {r4 == K.app(Word(8n), b4, K.app(Word(8n), b5, Goto.post_bs(t))) : Bs()} =
    Equal.trans(Bs(), r4, K.app(Word(8n), b4, r5), K.app(Word(8n), b4, K.app(Word(8n), b5, Goto.post_bs(t))),
      Xe.pure.bs.then(o => Ob.Shift.if(base, k, ctx, o), o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], o))), Xe.pure.shift_if(base, k, ctx), goto.p5(t)),
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b4, z), r5, K.app(Word(8n), b5, Goto.post_bs(t)), e5))
  +e3: {r3 == K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, Goto.post_bs(t)))) : Bs()} =
    Equal.trans(Bs(), r3, K.app(Word(8n), b3, r4), K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, Goto.post_bs(t)))),
      Xe.pure.bs.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o), o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], Ob.Shift.if(base, k, ctx, o)))), Xe.pure.mov32(Ob.R.r11(), Ob.R.r11()), goto.p4(t, ctx, d)),
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b3, z), r4, K.app(Word(8n), b4, K.app(Word(8n), b5, Goto.post_bs(t))), e4))
  +e2: {r2 == K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, Goto.post_bs(t))))) : Bs()} =
    Equal.trans(Bs(), r2, K.app(Word(8n), b2, r3), K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, Goto.post_bs(t))))),
      Xe.pure.bs.then(o => Ob.Load.slot(ctx, d1, Ob.R.r11(), o), o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], Ob.Shift.if(base, k, ctx, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))))), Xe.pure.load_slot(ctx, d1, Ob.R.r11()), goto.p3(t, ctx, d)),
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b2, z), r3, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, Goto.post_bs(t)))), e3))
  +e1 = Equal.trans(Bs(), Xe.pure.bs(o => Ob.Emit.goto(t, ctx, d, o), Xe.pure.goto(t, ctx, d)), K.app(Word(8n), b1, r2),
    K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, Goto.post_bs(t)))))),
    Xe.pure.bs.then(o => Ob.Copy.args.over(k, base, ctx, o), o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], Ob.Shift.if(base, k, ctx, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d1, Ob.R.r11(), o)))))), Xe.pure.copy_args_over(k, base, ctx), goto.p2(t, ctx, d)),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b1, z), r2, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, Goto.post_bs(t))))), e2))
  Equal.trans(Bs(), Xe.pure.bs(o => Ob.Emit.goto(t, ctx, d, o), Xe.pure.goto(t, ctx, d)),
    K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, Goto.post_bs(t)))))),
    K.app(Word(8n), Goto.pre_bs(t, ctx, d), Goto.post_bs(t)), e1, app_split5(b1, b2, b3, b4, b5, Goto.post_bs(t)))

def nat.add_9_4_rearr(+a: Nat, +b: Nat) ->
  {Nat.add(Nat.add(9n, a), Nat.add(2n, Nat.add(1n, Nat.add(b, 1n)))) == Nat.add(13n, Nat.add(b, a)) : Nat}:
  Equal.trans(Nat,
    Nat.add(Nat.add(9n, a), Nat.add(2n, Nat.add(1n, Nat.add(b, 1n)))),
    Nat.add(Nat.add(9n, a), Nat.add(4n, b)),
    Nat.add(13n, Nat.add(b, a)),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(9n, a), z),
      Nat.add(2n, Nat.add(1n, Nat.add(b, 1n))), Nat.add(4n, b),
      Equal.cong(Nat, Nat, z => 1n+(1n+(1n+z)), Nat.add(b, 1n), 1n+b, K.add.comm(b, 1n))),
    Equal.trans(Nat, Nat.add(Nat.add(9n, a), Nat.add(4n, b)), Nat.add(9n, Nat.add(a, Nat.add(4n, b))), Nat.add(13n, Nat.add(b, a)),
      K.add.assoc(9n, a, Nat.add(4n, b)),
      Equal.trans(Nat, Nat.add(9n, Nat.add(a, Nat.add(4n, b))), Nat.add(9n, Nat.add(4n, Nat.add(b, a))), Nat.add(13n, Nat.add(b, a)),
        Equal.cong(Nat, Nat, z => Nat.add(9n, z), Nat.add(a, Nat.add(4n, b)), Nat.add(4n, Nat.add(b, a)),
          Equal.trans(Nat, Nat.add(a, Nat.add(4n, b)), Nat.add(Nat.add(4n, b), a), Nat.add(4n, Nat.add(b, a)),
            K.add.comm(a, Nat.add(4n, b)), K.add.assoc(4n, b, a))),
        Equal.sym(Nat, Nat.add(13n, Nat.add(b, a)), Nat.add(9n, Nat.add(4n, Nat.add(b, a))), K.add.assoc(9n, 4n, Nat.add(b, a))))))

def goto.pre_bound(+k1: Nat, +k2: Nat, +k4: Nat, +r: Nat, +ov: Nat,
  hk1: {Nat.is_le(k1, Nat.add(9n, Nat.mul(6n, ov))) == True{} : Bool},
  hk2: {Nat.is_le(k2, 2n) == True{} : Bool},
  hk4: {Nat.is_le(k4, Nat.mul(2n, r)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(k1, Nat.add(k2, Nat.add(1n, Nat.add(k4, 1n)))), Nat.add(13n, Nat.add(Nat.mul(2n, r), Nat.mul(6n, ov)))) == True{} : Bool}:
  %nat.add_9_4_rearr(Nat.mul(6n, ov), Nat.mul(2n, r)) :
    {Nat.is_le(Nat.add(k1, Nat.add(k2, Nat.add(1n, Nat.add(k4, 1n)))), _) == True{} : Bool}
  nat.le.add_both(k1, Nat.add(9n, Nat.mul(6n, ov)), Nat.add(k2, Nat.add(1n, Nat.add(k4, 1n))), Nat.add(2n, Nat.add(1n, Nat.add(Nat.mul(2n, r), 1n))),
    hk1, nat.le.add_both(k2, 2n, Nat.add(1n, Nat.add(k4, 1n)), Nat.add(1n, Nat.add(Nat.mul(2n, r), 1n)),
      hk2, nat.le.add_both(1n, 1n, Nat.add(k4, 1n), Nat.add(Nat.mul(2n, r), 1n),
        {==}, nat.le.add_both(k4, Nat.mul(2n, r), 1n, 1n, hk4, {==}))))

def nat.add_13_7_rearr(+x: Nat) -> {Nat.add(Nat.add(13n, x), 7n) == Nat.add(20n, x) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(13n, x), 7n), Nat.add(13n, Nat.add(x, 7n)), Nat.add(20n, x),
    K.add.assoc(13n, x, 7n),
    Equal.trans(Nat, Nat.add(13n, Nat.add(x, 7n)), Nat.add(13n, Nat.add(7n, x)), Nat.add(20n, x),
      Equal.cong(Nat, Nat, z => Nat.add(13n, z), Nat.add(x, 7n), Nat.add(7n, x), K.add.comm(x, 7n)),
      Equal.sym(Nat, Nat.add(20n, x), Nat.add(13n, Nat.add(7n, x)), K.add.assoc(13n, 7n, x))))

def GotoPrefixOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +t: U32, +ctx: Ob.Ctx, +d: U32, +idx: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>) -> Data:
  +rsp = XE.Regs.get(rs, 4)
  +rbp = XE.Regs.get(rs, 5)
  +rip5 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Goto.pre_bs(t, ctx, d))))
  +nfv = St.Bytes.load64(xb, H.W64(256, 80))
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.Regs, rs5 =>
  Sigma<&2, &2, XM.Bytes, xb1 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2({Nat.is_le(steps, Nat.add(13n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs5, xb2, bits)),
    K.P2({XE.Regs.rip(rs5) == rip5 : Word(64n)},
    K.P2({XE.Regs.get(rs5, 4) == rsp : Word(64n)},
    K.P2({XE.Regs.get(rs5, 5) == rbp : Word(64n)},
    K.P2({XE.Regs.get(rs5, 11) == H.W64(0, idx) : Word(64n)},
    K.P2({XE.Regs.get(rs5, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs5, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs5, 14) == St.FnTab.va() : Word(64n)},
    K.P2({XE.Regs.get(rs5, 15) == St.Data.va() : Word(64n)},
    K.P2({XE.Regs.flags(rs5) == XW.Flags.sub(64n, H.W64(0, idx), nfv, Word.sub(64n, H.W64(0, idx), nfv)) : XW.Flags},
    K.P2(RegArgs(rs5, 0, reg_vs),
    K.P2(Op.BelowEq(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n))),
    K.P2(OverEq(xb1, xb2),
         OverArgs(xb2, 128, over_vs)))))))))))))))>>>>

def use_goto_prefix(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +t: U32, +ctx: Ob.Ctx, +d: U32, +idx: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  p: GotoPrefixOk(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs), A: Type,
  f: @+steps: Nat -> @+rs5: XE.Regs -> @+xb1: XM.Bytes -> @+xb2: XM.Bytes ->
    {Nat.is_le(steps, Nat.add(13n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool} ->
    XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs5, xb2, bits)) ->
    {XE.Regs.rip(rs5) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Goto.pre_bs(t, ctx, d)))) : Word(64n)} ->
    {XE.Regs.get(rs5, 4) == XE.Regs.get(rs, 4) : Word(64n)} ->
    {XE.Regs.get(rs5, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
    {XE.Regs.get(rs5, 11) == H.W64(0, idx) : Word(64n)} ->
    {XE.Regs.get(rs5, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs5, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs5, 14) == St.FnTab.va() : Word(64n)} ->
    {XE.Regs.get(rs5, 15) == St.Data.va() : Word(64n)} ->
    {XE.Regs.flags(rs5) == XW.Flags.sub(64n, H.W64(0, idx), St.Bytes.load64(xb, H.W64(256, 80)), Word.sub(64n, H.W64(0, idx), St.Bytes.load64(xb, H.W64(256, 80)))) : XW.Flags} ->
    RegArgs(rs5, 0, reg_vs) ->
    Op.BelowEq(xb, xb1, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))) ->
    OverEq(xb1, xb2) ->
    OverArgs(xb2, 128, over_vs) -> A) -> A:
  (+steps, (+rs5, (+xb1, (+xb2, (hle, (hs, (erip, (e4, (e5, (e11, (e12, (e13, (e14, (e15, (efl, (hreg, (hb, (ho, hov)))))))))))))))))) = p
  f(steps, rs5, xb1, xb2, hle, hs, erip, e4, e5, e11, e12, e13, e14, e15, efl, hreg, hb, ho, hov)

def step.goto_prefix(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +t: U32, +ctx: Ob.Ctx, +d: U32, +lim: U32, +idx: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  +hlt2g: {U32.is_lt(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 2147483648) == True{} : Bool},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28673) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +eidx: {Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, U32.sub(d, 1)) == H.W64(0, idx) : Word(64n)},
  hfit_idx: Bool.pick(Data, U32.is_lt(U32.sub(d, 1), 8), Unit, {U32.is_lt(Ob.Spill.slot(ctx, U32.sub(d, 1)), lim) == True{} : Bool}),
  +evlen: Bool.pick(Data, U32.is_lt(8, U32.sub(t, 2)), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(U32.sub(t, 2), 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hfit_ov: Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp_args: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs),
  +elen_reg: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(U32.sub(t, 2), 8)) : Nat},
  +hfit_reg: Op.LocalsFit(0, reg_vs, 8),
  hfit_sh: ShiftSpillFit(ctx, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs, lim),
  hsa0: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Goto.pre_bs(t, ctx, d),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  GotoPrefixOk(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs):
  +k = U32.sub(t, 2)
  +d1 = U32.sub(d, 1)
  +base = U32.sub(d1, k)
  +rip0 = XE.Regs.rip(rs)
  +rsp = XE.Regs.get(rs, 4)
  +rbp = XE.Regs.get(rs, 5)
  +b1 = Xe.pure.bs(o => Ob.Copy.args.over(k, base, ctx, o), Xe.pure.copy_args_over(k, base, ctx))
  +b2 = Xe.pure.bs(o => Ob.Load.slot(ctx, d1, Ob.R.r11(), o), Xe.pure.load_slot(ctx, d1, Ob.R.r11()))
  +b3 = Xe.pure.bs(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o), Xe.pure.mov32(Ob.R.r11(), Ob.R.r11()))
  +b4 = Xe.pure.bs(o => Ob.Shift.if(base, k, ctx, o), Xe.pure.shift_if(base, k, ctx))
  +b5: Bs() = [Sd.Byte.from_u32(77), Sd.Byte.from_u32(59), Sd.Byte.from_u32(95), Sd.Byte.from_u32(80)]
  +t4 = K.app(Word(8n), b4, b5)
  +t3 = K.app(Word(8n), b3, t4)
  +t2 = K.app(Word(8n), b2, t3)
  +hc1 = Mc.code_span.l(b1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +hct2 = Mc.code_span.r(b1, t2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc)
  +rip1 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), b1)))
  +hc2 = Mc.code_span.l(b2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hct2)
  +hct3 = Mc.code_span.r(b2, t3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1, hct2)
  +rip2 = Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), b2)))
  +hc3 = Mc.code_span.l(b3, t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hct3)
  +hct4 = Mc.code_span.r(b3, t4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip2, hct3)
  +rip3 = Word.add(64n, rip2, XW.U64.from_nat(3n))
  +hc4 = Mc.code_span.l(b4, b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hct4)
  +hc5 = Mc.code_span.r(b4, b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip3, hct4)
  +rip4 = Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), b4)))
  +rip5 = Word.add(64n, rip4, XW.U64.from_nat(4n))
  +rip_tot = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Goto.pre_bs(t, ctx, d))))
  +erip_tot: {rip5 == rip_tot : Word(64n)} =
    Equal.trans(Word(64n), rip5, Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), t4))), rip_tot,
      rip_assoc_app(rip3, b4, b5),
      Equal.trans(Word(64n), Word.add(64n, rip3, XW.U64.from_nat(List.length(&2, Word(8n), t4))), Word.add(64n, rip2, XW.U64.from_nat(List.length(&2, Word(8n), t3))), rip_tot,
        rip_assoc_app(rip2, b3, t4),
        Equal.trans(Word(64n), Word.add(64n, rip2, XW.U64.from_nat(List.length(&2, Word(8n), t3))), Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), t2))), rip_tot,
          rip_assoc_app(rip1, b2, t3), rip_assoc_app(rip0, b1, t2))))
  # Step 1: Copy.args.over
  +p1 = step.copy_args_over(e, rs, xb, bits, k, base, ctx, lim, over_vs, er15,
    hsp_al, hsp_hi, hsp_le, hbp_al, hbp_hi, hbp_le, hbss, hsp_below, evlen, hfit_ov, hov_fit, hsp_args, cs, hc1)
  use_copy_args_over(e, rs, xb, bits, k, base, ctx, over_vs, p1, GotoPrefixOk(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs),
    +k1 => +rs1 => +xb1 => +xb2 => hk1_le => hs1 => +erip1 => +hb1 => +ho2 => hov2 => +e1_4 => +e1_5 => +e1_12 => +e1_13 => +e1_14 => +e1_15 => +hsl1 =>
      +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb1)
      +cs2 = over.code_same(xb1, xb2, Mc.Env.m0(e), ho2, cs1)
      +er1_14 = Equal.trans(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.FnTab.va(), e1_14, er14)
      +er1_15 = Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), e1_15, er15)
      # Preserve SlotVal(d1) across Copy.args.over
      +eidx1: {Iv.SlotVal(rs1, xb2, XE.Regs.get(rs1, 5), ctx, d1) == H.W64(0, idx) : Word(64n)} =
        Equal.trans(Word(64n), Iv.SlotVal(rs1, xb2, XE.Regs.get(rs1, 5), ctx, d1), Iv.SlotVal(rs1, xb2, rbp, ctx, d1), H.W64(0, idx),
          Equal.cong(Word(64n), Word(64n), z => Iv.SlotVal(rs1, xb2, z, ctx, d1), XE.Regs.get(rs1, 5), rbp, e1_5),
          Equal.trans(Word(64n), Iv.SlotVal(rs1, xb2, rbp, ctx, d1), Iv.SlotVal(rs1, xb1, rbp, ctx, d1), H.W64(0, idx),
            slot_val.over.go(U32.is_lt(d1, 8), rs1, xb1, xb2, rbp, ctx, d1, {==}, hbp_al, hbp_hi, hbp_le, ho2),
            Equal.trans(Word(64n), Iv.SlotVal(rs1, xb1, rbp, ctx, d1), Iv.SlotVal(rs1, xb, rbp, ctx, d1), H.W64(0, idx),
              slot_val.below.go(U32.is_lt(d1, 8), rs1, xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rbp, ctx, d1, lim, {==}, hbp_al, hbp_hi, hsp_below, hfit_idx, hb1),
              Equal.trans(Word(64n), Iv.SlotVal(rs1, xb, rbp, ctx, d1), Iv.SlotVal(rs, xb, rbp, ctx, d1), H.W64(0, idx),
                slot_val.of_slot_eq.go(U32.is_lt(d1, 8), rs, rs1, xb, rbp, ctx, d1, {==}, hsl1), eidx))))
      # Preserve ShiftArgs across Copy.args.over
      +hsa1a = shift_args.of_slot_eq(reg_vs, rs, rs1, xb, rbp, ctx, base, 0, hsl1, hsa0)
      +hsa1b = shift_args.below(reg_vs, rs1, xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rbp, ctx, base, 0, lim, hbp_al, hbp_hi, hsp_below, hfit_sh, hb1, hsa1a)
      +hsa1c = shift_args.over(reg_vs, rs1, xb1, xb2, rbp, ctx, base, 0, hbp_al, hbp_hi, hbp_le, ho2, hsa1b)
      +hbp_hi1: {U32.is_ge(St.Hi(XE.Regs.get(rs1, 5)), 28681) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, e1_5) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hbp_hi)
      +hbp_le1: {XW.U64.le_u(XE.Regs.get(rs1, 5), XEl.Stack.rsp()) == True{} : Bool} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 5), rbp, e1_5) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hbp_le)
      # Step 2: Load.slot(ctx, d1, r11)
      +hc2_1: Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(b2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2)
      +p2 = Op.step.load_slot(e, rs1, xb2, bits, ctx, d1, 11, {==}, {==}, {==}, hbp_hi1, hbp_le1, cs2, hc2_1)
      use_load_slot(e, rs1, xb2, bits, ctx, d1, 11, p2, GotoPrefixOk(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs),
        +k2 => hk2_le => hs2 =>
          +rip2_r = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(List.length(&2, Word(8n), b2)))
          +v_idx = Iv.SlotVal(rs1, xb2, XE.Regs.get(rs1, 5), ctx, d1)
          +rs2 = XE.Regs.set(XE.Regs.set_rip(rs1, rip2_r), 11, v_idx)
          +erip2: {XE.Regs.rip(rs2) == rip2 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2_r, rip2, Ct.rip.set_rip_set(rs1, rip2_r, 11, v_idx, {==}),
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b2))), XE.Regs.rip(rs1), rip1, erip1))
          +er2_4 = Equal.trans(Word(64n), XE.Regs.get(rs2, 4), XE.Regs.get(rs1, 4), rsp, Ct.get_other.set_rip_set(rs1, rip2_r, 11, v_idx, 4, {==}, {==}, {==}), e1_4)
          +er2_5 = Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), rbp, Ct.get_other.set_rip_set(rs1, rip2_r, 11, v_idx, 5, {==}, {==}, {==}), e1_5)
          +er2_11: {XE.Regs.get(rs2, 11) == H.W64(0, idx) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs2, 11), v_idx, H.W64(0, idx), St.regs.get.set.eq(XE.Regs.set_rip(rs1, rip2_r), 11, v_idx, {==}), eidx1)
          +er2_12 = Equal.trans(Word(64n), XE.Regs.get(rs2, 12), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), Ct.get_other.set_rip_set(rs1, rip2_r, 11, v_idx, 12, {==}, {==}, {==}), e1_12)
          +er2_13 = Equal.trans(Word(64n), XE.Regs.get(rs2, 13), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), Ct.get_other.set_rip_set(rs1, rip2_r, 11, v_idx, 13, {==}, {==}, {==}), e1_13)
          +er2_14 = Equal.trans(Word(64n), XE.Regs.get(rs2, 14), XE.Regs.get(rs1, 14), St.FnTab.va(), Ct.get_other.set_rip_set(rs1, rip2_r, 11, v_idx, 14, {==}, {==}, {==}), er1_14)
          +er2_15 = Equal.trans(Word(64n), XE.Regs.get(rs2, 15), XE.Regs.get(rs1, 15), St.Data.va(), Ct.get_other.set_rip_set(rs1, rip2_r, 11, v_idx, 15, {==}, {==}, {==}), er1_15)
          +hsa2 = shift_args.set_r11(reg_vs, rs1, xb2, rbp, ctx, base, 0, rip2_r, v_idx, hsa1c)
          # Step 3: mov32 r11, r11
          +hc3_2: Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip2, erip2) : Mc.CodeSpan(b3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3)
          +hs3 = Mc.step.mov32(e, rs2, xb2, bits, 11, 11, {==}, {==}, cs2, hc3_2)
          +rip3_r = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(3n))
          +v_z = XW.U64.zext32(XE.Regs.get(rs2, 11))
          +rs3 = XE.Regs.set(XE.Regs.set_rip(rs2, rip3_r), 11, v_z)
          +erip3: {XE.Regs.rip(rs3) == rip3 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3_r, rip3, Ct.rip.set_rip_set(rs2, rip3_r, 11, v_z, {==}),
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs2), rip2, erip2))
          +er3_4 = Equal.trans(Word(64n), XE.Regs.get(rs3, 4), XE.Regs.get(rs2, 4), rsp, Ct.get_other.set_rip_set(rs2, rip3_r, 11, v_z, 4, {==}, {==}, {==}), er2_4)
          +er3_5 = Equal.trans(Word(64n), XE.Regs.get(rs3, 5), XE.Regs.get(rs2, 5), rbp, Ct.get_other.set_rip_set(rs2, rip3_r, 11, v_z, 5, {==}, {==}, {==}), er2_5)
          +er3_11: {XE.Regs.get(rs3, 11) == H.W64(0, idx) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 11), v_z, H.W64(0, idx),
              St.regs.get.set.eq(XE.Regs.set_rip(rs2, rip3_r), 11, v_z, {==}),
              Equal.trans(Word(64n), v_z, XW.U64.zext32(H.W64(0, idx)), H.W64(0, idx),
                Equal.cong(Word(64n), Word(64n), z => XW.U64.zext32(z), XE.Regs.get(rs2, 11), H.W64(0, idx), er2_11),
                In.zext32.w64_0(idx)))
          +er3_12 = Equal.trans(Word(64n), XE.Regs.get(rs3, 12), XE.Regs.get(rs2, 12), XE.Regs.get(rs, 12), Ct.get_other.set_rip_set(rs2, rip3_r, 11, v_z, 12, {==}, {==}, {==}), er2_12)
          +er3_13 = Equal.trans(Word(64n), XE.Regs.get(rs3, 13), XE.Regs.get(rs2, 13), XE.Regs.get(rs, 13), Ct.get_other.set_rip_set(rs2, rip3_r, 11, v_z, 13, {==}, {==}, {==}), er2_13)
          +er3_14 = Equal.trans(Word(64n), XE.Regs.get(rs3, 14), XE.Regs.get(rs2, 14), St.FnTab.va(), Ct.get_other.set_rip_set(rs2, rip3_r, 11, v_z, 14, {==}, {==}, {==}), er2_14)
          +er3_15 = Equal.trans(Word(64n), XE.Regs.get(rs3, 15), XE.Regs.get(rs2, 15), St.Data.va(), Ct.get_other.set_rip_set(rs2, rip3_r, 11, v_z, 15, {==}, {==}, {==}), er2_15)
          +hsa3a = shift_args.set_r11(reg_vs, rs2, xb2, rbp, ctx, base, 0, rip3_r, v_z, hsa2)
          +hsa3: ShiftArgs(rs3, xb2, XE.Regs.get(rs3, 5), ctx, base, 0, reg_vs) =
            (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, er3_5) : ShiftArgs(rs3, xb2, _, ctx, base, 0, reg_vs); hsa3a)
          +hbp_hi3: {U32.is_ge(St.Hi(XE.Regs.get(rs3, 5)), 28681) == True{} : Bool} =
            (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, er3_5) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hbp_hi)
          +hbp_le3: {XW.U64.le_u(XE.Regs.get(rs3, 5), XEl.Stack.rsp()) == True{} : Bool} =
            (%Equal.sym(Word(64n), XE.Regs.get(rs3, 5), rbp, er3_5) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hbp_le)
          # Step 4: Shift.if
          +hc4_3: Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3, erip3) : Mc.CodeSpan(b4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4)
          +p4 = step.shift_if(e, rs3, xb2, bits, base, k, ctx, reg_vs, hlt2g, hbp_hi3, hbp_le3, elen_reg, hfit_reg, hsa3, cs2, hc4_3)
          use_shift_if(e, rs3, xb2, bits, base, k, ctx, reg_vs, p4, GotoPrefixOk(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs),
            +k4 => +rs4 => hk4_le => hs4 => +erip4_r => hreg4 => +e4_4 => +e4_5 => +e4_11 => +e4_12 => +e4_13 => +e4_14 => +e4_15 =>
              +erip4: {XE.Regs.rip(rs4) == rip4 : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(List.length(&2, Word(8n), b4))), rip4, erip4_r,
                  Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), b4))), XE.Regs.rip(rs3), rip3, erip3))
              +er4_4 = Equal.trans(Word(64n), XE.Regs.get(rs4, 4), XE.Regs.get(rs3, 4), rsp, e4_4, er3_4)
              +er4_5 = Equal.trans(Word(64n), XE.Regs.get(rs4, 5), XE.Regs.get(rs3, 5), rbp, e4_5, er3_5)
              +er4_11 = Equal.trans(Word(64n), XE.Regs.get(rs4, 11), XE.Regs.get(rs3, 11), H.W64(0, idx), e4_11, er3_11)
              +er4_12 = Equal.trans(Word(64n), XE.Regs.get(rs4, 12), XE.Regs.get(rs3, 12), XE.Regs.get(rs, 12), e4_12, er3_12)
              +er4_13 = Equal.trans(Word(64n), XE.Regs.get(rs4, 13), XE.Regs.get(rs3, 13), XE.Regs.get(rs, 13), e4_13, er3_13)
              +er4_14 = Equal.trans(Word(64n), XE.Regs.get(rs4, 14), XE.Regs.get(rs3, 14), St.FnTab.va(), e4_14, er3_14)
              +er4_15 = Equal.trans(Word(64n), XE.Regs.get(rs4, 15), XE.Regs.get(rs3, 15), St.Data.va(), e4_15, er3_15)
              # Step 5: cmp r11, [r15+80]
              +hc5_4: Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs4)) =
                (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip4, erip4) : Mc.CodeSpan(b5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc5)
              +hs5 = step.cmp_r11_nf(e, rs4, xb2, bits, er4_15, Op.u32.le.to_ge(Mc.Env.bss(e), 1048576, hbss), cs2, hc5_4)
              +rip5_r = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(4n))
              +nfv2 = St.Bytes.load64(xb2, H.W64(256, 80))
              +nfv0 = St.Bytes.load64(xb, H.W64(256, 80))
              +enfv: {nfv2 == nfv0 : Word(64n)} =
                Equal.trans(Word(64n), nfv2, St.Bytes.load64(xb1, H.W64(256, 80)), nfv0,
                  over.load64_lt128(xb1, xb2, 80, ho2, ({==}, ({==}, {==})), {==}),
                  below.load64_hi256(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), 80, ({==}, ({==}, {==})), hb1))
              +fl5 = XW.Flags.sub(64n, XE.Regs.get(rs4, 11), nfv2, Word.sub(64n, XE.Regs.get(rs4, 11), nfv2))
              +rs5 = XE.Regs.set_flags(XE.Regs.set_rip(rs4, rip5_r), fl5)
              +erip5: {XE.Regs.rip(rs5) == rip_tot : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5, rip_tot,
                  Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5_r, rip5,
                    Equal.trans(Word(64n), XE.Regs.rip(rs5), XE.Regs.rip(XE.Regs.set_rip(rs4, rip5_r)), rip5_r,
                      St.regs.rip.set_flags(XE.Regs.set_rip(rs4, rip5_r), fl5), Mc.regs.rip.set_rip(rs4, rip5_r)),
                    Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs4), rip4, erip4)),
                  erip_tot)
              +er5_4 = Equal.trans(Word(64n), XE.Regs.get(rs5, 4), XE.Regs.get(rs4, 4), rsp,
                Equal.trans(Word(64n), XE.Regs.get(rs5, 4), XE.Regs.get(XE.Regs.set_rip(rs4, rip5_r), 4), XE.Regs.get(rs4, 4),
                  St.regs.get.set_flags(XE.Regs.set_rip(rs4, rip5_r), 4, fl5), St.regs.get.set_rip(rs4, 4, rip5_r)), er4_4)
              +er5_5 = Equal.trans(Word(64n), XE.Regs.get(rs5, 5), XE.Regs.get(rs4, 5), rbp,
                Equal.trans(Word(64n), XE.Regs.get(rs5, 5), XE.Regs.get(XE.Regs.set_rip(rs4, rip5_r), 5), XE.Regs.get(rs4, 5),
                  St.regs.get.set_flags(XE.Regs.set_rip(rs4, rip5_r), 5, fl5), St.regs.get.set_rip(rs4, 5, rip5_r)), er4_5)
              +er5_11 = Equal.trans(Word(64n), XE.Regs.get(rs5, 11), XE.Regs.get(rs4, 11), H.W64(0, idx),
                Equal.trans(Word(64n), XE.Regs.get(rs5, 11), XE.Regs.get(XE.Regs.set_rip(rs4, rip5_r), 11), XE.Regs.get(rs4, 11),
                  St.regs.get.set_flags(XE.Regs.set_rip(rs4, rip5_r), 11, fl5), St.regs.get.set_rip(rs4, 11, rip5_r)), er4_11)
              +er5_12 = Equal.trans(Word(64n), XE.Regs.get(rs5, 12), XE.Regs.get(rs4, 12), XE.Regs.get(rs, 12),
                Equal.trans(Word(64n), XE.Regs.get(rs5, 12), XE.Regs.get(XE.Regs.set_rip(rs4, rip5_r), 12), XE.Regs.get(rs4, 12),
                  St.regs.get.set_flags(XE.Regs.set_rip(rs4, rip5_r), 12, fl5), St.regs.get.set_rip(rs4, 12, rip5_r)), er4_12)
              +er5_13 = Equal.trans(Word(64n), XE.Regs.get(rs5, 13), XE.Regs.get(rs4, 13), XE.Regs.get(rs, 13),
                Equal.trans(Word(64n), XE.Regs.get(rs5, 13), XE.Regs.get(XE.Regs.set_rip(rs4, rip5_r), 13), XE.Regs.get(rs4, 13),
                  St.regs.get.set_flags(XE.Regs.set_rip(rs4, rip5_r), 13, fl5), St.regs.get.set_rip(rs4, 13, rip5_r)), er4_13)
              +er5_14 = Equal.trans(Word(64n), XE.Regs.get(rs5, 14), XE.Regs.get(rs4, 14), St.FnTab.va(),
                Equal.trans(Word(64n), XE.Regs.get(rs5, 14), XE.Regs.get(XE.Regs.set_rip(rs4, rip5_r), 14), XE.Regs.get(rs4, 14),
                  St.regs.get.set_flags(XE.Regs.set_rip(rs4, rip5_r), 14, fl5), St.regs.get.set_rip(rs4, 14, rip5_r)), er4_14)
              +er5_15 = Equal.trans(Word(64n), XE.Regs.get(rs5, 15), XE.Regs.get(rs4, 15), St.Data.va(),
                Equal.trans(Word(64n), XE.Regs.get(rs5, 15), XE.Regs.get(XE.Regs.set_rip(rs4, rip5_r), 15), XE.Regs.get(rs4, 15),
                  St.regs.get.set_flags(XE.Regs.set_rip(rs4, rip5_r), 15, fl5), St.regs.get.set_rip(rs4, 15, rip5_r)), er4_15)
              +efl5: {XE.Regs.flags(rs5) == XW.Flags.sub(64n, H.W64(0, idx), nfv0, Word.sub(64n, H.W64(0, idx), nfv0)) : XW.Flags} =
                Equal.trans(XW.Flags, XE.Regs.flags(rs5), fl5, XW.Flags.sub(64n, H.W64(0, idx), nfv0, Word.sub(64n, H.W64(0, idx), nfv0)),
                  regs.flags.set_flags(XE.Regs.set_rip(rs4, rip5_r), fl5),
                  (%Equal.sym(Word(64n), XE.Regs.get(rs4, 11), H.W64(0, idx), er4_11) :
                    {XW.Flags.sub(64n, _, nfv2, Word.sub(64n, _, nfv2)) == XW.Flags.sub(64n, H.W64(0, idx), nfv0, Word.sub(64n, H.W64(0, idx), nfv0)) : XW.Flags};
                   %Equal.sym(Word(64n), nfv2, nfv0, enfv) :
                    {XW.Flags.sub(64n, H.W64(0, idx), _, Word.sub(64n, H.W64(0, idx), _)) == XW.Flags.sub(64n, H.W64(0, idx), nfv0, Word.sub(64n, H.W64(0, idx), nfv0)) : XW.Flags}; {==}))
              +hsl45: Op.SlotRegsEx(rs4, rs5, 3) =
                Op.slot_regs_eq.set_flags(rs4, XE.Regs.set_rip(rs4, rip5_r), fl5,
                  Op.slot_regs_eq.set_rip(rs4, rs4, rip5_r, Op.slot_regs_eq.refl(rs4)))
              +hreg5 = reg_args.of_slot_eq(reg_vs, rs4, rs5, 0, hfit_reg, hsl45, hreg4)
              +ktot = Nat.add(k1, Nat.add(k2, Nat.add(1n, Nat.add(k4, 1n))))
              +hs_all = XSt.steps.trans(k1, Nat.add(k2, Nat.add(1n, Nat.add(k4, 1n))), Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs1, xb2, bits), Mc.StateOf(e, rs5, xb2, bits), hs1,
                XSt.steps.trans(k2, Nat.add(1n, Nat.add(k4, 1n)), Mc.StateOf(e, rs1, xb2, bits), Mc.StateOf(e, rs2, xb2, bits), Mc.StateOf(e, rs5, xb2, bits), hs2,
                  XSt.steps.trans(1n, Nat.add(k4, 1n), Mc.StateOf(e, rs2, xb2, bits), Mc.StateOf(e, rs3, xb2, bits), Mc.StateOf(e, rs5, xb2, bits), hs3,
                    XSt.steps.trans(k4, 1n, Mc.StateOf(e, rs3, xb2, bits), Mc.StateOf(e, rs4, xb2, bits), Mc.StateOf(e, rs5, xb2, bits), hs4, hs5))))
              +hbound = goto.pre_bound(k1, k2, k4, List.length(&2, Sx.Wasm.Value, reg_vs), List.length(&2, Sx.Wasm.Value, over_vs), hk1_le, hk2_le, hk4_le)
              (ktot, (rs5, (xb1, (xb2, (hbound, (hs_all, (erip5, (er5_4, (er5_5, (er5_11, (er5_12, (er5_13, (er5_14, (er5_15, (efl5, (hreg5, (hb1, (ho2, hov2)))))))))))))))))))))

def GotoTrapOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +bound: Nat) -> Data:
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.State, s_pre =>
    K.P2({Nat.is_le(steps, bound) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), s_pre),
         {XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step}))>>

def GotoEnterOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +idx: U32, +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>) -> Data:
  +rsp = XE.Regs.get(rs, 4)
  +rbp = XE.Regs.get(rs, 5)
  +off = U32.shln(idx, 4n)
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.Regs, rs_end =>
  Sigma<&2, &2, XM.Bytes, xb1 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2({Nat.is_ge(steps, 1n) == True{} : Bool},
    K.P2({Nat.is_le(steps, Nat.add(20n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs_end, xb2, bits2)),
    K.P2({XE.Regs.rip(rs_end) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 4) == Word.add(64n, rbp, XW.U64.from_nat(8n)) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 5) == St.Bytes.load64(xb, rbp) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 14) == St.FnTab.va() : Word(64n)},
    K.P2({XE.Regs.get(rs_end, 15) == St.Data.va() : Word(64n)},
    K.P2(RegArgs(rs_end, 0, reg_vs),
    K.P2(Op.BelowEq(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n))),
    K.P2(OverEq(xb1, xb2),
         OverArgs(xb2, 128, over_vs))))))))))))))>>>>>

# Trap 1: idx >= nf (jb +2 falls through to ud2)
def step.goto_enter.bad_idx(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +t: U32, +ctx: Ob.Ctx, +d: U32, +lim: U32, +idx: U32, +nf: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  +hlt2g: {U32.is_lt(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 2147483648) == True{} : Bool},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28673) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +eidx: {Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, U32.sub(d, 1)) == H.W64(0, idx) : Word(64n)},
  hfit_idx: Bool.pick(Data, U32.is_lt(U32.sub(d, 1), 8), Unit, {U32.is_lt(Ob.Spill.slot(ctx, U32.sub(d, 1)), lim) == True{} : Bool}),
  +enf: {St.Bytes.load64(xb, H.W64(256, 80)) == H.W64(0, nf) : Word(64n)},
  +hbad: {U32.is_lt(idx, nf) == False{} : Bool},
  +evlen: Bool.pick(Data, U32.is_lt(8, U32.sub(t, 2)), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(U32.sub(t, 2), 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hfit_ov: Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp_args: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs),
  +elen_reg: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(U32.sub(t, 2), 8)) : Nat},
  hfit_reg: Op.LocalsFit(0, reg_vs, 8),
  hfit_sh: ShiftSpillFit(ctx, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs, lim),
  hsa0: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.goto(t, ctx, d, o), Xe.pure.goto(t, ctx, d)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  GotoTrapOk(e, rs, xb, bits, Nat.add(20n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))):
  +bnd = Nat.add(20n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))
  +rip0 = XE.Regs.rip(rs)
  +rsp = XE.Regs.get(rs, 4)
  +hc_eq: Mc.CodeSpan(K.app(Word(8n), Goto.pre_bs(t, ctx, d), Goto.post_bs(t)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0) =
    (%goto.bs_eq(t, ctx, d) : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0); hc)
  +hc_pre = Mc.code_span.l(Goto.pre_bs(t, ctx, d), Goto.post_bs(t), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_eq)
  +hc_post = Mc.code_span.r(Goto.pre_bs(t, ctx, d), Goto.post_bs(t), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_eq)
  +rip5 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Goto.pre_bs(t, ctx, d))))
  +b6: Bs() = [Sd.Byte.from_u32(114), Sd.Byte.from_u32(2)]
  +b7: Bs() = [Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)]
  +b8: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)]
  +b9: Bs() = K.app(Word(8n), [Sd.Byte.from_u32(75), Sd.Byte.from_u32(129), Sd.Byte.from_u32(124), Sd.Byte.from_u32(30), Sd.Byte.from_u32(8)], Ob.Four(t, Nil{}))
  +b10: Bs() = [Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)]
  +b11: Bs() = [Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)]
  +b12: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
                Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)]
  +t8 = K.app(Word(8n), b8, K.app(Word(8n), b9, K.app(Word(8n), b10, K.app(Word(8n), b11, b12))))
  +t7 = K.app(Word(8n), b7, t8)
  +hc6 = Mc.code_span.l(b6, t7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5, hc_post)
  +hct7 = Mc.code_span.r(b6, t7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5, hc_post)
  +hc7 = Mc.code_span.l(b7, t8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(2n)), hct7)
  +p_pre = step.goto_prefix(e, rs, xb, bits, t, ctx, d, lim, idx, reg_vs, over_vs, hlt2g, er14, er15,
    hsp_al, hsp_hi, hsp_le, hbp_al, hbp_hi, hbp_le, hbss, hsp_below, eidx, hfit_idx, evlen, hfit_ov, hov_fit, hsp_args, elen_reg, hfit_reg, hfit_sh, hsa0, cs, hc_pre)
  use_goto_prefix(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs, p_pre, GotoTrapOk(e, rs, xb, bits, bnd),
    +k_pre => +rs5 => +xb1 => +xb2 => hk_le => hs_pre => +erip5 => _ => _ => _ => _ => _ => _ => _ => +efl5 => _ => +hb1 => +ho2 => _ =>
      +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb1)
      +cs2 = over.code_same(xb1, xb2, Mc.Env.m0(e), ho2, cs1)
      +hc6_5: Mc.CodeSpan(b6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs5)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs5), rip5, erip5) : Mc.CodeSpan(b6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc6)
      +eb_false: {XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs5)) == False{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs5)),
          XW.Cond.holds(XW.Cond.b{}, XW.Flags.sub(64n, H.W64(0, idx), H.W64(0, nf), Word.sub(64n, H.W64(0, idx), H.W64(0, nf)))),
          False{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.b{}, z), XE.Regs.flags(rs5),
            XW.Flags.sub(64n, H.W64(0, idx), H.W64(0, nf), Word.sub(64n, H.W64(0, idx), H.W64(0, nf))),
            Equal.trans(XW.Flags, XE.Regs.flags(rs5),
              XW.Flags.sub(64n, H.W64(0, idx), St.Bytes.load64(xb, H.W64(256, 80)), Word.sub(64n, H.W64(0, idx), St.Bytes.load64(xb, H.W64(256, 80)))),
              XW.Flags.sub(64n, H.W64(0, idx), H.W64(0, nf), Word.sub(64n, H.W64(0, idx), H.W64(0, nf))), efl5,
              Equal.cong(Word(64n), XW.Flags, z => XW.Flags.sub(64n, H.W64(0, idx), z, Word.sub(64n, H.W64(0, idx), z)),
                St.Bytes.load64(xb, H.W64(256, 80)), H.W64(0, nf), enf))),
          Equal.trans(Bool, XW.Cond.holds(XW.Cond.b{}, XW.Flags.sub(64n, H.W64(0, idx), H.W64(0, nf), Word.sub(64n, H.W64(0, idx), H.W64(0, nf)))),
            XW.U64.lt_u(H.W64(0, idx), H.W64(0, nf)), False{},
            cond.b.sub(H.W64(0, idx), H.W64(0, nf)),
            Equal.trans(Bool, XW.U64.lt_u(H.W64(0, idx), H.W64(0, nf)), U32.is_lt(idx, nf), False{}, u64.lt_u.w64_0(idx, nf), hbad)))
      +hs6 = step.jb_rel8_2.if(False{}, e, rs5, xb2, bits, eb_false, cs2, hc6_5)
      +rip6_r = Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(2n))
      +rs6 = XE.Regs.set_rip(rs5, rip6_r)
      +erip6: {XE.Regs.rip(rs6) == Word.add(64n, rip5, XW.U64.from_nat(2n)) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs6), rip6_r, Word.add(64n, rip5, XW.U64.from_nat(2n)),
          Mc.regs.rip.set_rip(rs5, rip6_r),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs5), rip5, erip5))
      +hc7_6: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.ud2(o), Xe.pure.ud2()), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs6)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs6), Word.add(64n, rip5, XW.U64.from_nat(2n)), erip6) :
          Mc.CodeSpan(b7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc7)
      +htrap = Mc.step.ud2(e, rs6, xb2, bits, cs2, hc7_6)
      +h_sum = Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))
      +hbnd: {Nat.is_le(Nat.add(k_pre, 1n), bnd) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(k_pre, 1n), Nat.add(1n, k_pre), K.add.comm(k_pre, 1n)) : {Nat.is_le(_, bnd) == True{} : Bool};
         %K.add.assoc(1n, 19n, h_sum) : {Nat.is_le(Nat.add(1n, k_pre), _) == True{} : Bool};
         nat.le.add_both(1n, 1n, k_pre, Nat.add(19n, h_sum), {==},
           K.le.trans(k_pre, Nat.add(13n, h_sum), Nat.add(19n, h_sum), hk_le, nat.le.add_both(13n, 19n, h_sum, h_sum, {==}, K.le.refl(h_sum)))))
      (Nat.add(k_pre, 1n), (Mc.StateOf(e, rs6, xb2, bits), (hbnd,
        (XSt.steps.trans(k_pre, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs5, xb2, bits), Mc.StateOf(e, rs6, xb2, bits), hs_pre, hs6), htrap)))))

# Shared post-bounds helper: jb +2 (taken) -> shl r11, 4 -> cmp [r14+r11+8], t
def GotoArityOk(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +t: U32, +ctx: Ob.Ctx, +d: U32, +idx: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>) -> Data:
  +rsp = XE.Regs.get(rs, 4)
  +rbp = XE.Regs.get(rs, 5)
  +off = U32.shln(idx, 4n)
  +rip5 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Goto.pre_bs(t, ctx, d))))
  +rip9 = Word.add(64n, rip5, XW.U64.from_nat(17n))
  +arv = St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, off), 8)))
  +t64 = XW.U64.sext32(H.bits(t))
  Sigma<&2, &2, Nat, steps =>
  Sigma<&2, &2, XE.Regs, rs9 =>
  Sigma<&2, &2, XM.Bytes, xb1 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
  Sigma<&2, &2, List<&2, Bool>, bits2 =>
    K.P2({Nat.is_le(steps, Nat.add(16n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool},
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs9, xb2, bits2)),
    K.P2({XE.Regs.rip(rs9) == rip9 : Word(64n)},
    K.P2({XE.Regs.get(rs9, 5) == rbp : Word(64n)},
    K.P2({XE.Regs.get(rs9, 11) == H.W64(0, off) : Word(64n)},
    K.P2({XE.Regs.get(rs9, 12) == XE.Regs.get(rs, 12) : Word(64n)},
    K.P2({XE.Regs.get(rs9, 13) == XE.Regs.get(rs, 13) : Word(64n)},
    K.P2({XE.Regs.get(rs9, 14) == St.FnTab.va() : Word(64n)},
    K.P2({XE.Regs.get(rs9, 15) == St.Data.va() : Word(64n)},
    K.P2({XE.Regs.flags(rs9) == XW.Flags.sub(64n, arv, t64, Word.sub(64n, arv, t64)) : XW.Flags},
    K.P2(RegArgs(rs9, 0, reg_vs),
    K.P2(Op.BelowEq(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n))),
    K.P2(OverEq(xb1, xb2),
         OverArgs(xb2, 128, over_vs))))))))))))))>>>>>

def use_goto_arity(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +t: U32, +ctx: Ob.Ctx, +d: U32, +idx: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  p: GotoArityOk(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs), A: Type,
  f: @+steps: Nat -> @+rs9: XE.Regs -> @+xb1: XM.Bytes -> @+xb2: XM.Bytes -> @+bits2: List<&2, Bool> ->
    {Nat.is_le(steps, Nat.add(16n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool} ->
    XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs9, xb2, bits2)) ->
    {XE.Regs.rip(rs9) == Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Goto.pre_bs(t, ctx, d)))), XW.U64.from_nat(17n)) : Word(64n)} ->
    {XE.Regs.get(rs9, 5) == XE.Regs.get(rs, 5) : Word(64n)} ->
    {XE.Regs.get(rs9, 11) == H.W64(0, U32.shln(idx, 4n)) : Word(64n)} ->
    {XE.Regs.get(rs9, 12) == XE.Regs.get(rs, 12) : Word(64n)} ->
    {XE.Regs.get(rs9, 13) == XE.Regs.get(rs, 13) : Word(64n)} ->
    {XE.Regs.get(rs9, 14) == St.FnTab.va() : Word(64n)} ->
    {XE.Regs.get(rs9, 15) == St.Data.va() : Word(64n)} ->
    {XE.Regs.flags(rs9) == XW.Flags.sub(64n, St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8))), XW.U64.sext32(H.bits(t)), Word.sub(64n, St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8))), XW.U64.sext32(H.bits(t)))) : XW.Flags} ->
    RegArgs(rs9, 0, reg_vs) ->
    Op.BelowEq(xb, xb1, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))) ->
    OverEq(xb1, xb2) ->
    OverArgs(xb2, 128, over_vs) -> A) -> A:
  (+steps, (+rs9, (+xb1, (+xb2, (+bits2, (hle, (hs, (erip, (e5, (e11, (e12, (e13, (e14, (e15, (efl, (hreg, (hb, (ho, hov)))))))))))))))))) = p
  f(steps, rs9, xb1, xb2, bits2, hle, hs, erip, e5, e11, e12, e13, e14, e15, efl, hreg, hb, ho, hov)

def nat.add_13_3_rearr(+x: Nat) -> {Nat.add(Nat.add(13n, x), 3n) == Nat.add(16n, x) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(13n, x), 3n), Nat.add(13n, Nat.add(x, 3n)), Nat.add(16n, x),
    K.add.assoc(13n, x, 3n),
    Equal.trans(Nat, Nat.add(13n, Nat.add(x, 3n)), Nat.add(13n, Nat.add(3n, x)), Nat.add(16n, x),
      Equal.cong(Nat, Nat, z => Nat.add(13n, z), Nat.add(x, 3n), Nat.add(3n, x), K.add.comm(x, 3n)),
      Equal.sym(Nat, Nat.add(16n, x), Nat.add(13n, Nat.add(3n, x)), K.add.assoc(13n, 3n, x))))

def nat.add_16_4_rearr(+x: Nat) -> {Nat.add(Nat.add(16n, x), 4n) == Nat.add(20n, x) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(16n, x), 4n), Nat.add(16n, Nat.add(x, 4n)), Nat.add(20n, x),
    K.add.assoc(16n, x, 4n),
    Equal.trans(Nat, Nat.add(16n, Nat.add(x, 4n)), Nat.add(16n, Nat.add(4n, x)), Nat.add(20n, x),
      Equal.cong(Nat, Nat, z => Nat.add(16n, z), Nat.add(x, 4n), Nat.add(4n, x), K.add.comm(x, 4n)),
      Equal.sym(Nat, Nat.add(20n, x), Nat.add(16n, Nat.add(4n, x)), K.add.assoc(16n, 4n, x))))

def step.goto_arity_check(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +t: U32, +ctx: Ob.Ctx, +d: U32, +lim: U32, +idx: U32, +nf: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  +hlt2g: {U32.is_lt(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 2147483648) == True{} : Bool},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28673) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +eidx: {Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, U32.sub(d, 1)) == H.W64(0, idx) : Word(64n)},
  hfit_idx: Bool.pick(Data, U32.is_lt(U32.sub(d, 1), 8), Unit, {U32.is_lt(Ob.Spill.slot(ctx, U32.sub(d, 1)), lim) == True{} : Bool}),
  +enf: {St.Bytes.load64(xb, H.W64(256, 80)) == H.W64(0, nf) : Word(64n)},
  +hlt_nf: {U32.is_lt(idx, nf) == True{} : Bool},
  +hidx_lt: {U32.is_lt(idx, 268435456) == True{} : Bool},
  +hnc: {H.carry(1048576, U32.shln(idx, 4n)) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, U32.shln(idx, 4n)), 8) == False{} : Bool},
  +hnc16: {H.carry(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8) == False{} : Bool},
  +hle_bss16: {U32.is_le(U32.add(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8), Mc.Env.bss(e)) == True{} : Bool},
  +evlen: Bool.pick(Data, U32.is_lt(8, U32.sub(t, 2)), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(U32.sub(t, 2), 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hfit_ov: Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp_args: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs),
  +elen_reg: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(U32.sub(t, 2), 8)) : Nat},
  +hfit_reg: Op.LocalsFit(0, reg_vs, 8),
  hfit_sh: ShiftSpillFit(ctx, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs, lim),
  hsa0: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc_pre: Mc.CodeSpan(Goto.pre_bs(t, ctx, d), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +hc_post: Mc.CodeSpan(Goto.post_bs(t), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Goto.pre_bs(t, ctx, d)))))) ->
  GotoArityOk(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs):
  +rip0 = XE.Regs.rip(rs)
  +rsp = XE.Regs.get(rs, 4)
  +rbp = XE.Regs.get(rs, 5)
  +off = U32.shln(idx, 4n)
  +rip5 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Goto.pre_bs(t, ctx, d))))
  +b6: Bs() = [Sd.Byte.from_u32(114), Sd.Byte.from_u32(2)]
  +b7: Bs() = [Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)]
  +b8: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)]
  +b9: Bs() = K.app(Word(8n), [Sd.Byte.from_u32(75), Sd.Byte.from_u32(129), Sd.Byte.from_u32(124), Sd.Byte.from_u32(30), Sd.Byte.from_u32(8)], Ob.Four(t, Nil{}))
  +b10: Bs() = [Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)]
  +b11: Bs() = [Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)]
  +b12: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
                Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)]
  +t10 = K.app(Word(8n), b10, K.app(Word(8n), b11, b12))
  +t9 = K.app(Word(8n), b9, t10)
  +t8 = K.app(Word(8n), b8, t9)
  +t7 = K.app(Word(8n), b7, t8)
  +hc6 = Mc.code_span.l(b6, t7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5, hc_post)
  +hct7 = Mc.code_span.r(b6, t7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5, hc_post)
  +hct8_a = Mc.code_span.r(b7, t8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(2n)), hct7)
  +rip6 = Word.add(64n, rip5, XW.U64.from_nat(4n))
  +hct8: Mc.CodeSpan(t8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip6) =
    (%Mc.add.rip.assoc(rip5, 2n, 2n) : Mc.CodeSpan(t8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hct8_a)
  +hc8 = Mc.code_span.l(b8, t9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip6, hct8)
  +hct9_a = Mc.code_span.r(b8, t9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip6, hct8)
  +rip8 = Word.add(64n, rip5, XW.U64.from_nat(8n))
  +hct9: Mc.CodeSpan(t9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip8) =
    (%Mc.add.rip.assoc(rip5, 4n, 4n) : Mc.CodeSpan(t9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hct9_a)
  +hc9 = Mc.code_span.l(b9, t10, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip8, hct9)
  +rip9 = Word.add(64n, rip5, XW.U64.from_nat(17n))
  +p_pre = step.goto_prefix(e, rs, xb, bits, t, ctx, d, lim, idx, reg_vs, over_vs, hlt2g, er14, er15,
    hsp_al, hsp_hi, hsp_le, hbp_al, hbp_hi, hbp_le, hbss, hsp_below, eidx, hfit_idx, evlen, hfit_ov, hov_fit, hsp_args, elen_reg, hfit_reg, hfit_sh, hsa0, cs, hc_pre)
  use_goto_prefix(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs, p_pre, GotoArityOk(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs),
    +k_pre => +rs5 => +xb1 => +xb2 => hk_pre => hs_pre => +erip5 => _ => +e5_5 => +e5_11 => +e5_12 => +e5_13 => +e5_14 => +e5_15 => +efl5 => hreg5 => +hb1 => +ho2 => hov2 =>
      +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb1)
      +cs2 = over.code_same(xb1, xb2, Mc.Env.m0(e), ho2, cs1)
      # Step 6: jb +2 (taken -> rip5 + 4)
      +hc6_5: Mc.CodeSpan(b6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs5)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs5), rip5, erip5) : Mc.CodeSpan(b6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc6)
      +eb_true: {XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs5)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.b{}, XE.Regs.flags(rs5)),
          XW.Cond.holds(XW.Cond.b{}, XW.Flags.sub(64n, H.W64(0, idx), H.W64(0, nf), Word.sub(64n, H.W64(0, idx), H.W64(0, nf)))),
          True{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.b{}, z), XE.Regs.flags(rs5),
            XW.Flags.sub(64n, H.W64(0, idx), H.W64(0, nf), Word.sub(64n, H.W64(0, idx), H.W64(0, nf))),
            Equal.trans(XW.Flags, XE.Regs.flags(rs5),
              XW.Flags.sub(64n, H.W64(0, idx), St.Bytes.load64(xb, H.W64(256, 80)), Word.sub(64n, H.W64(0, idx), St.Bytes.load64(xb, H.W64(256, 80)))),
              XW.Flags.sub(64n, H.W64(0, idx), H.W64(0, nf), Word.sub(64n, H.W64(0, idx), H.W64(0, nf))), efl5,
              Equal.cong(Word(64n), XW.Flags, z => XW.Flags.sub(64n, H.W64(0, idx), z, Word.sub(64n, H.W64(0, idx), z)),
                St.Bytes.load64(xb, H.W64(256, 80)), H.W64(0, nf), enf))),
          Equal.trans(Bool, XW.Cond.holds(XW.Cond.b{}, XW.Flags.sub(64n, H.W64(0, idx), H.W64(0, nf), Word.sub(64n, H.W64(0, idx), H.W64(0, nf)))),
            XW.U64.lt_u(H.W64(0, idx), H.W64(0, nf)), True{},
            cond.b.sub(H.W64(0, idx), H.W64(0, nf)),
            Equal.trans(Bool, XW.U64.lt_u(H.W64(0, idx), H.W64(0, nf)), U32.is_lt(idx, nf), True{}, u64.lt_u.w64_0(idx, nf), hlt_nf)))
      +hs6 = step.jb_rel8_2.if(True{}, e, rs5, xb2, bits, eb_true, cs2, hc6_5)
      +rip6_r = Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(4n))
      +rs6 = XE.Regs.set_rip(rs5, rip6_r)
      +erip6: {XE.Regs.rip(rs6) == rip6 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs6), rip6_r, rip6, Mc.regs.rip.set_rip(rs5, rip6_r),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs5), rip5, erip5))
      +er6_5 = Equal.trans(Word(64n), XE.Regs.get(rs6, 5), XE.Regs.get(rs5, 5), rbp, St.regs.get.set_rip(rs5, 5, rip6_r), e5_5)
      +er6_11 = Equal.trans(Word(64n), XE.Regs.get(rs6, 11), XE.Regs.get(rs5, 11), H.W64(0, idx), St.regs.get.set_rip(rs5, 11, rip6_r), e5_11)
      +er6_12 = Equal.trans(Word(64n), XE.Regs.get(rs6, 12), XE.Regs.get(rs5, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs5, 12, rip6_r), e5_12)
      +er6_13 = Equal.trans(Word(64n), XE.Regs.get(rs6, 13), XE.Regs.get(rs5, 13), XE.Regs.get(rs, 13), St.regs.get.set_rip(rs5, 13, rip6_r), e5_13)
      +er6_14 = Equal.trans(Word(64n), XE.Regs.get(rs6, 14), XE.Regs.get(rs5, 14), St.FnTab.va(), St.regs.get.set_rip(rs5, 14, rip6_r), e5_14)
      +er6_15 = Equal.trans(Word(64n), XE.Regs.get(rs6, 15), XE.Regs.get(rs5, 15), St.Data.va(), St.regs.get.set_rip(rs5, 15, rip6_r), e5_15)
      +hsl56: Op.SlotRegsEx(rs5, rs6, 3) = Op.slot_regs_eq.set_rip(rs5, rs5, rip6_r, Op.slot_regs_eq.refl(rs5))
      # Step 7: shl r11, 4
      +hc8_6: Mc.CodeSpan(b8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs6)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs6), rip6, erip6) : Mc.CodeSpan(b8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc8)
      +p8 = step.shl_r11_4(e, rs6, xb2, bits, cs2, hc8_6)
      use_shl_r11_4(e, rs6, xb2, bits, p8, GotoArityOk(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs),
        +fl8 => +bits2 => hs8 =>
          +rip8_r = Word.add(64n, XE.Regs.rip(rs6), XW.U64.from_nat(4n))
          +rs8_pre = XE.Regs.set_flags(XE.Regs.set_rip(rs6, rip8_r), fl8)
          +rs8 = XE.Regs.set(rs8_pre, 11, XW.U64.shl6(XE.Regs.get(rs6, 11), XW.U64.from_nat(4n)))
          +erip8: {XE.Regs.rip(rs8) == rip8 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs8), Word.add(64n, rip6, XW.U64.from_nat(4n)), rip8,
              Equal.trans(Word(64n), XE.Regs.rip(rs8), rip8_r, Word.add(64n, rip6, XW.U64.from_nat(4n)),
                Equal.trans(Word(64n), XE.Regs.rip(rs8), XE.Regs.rip(rs8_pre), rip8_r,
                  St.regs.rip.set(rs8_pre, 11, XW.U64.shl6(XE.Regs.get(rs6, 11), XW.U64.from_nat(4n)), {==}),
                  Equal.trans(Word(64n), XE.Regs.rip(rs8_pre), XE.Regs.rip(XE.Regs.set_rip(rs6, rip8_r)), rip8_r,
                    St.regs.rip.set_flags(XE.Regs.set_rip(rs6, rip8_r), fl8), Mc.regs.rip.set_rip(rs6, rip8_r))),
                Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs6), rip6, erip6)),
              Mc.add.rip.assoc(rip5, 4n, 4n))
          +er8_5 = Equal.trans(Word(64n), XE.Regs.get(rs8, 5), XE.Regs.get(rs6, 5), rbp,
            Equal.trans(Word(64n), XE.Regs.get(rs8, 5), XE.Regs.get(rs8_pre, 5), XE.Regs.get(rs6, 5),
              St.regs.get.set.ne(rs8_pre, 11, 5, XW.U64.shl6(XE.Regs.get(rs6, 11), XW.U64.from_nat(4n)), {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs8_pre, 5), XE.Regs.get(XE.Regs.set_rip(rs6, rip8_r), 5), XE.Regs.get(rs6, 5),
                St.regs.get.set_flags(XE.Regs.set_rip(rs6, rip8_r), 5, fl8), St.regs.get.set_rip(rs6, 5, rip8_r))), er6_5)
          +er8_11: {XE.Regs.get(rs8, 11) == H.W64(0, off) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs8, 11), XW.U64.shl6(XE.Regs.get(rs6, 11), XW.U64.from_nat(4n)), H.W64(0, off),
              St.regs.get.set.eq(rs8_pre, 11, XW.U64.shl6(XE.Regs.get(rs6, 11), XW.U64.from_nat(4n)), {==}),
              Equal.trans(Word(64n), XW.U64.shl6(XE.Regs.get(rs6, 11), XW.U64.from_nat(4n)), XW.U64.shl6(H.W64(0, idx), XW.U64.from_nat(4n)), H.W64(0, off),
                Equal.cong(Word(64n), Word(64n), z => XW.U64.shl6(z, XW.U64.from_nat(4n)), XE.Regs.get(rs6, 11), H.W64(0, idx), er6_11),
                shl4.w64_zero(idx, hidx_lt)))
          +er8_12 = Equal.trans(Word(64n), XE.Regs.get(rs8, 12), XE.Regs.get(rs6, 12), XE.Regs.get(rs, 12),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 12), XE.Regs.get(rs8_pre, 12), XE.Regs.get(rs6, 12),
              St.regs.get.set.ne(rs8_pre, 11, 12, XW.U64.shl6(XE.Regs.get(rs6, 11), XW.U64.from_nat(4n)), {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs8_pre, 12), XE.Regs.get(XE.Regs.set_rip(rs6, rip8_r), 12), XE.Regs.get(rs6, 12),
                St.regs.get.set_flags(XE.Regs.set_rip(rs6, rip8_r), 12, fl8), St.regs.get.set_rip(rs6, 12, rip8_r))), er6_12)
          +er8_13 = Equal.trans(Word(64n), XE.Regs.get(rs8, 13), XE.Regs.get(rs6, 13), XE.Regs.get(rs, 13),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 13), XE.Regs.get(rs8_pre, 13), XE.Regs.get(rs6, 13),
              St.regs.get.set.ne(rs8_pre, 11, 13, XW.U64.shl6(XE.Regs.get(rs6, 11), XW.U64.from_nat(4n)), {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs8_pre, 13), XE.Regs.get(XE.Regs.set_rip(rs6, rip8_r), 13), XE.Regs.get(rs6, 13),
                St.regs.get.set_flags(XE.Regs.set_rip(rs6, rip8_r), 13, fl8), St.regs.get.set_rip(rs6, 13, rip8_r))), er6_13)
          +er8_14 = Equal.trans(Word(64n), XE.Regs.get(rs8, 14), XE.Regs.get(rs6, 14), St.FnTab.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 14), XE.Regs.get(rs8_pre, 14), XE.Regs.get(rs6, 14),
              St.regs.get.set.ne(rs8_pre, 11, 14, XW.U64.shl6(XE.Regs.get(rs6, 11), XW.U64.from_nat(4n)), {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs8_pre, 14), XE.Regs.get(XE.Regs.set_rip(rs6, rip8_r), 14), XE.Regs.get(rs6, 14),
                St.regs.get.set_flags(XE.Regs.set_rip(rs6, rip8_r), 14, fl8), St.regs.get.set_rip(rs6, 14, rip8_r))), er6_14)
          +er8_15 = Equal.trans(Word(64n), XE.Regs.get(rs8, 15), XE.Regs.get(rs6, 15), St.Data.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs8, 15), XE.Regs.get(rs8_pre, 15), XE.Regs.get(rs6, 15),
              St.regs.get.set.ne(rs8_pre, 11, 15, XW.U64.shl6(XE.Regs.get(rs6, 11), XW.U64.from_nat(4n)), {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs8_pre, 15), XE.Regs.get(XE.Regs.set_rip(rs6, rip8_r), 15), XE.Regs.get(rs6, 15),
                St.regs.get.set_flags(XE.Regs.set_rip(rs6, rip8_r), 15, fl8), St.regs.get.set_rip(rs6, 15, rip8_r))), er6_15)
          +hsl58: Op.SlotRegsEx(rs5, rs8, 3) =
            Op.slot_regs_eq.set_reserved(rs5, rs8_pre, 11, XW.U64.shl6(XE.Regs.get(rs6, 11), XW.U64.from_nat(4n)), {==}, {==},
              Op.slot_regs_eq.set_flags(rs5, XE.Regs.set_rip(rs6, rip8_r), fl8, Op.slot_regs_eq.set_rip(rs5, rs6, rip8_r, hsl56)))
          # Step 8: cmp qword [r14+r11+8], sext32(t)
          +hc9_8: Mc.CodeSpan(b9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs8)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs8), rip8, erip8) : Mc.CodeSpan(b9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc9)
          +hs9 = step.cmp_fn_arity(e, rs8, xb2, bits2, off, t, er8_14, er8_11, hnc, hnc8, hnc16, hle_bss16, cs2, hc9_8)
          +rip9_r = Word.add(64n, XE.Regs.rip(rs8), XW.U64.from_nat(9n))
          +a8 = U32.add(U32.add(1048576, off), 8)
          +arv2 = St.Bytes.load64(xb2, H.W64(256, a8))
          +arv0 = St.Bytes.load64(xb, H.W64(256, a8))
          +ha8_al: St.Aligned8(H.W64(256, a8)) =
            Op.u32.aligned8.add(U32.add(1048576, off), 8,
              Op.u32.aligned8.add(1048576, off, ({==}, ({==}, {==})), Op.u32.aligned8.shl4(idx)), ({==}, ({==}, {==})))
          +hge_a8: {U32.is_le(1048576, a8) == True{} : Bool} =
            Op.u32.le.trans(1048576, U32.add(1048576, off), a8,
              Op.u32.ge.to_le(U32.add(1048576, off), 1048576, XMm.u32.add.ge_l(1048576, off, hnc)),
              Op.u32.ge.to_le(a8, U32.add(1048576, off), XMm.u32.add.ge_l(U32.add(1048576, off), 8, hnc8)))
          +earv: {arv2 == arv0 : Word(64n)} =
            Equal.trans(Word(64n), arv2, St.Bytes.load64(xb1, H.W64(256, a8)), arv0,
              over.load64_ge1048576(xb1, xb2, a8, ho2, ha8_al, hge_a8),
              below.load64_hi256(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), a8, ha8_al, hb1))
          +t64 = XW.U64.sext32(H.bits(t))
          +fl9 = XW.Flags.sub(64n, arv2, t64, Word.sub(64n, arv2, t64))
          +rs9 = XE.Regs.set_flags(XE.Regs.set_rip(rs8, rip9_r), fl9)
          +erip9: {XE.Regs.rip(rs9) == rip9 : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs9), Word.add(64n, rip8, XW.U64.from_nat(9n)), rip9,
              Equal.trans(Word(64n), XE.Regs.rip(rs9), rip9_r, Word.add(64n, rip8, XW.U64.from_nat(9n)),
                Equal.trans(Word(64n), XE.Regs.rip(rs9), XE.Regs.rip(XE.Regs.set_rip(rs8, rip9_r)), rip9_r,
                  St.regs.rip.set_flags(XE.Regs.set_rip(rs8, rip9_r), fl9), Mc.regs.rip.set_rip(rs8, rip9_r)),
                Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(9n)), XE.Regs.rip(rs8), rip8, erip8)),
              Mc.add.rip.assoc(rip5, 8n, 9n))
          +er9_5 = Equal.trans(Word(64n), XE.Regs.get(rs9, 5), XE.Regs.get(rs8, 5), rbp,
            Equal.trans(Word(64n), XE.Regs.get(rs9, 5), XE.Regs.get(XE.Regs.set_rip(rs8, rip9_r), 5), XE.Regs.get(rs8, 5),
              St.regs.get.set_flags(XE.Regs.set_rip(rs8, rip9_r), 5, fl9), St.regs.get.set_rip(rs8, 5, rip9_r)), er8_5)
          +er9_11 = Equal.trans(Word(64n), XE.Regs.get(rs9, 11), XE.Regs.get(rs8, 11), H.W64(0, off),
            Equal.trans(Word(64n), XE.Regs.get(rs9, 11), XE.Regs.get(XE.Regs.set_rip(rs8, rip9_r), 11), XE.Regs.get(rs8, 11),
              St.regs.get.set_flags(XE.Regs.set_rip(rs8, rip9_r), 11, fl9), St.regs.get.set_rip(rs8, 11, rip9_r)), er8_11)
          +er9_12 = Equal.trans(Word(64n), XE.Regs.get(rs9, 12), XE.Regs.get(rs8, 12), XE.Regs.get(rs, 12),
            Equal.trans(Word(64n), XE.Regs.get(rs9, 12), XE.Regs.get(XE.Regs.set_rip(rs8, rip9_r), 12), XE.Regs.get(rs8, 12),
              St.regs.get.set_flags(XE.Regs.set_rip(rs8, rip9_r), 12, fl9), St.regs.get.set_rip(rs8, 12, rip9_r)), er8_12)
          +er9_13 = Equal.trans(Word(64n), XE.Regs.get(rs9, 13), XE.Regs.get(rs8, 13), XE.Regs.get(rs, 13),
            Equal.trans(Word(64n), XE.Regs.get(rs9, 13), XE.Regs.get(XE.Regs.set_rip(rs8, rip9_r), 13), XE.Regs.get(rs8, 13),
              St.regs.get.set_flags(XE.Regs.set_rip(rs8, rip9_r), 13, fl9), St.regs.get.set_rip(rs8, 13, rip9_r)), er8_13)
          +er9_14 = Equal.trans(Word(64n), XE.Regs.get(rs9, 14), XE.Regs.get(rs8, 14), St.FnTab.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs9, 14), XE.Regs.get(XE.Regs.set_rip(rs8, rip9_r), 14), XE.Regs.get(rs8, 14),
              St.regs.get.set_flags(XE.Regs.set_rip(rs8, rip9_r), 14, fl9), St.regs.get.set_rip(rs8, 14, rip9_r)), er8_14)
          +er9_15 = Equal.trans(Word(64n), XE.Regs.get(rs9, 15), XE.Regs.get(rs8, 15), St.Data.va(),
            Equal.trans(Word(64n), XE.Regs.get(rs9, 15), XE.Regs.get(XE.Regs.set_rip(rs8, rip9_r), 15), XE.Regs.get(rs8, 15),
              St.regs.get.set_flags(XE.Regs.set_rip(rs8, rip9_r), 15, fl9), St.regs.get.set_rip(rs8, 15, rip9_r)), er8_15)
          +efl9: {XE.Regs.flags(rs9) == XW.Flags.sub(64n, arv0, t64, Word.sub(64n, arv0, t64)) : XW.Flags} =
            Equal.trans(XW.Flags, XE.Regs.flags(rs9), fl9, XW.Flags.sub(64n, arv0, t64, Word.sub(64n, arv0, t64)),
              regs.flags.set_flags(XE.Regs.set_rip(rs8, rip9_r), fl9),
              Equal.cong(Word(64n), XW.Flags, z => XW.Flags.sub(64n, z, t64, Word.sub(64n, z, t64)), arv2, arv0, earv))
          +hsl59: Op.SlotRegsEx(rs5, rs9, 3) =
            Op.slot_regs_eq.set_flags(rs5, XE.Regs.set_rip(rs8, rip9_r), fl9, Op.slot_regs_eq.set_rip(rs5, rs8, rip9_r, hsl58))
          +hreg9 = reg_args.of_slot_eq(reg_vs, rs5, rs9, 0, hfit_reg, hsl59, hreg5)
          +hs_all = XSt.steps.trans(k_pre, 3n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs5, xb2, bits), Mc.StateOf(e, rs9, xb2, bits2), hs_pre,
            XSt.steps.trans(1n, 2n, Mc.StateOf(e, rs5, xb2, bits), Mc.StateOf(e, rs6, xb2, bits), Mc.StateOf(e, rs9, xb2, bits2), hs6,
              XSt.steps.trans(1n, 1n, Mc.StateOf(e, rs6, xb2, bits), Mc.StateOf(e, rs8, xb2, bits2), Mc.StateOf(e, rs9, xb2, bits2), hs8, hs9)))
          +hbound: {Nat.is_le(Nat.add(k_pre, 3n), Nat.add(16n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool} =
            (%nat.add_13_3_rearr(Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))) :
              {Nat.is_le(Nat.add(k_pre, 3n), _) == True{} : Bool};
             nat.le.add_both(k_pre, Nat.add(13n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))), 3n, 3n, hk_pre, {==}))
          (Nat.add(k_pre, 3n), (rs9, (xb1, (xb2, (bits2, (hbound, (hs_all, (erip9, (er9_5, (er9_11, (er9_12, (er9_13, (er9_14, (er9_15, (efl9, (hreg9, (hb1, (ho2, hov2))))))))))))))))))))

# Helper to slice Goto.post_bs(t) to b10, b11, b12
def goto.post_tail(+e: Mc.Env, +t: U32, +rip5: Word(64n),
  hc_post: Mc.CodeSpan(Goto.post_bs(t), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5)) ->
  K.P2(Mc.CodeSpan([Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(17n))),
  K.P2(Mc.CodeSpan([Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(19n))),
       Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
                    Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)],
         Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(21n))))):
  +b6: Bs() = [Sd.Byte.from_u32(114), Sd.Byte.from_u32(2)]
  +b7: Bs() = [Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)]
  +b8: Bs() = [Sd.Byte.from_u32(73), Sd.Byte.from_u32(193), Sd.Byte.from_u32(227), Sd.Byte.from_u32(4)]
  +b9: Bs() = K.app(Word(8n), [Sd.Byte.from_u32(75), Sd.Byte.from_u32(129), Sd.Byte.from_u32(124), Sd.Byte.from_u32(30), Sd.Byte.from_u32(8)], Ob.Four(t, Nil{}))
  +b10: Bs() = [Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)]
  +b11: Bs() = [Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)]
  +b12: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
                Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)]
  +t11 = K.app(Word(8n), b11, b12)
  +t10 = K.app(Word(8n), b10, t11)
  +t9 = K.app(Word(8n), b9, t10)
  +t8 = K.app(Word(8n), b8, t9)
  +t7 = K.app(Word(8n), b7, t8)
  +hct7 = Mc.code_span.r(b6, t7, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip5, hc_post)
  +hct8_a = Mc.code_span.r(b7, t8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(2n)), hct7)
  +hct8: Mc.CodeSpan(t8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(4n))) =
    (%Mc.add.rip.assoc(rip5, 2n, 2n) : Mc.CodeSpan(t8, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hct8_a)
  +hct9_a = Mc.code_span.r(b8, t9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(4n)), hct8)
  +hct9: Mc.CodeSpan(t9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(8n))) =
    (%Mc.add.rip.assoc(rip5, 4n, 4n) : Mc.CodeSpan(t9, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hct9_a)
  +hct10_a = Mc.code_span.r(b9, t10, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(8n)), hct9)
  +hct10: Mc.CodeSpan(t10, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(17n))) =
    (%Mc.add.rip.assoc(rip5, 8n, 9n) : Mc.CodeSpan(t10, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hct10_a)
  +hc10 = Mc.code_span.l(b10, t11, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(17n)), hct10)
  +hct11_a = Mc.code_span.r(b10, t11, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(17n)), hct10)
  +hct11: Mc.CodeSpan(t11, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(19n))) =
    (%Mc.add.rip.assoc(rip5, 17n, 2n) : Mc.CodeSpan(t11, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hct11_a)
  +hc11 = Mc.code_span.l(b11, b12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(19n)), hct11)
  +hc12_a = Mc.code_span.r(b11, b12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(19n)), hct11)
  +hc12: Mc.CodeSpan(b12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(21n))) =
    (%Mc.add.rip.assoc(rip5, 19n, 2n) : Mc.CodeSpan(b12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc12_a)
  (hc10, (hc11, hc12))

def use_goto_post_tail(+e: Mc.Env, +t: U32, +rip5: Word(64n),
  p: K.P2(Mc.CodeSpan([Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(17n))),
     K.P2(Mc.CodeSpan([Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(19n))),
          Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
                       Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)],
            Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(21n))))),
  A: Type,
  f: Mc.CodeSpan([Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(17n))) ->
     Mc.CodeSpan([Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(19n))) ->
     Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
                  Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)],
       Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip5, XW.U64.from_nat(21n))) -> A) -> A:
  (hc10, (hc11, hc12)) = p
  f(hc10, hc11, hc12)

# Trap 2: idx < nf, ar != t (je +2 falls through to ud2)
def step.goto_enter.bad_arity(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +t: U32, +ctx: Ob.Ctx, +d: U32, +lim: U32, +idx: U32, +nf: U32, +ar: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  +ht_lt2g: {U32.is_lt(t, 2147483648) == True{} : Bool},
  +hlt2g: {U32.is_lt(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 2147483648) == True{} : Bool},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28673) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +eidx: {Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, U32.sub(d, 1)) == H.W64(0, idx) : Word(64n)},
  hfit_idx: Bool.pick(Data, U32.is_lt(U32.sub(d, 1), 8), Unit, {U32.is_lt(Ob.Spill.slot(ctx, U32.sub(d, 1)), lim) == True{} : Bool}),
  +enf: {St.Bytes.load64(xb, H.W64(256, 80)) == H.W64(0, nf) : Word(64n)},
  +hlt_nf: {U32.is_lt(idx, nf) == True{} : Bool},
  +hidx_lt: {U32.is_lt(idx, 268435456) == True{} : Bool},
  +hnc: {H.carry(1048576, U32.shln(idx, 4n)) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, U32.shln(idx, 4n)), 8) == False{} : Bool},
  +hnc16: {H.carry(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8) == False{} : Bool},
  +hle_bss16: {U32.is_le(U32.add(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8), Mc.Env.bss(e)) == True{} : Bool},
  +ear: {St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8))) == H.W64(0, ar) : Word(64n)},
  +hbad_ar: {U32.is_eq(ar, t) == False{} : Bool},
  +evlen: Bool.pick(Data, U32.is_lt(8, U32.sub(t, 2)), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(U32.sub(t, 2), 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hfit_ov: Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp_args: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs),
  +elen_reg: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(U32.sub(t, 2), 8)) : Nat},
  +hfit_reg: Op.LocalsFit(0, reg_vs, 8),
  hfit_sh: ShiftSpillFit(ctx, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs, lim),
  hsa0: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.goto(t, ctx, d, o), Xe.pure.goto(t, ctx, d)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  GotoTrapOk(e, rs, xb, bits, Nat.add(20n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))):
  +bnd = Nat.add(20n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))
  +rip0 = XE.Regs.rip(rs)
  +rsp = XE.Regs.get(rs, 4)
  +hc_eq: Mc.CodeSpan(K.app(Word(8n), Goto.pre_bs(t, ctx, d), Goto.post_bs(t)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0) =
    (%goto.bs_eq(t, ctx, d) : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0); hc)
  +hc_pre = Mc.code_span.l(Goto.pre_bs(t, ctx, d), Goto.post_bs(t), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_eq)
  +hc_post = Mc.code_span.r(Goto.pre_bs(t, ctx, d), Goto.post_bs(t), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_eq)
  +rip5 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Goto.pre_bs(t, ctx, d))))
  use_goto_post_tail(e, t, rip5, goto.post_tail(e, t, rip5, hc_post), GotoTrapOk(e, rs, xb, bits, bnd),
    hc10 => hc11 => _ =>
      +p_ar = step.goto_arity_check(e, rs, xb, bits, t, ctx, d, lim, idx, nf, reg_vs, over_vs, hlt2g, er14, er15,
        hsp_al, hsp_hi, hsp_le, hbp_al, hbp_hi, hbp_le, hbss, hsp_below, eidx, hfit_idx, enf, hlt_nf, hidx_lt, hnc, hnc8, hnc16, hle_bss16,
        evlen, hfit_ov, hov_fit, hsp_args, elen_reg, hfit_reg, hfit_sh, hsa0, cs, hc_pre, hc_post)
      use_goto_arity(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs, p_ar, GotoTrapOk(e, rs, xb, bits, bnd),
        +k_ar => +rs9 => +xb1 => +xb2 => +bits2 => hk_le => hs_ar => +erip9 => _ => _ => _ => _ => _ => _ => +efl9 => _ => +hb1 => +ho2 => _ =>
          +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb1)
          +cs2 = over.code_same(xb1, xb2, Mc.Env.m0(e), ho2, cs1)
          +rip9 = Word.add(64n, rip5, XW.U64.from_nat(17n))
          +hc10_9: Mc.CodeSpan([Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs9)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs9), rip9, erip9) : Mc.CodeSpan([Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc10)
          +efl9_0: {XE.Regs.flags(rs9) == XW.Flags.sub(64n, H.W64(0, ar), H.W64(0, t), Word.sub(64n, H.W64(0, ar), H.W64(0, t))) : XW.Flags} =
            Equal.trans(XW.Flags, XE.Regs.flags(rs9),
              XW.Flags.sub(64n, St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8))), XW.U64.sext32(H.bits(t)),
                Word.sub(64n, St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8))), XW.U64.sext32(H.bits(t)))),
              XW.Flags.sub(64n, H.W64(0, ar), H.W64(0, t), Word.sub(64n, H.W64(0, ar), H.W64(0, t))), efl9,
              (%Equal.sym(Word(64n), St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8))), H.W64(0, ar), ear) :
                {XW.Flags.sub(64n, _, XW.U64.sext32(H.bits(t)), Word.sub(64n, _, XW.U64.sext32(H.bits(t)))) == XW.Flags.sub(64n, H.W64(0, ar), H.W64(0, t), Word.sub(64n, H.W64(0, ar), H.W64(0, t))) : XW.Flags};
               %Equal.sym(Word(64n), XW.U64.sext32(H.bits(t)), H.W64(0, t), In.sext32.pos(t, ht_lt2g)) :
                {XW.Flags.sub(64n, H.W64(0, ar), _, Word.sub(64n, H.W64(0, ar), _)) == XW.Flags.sub(64n, H.W64(0, ar), H.W64(0, t), Word.sub(64n, H.W64(0, ar), H.W64(0, t))) : XW.Flags}; {==}))
          +ee_false: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs9)) == False{} : Bool} =
            Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs9)),
              XW.Cond.holds(XW.Cond.e{}, XW.Flags.sub(64n, H.W64(0, ar), H.W64(0, t), Word.sub(64n, H.W64(0, ar), H.W64(0, t)))), False{},
              Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.e{}, z), XE.Regs.flags(rs9),
                XW.Flags.sub(64n, H.W64(0, ar), H.W64(0, t), Word.sub(64n, H.W64(0, ar), H.W64(0, t))), efl9_0),
              Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XW.Flags.sub(64n, H.W64(0, ar), H.W64(0, t), Word.sub(64n, H.W64(0, ar), H.W64(0, t)))),
                XW.U64.eq(H.W64(0, ar), H.W64(0, t)), False{},
                cond.e.sub(H.W64(0, ar), H.W64(0, t)),
                Equal.trans(Bool, XW.U64.eq(H.W64(0, ar), H.W64(0, t)), U32.is_eq(ar, t), False{}, u64.eq.w64_0(ar, t), hbad_ar)))
          +hs10 = step.je_rel8_2.if(False{}, e, rs9, xb2, bits2, ee_false, cs2, hc10_9)
          +rip10_r = Word.add(64n, XE.Regs.rip(rs9), XW.U64.from_nat(2n))
          +rs10 = XE.Regs.set_rip(rs9, rip10_r)
          +erip10: {XE.Regs.rip(rs10) == Word.add(64n, rip5, XW.U64.from_nat(19n)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs10), Word.add(64n, rip9, XW.U64.from_nat(2n)), Word.add(64n, rip5, XW.U64.from_nat(19n)),
              Equal.trans(Word(64n), XE.Regs.rip(rs10), rip10_r, Word.add(64n, rip9, XW.U64.from_nat(2n)),
                Mc.regs.rip.set_rip(rs9, rip10_r),
                Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(2n)), XE.Regs.rip(rs9), rip9, erip9)),
              Mc.add.rip.assoc(rip5, 17n, 2n))
          +hc11_10: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.ud2(o), Xe.pure.ud2()), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs10)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs10), Word.add(64n, rip5, XW.U64.from_nat(19n)), erip10) :
              Mc.CodeSpan([Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc11)
          +htrap = Mc.step.ud2(e, rs10, xb2, bits2, cs2, hc11_10)
          +h_sum = Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))
          +hbnd: {Nat.is_le(Nat.add(k_ar, 1n), bnd) == True{} : Bool} =
            (%Equal.sym(Nat, Nat.add(k_ar, 1n), Nat.add(1n, k_ar), K.add.comm(k_ar, 1n)) : {Nat.is_le(_, bnd) == True{} : Bool};
             %K.add.assoc(1n, 19n, h_sum) : {Nat.is_le(Nat.add(1n, k_ar), _) == True{} : Bool};
             nat.le.add_both(1n, 1n, k_ar, Nat.add(19n, h_sum), {==},
               K.le.trans(k_ar, Nat.add(16n, h_sum), Nat.add(19n, h_sum), hk_le, nat.le.add_both(16n, 19n, h_sum, h_sum, {==}, K.le.refl(h_sum)))))
          (Nat.add(k_ar, 1n), (Mc.StateOf(e, rs10, xb2, bits2), (hbnd,
            (XSt.steps.trans(k_ar, 1n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs9, xb2, bits2), Mc.StateOf(e, rs10, xb2, bits2), hs_ar, hs10), htrap))))))

# OK case: idx < nf, ar == t (je +2 jumps to tail_epilogue)
def step.goto_enter.ok(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +t: U32, +ctx: Ob.Ctx, +d: U32, +lim: U32, +idx: U32, +nf: U32,
  +reg_vs: List<&2, Sx.Wasm.Value>, +over_vs: List<&2, Sx.Wasm.Value>,
  +ht_lt2g: {U32.is_lt(t, 2147483648) == True{} : Bool},
  +hlt2g: {U32.is_lt(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 2147483648) == True{} : Bool},
  +er14: {XE.Regs.get(rs, 14) == St.FnTab.va() : Word(64n)},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +hsp_al: St.Aligned8(XE.Regs.get(rs, 4)), +hsp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 4)), 28673) == True{} : Bool}, +hsp_le: {XW.U64.le_u(XE.Regs.get(rs, 4), XEl.Stack.rsp()) == True{} : Bool},
  +hbp_al: St.Aligned8(XE.Regs.get(rs, 5)), +hbp_hi: {U32.is_ge(St.Hi(XE.Regs.get(rs, 5)), 28681) == True{} : Bool}, +hbp_le: {XW.U64.le_u(XE.Regs.get(rs, 5), XEl.Stack.rsp()) == True{} : Bool},
  +hsp_lt_bp: {XW.U64.lt_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XE.Regs.get(rs, 5)) == True{} : Bool},
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hsp_below: {XW.U64.le_u(Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), Iv.SlotAddr(XE.Regs.get(rs, 5), lim)) == True{} : Bool},
  +eidx: {Iv.SlotVal(rs, xb, XE.Regs.get(rs, 5), ctx, U32.sub(d, 1)) == H.W64(0, idx) : Word(64n)},
  hfit_idx: Bool.pick(Data, U32.is_lt(U32.sub(d, 1), 8), Unit, {U32.is_lt(Ob.Spill.slot(ctx, U32.sub(d, 1)), lim) == True{} : Bool}),
  +enf: {St.Bytes.load64(xb, H.W64(256, 80)) == H.W64(0, nf) : Word(64n)},
  +hlt_nf: {U32.is_lt(idx, nf) == True{} : Bool},
  +hidx_lt: {U32.is_lt(idx, 268435456) == True{} : Bool},
  +hnc: {H.carry(1048576, U32.shln(idx, 4n)) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, U32.shln(idx, 4n)), 8) == False{} : Bool},
  +hnc16: {H.carry(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8) == False{} : Bool},
  +hle_bss16: {U32.is_le(U32.add(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8), Mc.Env.bss(e)) == True{} : Bool},
  +ear: {St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8))) == H.W64(0, t) : Word(64n)},
  +evlen: Bool.pick(Data, U32.is_lt(8, U32.sub(t, 2)), {List.length(&2, Sx.Wasm.Value, over_vs) == U32.to_nat(U32.sub(U32.sub(t, 2), 8)) : Nat}, {over_vs == Nil{} : List<&2, Sx.Wasm.Value>}),
  hfit_ov: Op.LocalsFit(Ob.Spill.slot(ctx, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs, lim),
  hov_fit: OverFit(128, over_vs),
  hsp_args: SpillArgs(xb, XE.Regs.get(rs, 5), Ob.Spill.slot(ctx, U32.add(U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 8)), over_vs),
  +elen_reg: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(U32.min(U32.sub(t, 2), 8)) : Nat},
  +hfit_reg: Op.LocalsFit(0, reg_vs, 8),
  hfit_sh: ShiftSpillFit(ctx, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs, lim),
  hsa0: ShiftArgs(rs, xb, XE.Regs.get(rs, 5), ctx, U32.sub(U32.sub(d, 1), U32.sub(t, 2)), 0, reg_vs),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.goto(t, ctx, d, o), Xe.pure.goto(t, ctx, d)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  GotoEnterOk(e, rs, xb, bits, idx, reg_vs, over_vs):
  +rip0 = XE.Regs.rip(rs)
  +rsp = XE.Regs.get(rs, 4)
  +rbp = XE.Regs.get(rs, 5)
  +off = U32.shln(idx, 4n)
  +hc_eq: Mc.CodeSpan(K.app(Word(8n), Goto.pre_bs(t, ctx, d), Goto.post_bs(t)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0) =
    (%goto.bs_eq(t, ctx, d) : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0); hc)
  +hc_pre = Mc.code_span.l(Goto.pre_bs(t, ctx, d), Goto.post_bs(t), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_eq)
  +hc_post = Mc.code_span.r(Goto.pre_bs(t, ctx, d), Goto.post_bs(t), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip0, hc_eq)
  +rip5 = Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), Goto.pre_bs(t, ctx, d))))
  use_goto_post_tail(e, t, rip5, goto.post_tail(e, t, rip5, hc_post), GotoEnterOk(e, rs, xb, bits, idx, reg_vs, over_vs),
    hc10 => _ => hc12 =>
      +p_ar = step.goto_arity_check(e, rs, xb, bits, t, ctx, d, lim, idx, nf, reg_vs, over_vs, hlt2g, er14, er15,
        hsp_al, hsp_hi, hsp_le, hbp_al, hbp_hi, hbp_le, hbss, hsp_below, eidx, hfit_idx, enf, hlt_nf, hidx_lt, hnc, hnc8, hnc16, hle_bss16,
        evlen, hfit_ov, hov_fit, hsp_args, elen_reg, hfit_reg, hfit_sh, hsa0, cs, hc_pre, hc_post)
      use_goto_arity(e, rs, xb, bits, t, ctx, d, idx, reg_vs, over_vs, p_ar, GotoEnterOk(e, rs, xb, bits, idx, reg_vs, over_vs),
        +k_ar => +rs9 => +xb1 => +xb2 => +bits2 => hk_ar => hs_ar => +erip9 => +er9_5 => +er9_11 => +er9_12 => +er9_13 => +er9_14 => +er9_15 => +efl9 => hreg9 => +hb1 => +ho2 => hov2 =>
          +cs1 = Op.below.code_same(xb, xb1, Mc.Env.m0(e), Word.sub(64n, rsp, XW.U64.from_nat(8n)), cs, hb1)
          +cs2 = over.code_same(xb1, xb2, Mc.Env.m0(e), ho2, cs1)
          +rip9 = Word.add(64n, rip5, XW.U64.from_nat(17n))
          +hc10_9: Mc.CodeSpan([Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs9)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs9), rip9, erip9) : Mc.CodeSpan([Sd.Byte.from_u32(116), Sd.Byte.from_u32(2)], Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc10)
          +efl9_0: {XE.Regs.flags(rs9) == XW.Flags.sub(64n, H.W64(0, t), H.W64(0, t), Word.sub(64n, H.W64(0, t), H.W64(0, t))) : XW.Flags} =
            Equal.trans(XW.Flags, XE.Regs.flags(rs9),
              XW.Flags.sub(64n, St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, off), 8))), XW.U64.sext32(H.bits(t)),
                Word.sub(64n, St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, off), 8))), XW.U64.sext32(H.bits(t)))),
              XW.Flags.sub(64n, H.W64(0, t), H.W64(0, t), Word.sub(64n, H.W64(0, t), H.W64(0, t))), efl9,
              (%Equal.sym(Word(64n), St.Bytes.load64(xb, H.W64(256, U32.add(U32.add(1048576, off), 8))), H.W64(0, t), ear) :
                {XW.Flags.sub(64n, _, XW.U64.sext32(H.bits(t)), Word.sub(64n, _, XW.U64.sext32(H.bits(t)))) == XW.Flags.sub(64n, H.W64(0, t), H.W64(0, t), Word.sub(64n, H.W64(0, t), H.W64(0, t))) : XW.Flags};
               %Equal.sym(Word(64n), XW.U64.sext32(H.bits(t)), H.W64(0, t), In.sext32.pos(t, ht_lt2g)) :
                {XW.Flags.sub(64n, H.W64(0, t), _, Word.sub(64n, H.W64(0, t), _)) == XW.Flags.sub(64n, H.W64(0, t), H.W64(0, t), Word.sub(64n, H.W64(0, t), H.W64(0, t))) : XW.Flags}; {==}))
          +ee_true: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs9)) == True{} : Bool} =
            Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs9)),
              XW.Cond.holds(XW.Cond.e{}, XW.Flags.sub(64n, H.W64(0, t), H.W64(0, t), Word.sub(64n, H.W64(0, t), H.W64(0, t)))), True{},
              Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.e{}, z), XE.Regs.flags(rs9),
                XW.Flags.sub(64n, H.W64(0, t), H.W64(0, t), Word.sub(64n, H.W64(0, t), H.W64(0, t))), efl9_0),
              Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XW.Flags.sub(64n, H.W64(0, t), H.W64(0, t), Word.sub(64n, H.W64(0, t), H.W64(0, t)))),
                XW.U64.eq(H.W64(0, t), H.W64(0, t)), True{},
                cond.e.sub(H.W64(0, t), H.W64(0, t)),
                Equal.trans(Bool, XW.U64.eq(H.W64(0, t), H.W64(0, t)), U32.is_eq(t, t), True{}, u64.eq.w64_0(t, t),
                  Op.u32.eq.refl(t))))
          +hs10 = step.je_rel8_2.if(True{}, e, rs9, xb2, bits2, ee_true, cs2, hc10_9)
          +rip10_r = Word.add(64n, XE.Regs.rip(rs9), XW.U64.from_nat(4n))
          +rs10 = XE.Regs.set_rip(rs9, rip10_r)
          +erip10: {XE.Regs.rip(rs10) == Word.add(64n, rip5, XW.U64.from_nat(21n)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs10), Word.add(64n, rip9, XW.U64.from_nat(4n)), Word.add(64n, rip5, XW.U64.from_nat(21n)),
              Equal.trans(Word(64n), XE.Regs.rip(rs10), rip10_r, Word.add(64n, rip9, XW.U64.from_nat(4n)),
                Mc.regs.rip.set_rip(rs9, rip10_r),
                Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs9), rip9, erip9)),
              Mc.add.rip.assoc(rip5, 17n, 4n))
          +er10_5 = Equal.trans(Word(64n), XE.Regs.get(rs10, 5), XE.Regs.get(rs9, 5), rbp, St.regs.get.set_rip(rs9, 5, rip10_r), er9_5)
          +er10_11 = Equal.trans(Word(64n), XE.Regs.get(rs10, 11), XE.Regs.get(rs9, 11), H.W64(0, off), St.regs.get.set_rip(rs9, 11, rip10_r), er9_11)
          +er10_12 = Equal.trans(Word(64n), XE.Regs.get(rs10, 12), XE.Regs.get(rs9, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs9, 12, rip10_r), er9_12)
          +er10_13 = Equal.trans(Word(64n), XE.Regs.get(rs10, 13), XE.Regs.get(rs9, 13), XE.Regs.get(rs, 13), St.regs.get.set_rip(rs9, 13, rip10_r), er9_13)
          +er10_14 = Equal.trans(Word(64n), XE.Regs.get(rs10, 14), XE.Regs.get(rs9, 14), St.FnTab.va(), St.regs.get.set_rip(rs9, 14, rip10_r), er9_14)
          +er10_15 = Equal.trans(Word(64n), XE.Regs.get(rs10, 15), XE.Regs.get(rs9, 15), St.Data.va(), St.regs.get.set_rip(rs9, 15, rip10_r), er9_15)
          +hsl910: Op.SlotRegsEx(rs9, rs10, 3) = Op.slot_regs_eq.set_rip(rs9, rs9, rip10_r, Op.slot_regs_eq.refl(rs9))
          # Step 12: tail_epilogue
          +hbp_ge72: {U32.is_ge(St.Hi(rbp), 28672) == True{} : Bool} =
            Op.u32.le.to_ge(St.Hi(rbp), 28672, Op.u32.le.trans(28672, 28681, St.Hi(rbp), {==}, Op.u32.ge.to_le(St.Hi(rbp), 28681, hbp_hi)))
          +hr_rbp: Iv.StackRange(rbp) = (hbp_ge72, hbp_le)
          +hle_bss8: {U32.is_le(U32.add(U32.add(1048576, off), 8), Mc.Env.bss(e)) == True{} : Bool} =
            Op.u32.le.trans(U32.add(U32.add(1048576, off), 8), U32.add(U32.add(U32.add(1048576, off), 8), 8), Mc.Env.bss(e),
              Op.u32.ge.to_le(U32.add(U32.add(U32.add(1048576, off), 8), 8), U32.add(U32.add(1048576, off), 8), XMm.u32.add.ge_l(U32.add(U32.add(1048576, off), 8), 8, hnc16)), hle_bss16)
          +hc12_10: Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
                                 Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)],
            Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs10)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs10), Word.add(64n, rip5, XW.U64.from_nat(21n)), erip10) :
              Mc.CodeSpan([Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236), Sd.Byte.from_u32(93),
                           Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(36), Sd.Byte.from_u32(30)],
                Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc12)
          +p12 = step.tail_epilogue(e, rs10, xb2, bits2, off, rbp, er10_5, er10_14, er10_11, hr_rbp, hnc, hnc8, hle_bss8, cs2, hc12_10)
          use_tail_epilogue(e, rs10, xb2, bits2, off, rbp, p12, GotoEnterOk(e, rs, xb, bits, idx, reg_vs, over_vs),
            +rs12 => hs12 => erip12_r => er12_4 => er12_5_r => e12_12 => e12_13 => er12_14 => e12_15 => hsl1012 =>
              +ha_al: St.Aligned8(H.W64(256, U32.add(1048576, off))) =
                Op.u32.aligned8.add(1048576, off, ({==}, ({==}, {==})), Op.u32.aligned8.shl4(idx))
              +hge_a: {U32.is_le(1048576, U32.add(1048576, off)) == True{} : Bool} =
                Op.u32.ge.to_le(U32.add(1048576, off), 1048576, XMm.u32.add.ge_l(1048576, off, hnc))
              +erip12: {XE.Regs.rip(rs12) == St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs12), St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off))), St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))), erip12_r,
                  Equal.trans(Word(64n), St.Bytes.load64(xb2, H.W64(256, U32.add(1048576, off))), St.Bytes.load64(xb1, H.W64(256, U32.add(1048576, off))), St.Bytes.load64(xb, H.W64(256, U32.add(1048576, off))),
                    over.load64_ge1048576(xb1, xb2, U32.add(1048576, off), ho2, ha_al, hge_a),
                    below.load64_hi256(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), U32.add(1048576, off), ha_al, hb1)))
              +er12_5: {XE.Regs.get(rs12, 5) == St.Bytes.load64(xb, rbp) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.get(rs12, 5), St.Bytes.load64(xb2, rbp), St.Bytes.load64(xb, rbp), er12_5_r,
                  Equal.trans(Word(64n), St.Bytes.load64(xb2, rbp), St.Bytes.load64(xb1, rbp), St.Bytes.load64(xb, rbp),
                    over.load64_hi_ne(xb1, xb2, rbp, ho2, hbp_al, over.stack_ne256(rbp, hbp_ge72)),
                    Op.below.load64_gt(xb, xb1, Word.sub(64n, rsp, XW.U64.from_nat(8n)), rbp, hbp_al, hsp_lt_bp, hb1)))
              +er12_12 = Equal.trans(Word(64n), XE.Regs.get(rs12, 12), XE.Regs.get(rs10, 12), XE.Regs.get(rs, 12), e12_12, er10_12)
              +er12_13 = Equal.trans(Word(64n), XE.Regs.get(rs12, 13), XE.Regs.get(rs10, 13), XE.Regs.get(rs, 13), e12_13, er10_13)
              +er12_15 = Equal.trans(Word(64n), XE.Regs.get(rs12, 15), XE.Regs.get(rs10, 15), St.Data.va(), e12_15, er10_15)
              +hsl912 = slot_regs_eq.trans(rs9, rs10, rs12, hsl910, hsl1012)
              +hreg12 = reg_args.of_slot_eq(reg_vs, rs9, rs12, 0, hfit_reg, hsl912, hreg9)
              +hs_all = XSt.steps.trans(k_ar, 4n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e, rs9, xb2, bits2), Mc.StateOf(e, rs12, xb2, bits2), hs_ar,
                XSt.steps.trans(1n, 3n, Mc.StateOf(e, rs9, xb2, bits2), Mc.StateOf(e, rs10, xb2, bits2), Mc.StateOf(e, rs12, xb2, bits2), hs10, hs12))
              +hge1 = nat.ge1.add_r(k_ar, 4n, {==})
              +hbound: {Nat.is_le(Nat.add(k_ar, 4n), Nat.add(20n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs))))) == True{} : Bool} =
                (%nat.add_16_4_rearr(Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))) :
                  {Nat.is_le(Nat.add(k_ar, 4n), _) == True{} : Bool};
                 nat.le.add_both(k_ar, Nat.add(16n, Nat.add(Nat.mul(2n, List.length(&2, Sx.Wasm.Value, reg_vs)), Nat.mul(6n, List.length(&2, Sx.Wasm.Value, over_vs)))), 4n, 4n, hk_ar, {==}))
              (Nat.add(k_ar, 4n), (rs12, (xb1, (xb2, (bits2, (hge1, (hbound, (hs_all, (erip12, (er12_4, (er12_5, (er12_12, (er12_13, (er12_14, (er12_15, (hreg12, (hb1, (ho2, hov2)))))))))))))))))))))

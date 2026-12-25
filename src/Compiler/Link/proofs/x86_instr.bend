# Link: X86 instruction simulation (constants, locals, globals, memory, grow, branches)
# =====================================================================================
#
# Proves lockstep simulation against EmitVM for:
# 1. Push.with combinator + all 9 pushing instructions (i64, mask, i32, ctor, kind, lab, ref, get, reg)
# 2. Local & global stores (set, tee, reg_set)
# 3. Memory loads & stores (load, store, load8, store8, flat_load, flat_store) — ok & trap
# 4. __grow & __flat_grow stubs (matching Wasm.grow32) & branches (Out.jmp, Out.je, if, when)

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
import ../../shared/wasm/fixed.bend as Fx
import ../../shared/wasm/code.bend as C
import ../../shared/x86/word.bend as X
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/step.bend as XSt
import ../../shared/x86/decode.bend as Dc
import ./nums.bend as Nu
import ./table.bend as Tb
import ./low.bend as Lo
import ./x86_emit.bend as Xe
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc
import ./x86_op.bend as Op

def Bs() -> Data:
  List<&2, Word(8n)>

# 1. Push.with combinator & all 9 pushing instructions
# ----------------------------------------------------

def PushStep(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +bs: Bs(), +v: Sx.Wasm.Value) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 2n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2({XE.Regs.get(rs2, dst) == St.Val64(v) : Word(64n)},
         Op.SlotRegsEx(rs, rs2, dst)))))))>>

def use_push(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +bs: Bs(), +v: Sx.Wasm.Value,
  p: PushStep(e, rs, xbytes, bits, rsp, rbp, dst, bs, v), A: Type,
  k_fn: @+k: Nat -> @+rs2: XE.Regs ->
    {Nat.is_ge(k, 1n) == True{} : Bool} ->
    {Nat.is_le(k, 2n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp, rbp) ->
    {XE.Regs.get(rs2, dst) == St.Val64(v) : Word(64n)} ->
    Op.SlotRegsEx(rs, rs2, dst) -> A) -> A:
  (+k, r1) = p
  (+rs2, r2) = r1
  (hge, r3) = r2
  (hle, r4) = r3
  (hs, r5) = r4
  (erip, r6) = r5
  (hp, r7) = r6
  (ev, hex) = r7
  k_fn(k, rs2, hge, hle, hs, erip, hp, ev, hex)

def pure.push_with.t(+ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, pf: @+r: U32 -> Xe.Pure(f(r)),
  +hlt: {U32.is_lt(d, 8) == True{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Push.with(ctx, d, f, o), Xe.pure.push_with(ctx, d, f, pf)) == Xe.pure.bs(f(Ob.Slot.reg(d)), pf(Ob.Slot.reg(d))) : Bs()}:
  %Equal.sym(Bool, U32.is_lt(d, 8), True{}, hlt) :
    {Xe.pure.bs(o => Ob.Push.with.if(_, ctx, d, f, o), Xe.pure.push_with.if(_, ctx, d, f, pf)) == Xe.pure.bs(f(Ob.Slot.reg(d)), pf(Ob.Slot.reg(d))) : Bs()}
  {==}

def pure.push_with.f(+ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, pf: @+r: U32 -> Xe.Pure(f(r)),
  +hge: {U32.is_lt(d, 8) == False{} : Bool}) ->
  {Xe.pure.bs(o => Ob.Push.with(ctx, d, f, o), Xe.pure.push_with(ctx, d, f, pf)) ==
    K.app(Word(8n), Xe.pure.bs(f(Ob.R.r11()), pf(Ob.R.r11())), Xe.pure.bs(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), Xe.pure.store_slot(ctx, d, Ob.R.r11()))) : Bs()}:
  %Equal.sym(Bool, U32.is_lt(d, 8), False{}, hge) :
    {Xe.pure.bs(o => Ob.Push.with.if(_, ctx, d, f, o), Xe.pure.push_with.if(_, ctx, d, f, pf)) ==
      K.app(Word(8n), Xe.pure.bs(f(Ob.R.r11()), pf(Ob.R.r11())), Xe.pure.bs(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), Xe.pure.store_slot(ctx, d, Ob.R.r11()))) : Bs()}
  Xe.pure.bs.then(f(Ob.R.r11()), o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), pf(Ob.R.r11()), Xe.pure.store_slot(ctx, d, Ob.R.r11()))

def slot_val.lt8(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32,
  +hlt: {U32.is_lt(d, 8) == True{} : Bool}) ->
  {Iv.SlotVal(rs, xbytes, rbp, ctx, d) == XE.Regs.get(rs, Ob.Slot.reg(d)) : Word(64n)}:
  %Equal.sym(Bool, U32.is_lt(d, 8), True{}, hlt) :
    {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) == XE.Regs.get(rs, Ob.Slot.reg(d)) : Word(64n)}
  {==}

def slot_val.of_eq.if(lt8: Bool, +rs0: XE.Regs, +rs1: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +j: U32,
  +hlt: {U32.is_lt(j, 8) == lt8 : Bool}, +heq: Op.SlotRegsEx(rs0, rs1, 3)) ->
  {Iv.SlotVal(rs1, xbytes, rbp, ctx, j) == Iv.SlotVal(rs0, xbytes, rbp, ctx, j) : Word(64n)}:
  match lt8:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(j, 8), True{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs1, Ob.Slot.reg(j)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs0, Ob.Slot.reg(j)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)))) : Word(64n)}
      Op.slot_regs_ex.get(rs0, rs1, 3, j, hlt, St.slot_reg.ne_reserved(j, 3, hlt, {==}), heq)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(j, 8), False{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs1, Ob.Slot.reg(j)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs0, Ob.Slot.reg(j)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)))) : Word(64n)}
      {==}

def stack_rel.of_eq(+rs0: XE.Regs, +rs1: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  stk: List<&2, Sx.Wasm.Value>, hstk: Iv.StackRel(rs0, xbytes, rbp, ctx, stk), +heq: Op.SlotRegsEx(rs0, rs1, 3)) ->
  Iv.StackRel(rs1, xbytes, rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{+v, +rest}:
      (hv, hr) = hstk
      +j = U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))
      (Equal.trans(Word(64n), Iv.SlotVal(rs1, xbytes, rbp, ctx, j), Iv.SlotVal(rs0, xbytes, rbp, ctx, j), St.Val64(v),
         slot_val.of_eq.if(U32.is_lt(j, 8), rs0, rs1, xbytes, rbp, ctx, j, {==}, heq), hv),
       stack_rel.of_eq(rs0, rs1, xbytes, rbp, ctx, rest, hr, heq))

def step.push_with.go(lt8: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>,
  f_bs: U32 -> Bs(), +bs_all: Bs(),
  +hlt_eq: {U32.is_lt(d, 8) == lt8 : Bool},
  et: {U32.is_lt(d, 8) == True{} : Bool} -> {bs_all == f_bs(Ob.Slot.reg(d)) : Bs()},
  ef: {U32.is_lt(d, 8) == False{} : Bool} -> {bs_all == K.app(Word(8n), f_bs(Ob.R.r11()), Xe.pure.bs(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), Xe.pure.store_slot(ctx, d, Ob.R.r11()))) : Bs()},
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(bs_all, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  run_f: @+dst: U32 -> {U32.is_lt(dst, 16) == True{} : Bool} ->
    {U32.is_eq(dst, 4) == False{} : Bool} -> {U32.is_eq(dst, 5) == False{} : Bool} ->
    {U32.is_eq(dst, 12) == False{} : Bool} -> {U32.is_eq(dst, 13) == False{} : Bool} ->
    {U32.is_eq(dst, 14) == False{} : Bool} -> {U32.is_eq(dst, 15) == False{} : Bool} ->
    Mc.CodeSpan(f_bs(dst), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) ->
    PushStep(e, rs, xbytes, bits, rsp, rbp, dst, f_bs(dst), v)) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{v, stk}):
  match lt8:
    case True{}:
      +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, stk)) == d : U32} =
        Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk)), U32.from_nat(U32.to_nat(d)), d,
          Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(d), Equal.sym(Nat, U32.to_nat(d), List.length(&2, Sx.Wasm.Value, stk), hd_len)),
          Op.u32.from_to_nat(d))
      +eb = et(hlt_eq)
      +dst = Ob.Slot.reg(d)
      +bs_r = f_bs(dst)
      +hd16 = St.slot_reg.lt16(d, hlt_eq)
      +hc1: Mc.CodeSpan(bs_r, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      use_push(e, rs, xbytes, bits, rsp, rbp, dst, bs_r, v,
        run_f(dst, hd16,
          St.slot_reg.ne_reserved(d, 4, hlt_eq, {==}), St.slot_reg.ne_reserved(d, 5, hlt_eq, {==}),
          St.slot_reg.ne_reserved(d, 12, hlt_eq, {==}), St.slot_reg.ne_reserved(d, 13, hlt_eq, {==}),
          St.slot_reg.ne_reserved(d, 14, hlt_eq, {==}), St.slot_reg.ne_reserved(d, 15, hlt_eq, {==}), hc1),
        Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{v, stk}),
        +k => +rs2 => hge => hle => hs => erip => hp2 => ev2 => hex =>
          +hstk_r: Iv.StackRel(rs2, xbytes, rbp, ctx, stk) =
            Op.stack_rel.of_bin(rs, rs2, xbytes, rbp, ctx, stk, d, hlt_eq,
              (%Equal.sym(Nat, U32.to_nat(d), List.length(&2, Sx.Wasm.Value, stk), hd_len) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), _) == True{} : Bool}; K.le.refl(List.length(&2, Sx.Wasm.Value, stk))),
              hex, hstk)
          +ev_slot: {Iv.SlotVal(rs2, xbytes, rbp, ctx, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk))) == St.Val64(v) : Word(64n)} =
            (%Equal.sym(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk)), d, ed) : {Iv.SlotVal(rs2, xbytes, rbp, ctx, _) == St.Val64(v) : Word(64n)};
             Equal.trans(Word(64n), Iv.SlotVal(rs2, xbytes, rbp, ctx, d), XE.Regs.get(rs2, dst), St.Val64(v),
               slot_val.lt8(rs2, xbytes, rbp, ctx, d, hlt_eq), ev2))
          +erip_all: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
            (%Equal.sym(Bs(), bs_all, bs_r, eb) : {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), _))) : Word(64n)}; erip)
          (k, (rs2, (xbytes, (bits, (hge, (K.le.trans(k, 2n, 24n, hle, {==}), (hs, (erip_all, (hp2, (Op.below.refl(xbytes, Iv.SlotAddr(rbp, U32.inc(Op.Ctx.m(ctx)))), (ev_slot, hstk_r))))))))))))
    case False{}:
      +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, stk)) == d : U32} =
        Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, stk)), U32.from_nat(U32.to_nat(d)), d,
          Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(d), Equal.sym(Nat, U32.to_nat(d), List.length(&2, Sx.Wasm.Value, stk), hd_len)),
          Op.u32.from_to_nat(d))
      +eb = ef(hlt_eq)
      +bs_11 = f_bs(11)
      +bs_st = Xe.pure.bs(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), Xe.pure.store_slot(ctx, d, Ob.R.r11()))
      +hc_app: Mc.CodeSpan(K.app(Word(8n), bs_11, bs_st), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) =
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)
      +hc_pair = Mc.code_span.split_k(bs_11, bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc_app)
      +hc1 = Op.p2.fst(Mc.CodeSpan(bs_11, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_11)))), hc_pair)
      +hc2_raw = Op.p2.snd(Mc.CodeSpan(bs_11, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_11)))), hc_pair)
      use_push(e, rs, xbytes, bits, rsp, rbp, 11, bs_11, v,
        run_f(11, {==}, {==}, {==}, {==}, {==}, {==}, {==}, hc1),
        Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{v, stk}),
        +k1 => +rs1 => hge1 => hle1 => hs1 => +erip1 => hp1 => ev1 => hex1 =>
          +heq1: Op.SlotRegsEx(rs, rs1, 3) = Op.slot_regs_eq.of_scratch(rs, rs1, 11, Inr{{==}}, hex1)
          +hstk1: Iv.StackRel(rs1, xbytes, rbp, ctx, stk) =
            stack_rel.of_eq(rs, rs1, xbytes, rbp, ctx, stk, hstk, heq1)
          +hc2: Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs1)) =
            (%Equal.sym(Word(64n), XE.Regs.rip(rs1), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_11))), erip1) :
              Mc.CodeSpan(bs_st, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_raw)
          Op.use_store(e, rs1, xbytes, bits, ctx, d, 11, rsp, rbp, stk, v,
            Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{v, stk}),
            Op.step.store_slot(e, rs1, xbytes, bits, ctx, d, 11, rsp, rbp, stk, v, {==}, ed,
              (%Equal.sym(Nat, U32.to_nat(d), List.length(&2, Sx.Wasm.Value, stk), hd_len) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), _) == True{} : Bool}; K.le.refl(List.length(&2, Sx.Wasm.Value, stk))),
              ev1, hfs, hok, hp1, hstk1, cs, hc2),
            +k2 => +rs2 => +xb2 => hle2 => hs2 => erip2 => hp2 => hbel2 => hstk2 =>
              +erip_all: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs2),
                  Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_11))), XW.U64.from_nat(List.length(&2, Word(8n), bs_st))),
                  Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
                  (%erip1 : {XE.Regs.rip(rs2) == Word.add(64n, _, XW.U64.from_nat(List.length(&2, Word(8n), bs_st))) : Word(64n)}; erip2),
                  Equal.trans(Word(64n),
                    Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_11))), XW.U64.from_nat(List.length(&2, Word(8n), bs_st))),
                    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs_11), List.length(&2, Word(8n), bs_st)))),
                    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
                    Mc.add.rip.assoc(XE.Regs.rip(rs), List.length(&2, Word(8n), bs_11), List.length(&2, Word(8n), bs_st)),
                    Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)),
                      Nat.add(List.length(&2, Word(8n), bs_11), List.length(&2, Word(8n), bs_st)),
                      List.length(&2, Word(8n), bs_all),
                      Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), bs_11), List.length(&2, Word(8n), bs_st)),
                        List.length(&2, Word(8n), K.app(Word(8n), bs_11, bs_st)), List.length(&2, Word(8n), bs_all),
                        Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs_11, bs_st)), Nat.add(List.length(&2, Word(8n), bs_11), List.length(&2, Word(8n), bs_st)), Op.list.len.kapp(Word(8n), bs_11, bs_st)),
                        Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), K.app(Word(8n), bs_11, bs_st), bs_all, Equal.sym(Bs(), bs_all, K.app(Word(8n), bs_11, bs_st), eb))))))
              (Nat.add(k1, k2), (rs2, (xb2, (bits,
                (Op.nat.ge1.add_l(k1, k2, hge1),
                (K.le.trans(Nat.add(k1, k2), 4n, 24n, Op.nat.le.add(k1, 2n, k2, 2n, hle1, hle2), {==}),
                (XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits), hs1, hs2),
                (erip_all, (hp2, (hbel2, hstk2))))))))))))

def step.push_with(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>,
  f_bs: U32 -> Bs(), +bs_all: Bs(),
  et: {U32.is_lt(d, 8) == True{} : Bool} -> {bs_all == f_bs(Ob.Slot.reg(d)) : Bs()},
  ef: {U32.is_lt(d, 8) == False{} : Bool} -> {bs_all == K.app(Word(8n), f_bs(Ob.R.r11()), Xe.pure.bs(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), Xe.pure.store_slot(ctx, d, Ob.R.r11()))) : Bs()},
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(bs_all, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  run_f: @+dst: U32 -> {U32.is_lt(dst, 16) == True{} : Bool} ->
    {U32.is_eq(dst, 4) == False{} : Bool} -> {U32.is_eq(dst, 5) == False{} : Bool} ->
    {U32.is_eq(dst, 12) == False{} : Bool} -> {U32.is_eq(dst, 13) == False{} : Bool} ->
    {U32.is_eq(dst, 14) == False{} : Bool} -> {U32.is_eq(dst, 15) == False{} : Bool} ->
    Mc.CodeSpan(f_bs(dst), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)) ->
    PushStep(e, rs, xbytes, bits, rsp, rbp, dst, f_bs(dst), v)) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{v, stk}):
  step.push_with.go(U32.is_lt(d, 8), e, rs, xbytes, bits, ctx, d, rsp, rbp, v, stk, f_bs, bs_all, {==}, et, ef, hd_len, hfs, hok, hp, hstk, cs, hc, run_f)

# Generic 1-step reg-setting PushStep constructor
def push_step.one(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32, +bs: Bs(), +v: Sx.Wasm.Value,
  +len: Nat, +elen: {len == List.length(&2, Word(8n), bs) : Nat},
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool}, hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hne12: {U32.is_eq(dst, 12) == False{} : Bool}, hne13: {U32.is_eq(dst, 13) == False{} : Bool},
  hne14: {U32.is_eq(dst, 14) == False{} : Bool}, hne15: {U32.is_eq(dst, 15) == False{} : Bool},
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +val: Word(64n), ev: {val == St.Val64(v) : Word(64n)},
  hs: XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits),
    Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), dst, val), xbytes, bits))) ->
  PushStep(e, rs, xbytes, bits, rsp, rbp, dst, bs, v):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +rs2 = XE.Regs.set(rs1, dst, val)
  (1n, (rs2, ({==}, ({==}, (hs,
    (Equal.trans(Word(64n), XE.Regs.rip(rs2), rip1, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))),
       Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs1), rip1, St.regs.rip.set(rs1, dst, val, hd), Mc.regs.rip.set_rip(rs, rip1)),
       Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)), len, List.length(&2, Word(8n), bs), elen)),
    (Iv.pinned.set_reg_other(rs1, rsp, rbp, dst, val, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), hd, hne4, hne5, hne12, hne13, hne14, hne15),
    (Equal.trans(Word(64n), XE.Regs.get(rs2, dst), val, St.Val64(v), St.regs.get.set.eq(rs1, dst, val, hd), ev),
     Op.slot_regs_ex.of_set(rs, rs1, dst, val, hd, Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs)))))))))))

# Lengths of imm32, imm64, imm, load_base
def len.imm32(+dst: U32, +lo: U32) ->
  {Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n) == List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.imm32(dst, lo, o), Xe.pure.imm32(dst, lo))) : Nat}:
  +e1 = Xe.pure.bs.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o),
    o => Ob.Out.u32(lo, Ob.Out.byte(U32.add(184, Ob.Reg.lo(dst)), o)),
    Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst)),
    Xe.pure.then(o => Ob.Out.byte(U32.add(184, Ob.Reg.lo(dst)), o), o => Ob.Out.u32(lo, o), Xe.pure.byte(U32.add(184, Ob.Reg.lo(dst))), Xe.pure.u32(lo)))
  %Equal.sym(Bs(), Xe.pure.bs(o => Ob.X.imm32(dst, lo, o), Xe.pure.imm32(dst, lo)),
    K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst))),
      Con{Sd.Byte.from_u32(U32.add(184, Ob.Reg.lo(dst))), Ob.Four(lo, Nil{})}), e1) :
    {Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n) == List.length(&2, Word(8n), _) : Nat}
  Equal.trans(Nat, Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n),
    Nat.add(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst)))), 5n),
    List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst))), Con{Sd.Byte.from_u32(U32.add(184, Ob.Reg.lo(dst))), Ob.Four(lo, Nil{})})),
    Equal.cong(Nat, Nat, z => Nat.add(z, 5n), Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)),
      List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst)))),
      Equal.sym(Nat, List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst)))), Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), Op.len.rex_opt(0, 0, Ob.Reg.hi(dst)))),
    Equal.sym(Nat,
      List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst))), Con{Sd.Byte.from_u32(U32.add(184, Ob.Reg.lo(dst))), Ob.Four(lo, Nil{})})),
      Nat.add(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst)))), 5n),
      Op.list.len.kapp(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst))), Con{Sd.Byte.from_u32(U32.add(184, Ob.Reg.lo(dst))), Ob.Four(lo, Nil{})})))

def len.imm.if(z: Bool, +dst: U32, +hi: U32, +lo: U32, +ez: {U32.is_zero(hi) == z : Bool}) ->
  {Mc.Imm.len(dst, hi) == List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.imm(dst, hi, lo, o), Xe.pure.imm(dst, hi, lo))) : Nat}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(hi), True{}, ez) :
        {Bool.pick(Nat, _, Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n), 10n) ==
          List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.imm(dst, hi, lo, o), Xe.pure.imm(dst, hi, lo))) : Nat}
      %Equal.sym(Bs(), Xe.pure.bs(o => Ob.X.imm(dst, hi, lo, o), Xe.pure.imm(dst, hi, lo)),
        Xe.pure.bs(o => Ob.X.imm32(dst, lo, o), Xe.pure.imm32(dst, lo)),
        Op.pure.if.t(U32.is_zero(hi), o1 => Ob.X.imm32(dst, lo, o1), o1 => Ob.X.imm64(dst, lo, hi, o1), Xe.pure.imm32(dst, lo), Xe.pure.imm64(dst, lo, hi), ez)) :
        {Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n) == List.length(&2, Word(8n), _) : Nat}
      len.imm32(dst, lo)
    case False{}:
      %Equal.sym(Bool, U32.is_zero(hi), False{}, ez) :
        {Bool.pick(Nat, _, Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n), 10n) ==
          List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.imm(dst, hi, lo, o), Xe.pure.imm(dst, hi, lo))) : Nat}
      %Equal.sym(Bs(), Xe.pure.bs(o => Ob.X.imm(dst, hi, lo, o), Xe.pure.imm(dst, hi, lo)),
        Xe.pure.bs(o => Ob.X.imm64(dst, lo, hi, o), Xe.pure.imm64(dst, lo, hi)),
        Op.pure.if.f(U32.is_zero(hi), o1 => Ob.X.imm32(dst, lo, o1), o1 => Ob.X.imm64(dst, lo, hi, o1), Xe.pure.imm32(dst, lo), Xe.pure.imm64(dst, lo, hi), ez)) :
        {10n == List.length(&2, Word(8n), _) : Nat}
      {==}

def len.imm(+dst: U32, +hi: U32, +lo: U32) ->
  {Mc.Imm.len(dst, hi) == List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.imm(dst, hi, lo, o), Xe.pure.imm(dst, hi, lo))) : Nat}:
  len.imm.if(U32.is_zero(hi), dst, hi, lo, {==})

# 1A. i64{hi, lo}
def step.instr.i64(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +hi: U32, +lo: U32, +stk: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), o),
    Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), +r0 => Xe.pure.imm(r0, hi, lo))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), +r0 => Xe.pure.imm(r0, hi, lo))),
    Con{Sx.Wasm.Value.i64{H.W64(hi, lo)}, stk}):
  step.push_with(e, rs, xbytes, bits, ctx, d, rsp, rbp, Sx.Wasm.Value.i64{H.W64(hi, lo)}, stk,
    +r0 => Xe.pure.bs(o => Ob.X.imm(r0, hi, lo, o), Xe.pure.imm(r0, hi, lo)),
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), +r0 => Xe.pure.imm(r0, hi, lo))),
    hlt => pure.push_with.t(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), +r0 => Xe.pure.imm(r0, hi, lo), hlt),
    hge => pure.push_with.f(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), +r0 => Xe.pure.imm(r0, hi, lo), hge),
    hd_len, hfs, hok, hp, hstk, cs, hc,
    +dst => +hd => h4 => h5 => h12 => h13 => h14 => h15 => hc1 =>
      push_step.one(e, rs, xbytes, bits, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imm(dst, hi, lo, o), Xe.pure.imm(dst, hi, lo)),
        Sx.Wasm.Value.i64{H.W64(hi, lo)}, Mc.Imm.len(dst, hi), len.imm(dst, hi, lo),
        hd, h4, h5, h12, h13, h14, h15, hp, H.W64(hi, lo), {==},
        Mc.step.imm(e, rs, xbytes, bits, dst, hi, lo, hd, cs, hc1)))

# 1B. mask{m}
def push_step.mask(m: Em.Mask, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +dst: U32,
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  h4: {U32.is_eq(dst, 4) == False{} : Bool}, h5: {U32.is_eq(dst, 5) == False{} : Bool},
  h12: {U32.is_eq(dst, 12) == False{} : Bool}, h13: {U32.is_eq(dst, 13) == False{} : Bool},
  h14: {U32.is_eq(dst, 14) == False{} : Bool}, h15: {U32.is_eq(dst, 15) == False{} : Bool},
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  hc1: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.mask(m, dst, o), Xe.pure.mask(m, dst)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  PushStep(e, rs, xbytes, bits, rsp, rbp, dst, Xe.pure.bs(o => Ob.Emit.mask(m, dst, o), Xe.pure.mask(m, dst)),
    Sx.Wasm.Value.i64{C.Mask.word(Lo.Low.mask(m))}):
  match m:
    case Em.Mask.none{}:
      push_step.one(e, rs, xbytes, bits, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imm64(dst, 4294967295, 4294967295, o), Xe.pure.imm64(dst, 4294967295, 4294967295)),
        Sx.Wasm.Value.i64{H.W64(4294967295, 4294967295)}, 10n, {==}, hd, h4, h5, h12, h13, h14, h15, hp, H.W64(4294967295, 4294967295), {==},
        Mc.step.imm64(e, rs, xbytes, bits, dst, 4294967295, 4294967295, hd, cs, hc1))
    case Em.Mask.aligned{}:
      push_step.one(e, rs, xbytes, bits, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imm64(dst, 4294967288, 4294967295, o), Xe.pure.imm64(dst, 4294967288, 4294967295)),
        Sx.Wasm.Value.i64{H.W64(4294967295, 4294967288)}, 10n, {==}, hd, h4, h5, h12, h13, h14, h15, hp, H.W64(4294967295, 4294967288), {==},
        Mc.step.imm64(e, rs, xbytes, bits, dst, 4294967288, 4294967295, hd, cs, hc1))
    case Em.Mask.high{}:
      push_step.one(e, rs, xbytes, bits, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imm64(dst, 0, 4294967295, o), Xe.pure.imm64(dst, 0, 4294967295)),
        Sx.Wasm.Value.i64{H.W64(4294967295, 0)}, 10n, {==}, hd, h4, h5, h12, h13, h14, h15, hp, H.W64(4294967295, 0), {==},
        Mc.step.imm64(e, rs, xbytes, bits, dst, 0, 4294967295, hd, cs, hc1))
    case Em.Mask.no_data{}:
      push_step.one(e, rs, xbytes, bits, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imm64(dst, 0, 4294967279, o), Xe.pure.imm64(dst, 0, 4294967279)),
        Sx.Wasm.Value.i64{H.W64(4294967279, 0)}, 10n, {==}, hd, h4, h5, h12, h13, h14, h15, hp, H.W64(4294967279, 0), {==},
        Mc.step.imm64(e, rs, xbytes, bits, dst, 0, 4294967279, hd, cs, hc1))

def step.instr.mask(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +m: Em.Mask, +stk: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.Emit.mask(m, r0, o1), o),
    Xe.pure.push_with(ctx, d, r0 => o1 => Ob.Emit.mask(m, r0, o1), +r0 => Xe.pure.mask(m, r0))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.Emit.mask(m, r0, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.Emit.mask(m, r0, o1), +r0 => Xe.pure.mask(m, r0))),
    Con{Sx.Wasm.Value.i64{C.Mask.word(Lo.Low.mask(m))}, stk}):
  step.push_with(e, rs, xbytes, bits, ctx, d, rsp, rbp, Sx.Wasm.Value.i64{C.Mask.word(Lo.Low.mask(m))}, stk,
    +r0 => Xe.pure.bs(o => Ob.Emit.mask(m, r0, o), Xe.pure.mask(m, r0)),
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.Emit.mask(m, r0, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.Emit.mask(m, r0, o1), +r0 => Xe.pure.mask(m, r0))),
    hlt => pure.push_with.t(ctx, d, r0 => o1 => Ob.Emit.mask(m, r0, o1), +r0 => Xe.pure.mask(m, r0), hlt),
    hge => pure.push_with.f(ctx, d, r0 => o1 => Ob.Emit.mask(m, r0, o1), +r0 => Xe.pure.mask(m, r0), hge),
    hd_len, hfs, hok, hp, hstk, cs, hc,
    +dst => hd => h4 => h5 => h12 => h13 => h14 => h15 => hc1 =>
      push_step.mask(m, e, rs, xbytes, bits, rsp, rbp, dst, hd, h4, h5, h12, h13, h14, h15, hp, cs, hc1))

# 1C. i32{x}
def val64.i32_h(x: U32) -> {H.W64(0, x) == St.Val64(Sx.Wasm.Value.i32{x}) : Word(64n)}:
  match x:
    case U32{+w}:
      Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, w), H.W64(0, U32{w}), H.extend_u(U32{w}))

def step.instr.i32(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +x: U32, +stk: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x, o1), o),
    Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x, o1), +r0 => Xe.pure.imm32(r0, x))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x, o1), +r0 => Xe.pure.imm32(r0, x))),
    Con{Sx.Wasm.Value.i32{x}, stk}):
  step.push_with(e, rs, xbytes, bits, ctx, d, rsp, rbp, Sx.Wasm.Value.i32{x}, stk,
    +r0 => Xe.pure.bs(o => Ob.X.imm32(r0, x, o), Xe.pure.imm32(r0, x)),
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x, o1), +r0 => Xe.pure.imm32(r0, x))),
    hlt => pure.push_with.t(ctx, d, r0 => o1 => Ob.X.imm32(r0, x, o1), +r0 => Xe.pure.imm32(r0, x), hlt),
    hge => pure.push_with.f(ctx, d, r0 => o1 => Ob.X.imm32(r0, x, o1), +r0 => Xe.pure.imm32(r0, x), hge),
    hd_len, hfs, hok, hp, hstk, cs, hc,
    +dst => +hd => h4 => h5 => h12 => h13 => h14 => h15 => hc1 =>
      push_step.one(e, rs, xbytes, bits, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imm32(dst, x, o), Xe.pure.imm32(dst, x)),
        Sx.Wasm.Value.i32{x}, Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n), len.imm32(dst, x),
        hd, h4, h5, h12, h13, h14, h15, hp, H.W64(0, x), val64.i32_h(x),
        Mc.step.imm32(e, rs, xbytes, bits, dst, x, hd, cs, hc1)))

# 1D. Push.bytes <-> Push.with for imm64 & imm32 (ctor, kind, lab, ref)
def step.push_imm64(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +hi: U32, +lo: U32, +stk: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), o),
    Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), +r0 => Xe.pure.imm64(r0, lo, hi))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), +r0 => Xe.pure.imm64(r0, lo, hi))),
    Con{Sx.Wasm.Value.i64{H.W64(hi, lo)}, stk}):
  step.push_with(e, rs, xbytes, bits, ctx, d, rsp, rbp, Sx.Wasm.Value.i64{H.W64(hi, lo)}, stk,
    +r0 => Xe.pure.bs(o => Ob.X.imm64(r0, lo, hi, o), Xe.pure.imm64(r0, lo, hi)),
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), +r0 => Xe.pure.imm64(r0, lo, hi))),
    hlt => pure.push_with.t(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), +r0 => Xe.pure.imm64(r0, lo, hi), hlt),
    hge => pure.push_with.f(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), +r0 => Xe.pure.imm64(r0, lo, hi), hge),
    hd_len, hfs, hok, hp, hstk, cs, hc,
    +dst => +hd => h4 => h5 => h12 => h13 => h14 => h15 => hc1 =>
      push_step.one(e, rs, xbytes, bits, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imm64(dst, lo, hi, o), Xe.pure.imm64(dst, lo, hi)),
        Sx.Wasm.Value.i64{H.W64(hi, lo)}, 10n, {==}, hd, h4, h5, h12, h13, h14, h15, hp, H.W64(hi, lo), {==},
        Mc.step.imm64(e, rs, xbytes, bits, dst, lo, hi, hd, cs, hc1)))

def step.push_imm32_i64(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +lo: U32, +stk: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, d),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), o),
    Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), +r0 => Xe.pure.imm32(r0, lo))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), +r0 => Xe.pure.imm32(r0, lo))),
    Con{Sx.Wasm.Value.i64{H.W64(0, lo)}, stk}):
  step.push_with(e, rs, xbytes, bits, ctx, d, rsp, rbp, Sx.Wasm.Value.i64{H.W64(0, lo)}, stk,
    +r0 => Xe.pure.bs(o => Ob.X.imm32(r0, lo, o), Xe.pure.imm32(r0, lo)),
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), +r0 => Xe.pure.imm32(r0, lo))),
    hlt => pure.push_with.t(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), +r0 => Xe.pure.imm32(r0, lo), hlt),
    hge => pure.push_with.f(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), +r0 => Xe.pure.imm32(r0, lo), hge),
    hd_len, hfs, hok, hp, hstk, cs, hc,
    +dst => +hd => h4 => h5 => h12 => h13 => h14 => h15 => hc1 =>
      push_step.one(e, rs, xbytes, bits, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.imm32(dst, lo, o), Xe.pure.imm32(dst, lo)),
        Sx.Wasm.Value.i64{H.W64(0, lo)}, Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n), len.imm32(dst, lo),
        hd, h4, h5, h12, h13, h14, h15, hp, H.W64(0, lo), {==},
        Mc.step.imm32(e, rs, xbytes, bits, dst, lo, hd, cs, hc1)))

# Byte identity: Push.bytes for imm64/imm32 == Pure.bytes(Push.with(X.imm64/X.imm32))
def push_bytes.imm64.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, +lo: U32, +hi: U32, +r: Bs()) ->
  {Xe.Push.bytes.if(in_reg, ctx, d, +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Ob.Four(hi, s)))), r) ==
    K.app(Word(8n), Xe.pure.bs(o => Ob.Push.with.if(in_reg, ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), o),
      Xe.pure.push_with.if(in_reg, ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), +r0 => Xe.pure.imm64(r0, lo, hi))), r) : Bs()}:
  match in_reg:
    case True{}: {==}
    case False{}:
      +imm_bs = Xe.pure.bs(o => Ob.X.imm64(11, lo, hi, o), Xe.pure.imm64(11, lo, hi))
      +st_bs = Xe.pure.bs(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), Xe.pure.store_slot(ctx, d, Ob.R.r11()))
      +ethen = Xe.pure.bs.then(o => Ob.X.imm64(11, lo, hi, o), o => Ob.Store.slot(ctx, d, Ob.R.r11(), o),
        Xe.pure.imm64(11, lo, hi), Xe.pure.store_slot(ctx, d, Ob.R.r11()))
      %Equal.sym(Bs(), Xe.pure.bs(o => Ob.Push.with.if(False{}, ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), o),
          Xe.pure.push_with.if(False{}, ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), +r0 => Xe.pure.imm64(r0, lo, hi))),
        K.app(Word(8n), imm_bs, st_bs), ethen) :
        {By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(11)), By.Put(U32.add(184, Ob.Reg.lo(11)), Ob.Four(lo, Ob.Four(hi, Xe.Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), r))))) ==
         K.app(Word(8n), _, r) : Bs()}
      Equal.trans(Bs(),
        By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(11)), By.Put(U32.add(184, Ob.Reg.lo(11)), Ob.Four(lo, Ob.Four(hi, Xe.Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), r))))),
        K.app(Word(8n), imm_bs, K.app(Word(8n), st_bs, r)),
        K.app(Word(8n), K.app(Word(8n), imm_bs, st_bs), r),
        Equal.cong(Bs(), Bs(), z => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(11)), By.Put(U32.add(184, Ob.Reg.lo(11)), Ob.Four(lo, Ob.Four(hi, z)))),
          Xe.Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), r), K.app(Word(8n), st_bs, r),
          Xe.pure.bytes.of(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), Xe.pure.store_slot(ctx, d, Ob.R.r11()), r)),
        Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), imm_bs, st_bs), r), K.app(Word(8n), imm_bs, K.app(Word(8n), st_bs, r)),
          K.app.assoc(Word(8n), imm_bs, st_bs, r)))

def push_bytes.imm64(+ctx: Ob.Ctx, +d: U32, +lo: U32, +hi: U32, +r: Bs()) ->
  {Xe.Push.bytes(ctx, d, +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Ob.Four(hi, s)))), r) ==
    K.app(Word(8n), Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm64(r0, lo, hi, o1), +r0 => Xe.pure.imm64(r0, lo, hi))), r) : Bs()}:
  push_bytes.imm64.if(U32.is_lt(d, 8), ctx, d, lo, hi, r)

def rex_opt.imm32.app(+r0: U32, +lo: U32, +s: Bs()) ->
  {Xe.Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, s))) ==
    K.app(Word(8n), Xe.pure.bs(o1 => Ob.X.imm32(r0, lo, o1), Xe.pure.imm32(r0, lo)), s) : Bs()}:
  +e1 = Xe.pure.bytes.of(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, s)))
  +rex_bs = Xe.pure.bs(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r0)))
  +tail_bs = By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Nil{}))
  +ethen = Xe.pure.bs.then(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1),
    o1 => Ob.Out.u32(lo, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r0)), o1)),
    Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r0)),
    Xe.pure.then(o1 => Ob.Out.byte(U32.add(184, Ob.Reg.lo(r0)), o1), o1 => Ob.Out.u32(lo, o1),
      Xe.pure.byte(U32.add(184, Ob.Reg.lo(r0))), Xe.pure.u32(lo)))
  %Equal.sym(Bs(), Xe.pure.bs(o1 => Ob.X.imm32(r0, lo, o1), Xe.pure.imm32(r0, lo)), K.app(Word(8n), rex_bs, tail_bs), ethen) :
    {Xe.Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, s))) ==
     K.app(Word(8n), _, s) : Bs()}
  Equal.trans(Bs(),
    Xe.Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, s))),
    K.app(Word(8n), rex_bs, K.app(Word(8n), tail_bs, s)),
    K.app(Word(8n), K.app(Word(8n), rex_bs, tail_bs), s),
    e1,
    Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), rex_bs, tail_bs), s), K.app(Word(8n), rex_bs, K.app(Word(8n), tail_bs, s)),
      K.app.assoc(Word(8n), rex_bs, tail_bs, s)))

def push_bytes.imm32.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, +lo: U32, +r: Bs()) ->
  {Xe.Push.bytes.if(in_reg, ctx, d, +r0 => s => Xe.Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, s))), r) ==
    K.app(Word(8n), Xe.pure.bs(o => Ob.Push.with.if(in_reg, ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), o),
      Xe.pure.push_with.if(in_reg, ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), +r0 => Xe.pure.imm32(r0, lo))), r) : Bs()}:
  match in_reg:
    case True{}:
      rex_opt.imm32.app(Ob.Slot.reg(d), lo, r)
    case False{}:
      +imm_bs = Xe.pure.bs(o1 => Ob.X.imm32(11, lo, o1), Xe.pure.imm32(11, lo))
      +st_bs = Xe.pure.bs(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), Xe.pure.store_slot(ctx, d, Ob.R.r11()))
      +ethen = Xe.pure.bs.then(o1 => Ob.X.imm32(11, lo, o1), o => Ob.Store.slot(ctx, d, Ob.R.r11(), o),
        Xe.pure.imm32(11, lo), Xe.pure.store_slot(ctx, d, Ob.R.r11()))
      %Equal.sym(Bs(), Xe.pure.bs(o => Ob.Push.with.if(False{}, ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), o),
          Xe.pure.push_with.if(False{}, ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), +r0 => Xe.pure.imm32(r0, lo))),
        K.app(Word(8n), imm_bs, st_bs), ethen) :
        {Xe.Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(11), o1), By.Put(U32.add(184, Ob.Reg.lo(11)), Ob.Four(lo, Xe.Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), r)))) ==
         K.app(Word(8n), _, r) : Bs()}
      Equal.trans(Bs(),
        Xe.Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(11), o1), By.Put(U32.add(184, Ob.Reg.lo(11)), Ob.Four(lo, Xe.Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), r)))),
        K.app(Word(8n), imm_bs, Xe.Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), r)),
        K.app(Word(8n), K.app(Word(8n), imm_bs, st_bs), r),
        rex_opt.imm32.app(11, lo, Xe.Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), r)),
        Equal.trans(Bs(), K.app(Word(8n), imm_bs, Xe.Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), r)),
          K.app(Word(8n), imm_bs, K.app(Word(8n), st_bs, r)),
          K.app(Word(8n), K.app(Word(8n), imm_bs, st_bs), r),
          Equal.cong(Bs(), Bs(), z => K.app(Word(8n), imm_bs, z),
            Xe.Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), r), K.app(Word(8n), st_bs, r),
            Xe.pure.bytes.of(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), Xe.pure.store_slot(ctx, d, Ob.R.r11()), r)),
          Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), imm_bs, st_bs), r), K.app(Word(8n), imm_bs, K.app(Word(8n), st_bs, r)),
            K.app.assoc(Word(8n), imm_bs, st_bs, r))))

def push_bytes.imm32(+ctx: Ob.Ctx, +d: U32, +lo: U32, +r: Bs()) ->
  {Xe.Push.bytes(ctx, d, +r0 => s => Xe.Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, s))), r) ==
    K.app(Word(8n), Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.imm32(r0, lo, o1), +r0 => Xe.pure.imm32(r0, lo))), r) : Bs()}:
  push_bytes.imm32.if(U32.is_lt(d, 8), ctx, d, lo, r)

# 1E. get{i} (local_get)
def u32.is_zero.eq(+x: U32, hz: {U32.is_zero(x) == True{} : Bool}) -> {x == 0 : U32}:
  Q.eq.of(x, 0, hz)

def u32.to_nat.eq_zero(+x: U32, hz: {U32.is_zero(x) == True{} : Bool}) -> {U32.to_nat(x) == 0n : Nat}:
  Equal.cong(U32, Nat, z => U32.to_nat(z), x, 0, u32.is_zero.eq(x, hz))

def u32.to_nat.ge1.go(n: Nat, +x: U32, en: {U32.to_nat(x) == n : Nat}, hnz: {U32.is_zero(x) == False{} : Bool}) -> {Nat.is_le(1n, n) == True{} : Bool}:
  match n:
    case 0n:
      +ex: {x == 0 : U32} =
        Equal.trans(U32, x, U32.from_nat(U32.to_nat(x)), 0,
          Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, Op.u32.from_to_nat(x)),
          Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(x), 0n, en))
      K.ft({False{} == True{} : Bool}, (%ex : {U32.is_zero(_) == False{} : Bool}; hnz))
    case 1n+p:
      match p:
        case 0n: {==}
        case 1n+_: {==}

def u32.to_nat.ge1(+x: U32, hnz: {U32.is_zero(x) == False{} : Bool}) -> {Nat.is_le(1n, U32.to_nat(x)) == True{} : Bool}:
  u32.to_nat.ge1.go(U32.to_nat(x), x, {==}, hnz)

def u32.inc.to_nat(a: U32, hlt: {U32.is_lt(a, 4294967295) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a hlt:
    case U32{+wa} +h:
      Equal.trans(Nat, U32.to_nat(U32{Word.inc(32n, wa)}), N.to(32n, Word.inc(32n, wa)), 1n+U32.to_nat(U32{wa}),
        Op.u32.to_nat.bits(U32{Word.inc(32n, wa)}),
        Equal.trans(Nat, N.to(32n, Word.inc(32n, wa)), 1n+N.to(32n, wa), 1n+U32.to_nat(U32{wa}),
          Op.word.inc.to_nat(32n, wa, XMm.word.lt_ones.not_full(32n, wa, h)),
          Equal.cong(Nat, Nat, z => 1n+z, N.to(32n, wa), U32.to_nat(U32{wa}), Equal.sym(Nat, U32.to_nat(U32{wa}), N.to(32n, wa), Op.u32.to_nat.bits(U32{wa})))))

def nat.add_inc_sub1(+a: Nat, +b: Nat, hge1: {Nat.is_le(1n, b) == True{} : Bool}) ->
  {Nat.add(1n+a, Nat.sub(b, 1n)) == Nat.add(a, b) : Nat}:
  Equal.trans(Nat, 1n+Nat.add(a, Nat.sub(b, 1n)), Nat.add(a, 1n+Nat.sub(b, 1n)), Nat.add(a, b),
    Equal.sym(Nat, Nat.add(a, 1n+Nat.sub(b, 1n)), 1n+Nat.add(a, Nat.sub(b, 1n)), K.add.succ(a, Nat.sub(b, 1n))),
    Equal.cong(Nat, Nat, z => Nat.add(a, z), 1n+Nat.sub(b, 1n), b, K.le.sub(1n, b, hge1)))

def locals_rel.at.if(z: Bool, +xbytes: XM.Bytes, +rbp: Word(64n), +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +base: U32, +off: U32, +target: U32, +m: U32, +v: Sx.Wasm.Value, +ez: {U32.is_zero(off) == z : Bool},
  +hm_nc: {U32.is_lt(m, 4294967295) == True{} : Bool},
  +et: {U32.to_nat(target) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat},
  h_lt: {U32.is_lt(base, m) == True{} : Bool}, hf_r: Op.LocalsFit(U32.inc(base), rest, m),
  hl0: {St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(base))) == St.Val64(x) : Word(64n)},
  hl_r: Iv.LocalsRel(xbytes, rbp, U32.inc(base), rest),
  +hat: {Ex.Wasm.at.if(Sx.Wasm.Value, U32.is_zero(off), x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(off, 1))) == Some{v} : Maybe<&2, Sx.Wasm.Value>},
  rec: {U32.to_nat(target) == Nat.add(U32.to_nat(U32.inc(base)), U32.to_nat(U32.sub(off, 1))) : Nat} ->
    Op.LocalsFit(U32.inc(base), rest, m) -> Iv.LocalsRel(xbytes, rbp, U32.inc(base), rest) ->
    {Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(off, 1)) == Some{v} : Maybe<&2, Sx.Wasm.Value>} ->
    K.P2({U32.is_lt(target, m) == True{} : Bool}, {St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(target))) == St.Val64(v) : Word(64n)})) ->
  K.P2({U32.is_lt(target, m) == True{} : Bool},
       {St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(target))) == St.Val64(v) : Word(64n)}):
  match z:
    case True{}:
      +exv: {x == v : Sx.Wasm.Value} =
        K.some.inj(Sx.Wasm.Value, x, v,
          (%ez : {Ex.Wasm.at.if(Sx.Wasm.Value, _, x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(off, 1))) == Some{v} : Maybe<&2, Sx.Wasm.Value>}; hat))
      +etn: {U32.to_nat(target) == U32.to_nat(base) : Nat} =
        Equal.trans(Nat, U32.to_nat(target), Nat.add(U32.to_nat(base), 0n), U32.to_nat(base),
          (%u32.to_nat.eq_zero(off, ez) : {U32.to_nat(target) == Nat.add(U32.to_nat(base), _) : Nat}; et),
          K.add.zero(U32.to_nat(base)))
      +ea: {target == base : U32} =
        Equal.trans(U32, target, U32.from_nat(U32.to_nat(target)), base,
          Equal.sym(U32, U32.from_nat(U32.to_nat(target)), target, Op.u32.from_to_nat(target)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(target)), U32.from_nat(U32.to_nat(base)), base,
            Equal.cong(Nat, U32, q => U32.from_nat(q), U32.to_nat(target), U32.to_nat(base), etn),
            Op.u32.from_to_nat(base)))
      %Equal.sym(U32, target, base, ea) :
        K.P2({U32.is_lt(_, m) == True{} : Bool}, {St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(_))) == St.Val64(v) : Word(64n)})
      (h_lt, Equal.trans(Word(64n), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(base))), St.Val64(x), St.Val64(v), hl0, Equal.cong(Sx.Wasm.Value, Word(64n), w => St.Val64(w), x, v, exv)))
    case False{}:
      +hat_r: {Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(off, 1)) == Some{v} : Maybe<&2, Sx.Wasm.Value>} =
        (%ez : {Ex.Wasm.at.if(Sx.Wasm.Value, _, x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(off, 1))) == Some{v} : Maybe<&2, Sx.Wasm.Value>}; hat)
      +hge1 = u32.to_nat.ge1(off, ez)
      +einc = u32.inc.to_nat(base, Op.u32.lt_trans(base, m, 4294967295, h_lt, hm_nc))
      +esub = Op.u32.sub.to_nat(off, 1, hge1)
      +et2: {U32.to_nat(target) == Nat.add(U32.to_nat(U32.inc(base)), U32.to_nat(U32.sub(off, 1))) : Nat} =
        Equal.trans(Nat, U32.to_nat(target), Nat.add(U32.to_nat(base), U32.to_nat(off)), Nat.add(U32.to_nat(U32.inc(base)), U32.to_nat(U32.sub(off, 1))),
          et, Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(base)), U32.to_nat(U32.sub(off, 1))), Nat.add(U32.to_nat(base), U32.to_nat(off)),
            (%Equal.sym(Nat, U32.to_nat(U32.inc(base)), 1n+U32.to_nat(base), einc) : {Nat.add(_, U32.to_nat(U32.sub(off, 1))) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat};
             %Equal.sym(Nat, U32.to_nat(U32.sub(off, 1)), Nat.sub(U32.to_nat(off), 1n), esub) : {Nat.add(1n+U32.to_nat(base), _) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat};
             nat.add_inc_sub1(U32.to_nat(base), U32.to_nat(off), hge1))))
      rec(et2, hf_r, hl_r, hat_r)

def locals_rel.at(+xbytes: XM.Bytes, +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>, +base: U32, +off: U32, +target: U32, +m: U32,
  +v: Sx.Wasm.Value, +hm_nc: {U32.is_lt(m, 4294967295) == True{} : Bool},
  +et: {U32.to_nat(target) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat},
  hf: Op.LocalsFit(base, locs, m), hl: Iv.LocalsRel(xbytes, rbp, base, locs),
  +hat: {Ex.Wasm.at(Sx.Wasm.Value, locs, off) == Some{v} : Maybe<&2, Sx.Wasm.Value>}) ->
  K.P2({U32.is_lt(target, m) == True{} : Bool},
       {St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(target))) == St.Val64(v) : Word(64n)}):
  match locs:
    case Nil{}:
      K.none.some(Sx.Wasm.Value,
        K.P2({U32.is_lt(target, m) == True{} : Bool},
             {St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(target))) == St.Val64(v) : Word(64n)}), v, hat)
    case Con{+x, +rest}:
      (h_lt, hf_r) = hf
      (hl0, hl_r) = hl
      locals_rel.at.if(U32.is_zero(off), xbytes, rbp, x, rest, base, off, target, m, v, {==}, hm_nc, et, h_lt, hf_r, hl0, hl_r, hat,
        et2 => hf2 => hl2 => hat2 => locals_rel.at(xbytes, rbp, rest, U32.inc(base), U32.sub(off, 1), target, m, v, hm_nc, et2, hf2, hl2, hat2))

def u32.ge.to_le(a: U32, b: U32, h: {U32.is_ge(a, b) == True{} : Bool}) -> {U32.is_le(b, a) == True{} : Bool}:
  match a b h:
    case U32{+wa} U32{+wb} +h0:
      %Equal.sym(Cmp, Word.cmp(32n, wb, wa), XMm.cmp.flip(Word.cmp(32n, wa, wb)), XMm.cmp.swap(32n, wb, wa)) : {Cmp.is_le(_) == True{} : Bool}
      %Equal.sym(Bool, Cmp.is_le(XMm.cmp.flip(Word.cmp(32n, wa, wb))), Cmp.is_ge(Word.cmp(32n, wa, wb)), XMm.cmp.is_le.flip(Word.cmp(32n, wa, wb))) : {_ == True{} : Bool}
      h0

def local.slot.range(+rbp: Word(64n), +i: U32,
  +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, hle: {XW.U64.le_u(rbp, XEl.Stack.rsp()) == True{} : Bool}) ->
  Iv.StackRange(Iv.SlotAddr(rbp, Ob.Local.slot(i))):
  +h28673 = Op.slot_addr.hi_ge(rbp, Ob.Local.slot(i), hhi)
  +h28672 = Op.u32.le.to_ge(St.Hi(Iv.SlotAddr(rbp, Ob.Local.slot(i))), 28672,
    Op.u32.le.trans(28672, 28673, St.Hi(Iv.SlotAddr(rbp, Ob.Local.slot(i))), {==},
      u32.ge.to_le(St.Hi(Iv.SlotAddr(rbp, Ob.Local.slot(i))), 28673, h28673)))
  (h28672,
   Iv.cmp.trans.le(64n, Iv.SlotAddr(rbp, Ob.Local.slot(i)), rbp, XEl.Stack.rsp(),
     Op.slot_addr.le_rbp(rbp, Ob.Local.slot(i), hhi), hle))

def load_rbp.steps.ge1.go(b: Bool) -> {Nat.is_ge(Bool.pick(Nat, b, 1n, 2n), 1n) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def load_rbp.steps.ge1(+slot: U32) -> {Nat.is_ge(Mc.LoadRbp.steps(slot), 1n) == True{} : Bool}:
  load_rbp.steps.ge1.go(U32.is_lt(slot, 268435456))

def step.instr.get(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +i: U32, +locs: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>,
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hm_nc: {U32.is_lt(Op.Ctx.m(ctx), 4294967295) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, d),
  +hf_loc: Op.LocalsFit(0, locs, Op.Ctx.m(ctx)),
  +hl_loc: Iv.LocalsRel(xbytes, rbp, 0, locs),
  +hat: {Ex.Wasm.at(Sx.Wasm.Value, locs, i) == Some{v} : Maybe<&2, Sx.Wasm.Value>},
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), o),
    Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), +r0 => Xe.pure.load_rbp(r0, Ob.Local.slot(i)))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), +r0 => Xe.pure.load_rbp(r0, Ob.Local.slot(i)))),
    Con{v, stk}):
  (_, (+hhi, (+hle, _))) = hfs
  (_, (+erbp, _)) = hp
  +ev_loc: {St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(i))) == St.Val64(v) : Word(64n)} =
    Op.p2.snd({U32.is_lt(i, Op.Ctx.m(ctx)) == True{} : Bool},
      {St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(i))) == St.Val64(v) : Word(64n)},
      locals_rel.at(xbytes, rbp, locs, 0, i, i, Op.Ctx.m(ctx), v, hm_nc, {==}, hf_loc, hl_loc, hat))
  +hcan: {XM.Vmas.can(Mc.Env.vmas(e), Iv.SlotAddr(XE.Regs.get(rs, 5), Ob.Local.slot(i)), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {XM.Vmas.can(Mc.Env.vmas(e), Iv.SlotAddr(_, Ob.Local.slot(i)), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
     Op.vmas.can.stack(e, Iv.SlotAddr(rbp, Ob.Local.slot(i)), 8, True{}, False{}, local.slot.range(rbp, i, hhi, hle), {==}))
  step.push_with(e, rs, xbytes, bits, ctx, d, rsp, rbp, v, stk,
    +r0 => Xe.pure.bs(o => Ob.X.load_rbp(r0, Ob.Local.slot(i), o), Xe.pure.load_rbp(r0, Ob.Local.slot(i))),
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), +r0 => Xe.pure.load_rbp(r0, Ob.Local.slot(i)))),
    hlt => pure.push_with.t(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), +r0 => Xe.pure.load_rbp(r0, Ob.Local.slot(i)), hlt),
    hge => pure.push_with.f(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), +r0 => Xe.pure.load_rbp(r0, Ob.Local.slot(i)), hge),
    hd_len, hfs, hok, hp, hstk, cs, hc,
    +dst => +hd => +h4 => +h5 => h12 => h13 => h14 => h15 => hc1 =>
      +sl = Ob.Local.slot(i)
      +bs_lr = Xe.pure.bs(o => Ob.X.load_rbp(dst, sl, o), Xe.pure.load_rbp(dst, sl))
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_lr)))
      +val = St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), sl))
      +rs_t = XE.Regs.set(XE.Regs.set_rip(rs, rip1), dst, val)
      +ers: {Mc.LoadRbp.regs(rs, xbytes, dst, sl) == rs_t : XE.Regs} =
        (%Equal.sym(Nat, List.length(&2, Word(8n), bs_lr), Mc.LoadRbp.len(sl), Op.len.load_rbp(dst, sl)) :
          {Mc.LoadRbp.regs(rs, xbytes, dst, sl) == XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_))), dst, val) : XE.Regs};
         Op.load_rbp.regs.eq.if(U32.is_lt(sl, 268435456), rs, xbytes, dst, sl, {==}, hd))
      +hs: XSt.Steps(Mc.LoadRbp.steps(sl), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs_t, xbytes, bits)) =
        (%ers : XSt.Steps(Mc.LoadRbp.steps(sl), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, _, xbytes, bits));
         Mc.step.load_rbp(e, rs, xbytes, bits, dst, sl, hd, h4, h5, hcan, cs, hc1))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      (Mc.LoadRbp.steps(sl), (rs_t,
        (load_rbp.steps.ge1(sl), (Op.load_rbp.steps.le2.go(U32.is_lt(sl, 268435456)), (hs,
        (Equal.trans(Word(64n), XE.Regs.rip(rs_t), XE.Regs.rip(rs1), rip1, St.regs.rip.set(rs1, dst, val, hd), Mc.regs.rip.set_rip(rs, rip1)),
        (Iv.pinned.set_reg_other(rs1, rsp, rbp, dst, val, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), hd, h4, h5, h12, h13, h14, h15),
        (Equal.trans(Word(64n), XE.Regs.get(rs_t, dst), val, St.Val64(v), St.regs.get.set.eq(rs1, dst, val, hd),
           (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {St.Bytes.load64(xbytes, Iv.SlotAddr(_, sl)) == St.Val64(v) : Word(64n)}; ev_loc)),
         Op.slot_regs_ex.of_set(rs, rs1, dst, val, hd, Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs))))))))))))

# 1F. reg{i} (global_get, i < 8)
def u32.lt8.elim.bits(-P: U32 -> Type, b0: Bool, b1: Bool, b2: Bool,
  p0: P(0), p1: P(1), p2: P(2), p3: P(3), p4: P(4), p5: P(5), p6: P(6), p7: P(7)) ->
  P(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}}):
  match b0 b1 b2:
    case False{} False{} False{}: p0
    case True{} False{} False{}: p1
    case False{} True{} False{}: p2
    case True{} True{} False{}: p3
    case False{} False{} True{}: p4
    case True{} False{} True{}: p5
    case False{} True{} True{}: p6
    case True{} True{} True{}: p7

def u32.lt8.elim(P: U32 -> Type, +i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool},
  p0: P(0), p1: P(1), p2: P(2), p3: P(3), p4: P(4), p5: P(5), p6: P(6), p7: P(7)) -> P(i):
  St.slot8.elim(P, i, hi, b0 => b1 => b2 => u32.lt8.elim.bits(P, b0, b1, b2, p0, p1, p2, p3, p4, p5, p6, p7))

def data.r15_addr(+i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}) ->
  {Word.add(64n, St.Data.va(), XW.U64.sext32(H.bits(U32.shln(i, 3n)))) == H.W64(256, U32.shln(i, 3n)) : Word(64n)}:
  u32.lt8.elim(x => {Word.add(64n, St.Data.va(), XW.U64.sext32(H.bits(U32.shln(x, 3n)))) == H.W64(256, U32.shln(x, 3n)) : Word(64n)}, i, hi,
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def data.r15_can(e: Mc.Env, +i: U32, +nr: Bool, +nw: Bool,
  hi: {U32.is_lt(i, 8) == True{} : Bool}, +hbss: {U32.is_le(64, Mc.Env.bss(e)) == True{} : Bool}) ->
  {XM.Vmas.can(Mc.Env.vmas(e), H.W64(256, U32.shln(i, 3n)), XW.U64.from_nat(8n), nr, nw, False{}) == True{} : Bool}:
  match e:
    case Mc.Env{+bss, +lo, +hi_c, _, +batch, +p0, +p1, _, _, _, _, _, _, _, _}:
      u32.lt8.elim(x => {XM.Vmas.can(XMm.Vmas.of(batch, p0, p1, bss, lo, hi_c), H.W64(256, U32.shln(x, 3n)), XW.U64.from_nat(8n), nr, nw, False{}) == True{} : Bool}, i, hi,
        XMm.vmas.can.data(batch, p0, p1, bss, lo, hi_c, 0, 8, nr, nw, {==}, Op.u32.le.trans(8, 64, bss, {==}, hbss)),
        XMm.vmas.can.data(batch, p0, p1, bss, lo, hi_c, 8, 8, nr, nw, {==}, Op.u32.le.trans(16, 64, bss, {==}, hbss)),
        XMm.vmas.can.data(batch, p0, p1, bss, lo, hi_c, 16, 8, nr, nw, {==}, Op.u32.le.trans(24, 64, bss, {==}, hbss)),
        XMm.vmas.can.data(batch, p0, p1, bss, lo, hi_c, 24, 8, nr, nw, {==}, Op.u32.le.trans(32, 64, bss, {==}, hbss)),
        XMm.vmas.can.data(batch, p0, p1, bss, lo, hi_c, 32, 8, nr, nw, {==}, Op.u32.le.trans(40, 64, bss, {==}, hbss)),
        XMm.vmas.can.data(batch, p0, p1, bss, lo, hi_c, 40, 8, nr, nw, {==}, Op.u32.le.trans(48, 64, bss, {==}, hbss)),
        XMm.vmas.can.data(batch, p0, p1, bss, lo, hi_c, 48, 8, nr, nw, {==}, Op.u32.le.trans(56, 64, bss, {==}, hbss)),
        XMm.vmas.can.data(batch, p0, p1, bss, lo, hi_c, 56, 8, nr, nw, {==}, hbss))

def glob_rel.at(+xbytes: XM.Bytes, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  +i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}, hg: Iv.GlobRel(xbytes, gls, p0, p1, nf, argc)) ->
  {St.Bytes.load64(xbytes, H.W64(256, U32.shln(i, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, i)) : Word(64n)}:
  (g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, _)))))))) = hg
  u32.lt8.elim(x => {St.Bytes.load64(xbytes, H.W64(256, U32.shln(x, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, x)) : Word(64n)}, i, hi,
    g0, g1, g2, g3, g4, g5, g6, g7)

def step.instr.reg(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +rsp: Word(64n), +rbp: Word(64n),
  +i: U32, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>,
  +hi8: {U32.is_lt(i, 8) == True{} : Bool}, +hbss: {U32.is_le(64, Mc.Env.bss(e)) == True{} : Bool},
  +hd_len: {U32.to_nat(d) == List.length(&2, Sx.Wasm.Value, stk) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, d),
  +hg: Iv.GlobRel(xbytes, gls, p0, p1, nf, argc),
  +hat: {Ex.Wasm.at(Sx.Wasm.Value, gls, i) == Some{v} : Maybe<&2, Sx.Wasm.Value>},
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), o),
    Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), +r0 => Xe.pure.load_base(r0, Ob.R.r15(), U32.shln(i, 3n)))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), +r0 => Xe.pure.load_base(r0, Ob.R.r15(), U32.shln(i, 3n)))),
    Con{v, stk}):
  (_, (_, (_, (_, (_, +er15))))) = hp
  +disp = U32.shln(i, 3n)
  +eaddr: {Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))) == H.W64(256, disp) : Word(64n)} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs, 15), St.Data.va(), er15) : {Word.add(64n, _, XW.U64.sext32(H.bits(disp))) == H.W64(256, disp) : Word(64n)};
     data.r15_addr(i, hi8))
  +hcan: {XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))), H.W64(256, disp), eaddr) :
      {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
     data.r15_can(e, i, True{}, False{}, hi8, hbss))
  +ev_gl: {St.Bytes.load64(xbytes, Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp)))) == St.Val64(v) : Word(64n)} =
    Equal.trans(Word(64n), St.Bytes.load64(xbytes, Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp)))),
      St.Bytes.load64(xbytes, H.W64(256, disp)), St.Val64(v),
      Equal.cong(Word(64n), Word(64n), a => St.Bytes.load64(xbytes, a), Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))), H.W64(256, disp), eaddr),
      Equal.trans(Word(64n), St.Bytes.load64(xbytes, H.W64(256, disp)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, i)), St.Val64(v),
        glob_rel.at(xbytes, gls, p0, p1, nf, argc, i, hi8, hg),
        Equal.cong(Maybe<&2, Sx.Wasm.Value>, Word(64n), z => Iv.Val64.opt(z), Ex.Wasm.at(Sx.Wasm.Value, gls, i), Some{v}, hat)))
  step.push_with(e, rs, xbytes, bits, ctx, d, rsp, rbp, v, stk,
    +r0 => Xe.pure.bs(o => Ob.X.load_base(r0, Ob.R.r15(), disp, o), Xe.pure.load_base(r0, Ob.R.r15(), disp)),
    Xe.pure.bs(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), disp, o1), o),
      Xe.pure.push_with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), disp, o1), +r0 => Xe.pure.load_base(r0, Ob.R.r15(), disp))),
    hlt => pure.push_with.t(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), disp, o1), +r0 => Xe.pure.load_base(r0, Ob.R.r15(), disp), hlt),
    hge => pure.push_with.f(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), disp, o1), +r0 => Xe.pure.load_base(r0, Ob.R.r15(), disp), hge),
    hd_len, hfs, hok, hp, hstk, cs, hc,
    +dst => +hd => h4 => h5 => h12 => h13 => h14 => h15 => hc1 =>
      push_step.one(e, rs, xbytes, bits, rsp, rbp, dst, Xe.pure.bs(o => Ob.X.load_base(dst, Ob.R.r15(), disp, o), Xe.pure.load_base(dst, Ob.R.r15(), disp)),
        v, 7n, {==}, hd, h4, h5, h12, h13, h14, h15, hp,
        St.Bytes.load64(xbytes, Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp)))), ev_gl,
        Mc.step.load_r15(e, rs, xbytes, bits, dst, disp, hd, hcan, cs, hc1)))

# 2. Local & global stores (set, tee, reg_set)
# --------------------------------------------

def cmp.is_eq.flip(c: Cmp) -> {Cmp.is_eq(XMm.cmp.flip(c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def u64.eq.sym_false(+a: Word(64n), +b: Word(64n), h: {XW.U64.eq(a, b) == False{} : Bool}) -> {XW.U64.eq(b, a) == False{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, b, a), XMm.cmp.flip(Word.cmp(64n, a, b)), XMm.cmp.swap(64n, b, a)) : {Cmp.is_eq(_) == False{} : Bool}
  %Equal.sym(Bool, Cmp.is_eq(XMm.cmp.flip(Word.cmp(64n, a, b))), Cmp.is_eq(Word.cmp(64n, a, b)), cmp.is_eq.flip(Word.cmp(64n, a, b))) : {_ == False{} : Bool}
  h

def slot_addr.ne_of_lt(+rbp: Word(64n), +s1: U32, +s2: U32,
  +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  hlt: {U32.is_lt(s1, s2) == True{} : Bool}) ->
  {XW.U64.eq(Iv.SlotAddr(rbp, s1), Iv.SlotAddr(rbp, s2)) == False{} : Bool}:
  u64.eq.sym_false(Iv.SlotAddr(rbp, s2), Iv.SlotAddr(rbp, s1),
    Op.u64.lt.ne_false(Iv.SlotAddr(rbp, s2), Iv.SlotAddr(rbp, s1), Op.slot_addr.lt_of_gt(rbp, s1, s2, hhi, hlt)))

def locals_rel.store64_gt(+xbytes: XM.Bytes, +rbp: Word(64n), +t: U32, +w: Word(64n),
  locs: List<&2, Sx.Wasm.Value>, +i: U32, +m: U32,
  +ha: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, +hm_nc: {U32.is_lt(m, 4294967295) == True{} : Bool},
  hf: Op.LocalsFit(i, locs, m), hl: Iv.LocalsRel(xbytes, rbp, i, locs),
  +hlt_ti: {U32.is_lt(t, i) == True{} : Bool}) ->
  Iv.LocalsRel(St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(t)), w), rbp, i, locs):
  match locs:
    case Nil{}: Unit{}
    case Con{+x, +rest}:
      (+h_lt, hf_r) = hf
      (hl0, hl_r) = hl
      +hlt_sl: {U32.is_lt(Ob.Local.slot(t), Ob.Local.slot(i)) == True{} : Bool} =
        XMm.u32.lt.inc_lt(t, i, hlt_ti, Op.u32.lt_trans(i, m, 4294967295, h_lt, hm_nc))
      +hne: {XW.U64.eq(Iv.SlotAddr(rbp, Ob.Local.slot(t)), Iv.SlotAddr(rbp, Ob.Local.slot(i))) == False{} : Bool} =
        slot_addr.ne_of_lt(rbp, Ob.Local.slot(t), Ob.Local.slot(i), hhi, hlt_sl)
      (Equal.trans(Word(64n),
         St.Bytes.load64(St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(t)), w), Iv.SlotAddr(rbp, Ob.Local.slot(i))),
         St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(i))), St.Val64(x),
         St.load64.store64.ne_aligned(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(t)), Iv.SlotAddr(rbp, Ob.Local.slot(i)), w,
           Iv.slot_addr.aligned8(rbp, Ob.Local.slot(t), ha), Iv.slot_addr.aligned8(rbp, Ob.Local.slot(i), ha), hne), hl0),
       locals_rel.store64_gt(xbytes, rbp, t, w, rest, U32.inc(i), m, ha, hhi, hm_nc, hf_r, hl_r,
         Op.u32.lt_trans(t, i, U32.inc(i), hlt_ti, Op.u32.lt_inc(i, Op.u32.lt_trans(i, m, 4294967295, h_lt, hm_nc)))))

def u32.lt.of_nat(+a: U32, +b: U32, hlt: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  %Op.u32.from_to_nat(a) : {U32.is_lt(_, b) == True{} : Bool}
  Op.u32.from_nat.lt_u32(U32.to_nat(a), b, hlt)

def nat.lt_add_ge1(a: Nat, b: Nat, hge1: {Nat.is_le(1n, b) == True{} : Bool}) ->
  {Nat.is_lt(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      match b hge1:
        case 0n h: K.ff({False{} == True{} : Bool}, h)
        case 1n+_ _: {==}
    case 1n+ap:
      nat.lt_add_ge1(ap, b, hge1)

def locals_rel.put.if(z: Bool, +xbytes: XM.Bytes, +rbp: Word(64n), +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +base: U32, +off: U32, +target: U32, +m: U32, +v: Sx.Wasm.Value, +ez: {U32.is_zero(off) == z : Bool},
  +ha: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hm_nc: {U32.is_lt(m, 4294967295) == True{} : Bool},
  +et: {U32.to_nat(target) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat},
  h_lt: {U32.is_lt(base, m) == True{} : Bool}, hf_r: Op.LocalsFit(U32.inc(base), rest, m),
  hl0: {St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(base))) == St.Val64(x) : Word(64n)},
  hl_r: Iv.LocalsRel(xbytes, rbp, U32.inc(base), rest),
  +hlt_target: {U32.is_lt(target, m) == True{} : Bool},
  rec: {U32.to_nat(target) == Nat.add(U32.to_nat(U32.inc(base)), U32.to_nat(U32.sub(off, 1))) : Nat} ->
    Op.LocalsFit(U32.inc(base), rest, m) -> Iv.LocalsRel(xbytes, rbp, U32.inc(base), rest) ->
    Iv.LocalsRel(St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(target)), St.Val64(v)), rbp, U32.inc(base), Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(off, 1), v))) ->
  Iv.LocalsRel(St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(target)), St.Val64(v)), rbp, base,
    Ex.Wasm.put.if(Sx.Wasm.Value, U32.is_zero(off), x, v, rest, u => Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(off, 1), v))):
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(off), True{}, ez) :
        Iv.LocalsRel(St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(target)), St.Val64(v)), rbp, base,
          Ex.Wasm.put.if(Sx.Wasm.Value, _, x, v, rest, u => Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(off, 1), v)))
      +etn: {U32.to_nat(target) == U32.to_nat(base) : Nat} =
        Equal.trans(Nat, U32.to_nat(target), Nat.add(U32.to_nat(base), 0n), U32.to_nat(base),
          (%u32.to_nat.eq_zero(off, ez) : {U32.to_nat(target) == Nat.add(U32.to_nat(base), _) : Nat}; et),
          K.add.zero(U32.to_nat(base)))
      +ea: {target == base : U32} =
        Equal.trans(U32, target, U32.from_nat(U32.to_nat(target)), base,
          Equal.sym(U32, U32.from_nat(U32.to_nat(target)), target, Op.u32.from_to_nat(target)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(target)), U32.from_nat(U32.to_nat(base)), base,
            Equal.cong(Nat, U32, q => U32.from_nat(q), U32.to_nat(target), U32.to_nat(base), etn),
            Op.u32.from_to_nat(base)))
      %Equal.sym(U32, target, base, ea) :
        Iv.LocalsRel(St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(_)), St.Val64(v)), rbp, base, Con{v, rest})
      (St.load64.store64.eq(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(base)), St.Val64(v)),
       locals_rel.store64_gt(xbytes, rbp, base, St.Val64(v), rest, U32.inc(base), m, ha, hhi, hm_nc, hf_r, hl_r,
         Op.u32.lt_inc(base, Op.u32.lt_trans(base, m, 4294967295, h_lt, hm_nc))))
    case False{}:
      %Equal.sym(Bool, U32.is_zero(off), False{}, ez) :
        Iv.LocalsRel(St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(target)), St.Val64(v)), rbp, base,
          Ex.Wasm.put.if(Sx.Wasm.Value, _, x, v, rest, u => Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(off, 1), v)))
      +hge1 = u32.to_nat.ge1(off, ez)
      +hlt_bt_n: {Nat.is_lt(U32.to_nat(base), U32.to_nat(target)) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(target), Nat.add(U32.to_nat(base), U32.to_nat(off)), et) : {Nat.is_lt(U32.to_nat(base), _) == True{} : Bool};
         nat.lt_add_ge1(U32.to_nat(base), U32.to_nat(off), hge1))
      +hlt_bt: {U32.is_lt(base, target) == True{} : Bool} = u32.lt.of_nat(base, target, hlt_bt_n)
      +hlt_sl: {U32.is_lt(Ob.Local.slot(base), Ob.Local.slot(target)) == True{} : Bool} =
        XMm.u32.lt.inc_lt(base, target, hlt_bt, Op.u32.lt_trans(target, m, 4294967295, hlt_target, hm_nc))
      +hne: {XW.U64.eq(Iv.SlotAddr(rbp, Ob.Local.slot(target)), Iv.SlotAddr(rbp, Ob.Local.slot(base))) == False{} : Bool} =
        u64.eq.sym_false(Iv.SlotAddr(rbp, Ob.Local.slot(base)), Iv.SlotAddr(rbp, Ob.Local.slot(target)),
          slot_addr.ne_of_lt(rbp, Ob.Local.slot(base), Ob.Local.slot(target), hhi, hlt_sl))
      +einc = u32.inc.to_nat(base, Op.u32.lt_trans(base, m, 4294967295, h_lt, hm_nc))
      +esub = Op.u32.sub.to_nat(off, 1, hge1)
      +et2: {U32.to_nat(target) == Nat.add(U32.to_nat(U32.inc(base)), U32.to_nat(U32.sub(off, 1))) : Nat} =
        Equal.trans(Nat, U32.to_nat(target), Nat.add(U32.to_nat(base), U32.to_nat(off)), Nat.add(U32.to_nat(U32.inc(base)), U32.to_nat(U32.sub(off, 1))),
          et, Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(base)), U32.to_nat(U32.sub(off, 1))), Nat.add(U32.to_nat(base), U32.to_nat(off)),
            (%Equal.sym(Nat, U32.to_nat(U32.inc(base)), 1n+U32.to_nat(base), einc) : {Nat.add(_, U32.to_nat(U32.sub(off, 1))) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat};
             %Equal.sym(Nat, U32.to_nat(U32.sub(off, 1)), Nat.sub(U32.to_nat(off), 1n), esub) : {Nat.add(1n+U32.to_nat(base), _) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat};
             nat.add_inc_sub1(U32.to_nat(base), U32.to_nat(off), hge1))))
      (Equal.trans(Word(64n),
         St.Bytes.load64(St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(target)), St.Val64(v)), Iv.SlotAddr(rbp, Ob.Local.slot(base))),
         St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(base))), St.Val64(x),
         St.load64.store64.ne_aligned(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(target)), Iv.SlotAddr(rbp, Ob.Local.slot(base)), St.Val64(v),
           Iv.slot_addr.aligned8(rbp, Ob.Local.slot(target), ha), Iv.slot_addr.aligned8(rbp, Ob.Local.slot(base), ha), hne), hl0),
       rec(et2, hf_r, hl_r))

def locals_rel.put(+xbytes: XM.Bytes, +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>, +base: U32, +off: U32, +target: U32, +m: U32,
  +v: Sx.Wasm.Value, +ha: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hm_nc: {U32.is_lt(m, 4294967295) == True{} : Bool},
  +et: {U32.to_nat(target) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat},
  hf: Op.LocalsFit(base, locs, m), hl: Iv.LocalsRel(xbytes, rbp, base, locs),
  +hlt_target: {U32.is_lt(target, m) == True{} : Bool}) ->
  Iv.LocalsRel(St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(target)), St.Val64(v)), rbp, base, Ex.Wasm.put(Sx.Wasm.Value, locs, off, v)):
  match locs:
    case Nil{}: Unit{}
    case Con{+x, +rest}:
      (h_lt, hf_r) = hf
      (hl0, hl_r) = hl
      locals_rel.put.if(U32.is_zero(off), xbytes, rbp, x, rest, base, off, target, m, v, {==}, ha, hhi, hm_nc, et, h_lt, hf_r, hl0, hl_r, hlt_target,
        et2 => hf2 => hl2 => locals_rel.put(xbytes, rbp, rest, U32.inc(base), U32.sub(off, 1), target, m, v, ha, hhi, hm_nc, et2, hf2, hl2, hlt_target))

# Storing to a local slot (<= m) preserves StackRel (all spill slots are >= m + 1)
def slot_val.store_local.if(lt8: Bool, +rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +i: U32, +w: Word(64n), +d: U32, +j: U32, +hlt: {U32.is_lt(j, 8) == lt8 : Bool},
  +ha: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hi_lt_m: {U32.is_lt(i, Op.Ctx.m(ctx)) == True{} : Bool}, +hm_nc: {U32.is_lt(Op.Ctx.m(ctx), 4294967295) == True{} : Bool},
  +hjd: {U32.is_lt(j, d) == True{} : Bool}, +hsf: Op.SpillsFit(ctx, d)) ->
  {Iv.SlotVal(rs, St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(i)), w), rbp, ctx, j) == Iv.SlotVal(rs, xbytes, rbp, ctx, j) : Word(64n)}:
  match lt8:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(j, 8), True{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(j)), St.Bytes.load64(St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(i)), w), Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(j)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)))) : Word(64n)}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_lt(j, 8), False{}, hlt) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(j)), St.Bytes.load64(St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(i)), w), Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(j)), St.Bytes.load64(xbytes, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)))) : Word(64n)}
      +hok = Op.spills_fit.slot(ctx, d, j, hjd, hsf)
      +hok_f: K.P2({H.carry(Op.Ctx.m(ctx), U32.sub(j, 8)) == False{} : Bool},
               K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(j, 8)), 4294967295) == True{} : Bool},
                    {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool})) =
        (%hlt :
          Bool.pick(Data, _, Unit, K.P2({H.carry(Op.Ctx.m(ctx), U32.sub(j, 8)) == False{} : Bool},
            K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(j, 8)), 4294967295) == True{} : Bool},
                 {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool}))); hok)
      +hnc = Op.p2.fst({H.carry(Op.Ctx.m(ctx), U32.sub(j, 8)) == False{} : Bool},
        K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(j, 8)), 4294967295) == True{} : Bool},
             {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool}), hok_f)
      +hlt_max = Op.p2.fst({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(j, 8)), 4294967295) == True{} : Bool},
        {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool},
        Op.p2.snd({H.carry(Op.Ctx.m(ctx), U32.sub(j, 8)) == False{} : Bool},
          K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), U32.sub(j, 8)), 4294967295) == True{} : Bool},
               {U32.is_le(Ob.Spill.slot(ctx, j), Ob.Frame.slots(ctx)) == True{} : Bool}), hok_f))
      +hlt_sl: {U32.is_lt(Ob.Local.slot(i), Ob.Spill.slot(ctx, j)) == True{} : Bool} =
        Op.u32.lt_le_lt(Ob.Local.slot(i), U32.inc(Op.Ctx.m(ctx)), Ob.Spill.slot(ctx, j),
          XMm.u32.lt.inc_lt(i, Op.Ctx.m(ctx), hi_lt_m, hm_nc),
          Op.spill_slot.ge_m1(ctx, j, hnc, hlt_max))
      +hne: {XW.U64.eq(Iv.SlotAddr(rbp, Ob.Local.slot(i)), Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j))) == False{} : Bool} =
        slot_addr.ne_of_lt(rbp, Ob.Local.slot(i), Ob.Spill.slot(ctx, j), hhi, hlt_sl)
      St.load64.store64.ne_aligned(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(i)), Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, j)), w,
        Iv.slot_addr.aligned8(rbp, Ob.Local.slot(i), ha), Iv.slot_addr.aligned8(rbp, Ob.Spill.slot(ctx, j), ha), hne)

def stack_rel.store_local(+rs: XE.Regs, +xbytes: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx,
  +i: U32, +w: Word(64n), +d: U32, stk: List<&2, Sx.Wasm.Value>,
  +ha: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hi_lt_m: {U32.is_lt(i, Op.Ctx.m(ctx)) == True{} : Bool}, +hm_nc: {U32.is_lt(Op.Ctx.m(ctx), 4294967295) == True{} : Bool},
  +hsf: Op.SpillsFit(ctx, d), +hlen: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(d)) == True{} : Bool},
  hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk)) ->
  Iv.StackRel(rs, St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(i)), w), rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{+v, +rest}:
      (hv, hr) = hstk
      +j = U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))
      +hjd: {U32.is_lt(j, d) == True{} : Bool} = Op.u32.from_nat.lt_u32(List.length(&2, Sx.Wasm.Value, rest), d, Op.nat.le_succ.lt(List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(d), hlen))
      (Equal.trans(Word(64n), Iv.SlotVal(rs, St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, Ob.Local.slot(i)), w), rbp, ctx, j),
         Iv.SlotVal(rs, xbytes, rbp, ctx, j), St.Val64(v),
         slot_val.store_local.if(U32.is_lt(j, 8), rs, xbytes, rbp, ctx, i, w, d, j, {==}, ha, hhi, hi_lt_m, hm_nc, hjd, hsf), hv),
       stack_rel.store_local(rs, xbytes, rbp, ctx, i, w, d, rest, ha, hhi, hi_lt_m, hm_nc, hsf,
         K.le.trans(List.length(&2, Sx.Wasm.Value, rest), 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(d), K.le.succ(List.length(&2, Sx.Wasm.Value, rest), List.length(&2, Sx.Wasm.Value, rest), K.le.refl(List.length(&2, Sx.Wasm.Value, rest))), hlen), hr))

def store_rbp.steps.ge1.go(b: Bool) -> {Nat.is_ge(Bool.pick(Nat, b, 1n, 2n), 1n) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def store_rbp.steps.ge1(+slot: U32) -> {Nat.is_ge(Mc.StoreRbp.steps(slot), 1n) == True{} : Bool}:
  store_rbp.steps.ge1.go(U32.is_lt(slot, 268435456))

def StoreLocalOk(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs: Bs(), +i: U32,
  +locs: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 4n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2(Op.BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, 1)),
    K.P2(Iv.LocalsRel(xb2, rbp, 0, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)),
         Iv.StackRel(rs2, xb2, rbp, ctx, stk))))))))>>>

def u32.le_one_of_nat(x: U32, h: {Nat.is_le(1n, U32.to_nat(x)) == True{} : Bool}) -> {U32.is_le(1, x) == True{} : Bool}:
  match x h:
    case U32{+w} h0:
      %Equal.sym(Cmp, Word.cmp(32n, H.bits(1), w), Nat.cmp(1n, Word.to_nat(32n, w)), Q.cmp.to(32n, H.bits(1), w)) : {Cmp.is_le(_) == True{} : Bool}
      h0

def local_slot.le_one(+i: U32, +m: U32, hi_lt_m: {U32.is_lt(i, m) == True{} : Bool},
  hm_nc: {U32.is_lt(m, 4294967295) == True{} : Bool}) ->
  {U32.is_le(1, Ob.Local.slot(i)) == True{} : Bool}:
  +hi_max = Q.lt.trans(i, m, 4294967295, hi_lt_m, hm_nc)
  +es = u32.inc.to_nat(i, hi_max)
  +h1: {Nat.is_le(1n, U32.to_nat(U32.inc(i))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+U32.to_nat(i), es) : {Nat.is_le(1n, _) == True{} : Bool}; K.le.of_zero(U32.to_nat(i)))
  u32.le_one_of_nat(U32.inc(i), h1)

def store_local.core(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +src: U32, +i: U32, +rsp: Word(64n), +rbp: Word(64n),
  +locs: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>,
  +hs: {U32.is_lt(src, 16) == True{} : Bool},
  +ev: {XE.Regs.get(rs, src) == St.Val64(v) : Word(64n)},
  +hi_lt_m: {U32.is_lt(i, Op.Ctx.m(ctx)) == True{} : Bool}, +hm_nc: {U32.is_lt(Op.Ctx.m(ctx), 4294967295) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hsf: Op.SpillsFit(ctx, d),
  +hlen: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(d)) == True{} : Bool},
  +hf_loc: Op.LocalsFit(0, locs, Op.Ctx.m(ctx)), +hl_loc: Iv.LocalsRel(xbytes, rbp, 0, locs),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.store_rbp(src, Ob.Local.slot(i), o), Xe.pure.store_rbp(src, Ob.Local.slot(i))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
  Sigma<&2, &2, XM.Bytes, xb2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 2n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.store_rbp(src, Ob.Local.slot(i), o), Xe.pure.store_rbp(src, Ob.Local.slot(i)))))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2(Op.BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, 1)),
    K.P2(Iv.LocalsRel(xb2, rbp, 0, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)),
         Iv.StackRel(rs2, xb2, rbp, ctx, stk))))))))>>>:
  (+ha, (+hhi, (+hle, _))) = hfs
  (_, (+erbp, _)) = hp
  +sl = Ob.Local.slot(i)
  +hcan: {XM.Vmas.can(Mc.Env.vmas(e), Iv.SlotAddr(XE.Regs.get(rs, 5), sl), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {XM.Vmas.can(Mc.Env.vmas(e), Iv.SlotAddr(_, sl), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
     Op.vmas.can.stack(e, Iv.SlotAddr(rbp, sl), 8, False{}, True{}, local.slot.range(rbp, i, hhi, hle), {==}))
  +rs2 = Mc.StoreRbp.regs(rs, src, sl)
  +xb2 = St.Bytes.store64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), sl), XE.Regs.get(rs, src))
  +xb2_c = St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, sl), St.Val64(v))
  +exb: {xb2 == xb2_c : XM.Bytes} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {St.Bytes.store64(xbytes, Iv.SlotAddr(_, sl), XE.Regs.get(rs, src)) == xb2_c : XM.Bytes};
     %Equal.sym(Word(64n), XE.Regs.get(rs, src), St.Val64(v), ev) : {St.Bytes.store64(xbytes, Iv.SlotAddr(rbp, sl), _) == xb2_c : XM.Bytes}; {==})
  +hstep: XSt.Steps(Mc.StoreRbp.steps(sl), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2_c, bits)) =
    (%exb : XSt.Steps(Mc.StoreRbp.steps(sl), Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, _, bits));
     Mc.step.store_rbp(e, rs, xbytes, bits, src, sl, hs, hcan, cs, hc))
  +hbel: Op.BelowEq(xbytes, xb2_c, Iv.SlotAddr(rbp, 1)) =
    Op.below.store(xbytes, xbytes, Iv.SlotAddr(rbp, 1), Iv.SlotAddr(rbp, sl), St.Val64(v),
      Op.below.refl(xbytes, Iv.SlotAddr(rbp, 1)), Iv.slot_addr.aligned8(rbp, sl, ha), local.slot.range(rbp, i, hhi, hle),
      Op.slot_addr.le_of_ge(rbp, 1, sl, hhi, local_slot.le_one(i, Op.Ctx.m(ctx), hi_lt_m, hm_nc)))
  +hloc2: Iv.LocalsRel(xb2_c, rbp, 0, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)) =
    locals_rel.put(xbytes, rbp, locs, 0, i, i, Op.Ctx.m(ctx), v, ha, hhi, hm_nc, {==}, hf_loc, hl_loc, hi_lt_m)
  +hstk1: Iv.StackRel(rs, xb2_c, rbp, ctx, stk) =
    stack_rel.store_local(rs, xbytes, rbp, ctx, i, St.Val64(v), d, stk, ha, hhi, hi_lt_m, hm_nc, hsf, hlen, hstk)
  +hstk2: Iv.StackRel(rs2, xb2_c, rbp, ctx, stk) =
    Op.store_rbp.regs.stack_rel(rs, xb2_c, rbp, ctx, src, sl, stk, hstk1)
  (Mc.StoreRbp.steps(sl), (rs2, (xb2_c,
    (store_rbp.steps.ge1(sl), (Op.load_rbp.steps.le2.go(U32.is_lt(sl, 268435456)),
    (hstep,
    ((%Equal.sym(Nat, List.length(&2, Word(8n), Xe.pure.bs(o => Ob.X.store_rbp(src, sl, o), Xe.pure.store_rbp(src, sl))), Mc.LoadRbp.len(sl), Op.len.store_rbp(src, sl)) :
        {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(_)) : Word(64n)};
      Op.store_rbp.regs.rip(rs, src, sl)),
    (Op.store_rbp.regs.pinned(rs, rsp, rbp, src, sl, hp),
    (hbel, (hloc2, hstk2))))))))))

def use_store_local_core(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs: Bs(), +i: U32,
  +locs: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>,
  p: Sigma<&2, &2, Nat, k =>
     Sigma<&2, &2, XE.Regs, rs2 =>
     Sigma<&2, &2, XM.Bytes, xb2 =>
       K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
       K.P2({Nat.is_le(k, 2n) == True{} : Bool},
       K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)),
       K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
       K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
       K.P2(Op.BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, 1)),
       K.P2(Iv.LocalsRel(xb2, rbp, 0, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)),
            Iv.StackRel(rs2, xb2, rbp, ctx, stk))))))))>>>,
  R: Data,
  f: @+k: Nat -> @+rs2: XE.Regs -> @+xb2: XM.Bytes ->
    {Nat.is_ge(k, 1n) == True{} : Bool} -> {Nat.is_le(k, 2n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp, rbp) -> Op.BelowEq(xbytes, xb2, Iv.SlotAddr(rbp, 1)) ->
    Iv.LocalsRel(xb2, rbp, 0, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)) ->
    Iv.StackRel(rs2, xb2, rbp, ctx, stk) -> R) -> R:
  (+k, (+rs2, (+xb2, (hge, (hle, (hs, (erip, (hp, (hbel, (hloc, hstk)))))))))) = p
  f(k, rs2, xb2, hge, hle, hs, erip, hp, hbel, hloc, hstk)

def step.store_local.go(lt8: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +a: U32, +i: U32, +rsp: Word(64n), +rbp: Word(64n),
  +locs: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>,
  +hlt_eq: {U32.is_lt(a, 8) == lt8 : Bool},
  +ev_slot: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(v) : Word(64n)},
  +hi_lt_m: {U32.is_lt(i, Op.Ctx.m(ctx)) == True{} : Bool}, +hm_nc: {U32.is_lt(Op.Ctx.m(ctx), 4294967295) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hsf: Op.SpillsFit(ctx, d),
  +hlen: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(d)) == True{} : Bool},
  +hf_loc: Op.LocalsFit(0, locs, Op.Ctx.m(ctx)), +hl_loc: Iv.LocalsRel(xbytes, rbp, 0, locs),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StoreLocalOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i)), i, locs, v, stk):
  match lt8:
    case True{}:
      +bs_all = Xe.pure.bs(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i))
      +bs_c = Xe.pure.bs(o => Ob.X.store_rbp(Ob.Slot.reg(a), Ob.Local.slot(i), o), Xe.pure.store_rbp(Ob.Slot.reg(a), Ob.Local.slot(i)))
      +eb = Op.pure.if.t(U32.is_lt(a, 8),
        o1 => Ob.X.store_rbp(Ob.Slot.reg(a), Ob.Local.slot(i), o1),
        o1 => Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), Ob.Load.slot(ctx, a, Ob.R.r11(), o1)),
        Xe.pure.store_rbp(Ob.Slot.reg(a), Ob.Local.slot(i)),
        Xe.pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), o),
          Xe.pure.load_slot(ctx, a, Ob.R.r11()), Xe.pure.store_rbp(Ob.R.r11(), Ob.Local.slot(i))), hlt_eq)
      +ev: {XE.Regs.get(rs, Ob.Slot.reg(a)) == St.Val64(v) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs, Ob.Slot.reg(a)), Iv.SlotVal(rs, xbytes, rbp, ctx, a), St.Val64(v),
          Equal.sym(Word(64n), Iv.SlotVal(rs, xbytes, rbp, ctx, a), XE.Regs.get(rs, Ob.Slot.reg(a)), slot_val.lt8(rs, xbytes, rbp, ctx, a, hlt_eq)), ev_slot)
      %Equal.sym(Bs(), bs_all, bs_c, eb) :
        StoreLocalOk(e, rs, xbytes, bits, rsp, rbp, ctx, _, i, locs, v, stk)
      use_store_local_core(e, rs, xbytes, bits, rsp, rbp, ctx, bs_c, i, locs, v, stk,
        store_local.core(e, rs, xbytes, bits, ctx, d, Ob.Slot.reg(a), i, rsp, rbp, locs, v, stk,
          St.slot_reg.lt16(a, hlt_eq), ev, hi_lt_m, hm_nc, hfs, hsf, hlen, hf_loc, hl_loc, hp, hstk, cs,
          (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc)),
        StoreLocalOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_c, i, locs, v, stk),
        +k => +rs2 => +xb2 => hge => hle => hs => erip => hp2 => hbel => hloc => hstk2 =>
          (k, (rs2, (xb2, (hge, (K.le.trans(k, 2n, 4n, hle, {==}), (hs, (erip, (hp2, (hbel, (hloc, hstk2)))))))))))
    case False{}:
      (_, (+hhi, (+hle, _))) = hfs
      (_, (+erbp, _)) = hp
      +bs_all = Xe.pure.bs(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i))
      +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), Xe.pure.load_slot(ctx, a, Ob.R.r11()))
      +bs2 = Xe.pure.bs(o => Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), o), Xe.pure.store_rbp(Ob.R.r11(), Ob.Local.slot(i)))
      +eb: {bs_all == K.app(Word(8n), bs1, bs2) : Bs()} =
        Equal.trans(Bs(), bs_all,
          Xe.pure.bs(o => Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), Ob.Load.slot(ctx, a, Ob.R.r11(), o)),
            Xe.pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), o),
              Xe.pure.load_slot(ctx, a, Ob.R.r11()), Xe.pure.store_rbp(Ob.R.r11(), Ob.Local.slot(i)))),
          K.app(Word(8n), bs1, bs2),
          Op.pure.if.f(U32.is_lt(a, 8),
            o1 => Ob.X.store_rbp(Ob.Slot.reg(a), Ob.Local.slot(i), o1),
            o1 => Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), Ob.Load.slot(ctx, a, Ob.R.r11(), o1)),
            Xe.pure.store_rbp(Ob.Slot.reg(a), Ob.Local.slot(i)),
            Xe.pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), o),
              Xe.pure.load_slot(ctx, a, Ob.R.r11()), Xe.pure.store_rbp(Ob.R.r11(), Ob.Local.slot(i))), hlt_eq),
          Xe.pure.bs.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), o),
            Xe.pure.load_slot(ctx, a, Ob.R.r11()), Xe.pure.store_rbp(Ob.R.r11(), Ob.Local.slot(i))))
      +hc_pair = Mc.code_span.split_k(bs1, bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs),
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
      +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), hc_pair)
      +hc2_raw = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), hc_pair)
      +rs1_r = XE.Regs.set_rip(rs, rip1)
      +val1 = Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a)
      +rs1 = XE.Regs.set(rs1_r, 11, val1)
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set(rs1_r, 11, val1, {==}), Mc.regs.rip.set_rip(rs, rip1))
      +ev1: {XE.Regs.get(rs1, 11) == St.Val64(v) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 11), val1, St.Val64(v), St.regs.get.set.eq(rs1_r, 11, val1, {==}),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {Iv.SlotVal(rs, xbytes, _, ctx, a) == St.Val64(v) : Word(64n)}; ev_slot))
      +hp1: Iv.PinnedRegs(rs1, rsp, rbp) =
        Iv.pinned.set_reg_other(rs1_r, rsp, rbp, 11, val1, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), {==}, {==}, {==}, {==}, {==}, {==}, {==})
      +hstk1: Iv.StackRel(rs1, xbytes, rbp, ctx, stk) =
        Op.stack_rel.set_reserved(rs1_r, xbytes, rbp, ctx, stk, 11, val1, {==}, {==}, Op.stack_rel.set_rip(rs, xbytes, rbp, ctx, stk, rip1, hstk))
      Op.use_load(e, rs, xbytes, bits, ctx, a, 11, StoreLocalOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, i, locs, v, stk),
        Op.step.load_slot(e, rs, xbytes, bits, ctx, a, 11, {==}, {==}, {==},
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle), cs, hc1),
        +k1 => hle1 => hs1 =>
          use_store_local_core(e, rs1, xbytes, bits, rsp, rbp, ctx, bs2, i, locs, v, stk,
            store_local.core(e, rs1, xbytes, bits, ctx, d, 11, i, rsp, rbp, locs, v, stk,
              {==}, ev1, hi_lt_m, hm_nc, hfs, hsf, hlen, hf_loc, hl_loc, hp1, hstk1, cs,
              (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_raw)),
            StoreLocalOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, i, locs, v, stk),
            +k2 => +rs2 => +xb2 => hge2 => hle2 => hs2 => erip2 => hp2 => hbel2 => hloc2 => hstk2 =>
              +erip_all: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
                Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
                  Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
                  (%erip1 : {XE.Regs.rip(rs2) == Word.add(64n, _, XW.U64.from_nat(List.length(&2, Word(8n), bs2))) : Word(64n)}; erip2),
                  Equal.trans(Word(64n), Word.add(64n, rip1, XW.U64.from_nat(List.length(&2, Word(8n), bs2))),
                    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)))),
                    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
                    Mc.add.rip.assoc(XE.Regs.rip(rs), List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)),
                    Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)),
                      Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)), List.length(&2, Word(8n), bs_all),
                      Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)),
                        List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), List.length(&2, Word(8n), bs_all),
                        Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), Nat.add(List.length(&2, Word(8n), bs1), List.length(&2, Word(8n), bs2)), Op.list.len.kapp(Word(8n), bs1, bs2)),
                        Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), K.app(Word(8n), bs1, bs2), bs_all, Equal.sym(Bs(), bs_all, K.app(Word(8n), bs1, bs2), eb))))))
              (Nat.add(k1, k2), (rs2, (xb2,
                (Op.nat.ge1.add_r(k1, k2, hge2),
                (Op.nat.le.add(k1, 2n, k2, 2n, hle1, hle2),
                (XSt.steps.trans(k1, k2, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xb2, bits), hs1, hs2),
                (erip_all, (hp2, (hbel2, (hloc2, hstk2))))))))))))

def step.store_local(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +d: U32, +a: U32, +i: U32, +rsp: Word(64n), +rbp: Word(64n),
  +locs: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>,
  +ev_slot: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(v) : Word(64n)},
  +hi_lt_m: {U32.is_lt(i, Op.Ctx.m(ctx)) == True{} : Bool}, +hm_nc: {U32.is_lt(Op.Ctx.m(ctx), 4294967295) == True{} : Bool},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hsf: Op.SpillsFit(ctx, d),
  +hlen: {Nat.is_le(List.length(&2, Sx.Wasm.Value, stk), U32.to_nat(d)) == True{} : Bool},
  +hf_loc: Op.LocalsFit(0, locs, Op.Ctx.m(ctx)), +hl_loc: Iv.LocalsRel(xbytes, rbp, 0, locs),
  +hp: Iv.PinnedRegs(rs, rsp, rbp), +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, stk),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StoreLocalOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Store.local(ctx, a, i, o), Xe.pure.store_local(ctx, a, i)), i, locs, v, stk):
  step.store_local.go(U32.is_lt(a, 8), e, rs, xbytes, bits, ctx, d, a, i, rsp, rbp, locs, v, stk, {==}, ev_slot, hi_lt_m, hm_nc, hfs, hsf, hlen, hf_loc, hl_loc, hp, hstk, cs, hc)

# 2B. reg_set{i} (global_set, i < 8)
def wasm.at_put.eq(+g0: Sx.Wasm.Value, +g1: Sx.Wasm.Value, +g2: Sx.Wasm.Value, +g3: Sx.Wasm.Value,
  +g4: Sx.Wasm.Value, +g5: Sx.Wasm.Value, +g6: Sx.Wasm.Value, +g7: Sx.Wasm.Value, +gr: List<&2, Sx.Wasm.Value>,
  +i: U32, +v: Sx.Wasm.Value, hi: {U32.is_lt(i, 8) == True{} : Bool}) ->
  {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, gr}}}}}}}}, i, v), i) == Some{v} : Maybe<&2, Sx.Wasm.Value>}:
  u32.lt8.elim(x => {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, gr}}}}}}}}, x, v), x) == Some{v} : Maybe<&2, Sx.Wasm.Value>},
    i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def u32.sub1.ne.go(eq: Bool, +i: U32, +j: U32, e: {U32.is_eq(U32.sub(i, 1), U32.sub(j, 1)) == eq : Bool},
  hi: {U32.is_zero(i) == False{} : Bool}, hj: {U32.is_zero(j) == False{} : Bool},
  hne: {U32.is_eq(i, j) == False{} : Bool}) -> {eq == False{} : Bool}:
  match eq:
    case False{}: {==}
    case True{}:
      +es: {U32.sub(i, 1) == U32.sub(j, 1) : U32} = Q.eq.of(U32.sub(i, 1), U32.sub(j, 1), e)
      +hgi = u32.to_nat.ge1(i, hi)
      +hgj = u32.to_nat.ge1(j, hj)
      +esub: {Nat.sub(U32.to_nat(i), 1n) == Nat.sub(U32.to_nat(j), 1n) : Nat} =
        Equal.trans(Nat, Nat.sub(U32.to_nat(i), 1n), U32.to_nat(U32.sub(i, 1)), Nat.sub(U32.to_nat(j), 1n),
          Equal.sym(Nat, U32.to_nat(U32.sub(i, 1)), Nat.sub(U32.to_nat(i), 1n), Op.u32.sub.to_nat(i, 1, hgi)),
          Equal.trans(Nat, U32.to_nat(U32.sub(i, 1)), U32.to_nat(U32.sub(j, 1)), Nat.sub(U32.to_nat(j), 1n),
            Equal.cong(U32, Nat, z => U32.to_nat(z), U32.sub(i, 1), U32.sub(j, 1), es),
            Op.u32.sub.to_nat(j, 1, hgj)))
      +enij: {U32.to_nat(i) == U32.to_nat(j) : Nat} =
        Equal.trans(Nat, U32.to_nat(i), 1n+Nat.sub(U32.to_nat(i), 1n), U32.to_nat(j),
          Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(i), 1n), U32.to_nat(i), K.le.sub(1n, U32.to_nat(i), hgi)),
          Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(i), 1n), 1n+Nat.sub(U32.to_nat(j), 1n), U32.to_nat(j),
            Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(U32.to_nat(i), 1n), Nat.sub(U32.to_nat(j), 1n), esub),
            K.le.sub(1n, U32.to_nat(j), hgj)))
      +eij: {i == j : U32} =
        Equal.trans(U32, i, U32.from_nat(U32.to_nat(i)), j,
          Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, Op.u32.from_to_nat(i)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(i)), U32.from_nat(U32.to_nat(j)), j,
            Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(i), U32.to_nat(j), enij),
            Op.u32.from_to_nat(j)))
      +ht: {U32.is_eq(i, j) == True{} : Bool} = (%eij : {U32.is_eq(i, _) == True{} : Bool}; Op.u32.eq.refl(i))
      Equal.trans(Bool, True{}, U32.is_eq(i, j), False{}, Equal.sym(Bool, U32.is_eq(i, j), True{}, ht), hne)

def u32.sub1.ne(+i: U32, +j: U32, hi: {U32.is_zero(i) == False{} : Bool}, hj: {U32.is_zero(j) == False{} : Bool},
  hne: {U32.is_eq(i, j) == False{} : Bool}) -> {U32.is_eq(U32.sub(i, 1), U32.sub(j, 1)) == False{} : Bool}:
  u32.sub1.ne.go(U32.is_eq(U32.sub(i, 1), U32.sub(j, 1)), i, j, {==}, hi, hj, hne)

def wasm.at_put.ne.if(zi: Bool, zj: Bool, +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +i: U32, +j: U32, +v: Sx.Wasm.Value, +ezi: {U32.is_zero(i) == zi : Bool}, +ezj: {U32.is_zero(j) == zj : Bool},
  hne: {U32.is_eq(i, j) == False{} : Bool},
  rec: {U32.is_eq(U32.sub(i, 1), U32.sub(j, 1)) == False{} : Bool} ->
    {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v), U32.sub(j, 1)) == Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(j, 1)) : Maybe<&2, Sx.Wasm.Value>}) ->
  {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put.if(Sx.Wasm.Value, U32.is_zero(i), x, v, rest, u => Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v)), j) ==
    Ex.Wasm.at.if(Sx.Wasm.Value, U32.is_zero(j), x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(j, 1))) : Maybe<&2, Sx.Wasm.Value>}:
  match zi zj:
    case True{} True{}:
      +ei = u32.is_zero.eq(i, ezi)
      +ej = u32.is_zero.eq(j, ezj)
      +hf: {True{} == False{} : Bool} =
        (%ei : {U32.is_eq(_, 0) == False{} : Bool};
         %ej : {U32.is_eq(i, _) == False{} : Bool}; hne)
      K.ft({Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put.if(Sx.Wasm.Value, U32.is_zero(i), x, v, rest, u => Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v)), j) ==
            Ex.Wasm.at.if(Sx.Wasm.Value, U32.is_zero(j), x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(j, 1))) : Maybe<&2, Sx.Wasm.Value>}, hf)
    case True{} False{}:
      %Equal.sym(Bool, U32.is_zero(i), True{}, ezi) :
        {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put.if(Sx.Wasm.Value, _, x, v, rest, u => Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v)), j) ==
         Ex.Wasm.at.if(Sx.Wasm.Value, U32.is_zero(j), x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(j, 1))) : Maybe<&2, Sx.Wasm.Value>}
      %Equal.sym(Bool, U32.is_zero(j), False{}, ezj) :
        {Ex.Wasm.at.if(Sx.Wasm.Value, _, v, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(j, 1))) ==
         Ex.Wasm.at.if(Sx.Wasm.Value, _, x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(j, 1))) : Maybe<&2, Sx.Wasm.Value>}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, U32.is_zero(i), False{}, ezi) :
        {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put.if(Sx.Wasm.Value, _, x, v, rest, u => Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v)), j) ==
         Ex.Wasm.at.if(Sx.Wasm.Value, U32.is_zero(j), x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(j, 1))) : Maybe<&2, Sx.Wasm.Value>}
      %Equal.sym(Bool, U32.is_zero(j), True{}, ezj) :
        {Ex.Wasm.at.if(Sx.Wasm.Value, _, x, u => Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v), U32.sub(j, 1))) ==
         Ex.Wasm.at.if(Sx.Wasm.Value, _, x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(j, 1))) : Maybe<&2, Sx.Wasm.Value>}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, U32.is_zero(i), False{}, ezi) :
        {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put.if(Sx.Wasm.Value, _, x, v, rest, u => Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v)), j) ==
         Ex.Wasm.at.if(Sx.Wasm.Value, U32.is_zero(j), x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(j, 1))) : Maybe<&2, Sx.Wasm.Value>}
      %Equal.sym(Bool, U32.is_zero(j), False{}, ezj) :
        {Ex.Wasm.at.if(Sx.Wasm.Value, _, x, u => Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(i, 1), v), U32.sub(j, 1))) ==
         Ex.Wasm.at.if(Sx.Wasm.Value, _, x, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(j, 1))) : Maybe<&2, Sx.Wasm.Value>}
      rec(u32.sub1.ne(i, j, ezi, ezj, hne))

def wasm.at_put.ne(xs: List<&2, Sx.Wasm.Value>, +i: U32, +j: U32, +v: Sx.Wasm.Value,
  hne: {U32.is_eq(i, j) == False{} : Bool}) ->
  {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, xs, i, v), j) == Ex.Wasm.at(Sx.Wasm.Value, xs, j) : Maybe<&2, Sx.Wasm.Value>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      wasm.at_put.ne.if(U32.is_zero(i), U32.is_zero(j), x, rest, i, j, v, {==}, {==}, hne,
        hne2 => wasm.at_put.ne(rest, U32.sub(i, 1), U32.sub(j, 1), v, hne2))

def data.slot.aligned8(+i: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}) ->
  St.Aligned8(H.W64(256, U32.shln(i, 3n))):
  u32.lt8.elim(x => St.Aligned8(H.W64(256, U32.shln(x, 3n))), i, hi,
    ({==}, ({==}, {==})), ({==}, ({==}, {==})), ({==}, ({==}, {==})), ({==}, ({==}, {==})),
    ({==}, ({==}, {==})), ({==}, ({==}, {==})), ({==}, ({==}, {==})), ({==}, ({==}, {==})))

def data.slot.ne(+i: U32, +j: U32, hi: {U32.is_lt(i, 8) == True{} : Bool}, +hj: {U32.is_lt(j, 8) == True{} : Bool},
  hne: {U32.is_eq(i, j) == False{} : Bool}) ->
  {XW.U64.eq(H.W64(256, U32.shln(i, 3n)), H.W64(256, U32.shln(j, 3n))) == False{} : Bool}:
  u32.lt8.elim(x => {U32.is_eq(x, j) == False{} : Bool} -> {XW.U64.eq(H.W64(256, U32.shln(x, 3n)), H.W64(256, U32.shln(j, 3n))) == False{} : Bool}, i, hi,
    h => u32.lt8.elim(y => {U32.is_eq(0, y) == False{} : Bool} -> {XW.U64.eq(H.W64(256, 0), H.W64(256, U32.shln(y, 3n))) == False{} : Bool}, j, hj,
      e => K.ft({XW.U64.eq(H.W64(256, 0), H.W64(256, 0)) == False{} : Bool}, e), _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==})(h),
    h => u32.lt8.elim(y => {U32.is_eq(1, y) == False{} : Bool} -> {XW.U64.eq(H.W64(256, 8), H.W64(256, U32.shln(y, 3n))) == False{} : Bool}, j, hj,
      _ => {==}, e => K.ft({XW.U64.eq(H.W64(256, 8), H.W64(256, 8)) == False{} : Bool}, e), _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==})(h),
    h => u32.lt8.elim(y => {U32.is_eq(2, y) == False{} : Bool} -> {XW.U64.eq(H.W64(256, 16), H.W64(256, U32.shln(y, 3n))) == False{} : Bool}, j, hj,
      _ => {==}, _ => {==}, e => K.ft({XW.U64.eq(H.W64(256, 16), H.W64(256, 16)) == False{} : Bool}, e), _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==})(h),
    h => u32.lt8.elim(y => {U32.is_eq(3, y) == False{} : Bool} -> {XW.U64.eq(H.W64(256, 24), H.W64(256, U32.shln(y, 3n))) == False{} : Bool}, j, hj,
      _ => {==}, _ => {==}, _ => {==}, e => K.ft({XW.U64.eq(H.W64(256, 24), H.W64(256, 24)) == False{} : Bool}, e), _ => {==}, _ => {==}, _ => {==}, _ => {==})(h),
    h => u32.lt8.elim(y => {U32.is_eq(4, y) == False{} : Bool} -> {XW.U64.eq(H.W64(256, 32), H.W64(256, U32.shln(y, 3n))) == False{} : Bool}, j, hj,
      _ => {==}, _ => {==}, _ => {==}, _ => {==}, e => K.ft({XW.U64.eq(H.W64(256, 32), H.W64(256, 32)) == False{} : Bool}, e), _ => {==}, _ => {==}, _ => {==})(h),
    h => u32.lt8.elim(y => {U32.is_eq(5, y) == False{} : Bool} -> {XW.U64.eq(H.W64(256, 40), H.W64(256, U32.shln(y, 3n))) == False{} : Bool}, j, hj,
      _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==}, e => K.ft({XW.U64.eq(H.W64(256, 40), H.W64(256, 40)) == False{} : Bool}, e), _ => {==}, _ => {==})(h),
    h => u32.lt8.elim(y => {U32.is_eq(6, y) == False{} : Bool} -> {XW.U64.eq(H.W64(256, 48), H.W64(256, U32.shln(y, 3n))) == False{} : Bool}, j, hj,
      _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==}, e => K.ft({XW.U64.eq(H.W64(256, 48), H.W64(256, 48)) == False{} : Bool}, e), _ => {==})(h),
    h => u32.lt8.elim(y => {U32.is_eq(7, y) == False{} : Bool} -> {XW.U64.eq(H.W64(256, 56), H.W64(256, U32.shln(y, 3n))) == False{} : Bool}, j, hj,
      _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==}, e => K.ft({XW.U64.eq(H.W64(256, 56), H.W64(256, 56)) == False{} : Bool}, e))(h))(hne)

def glob_rel.put.at.eq(eq: Bool, +xbytes: XM.Bytes,
  +g0: Sx.Wasm.Value, +g1: Sx.Wasm.Value, +g2: Sx.Wasm.Value, +g3: Sx.Wasm.Value,
  +g4: Sx.Wasm.Value, +g5: Sx.Wasm.Value, +g6: Sx.Wasm.Value, +g7: Sx.Wasm.Value, +gr: List<&2, Sx.Wasm.Value>,
  +i: U32, +j: U32, +v: Sx.Wasm.Value, +eeq: {U32.is_eq(i, j) == eq : Bool},
  +hi: {U32.is_lt(i, 8) == True{} : Bool}, +hj: {U32.is_lt(j, 8) == True{} : Bool},
  h0: {St.Bytes.load64(xbytes, H.W64(256, U32.shln(j, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, gr}}}}}}}}, j)) : Word(64n)}) ->
  {St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(j, 3n))) ==
    Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, gr}}}}}}}}, i, v), j)) : Word(64n)}:
  match eq:
    case True{}:
      +gs = {Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, gr}}}}}}}} : List<&2, Sx.Wasm.Value>}
      +eij = Q.eq.of(i, j, eeq)
      %eij : {St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(_, 3n))) ==
              Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, gs, i, v), _)) : Word(64n)}
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(i, 3n))),
        St.Val64(v), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, gs, i, v), i)),
        St.load64.store64.eq(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)),
        Equal.cong(Maybe<&2, Sx.Wasm.Value>, Word(64n), z => Iv.Val64.opt(z), Some{v}, Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, gs, i, v), i),
          Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, gs, i, v), i), Some{v},
            wasm.at_put.eq(g0, g1, g2, g3, g4, g5, g6, g7, gr, i, v, hi))))
    case False{}:
      +gs = {Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, gr}}}}}}}} : List<&2, Sx.Wasm.Value>}
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(j, 3n))),
        St.Bytes.load64(xbytes, H.W64(256, U32.shln(j, 3n))),
        Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, gs, i, v), j)),
        St.load64.store64.ne_aligned(xbytes, H.W64(256, U32.shln(i, 3n)), H.W64(256, U32.shln(j, 3n)), St.Val64(v),
          data.slot.aligned8(i, hi), data.slot.aligned8(j, hj), data.slot.ne(i, j, hi, hj, eeq)),
        Equal.trans(Word(64n), St.Bytes.load64(xbytes, H.W64(256, U32.shln(j, 3n))),
          Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gs, j)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, gs, i, v), j)),
          h0, Equal.cong(Maybe<&2, Sx.Wasm.Value>, Word(64n), z => Iv.Val64.opt(z),
            Ex.Wasm.at(Sx.Wasm.Value, gs, j), Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, gs, i, v), j),
            Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, gs, i, v), j), Ex.Wasm.at(Sx.Wasm.Value, gs, j),
              wasm.at_put.ne(gs, i, j, v, eeq)))))

def glob_rel.put.at(+xbytes: XM.Bytes, gls: List<&2, Sx.Wasm.Value>, +i: U32, +j: U32, +v: Sx.Wasm.Value,
  hi: {U32.is_lt(i, 8) == True{} : Bool}, hj: {U32.is_lt(j, 8) == True{} : Bool},
  h0: {St.Bytes.load64(xbytes, H.W64(256, U32.shln(j, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, j)) : Word(64n)},
  hlen: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, gls)) == True{} : Bool}) ->
  {St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(j, 3n))) ==
    Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, gls, i, v), j)) : Word(64n)}:
  match gls h0 hlen:
    case Con{+g0, Con{+g1, Con{+g2, Con{+g3, Con{+g4, Con{+g5, Con{+g6, Con{+g7, +gr}}}}}}}} h00 _:
      glob_rel.put.at.eq(U32.is_eq(i, j), xbytes, g0, g1, g2, g3, g4, g5, g6, g7, gr, i, j, v, {==}, hi, hj, h00)
    case Nil{} _ hl: K.ff({St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(j, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, Nil{}, i, v), j)) : Word(64n)}, hl)
    case Con{a0, Nil{}} _ hl: K.ff({St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(j, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, Con{a0, Nil{}}, i, v), j)) : Word(64n)}, hl)
    case Con{a0, Con{a1, Nil{}}} _ hl: K.ff({St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(j, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, Con{a0, Con{a1, Nil{}}}, i, v), j)) : Word(64n)}, hl)
    case Con{a0, Con{a1, Con{a2, Nil{}}}} _ hl: K.ff({St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(j, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, Con{a0, Con{a1, Con{a2, Nil{}}}}, i, v), j)) : Word(64n)}, hl)
    case Con{a0, Con{a1, Con{a2, Con{a3, Nil{}}}}} _ hl: K.ff({St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(j, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, Con{a0, Con{a1, Con{a2, Con{a3, Nil{}}}}}, i, v), j)) : Word(64n)}, hl)
    case Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Nil{}}}}}} _ hl: K.ff({St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(j, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Nil{}}}}}}, i, v), j)) : Word(64n)}, hl)
    case Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Nil{}}}}}}} _ hl: K.ff({St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(j, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Nil{}}}}}}}, i, v), j)) : Word(64n)}, hl)
    case Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Nil{}}}}}}}} _ hl: K.ff({St.Bytes.load64(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), H.W64(256, U32.shln(j, 3n))) == Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Nil{}}}}}}}}, i, v), j)) : Word(64n)}, hl)

def data.slot.ne_meta(+i: U32, +off: U32, hi: {U32.is_lt(i, 8) == True{} : Bool},
  h64: {U32.is_le(64, off) == True{} : Bool}) ->
  {XW.U64.eq(H.W64(256, U32.shln(i, 3n)), H.W64(256, off)) == False{} : Bool}:
  +hlt: {U32.is_lt(U32.shln(i, 3n), off) == True{} : Bool} =
    Op.u32.lt_le_lt(U32.shln(i, 3n), 64, off,
      u32.lt8.elim(x => {U32.is_lt(U32.shln(x, 3n), 64) == True{} : Bool}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}), h64)
  Op.u64.lt.ne_false(H.W64(256, U32.shln(i, 3n)), H.W64(256, off),
    (%Equal.sym(Cmp, Word.cmp(64n, H.W64(256, U32.shln(i, 3n)), H.W64(256, off)), W.seq(U32.cmp(256, 256), U32.cmp(U32.shln(i, 3n), off)), H.cmp(256, U32.shln(i, 3n), 256, off)) : {Cmp.is_lt(_) == True{} : Bool}; hlt))

def glob_rel.put(+xbytes: XM.Bytes, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  +i: U32, +v: Sx.Wasm.Value, +hi: {U32.is_lt(i, 8) == True{} : Bool},
  +hlen: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, gls)) == True{} : Bool},
  hg: Iv.GlobRel(xbytes, gls, p0, p1, nf, argc)) ->
  Iv.GlobRel(St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), Ex.Wasm.put(Sx.Wasm.Value, gls, i, v), p0, p1, nf, argc):
  (g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, (gp0, (gp1, (gnf, (gac, (gg, gfg))))))))))))) = hg
  +a = H.W64(256, U32.shln(i, 3n))
  +ha = data.slot.aligned8(i, hi)
  +w = St.Val64(v)
  (glob_rel.put.at(xbytes, gls, i, 0, v, hi, {==}, g0, hlen),
  (glob_rel.put.at(xbytes, gls, i, 1, v, hi, {==}, g1, hlen),
  (glob_rel.put.at(xbytes, gls, i, 2, v, hi, {==}, g2, hlen),
  (glob_rel.put.at(xbytes, gls, i, 3, v, hi, {==}, g3, hlen),
  (glob_rel.put.at(xbytes, gls, i, 4, v, hi, {==}, g4, hlen),
  (glob_rel.put.at(xbytes, gls, i, 5, v, hi, {==}, g5, hlen),
  (glob_rel.put.at(xbytes, gls, i, 6, v, hi, {==}, g6, hlen),
  (glob_rel.put.at(xbytes, gls, i, 7, v, hi, {==}, g7, hlen),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 64)), St.Bytes.load64(xbytes, H.W64(256, 64)), p0, St.load64.store64.ne_aligned(xbytes, a, H.W64(256, 64), w, ha, ({==}, ({==}, {==})), data.slot.ne_meta(i, 64, hi, {==})), gp0),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 72)), St.Bytes.load64(xbytes, H.W64(256, 72)), p1, St.load64.store64.ne_aligned(xbytes, a, H.W64(256, 72), w, ha, ({==}, ({==}, {==})), data.slot.ne_meta(i, 72, hi, {==})), gp1),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 80)), St.Bytes.load64(xbytes, H.W64(256, 80)), H.W64(0, nf), St.load64.store64.ne_aligned(xbytes, a, H.W64(256, 80), w, ha, ({==}, ({==}, {==})), data.slot.ne_meta(i, 80, hi, {==})), gnf),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 88)), St.Bytes.load64(xbytes, H.W64(256, 88)), argc, St.load64.store64.ne_aligned(xbytes, a, H.W64(256, 88), w, ha, ({==}, ({==}, {==})), data.slot.ne_meta(i, 88, hi, {==})), gac),
  (Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 96)), St.Bytes.load64(xbytes, H.W64(256, 96)), St.Grow.va(), St.load64.store64.ne_aligned(xbytes, a, H.W64(256, 96), w, ha, ({==}, ({==}, {==})), data.slot.ne_meta(i, 96, hi, {==})), gg),
   Equal.trans(Word(64n), St.Bytes.load64(St.Bytes.store64(xbytes, a, w), H.W64(256, 104)), St.Bytes.load64(xbytes, H.W64(256, 104)), St.FlatGrow.va(), St.load64.store64.ne_aligned(xbytes, a, H.W64(256, 104), w, ha, ({==}, ({==}, {==})), data.slot.ne_meta(i, 104, hi, {==})), gfg))))))))))))))

def StoreRegOk(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs: Bs(),
  +i: U32, +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 3n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, St.Bytes.store64(xbytes, H.W64(256, U32.shln(i, 3n)), St.Val64(v)), bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
         Op.SlotRegsEx(rs, rs2, 3))))))>>

def pinned.r15(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), hp: Iv.PinnedRegs(rs, rsp, rbp)) -> {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)}:
  (_, (_, (_, (_, (_, e15))))) = hp
  e15

def step.instr.reg_set.go(lt8: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +i: U32, +rsp: Word(64n), +rbp: Word(64n),
  +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>,
  +hlt_eq: {U32.is_lt(a, 8) == lt8 : Bool},
  +hi8: {U32.is_lt(i, 8) == True{} : Bool}, +hbss: {U32.is_le(64, Mc.Env.bss(e)) == True{} : Bool},
  +ev_slot: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(v) : Word(64n)},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.reg(ctx, a, i, o), Xe.pure.store_reg(ctx, a, i)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StoreRegOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Store.reg(ctx, a, i, o), Xe.pure.store_reg(ctx, a, i)), i, v, stk):
  match lt8:
    case True{}:
      +bs_all = Xe.pure.bs(o => Ob.Store.reg(ctx, a, i, o), Xe.pure.store_reg(ctx, a, i))
      +disp = U32.shln(i, 3n)
      +er15 = pinned.r15(rs, rsp, rbp, hp)
      +eaddr: {Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))) == H.W64(256, disp) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 15), St.Data.va(), er15) : {Word.add(64n, _, XW.U64.sext32(H.bits(disp))) == H.W64(256, disp) : Word(64n)};
         data.r15_addr(i, hi8))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))), H.W64(256, disp), eaddr) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
         data.r15_can(e, i, False{}, True{}, hi8, hbss))
      +eb = Op.pure.if.t(U32.is_lt(a, 8),
        o1 => Ob.X.store_base(Ob.R.r15(), disp, Ob.Slot.reg(a), o1),
        o1 => Ob.X.store_base(Ob.R.r15(), disp, Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o1)),
        Xe.pure.store_base(Ob.R.r15(), disp, Ob.Slot.reg(a)),
        Xe.pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.X.store_base(Ob.R.r15(), disp, Ob.R.r11(), o),
          Xe.pure.load_slot(ctx, a, Ob.R.r11()), Xe.pure.store_base(Ob.R.r15(), disp, Ob.R.r11())), hlt_eq)
      +ev: {XE.Regs.get(rs, Ob.Slot.reg(a)) == St.Val64(v) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs, Ob.Slot.reg(a)), Iv.SlotVal(rs, xbytes, rbp, ctx, a), St.Val64(v),
          Equal.sym(Word(64n), Iv.SlotVal(rs, xbytes, rbp, ctx, a), XE.Regs.get(rs, Ob.Slot.reg(a)), slot_val.lt8(rs, xbytes, rbp, ctx, a, hlt_eq)), ev_slot)
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +hs = Mc.step.store_r15(e, rs, xbytes, bits, disp, Ob.Slot.reg(a), St.slot_reg.lt16(a, hlt_eq), hcan, cs,
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))
      +hs_c: XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, St.Bytes.store64(xbytes, H.W64(256, disp), St.Val64(v)), bits)) =
        (%eaddr : XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, St.Bytes.store64(xbytes, _, St.Val64(v)), bits));
         %ev : XSt.Steps(1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, St.Bytes.store64(xbytes, Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))), _), bits)); hs)
      +erip: {XE.Regs.rip(rs1) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        (%Equal.sym(Bs(), bs_all, Xe.pure.bs(o => Ob.X.store_base(Ob.R.r15(), disp, Ob.Slot.reg(a), o), Xe.pure.store_base(Ob.R.r15(), disp, Ob.Slot.reg(a))), eb) :
          {XE.Regs.rip(rs1) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), _))) : Word(64n)};
         Mc.regs.rip.set_rip(rs, rip1))
      (1n, (rs1, ({==}, ({==}, (hs_c, (erip, (Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs)))))))))
    case False{}:
      (_, (+hhi, (+hle, _))) = hfs
      (_, (+erbp, _)) = hp
      +bs_all = Xe.pure.bs(o => Ob.Store.reg(ctx, a, i, o), Xe.pure.store_reg(ctx, a, i))
      +disp = U32.shln(i, 3n)
      +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), Xe.pure.load_slot(ctx, a, Ob.R.r11()))
      +bs2 = Xe.pure.bs(o => Ob.X.store_base(Ob.R.r15(), disp, Ob.R.r11(), o), Xe.pure.store_base(Ob.R.r15(), disp, Ob.R.r11()))
      +eb: {bs_all == K.app(Word(8n), bs1, bs2) : Bs()} =
        Equal.trans(Bs(), bs_all,
          Xe.pure.bs(o => Ob.X.store_base(Ob.R.r15(), disp, Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)),
            Xe.pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.X.store_base(Ob.R.r15(), disp, Ob.R.r11(), o),
              Xe.pure.load_slot(ctx, a, Ob.R.r11()), Xe.pure.store_base(Ob.R.r15(), disp, Ob.R.r11()))),
          K.app(Word(8n), bs1, bs2),
          Op.pure.if.f(U32.is_lt(a, 8),
            o1 => Ob.X.store_base(Ob.R.r15(), disp, Ob.Slot.reg(a), o1),
            o1 => Ob.X.store_base(Ob.R.r15(), disp, Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o1)),
            Xe.pure.store_base(Ob.R.r15(), disp, Ob.Slot.reg(a)),
            Xe.pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.X.store_base(Ob.R.r15(), disp, Ob.R.r11(), o),
              Xe.pure.load_slot(ctx, a, Ob.R.r11()), Xe.pure.store_base(Ob.R.r15(), disp, Ob.R.r11())), hlt_eq),
          Xe.pure.bs.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.X.store_base(Ob.R.r15(), disp, Ob.R.r11(), o),
            Xe.pure.load_slot(ctx, a, Ob.R.r11()), Xe.pure.store_base(Ob.R.r15(), disp, Ob.R.r11())))
      +hc_pair = Mc.code_span.split_k(bs1, bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs),
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))
      +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
      +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), hc_pair)
      +hc2_raw = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
        Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), hc_pair)
      +rs1_r = XE.Regs.set_rip(rs, rip1)
      +val1 = Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a)
      +rs1 = XE.Regs.set(rs1_r, 11, val1)
      +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set(rs1_r, 11, val1, {==}), Mc.regs.rip.set_rip(rs, rip1))
      +ev1: {XE.Regs.get(rs1, 11) == St.Val64(v) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs1, 11), val1, St.Val64(v), St.regs.get.set.eq(rs1_r, 11, val1, {==}),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {Iv.SlotVal(rs, xbytes, _, ctx, a) == St.Val64(v) : Word(64n)}; ev_slot))
      +hp1: Iv.PinnedRegs(rs1, rsp, rbp) =
        Iv.pinned.set_reg_other(rs1_r, rsp, rbp, 11, val1, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), {==}, {==}, {==}, {==}, {==}, {==}, {==})
      +er15_1 = pinned.r15(rs1, rsp, rbp, hp1)
      +eaddr1: {Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.sext32(H.bits(disp))) == H.W64(256, disp) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), er15_1) : {Word.add(64n, _, XW.U64.sext32(H.bits(disp))) == H.W64(256, disp) : Word(64n)};
         data.r15_addr(i, hi8))
      +hcan1: {XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.sext32(H.bits(disp))), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.sext32(H.bits(disp))), H.W64(256, disp), eaddr1) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
         data.r15_can(e, i, False{}, True{}, hi8, hbss))
      Op.use_load(e, rs, xbytes, bits, ctx, a, 11, StoreRegOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, i, v, stk),
        Op.step.load_slot(e, rs, xbytes, bits, ctx, a, 11, {==}, {==}, {==},
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
          (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle), cs, hc1),
        +k1 => hle1 => hs1 =>
          +rip2 = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(7n))
          +rs2 = XE.Regs.set_rip(rs1, rip2)
          +hs2 = Mc.step.store_r15(e, rs1, xbytes, bits, disp, 11, {==}, hcan1, cs,
            (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2_raw))
          +hs2_c: XSt.Steps(1n, Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, St.Bytes.store64(xbytes, H.W64(256, disp), St.Val64(v)), bits)) =
            (%eaddr1 : XSt.Steps(1n, Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, St.Bytes.store64(xbytes, _, St.Val64(v)), bits));
             %ev1 : XSt.Steps(1n, Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, St.Bytes.store64(xbytes, Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.sext32(H.bits(disp))), _), bits)); hs2)
          +erip_all: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip1, XW.U64.from_nat(7n)),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
              Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, Word.add(64n, rip1, XW.U64.from_nat(7n)),
                Mc.regs.rip.set_rip(rs1, rip2), Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(7n)), XE.Regs.rip(rs1), rip1, erip1)),
              Equal.trans(Word(64n), Word.add(64n, rip1, XW.U64.from_nat(7n)),
                Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs1), 7n))),
                Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
                Mc.add.rip.assoc(XE.Regs.rip(rs), List.length(&2, Word(8n), bs1), 7n),
                Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)),
                  Nat.add(List.length(&2, Word(8n), bs1), 7n), List.length(&2, Word(8n), bs_all),
                  Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), bs1), 7n),
                    List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), List.length(&2, Word(8n), bs_all),
                    Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), Nat.add(List.length(&2, Word(8n), bs1), 7n), Op.list.len.kapp(Word(8n), bs1, bs2)),
                    Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), K.app(Word(8n), bs1, bs2), bs_all, Equal.sym(Bs(), bs_all, K.app(Word(8n), bs1, bs2), eb))))))
          (Nat.add(k1, 1n), (rs2,
            (Op.nat.ge1.add_r(k1, 1n, {==}),
            (Op.nat.le.add(k1, 2n, 1n, 1n, hle1, {==}),
            (XSt.steps.trans(k1, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, St.Bytes.store64(xbytes, H.W64(256, disp), St.Val64(v)), bits), hs1, hs2_c),
            (erip_all,
            (Iv.pinned.set_rip(rs1, rsp, rbp, rip2, hp1),
             Op.slot_regs_eq.set_rip(rs, rs1, rip2, Op.slot_regs_eq.set_reserved(rs, rs1_r, 11, val1, {==}, {==}, Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs))))))))))))

def step.instr.reg_set(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +i: U32, +rsp: Word(64n), +rbp: Word(64n),
  +v: Sx.Wasm.Value, +stk: List<&2, Sx.Wasm.Value>,
  +hi8: {U32.is_lt(i, 8) == True{} : Bool}, +hbss: {U32.is_le(64, Mc.Env.bss(e)) == True{} : Bool},
  +ev_slot: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(v) : Word(64n)},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.reg(ctx, a, i, o), Xe.pure.store_reg(ctx, a, i)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  StoreRegOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Store.reg(ctx, a, i, o), Xe.pure.store_reg(ctx, a, i)), i, v, stk):
  step.instr.reg_set.go(U32.is_lt(a, 8), e, rs, xbytes, bits, ctx, a, i, rsp, rbp, v, stk, {==}, hi8, hbss, ev_slot, hfs, hp, cs, hc)


# 3. Memory loads & stores (load, store, load8, store8, flat_load, flat_store)
# ----------------------------------------------------------------------------

def env.p0(e: Mc.Env) -> Word(64n):
  match e:
    case Mc.Env{_, _, _, _, _, p0, _, _, _, _, _, _, _, _, _}: p0

def env.p1(e: Mc.Env) -> Word(64n):
  match e:
    case Mc.Env{_, _, _, _, _, _, p1, _, _, _, _, _, _, _, _}: p1

def env.can.heap(e: Mc.Env, +a: U32, +off: U32, +k: U32, +nr: Bool, +nw: Bool,
  hp0: XMm.PagesOk(env.p0(e)),
  hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool}) ->
  {XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, a), H.W64(0, off))), H.W64(0, k), nr, nw, False{}) ==
   WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool}:
  match e hp0 hcode:
    case Mc.Env{+bss, +lo, +hi, _, +batch, +p0, +p1, _, _, _, _, _, _, _, _} hp00 hc0:
      XMm.vmas.can.heap(batch, p0, p1, bss, lo, hi, a, off, k, nr, nw, hp00, hc0)

def env.can.flat(e: Mc.Env, +a: U32, +nr: Bool, +nw: Bool,
  hp0: XMm.PagesOk(env.p0(e)), hp1: XMm.PagesOk(env.p1(e)),
  hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool}) ->
  {XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Flat.va(), H.W64(0, a)), H.W64(0, 8), nr, nw, False{}) ==
   WmM.Wasm.Mem.fits(env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) : Bool}:
  match e hp0 hp1 hcode:
    case Mc.Env{+bss, +lo, +hi, _, +batch, +p0, +p1, _, _, _, _, _, _, _, _} hp00 hp10 hc0:
      XMm.vmas.can.flat(batch, p0, p1, bss, lo, hi, a, nr, nw, hp00, hp10, hc0)

def word.cmp_zero.ge_go(c: Cmp, b: Bool, h: {Cmp.is_lt(c) == False{} : Bool}) ->
  {Cmp.is_lt(Word.cmp.fin(b, False{}, c)) == False{} : Bool}:
  match c b h:
    case LT{} _ h0: K.ft({Cmp.is_lt(Word.cmp.fin(b, False{}, LT{})) == False{} : Bool}, h0)
    case EQ{} False{} _: {==}
    case EQ{} True{} _: {==}
    case GT{} False{} _: {==}
    case GT{} True{} _: {==}

def word.cmp_zero.not_lt(n: Nat, w: Word(n)) -> {Cmp.is_lt(Word.cmp(n, w, Word.zero(n))) == False{} : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{b, +t}:
      word.cmp_zero.ge_go(Word.cmp(p, t, Word.zero(p)), b, word.cmp_zero.not_lt(p, t))

def msb.go.cat1(n: Nat, a: Bool, lo: Word(n), b: Bool) ->
  {Sd.Word.msb.go(Nat.add(n, 1n), a, W.cat(n, 1n, lo, WCon{b, WNil{}})) == b : Bool}:
  match n lo:
    case 0n WNil{}: {==}
    case 1n++p WCon{c, t}:
      msb.go.cat1(p, c, t, b)

def msb.cat1(n: Nat, lo: Word(n), b: Bool) -> {Sd.Word.msb(Nat.add(n, 1n), W.cat(n, 1n, lo, WCon{b, WNil{}})) == b : Bool}:
  match n lo:
    case 0n WNil{}: {==}
    case 1n++p WCon{c, t}:
      msb.go.cat1(p, c, t, b)

def u32.sign_false.bit(b: Bool, +lo31: Word(31n), +off: U32,
  +ee: {W.cat(31n, 1n, lo31, WCon{b, WNil{}}) == H.bits(off) : Word(32n)},
  es: {Sd.Word.msb(32n, H.bits(off)) == True{} : Bool},
  ho: {U32.is_lt(off, 2147483648) == True{} : Bool}) -> {True{} == False{} : Bool}:
  match b:
    case False{}:
      +ef: {Sd.Word.msb(32n, H.bits(off)) == False{} : Bool} =
        (%ee : {Sd.Word.msb(32n, _) == False{} : Bool}; msb.cat1(31n, lo31, False{}))
      Equal.trans(Bool, True{}, Sd.Word.msb(32n, H.bits(off)), False{}, Equal.sym(Bool, Sd.Word.msb(32n, H.bits(off)), True{}, es), ef)
    case True{}:
      +hcmp: {Cmp.is_lt(Word.cmp(32n, H.bits(off), H.bits(2147483648))) == True{} : Bool} =
        (%Op.u32.cmp.bits(off, 2147483648) : {Cmp.is_lt(_) == True{} : Bool}; ho)
      +ec: {Word.cmp(32n, H.bits(off), H.bits(2147483648)) == Word.cmp(31n, lo31, Word.zero(31n)) : Cmp} =
        (%ee : {Word.cmp(32n, _, H.bits(2147483648)) == Word.cmp(31n, lo31, Word.zero(31n)) : Cmp};
         W.cmp.cat(31n, 1n, lo31, Word.zero(31n), WCon{True{}, WNil{}}, WCon{True{}, WNil{}}))
      +hlt31: {Cmp.is_lt(Word.cmp(31n, lo31, Word.zero(31n))) == True{} : Bool} =
        (%ec : {Cmp.is_lt(_) == True{} : Bool}; hcmp)
      Equal.trans(Bool, True{}, Cmp.is_lt(Word.cmp(31n, lo31, Word.zero(31n))), False{},
        Equal.sym(Bool, Cmp.is_lt(Word.cmp(31n, lo31, Word.zero(31n))), True{}, hlt31),
        word.cmp_zero.not_lt(31n, lo31))

def u32.sign_false.hi1(hi1: Word(1n), +lo31: Word(31n), +off: U32,
  +e_eta: {W.cat(31n, 1n, lo31, hi1) == H.bits(off) : Word(32n)},
  es: {Sd.Word.msb(32n, H.bits(off)) == True{} : Bool},
  ho: {U32.is_lt(off, 2147483648) == True{} : Bool}) -> {True{} == False{} : Bool}:
  match hi1 e_eta:
    case WCon{b, WNil{}} +ee:
      u32.sign_false.bit(b, lo31, off, ee, es, ho)

def u32.sign_false.go(s: Bool, +off: U32, es: {H.sign(off) == s : Bool},
  ho: {U32.is_lt(off, 2147483648) == True{} : Bool}) -> {s == False{} : Bool}:
  match s:
    case False{}: {==}
    case True{}:
      +lo31 = Sd.Word.low(31n, 1n, H.bits(off))
      +hi1 = Sd.Word.high(31n, 1n, H.bits(off))
      +e_eta: {W.cat(31n, 1n, lo31, hi1) == H.bits(off) : Word(32n)} = W.cat.eta(31n, 1n, H.bits(off))
      u32.sign_false.hi1(hi1, lo31, off, e_eta, es, ho)

def u32.sign_false.of_lt(+off: U32, ho: {U32.is_lt(off, 2147483648) == True{} : Bool}) ->
  {H.sign(off) == False{} : Bool}:
  u32.sign_false.go(H.sign(off), off, {==}, ho)

def sext32.pos(+off: U32, ho: {U32.is_lt(off, 2147483648) == True{} : Bool}) ->
  {XW.U64.sext32(H.bits(off)) == H.W64(0, off) : Word(64n)}:
  +es = u32.sign_false.of_lt(off, ho)
  Equal.trans(Word(64n), XW.U64.sext32(H.bits(off)), H.W64(Bool.pick(U32, H.sign(off), 4294967295, 0), off), H.W64(0, off),
    H.extend_s(off),
    (%Equal.sym(Bool, H.sign(off), False{}, es) : {H.W64(Bool.pick(U32, _, 4294967295, 0), off) == H.W64(0, off) : Word(64n)}; {==}))

def heap_addr.eq(+idx: U32, +off: U32, ho: {U32.is_lt(off, 2147483648) == True{} : Bool}) ->
  {Word.add(64n, Word.add(64n, St.Heap.va(), H.W64(0, idx)), XW.U64.sext32(H.bits(off))) ==
   Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.add(64n, Word.add(64n, St.Heap.va(), H.W64(0, idx)), XW.U64.sext32(H.bits(off))),
    Word.add(64n, Word.add(64n, St.Heap.va(), H.W64(0, idx)), H.W64(0, off)),
    Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))),
    Equal.cong(Word(64n), Word(64n), z => Word.add(64n, Word.add(64n, St.Heap.va(), H.W64(0, idx)), z),
      XW.U64.sext32(H.bits(off)), H.W64(0, off), sext32.pos(off, ho)),
    XMm.add64.assoc(St.Heap.va(), H.W64(0, idx), H.W64(0, off)))

def add_w64_0.nc(+idx: U32, +off: U32, hnc: {H.carry(idx, off) == False{} : Bool}) ->
  {Word.add(64n, H.W64(0, idx), H.W64(0, off)) == H.W64(0, U32.add(idx, off)) : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, off)),
    H.W64(H.plus(0, 0, H.carry(idx, off)), U32.add(idx, off)), H.W64(0, U32.add(idx, off)),
    H.add(0, idx, 0, off),
    (%Equal.sym(Bool, H.carry(idx, off), False{}, hnc) : {H.W64(H.plus(0, 0, _), U32.add(idx, off)) == H.W64(0, U32.add(idx, off)) : Word(64n)}; {==}))

def u32.add.zero_r(u: U32) -> {U32.add(u, 0) == u : U32}:
  match u:
    case U32{w}: Equal.cong(Word(32n), U32, z => U32{z}, Word.add(32n, w, Word.zero(32n)), w, X.adc.zero(32n, w))

def base_idx.eq(+hb: U32, +lo: U32) -> {Word.add(64n, H.W64(hb, 0), H.W64(0, lo)) == H.W64(hb, lo) : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, H.W64(hb, 0), H.W64(0, lo)),
    H.W64(U32.add(hb, St.Hi(H.W64(0, lo))), St.Lo(H.W64(0, lo))), H.W64(hb, lo),
    XMm.add.base_zero(hb, H.W64(0, lo)),
    (%Equal.sym(U32, St.Hi(H.W64(0, lo)), 0, H.hi.of(0, lo)) : {H.W64(U32.add(hb, _), St.Lo(H.W64(0, lo))) == H.W64(hb, lo) : Word(64n)};
     %Equal.sym(U32, St.Lo(H.W64(0, lo)), lo, H.lo.of(0, lo)) : {H.W64(U32.add(hb, 0), _) == H.W64(hb, lo) : Word(64n)};
     Equal.cong(U32, Word(64n), z => H.W64(z, lo), U32.add(hb, 0), hb, u32.add.zero_r(hb))))

def heap_addr.nc(+idx: U32, +off: U32, ho: {U32.is_lt(off, 2147483648) == True{} : Bool},
  hnc: {H.carry(idx, off) == False{} : Bool}) ->
  {Word.add(64n, Word.add(64n, St.Heap.va(), H.W64(0, idx)), XW.U64.sext32(H.bits(off))) == H.W64(512, U32.add(idx, off)) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.add(64n, Word.add(64n, St.Heap.va(), H.W64(0, idx)), XW.U64.sext32(H.bits(off))),
    Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))),
    H.W64(512, U32.add(idx, off)),
    heap_addr.eq(idx, off, ho),
    Equal.trans(Word(64n),
      Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))),
      Word.add(64n, H.W64(512, 0), H.W64(0, U32.add(idx, off))),
      H.W64(512, U32.add(idx, off)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, H.W64(512, 0), z),
        Word.add(64n, H.W64(0, idx), H.W64(0, off)), H.W64(0, U32.add(idx, off)), add_w64_0.nc(idx, off, hnc)),
      base_idx.eq(512, U32.add(idx, off))))

def pinned.rbp(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), hp: Iv.PinnedRegs(rs, rsp, rbp)) -> {XE.Regs.get(rs, 5) == rbp : Word(64n)}:
  (_, (erbp, _)) = hp
  erbp

def pinned.r12(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), hp: Iv.PinnedRegs(rs, rsp, rbp)) -> {XE.Regs.get(rs, 12) == St.Heap.va() : Word(64n)}:
  (_, (_, (e12, _))) = hp
  e12

def pinned.r13(+rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), hp: Iv.PinnedRegs(rs, rsp, rbp)) -> {XE.Regs.get(rs, 13) == St.Flat.va() : Word(64n)}:
  (_, (_, (_, (e13, _)))) = hp
  e13

def zext32.w64_0(idx: U32) -> {XW.U64.zext32(H.W64(0, idx)) == H.W64(0, idx) : Word(64n)}:
  match idx:
    case U32{+w}:
      Equal.trans(Word(64n), XW.U64.zext32(H.W64(0, U32{w})), XW.U64.zext32(Sd.Word.pad(32n, 32n, w)), H.W64(0, U32{w}),
        Equal.cong(Word(64n), Word(64n), z => XW.U64.zext32(z), H.W64(0, U32{w}), Sd.Word.pad(32n, 32n, w), Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, w), H.W64(0, U32{w}), H.extend_u(U32{w}))),
        Equal.trans(Word(64n), XW.U64.zext32(Sd.Word.pad(32n, 32n, w)), Sd.Word.pad(32n, 32n, w), H.W64(0, U32{w}),
          Op.zext32.pad32(w), H.extend_u(U32{w})))

# 3A. Shared load preamble: Load.slot(ctx, a, 11) + X.mov32(11, 11)
def MemLoadPreOk(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs: Bs(), +idx: U32, +rest: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 3n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
    K.P2({XE.Regs.get(rs2, 11) == H.W64(0, idx) : Word(64n)},
    K.P2(Op.SlotRegsEx(rs, rs2, 3),
         Iv.StackRel(rs2, xbytes, rbp, ctx, rest))))))))>>

def use_mem_load_pre(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs: Bs(), +idx: U32, +rest: List<&2, Sx.Wasm.Value>,
  -R: Data, p: MemLoadPreOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs, idx, rest),
  f: @+k: Nat -> @+rs2: XE.Regs ->
    {Nat.is_ge(k, 1n) == True{} : Bool} -> {Nat.is_le(k, 3n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)) ->
    {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)} ->
    Iv.PinnedRegs(rs2, rsp, rbp) -> {XE.Regs.get(rs2, 11) == H.W64(0, idx) : Word(64n)} ->
    Op.SlotRegsEx(rs, rs2, 3) -> Iv.StackRel(rs2, xbytes, rbp, ctx, rest) -> R) -> R:
  (+k, (+rs2, (hge, (hle, (hs, (erip, (hp, (e11, (hex, hstk))))))))) = p
  f(k, rs2, hge, hle, hs, erip, hp, e11, hex, hstk)

def step.mem_load_pre(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>,
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, rest),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc1: Mc.CodeSpan(Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +hc2: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))))))) ->
  MemLoadPreOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))),
    idx, rest):
  (_, (+hhi, (+hle, _))) = hfs
  (_, (+erbp, _)) = hp
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rs1_r = XE.Regs.set_rip(rs, rip1)
  +val1 = Iv.SlotVal(rs, xbytes, XE.Regs.get(rs, 5), ctx, a)
  +rs1 = XE.Regs.set(rs1_r, 11, val1)
  +erip1: {XE.Regs.rip(rs1) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs1), XE.Regs.rip(rs1_r), rip1, St.regs.rip.set(rs1_r, 11, val1, {==}), Mc.regs.rip.set_rip(rs, rip1))
  +ev1: {XE.Regs.get(rs1, 11) == H.W64(0, idx) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 11), val1, H.W64(0, idx), St.regs.get.set.eq(rs1_r, 11, val1, {==}),
      Equal.trans(Word(64n), val1, St.Val64(Sx.Wasm.Value.i32{idx}), H.W64(0, idx),
        (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {Iv.SlotVal(rs, xbytes, _, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; ev_a),
        Equal.sym(Word(64n), H.W64(0, idx), St.Val64(Sx.Wasm.Value.i32{idx}), val64.i32_h(idx))))
  +hp1: Iv.PinnedRegs(rs1, rsp, rbp) =
    Iv.pinned.set_reg_other(rs1_r, rsp, rbp, 11, val1, Iv.pinned.set_rip(rs, rsp, rbp, rip1, hp), {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +hex1: Op.SlotRegsEx(rs, rs1, 3) =
    Op.slot_regs_eq.set_reserved(rs, rs1_r, 11, val1, {==}, {==}, Op.slot_regs_eq.set_rip(rs, rs, rip1, Op.slot_regs_eq.refl(rs)))
  Op.use_load(e, rs, xbytes, bits, ctx, a, 11, MemLoadPreOk(e, rs, xbytes, bits, rsp, rbp, ctx, K.app(Word(8n), bs1, bs2), idx, rest),
    Op.step.load_slot(e, rs, xbytes, bits, ctx, a, 11, {==}, {==}, {==},
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
      (%Equal.sym(Word(64n), XE.Regs.get(rs, 5), rbp, erbp) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle), cs, hc1),
    +k1 => hle1 => hs1 =>
      +rip2 = Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(3n))
      +rs2_r = XE.Regs.set_rip(rs1, rip2)
      +val2 = XW.U64.zext32(XE.Regs.get(rs1, 11))
      +rs2 = XE.Regs.set(rs2_r, 11, val2)
      +hs2 = Mc.step.mov32(e, rs1, xbytes, bits, 11, 11, {==}, {==}, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, erip1) : Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc2))
      +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs2), Word.add(64n, rip1, XW.U64.from_nat(3n)),
          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))),
          Equal.trans(Word(64n), XE.Regs.rip(rs2), rip2, Word.add(64n, rip1, XW.U64.from_nat(3n)),
            Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs2_r), rip2, St.regs.rip.set(rs2_r, 11, val2, {==}), Mc.regs.rip.set_rip(rs1, rip2)),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs1), rip1, erip1)),
          Equal.trans(Word(64n), Word.add(64n, rip1, XW.U64.from_nat(3n)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs1), 3n))),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))),
            Mc.add.rip.assoc(XE.Regs.rip(rs), List.length(&2, Word(8n), bs1), 3n),
            Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)),
              Nat.add(List.length(&2, Word(8n), bs1), 3n), List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)),
              Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)), Nat.add(List.length(&2, Word(8n), bs1), 3n), Op.list.len.kapp(Word(8n), bs1, bs2)))))
      +e11_2: {XE.Regs.get(rs2, 11) == H.W64(0, idx) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs2, 11), val2, H.W64(0, idx), St.regs.get.set.eq(rs2_r, 11, val2, {==}),
          Equal.trans(Word(64n), val2, XW.U64.zext32(H.W64(0, idx)), H.W64(0, idx),
            Equal.cong(Word(64n), Word(64n), z => XW.U64.zext32(z), XE.Regs.get(rs1, 11), H.W64(0, idx), ev1),
            zext32.w64_0(idx)))
      +hp2 = Iv.pinned.set_reg_other(rs2_r, rsp, rbp, 11, val2, Iv.pinned.set_rip(rs1, rsp, rbp, rip2, hp1), {==}, {==}, {==}, {==}, {==}, {==}, {==})
      +hex2: Op.SlotRegsEx(rs, rs2, 3) = Op.slot_regs_eq.set_reserved(rs, rs2_r, 11, val2, {==}, {==}, Op.slot_regs_eq.set_rip(rs, rs1, rip2, hex1))
      (Nat.add(k1, 1n), (rs2,
        (Op.nat.ge1.add_r(k1, 1n, {==}),
        (Op.nat.le.add(k1, 2n, 1n, 1n, hle1, {==}),
        (XSt.steps.trans(k1, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs1, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), hs1, hs2),
        (erip2, (hp2, (e11_2, (hex2, stack_rel.of_eq(rs, rs2, xbytes, rbp, ctx, rest, hstk, hex2)))))))))))

# Shared post-step for loads: 1-step read into r11 + Store.slot(ctx, a, 11) -> OpOk
def step.mem_load_finish(+e: Mc.Env, +rs: XE.Regs, +rs2: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +rsp: Word(64n), +rbp: Word(64n),
  +bs_all: Bs(), +bs1: Bs(), +bs2: Bs(), +bs3: Bs(), +bs4: Bs(),
  +k12: Nat, +len3: Nat, +val: Word(64n), +res_v: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_all: {bs_all == K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))) : Bs()},
  +elen3: {List.length(&2, Word(8n), bs3) == len3 : Nat},
  +eval: {val == St.Val64(res_v) : Word(64n)},
  +hge12: {Nat.is_ge(k12, 1n) == True{} : Bool}, +hle12: {Nat.is_le(k12, 5n) == True{} : Bool},
  +hs12: XSt.Steps(k12, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits)),
  +erip2: {XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))) : Word(64n)},
  +hp2: Iv.PinnedRegs(rs2, rsp, rbp), +hstk2: Iv.StackRel(rs2, xbytes, rbp, ctx, rest),
  +hs3: XSt.Steps(1n, Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs2, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(len3))), 11, val), xbytes, bits)),
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, a),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc4_raw: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))), XW.U64.from_nat(List.length(&2, Word(8n), bs3)))),
  +eb4: {bs4 == Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11)) : Bs()}) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{res_v, rest}):
  +bs12 = K.app(Word(8n), bs1, bs2)
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +rip3 = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(len3))
  +rs3_r = XE.Regs.set_rip(rs2, rip3)
  +rs3 = XE.Regs.set(rs3_r, 11, val)
  +rip3_0 = Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))
  +erip3: {XE.Regs.rip(rs3) == rip3_0 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3, rip3_0,
      Equal.trans(Word(64n), XE.Regs.rip(rs3), XE.Regs.rip(rs3_r), rip3, St.regs.rip.set(rs3_r, 11, val, {==}), Mc.regs.rip.set_rip(rs2, rip3)),
      (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip12, erip2) : {Word.add(64n, _, XW.U64.from_nat(len3)) == rip3_0 : Word(64n)};
       %elen3 : {Word.add(64n, rip12, XW.U64.from_nat(_)) == rip3_0 : Word(64n)}; {==}))
  +hp3 = Iv.pinned.set_reg_other(rs3_r, rsp, rbp, 11, val, Iv.pinned.set_rip(rs2, rsp, rbp, rip3, hp2), {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +hstk3 = Op.stack_rel.set_reserved(rs3_r, xbytes, rbp, ctx, rest, 11, val, {==}, {==}, Op.stack_rel.set_rip(rs2, xbytes, rbp, ctx, rest, rip3, hstk2))
  +ev3: {XE.Regs.get(rs3, 11) == St.Val64(res_v) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3, 11), val, St.Val64(res_v), St.regs.get.set.eq(rs3_r, 11, val, {==}), eval)
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(a)), a,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len)),
      Op.u32.from_to_nat(a))
  +hc4: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs3)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3_0, erip3) :
      Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4_raw)
  +hs13 = XSt.steps.trans(k12, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), hs12, hs3)
  +elen_all: {Nat.add(Nat.add(List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), bs3)), List.length(&2, Word(8n), bs4)) == List.length(&2, Word(8n), bs_all) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), bs3)), List.length(&2, Word(8n), bs4)),
      Nat.add(List.length(&2, Word(8n), bs12), Nat.add(List.length(&2, Word(8n), bs3), List.length(&2, Word(8n), bs4))),
      List.length(&2, Word(8n), bs_all),
      K.add.assoc(List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), bs3), List.length(&2, Word(8n), bs4)),
      Equal.trans(Nat,
        Nat.add(List.length(&2, Word(8n), bs12), Nat.add(List.length(&2, Word(8n), bs3), List.length(&2, Word(8n), bs4))),
        List.length(&2, Word(8n), K.app(Word(8n), bs12, K.app(Word(8n), bs3, bs4))),
        List.length(&2, Word(8n), bs_all),
        Equal.trans(Nat,
          Nat.add(List.length(&2, Word(8n), bs12), Nat.add(List.length(&2, Word(8n), bs3), List.length(&2, Word(8n), bs4))),
          Nat.add(List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), K.app(Word(8n), bs3, bs4))),
          List.length(&2, Word(8n), K.app(Word(8n), bs12, K.app(Word(8n), bs3, bs4))),
          Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, Word(8n), bs12), z),
            Nat.add(List.length(&2, Word(8n), bs3), List.length(&2, Word(8n), bs4)), List.length(&2, Word(8n), K.app(Word(8n), bs3, bs4)),
            Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs3, bs4)), Nat.add(List.length(&2, Word(8n), bs3), List.length(&2, Word(8n), bs4)), Op.list.len.kapp(Word(8n), bs3, bs4))),
          Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs12, K.app(Word(8n), bs3, bs4))),
            Nat.add(List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), K.app(Word(8n), bs3, bs4))),
            Op.list.len.kapp(Word(8n), bs12, K.app(Word(8n), bs3, bs4)))),
        Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), K.app(Word(8n), bs12, K.app(Word(8n), bs3, bs4)), bs_all,
          Equal.trans(Bs(), K.app(Word(8n), bs12, K.app(Word(8n), bs3, bs4)), K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))), bs_all,
            K.app.assoc(Word(8n), bs1, bs2, K.app(Word(8n), bs3, bs4)),
            Equal.sym(Bs(), bs_all, K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))), eb_all)))))
  Op.use_store(e, rs3, xbytes, bits, ctx, a, 11, rsp, rbp, rest, res_v,
    Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{res_v, rest}),
    Op.step.store_slot(e, rs3, xbytes, bits, ctx, a, 11, rsp, rbp, rest, res_v, {==}, ed,
      (%Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len) : {Nat.is_le(List.length(&2, Sx.Wasm.Value, rest), _) == True{} : Bool}; K.le.refl(List.length(&2, Sx.Wasm.Value, rest))),
      ev3, hfs, hok, hp3, hstk3, cs, hc4),
    +k4 => +rs4 => +xb4 => hle4 => hs4 => erip4 => hp4 => hbel4 => hstk4 =>
      +erip4_bs4: {XE.Regs.rip(rs4) == Word.add(64n, rip3_0, XW.U64.from_nat(List.length(&2, Word(8n), bs4))) : Word(64n)} =
        (%erip3 : {XE.Regs.rip(rs4) == Word.add(64n, _, XW.U64.from_nat(List.length(&2, Word(8n), bs4))) : Word(64n)};
         %Equal.sym(Bs(), bs4, Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11)), eb4) :
           {XE.Regs.rip(rs4) == Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(List.length(&2, Word(8n), _))) : Word(64n)}; erip4)
      +erip_all: {XE.Regs.rip(rs4) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, rip3_0, XW.U64.from_nat(List.length(&2, Word(8n), bs4))),
          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))), erip4_bs4,
          Equal.trans(Word(64n), Word.add(64n, rip3_0, XW.U64.from_nat(List.length(&2, Word(8n), bs4))),
            Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), bs3)))), XW.U64.from_nat(List.length(&2, Word(8n), bs4))),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), bs4))), rip3_0,
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), bs3)))),
              Mc.add.rip.assoc(XE.Regs.rip(rs), List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), bs3))),
            Equal.trans(Word(64n),
              Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), bs3)))), XW.U64.from_nat(List.length(&2, Word(8n), bs4))),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Nat.add(List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), bs3)), List.length(&2, Word(8n), bs4)))),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
              Mc.add.rip.assoc(XE.Regs.rip(rs), Nat.add(List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), bs3)), List.length(&2, Word(8n), bs4)),
              Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)),
                Nat.add(Nat.add(List.length(&2, Word(8n), bs12), List.length(&2, Word(8n), bs3)), List.length(&2, Word(8n), bs4)),
                List.length(&2, Word(8n), bs_all), elen_all))))
      +k_all = Nat.add(Nat.add(k12, 1n), k4)
      (k_all, (rs4, (xb4, (bits,
        (Op.nat.ge1.add_l(Nat.add(k12, 1n), k4, Op.nat.ge1.add_r(k12, 1n, {==})),
        (K.le.trans(k_all, 8n, 24n, Op.nat.le.add(Nat.add(k12, 1n), 6n, k4, 2n, Op.nat.le.add(k12, 5n, 1n, 1n, hle12, {==}), hle4), {==}),
        (XSt.steps.trans(Nat.add(k12, 1n), k4, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xb4, bits), hs13, hs4),
        (erip_all, (hp4, (hbel4, hstk4)))))))))))

# Helper: split CodeSpan across 4 chained pure.then blocks (bs1 ++ bs2 ++ bs3 ++ bs4)
def code_span.split4(+bs_all: Bs(), +bs1: Bs(), +bs2: Bs(), +bs3: Bs(), +bs4: Bs(),
  +eb: {bs_all == K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))) : Bs()},
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n),
  +hc: Mc.CodeSpan(bs_all, bss, lo, hi, m0, rip)) ->
  K.P2(Mc.CodeSpan(bs1, bss, lo, hi, m0, rip),
  K.P2(Mc.CodeSpan(bs2, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), bs1)))),
  K.P2(Mc.CodeSpan(bs3, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2))))),
       Mc.CodeSpan(bs4, bss, lo, hi, m0, Word.add(64n, Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))), XW.U64.from_nat(List.length(&2, Word(8n), bs3))))))):
  +eb_12: {bs_all == K.app(Word(8n), K.app(Word(8n), bs1, bs2), K.app(Word(8n), bs3, bs4)) : Bs()} =
    Equal.trans(Bs(), bs_all, K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))), K.app(Word(8n), K.app(Word(8n), bs1, bs2), K.app(Word(8n), bs3, bs4)),
      eb, Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), bs1, bs2), K.app(Word(8n), bs3, bs4)), K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))),
        K.app.assoc(Word(8n), bs1, bs2, K.app(Word(8n), bs3, bs4))))
  +p_a = Mc.code_span.split_k(K.app(Word(8n), bs1, bs2), K.app(Word(8n), bs3, bs4), bss, lo, hi, m0, rip,
    (%eb_12 : Mc.CodeSpan(_, bss, lo, hi, m0, rip); hc))
  +rip12 = Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2))))
  +hc12 = Op.p2.fst(Mc.CodeSpan(K.app(Word(8n), bs1, bs2), bss, lo, hi, m0, rip), Mc.CodeSpan(K.app(Word(8n), bs3, bs4), bss, lo, hi, m0, rip12), p_a)
  +hc34 = Op.p2.snd(Mc.CodeSpan(K.app(Word(8n), bs1, bs2), bss, lo, hi, m0, rip), Mc.CodeSpan(K.app(Word(8n), bs3, bs4), bss, lo, hi, m0, rip12), p_a)
  +p_12 = Mc.code_span.split_k(bs1, bs2, bss, lo, hi, m0, rip, hc12)
  +p_34 = Mc.code_span.split_k(bs3, bs4, bss, lo, hi, m0, rip12, hc34)
  (Op.p2.fst(Mc.CodeSpan(bs1, bss, lo, hi, m0, rip), Mc.CodeSpan(bs2, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), bs1)))), p_12),
  (Op.p2.snd(Mc.CodeSpan(bs1, bss, lo, hi, m0, rip), Mc.CodeSpan(bs2, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), bs1)))), p_12),
  (Op.p2.fst(Mc.CodeSpan(bs3, bss, lo, hi, m0, rip12), Mc.CodeSpan(bs4, bss, lo, hi, m0, Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), p_34),
   Op.p2.snd(Mc.CodeSpan(bs3, bss, lo, hi, m0, rip12), Mc.CodeSpan(bs4, bss, lo, hi, m0, Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), p_34))))

def pure.bs.then3(-f1: Ob.Out -> Ob.Out, -f2: Ob.Out -> Ob.Out, -f3: Ob.Out -> Ob.Out, -f4: Ob.Out -> Ob.Out,
  p1: Xe.Pure(f1), p2: Xe.Pure(f2), p3: Xe.Pure(f3), p4: Xe.Pure(f4)) ->
  {Xe.pure.bs(o => f4(f3(f2(f1(o)))), Xe.pure.then(f1, o => f4(f3(f2(o))), p1, Xe.pure.then(f2, o => f4(f3(o)), p2, Xe.pure.then(f3, f4, p3, p4)))) ==
   K.app(Word(8n), Xe.pure.bs(f1, p1), K.app(Word(8n), Xe.pure.bs(f2, p2), K.app(Word(8n), Xe.pure.bs(f3, p3), Xe.pure.bs(f4, p4)))) : Bs()}:
  Op.pure.bs.then4_nested(f1, f2, f3, f4, p1, p2, p3, p4)

def pure.bs.then6_group(-f1: Ob.Out -> Ob.Out, -f2: Ob.Out -> Ob.Out, -f3: Ob.Out -> Ob.Out, -f4: Ob.Out -> Ob.Out, -f5: Ob.Out -> Ob.Out, -f6: Ob.Out -> Ob.Out,
  p1: Xe.Pure(f1), p2: Xe.Pure(f2), p3: Xe.Pure(f3), p4: Xe.Pure(f4), p5: Xe.Pure(f5), p6: Xe.Pure(f6)) ->
  {Xe.pure.bs(o => f6(f5(f4(f3(f2(f1(o)))))),
     Xe.pure.then(f1, o => f6(f5(f4(f3(f2(o))))), p1,
       Xe.pure.then(f2, o => f6(f5(f4(f3(o)))), p2,
         Xe.pure.then(f3, o => f6(f5(f4(o))), p3,
           Xe.pure.then(f4, o => f6(f5(o)), p4,
             Xe.pure.then(f5, f6, p5, p6)))))) ==
   K.app(Word(8n), K.app(Word(8n), Xe.pure.bs(f1, p1), Xe.pure.bs(f2, p2)),
     K.app(Word(8n), K.app(Word(8n), Xe.pure.bs(f3, p3), Xe.pure.bs(f4, p4)),
       K.app(Word(8n), Xe.pure.bs(f5, p5), Xe.pure.bs(f6, p6)))) : Bs()}:
  (+b1, _) = p1
  (+b2, _) = p2
  (+b3, _) = p3
  (+b4, _) = p4
  (+b5, _) = p5
  (+b6, _) = p6
  +e34 = Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), b3, b4), K.app(Word(8n), b5, b6)),
    K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, b6))),
    K.app.assoc(Word(8n), b3, b4, K.app(Word(8n), b5, b6)))
  Equal.trans(Bs(),
    K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, b6))))),
    K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), K.app(Word(8n), b3, b4), K.app(Word(8n), b5, b6)))),
    K.app(Word(8n), K.app(Word(8n), b1, b2), K.app(Word(8n), K.app(Word(8n), b3, b4), K.app(Word(8n), b5, b6))),
    Equal.cong(Bs(), Bs(), z => K.app(Word(8n), b1, K.app(Word(8n), b2, z)),
      K.app(Word(8n), b3, K.app(Word(8n), b4, K.app(Word(8n), b5, b6))),
      K.app(Word(8n), K.app(Word(8n), b3, b4), K.app(Word(8n), b5, b6)), e34),
    Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), b1, b2), K.app(Word(8n), K.app(Word(8n), b3, b4), K.app(Word(8n), b5, b6))),
      K.app(Word(8n), b1, K.app(Word(8n), b2, K.app(Word(8n), K.app(Word(8n), b3, b4), K.app(Word(8n), b5, b6)))),
      K.app.assoc(Word(8n), b1, b2, K.app(Word(8n), K.app(Word(8n), b3, b4), K.app(Word(8n), b5, b6)))))

def dec.alu.add(pre: Nat, rex: XD.Rex, bs: Bs()) ->
  {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(1)), bs) == XD.Decode.alu_rm_r(pre, XS.AluOp.add{}, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>}:
  match rex:
    case XD.Rex{_, _, _, _, _}: {==}

def heap_addr.ge(+idx: U32, +off: U32) ->
  {Word.add(64n, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), XW.U64.sext32(H.bits(0))) ==
   Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)}:
  X.adc.zero(64n, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))))

def heap_addr.ge.nc(+idx: U32, +off: U32, hnc: {H.carry(idx, off) == False{} : Bool}) ->
  {Word.add(64n, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), XW.U64.sext32(H.bits(0))) == H.W64(512, U32.add(idx, off)) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.add(64n, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), XW.U64.sext32(H.bits(0))),
    Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))),
    H.W64(512, U32.add(idx, off)),
    heap_addr.ge(idx, off),
    Equal.trans(Word(64n),
      Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))),
      Word.add(64n, H.W64(512, 0), H.W64(0, U32.add(idx, off))),
      H.W64(512, U32.add(idx, off)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, H.W64(512, 0), z),
        Word.add(64n, H.W64(0, idx), H.W64(0, off)), H.W64(0, U32.add(idx, off)), add_w64_0.nc(idx, off, hnc)),
      base_idx.eq(512, U32.add(idx, off))))

def MemLoadPreGeOk(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs: Bs(), +idx: U32, +off: U32, +rest: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs4 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 5n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits)),
    K.P2({XE.Regs.rip(rs4) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs4, rsp, rbp),
    K.P2({XE.Regs.get(rs4, 11) == Word.add(64n, H.W64(0, idx), H.W64(0, off)) : Word(64n)},
    K.P2(Op.SlotRegsEx(rs, rs4, 3),
         Iv.StackRel(rs4, xbytes, rbp, ctx, rest))))))))>>

def use_mem_load_pre_ge(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs: Bs(), +idx: U32, +off: U32, +rest: List<&2, Sx.Wasm.Value>,
  -R: Data, p: MemLoadPreGeOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs, idx, off, rest),
  f: @+k: Nat -> @+rs4: XE.Regs ->
    {Nat.is_ge(k, 1n) == True{} : Bool} -> {Nat.is_le(k, 5n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits)) ->
    {XE.Regs.rip(rs4) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)} ->
    Iv.PinnedRegs(rs4, rsp, rbp) -> {XE.Regs.get(rs4, 11) == Word.add(64n, H.W64(0, idx), H.W64(0, off)) : Word(64n)} ->
    Op.SlotRegsEx(rs, rs4, 3) -> Iv.StackRel(rs4, xbytes, rbp, ctx, rest) -> R) -> R:
  (+k, (+rs4, (hge, (hle, (hs, (erip, (hp, (e11, (hex, hstk))))))))) = p
  f(k, rs4, hge, hle, hs, erip, hp, e11, hex, hstk)

def step.mem_load_pre_ge(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>,
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, rest),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc12: Mc.CodeSpan(K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +hc34: Mc.CodeSpan(K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(3, off, o), Xe.pure.imm32(3, off)), Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11)))))))) ->
  MemLoadPreGeOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    K.app(Word(8n),
      K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))),
      K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(3, off, o), Xe.pure.imm32(3, off)), Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3)))),
    idx, off, rest):
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.X.imm32(3, off, o), Xe.pure.imm32(3, off))
  +bs4 = Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3))
  +bs34 = K.app(Word(8n), bs3, bs4)
  +bs14 = K.app(Word(8n), bs12, bs34)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +p12 = Mc.code_span.split_k(bs1, bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc12)
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), p12)
  +hc2 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1), p12)
  +p34 = Mc.code_span.split_k(bs3, bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12, hc34)
  +hc3_raw = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), p34)
  +hc4_raw = Op.p2.snd(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), p34)
  +elen3: {List.length(&2, Word(8n), bs3) == 5n : Nat} = {==}
  use_mem_load_pre(e, rs, xbytes, bits, rsp, rbp, ctx, bs12, idx, rest,
    MemLoadPreGeOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs14, idx, off, rest),
    step.mem_load_pre(e, rs, xbytes, bits, ctx, a, rsp, rbp, idx, rest, ev_a, hfs, hp, hstk, cs, hc1, hc2),
    +k12 => +rs2 => hge12 => hle12 => hs12 => +erip2 => +hp2 => +e11_2 => hex2 => hstk2 =>
      +rip3 = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n))
      +rs3_r = XE.Regs.set_rip(rs2, rip3)
      +rs3 = XE.Regs.set(rs3_r, 3, H.W64(0, off))
      +hs3 = Mc.step.imm32(e, rs2, xbytes, bits, 3, off, {==}, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip12, erip2) : Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_raw))
      +rip3_0 = Word.add(64n, rip12, XW.U64.from_nat(5n))
      +erip3: {XE.Regs.rip(rs3) == rip3_0 : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3, rip3_0,
          Equal.trans(Word(64n), XE.Regs.rip(rs3), XE.Regs.rip(rs3_r), rip3, St.regs.rip.set(rs3_r, 3, H.W64(0, off), {==}), Mc.regs.rip.set_rip(rs2, rip3)),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(5n)), XE.Regs.rip(rs2), rip12, erip2))
      +hp3 = Iv.pinned.set_reg_other(rs3_r, rsp, rbp, 3, H.W64(0, off), Iv.pinned.set_rip(rs2, rsp, rbp, rip3, hp2), {==}, {==}, {==}, {==}, {==}, {==}, {==})
      +hex3: Op.SlotRegsEx(rs, rs3, 3) = Op.slot_regs_eq.set_reserved(rs, rs3_r, 3, H.W64(0, off), {==}, {==}, Op.slot_regs_eq.set_rip(rs, rs2, rip3, hex2))
      +e3_3: {XE.Regs.get(rs3, 3) == H.W64(0, off) : Word(64n)} = St.regs.get.set.eq(rs3_r, 3, H.W64(0, off), {==})
      +e11_3: {XE.Regs.get(rs3, 11) == H.W64(0, idx) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs3, 11), XE.Regs.get(rs3_r, 11), H.W64(0, idx),
          St.regs.get.set.ne(rs3_r, 3, 11, H.W64(0, off), {==}, {==}, {==}),
          Equal.trans(Word(64n), XE.Regs.get(rs3_r, 11), XE.Regs.get(rs2, 11), H.W64(0, idx),
            St.regs.get.set_rip(rs2, 11, rip3), e11_2))
      +sum = Word.add(64n, H.W64(0, idx), H.W64(0, off))
      +fl = XW.Flags.add(64n, H.W64(0, idx), H.W64(0, off), sum)
      +rip4 = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(3n))
      +rs4_r = XE.Regs.set_rip(rs3, rip4)
      +rs4_f = XE.Regs.set_flags(rs4_r, fl)
      +rs4 = XE.Regs.set(rs4_f, 11, sum)
      +hev4: {XE.Alu.eval64(XS.AluOp.add{}, XE.Regs.get(rs3, 11), XE.Regs.get(rs3, 3)) == XE.AluRes{sum, fl, True{}} : XE.AluRes} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs3, 11), H.W64(0, idx), e11_3) : {XE.Alu.eval64(XS.AluOp.add{}, _, XE.Regs.get(rs3, 3)) == XE.AluRes{sum, fl, True{}} : XE.AluRes};
         %Equal.sym(Word(64n), XE.Regs.get(rs3, 3), H.W64(0, off), e3_3) : {XE.Alu.eval64(XS.AluOp.add{}, H.W64(0, idx), _) == XE.AluRes{sum, fl, True{}} : XE.AluRes}; {==})
      +hs4 = Op.step.alu64.w(e, rs3, xbytes, bits, 1, XS.AluOp.add{}, 11, 3, sum, fl, dec.alu.add, hev4, {==}, {==}, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip3_0, erip3) : Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4_raw))
      +erip4: {XE.Regs.rip(rs4) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs14))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, rip3_0, XW.U64.from_nat(3n)),
          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs14))),
          Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4, Word.add(64n, rip3_0, XW.U64.from_nat(3n)),
            Equal.trans(Word(64n), XE.Regs.rip(rs4), XE.Regs.rip(rs4_f), rip4, St.regs.rip.set(rs4_f, 11, sum, {==}),
              Equal.trans(Word(64n), XE.Regs.rip(rs4_f), XE.Regs.rip(rs4_r), rip4, St.regs.rip.set_flags(rs4_r, fl), Mc.regs.rip.set_rip(rs3, rip4))),
            Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(3n)), XE.Regs.rip(rs3), rip3_0, erip3)),
          Equal.trans(Word(64n), Word.add(64n, rip3_0, XW.U64.from_nat(3n)),
            Word.add(64n, rip12, XW.U64.from_nat(8n)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs14))),
            Mc.add.rip.assoc(rip12, 5n, 3n),
            Equal.trans(Word(64n), Word.add(64n, rip12, XW.U64.from_nat(8n)),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(List.length(&2, Word(8n), bs12), 8n))),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs14))),
              Mc.add.rip.assoc(XE.Regs.rip(rs), List.length(&2, Word(8n), bs12), 8n),
              Equal.cong(Nat, Word(64n), z => Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(z)),
                Nat.add(List.length(&2, Word(8n), bs12), 8n), List.length(&2, Word(8n), bs14),
                Equal.sym(Nat, List.length(&2, Word(8n), bs14), Nat.add(List.length(&2, Word(8n), bs12), 8n),
                  Op.list.len.kapp(Word(8n), bs12, bs34))))))
      +hp4 = Iv.pinned.set_reg_other(rs4_f, rsp, rbp, 11, sum, Iv.pinned.set_flags(rs4_r, rsp, rbp, fl, Iv.pinned.set_rip(rs3, rsp, rbp, rip4, hp3)), {==}, {==}, {==}, {==}, {==}, {==}, {==})
      +hex4: Op.SlotRegsEx(rs, rs4, 3) =
        Op.slot_regs_eq.set_reserved(rs, rs4_f, 11, sum, {==}, {==}, Op.slot_regs_eq.set_flags(rs, rs4_r, fl, Op.slot_regs_eq.set_rip(rs, rs3, rip4, hex3)))
      +e11_4: {XE.Regs.get(rs4, 11) == sum : Word(64n)} = St.regs.get.set.eq(rs4_f, 11, sum, {==})
      +k13 = Nat.add(k12, 1n)
      +k14 = Nat.add(k13, 1n)
      +hs13 = XSt.steps.trans(k12, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), hs12, hs3)
      +hs14 = XSt.steps.trans(k13, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits), hs13, hs4)
      (k14, (rs4,
        (Op.nat.ge1.add_r(k13, 1n, {==}),
        (Op.nat.le.add(k13, 4n, 1n, 1n, Op.nat.le.add(k12, 3n, 1n, 1n, hle12, {==}), {==}),
        (hs14,
        (erip4, (hp4, (e11_4, (hex4, stack_rel.of_eq(rs, rs4, xbytes, rbp, ctx, rest, hstk, hex4)))))))))))

# 3A-1. load{off} (ok & trap)
def step.instr.load.ok.lt(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>, +wmem: WmM.Wasm.Bytes,
  +ho: {U32.is_lt(off, 2147483648) == True{} : Bool},
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool},
  +hmb: St.MemBytes(xbytes, 512, wmem),
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, a),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load.lt(off, ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load.lt(off, ctx, a)),
    Con{Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, off)))}, rest}):
  (+ev_a_raw, +hstk_r) = hstk
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs3 = Xe.pure.bs(o => Ob.X.load_idx(11, 12, 11, off, o), Xe.pure.load_idx(11, 12, 11, off))
  +bs4 = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11))
  +bs_all = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load.lt(off, ctx, a))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.X.load_idx(11, 12, 11, off, o), o => Ob.Store.slot(ctx, a, 11, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.load_idx(11, 12, 11, off), Xe.pure.store_slot(ctx, a, 11))
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(a)), a,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len)),
      Op.u32.from_to_nat(a))
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)} =
    (%ed : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; ev_a_raw)
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2))))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hc3_raw = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), hcs34)
  +hc4_raw = Op.p2.snd(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), hcs34)
  +nc_pair = Iv.fits.no_carry8(env.p0(e), idx, off, hp0, hfits)
  +hnc_io = Op.p2.fst({H.carry(idx, off) == False{} : Bool}, {H.carry(U32.add(idx, off), 7) == False{} : Bool}, nc_pair)
  +hnc7 = Op.p2.snd({H.carry(idx, off) == False{} : Bool}, {H.carry(U32.add(idx, off), 7) == False{} : Bool}, nc_pair)
  +res_v: Sx.Wasm.Value = Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, off)))}
  use_mem_load_pre(e, rs, xbytes, bits, rsp, rbp, ctx, K.app(Word(8n), bs1, bs2), idx, rest,
    Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{res_v, rest}),
    step.mem_load_pre(e, rs, xbytes, bits, ctx, a, rsp, rbp, idx, rest, ev_a, hfs, hp, hstk_r, cs, hc1, hc2),
    +k12 => +rs2 => hge12 => hle12 => hs12 => +erip2 => +hp2 => +e11 => hex2 => hstk2 =>
      +er12 = pinned.r12(rs2, rsp, rbp, hp2)
      +addr2 = Word.add(64n, Word.add(64n, XE.Regs.get(rs2, 12), XE.Regs.get(rs2, 11)), XW.U64.sext32(H.bits(off)))
      +eaddr_heap: {addr2 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs2, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs2, 11)), XW.U64.sext32(H.bits(off))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs2, 11), H.W64(0, idx), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(off))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         heap_addr.eq(idx, off, ho))
      +eaddr_nc: {addr2 == H.W64(512, U32.add(idx, off)) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs2, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs2, 11)), XW.U64.sext32(H.bits(off))) == H.W64(512, U32.add(idx, off)) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs2, 11), H.W64(0, idx), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(off))) == H.W64(512, U32.add(idx, off)) : Word(64n)};
         heap_addr.nc(idx, off, ho, hnc_io))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr2, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), addr2, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), H.W64(0, 8), True{}, False{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), True{},
           env.can.heap(e, idx, off, 8, True{}, False{}, hp0, hcode), hfits))
      +hs3 = Mc.step.load_idx.r12.ok(e, rs2, xbytes, bits, off, hcan, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip12, erip2) : Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_raw))
      +eval: {St.Bytes.load64(xbytes, addr2) == St.Val64(res_v) : Word(64n)} =
        Equal.trans(Word(64n), St.Bytes.load64(xbytes, addr2), St.Bytes.load64(xbytes, H.W64(512, U32.add(idx, off))), St.Val64(res_v),
          Equal.cong(Word(64n), Word(64n), z => St.Bytes.load64(xbytes, z), addr2, H.W64(512, U32.add(idx, off)), eaddr_nc),
          Equal.trans(Word(64n), St.Bytes.load64(xbytes, H.W64(512, U32.add(idx, off))),
            WmM.Wasm.Bytes.read(8n, False{}, wmem, H.W64(0, U32.add(idx, off))),
            WmM.Wasm.Bytes.read(8n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, off))),
            Iv.mem_bytes.load64(xbytes, 512, wmem, U32.add(idx, off), hmb, hnc7),
            Equal.cong(Word(64n), Word(64n), z => WmM.Wasm.Bytes.read(8n, False{}, wmem, z),
              H.W64(0, U32.add(idx, off)), Word.add(64n, H.W64(0, idx), H.W64(0, off)),
              Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, off)), H.W64(0, U32.add(idx, off)), add_w64_0.nc(idx, off, hnc_io)))))
      step.mem_load_finish(e, rs, rs2, xbytes, bits, ctx, a, rsp, rbp, bs_all, bs1, bs2, bs3, bs4,
        k12, 8n, St.Bytes.load64(xbytes, addr2), res_v, rest, ea_len, eb, {==}, eval,
        hge12, K.le.trans(k12, 3n, 5n, hle12, {==}), hs12, erip2, hp2, hstk2, hs3, hfs, hok, cs, hc4_raw, {==}))

def step.instr.load.ok.ge(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>, +wmem: WmM.Wasm.Bytes,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool},
  +hmb: St.MemBytes(xbytes, 512, wmem),
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, a),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, 0, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.load.ge(off, ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, 0, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.load.ge(off, ctx, a)),
    Con{Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, off)))}, rest}):
  (+ev_a_raw, +hstk_r) = hstk
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.X.imm32(3, off, o), Xe.pure.imm32(3, off))
  +bs4 = Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3))
  +bs34 = K.app(Word(8n), bs3, bs4)
  +bs5 = Xe.pure.bs(o => Ob.X.load_idx(11, 12, 11, 0, o), Xe.pure.load_idx(11, 12, 11, 0))
  +bs6 = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11))
  +bs_all = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, 0, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.load.ge(off, ctx, a))
  +eb = pure.bs.then6_group(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.X.imm32(3, off, o), o => Ob.X.rr64(1, 11, 3, o), o => Ob.X.load_idx(11, 12, 11, 0, o), o => Ob.Store.slot(ctx, a, 11, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.imm32(3, off), Xe.pure.rr64(1, 11, 3), Xe.pure.load_idx(11, 12, 11, 0), Xe.pure.store_slot(ctx, a, 11))
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(a)), a,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len)),
      Op.u32.from_to_nat(a))
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)} =
    (%ed : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; ev_a_raw)
  +hcs = code_span.split4(bs_all, bs12, bs34, bs5, bs6, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +rip14 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs12, bs34))))
  +hc12 = Op.p2.fst(Mc.CodeSpan(bs12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14),
         Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5)))))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14),
         Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5)))))), hcs)
  +hc34 = Op.p2.fst(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14),
         Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5))))), hcs234)
  +hcs56 = Op.p2.snd(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14),
         Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5))))), hcs234)
  +hc5_raw = Op.p2.fst(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14),
    Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5)))), hcs56)
  +hc6_raw = Op.p2.snd(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14),
    Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5)))), hcs56)
  +nc_pair = Iv.fits.no_carry8(env.p0(e), idx, off, hp0, hfits)
  +hnc_io = Op.p2.fst({H.carry(idx, off) == False{} : Bool}, {H.carry(U32.add(idx, off), 7) == False{} : Bool}, nc_pair)
  +hnc7 = Op.p2.snd({H.carry(idx, off) == False{} : Bool}, {H.carry(U32.add(idx, off), 7) == False{} : Bool}, nc_pair)
  +res_v: Sx.Wasm.Value = Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, off)))}
  use_mem_load_pre_ge(e, rs, xbytes, bits, rsp, rbp, ctx, K.app(Word(8n), bs12, bs34), idx, off, rest,
    Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{res_v, rest}),
    step.mem_load_pre_ge(e, rs, xbytes, bits, ctx, a, off, rsp, rbp, idx, rest, ev_a, hfs, hp, hstk_r, cs, hc12, hc34),
    +k14 => +rs4 => hge14 => hle14 => hs14 => +erip4 => +hp4 => +e11 => hex4 => hstk4 =>
      +er12 = pinned.r12(rs4, rsp, rbp, hp4)
      +addr4 = Word.add(64n, Word.add(64n, XE.Regs.get(rs4, 12), XE.Regs.get(rs4, 11)), XW.U64.sext32(H.bits(0)))
      +eaddr_heap: {addr4 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs4, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs4, 11)), XW.U64.sext32(H.bits(0))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs4, 11), Word.add(64n, H.W64(0, idx), H.W64(0, off)), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(0))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         heap_addr.ge(idx, off))
      +eaddr_nc: {addr4 == H.W64(512, U32.add(idx, off)) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs4, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs4, 11)), XW.U64.sext32(H.bits(0))) == H.W64(512, U32.add(idx, off)) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs4, 11), Word.add(64n, H.W64(0, idx), H.W64(0, off)), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(0))) == H.W64(512, U32.add(idx, off)) : Word(64n)};
         heap_addr.ge.nc(idx, off, hnc_io))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr4, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), addr4, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), H.W64(0, 8), True{}, False{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), True{},
           env.can.heap(e, idx, off, 8, True{}, False{}, hp0, hcode), hfits))
      +hs5 = Mc.step.load_idx.r12.ok(e, rs4, xbytes, bits, 0, hcan, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip14, erip4) : Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc5_raw))
      +eval: {St.Bytes.load64(xbytes, addr4) == St.Val64(res_v) : Word(64n)} =
        Equal.trans(Word(64n), St.Bytes.load64(xbytes, addr4), St.Bytes.load64(xbytes, H.W64(512, U32.add(idx, off))), St.Val64(res_v),
          Equal.cong(Word(64n), Word(64n), z => St.Bytes.load64(xbytes, z), addr4, H.W64(512, U32.add(idx, off)), eaddr_nc),
          Equal.trans(Word(64n), St.Bytes.load64(xbytes, H.W64(512, U32.add(idx, off))),
            WmM.Wasm.Bytes.read(8n, False{}, wmem, H.W64(0, U32.add(idx, off))),
            WmM.Wasm.Bytes.read(8n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, off))),
            Iv.mem_bytes.load64(xbytes, 512, wmem, U32.add(idx, off), hmb, hnc7),
            Equal.cong(Word(64n), Word(64n), z => WmM.Wasm.Bytes.read(8n, False{}, wmem, z),
              H.W64(0, U32.add(idx, off)), Word.add(64n, H.W64(0, idx), H.W64(0, off)),
              Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, off)), H.W64(0, U32.add(idx, off)), add_w64_0.nc(idx, off, hnc_io)))))
      step.mem_load_finish(e, rs, rs4, xbytes, bits, ctx, a, rsp, rbp, bs_all, bs12, bs34, bs5, bs6,
        k14, 8n, St.Bytes.load64(xbytes, addr4), res_v, rest, ea_len, eb, {==}, eval,
        hge14, hle14, hs14, erip4, hp4, hstk4, hs5, hfs, hok, cs, hc6_raw, {==}))

def step.instr.load.ok.if(lt: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>, +wmem: WmM.Wasm.Bytes,
  +elt: {U32.is_lt(off, 2147483648) == lt : Bool},
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool},
  +hmb: St.MemBytes(xbytes, 512, wmem),
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, a),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.load(off, ctx, a, o), Xe.pure.load(off, ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Emit.load(off, ctx, a, o), Xe.pure.load(off, ctx, a)),
    Con{Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, off)))}, rest}):
  match lt elt:
    case True{} ho:
      +eb = Op.pure.if.t(U32.is_lt(off, 2147483648),
        o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))),
        o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, 0, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))),
        Xe.pure.load.lt(off, ctx, a), Xe.pure.load.ge(off, ctx, a), ho)
      %Equal.sym(Bs(), Xe.pure.bs(o => Ob.Emit.load(off, ctx, a, o), Xe.pure.load(off, ctx, a)),
        Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load.lt(off, ctx, a)), eb) :
        Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, _, Con{Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, off)))}, rest})
      step.instr.load.ok.lt(e, rs, xbytes, bits, ctx, a, off, rsp, rbp, idx, rest, wmem, ho, hp0, hcode, hfits, hmb, ea_len, hfs, hok, hp, hstk, cs,
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))
    case False{} hge:
      +eb = Op.pure.if.f(U32.is_lt(off, 2147483648),
        o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))),
        o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, 0, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))),
        Xe.pure.load.lt(off, ctx, a), Xe.pure.load.ge(off, ctx, a), hge)
      %Equal.sym(Bs(), Xe.pure.bs(o => Ob.Emit.load(off, ctx, a, o), Xe.pure.load(off, ctx, a)),
        Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, 0, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.load.ge(off, ctx, a)), eb) :
        Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, _, Con{Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, off)))}, rest})
      step.instr.load.ok.ge(e, rs, xbytes, bits, ctx, a, off, rsp, rbp, idx, rest, wmem, hp0, hcode, hfits, hmb, ea_len, hfs, hok, hp, hstk, cs,
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))

def step.instr.load.ok(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>, +wmem: WmM.Wasm.Bytes,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool},
  +hmb: St.MemBytes(xbytes, 512, wmem),
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, a),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.load(off, ctx, a, o), Xe.pure.load(off, ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Emit.load(off, ctx, a, o), Xe.pure.load(off, ctx, a)),
    Con{Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, off)))}, rest}):
  step.instr.load.ok.if(U32.is_lt(off, 2147483648), e, rs, xbytes, bits, ctx, a, off, rsp, rbp, idx, rest, wmem, {==}, hp0, hcode, hfits, hmb, ea_len, hfs, hok, hp, hstk, cs, hc)

def step.instr.load.trap.lt(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>,
  +ho: {U32.is_lt(off, 2147483648) == True{} : Bool},
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load.lt(off, ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  (+ev_a_raw, +hstk_r) = hstk
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs3 = Xe.pure.bs(o => Ob.X.load_idx(11, 12, 11, off, o), Xe.pure.load_idx(11, 12, 11, off))
  +bs4 = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11))
  +bs_all = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load.lt(off, ctx, a))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.X.load_idx(11, 12, 11, off, o), o => Ob.Store.slot(ctx, a, 11, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.load_idx(11, 12, 11, off), Xe.pure.store_slot(ctx, a, 11))
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(a)), a,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len)),
      Op.u32.from_to_nat(a))
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)} =
    (%ed : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; ev_a_raw)
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2))))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hc3_raw = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), hcs34)
  use_mem_load_pre(e, rs, xbytes, bits, rsp, rbp, ctx, K.app(Word(8n), bs1, bs2), idx, rest,
    Op.OpTrap(e, rs, xbytes, bits),
    step.mem_load_pre(e, rs, xbytes, bits, ctx, a, rsp, rbp, idx, rest, ev_a, hfs, hp, hstk_r, cs, hc1, hc2),
    +k12 => +rs2 => _ => hle12 => hs12 => +erip2 => +hp2 => +e11 => _ => _ =>
      +er12 = pinned.r12(rs2, rsp, rbp, hp2)
      +addr2 = Word.add(64n, Word.add(64n, XE.Regs.get(rs2, 12), XE.Regs.get(rs2, 11)), XW.U64.sext32(H.bits(off)))
      +eaddr_heap: {addr2 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs2, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs2, 11)), XW.U64.sext32(H.bits(off))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs2, 11), H.W64(0, idx), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(off))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         heap_addr.eq(idx, off, ho))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr2, XW.U64.from_nat(8n), True{}, False{}, False{}) == False{} : Bool} =
        (%Equal.sym(Word(64n), addr2, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == False{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), H.W64(0, 8), True{}, False{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), False{},
           env.can.heap(e, idx, off, 8, True{}, False{}, hp0, hcode), hfits))
      (k12, (Mc.StateOf(e, rs2, xbytes, bits),
        (K.le.trans(k12, 3n, 10n, hle12, {==}),
        (hs12, Mc.step.load_idx.r12.trap(e, rs2, xbytes, bits, off, hcan, cs,
          (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip12, erip2) : Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_raw)))))))

def step.instr.load.trap.ge(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, 0, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.load.ge(off, ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  (+ev_a_raw, +hstk_r) = hstk
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.X.imm32(3, off, o), Xe.pure.imm32(3, off))
  +bs4 = Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3))
  +bs34 = K.app(Word(8n), bs3, bs4)
  +bs5 = Xe.pure.bs(o => Ob.X.load_idx(11, 12, 11, 0, o), Xe.pure.load_idx(11, 12, 11, 0))
  +bs6 = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11))
  +bs_all = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, 0, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.load.ge(off, ctx, a))
  +eb = pure.bs.then6_group(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.X.imm32(3, off, o), o => Ob.X.rr64(1, 11, 3, o), o => Ob.X.load_idx(11, 12, 11, 0, o), o => Ob.Store.slot(ctx, a, 11, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.imm32(3, off), Xe.pure.rr64(1, 11, 3), Xe.pure.load_idx(11, 12, 11, 0), Xe.pure.store_slot(ctx, a, 11))
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(a)), a,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len)),
      Op.u32.from_to_nat(a))
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)} =
    (%ed : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; ev_a_raw)
  +hcs = code_span.split4(bs_all, bs12, bs34, bs5, bs6, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +rip14 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs12, bs34))))
  +hc12 = Op.p2.fst(Mc.CodeSpan(bs12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14),
         Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5)))))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14),
         Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5)))))), hcs)
  +hc34 = Op.p2.fst(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14),
         Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5))))), hcs234)
  +hcs56 = Op.p2.snd(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14),
         Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5))))), hcs234)
  +hc5_raw = Op.p2.fst(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14),
    Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5)))), hcs56)
  use_mem_load_pre_ge(e, rs, xbytes, bits, rsp, rbp, ctx, K.app(Word(8n), bs12, bs34), idx, off, rest,
    Op.OpTrap(e, rs, xbytes, bits),
    step.mem_load_pre_ge(e, rs, xbytes, bits, ctx, a, off, rsp, rbp, idx, rest, ev_a, hfs, hp, hstk_r, cs, hc12, hc34),
    +k14 => +rs4 => _ => hle14 => hs14 => +erip4 => +hp4 => +e11 => _ => _ =>
      +er12 = pinned.r12(rs4, rsp, rbp, hp4)
      +addr4 = Word.add(64n, Word.add(64n, XE.Regs.get(rs4, 12), XE.Regs.get(rs4, 11)), XW.U64.sext32(H.bits(0)))
      +eaddr_heap: {addr4 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs4, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs4, 11)), XW.U64.sext32(H.bits(0))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs4, 11), Word.add(64n, H.W64(0, idx), H.W64(0, off)), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(0))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         heap_addr.ge(idx, off))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr4, XW.U64.from_nat(8n), True{}, False{}, False{}) == False{} : Bool} =
        (%Equal.sym(Word(64n), addr4, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == False{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), H.W64(0, 8), True{}, False{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), False{},
           env.can.heap(e, idx, off, 8, True{}, False{}, hp0, hcode), hfits))
      (k14, (Mc.StateOf(e, rs4, xbytes, bits),
        (K.le.trans(k14, 5n, 10n, hle14, {==}),
        (hs14, Mc.step.load_idx.r12.trap(e, rs4, xbytes, bits, 0, hcan, cs,
          (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip14, erip4) : Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc5_raw)))))))

def step.instr.load.trap.if(lt: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>,
  +elt: {U32.is_lt(off, 2147483648) == lt : Bool},
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.load(off, ctx, a, o), Xe.pure.load(off, ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  match lt elt:
    case True{} ho:
      +eb = Op.pure.if.t(U32.is_lt(off, 2147483648),
        o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))),
        o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, 0, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))),
        Xe.pure.load.lt(off, ctx, a), Xe.pure.load.ge(off, ctx, a), ho)
      step.instr.load.trap.lt(e, rs, xbytes, bits, ctx, a, off, rsp, rbp, idx, rest, ho, hp0, hcode, hfits, ea_len, hfs, hp, hstk, cs,
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))
    case False{} hge:
      +eb = Op.pure.if.f(U32.is_lt(off, 2147483648),
        o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))),
        o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 12, 11, 0, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))),
        Xe.pure.load.lt(off, ctx, a), Xe.pure.load.ge(off, ctx, a), hge)
      step.instr.load.trap.ge(e, rs, xbytes, bits, ctx, a, off, rsp, rbp, idx, rest, hp0, hcode, hfits, ea_len, hfs, hp, hstk, cs,
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))

def step.instr.load.trap(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.load(off, ctx, a, o), Xe.pure.load(off, ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  step.instr.load.trap.if(U32.is_lt(off, 2147483648), e, rs, xbytes, bits, ctx, a, off, rsp, rbp, idx, rest, {==}, hp0, hcode, hfits, ea_len, hfs, hp, hstk, cs, hc)

# 3A-2. load8{} (ok & trap)
def step.instr.load8.ok(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>, +wmem: WmM.Wasm.Bytes,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == True{} : Bool},
  +hmb: St.MemBytes(xbytes, 512, wmem),
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, a),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load8_r11(Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load8(ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load8_r11(Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load8(ctx, a)),
    Con{Sx.Wasm.Value.i64{Sd.Word.pad(8n, 56n, WmM.Wasm.Bytes.read(1n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, 0))))}, rest}):
  (+ev_a_raw, +hstk_r) = hstk
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs3: Bs() = [Sd.Byte.from_u32(79), Sd.Byte.from_u32(15), Sd.Byte.from_u32(182), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)]
  +bs4 = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11))
  +bs_all = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load8_r11(Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load8(ctx, a))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.X.load8_r11(o), o => Ob.Store.slot(ctx, a, 11, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.bytes([79, 15, 182, 28, 28]), Xe.pure.store_slot(ctx, a, 11))
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(a)), a,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len)),
      Op.u32.from_to_nat(a))
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)} =
    (%ed : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; ev_a_raw)
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2))))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hc3_raw = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), hcs34)
  +hc4_raw = Op.p2.snd(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), hcs34)
  +eidx0: {Word.add(64n, H.W64(0, idx), H.W64(0, 0)) == H.W64(0, idx) : Word(64n)} = X.adc.zero(64n, H.W64(0, idx))
  +res_v: Sx.Wasm.Value = Sx.Wasm.Value.i64{Sd.Word.pad(8n, 56n, WmM.Wasm.Bytes.read(1n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, 0))))}
  use_mem_load_pre(e, rs, xbytes, bits, rsp, rbp, ctx, K.app(Word(8n), bs1, bs2), idx, rest,
    Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{res_v, rest}),
    step.mem_load_pre(e, rs, xbytes, bits, ctx, a, rsp, rbp, idx, rest, ev_a, hfs, hp, hstk_r, cs, hc1, hc2),
    +k12 => +rs2 => hge12 => hle12 => hs12 => +erip2 => +hp2 => +e11 => hex2 => hstk2 =>
      +er12 = pinned.r12(rs2, rsp, rbp, hp2)
      +addr2 = Word.add(64n, XE.Regs.get(rs2, 12), XE.Regs.get(rs2, 11))
      +eaddr_heap: {addr2 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs2, 12), St.Heap.va(), er12) : {Word.add(64n, _, XE.Regs.get(rs2, 11)) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs2, 11), H.W64(0, idx), e11) : {Word.add(64n, St.Heap.va(), _) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)};
         Equal.cong(Word(64n), Word(64n), z => Word.add(64n, St.Heap.va(), z), H.W64(0, idx), Word.add(64n, H.W64(0, idx), H.W64(0, 0)),
           Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, 0)), H.W64(0, idx), eidx0)))
      +eaddr_512: {addr2 == H.W64(512, idx) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs2, 12), St.Heap.va(), er12) : {Word.add(64n, _, XE.Regs.get(rs2, 11)) == H.W64(512, idx) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs2, 11), H.W64(0, idx), e11) : {Word.add(64n, St.Heap.va(), _) == H.W64(512, idx) : Word(64n)};
         base_idx.eq(512, idx))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr2, XW.U64.one(), True{}, False{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), addr2, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.one(), True{}, False{}, False{}) == True{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))), H.W64(0, 1), True{}, False{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)), True{},
           env.can.heap(e, idx, 0, 1, True{}, False{}, hp0, hcode), hfits))
      +hs3 = Mc.step.load8_r11.ok(e, rs2, xbytes, bits, hcan, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip12, erip2) : Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_raw))
      +eb_val: {XM.Bytes.get(xbytes, addr2) == WmM.Wasm.Bytes.read(1n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(8n)} =
        Equal.trans(Word(8n), XM.Bytes.get(xbytes, addr2), XM.Bytes.get(xbytes, H.W64(512, idx)),
          WmM.Wasm.Bytes.read(1n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, 0))),
          Equal.cong(Word(64n), Word(8n), z => XM.Bytes.get(xbytes, z), addr2, H.W64(512, idx), eaddr_512),
          Equal.trans(Word(8n), XM.Bytes.get(xbytes, H.W64(512, idx)), WmM.Wasm.Bytes.read(1n, False{}, wmem, H.W64(0, idx)),
            WmM.Wasm.Bytes.read(1n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, 0))),
            Iv.mem_bytes.load8(xbytes, 512, wmem, idx, hmb),
            Equal.cong(Word(64n), Word(8n), z => WmM.Wasm.Bytes.read(1n, False{}, wmem, z), H.W64(0, idx), Word.add(64n, H.W64(0, idx), H.W64(0, 0)),
              Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, 0)), H.W64(0, idx), eidx0))))
      +eval: {XW.U64.of_u8(XM.Bytes.get(xbytes, addr2)) == St.Val64(res_v) : Word(64n)} =
        Equal.cong(Word(8n), Word(64n), b => Sd.Word.pad(8n, 56n, b), XM.Bytes.get(xbytes, addr2),
          WmM.Wasm.Bytes.read(1n, False{}, wmem, Word.add(64n, H.W64(0, idx), H.W64(0, 0))), eb_val)
      step.mem_load_finish(e, rs, rs2, xbytes, bits, ctx, a, rsp, rbp, bs_all, bs1, bs2, bs3, bs4,
        k12, 5n, XW.U64.of_u8(XM.Bytes.get(xbytes, addr2)), res_v, rest, ea_len, eb, {==}, eval,
        hge12, K.le.trans(k12, 3n, 5n, hle12, {==}), hs12, erip2, hp2, hstk2, hs3, hfs, hok, cs, hc4_raw, {==}))

def step.instr.load8.trap(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load8_r11(Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load8(ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  (+ev_a_raw, +hstk_r) = hstk
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs3: Bs() = [Sd.Byte.from_u32(79), Sd.Byte.from_u32(15), Sd.Byte.from_u32(182), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)]
  +bs4 = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11))
  +bs_all = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load8_r11(Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.load8(ctx, a))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.X.load8_r11(o), o => Ob.Store.slot(ctx, a, 11, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.bytes([79, 15, 182, 28, 28]), Xe.pure.store_slot(ctx, a, 11))
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(a)), a,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len)),
      Op.u32.from_to_nat(a))
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)} =
    (%ed : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; ev_a_raw)
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2))))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hc3_raw = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), hcs34)
  +eidx0 = X.adc.zero(64n, H.W64(0, idx))
  use_mem_load_pre(e, rs, xbytes, bits, rsp, rbp, ctx, K.app(Word(8n), bs1, bs2), idx, rest,
    Op.OpTrap(e, rs, xbytes, bits),
    step.mem_load_pre(e, rs, xbytes, bits, ctx, a, rsp, rbp, idx, rest, ev_a, hfs, hp, hstk_r, cs, hc1, hc2),
    +k12 => +rs2 => _ => hle12 => hs12 => +erip2 => +hp2 => +e11 => _ => _ =>
      +er12 = pinned.r12(rs2, rsp, rbp, hp2)
      +addr2 = Word.add(64n, XE.Regs.get(rs2, 12), XE.Regs.get(rs2, 11))
      +eaddr_heap: {addr2 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs2, 12), St.Heap.va(), er12) : {Word.add(64n, _, XE.Regs.get(rs2, 11)) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs2, 11), H.W64(0, idx), e11) : {Word.add(64n, St.Heap.va(), _) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)};
         Equal.cong(Word(64n), Word(64n), z => Word.add(64n, St.Heap.va(), z), H.W64(0, idx), Word.add(64n, H.W64(0, idx), H.W64(0, 0)),
           Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, 0)), H.W64(0, idx), eidx0)))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr2, XW.U64.one(), True{}, False{}, False{}) == False{} : Bool} =
        (%Equal.sym(Word(64n), addr2, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.one(), True{}, False{}, False{}) == False{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))), H.W64(0, 1), True{}, False{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)), False{},
           env.can.heap(e, idx, 0, 1, True{}, False{}, hp0, hcode), hfits))
      (k12, (Mc.StateOf(e, rs2, xbytes, bits),
        (K.le.trans(k12, 3n, 10n, hle12, {==}),
        (hs12, Mc.step.load8_r11.trap(e, rs2, xbytes, bits, hcan, cs,
          (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip12, erip2) : Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_raw)))))))

# 3A-3. flat_load{} (ok & trap)
def step.instr.flat_load.ok(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>, +wflat: WmM.Wasm.Bytes,
  +hp0: XMm.PagesOk(env.p0(e)), +hp1: XMm.PagesOk(env.p1(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == True{} : Bool},
  +hmb: St.MemBytes(xbytes, 514, wflat),
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hok: Op.SlotOk(ctx, a),
  +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 13, 11, 0, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_load(ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 13, 11, 0, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_load(ctx, a)),
    Con{Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wflat, Word.add(64n, H.W64(0, idx), H.W64(0, 0)))}, rest}):
  (+ev_a_raw, +hstk_r) = hstk
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs3 = Xe.pure.bs(o => Ob.X.load_idx(11, 13, 11, 0, o), Xe.pure.load_idx(11, 13, 11, 0))
  +bs4 = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11))
  +bs_all = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 13, 11, 0, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_load(ctx, a))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.X.load_idx(11, 13, 11, 0, o), o => Ob.Store.slot(ctx, a, 11, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.load_idx(11, 13, 11, 0), Xe.pure.store_slot(ctx, a, 11))
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(a)), a,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len)),
      Op.u32.from_to_nat(a))
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)} =
    (%ed : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; ev_a_raw)
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2))))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hc3_raw = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), hcs34)
  +hc4_raw = Op.p2.snd(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), hcs34)
  +nc_pair = Iv.fits.no_carry8(env.p1(e), idx, 0, hp1, hfits)
  +hnc7_raw = Op.p2.snd({H.carry(idx, 0) == False{} : Bool}, {H.carry(U32.add(idx, 0), 7) == False{} : Bool}, nc_pair)
  +hnc7: {H.carry(idx, 7) == False{} : Bool} = (%u32.add.zero_r(idx) : {H.carry(_, 7) == False{} : Bool}; hnc7_raw)
  +eidx0 = X.adc.zero(64n, H.W64(0, idx))
  +res_v: Sx.Wasm.Value = Sx.Wasm.Value.i64{WmM.Wasm.Bytes.read(8n, False{}, wflat, Word.add(64n, H.W64(0, idx), H.W64(0, 0)))}
  use_mem_load_pre(e, rs, xbytes, bits, rsp, rbp, ctx, K.app(Word(8n), bs1, bs2), idx, rest,
    Op.OpOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, Con{res_v, rest}),
    step.mem_load_pre(e, rs, xbytes, bits, ctx, a, rsp, rbp, idx, rest, ev_a, hfs, hp, hstk_r, cs, hc1, hc2),
    +k12 => +rs2 => hge12 => hle12 => hs12 => +erip2 => +hp2 => +e11 => hex2 => hstk2 =>
      +er13 = pinned.r13(rs2, rsp, rbp, hp2)
      +addr2 = Word.add(64n, XE.Regs.get(rs2, 13), XE.Regs.get(rs2, 11))
      +eaddr_flat: {addr2 == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs2, 13), St.Flat.va(), er13) : {Word.add(64n, _, XE.Regs.get(rs2, 11)) == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs2, 11), H.W64(0, idx), e11) : {Word.add(64n, St.Flat.va(), _) == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)}; {==})
      +eaddr_514: {addr2 == H.W64(514, idx) : Word(64n)} =
        Equal.trans(Word(64n), addr2, Word.add(64n, St.Flat.va(), H.W64(0, idx)), H.W64(514, idx), eaddr_flat, base_idx.eq(514, idx))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr2, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), addr2, Word.add(64n, St.Flat.va(), H.W64(0, idx)), eaddr_flat) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Flat.va(), H.W64(0, idx)), H.W64(0, 8), True{}, False{}, False{}),
           WmM.Wasm.Mem.fits(env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)), True{},
           env.can.flat(e, idx, True{}, False{}, hp0, hp1, hcode), hfits))
      +hs3 = Mc.step.load_idx.r13.ok(e, rs2, xbytes, bits, hcan, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip12, erip2) : Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_raw))
      +eval: {St.Bytes.load64(xbytes, addr2) == St.Val64(res_v) : Word(64n)} =
        Equal.trans(Word(64n), St.Bytes.load64(xbytes, addr2), St.Bytes.load64(xbytes, H.W64(514, idx)), St.Val64(res_v),
          Equal.cong(Word(64n), Word(64n), z => St.Bytes.load64(xbytes, z), addr2, H.W64(514, idx), eaddr_514),
          Equal.trans(Word(64n), St.Bytes.load64(xbytes, H.W64(514, idx)), WmM.Wasm.Bytes.read(8n, False{}, wflat, H.W64(0, idx)),
            WmM.Wasm.Bytes.read(8n, False{}, wflat, Word.add(64n, H.W64(0, idx), H.W64(0, 0))),
            Iv.mem_bytes.load64(xbytes, 514, wflat, idx, hmb, hnc7),
            Equal.cong(Word(64n), Word(64n), z => WmM.Wasm.Bytes.read(8n, False{}, wflat, z), H.W64(0, idx), Word.add(64n, H.W64(0, idx), H.W64(0, 0)),
              Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, 0)), H.W64(0, idx), eidx0))))
      step.mem_load_finish(e, rs, rs2, xbytes, bits, ctx, a, rsp, rbp, bs_all, bs1, bs2, bs3, bs4,
        k12, 8n, St.Bytes.load64(xbytes, addr2), res_v, rest, ea_len, eb, {==}, eval,
        hge12, K.le.trans(k12, 3n, 5n, hle12, {==}), hs12, erip2, hp2, hstk2, hs3, hfs, hok, cs, hc4_raw, {==}))

def step.instr.flat_load.trap(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)), +hp1: XMm.PagesOk(env.p1(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i32{idx}, rest}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 13, 11, 0, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_load(ctx, a)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  (+ev_a_raw, +hstk_r) = hstk
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs3 = Xe.pure.bs(o => Ob.X.load_idx(11, 13, 11, 0, o), Xe.pure.load_idx(11, 13, 11, 0))
  +bs4 = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, o), Xe.pure.store_slot(ctx, a, 11))
  +bs_all = Xe.pure.bs(o => Ob.Store.slot(ctx, a, 11, Ob.X.load_idx(11, 13, 11, 0, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_load(ctx, a))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.X.load_idx(11, 13, 11, 0, o), o => Ob.Store.slot(ctx, a, 11, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.load_idx(11, 13, 11, 0), Xe.pure.store_slot(ctx, a, 11))
  +ed: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(a)), a,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len)),
      Op.u32.from_to_nat(a))
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)} =
    (%ed : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; ev_a_raw)
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2))))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
         Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))))), hcs234)
  +hc3_raw = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))), hcs34)
  use_mem_load_pre(e, rs, xbytes, bits, rsp, rbp, ctx, K.app(Word(8n), bs1, bs2), idx, rest,
    Op.OpTrap(e, rs, xbytes, bits),
    step.mem_load_pre(e, rs, xbytes, bits, ctx, a, rsp, rbp, idx, rest, ev_a, hfs, hp, hstk_r, cs, hc1, hc2),
    +k12 => +rs2 => _ => hle12 => hs12 => +erip2 => +hp2 => +e11 => _ => _ =>
      +er13 = pinned.r13(rs2, rsp, rbp, hp2)
      +addr2 = Word.add(64n, XE.Regs.get(rs2, 13), XE.Regs.get(rs2, 11))
      +eaddr_flat: {addr2 == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs2, 13), St.Flat.va(), er13) : {Word.add(64n, _, XE.Regs.get(rs2, 11)) == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs2, 11), H.W64(0, idx), e11) : {Word.add(64n, St.Flat.va(), _) == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)}; {==})
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr2, XW.U64.from_nat(8n), True{}, False{}, False{}) == False{} : Bool} =
        (%Equal.sym(Word(64n), addr2, Word.add(64n, St.Flat.va(), H.W64(0, idx)), eaddr_flat) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == False{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Flat.va(), H.W64(0, idx)), H.W64(0, 8), True{}, False{}, False{}),
           WmM.Wasm.Mem.fits(env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)), False{},
           env.can.flat(e, idx, True{}, False{}, hp0, hp1, hcode), hfits))
      (k12, (Mc.StateOf(e, rs2, xbytes, bits),
        (K.le.trans(k12, 3n, 10n, hle12, {==}),
        (hs12, Mc.step.load_idx.r13.trap(e, rs2, xbytes, bits, hcan, cs,
          (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip12, erip2) : Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_raw)))))))

# 3B. Shared store preamble: Load.slot(a, 11) + X.mov32(11, 11) + Load.slot(b, 3)
def MemStorePreOk(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs12: Bs(), +bs3: Bs(),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs3 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 5n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits)),
    K.P2({XE.Regs.rip(rs3) == Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12))), XW.U64.from_nat(List.length(&2, Word(8n), bs3))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs3, rsp, rbp),
    K.P2({XE.Regs.get(rs3, 11) == H.W64(0, idx) : Word(64n)},
    K.P2({XE.Regs.get(rs3, 3) == w : Word(64n)},
         Iv.StackRel(rs3, xbytes, rbp, ctx, rest))))))))>>

def use_mem_store_pre(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs12: Bs(), +bs3: Bs(),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  -R: Data, p: MemStorePreOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs12, bs3, idx, w, rest),
  f: @+k: Nat -> @+rs3: XE.Regs ->
    {Nat.is_ge(k, 1n) == True{} : Bool} -> {Nat.is_le(k, 5n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits)) ->
    {XE.Regs.rip(rs3) == Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12))), XW.U64.from_nat(List.length(&2, Word(8n), bs3))) : Word(64n)} ->
    Iv.PinnedRegs(rs3, rsp, rbp) -> {XE.Regs.get(rs3, 11) == H.W64(0, idx) : Word(64n)} ->
    {XE.Regs.get(rs3, 3) == w : Word(64n)} -> Iv.StackRel(rs3, xbytes, rbp, ctx, rest) -> R) -> R:
  (+k, (+rs3, (hge, (hle, (hs, (erip, (hp, (e11, (e3, hstk))))))))) = p
  f(k, rs3, hge, hle, hs, erip, hp, e11, e3, hstk)

def step.mem_store_pre(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc1: Mc.CodeSpan(Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +hc2: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)))))),
  +hc3_raw: Mc.CodeSpan(Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11)))))))) ->
  MemStorePreOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))),
    Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3)), idx, w, rest):
  (_, (+hhi, (+hle, _))) = hfs
  (+ev_b_raw, (+ev_a_raw, +hstk_r)) = hstk
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3))
  +ed_a: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(a)), a,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len)),
      Op.u32.from_to_nat(a))
  +ed_b: {U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32} =
    Equal.trans(U32, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(b)), b,
      Equal.cong(Nat, U32, z => U32.from_nat(z), 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), 1n+List.length(&2, Sx.Wasm.Value, rest), eb_len)),
      Op.u32.from_to_nat(b))
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)} =
    (%ed_a : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; ev_a_raw)
  +ev_b: {Iv.SlotVal(rs, xbytes, rbp, ctx, b) == w : Word(64n)} =
    (%ed_b : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == w : Word(64n)}; ev_b_raw)
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  use_mem_load_pre(e, rs, xbytes, bits, rsp, rbp, ctx, bs12, idx, rest,
    MemStorePreOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs12, bs3, idx, w, rest),
    step.mem_load_pre(e, rs, xbytes, bits, ctx, a, rsp, rbp, idx, rest, ev_a, hfs, hp, hstk_r, cs, hc1, hc2),
    +k12 => +rs2 => hge12 => hle12 => hs12 => +erip2 => +hp2 => +e11 => hex2 => hstk2 =>
      +erbp2 = pinned.rbp(rs2, rsp, rbp, hp2)
      +rip3 = Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(List.length(&2, Word(8n), bs3)))
      +rs3_r = XE.Regs.set_rip(rs2, rip3)
      +val3 = Iv.SlotVal(rs2, xbytes, XE.Regs.get(rs2, 5), ctx, b)
      +rs3 = XE.Regs.set(rs3_r, 3, val3)
      +hc3: Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs2)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip12, erip2) : Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc3_raw)
      Op.use_load(e, rs2, xbytes, bits, ctx, b, 3,
        MemStorePreOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs12, bs3, idx, w, rest),
        Op.step.load_slot(e, rs2, xbytes, bits, ctx, b, 3, {==}, {==}, {==},
          (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, erbp2) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
          (%Equal.sym(Word(64n), XE.Regs.get(rs2, 5), rbp, erbp2) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle), cs, hc3),
        +k3 => hle3 => hs3 =>
          +erip3: {XE.Regs.rip(rs3) == Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs3), rip3, Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3))),
              Equal.trans(Word(64n), XE.Regs.rip(rs3), XE.Regs.rip(rs3_r), rip3, St.regs.rip.set(rs3_r, 3, val3, {==}), Mc.regs.rip.set_rip(rs2, rip3)),
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), bs3))), XE.Regs.rip(rs2), rip12, erip2))
          +hp3 = Iv.pinned.set_reg_other(rs3_r, rsp, rbp, 3, val3, Iv.pinned.set_rip(rs2, rsp, rbp, rip3, hp2), {==}, {==}, {==}, {==}, {==}, {==}, {==})
          +e11_3: {XE.Regs.get(rs3, 11) == H.W64(0, idx) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 11), XE.Regs.get(rs3_r, 11), H.W64(0, idx),
              St.regs.get.set.ne(rs3_r, 3, 11, val3, {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs3_r, 11), XE.Regs.get(rs2, 11), H.W64(0, idx),
                St.regs.get.set_rip(rs2, 11, rip3), e11))
          +e3_3: {XE.Regs.get(rs3, 3) == w : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs3, 3), val3, w, St.regs.get.set.eq(rs3_r, 3, val3, {==}),
              Equal.trans(Word(64n), val3, Iv.SlotVal(rs2, xbytes, rbp, ctx, b), w,
                Equal.cong(Word(64n), Word(64n), z => Iv.SlotVal(rs2, xbytes, z, ctx, b), XE.Regs.get(rs2, 5), rbp, erbp2),
                Equal.trans(Word(64n), Iv.SlotVal(rs2, xbytes, rbp, ctx, b), Iv.SlotVal(rs, xbytes, rbp, ctx, b), w,
                  slot_val.of_eq.if(U32.is_lt(b, 8), rs, rs2, xbytes, rbp, ctx, b, {==}, hex2), ev_b)))
          +hstk3 = Op.stack_rel.set_reserved(rs3_r, xbytes, rbp, ctx, rest, 3, val3, {==}, {==}, Op.stack_rel.set_rip(rs2, xbytes, rbp, ctx, rest, rip3, hstk2))
          (Nat.add(k12, k3), (rs3,
            (Op.nat.ge1.add_l(k12, k3, hge12),
            (Op.nat.le.add(k12, 3n, k3, 2n, hle12, hle3),
            (XSt.steps.trans(k12, k3, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), hs12, hs3),
            (erip3, (hp3, (e11_3, (e3_3, hstk3)))))))))))

# Result bundle for heap/flat stores (with exact updated bytes + preservation)
def MemStoreOk(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs: Bs(),
  +xb_new: XM.Bytes, +rest: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs2 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 8n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs2, xb_new, bits)),
    K.P2({XE.Regs.rip(rs2) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs2, rsp, rbp),
         Iv.StackRel(rs2, xbytes, rbp, ctx, rest))))))>>

def step.mem_store_rip(+rip0: Word(64n), +bs_all: Bs(), +bs1: Bs(), +bs2: Bs(), +bs3: Bs(), +bs4: Bs(), +len4: Nat,
  +eb: {bs_all == K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))) : Bs()},
  +elen4: {List.length(&2, Word(8n), bs4) == len4 : Nat}) ->
  {Word.add(64n, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), bs1, bs2)))), XW.U64.from_nat(List.length(&2, Word(8n), bs3))), XW.U64.from_nat(len4)) ==
   Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)}:
  +bs12 = K.app(Word(8n), bs1, bs2)
  +l12 = List.length(&2, Word(8n), bs12)
  +l3 = List.length(&2, Word(8n), bs3)
  +l4 = List.length(&2, Word(8n), bs4)
  +elen_all: {Nat.add(Nat.add(l12, l3), l4) == List.length(&2, Word(8n), bs_all) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(l12, l3), l4), Nat.add(l12, Nat.add(l3, l4)), List.length(&2, Word(8n), bs_all),
      K.add.assoc(l12, l3, l4),
      Equal.trans(Nat, Nat.add(l12, Nat.add(l3, l4)), List.length(&2, Word(8n), K.app(Word(8n), bs12, K.app(Word(8n), bs3, bs4))), List.length(&2, Word(8n), bs_all),
        Equal.trans(Nat, Nat.add(l12, Nat.add(l3, l4)), Nat.add(l12, List.length(&2, Word(8n), K.app(Word(8n), bs3, bs4))), List.length(&2, Word(8n), K.app(Word(8n), bs12, K.app(Word(8n), bs3, bs4))),
          Equal.cong(Nat, Nat, z => Nat.add(l12, z), Nat.add(l3, l4), List.length(&2, Word(8n), K.app(Word(8n), bs3, bs4)),
            Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs3, bs4)), Nat.add(l3, l4), Op.list.len.kapp(Word(8n), bs3, bs4))),
          Equal.sym(Nat, List.length(&2, Word(8n), K.app(Word(8n), bs12, K.app(Word(8n), bs3, bs4))), Nat.add(l12, List.length(&2, Word(8n), K.app(Word(8n), bs3, bs4))), Op.list.len.kapp(Word(8n), bs12, K.app(Word(8n), bs3, bs4)))),
        Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), K.app(Word(8n), bs12, K.app(Word(8n), bs3, bs4)), bs_all,
          Equal.trans(Bs(), K.app(Word(8n), bs12, K.app(Word(8n), bs3, bs4)), K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))), bs_all,
            K.app.assoc(Word(8n), bs1, bs2, K.app(Word(8n), bs3, bs4)),
            Equal.sym(Bs(), bs_all, K.app(Word(8n), bs1, K.app(Word(8n), bs2, K.app(Word(8n), bs3, bs4))), eb)))))
  %elen4 : {Word.add(64n, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(l12)), XW.U64.from_nat(l3)), XW.U64.from_nat(_)) == Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)}
  Equal.trans(Word(64n),
    Word.add(64n, Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(l12)), XW.U64.from_nat(l3)), XW.U64.from_nat(l4)),
    Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(Nat.add(l12, l3))), XW.U64.from_nat(l4)),
    Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
    Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(l4)),
      Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(l12)), XW.U64.from_nat(l3)),
      Word.add(64n, rip0, XW.U64.from_nat(Nat.add(l12, l3))), Mc.add.rip.assoc(rip0, l12, l3)),
    Equal.trans(Word(64n),
      Word.add(64n, Word.add(64n, rip0, XW.U64.from_nat(Nat.add(l12, l3))), XW.U64.from_nat(l4)),
      Word.add(64n, rip0, XW.U64.from_nat(Nat.add(Nat.add(l12, l3), l4))),
      Word.add(64n, rip0, XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
      Mc.add.rip.assoc(rip0, Nat.add(l12, l3), l4),
      Equal.cong(Nat, Word(64n), z => Word.add(64n, rip0, XW.U64.from_nat(z)), Nat.add(Nat.add(l12, l3), l4), List.length(&2, Word(8n), bs_all), elen_all)))

def MemStorePreGeOk(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs14: Bs(), +bs5: Bs(),
  +idx: U32, +off: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>) -> Data:
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, XE.Regs, rs5 =>
    K.P2({Nat.is_ge(k, 1n) == True{} : Bool},
    K.P2({Nat.is_le(k, 7n) == True{} : Bool},
    K.P2(XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs5, xbytes, bits)),
    K.P2({XE.Regs.rip(rs5) == Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs14))), XW.U64.from_nat(List.length(&2, Word(8n), bs5))) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs5, rsp, rbp),
    K.P2({XE.Regs.get(rs5, 11) == Word.add(64n, H.W64(0, idx), H.W64(0, off)) : Word(64n)},
    K.P2({XE.Regs.get(rs5, 3) == w : Word(64n)},
         Iv.StackRel(rs5, xbytes, rbp, ctx, rest))))))))>>

def use_mem_store_pre_ge(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +rsp: Word(64n), +rbp: Word(64n), +ctx: Ob.Ctx, +bs14: Bs(), +bs5: Bs(),
  +idx: U32, +off: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  -R: Data, p: MemStorePreGeOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs14, bs5, idx, off, w, rest),
  f: @+k: Nat -> @+rs5: XE.Regs ->
    {Nat.is_ge(k, 1n) == True{} : Bool} -> {Nat.is_le(k, 7n) == True{} : Bool} ->
    XSt.Steps(k, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs5, xbytes, bits)) ->
    {XE.Regs.rip(rs5) == Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs14))), XW.U64.from_nat(List.length(&2, Word(8n), bs5))) : Word(64n)} ->
    Iv.PinnedRegs(rs5, rsp, rbp) -> {XE.Regs.get(rs5, 11) == Word.add(64n, H.W64(0, idx), H.W64(0, off)) : Word(64n)} ->
    {XE.Regs.get(rs5, 3) == w : Word(64n)} -> Iv.StackRel(rs5, xbytes, rbp, ctx, rest) -> R) -> R:
  (+k, (+rs5, (hge, (hle, (hs, (erip, (hp, (e11, (e3, hstk))))))))) = p
  f(k, rs5, hge, hle, hs, erip, hp, e11, e3, hstk)

def step.mem_store_pre_ge(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc12: Mc.CodeSpan(K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
  +hc34: Mc.CodeSpan(K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(3, off, o), Xe.pure.imm32(3, off)), Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3))),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))))))),
  +hc5_raw: Mc.CodeSpan(Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3)), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e),
    Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n),
      K.app(Word(8n),
        K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))),
        K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(3, off, o), Xe.pure.imm32(3, off)), Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3))))))))) ->
  MemStorePreGeOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    K.app(Word(8n),
      K.app(Word(8n), Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11)), Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))),
      K.app(Word(8n), Xe.pure.bs(o => Ob.X.imm32(3, off, o), Xe.pure.imm32(3, off)), Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3)))),
    Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3)), idx, off, w, rest):
  (_, (+hhi, (+hle, _))) = hfs
  (+ev_b_raw, (+ev_a_raw, +hstk_r)) = hstk
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.X.imm32(3, off, o), Xe.pure.imm32(3, off))
  +bs4 = Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3))
  +bs34 = K.app(Word(8n), bs3, bs4)
  +bs14 = K.app(Word(8n), bs12, bs34)
  +bs5 = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3))
  +ed_a: {U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)) == a : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(a)), a,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), List.length(&2, Sx.Wasm.Value, rest), ea_len)),
      Op.u32.from_to_nat(a))
  +ed_b: {U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)) == b : U32} =
    Equal.trans(U32, U32.from_nat(1n+List.length(&2, Sx.Wasm.Value, rest)), U32.from_nat(U32.to_nat(b)), b,
      Equal.cong(Nat, U32, z => U32.from_nat(z), 1n+List.length(&2, Sx.Wasm.Value, rest), U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), 1n+List.length(&2, Sx.Wasm.Value, rest), eb_len)),
      Op.u32.from_to_nat(b))
  +ev_a: {Iv.SlotVal(rs, xbytes, rbp, ctx, a) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)} =
    (%ed_a : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == St.Val64(Sx.Wasm.Value.i32{idx}) : Word(64n)}; ev_a_raw)
  +ev_b: {Iv.SlotVal(rs, xbytes, rbp, ctx, b) == w : Word(64n)} =
    (%ed_b : {Iv.SlotVal(rs, xbytes, rbp, ctx, _) == w : Word(64n)}; ev_b_raw)
  +rip14 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs14)))
  use_mem_load_pre_ge(e, rs, xbytes, bits, rsp, rbp, ctx, bs14, idx, off, rest,
    MemStorePreGeOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs14, bs5, idx, off, w, rest),
    step.mem_load_pre_ge(e, rs, xbytes, bits, ctx, a, off, rsp, rbp, idx, rest, ev_a, hfs, hp, hstk_r, cs, hc12, hc34),
    +k14 => +rs4 => hge14 => hle14 => hs14 => +erip4 => +hp4 => +e11 => hex4 => hstk4 =>
      +erbp4 = pinned.rbp(rs4, rsp, rbp, hp4)
      +rip5 = Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(List.length(&2, Word(8n), bs5)))
      +rs5_r = XE.Regs.set_rip(rs4, rip5)
      +val5 = Iv.SlotVal(rs4, xbytes, XE.Regs.get(rs4, 5), ctx, b)
      +rs5 = XE.Regs.set(rs5_r, 3, val5)
      +hc5: Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs4)) =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip14, erip4) : Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc5_raw)
      Op.use_load(e, rs4, xbytes, bits, ctx, b, 3,
        MemStorePreGeOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs14, bs5, idx, off, w, rest),
        Op.step.load_slot(e, rs4, xbytes, bits, ctx, b, 3, {==}, {==}, {==},
          (%Equal.sym(Word(64n), XE.Regs.get(rs4, 5), rbp, erbp4) : {U32.is_ge(St.Hi(_), 28681) == True{} : Bool}; hhi),
          (%Equal.sym(Word(64n), XE.Regs.get(rs4, 5), rbp, erbp4) : {XW.U64.le_u(_, XEl.Stack.rsp()) == True{} : Bool}; hle), cs, hc5),
        +k5 => hle5 => hs5 =>
          +erip5: {XE.Regs.rip(rs5) == Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5))) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.rip(rs5), rip5, Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5))),
              Equal.trans(Word(64n), XE.Regs.rip(rs5), XE.Regs.rip(rs5_r), rip5, St.regs.rip.set(rs5_r, 3, val5, {==}), Mc.regs.rip.set_rip(rs4, rip5)),
              Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(List.length(&2, Word(8n), bs5))), XE.Regs.rip(rs4), rip14, erip4))
          +hp5 = Iv.pinned.set_reg_other(rs5_r, rsp, rbp, 3, val5, Iv.pinned.set_rip(rs4, rsp, rbp, rip5, hp4), {==}, {==}, {==}, {==}, {==}, {==}, {==})
          +e11_5: {XE.Regs.get(rs5, 11) == Word.add(64n, H.W64(0, idx), H.W64(0, off)) : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs5, 11), XE.Regs.get(rs5_r, 11), Word.add(64n, H.W64(0, idx), H.W64(0, off)),
              St.regs.get.set.ne(rs5_r, 3, 11, val5, {==}, {==}, {==}),
              Equal.trans(Word(64n), XE.Regs.get(rs5_r, 11), XE.Regs.get(rs4, 11), Word.add(64n, H.W64(0, idx), H.W64(0, off)),
                St.regs.get.set_rip(rs4, 11, rip5), e11))
          +e3_5: {XE.Regs.get(rs5, 3) == w : Word(64n)} =
            Equal.trans(Word(64n), XE.Regs.get(rs5, 3), val5, w, St.regs.get.set.eq(rs5_r, 3, val5, {==}),
              Equal.trans(Word(64n), val5, Iv.SlotVal(rs4, xbytes, rbp, ctx, b), w,
                Equal.cong(Word(64n), Word(64n), z => Iv.SlotVal(rs4, xbytes, z, ctx, b), XE.Regs.get(rs4, 5), rbp, erbp4),
                Equal.trans(Word(64n), Iv.SlotVal(rs4, xbytes, rbp, ctx, b), Iv.SlotVal(rs, xbytes, rbp, ctx, b), w,
                  slot_val.of_eq.if(U32.is_lt(b, 8), rs, rs4, xbytes, rbp, ctx, b, {==}, hex4), ev_b)))
          +hstk5 = Op.stack_rel.set_reserved(rs5_r, xbytes, rbp, ctx, rest, 3, val5, {==}, {==}, Op.stack_rel.set_rip(rs4, xbytes, rbp, ctx, rest, rip5, hstk4))
          (Nat.add(k14, k5), (rs5,
            (Op.nat.ge1.add_l(k14, k5, hge14),
            (Op.nat.le.add(k14, 5n, k5, 2n, hle14, hle5),
            (XSt.steps.trans(k14, k5, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs4, xbytes, bits), Mc.StateOf(e, rs5, xbytes, bits), hs14, hs5),
            (erip5, (hp5, (e11_5, (e3_5, hstk5)))))))))))

# 3B-1. store{off} (ok & trap)
def step.instr.store.ok.lt(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +ho: {U32.is_lt(off, 2147483648) == True{} : Bool},
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store.lt(off, ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store.lt(off, ctx, a, b)),
    St.Bytes.store64(xbytes, H.W64(512, U32.add(idx, off)), w), rest):
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3))
  +bs4 = Xe.pure.bs(o => Ob.X.store_idx(12, 11, off, 3, o), Xe.pure.store_idx(12, 11, off, 3))
  +bs_all = Xe.pure.bs(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store.lt(off, ctx, a, b))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.Load.slot(ctx, b, 3, o), o => Ob.X.store_idx(12, 11, off, 3, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.load_slot(ctx, b, 3), Xe.pure.store_idx(12, 11, off, 3))
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +rip123 = Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hc3 = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  +hc4_raw = Op.p2.snd(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  +nc_pair = Iv.fits.no_carry8(env.p0(e), idx, off, hp0, hfits)
  +hnc_io = Op.p2.fst({H.carry(idx, off) == False{} : Bool}, {H.carry(U32.add(idx, off), 7) == False{} : Bool}, nc_pair)
  +xb_new = St.Bytes.store64(xbytes, H.W64(512, U32.add(idx, off)), w)
  use_mem_store_pre(e, rs, xbytes, bits, rsp, rbp, ctx, bs12, bs3, idx, w, rest,
    MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, xb_new, rest),
    step.mem_store_pre(e, rs, xbytes, bits, ctx, a, b, rsp, rbp, idx, w, rest, ea_len, eb_len, hfs, hp, hstk, cs, hc1, hc2, hc3),
    +k13 => +rs3 => hge13 => hle13 => hs13 => +erip3 => +hp3 => +e11 => +e3 => hstk3 =>
      +er12 = pinned.r12(rs3, rsp, rbp, hp3)
      +addr3 = Word.add(64n, Word.add(64n, XE.Regs.get(rs3, 12), XE.Regs.get(rs3, 11)), XW.U64.sext32(H.bits(off)))
      +eaddr_heap: {addr3 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs3, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs3, 11)), XW.U64.sext32(H.bits(off))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs3, 11), H.W64(0, idx), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(off))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         heap_addr.eq(idx, off, ho))
      +eaddr_nc: {addr3 == H.W64(512, U32.add(idx, off)) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs3, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs3, 11)), XW.U64.sext32(H.bits(off))) == H.W64(512, U32.add(idx, off)) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs3, 11), H.W64(0, idx), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(off))) == H.W64(512, U32.add(idx, off)) : Word(64n)};
         heap_addr.nc(idx, off, ho, hnc_io))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr3, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), addr3, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), H.W64(0, 8), False{}, True{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), True{},
           env.can.heap(e, idx, off, 8, False{}, True{}, hp0, hcode), hfits))
      +rip4 = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(8n))
      +rs4 = XE.Regs.set_rip(rs3, rip4)
      +hs4_raw = Mc.step.store_idx.r12.ok(e, rs3, xbytes, bits, off, hcan, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip123, erip3) : Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4_raw))
      +hs4: XSt.Steps(1n, Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xb_new, bits)) =
        (%eaddr_nc : XSt.Steps(1n, Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, St.Bytes.store64(xbytes, _, w), bits));
         %e3 : XSt.Steps(1n, Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, St.Bytes.store64(xbytes, addr3, _), bits)); hs4_raw)
      +erip4: {XE.Regs.rip(rs4) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, rip123, XW.U64.from_nat(8n)),
          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
          Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4, Word.add(64n, rip123, XW.U64.from_nat(8n)),
            Mc.regs.rip.set_rip(rs3, rip4), Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), XE.Regs.rip(rs3), rip123, erip3)),
          step.mem_store_rip(XE.Regs.rip(rs), bs_all, bs1, bs2, bs3, bs4, 8n, eb, {==}))
      (Nat.add(k13, 1n), (rs4,
        (Op.nat.ge1.add_r(k13, 1n, {==}),
        (K.le.trans(Nat.add(k13, 1n), 6n, 8n, Op.nat.le.add(k13, 5n, 1n, 1n, hle13, {==}), {==}),
        (XSt.steps.trans(k13, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xb_new, bits), hs13, hs4),
        (erip4, (Iv.pinned.set_rip(rs3, rsp, rbp, rip4, hp3), Op.stack_rel.set_rip(rs3, xbytes, rbp, ctx, rest, rip4, hstk3)))))))))

def step.instr.store.ok.ge(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.store_idx(12, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.store.ge(off, ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.X.store_idx(12, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.store.ge(off, ctx, a, b)),
    St.Bytes.store64(xbytes, H.W64(512, U32.add(idx, off)), w), rest):
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.X.imm32(3, off, o), Xe.pure.imm32(3, off))
  +bs4 = Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3))
  +bs34 = K.app(Word(8n), bs3, bs4)
  +bs14 = K.app(Word(8n), bs12, bs34)
  +bs5 = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3))
  +bs6 = Xe.pure.bs(o => Ob.X.store_idx(12, 11, 0, 3, o), Xe.pure.store_idx(12, 11, 0, 3))
  +bs_all = Xe.pure.bs(o => Ob.X.store_idx(12, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.store.ge(off, ctx, a, b))
  +eb = pure.bs.then6_group(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.X.imm32(3, off, o), o => Ob.X.rr64(1, 11, 3, o), o => Ob.Load.slot(ctx, b, 3, o), o => Ob.X.store_idx(12, 11, 0, 3, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.imm32(3, off), Xe.pure.rr64(1, 11, 3), Xe.pure.load_slot(ctx, b, 3), Xe.pure.store_idx(12, 11, 0, 3))
  +hcs = code_span.split4(bs_all, bs12, bs34, bs5, bs6, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +rip14 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs14)))
  +rip15 = Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5)))
  +hc12 = Op.p2.fst(Mc.CodeSpan(bs12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15))), hcs)
  +hc34 = Op.p2.fst(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15)), hcs234)
  +hcs56 = Op.p2.snd(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15)), hcs234)
  +hc5 = Op.p2.fst(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15), hcs56)
  +hc6_raw = Op.p2.snd(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15), hcs56)
  +nc_pair = Iv.fits.no_carry8(env.p0(e), idx, off, hp0, hfits)
  +hnc_io = Op.p2.fst({H.carry(idx, off) == False{} : Bool}, {H.carry(U32.add(idx, off), 7) == False{} : Bool}, nc_pair)
  +xb_new = St.Bytes.store64(xbytes, H.W64(512, U32.add(idx, off)), w)
  use_mem_store_pre_ge(e, rs, xbytes, bits, rsp, rbp, ctx, bs14, bs5, idx, off, w, rest,
    MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, xb_new, rest),
    step.mem_store_pre_ge(e, rs, xbytes, bits, ctx, a, b, off, rsp, rbp, idx, w, rest, ea_len, eb_len, hfs, hp, hstk, cs, hc12, hc34, hc5),
    +k15 => +rs5 => hge15 => hle15 => hs15 => +erip5 => +hp5 => +e11 => +e3 => hstk5 =>
      +er12 = pinned.r12(rs5, rsp, rbp, hp5)
      +addr5 = Word.add(64n, Word.add(64n, XE.Regs.get(rs5, 12), XE.Regs.get(rs5, 11)), XW.U64.sext32(H.bits(0)))
      +eaddr_heap: {addr5 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs5, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs5, 11)), XW.U64.sext32(H.bits(0))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs5, 11), Word.add(64n, H.W64(0, idx), H.W64(0, off)), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(0))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         heap_addr.ge(idx, off))
      +eaddr_nc: {addr5 == H.W64(512, U32.add(idx, off)) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs5, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs5, 11)), XW.U64.sext32(H.bits(0))) == H.W64(512, U32.add(idx, off)) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs5, 11), Word.add(64n, H.W64(0, idx), H.W64(0, off)), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(0))) == H.W64(512, U32.add(idx, off)) : Word(64n)};
         heap_addr.ge.nc(idx, off, hnc_io))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr5, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), addr5, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), H.W64(0, 8), False{}, True{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), True{},
           env.can.heap(e, idx, off, 8, False{}, True{}, hp0, hcode), hfits))
      +rip6 = Word.add(64n, XE.Regs.rip(rs5), XW.U64.from_nat(8n))
      +rs6 = XE.Regs.set_rip(rs5, rip6)
      +hs6_raw = Mc.step.store_idx.r12.ok(e, rs5, xbytes, bits, 0, hcan, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs5), rip15, erip5) : Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc6_raw))
      +hs6: XSt.Steps(1n, Mc.StateOf(e, rs5, xbytes, bits), Mc.StateOf(e, rs6, xb_new, bits)) =
        (%eaddr_nc : XSt.Steps(1n, Mc.StateOf(e, rs5, xbytes, bits), Mc.StateOf(e, rs6, St.Bytes.store64(xbytes, _, w), bits));
         %e3 : XSt.Steps(1n, Mc.StateOf(e, rs5, xbytes, bits), Mc.StateOf(e, rs6, St.Bytes.store64(xbytes, addr5, _), bits)); hs6_raw)
      +erip6: {XE.Regs.rip(rs6) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs6), Word.add(64n, rip15, XW.U64.from_nat(8n)),
          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
          Equal.trans(Word(64n), XE.Regs.rip(rs6), rip6, Word.add(64n, rip15, XW.U64.from_nat(8n)),
            Mc.regs.rip.set_rip(rs5, rip6), Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), XE.Regs.rip(rs5), rip15, erip5)),
          step.mem_store_rip(XE.Regs.rip(rs), bs_all, bs12, bs34, bs5, bs6, 8n, eb, {==}))
      (Nat.add(k15, 1n), (rs6,
        (Op.nat.ge1.add_r(k15, 1n, {==}),
        (Op.nat.le.add(k15, 7n, 1n, 1n, hle15, {==}),
        (XSt.steps.trans(k15, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs5, xbytes, bits), Mc.StateOf(e, rs6, xb_new, bits), hs15, hs6),
        (erip6, (Iv.pinned.set_rip(rs5, rsp, rbp, rip6, hp5), Op.stack_rel.set_rip(rs5, xbytes, rbp, ctx, rest, rip6, hstk5)))))))))

def step.instr.store.ok.if(lt: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +elt: {U32.is_lt(off, 2147483648) == lt : Bool},
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.store(off, ctx, a, b, o), Xe.pure.store(off, ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Emit.store(off, ctx, a, b, o), Xe.pure.store(off, ctx, a, b)),
    St.Bytes.store64(xbytes, H.W64(512, U32.add(idx, off)), w), rest):
  match lt elt:
    case True{} ho:
      +eb = Op.pure.if.t(U32.is_lt(off, 2147483648),
        o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))),
        o => Ob.X.store_idx(12, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))),
        Xe.pure.store.lt(off, ctx, a, b), Xe.pure.store.ge(off, ctx, a, b), ho)
      %Equal.sym(Bs(), Xe.pure.bs(o => Ob.Emit.store(off, ctx, a, b, o), Xe.pure.store(off, ctx, a, b)),
        Xe.pure.bs(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store.lt(off, ctx, a, b)), eb) :
        MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx, _, St.Bytes.store64(xbytes, H.W64(512, U32.add(idx, off)), w), rest)
      step.instr.store.ok.lt(e, rs, xbytes, bits, ctx, a, b, off, rsp, rbp, idx, w, rest, ho, hp0, hcode, hfits, ea_len, eb_len, hfs, hp, hstk, cs,
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))
    case False{} hge:
      +eb = Op.pure.if.f(U32.is_lt(off, 2147483648),
        o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))),
        o => Ob.X.store_idx(12, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))),
        Xe.pure.store.lt(off, ctx, a, b), Xe.pure.store.ge(off, ctx, a, b), hge)
      %Equal.sym(Bs(), Xe.pure.bs(o => Ob.Emit.store(off, ctx, a, b, o), Xe.pure.store(off, ctx, a, b)),
        Xe.pure.bs(o => Ob.X.store_idx(12, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.store.ge(off, ctx, a, b)), eb) :
        MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx, _, St.Bytes.store64(xbytes, H.W64(512, U32.add(idx, off)), w), rest)
      step.instr.store.ok.ge(e, rs, xbytes, bits, ctx, a, b, off, rsp, rbp, idx, w, rest, hp0, hcode, hfits, ea_len, eb_len, hfs, hp, hstk, cs,
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))

def step.instr.store.ok(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == True{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.store(off, ctx, a, b, o), Xe.pure.store(off, ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.Emit.store(off, ctx, a, b, o), Xe.pure.store(off, ctx, a, b)),
    St.Bytes.store64(xbytes, H.W64(512, U32.add(idx, off)), w), rest):
  step.instr.store.ok.if(U32.is_lt(off, 2147483648), e, rs, xbytes, bits, ctx, a, b, off, rsp, rbp, idx, w, rest, {==}, hp0, hcode, hfits, ea_len, eb_len, hfs, hp, hstk, cs, hc)

def step.instr.store.trap.lt(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +ho: {U32.is_lt(off, 2147483648) == True{} : Bool},
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store.lt(off, ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3))
  +bs4 = Xe.pure.bs(o => Ob.X.store_idx(12, 11, off, 3, o), Xe.pure.store_idx(12, 11, off, 3))
  +bs_all = Xe.pure.bs(o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store.lt(off, ctx, a, b))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.Load.slot(ctx, b, 3, o), o => Ob.X.store_idx(12, 11, off, 3, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.load_slot(ctx, b, 3), Xe.pure.store_idx(12, 11, off, 3))
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +rip123 = Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hc3 = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  +hc4_raw = Op.p2.snd(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  use_mem_store_pre(e, rs, xbytes, bits, rsp, rbp, ctx, bs12, bs3, idx, w, rest,
    Op.OpTrap(e, rs, xbytes, bits),
    step.mem_store_pre(e, rs, xbytes, bits, ctx, a, b, rsp, rbp, idx, w, rest, ea_len, eb_len, hfs, hp, hstk, cs, hc1, hc2, hc3),
    +k13 => +rs3 => _ => hle13 => hs13 => +erip3 => +hp3 => +e11 => _ => _ =>
      +er12 = pinned.r12(rs3, rsp, rbp, hp3)
      +addr3 = Word.add(64n, Word.add(64n, XE.Regs.get(rs3, 12), XE.Regs.get(rs3, 11)), XW.U64.sext32(H.bits(off)))
      +eaddr_heap: {addr3 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs3, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs3, 11)), XW.U64.sext32(H.bits(off))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs3, 11), H.W64(0, idx), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(off))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         heap_addr.eq(idx, off, ho))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr3, XW.U64.from_nat(8n), False{}, True{}, False{}) == False{} : Bool} =
        (%Equal.sym(Word(64n), addr3, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == False{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), H.W64(0, 8), False{}, True{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), False{},
           env.can.heap(e, idx, off, 8, False{}, True{}, hp0, hcode), hfits))
      (k13, (Mc.StateOf(e, rs3, xbytes, bits),
        (K.le.trans(k13, 5n, 10n, hle13, {==}),
        (hs13, Mc.step.store_idx.r12.trap(e, rs3, xbytes, bits, off, hcan, cs,
          (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip123, erip3) : Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4_raw)))))))

def step.instr.store.trap.ge(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.store_idx(12, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.store.ge(off, ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.X.imm32(3, off, o), Xe.pure.imm32(3, off))
  +bs4 = Xe.pure.bs(o => Ob.X.rr64(1, 11, 3, o), Xe.pure.rr64(1, 11, 3))
  +bs34 = K.app(Word(8n), bs3, bs4)
  +bs14 = K.app(Word(8n), bs12, bs34)
  +bs5 = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3))
  +bs6 = Xe.pure.bs(o => Ob.X.store_idx(12, 11, 0, 3, o), Xe.pure.store_idx(12, 11, 0, 3))
  +bs_all = Xe.pure.bs(o => Ob.X.store_idx(12, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))), Xe.pure.store.ge(off, ctx, a, b))
  +eb = pure.bs.then6_group(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.X.imm32(3, off, o), o => Ob.X.rr64(1, 11, 3, o), o => Ob.Load.slot(ctx, b, 3, o), o => Ob.X.store_idx(12, 11, 0, 3, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.imm32(3, off), Xe.pure.rr64(1, 11, 3), Xe.pure.load_slot(ctx, b, 3), Xe.pure.store_idx(12, 11, 0, 3))
  +hcs = code_span.split4(bs_all, bs12, bs34, bs5, bs6, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +rip14 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs14)))
  +rip15 = Word.add(64n, rip14, XW.U64.from_nat(List.length(&2, Word(8n), bs5)))
  +hc12 = Op.p2.fst(Mc.CodeSpan(bs12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs12, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15))), hcs)
  +hc34 = Op.p2.fst(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15)), hcs234)
  +hcs56 = Op.p2.snd(Mc.CodeSpan(bs34, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12),
    K.P2(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15)), hcs234)
  +hc5 = Op.p2.fst(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15), hcs56)
  +hc6_raw = Op.p2.snd(Mc.CodeSpan(bs5, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip14), Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip15), hcs56)
  use_mem_store_pre_ge(e, rs, xbytes, bits, rsp, rbp, ctx, bs14, bs5, idx, off, w, rest,
    Op.OpTrap(e, rs, xbytes, bits),
    step.mem_store_pre_ge(e, rs, xbytes, bits, ctx, a, b, off, rsp, rbp, idx, w, rest, ea_len, eb_len, hfs, hp, hstk, cs, hc12, hc34, hc5),
    +k15 => +rs5 => _ => hle15 => hs15 => +erip5 => +hp5 => +e11 => _ => _ =>
      +er12 = pinned.r12(rs5, rsp, rbp, hp5)
      +addr5 = Word.add(64n, Word.add(64n, XE.Regs.get(rs5, 12), XE.Regs.get(rs5, 11)), XW.U64.sext32(H.bits(0)))
      +eaddr_heap: {addr5 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs5, 12), St.Heap.va(), er12) : {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs5, 11)), XW.U64.sext32(H.bits(0))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs5, 11), Word.add(64n, H.W64(0, idx), H.W64(0, off)), e11) : {Word.add(64n, Word.add(64n, St.Heap.va(), _), XW.U64.sext32(H.bits(0))) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))) : Word(64n)};
         heap_addr.ge(idx, off))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr5, XW.U64.from_nat(8n), False{}, True{}, False{}) == False{} : Bool} =
        (%Equal.sym(Word(64n), addr5, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == False{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, off))), H.W64(0, 8), False{}, True{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)), False{},
           env.can.heap(e, idx, off, 8, False{}, True{}, hp0, hcode), hfits))
      (k15, (Mc.StateOf(e, rs5, xbytes, bits),
        (K.le.trans(k15, 7n, 10n, hle15, {==}),
        (hs15, Mc.step.store_idx.r12.trap(e, rs5, xbytes, bits, 0, hcan, cs,
          (%Equal.sym(Word(64n), XE.Regs.rip(rs5), rip15, erip5) : Mc.CodeSpan(bs6, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc6_raw)))))))

def step.instr.store.trap.if(lt: Bool, +e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +elt: {U32.is_lt(off, 2147483648) == lt : Bool},
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.store(off, ctx, a, b, o), Xe.pure.store(off, ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  match lt elt:
    case True{} ho:
      +eb = Op.pure.if.t(U32.is_lt(off, 2147483648),
        o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))),
        o => Ob.X.store_idx(12, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))),
        Xe.pure.store.lt(off, ctx, a, b), Xe.pure.store.ge(off, ctx, a, b), ho)
      step.instr.store.trap.lt(e, rs, xbytes, bits, ctx, a, b, off, rsp, rbp, idx, w, rest, ho, hp0, hcode, hfits, ea_len, eb_len, hfs, hp, hstk, cs,
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))
    case False{} hge:
      +eb = Op.pure.if.f(U32.is_lt(off, 2147483648),
        o => Ob.X.store_idx(12, 11, off, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))),
        o => Ob.X.store_idx(12, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.rr64(1, 11, 3, Ob.X.imm32(3, off, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))))),
        Xe.pure.store.lt(off, ctx, a, b), Xe.pure.store.ge(off, ctx, a, b), hge)
      step.instr.store.trap.ge(e, rs, xbytes, bits, ctx, a, b, off, rsp, rbp, idx, w, rest, hp0, hcode, hfits, ea_len, eb_len, hfs, hp, hstk, cs,
        (%eb : Mc.CodeSpan(_, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)); hc))

def step.instr.store.trap(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +off: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, 8)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.Emit.store(off, ctx, a, b, o), Xe.pure.store(off, ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  step.instr.store.trap.if(U32.is_lt(off, 2147483648), e, rs, xbytes, bits, ctx, a, b, off, rsp, rbp, idx, w, rest, {==}, hp0, hcode, hfits, ea_len, eb_len, hfs, hp, hstk, cs, hc)

# 3B-2. store8{} (ok & trap)
def step.instr.store8.ok(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == True{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store8(ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store8(ctx, a, b)),
    XM.Bytes.set(xbytes, H.W64(512, idx), Sd.Word.low(8n, 56n, w)), rest):
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3))
  +bs4: Bs() = [Sd.Byte.from_u32(67), Sd.Byte.from_u32(136), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)]
  +bs_all = Xe.pure.bs(o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store8(ctx, a, b))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.Load.slot(ctx, b, 3, o), o => Ob.X.store8_r11_bl(o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.load_slot(ctx, b, 3), Xe.pure.bytes([67, 136, 28, 28]))
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +rip123 = Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hc3 = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  +hc4_raw = Op.p2.snd(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  +eidx0 = X.adc.zero(64n, H.W64(0, idx))
  +xb_new = XM.Bytes.set(xbytes, H.W64(512, idx), Sd.Word.low(8n, 56n, w))
  use_mem_store_pre(e, rs, xbytes, bits, rsp, rbp, ctx, bs12, bs3, idx, w, rest,
    MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, xb_new, rest),
    step.mem_store_pre(e, rs, xbytes, bits, ctx, a, b, rsp, rbp, idx, w, rest, ea_len, eb_len, hfs, hp, hstk, cs, hc1, hc2, hc3),
    +k13 => +rs3 => hge13 => hle13 => hs13 => +erip3 => +hp3 => +e11 => +e3 => hstk3 =>
      +er12 = pinned.r12(rs3, rsp, rbp, hp3)
      +addr3 = Word.add(64n, XE.Regs.get(rs3, 12), XE.Regs.get(rs3, 11))
      +eaddr_heap: {addr3 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs3, 12), St.Heap.va(), er12) : {Word.add(64n, _, XE.Regs.get(rs3, 11)) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs3, 11), H.W64(0, idx), e11) : {Word.add(64n, St.Heap.va(), _) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)};
         Equal.cong(Word(64n), Word(64n), z => Word.add(64n, St.Heap.va(), z), H.W64(0, idx), Word.add(64n, H.W64(0, idx), H.W64(0, 0)),
           Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, 0)), H.W64(0, idx), eidx0)))
      +eaddr_512: {addr3 == H.W64(512, idx) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs3, 12), St.Heap.va(), er12) : {Word.add(64n, _, XE.Regs.get(rs3, 11)) == H.W64(512, idx) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs3, 11), H.W64(0, idx), e11) : {Word.add(64n, St.Heap.va(), _) == H.W64(512, idx) : Word(64n)};
         base_idx.eq(512, idx))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr3, XW.U64.one(), False{}, True{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), addr3, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.one(), False{}, True{}, False{}) == True{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))), H.W64(0, 1), False{}, True{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)), True{},
           env.can.heap(e, idx, 0, 1, False{}, True{}, hp0, hcode), hfits))
      +rip4 = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(4n))
      +rs4 = XE.Regs.set_rip(rs3, rip4)
      +hs4_raw = Mc.step.store8_r11_bl.ok(e, rs3, xbytes, bits, hcan, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip123, erip3) : Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4_raw))
      +hs4: XSt.Steps(1n, Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xb_new, bits)) =
        (%eaddr_512 : XSt.Steps(1n, Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, XM.Bytes.set(xbytes, _, Sd.Word.low(8n, 56n, w)), bits));
         %e3 : XSt.Steps(1n, Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, XM.Bytes.set(xbytes, addr3, XW.U64.lo8(_)), bits)); hs4_raw)
      +erip4: {XE.Regs.rip(rs4) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, rip123, XW.U64.from_nat(4n)),
          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
          Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4, Word.add(64n, rip123, XW.U64.from_nat(4n)),
            Mc.regs.rip.set_rip(rs3, rip4), Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs3), rip123, erip3)),
          step.mem_store_rip(XE.Regs.rip(rs), bs_all, bs1, bs2, bs3, bs4, 4n, eb, {==}))
      (Nat.add(k13, 1n), (rs4,
        (Op.nat.ge1.add_r(k13, 1n, {==}),
        (K.le.trans(Nat.add(k13, 1n), 6n, 8n, Op.nat.le.add(k13, 5n, 1n, 1n, hle13, {==}), {==}),
        (XSt.steps.trans(k13, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xb_new, bits), hs13, hs4),
        (erip4, (Iv.pinned.set_rip(rs3, rsp, rbp, rip4, hp3), Op.stack_rel.set_rip(rs3, xbytes, rbp, ctx, rest, rip4, hstk3)))))))))

def step.instr.store8.trap(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store8(ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3))
  +bs4: Bs() = [Sd.Byte.from_u32(67), Sd.Byte.from_u32(136), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)]
  +bs_all = Xe.pure.bs(o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.store8(ctx, a, b))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.Load.slot(ctx, b, 3, o), o => Ob.X.store8_r11_bl(o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.load_slot(ctx, b, 3), Xe.pure.bytes([67, 136, 28, 28]))
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +rip123 = Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hc3 = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  +hc4_raw = Op.p2.snd(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  +eidx0 = X.adc.zero(64n, H.W64(0, idx))
  use_mem_store_pre(e, rs, xbytes, bits, rsp, rbp, ctx, bs12, bs3, idx, w, rest,
    Op.OpTrap(e, rs, xbytes, bits),
    step.mem_store_pre(e, rs, xbytes, bits, ctx, a, b, rsp, rbp, idx, w, rest, ea_len, eb_len, hfs, hp, hstk, cs, hc1, hc2, hc3),
    +k13 => +rs3 => _ => hle13 => hs13 => +erip3 => +hp3 => +e11 => _ => _ =>
      +er12 = pinned.r12(rs3, rsp, rbp, hp3)
      +addr3 = Word.add(64n, XE.Regs.get(rs3, 12), XE.Regs.get(rs3, 11))
      +eaddr_heap: {addr3 == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs3, 12), St.Heap.va(), er12) : {Word.add(64n, _, XE.Regs.get(rs3, 11)) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs3, 11), H.W64(0, idx), e11) : {Word.add(64n, St.Heap.va(), _) == Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))) : Word(64n)};
         Equal.cong(Word(64n), Word(64n), z => Word.add(64n, St.Heap.va(), z), H.W64(0, idx), Word.add(64n, H.W64(0, idx), H.W64(0, 0)),
           Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), H.W64(0, 0)), H.W64(0, idx), eidx0)))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr3, XW.U64.one(), False{}, True{}, False{}) == False{} : Bool} =
        (%Equal.sym(Word(64n), addr3, Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))), eaddr_heap) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.one(), False{}, True{}, False{}) == False{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, idx), H.W64(0, 0))), H.W64(0, 1), False{}, True{}, False{}),
           WmM.Wasm.Mem.fits(env.p0(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 1)), False{},
           env.can.heap(e, idx, 0, 1, False{}, True{}, hp0, hcode), hfits))
      (k13, (Mc.StateOf(e, rs3, xbytes, bits),
        (K.le.trans(k13, 5n, 10n, hle13, {==}),
        (hs13, Mc.step.store8_r11_bl.trap(e, rs3, xbytes, bits, hcan, cs,
          (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip123, erip3) : Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4_raw)))))))

# 3B-3. flat_store{} (ok & trap)
def step.instr.flat_store.ok(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)), +hp1: XMm.PagesOk(env.p1(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == True{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.store_idx(13, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_store(ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx,
    Xe.pure.bs(o => Ob.X.store_idx(13, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_store(ctx, a, b)),
    St.Bytes.store64(xbytes, H.W64(514, idx), w), rest):
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3))
  +bs4 = Xe.pure.bs(o => Ob.X.store_idx(13, 11, 0, 3, o), Xe.pure.store_idx(13, 11, 0, 3))
  +bs_all = Xe.pure.bs(o => Ob.X.store_idx(13, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_store(ctx, a, b))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.Load.slot(ctx, b, 3, o), o => Ob.X.store_idx(13, 11, 0, 3, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.load_slot(ctx, b, 3), Xe.pure.store_idx(13, 11, 0, 3))
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +rip123 = Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hc3 = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  +hc4_raw = Op.p2.snd(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  +xb_new = St.Bytes.store64(xbytes, H.W64(514, idx), w)
  use_mem_store_pre(e, rs, xbytes, bits, rsp, rbp, ctx, bs12, bs3, idx, w, rest,
    MemStoreOk(e, rs, xbytes, bits, rsp, rbp, ctx, bs_all, xb_new, rest),
    step.mem_store_pre(e, rs, xbytes, bits, ctx, a, b, rsp, rbp, idx, w, rest, ea_len, eb_len, hfs, hp, hstk, cs, hc1, hc2, hc3),
    +k13 => +rs3 => hge13 => hle13 => hs13 => +erip3 => +hp3 => +e11 => +e3 => hstk3 =>
      +er13 = pinned.r13(rs3, rsp, rbp, hp3)
      +addr3 = Word.add(64n, XE.Regs.get(rs3, 13), XE.Regs.get(rs3, 11))
      +eaddr_flat: {addr3 == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs3, 13), St.Flat.va(), er13) : {Word.add(64n, _, XE.Regs.get(rs3, 11)) == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs3, 11), H.W64(0, idx), e11) : {Word.add(64n, St.Flat.va(), _) == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)}; {==})
      +eaddr_514: {addr3 == H.W64(514, idx) : Word(64n)} =
        Equal.trans(Word(64n), addr3, Word.add(64n, St.Flat.va(), H.W64(0, idx)), H.W64(514, idx), eaddr_flat, base_idx.eq(514, idx))
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr3, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), addr3, Word.add(64n, St.Flat.va(), H.W64(0, idx)), eaddr_flat) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Flat.va(), H.W64(0, idx)), H.W64(0, 8), False{}, True{}, False{}),
           WmM.Wasm.Mem.fits(env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)), True{},
           env.can.flat(e, idx, False{}, True{}, hp0, hp1, hcode), hfits))
      +rip4 = Word.add(64n, XE.Regs.rip(rs3), XW.U64.from_nat(8n))
      +rs4 = XE.Regs.set_rip(rs3, rip4)
      +hs4_raw = Mc.step.store_idx.r13.ok(e, rs3, xbytes, bits, hcan, cs,
        (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip123, erip3) : Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4_raw))
      +hs4: XSt.Steps(1n, Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xb_new, bits)) =
        (%eaddr_514 : XSt.Steps(1n, Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, St.Bytes.store64(xbytes, _, w), bits));
         %e3 : XSt.Steps(1n, Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, St.Bytes.store64(xbytes, addr3, _), bits)); hs4_raw)
      +erip4: {XE.Regs.rip(rs4) == Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.rip(rs4), Word.add(64n, rip123, XW.U64.from_nat(8n)),
          Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs_all))),
          Equal.trans(Word(64n), XE.Regs.rip(rs4), rip4, Word.add(64n, rip123, XW.U64.from_nat(8n)),
            Mc.regs.rip.set_rip(rs3, rip4), Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(8n)), XE.Regs.rip(rs3), rip123, erip3)),
          step.mem_store_rip(XE.Regs.rip(rs), bs_all, bs1, bs2, bs3, bs4, 8n, eb, {==}))
      (Nat.add(k13, 1n), (rs4,
        (Op.nat.ge1.add_r(k13, 1n, {==}),
        (K.le.trans(Nat.add(k13, 1n), 6n, 8n, Op.nat.le.add(k13, 5n, 1n, 1n, hle13, {==}), {==}),
        (XSt.steps.trans(k13, 1n, Mc.StateOf(e, rs, xbytes, bits), Mc.StateOf(e, rs3, xbytes, bits), Mc.StateOf(e, rs4, xb_new, bits), hs13, hs4),
        (erip4, (Iv.pinned.set_rip(rs3, rsp, rbp, rip4, hp3), Op.stack_rel.set_rip(rs3, xbytes, rbp, ctx, rest, rip4, hstk3)))))))))

def step.instr.flat_store.trap(+e: Mc.Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ctx: Ob.Ctx, +a: U32, +b: U32, +rsp: Word(64n), +rbp: Word(64n),
  +idx: U32, +w: Word(64n), +rest: List<&2, Sx.Wasm.Value>,
  +hp0: XMm.PagesOk(env.p0(e)), +hp1: XMm.PagesOk(env.p1(e)),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfits: {WmM.Wasm.Mem.fits(env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) == False{} : Bool},
  +ea_len: {U32.to_nat(a) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +eb_len: {U32.to_nat(b) == 1n+List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hfs: Op.FrameStack(rbp, rsp, ctx), +hp: Iv.PinnedRegs(rs, rsp, rbp),
  +hstk: Iv.StackRel(rs, xbytes, rbp, ctx, Con{Sx.Wasm.Value.i64{w}, Con{Sx.Wasm.Value.i32{idx}, rest}}),
  +cs: St.CodeSame(xbytes, Mc.Env.m0(e)),
  +hc: Mc.CodeSpan(Xe.pure.bs(o => Ob.X.store_idx(13, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_store(ctx, a, b)),
    Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs))) ->
  Op.OpTrap(e, rs, xbytes, bits):
  +bs1 = Xe.pure.bs(o => Ob.Load.slot(ctx, a, 11, o), Xe.pure.load_slot(ctx, a, 11))
  +bs2 = Xe.pure.bs(o => Ob.X.mov32(11, 11, o), Xe.pure.mov32(11, 11))
  +bs12 = K.app(Word(8n), bs1, bs2)
  +bs3 = Xe.pure.bs(o => Ob.Load.slot(ctx, b, 3, o), Xe.pure.load_slot(ctx, b, 3))
  +bs4 = Xe.pure.bs(o => Ob.X.store_idx(13, 11, 0, 3, o), Xe.pure.store_idx(13, 11, 0, 3))
  +bs_all = Xe.pure.bs(o => Ob.X.store_idx(13, 11, 0, 3, Ob.Load.slot(ctx, b, 3, Ob.X.mov32(11, 11, Ob.Load.slot(ctx, a, 11, o)))), Xe.pure.flat_store(ctx, a, b))
  +eb = pure.bs.then3(o => Ob.Load.slot(ctx, a, 11, o), o => Ob.X.mov32(11, 11, o), o => Ob.Load.slot(ctx, b, 3, o), o => Ob.X.store_idx(13, 11, 0, 3, o),
    Xe.pure.load_slot(ctx, a, 11), Xe.pure.mov32(11, 11), Xe.pure.load_slot(ctx, b, 3), Xe.pure.store_idx(13, 11, 0, 3))
  +hcs = code_span.split4(bs_all, bs1, bs2, bs3, bs4, eb, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs), hc)
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs1)))
  +rip12 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(List.length(&2, Word(8n), bs12)))
  +rip123 = Word.add(64n, rip12, XW.U64.from_nat(List.length(&2, Word(8n), bs3)))
  +hc1 = Op.p2.fst(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hcs234 = Op.p2.snd(Mc.CodeSpan(bs1, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), XE.Regs.rip(rs)),
    K.P2(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123))), hcs)
  +hc2 = Op.p2.fst(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hcs34 = Op.p2.snd(Mc.CodeSpan(bs2, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip1),
    K.P2(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123)), hcs234)
  +hc3 = Op.p2.fst(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  +hc4_raw = Op.p2.snd(Mc.CodeSpan(bs3, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip12), Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), rip123), hcs34)
  use_mem_store_pre(e, rs, xbytes, bits, rsp, rbp, ctx, bs12, bs3, idx, w, rest,
    Op.OpTrap(e, rs, xbytes, bits),
    step.mem_store_pre(e, rs, xbytes, bits, ctx, a, b, rsp, rbp, idx, w, rest, ea_len, eb_len, hfs, hp, hstk, cs, hc1, hc2, hc3),
    +k13 => +rs3 => _ => hle13 => hs13 => +erip3 => +hp3 => +e11 => _ => _ =>
      +er13 = pinned.r13(rs3, rsp, rbp, hp3)
      +addr3 = Word.add(64n, XE.Regs.get(rs3, 13), XE.Regs.get(rs3, 11))
      +eaddr_flat: {addr3 == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)} =
        (%Equal.sym(Word(64n), XE.Regs.get(rs3, 13), St.Flat.va(), er13) : {Word.add(64n, _, XE.Regs.get(rs3, 11)) == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs3, 11), H.W64(0, idx), e11) : {Word.add(64n, St.Flat.va(), _) == Word.add(64n, St.Flat.va(), H.W64(0, idx)) : Word(64n)}; {==})
      +hcan: {XM.Vmas.can(Mc.Env.vmas(e), addr3, XW.U64.from_nat(8n), False{}, True{}, False{}) == False{} : Bool} =
        (%Equal.sym(Word(64n), addr3, Word.add(64n, St.Flat.va(), H.W64(0, idx)), eaddr_flat) :
          {XM.Vmas.can(Mc.Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == False{} : Bool};
         Equal.trans(Bool, XM.Vmas.can(Mc.Env.vmas(e), Word.add(64n, St.Flat.va(), H.W64(0, idx)), H.W64(0, 8), False{}, True{}, False{}),
           WmM.Wasm.Mem.fits(env.p1(e), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, idx)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)), False{},
           env.can.flat(e, idx, False{}, True{}, hp0, hp1, hcode), hfits))
      (k13, (Mc.StateOf(e, rs3, xbytes, bits),
        (K.le.trans(k13, 5n, 10n, hle13, {==}),
        (hs13, Mc.step.store_idx.r13.trap(e, rs3, xbytes, bits, hcan, cs,
          (%Equal.sym(Word(64n), XE.Regs.rip(rs3), rip123, erip3) : Mc.CodeSpan(bs4, Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), _); hc4_raw)))))))
# 3C. Memory preservation for heap/flat stores (64-bit & 8-bit)
# -------------------------------------------------------------

def cmp.lt_ge.contra(c: Cmp, hlt: {Cmp.is_lt(c) == True{} : Bool}, hge: {Cmp.is_ge(c) == True{} : Bool}) -> {True{} == False{} : Bool}:
  match c hlt hge:
    case LT{} _ hg0: Equal.sym(Bool, False{}, True{}, hg0)
    case EQ{} hl0 _: Equal.sym(Bool, False{}, True{}, hl0)
    case GT{} hl0 _: Equal.sym(Bool, False{}, True{}, hl0)

def u32.ne_of_lt_ge.if(c: Cmp, +a: U32, +b: U32, +k: U32,
  ec: {U32.cmp(a, b) == c : Cmp},
  hlt: {U32.is_lt(a, k) == True{} : Bool}, hge: {U32.is_ge(b, k) == True{} : Bool}) ->
  {Cmp.is_eq(c) == False{} : Bool}:
  match c ec:
    case LT{} _: {==}
    case GT{} _: {==}
    case EQ{} eq_c:
      +eab: {a == b : U32} = Q.eq.of(a, b, (%Equal.sym(Cmp, U32.cmp(a, b), EQ{}, eq_c) : {Cmp.is_eq(_) == True{} : Bool}; {==}))
      +hlt_b: {U32.is_lt(b, k) == True{} : Bool} = (%eab : {U32.is_lt(_, k) == True{} : Bool}; hlt)
      cmp.lt_ge.contra(U32.cmp(b, k), hlt_b, hge)

def u32.ne_of_lt_ge(+a: U32, +b: U32, +k: U32,
  hlt: {U32.is_lt(a, k) == True{} : Bool}, hge: {U32.is_ge(b, k) == True{} : Bool}) ->
  {U32.is_eq(a, b) == False{} : Bool}:
  u32.ne_of_lt_ge.if(U32.cmp(a, b), a, b, k, {==}, hlt, hge)

def load64.set.hi_ne(+m: XM.Bytes, +a: Word(64n), +c: Word(64n), +b: Word(8n),
  +hc: St.Aligned8(c), +hne: {U32.is_eq(St.Hi(a), St.Hi(c)) == False{} : Bool}) ->
  {St.Bytes.load64(XM.Bytes.set(m, a, b), c) == St.Bytes.load64(m, c) : Word(64n)}:
  Iv.load64.eq_of_bytes(XM.Bytes.set(m, a, b), m, c,
    St.bytes.get.set.hi_ne(m, a, c, b, hne),
    St.bytes.get.set.hi_ne(m, a, Word.add(64n, c, XW.U64.one()), b,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.one())), St.Hi(c), Iv.aligned8.add_k.hi(c, hc, True{}, False{}, False{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    St.bytes.get.set.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(2n)), b,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(2n))), St.Hi(c), Iv.aligned8.add_k.hi(c, hc, False{}, True{}, False{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    St.bytes.get.set.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(3n)), b,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(3n))), St.Hi(c), Iv.aligned8.add_k.hi(c, hc, True{}, True{}, False{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    St.bytes.get.set.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(4n)), b,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(4n))), St.Hi(c), Iv.aligned8.add_k.hi(c, hc, False{}, False{}, True{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    St.bytes.get.set.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(5n)), b,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(5n))), St.Hi(c), Iv.aligned8.add_k.hi(c, hc, True{}, False{}, True{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    St.bytes.get.set.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(6n)), b,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(6n))), St.Hi(c), Iv.aligned8.add_k.hi(c, hc, False{}, True{}, True{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)),
    St.bytes.get.set.hi_ne(m, a, Word.add(64n, c, XW.U64.from_nat(7n)), b,
      (%Equal.sym(U32, St.Hi(Word.add(64n, c, XW.U64.from_nat(7n))), St.Hi(c), Iv.aligned8.add_k.hi(c, hc, True{}, True{}, True{})) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne)))

def glob_rel.set.hi_ne(+xbytes: XM.Bytes, +gls: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nf: U32, +argc: Word(64n),
  +a: Word(64n), +b: Word(8n), hg: Iv.GlobRel(xbytes, gls, p0, p1, nf, argc),
  +hne: {U32.is_eq(St.Hi(a), 256) == False{} : Bool}) ->
  Iv.GlobRel(XM.Bytes.set(xbytes, a, b), gls, p0, p1, nf, argc):
  (g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, (gp0, (gp1, (gnf, (gac, (gg, gfg))))))))))))) = hg
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 0)), St.Bytes.load64(xbytes, H.W64(256, 0)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 0)), load64.set.hi_ne(xbytes, a, H.W64(256, 0), b, ({==}, ({==}, {==})), hne), g0),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 8)), St.Bytes.load64(xbytes, H.W64(256, 8)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 1)), load64.set.hi_ne(xbytes, a, H.W64(256, 8), b, ({==}, ({==}, {==})), hne), g1),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 16)), St.Bytes.load64(xbytes, H.W64(256, 16)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 2)), load64.set.hi_ne(xbytes, a, H.W64(256, 16), b, ({==}, ({==}, {==})), hne), g2),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 24)), St.Bytes.load64(xbytes, H.W64(256, 24)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 3)), load64.set.hi_ne(xbytes, a, H.W64(256, 24), b, ({==}, ({==}, {==})), hne), g3),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 32)), St.Bytes.load64(xbytes, H.W64(256, 32)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 4)), load64.set.hi_ne(xbytes, a, H.W64(256, 32), b, ({==}, ({==}, {==})), hne), g4),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 40)), St.Bytes.load64(xbytes, H.W64(256, 40)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 5)), load64.set.hi_ne(xbytes, a, H.W64(256, 40), b, ({==}, ({==}, {==})), hne), g5),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 48)), St.Bytes.load64(xbytes, H.W64(256, 48)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 6)), load64.set.hi_ne(xbytes, a, H.W64(256, 48), b, ({==}, ({==}, {==})), hne), g6),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 56)), St.Bytes.load64(xbytes, H.W64(256, 56)), Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gls, 7)), load64.set.hi_ne(xbytes, a, H.W64(256, 56), b, ({==}, ({==}, {==})), hne), g7),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 64)), St.Bytes.load64(xbytes, H.W64(256, 64)), p0, load64.set.hi_ne(xbytes, a, H.W64(256, 64), b, ({==}, ({==}, {==})), hne), gp0),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 72)), St.Bytes.load64(xbytes, H.W64(256, 72)), p1, load64.set.hi_ne(xbytes, a, H.W64(256, 72), b, ({==}, ({==}, {==})), hne), gp1),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 80)), St.Bytes.load64(xbytes, H.W64(256, 80)), H.W64(0, nf), load64.set.hi_ne(xbytes, a, H.W64(256, 80), b, ({==}, ({==}, {==})), hne), gnf),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 88)), St.Bytes.load64(xbytes, H.W64(256, 88)), argc, load64.set.hi_ne(xbytes, a, H.W64(256, 88), b, ({==}, ({==}, {==})), hne), gac),
  (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 96)), St.Bytes.load64(xbytes, H.W64(256, 96)), St.Grow.va(), load64.set.hi_ne(xbytes, a, H.W64(256, 96), b, ({==}, ({==}, {==})), hne), gg),
   Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xbytes, a, b), H.W64(256, 104)), St.Bytes.load64(xbytes, H.W64(256, 104)), St.FlatGrow.va(), load64.set.hi_ne(xbytes, a, H.W64(256, 104), b, ({==}, ({==}, {==})), hne), gfg))))))))))))))

def locals_rel.of_stack_load64(~xb1: XM.Bytes, ~xb2: XM.Bytes,
  ~heq: @+a: Word(64n) -> St.Aligned8(a) -> {U32.is_ge(St.Hi(a), 28673) == True{} : Bool} ->
    {St.Bytes.load64(xb1, a) == St.Bytes.load64(xb2, a) : Word(64n)},
  +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>, +i: U32,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  hl: Iv.LocalsRel(xb2, rbp, i, locs)) -> Iv.LocalsRel(xb1, rbp, i, locs):
  match locs hl:
    case Nil{} _: Unit{}
    case Con{v, rest} p:
      (hv, hr) = p
      +addr = Iv.SlotAddr(rbp, Ob.Local.slot(i))
      (Equal.trans(Word(64n), St.Bytes.load64(xb1, addr), St.Bytes.load64(xb2, addr), St.Val64(v),
        heq(addr, Iv.slot_addr.aligned8(rbp, Ob.Local.slot(i), hal), Op.slot_addr.hi_ge(rbp, Ob.Local.slot(i), hhi)), hv),
       locals_rel.of_stack_load64(~xb1, ~xb2, ~heq, rbp, rest, U32.inc(i), hal, hhi, hr))

def slot_val.of_stack_load64.if(lt: Bool, +rs: XE.Regs, +xb1: XM.Bytes, +xb2: XM.Bytes, +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  heq: @+a: Word(64n) -> St.Aligned8(a) -> {U32.is_ge(St.Hi(a), 28673) == True{} : Bool} ->
    {St.Bytes.load64(xb1, a) == St.Bytes.load64(xb2, a) : Word(64n)}) ->
  {Bool.pick(Word(64n), lt, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
   Bool.pick(Word(64n), lt, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(xb2, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}:
  match lt:
    case True{}: {==}
    case False{}:
      heq(Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)),
        Iv.slot_addr.aligned8(rbp, Ob.Spill.slot(ctx, d), hal),
        Op.slot_addr.hi_ge(rbp, Ob.Spill.slot(ctx, d), hhi))

def stack_rel.of_stack_load64(~xb1: XM.Bytes, ~xb2: XM.Bytes,
  ~heq: @+a: Word(64n) -> St.Aligned8(a) -> {U32.is_ge(St.Hi(a), 28673) == True{} : Bool} ->
    {St.Bytes.load64(xb1, a) == St.Bytes.load64(xb2, a) : Word(64n)},
  +rs: XE.Regs, +rbp: Word(64n), +ctx: Ob.Ctx, stk: List<&2, Sx.Wasm.Value>,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  hs: Iv.StackRel(rs, xb2, rbp, ctx, stk)) -> Iv.StackRel(rs, xb1, rbp, ctx, stk):
  match stk hs:
    case Nil{} _: Unit{}
    case Con{v, +rest} p:
      (hv, hr) = p
      +d = U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))
      (Equal.trans(Word(64n), Iv.SlotVal(rs, xb1, rbp, ctx, d), Iv.SlotVal(rs, xb2, rbp, ctx, d), St.Val64(v),
        slot_val.of_stack_load64.if(U32.is_lt(d, 8), rs, xb1, xb2, rbp, ctx, d, hal, hhi, heq), hv),
       stack_rel.of_stack_load64(~xb1, ~xb2, ~heq, rs, rbp, ctx, rest, hal, hhi, hr))

def load64.store64.no_carry.stack(+m: XM.Bytes, +hb: U32, +lo: U32, +w: Word(64n),
  +hnc7: {H.carry(lo, 7) == False{} : Bool}, +hlt: {U32.is_lt(hb, 28673) == True{} : Bool},
  +c: Word(64n), hc: St.Aligned8(c), hge: {U32.is_ge(St.Hi(c), 28673) == True{} : Bool}) ->
  {St.Bytes.load64(St.Bytes.store64(m, H.W64(hb, lo), w), c) == St.Bytes.load64(m, c) : Word(64n)}:
  Iv.load64.store64.no_carry_hi_ne(m, hb, lo, c, w, hnc7, hc, u32.ne_of_lt_ge(hb, St.Hi(c), 28673, hlt, hge))

def load64.set.stack(+m: XM.Bytes, +hb: U32, +lo: U32, +b: Word(8n),
  +hlt: {U32.is_lt(hb, 28673) == True{} : Bool},
  +c: Word(64n), hc: St.Aligned8(c), hge: {U32.is_ge(St.Hi(c), 28673) == True{} : Bool}) ->
  {St.Bytes.load64(XM.Bytes.set(m, H.W64(hb, lo), b), c) == St.Bytes.load64(m, c) : Word(64n)}:
  load64.set.hi_ne(m, H.W64(hb, lo), c, b, hc,
    (%Equal.sym(U32, St.Hi(H.W64(hb, lo)), hb, H.hi.of(hb, lo)) : {U32.is_eq(_, St.Hi(c)) == False{} : Bool};
     u32.ne_of_lt_ge(hb, St.Hi(c), 28673, hlt, hge)))

# Link: shared X86 stub lemmas for session and batch runners
# ==========================================================
#
# Shared proof infrastructure used by both x86_session.bend and x86_batch.bend:
# 1. Stub.branch (0x4001d6): argc = 2 -> 0x4002f5 (session), argc = 1 -> 0x4001e1 (batch).
# 2. Frame.fits / Nat.fits / N.fits(32n, _) equivalences.
# 3. Stack & Heap memory read/write bridges preserving StoreRel, FnWorld, CodeSame.
# 4. call __write_all (0x400418) wrapper (handling Calls.grant, zero, and nonzero).
# 5. Direct-call (Laws 1 & 2) and Subset-call (Law 3) wrappers for Rt.alloc (23) & Rt.run (24).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../Wasm/shared/valid.bend as Vd
import ../../../Wasm/shared/exec.bend as Ex
import ../../../Wasm/impl.bend as Wm
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/syntax.bend as XS
import ../../../X86/shared/decode.bend as XD
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/elf.bend as XEl
import ../../../X86/shared/exec.bend as XE
import ../../../X86/impl.bend as X8
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as Su
import ../../shared/wasm/index.bend as Ix
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/items.bend as It
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/cost.bend as Co
import ../../shared/wasm/access.bend as A
import ../../shared/wasm/mem.bend as M
import ../../shared/wasm/host.bend as Hs
import ../../shared/wasm/run.bend as R
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/calls.bend as WCa
import ../../shared/wasm/table.bend as Tb
import ../../shared/wasm/inst.bend as InW
import ../../shared/wasm/limits.bend as Lm
import ../../shared/x86/word.bend as X
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/step.bend as XSt
import ../../shared/x86/decode.bend as Dc
import ../../shared/x86/elf.bend as El
import ./nums.bend as Nu
import ./low.bend as Lo
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./slots.bend as Sl
import ./fits.bend as Ft
import ./arity.bend as Ar
import ./valid.bend as Va
import ./fine.bend as Fi
import ./world.bend as Wl
import ./does.bend as Do
import ./ins_exps.bend as Ie
import ./ins_call.bend as Ic
import ./calls.bend as Cs
import ./laid_bytes.bend as Lb
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc
import ./x86_op.bend as Op
import ./x86_instr.bend as In
import ./x86_ctrl.bend as Ct
import ./x86_call.bend as Ca
import ./x86_world.bend as Wd
import ./x86_step.bend as Xs
import ./x86_sim.bend as Sm
import ./x86_start.bend as XS0
import ./x86_depth.bend as Dp

def Bs() -> Data:
  List<&2, Word(8n)>

# ---------------------------------------------------------------------------
# 1. Stub.branch (0x4001d6): argc = 2 -> 0x4002f5, argc = 1 -> 0x4001e1
# ---------------------------------------------------------------------------

def Branch.rs_after(+argc: Word(64n), +rip: Word(64n)) -> XE.Regs:
  +fl = XW.Flags.sub(64n, argc, XW.U64.one(), Word.sub(64n, argc, XW.U64.one()))
  XE.Regs{
    St.Flat.va(), H.W64(0, 4194759), H.W64(0, 3), argc, XEl.Stack.rsp(), XW.U64.zero(),
    H.W64(0, 65536), XW.U64.zero(), XW.U64.sext32(H.bits(4294967295)), XW.U64.zero(),
    H.W64(0, 34), XW.U64.zero(), St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(),
    rip, fl
  }

def load_argc_u64(+e: Mc.Env, +xb: XM.Bytes, +argc: Word(64n),
  +hbss: {U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  +hargc: {St.Bytes.load64(xb, H.W64(256, 88)) == argc : Word(64n)}) ->
  {XM.Mem.load_u64(Mc.Env.mem(e, xb), Word.add(64n, St.Data.va(), XW.U64.sext8(Sd.Byte.from_u32(88)))) == Some{argc} : Maybe<&2, Word(64n)>}:
  match e hbss:
    case Mc.Env{+bss, +lo, +hi, _, +batch, +p0, +p1, +nxt, _, _, _, _, _, _, _} hb0:
      +hcan: {XM.Vmas.can(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), H.W64(256, 88), H.W64(0, 8), True{}, False{}, False{}) == True{} : Bool} =
        XMm.vmas.can.data(batch, p0, p1, bss, lo, hi, 88, 8, True{}, False{}, {==}, Op.u32.le.trans(96, 1048576, bss, {==}, hb0))
      %Equal.sym(Bool, XM.Vmas.can(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), H.W64(256, 88), H.W64(0, 8), True{}, False{}, False{}), True{}, hcan) :
        {XM.Mem.load_u64.if(_, xb, H.W64(256, 88)) == Some{argc} : Maybe<&2, Word(64n)>}
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => Some{z}, St.Bytes.load64(xb, H.W64(256, 88)), argc, hargc)

def glob_rel.argc(+xb: XM.Bytes, +gs: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nu: U32, +argc: Word(64n),
  hg: Iv.GlobRel(xb, gs, p0, p1, nu, argc)) -> {St.Bytes.load64(xb, H.W64(256, 88)) == argc : Word(64n)}:
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (garg, _)))))))))))) = hg
  garg

def store_rel.argc(+e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  sr: Wd.StoreRel(e, xb, s, nf, argc, tab)) -> {St.Bytes.load64(xb, H.W64(256, 88)) == argc : Word(64n)}:
  (+p0, (+p1, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (hg, _))))))))))))))))) = sr
  glob_rel.argc(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc, hg)

def branch.to_session(+bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +p0: Word(64n), +p1: Word(64n), +nxt: Word(64n), +xb: XM.Bytes,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hbss: {U32.is_le(1048576, bss) == True{} : Bool},
  +hargc: {St.Bytes.load64(xb, H.W64(256, 88)) == XW.U64.from_nat(2n) : Word(64n)},
  +cs: St.CodeSame(xb, m_ld),
  +hc_br: Mc.CodeSpan(XS0.Stub.branch(), bss, lo, hi, m_ld, H.W64(0, 4194774))) ->
  XSt.Steps(2n,
    Mc.StateOf(Mc.Env{bss, lo, hi, m_ld, None{}, p0, p1, nxt, 0n, pages, grows, calls, stdin, stdout, mode},
      XS0.Branch.rs(XW.U64.from_nat(2n)), xb, bits),
    Mc.StateOf(Mc.Env{bss, lo, hi, m_ld, None{}, p0, p1, nxt, 0n, pages, grows, calls, stdin, stdout, mode},
      Branch.rs_after(XW.U64.from_nat(2n), H.W64(0, 4195061)), xb, bits)):
  +e: Mc.Env = Mc.Env{bss, lo, hi, m_ld, None{}, p0, p1, nxt, 0n, pages, grows, calls, stdin, stdout, mode}
  +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0, p1}
  +i0 = By.Puts([73, 131, 127, 88, 1], Nil{})
  +i1 = By.Puts([15, 135, 20, 1, 0, 0], Nil{})
  +h0 = XS0.cs.l(i0, i1, bss, lo, hi, m_ld, H.W64(0, 4194774), hc_br)
  +h1 = XS0.cs.r(i0, i1, bss, lo, hi, m_ld, H.W64(0, 4194774), H.W64(0, 4194779), {==}, hc_br)
  +rs0 = XS0.Branch.rs(XW.U64.from_nat(2n))
  +rs1 = Branch.rs_after(XW.U64.from_nat(2n), H.W64(0, 4194779))
  +rs2 = Branch.rs_after(XW.U64.from_nat(2n), H.W64(0, 4195061))
  +q0 = Mc.StateOf(e, rs0, xb, bits)
  +q1 = Mc.StateOf(e, rs1, xb, bits)
  +q2 = Mc.StateOf(e, rs2, xb, bits)
  +hld = load_argc_u64(e, xb, XW.U64.from_nat(2n), hbss, hargc)
  +s0 = XS0.step_vk.next(vk, bss, lo, hi, m_ld, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([131, 127, 88, 1], Nil{}), 10n, 5n,
    XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext8(Sd.Byte.from_u32(88))}}, XW.U64.one()},
    {==}, cs, h0, +t => {==},
    (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xb), H.W64(256, 88)), Some{XW.U64.from_nat(2n)}, hld) :
      {XE.Exec.alu1.of(q0, XE.Regs.set_rip(rs0, H.W64(0, 4194779)), Mc.Env.mem(e, xb), XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext8(Sd.Byte.from_u32(88))}}, XW.U64.one(), _) == XE.Step.next{q1} : XE.Step}; {==}))
  +s1 = XS0.step_vk.next(vk, bss, lo, hi, m_ld, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(15), By.Puts([135, 20, 1, 0, 0], Nil{}), 9n, 6n,
    XS.Instr.jcc_rel{XW.Cond.a{}, H.W64(0, 276)},
    {==}, cs, h1, +t => {==}, {==})
  XSt.steps.trans(1n, 1n, q0, q1, q2, s0, s1)

def branch.to_batch(+bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +p0: Word(64n), +p1: Word(64n), +nxt: Word(64n), +xb: XM.Bytes,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hbss: {U32.is_le(1048576, bss) == True{} : Bool},
  +hargc: {St.Bytes.load64(xb, H.W64(256, 88)) == XW.U64.one() : Word(64n)},
  +cs: St.CodeSame(xb, m_ld),
  +hc_br: Mc.CodeSpan(XS0.Stub.branch(), bss, lo, hi, m_ld, H.W64(0, 4194774))) ->
  XSt.Steps(2n,
    Mc.StateOf(Mc.Env{bss, lo, hi, m_ld, None{}, p0, p1, nxt, 0n, pages, grows, calls, stdin, stdout, mode},
      XS0.Branch.rs(XW.U64.one()), xb, bits),
    Mc.StateOf(Mc.Env{bss, lo, hi, m_ld, None{}, p0, p1, nxt, 0n, pages, grows, calls, stdin, stdout, mode},
      Branch.rs_after(XW.U64.one(), H.W64(0, 4194785)), xb, bits)):
  +e: Mc.Env = Mc.Env{bss, lo, hi, m_ld, None{}, p0, p1, nxt, 0n, pages, grows, calls, stdin, stdout, mode}
  +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0, p1}
  +i0 = By.Puts([73, 131, 127, 88, 1], Nil{})
  +i1 = By.Puts([15, 135, 20, 1, 0, 0], Nil{})
  +h0 = XS0.cs.l(i0, i1, bss, lo, hi, m_ld, H.W64(0, 4194774), hc_br)
  +h1 = XS0.cs.r(i0, i1, bss, lo, hi, m_ld, H.W64(0, 4194774), H.W64(0, 4194779), {==}, hc_br)
  +rs0 = XS0.Branch.rs(XW.U64.one())
  +rs1 = Branch.rs_after(XW.U64.one(), H.W64(0, 4194779))
  +rs2 = Branch.rs_after(XW.U64.one(), H.W64(0, 4194785))
  +q0 = Mc.StateOf(e, rs0, xb, bits)
  +q1 = Mc.StateOf(e, rs1, xb, bits)
  +q2 = Mc.StateOf(e, rs2, xb, bits)
  +hld = load_argc_u64(e, xb, XW.U64.one(), hbss, hargc)
  +s0 = XS0.step_vk.next(vk, bss, lo, hi, m_ld, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([131, 127, 88, 1], Nil{}), 10n, 5n,
    XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext8(Sd.Byte.from_u32(88))}}, XW.U64.one()},
    {==}, cs, h0, +t => {==},
    (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Mc.Env.mem(e, xb), H.W64(256, 88)), Some{XW.U64.one()}, hld) :
      {XE.Exec.alu1.of(q0, XE.Regs.set_rip(rs0, H.W64(0, 4194779)), Mc.Env.mem(e, xb), XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext8(Sd.Byte.from_u32(88))}}, XW.U64.one(), _) == XE.Step.next{q1} : XE.Step}; {==}))
  +s1 = XS0.step_vk.next(vk, bss, lo, hi, m_ld, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(15), By.Puts([135, 20, 1, 0, 0], Nil{}), 9n, 6n,
    XS.Instr.jcc_rel{XW.Cond.a{}, H.W64(0, 276)},
    {==}, cs, h1, +t => {==}, {==})
  XSt.steps.trans(1n, 1n, q0, q1, q2, s0, s1)

# ---------------------------------------------------------------------------
# 2. Frame.fits / Nat.fits / N.fits(32n, _) equivalences
# ---------------------------------------------------------------------------

def nat_fits.eq_fits32(+k: Nat) -> {Nt.Nat.fits(k) == N.fits(32n, k) : Bool}:
  Lm.fits.eq(k)

def frame_fits.eq_nat_fits(+bs: Bs()) -> {XE.Frame.fits(bs) == Nt.Nat.fits(List.length(&2, Word(8n), bs)) : Bool}:
  {==}

def frame_fits.eq_fits32(+bs: Bs()) -> {XE.Frame.fits(bs) == N.fits(32n, List.length(&2, Word(8n), bs)) : Bool}:
  Lm.fits.eq(List.length(&2, Word(8n), bs))

# ---------------------------------------------------------------------------
# 3. Stack & Heap memory bridges (StoreRel, FnWorld, CodeSame preservation)
# ---------------------------------------------------------------------------

def vmas_can.stack_concrete(+batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32,
  +a: Word(64n), +sz: Word(64n), +nr: Bool, +nw: Bool,
  hcov: {XM.Vma.covers(El.Stack.vma(), a, sz, nr, nw, False{}) == True{} : Bool}) ->
  {XM.Vmas.can(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), a, sz, nr, nw, False{}) == True{} : Bool}:
  XMm.vmas.can.of_base(batch, p0, p1, bss, lo, hi, a, sz, nr, nw,
    Xm.vmas.can.tail(XM.Vma{St.Flat.va(), XMm.Shl16(p1), True{}, True{}, False{}},
      [XM.Vma{St.Heap.va(), XMm.Shl16(p0), True{}, True{}, False{}}, El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], a, sz, nr, nw, False{},
      Xm.vmas.can.tail(XM.Vma{St.Heap.va(), XMm.Shl16(p0), True{}, True{}, False{}},
        [El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], a, sz, nr, nw, False{},
        Xm.vmas.can.head(El.Stack.vma(), [El.Data.vma(bss), El.Code.vma(lo, hi)], a, sz, nr, nw, False{}, hcov))))

# Writing 1 byte at address a with Hi(a) != 256 preserves any aligned load64 in Data/BSS (Hi = 256)
def load64.set.hi_ne(+xb: XM.Bytes, +a: Word(64n), +b: Word(8n), +off: U32,
  +ha: St.Aligned8(H.W64(256, off)),
  +hne: {U32.is_eq(St.Hi(a), 256) == False{} : Bool}) ->
  {St.Bytes.load64(XM.Bytes.set(xb, a, b), H.W64(256, off)) == St.Bytes.load64(xb, H.W64(256, off)) : Word(64n)}:
  +c0 = H.W64(256, off)
  +hhi0: {St.Hi(c0) == 256 : U32} = H.hi.of(256, off)
  +hhi1: {St.Hi(Word.add(64n, c0, H.W64(0, 1))) == 256 : U32} = Equal.trans(U32, St.Hi(Word.add(64n, c0, H.W64(0, 1))), St.Hi(c0), 256, Iv.aligned8.add_k.hi(c0, ha, True{}, False{}, False{}), hhi0)
  +hhi2: {St.Hi(Word.add(64n, c0, H.W64(0, 2))) == 256 : U32} = Equal.trans(U32, St.Hi(Word.add(64n, c0, H.W64(0, 2))), St.Hi(c0), 256, Iv.aligned8.add_k.hi(c0, ha, False{}, True{}, False{}), hhi0)
  +hhi3: {St.Hi(Word.add(64n, c0, H.W64(0, 3))) == 256 : U32} = Equal.trans(U32, St.Hi(Word.add(64n, c0, H.W64(0, 3))), St.Hi(c0), 256, Iv.aligned8.add_k.hi(c0, ha, True{}, True{}, False{}), hhi0)
  +hhi4: {St.Hi(Word.add(64n, c0, H.W64(0, 4))) == 256 : U32} = Equal.trans(U32, St.Hi(Word.add(64n, c0, H.W64(0, 4))), St.Hi(c0), 256, Iv.aligned8.add_k.hi(c0, ha, False{}, False{}, True{}), hhi0)
  +hhi5: {St.Hi(Word.add(64n, c0, H.W64(0, 5))) == 256 : U32} = Equal.trans(U32, St.Hi(Word.add(64n, c0, H.W64(0, 5))), St.Hi(c0), 256, Iv.aligned8.add_k.hi(c0, ha, True{}, False{}, True{}), hhi0)
  +hhi6: {St.Hi(Word.add(64n, c0, H.W64(0, 6))) == 256 : U32} = Equal.trans(U32, St.Hi(Word.add(64n, c0, H.W64(0, 6))), St.Hi(c0), 256, Iv.aligned8.add_k.hi(c0, ha, False{}, True{}, True{}), hhi0)
  +hhi7: {St.Hi(Word.add(64n, c0, H.W64(0, 7))) == 256 : U32} = Equal.trans(U32, St.Hi(Word.add(64n, c0, H.W64(0, 7))), St.Hi(c0), 256, Iv.aligned8.add_k.hi(c0, ha, True{}, True{}, True{}), hhi0)
  +e0 = St.bytes.get.set.hi_ne(xb, a, c0, b, (%Equal.sym(U32, St.Hi(c0), 256, hhi0) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne))
  +e1 = St.bytes.get.set.hi_ne(xb, a, Word.add(64n, c0, H.W64(0, 1)), b, (%Equal.sym(U32, St.Hi(Word.add(64n, c0, H.W64(0, 1))), 256, hhi1) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne))
  +e2 = St.bytes.get.set.hi_ne(xb, a, Word.add(64n, c0, H.W64(0, 2)), b, (%Equal.sym(U32, St.Hi(Word.add(64n, c0, H.W64(0, 2))), 256, hhi2) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne))
  +e3 = St.bytes.get.set.hi_ne(xb, a, Word.add(64n, c0, H.W64(0, 3)), b, (%Equal.sym(U32, St.Hi(Word.add(64n, c0, H.W64(0, 3))), 256, hhi3) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne))
  +e4 = St.bytes.get.set.hi_ne(xb, a, Word.add(64n, c0, H.W64(0, 4)), b, (%Equal.sym(U32, St.Hi(Word.add(64n, c0, H.W64(0, 4))), 256, hhi4) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne))
  +e5 = St.bytes.get.set.hi_ne(xb, a, Word.add(64n, c0, H.W64(0, 5)), b, (%Equal.sym(U32, St.Hi(Word.add(64n, c0, H.W64(0, 5))), 256, hhi5) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne))
  +e6 = St.bytes.get.set.hi_ne(xb, a, Word.add(64n, c0, H.W64(0, 6)), b, (%Equal.sym(U32, St.Hi(Word.add(64n, c0, H.W64(0, 6))), 256, hhi6) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne))
  +e7 = St.bytes.get.set.hi_ne(xb, a, Word.add(64n, c0, H.W64(0, 7)), b, (%Equal.sym(U32, St.Hi(Word.add(64n, c0, H.W64(0, 7))), 256, hhi7) : {U32.is_eq(St.Hi(a), _) == False{} : Bool}; hne))
  %Equal.sym(Word(8n), XM.Bytes.get(XM.Bytes.set(xb, a, b), c0), XM.Bytes.get(xb, c0), e0) :
    {XW.U64.of_bytes8(_, XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 1))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 2))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 3))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 4))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 5))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 6))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 7)))) == St.Bytes.load64(xb, c0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 1))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 1))), e1) :
    {XW.U64.of_bytes8(XM.Bytes.get(xb, c0), _, XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 2))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 3))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 4))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 5))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 6))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 7)))) == St.Bytes.load64(xb, c0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 2))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 2))), e2) :
    {XW.U64.of_bytes8(XM.Bytes.get(xb, c0), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 1))), _, XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 3))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 4))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 5))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 6))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 7)))) == St.Bytes.load64(xb, c0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 3))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 3))), e3) :
    {XW.U64.of_bytes8(XM.Bytes.get(xb, c0), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 1))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 2))), _, XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 4))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 5))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 6))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 7)))) == St.Bytes.load64(xb, c0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 4))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 4))), e4) :
    {XW.U64.of_bytes8(XM.Bytes.get(xb, c0), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 1))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 2))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 3))), _, XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 5))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 6))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 7)))) == St.Bytes.load64(xb, c0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 5))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 5))), e5) :
    {XW.U64.of_bytes8(XM.Bytes.get(xb, c0), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 1))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 2))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 3))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 4))), _, XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 6))), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 7)))) == St.Bytes.load64(xb, c0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 6))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 6))), e6) :
    {XW.U64.of_bytes8(XM.Bytes.get(xb, c0), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 1))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 2))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 3))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 4))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 5))), _, XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 7)))) == St.Bytes.load64(xb, c0) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(XM.Bytes.set(xb, a, b), Word.add(64n, c0, H.W64(0, 7))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 7))), e7) :
    {XW.U64.of_bytes8(XM.Bytes.get(xb, c0), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 1))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 2))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 3))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 4))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 5))), XM.Bytes.get(xb, Word.add(64n, c0, H.W64(0, 6))), _) == St.Bytes.load64(xb, c0) : Word(64n)}
  {==}

def fntab.aligned0(idx: U32) -> St.Aligned8(H.W64(256, U32.add(1048576, U32.shln(idx, 4n)))):
  match idx:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}: ({==}, ({==}, {==}))

def fntab.aligned8(idx: U32) -> St.Aligned8(H.W64(256, U32.add(1048576, U32.add(U32.shln(idx, 4n), 8)))):
  match idx:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}: ({==}, ({==}, {==}))

def slots_at.set_hi_ne(ss: List<&2, Sl.Slot>, +e: Mc.Env, +xb: XM.Bytes, +a: Word(64n), +b: Word(8n),
  +n: Nu.Nums, +va: Word(64n), +idx: U32,
  +hne: {U32.is_eq(St.Hi(a), 256) == False{} : Bool},
  hsat: Wd.SlotsAt(e, xb, ss, n, va, idx)) ->
  Wd.SlotsAt(e, XM.Bytes.set(xb, a, b), ss, n, va, idx):
  match ss hsat:
    case Nil{} _: Unit{}
    case Con{+s, +rest} h0:
      ((hfe_code, hfe_ty), (hcs, hrest)) = h0
      +off0 = U32.add(1048576, U32.shln(idx, 4n))
      +off8 = U32.add(1048576, U32.add(U32.shln(idx, 4n), 8))
      +ha0: St.Aligned8(H.W64(256, off0)) = fntab.aligned0(idx)
      +ha8: St.Aligned8(H.W64(256, off8)) = fntab.aligned8(idx)
      ((Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xb, a, b), H.W64(256, off0)), St.Bytes.load64(xb, H.W64(256, off0)), Word.add(64n, va, XW.U64.from_nat(16n)),
          load64.set.hi_ne(xb, a, b, off0, ha0, hne), hfe_code),
        Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xb, a, b), H.W64(256, off8)), St.Bytes.load64(xb, H.W64(256, off8)), H.W64(0, Lb.Slot.t_out(s)),
          load64.set.hi_ne(xb, a, b, off8, ha8, hne), hfe_ty)),
       (hcs, slots_at.set_hi_ne(rest, e, xb, a, b, n, Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), Lb.Slot.piece(s, n, Nil{})))), U32.inc(idx), hne, hrest)))

def fn_world.set_hi_ne(+e: Mc.Env, +xb: XM.Bytes, +a: Word(64n), +b: Word(8n),
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +hne: {U32.is_eq(St.Hi(a), 256) == False{} : Bool},
  fw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns)) ->
  Wd.FnWorld(e, XM.Bytes.set(xb, a, b), ss, n, w, a_idx, r_idx, ns):
  (hnf, (hw, (hb1, (hb2, (hcode, (hp0, (hp1, (hg0, (hg1, (hsat, (hsinv, hfine))))))))))) = fw
  +al: K.P2({False{} == False{} : Bool}, K.P2({False{} == False{} : Bool}, {False{} == False{} : Bool})) = ({==}, ({==}, {==}))
  (hnf, (hw, (hb1, (hb2, (hcode,
    (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xb, a, b), H.W64(256, 96)), St.Bytes.load64(xb, H.W64(256, 96)), St.Grow.va(), load64.set.hi_ne(xb, a, b, 96, al, hne), hp0),
    (Equal.trans(Word(64n), St.Bytes.load64(XM.Bytes.set(xb, a, b), H.W64(256, 104)), St.Bytes.load64(xb, H.W64(256, 104)), St.FlatGrow.va(), load64.set.hi_ne(xb, a, b, 104, al, hne), hp1),
    (hg0, (hg1, (slots_at.set_hi_ne(ss, e, xb, a, b, n, St.Slots.va(), 0, hne, hsat), (hsinv, hfine)))))))))))

def store_rel.set_other(+e: Mc.Env, +xb: XM.Bytes, +a: Word(64n), +b: Word(8n),
  +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +hge256: {U32.is_le(256, St.Hi(a)) == True{} : Bool},
  +hne256: {U32.is_eq(St.Hi(a), 256) == False{} : Bool},
  +hne512: {U32.is_eq(St.Hi(a), 512) == False{} : Bool},
  +hne514: {U32.is_eq(St.Hi(a), 514) == False{} : Bool},
  sr: Wd.StoreRel(e, xb, s, nf, argc, tab)) ->
  Wd.StoreRel(e, XM.Bytes.set(xb, a, b), s, nf, argc, tab):
  (+p0, (+p1, (+wb0, (+wb1, (em, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l, (mb0, (mb1, (et, (eg, (hgl, (hg, cs))))))))))))))))) = sr
  (p0, (p1, (wb0, (wb1,
    (em, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l,
    (St.mem_bytes.set_other(xb, 512, wb0, a, b, mb0, hne512),
    (St.mem_bytes.set_other(xb, 514, wb1, a, b, mb1, hne514),
    (et, (eg, (hgl,
    (In.glob_rel.set.hi_ne(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc, a, b, hg, hne256),
     St.code_same.set(xb, Mc.Env.m0(e), a, b, cs, hge256))))))))))))))))))

def Env.with_io(e: Mc.Env, stdin: Bs(), stdout: Bs(), mode: XE.Mode) -> Mc.Env:
  match e:
    case Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, grows, calls, _, _, _}:
      Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, grows, calls, stdin, stdout, mode}

def store_rel.with_io(e: Mc.Env, +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  sr: Wd.StoreRel(e, xb, s, nf, argc, tab)) ->
  Wd.StoreRel(Env.with_io(e, stdin, stdout, mode), xb, s, nf, argc, tab):
  match e sr:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} sr0: sr0

def slots_at.with_io(ss: List<&2, Sl.Slot>, +e: Mc.Env, +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +xb: XM.Bytes, +n: Nu.Nums, +va: Word(64n), +idx: U32,
  hsat: Wd.SlotsAt(e, xb, ss, n, va, idx)) ->
  Wd.SlotsAt(Env.with_io(e, stdin, stdout, mode), xb, ss, n, va, idx):
  match ss hsat:
    case Nil{} _: Unit{}
    case Con{+s, +rest} h0:
      match e h0:
        case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} h1:
          (hfe, (hcs, hrest)) = h1
          (hfe, (hcs, slots_at.with_io(rest, e, stdin, stdout, mode, xb, n,
            Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), Lb.Slot.piece(s, n, Nil{})))), U32.inc(idx), hrest)))

def fn_world.with_io(e: Mc.Env, +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +xb: XM.Bytes, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(),
  fw: Wd.FnWorld(e, xb, ss, n, w, a, r, ns)) ->
  Wd.FnWorld(Env.with_io(e, stdin, stdout, mode), xb, ss, n, w, a, r, ns):
  match e fw:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +grows, +calls, +si, +so, +md} fw0:
      (hnf, (hw, (hb1, (hb2, (hcode, (hp0, (hp1, (hg0, (hg1, (hsat, (hsinv, hfine))))))))))) = fw0
      +e0: Mc.Env = Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, depth, pages, grows, calls, si, so, md}
      (hnf, (hw, (hb1, (hb2, (hcode, (hp0, (hp1, (hg0, (hg1, (slots_at.with_io(ss, e0, stdin, stdout, mode, xb, n, St.Slots.va(), 0, hsat), (hsinv, hfine)))))))))))

# Heap VMA coverage from StoreRel + FnWorld + Wasm fits
def pages_ok.of_bounds(p: U32, +hge1: {U32.is_ge(p, 1) == True{} : Bool}, hle64k: {U32.is_le(p, 65536) == True{} : Bool}) ->
  XMm.PagesOk(H.W64(0, p)):
  match p hle64k:
    case U32{+w} hle0:
      +ec: {Word.cmp(64n, Sd.Word.cat(32n, 32n, w, Word.zero(32n)), Sd.Word.cat(32n, 32n, H.bits(65536), Word.zero(32n))) == Word.cmp(32n, w, H.bits(65536)) : Cmp} =
        W.cmp.cat(32n, 32n, w, H.bits(65536), Word.zero(32n), Word.zero(32n))
      %Equal.sym(Cmp, Word.cmp(64n, Sd.Word.cat(32n, 32n, w, Word.zero(32n)), Sd.Word.cat(32n, 32n, H.bits(65536), Word.zero(32n))), Word.cmp(32n, w, H.bits(65536)), ec) :
        {Cmp.is_le(_) == True{} : Bool}
      hle0

def u32_to_n64(u: U32) -> {N.from(64n, U32.to_nat(u)) == H.W64(0, u) : Word(64n)}:
  match u:
    case U32{+w}:
      Equal.trans(Word(64n), N.from(64n, N.to(32n, w)), Sd.Word.pad(32n, 32n, w), H.W64(0, U32{w}),
        Equal.trans(Word(64n), N.from(64n, N.to(32n, w)), Sd.Word.pad(32n, 32n, N.from(32n, N.to(32n, w))), Sd.Word.pad(32n, 32n, w),
          Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, N.from(32n, N.to(32n, w))), N.from(64n, N.to(32n, w)), N.pad(N.to(32n, w), 32n, 32n, A.fits.to(32n, w))),
          Equal.cong(Word(32n), Word(64n), z => Sd.Word.pad(32n, 32n, z), N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w))),
        W.pad.cat(32n, 32n, w))

def mem_fits.of_le(+p0: U32, +a: U32, +k: U32,
  hle: {Nat.is_le(Nat.add(U32.to_nat(a), U32.to_nat(k)), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool}) ->
  {WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, k)) == True{} : Bool}:
  +hp = N.fits.more(32n, 32n, U32.to_nat(p0), A.fits.u32(p0))
  +ha = N.fits.more(32n, 32n, U32.to_nat(a), A.fits.u32(a))
  +hk = N.fits.more(32n, 32n, U32.to_nat(k), A.fits.u32(k))
  +hin = A.inside(U32.to_nat(p0), U32.to_nat(a), 0n, U32.to_nat(k), hp, ha, {==}, hk,
    (%Equal.sym(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), K.add.zero(U32.to_nat(a))) : {Nat.is_le(Nat.add(_, U32.to_nat(k)), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool}; hle))
  %u32_to_n64(p0) : {WmM.Wasm.Mem.fits(_, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, k)) == True{} : Bool}
  %u32_to_n64(a) : {WmM.Wasm.Mem.fits(N.from(64n, U32.to_nat(p0)), Word.add(80n, WmM.Wasm.Mem.wide(_), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, k)) == True{} : Bool}
  %u32_to_n64(k) : {WmM.Wasm.Mem.fits(N.from(64n, U32.to_nat(p0)), Word.add(80n, WmM.Wasm.Mem.wide(N.from(64n, U32.to_nat(a))), WmM.Wasm.Mem.wide(H.W64(0, 0))), _) == True{} : Bool}
  hin

def heap_vma.can(+batch: Maybe<&2, Word(64n)>, +p0: U32, +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32,
  +a: U32, +k: U32, +nr: Bool, +nw: Bool,
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(hi, lo))), St.Data.va()) == True{} : Bool}) ->
  {XM.Vmas.can(XMm.Vmas.of(batch, H.W64(0, p0), p1, bss, lo, hi), H.W64(512, a), H.W64(0, k), nr, nw, False{}) ==
   WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, k)) : Bool}:
  +e_a0: {Word.add(64n, H.W64(0, a), H.W64(0, 0)) == H.W64(0, a) : Word(64n)} = X.adc.zero(64n, H.W64(0, a))
  +e_ha: {Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, a), H.W64(0, 0))) == H.W64(512, a) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, a), H.W64(0, 0))),
      Word.add(64n, St.Heap.va(), H.W64(0, a)), H.W64(512, a),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, St.Heap.va(), z), Word.add(64n, H.W64(0, a), H.W64(0, 0)), H.W64(0, a), e_a0),
      Equal.trans(Word(64n), Word.add(64n, St.Heap.va(), H.W64(0, a)),
        H.W64(U32.add(512, St.Hi(H.W64(0, a))), St.Lo(H.W64(0, a))), H.W64(512, a),
        XMm.add.base_zero(512, H.W64(0, a)),
        (%Equal.sym(U32, St.Hi(H.W64(0, a)), 0, H.hi.of(0, a)) : {H.W64(U32.add(512, _), St.Lo(H.W64(0, a))) == H.W64(512, a) : Word(64n)};
         %Equal.sym(U32, St.Lo(H.W64(0, a)), a, H.lo.of(0, a)) : {H.W64(512, _) == H.W64(512, a) : Word(64n)}; {==})))
  +hcan = XMm.vmas.can.heap(batch, H.W64(0, p0), p1, bss, lo, hi, a, 0, k, nr, nw, pages_ok.of_bounds(p0, h0g, h0l), hcode)
  %e_ha :
    {XM.Vmas.can(XMm.Vmas.of(batch, H.W64(0, p0), p1, bss, lo, hi), _, H.W64(0, k), nr, nw, False{}) ==
     WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, k)) : Bool}
  hcan

# Writing a byte list bs at H.W64(512, lo)
def h_w64_add1_no_carry(+hb: U32, +lo: U32, hnc: {H.carry(lo, 1) == False{} : Bool}) ->
  {Word.add(64n, H.W64(hb, lo), XW.U64.one()) == H.W64(hb, U32.inc(lo)) : Word(64n)}:
  +ehb: {H.plus(hb, 0, False{}) == hb : U32} =
    Equal.trans(U32, H.plus(hb, 0, False{}), U32.add(hb, 0), hb, H.plus.f(hb, 0), H.u32.add.zero(hb))
  Equal.trans(Word(64n), Word.add(64n, H.W64(hb, lo), H.W64(0, 1)), H.W64(H.plus(hb, 0, H.carry(lo, 1)), U32.add(lo, 1)), H.W64(hb, U32.inc(lo)),
    H.add(hb, lo, 0, 1),
    (%Equal.sym(Bool, H.carry(lo, 1), False{}, hnc) : {H.W64(H.plus(hb, 0, _), U32.add(lo, 1)) == H.W64(hb, U32.inc(lo)) : Word(64n)};
     %Equal.sym(U32, H.plus(hb, 0, False{}), hb, ehb) : {H.W64(_, U32.add(lo, 1)) == H.W64(hb, U32.inc(lo)) : Word(64n)};
     Equal.cong(U32, Word(64n), z => H.W64(hb, z), U32.add(lo, 1), U32.inc(lo), Sm.u32.add1_eq_inc(lo))))

def word_out_zero_f(n: Nat, x: Word(n)) -> {W.out(n, x, Word.zero(n), False{}, False{}) == False{} : Bool}:
  match n x:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}: word_out_zero_f(p, t)
    case 1n+p WCon{True{}, t}: word_out_zero_f(p, t)

def word_out_zero_t(n: Nat, x: Word(n)) -> {W.out(n, x, Word.zero(n), False{}, True{}) == N.full(n, x) : Bool}:
  match n x:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}: word_out_zero_f(p, t)
    case 1n+p WCon{True{}, t}: word_out_zero_t(p, t)

def word_out_one(n: Nat, x: Word(1n+n)) -> {W.out(1n+n, x, WCon{True{}, Word.zero(n)}, False{}, False{}) == N.full(1n+n, x) : Bool}:
  match x:
    case WCon{False{}, t}: word_out_zero_f(n, t)
    case WCon{True{}, t}: word_out_zero_t(n, t)

def carry1_false.of_lt(lo: U32, +k: Nat, hlt: {N.fits(32n, 1n+Nat.add(U32.to_nat(lo), k)) == True{} : Bool}) ->
  {H.carry(lo, 1) == False{} : Bool}:
  match lo hlt:
    case U32{+w} hlt0:
      +h1: {N.fits(32n, 1n+N.to(32n, w)) == True{} : Bool} =
        N.fits.le(32n, 1n+N.to(32n, w), 1n+Nat.add(N.to(32n, w), k), K.le.add(N.to(32n, w), k), hlt0)
      +hnf: {N.full(32n, N.from(32n, N.to(32n, w))) == False{} : Bool} =
        K.p2.fst({N.full(32n, N.from(32n, N.to(32n, w))) == False{} : Bool}, {N.to(32n, N.from(32n, N.to(32n, w))) == N.to(32n, w) : Nat}, N.fits.prev(32n, N.to(32n, w), h1))
      Equal.trans(Bool, W.out(32n, w, H.bits(1), False{}, False{}), N.full(32n, w), False{},
        word_out_one(31n, w),
        (%Q.inc.to(32n, w) : {N.full(32n, _) == False{} : Bool}; hnf))

def set_go_cat_eq_set(d: Nat, +k: Nat, w: Word(d), +tail: Word(k), m: WmM.Wasm.Bytes, +b: Word(8n)) ->
  {WmM.Wasm.Bytes.set.go(d, k, Sd.Word.cat(d, k, w, tail), m, b) == Ex.Wasm.Bytes.set(d, w, m, b) : WmM.Wasm.Bytes}:
  match d w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}:
      match m:
        case WmM.Wasm.Bytes.zero{}:
          Equal.cong(WmM.Wasm.Bytes, WmM.Wasm.Bytes, z => WmM.Wasm.Bytes.node{z, WmM.Wasm.Bytes.zero{}},
            WmM.Wasm.Bytes.set.go(p, k, Sd.Word.cat(p, k, t, tail), WmM.Wasm.Bytes.zero{}, b),
            Ex.Wasm.Bytes.set(p, t, WmM.Wasm.Bytes.zero{}, b), set_go_cat_eq_set(p, k, t, tail, WmM.Wasm.Bytes.zero{}, b))
        case WmM.Wasm.Bytes.node{l, +r}:
          Equal.cong(WmM.Wasm.Bytes, WmM.Wasm.Bytes, z => WmM.Wasm.Bytes.node{z, r},
            WmM.Wasm.Bytes.set.go(p, k, Sd.Word.cat(p, k, t, tail), l, b),
            Ex.Wasm.Bytes.set(p, t, l, b), set_go_cat_eq_set(p, k, t, tail, l, b))
        case WmM.Wasm.Bytes.byte{_}:
          Equal.cong(WmM.Wasm.Bytes, WmM.Wasm.Bytes, z => WmM.Wasm.Bytes.node{z, WmM.Wasm.Bytes.zero{}},
            WmM.Wasm.Bytes.set.go(p, k, Sd.Word.cat(p, k, t, tail), WmM.Wasm.Bytes.zero{}, b),
            Ex.Wasm.Bytes.set(p, t, WmM.Wasm.Bytes.zero{}, b), set_go_cat_eq_set(p, k, t, tail, WmM.Wasm.Bytes.zero{}, b))
    case 1n++p WCon{True{}, +t}:
      match m:
        case WmM.Wasm.Bytes.zero{}:
          Equal.cong(WmM.Wasm.Bytes, WmM.Wasm.Bytes, z => WmM.Wasm.Bytes.node{WmM.Wasm.Bytes.zero{}, z},
            WmM.Wasm.Bytes.set.go(p, k, Sd.Word.cat(p, k, t, tail), WmM.Wasm.Bytes.zero{}, b),
            Ex.Wasm.Bytes.set(p, t, WmM.Wasm.Bytes.zero{}, b), set_go_cat_eq_set(p, k, t, tail, WmM.Wasm.Bytes.zero{}, b))
        case WmM.Wasm.Bytes.node{+l, r}:
          Equal.cong(WmM.Wasm.Bytes, WmM.Wasm.Bytes, z => WmM.Wasm.Bytes.node{l, z},
            WmM.Wasm.Bytes.set.go(p, k, Sd.Word.cat(p, k, t, tail), r, b),
            Ex.Wasm.Bytes.set(p, t, r, b), set_go_cat_eq_set(p, k, t, tail, r, b))
        case WmM.Wasm.Bytes.byte{_}:
          Equal.cong(WmM.Wasm.Bytes, WmM.Wasm.Bytes, z => WmM.Wasm.Bytes.node{WmM.Wasm.Bytes.zero{}, z},
            WmM.Wasm.Bytes.set.go(p, k, Sd.Word.cat(p, k, t, tail), WmM.Wasm.Bytes.zero{}, b),
            Ex.Wasm.Bytes.set(p, t, WmM.Wasm.Bytes.zero{}, b), set_go_cat_eq_set(p, k, t, tail, WmM.Wasm.Bytes.zero{}, b))

def wasm_write1_eq_set(lo: U32, +wb: WmM.Wasm.Bytes, b: Word(8n)) ->
  {WmM.Wasm.Bytes.write(1n, False{}, H.W64(0, lo), wb, b) == Ex.Wasm.write8(wb, lo, b) : WmM.Wasm.Bytes}:
  match lo b:
    case U32{+w} WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      set_go_cat_eq_set(32n, 32n, w, Word.zero(32n), wb, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}})

def store_with_mem.twice(s: Ex.Wasm.Store, +m1: WmM.Wasm.Mem, +m2: WmM.Wasm.Mem) ->
  {Ex.Wasm.Store.with_mem(Ex.Wasm.Store.with_mem(s, 0, m1), 0, m2) == Ex.Wasm.Store.with_mem(s, 0, m2) : Ex.Wasm.Store}:
  match s:
    case Ex.Wasm.Store{_, ms, _, _, _, _, _, _}:
      match ms:
        case Nil{}: {==}
        case Con{_, _}: {==}

# Writing non-empty list Con{b, rest} to Heap at H.W64(512, lo) when N.fits(32n, U32.to_nat(lo) + len(rest)) == True
def write_list.heap_ne(rest: Bs(), +b: Word(8n), +e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes, +lo: U32,
  +em: {Ex.Wasm.Store.mems(s) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)}, +ep1: {Ct.Env.p1(e) == H.W64(0, p1) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +h1g: {U32.is_ge(p1, 1) == True{} : Bool}, +h1l: {U32.is_le(p1, 65536) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0), +mb1: St.MemBytes(xb, 514, wb1),
  +et: {Ex.Wasm.Store.tables(s) == [tab] : List<&2, Ex.Wasm.Tab>},
  +eg: {Ex.Wasm.Store.grows(s) == Ct.Env.grows(e) : List<&2, Bool>},
  +hgl: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s))) == True{} : Bool},
  +hg: Iv.GlobRel(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  fw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns),
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(lo), List.length(&2, Word(8n), rest))) == True{} : Bool}) ->
  K.P2(
    Wd.StoreRel(e, XM.Bytes.write_list(Con{b, rest}, xb, H.W64(512, lo)),
      Ex.Wasm.Store.with_mem(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, Ex.Wasm.write.bytes(Con{b, rest}, lo, wb0)}), nf, argc, tab),
    Wd.FnWorld(e, XM.Bytes.write_list(Con{b, rest}, xb, H.W64(512, lo)), ss, n, w, a_idx, r_idx, ns)):
  match rest hfit:
    case Nil{} _:
      +xb1 = XM.Bytes.set(xb, H.W64(512, lo), b)
      +wb0_1 = Ex.Wasm.write8(wb0, lo, b)
      +ew1: {WmM.Wasm.Bytes.write(1n, False{}, H.W64(0, lo), wb0, b) == wb0_1 : WmM.Wasm.Bytes} = wasm_write1_eq_set(lo, wb0, b)
      +ehi: {St.Hi(H.W64(512, lo)) == 512 : U32} = H.hi.of(512, lo)
      +hne256: {U32.is_eq(St.Hi(H.W64(512, lo)), 256) == False{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, ehi) : {U32.is_eq(_, 256) == False{} : Bool}; {==})
      +hne514: {U32.is_eq(St.Hi(H.W64(512, lo)), 514) == False{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, ehi) : {U32.is_eq(_, 514) == False{} : Bool}; {==})
      +hge256: {U32.is_le(256, St.Hi(H.W64(512, lo))) == True{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, ehi) : {U32.is_le(256, _) == True{} : Bool}; {==})
      +mb0_1: St.MemBytes(xb1, 512, wb0_1) = (%ew1 : St.MemBytes(xb1, 512, _); Iv.mem_bytes.store8(xb, 512, wb0, lo, b, mb0))
      +mb1_1 = St.mem_bytes.set_other(xb, 514, wb1, H.W64(512, lo), b, mb1, hne514)
      +hg1 = In.glob_rel.set.hi_ne(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc, H.W64(512, lo), b, hg, hne256)
      +cs1 = St.code_same.set(xb, Mc.Env.m0(e), H.W64(512, lo), b, cs, hge256)
      +fw1 = fn_world.set_hi_ne(e, xb, H.W64(512, lo), b, ss, n, w, a_idx, r_idx, ns, hne256, fw)
      +s1 = Ex.Wasm.Store.with_mem(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1})
      +em1: {Ex.Wasm.Store.mems(s1) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>} =
        Equal.trans(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s1), Ex.Wasm.put(WmM.Wasm.Mem, Ex.Wasm.Store.mems(s), 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}),
          [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}],
          Wd.store_with_mem.mems(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}),
          (%Equal.sym(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s), [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}], em) :
            {Ex.Wasm.put(WmM.Wasm.Mem, _, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>}; {==}))
      ((p0, (p1, (wb0_1, (wb1,
        (em1, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l, (mb0_1, (mb1_1,
        (Equal.trans(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(s1), Ex.Wasm.Store.tables(s), [tab], Wd.store_with_mem.tables(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}), et),
        (Equal.trans(List<&2, Bool>, Ex.Wasm.Store.grows(s1), Ex.Wasm.Store.grows(s), Ct.Env.grows(e), Wd.store_with_mem.grows(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}), eg),
        ((%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s1), Ex.Wasm.Store.globals(s), Wd.store_with_mem.globals(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1})) : {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, _)) == True{} : Bool}; hgl),
        ((%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s1), Ex.Wasm.Store.globals(s), Wd.store_with_mem.globals(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1})) : Iv.GlobRel(xb1, _, H.W64(0, p0), H.W64(0, p1), nf, argc); hg1),
         cs1))))))))))))))))), fw1)
    case Con{+b2, +rest2} hf1:
      +xb1 = XM.Bytes.set(xb, H.W64(512, lo), b)
      +wb0_1 = Ex.Wasm.write8(wb0, lo, b)
      +ew1: {WmM.Wasm.Bytes.write(1n, False{}, H.W64(0, lo), wb0, b) == wb0_1 : WmM.Wasm.Bytes} = wasm_write1_eq_set(lo, wb0, b)
      +ehi: {St.Hi(H.W64(512, lo)) == 512 : U32} = H.hi.of(512, lo)
      +hne256: {U32.is_eq(St.Hi(H.W64(512, lo)), 256) == False{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, ehi) : {U32.is_eq(_, 256) == False{} : Bool}; {==})
      +hne514: {U32.is_eq(St.Hi(H.W64(512, lo)), 514) == False{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, ehi) : {U32.is_eq(_, 514) == False{} : Bool}; {==})
      +hge256: {U32.is_le(256, St.Hi(H.W64(512, lo))) == True{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, ehi) : {U32.is_le(256, _) == True{} : Bool}; {==})
      +mb0_1: St.MemBytes(xb1, 512, wb0_1) = (%ew1 : St.MemBytes(xb1, 512, _); Iv.mem_bytes.store8(xb, 512, wb0, lo, b, mb0))
      +mb1_1 = St.mem_bytes.set_other(xb, 514, wb1, H.W64(512, lo), b, mb1, hne514)
      +hg1 = In.glob_rel.set.hi_ne(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc, H.W64(512, lo), b, hg, hne256)
      +cs1 = St.code_same.set(xb, Mc.Env.m0(e), H.W64(512, lo), b, cs, hge256)
      +fw1 = fn_world.set_hi_ne(e, xb, H.W64(512, lo), b, ss, n, w, a_idx, r_idx, ns, hne256, fw)
      +s1 = Ex.Wasm.Store.with_mem(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1})
      +em1: {Ex.Wasm.Store.mems(s1) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>} =
        Equal.trans(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s1), Ex.Wasm.put(WmM.Wasm.Mem, Ex.Wasm.Store.mems(s), 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}),
          [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}],
          Wd.store_with_mem.mems(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}),
          (%Equal.sym(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s), [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}], em) :
            {Ex.Wasm.put(WmM.Wasm.Mem, _, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>}; {==}))
      +lr = List.length(&2, Word(8n), rest2)
      +hf_s: {N.fits(32n, 1n+Nat.add(U32.to_nat(lo), lr)) == True{} : Bool} =
        (%K.add.succ(U32.to_nat(lo), lr) : {N.fits(32n, _) == True{} : Bool}; hf1)
      +hnc1: {H.carry(lo, 1) == False{} : Bool} = carry1_false.of_lt(lo, lr, hf_s)
      +e_addr1: {Word.add(64n, H.W64(512, lo), XW.U64.one()) == H.W64(512, U32.inc(lo)) : Word(64n)} = h_w64_add1_no_carry(512, lo, hnc1)
      +e_inc_nat: {U32.to_nat(U32.inc(lo)) == 1n+U32.to_nat(lo) : Nat} =
        Wd.u32.inc.to_nat_of_fits(lo, N.fits.le(32n, 1n+U32.to_nat(lo), 1n+Nat.add(U32.to_nat(lo), lr), K.le.add(U32.to_nat(lo), lr), hf_s))
      +hf_next: {N.fits(32n, Nat.add(U32.to_nat(U32.inc(lo)), lr)) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(lo)), 1n+U32.to_nat(lo), e_inc_nat) : {N.fits(32n, Nat.add(_, lr)) == True{} : Bool}; hf_s)
      +e_s1_m = store_with_mem.twice(s, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, Ex.Wasm.write.bytes(Con{b2, rest2}, U32.inc(lo), wb0_1)})
      +rec = write_list.heap_ne(rest2, b2, e, xb1, s1, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, p0, p1, wb0_1, wb1, U32.inc(lo),
        em1, ep0, ep1, h0g, h0l, h1g, h1l, mb0_1, mb1_1,
        Equal.trans(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(s1), Ex.Wasm.Store.tables(s), [tab], Wd.store_with_mem.tables(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}), et),
        Equal.trans(List<&2, Bool>, Ex.Wasm.Store.grows(s1), Ex.Wasm.Store.grows(s), Ct.Env.grows(e), Wd.store_with_mem.grows(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1}), eg),
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s1), Ex.Wasm.Store.globals(s), Wd.store_with_mem.globals(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1})) : {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, _)) == True{} : Bool}; hgl),
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s1), Ex.Wasm.Store.globals(s), Wd.store_with_mem.globals(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_1})) : Iv.GlobRel(xb1, _, H.W64(0, p0), H.W64(0, p1), nf, argc); hg1),
        cs1, fw1, hf_next)
      %Equal.sym(Word(64n), Word.add(64n, H.W64(512, lo), XW.U64.one()), H.W64(512, U32.inc(lo)), e_addr1) :
        K.P2(Wd.StoreRel(e, XM.Bytes.write_list(Con{b2, rest2}, xb1, _), Ex.Wasm.Store.with_mem(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, Ex.Wasm.write.bytes(Con{b2, rest2}, U32.inc(lo), wb0_1)}), nf, argc, tab),
             Wd.FnWorld(e, XM.Bytes.write_list(Con{b2, rest2}, xb1, _), ss, n, w, a_idx, r_idx, ns))
      %e_s1_m :
        K.P2(Wd.StoreRel(e, XM.Bytes.write_list(Con{b2, rest2}, xb1, H.W64(512, U32.inc(lo))), _, nf, argc, tab),
             Wd.FnWorld(e, XM.Bytes.write_list(Con{b2, rest2}, xb1, H.W64(512, U32.inc(lo))), ss, n, w, a_idx, r_idx, ns))
      rec

def tree_get.zero(d: Nat, w: Word(d)) -> {Word.zero(8n) == M.Tree.get(d, w, WmM.Wasm.Bytes.zero{}) : Word(8n)}:
  match d w:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}: tree_get.zero(p, t)
    case 1n+p WCon{True{}, t}: tree_get.zero(p, t)

def get_go_cat_eq_tree(d: Nat, +k: Nat, w: Word(d), +tail: Word(k), m: WmM.Wasm.Bytes) ->
  {WmM.Wasm.Bytes.get.go(d, k, Sd.Word.cat(d, k, w, tail), m) == M.Tree.get(d, w, m) : Word(8n)}:
  match d w:
    case 0n WNil{}:
      match m:
        case WmM.Wasm.Bytes.zero{}: {==}
        case WmM.Wasm.Bytes.node{_, _}: {==}
        case WmM.Wasm.Bytes.byte{_}: {==}
    case 1n++p WCon{False{}, +t}:
      match m:
        case WmM.Wasm.Bytes.zero{}: tree_get.zero(p, t)
        case WmM.Wasm.Bytes.node{l, _}: get_go_cat_eq_tree(p, k, t, tail, l)
        case WmM.Wasm.Bytes.byte{_}: tree_get.zero(p, t)
    case 1n++p WCon{True{}, +t}:
      match m:
        case WmM.Wasm.Bytes.zero{}: tree_get.zero(p, t)
        case WmM.Wasm.Bytes.node{_, r}: get_go_cat_eq_tree(p, k, t, tail, r)
        case WmM.Wasm.Bytes.byte{_}: tree_get.zero(p, t)

def read1_heap_peek(lo: U32, +xb: XM.Bytes, +wb0: WmM.Wasm.Bytes, +mb0: St.MemBytes(xb, 512, wb0)) ->
  {Ex.Wasm.read8(wb0, lo) == Ex.Wasm.Peek{XM.Bytes.get(xb, H.W64(512, lo)), wb0} : Ex.Wasm.Peek<Word(8n)>}:
  match lo:
    case U32{+w}:
      +eb: {XM.Bytes.get(xb, H.W64(512, U32{w})) == M.Tree.get(32n, w, wb0) : Word(8n)} =
        Equal.trans(Word(8n), XM.Bytes.get(xb, H.W64(512, U32{w})), WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{w}), wb0), M.Tree.get(32n, w, wb0),
          Iv.mem_bytes.get_u32(xb, 512, wb0, U32{w}, mb0), get_go_cat_eq_tree(32n, 32n, w, Word.zero(32n), wb0))
      Equal.trans(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.Bytes.peek(32n, w, wb0), Hs.Seen(M.Tree.get(32n, w, wb0), wb0), Ex.Wasm.Peek{XM.Bytes.get(xb, H.W64(512, U32{w})), wb0},
        Hs.peek.tree(32n, w, wb0),
        Equal.cong(Word(8n), Ex.Wasm.Peek<Word(8n)>, z => Ex.Wasm.Peek{z, wb0}, M.Tree.get(32n, w, wb0), XM.Bytes.get(xb, H.W64(512, U32{w})),
          Equal.sym(Word(8n), XM.Bytes.get(xb, H.W64(512, U32{w})), M.Tree.get(32n, w, wb0), eb)))

# Reading 1n+kp bytes from Heap at H.W64(512, lo) when N.fits(32n, U32.to_nat(lo) + kp) == True
def read_list.heap_ne(kp: Nat, +xb: XM.Bytes, +wb0: WmM.Wasm.Bytes, +lo: U32,
  +mb0: St.MemBytes(xb, 512, wb0),
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(lo), kp)) == True{} : Bool}) ->
  {XM.Bytes.read_list(1n+kp, xb, H.W64(512, lo)) == Ex.Wasm.read.bytes(1n+kp, wb0, lo) : Bs()}:
  match kp hfit:
    case 0n _:
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(wb0, lo), Ex.Wasm.Peek{XM.Bytes.get(xb, H.W64(512, lo)), wb0}, read1_heap_peek(lo, xb, wb0, mb0)) :
        {Con{XM.Bytes.get(xb, H.W64(512, lo)), Nil{}} == Ex.Wasm.read.bytes.of(_, m2 => Nil{}) : Bs()}
      {==}
    case 1n+(+kp2) hf1:
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(wb0, lo), Ex.Wasm.Peek{XM.Bytes.get(xb, H.W64(512, lo)), wb0}, read1_heap_peek(lo, xb, wb0, mb0)) :
        {Con{XM.Bytes.get(xb, H.W64(512, lo)), XM.Bytes.read_list(1n+kp2, xb, Word.add(64n, H.W64(512, lo), XW.U64.one()))} ==
         Ex.Wasm.read.bytes.of(_, m2 => Ex.Wasm.read.bytes(1n+kp2, m2, U32.inc(lo))) : Bs()}
      +hf_s: {N.fits(32n, 1n+Nat.add(U32.to_nat(lo), kp2)) == True{} : Bool} =
        (%K.add.succ(U32.to_nat(lo), kp2) : {N.fits(32n, _) == True{} : Bool}; hf1)
      +hnc1 = carry1_false.of_lt(lo, kp2, hf_s)
      +e_addr1 = h_w64_add1_no_carry(512, lo, hnc1)
      +e_inc_nat: {U32.to_nat(U32.inc(lo)) == 1n+U32.to_nat(lo) : Nat} =
        Wd.u32.inc.to_nat_of_fits(lo, N.fits.le(32n, 1n+U32.to_nat(lo), 1n+Nat.add(U32.to_nat(lo), kp2), K.le.add(U32.to_nat(lo), kp2), hf_s))
      +hf_next: {N.fits(32n, Nat.add(U32.to_nat(U32.inc(lo)), kp2)) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(lo)), 1n+U32.to_nat(lo), e_inc_nat) : {N.fits(32n, Nat.add(_, kp2)) == True{} : Bool}; hf_s)
      %Equal.sym(Word(64n), Word.add(64n, H.W64(512, lo), XW.U64.one()), H.W64(512, U32.inc(lo)), e_addr1) :
        {Con{XM.Bytes.get(xb, H.W64(512, lo)), XM.Bytes.read_list(1n+kp2, xb, _)} == Con{XM.Bytes.get(xb, H.W64(512, lo)), Ex.Wasm.read.bytes(1n+kp2, wb0, U32.inc(lo))} : Bs()}
      Equal.cong(Bs(), Bs(), z => Con{XM.Bytes.get(xb, H.W64(512, lo)), z},
        XM.Bytes.read_list(1n+kp2, xb, H.W64(512, U32.inc(lo))), Ex.Wasm.read.bytes(1n+kp2, wb0, U32.inc(lo)),
        read_list.heap_ne(kp2, xb, wb0, U32.inc(lo), mb0, hf_next))

def heap_env.can_u32(e: Mc.Env, +p0: U32, +off: U32,
  ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hfit4: {WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, off)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 4)) == True{} : Bool}) ->
  {XM.Vmas.can(Mc.Env.vmas(e), H.W64(512, off), H.W64(0, 4), True{}, False{}, False{}) == True{} : Bool}:
  match e ep0 hcode:
    case Mc.Env{+bss, +lo, +hi, _, +batch, +ep0_w, +p1, _, _, _, _, _, _, _, _} ep00 hc0:
      %Equal.sym(Word(64n), ep0_w, H.W64(0, p0), ep00) : {XM.Vmas.can(XMm.Vmas.of(batch, _, p1, bss, lo, hi), H.W64(512, off), H.W64(0, 4), True{}, False{}, False{}) == True{} : Bool}
      Equal.trans(Bool, XM.Vmas.can(XMm.Vmas.of(batch, H.W64(0, p0), p1, bss, lo, hi), H.W64(512, off), H.W64(0, 4), True{}, False{}, False{}),
        WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, off)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 4)), True{},
        heap_vma.can(batch, p0, p1, bss, lo, hi, off, 4, True{}, False{}, h0g, h0l, hc0), hfit4)

def mem_load_u32.of_can(e: Mc.Env, +xb: XM.Bytes, +a: Word(64n), +val: Word(32n),
  hcan: {XM.Vmas.can(Mc.Env.vmas(e), a, H.W64(0, 4), True{}, False{}, False{}) == True{} : Bool},
  eval: {XW.U64.of_bytes4(XM.Bytes.get(xb, a), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.one())),
           XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n)))) == val : Word(32n)}) ->
  {XM.Mem.load_u32(Mc.Env.mem(e, xb), a) == Some{val} : Maybe<&2, Word(32n)>}:
  match e hcan:
    case Mc.Env{+bss, +lo, +hi, _, +batch, +p0w, +p1, +nxt, _, _, _, _, _, _, _} hc1:
      %Equal.sym(Bool, XM.Vmas.can(XMm.Vmas.of(batch, p0w, p1, bss, lo, hi), a, H.W64(0, 4), True{}, False{}, False{}), True{}, hc1) :
        {XM.Mem.load_u32.if(_, xb, a) == Some{val} : Maybe<&2, Word(32n)>}
      Equal.cong(Word(32n), Maybe<&2, Word(32n)>, z => Some{z},
        XW.U64.of_bytes4(XM.Bytes.get(xb, a), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.one())),
          XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n)))),
        val, eval)

# Heap word 0 low and high 32-bit loads ([r12] and [r12+4])
def heap_load_u32_0(+e: Mc.Env, +xb: XM.Bytes, +p0: U32, +wb0: WmM.Wasm.Bytes,
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0)) ->
  {XM.Mem.load_u32(Mc.Env.mem(e, xb), St.Heap.va()) == Some{H.bits(H.lo(A.Mem.word(0n, wb0)))} : Maybe<&2, Word(32n)>}:
  +e64 = Iv.mem_bytes.load64(xb, 512, wb0, 0, mb0, {==})
  +hfit4 = mem_fits.of_le(p0, 0, 4,
    K.le.trans(4n, 65536n, Q.times2(16n, U32.to_nat(p0)), {==},
      A.times2.le(16n, 1n, U32.to_nat(p0), (%Wd.u32.le.to_nat_eq(1, p0) : {_ == True{} : Bool}; Op.u32.ge.to_le(p0, 1, h0g)))))
  +hcan = heap_env.can_u32(e, p0, 0, ep0, h0g, h0l, hcode, hfit4)
  +e_lo32: {XW.U64.of_bytes4(XM.Bytes.get(xb, St.Heap.va()), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.one())),
              XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(3n)))) ==
            H.bits(H.lo(A.Mem.word(0n, wb0))) : Word(32n)} =
    Equal.trans(Word(32n),
      XW.U64.of_bytes4(XM.Bytes.get(xb, St.Heap.va()), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.one())),
        XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(3n)))),
      Sd.Word.low(32n, 32n, St.Bytes.load64(xb, St.Heap.va())),
      H.bits(H.lo(A.Mem.word(0n, wb0))),
      Equal.sym(Word(32n), Sd.Word.low(32n, 32n, St.Bytes.load64(xb, St.Heap.va())),
        XW.U64.of_bytes4(XM.Bytes.get(xb, St.Heap.va()), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.one())),
          XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(3n)))),
        W.low.cat(32n, 32n,
          XW.U64.of_bytes4(XM.Bytes.get(xb, St.Heap.va()), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.one())),
            XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(3n)))),
          XW.U64.of_bytes4(XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(4n))), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(5n))),
            XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(6n))), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(7n)))))),
      Equal.trans(Word(32n), Sd.Word.low(32n, 32n, St.Bytes.load64(xb, St.Heap.va())), Sd.Word.low(32n, 32n, A.Mem.word(0n, wb0)), H.bits(H.lo(A.Mem.word(0n, wb0))),
        Equal.cong(Word(64n), Word(32n), z => Sd.Word.low(32n, 32n, z), St.Bytes.load64(xb, St.Heap.va()), A.Mem.word(0n, wb0),
          Equal.trans(Word(64n), St.Bytes.load64(xb, St.Heap.va()), WmM.Wasm.Bytes.read(8n, False{}, wb0, H.W64(0, 0)), A.Mem.word(0n, wb0), e64,
            M.read.eq(8n, H.W64(0, 0), wb0))), {==}))
  mem_load_u32.of_can(e, xb, St.Heap.va(), H.bits(H.lo(A.Mem.word(0n, wb0))), hcan, e_lo32)

def heap_load_u32_4(+e: Mc.Env, +xb: XM.Bytes, +p0: U32, +wb0: WmM.Wasm.Bytes,
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0)) ->
  {XM.Mem.load_u32(Mc.Env.mem(e, xb), H.W64(512, 4)) == Some{H.bits(H.hi(A.Mem.word(0n, wb0)))} : Maybe<&2, Word(32n)>}:
  +e64 = Iv.mem_bytes.load64(xb, 512, wb0, 0, mb0, {==})
  +hfit4 = mem_fits.of_le(p0, 4, 4,
    K.le.trans(8n, 65536n, Q.times2(16n, U32.to_nat(p0)), {==},
      A.times2.le(16n, 1n, U32.to_nat(p0), (%Wd.u32.le.to_nat_eq(1, p0) : {_ == True{} : Bool}; Op.u32.ge.to_le(p0, 1, h0g)))))
  +hcan = heap_env.can_u32(e, p0, 4, ep0, h0g, h0l, hcode, hfit4)
  +e_hi32: {XW.U64.of_bytes4(XM.Bytes.get(xb, H.W64(512, 4)), XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.one())),
              XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.from_nat(3n)))) ==
            H.bits(H.hi(A.Mem.word(0n, wb0))) : Word(32n)} =
    Equal.trans(Word(32n),
      XW.U64.of_bytes4(XM.Bytes.get(xb, H.W64(512, 4)), XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.one())),
        XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.from_nat(3n)))),
      Sd.Word.high(32n, 32n, St.Bytes.load64(xb, St.Heap.va())),
      H.bits(H.hi(A.Mem.word(0n, wb0))),
      Equal.sym(Word(32n), Sd.Word.high(32n, 32n, St.Bytes.load64(xb, St.Heap.va())),
        XW.U64.of_bytes4(XM.Bytes.get(xb, H.W64(512, 4)), XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.one())),
          XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.from_nat(3n)))),
        W.high.cat(32n, 32n,
          XW.U64.of_bytes4(XM.Bytes.get(xb, St.Heap.va()), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.one())),
            XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, St.Heap.va(), XW.U64.from_nat(3n)))),
          XW.U64.of_bytes4(XM.Bytes.get(xb, H.W64(512, 4)), XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.one())),
            XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, H.W64(512, 4), XW.U64.from_nat(3n)))))),
      Equal.trans(Word(32n), Sd.Word.high(32n, 32n, St.Bytes.load64(xb, St.Heap.va())), Sd.Word.high(32n, 32n, A.Mem.word(0n, wb0)), H.bits(H.hi(A.Mem.word(0n, wb0))),
        Equal.cong(Word(64n), Word(32n), z => Sd.Word.high(32n, 32n, z), St.Bytes.load64(xb, St.Heap.va()), A.Mem.word(0n, wb0),
          Equal.trans(Word(64n), St.Bytes.load64(xb, St.Heap.va()), WmM.Wasm.Bytes.read(8n, False{}, wb0, H.W64(0, 0)), A.Mem.word(0n, wb0), e64,
            M.read.eq(8n, H.W64(0, 0), wb0))), {==}))
  mem_load_u32.of_can(e, xb, H.W64(512, 4), H.bits(H.hi(A.Mem.word(0n, wb0))), hcan, e_hi32)

def StackHdr.va() -> Word(64n):
  Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 16))

def StackHdr.va1() -> Word(64n):
  Word.add(64n, StackHdr.va(), XW.U64.one())

def Write5.xb(xb: XM.Bytes, st: Word(8n), w: Word(32n)) -> XM.Bytes:
  XM.Bytes.write_list(XW.U64.to_bytes4(w), XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1())

# Writing 4 concrete bytes into Stack.rsp - 16 preserves StoreRel & FnWorld & loads back as u32
def write4_stack.preserves(+e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n),
  sr: Wd.StoreRel(e, xb, s, nf, argc, tab),
  fw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns)) ->
  K.P2(
    Wd.StoreRel(e, XM.Bytes.write_list([b0, b1, b2, b3], xb, StackHdr.va()), s, nf, argc, tab),
    Wd.FnWorld(e, XM.Bytes.write_list([b0, b1, b2, b3], xb, StackHdr.va()), ss, n, w, a_idx, r_idx, ns)):
  +a0 = StackHdr.va()
  +a1 = Word.add(64n, a0, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +xb1 = XM.Bytes.set(xb, a0, b0)
  +xb2 = XM.Bytes.set(xb1, a1, b1)
  +xb3 = XM.Bytes.set(xb2, a2, b2)
  +sr1 = store_rel.set_other(e, xb, a0, b0, s, nf, argc, tab, {==}, {==}, {==}, {==}, sr)
  +sr2 = store_rel.set_other(e, xb1, a1, b1, s, nf, argc, tab, {==}, {==}, {==}, {==}, sr1)
  +sr3 = store_rel.set_other(e, xb2, a2, b2, s, nf, argc, tab, {==}, {==}, {==}, {==}, sr2)
  +sr4 = store_rel.set_other(e, xb3, a3, b3, s, nf, argc, tab, {==}, {==}, {==}, {==}, sr3)
  +fw1 = fn_world.set_hi_ne(e, xb, a0, b0, ss, n, w, a_idx, r_idx, ns, {==}, fw)
  +fw2 = fn_world.set_hi_ne(e, xb1, a1, b1, ss, n, w, a_idx, r_idx, ns, {==}, fw1)
  +fw3 = fn_world.set_hi_ne(e, xb2, a2, b2, ss, n, w, a_idx, r_idx, ns, {==}, fw2)
  +fw4 = fn_world.set_hi_ne(e, xb3, a3, b3, ss, n, w, a_idx, r_idx, ns, {==}, fw3)
  (sr4, fw4)

def w64_ne(+a: Word(64n), +b: Word(64n), +ht: {XW.U64.eq(a, a) == True{} : Bool}, +hf: {XW.U64.eq(a, b) == False{} : Bool}, h: {a == b : Word(64n)}) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, XW.U64.eq(a, b), False{},
    Equal.trans(Bool, True{}, XW.U64.eq(a, a), XW.U64.eq(a, b),
      Equal.sym(Bool, XW.U64.eq(a, a), True{}, ht),
      Equal.cong(Word(64n), Bool, z => XW.U64.eq(a, z), a, b, h)), hf))

def write4_stack.load_u32(+xb: XM.Bytes, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {XW.U64.of_bytes4(
    XM.Bytes.get(XM.Bytes.write_list([b0, b1, b2, b3], xb, StackHdr.va()), StackHdr.va()),
    XM.Bytes.get(XM.Bytes.write_list([b0, b1, b2, b3], xb, StackHdr.va()), Word.add(64n, StackHdr.va(), XW.U64.one())),
    XM.Bytes.get(XM.Bytes.write_list([b0, b1, b2, b3], xb, StackHdr.va()), Word.add(64n, StackHdr.va(), XW.U64.from_nat(2n))),
    XM.Bytes.get(XM.Bytes.write_list([b0, b1, b2, b3], xb, StackHdr.va()), Word.add(64n, StackHdr.va(), XW.U64.from_nat(3n)))) ==
   XW.U64.of_bytes4(b0, b1, b2, b3) : Word(32n)}:
  +a0 = StackHdr.va()
  +a1 = Word.add(64n, a0, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +xb1 = XM.Bytes.set(xb, a0, b0)
  +xb2 = XM.Bytes.set(xb1, a1, b1)
  +xb3 = XM.Bytes.set(xb2, a2, b2)
  +xb4 = XM.Bytes.set(xb3, a3, b3)
  +g0: {XM.Bytes.get(xb4, a0) == b0 : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(xb4, a0), XM.Bytes.get(xb3, a0), b0, Xm.bytes.get.set.ne(xb3, a3, a0, b3, w64_ne(a3, a0, {==}, {==})),
      Equal.trans(Word(8n), XM.Bytes.get(xb3, a0), XM.Bytes.get(xb2, a0), b0, Xm.bytes.get.set.ne(xb2, a2, a0, b2, w64_ne(a2, a0, {==}, {==})),
        Equal.trans(Word(8n), XM.Bytes.get(xb2, a0), XM.Bytes.get(xb1, a0), b0, Xm.bytes.get.set.ne(xb1, a1, a0, b1, w64_ne(a1, a0, {==}, {==})),
          Xm.bytes.get.set.eq(xb, a0, b0))))
  +g1: {XM.Bytes.get(xb4, a1) == b1 : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(xb4, a1), XM.Bytes.get(xb3, a1), b1, Xm.bytes.get.set.ne(xb3, a3, a1, b3, w64_ne(a3, a1, {==}, {==})),
      Equal.trans(Word(8n), XM.Bytes.get(xb3, a1), XM.Bytes.get(xb2, a1), b1, Xm.bytes.get.set.ne(xb2, a2, a1, b2, w64_ne(a2, a1, {==}, {==})),
        Xm.bytes.get.set.eq(xb1, a1, b1)))
  +g2: {XM.Bytes.get(xb4, a2) == b2 : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(xb4, a2), XM.Bytes.get(xb3, a2), b2, Xm.bytes.get.set.ne(xb3, a3, a2, b3, w64_ne(a3, a2, {==}, {==})),
      Xm.bytes.get.set.eq(xb2, a2, b2))
  +g3: {XM.Bytes.get(xb4, a3) == b3 : Word(8n)} = Xm.bytes.get.set.eq(xb3, a3, b3)
  %Equal.sym(Word(8n), XM.Bytes.get(xb4, a0), b0, g0) : {XW.U64.of_bytes4(_, XM.Bytes.get(xb4, a1), XM.Bytes.get(xb4, a2), XM.Bytes.get(xb4, a3)) == XW.U64.of_bytes4(b0, b1, b2, b3) : Word(32n)}
  %Equal.sym(Word(8n), XM.Bytes.get(xb4, a1), b1, g1) : {XW.U64.of_bytes4(b0, _, XM.Bytes.get(xb4, a2), XM.Bytes.get(xb4, a3)) == XW.U64.of_bytes4(b0, b1, b2, b3) : Word(32n)}
  %Equal.sym(Word(8n), XM.Bytes.get(xb4, a2), b2, g2) : {XW.U64.of_bytes4(b0, b1, _, XM.Bytes.get(xb4, a3)) == XW.U64.of_bytes4(b0, b1, b2, b3) : Word(32n)}
  %Equal.sym(Word(8n), XM.Bytes.get(xb4, a3), b3, g3) : {XW.U64.of_bytes4(b0, b1, b2, _) == XW.U64.of_bytes4(b0, b1, b2, b3) : Word(32n)}
  {==}

# Writing 5-byte session header at Stack.rsp - 16 (byte at +0, u32 at +1) reads back [st, b0, b1, b2, b3]
def write5_hdr.read.bytes(+xb: XM.Bytes, +st: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {XM.Bytes.read_list(5n, XM.Bytes.write_list([b0, b1, b2, b3], XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), StackHdr.va()) ==
   [st, b0, b1, b2, b3] : Bs()}:
  +a0 = StackHdr.va()
  +a1 = Word.add(64n, a0, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +xb1 = XM.Bytes.set(xb, a0, st)
  +xb2 = XM.Bytes.set(xb1, a1, b0)
  +xb3 = XM.Bytes.set(xb2, a2, b1)
  +xb4 = XM.Bytes.set(xb3, a3, b2)
  +xb5 = XM.Bytes.set(xb4, a4, b3)
  +g0: {XM.Bytes.get(xb5, a0) == st : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(xb5, a0), XM.Bytes.get(xb4, a0), st, Xm.bytes.get.set.ne(xb4, a4, a0, b3, w64_ne(a4, a0, {==}, {==})),
      Equal.trans(Word(8n), XM.Bytes.get(xb4, a0), XM.Bytes.get(xb3, a0), st, Xm.bytes.get.set.ne(xb3, a3, a0, b2, w64_ne(a3, a0, {==}, {==})),
        Equal.trans(Word(8n), XM.Bytes.get(xb3, a0), XM.Bytes.get(xb2, a0), st, Xm.bytes.get.set.ne(xb2, a2, a0, b1, w64_ne(a2, a0, {==}, {==})),
          Equal.trans(Word(8n), XM.Bytes.get(xb2, a0), XM.Bytes.get(xb1, a0), st, Xm.bytes.get.set.ne(xb1, a1, a0, b0, w64_ne(a1, a0, {==}, {==})),
            Xm.bytes.get.set.eq(xb, a0, st)))))
  +g1: {XM.Bytes.get(xb5, a1) == b0 : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(xb5, a1), XM.Bytes.get(xb4, a1), b0, Xm.bytes.get.set.ne(xb4, a4, a1, b3, w64_ne(a4, a1, {==}, {==})),
      Equal.trans(Word(8n), XM.Bytes.get(xb4, a1), XM.Bytes.get(xb3, a1), b0, Xm.bytes.get.set.ne(xb3, a3, a1, b2, w64_ne(a3, a1, {==}, {==})),
        Equal.trans(Word(8n), XM.Bytes.get(xb3, a1), XM.Bytes.get(xb2, a1), b0, Xm.bytes.get.set.ne(xb2, a2, a1, b1, w64_ne(a2, a1, {==}, {==})),
          Xm.bytes.get.set.eq(xb1, a1, b0))))
  +g2: {XM.Bytes.get(xb5, a2) == b1 : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(xb5, a2), XM.Bytes.get(xb4, a2), b1, Xm.bytes.get.set.ne(xb4, a4, a2, b3, w64_ne(a4, a2, {==}, {==})),
      Equal.trans(Word(8n), XM.Bytes.get(xb4, a2), XM.Bytes.get(xb3, a2), b1, Xm.bytes.get.set.ne(xb3, a3, a2, b2, w64_ne(a3, a2, {==}, {==})),
        Xm.bytes.get.set.eq(xb2, a2, b1)))
  +g3: {XM.Bytes.get(xb5, a3) == b2 : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(xb5, a3), XM.Bytes.get(xb4, a3), b2, Xm.bytes.get.set.ne(xb4, a4, a3, b3, w64_ne(a4, a3, {==}, {==})),
      Xm.bytes.get.set.eq(xb3, a3, b2))
  +g4: {XM.Bytes.get(xb5, a4) == b3 : Word(8n)} = Xm.bytes.get.set.eq(xb4, a4, b3)
  %Equal.sym(Word(8n), XM.Bytes.get(xb5, a0), st, g0) : {[_, XM.Bytes.get(xb5, a1), XM.Bytes.get(xb5, a2), XM.Bytes.get(xb5, a3), XM.Bytes.get(xb5, a4)] == [st, b0, b1, b2, b3] : Bs()}
  %Equal.sym(Word(8n), XM.Bytes.get(xb5, a1), b0, g1) : {[st, _, XM.Bytes.get(xb5, a2), XM.Bytes.get(xb5, a3), XM.Bytes.get(xb5, a4)] == [st, b0, b1, b2, b3] : Bs()}
  %Equal.sym(Word(8n), XM.Bytes.get(xb5, a2), b1, g2) : {[st, b0, _, XM.Bytes.get(xb5, a3), XM.Bytes.get(xb5, a4)] == [st, b0, b1, b2, b3] : Bs()}
  %Equal.sym(Word(8n), XM.Bytes.get(xb5, a3), b2, g3) : {[st, b0, b1, _, XM.Bytes.get(xb5, a4)] == [st, b0, b1, b2, b3] : Bs()}
  %Equal.sym(Word(8n), XM.Bytes.get(xb5, a4), b3, g4) : {[st, b0, b1, b2, _] == [st, b0, b1, b2, b3] : Bs()}
  {==}

def write5_hdr.read.p2(p: Word(8n) & Word(8n), +xb: XM.Bytes, +st: Word(8n), +b0: Word(8n), +b1: Word(8n)) ->
  {XM.Bytes.read_list(5n, XM.Bytes.write_list(Con{b0, Con{b1, XW.U64.to_bytes2(p)}}, XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), StackHdr.va()) ==
   Con{st, Con{b0, Con{b1, XW.U64.to_bytes2(p)}}} : Bs()}:
  match p:
    case (+b2, +b3): write5_hdr.read.bytes(xb, st, b0, b1, b2, b3)

def write5_hdr.read.p3(p: Word(8n) & Word(16n), +xb: XM.Bytes, +st: Word(8n), +b0: Word(8n)) ->
  {XM.Bytes.read_list(5n, XM.Bytes.write_list(Con{b0, XW.U64.to_bytes3(p)}, XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), StackHdr.va()) ==
   Con{st, Con{b0, XW.U64.to_bytes3(p)}} : Bs()}:
  match p:
    case (+b1, +r2): write5_hdr.read.p2(Sd.Word.split(8n, 8n, r2), xb, st, b0, b1)

def write5_hdr.read.p4(p: Word(8n) & Word(24n), +xb: XM.Bytes, +st: Word(8n)) ->
  {XM.Bytes.read_list(5n, XM.Bytes.write_list(XW.U64.to_bytes4.of(p), XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), StackHdr.va()) ==
   Con{st, XW.U64.to_bytes4.of(p)} : Bs()}:
  match p:
    case (+b0, +r1): write5_hdr.read.p3(Sd.Word.split(8n, 16n, r1), xb, st, b0)

def write5_hdr.read(+xb: XM.Bytes, +st: Word(8n), +w: Word(32n)) ->
  {XM.Bytes.read_list(5n, Write5.xb(xb, st, w), StackHdr.va()) == Con{st, XW.U64.to_bytes4(w)} : Bs()}:
  write5_hdr.read.p4(Sd.Word.split(8n, 24n, w), xb, st)

def write5_hdr.preserves.bytes(+e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +st: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n),
  sr: Wd.StoreRel(e, xb, s, nf, argc, tab),
  fw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns)) ->
  K.P2(
    Wd.StoreRel(e, XM.Bytes.write_list([b0, b1, b2, b3], XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), s, nf, argc, tab),
    Wd.FnWorld(e, XM.Bytes.write_list([b0, b1, b2, b3], XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), ss, n, w, a_idx, r_idx, ns)):
  +a0 = StackHdr.va()
  +a1 = Word.add(64n, a0, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +xb1 = XM.Bytes.set(xb, a0, st)
  +xb2 = XM.Bytes.set(xb1, a1, b0)
  +xb3 = XM.Bytes.set(xb2, a2, b1)
  +xb4 = XM.Bytes.set(xb3, a3, b2)
  +sr1 = store_rel.set_other(e, xb, a0, st, s, nf, argc, tab, {==}, {==}, {==}, {==}, sr)
  +sr2 = store_rel.set_other(e, xb1, a1, b0, s, nf, argc, tab, {==}, {==}, {==}, {==}, sr1)
  +sr3 = store_rel.set_other(e, xb2, a2, b1, s, nf, argc, tab, {==}, {==}, {==}, {==}, sr2)
  +sr4 = store_rel.set_other(e, xb3, a3, b2, s, nf, argc, tab, {==}, {==}, {==}, {==}, sr3)
  +sr5 = store_rel.set_other(e, xb4, a4, b3, s, nf, argc, tab, {==}, {==}, {==}, {==}, sr4)
  +fw1 = fn_world.set_hi_ne(e, xb, a0, st, ss, n, w, a_idx, r_idx, ns, {==}, fw)
  +fw2 = fn_world.set_hi_ne(e, xb1, a1, b0, ss, n, w, a_idx, r_idx, ns, {==}, fw1)
  +fw3 = fn_world.set_hi_ne(e, xb2, a2, b1, ss, n, w, a_idx, r_idx, ns, {==}, fw2)
  +fw4 = fn_world.set_hi_ne(e, xb3, a3, b2, ss, n, w, a_idx, r_idx, ns, {==}, fw3)
  +fw5 = fn_world.set_hi_ne(e, xb4, a4, b3, ss, n, w, a_idx, r_idx, ns, {==}, fw4)
  (sr5, fw5)

def write5_hdr.preserves.p2(p: Word(8n) & Word(8n), +e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +st: Word(8n), +b0: Word(8n), +b1: Word(8n),
  sr: Wd.StoreRel(e, xb, s, nf, argc, tab),
  fw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns)) ->
  K.P2(
    Wd.StoreRel(e, XM.Bytes.write_list(Con{b0, Con{b1, XW.U64.to_bytes2(p)}}, XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), s, nf, argc, tab),
    Wd.FnWorld(e, XM.Bytes.write_list(Con{b0, Con{b1, XW.U64.to_bytes2(p)}}, XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), ss, n, w, a_idx, r_idx, ns)):
  match p:
    case (+b2, +b3): write5_hdr.preserves.bytes(e, xb, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, st, b0, b1, b2, b3, sr, fw)

def write5_hdr.preserves.p3(p: Word(8n) & Word(16n), +e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +st: Word(8n), +b0: Word(8n),
  sr: Wd.StoreRel(e, xb, s, nf, argc, tab),
  fw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns)) ->
  K.P2(
    Wd.StoreRel(e, XM.Bytes.write_list(Con{b0, XW.U64.to_bytes3(p)}, XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), s, nf, argc, tab),
    Wd.FnWorld(e, XM.Bytes.write_list(Con{b0, XW.U64.to_bytes3(p)}, XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), ss, n, w, a_idx, r_idx, ns)):
  match p:
    case (+b1, +r2): write5_hdr.preserves.p2(Sd.Word.split(8n, 8n, r2), e, xb, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, st, b0, b1, sr, fw)

def write5_hdr.preserves.p4(p: Word(8n) & Word(24n), +e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +st: Word(8n),
  sr: Wd.StoreRel(e, xb, s, nf, argc, tab),
  fw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns)) ->
  K.P2(
    Wd.StoreRel(e, XM.Bytes.write_list(XW.U64.to_bytes4.of(p), XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), s, nf, argc, tab),
    Wd.FnWorld(e, XM.Bytes.write_list(XW.U64.to_bytes4.of(p), XM.Bytes.set(xb, StackHdr.va(), st), StackHdr.va1()), ss, n, w, a_idx, r_idx, ns)):
  match p:
    case (+b0, +r1): write5_hdr.preserves.p3(Sd.Word.split(8n, 16n, r1), e, xb, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, st, b0, sr, fw)

def write5_hdr.preserves(+e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +st: Word(8n), +w32: Word(32n),
  sr: Wd.StoreRel(e, xb, s, nf, argc, tab),
  fw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns)) ->
  K.P2(Wd.StoreRel(e, Write5.xb(xb, st, w32), s, nf, argc, tab), Wd.FnWorld(e, Write5.xb(xb, st, w32), ss, n, w, a_idx, r_idx, ns)):
  write5_hdr.preserves.p4(Sd.Word.split(8n, 24n, w32), e, xb, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, st, sr, fw)

# ---------------------------------------------------------------------------
# 4. call __write_all (0x400418): relative call + Calls.grant + write_all
# ---------------------------------------------------------------------------

def calls_imp.tail(+e0_cs: List<&2, Nat>, +cs: List<&2, Nat>, h: Sm.CallsImp(e0_cs, cs)) ->
  Sm.CallsImp(e0_cs, XE.Calls.tail(cs)):
  Sm.calls_imp.tail(e0_cs, cs, h)

def calls_imp.deny(+e0_cs: List<&2, Nat>, +cs: List<&2, Nat>,
  hdeny: {XE.Calls.grant(cs, 1n) == False{} : Bool}, h: Sm.CallsImp(e0_cs, cs)) ->
  {X8.X86.holds(e0_cs, 16n) == False{} : Bool}:
  Sm.calls_holds.false_of_deny(e0_cs, cs, 1n, {==}, hdeny, h)

def CallRelWa.q0(vk: XS0.VmaKind, bss: U32, lo: U32, hi: U32, rs: XE.Regs, xb: XM.Bytes, nxt: Word(64n),
  pages: Word(64n), grows: List<&2, Bool>, calls: List<&2, Nat>, bits: List<&2, Bool>, stdin: Bs(), stdout: Bs(), mode: XE.Mode) -> XE.State:
  XE.State{rs, XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}

# Execute `call rel32` (5 bytes, opcode 232) at rip targeting 0x400418 from depth 0, rsp in stack.
# Splits on XE.Calls.grant(calls, 1n).
def call_rel_wa.step(gr: Bool, +vk: XS0.VmaKind, +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +rs: XE.Regs, +xb: XM.Bytes, +nxt: Word(64n), +pages: Word(64n), +grows: List<&2, Bool>,
  +calls: List<&2, Nat>, +bits: List<&2, Bool>, +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +d0: U32, +d1: U32, +d2: U32, +d3: U32, +disp: Word(64n), +rsp_w: Word(64n), +ret_va: Word(64n),
  +egr: {XE.Calls.grant(calls, 1n) == gr : Bool},
  +edisp: {XW.U64.sext32(XW.U64.of_bytes4(Sd.Byte.from_u32(d0), Sd.Byte.from_u32(d1), Sd.Byte.from_u32(d2), Sd.Byte.from_u32(d3))) == disp : Word(64n)},
  +eret: {Word.add(64n, XE.Regs.rip(rs), H.W64(0, 5)) == ret_va : Word(64n)},
  +etgt: {Word.add(64n, ret_va, disp) == H.W64(0, 4195352) : Word(64n)},
  +ersp: {Word.sub(64n, XE.Regs.get(rs, 4), H.W64(0, 8)) == rsp_w : Word(64n)},
  +hcan: {XM.Vmas.can(XS0.VmaKind.vs(vk, bss, lo, hi), rsp_w, H.W64(0, 8), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xb, m_ld),
  +hc: Mc.CodeSpan(By.Puts([232, d0, d1, d2, d3], Nil{}), bss, lo, hi, m_ld, XE.Regs.rip(rs))) ->
  Bool.pick(Data, gr,
    XSt.Steps(1n, CallRelWa.q0(vk, bss, lo, hi, rs, xb, nxt, pages, grows, calls, bits, stdin, stdout, mode),
      XE.State{XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, ret_va), 4, rsp_w), H.W64(0, 4195352)),
        XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), St.Bytes.store64(xb, rsp_w, ret_va), nxt},
        1n, pages, grows, XE.Calls.tail(calls), bits, stdin, stdout, mode}),
    {XE.Exec.step(CallRelWa.q0(vk, bss, lo, hi, rs, xb, nxt, pages, grows, calls, bits, stdin, stdout, mode)) == XE.Step.out_of_stack{} : XE.Step}):
  match gr egr:
    case False{} egr_f:
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +mem: XM.Mem = XM.Mem{vs, xb, nxt}
      +q0: XE.State = XE.State{rs, mem, 0n, pages, grows, calls, bits, stdin, stdout, mode}
      +rs_ret = XE.Regs.set_rip(rs, ret_va)
      +hraw = XS0.step.raw(vk, bss, lo, hi, m_ld, rs, xb, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
        Sd.Byte.from_u32(232), By.Puts([d0, d1, d2, d3], Nil{}), 10n, 5n,
        XS.Instr.call_rel{disp}, {==}, cs, hc,
        +t => (%Equal.sym(Word(64n), XW.U64.sext32(XW.U64.of_bytes4(Sd.Byte.from_u32(d0), Sd.Byte.from_u32(d1), Sd.Byte.from_u32(d2), Sd.Byte.from_u32(d3))), disp, edisp) :
                 {Some{XD.Decoded{5n, XS.Instr.call_rel{_}}} == Some{XD.Decoded{5n, XS.Instr.call_rel{disp}}} : Maybe<&2, XD.Decoded>}; {==}))
      Equal.trans(XE.Step, XE.Exec.step(q0),
        XE.Exec.instr(XS.Instr.call_rel{disp}, q0, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), H.W64(0, 5))), mem, bits),
        XE.Step.out_of_stack{}, hraw,
        (%Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), H.W64(0, 5)), ret_va, eret) :
          {XE.Exec.call.if(XE.Calls.grant(calls, 1n), XE.Regs.set_rip(rs, _), mem, Word.add(64n, XE.Regs.rip(XE.Regs.set_rip(rs, _)), disp), 0n, pages, grows, calls, bits, stdin, stdout, mode) == XE.Step.out_of_stack{} : XE.Step};
         %Equal.sym(Bool, XE.Calls.grant(calls, 1n), False{}, egr_f) :
          {XE.Exec.call.if(_, rs_ret, mem, Word.add(64n, XE.Regs.rip(rs_ret), disp), 0n, pages, grows, calls, bits, stdin, stdout, mode) == XE.Step.out_of_stack{} : XE.Step};
         {==}))
    case True{} egr_t:
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +mem: XM.Mem = XM.Mem{vs, xb, nxt}
      +q0: XE.State = XE.State{rs, mem, 0n, pages, grows, calls, bits, stdin, stdout, mode}
      +hraw = XS0.step.raw(vk, bss, lo, hi, m_ld, rs, xb, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
        Sd.Byte.from_u32(232), By.Puts([d0, d1, d2, d3], Nil{}), 10n, 5n,
        XS.Instr.call_rel{disp}, {==}, cs, hc,
        +t => (%Equal.sym(Word(64n), XW.U64.sext32(XW.U64.of_bytes4(Sd.Byte.from_u32(d0), Sd.Byte.from_u32(d1), Sd.Byte.from_u32(d2), Sd.Byte.from_u32(d3))), disp, edisp) :
                 {Some{XD.Decoded{5n, XS.Instr.call_rel{_}}} == Some{XD.Decoded{5n, XS.Instr.call_rel{disp}}} : Maybe<&2, XD.Decoded>}; {==}))
      +rs_ret = XE.Regs.set_rip(rs, ret_va)
      +rs_next = XE.Regs.set_rip(XE.Regs.set(rs_ret, 4, rsp_w), H.W64(0, 4195352))
      +mem_next: XM.Mem = XM.Mem{vs, St.Bytes.store64(xb, rsp_w, ret_va), nxt}
      +q1: XE.State = XE.State{rs_next, mem_next, 1n, pages, grows, XE.Calls.tail(calls), bits, stdin, stdout, mode}
      +er4_ret: {XE.Regs.get(rs_ret, 4) == XE.Regs.get(rs, 4) : Word(64n)} = St.regs.get.set_rip(rs, 4, ret_va)
      +erip_ret: {XE.Regs.rip(rs_ret) == ret_va : Word(64n)} = Mc.regs.rip.set_rip(rs, ret_va)
      +esub: {Word.sub(64n, XE.Regs.get(rs_ret, 4), H.W64(0, 8)) == rsp_w : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, XE.Regs.get(rs_ret, 4), H.W64(0, 8)), Word.sub(64n, XE.Regs.get(rs, 4), H.W64(0, 8)), rsp_w,
          Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, H.W64(0, 8)), XE.Regs.get(rs_ret, 4), XE.Regs.get(rs, 4), er4_ret), ersp)
      +hst: {XM.Mem.store_u64(mem, rsp_w, ret_va) == Some{mem_next} : Maybe<&2, XM.Mem>} =
        (%Equal.sym(Bool, XM.Vmas.can(vs, rsp_w, H.W64(0, 8), False{}, True{}, False{}), True{}, hcan) :
          {XM.Mem.store_bytes.if(_, vs, xb, nxt, rsp_w, XW.U64.to_bytes8(ret_va)) == Some{mem_next} : Maybe<&2, XM.Mem>};
         {==})
      XSt.steps.one(q0, q1,
        Equal.trans(XE.Step, XE.Exec.step(q0),
          XE.Exec.instr(XS.Instr.call_rel{disp}, q0, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), H.W64(0, 5))), mem, bits),
          XE.Step.next{q1}, hraw,
          (%Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), H.W64(0, 5)), ret_va, eret) :
            {XE.Exec.call.if(XE.Calls.grant(calls, 1n), XE.Regs.set_rip(rs, _), mem, Word.add(64n, XE.Regs.rip(XE.Regs.set_rip(rs, _)), disp), 0n, pages, grows, calls, bits, stdin, stdout, mode) == XE.Step.next{q1} : XE.Step};
           %Equal.sym(Word(64n), XE.Regs.rip(rs_ret), ret_va, erip_ret) :
            {XE.Exec.call.if(XE.Calls.grant(calls, 1n), rs_ret, mem, Word.add(64n, _, disp), 0n, pages, grows, calls, bits, stdin, stdout, mode) == XE.Step.next{q1} : XE.Step};
           %Equal.sym(Word(64n), Word.add(64n, ret_va, disp), H.W64(0, 4195352), etgt) :
            {XE.Exec.call.if(XE.Calls.grant(calls, 1n), rs_ret, mem, _, 0n, pages, grows, calls, bits, stdin, stdout, mode) == XE.Step.next{q1} : XE.Step};
           %Equal.sym(Bool, XE.Calls.grant(calls, 1n), True{}, egr_t) :
            {XE.Exec.call.if(_, rs_ret, mem, H.W64(0, 4195352), 0n, pages, grows, calls, bits, stdin, stdout, mode) == XE.Step.next{q1} : XE.Step};
           %Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs_ret, 4), H.W64(0, 8)), rsp_w, esub) :
            {XE.Exec.call.store(XM.Mem.store_u64(mem, _, XE.Regs.rip(rs_ret)), XE.Regs.set_rip(XE.Regs.set(rs_ret, 4, _), H.W64(0, 4195352)), 0n, pages, grows, XE.Calls.tail(calls), bits, stdin, stdout, mode) == XE.Step.next{q1} : XE.Step};
           %Equal.sym(Word(64n), XE.Regs.rip(rs_ret), ret_va, erip_ret) :
            {XE.Exec.call.store(XM.Mem.store_u64(mem, rsp_w, _), rs_next, 0n, pages, grows, XE.Calls.tail(calls), bits, stdin, stdout, mode) == XE.Step.next{q1} : XE.Step};
           %Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(mem, rsp_w, ret_va), Some{mem_next}, hst) :
            {XE.Exec.call.store(_, rs_next, 0n, pages, grows, XE.Calls.tail(calls), bits, stdin, stdout, mode) == XE.Step.next{q1} : XE.Step};
           {==})))

# Preserving StoreRel & FnWorld when call_rel pushes 8 bytes to aligned Stack address
def store64_stack.preserves(+e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +addr: Word(64n), +val: Word(64n),
  +hal: St.Aligned8(addr), +hr: Iv.StackRange(addr),
  sr: Wd.StoreRel(e, xb, s, nf, argc, tab),
  fw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns)) ->
  K.P2(
    Wd.StoreRel(e, St.Bytes.store64(xb, addr, val), s, nf, argc, tab),
    Wd.FnWorld(e, St.Bytes.store64(xb, addr, val), ss, n, w, a_idx, r_idx, ns)):
  +hbel: Op.BelowEq(xb, St.Bytes.store64(xb, addr, val), addr) =
    Op.below.store(xb, xb, addr, addr, val, Op.below.refl(xb, addr), hal, hr, Sm.w64.le.refl(addr))
  +hc: Wd.CallMemEq(xb, St.Bytes.store64(xb, addr, val), addr) =
    Wd.call_mem.stack(xb, xb, addr, addr, val, Wd.call_mem.refl(xb, addr), hal, hr, Sm.w64.le.refl(addr))
  (Wd.store_rel.below(e, xb, St.Bytes.store64(xb, addr, val), addr, s, nf, argc, tab, sr, hbel),
   Wd.fn_world.call_mem(e, xb, St.Bytes.store64(xb, addr, val), addr, ss, n, w, a_idx, r_idx, ns, hc, fw))

# ---------------------------------------------------------------------------
# 5. DirectCall (Laws 1 & 2) and SubsetCall (Law 3) wrappers for Rt.alloc (23) & Rt.run (24)
# ---------------------------------------------------------------------------

def rt_slot.at(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +u: Nat, +ar: Nat,
  +hpl: Sl.Placed(fs, ss, n), +hin: {Nt.Fun.is_in(fs, Nt.Fn.rt{u}, ar) == True{} : Bool}) ->
  Sigma<&2, &2, Nt.Ins, c => {Sl.At(ss, u) == Some{Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, ar, c}}} : Maybe<&2, Sl.Slot>}>:
  Dp.fun_in.placed(fs, ss, n, Nt.Fn.rt{u}, ar, hpl, hin)

def rt_slot.lt_nf(+ss: List<&2, Sl.Slot>, +u: Nat, +s: Sl.Slot,
  +hfit: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +hat: {Sl.At(ss, u) == Some{s} : Maybe<&2, Sl.Slot>}) ->
  {U32.is_lt(U32.from_nat(u), U32.from_nat(List.length(&2, Sl.Slot, ss))) == True{} : Bool}:
  +hlt = Va.at.lt(ss, u, s, hat)
  +eb_u = Dp.slot_num.fits(ss, u, s, hfit, hat)
  +eb_nf = Dp.u32_to_from_nat(List.length(&2, Sl.Slot, ss), N.fits.more(27n, 5n, List.length(&2, Sl.Slot, ss), hfit))
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(u), U32.from_nat(List.length(&2, Sl.Slot, ss))),
     Nat.is_lt(U32.to_nat(U32.from_nat(u)), U32.to_nat(U32.from_nat(List.length(&2, Sl.Slot, ss)))),
     Wd.u32.lt.to_nat_eq(U32.from_nat(u), U32.from_nat(List.length(&2, Sl.Slot, ss)))) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(u)), u, eb_u) : {Nat.is_lt(_, U32.to_nat(U32.from_nat(List.length(&2, Sl.Slot, ss)))) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(List.length(&2, Sl.Slot, ss))), List.length(&2, Sl.Slot, ss), eb_nf) : {Nat.is_lt(u, _) == True{} : Bool}
  hlt

def rt_slot.func_at(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +fx: Ex.Wasm.Fixed, +u: Nat, +ar: Nat, +c: Nt.Ins,
  +hfit: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +efx_f: {Ex.Wasm.Fixed.funcs(fx) == F.Fns.funcs(Sl.Slots.fns(ss, n)) : List<&2, Sx.Wasm.Func>},
  +hat: {Sl.At(ss, u) == Some{Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, ar, c}}} : Maybe<&2, Sl.Slot>}) ->
  {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), U32.from_nat(u)) ==
   Some{F.Fn.func(Lo.Low.fn(Em.Fun.put(Nt.Fun{Nt.Fn.rt{u}, ar, c}), n))} : Maybe<&2, Sx.Wasm.Func>}:
  +eu = Dp.slot_num.fits(ss, u, Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, ar, c}}, hfit, hat)
  Equal.trans(Maybe<&2, Sx.Wasm.Func>,
    Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), U32.from_nat(u)),
    List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(U32.from_nat(u))),
    Some{F.Fn.func(Lo.Low.fn(Em.Fun.put(Nt.Fun{Nt.Fn.rt{u}, ar, c}), n))},
    Equal.trans(Maybe<&2, Sx.Wasm.Func>,
      Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), U32.from_nat(u)),
      List.get(&2, Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), U32.to_nat(U32.from_nat(u))),
      List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(U32.from_nat(u))),
      Sm.at.get(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), U32.from_nat(u)),
      Equal.cong(List<&2, Sx.Wasm.Func>, Maybe<&2, Sx.Wasm.Func>, z => List.get(&2, Sx.Wasm.Func, z, U32.to_nat(U32.from_nat(u))),
        Ex.Wasm.Fixed.funcs(fx), F.Fns.funcs(Sl.Slots.fns(ss, n)), efx_f)),
    Equal.trans(Maybe<&2, Sx.Wasm.Func>,
      List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(U32.from_nat(u))),
      Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, U32.to_nat(U32.from_nat(u)))),
      Some{F.Fn.func(Lo.Low.fn(Em.Fun.put(Nt.Fun{Nt.Fn.rt{u}, ar, c}), n))},
      Dp.slots_at.funcs(ss, U32.to_nat(U32.from_nat(u)), n),
      (%Equal.sym(Nat, U32.to_nat(U32.from_nat(u)), u, eu) :
        {Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, _)) == Some{F.Fn.func(Lo.Low.fn(Em.Fun.put(Nt.Fun{Nt.Fn.rt{u}, ar, c}), n))} : Maybe<&2, Sx.Wasm.Func>};
       %Equal.sym(Maybe<&2, Sl.Slot>, Sl.At(ss, u), Some{Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, ar, c}}}, hat) :
        {Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), _) == Some{F.Fn.func(Lo.Low.fn(Em.Fun.put(Nt.Fun{Nt.Fn.rt{u}, ar, c}), n))} : Maybe<&2, Sx.Wasm.Func>};
       {==})))

def slots_at.types(ss: List<&2, Sl.Slot>, i: Nat, +n: Nu.Nums) ->
  {List.get(&2, U32, F.Fns.types(Sl.Slots.fns(ss, n)), i) == Maybe.map(&2, Sl.Slot, U32, s => F.Fn.type(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, i)) : Maybe<&2, U32>}:
  match ss i:
    case Nil{} 0n: {==}
    case Nil{} 1n+_: {==}
    case Con{_, _} 0n: {==}
    case Con{_, rest} 1n+p: slots_at.types(rest, p, n)

def em_fun_body.type(r: Em.Seen, +t: U32, +k: U32, +c: Nt.Ins, +n: Nu.Nums) ->
  {F.Fn.type(Lo.Low.fn(Em.Fun.body(r, t, k, c), n)) == t : U32}:
  match r:
    case Em.Seen{_, False{}}: {==}
    case Em.Seen{_, True{}}: {==}

def fun_in.lt_w.if(b: Bool, +g: Nt.Fn, +m: Nat, +ar: Nat, +k: Nt.Ins, -rest: List<&2, Nt.Fun>, +f: Nt.Fn, +w: Nat,
  v: {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(b, Nt.Fun{g, m, k}, u => Nt.Fun.find(rest, f)), ar)) == True{} : Bool},
  hm: {Nat.is_lt(m, w) == True{} : Bool},
  ih: {Nt.Fun.is_in(rest, f, ar) == True{} : Bool} -> {Nat.is_lt(ar, w) == True{} : Bool}) ->
  {Nat.is_lt(ar, w) == True{} : Bool}:
  match b:
    case True{}:
      %K.eq.nat(m, ar, Ft.in.if(Nat.is_eq(m, ar), k, v)) : {Nat.is_lt(_, w) == True{} : Bool}
      hm
    case False{}:
      ih(v)

def fun_in.lt_w(fs: List<&2, Nt.Fun>, +f: Nt.Fn, +ar: Nat, +w: Nat,
  v: {Nt.Fun.is_in(fs, f, ar) == True{} : Bool},
  +hbel: {Ft.Below(fs, w) == True{} : Bool}) ->
  {Nat.is_lt(ar, w) == True{} : Bool}:
  match fs:
    case Nil{}:
      K.ff({Nat.is_lt(ar, w) == True{} : Bool}, v)
    case Con{Nt.Fun{+g, +m, +k}, +rest}:
      +hm = K.and.l(Nat.is_lt(m, w), Ft.Below(rest, w), hbel)
      +hr = K.and.r(Nat.is_lt(m, w), Ft.Below(rest, w), hbel)
      fun_in.lt_w.if(Nt.Fn.is_eq(g, f), g, m, ar, k, rest, f, w, v, hm, vf => fun_in.lt_w(rest, f, ar, w, vf, hr))

def rt_slot.sig(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(), +fs: List<&2, Nt.Fun>,
  +u: Nat, +ar: Nat, +c: Nt.Ins,
  +hfit: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +hbel: {Ft.Below(fs, w) == True{} : Bool},
  +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +hin: {Nt.Fun.is_in(fs, Nt.Fn.rt{u}, ar) == True{} : Bool},
  +hat: {Sl.At(ss, u) == Some{Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, ar, c}}} : Maybe<&2, Sl.Slot>}) ->
  {V.Cn.sig(Va.Cn(w, Sl.Slots.fns(ss, n), a, r, ns), U32.from_nat(u)) == Some{It.Ty{ar, True{}}} : Maybe<&2, It.Ty>}:
  +eu = Dp.slot_num.fits(ss, u, Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, ar, c}}, hfit, hat)
  +efn_ty: {Vd.Wasm.at(U32, F.Fns.types(Sl.Slots.fns(ss, n)), U32.from_nat(u)) == Some{Em.Type.words(ar)} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>,
      Vd.Wasm.at(U32, F.Fns.types(Sl.Slots.fns(ss, n)), U32.from_nat(u)),
      List.get(&2, U32, F.Fns.types(Sl.Slots.fns(ss, n)), U32.to_nat(U32.from_nat(u))),
      Some{Em.Type.words(ar)},
      Sm.vat.get(U32, F.Fns.types(Sl.Slots.fns(ss, n)), U32.from_nat(u)),
      Equal.trans(Maybe<&2, U32>,
        List.get(&2, U32, F.Fns.types(Sl.Slots.fns(ss, n)), U32.to_nat(U32.from_nat(u))),
        Maybe.map(&2, Sl.Slot, U32, s => F.Fn.type(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, U32.to_nat(U32.from_nat(u)))),
        Some{Em.Type.words(ar)},
        slots_at.types(ss, U32.to_nat(U32.from_nat(u)), n),
        (%Equal.sym(Nat, U32.to_nat(U32.from_nat(u)), u, eu) :
          {Maybe.map(&2, Sl.Slot, U32, s => F.Fn.type(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, _)) == Some{Em.Type.words(ar)} : Maybe<&2, U32>};
         %Equal.sym(Maybe<&2, Sl.Slot>, Sl.At(ss, u), Some{Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, ar, c}}}, hat) :
          {Maybe.map(&2, Sl.Slot, U32, s => F.Fn.type(Lo.Low.fn(Sl.Slot.body(s), n)), _) == Some{Em.Type.words(ar)} : Maybe<&2, U32>};
         Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
           F.Fn.type(Lo.Low.fn(Em.Fun.put(Nt.Fun{Nt.Fn.rt{u}, ar, c}), n)), Em.Type.words(ar),
           em_fun_body.type(Em.Ins.seen(c, U32.from_nat(ar), Em.Seen{0, False{}}), Em.Type.words(ar), U32.from_nat(ar), c, n)))))
  +hlt_w: {Nat.is_lt(ar, w) == True{} : Bool} = fun_in.lt_w(fs, Nt.Fn.rt{u}, ar, w, hin, hbel)
  +h2ar: {N.fits(32n, 2n+ar) == True{} : Bool} =
    N.fits.le(32n, 2n+ar, 32770n,
      K.le.trans(ar, w, Nt.Fun.limit(),
        K.le.trans(ar, 1n+ar, w, (%K.add.comm(ar, 1n) : {Nat.is_le(ar, _) == True{} : Bool}; K.le.add(ar, 1n)), K.lt.le(ar, w, hlt_w)), hw), {==})
  %Equal.sym(Maybe<&2, U32>, Vd.Wasm.at(U32, F.Fns.types(Sl.Slots.fns(ss, n)), U32.from_nat(u)), Some{Em.Type.words(ar)}, efn_ty) :
    {V.Sig.of(Mp.Types(w), _) == Some{It.Ty{ar, True{}}} : Maybe<&2, It.Ty>}
  %Equal.sym(U32, Em.Type.words(ar), U32.from_nat(2n+ar), Ft.type.nat(ar)) :
    {Vd.Wasm.at(It.Ty, Mp.Types(w), _) == Some{It.Ty{ar, True{}}} : Maybe<&2, It.Ty>}
  Equal.trans(Maybe<&2, It.Ty>, Vd.Wasm.at(It.Ty, Mp.Types(w), U32.from_nat(2n+ar)), List.get(&2, It.Ty, Mp.Types.words(w, 0n), ar), Some{It.Ty{ar, True{}}},
    Ix.vat(It.Ty, Mp.Types(w), 2n+ar, h2ar),
    (%K.add.zero(ar) : {List.get(&2, It.Ty, Mp.Types.words(w, 0n), ar) == Some{It.Ty{_, True{}}} : Maybe<&2, It.Ty>}; Ft.words.at(w, ar, 0n, hlt_w)))

def rt_slot.depth_le14(+ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +u: Nat, +ar: Nat, +c: Nt.Ins,
  +hfit: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +hat: {Sl.At(ss, u) == Some{Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, ar, c}}} : Maybe<&2, Sl.Slot>}) ->
  {Nat.is_le(Dp.fn_depth_of(ss, ds, U32.from_nat(u)), 14n) == True{} : Bool}:
  +eu = Dp.slot_num.fits(ss, u, Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, ar, c}}, hfit, hat)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(u)), u, eu) : {Nat.is_le(Dp.slot_depth_of(Sl.At(ss, _), ds), 14n) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sl.Slot>, Sl.At(ss, u), Some{Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, ar, c}}}, hat) : {Nat.is_le(Dp.slot_depth_of(_, ds), 14n) == True{} : Bool}
  Dp.fn_depth.le14(Nt.Fn.rt{u}, ds)

# Shared Wasm Fixed facts for Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)
def mod_fx.types(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +pages: Word(64n), +wbits: List<&2, Bool>) ->
  {Ex.Wasm.Fixed.types(InW.Fx(Mp.Mod(w, gs, a, r, ns), pages, wbits)) == It.Tys.types(Mp.Types(w)) : List<&2, Sx.Wasm.Functype>}:
  {==}

def mod_fx.funcs(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +pages: Word(64n), +wbits: List<&2, Bool>) ->
  {Ex.Wasm.Fixed.funcs(InW.Fx(Mp.Mod(w, gs, a, r, ns), pages, wbits)) == F.Fns.funcs(gs) : List<&2, Sx.Wasm.Func>}:
  {==}

def mod_fx.canon(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +pages: Word(64n), +wbits: List<&2, Bool>) ->
  {Ex.Wasm.Fixed.canon(InW.Fx(Mp.Mod(w, gs, a, r, ns), pages, wbits)) == Ar.Count(2n+w, 0n) : List<&2, U32>}:
  Ar.canon.all(w)

def mod_fx.pages(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +pages: Word(64n), +wbits: List<&2, Bool>) ->
  {Ex.Wasm.Fixed.pages(InW.Fx(Mp.Mod(w, gs, a, r, ns), pages, wbits)) == pages : Word(64n)}:
  {==}

# Check globals of InW.Gls.values(gs) are all i64 (True{})
def glob_all_typed.of_gls(gs: List<&2, List<&2, C.As>>) ->
  Xs.AllTyped(InW.Gls.values(gs), True{}):
  match gs:
    case Nil{}: Unit{}
    case Con{Nil{}, _}: Unit{}
    case Con{Con{_, _}, rest}: (Unit{}, glob_all_typed.of_gls(rest))

# Unified SubsetCall wrapper (Law 3: does NOT need Native semantics, only Valid + SimEnv!)
# Discharges ExportOut.vm_oos via Dp.valid_no_vm_oos so only x86_oos / not_done / trap / done remain!
def SubsetOut(+sw: Sm.SimWorld, +f_vm: Nat, +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>,
  +ws0: Ex.Wasm.Store, +func: Sx.Wasm.Func, +reg_vs: List<&2, Sx.Wasm.Value>) -> Data:
  Either<&2, &2,
    Sigma<&2, &2, Nat, k_x => Sigma<&2, &2, XE.State, s_pre =>
      K.P2(XSt.Steps(k_x, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
      K.P2({XE.Exec.step(s_pre) == XE.Step.out_of_stack{} : XE.Step},
           {X8.X86.holds(Sm.SimWorld.e0_calls(sw), 16n) == False{} : Bool}))>>,
  Either<&2, &2,
    Sigma<&2, &2, Nat, k_x => Sigma<&2, &2, XE.State, s_pre =>
      K.P2(XSt.Steps(k_x, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
           {XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step})>>,
  Either<&2, &2,
    Sigma<&2, &2, Nat, k_x => Sigma<&2, &2, XE.State, s_end =>
      K.P2(XSt.Steps(k_x, Mc.StateOf(e0, rs0, xb0, bits0), s_end),
           {Nat.is_le(f_vm, k_x) == True{} : Bool})>>,
    Sigma<&2, &2, Nat, k_x => Sigma<&2, &2, Sx.Wasm.Value, v_ret =>
    Sigma<&2, &2, Mc.Env, e_end => Sigma<&2, &2, XE.Regs, rs_end =>
    Sigma<&2, &2, XM.Bytes, xb_end => Sigma<&2, &2, List<&2, Bool>, bits_end =>
    Sigma<&2, &2, Ex.Wasm.Store, ws_end =>
      K.P2(XSt.Steps(k_x, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e_end, rs_end, xb_end, bits_end)),
      K.P2({XE.Regs.get(rs_end, 0) == St.Val64(v_ret) : Word(64n)},
      K.P2({XE.Regs.rip(rs_end) == Sm.SimWorld.rip_top(sw) : Word(64n)},
      K.P2(Iv.PinnedRegs(rs_end, Sm.SimWorld.rsp_top(sw), Sm.SimWorld.rbp_top(sw)),
      K.P2({Mc.Env.depth(e_end) == 0n : Nat},
           Sm.SimEnv<sw, e_end, xb_end, ws_end>)))))>>>>>>>>>>

def subset_out.of_export(+sw: Sm.SimWorld, +f_vm: Nat, +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>,
  +ws0: Ex.Wasm.Store, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +u: U32, +func: Sx.Wasm.Func, +reg_vs: List<&2, Sx.Wasm.Value>,
  +hgood: Sl.Good(Sl.Linked{Sm.SimWorld.ss(sw), Sm.SimWorld.n(sw), Sm.SimWorld.w(sw), Sm.SimWorld.a(sw), Sm.SimWorld.r(sw), Sm.SimWorld.ns(sw)}, fs),
  +hval: Fi.Valid(fs, ds),
  +efunc: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(Sm.SimWorld.fx(sw)), u) == Some{func} : Maybe<&2, Sx.Wasm.Func>},
  +hdu14: {Nat.is_le(Dp.fn_depth_of(Sm.SimWorld.ss(sw), ds, u), 14n) == True{} : Bool},
  exp: Sm.ExportOut<sw, f_vm, e0, rs0, xb0, bits0, ws0, func, reg_vs>) ->
  SubsetOut(sw, f_vm, e0, rs0, xb0, bits0, ws0, func, reg_vs):
  match exp:
    case Sm.ExportOut.x86_oos{+k_x, +s_pre, hst, hoos, _, hhf}:
      Inl{(k_x, (s_pre, (hst, (hoos, hhf))))}
    case Sm.ExportOut.trap{+k_x, +s_pre, _, _, _, hst, htr, _}:
      Inr{Inl{(k_x, (s_pre, (hst, htr)))}}
    case Sm.ExportOut.not_done{+k_x, +s_end, _, hst, hlo}:
      Inr{Inr{Inl{(k_x, (s_end, (hst, hlo)))}}}
    case Sm.ExportOut.done{+k_x, _, +v_ret, +e_end, +rs_end, +xb_end, +bits_end, +ws_end, _, _, hst, _, _, _, er0, erip, hpin, edep, senv}:
      Inr{Inr{Inr{(k_x, (v_ret, (e_end, (rs_end, (xb_end, (bits_end, (ws_end, (hst, (er0, (erip, (hpin, (edep, senv))))))))))))}}}
    case Sm.ExportOut.vm_oos{+ws_e, +cs_e, ew_e}:
      Empty.absurd(SubsetOut(sw, f_vm, e0, rs0, xb0, bits0, ws0, func, reg_vs),
        Dp.valid_no_vm_oos(Sm.SimWorld.ss(sw), Sm.SimWorld.n(sw), Sm.SimWorld.w(sw), Sm.SimWorld.a(sw), Sm.SimWorld.r(sw), Sm.SimWorld.ns(sw),
          fs, ds, Sm.SimWorld.fx(sw), Sm.SimWorld.efx_funcs(sw), Sm.SimWorld.efx_canon(sw), hgood, hval,
          u, f_vm, func, reg_vs, ws0, efunc, hdu14, ws_e, cs_e)(ew_e))

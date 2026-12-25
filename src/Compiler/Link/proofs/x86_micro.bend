# Link: X86 multi-step execution lemmas for Object/impl.bend primitives
# =====================================================================
#
# Composes decode.bend + x86_emit.bend + x86_state.bend + x86_mem.bend + x86_inv.bend
# into clean XSt.Steps lemmas for every Object/impl.bend micro-primitive.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/syntax.bend as XS
import ../../../X86/shared/decode.bend as XD
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/exec.bend as XE
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/numop.bend as Q
import ../../shared/x86/word.bend as X
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/step.bend as XSt
import ../../shared/x86/decode.bend as Dc
import ./x86_emit.bend as Xe
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv

def Bs() -> Data:
  List<&2, Word(8n)>

# 1. Execution environment & invariant CodeSpan
# ---------------------------------------------

type Env is Data:
  Env{
    bss: U32, lo: U32, hi: U32, m0: XM.Bytes,
    batch: Maybe<&2, Word(64n)>, p0: Word(64n), p1: Word(64n), nxt: Word(64n),
    depth: Nat, pages: Word(64n), grows: List<&2, Bool>, calls: List<&2, Nat>,
    stdin: Bs(), stdout: Bs(), mode: XE.Mode
  }

def Env.bss(e: Env) -> U32:
  match e:
    case Env{bss, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: bss

def Env.lo(e: Env) -> U32:
  match e:
    case Env{_, lo, _, _, _, _, _, _, _, _, _, _, _, _, _}: lo

def Env.hi(e: Env) -> U32:
  match e:
    case Env{_, _, hi, _, _, _, _, _, _, _, _, _, _, _, _}: hi

def Env.m0(e: Env) -> XM.Bytes:
  match e:
    case Env{_, _, _, m0, _, _, _, _, _, _, _, _, _, _, _}: m0

def Env.vmas(e: Env) -> List<&2, XM.Vma>:
  match e:
    case Env{bss, lo, hi, _, batch, p0, p1, _, _, _, _, _, _, _, _}:
      XMm.Vmas.of(batch, p0, p1, bss, lo, hi)

def Env.mem(e: Env, xbytes: XM.Bytes) -> XM.Mem:
  match e:
    case Env{bss, lo, hi, _, batch, p0, p1, nxt, _, _, _, _, _, _, _}:
      XM.Mem{XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt}

def StateOf(e: Env, rs: XE.Regs, xbytes: XM.Bytes, bits: List<&2, Bool>) -> XE.State:
  match e:
    case Env{bss, lo, hi, _, batch, p0, p1, nxt, depth, pages, grows, calls, stdin, stdout, mode}:
      XE.State{rs, XM.Mem{XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}

# Static code span inside the ELF binary (Data => freely copyable in loops & recursion;
# invariant under all runtime stores & mremaps).
def CodeSpan(bs: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n)) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(
        {XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), rip, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool},
        K.P2(
          {XM.Bytes.get(m0, rip) == b : Word(8n)},
          K.P2(
            {U32.is_lt(St.Hi(rip), 256) == True{} : Bool},
            CodeSpan(rest, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.one())))))

def code_span.exec(bs: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n),
  hc: CodeSpan(bs, bss, lo, hi, m0, rip)) ->
  Dc.ExecAt(List.length(&2, Word(8n), bs), XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), rip):
  match bs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (hcan, (_, (_, hr))) = hc
      (hcan, code_span.exec(rest, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.one()), hr))

def code_span.bytes(bs: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n),
  hc: CodeSpan(bs, bss, lo, hi, m0, rip)) ->
  Dc.BytesAt(bs, m0, rip):
  match bs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (_, (hget, (_, hr))) = hc
      (hget, code_span.bytes(rest, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.one()), hr))

def code_span.hiz(bs: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n),
  hc: CodeSpan(bs, bss, lo, hi, m0, rip)) ->
  Iv.HiZero(List.length(&2, Word(8n), bs), rip):
  match bs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (_, (_, (hhz, hr))) = hc
      (hhz, code_span.hiz(rest, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.one()), hr))

def code_span.of_dc(bs: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n),
  hex: Dc.ExecAt(List.length(&2, Word(8n), bs), XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), rip),
  hbs: Dc.BytesAt(bs, m0, rip),
  hhz: Iv.HiZero(List.length(&2, Word(8n), bs), rip)) ->
  CodeSpan(bs, bss, lo, hi, m0, rip):
  match bs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (hcan, hex_r) = hex
      (hget, hbs_r) = hbs
      (hh0, hhz_r) = hhz
      (hcan, (hget, (hh0, code_span.of_dc(rest, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.one()), hex_r, hbs_r, hhz_r))))

def code_span.l(xs: Bs(), +ys: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n),
  h: CodeSpan(List.append(&2, Word(8n), xs, ys), bss, lo, hi, m0, rip)) ->
  CodeSpan(xs, bss, lo, hi, m0, rip):
  match xs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (hcan, (hget, (hh0, hr))) = h
      (hcan, (hget, (hh0, code_span.l(rest, ys, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.one()), hr))))

def code_span.r_nat(xs: Bs(), +ys: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n),
  h: CodeSpan(List.append(&2, Word(8n), xs, ys), bss, lo, hi, m0, rip)) ->
  CodeSpan(ys, bss, lo, hi, m0, Xm.add.nat(List.length(&2, Word(8n), xs), rip)):
  match xs:
    case Nil{}: h
    case Con{_, +rest}:
      (_, (_, (_, hr))) = h
      code_span.r_nat(rest, ys, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.one()), hr)

def code_span.r(+xs: Bs(), +ys: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n),
  h: CodeSpan(List.append(&2, Word(8n), xs, ys), bss, lo, hi, m0, rip)) ->
  CodeSpan(ys, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), xs)))):
  +ea = St.add.nat.eq(List.length(&2, Word(8n), xs), rip)
  %ea : CodeSpan(ys, bss, lo, hi, m0, _)
  code_span.r_nat(xs, ys, bss, lo, hi, m0, rip, h)

def code_span.split(+xs: Bs(), +ys: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n),
  +h: CodeSpan(List.append(&2, Word(8n), xs, ys), bss, lo, hi, m0, rip)) ->
  K.P2(CodeSpan(xs, bss, lo, hi, m0, rip), CodeSpan(ys, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), xs))))):
  (code_span.l(xs, ys, bss, lo, hi, m0, rip, h), code_span.r(xs, ys, bss, lo, hi, m0, rip, h))

def code_span.split_k(+xs: Bs(), +ys: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +rip: Word(64n),
  +h: CodeSpan(K.app(Word(8n), xs, ys), bss, lo, hi, m0, rip)) ->
  K.P2(CodeSpan(xs, bss, lo, hi, m0, rip), CodeSpan(ys, bss, lo, hi, m0, Word.add(64n, rip, XW.U64.from_nat(List.length(&2, Word(8n), xs))))):
  code_span.split(xs, ys, bss, lo, hi, m0, rip, h)

def add_nat.assoc(n1: Nat, +n2: Nat, +rip: Word(64n)) ->
  {Xm.add.nat(n2, Xm.add.nat(n1, rip)) == Xm.add.nat(Nat.add(n1, n2), rip) : Word(64n)}:
  match n1:
    case 0n: {==}
    case 1n+p: add_nat.assoc(p, n2, Word.add(64n, rip, XW.U64.one()))

def add.rip.assoc(+rip: Word(64n), +n1: Nat, +n2: Nat) ->
  {Word.add(64n, Word.add(64n, rip, XW.U64.from_nat(n1)), XW.U64.from_nat(n2)) ==
   Word.add(64n, rip, XW.U64.from_nat(Nat.add(n1, n2))) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.add(64n, Word.add(64n, rip, XW.U64.from_nat(n1)), XW.U64.from_nat(n2)),
    Xm.add.nat(n2, Xm.add.nat(n1, rip)),
    Word.add(64n, rip, XW.U64.from_nat(Nat.add(n1, n2))),
    Equal.trans(Word(64n),
      Word.add(64n, Word.add(64n, rip, XW.U64.from_nat(n1)), XW.U64.from_nat(n2)),
      Xm.add.nat(n2, Word.add(64n, rip, XW.U64.from_nat(n1))),
      Xm.add.nat(n2, Xm.add.nat(n1, rip)),
      Equal.sym(Word(64n), Xm.add.nat(n2, Word.add(64n, rip, XW.U64.from_nat(n1))),
        Word.add(64n, Word.add(64n, rip, XW.U64.from_nat(n1)), XW.U64.from_nat(n2)), St.add.nat.eq(n2, Word.add(64n, rip, XW.U64.from_nat(n1)))),
      Equal.cong(Word(64n), Word(64n), z => Xm.add.nat(n2, z), Word.add(64n, rip, XW.U64.from_nat(n1)), Xm.add.nat(n1, rip),
        Equal.sym(Word(64n), Xm.add.nat(n1, rip), Word.add(64n, rip, XW.U64.from_nat(n1)), St.add.nat.eq(n1, rip)))),
    Equal.trans(Word(64n), Xm.add.nat(n2, Xm.add.nat(n1, rip)), Xm.add.nat(Nat.add(n1, n2), rip),
      Word.add(64n, rip, XW.U64.from_nat(Nat.add(n1, n2))),
      add_nat.assoc(n1, n2, rip), St.add.nat.eq(Nat.add(n1, n2), rip)))

# 2. Universal single-instruction fetch+decode+exec step wrapper
# --------------------------------------------------------------

def step.of(e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +b0: Word(8n), +rest: Bs(), +r: Nat, +len: Nat, +ins: XS.Instr,
  e15: {Nat.add(1n+List.length(&2, Word(8n), rest), r) == 15n : Nat},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Con{b0, rest}, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)),
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{b0, List.append(&2, Word(8n), rest, tail)}) == Some{XD.Decoded{len, ins}} : Maybe<&2, XD.Decoded>}) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) ==
   XE.Exec.instr(ins, StateOf(e, rs, xbytes, bits),
     XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), Env.mem(e, xbytes), bits) : XE.Step}:
  match e:
    case Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +grows, +calls, +stdin, +stdout, +mode}:
      +rip = XE.Regs.rip(rs)
      +bs: Bs() = Con{b0, rest}
      hex0 = code_span.exec(bs, bss, lo, hi, m0, rip, hc)
      hbs0 = code_span.bytes(bs, bss, lo, hi, m0, rip, hc)
      hhz = code_span.hiz(bs, bss, lo, hi, m0, rip, hc)
      hex = XMm.vmas.exec_at.same(1n+List.length(&2, Word(8n), rest), None{}, batch, XW.U64.zero(), p0, XW.U64.zero(), p1, bss, bss, lo, hi, rip, hex0)
      hbs = Iv.code_same.bytes_at(bs, xbytes, m0, rip, cs, hbs0, hhz)
      St.exec.at(rs, XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt, depth, pages, grows, calls, bits, stdin, stdout, mode,
        b0, rest, r, len, ins, e15, hex, hbs, hdec)

def state.with_r(e: Env, +rs: XE.Regs, +rs2: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>) ->
  {XE.State.with_r(StateOf(e, rs, xbytes, bits), rs2) == StateOf(e, rs2, xbytes, bits) : XE.State}:
  match e:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def state.with_rm(e: Env, +rs: XE.Regs, +rs2: XE.Regs, +xbytes: XM.Bytes, +xbytes2: XM.Bytes, +bits: List<&2, Bool>) ->
  {XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xbytes2)) == StateOf(e, rs2, xbytes2, bits) : XE.State}:
  match e:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def state.with_rb(e: Env, +rs: XE.Regs, +rs2: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>, +bits2: List<&2, Bool>) ->
  {XE.State.with_rb(StateOf(e, rs, xbytes, bits), rs2, bits2) == StateOf(e, rs2, xbytes, bits2) : XE.State}:
  match e:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

# 3. Register-only micro-primitives
# ---------------------------------

# X.rr64(op, dst, src): ALU (add=1, or=9, and=33, sub=41, xor=49, cmp=57, test=133)
def step.rr64.alu(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +op: U32, +aop: XS.AluOp, +dst: U32, +src: U32,
  hop: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() -> {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  hc: CodeSpan(Xe.pure.bs(o => Ob.X.rr64(op, dst, src, o), Xe.pure.rr64(op, dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) ==
   XE.Alu.apply(StateOf(e, rs, xbytes, bits),
     XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))),
     Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst},
     XE.Alu.eval64(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src))) : XE.Step}:
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(3n)))
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(dst))),
    [Sd.Byte.from_u32(op), Sd.Byte.from_u32(Ob.ModRM(3, src, dst))],
    12n, 3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{dst}, XS.Op.reg{src}}, {==}, cs, hc,
    +tail => Dc.decode.rr64.alu(op, aop, hop, dst, src, hd, hs, tail))
  %St.regs.get.set_rip(rs, dst, Word.add(64n, rip, XW.U64.from_nat(3n))) :
    {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Alu.apply(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, XE.Alu.eval64(aop, _, XE.Regs.get(rs, src))) : XE.Step}
  %St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(3n))) :
    {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Alu.apply(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, XE.Alu.eval64(aop, XE.Regs.get(rs1, dst), _)) : XE.Step}
  es

# X.rr64(137, dst, src): mov64 dst, src
def step.rr64.mov(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  hc: CodeSpan(Xe.pure.bs(o => Ob.X.rr64(137, dst, src, o), Xe.pure.rr64(137, dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), dst, XE.Regs.get(rs, src)), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(3n)))
  +rs2 = XE.Regs.set(rs1, dst, XE.Regs.get(rs, src))
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(dst))),
    [Sd.Byte.from_u32(137), Sd.Byte.from_u32(Ob.ModRM(3, src, dst))],
    12n, 3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{dst}, XS.Op.reg{src}}, {==}, cs, hc,
    +tail => Dc.decode.rr64.mov(dst, src, hd, hs, tail))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, XE.Regs.get(rs1, src)), Env.mem(e, xbytes))},
      XE.Step.next{StateOf(e, rs2, xbytes, bits)},
      es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, XE.Regs.get(rs1, src)), Env.mem(e, xbytes)),
        StateOf(e, rs2, xbytes, bits),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, src), XE.Regs.get(rs, src), St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(3n)))) :
          {XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, _), Env.mem(e, xbytes)) == StateOf(e, rs2, xbytes, bits) : XE.State};
         state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

# X.mov64(dst, src): 0 steps if dst == src, 1 step otherwise
def Mov64.steps(+dst: U32, +src: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(dst, src), 0n, 1n)

def Mov64.regs(+rs: XE.Regs, +dst: U32, +src: U32) -> XE.Regs:
  Bool.pick(XE.Regs, U32.is_eq(dst, src), rs,
    XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), dst, XE.Regs.get(rs, src)))

def step.mov64.if(eq: Bool, +e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32, +heq: {U32.is_eq(dst, src) == eq : Bool},
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  hc: CodeSpan(Xe.pure.bs(o => Ob.X.mov64(dst, src, o), Xe.pure.mov64(dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(Mov64.steps(dst, src), StateOf(e, rs, xbytes, bits), StateOf(e, Mov64.regs(rs, dst, src), xbytes, bits)):
  match eq:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(dst, src), True{}, heq) :
        XSt.Steps(Bool.pick(Nat, _, 0n, 1n), StateOf(e, rs, xbytes, bits),
          StateOf(e, Bool.pick(XE.Regs, _, rs, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), dst, XE.Regs.get(rs, src))), xbytes, bits))
      XSt.steps.refl(StateOf(e, rs, xbytes, bits))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(dst, src), False{}, heq) :
        XSt.Steps(Bool.pick(Nat, _, 0n, 1n), StateOf(e, rs, xbytes, bits),
          StateOf(e, Bool.pick(XE.Regs, _, rs, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), dst, XE.Regs.get(rs, src))), xbytes, bits))
      hc1: CodeSpan(Xe.pure.bs(o => Ob.X.rr64(137, dst, src, o), Xe.pure.rr64(137, dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)) =
        (%heq : CodeSpan(Xe.pure.bs(o => Ob.If.out(_, o1 => o1, o1 => Ob.X.rr64(137, dst, src, o1), o),
           Xe.pure.if(_, o1 => o1, o1 => Ob.X.rr64(137, dst, src, o1), Xe.pure.id(), Xe.pure.rr64(137, dst, src))),
           Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)); hc)
      step.rr64.mov(e, rs, xbytes, bits, dst, src, hd, hs, cs, hc1)

def step.mov64(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  hc: CodeSpan(Xe.pure.bs(o => Ob.X.mov64(dst, src, o), Xe.pure.mov64(dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(Mov64.steps(dst, src), StateOf(e, rs, xbytes, bits), StateOf(e, Mov64.regs(rs, dst, src), xbytes, bits)):
  step.mov64.if(U32.is_eq(dst, src), e, rs, xbytes, bits, dst, src, {==}, hd, hs, cs, hc)

# X.movsxd(dst, src): sign-extend 32 -> 64
def lo32.zext32(+w: Word(64n)) -> {XW.U64.lo32(XW.U64.zext32(w)) == XW.U64.lo32(w) : Word(32n)}:
  Equal.trans(Word(32n), XW.U64.lo32(Sd.Word.pad(32n, 32n, XW.U64.lo32(w))),
    XW.U64.lo32(Sd.Word.cat(32n, 32n, XW.U64.lo32(w), Word.zero(32n))), XW.U64.lo32(w),
    Equal.cong(Word(64n), Word(32n), z => XW.U64.lo32(z), Sd.Word.pad(32n, 32n, XW.U64.lo32(w)), Sd.Word.cat(32n, 32n, XW.U64.lo32(w), Word.zero(32n)),
      W.pad.cat(32n, 32n, XW.U64.lo32(w))),
    X.lo.cat(XW.U64.lo32(w), Word.zero(32n)))

def step.movsxd(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  hc: CodeSpan(Xe.pure.bs(o => Ob.X.movsxd(dst, src, o), Xe.pure.movsxd(dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), dst, XW.U64.sext32(XW.U64.lo32(XE.Regs.get(rs, src)))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(3n)))
  +rs2 = XE.Regs.set(rs1, dst, XW.U64.sext32(XW.U64.lo32(XE.Regs.get(rs, src))))
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src))),
    [Sd.Byte.from_u32(99), Sd.Byte.from_u32(Ob.ModRM(3, dst, src))],
    12n, 3n, XS.Instr.movsxd{dst, XS.Op.reg{src}}, {==}, cs, hc,
    +tail => Dc.decode.movsxd(dst, src, hd, hs, tail))
  +ez: {XW.U64.lo32(XW.U64.zext32(XE.Regs.get(rs1, src))) == XW.U64.lo32(XE.Regs.get(rs, src)) : Word(32n)} =
    Equal.trans(Word(32n), XW.U64.lo32(XW.U64.zext32(XE.Regs.get(rs1, src))), XW.U64.lo32(XE.Regs.get(rs1, src)), XW.U64.lo32(XE.Regs.get(rs, src)),
      lo32.zext32(XE.Regs.get(rs1, src)),
      Equal.cong(Word(64n), Word(32n), z => XW.U64.lo32(z), XE.Regs.get(rs1, src), XE.Regs.get(rs, src),
        St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(3n)))))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_r(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, XW.U64.sext32(XW.U64.lo32(XW.U64.zext32(XE.Regs.get(rs1, src))))))},
      XE.Step.next{StateOf(e, rs2, xbytes, bits)},
      es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_r(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, XW.U64.sext32(XW.U64.lo32(XW.U64.zext32(XE.Regs.get(rs1, src)))))),
        StateOf(e, rs2, xbytes, bits),
        (%Equal.sym(Word(32n), XW.U64.lo32(XW.U64.zext32(XE.Regs.get(rs1, src))), XW.U64.lo32(XE.Regs.get(rs, src)), ez) :
          {XE.State.with_r(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, XW.U64.sext32(_))) == StateOf(e, rs2, xbytes, bits) : XE.State};
         state.with_r(e, rs, rs2, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

# X.imul64(dst, src)
def step.imul64.fb(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  hc: CodeSpan(Xe.pure.bs(o => Ob.X.imul64(dst, src, o), Xe.pure.imul64(dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)),
  fb: XW.Flags & List<&2, Bool>, efb: {XW.Bits.flags(bits) == fb : XW.Flags & List<&2, Bool>}) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
      StateOf(e, XE.Regs.set_flags(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), dst, Word.mul(64n, XE.Regs.get(rs, dst), XE.Regs.get(rs, src))), fl), xbytes, bits2))>>:
  (+fl, +bits2) = fb
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(4n)))
  +rs2 = XE.Regs.set_flags(XE.Regs.set(rs1, dst, Word.mul(64n, XE.Regs.get(rs, dst), XE.Regs.get(rs, src))), fl)
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src))),
    [Sd.Byte.from_u32(15), Sd.Byte.from_u32(175), Sd.Byte.from_u32(Ob.ModRM(3, dst, src))],
    11n, 4n, XS.Instr.imul2{XS.Width.w64{}, dst, XS.Op.reg{src}}, {==}, cs, hc,
    +tail => Dc.decode.imul64(dst, src, hd, hs, tail))
  +ef: {XE.Exec.imul.fb(StateOf(e, rs, xbytes, bits), rs1, XS.Width.w64{}, dst, Word.mul(64n, XE.Regs.get(rs1, dst), XE.Regs.get(rs1, src)), XW.Bits.flags(bits)) ==
        XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step} =
    (%Equal.sym(XW.Flags & List<&2, Bool>, XW.Bits.flags(bits), (fl, bits2), efb) :
      {XE.Exec.imul.fb(StateOf(e, rs, xbytes, bits), rs1, XS.Width.w64{}, dst, Word.mul(64n, XE.Regs.get(rs1, dst), XE.Regs.get(rs1, src)), _) == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, dst), XE.Regs.get(rs, dst), St.regs.get.set_rip(rs, dst, Word.add(64n, rip, XW.U64.from_nat(4n)))) :
      {XE.Step.next{XE.State.with_rb(StateOf(e, rs, xbytes, bits), XE.Regs.set_flags(XE.Regs.set(rs1, dst, Word.mul(64n, _, XE.Regs.get(rs1, src))), fl), bits2)} == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, src), XE.Regs.get(rs, src), St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(4n)))) :
      {XE.Step.next{XE.State.with_rb(StateOf(e, rs, xbytes, bits), XE.Regs.set_flags(XE.Regs.set(rs1, dst, Word.mul(64n, XE.Regs.get(rs, dst), _)), fl), bits2)} == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
       XE.State.with_rb(StateOf(e, rs, xbytes, bits), rs2, bits2), StateOf(e, rs2, xbytes, bits2),
       state.with_rb(e, rs, rs2, xbytes, bits, bits2)))
  (fl, (bits2, XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits2),
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.imul.fb(StateOf(e, rs, xbytes, bits), rs1, XS.Width.w64{}, dst, Word.mul(64n, XE.Regs.get(rs1, dst), XE.Regs.get(rs1, src)), XW.Bits.flags(bits)),
      XE.Step.next{StateOf(e, rs2, xbytes, bits2)}, es, ef))))

def step.imul64(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  hc: CodeSpan(Xe.pure.bs(o => Ob.X.imul64(dst, src, o), Xe.pure.imul64(dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
      StateOf(e, XE.Regs.set_flags(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), dst, Word.mul(64n, XE.Regs.get(rs, dst), XE.Regs.get(rs, src))), fl), xbytes, bits2))>>:
  step.imul64.fb(e, rs, xbytes, bits, dst, src, hd, hs, cs, hc, XW.Bits.flags(bits), {==})

# X.cmove(dst, src)
def Cmove.regs(+rs: XE.Regs, +dst: U32, +src: U32) -> XE.Regs:
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n)))
  Bool.pick(XE.Regs, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), XE.Regs.set(rs1, dst, XE.Regs.get(rs, src)), rs1)

def step.cmove.if(take: Bool, +e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32, +ht: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)) == take : Bool},
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  hc: CodeSpan(Xe.pure.bs(o => Ob.X.cmove(dst, src, o), Xe.pure.cmove(dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits), StateOf(e, Cmove.regs(rs, dst, src), xbytes, bits)):
  match take:
    case True{}:
      +rip = XE.Regs.rip(rs)
      +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(4n)))
      +es = step.of(e, rs, xbytes, bits,
        Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src))),
        [Sd.Byte.from_u32(15), Sd.Byte.from_u32(68), Sd.Byte.from_u32(Ob.ModRM(3, dst, src))],
        11n, 4n, XS.Instr.cmov{XW.Cond.e{}, dst, XS.Op.reg{src}}, {==}, cs, hc,
        +tail => Dc.decode.cmove(dst, src, hd, hs, tail))
      +efl: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), True{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.e{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs),
            St.regs.flags.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(4n)))), ht)
      %Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), True{}, ht) :
        XSt.Steps(1n, StateOf(e, rs, xbytes, bits), StateOf(e, Bool.pick(XE.Regs, _, XE.Regs.set(rs1, dst, XE.Regs.get(rs, src)), rs1), xbytes, bits))
      +rs2 = XE.Regs.set(rs1, dst, XE.Regs.get(rs, src))
      +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
          XE.Exec.cmov.of(StateOf(e, rs, xbytes, bits), rs1, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), dst, Some{XE.Regs.get(rs1, src)}),
          XE.Step.next{StateOf(e, rs2, xbytes, bits)},
          es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), True{}, efl) :
            {XE.Exec.cmov.of(StateOf(e, rs, xbytes, bits), rs1, _, dst, Some{XE.Regs.get(rs1, src)}) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
           %Equal.sym(Word(64n), XE.Regs.get(rs1, src), XE.Regs.get(rs, src), St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(4n)))) :
            {XE.Step.next{XE.State.with_r(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, _))} == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(StateOf(e, rs, xbytes, bits), rs2), StateOf(e, rs2, xbytes, bits), state.with_r(e, rs, rs2, xbytes, bits))))
      XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)
    case False{}:
      +rip = XE.Regs.rip(rs)
      +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(4n)))
      +es = step.of(e, rs, xbytes, bits,
        Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src))),
        [Sd.Byte.from_u32(15), Sd.Byte.from_u32(68), Sd.Byte.from_u32(Ob.ModRM(3, dst, src))],
        11n, 4n, XS.Instr.cmov{XW.Cond.e{}, dst, XS.Op.reg{src}}, {==}, cs, hc,
        +tail => Dc.decode.cmove(dst, src, hd, hs, tail))
      +efl: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)) == False{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), False{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.e{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs),
            St.regs.flags.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(4n)))), ht)
      %Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), False{}, ht) :
        XSt.Steps(1n, StateOf(e, rs, xbytes, bits), StateOf(e, Bool.pick(XE.Regs, _, XE.Regs.set(rs1, dst, XE.Regs.get(rs, src)), rs1), xbytes, bits))
      +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs1, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
          XE.Exec.cmov.of(StateOf(e, rs, xbytes, bits), rs1, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), dst, Some{XE.Regs.get(rs1, src)}),
          XE.Step.next{StateOf(e, rs1, xbytes, bits)},
          es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), False{}, efl) :
            {XE.Exec.cmov.of(StateOf(e, rs, xbytes, bits), rs1, _, dst, Some{XE.Regs.get(rs1, src)}) == XE.Step.next{StateOf(e, rs1, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(StateOf(e, rs, xbytes, bits), rs1), StateOf(e, rs1, xbytes, bits), state.with_r(e, rs, rs1, xbytes, bits))))
      XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs1, xbytes, bits), e2)

def step.cmove(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  hc: CodeSpan(Xe.pure.bs(o => Ob.X.cmove(dst, src, o), Xe.pure.cmove(dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits), StateOf(e, Cmove.regs(rs, dst, src), xbytes, bits)):
  step.cmove.if(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), e, rs, xbytes, bits, dst, src, {==}, hd, hs, cs, hc)

# X.imm64(dst, lo, hi): 10-byte movabs dst, imm64
def step.imm64(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +lo: U32, +hi: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  hc: CodeSpan(Xe.pure.bs(o => Ob.X.imm64(dst, lo, hi, o), Xe.pure.imm64(dst, lo, hi)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), dst, H.W64(hi, lo)), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(10n)))
  +rs2 = XE.Regs.set(rs1, dst, H.W64(hi, lo))
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst))),
    Con{Sd.Byte.from_u32(U32.add(184, Ob.Reg.lo(dst))), Ob.Four(lo, Ob.Four(hi, Nil{}))},
    5n, 10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{dst}, H.W64(hi, lo)}, {==}, cs, hc,
    +tail => Dc.decode.imm64(dst, hd, lo, hi, tail))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xbytes))},
      XE.Step.next{StateOf(e, rs2, xbytes, bits)},
      es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xbytes)), StateOf(e, rs2, xbytes, bits), state.with_rm(e, rs, rs2, xbytes, xbytes, bits)))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

# X.ud2(): 1-step trap
def step.ud2(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  hc: CodeSpan(Xe.pure.bs(o => Ob.X.ud2(o), Xe.pure.ud2()), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.trap{} : XE.Step}:
  step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(15), [Sd.Byte.from_u32(11)], 13n, 2n, XS.Instr.ud2{}, {==}, cs, hc, +tail => {==})

# 3B. Optional-REX & remaining register micro-primitives
# ------------------------------------------------------

def step.of_rex_opt.if(eq: Bool, +e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +r: U32, +x: U32, +b: U32, +heq: {U32.is_eq(Ob.Rex(0, r, x, b), 64) == eq : Bool},
  +b0: Word(8n), +rest: Bs(), +r_no: Nat, +r_yes: Nat, +len_tail: Nat, +ins: XS.Instr,
  e15_no: {Nat.add(1n+List.length(&2, Word(8n), rest), r_no) == 15n : Nat},
  e15_yes: {Nat.add(1n+(1n+List.length(&2, Word(8n), rest)), r_yes) == 15n : Nat},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(r, x, b, o), Xe.pure.rex_opt(r, x, b)), Con{b0, rest}),
         Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)),
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Dc.Rex.opt.put(r, x, b, Con{b0, List.append(&2, Word(8n), rest, tail)})) ==
    Some{XD.Decoded{Nat.add(Dc.Rex.opt.len(r, x, b), len_tail), ins}} : Maybe<&2, XD.Decoded>}) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) ==
   XE.Exec.instr(ins, StateOf(e, rs, xbytes, bits),
     XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(r, x, b), len_tail)))),
     Env.mem(e, xbytes), bits) : XE.Step}:
  match eq:
    case True{}:
      +v = Ob.Rex(0, r, x, b)
      +hc0: CodeSpan(Con{b0, rest}, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)) =
        (%heq : CodeSpan(K.app(Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => o1, o1 => Ob.Out.byte(v, o1), o),
           Xe.pure.if(_, o1 => o1, o1 => Ob.Out.byte(v, o1), Xe.pure.id(), Xe.pure.byte(v))), Con{b0, rest}),
           Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)); hc)
      %Equal.sym(Bool, U32.is_eq(v, 64), True{}, heq) :
        {XE.Exec.step(StateOf(e, rs, xbytes, bits)) ==
         XE.Exec.instr(ins, StateOf(e, rs, xbytes, bits),
           XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Bool.pick(Nat, _, 0n, 1n), len_tail)))),
           Env.mem(e, xbytes), bits) : XE.Step}
      step.of(e, rs, xbytes, bits, b0, rest, r_no, len_tail, ins, e15_no, cs, hc0, +tail =>
        (%heq : {XD.Decode.bytes(Bool.pick(Bs(), _, Con{b0, List.append(&2, Word(8n), rest, tail)}, Con{Sd.Byte.from_u32(v), Con{b0, List.append(&2, Word(8n), rest, tail)}})) ==
           Some{XD.Decoded{Nat.add(Bool.pick(Nat, _, 0n, 1n), len_tail), ins}} : Maybe<&2, XD.Decoded>}; hdec(tail)))
    case False{}:
      +v = Ob.Rex(0, r, x, b)
      +hc1: CodeSpan(Con{Sd.Byte.from_u32(v), Con{b0, rest}}, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)) =
        (%heq : CodeSpan(K.app(Word(8n), Xe.pure.bs(o => Ob.If.out(_, o1 => o1, o1 => Ob.Out.byte(v, o1), o),
           Xe.pure.if(_, o1 => o1, o1 => Ob.Out.byte(v, o1), Xe.pure.id(), Xe.pure.byte(v))), Con{b0, rest}),
           Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)); hc)
      %Equal.sym(Bool, U32.is_eq(v, 64), False{}, heq) :
        {XE.Exec.step(StateOf(e, rs, xbytes, bits)) ==
         XE.Exec.instr(ins, StateOf(e, rs, xbytes, bits),
           XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Bool.pick(Nat, _, 0n, 1n), len_tail)))),
           Env.mem(e, xbytes), bits) : XE.Step}
      step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(v), Con{b0, rest}, r_yes, 1n+len_tail, ins, e15_yes, cs, hc1, +tail =>
        (%heq : {XD.Decode.bytes(Bool.pick(Bs(), _, Con{b0, List.append(&2, Word(8n), rest, tail)}, Con{Sd.Byte.from_u32(v), Con{b0, List.append(&2, Word(8n), rest, tail)}})) ==
           Some{XD.Decoded{Nat.add(Bool.pick(Nat, _, 0n, 1n), len_tail), ins}} : Maybe<&2, XD.Decoded>}; hdec(tail)))

def step.of_rex_opt(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +r: U32, +x: U32, +b: U32,
  +b0: Word(8n), +rest: Bs(), +r_no: Nat, +r_yes: Nat, +len_tail: Nat, +ins: XS.Instr,
  e15_no: {Nat.add(1n+List.length(&2, Word(8n), rest), r_no) == 15n : Nat},
  e15_yes: {Nat.add(1n+(1n+List.length(&2, Word(8n), rest)), r_yes) == 15n : Nat},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(K.app(Word(8n), Xe.pure.bs(o => Ob.Rex.opt(r, x, b, o), Xe.pure.rex_opt(r, x, b)), Con{b0, rest}),
         Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)),
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Dc.Rex.opt.put(r, x, b, Con{b0, List.append(&2, Word(8n), rest, tail)})) ==
    Some{XD.Decoded{Nat.add(Dc.Rex.opt.len(r, x, b), len_tail), ins}} : Maybe<&2, XD.Decoded>}) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) ==
   XE.Exec.instr(ins, StateOf(e, rs, xbytes, bits),
     XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(r, x, b), len_tail)))),
     Env.mem(e, xbytes), bits) : XE.Step}:
  step.of_rex_opt.if(U32.is_eq(Ob.Rex(0, r, x, b), 64), e, rs, xbytes, bits, r, x, b, {==},
    b0, rest, r_no, r_yes, len_tail, ins, e15_no, e15_yes, cs, hc, hdec)

# X.rr32(op, dst, src): 32-bit ALU
def step.rr32.alu(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +op: U32, +aop: XS.AluOp, +dst: U32, +src: U32,
  hop: @pre: Nat -> @rex: XD.Rex -> @bs: Bs() -> {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Dc.Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +hnr: {Bool.and(U32.is_ge(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 64), U32.is_le(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 79)) == False{} : Bool},
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.rr32(op, dst, src, o), Xe.pure.rr32(op, dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) ==
   XE.Alu.apply(StateOf(e, rs, xbytes, bits),
     XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n)))),
     Env.mem(e, xbytes), XS.Width.w32{}, XS.Op.reg{dst},
     XE.Alu.eval32(aop, XE.Regs.get(rs, dst), XE.Regs.get(rs, src))) : XE.Step}:
  +rip = XE.Regs.rip(rs)
  +len = Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(len)))
  +es = step.of_rex_opt(e, rs, xbytes, bits, Ob.Reg.hi(src), 0, Ob.Reg.hi(dst),
    Sd.Byte.from_u32(op), [Sd.Byte.from_u32(Ob.ModRM(3, src, dst))], 13n, 12n, 2n,
    XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{dst}, XS.Op.reg{src}}, {==}, {==}, cs,
    (%Xe.pure.bs.then(o => Ob.Rex.opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o),
       o => Ob.Out.byte(Ob.ModRM(3, src, dst), Ob.Out.byte(op, o)),
       Xe.pure.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)),
       Xe.pure.then(o => Ob.Out.byte(op, o), o => Ob.Out.byte(Ob.ModRM(3, src, dst), o), Xe.pure.byte(op), Xe.pure.byte(Ob.ModRM(3, src, dst)))) :
       CodeSpan(_, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip); hc),
    +tail => Dc.decode.rr32.alu(op, aop, hop, hnr, dst, src, hd, hs, tail))
  +ed: {XW.U64.lo32(XW.U64.zext32(XE.Regs.get(rs1, dst))) == XW.U64.lo32(XE.Regs.get(rs, dst)) : Word(32n)} =
    Equal.trans(Word(32n), XW.U64.lo32(XW.U64.zext32(XE.Regs.get(rs1, dst))), XW.U64.lo32(XE.Regs.get(rs1, dst)), XW.U64.lo32(XE.Regs.get(rs, dst)),
      lo32.zext32(XE.Regs.get(rs1, dst)),
      Equal.cong(Word(64n), Word(32n), z => XW.U64.lo32(z), XE.Regs.get(rs1, dst), XE.Regs.get(rs, dst),
        St.regs.get.set_rip(rs, dst, Word.add(64n, rip, XW.U64.from_nat(len)))))
  +esrc: {XW.U64.lo32(XW.U64.zext32(XE.Regs.get(rs1, src))) == XW.U64.lo32(XE.Regs.get(rs, src)) : Word(32n)} =
    Equal.trans(Word(32n), XW.U64.lo32(XW.U64.zext32(XE.Regs.get(rs1, src))), XW.U64.lo32(XE.Regs.get(rs1, src)), XW.U64.lo32(XE.Regs.get(rs, src)),
      lo32.zext32(XE.Regs.get(rs1, src)),
      Equal.cong(Word(64n), Word(32n), z => XW.U64.lo32(z), XE.Regs.get(rs1, src), XE.Regs.get(rs, src),
        St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(len)))))
  %ed : {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Alu.apply(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w32{}, XS.Op.reg{dst}, XE.Alu.eval32.go(aop, _, XW.U64.lo32(XE.Regs.get(rs, src)))) : XE.Step}
  %esrc : {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Alu.apply(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w32{}, XS.Op.reg{dst}, XE.Alu.eval32.go(aop, XW.U64.lo32(XW.U64.zext32(XE.Regs.get(rs1, dst))), _)) : XE.Step}
  es

# X.mov32(dst, src)
def zext32.idem(+w: Word(64n)) -> {XW.U64.zext32(XW.U64.zext32(w)) == XW.U64.zext32(w) : Word(64n)}:
  Equal.cong(Word(32n), Word(64n), z => Sd.Word.pad(32n, 32n, z), XW.U64.lo32(XW.U64.zext32(w)), XW.U64.lo32(w), lo32.zext32(w))

def step.mov32(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.mov32(dst, src, o), Xe.pure.mov32(dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n)))), dst, XW.U64.zext32(XE.Regs.get(rs, src))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +len = Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(len)))
  +rs2 = XE.Regs.set(rs1, dst, XW.U64.zext32(XE.Regs.get(rs, src)))
  +es = step.of_rex_opt(e, rs, xbytes, bits, Ob.Reg.hi(src), 0, Ob.Reg.hi(dst),
    Sd.Byte.from_u32(137), [Sd.Byte.from_u32(Ob.ModRM(3, src, dst))], 13n, 12n, 2n,
    XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{dst}, XS.Op.reg{src}}, {==}, {==}, cs,
    (%Xe.pure.bs.then(o => Ob.Rex.opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o),
       o => Ob.Out.byte(Ob.ModRM(3, src, dst), Ob.Out.byte(137, o)),
       Xe.pure.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)),
       Xe.pure.then(o => Ob.Out.byte(137, o), o => Ob.Out.byte(Ob.ModRM(3, src, dst), o), Xe.pure.byte(137), Xe.pure.byte(Ob.ModRM(3, src, dst)))) :
       CodeSpan(_, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip); hc),
    +tail => Dc.decode.rr32.mov(dst, src, hd, hs, tail))
  +ez: {XW.U64.zext32(XW.U64.zext32(XE.Regs.get(rs1, src))) == XW.U64.zext32(XE.Regs.get(rs, src)) : Word(64n)} =
    Equal.trans(Word(64n), XW.U64.zext32(XW.U64.zext32(XE.Regs.get(rs1, src))), XW.U64.zext32(XE.Regs.get(rs1, src)), XW.U64.zext32(XE.Regs.get(rs, src)),
      zext32.idem(XE.Regs.get(rs1, src)),
      Equal.cong(Word(64n), Word(64n), z => XW.U64.zext32(z), XE.Regs.get(rs1, src), XE.Regs.get(rs, src),
        St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(len)))))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, XW.U64.zext32(XW.U64.zext32(XE.Regs.get(rs1, src)))), Env.mem(e, xbytes))},
      XE.Step.next{StateOf(e, rs2, xbytes, bits)},
      es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, XW.U64.zext32(XW.U64.zext32(XE.Regs.get(rs1, src)))), Env.mem(e, xbytes)),
        StateOf(e, rs2, xbytes, bits),
        (%Equal.sym(Word(64n), XW.U64.zext32(XW.U64.zext32(XE.Regs.get(rs1, src))), XW.U64.zext32(XE.Regs.get(rs, src)), ez) :
          {XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, _), Env.mem(e, xbytes)) == StateOf(e, rs2, xbytes, bits) : XE.State};
         state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

# X.imul32(dst, src)
def step.imul32.fb(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.imul32(dst, src, o), Xe.pure.imul32(dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)),
  fb: XW.Flags & List<&2, Bool>, efb: {XW.Bits.flags(bits) == fb : XW.Flags & List<&2, Bool>}) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
      StateOf(e, XE.Regs.set_flags(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), 3n)))),
        dst, XW.U64.zext32(Word.mul(64n, XE.Regs.get(rs, dst), XW.U64.zext32(XE.Regs.get(rs, src))))), fl), xbytes, bits2))>>:
  (+fl, +bits2) = fb
  +rip = XE.Regs.rip(rs)
  +len = Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), 3n)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(len)))
  +rs2 = XE.Regs.set_flags(XE.Regs.set(rs1, dst, XW.U64.zext32(Word.mul(64n, XE.Regs.get(rs, dst), XW.U64.zext32(XE.Regs.get(rs, src))))), fl)
  +es = step.of_rex_opt(e, rs, xbytes, bits, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src),
    Sd.Byte.from_u32(15), [Sd.Byte.from_u32(175), Sd.Byte.from_u32(Ob.ModRM(3, dst, src))], 12n, 11n, 3n,
    XS.Instr.imul2{XS.Width.w32{}, dst, XS.Op.reg{src}}, {==}, {==}, cs,
    (%Xe.pure.bs.then(o => Ob.Rex.opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), o),
       o => Ob.Out.byte(Ob.ModRM(3, dst, src), Ob.Out.byte(175, Ob.Out.byte(15, o))),
       Xe.pure.rex_opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)),
       Xe.pure.then(o => Ob.Out.byte(15, o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), Ob.Out.byte(175, o)),
         Xe.pure.byte(15), Xe.pure.then(o => Ob.Out.byte(175, o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), o), Xe.pure.byte(175), Xe.pure.byte(Ob.ModRM(3, dst, src))))) :
       CodeSpan(_, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip); hc),
    +tail => Dc.decode.imul32(dst, src, hd, hs, tail))
  +ef: {XE.Exec.imul.fb(StateOf(e, rs, xbytes, bits), rs1, XS.Width.w32{}, dst, Word.mul(64n, XE.Regs.get(rs1, dst), XW.U64.zext32(XE.Regs.get(rs1, src))), XW.Bits.flags(bits)) ==
        XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step} =
    (%Equal.sym(XW.Flags & List<&2, Bool>, XW.Bits.flags(bits), (fl, bits2), efb) :
      {XE.Exec.imul.fb(StateOf(e, rs, xbytes, bits), rs1, XS.Width.w32{}, dst, Word.mul(64n, XE.Regs.get(rs1, dst), XW.U64.zext32(XE.Regs.get(rs1, src))), _) == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, dst), XE.Regs.get(rs, dst), St.regs.get.set_rip(rs, dst, Word.add(64n, rip, XW.U64.from_nat(len)))) :
      {XE.Step.next{XE.State.with_rb(StateOf(e, rs, xbytes, bits), XE.Regs.set_flags(XE.Regs.set(rs1, dst, XW.U64.zext32(Word.mul(64n, _, XW.U64.zext32(XE.Regs.get(rs1, src))))), fl), bits2)} == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, src), XE.Regs.get(rs, src), St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(len)))) :
      {XE.Step.next{XE.State.with_rb(StateOf(e, rs, xbytes, bits), XE.Regs.set_flags(XE.Regs.set(rs1, dst, XW.U64.zext32(Word.mul(64n, XE.Regs.get(rs, dst), XW.U64.zext32(_)))), fl), bits2)} == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
       XE.State.with_rb(StateOf(e, rs, xbytes, bits), rs2, bits2), StateOf(e, rs2, xbytes, bits2),
       state.with_rb(e, rs, rs2, xbytes, bits, bits2)))
  (fl, (bits2, XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits2),
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.imul.fb(StateOf(e, rs, xbytes, bits), rs1, XS.Width.w32{}, dst, Word.mul(64n, XE.Regs.get(rs1, dst), XW.U64.zext32(XE.Regs.get(rs1, src))), XW.Bits.flags(bits)),
      XE.Step.next{StateOf(e, rs2, xbytes, bits2)}, es, ef))))

def step.imul32(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +src: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.imul32(dst, src, o), Xe.pure.imul32(dst, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
      StateOf(e, XE.Regs.set_flags(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), 3n)))),
        dst, XW.U64.zext32(Word.mul(64n, XE.Regs.get(rs, dst), XW.U64.zext32(XE.Regs.get(rs, src))))), fl), xbytes, bits2))>>:
  step.imul32.fb(e, rs, xbytes, bits, dst, src, hd, hs, cs, hc, XW.Bits.flags(bits), {==})

# X.setcc(cc, dst): 2 steps (setcc r11b; movzx dst32, r11b)
def setcc.r11(+old: Word(64n), +b: Bool) -> Word(64n):
  +mask = Word.sub(64n, XW.U64.zero(), XW.U64.of_u32(256))
  Word.or(64n, Word.and(64n, old, mask), XW.U64.of_u8(XW.U64.lo8(XE.Exec.setcc.byte(b))))

def and_false(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def setcc.lo8(old: Word(64n), b: Bool) ->
  {XW.U64.zext32(XW.U64.of_u8(XW.U64.lo8(setcc.r11(old, b)))) == XE.Exec.setcc.byte(b) : Word(64n)}:
  match old b:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, _}}}}}}}} False{}:
      %Equal.sym(Bool, Bool.and(a0, False{}), False{}, and_false(a0)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a1, False{}), False{}), WCon{Bool.or(Bool.and(a2, False{}), False{}), WCon{Bool.or(Bool.and(a3, False{}), False{}), WCon{Bool.or(Bool.and(a4, False{}), False{}), WCon{Bool.or(Bool.and(a5, False{}), False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a1, False{}), False{}, and_false(a1)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{False{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a2, False{}), False{}), WCon{Bool.or(Bool.and(a3, False{}), False{}), WCon{Bool.or(Bool.and(a4, False{}), False{}), WCon{Bool.or(Bool.and(a5, False{}), False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a2, False{}), False{}, and_false(a2)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{False{}, WCon{False{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a3, False{}), False{}), WCon{Bool.or(Bool.and(a4, False{}), False{}), WCon{Bool.or(Bool.and(a5, False{}), False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a3, False{}), False{}, and_false(a3)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a4, False{}), False{}), WCon{Bool.or(Bool.and(a5, False{}), False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a4, False{}), False{}, and_false(a4)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a5, False{}), False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a5, False{}), False{}, and_false(a5)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a6, False{}), False{}, and_false(a6)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a7, False{}), False{}, and_false(a7)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.or(_, False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(False{}) : Word(64n)}
      {==}
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, _}}}}}}}} True{}:
      %Equal.sym(Bool, Bool.and(a0, False{}), False{}, and_false(a0)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{Bool.or(_, True{}), WCon{Bool.or(Bool.and(a1, False{}), False{}), WCon{Bool.or(Bool.and(a2, False{}), False{}), WCon{Bool.or(Bool.and(a3, False{}), False{}), WCon{Bool.or(Bool.and(a4, False{}), False{}), WCon{Bool.or(Bool.and(a5, False{}), False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a1, False{}), False{}, and_false(a1)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{True{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a2, False{}), False{}), WCon{Bool.or(Bool.and(a3, False{}), False{}), WCon{Bool.or(Bool.and(a4, False{}), False{}), WCon{Bool.or(Bool.and(a5, False{}), False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a2, False{}), False{}, and_false(a2)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{True{}, WCon{False{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a3, False{}), False{}), WCon{Bool.or(Bool.and(a4, False{}), False{}), WCon{Bool.or(Bool.and(a5, False{}), False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a3, False{}), False{}, and_false(a3)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{True{}, WCon{False{}, WCon{False{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a4, False{}), False{}), WCon{Bool.or(Bool.and(a5, False{}), False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a4, False{}), False{}, and_false(a4)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a5, False{}), False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a5, False{}), False{}, and_false(a5)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a6, False{}), False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a6, False{}), False{}, and_false(a6)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(a7, False{}), False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(a7, False{}), False{}, and_false(a7)) :
        {XW.U64.zext32(XW.U64.of_u8(WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.or(_, False{}), WNil{}}}}}}}}})) == XE.Exec.setcc.byte(True{}) : Word(64n)}
      {==}

def regs.rip.set_rip(rs: XE.Regs, +v: Word(64n)) -> {XE.Regs.rip(XE.Regs.set_rip(rs, v)) == v : Word(64n)}:
  match rs:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def step.setcc(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +cc: U32, +cond: XW.Cond, +dst: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hcc: @+tail: Bs() -> {XD.Decode.bytes(Con{Sd.Byte.from_u32(65), Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(cc), Con{Sd.Byte.from_u32(195), tail}}}}) ==
    Some{XD.Decoded{4n, XS.Instr.setcc{cond, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.setcc(cc, dst, o), Xe.pure.setcc(cc, dst)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(2n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))),
      11, setcc.r11(XE.Regs.get(rs, 11), XW.Cond.holds(cond, XE.Regs.flags(rs)))),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(8n))),
      dst, XE.Exec.setcc.byte(XW.Cond.holds(cond, XE.Regs.flags(rs)))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +b = XW.Cond.holds(cond, XE.Regs.flags(rs))
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(4n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +r11v = setcc.r11(XE.Regs.get(rs, 11), b)
  +rs2 = XE.Regs.set(rs1, 11, r11v)
  +rip2 = Word.add(64n, rip, XW.U64.from_nat(8n))
  +rs3 = XE.Regs.set_rip(rs2, rip2)
  +rs4 = XE.Regs.set(rs3, dst, XE.Exec.setcc.byte(b))
  +bs1: Bs() = [Sd.Byte.from_u32(65), Sd.Byte.from_u32(15), Sd.Byte.from_u32(cc), Sd.Byte.from_u32(195)]
  +bs2: Bs() = [Sd.Byte.from_u32(Ob.Rex(0, Ob.Reg.hi(dst), 0, 1)), Sd.Byte.from_u32(15), Sd.Byte.from_u32(182), Sd.Byte.from_u32(Ob.ModRM(3, dst, 3))]
  +hc1 = code_span.l(bs1, bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip, hc)
  +hc2 = code_span.r(bs1, bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip, hc)
  # Step 1: setcc r11b
  +es1 = step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(65), [Sd.Byte.from_u32(15), Sd.Byte.from_u32(cc), Sd.Byte.from_u32(195)],
    11n, 4n, XS.Instr.setcc{cond, XS.Op.reg{11}}, {==}, cs, hc1, hcc)
  +ef1: {XE.Regs.set_w(rs1, XS.Width.w8{}, 11, XE.Exec.setcc.byte(XW.Cond.holds(cond, XE.Regs.flags(rs1)))) == rs2 : XE.Regs} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, rip1)) :
      {XE.Regs.set(rs1, 11, setcc.r11(_, XW.Cond.holds(cond, XE.Regs.flags(rs1)))) == rs2 : XE.Regs};
     %Equal.sym(XW.Flags, XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)) :
      {XE.Regs.set(rs1, 11, setcc.r11(XE.Regs.get(rs, 11), XW.Cond.holds(cond, _))) == rs2 : XE.Regs};
     {==})
  +step1: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set_w(rs1, XS.Width.w8{}, 11, XE.Exec.setcc.byte(XW.Cond.holds(cond, XE.Regs.flags(rs1)))), Env.mem(e, xbytes))},
      XE.Step.next{StateOf(e, rs2, xbytes, bits)},
      es1,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set_w(rs1, XS.Width.w8{}, 11, XE.Exec.setcc.byte(XW.Cond.holds(cond, XE.Regs.flags(rs1)))), Env.mem(e, xbytes)),
        StateOf(e, rs2, xbytes, bits),
        (%Equal.sym(XE.Regs, XE.Regs.set_w(rs1, XS.Width.w8{}, 11, XE.Exec.setcc.byte(XW.Cond.holds(cond, XE.Regs.flags(rs1)))), rs2, ef1) :
          {XE.State.with_rm(StateOf(e, rs, xbytes, bits), _, Env.mem(e, xbytes)) == StateOf(e, rs2, xbytes, bits) : XE.State};
         state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
  # Step 2: movzx dst32, r11b
  +erip2: {XE.Regs.rip(rs2) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs1), rip1,
      St.regs.rip.set(rs1, 11, r11v, {==}), regs.rip.set_rip(rs, rip1))
  +hc2_r: CodeSpan(bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip1, erip2) : CodeSpan(bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), _); hc2)
  +es2 = step.of(e, rs2, xbytes, bits, Sd.Byte.from_u32(Ob.Rex(0, Ob.Reg.hi(dst), 0, 1)),
    [Sd.Byte.from_u32(15), Sd.Byte.from_u32(182), Sd.Byte.from_u32(Ob.ModRM(3, dst, 3))],
    11n, 4n, XS.Instr.movzx8{XS.Width.w32{}, dst, XS.Op.reg{11}}, {==}, cs, hc2_r,
    +tail => Dc.decode.movzx8.r11(dst, hd, tail))
  +erip_add: {Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(4n)) == rip2 : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(4n)), Word.add(64n, rip1, XW.U64.from_nat(4n)), rip2,
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(4n)), XE.Regs.rip(rs2), rip1, erip2),
      add.rip.assoc(rip, 4n, 4n))
  +rs3_raw = XE.Regs.set_rip(rs2, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(4n)))
  +ers3: {rs3_raw == rs3 : XE.Regs} =
    Equal.cong(Word(64n), XE.Regs, z => XE.Regs.set_rip(rs2, z), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(4n)), rip2, erip_add)
  +eg11: {XE.Regs.get(rs3_raw, 11) == r11v : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3_raw, 11), XE.Regs.get(rs2, 11), r11v,
      St.regs.get.set_rip(rs2, 11, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(4n))),
      St.regs.get.set.eq(rs1, 11, r11v, {==}))
  +ev: {XW.U64.zext32(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs3_raw, 11)))) == XE.Exec.setcc.byte(b) : Word(64n)} =
    Equal.trans(Word(64n), XW.U64.zext32(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs3_raw, 11)))),
      XW.U64.zext32(XW.U64.of_u8(XW.U64.lo8(r11v))), XE.Exec.setcc.byte(b),
      Equal.cong(Word(64n), Word(64n), z => XW.U64.zext32(XW.U64.of_u8(XW.U64.lo8(z))), XE.Regs.get(rs3_raw, 11), r11v, eg11),
      setcc.lo8(XE.Regs.get(rs, 11), b))
  +step2: {XE.Exec.step(StateOf(e, rs2, xbytes, bits)) == XE.Step.next{StateOf(e, rs4, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs2, xbytes, bits)),
      XE.Step.next{XE.State.with_r(StateOf(e, rs2, xbytes, bits), XE.Regs.set(rs3_raw, dst, XW.U64.zext32(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs3_raw, 11))))))},
      XE.Step.next{StateOf(e, rs4, xbytes, bits)},
      es2,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_r(StateOf(e, rs2, xbytes, bits), XE.Regs.set(rs3_raw, dst, XW.U64.zext32(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs3_raw, 11)))))),
        StateOf(e, rs4, xbytes, bits),
        (%Equal.sym(Word(64n), XW.U64.zext32(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs3_raw, 11)))), XE.Exec.setcc.byte(b), ev) :
          {XE.State.with_r(StateOf(e, rs2, xbytes, bits), XE.Regs.set(rs3_raw, dst, _)) == StateOf(e, rs4, xbytes, bits) : XE.State};
         %Equal.sym(XE.Regs, rs3_raw, rs3, ers3) :
          {XE.State.with_r(StateOf(e, rs2, xbytes, bits), XE.Regs.set(_, dst, XE.Exec.setcc.byte(b))) == StateOf(e, rs4, xbytes, bits) : XE.State};
         state.with_r(e, rs2, rs4, xbytes, bits))))
  XSt.steps.trans(1n, 1n, StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), StateOf(e, rs4, xbytes, bits),
    XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), step1),
    XSt.steps.one(StateOf(e, rs2, xbytes, bits), StateOf(e, rs4, xbytes, bits), step2))

# X.div64(src): unsigned 128/64 divide rdx:rax by src
def step.div64.ok.fb(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +src: U32, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +q: Word(64n), +rem: Word(64n),
  hdiv: {XW.U64.div_u128(XE.Regs.get(rs, 2), XE.Regs.get(rs, 0), XE.Regs.get(rs, src)) == Some{XW.DivRes{q, rem}} : Maybe<&2, XW.DivRes>},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.div64(src, o), Xe.pure.div64(src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)),
  fb: XW.Flags & List<&2, Bool>, efb: {XW.Bits.flags(bits) == fb : XW.Flags & List<&2, Bool>}) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
      StateOf(e, XE.Regs.set_flags(XE.Regs.set(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), 0, q), 2, rem), fl), xbytes, bits2))>>:
  (+fl, +bits2) = fb
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(3n)))
  +rs2 = XE.Regs.set_flags(XE.Regs.set(XE.Regs.set(rs1, 0, q), 2, rem), fl)
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 0, 0, Ob.Reg.hi(src))),
    [Sd.Byte.from_u32(247), Sd.Byte.from_u32(Ob.ModRM(3, 6, src))],
    12n, 3n, XS.Instr.div{False{}, XS.Op.reg{src}}, {==}, cs, hc,
    +tail => Dc.decode.div64(src, hs, tail))
  +hd1: {XW.U64.div_u128(XE.Regs.get(rs1, 2), XE.Regs.get(rs1, 0), XE.Regs.get(rs1, src)) == Some{XW.DivRes{q, rem}} : Maybe<&2, XW.DivRes>} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, 2), XE.Regs.get(rs, 2), St.regs.get.set_rip(rs, 2, Word.add(64n, rip, XW.U64.from_nat(3n)))) :
      {XW.U64.div_u128(_, XE.Regs.get(rs1, 0), XE.Regs.get(rs1, src)) == Some{XW.DivRes{q, rem}} : Maybe<&2, XW.DivRes>};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, 0), XE.Regs.get(rs, 0), St.regs.get.set_rip(rs, 0, Word.add(64n, rip, XW.U64.from_nat(3n)))) :
      {XW.U64.div_u128(XE.Regs.get(rs, 2), _, XE.Regs.get(rs1, src)) == Some{XW.DivRes{q, rem}} : Maybe<&2, XW.DivRes>};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, src), XE.Regs.get(rs, src), St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(3n)))) :
      {XW.U64.div_u128(XE.Regs.get(rs, 2), XE.Regs.get(rs, 0), _) == Some{XW.DivRes{q, rem}} : Maybe<&2, XW.DivRes>};
     hdiv)
  +ef: {XE.Exec.div.res(StateOf(e, rs, xbytes, bits), rs1, bits, XW.U64.div_u128(XE.Regs.get(rs1, 2), XE.Regs.get(rs1, 0), XE.Regs.get(rs1, src))) ==
        XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step} =
    (%Equal.sym(Maybe<&2, XW.DivRes>, XW.U64.div_u128(XE.Regs.get(rs1, 2), XE.Regs.get(rs1, 0), XE.Regs.get(rs1, src)), Some{XW.DivRes{q, rem}}, hd1) :
      {XE.Exec.div.res(StateOf(e, rs, xbytes, bits), rs1, bits, _) == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     %Equal.sym(XW.Flags & List<&2, Bool>, XW.Bits.flags(bits), (fl, bits2), efb) :
      {XE.Exec.div.fb(StateOf(e, rs, xbytes, bits), rs1, q, rem, _) == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rb(StateOf(e, rs, xbytes, bits), rs2, bits2), StateOf(e, rs2, xbytes, bits2), state.with_rb(e, rs, rs2, xbytes, bits, bits2)))
  (fl, (bits2, XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits2),
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.div.res(StateOf(e, rs, xbytes, bits), rs1, bits, XW.U64.div_u128(XE.Regs.get(rs1, 2), XE.Regs.get(rs1, 0), XE.Regs.get(rs1, src))),
      XE.Step.next{StateOf(e, rs2, xbytes, bits2)}, es, ef))))

def step.div64.ok(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +src: U32, hs: {U32.is_lt(src, 16) == True{} : Bool},
  +q: Word(64n), +rem: Word(64n),
  hdiv: {XW.U64.div_u128(XE.Regs.get(rs, 2), XE.Regs.get(rs, 0), XE.Regs.get(rs, src)) == Some{XW.DivRes{q, rem}} : Maybe<&2, XW.DivRes>},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.div64(src, o), Xe.pure.div64(src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
      StateOf(e, XE.Regs.set_flags(XE.Regs.set(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), 0, q), 2, rem), fl), xbytes, bits2))>>:
  step.div64.ok.fb(e, rs, xbytes, bits, src, hs, q, rem, hdiv, cs, hc, XW.Bits.flags(bits), {==})

def step.div64.trap(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +src: U32, hs: {U32.is_lt(src, 16) == True{} : Bool},
  hdiv: {XW.U64.div_u128(XE.Regs.get(rs, 2), XE.Regs.get(rs, 0), XE.Regs.get(rs, src)) == None{} : Maybe<&2, XW.DivRes>},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.div64(src, o), Xe.pure.div64(src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.trap{} : XE.Step}:
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(3n)))
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 0, 0, Ob.Reg.hi(src))),
    [Sd.Byte.from_u32(247), Sd.Byte.from_u32(Ob.ModRM(3, 6, src))],
    12n, 3n, XS.Instr.div{False{}, XS.Op.reg{src}}, {==}, cs, hc,
    +tail => Dc.decode.div64(src, hs, tail))
  +hd1: {XW.U64.div_u128(XE.Regs.get(rs1, 2), XE.Regs.get(rs1, 0), XE.Regs.get(rs1, src)) == None{} : Maybe<&2, XW.DivRes>} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, 2), XE.Regs.get(rs, 2), St.regs.get.set_rip(rs, 2, Word.add(64n, rip, XW.U64.from_nat(3n)))) :
      {XW.U64.div_u128(_, XE.Regs.get(rs1, 0), XE.Regs.get(rs1, src)) == None{} : Maybe<&2, XW.DivRes>};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, 0), XE.Regs.get(rs, 0), St.regs.get.set_rip(rs, 0, Word.add(64n, rip, XW.U64.from_nat(3n)))) :
      {XW.U64.div_u128(XE.Regs.get(rs, 2), _, XE.Regs.get(rs1, src)) == None{} : Maybe<&2, XW.DivRes>};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, src), XE.Regs.get(rs, src), St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(3n)))) :
      {XW.U64.div_u128(XE.Regs.get(rs, 2), XE.Regs.get(rs, 0), _) == None{} : Maybe<&2, XW.DivRes>};
     hdiv)
  Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
    XE.Exec.div.res(StateOf(e, rs, xbytes, bits), rs1, bits, XW.U64.div_u128(XE.Regs.get(rs1, 2), XE.Regs.get(rs1, 0), XE.Regs.get(rs1, src))),
    XE.Step.trap{}, es,
    (%Equal.sym(Maybe<&2, XW.DivRes>, XW.U64.div_u128(XE.Regs.get(rs1, 2), XE.Regs.get(rs1, 0), XE.Regs.get(rs1, src)), None{}, hd1) :
      {XE.Exec.div.res(StateOf(e, rs, xbytes, bits), rs1, bits, _) == XE.Step.trap{} : XE.Step}; {==}))

# X.shift64 / X.shift32
def state.with_rmb(e: Env, +rs: XE.Regs, +rs2: XE.Regs, +xbytes: XM.Bytes, +xbytes2: XM.Bytes, +bits: List<&2, Bool>, +bits2: List<&2, Bool>) ->
  {XE.State.with_rmb(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xbytes2), bits2) == StateOf(e, rs2, xbytes2, bits2) : XE.State}:
  match e:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def step.shift64.fb(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ext: U32, +sop: XS.ShiftOp, he: {XD.Shift.of(ext) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +e0: Bool, +e1: Bool, +e2: Bool, +ee: {ext == Dc.Reg4(e0, e1, e2, False{}) : U32},
  +dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.shift64(ext, dst, o), Xe.pure.shift64(ext, dst)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)),
  fb: XW.Flags & List<&2, Bool>, efb: {XW.Bits.flags(bits) == fb : XW.Flags & List<&2, Bool>}) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
      StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), fl),
        dst, XE.Exec.shift.eval(XS.Width.w64{}, sop, XE.Regs.get(rs, dst), XE.Regs.get(rs, 1))), xbytes, bits2))>>:
  (+fl, +bits2) = fb
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(3n)))
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, fl), dst, XE.Exec.shift.eval(XS.Width.w64{}, sop, XE.Regs.get(rs, dst), XE.Regs.get(rs, 1)))
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst))),
    [Sd.Byte.from_u32(211), Sd.Byte.from_u32(Ob.ModRM(3, ext, dst))],
    12n, 3n, XS.Instr.shift_cl{XS.Width.w64{}, sop, XS.Op.reg{dst}}, {==}, cs, hc,
    +tail => Dc.decode.shift64(ext, sop, he, e0, e1, e2, ee, dst, hd, tail))
  +ef: {XE.Exec.shift.fb(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst},
          XE.Exec.shift.eval(XS.Width.w64{}, sop, XE.Regs.get(rs1, dst), XE.Regs.get(rs1, 1)), XW.Bits.flags(bits)) ==
        XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step} =
    (%Equal.sym(XW.Flags & List<&2, Bool>, XW.Bits.flags(bits), (fl, bits2), efb) :
      {XE.Exec.shift.fb(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst},
         XE.Exec.shift.eval(XS.Width.w64{}, sop, XE.Regs.get(rs1, dst), XE.Regs.get(rs1, 1)), _) == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, dst), XE.Regs.get(rs, dst), St.regs.get.set_rip(rs, dst, Word.add(64n, rip, XW.U64.from_nat(3n)))) :
      {XE.Step.next{XE.State.with_rmb(StateOf(e, rs, xbytes, bits), XE.Regs.set(XE.Regs.set_flags(rs1, fl), dst, XE.Exec.shift.eval(XS.Width.w64{}, sop, _, XE.Regs.get(rs1, 1))), Env.mem(e, xbytes), bits2)} == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, 1), XE.Regs.get(rs, 1), St.regs.get.set_rip(rs, 1, Word.add(64n, rip, XW.U64.from_nat(3n)))) :
      {XE.Step.next{XE.State.with_rmb(StateOf(e, rs, xbytes, bits), XE.Regs.set(XE.Regs.set_flags(rs1, fl), dst, XE.Exec.shift.eval(XS.Width.w64{}, sop, XE.Regs.get(rs, dst), _)), Env.mem(e, xbytes), bits2)} == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
       XE.State.with_rmb(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xbytes), bits2), StateOf(e, rs2, xbytes, bits2),
       state.with_rmb(e, rs, rs2, xbytes, xbytes, bits, bits2)))
  (fl, (bits2, XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits2),
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.shift.fb(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst},
        XE.Exec.shift.eval(XS.Width.w64{}, sop, XE.Regs.get(rs1, dst), XE.Regs.get(rs1, 1)), XW.Bits.flags(bits)),
      XE.Step.next{StateOf(e, rs2, xbytes, bits2)}, es, ef))))

def step.shift64(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ext: U32, +sop: XS.ShiftOp, he: {XD.Shift.of(ext) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +e0: Bool, +e1: Bool, +e2: Bool, +ee: {ext == Dc.Reg4(e0, e1, e2, False{}) : U32},
  +dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.shift64(ext, dst, o), Xe.pure.shift64(ext, dst)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
      StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), fl),
        dst, XE.Exec.shift.eval(XS.Width.w64{}, sop, XE.Regs.get(rs, dst), XE.Regs.get(rs, 1))), xbytes, bits2))>>:
  step.shift64.fb(e, rs, xbytes, bits, ext, sop, he, e0, e1, e2, ee, dst, hd, cs, hc, XW.Bits.flags(bits), {==})

def step.shift32.fb(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ext: U32, +sop: XS.ShiftOp, he: {XD.Shift.of(ext) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +e0: Bool, +e1: Bool, +e2: Bool, +ee: {ext == Dc.Reg4(e0, e1, e2, False{}) : U32},
  +dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.shift32(ext, dst, o), Xe.pure.shift32(ext, dst)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)),
  fb: XW.Flags & List<&2, Bool>, efb: {XW.Bits.flags(bits) == fb : XW.Flags & List<&2, Bool>}) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
      StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 2n)))), fl),
        dst, XW.U64.zext32(XE.Exec.shift.eval(XS.Width.w32{}, sop, XW.U64.zext32(XE.Regs.get(rs, dst)), XE.Regs.get(rs, 1)))), xbytes, bits2))>>:
  (+fl, +bits2) = fb
  +rip = XE.Regs.rip(rs)
  +len = Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 2n)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(len)))
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, fl), dst, XW.U64.zext32(XE.Exec.shift.eval(XS.Width.w32{}, sop, XW.U64.zext32(XE.Regs.get(rs, dst)), XE.Regs.get(rs, 1))))
  +es = step.of_rex_opt(e, rs, xbytes, bits, 0, 0, Ob.Reg.hi(dst),
    Sd.Byte.from_u32(211), [Sd.Byte.from_u32(Ob.ModRM(3, ext, dst))], 13n, 12n, 2n,
    XS.Instr.shift_cl{XS.Width.w32{}, sop, XS.Op.reg{dst}}, {==}, {==}, cs,
    (%Xe.pure.bs.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o),
       o => Ob.Out.byte(Ob.ModRM(3, ext, dst), Ob.Out.byte(211, o)),
       Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst)),
       Xe.pure.then(o => Ob.Out.byte(211, o), o => Ob.Out.byte(Ob.ModRM(3, ext, dst), o), Xe.pure.byte(211), Xe.pure.byte(Ob.ModRM(3, ext, dst)))) :
       CodeSpan(_, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip); hc),
    +tail => Dc.decode.shift32(ext, sop, he, e0, e1, e2, ee, dst, hd, tail))
  +ef: {XE.Exec.shift.fb(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w32{}, XS.Op.reg{dst},
          XE.Exec.shift.eval(XS.Width.w32{}, sop, XW.U64.zext32(XE.Regs.get(rs1, dst)), XE.Regs.get(rs1, 1)), XW.Bits.flags(bits)) ==
        XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step} =
    (%Equal.sym(XW.Flags & List<&2, Bool>, XW.Bits.flags(bits), (fl, bits2), efb) :
      {XE.Exec.shift.fb(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w32{}, XS.Op.reg{dst},
         XE.Exec.shift.eval(XS.Width.w32{}, sop, XW.U64.zext32(XE.Regs.get(rs1, dst)), XE.Regs.get(rs1, 1)), _) == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, dst), XE.Regs.get(rs, dst), St.regs.get.set_rip(rs, dst, Word.add(64n, rip, XW.U64.from_nat(len)))) :
      {XE.Step.next{XE.State.with_rmb(StateOf(e, rs, xbytes, bits), XE.Regs.set(XE.Regs.set_flags(rs1, fl), dst, XW.U64.zext32(XE.Exec.shift.eval(XS.Width.w32{}, sop, XW.U64.zext32(_), XE.Regs.get(rs1, 1)))), Env.mem(e, xbytes), bits2)} == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, 1), XE.Regs.get(rs, 1), St.regs.get.set_rip(rs, 1, Word.add(64n, rip, XW.U64.from_nat(len)))) :
      {XE.Step.next{XE.State.with_rmb(StateOf(e, rs, xbytes, bits), XE.Regs.set(XE.Regs.set_flags(rs1, fl), dst, XW.U64.zext32(XE.Exec.shift.eval(XS.Width.w32{}, sop, XW.U64.zext32(XE.Regs.get(rs, dst)), _))), Env.mem(e, xbytes), bits2)} == XE.Step.next{StateOf(e, rs2, xbytes, bits2)} : XE.Step};
     Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
       XE.State.with_rmb(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xbytes), bits2), StateOf(e, rs2, xbytes, bits2),
       state.with_rmb(e, rs, rs2, xbytes, xbytes, bits, bits2)))
  (fl, (bits2, XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits2),
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.shift.fb(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w32{}, XS.Op.reg{dst},
        XE.Exec.shift.eval(XS.Width.w32{}, sop, XW.U64.zext32(XE.Regs.get(rs1, dst)), XE.Regs.get(rs1, 1)), XW.Bits.flags(bits)),
      XE.Step.next{StateOf(e, rs2, xbytes, bits2)}, es, ef))))

def step.shift32(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +ext: U32, +sop: XS.ShiftOp, he: {XD.Shift.of(ext) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +e0: Bool, +e1: Bool, +e2: Bool, +ee: {ext == Dc.Reg4(e0, e1, e2, False{}) : U32},
  +dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.shift32(ext, dst, o), Xe.pure.shift32(ext, dst)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  Sigma<&2, &2, XW.Flags, fl => Sigma<&2, &2, List<&2, Bool>, bits2 =>
    XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
      StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 2n)))), fl),
        dst, XW.U64.zext32(XE.Exec.shift.eval(XS.Width.w32{}, sop, XW.U64.zext32(XE.Regs.get(rs, dst)), XE.Regs.get(rs, 1)))), xbytes, bits2))>>:
  step.shift32.fb(e, rs, xbytes, bits, ext, sop, he, e0, e1, e2, ee, dst, hd, cs, hc, XW.Bits.flags(bits), {==})

# X.imm32(dst, lo) and X.imm(dst, hi, lo)
def pad32.w64(+lo: U32) -> {XW.U64.zext32(Sd.Word.pad(32n, 32n, H.bits(lo))) == H.W64(0, lo) : Word(64n)}:
  Equal.trans(Word(64n), XW.U64.zext32(Sd.Word.pad(32n, 32n, H.bits(lo))),
    Sd.Word.pad(32n, 32n, H.bits(lo)), H.W64(0, lo),
    Equal.cong(Word(32n), Word(64n), z => Sd.Word.pad(32n, 32n, z),
      XW.U64.lo32(Sd.Word.pad(32n, 32n, H.bits(lo))), H.bits(lo),
      Equal.trans(Word(32n), XW.U64.lo32(Sd.Word.pad(32n, 32n, H.bits(lo))),
        XW.U64.lo32(Sd.Word.cat(32n, 32n, H.bits(lo), Word.zero(32n))), H.bits(lo),
        Equal.cong(Word(64n), Word(32n), z => XW.U64.lo32(z), Sd.Word.pad(32n, 32n, H.bits(lo)), Sd.Word.cat(32n, 32n, H.bits(lo), Word.zero(32n)),
          W.pad.cat(32n, 32n, H.bits(lo))),
        X.lo.cat(H.bits(lo), Word.zero(32n)))),
    W.pad.cat(32n, 32n, H.bits(lo)))

def step.imm32(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +lo: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.imm32(dst, lo, o), Xe.pure.imm32(dst, lo)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n)))), dst, H.W64(0, lo)), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +len = Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(len)))
  +rs2 = XE.Regs.set(rs1, dst, H.W64(0, lo))
  +es = step.of_rex_opt(e, rs, xbytes, bits, 0, 0, Ob.Reg.hi(dst),
    Sd.Byte.from_u32(U32.add(184, Ob.Reg.lo(dst))), Ob.Four(lo, Nil{}), 10n, 9n, 5n,
    XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{dst}, Sd.Word.pad(32n, 32n, H.bits(lo))}, {==}, {==}, cs,
    (%Xe.pure.bs.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o),
       o => Ob.Out.u32(lo, Ob.Out.byte(U32.add(184, Ob.Reg.lo(dst)), o)),
       Xe.pure.rex_opt(0, 0, Ob.Reg.hi(dst)),
       Xe.pure.then(o => Ob.Out.byte(U32.add(184, Ob.Reg.lo(dst)), o), o => Ob.Out.u32(lo, o), Xe.pure.byte(U32.add(184, Ob.Reg.lo(dst))), Xe.pure.u32(lo))) :
       CodeSpan(_, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip); hc),
    +tail => Dc.decode.imm32(dst, hd, lo, tail))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, XW.U64.zext32(Sd.Word.pad(32n, 32n, H.bits(lo)))), Env.mem(e, xbytes))},
      XE.Step.next{StateOf(e, rs2, xbytes, bits)},
      es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, XW.U64.zext32(Sd.Word.pad(32n, 32n, H.bits(lo)))), Env.mem(e, xbytes)),
        StateOf(e, rs2, xbytes, bits),
        (%Equal.sym(Word(64n), XW.U64.zext32(Sd.Word.pad(32n, 32n, H.bits(lo))), H.W64(0, lo), pad32.w64(lo)) :
          {XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, dst, _), Env.mem(e, xbytes)) == StateOf(e, rs2, xbytes, bits) : XE.State};
         state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

def Imm.len(+dst: U32, +hi: U32) -> Nat:
  Bool.pick(Nat, U32.is_zero(hi), Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n), 10n)

def step.imm.if(z: Bool, +e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +hi: U32, +lo: U32, +hz: {U32.is_zero(hi) == z : Bool},
  hd: {U32.is_lt(dst, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.imm(dst, hi, lo, o), Xe.pure.imm(dst, hi, lo)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Imm.len(dst, hi)))), dst, H.W64(hi, lo)), xbytes, bits)):
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(hi), True{}, hz) :
        XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
          StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Bool.pick(Nat, _, Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n), 10n)))), dst, H.W64(hi, lo)), xbytes, bits))
      +eh0: {hi == 0 : U32} = Q.eq.of(hi, 0, hz)
      %Equal.sym(U32, hi, 0, eh0) :
        XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
          StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n)))), dst, H.W64(_, lo)), xbytes, bits))
      +hc1: CodeSpan(Xe.pure.bs(o => Ob.X.imm32(dst, lo, o), Xe.pure.imm32(dst, lo)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)) =
        (%hz : CodeSpan(Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.imm32(dst, lo, o1), o1 => Ob.X.imm64(dst, lo, hi, o1), o),
           Xe.pure.if(_, o1 => Ob.X.imm32(dst, lo, o1), o1 => Ob.X.imm64(dst, lo, hi, o1), Xe.pure.imm32(dst, lo), Xe.pure.imm64(dst, lo, hi))),
           Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)); hc)
      step.imm32(e, rs, xbytes, bits, dst, lo, hd, cs, hc1)
    case False{}:
      %Equal.sym(Bool, U32.is_zero(hi), False{}, hz) :
        XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
          StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Bool.pick(Nat, _, Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n), 10n)))), dst, H.W64(hi, lo)), xbytes, bits))
      +hc1: CodeSpan(Xe.pure.bs(o => Ob.X.imm64(dst, lo, hi, o), Xe.pure.imm64(dst, lo, hi)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)) =
        (%hz : CodeSpan(Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.imm32(dst, lo, o1), o1 => Ob.X.imm64(dst, lo, hi, o1), o),
           Xe.pure.if(_, o1 => Ob.X.imm32(dst, lo, o1), o1 => Ob.X.imm64(dst, lo, hi, o1), Xe.pure.imm32(dst, lo), Xe.pure.imm64(dst, lo, hi))),
           Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)); hc)
      step.imm64(e, rs, xbytes, bits, dst, lo, hi, hd, cs, hc1)

def step.imm(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +hi: U32, +lo: U32,
  hd: {U32.is_lt(dst, 16) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.imm(dst, hi, lo, o), Xe.pure.imm(dst, hi, lo)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Imm.len(dst, hi)))), dst, H.W64(hi, lo)), xbytes, bits)):
  step.imm.if(U32.is_zero(hi), e, rs, xbytes, bits, dst, hi, lo, {==}, hd, cs, hc)

# 4. Word arithmetic, EA, memory, and stack-frame micro-primitives
# ----------------------------------------------------------------

# Word.add(n, a, Word.sub(n, 0, b)) == Word.sub(n, a, b)
def add_neg.adc(n: Nat, a: Word(n), b: Word(n), c1: Bool, c2: Bool, h: {Bool.and(c1, c2) == False{} : Bool}) ->
  {Word.adc(n, a, Word.adc(n, Word.zero(n), b, True{}, c1), False{}, c2) ==
   Word.adc(n, a, b, True{}, Bool.or(c1, c2)) : Word(n)}:
  match n a b c1 c2:
    case 0n WNil{} WNil{} _ _: {==}
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} False{} False{}:
      W.con.eq(p, True{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, False{}), False{}, False{}), Word.adc(p, at, bt, True{}, False{}), add_neg.adc(p, at, bt, False{}, False{}, {==}))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} False{} False{}:
      W.con.eq(p, False{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, False{}), False{}, True{}), Word.adc(p, at, bt, True{}, True{}), add_neg.adc(p, at, bt, False{}, True{}, {==}))
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} False{} False{}:
      W.con.eq(p, False{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, False{}), False{}, False{}), Word.adc(p, at, bt, True{}, False{}), add_neg.adc(p, at, bt, False{}, False{}, {==}))
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} False{} False{}:
      W.con.eq(p, True{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, False{}), False{}, False{}), Word.adc(p, at, bt, True{}, False{}), add_neg.adc(p, at, bt, False{}, False{}, {==}))
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} False{} True{}:
      W.con.eq(p, False{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, False{}), False{}, True{}), Word.adc(p, at, bt, True{}, True{}), add_neg.adc(p, at, bt, False{}, True{}, {==}))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} False{} True{}:
      W.con.eq(p, True{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, False{}), False{}, True{}), Word.adc(p, at, bt, True{}, True{}), add_neg.adc(p, at, bt, False{}, True{}, {==}))
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} False{} True{}:
      W.con.eq(p, True{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, False{}), False{}, False{}), Word.adc(p, at, bt, True{}, False{}), add_neg.adc(p, at, bt, False{}, False{}, {==}))
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} False{} True{}:
      W.con.eq(p, False{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, False{}), False{}, True{}), Word.adc(p, at, bt, True{}, True{}), add_neg.adc(p, at, bt, False{}, True{}, {==}))
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} True{} False{}:
      W.con.eq(p, False{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, True{}), False{}, False{}), Word.adc(p, at, bt, True{}, True{}), add_neg.adc(p, at, bt, True{}, False{}, {==}))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} True{} False{}:
      W.con.eq(p, True{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, True{}), False{}, False{}), Word.adc(p, at, bt, True{}, True{}), add_neg.adc(p, at, bt, True{}, False{}, {==}))
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} True{} False{}:
      W.con.eq(p, True{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, False{}), False{}, False{}), Word.adc(p, at, bt, True{}, False{}), add_neg.adc(p, at, bt, False{}, False{}, {==}))
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} True{} False{}:
      W.con.eq(p, False{}, Word.adc(p, at, Word.adc(p, Word.zero(p), bt, True{}, False{}), False{}, True{}), Word.adc(p, at, bt, True{}, True{}), add_neg.adc(p, at, bt, False{}, True{}, {==}))
    case 1n++p +a0 +b0 True{} True{}:
      K.ft({Word.adc(1n+p, a0, Word.adc(1n+p, Word.zero(1n+p), b0, True{}, True{}), False{}, True{}) == Word.adc(1n+p, a0, b0, True{}, True{}) : Word(1n+p)}, h)

def add.neg8(+rbp: Word(64n), +slot: U32) ->
  {Word.add(64n, rbp, Iv.Neg8(slot)) == Iv.SlotAddr(rbp, slot) : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, rbp, Iv.Neg8(slot)),
    Word.add(64n, rbp, Word.sub(64n, Word.zero(64n), H.W64(U32.shrn(slot, 29n), U32.shln(slot, 3n)))),
    Iv.SlotAddr(rbp, slot),
    Equal.cong(Word(64n), Word(64n), z => Word.add(64n, rbp, z), Iv.Neg8(slot),
      Word.sub(64n, Word.zero(64n), H.W64(U32.shrn(slot, 29n), U32.shln(slot, 3n))), Iv.neg8.is_neg(slot)),
    add_neg.adc(64n, rbp, H.W64(U32.shrn(slot, 29n), U32.shln(slot, 3n)), True{}, False{}, {==}))

# Word.mul(n, v, 1) == v
def shl.put.false(n: Nat, b: Word(n)) -> {Word.shl.put(n, False{}, b) == Word.shl(n, b) : Word(n)}:
  match n b:
    case 0n WNil{}: {==}
    case 1n++p WCon{_, _}: {==}

def shl.put.zero(n: Nat) -> {Word.shl.put(n, False{}, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+p: W.con.eq(p, False{}, Word.shl.put(p, False{}, Word.zero(p)), Word.zero(p), shl.put.zero(p))

def mul_go.shift(+p: Nat, m: Nat, a: Word(m), +b: Word(p), bit: Bool, +acc: Word(p)) ->
  {Word.mul.go(1n+p, m, a, WCon{False{}, b}, WCon{bit, acc}) ==
   WCon{bit, Word.mul.go(p, m, a, b, acc)} : Word(1n+p)}:
  match m a bit:
    case 0n WNil{} _: {==}
    case 1n++mp WCon{False{}, +at} False{}:
      %Equal.sym(Word(p), Word.shl.put(p, False{}, b), Word.shl(p, b), shl.put.false(p, b)) :
        {Word.mul.go(1n+p, mp, at, WCon{False{}, _}, WCon{False{}, acc}) == WCon{False{}, Word.mul.go(p, mp, at, Word.shl(p, b), acc)} : Word(1n+p)}
      mul_go.shift(p, mp, at, Word.shl(p, b), False{}, acc)
    case 1n++mp WCon{False{}, +at} True{}:
      %Equal.sym(Word(p), Word.shl.put(p, False{}, b), Word.shl(p, b), shl.put.false(p, b)) :
        {Word.mul.go(1n+p, mp, at, WCon{False{}, _}, WCon{True{}, acc}) == WCon{True{}, Word.mul.go(p, mp, at, Word.shl(p, b), acc)} : Word(1n+p)}
      mul_go.shift(p, mp, at, Word.shl(p, b), True{}, acc)
    case 1n++mp WCon{True{}, +at} False{}:
      %Equal.sym(Word(p), Word.shl.put(p, False{}, b), Word.shl(p, b), shl.put.false(p, b)) :
        {Word.mul.go(1n+p, mp, at, WCon{False{}, _}, WCon{False{}, Word.add(p, acc, b)}) == WCon{False{}, Word.mul.go(p, mp, at, Word.shl(p, b), Word.add(p, acc, b))} : Word(1n+p)}
      mul_go.shift(p, mp, at, Word.shl(p, b), False{}, Word.add(p, acc, b))
    case 1n++mp WCon{True{}, +at} True{}:
      %Equal.sym(Word(p), Word.shl.put(p, False{}, b), Word.shl(p, b), shl.put.false(p, b)) :
        {Word.mul.go(1n+p, mp, at, WCon{False{}, _}, WCon{True{}, Word.add(p, acc, b)}) == WCon{True{}, Word.mul.go(p, mp, at, Word.shl(p, b), Word.add(p, acc, b))} : Word(1n+p)}
      mul_go.shift(p, mp, at, Word.shl(p, b), True{}, Word.add(p, acc, b))

def mul.one(n: Nat, a: Word(n)) -> {Word.mul(n, a, Word.shl.put(n, True{}, Word.zero(n))) == a : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +at}:
      %Equal.sym(Word(p), Word.shl.put(p, False{}, Word.zero(p)), Word.zero(p), shl.put.zero(p)) :
        {Word.mul.go(1n+p, p, at, WCon{False{}, Word.shl.put(p, True{}, _)}, WCon{False{}, Word.zero(p)}) == WCon{False{}, at} : Word(1n+p)}
      Equal.trans(Word(1n+p),
        Word.mul.go(1n+p, p, at, WCon{False{}, Word.shl.put(p, True{}, Word.zero(p))}, WCon{False{}, Word.zero(p)}),
        WCon{False{}, Word.mul.go(p, p, at, Word.shl.put(p, True{}, Word.zero(p)), Word.zero(p))},
        WCon{False{}, at},
        mul_go.shift(p, p, at, Word.shl.put(p, True{}, Word.zero(p)), False{}, Word.zero(p)),
        W.con.eq(p, False{}, Word.mul(p, at, Word.shl.put(p, True{}, Word.zero(p))), at, mul.one(p, at)))
    case 1n++p WCon{True{}, +at}:
      %Equal.sym(Word(p), Word.shl.put(p, False{}, Word.zero(p)), Word.zero(p), shl.put.zero(p)) :
        {Word.mul.go(1n+p, p, at, WCon{False{}, Word.shl.put(p, True{}, _)}, WCon{True{}, Word.add(p, Word.zero(p), _)}) == WCon{True{}, at} : Word(1n+p)}
      +ez: {Word.add(p, Word.zero(p), Word.zero(p)) == Word.zero(p) : Word(p)} = W.adc.zero(p, Word.zero(p))
      %Equal.sym(Word(p), Word.add(p, Word.zero(p), Word.zero(p)), Word.zero(p), ez) :
        {Word.mul.go(1n+p, p, at, WCon{False{}, Word.shl.put(p, True{}, Word.zero(p))}, WCon{True{}, _}) == WCon{True{}, at} : Word(1n+p)}
      Equal.trans(Word(1n+p),
        Word.mul.go(1n+p, p, at, WCon{False{}, Word.shl.put(p, True{}, Word.zero(p))}, WCon{True{}, Word.zero(p)}),
        WCon{True{}, Word.mul.go(p, p, at, Word.shl.put(p, True{}, Word.zero(p)), Word.zero(p))},
        WCon{True{}, at},
        mul_go.shift(p, p, at, Word.shl.put(p, True{}, Word.zero(p)), True{}, Word.zero(p)),
        W.con.eq(p, True{}, Word.mul(p, at, Word.shl.put(p, True{}, Word.zero(p))), at, mul.one(p, at)))

def ea.base(+rs: XE.Regs, +base: U32, +disp: Word(64n)) ->
  {XE.Ea.addr(rs, XS.Ea.mem{Some{base}, None{}, 1, disp}) == Word.add(64n, XE.Regs.get(rs, base), disp) : Word(64n)}:
  Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, disp),
    Word.add(64n, XE.Regs.get(rs, base), Word.zero(64n)), XE.Regs.get(rs, base),
    W.adc.zero(64n, XE.Regs.get(rs, base)))

def ea.base_idx(+rs: XE.Regs, +base: U32, +idx: U32, +disp: Word(64n)) ->
  {XE.Ea.addr(rs, XS.Ea.mem{Some{base}, Some{idx}, 1, disp}) ==
   Word.add(64n, Word.add(64n, XE.Regs.get(rs, base), XE.Regs.get(rs, idx)), disp) : Word(64n)}:
  Equal.cong(Word(64n), Word(64n), z => Word.add(64n, Word.add(64n, XE.Regs.get(rs, base), z), disp),
    Word.mul(64n, XE.Regs.get(rs, idx), XW.U64.of_u32(1)), XE.Regs.get(rs, idx),
    mul.one(64n, XE.Regs.get(rs, idx)))

# For slot < 2^28: sext32(Neg8.lo(slot)) == Iv.Neg8(slot)
def msb.con(n: Nat, +h: Bool, +t: Word(Nat.add(n, 1n))) ->
  {Sd.Word.msb(Nat.add(1n+n, 1n), WCon{h, t}) == Sd.Word.msb(Nat.add(n, 1n), t) : Bool}:
  match n t:
    case 0n WCon{_, WNil{}}: {==}
    case 1n++q WCon{_, _}: {==}

def msb.sub_zero.cf0(n: Nat, w: Word(n), b: Bool, hb: {b == False{} : Bool}) ->
  {Sd.Word.msb(Nat.add(n, 1n), Word.adc(Nat.add(n, 1n), Word.zero(Nat.add(n, 1n)), W.cat(n, 1n, w, WCon{b, WNil{}}), True{}, False{})) == True{} : Bool}:
  match n w b:
    case 0n WNil{} False{}: {==}
    case 0n WNil{} True{}: K.ft({False{} == True{} : Bool}, hb)
    case 1n++p WCon{False{}, +t} +b0:
      Equal.trans(Bool,
        Sd.Word.msb(Nat.add(1n+p, 1n), WCon{True{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b0, WNil{}}), True{}, False{})}),
        Sd.Word.msb(Nat.add(p, 1n), Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b0, WNil{}}), True{}, False{})),
        True{},
        msb.con(p, True{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b0, WNil{}}), True{}, False{})),
        msb.sub_zero.cf0(p, t, b0, hb))
    case 1n++p WCon{True{}, +t} +b0:
      Equal.trans(Bool,
        Sd.Word.msb(Nat.add(1n+p, 1n), WCon{False{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b0, WNil{}}), True{}, False{})}),
        Sd.Word.msb(Nat.add(p, 1n), Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b0, WNil{}}), True{}, False{})),
        True{},
        msb.con(p, False{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b0, WNil{}}), True{}, False{})),
        msb.sub_zero.cf0(p, t, b0, hb))

def msb.sub_zero.false(n: Nat, w: Word(n), +b: Bool, c: Bool,
  hz: {W.is_zero(n, w) == False{} : Bool}, hb: {b == False{} : Bool}) ->
  {Sd.Word.msb(Nat.add(n, 1n), Word.adc(Nat.add(n, 1n), Word.zero(Nat.add(n, 1n)), W.cat(n, 1n, w, WCon{b, WNil{}}), True{}, c)) == True{} : Bool}:
  match n w c:
    case 0n WNil{} False{}:
      K.ft({Sd.Word.msb(1n, Word.adc(1n, Word.zero(1n), WCon{b, WNil{}}, True{}, False{})) == True{} : Bool}, hz)
    case 0n WNil{} True{}:
      K.ft({Sd.Word.msb(1n, Word.adc(1n, Word.zero(1n), WCon{b, WNil{}}, True{}, True{})) == True{} : Bool}, hz)
    case 1n++p WCon{False{}, +t} False{}:
      Equal.trans(Bool,
        Sd.Word.msb(Nat.add(1n+p, 1n), WCon{True{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, False{})}),
        Sd.Word.msb(Nat.add(p, 1n), Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, False{})),
        True{},
        msb.con(p, True{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, False{})),
        msb.sub_zero.false(p, t, b, False{}, hz, hb))
    case 1n++p WCon{False{}, +t} True{}:
      Equal.trans(Bool,
        Sd.Word.msb(Nat.add(1n+p, 1n), WCon{False{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, True{})}),
        Sd.Word.msb(Nat.add(p, 1n), Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, True{})),
        True{},
        msb.con(p, False{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, True{})),
        msb.sub_zero.false(p, t, b, True{}, hz, hb))
    case 1n++p WCon{True{}, +t} False{}:
      Equal.trans(Bool,
        Sd.Word.msb(Nat.add(1n+p, 1n), WCon{False{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, False{})}),
        Sd.Word.msb(Nat.add(p, 1n), Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, False{})),
        True{},
        msb.con(p, False{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, False{})),
        msb.sub_zero.cf0(p, t, b, hb))
    case 1n++p WCon{True{}, +t} True{}:
      Equal.trans(Bool,
        Sd.Word.msb(Nat.add(1n+p, 1n), WCon{True{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, False{})}),
        Sd.Word.msb(Nat.add(p, 1n), Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, False{})),
        True{},
        msb.con(p, True{}, Word.adc(Nat.add(p, 1n), Word.zero(Nat.add(p, 1n)), W.cat(p, 1n, t, WCon{b, WNil{}}), True{}, False{})),
        msb.sub_zero.cf0(p, t, b, hb))

def cmp.is_lt.eq(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}: {==}
    case EQ{}: K.ft({EQ{} == LT{} : Cmp}, Equal.sym(Bool, False{}, True{}, h))
    case GT{}: K.ft({GT{} == LT{} : Cmp}, Equal.sym(Bool, False{}, True{}, h))

def cmp_zero.not_lt.f(c: Cmp, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(False{}, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}: K.ft({True{} == False{} : Bool}, h)
    case EQ{}: {==}
    case GT{}: {==}

def cmp_zero.not_lt.t(c: Cmp, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}: K.ft({True{} == False{} : Bool}, h)
    case EQ{}: {==}
    case GT{}: {==}

def cmp_zero.not_lt(n: Nat, w: Word(n)) -> {Cmp.is_lt(Word.cmp(n, w, Word.zero(n))) == False{} : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: cmp_zero.not_lt.f(Word.cmp(p, t, Word.zero(p)), cmp_zero.not_lt(p, t))
    case 1n++p WCon{True{}, +t}: cmp_zero.not_lt.t(Word.cmp(p, t, Word.zero(p)), cmp_zero.not_lt(p, t))

def cmp_gt_ne_lt(-A: Type, h: {GT{} == LT{} : Cmp}) -> A:
  K.ft(A, Equal.sym(Bool, False{}, True{}, Equal.cong(Cmp, Bool, Cmp.is_lt, GT{}, LT{}, h)))

def cmp_eq_ne_lt(-A: Type, h: {EQ{} == LT{} : Cmp}) -> A:
  K.ft(A, Equal.sym(Bool, False{}, True{}, Equal.cong(Cmp, Bool, Cmp.is_lt, EQ{}, LT{}, h)))

def lt28.hi4.go(h4: Word(4n), lo_c: Cmp, hnlt: {Cmp.is_lt(lo_c) == False{} : Bool},
  hs: {W.seq(Word.cmp(4n, h4, WCon{True{}, Word.zero(3n)}), lo_c) == LT{} : Cmp}) -> {h4 == Word.zero(4n) : Word(4n)}:
  match h4:
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}:
      match lo_c:
        case LT{}: K.ft({WCon{True{}, Word.zero(3n)} == Word.zero(4n) : Word(4n)}, hnlt)
        case EQ{}: cmp_eq_ne_lt({WCon{True{}, Word.zero(3n)} == Word.zero(4n) : Word(4n)}, hs)
        case GT{}: cmp_gt_ne_lt({WCon{True{}, Word.zero(3n)} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)
    case WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}: cmp_gt_ne_lt({WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}} == Word.zero(4n) : Word(4n)}, hs)

def lt28.hi4(+w: Word(32n), h: {U32.is_lt(U32{w}, 268435456) == True{} : Bool}) ->
  {Sd.Word.high(28n, 4n, w) == Word.zero(4n) : Word(4n)}:
  +ec = cmp.is_lt.eq(Word.cmp(32n, w, H.bits(268435456)), h)
  +h4 = Sd.Word.high(28n, 4n, w)
  +l28 = Sd.Word.low(28n, 4n, w)
  +es: {W.seq(Word.cmp(4n, h4, WCon{True{}, Word.zero(3n)}), Word.cmp(28n, l28, Word.zero(28n))) == LT{} : Cmp} =
    Equal.trans(Cmp,
      W.seq(Word.cmp(4n, h4, WCon{True{}, Word.zero(3n)}), Word.cmp(28n, l28, Word.zero(28n))),
      Word.cmp(32n, W.cat(28n, 4n, l28, h4), W.cat(28n, 4n, Word.zero(28n), WCon{True{}, Word.zero(3n)})),
      LT{},
      Equal.sym(Cmp, Word.cmp(32n, W.cat(28n, 4n, l28, h4), W.cat(28n, 4n, Word.zero(28n), WCon{True{}, Word.zero(3n)})),
        W.seq(Word.cmp(4n, h4, WCon{True{}, Word.zero(3n)}), Word.cmp(28n, l28, Word.zero(28n))),
        W.cmp.cat(28n, 4n, l28, Word.zero(28n), h4, WCon{True{}, Word.zero(3n)})),
      (%Equal.sym(Word(32n), W.cat(28n, 4n, l28, h4), w, W.cat.eta(28n, 4n, w)) : {Word.cmp(32n, _, H.bits(268435456)) == LT{} : Cmp}; ec))
  lt28.hi4.go(h4, Word.cmp(28n, l28, Word.zero(28n)), cmp_zero.not_lt(28n, l28), es)

def shrn29.cat28(l28: Word(28n)) -> {U32.shrn(U32{W.cat(28n, 4n, l28, Word.zero(4n))}, 29n) == 0 : U32}:
  match l28:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}

def shln3.cat28(l28: Word(28n)) ->
  {H.bits(U32.shln(U32{W.cat(28n, 4n, l28, Word.zero(4n))}, 3n)) ==
   W.cat(31n, 1n, W.cat(3n, 28n, Word.zero(3n), l28), WCon{False{}, WNil{}}) : Word(32n)}:
  match l28:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}

def is_zero.cat_false(n: Nat, w: Word(n)) -> {W.is_zero(Nat.add(n, 1n), W.cat(n, 1n, w, WCon{False{}, WNil{}})) == W.is_zero(n, w) : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: is_zero.cat_false(p, t)
    case 1n++p WCon{True{}, +t}: {==}

def neg8.sext32.if(z: Bool, +l28: Word(28n),
  +ez: {U32.is_zero(U32.shln(U32{W.cat(28n, 4n, l28, Word.zero(4n))}, 3n)) == z : Bool}) ->
  {XW.U64.sext32(H.bits(Ob.Neg8.lo(U32{W.cat(28n, 4n, l28, Word.zero(4n))}))) ==
   Iv.Neg8(U32{W.cat(28n, 4n, l28, Word.zero(4n))}) : Word(64n)}:
  match z:
    case True{}:
      +s: U32 = U32{W.cat(28n, 4n, l28, Word.zero(4n))}
      +lo = U32.shln(s, 3n)
      +ehi = shrn29.cat28(l28)
      +el0 = Q.eq.of(lo, 0, ez)
      %Equal.sym(Bool, U32.is_zero(lo), True{}, ez) :
        {XW.U64.sext32(H.bits(U32.sub(0, lo))) == H.W64(Ob.If.u32(_, u => U32.sub(0, U32.shrn(s, 29n)), u => U32.sub(4294967295, U32.shrn(s, 29n))), U32.sub(0, lo)) : Word(64n)}
      %Equal.sym(U32, U32.shrn(s, 29n), 0, ehi) :
        {XW.U64.sext32(H.bits(U32.sub(0, lo))) == H.W64(U32.sub(0, _), U32.sub(0, lo)) : Word(64n)}
      %Equal.sym(U32, lo, 0, el0) :
        {XW.U64.sext32(H.bits(U32.sub(0, _))) == H.W64(0, U32.sub(0, _)) : Word(64n)}
      {==}
    case False{}:
      +s: U32 = U32{W.cat(28n, 4n, l28, Word.zero(4n))}
      +lo = U32.shln(s, 3n)
      +ehi = shrn29.cat28(l28)
      +elo = shln3.cat28(l28)
      +w31 = W.cat(3n, 28n, Word.zero(3n), l28)
      +ezw: {W.is_zero(32n, H.bits(lo)) == False{} : Bool} = Iv.u32.is_zero.false.w(lo, W.is_zero(32n, H.bits(lo)), {==}, ez)
      +ez31: {W.is_zero(31n, w31) == False{} : Bool} =
        Equal.trans(Bool, W.is_zero(31n, w31), W.is_zero(32n, W.cat(31n, 1n, w31, WCon{False{}, WNil{}})), False{},
          Equal.sym(Bool, W.is_zero(32n, W.cat(31n, 1n, w31, WCon{False{}, WNil{}})), W.is_zero(31n, w31), is_zero.cat_false(31n, w31)),
          (%elo : {W.is_zero(32n, _) == False{} : Bool}; ezw))
      +emsb: {Sd.Word.msb(32n, H.bits(U32.sub(0, lo))) == True{} : Bool} =
        (%Equal.sym(Word(32n), H.bits(U32.sub(0, lo)), Word.sub(32n, Word.zero(32n), H.bits(lo)), Iv.u32.sub.bits(0, lo)) :
          {Sd.Word.msb(32n, _) == True{} : Bool};
         %Equal.sym(Word(32n), H.bits(lo), W.cat(31n, 1n, w31, WCon{False{}, WNil{}}), elo) :
          {Sd.Word.msb(32n, Word.sub(32n, Word.zero(32n), _)) == True{} : Bool};
         msb.sub_zero.false(31n, w31, False{}, True{}, ez31, {==}))
      %Equal.sym(Bool, U32.is_zero(lo), False{}, ez) :
        {XW.U64.sext32(H.bits(U32.sub(0, lo))) == H.W64(Ob.If.u32(_, u => U32.sub(0, U32.shrn(s, 29n)), u => U32.sub(4294967295, U32.shrn(s, 29n))), U32.sub(0, lo)) : Word(64n)}
      %Equal.sym(U32, U32.shrn(s, 29n), 0, ehi) :
        {XW.U64.sext32(H.bits(U32.sub(0, lo))) == H.W64(U32.sub(4294967295, _), U32.sub(0, lo)) : Word(64n)}
      %Equal.sym(Bool, Sd.Word.msb(32n, H.bits(U32.sub(0, lo))), True{}, emsb) :
        {Sd.Word.cat(32n, 32n, H.bits(U32.sub(0, lo)), Sd.Word.fill(32n, _)) == H.W64(4294967295, U32.sub(0, lo)) : Word(64n)}
      {==}

def neg8.sext32(slot: U32, hlt: {U32.is_lt(slot, 268435456) == True{} : Bool}) ->
  {XW.U64.sext32(H.bits(Ob.Neg8.lo(slot))) == Iv.Neg8(slot) : Word(64n)}:
  match slot:
    case U32{+w}:
      +l28 = Sd.Word.low(28n, 4n, w)
      +ew: {w == W.cat(28n, 4n, l28, Word.zero(4n)) : Word(32n)} =
        Equal.trans(Word(32n), w, W.cat(28n, 4n, l28, Sd.Word.high(28n, 4n, w)), W.cat(28n, 4n, l28, Word.zero(4n)),
          Equal.sym(Word(32n), W.cat(28n, 4n, l28, Sd.Word.high(28n, 4n, w)), w, W.cat.eta(28n, 4n, w)),
          Equal.cong(Word(4n), Word(32n), q => W.cat(28n, 4n, l28, q), Sd.Word.high(28n, 4n, w), Word.zero(4n), lt28.hi4(w, hlt)))
      %Equal.sym(Word(32n), w, W.cat(28n, 4n, l28, Word.zero(4n)), ew) :
        {XW.U64.sext32(H.bits(Ob.Neg8.lo(U32{_}))) == Iv.Neg8(U32{_}) : Word(64n)}
      neg8.sext32.if(U32.is_zero(U32.shln(U32{W.cat(28n, 4n, l28, Word.zero(4n))}, 3n)), l28, {==})



# Memory load/store wrappers on Env.mem
def mem.load_u64.ok(e: Env, +xbytes: XM.Bytes, +a: Word(64n),
  hcan: {XM.Vmas.can(Env.vmas(e), a, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool}) ->
  {XM.Mem.load_u64(Env.mem(e, xbytes), a) == Some{St.Bytes.load64(xbytes, a)} : Maybe<&2, Word(64n)>}:
  match e:
    case Env{+bss, +lo, +hi, _, +batch, +p0, +p1, +nxt, _, _, _, _, _, _, _}:
      Xm.load_u64.ok(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt, a, hcan)

def mem.load_u64.fail(e: Env, +xbytes: XM.Bytes, +a: Word(64n),
  hcan: {XM.Vmas.can(Env.vmas(e), a, XW.U64.from_nat(8n), True{}, False{}, False{}) == False{} : Bool}) ->
  {XM.Mem.load_u64(Env.mem(e, xbytes), a) == None{} : Maybe<&2, Word(64n)>}:
  match e:
    case Env{+bss, +lo, +hi, _, +batch, +p0, +p1, +nxt, _, _, _, _, _, _, _}:
      Xm.load_u64.fail(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt, a, hcan)

def mem.store_u64.ok(e: Env, +xbytes: XM.Bytes, +a: Word(64n), +w: Word(64n),
  hcan: {XM.Vmas.can(Env.vmas(e), a, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool}) ->
  {XM.Mem.store_u64(Env.mem(e, xbytes), a, w) == Some{Env.mem(e, St.Bytes.store64(xbytes, a, w))} : Maybe<&2, XM.Mem>}:
  match e:
    case Env{+bss, +lo, +hi, _, +batch, +p0, +p1, +nxt, _, _, _, _, _, _, _}:
      Xm.store_u64.ok(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt, a, w, hcan)

def mem.store_u64.fail(e: Env, +xbytes: XM.Bytes, +a: Word(64n), +w: Word(64n),
  hcan: {XM.Vmas.can(Env.vmas(e), a, XW.U64.from_nat(8n), False{}, True{}, False{}) == False{} : Bool}) ->
  {XM.Mem.store_u64(Env.mem(e, xbytes), a, w) == None{} : Maybe<&2, XM.Mem>}:
  match e:
    case Env{+bss, +lo, +hi, _, +batch, +p0, +p1, +nxt, _, _, _, _, _, _, _}:
      Xm.store_u64.fail(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt, a, w, hcan)

def mem.load_u8.ok(e: Env, +xbytes: XM.Bytes, +a: Word(64n),
  hcan: {XM.Vmas.can(Env.vmas(e), a, XW.U64.one(), True{}, False{}, False{}) == True{} : Bool}) ->
  {XM.Mem.load_u8(Env.mem(e, xbytes), a) == Some{XM.Bytes.get(xbytes, a)} : Maybe<&2, Word(8n)>}:
  match e:
    case Env{+bss, +lo, +hi, _, +batch, +p0, +p1, +nxt, _, _, _, _, _, _, _}:
      Xm.load_u8.ok(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt, a, hcan)

def mem.load_u8.fail(e: Env, +xbytes: XM.Bytes, +a: Word(64n),
  hcan: {XM.Vmas.can(Env.vmas(e), a, XW.U64.one(), True{}, False{}, False{}) == False{} : Bool}) ->
  {XM.Mem.load_u8(Env.mem(e, xbytes), a) == None{} : Maybe<&2, Word(8n)>}:
  match e:
    case Env{+bss, +lo, +hi, _, +batch, +p0, +p1, +nxt, _, _, _, _, _, _, _}:
      Xm.load_u8.fail(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt, a, hcan)

def mem.store_u8.ok(e: Env, +xbytes: XM.Bytes, +a: Word(64n), +b: Word(8n),
  hcan: {XM.Vmas.can(Env.vmas(e), a, XW.U64.one(), False{}, True{}, False{}) == True{} : Bool}) ->
  {XM.Mem.store_u8(Env.mem(e, xbytes), a, b) == Some{Env.mem(e, XM.Bytes.set(xbytes, a, b))} : Maybe<&2, XM.Mem>}:
  match e:
    case Env{+bss, +lo, +hi, _, +batch, +p0, +p1, +nxt, _, _, _, _, _, _, _}:
      Xm.store_u8.ok(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt, a, b, hcan)

def mem.store_u8.fail(e: Env, +xbytes: XM.Bytes, +a: Word(64n), +b: Word(8n),
  hcan: {XM.Vmas.can(Env.vmas(e), a, XW.U64.one(), False{}, True{}, False{}) == False{} : Bool}) ->
  {XM.Mem.store_u8(Env.mem(e, xbytes), a, b) == None{} : Maybe<&2, XM.Mem>}:
  match e:
    case Env{+bss, +lo, +hi, _, +batch, +p0, +p1, +nxt, _, _, _, _, _, _, _}:
      Xm.store_u8.fail(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), xbytes, nxt, a, b, hcan)

# 4B. Base/indexed load/store, stack push/pop/epilogue, and control micro-steps
# -----------------------------------------------------------------------------

# X.load_base(dst, 5, disp): mov dst, [rbp + sext32(disp)]
def step.load_base.rbp(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +disp: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(disp))), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.load_base(dst, 5, disp, o), Xe.pure.load_base(dst, 5, disp)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), dst,
      St.Bytes.load64(xbytes, Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(disp))))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(7n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(disp)))
  +val = St.Bytes.load64(xbytes, addr)
  +rs2 = XE.Regs.set(rs1, dst, val)
  +ea: XS.Ea = XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(dst), 0, 0)),
    Con{Sd.Byte.from_u32(139), Con{Sd.Byte.from_u32(Ob.ModRM(2, dst, 5)), Ob.Four(disp, Nil{})}},
    8n, 7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{dst}, XS.Op.mem{ea}}, {==}, cs, hc,
    +tail => Dc.decode.load_rbp(dst, hd, disp, tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 5), XW.U64.sext32(H.bits(disp))), addr,
      ea.base(rs1, 5, XW.U64.sext32(H.bits(disp))),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.sext32(H.bits(disp))), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5),
        St.regs.get.set_rip(rs, 5, Word.add(64n, rip, XW.U64.from_nat(7n)))))
  +eld: {XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{val} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Env.mem(e, xbytes), addr), Some{val},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      mem.load_u64.ok(e, xbytes, addr, hcan))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
      XE.Step.next{StateOf(e, rs2, xbytes, bits)},
      es,
      (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{val}, eld) :
        {XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, _) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xbytes)), StateOf(e, rs2, xbytes, bits), state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

# X.store_base(5, disp, src): mov [rbp + sext32(disp)], src
def step.store_base.rbp(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +disp: U32, +src: U32, hs: {U32.is_lt(src, 16) == True{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(disp))), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.store_base(5, disp, src, o), Xe.pure.store_base(5, disp, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
      St.Bytes.store64(xbytes, Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(disp))), XE.Regs.get(rs, src)), bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(7n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(disp)))
  +v = XE.Regs.get(rs, src)
  +xb2 = St.Bytes.store64(xbytes, addr, v)
  +ea: XS.Ea = XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(src), 0, 0)),
    Con{Sd.Byte.from_u32(137), Con{Sd.Byte.from_u32(Ob.ModRM(2, src, 5)), Ob.Four(disp, Nil{})}},
    8n, 7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{ea}, XS.Op.reg{src}}, {==}, cs, hc,
    +tail => Dc.decode.store_rbp(disp, src, hs, tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 5), XW.U64.sext32(H.bits(disp))), addr,
      ea.base(rs1, 5, XW.U64.sext32(H.bits(disp))),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.sext32(H.bits(disp))), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5),
        St.regs.get.set_rip(rs, 5, Word.add(64n, rip, XW.U64.from_nat(7n)))))
  +est: {XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, src)) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>} =
    (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), addr, eaddr) : {XM.Mem.store_u64(Env.mem(e, xbytes), _, XE.Regs.get(rs1, src)) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, src), v, St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(7n)))) :
       {XM.Mem.store_u64(Env.mem(e, xbytes), addr, _) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     mem.store_u64.ok(e, xbytes, addr, v, hcan))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs1, xb2, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, src)))),
      XE.Step.next{StateOf(e, rs1, xb2, bits)},
      es,
      (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, src)), Some{Env.mem(e, xb2)}, est) :
        {XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, _)) == XE.Step.next{StateOf(e, rs1, xb2, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xb2)), StateOf(e, rs1, xb2, bits), state.with_rm(e, rs, rs1, xbytes, xb2, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs1, xb2, bits), e2)

# X.load_rbp_far(dst, slot): 2 steps (movabs dst, Neg8(slot); mov dst, [rbp + dst + 0])
def step.load_rbp_far(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +slot: U32,
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool},
  hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.load_rbp_far(dst, slot, o), Xe.pure.load_rbp_far(dst, slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(2n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), dst, Iv.Neg8(slot)),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n))), dst, St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(10n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +rs2 = XE.Regs.set(rs1, dst, Iv.Neg8(slot))
  +rip2 = Word.add(64n, rip, XW.U64.from_nat(15n))
  +rs3 = XE.Regs.set_rip(rs2, rip2)
  +addr = Iv.SlotAddr(XE.Regs.get(rs, 5), slot)
  +val = St.Bytes.load64(xbytes, addr)
  +rs4 = XE.Regs.set(rs3, dst, val)
  +bs1 = Xe.pure.bs(o => Ob.X.imm64(dst, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o), Xe.pure.imm64(dst, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot)))
  +bs2: Bs() = [Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(dst), 0)), Sd.Byte.from_u32(139), Sd.Byte.from_u32(Ob.ModRM(1, dst, 4)), Sd.Byte.from_u32(Ob.Sib(0, dst, 5)), Sd.Byte.from_u32(0)]
  +hc1 = code_span.l(bs1, bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip, hc)
  +hc2 = code_span.r(bs1, bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip, hc)
  +s1 = step.imm64(e, rs, xbytes, bits, dst, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), hd, cs, hc1)
  +erip2: {XE.Regs.rip(rs2) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs1), rip1, St.regs.rip.set(rs1, dst, Iv.Neg8(slot), hd), regs.rip.set_rip(rs, rip1))
  +hc2_r: CodeSpan(bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip1, erip2) : CodeSpan(bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), _); hc2)
  +ea: XS.Ea = XS.Ea.mem{Some{5}, Some{dst}, 1, XW.U64.zero()}
  +es2 = step.of(e, rs2, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(dst), 0)),
    [Sd.Byte.from_u32(139), Sd.Byte.from_u32(Ob.ModRM(1, dst, 4)), Sd.Byte.from_u32(Ob.Sib(0, dst, 5)), Sd.Byte.from_u32(0)],
    10n, 5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{dst}, XS.Op.mem{ea}}, {==}, cs, hc2_r,
    +tail => Dc.decode.load_rbp_far(dst, hd, hne4, tail))
  +erip_add: {Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n)) == rip2 : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n)), Word.add(64n, rip1, XW.U64.from_nat(5n)), rip2,
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(5n)), XE.Regs.rip(rs2), rip1, erip2),
      add.rip.assoc(rip, 10n, 5n))
  +rs3_raw = XE.Regs.set_rip(rs2, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n)))
  +ers3: {rs3_raw == rs3 : XE.Regs} =
    Equal.cong(Word(64n), XE.Regs, z => XE.Regs.set_rip(rs2, z), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n)), rip2, erip_add)
  +eg5: {XE.Regs.get(rs3_raw, 5) == XE.Regs.get(rs, 5) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs2, 5), XE.Regs.get(rs, 5),
      St.regs.get.set_rip(rs2, 5, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n))),
      Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5),
        St.regs.get.set.ne(rs1, dst, 5, Iv.Neg8(slot), hd, {==}, hne5),
        St.regs.get.set_rip(rs, 5, rip1)))
  +egd: {XE.Regs.get(rs3_raw, dst) == Iv.Neg8(slot) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3_raw, dst), XE.Regs.get(rs2, dst), Iv.Neg8(slot),
      St.regs.get.set_rip(rs2, dst, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n))),
      St.regs.get.set.eq(rs1, dst, Iv.Neg8(slot), hd))
  +eaddr: {XE.Ea.addr(rs3_raw, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs3_raw, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs3_raw, dst)), XW.U64.zero()), addr,
      ea.base_idx(rs3_raw, 5, dst, XW.U64.zero()),
      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs3_raw, dst)), XW.U64.zero()),
        Word.add(64n, XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs3_raw, dst)), addr,
        W.adc.zero(64n, Word.add(64n, XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs3_raw, dst))),
        (%Equal.sym(Word(64n), XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs, 5), eg5) : {Word.add(64n, _, XE.Regs.get(rs3_raw, dst)) == addr : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs3_raw, dst), Iv.Neg8(slot), egd) : {Word.add(64n, XE.Regs.get(rs, 5), _) == addr : Word(64n)};
         add.neg8(XE.Regs.get(rs, 5), slot))))
  +eld: {XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs3_raw, ea)) == Some{val} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs3_raw, ea)), XM.Mem.load_u64(Env.mem(e, xbytes), addr), Some{val},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Env.mem(e, xbytes), z), XE.Ea.addr(rs3_raw, ea), addr, eaddr),
      mem.load_u64.ok(e, xbytes, addr, hcan))
  +step2: {XE.Exec.step(StateOf(e, rs2, xbytes, bits)) == XE.Step.next{StateOf(e, rs4, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs2, xbytes, bits)),
      XE.Exec.mov.of(StateOf(e, rs2, xbytes, bits), rs3_raw, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs3_raw, ea))),
      XE.Step.next{StateOf(e, rs4, xbytes, bits)},
      es2,
      (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs3_raw, ea)), Some{val}, eld) :
        {XE.Exec.mov.of(StateOf(e, rs2, xbytes, bits), rs3_raw, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, _) == XE.Step.next{StateOf(e, rs4, xbytes, bits)} : XE.Step};
       %Equal.sym(XE.Regs, rs3_raw, rs3, ers3) :
        {XE.Step.next{XE.State.with_rm(StateOf(e, rs2, xbytes, bits), XE.Regs.set(_, dst, val), Env.mem(e, xbytes))} == XE.Step.next{StateOf(e, rs4, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs2, xbytes, bits), rs4, Env.mem(e, xbytes)), StateOf(e, rs4, xbytes, bits), state.with_rm(e, rs2, rs4, xbytes, xbytes, bits))))
  XSt.steps.trans(1n, 1n, StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), StateOf(e, rs4, xbytes, bits),
    s1, XSt.steps.one(StateOf(e, rs2, xbytes, bits), StateOf(e, rs4, xbytes, bits), step2))

# X.store_rbp_far(src, tmp, slot) where tmp in {3, 11}, tmp != src
def step.store_rbp_far.go(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +src: U32, +tmp: U32, +slot: U32,
  +hs: {U32.is_lt(src, 16) == True{} : Bool},
  +ht: {U32.is_lt(tmp, 16) == True{} : Bool},
  hne_src: {U32.is_eq(tmp, src) == False{} : Bool},
  hne5: {U32.is_eq(tmp, 5) == False{} : Bool},
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(tmp), 0)),
    Con{Sd.Byte.from_u32(137), Con{Sd.Byte.from_u32(Ob.ModRM(1, src, 4)), Con{Sd.Byte.from_u32(Ob.Sib(0, tmp, 5)), Con{Sd.Byte.from_u32(0), tail}}}}}) ==
    Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{tmp}, 1, XW.U64.zero()}}, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>},
  hcan: {XM.Vmas.can(Env.vmas(e), Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.store_rbp_far(src, tmp, slot, o), Xe.pure.store_rbp_far(src, tmp, slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(2n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), tmp, Iv.Neg8(slot)),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n))),
      St.Bytes.store64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XE.Regs.get(rs, src)), bits)):
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(10n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +rs2 = XE.Regs.set(rs1, tmp, Iv.Neg8(slot))
  +rip2 = Word.add(64n, rip, XW.U64.from_nat(15n))
  +rs3 = XE.Regs.set_rip(rs2, rip2)
  +addr = Iv.SlotAddr(XE.Regs.get(rs, 5), slot)
  +v = XE.Regs.get(rs, src)
  +xb2 = St.Bytes.store64(xbytes, addr, v)
  +bs1 = Xe.pure.bs(o => Ob.X.imm64(tmp, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o), Xe.pure.imm64(tmp, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot)))
  +bs2: Bs() = [Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(tmp), 0)), Sd.Byte.from_u32(137), Sd.Byte.from_u32(Ob.ModRM(1, src, 4)), Sd.Byte.from_u32(Ob.Sib(0, tmp, 5)), Sd.Byte.from_u32(0)]
  +hc1 = code_span.l(bs1, bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip, hc)
  +hc2 = code_span.r(bs1, bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip, hc)
  +s1 = step.imm64(e, rs, xbytes, bits, tmp, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), ht, cs, hc1)
  +erip2: {XE.Regs.rip(rs2) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs1), rip1, St.regs.rip.set(rs1, tmp, Iv.Neg8(slot), ht), regs.rip.set_rip(rs, rip1))
  +hc2_r: CodeSpan(bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip1, erip2) : CodeSpan(bs2, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), _); hc2)
  +ea: XS.Ea = XS.Ea.mem{Some{5}, Some{tmp}, 1, XW.U64.zero()}
  +es2 = step.of(e, rs2, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(tmp), 0)),
    [Sd.Byte.from_u32(137), Sd.Byte.from_u32(Ob.ModRM(1, src, 4)), Sd.Byte.from_u32(Ob.Sib(0, tmp, 5)), Sd.Byte.from_u32(0)],
    10n, 5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{ea}, XS.Op.reg{src}}, {==}, cs, hc2_r, hdec)
  +erip_add: {Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n)) == rip2 : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n)), Word.add(64n, rip1, XW.U64.from_nat(5n)), rip2,
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(5n)), XE.Regs.rip(rs2), rip1, erip2),
      add.rip.assoc(rip, 10n, 5n))
  +rs3_raw = XE.Regs.set_rip(rs2, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n)))
  +ers3: {rs3_raw == rs3 : XE.Regs} =
    Equal.cong(Word(64n), XE.Regs, z => XE.Regs.set_rip(rs2, z), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n)), rip2, erip_add)
  +eg5: {XE.Regs.get(rs3_raw, 5) == XE.Regs.get(rs, 5) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs2, 5), XE.Regs.get(rs, 5),
      St.regs.get.set_rip(rs2, 5, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n))),
      Equal.trans(Word(64n), XE.Regs.get(rs2, 5), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5),
        St.regs.get.set.ne(rs1, tmp, 5, Iv.Neg8(slot), ht, {==}, hne5),
        St.regs.get.set_rip(rs, 5, rip1)))
  +egt: {XE.Regs.get(rs3_raw, tmp) == Iv.Neg8(slot) : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3_raw, tmp), XE.Regs.get(rs2, tmp), Iv.Neg8(slot),
      St.regs.get.set_rip(rs2, tmp, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n))),
      St.regs.get.set.eq(rs1, tmp, Iv.Neg8(slot), ht))
  +egs: {XE.Regs.get(rs3_raw, src) == v : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3_raw, src), XE.Regs.get(rs2, src), v,
      St.regs.get.set_rip(rs2, src, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(5n))),
      Equal.trans(Word(64n), XE.Regs.get(rs2, src), XE.Regs.get(rs1, src), v,
        St.regs.get.set.ne(rs1, tmp, src, Iv.Neg8(slot), ht, hs, hne_src),
        St.regs.get.set_rip(rs, src, rip1)))
  +eaddr: {XE.Ea.addr(rs3_raw, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs3_raw, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs3_raw, tmp)), XW.U64.zero()), addr,
      ea.base_idx(rs3_raw, 5, tmp, XW.U64.zero()),
      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs3_raw, tmp)), XW.U64.zero()),
        Word.add(64n, XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs3_raw, tmp)), addr,
        W.adc.zero(64n, Word.add(64n, XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs3_raw, tmp))),
        (%Equal.sym(Word(64n), XE.Regs.get(rs3_raw, 5), XE.Regs.get(rs, 5), eg5) : {Word.add(64n, _, XE.Regs.get(rs3_raw, tmp)) == addr : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs3_raw, tmp), Iv.Neg8(slot), egt) : {Word.add(64n, XE.Regs.get(rs, 5), _) == addr : Word(64n)};
         add.neg8(XE.Regs.get(rs, 5), slot))))
  +est: {XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs3_raw, ea), XE.Regs.get(rs3_raw, src)) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>} =
    (%Equal.sym(Word(64n), XE.Ea.addr(rs3_raw, ea), addr, eaddr) : {XM.Mem.store_u64(Env.mem(e, xbytes), _, XE.Regs.get(rs3_raw, src)) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     %Equal.sym(Word(64n), XE.Regs.get(rs3_raw, src), v, egs) : {XM.Mem.store_u64(Env.mem(e, xbytes), addr, _) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     mem.store_u64.ok(e, xbytes, addr, v, hcan))
  +step2: {XE.Exec.step(StateOf(e, rs2, xbytes, bits)) == XE.Step.next{StateOf(e, rs3, xb2, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs2, xbytes, bits)),
      XE.Step.of_write(StateOf(e, rs2, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs3_raw, m}, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs3_raw, ea), XE.Regs.get(rs3_raw, src)))),
      XE.Step.next{StateOf(e, rs3, xb2, bits)},
      es2,
      (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs3_raw, ea), XE.Regs.get(rs3_raw, src)), Some{Env.mem(e, xb2)}, est) :
        {XE.Step.of_write(StateOf(e, rs2, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs3_raw, m}, _)) == XE.Step.next{StateOf(e, rs3, xb2, bits)} : XE.Step};
       %Equal.sym(XE.Regs, rs3_raw, rs3, ers3) :
        {XE.Step.next{XE.State.with_rm(StateOf(e, rs2, xbytes, bits), _, Env.mem(e, xb2))} == XE.Step.next{StateOf(e, rs3, xb2, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs2, xbytes, bits), rs3, Env.mem(e, xb2)), StateOf(e, rs3, xb2, bits), state.with_rm(e, rs2, rs3, xbytes, xb2, bits))))
  XSt.steps.trans(1n, 1n, StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), StateOf(e, rs3, xb2, bits),
    s1, XSt.steps.one(StateOf(e, rs2, xbytes, bits), StateOf(e, rs3, xb2, bits), step2))

# X.load_rbp(dst, slot): unified short (1 step, 7B) / far (2 steps, 15B)
def LoadRbp.steps(+slot: U32) -> Nat:
  Bool.pick(Nat, U32.is_lt(slot, 268435456), 1n, 2n)

def LoadRbp.len(+slot: U32) -> Nat:
  Bool.pick(Nat, U32.is_lt(slot, 268435456), 7n, 15n)

def LoadRbp.regs(+rs: XE.Regs, +xbytes: XM.Bytes, +dst: U32, +slot: U32) -> XE.Regs:
  +val = St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot))
  Bool.pick(XE.Regs, U32.is_lt(slot, 268435456),
    XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), dst, val),
    XE.Regs.set(XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), dst, Iv.Neg8(slot)),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n))), dst, val))

def step.load_rbp.if(sh: Bool, +e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +slot: U32, +hsh: {U32.is_lt(slot, 268435456) == sh : Bool},
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool},
  hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.load_rbp(dst, slot, o), Xe.pure.load_rbp(dst, slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(LoadRbp.steps(slot), StateOf(e, rs, xbytes, bits), StateOf(e, LoadRbp.regs(rs, xbytes, dst, slot), xbytes, bits)):
  match sh:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), True{}, hsh) :
        XSt.Steps(Bool.pick(Nat, _, 1n, 2n), StateOf(e, rs, xbytes, bits),
          StateOf(e, Bool.pick(XE.Regs, _,
            XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), dst, St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot))),
            XE.Regs.set(XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), dst, Iv.Neg8(slot)),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n))), dst, St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot)))), xbytes, bits))
      +ea: {Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(slot)))) == Iv.SlotAddr(XE.Regs.get(rs, 5), slot) : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(slot)))),
          Word.add(64n, XE.Regs.get(rs, 5), Iv.Neg8(slot)), Iv.SlotAddr(XE.Regs.get(rs, 5), slot),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, XE.Regs.get(rs, 5), z), XW.U64.sext32(H.bits(Ob.Neg8.lo(slot))), Iv.Neg8(slot), neg8.sext32(slot, hsh)),
          add.neg8(XE.Regs.get(rs, 5), slot))
      +hc1: CodeSpan(Xe.pure.bs(o => Ob.X.load_base(dst, 5, Ob.Neg8.lo(slot), o), Xe.pure.load_base(dst, 5, Ob.Neg8.lo(slot))), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)) =
        (%hsh : CodeSpan(Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.load_base(dst, 5, Ob.Neg8.lo(slot), o1), o1 => Ob.X.load_rbp_far(dst, slot, o1), o),
           Xe.pure.if(_, o1 => Ob.X.load_base(dst, 5, Ob.Neg8.lo(slot), o1), o1 => Ob.X.load_rbp_far(dst, slot, o1), Xe.pure.load_base(dst, 5, Ob.Neg8.lo(slot)), Xe.pure.load_rbp_far(dst, slot))),
           Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)); hc)
      +hcan1: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(slot)))), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(slot)))), Iv.SlotAddr(XE.Regs.get(rs, 5), slot), ea) :
          {XM.Vmas.can(Env.vmas(e), _, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool}; hcan)
      %ea : XSt.Steps(1n, StateOf(e, rs, xbytes, bits), StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), dst, St.Bytes.load64(xbytes, _)), xbytes, bits))
      step.load_base.rbp(e, rs, xbytes, bits, dst, Ob.Neg8.lo(slot), hd, hcan1, cs, hc1)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), False{}, hsh) :
        XSt.Steps(Bool.pick(Nat, _, 1n, 2n), StateOf(e, rs, xbytes, bits),
          StateOf(e, Bool.pick(XE.Regs, _,
            XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), dst, St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot))),
            XE.Regs.set(XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), dst, Iv.Neg8(slot)),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n))), dst, St.Bytes.load64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot)))), xbytes, bits))
      +hc1: CodeSpan(Xe.pure.bs(o => Ob.X.load_rbp_far(dst, slot, o), Xe.pure.load_rbp_far(dst, slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)) =
        (%hsh : CodeSpan(Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.load_base(dst, 5, Ob.Neg8.lo(slot), o1), o1 => Ob.X.load_rbp_far(dst, slot, o1), o),
           Xe.pure.if(_, o1 => Ob.X.load_base(dst, 5, Ob.Neg8.lo(slot), o1), o1 => Ob.X.load_rbp_far(dst, slot, o1), Xe.pure.load_base(dst, 5, Ob.Neg8.lo(slot)), Xe.pure.load_rbp_far(dst, slot))),
           Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)); hc)
      step.load_rbp_far(e, rs, xbytes, bits, dst, slot, hd, hne4, hne5, hcan, cs, hc1)

def step.load_rbp(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +slot: U32,
  +hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hne4: {U32.is_eq(dst, 4) == False{} : Bool},
  hne5: {U32.is_eq(dst, 5) == False{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.load_rbp(dst, slot, o), Xe.pure.load_rbp(dst, slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(LoadRbp.steps(slot), StateOf(e, rs, xbytes, bits), StateOf(e, LoadRbp.regs(rs, xbytes, dst, slot), xbytes, bits)):
  step.load_rbp.if(U32.is_lt(slot, 268435456), e, rs, xbytes, bits, dst, slot, {==}, hd, hne4, hne5, hcan, cs, hc)

# X.store_rbp(src, slot): unified short (1 step, 7B) / far (2 steps, 15B)
def StoreRbp.tmp(+src: U32) -> U32:
  Ob.If.u32(U32.is_eq(src, 11), u => 3, u => 11)

def StoreRbp.steps(+slot: U32) -> Nat:
  Bool.pick(Nat, U32.is_lt(slot, 268435456), 1n, 2n)

def StoreRbp.regs(+rs: XE.Regs, +src: U32, +slot: U32) -> XE.Regs:
  Bool.pick(XE.Regs, U32.is_lt(slot, 268435456),
    XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
    XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), StoreRbp.tmp(src), Iv.Neg8(slot)),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n))))

def u32.eq.self(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{+w}:
      Equal.cong(Cmp, Bool, Cmp.is_eq, Word.cmp(32n, w, w), EQ{}, W.cmp.same(32n, w))

def u32.eq.sym.if(eq: Bool, +a: U32, +b: U32, heq: {U32.is_eq(b, a) == eq : Bool}, h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  match eq:
    case False{}: heq
    case True{}:
      +eba: {b == a : U32} = Q.eq.of(b, a, heq)
      K.ft({U32.is_eq(b, a) == False{} : Bool},
        Equal.trans(Bool, True{}, U32.is_eq(a, a), False{},
          Equal.sym(Bool, U32.is_eq(a, a), True{}, u32.eq.self(a)),
          (%eba : {U32.is_eq(a, _) == False{} : Bool}; h)))

def u32.eq.sym(+a: U32, +b: U32, h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  u32.eq.sym.if(U32.is_eq(b, a), a, b, {==}, h)

def step.store_rbp.far_tmp(is11: Bool, +e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +src: U32, +slot: U32, +h11: {U32.is_eq(src, 11) == is11 : Bool},
  +hs: {U32.is_lt(src, 16) == True{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.store_rbp_far(src, StoreRbp.tmp(src), slot, o), Xe.pure.store_rbp_far(src, StoreRbp.tmp(src), slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(2n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), StoreRbp.tmp(src), Iv.Neg8(slot)),
      Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n))),
      St.Bytes.store64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XE.Regs.get(rs, src)), bits)):
  match is11:
    case True{}:
      +es11: {src == 11 : U32} = Q.eq.of(src, 11, h11)
      %Equal.sym(Bool, U32.is_eq(src, 11), True{}, h11) :
        XSt.Steps(2n, StateOf(e, rs, xbytes, bits),
          StateOf(e, XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), Ob.If.u32(_, u => 3, u => 11), Iv.Neg8(slot)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n))),
            St.Bytes.store64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XE.Regs.get(rs, src)), bits))
      +hc1: CodeSpan(Xe.pure.bs(o => Ob.X.store_rbp_far(src, 3, slot, o), Xe.pure.store_rbp_far(src, 3, slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)) =
        (%h11 : CodeSpan(Xe.pure.bs(o => Ob.X.store_rbp_far(src, Ob.If.u32(_, u => 3, u => 11), slot, o), Xe.pure.store_rbp_far(src, Ob.If.u32(_, u => 3, u => 11), slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)); hc)
      +hne3: {U32.is_eq(3, src) == False{} : Bool} = (%Equal.sym(U32, src, 11, es11) : {U32.is_eq(3, _) == False{} : Bool}; {==})
      step.store_rbp_far.go(e, rs, xbytes, bits, src, 3, slot, hs, {==}, hne3, {==}, +tail => Dc.decode.store_rbp_far.rbx(src, hs, tail), hcan, cs, hc1)
    case False{}:
      %Equal.sym(Bool, U32.is_eq(src, 11), False{}, h11) :
        XSt.Steps(2n, StateOf(e, rs, xbytes, bits),
          StateOf(e, XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), Ob.If.u32(_, u => 3, u => 11), Iv.Neg8(slot)),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n))),
            St.Bytes.store64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XE.Regs.get(rs, src)), bits))
      +hc1: CodeSpan(Xe.pure.bs(o => Ob.X.store_rbp_far(src, 11, slot, o), Xe.pure.store_rbp_far(src, 11, slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)) =
        (%h11 : CodeSpan(Xe.pure.bs(o => Ob.X.store_rbp_far(src, Ob.If.u32(_, u => 3, u => 11), slot, o), Xe.pure.store_rbp_far(src, Ob.If.u32(_, u => 3, u => 11), slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)); hc)
      +hne11: {U32.is_eq(11, src) == False{} : Bool} = u32.eq.sym(src, 11, h11)
      step.store_rbp_far.go(e, rs, xbytes, bits, src, 11, slot, hs, {==}, hne11, {==}, +tail => Dc.decode.store_rbp_far.r11(src, hs, tail), hcan, cs, hc1)

def step.store_rbp.if(sh: Bool, +e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +src: U32, +slot: U32, +hsh: {U32.is_lt(slot, 268435456) == sh : Bool},
  +hs: {U32.is_lt(src, 16) == True{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.store_rbp(src, slot, o), Xe.pure.store_rbp(src, slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(StoreRbp.steps(slot), StateOf(e, rs, xbytes, bits),
    StateOf(e, StoreRbp.regs(rs, src, slot), St.Bytes.store64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XE.Regs.get(rs, src)), bits)):
  match sh:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), True{}, hsh) :
        XSt.Steps(Bool.pick(Nat, _, 1n, 2n), StateOf(e, rs, xbytes, bits),
          StateOf(e, Bool.pick(XE.Regs, _,
            XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
            XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), StoreRbp.tmp(src), Iv.Neg8(slot)),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n)))),
            St.Bytes.store64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XE.Regs.get(rs, src)), bits))
      +ea: {Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(slot)))) == Iv.SlotAddr(XE.Regs.get(rs, 5), slot) : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(slot)))),
          Word.add(64n, XE.Regs.get(rs, 5), Iv.Neg8(slot)), Iv.SlotAddr(XE.Regs.get(rs, 5), slot),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, XE.Regs.get(rs, 5), z), XW.U64.sext32(H.bits(Ob.Neg8.lo(slot))), Iv.Neg8(slot), neg8.sext32(slot, hsh)),
          add.neg8(XE.Regs.get(rs, 5), slot))
      +hc1: CodeSpan(Xe.pure.bs(o => Ob.X.store_base(5, Ob.Neg8.lo(slot), src, o), Xe.pure.store_base(5, Ob.Neg8.lo(slot), src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)) =
        (%hsh : CodeSpan(Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.store_base(5, Ob.Neg8.lo(slot), src, o1), o1 => Ob.X.store_rbp_far(src, StoreRbp.tmp(src), slot, o1), o),
           Xe.pure.if(_, o1 => Ob.X.store_base(5, Ob.Neg8.lo(slot), src, o1), o1 => Ob.X.store_rbp_far(src, StoreRbp.tmp(src), slot, o1), Xe.pure.store_base(5, Ob.Neg8.lo(slot), src), Xe.pure.store_rbp_far(src, StoreRbp.tmp(src), slot))),
           Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)); hc)
      +hcan1: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(slot)))), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(Ob.Neg8.lo(slot)))), Iv.SlotAddr(XE.Regs.get(rs, 5), slot), ea) :
          {XM.Vmas.can(Env.vmas(e), _, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool}; hcan)
      %ea : XSt.Steps(1n, StateOf(e, rs, xbytes, bits), StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), St.Bytes.store64(xbytes, _, XE.Regs.get(rs, src)), bits))
      step.store_base.rbp(e, rs, xbytes, bits, Ob.Neg8.lo(slot), src, hs, hcan1, cs, hc1)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(slot, 268435456), False{}, hsh) :
        XSt.Steps(Bool.pick(Nat, _, 1n, 2n), StateOf(e, rs, xbytes, bits),
          StateOf(e, Bool.pick(XE.Regs, _,
            XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
            XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(10n))), StoreRbp.tmp(src), Iv.Neg8(slot)),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(15n)))),
            St.Bytes.store64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XE.Regs.get(rs, src)), bits))
      +hc1: CodeSpan(Xe.pure.bs(o => Ob.X.store_rbp_far(src, StoreRbp.tmp(src), slot, o), Xe.pure.store_rbp_far(src, StoreRbp.tmp(src), slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)) =
        (%hsh : CodeSpan(Xe.pure.bs(o => Ob.If.out(_, o1 => Ob.X.store_base(5, Ob.Neg8.lo(slot), src, o1), o1 => Ob.X.store_rbp_far(src, StoreRbp.tmp(src), slot, o1), o),
           Xe.pure.if(_, o1 => Ob.X.store_base(5, Ob.Neg8.lo(slot), src, o1), o1 => Ob.X.store_rbp_far(src, StoreRbp.tmp(src), slot, o1), Xe.pure.store_base(5, Ob.Neg8.lo(slot), src), Xe.pure.store_rbp_far(src, StoreRbp.tmp(src), slot))),
           Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs)); hc)
      step.store_rbp.far_tmp(U32.is_eq(src, 11), e, rs, xbytes, bits, src, slot, {==}, hs, hcan, cs, hc1)

def step.store_rbp(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +src: U32, +slot: U32,
  +hs: {U32.is_lt(src, 16) == True{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.store_rbp(src, slot, o), Xe.pure.store_rbp(src, slot)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(StoreRbp.steps(slot), StateOf(e, rs, xbytes, bits),
    StateOf(e, StoreRbp.regs(rs, src, slot), St.Bytes.store64(xbytes, Iv.SlotAddr(XE.Regs.get(rs, 5), slot), XE.Regs.get(rs, src)), bits)):
  step.store_rbp.if(U32.is_lt(slot, 268435456), e, rs, xbytes, bits, src, slot, {==}, hs, hcan, cs, hc)

# X.load_base(dst, 15, disp) & X.store_base(15, disp, src)
def step.load_r15(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +dst: U32, +disp: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.load_base(dst, 15, disp, o), Xe.pure.load_base(dst, 15, disp)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), dst,
      St.Bytes.load64(xbytes, Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(7n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp)))
  +val = St.Bytes.load64(xbytes, addr)
  +rs2 = XE.Regs.set(rs1, dst, val)
  +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(dst), 0, 1)),
    Con{Sd.Byte.from_u32(139), Con{Sd.Byte.from_u32(Ob.ModRM(2, dst, 15)), Ob.Four(disp, Nil{})}},
    8n, 7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{dst}, XS.Op.mem{ea}}, {==}, cs, hc,
    +tail => Dc.decode.load_r15(dst, hd, disp, tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.sext32(H.bits(disp))), addr,
      ea.base(rs1, 15, XW.U64.sext32(H.bits(disp))),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.sext32(H.bits(disp))), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15),
        St.regs.get.set_rip(rs, 15, Word.add(64n, rip, XW.U64.from_nat(7n)))))
  +eld: {XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{val} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Env.mem(e, xbytes), addr), Some{val},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      mem.load_u64.ok(e, xbytes, addr, hcan))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
      XE.Step.next{StateOf(e, rs2, xbytes, bits)},
      es,
      (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{val}, eld) :
        {XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{dst}, _) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xbytes)), StateOf(e, rs2, xbytes, bits), state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

def step.store_r15(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +disp: U32, +src: U32, hs: {U32.is_lt(src, 16) == True{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.store_base(15, disp, src, o), Xe.pure.store_base(15, disp, src)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
      St.Bytes.store64(xbytes, Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp))), XE.Regs.get(rs, src)), bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(7n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 15), XW.U64.sext32(H.bits(disp)))
  +v = XE.Regs.get(rs, src)
  +xb2 = St.Bytes.store64(xbytes, addr, v)
  +ea: XS.Ea = XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, Ob.Reg.hi(src), 0, 1)),
    Con{Sd.Byte.from_u32(137), Con{Sd.Byte.from_u32(Ob.ModRM(2, src, 15)), Ob.Four(disp, Nil{})}},
    8n, 7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{ea}, XS.Op.reg{src}}, {==}, cs, hc,
    +tail => Dc.decode.store_r15(disp, src, hs, tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.sext32(H.bits(disp))), addr,
      ea.base(rs1, 15, XW.U64.sext32(H.bits(disp))),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.sext32(H.bits(disp))), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15),
        St.regs.get.set_rip(rs, 15, Word.add(64n, rip, XW.U64.from_nat(7n)))))
  +est: {XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, src)) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>} =
    (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), addr, eaddr) : {XM.Mem.store_u64(Env.mem(e, xbytes), _, XE.Regs.get(rs1, src)) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, src), v, St.regs.get.set_rip(rs, src, Word.add(64n, rip, XW.U64.from_nat(7n)))) :
       {XM.Mem.store_u64(Env.mem(e, xbytes), addr, _) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     mem.store_u64.ok(e, xbytes, addr, v, hcan))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs1, xb2, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, src)))),
      XE.Step.next{StateOf(e, rs1, xb2, bits)},
      es,
      (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, src)), Some{Env.mem(e, xb2)}, est) :
        {XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, _)) == XE.Step.next{StateOf(e, rs1, xb2, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xb2)), StateOf(e, rs1, xb2, bits), state.with_rm(e, rs, rs1, xbytes, xb2, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs1, xb2, bits), e2)

# X.push(r) & X.pop(r)
def step.push(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +r: U32, hr: {U32.is_lt(r, 16) == True{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.push(r, o), Xe.pure.push(r)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n)))),
      4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))),
      St.Bytes.store64(xbytes, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n)), XE.Regs.get(rs, r)), bits)):
  +rip = XE.Regs.rip(rs)
  +len = Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(len)))
  +rsp2 = Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))
  +rs2 = XE.Regs.set(rs1, 4, rsp2)
  +xb2 = St.Bytes.store64(xbytes, rsp2, XE.Regs.get(rs, r))
  +es = step.of_rex_opt(e, rs, xbytes, bits, 0, 0, Ob.Reg.hi(r),
    Sd.Byte.from_u32(U32.add(80, Ob.Reg.lo(r))), Nil{}, 14n, 13n, 1n,
    XS.Instr.push{r}, {==}, {==}, cs,
    (%Xe.pure.bs.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), o => Ob.Out.byte(U32.add(80, Ob.Reg.lo(r)), o),
       Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r)), Xe.pure.byte(U32.add(80, Ob.Reg.lo(r)))) :
       CodeSpan(_, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip); hc),
    +tail => Dc.decode.push(r, hr, tail))
  +ersp: {Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)) == rsp2 : Word(64n)} =
    Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, XW.U64.from_nat(8n)), XE.Regs.get(rs1, 4), XE.Regs.get(rs, 4),
      St.regs.get.set_rip(rs, 4, Word.add(64n, rip, XW.U64.from_nat(len))))
  +ev: {XE.Regs.get(rs1, r) == XE.Regs.get(rs, r) : Word(64n)} =
    St.regs.get.set_rip(rs, r, Word.add(64n, rip, XW.U64.from_nat(len)))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xb2, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.push(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XE.Regs.get(rs1, r)),
      XE.Step.next{StateOf(e, rs2, xb2, bits)},
      es,
      (%Equal.sym(Word(64n), Word.sub(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), rsp2, ersp) :
        {XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{XE.Regs.set(rs1, 4, _), m}, XM.Mem.store_u64(Env.mem(e, xbytes), _, XE.Regs.get(rs1, r)))) == XE.Step.next{StateOf(e, rs2, xb2, bits)} : XE.Step};
       %Equal.sym(Word(64n), XE.Regs.get(rs1, r), XE.Regs.get(rs, r), ev) :
        {XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs2, m}, XM.Mem.store_u64(Env.mem(e, xbytes), rsp2, _))) == XE.Step.next{StateOf(e, rs2, xb2, bits)} : XE.Step};
       %Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Env.mem(e, xbytes), rsp2, XE.Regs.get(rs, r)), Some{Env.mem(e, xb2)}, mem.store_u64.ok(e, xbytes, rsp2, XE.Regs.get(rs, r), hcan)) :
        {XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs2, m}, _)) == XE.Step.next{StateOf(e, rs2, xb2, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xb2)), StateOf(e, rs2, xb2, bits), state.with_rm(e, rs, rs2, xbytes, xb2, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xb2, bits), e2)

def step.pop(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +r: U32, hr: {U32.is_lt(r, 16) == True{} : Bool},
  hcan: {XM.Vmas.can(Env.vmas(e), XE.Regs.get(rs, 4), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.pop(r, o), Xe.pure.pop(r)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n)))),
      4, Word.add(64n, XE.Regs.get(rs, 4), XW.U64.from_nat(8n))), r, St.Bytes.load64(xbytes, XE.Regs.get(rs, 4))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +len = Nat.add(Dc.Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(len)))
  +rsp = XE.Regs.get(rs, 4)
  +rsp2 = Word.add(64n, rsp, XW.U64.from_nat(8n))
  +val = St.Bytes.load64(xbytes, rsp)
  +rs2 = XE.Regs.set(XE.Regs.set(rs1, 4, rsp2), r, val)
  +es = step.of_rex_opt(e, rs, xbytes, bits, 0, 0, Ob.Reg.hi(r),
    Sd.Byte.from_u32(U32.add(88, Ob.Reg.lo(r))), Nil{}, 14n, 13n, 1n,
    XS.Instr.pop{r}, {==}, {==}, cs,
    (%Xe.pure.bs.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), o => Ob.Out.byte(U32.add(88, Ob.Reg.lo(r)), o),
       Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r)), Xe.pure.byte(U32.add(88, Ob.Reg.lo(r)))) :
       CodeSpan(_, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip); hc),
    +tail => Dc.decode.pop(r, hr, tail))
  +ersp: {XE.Regs.get(rs1, 4) == rsp : Word(64n)} = St.regs.get.set_rip(rs, 4, Word.add(64n, rip, XW.U64.from_nat(len)))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.pop.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), r, Word.add(64n, XE.Regs.get(rs1, 4), XW.U64.from_nat(8n)), XM.Mem.load_u64(Env.mem(e, xbytes), XE.Regs.get(rs1, 4))),
      XE.Step.next{StateOf(e, rs2, xbytes, bits)},
      es,
      (%Equal.sym(Word(64n), XE.Regs.get(rs1, 4), rsp, ersp) :
        {XE.Exec.pop.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), r, Word.add(64n, _, XW.U64.from_nat(8n)), XM.Mem.load_u64(Env.mem(e, xbytes), _)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
       %Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), rsp), Some{val}, mem.load_u64.ok(e, xbytes, rsp, hcan)) :
        {XE.Exec.pop.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), r, rsp2, _) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xbytes)), StateOf(e, rs2, xbytes, bits), state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

# X.epilogue(): 3 steps (mov rsp, rbp; pop rbp; ret)
def Env.depth(e: Env) -> Nat:
  match e:
    case Env{_, _, _, _, _, _, _, _, depth, _, _, _, _, _, _}: depth

def Env.with_depth(e: Env, d: Nat) -> Env:
  match e:
    case Env{bss, lo, hi, m0, batch, p0, p1, nxt, _, pages, grows, calls, stdin, stdout, mode}:
      Env{bss, lo, hi, m0, batch, p0, p1, nxt, d, pages, grows, calls, stdin, stdout, mode}

def ret.state(e: Env, +rs_s: XE.Regs, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>, +ret_addr: Word(64n), +rsp2: Word(64n)) ->
  {XE.Exec.ret.of(Some{ret_addr}, StateOf(e, rs_s, xbytes, bits), rs, Env.mem(e, xbytes), rsp2) ==
   XE.Step.next{StateOf(Env.with_depth(e, Nat.sub(Env.depth(e), 1n)), XE.Regs.set_rip(XE.Regs.set(rs, 4, rsp2), ret_addr), xbytes, bits)} : XE.Step}:
  match e:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def step.epilogue(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  hcan0: {XM.Vmas.can(Env.vmas(e), XE.Regs.get(rs, 5), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  hcan1: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 5), XW.U64.from_nat(8n)), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.epilogue(o), Xe.pure.epilogue()), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(3n, StateOf(e, rs, xbytes, bits),
    StateOf(Env.with_depth(e, Nat.sub(Env.depth(e), 1n)),
      XE.Regs.set_rip(
        XE.Regs.set(
          XE.Regs.set_rip(
            XE.Regs.set(XE.Regs.set(XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(3n))), 4, XE.Regs.get(rs, 5)),
              Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))), 4, Word.add(64n, XE.Regs.get(rs, 5), XW.U64.from_nat(8n))), 5, St.Bytes.load64(xbytes, XE.Regs.get(rs, 5))),
            Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(5n))),
          4, Word.add(64n, Word.add(64n, XE.Regs.get(rs, 5), XW.U64.from_nat(8n)), XW.U64.from_nat(8n))),
        St.Bytes.load64(xbytes, Word.add(64n, XE.Regs.get(rs, 5), XW.U64.from_nat(8n)))),
      xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rbp = XE.Regs.get(rs, 5)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(3n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +rs2 = XE.Regs.set(rs1, 4, rbp)
  +rip2 = Word.add(64n, rip, XW.U64.from_nat(4n))
  +rs3 = XE.Regs.set_rip(rs2, rip2)
  +rsp1 = Word.add(64n, rbp, XW.U64.from_nat(8n))
  +old_rbp = St.Bytes.load64(xbytes, rbp)
  +rs4 = XE.Regs.set(XE.Regs.set(rs3, 4, rsp1), 5, old_rbp)
  +rip3 = Word.add(64n, rip, XW.U64.from_nat(5n))
  +rs5 = XE.Regs.set_rip(rs4, rip3)
  +rsp2 = Word.add(64n, rsp1, XW.U64.from_nat(8n))
  +ret_addr = St.Bytes.load64(xbytes, rsp1)
  +rs6 = XE.Regs.set_rip(XE.Regs.set(rs5, 4, rsp2), ret_addr)
  +bs1: Bs() = [Sd.Byte.from_u32(72), Sd.Byte.from_u32(137), Sd.Byte.from_u32(236)]
  +bs23: Bs() = [Sd.Byte.from_u32(93), Sd.Byte.from_u32(195)]
  +hc1 = code_span.l(bs1, bs23, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip, hc)
  +hc23 = code_span.r(bs1, bs23, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip, hc)
  +hc2 = code_span.l([Sd.Byte.from_u32(93)], [Sd.Byte.from_u32(195)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip1, hc23)
  +hc3_a = code_span.r([Sd.Byte.from_u32(93)], [Sd.Byte.from_u32(195)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip1, hc23)
  +hc3: CodeSpan([Sd.Byte.from_u32(195)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), rip2) =
    (%add.rip.assoc(rip, 3n, 1n) : CodeSpan([Sd.Byte.from_u32(195)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), _); hc3_a)
  # Step 1: mov rsp, rbp
  +s1 = step.rr64.mov(e, rs, xbytes, bits, 4, 5, {==}, {==}, cs, hc1)
  # Step 2: pop rbp
  +erip2: {XE.Regs.rip(rs2) == rip1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs2), XE.Regs.rip(rs1), rip1, St.regs.rip.set(rs1, 4, rbp, {==}), regs.rip.set_rip(rs, rip1))
  +hc2_r: CodeSpan([Sd.Byte.from_u32(93)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs2)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs2), rip1, erip2) : CodeSpan([Sd.Byte.from_u32(93)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), _); hc2)
  +es2 = step.of(e, rs2, xbytes, bits, Sd.Byte.from_u32(93), Nil{}, 14n, 1n, XS.Instr.pop{5}, {==}, cs, hc2_r, +tail => {==})
  +erip2_add: {Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(1n)) == rip2 : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(1n)), Word.add(64n, rip1, XW.U64.from_nat(1n)), rip2,
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(1n)), XE.Regs.rip(rs2), rip1, erip2), add.rip.assoc(rip, 3n, 1n))
  +rs3_raw = XE.Regs.set_rip(rs2, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(1n)))
  +ers3: {rs3_raw == rs3 : XE.Regs} =
    Equal.cong(Word(64n), XE.Regs, z => XE.Regs.set_rip(rs2, z), Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(1n)), rip2, erip2_add)
  +eg4_2: {XE.Regs.get(rs3_raw, 4) == rbp : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs3_raw, 4), XE.Regs.get(rs2, 4), rbp,
      St.regs.get.set_rip(rs2, 4, Word.add(64n, XE.Regs.rip(rs2), XW.U64.from_nat(1n))),
      St.regs.get.set.eq(rs1, 4, rbp, {==}))
  +step2: {XE.Exec.step(StateOf(e, rs2, xbytes, bits)) == XE.Step.next{StateOf(e, rs4, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs2, xbytes, bits)),
      XE.Exec.pop.of(StateOf(e, rs2, xbytes, bits), rs3_raw, Env.mem(e, xbytes), 5, Word.add(64n, XE.Regs.get(rs3_raw, 4), XW.U64.from_nat(8n)), XM.Mem.load_u64(Env.mem(e, xbytes), XE.Regs.get(rs3_raw, 4))),
      XE.Step.next{StateOf(e, rs4, xbytes, bits)},
      es2,
      (%Equal.sym(Word(64n), XE.Regs.get(rs3_raw, 4), rbp, eg4_2) :
        {XE.Exec.pop.of(StateOf(e, rs2, xbytes, bits), rs3_raw, Env.mem(e, xbytes), 5, Word.add(64n, _, XW.U64.from_nat(8n)), XM.Mem.load_u64(Env.mem(e, xbytes), _)) == XE.Step.next{StateOf(e, rs4, xbytes, bits)} : XE.Step};
       %Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), rbp), Some{old_rbp}, mem.load_u64.ok(e, xbytes, rbp, hcan0)) :
        {XE.Exec.pop.of(StateOf(e, rs2, xbytes, bits), rs3_raw, Env.mem(e, xbytes), 5, rsp1, _) == XE.Step.next{StateOf(e, rs4, xbytes, bits)} : XE.Step};
       %Equal.sym(XE.Regs, rs3_raw, rs3, ers3) :
        {XE.Step.next{XE.State.with_rm(StateOf(e, rs2, xbytes, bits), XE.Regs.set(XE.Regs.set(_, 4, rsp1), 5, old_rbp), Env.mem(e, xbytes))} == XE.Step.next{StateOf(e, rs4, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs2, xbytes, bits), rs4, Env.mem(e, xbytes)), StateOf(e, rs4, xbytes, bits), state.with_rm(e, rs2, rs4, xbytes, xbytes, bits))))
  # Step 3: ret
  +erip4: {XE.Regs.rip(rs4) == rip2 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.rip(rs4), XE.Regs.rip(XE.Regs.set(rs3, 4, rsp1)), rip2,
      St.regs.rip.set(XE.Regs.set(rs3, 4, rsp1), 5, old_rbp, {==}),
      Equal.trans(Word(64n), XE.Regs.rip(XE.Regs.set(rs3, 4, rsp1)), XE.Regs.rip(rs3), rip2,
        St.regs.rip.set(rs3, 4, rsp1, {==}), regs.rip.set_rip(rs2, rip2)))
  +hc3_r: CodeSpan([Sd.Byte.from_u32(195)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs4)) =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs4), rip2, erip4) : CodeSpan([Sd.Byte.from_u32(195)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), _); hc3)
  +es3 = step.of(e, rs4, xbytes, bits, Sd.Byte.from_u32(195), Nil{}, 14n, 1n, XS.Instr.ret{}, {==}, cs, hc3_r, +tail => {==})
  +erip4_add: {Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(1n)) == rip3 : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(1n)), Word.add(64n, rip2, XW.U64.from_nat(1n)), rip3,
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(1n)), XE.Regs.rip(rs4), rip2, erip4), add.rip.assoc(rip, 4n, 1n))
  +rs5_raw = XE.Regs.set_rip(rs4, Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(1n)))
  +ers5: {rs5_raw == rs5 : XE.Regs} =
    Equal.cong(Word(64n), XE.Regs, z => XE.Regs.set_rip(rs4, z), Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(1n)), rip3, erip4_add)
  +eg4_3: {XE.Regs.get(rs5_raw, 4) == rsp1 : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs5_raw, 4), XE.Regs.get(rs4, 4), rsp1,
      St.regs.get.set_rip(rs4, 4, Word.add(64n, XE.Regs.rip(rs4), XW.U64.from_nat(1n))),
      Equal.trans(Word(64n), XE.Regs.get(rs4, 4), XE.Regs.get(XE.Regs.set(rs3, 4, rsp1), 4), rsp1,
        St.regs.get.set.ne(XE.Regs.set(rs3, 4, rsp1), 5, 4, old_rbp, {==}, {==}, {==}),
        St.regs.get.set.eq(rs3, 4, rsp1, {==})))
  +step3: {XE.Exec.step(StateOf(e, rs4, xbytes, bits)) == XE.Step.next{StateOf(Env.with_depth(e, Nat.sub(Env.depth(e), 1n)), rs6, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs4, xbytes, bits)),
      XE.Exec.ret.of(XM.Mem.load_u64(Env.mem(e, xbytes), XE.Regs.get(rs5_raw, 4)), StateOf(e, rs4, xbytes, bits), rs5_raw, Env.mem(e, xbytes), Word.add(64n, XE.Regs.get(rs5_raw, 4), XW.U64.from_nat(8n))),
      XE.Step.next{StateOf(Env.with_depth(e, Nat.sub(Env.depth(e), 1n)), rs6, xbytes, bits)},
      es3,
      (%Equal.sym(Word(64n), XE.Regs.get(rs5_raw, 4), rsp1, eg4_3) :
        {XE.Exec.ret.of(XM.Mem.load_u64(Env.mem(e, xbytes), _), StateOf(e, rs4, xbytes, bits), rs5_raw, Env.mem(e, xbytes), Word.add(64n, _, XW.U64.from_nat(8n))) ==
         XE.Step.next{StateOf(Env.with_depth(e, Nat.sub(Env.depth(e), 1n)), rs6, xbytes, bits)} : XE.Step};
       %Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), rsp1), Some{ret_addr}, mem.load_u64.ok(e, xbytes, rsp1, hcan1)) :
        {XE.Exec.ret.of(_, StateOf(e, rs4, xbytes, bits), rs5_raw, Env.mem(e, xbytes), rsp2) ==
         XE.Step.next{StateOf(Env.with_depth(e, Nat.sub(Env.depth(e), 1n)), rs6, xbytes, bits)} : XE.Step};
       %Equal.sym(XE.Regs, rs5_raw, rs5, ers5) :
        {XE.Exec.ret.of(Some{ret_addr}, StateOf(e, rs4, xbytes, bits), _, Env.mem(e, xbytes), rsp2) ==
         XE.Step.next{StateOf(Env.with_depth(e, Nat.sub(Env.depth(e), 1n)), rs6, xbytes, bits)} : XE.Step};
       ret.state(e, rs4, rs5, xbytes, bits, ret_addr, rsp2)))
  XSt.steps.trans(1n, 2n, StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), StateOf(Env.with_depth(e, Nat.sub(Env.depth(e), 1n)), rs6, xbytes, bits),
    s1, XSt.steps.trans(1n, 1n, StateOf(e, rs2, xbytes, bits), StateOf(e, rs4, xbytes, bits), StateOf(Env.with_depth(e, Nat.sub(Env.depth(e), 1n)), rs6, xbytes, bits),
      XSt.steps.one(StateOf(e, rs2, xbytes, bits), StateOf(e, rs4, xbytes, bits), step2),
      XSt.steps.one(StateOf(e, rs4, xbytes, bits), StateOf(Env.with_depth(e, Nat.sub(Env.depth(e), 1n)), rs6, xbytes, bits), step3)))

# 4C. Indexed memory, byte load/store, jumps, lea/sub/cmp_fn_ty, and virtual slots
# ---------------------------------------------------------------------------------

# X.load_idx(11, 12, 11, disp): mov r11, [r12 + r11 + sext32(disp)]
def step.load_idx.r12.ok(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +disp: U32,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.sext32(H.bits(disp))), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.load_idx(11, 12, 11, disp, o), Xe.pure.load_idx(11, 12, 11, disp)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(8n))), 11,
      St.Bytes.load64(xbytes, Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.sext32(H.bits(disp))))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(8n)))
  +addr = Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.sext32(H.bits(disp)))
  +val = St.Bytes.load64(xbytes, addr)
  +rs2 = XE.Regs.set(rs1, 11, val)
  +ea: XS.Ea = XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.sext32(H.bits(disp))}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 1, 1, 1)),
    Con{Sd.Byte.from_u32(139), Con{Sd.Byte.from_u32(Ob.ModRM(2, 11, 4)), Con{Sd.Byte.from_u32(Ob.Sib(0, 11, 12)), Ob.Four(disp, Nil{})}}},
    7n, 8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{11}, XS.Op.mem{ea}}, {==}, cs, hc,
    +tail => Dc.decode.load_idx.r12(disp, tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.sext32(H.bits(disp))), addr,
      ea.base_idx(rs1, 12, 11, XW.U64.sext32(H.bits(disp))),
      (%Equal.sym(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs, 12, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
        {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs1, 11)), XW.U64.sext32(H.bits(disp))) == addr : Word(64n)};
       %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
        {Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), _), XW.U64.sext32(H.bits(disp))) == addr : Word(64n)}; {==}))
  +eld: {XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{val} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Env.mem(e, xbytes), addr), Some{val},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      mem.load_u64.ok(e, xbytes, addr, hcan))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{11}, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
      XE.Step.next{StateOf(e, rs2, xbytes, bits)}, es,
      (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{val}, eld) :
        {XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{11}, _) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xbytes)), StateOf(e, rs2, xbytes, bits), state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

def step.load_idx.r12.trap(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +disp: U32,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.sext32(H.bits(disp))), XW.U64.from_nat(8n), True{}, False{}, False{}) == False{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.load_idx(11, 12, 11, disp, o), Xe.pure.load_idx(11, 12, 11, disp)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.trap{} : XE.Step}:
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(8n)))
  +addr = Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.sext32(H.bits(disp)))
  +ea: XS.Ea = XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.sext32(H.bits(disp))}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 1, 1, 1)),
    Con{Sd.Byte.from_u32(139), Con{Sd.Byte.from_u32(Ob.ModRM(2, 11, 4)), Con{Sd.Byte.from_u32(Ob.Sib(0, 11, 12)), Ob.Four(disp, Nil{})}}},
    7n, 8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{11}, XS.Op.mem{ea}}, {==}, cs, hc,
    +tail => Dc.decode.load_idx.r12(disp, tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.sext32(H.bits(disp))), addr,
      ea.base_idx(rs1, 12, 11, XW.U64.sext32(H.bits(disp))),
      (%Equal.sym(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs, 12, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
        {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs1, 11)), XW.U64.sext32(H.bits(disp))) == addr : Word(64n)};
       %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
        {Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), _), XW.U64.sext32(H.bits(disp))) == addr : Word(64n)}; {==}))
  +eld: {XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == None{} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Env.mem(e, xbytes), addr), None{},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      mem.load_u64.fail(e, xbytes, addr, hcan))
  Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
    XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{11}, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
    XE.Step.trap{}, es,
    (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), None{}, eld) :
      {XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{11}, _) == XE.Step.trap{} : XE.Step}; {==}))

# X.store_idx(12, 11, disp, 3): mov [r12 + r11 + sext32(disp)], rbx
def step.store_idx.r12.ok(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +disp: U32,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.sext32(H.bits(disp))), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.store_idx(12, 11, disp, 3, o), Xe.pure.store_idx(12, 11, disp, 3)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(8n))),
      St.Bytes.store64(xbytes, Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.sext32(H.bits(disp))), XE.Regs.get(rs, 3)), bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(8n)))
  +addr = Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.sext32(H.bits(disp)))
  +v = XE.Regs.get(rs, 3)
  +xb2 = St.Bytes.store64(xbytes, addr, v)
  +ea: XS.Ea = XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.sext32(H.bits(disp))}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 0, 1, 1)),
    Con{Sd.Byte.from_u32(137), Con{Sd.Byte.from_u32(Ob.ModRM(2, 3, 4)), Con{Sd.Byte.from_u32(Ob.Sib(0, 11, 12)), Ob.Four(disp, Nil{})}}},
    7n, 8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{ea}, XS.Op.reg{3}}, {==}, cs, hc,
    +tail => Dc.decode.store_idx.r12(disp, tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.sext32(H.bits(disp))), addr,
      ea.base_idx(rs1, 12, 11, XW.U64.sext32(H.bits(disp))),
      (%Equal.sym(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs, 12, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
        {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs1, 11)), XW.U64.sext32(H.bits(disp))) == addr : Word(64n)};
       %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
        {Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), _), XW.U64.sext32(H.bits(disp))) == addr : Word(64n)}; {==}))
  +est: {XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>} =
    (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), addr, eaddr) : {XM.Mem.store_u64(Env.mem(e, xbytes), _, XE.Regs.get(rs1, 3)) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, 3), v, St.regs.get.set_rip(rs, 3, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
       {XM.Mem.store_u64(Env.mem(e, xbytes), addr, _) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     mem.store_u64.ok(e, xbytes, addr, v, hcan))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs1, xb2, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)))),
      XE.Step.next{StateOf(e, rs1, xb2, bits)}, es,
      (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)), Some{Env.mem(e, xb2)}, est) :
        {XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, _)) == XE.Step.next{StateOf(e, rs1, xb2, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xb2)), StateOf(e, rs1, xb2, bits), state.with_rm(e, rs, rs1, xbytes, xb2, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs1, xb2, bits), e2)

def step.store_idx.r12.trap(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +disp: U32,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.sext32(H.bits(disp))), XW.U64.from_nat(8n), False{}, True{}, False{}) == False{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.store_idx(12, 11, disp, 3, o), Xe.pure.store_idx(12, 11, disp, 3)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.trap{} : XE.Step}:
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(8n)))
  +addr = Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.sext32(H.bits(disp)))
  +ea: XS.Ea = XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.sext32(H.bits(disp))}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 0, 1, 1)),
    Con{Sd.Byte.from_u32(137), Con{Sd.Byte.from_u32(Ob.ModRM(2, 3, 4)), Con{Sd.Byte.from_u32(Ob.Sib(0, 11, 12)), Ob.Four(disp, Nil{})}}},
    7n, 8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{ea}, XS.Op.reg{3}}, {==}, cs, hc,
    +tail => Dc.decode.store_idx.r12(disp, tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.sext32(H.bits(disp))), addr,
      ea.base_idx(rs1, 12, 11, XW.U64.sext32(H.bits(disp))),
      (%Equal.sym(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs, 12, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
        {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs1, 11)), XW.U64.sext32(H.bits(disp))) == addr : Word(64n)};
       %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
        {Word.add(64n, Word.add(64n, XE.Regs.get(rs, 12), _), XW.U64.sext32(H.bits(disp))) == addr : Word(64n)}; {==}))
  +est: {XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)) == None{} : Maybe<&2, XM.Mem>} =
    (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), addr, eaddr) : {XM.Mem.store_u64(Env.mem(e, xbytes), _, XE.Regs.get(rs1, 3)) == None{} : Maybe<&2, XM.Mem>};
     mem.store_u64.fail(e, xbytes, addr, XE.Regs.get(rs1, 3), hcan))
  Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
    XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)))),
    XE.Step.trap{}, es,
    (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)), None{}, est) :
      {XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, _)) == XE.Step.trap{} : XE.Step}; {==}))

# X.load_idx(11, 13, 11, 0) & X.store_idx(13, 11, 0, 3) (flat memory 1)
def step.load_idx.r13.ok(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 13), XE.Regs.get(rs, 11)), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.load_idx(11, 13, 11, 0, o), Xe.pure.load_idx(11, 13, 11, 0)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(8n))), 11,
      St.Bytes.load64(xbytes, Word.add(64n, XE.Regs.get(rs, 13), XE.Regs.get(rs, 11)))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(8n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 13), XE.Regs.get(rs, 11))
  +val = St.Bytes.load64(xbytes, addr)
  +rs2 = XE.Regs.set(rs1, 11, val)
  +ea: XS.Ea = XS.Ea.mem{Some{13}, Some{11}, 1, XW.U64.zero()}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 1, 1, 1)),
    Con{Sd.Byte.from_u32(139), Con{Sd.Byte.from_u32(Ob.ModRM(2, 11, 4)), Con{Sd.Byte.from_u32(Ob.Sib(0, 11, 13)), Ob.Four(0, Nil{})}}},
    7n, 8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{11}, XS.Op.mem{ea}}, {==}, cs, hc,
    +tail => Dc.decode.load_idx.r13(tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), XW.U64.zero()), addr,
      ea.base_idx(rs1, 13, 11, XW.U64.zero()),
      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), XW.U64.zero()),
        Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), addr,
        W.adc.zero(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11))),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), St.regs.get.set_rip(rs, 13, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
          {Word.add(64n, _, XE.Regs.get(rs1, 11)) == addr : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
          {Word.add(64n, XE.Regs.get(rs, 13), _) == addr : Word(64n)}; {==})))
  +eld: {XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{val} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Env.mem(e, xbytes), addr), Some{val},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      mem.load_u64.ok(e, xbytes, addr, hcan))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{11}, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
      XE.Step.next{StateOf(e, rs2, xbytes, bits)}, es,
      (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{val}, eld) :
        {XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{11}, _) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs2, Env.mem(e, xbytes)), StateOf(e, rs2, xbytes, bits), state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

def step.load_idx.r13.trap(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 13), XE.Regs.get(rs, 11)), XW.U64.from_nat(8n), True{}, False{}, False{}) == False{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.load_idx(11, 13, 11, 0, o), Xe.pure.load_idx(11, 13, 11, 0)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.trap{} : XE.Step}:
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(8n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 13), XE.Regs.get(rs, 11))
  +ea: XS.Ea = XS.Ea.mem{Some{13}, Some{11}, 1, XW.U64.zero()}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 1, 1, 1)),
    Con{Sd.Byte.from_u32(139), Con{Sd.Byte.from_u32(Ob.ModRM(2, 11, 4)), Con{Sd.Byte.from_u32(Ob.Sib(0, 11, 13)), Ob.Four(0, Nil{})}}},
    7n, 8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{11}, XS.Op.mem{ea}}, {==}, cs, hc,
    +tail => Dc.decode.load_idx.r13(tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), XW.U64.zero()), addr,
      ea.base_idx(rs1, 13, 11, XW.U64.zero()),
      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), XW.U64.zero()),
        Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), addr,
        W.adc.zero(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11))),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), St.regs.get.set_rip(rs, 13, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
          {Word.add(64n, _, XE.Regs.get(rs1, 11)) == addr : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
          {Word.add(64n, XE.Regs.get(rs, 13), _) == addr : Word(64n)}; {==})))
  +eld: {XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == None{} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Env.mem(e, xbytes), addr), None{},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      mem.load_u64.fail(e, xbytes, addr, hcan))
  Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
    XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{11}, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
    XE.Step.trap{}, es,
    (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), None{}, eld) :
      {XE.Exec.mov.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.Width.w64{}, XS.Op.reg{11}, _) == XE.Step.trap{} : XE.Step}; {==}))

def step.store_idx.r13.ok(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 13), XE.Regs.get(rs, 11)), XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.store_idx(13, 11, 0, 3, o), Xe.pure.store_idx(13, 11, 0, 3)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(8n))),
      St.Bytes.store64(xbytes, Word.add(64n, XE.Regs.get(rs, 13), XE.Regs.get(rs, 11)), XE.Regs.get(rs, 3)), bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(8n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 13), XE.Regs.get(rs, 11))
  +v = XE.Regs.get(rs, 3)
  +xb2 = St.Bytes.store64(xbytes, addr, v)
  +ea: XS.Ea = XS.Ea.mem{Some{13}, Some{11}, 1, XW.U64.zero()}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 0, 1, 1)),
    Con{Sd.Byte.from_u32(137), Con{Sd.Byte.from_u32(Ob.ModRM(2, 3, 4)), Con{Sd.Byte.from_u32(Ob.Sib(0, 11, 13)), Ob.Four(0, Nil{})}}},
    7n, 8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{ea}, XS.Op.reg{3}}, {==}, cs, hc,
    +tail => Dc.decode.store_idx.r13(tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), XW.U64.zero()), addr,
      ea.base_idx(rs1, 13, 11, XW.U64.zero()),
      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), XW.U64.zero()),
        Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), addr,
        W.adc.zero(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11))),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), St.regs.get.set_rip(rs, 13, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
          {Word.add(64n, _, XE.Regs.get(rs1, 11)) == addr : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
          {Word.add(64n, XE.Regs.get(rs, 13), _) == addr : Word(64n)}; {==})))
  +est: {XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>} =
    (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), addr, eaddr) : {XM.Mem.store_u64(Env.mem(e, xbytes), _, XE.Regs.get(rs1, 3)) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     %Equal.sym(Word(64n), XE.Regs.get(rs1, 3), v, St.regs.get.set_rip(rs, 3, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
       {XM.Mem.store_u64(Env.mem(e, xbytes), addr, _) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     mem.store_u64.ok(e, xbytes, addr, v, hcan))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs1, xb2, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)))),
      XE.Step.next{StateOf(e, rs1, xb2, bits)}, es,
      (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)), Some{Env.mem(e, xb2)}, est) :
        {XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, _)) == XE.Step.next{StateOf(e, rs1, xb2, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xb2)), StateOf(e, rs1, xb2, bits), state.with_rm(e, rs, rs1, xbytes, xb2, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs1, xb2, bits), e2)

def step.store_idx.r13.trap(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 13), XE.Regs.get(rs, 11)), XW.U64.from_nat(8n), False{}, True{}, False{}) == False{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Xe.pure.bs(o => Ob.X.store_idx(13, 11, 0, 3, o), Xe.pure.store_idx(13, 11, 0, 3)), Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.trap{} : XE.Step}:
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(8n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 13), XE.Regs.get(rs, 11))
  +ea: XS.Ea = XS.Ea.mem{Some{13}, Some{11}, 1, XW.U64.zero()}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(Ob.Rex(1, 0, 1, 1)),
    Con{Sd.Byte.from_u32(137), Con{Sd.Byte.from_u32(Ob.ModRM(2, 3, 4)), Con{Sd.Byte.from_u32(Ob.Sib(0, 11, 13)), Ob.Four(0, Nil{})}}},
    7n, 8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{ea}, XS.Op.reg{3}}, {==}, cs, hc,
    +tail => Dc.decode.store_idx.r13(tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), XW.U64.zero()), addr,
      ea.base_idx(rs1, 13, 11, XW.U64.zero()),
      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), XW.U64.zero()),
        Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11)), addr,
        W.adc.zero(64n, Word.add(64n, XE.Regs.get(rs1, 13), XE.Regs.get(rs1, 11))),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 13), XE.Regs.get(rs, 13), St.regs.get.set_rip(rs, 13, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
          {Word.add(64n, _, XE.Regs.get(rs1, 11)) == addr : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(8n)))) :
          {Word.add(64n, XE.Regs.get(rs, 13), _) == addr : Word(64n)}; {==})))
  +est: {XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)) == None{} : Maybe<&2, XM.Mem>} =
    (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), addr, eaddr) : {XM.Mem.store_u64(Env.mem(e, xbytes), _, XE.Regs.get(rs1, 3)) == None{} : Maybe<&2, XM.Mem>};
     mem.store_u64.fail(e, xbytes, addr, XE.Regs.get(rs1, 3), hcan))
  Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
    XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)))),
    XE.Step.trap{}, es,
    (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XE.Regs.get(rs1, 3)), None{}, est) :
      {XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, _)) == XE.Step.trap{} : XE.Step}; {==}))

# X.load8_r11: [79, 15, 182, 28, 28] -> movzx r11, byte [r12 + r11]
def step.load8_r11.ok(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.one(), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan([Sd.Byte.from_u32(79), Sd.Byte.from_u32(15), Sd.Byte.from_u32(182), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(5n))), 11,
      XW.U64.of_u8(XM.Bytes.get(xbytes, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11))))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(5n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11))
  +val = XW.U64.of_u8(XM.Bytes.get(xbytes, addr))
  +rs2 = XE.Regs.set(rs1, 11, val)
  +ea: XS.Ea = XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.zero()}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(79), [Sd.Byte.from_u32(15), Sd.Byte.from_u32(182), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)],
    10n, 5n, XS.Instr.movzx8{XS.Width.w64{}, 11, XS.Op.mem{ea}}, {==}, cs, hc, +tail => {==})
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.zero()), addr,
      ea.base_idx(rs1, 12, 11, XW.U64.zero()),
      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.zero()),
        Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), addr,
        W.adc.zero(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11))),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs, 12, Word.add(64n, rip, XW.U64.from_nat(5n)))) :
          {Word.add(64n, _, XE.Regs.get(rs1, 11)) == addr : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(5n)))) :
          {Word.add(64n, XE.Regs.get(rs, 12), _) == addr : Word(64n)}; {==})))
  +eld: {XM.Mem.load_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{XM.Bytes.get(xbytes, addr)} : Maybe<&2, Word(8n)>} =
    Equal.trans(Maybe<&2, Word(8n)>, XM.Mem.load_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u8(Env.mem(e, xbytes), addr), Some{XM.Bytes.get(xbytes, addr)},
      Equal.cong(Word(64n), Maybe<&2, Word(8n)>, z => XM.Mem.load_u8(Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      mem.load_u8.ok(e, xbytes, addr, hcan))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.movzx.of(StateOf(e, rs, xbytes, bits), rs1, XS.Width.w64{}, 11, Maybe.map(&2, Word(8n), Word(64n), v => XW.U64.of_u8(v), XM.Mem.load_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)))),
      XE.Step.next{StateOf(e, rs2, xbytes, bits)}, es,
      (%Equal.sym(Maybe<&2, Word(8n)>, XM.Mem.load_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{XM.Bytes.get(xbytes, addr)}, eld) :
        {XE.Exec.movzx.of(StateOf(e, rs, xbytes, bits), rs1, XS.Width.w64{}, 11, Maybe.map(&2, Word(8n), Word(64n), v => XW.U64.of_u8(v), _)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(StateOf(e, rs, xbytes, bits), rs2), StateOf(e, rs2, xbytes, bits), state.with_r(e, rs, rs2, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

def step.load8_r11.trap(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.one(), True{}, False{}, False{}) == False{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan([Sd.Byte.from_u32(79), Sd.Byte.from_u32(15), Sd.Byte.from_u32(182), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.trap{} : XE.Step}:
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(5n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11))
  +ea: XS.Ea = XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.zero()}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(79), [Sd.Byte.from_u32(15), Sd.Byte.from_u32(182), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)],
    10n, 5n, XS.Instr.movzx8{XS.Width.w64{}, 11, XS.Op.mem{ea}}, {==}, cs, hc, +tail => {==})
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.zero()), addr,
      ea.base_idx(rs1, 12, 11, XW.U64.zero()),
      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.zero()),
        Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), addr,
        W.adc.zero(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11))),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs, 12, Word.add(64n, rip, XW.U64.from_nat(5n)))) :
          {Word.add(64n, _, XE.Regs.get(rs1, 11)) == addr : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(5n)))) :
          {Word.add(64n, XE.Regs.get(rs, 12), _) == addr : Word(64n)}; {==})))
  +eld: {XM.Mem.load_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == None{} : Maybe<&2, Word(8n)>} =
    Equal.trans(Maybe<&2, Word(8n)>, XM.Mem.load_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u8(Env.mem(e, xbytes), addr), None{},
      Equal.cong(Word(64n), Maybe<&2, Word(8n)>, z => XM.Mem.load_u8(Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      mem.load_u8.fail(e, xbytes, addr, hcan))
  Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
    XE.Exec.movzx.of(StateOf(e, rs, xbytes, bits), rs1, XS.Width.w64{}, 11, Maybe.map(&2, Word(8n), Word(64n), v => XW.U64.of_u8(v), XM.Mem.load_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)))),
    XE.Step.trap{}, es,
    (%Equal.sym(Maybe<&2, Word(8n)>, XM.Mem.load_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), None{}, eld) :
      {XE.Exec.movzx.of(StateOf(e, rs, xbytes, bits), rs1, XS.Width.w64{}, 11, Maybe.map(&2, Word(8n), Word(64n), v => XW.U64.of_u8(v), _)) == XE.Step.trap{} : XE.Step}; {==}))

# X.store8_r11_bl: [67, 136, 28, 28] -> mov byte [r12 + r11], bl
def lo8.of_u8(b: Word(8n)) -> {XW.U64.lo8(XW.U64.of_u8(b)) == b : Word(8n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def step.store8_r11_bl.ok(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.one(), False{}, True{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(136), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(4n))),
      XM.Bytes.set(xbytes, Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.lo8(XE.Regs.get(rs, 3))), bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(4n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11))
  +b = XW.U64.lo8(XE.Regs.get(rs, 3))
  +xb2 = XM.Bytes.set(xbytes, addr, b)
  +ea: XS.Ea = XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.zero()}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(67), [Sd.Byte.from_u32(136), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)],
    11n, 4n, XS.Instr.mov{XS.Width.w8{}, XS.Op.mem{ea}, XS.Op.reg{3}}, {==}, cs, hc, +tail => {==})
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.zero()), addr,
      ea.base_idx(rs1, 12, 11, XW.U64.zero()),
      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.zero()),
        Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), addr,
        W.adc.zero(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11))),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs, 12, Word.add(64n, rip, XW.U64.from_nat(4n)))) :
          {Word.add(64n, _, XE.Regs.get(rs1, 11)) == addr : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(4n)))) :
          {Word.add(64n, XE.Regs.get(rs, 12), _) == addr : Word(64n)}; {==})))
  +eb: {XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3)))) == b : Word(8n)} =
    Equal.trans(Word(8n), XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3)))), XW.U64.lo8(XE.Regs.get(rs1, 3)), b,
      lo8.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3))),
      Equal.cong(Word(64n), Word(8n), z => XW.U64.lo8(z), XE.Regs.get(rs1, 3), XE.Regs.get(rs, 3),
        St.regs.get.set_rip(rs, 3, Word.add(64n, rip, XW.U64.from_nat(4n)))))
  +est: {XM.Mem.store_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3))))) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>} =
    (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), addr, eaddr) : {XM.Mem.store_u8(Env.mem(e, xbytes), _, XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3))))) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     %Equal.sym(Word(8n), XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3)))), b, eb) : {XM.Mem.store_u8(Env.mem(e, xbytes), addr, _) == Some{Env.mem(e, xb2)} : Maybe<&2, XM.Mem>};
     mem.store_u8.ok(e, xbytes, addr, b, hcan))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs1, xb2, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, XM.Mem.store_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3))))))),
      XE.Step.next{StateOf(e, rs1, xb2, bits)}, es,
      (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3))))), Some{Env.mem(e, xb2)}, est) :
        {XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, _)) == XE.Step.next{StateOf(e, rs1, xb2, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_rm(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xb2)), StateOf(e, rs1, xb2, bits), state.with_rm(e, rs, rs1, xbytes, xb2, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs1, xb2, bits), e2)

def step.store8_r11_bl.trap(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11)), XW.U64.one(), False{}, True{}, False{}) == False{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(136), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)], Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.trap{} : XE.Step}:
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(4n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 12), XE.Regs.get(rs, 11))
  +ea: XS.Ea = XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.zero()}
  +es = step.of(e, rs, xbytes, bits,
    Sd.Byte.from_u32(67), [Sd.Byte.from_u32(136), Sd.Byte.from_u32(28), Sd.Byte.from_u32(28)],
    11n, 4n, XS.Instr.mov{XS.Width.w8{}, XS.Op.mem{ea}, XS.Op.reg{3}}, {==}, cs, hc, +tail => {==})
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.zero()), addr,
      ea.base_idx(rs1, 12, 11, XW.U64.zero()),
      Equal.trans(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), XW.U64.zero()),
        Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11)), addr,
        W.adc.zero(64n, Word.add(64n, XE.Regs.get(rs1, 12), XE.Regs.get(rs1, 11))),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 12), XE.Regs.get(rs, 12), St.regs.get.set_rip(rs, 12, Word.add(64n, rip, XW.U64.from_nat(4n)))) :
          {Word.add(64n, _, XE.Regs.get(rs1, 11)) == addr : Word(64n)};
         %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(4n)))) :
          {Word.add(64n, XE.Regs.get(rs, 12), _) == addr : Word(64n)}; {==})))
  +est: {XM.Mem.store_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3))))) == None{} : Maybe<&2, XM.Mem>} =
    (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), addr, eaddr) : {XM.Mem.store_u8(Env.mem(e, xbytes), _, XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3))))) == None{} : Maybe<&2, XM.Mem>};
     mem.store_u8.fail(e, xbytes, addr, XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3)))), hcan))
  Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
    XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, XM.Mem.store_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3))))))),
    XE.Step.trap{}, es,
    (%Equal.sym(Maybe<&2, XM.Mem>, XM.Mem.store_u8(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea), XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(XE.Regs.get(rs1, 3))))), None{}, est) :
      {XE.Step.of_write(StateOf(e, rs, xbytes, bits), Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m}, _)) == XE.Step.trap{} : XE.Step}; {==}))

# Control & frame micro-steps: jmp rel32, je rel32, lea rcx, [rbp+disp], sub rsp, imm32, cmp qword [r14+r11+8], t
def regs.set_rip.set_rip(rs: XE.Regs, +a: Word(64n), +b: Word(64n)) ->
  {XE.Regs.set_rip(XE.Regs.set_rip(rs, a), b) == XE.Regs.set_rip(rs, b) : XE.Regs}:
  match rs:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def step.jmp_rel32(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +off: U32,
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Con{Sd.Byte.from_u32(233), Ob.Four(off, Nil{})}, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set_rip(rs, Word.add(64n, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(5n)), XW.U64.sext32(H.bits(off)))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rip1 = Word.add(64n, rip, XW.U64.from_nat(5n))
  +rs1 = XE.Regs.set_rip(rs, rip1)
  +target = Word.add(64n, rip1, XW.U64.sext32(H.bits(off)))
  +rs2 = XE.Regs.set_rip(rs, target)
  +es = step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(233), Ob.Four(off, Nil{}), 10n, 5n,
    XS.Instr.jmp_rel{XW.U64.sext32(H.bits(off))}, {==}, cs, hc, +tail => Dc.decode.jmp_rel32(off, tail))
  +ers2: {XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.sext32(H.bits(off)))) == rs2 : XE.Regs} =
    (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, regs.rip.set_rip(rs, rip1)) :
      {XE.Regs.set_rip(rs1, Word.add(64n, _, XW.U64.sext32(H.bits(off)))) == rs2 : XE.Regs};
     regs.set_rip.set_rip(rs, rip1, target))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_r(StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.sext32(H.bits(off)))))},
      XE.Step.next{StateOf(e, rs2, xbytes, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_r(StateOf(e, rs, xbytes, bits), XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.sext32(H.bits(off))))),
        StateOf(e, rs2, xbytes, bits),
        (%Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.sext32(H.bits(off)))), rs2, ers2) :
          {XE.State.with_r(StateOf(e, rs, xbytes, bits), _) == StateOf(e, rs2, xbytes, bits) : XE.State};
         state.with_r(e, rs, rs2, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

def Je.rip(+rs: XE.Regs, +off: U32) -> Word(64n):
  +rip1 = Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(6n))
  Bool.pick(Word(64n), XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), Word.add(64n, rip1, XW.U64.sext32(H.bits(off))), rip1)

def step.je_rel32.if(take: Bool, +e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +off: U32, +ht: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)) == take : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(132), Ob.Four(off, Nil{})}}, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits), StateOf(e, XE.Regs.set_rip(rs, Je.rip(rs, off)), xbytes, bits)):
  match take:
    case True{}:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(6n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +target = Word.add(64n, rip1, XW.U64.sext32(H.bits(off)))
      +rs2 = XE.Regs.set_rip(rs, target)
      +es = step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(132), Ob.Four(off, Nil{})}, 9n, 6n,
        XS.Instr.jcc_rel{XW.Cond.e{}, XW.U64.sext32(H.bits(off))}, {==}, cs, hc, +tail => Dc.decode.je_rel32(off, tail))
      +efl: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)) == True{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), True{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.e{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), ht)
      +ers2: {XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.sext32(H.bits(off)))) == rs2 : XE.Regs} =
        (%Equal.sym(Word(64n), XE.Regs.rip(rs1), rip1, regs.rip.set_rip(rs, rip1)) :
          {XE.Regs.set_rip(rs1, Word.add(64n, _, XW.U64.sext32(H.bits(off)))) == rs2 : XE.Regs};
         regs.set_rip.set_rip(rs, rip1, target))
      %Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), True{}, ht) :
        XSt.Steps(1n, StateOf(e, rs, xbytes, bits), StateOf(e, XE.Regs.set_rip(rs, Bool.pick(Word(64n), _, target, rip1)), xbytes, bits))
      +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), StateOf(e, rs, xbytes, bits), rs1, XW.U64.sext32(H.bits(off))),
          XE.Step.next{StateOf(e, rs2, xbytes, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), True{}, efl) :
            {XE.Exec.jcc.if(_, StateOf(e, rs, xbytes, bits), rs1, XW.U64.sext32(H.bits(off))) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
           %Equal.sym(XE.Regs, XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.sext32(H.bits(off)))), rs2, ers2) :
            {XE.Step.next{XE.State.with_r(StateOf(e, rs, xbytes, bits), _)} == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(StateOf(e, rs, xbytes, bits), rs2), StateOf(e, rs2, xbytes, bits), state.with_r(e, rs, rs2, xbytes, bits))))
      XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)
    case False{}:
      +rip = XE.Regs.rip(rs)
      +rip1 = Word.add(64n, rip, XW.U64.from_nat(6n))
      +rs1 = XE.Regs.set_rip(rs, rip1)
      +target = Word.add(64n, rip1, XW.U64.sext32(H.bits(off)))
      +es = step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(132), Ob.Four(off, Nil{})}, 9n, 6n,
        XS.Instr.jcc_rel{XW.Cond.e{}, XW.U64.sext32(H.bits(off))}, {==}, cs, hc, +tail => Dc.decode.je_rel32(off, tail))
      +efl: {XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)) == False{} : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), False{},
          Equal.cong(XW.Flags, Bool, z => XW.Cond.holds(XW.Cond.e{}, z), XE.Regs.flags(rs1), XE.Regs.flags(rs), St.regs.flags.set_rip(rs, rip1)), ht)
      %Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), False{}, ht) :
        XSt.Steps(1n, StateOf(e, rs, xbytes, bits), StateOf(e, XE.Regs.set_rip(rs, Bool.pick(Word(64n), _, target, rip1)), xbytes, bits))
      +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs1, xbytes, bits)} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
          XE.Exec.jcc.if(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), StateOf(e, rs, xbytes, bits), rs1, XW.U64.sext32(H.bits(off))),
          XE.Step.next{StateOf(e, rs1, xbytes, bits)}, es,
          (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs1)), False{}, efl) :
            {XE.Exec.jcc.if(_, StateOf(e, rs, xbytes, bits), rs1, XW.U64.sext32(H.bits(off))) == XE.Step.next{StateOf(e, rs1, xbytes, bits)} : XE.Step};
           Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(StateOf(e, rs, xbytes, bits), rs1), StateOf(e, rs1, xbytes, bits), state.with_r(e, rs, rs1, xbytes, bits))))
      XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs1, xbytes, bits), e2)

def step.je_rel32(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +off: U32,
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Con{Sd.Byte.from_u32(15), Con{Sd.Byte.from_u32(132), Ob.Four(off, Nil{})}}, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits), StateOf(e, XE.Regs.set_rip(rs, Je.rip(rs, off)), xbytes, bits)):
  step.je_rel32.if(XW.Cond.holds(XW.Cond.e{}, XE.Regs.flags(rs)), e, rs, xbytes, bits, off, {==}, cs, hc)

def step.lea_rbp_rcx(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +disp: U32,
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Con{Sd.Byte.from_u32(72), Con{Sd.Byte.from_u32(141), Con{Sd.Byte.from_u32(141), Ob.Four(disp, Nil{})}}}, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))), 1,
      Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(disp)))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(7n)))
  +addr = Word.add(64n, XE.Regs.get(rs, 5), XW.U64.sext32(H.bits(disp)))
  +rs2 = XE.Regs.set(rs1, 1, addr)
  +ea: XS.Ea = XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}
  +es = step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(72),
    Con{Sd.Byte.from_u32(141), Con{Sd.Byte.from_u32(141), Ob.Four(disp, Nil{})}}, 8n, 7n,
    XS.Instr.lea{1, ea}, {==}, cs, hc, +tail => Dc.decode.lea_rbp_rcx(disp, tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, XE.Regs.get(rs1, 5), XW.U64.sext32(H.bits(disp))), addr,
      ea.base(rs1, 5, XW.U64.sext32(H.bits(disp))),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.sext32(H.bits(disp))), XE.Regs.get(rs1, 5), XE.Regs.get(rs, 5),
        St.regs.get.set_rip(rs, 5, Word.add(64n, rip, XW.U64.from_nat(7n)))))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_r(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, 1, XE.Ea.addr(rs1, ea)))},
      XE.Step.next{StateOf(e, rs2, xbytes, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_r(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, 1, XE.Ea.addr(rs1, ea))),
        StateOf(e, rs2, xbytes, bits),
        (%Equal.sym(Word(64n), XE.Ea.addr(rs1, ea), addr, eaddr) : {XE.State.with_r(StateOf(e, rs, xbytes, bits), XE.Regs.set(rs1, 1, _)) == StateOf(e, rs2, xbytes, bits) : XE.State};
         state.with_r(e, rs, rs2, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

def step.sub_rsp_imm32(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +imm: U32,
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Con{Sd.Byte.from_u32(72), Con{Sd.Byte.from_u32(129), Con{Sd.Byte.from_u32(236), Ob.Four(imm, Nil{})}}}, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set(XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(7n))),
      XW.Flags.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm)), Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm))))),
      4, Word.sub(64n, XE.Regs.get(rs, 4), XW.U64.sext32(H.bits(imm)))), xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(7n)))
  +rsp = XE.Regs.get(rs, 4)
  +iv = XW.U64.sext32(H.bits(imm))
  +rsp2 = Word.sub(64n, rsp, iv)
  +fl = XW.Flags.sub(64n, rsp, iv, rsp2)
  +rs2 = XE.Regs.set(XE.Regs.set_flags(rs1, fl), 4, rsp2)
  +es = step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(72),
    Con{Sd.Byte.from_u32(129), Con{Sd.Byte.from_u32(236), Ob.Four(imm, Nil{})}}, 8n, 7n,
    XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{4}, iv}, {==}, cs, hc,
    +tail => Dc.decode.sub_rsp_imm32(imm, tail))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Step.next{XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs1, 4), iv, Word.sub(64n, XE.Regs.get(rs1, 4), iv))), 4, Word.sub(64n, XE.Regs.get(rs1, 4), iv)), Env.mem(e, xbytes))},
      XE.Step.next{StateOf(e, rs2, xbytes, bits)}, es,
      Equal.cong(XE.State, XE.Step, z => XE.Step.next{z},
        XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.sub(64n, XE.Regs.get(rs1, 4), iv, Word.sub(64n, XE.Regs.get(rs1, 4), iv))), 4, Word.sub(64n, XE.Regs.get(rs1, 4), iv)), Env.mem(e, xbytes)),
        StateOf(e, rs2, xbytes, bits),
        (%Equal.sym(Word(64n), XE.Regs.get(rs1, 4), rsp, St.regs.get.set_rip(rs, 4, Word.add(64n, rip, XW.U64.from_nat(7n)))) :
          {XE.State.with_rm(StateOf(e, rs, xbytes, bits), XE.Regs.set(XE.Regs.set_flags(rs1, XW.Flags.sub(64n, _, iv, Word.sub(64n, _, iv))), 4, Word.sub(64n, _, iv)), Env.mem(e, xbytes)) == StateOf(e, rs2, xbytes, bits) : XE.State};
         state.with_rm(e, rs, rs2, xbytes, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

def step.cmp_fn_ty(+e: Env, +rs: XE.Regs, +xbytes: XM.Bytes, +bits: List<&2, Bool>,
  +t: U32,
  hcan: {XM.Vmas.can(Env.vmas(e), Word.add(64n, Word.add(64n, XE.Regs.get(rs, 14), XE.Regs.get(rs, 11)), XW.U64.from_nat(8n)), XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool},
  +cs: St.CodeSame(xbytes, Env.m0(e)),
  +hc: CodeSpan(Con{Sd.Byte.from_u32(75), Con{Sd.Byte.from_u32(129), Con{Sd.Byte.from_u32(124), Con{Sd.Byte.from_u32(30), Con{Sd.Byte.from_u32(8), Ob.Four(t, Nil{})}}}}}, Env.bss(e), Env.lo(e), Env.hi(e), Env.m0(e), XE.Regs.rip(rs))) ->
  XSt.Steps(1n, StateOf(e, rs, xbytes, bits),
    StateOf(e, XE.Regs.set_flags(XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(9n))),
      XW.Flags.sub(64n,
        St.Bytes.load64(xbytes, Word.add(64n, Word.add(64n, XE.Regs.get(rs, 14), XE.Regs.get(rs, 11)), XW.U64.from_nat(8n))),
        XW.U64.sext32(H.bits(t)),
        Word.sub(64n, St.Bytes.load64(xbytes, Word.add(64n, Word.add(64n, XE.Regs.get(rs, 14), XE.Regs.get(rs, 11)), XW.U64.from_nat(8n))), XW.U64.sext32(H.bits(t))))),
      xbytes, bits)):
  +rip = XE.Regs.rip(rs)
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(9n)))
  +addr = Word.add(64n, Word.add(64n, XE.Regs.get(rs, 14), XE.Regs.get(rs, 11)), XW.U64.from_nat(8n))
  +val = St.Bytes.load64(xbytes, addr)
  +tv = XW.U64.sext32(H.bits(t))
  +rs2 = XE.Regs.set_flags(rs1, XW.Flags.sub(64n, val, tv, Word.sub(64n, val, tv)))
  +ea: XS.Ea = XS.Ea.mem{Some{14}, Some{11}, 1, XW.U64.from_nat(8n)}
  +es = step.of(e, rs, xbytes, bits, Sd.Byte.from_u32(75),
    Con{Sd.Byte.from_u32(129), Con{Sd.Byte.from_u32(124), Con{Sd.Byte.from_u32(30), Con{Sd.Byte.from_u32(8), Ob.Four(t, Nil{})}}}}, 6n, 9n,
    XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{ea}, tv}, {==}, cs, hc,
    +tail => Dc.decode.cmp_fn_ty(t, tail))
  +eaddr: {XE.Ea.addr(rs1, ea) == addr : Word(64n)} =
    Equal.trans(Word(64n), XE.Ea.addr(rs1, ea), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 14), XE.Regs.get(rs1, 11)), XW.U64.from_nat(8n)), addr,
      ea.base_idx(rs1, 14, 11, XW.U64.from_nat(8n)),
      (%Equal.sym(Word(64n), XE.Regs.get(rs1, 14), XE.Regs.get(rs, 14), St.regs.get.set_rip(rs, 14, Word.add(64n, rip, XW.U64.from_nat(9n)))) :
        {Word.add(64n, Word.add(64n, _, XE.Regs.get(rs1, 11)), XW.U64.from_nat(8n)) == addr : Word(64n)};
       %Equal.sym(Word(64n), XE.Regs.get(rs1, 11), XE.Regs.get(rs, 11), St.regs.get.set_rip(rs, 11, Word.add(64n, rip, XW.U64.from_nat(9n)))) :
        {Word.add(64n, Word.add(64n, XE.Regs.get(rs, 14), _), XW.U64.from_nat(8n)) == addr : Word(64n)}; {==}))
  +eld: {XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)) == Some{val} : Maybe<&2, Word(64n)>} =
    Equal.trans(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), XM.Mem.load_u64(Env.mem(e, xbytes), addr), Some{val},
      Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => XM.Mem.load_u64(Env.mem(e, xbytes), z), XE.Ea.addr(rs1, ea), addr, eaddr),
      mem.load_u64.ok(e, xbytes, addr, hcan))
  +e2: {XE.Exec.step(StateOf(e, rs, xbytes, bits)) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step} =
    Equal.trans(XE.Step, XE.Exec.step(StateOf(e, rs, xbytes, bits)),
      XE.Exec.alu1.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{ea}, tv, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea))),
      XE.Step.next{StateOf(e, rs2, xbytes, bits)}, es,
      (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(Env.mem(e, xbytes), XE.Ea.addr(rs1, ea)), Some{val}, eld) :
        {XE.Exec.alu1.of(StateOf(e, rs, xbytes, bits), rs1, Env.mem(e, xbytes), XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{ea}, tv, _) == XE.Step.next{StateOf(e, rs2, xbytes, bits)} : XE.Step};
       Equal.cong(XE.State, XE.Step, z => XE.Step.next{z}, XE.State.with_r(StateOf(e, rs, xbytes, bits), rs2), StateOf(e, rs2, xbytes, bits), state.with_r(e, rs, rs2, xbytes, bits))))
  XSt.steps.one(StateOf(e, rs, xbytes, bits), StateOf(e, rs2, xbytes, bits), e2)

import Base
import ../../Shared/shared.bend as Sd
import ./word.bend as W
import ./syntax.bend as S
import ./memory.bend as M
import ./decode.bend as D

# X86-64 Baseline Executor & Linux Syscalls
# =========================================
#
# Models single-threaded Linux x86-64 user-space execution matching Rattle's
# x86-model (X86/Sem + X86User/Linux/Syscalls: read, write, mmap, munmap,
# mremap, exit_group).

# 16 64-bit general-purpose registers (0=rax..15=r15), rip, and RFLAGS
type Regs is Data:
  Regs{
    r0: Word(64n), r1: Word(64n), r2: Word(64n), r3: Word(64n),
    r4: Word(64n), r5: Word(64n), r6: Word(64n), r7: Word(64n),
    r8: Word(64n), r9: Word(64n), r10: Word(64n), r11: Word(64n),
    r12: Word(64n), r13: Word(64n), r14: Word(64n), r15: Word(64n),
    rip: Word(64n), flags: W.Flags
  }

type Mode is Data:
  Mode.batch{}
  Mode.session{reqs: List<&2, List<&2, Word(8n)>>, rs: List<&2, List<&2, Word(8n)>>, halted: Maybe<&2, List<&2, Word(8n)>>}

type State is Data:
  State{
    regs: Regs,
    mem: M.Mem,
    depth: Nat,
    pages: Word(64n),
    grows: List<&2, Bool>,
    calls: List<&2, Nat>,
    bits: List<&2, Bool>,
    stdin: List<&2, Word(8n)>,
    stdout: List<&2, Word(8n)>,
    mode: Mode
  }

type Step is Data:
  Step.next{s: State}
  Step.exit{code: Word(64n), stdout: List<&2, Word(8n)>, mode: Mode}
  Step.yield{reqs: List<&2, List<&2, Word(8n)>>}
  Step.out_of_stack{}
  Step.trap{}
  Step.unsupported{}

# Register file helpers
# ---------------------

def Regs.init(entry: Word(64n), rsp: Word(64n)) -> Regs:
  +z = W.U64.zero()
  Regs{z, z, z, z, rsp, z, z, z, z, z, z, z, z, z, z, z, entry, W.Flags.init()}

def If.u64(c: Bool, t: Word(64n), f: Unit -> Word(64n)) -> Word(64n):
  match c:
    case True{}:
      t
    case False{}:
      f(Unit{})

def Regs.get(rs: Regs, +i: U32) -> Word(64n):
  match rs:
    case Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, _, _}:
      If.u64(U32.is_eq(i, 0), r0, u =>
      If.u64(U32.is_eq(i, 1), r1, u =>
      If.u64(U32.is_eq(i, 2), r2, u =>
      If.u64(U32.is_eq(i, 3), r3, u =>
      If.u64(U32.is_eq(i, 4), r4, u =>
      If.u64(U32.is_eq(i, 5), r5, u =>
      If.u64(U32.is_eq(i, 6), r6, u =>
      If.u64(U32.is_eq(i, 7), r7, u =>
      If.u64(U32.is_eq(i, 8), r8, u =>
      If.u64(U32.is_eq(i, 9), r9, u =>
      If.u64(U32.is_eq(i, 10), r10, u =>
      If.u64(U32.is_eq(i, 11), r11, u =>
      If.u64(U32.is_eq(i, 12), r12, u =>
      If.u64(U32.is_eq(i, 13), r13, u =>
      If.u64(U32.is_eq(i, 14), r14, u => r15)))))))))))))))

def If.regs(c: Bool, t: Unit -> Regs, f: Unit -> Regs) -> Regs:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      f(Unit{})

def Regs.set(rs: Regs, +i: U32, +v: Word(64n)) -> Regs:
  match rs:
    case Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl}:
      If.regs(U32.is_eq(i, 0), u => Regs{v, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 1), u => Regs{r0, v, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 2), u => Regs{r0, r1, v, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 3), u => Regs{r0, r1, r2, v, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 4), u => Regs{r0, r1, r2, r3, v, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 5), u => Regs{r0, r1, r2, r3, r4, v, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 6), u => Regs{r0, r1, r2, r3, r4, r5, v, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 7), u => Regs{r0, r1, r2, r3, r4, r5, r6, v, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 8), u => Regs{r0, r1, r2, r3, r4, r5, r6, r7, v, r9, r10, r11, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 9), u => Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, v, r10, r11, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 10), u => Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, v, r11, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 11), u => Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, v, r12, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 12), u => Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, v, r13, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 13), u => Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, v, r14, r15, rip, fl}, u =>
      If.regs(U32.is_eq(i, 14), u => Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, v, r15, rip, fl}, u =>
      Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, v, rip, fl})))))))))))))))

def Regs.rip(rs: Regs) -> Word(64n):
  match rs:
    case Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rip, _}:
      rip

def Regs.flags(rs: Regs) -> W.Flags:
  match rs:
    case Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fl}:
      fl

def Regs.set_rip(rs: Regs, v: Word(64n)) -> Regs:
  match rs:
    case Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, _, fl}:
      Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, v, fl}

def Regs.set_flags(rs: Regs, fl: W.Flags) -> Regs:
  match rs:
    case Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, _}:
      Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}

def Regs.set_w(+rs: Regs, w: S.Width, +i: U32, +v: Word(64n)) -> Regs:
  match w:
    case S.Width.w64{}:
      Regs.set(rs, i, v)
    case S.Width.w32{}:
      Regs.set(rs, i, W.U64.zext32(v))
    case S.Width.w8{}:
      +old = Regs.get(rs, i)
      +mask = Word.sub(64n, W.U64.zero(), W.U64.of_u32(256))
      Regs.set(rs, i, Word.or(64n, Word.and(64n, old, mask), W.U64.of_u8(W.U64.lo8(v))))

# Effective address & operand access
# ----------------------------------

def Reg.opt(rs: Regs, m: Maybe<&2, U32>) -> Word(64n):
  match m:
    case Some{r}:
      Regs.get(rs, r)
    case None{}:
      W.U64.zero()

def Ea.addr(+rs: Regs, ea: S.Ea) -> Word(64n):
  match ea:
    case S.Ea.rip{disp}:
      Word.add(64n, Regs.rip(rs), disp)
    case S.Ea.mem{base, idx, scale, disp}:
      +b = Reg.opt(rs, base)
      +ix = Word.mul(64n, Reg.opt(rs, idx), W.U64.of_u32(scale))
      Word.add(64n, Word.add(64n, b, ix), disp)

def Op.read(+rs: Regs, +mem: M.Mem, w: S.Width, op: S.Op) -> Maybe<&2, Word(64n)>:
  match w op:
    case S.Width.w64{} S.Op.reg{r}:
      Some{Regs.get(rs, r)}
    case S.Width.w32{} S.Op.reg{r}:
      Some{W.U64.zext32(Regs.get(rs, r))}
    case S.Width.w8{} S.Op.reg{r}:
      Some{W.U64.of_u8(W.U64.lo8(Regs.get(rs, r)))}
    case S.Width.w64{} S.Op.mem{ea}:
      M.Mem.load_u64(mem, Ea.addr(rs, ea))
    case S.Width.w32{} S.Op.mem{ea}:
      Maybe.map(&2, Word(32n), Word(64n), v => Sd.Word.pad(32n, 32n, v), M.Mem.load_u32(mem, Ea.addr(rs, ea)))
    case S.Width.w8{} S.Op.mem{ea}:
      Maybe.map(&2, Word(8n), Word(64n), v => W.U64.of_u8(v), M.Mem.load_u8(mem, Ea.addr(rs, ea)))

type WriteRes is Data:
  WriteRes{regs: Regs, mem: M.Mem}

def Op.write(+rs: Regs, mem: M.Mem, w: S.Width, op: S.Op, +v: Word(64n)) -> Maybe<&2, WriteRes>:
  match w op:
    case w0 S.Op.reg{r}:
      Some{WriteRes{Regs.set_w(rs, w0, r, v), mem}}
    case S.Width.w64{} S.Op.mem{ea}:
      Maybe.map(&2, M.Mem, WriteRes, m => WriteRes{rs, m}, M.Mem.store_u64(mem, Ea.addr(rs, ea), v))
    case S.Width.w32{} S.Op.mem{ea}:
      Maybe.map(&2, M.Mem, WriteRes, m => WriteRes{rs, m}, M.Mem.store_u32(mem, Ea.addr(rs, ea), W.U64.lo32(v)))
    case S.Width.w8{} S.Op.mem{ea}:
      Maybe.map(&2, M.Mem, WriteRes, m => WriteRes{rs, m}, M.Mem.store_u8(mem, Ea.addr(rs, ea), W.U64.lo8(v)))

# State updaters
# --------------

def State.with_rm(s: State, rs: Regs, mem: M.Mem) -> State:
  match s:
    case State{_, _, depth, pages, grows, calls, bits, stdin, stdout, mode}:
      State{rs, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}

def State.with_r(s: State, rs: Regs) -> State:
  match s:
    case State{_, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}:
      State{rs, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}

def State.with_rb(s: State, rs: Regs, bits: List<&2, Bool>) -> State:
  match s:
    case State{_, mem, depth, pages, grows, calls, _, stdin, stdout, mode}:
      State{rs, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}

def State.with_rmb(s: State, rs: Regs, mem: M.Mem, bits: List<&2, Bool>) -> State:
  match s:
    case State{_, _, depth, pages, grows, calls, _, stdin, stdout, mode}:
      State{rs, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}

def Step.of_write(s: State, w: Maybe<&2, WriteRes>) -> Step:
  match w:
    case Some{WriteRes{rs, m}}:
      Step.next{State.with_rm(s, rs, m)}
    case None{}:
      Step.trap{}

# ALU helpers
# -----------

type AluRes is Data:
  AluRes{val: Word(64n), flags: W.Flags, write: Bool}

def Alu.eval64(op: S.AluOp, +a: Word(64n), +b: Word(64n)) -> AluRes:
  match op:
    case S.AluOp.add{}:
      +r = Word.add(64n, a, b)
      AluRes{r, W.Flags.add(64n, a, b, r), True{}}
    case S.AluOp.sub{}:
      +r = Word.sub(64n, a, b)
      AluRes{r, W.Flags.sub(64n, a, b, r), True{}}
    case S.AluOp.and{}:
      +r = Word.and(64n, a, b)
      AluRes{r, W.Flags.logic(64n, r), True{}}
    case S.AluOp.or{}:
      +r = Word.or(64n, a, b)
      AluRes{r, W.Flags.logic(64n, r), True{}}
    case S.AluOp.xor{}:
      +r = Word.xor(64n, a, b)
      AluRes{r, W.Flags.logic(64n, r), True{}}
    case S.AluOp.cmp{}:
      +r = Word.sub(64n, a, b)
      AluRes{a, W.Flags.sub(64n, a, b, r), False{}}
    case S.AluOp.test{}:
      +r = Word.and(64n, a, b)
      AluRes{a, W.Flags.logic(64n, r), False{}}

def Alu.eval32.go(op: S.AluOp, +a: Word(32n), +b: Word(32n)) -> AluRes:
  match op:
    case S.AluOp.add{}:
      +r = Word.add(32n, a, b)
      AluRes{Sd.Word.pad(32n, 32n, r), W.Flags.add(32n, a, b, r), True{}}
    case S.AluOp.sub{}:
      +r = Word.sub(32n, a, b)
      AluRes{Sd.Word.pad(32n, 32n, r), W.Flags.sub(32n, a, b, r), True{}}
    case S.AluOp.and{}:
      +r = Word.and(32n, a, b)
      AluRes{Sd.Word.pad(32n, 32n, r), W.Flags.logic(32n, r), True{}}
    case S.AluOp.or{}:
      +r = Word.or(32n, a, b)
      AluRes{Sd.Word.pad(32n, 32n, r), W.Flags.logic(32n, r), True{}}
    case S.AluOp.xor{}:
      +r = Word.xor(32n, a, b)
      AluRes{Sd.Word.pad(32n, 32n, r), W.Flags.logic(32n, r), True{}}
    case S.AluOp.cmp{}:
      +r = Word.sub(32n, a, b)
      AluRes{Sd.Word.pad(32n, 32n, a), W.Flags.sub(32n, a, b, r), False{}}
    case S.AluOp.test{}:
      +r = Word.and(32n, a, b)
      AluRes{Sd.Word.pad(32n, 32n, a), W.Flags.logic(32n, r), False{}}

def Alu.eval32(op: S.AluOp, a64: Word(64n), b64: Word(64n)) -> AluRes:
  Alu.eval32.go(op, W.U64.lo32(a64), W.U64.lo32(b64))

def Alu.eval8.go(op: S.AluOp, +a: Word(8n), +b: Word(8n)) -> AluRes:
  match op:
    case S.AluOp.add{}:
      +r = Word.add(8n, a, b)
      AluRes{W.U64.of_u8(r), W.Flags.add(8n, a, b, r), True{}}
    case S.AluOp.sub{}:
      +r = Word.sub(8n, a, b)
      AluRes{W.U64.of_u8(r), W.Flags.sub(8n, a, b, r), True{}}
    case S.AluOp.and{}:
      +r = Word.and(8n, a, b)
      AluRes{W.U64.of_u8(r), W.Flags.logic(8n, r), True{}}
    case S.AluOp.or{}:
      +r = Word.or(8n, a, b)
      AluRes{W.U64.of_u8(r), W.Flags.logic(8n, r), True{}}
    case S.AluOp.xor{}:
      +r = Word.xor(8n, a, b)
      AluRes{W.U64.of_u8(r), W.Flags.logic(8n, r), True{}}
    case S.AluOp.cmp{}:
      +r = Word.sub(8n, a, b)
      AluRes{W.U64.of_u8(a), W.Flags.sub(8n, a, b, r), False{}}
    case S.AluOp.test{}:
      +r = Word.and(8n, a, b)
      AluRes{W.U64.of_u8(a), W.Flags.logic(8n, r), False{}}

def Alu.eval8(op: S.AluOp, a64: Word(64n), b64: Word(64n)) -> AluRes:
  Alu.eval8.go(op, W.U64.lo8(a64), W.U64.lo8(b64))

def Alu.eval(w: S.Width, op: S.AluOp, a: Word(64n), b: Word(64n)) -> AluRes:
  match w:
    case S.Width.w64{}:
      Alu.eval64(op, a, b)
    case S.Width.w32{}:
      Alu.eval32(op, a, b)
    case S.Width.w8{}:
      Alu.eval8(op, a, b)

def Alu.apply(s: State, rs: Regs, mem: M.Mem, w: S.Width, dst: S.Op, r: AluRes) -> Step:
  match r:
    case AluRes{val, fl, True{}}:
      Step.of_write(s, Op.write(Regs.set_flags(rs, fl), mem, w, dst, val))
    case AluRes{_, fl, False{}}:
      Step.next{State.with_r(s, Regs.set_flags(rs, fl))}

# Call stack depth check (matching Wasm.grants.call)
# --------------------------------------------------

def Calls.grant(cs: List<&2, Nat>, k: Nat) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{n, _}:
      Nat.is_le(k, n)

def Calls.tail(cs: List<&2, Nat>) -> List<&2, Nat>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# Linux syscall handling (read=0, write=1, mmap=9, munmap=11, mremap=25, exit_group=231)
# --------------------------------------------------------------------------------------

# -ENOMEM (-12) in 64-bit two's complement
def Err.enomem() -> Word(64n):
  Word.sub(64n, W.U64.zero(), W.U64.from_nat(12n))

def Sys.clobber(+rs: Regs, ret: Word(64n)) -> Regs:
  Regs.set(Regs.set(Regs.set(rs, 0, ret), 1, Regs.rip(rs)), 11, W.U64.zero())

def Frame.fits(+bs: List<&2, Word(8n)>) -> Bool:
  +n = List.length(&2, Word(8n), bs)
  Nat.is_eq(U32.to_nat(U32.from_nat(n)), n)

def Frame.encode(+bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), W.U64.to_bytes4(W.U64.lo32(W.U64.from_nat(List.length(&2, Word(8n), bs)))), bs)

def List.snoc(~A: Data, xs: List<&2, A>, x: A) -> List<&2, A>:
  List.append(&2, A, xs, [x])

def Sys.write.session.next(
  ok: Bool, next_in: List<&2, Word(8n)>, payload: List<&2, Word(8n)>, rem: List<&2, Word(8n)>,
  s_rs: Regs, mem: M.Mem, depth: Nat, pages: Word(64n), grows: List<&2, Bool>,
  calls: List<&2, Nat>, bits: List<&2, Bool>, stdin: List<&2, Word(8n)>,
  reqs: List<&2, List<&2, Word(8n)>>, rs_q2: List<&2, List<&2, Word(8n)>>, halted: Maybe<&2, List<&2, Word(8n)>>
) -> Step:
  match ok:
    case True{}:
      Step.next{State{s_rs, mem, depth, pages, grows, calls, bits,
        List.append(&2, Word(8n), stdin, Frame.encode(next_in)), rem,
        Mode.session{List.snoc(~List<&2, Word(8n)>, reqs, payload), rs_q2, halted}}}
    case False{}:
      Step.exit{W.U64.one(), Nil{}, Mode.session{reqs, rs_q2, halted}}

def Sys.write.session.status(
  is0: Bool, is3: Bool, payload: List<&2, Word(8n)>, rem: List<&2, Word(8n)>,
  s_rs: Regs, mem: M.Mem, depth: Nat, pages: Word(64n), grows: List<&2, Bool>,
  calls: List<&2, Nat>, bits: List<&2, Bool>, stdin: List<&2, Word(8n)>,
  reqs: List<&2, List<&2, Word(8n)>>, rs_q: List<&2, List<&2, Word(8n)>>, halted: Maybe<&2, List<&2, Word(8n)>>
) -> Step:
  match is0 is3 rs_q:
    case True{} _ _:
      Step.next{State{s_rs, mem, depth, pages, grows, calls, bits, stdin, rem, Mode.session{reqs, rs_q, Some{payload}}}}
    case False{} True{} Nil{}:
      Step.yield{List.snoc(~List<&2, Word(8n)>, reqs, payload)}
    case False{} True{} Con{+next_in, rs_q2}:
      Sys.write.session.next(Frame.fits(next_in), next_in, payload, rem,
        s_rs, mem, depth, pages, grows, calls, bits, stdin, reqs, rs_q2, halted)
    case False{} False{} _:
      Step.trap{}

def Sys.write.session.ready(
  ready: Bool, st_byte: Word(8n), +need: Nat, +rest: List<&2, Word(8n)>,
  s_rs: Regs, mem: M.Mem, depth: Nat, pages: Word(64n), grows: List<&2, Bool>,
  calls: List<&2, Nat>, bits: List<&2, Bool>, stdin: List<&2, Word(8n)>,
  reqs: List<&2, List<&2, Word(8n)>>, rs_q: List<&2, List<&2, Word(8n)>>, halted: Maybe<&2, List<&2, Word(8n)>>,
  full_out: List<&2, Word(8n)>
) -> Step:
  match ready:
    case False{}:
      Step.next{State{s_rs, mem, depth, pages, grows, calls, bits, stdin, full_out, Mode.session{reqs, rs_q, halted}}}
    case True{}:
      +sb = Sd.Byte.to_u32(st_byte)
      Sys.write.session.status(U32.is_eq(sb, 0), U32.is_eq(sb, 3),
        List.take(&2, Word(8n), rest, need), List.drop(&2, Word(8n), rest, need),
        s_rs, mem, depth, pages, grows, calls, bits, stdin, reqs, rs_q, halted)

def Sys.write.session.check(
  s_rs: Regs, mem: M.Mem, depth: Nat, pages: Word(64n), grows: List<&2, Bool>,
  calls: List<&2, Nat>, bits: List<&2, Bool>, stdin: List<&2, Word(8n)>,
  +out: List<&2, Word(8n)>, reqs: List<&2, List<&2, Word(8n)>>, rs_q: List<&2, List<&2, Word(8n)>>, halted: Maybe<&2, List<&2, Word(8n)>>
) -> Step:
  match out:
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, +rest}}}}}:
      +need = Word.to_nat(32n, W.U64.of_bytes4(b1, b2, b3, b4))
      +have = List.length(&2, Word(8n), rest)
      Sys.write.session.ready(Nat.is_le(need, have), b0, need, rest,
        s_rs, mem, depth, pages, grows, calls, bits, stdin, reqs, rs_q, halted,
        Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, rest}}}}})
    case out0:
      Step.next{State{s_rs, mem, depth, pages, grows, calls, bits, stdin, out0, Mode.session{reqs, rs_q, halted}}}

def Sys.read.done(m: Maybe<&2, M.Mem>, s: State, +rs: Regs, count: Nat, rest_in: List<&2, Word(8n)>) -> Step:
  match m s:
    case Some{mem2} State{_, _, depth, pages, grows, calls, bits, _, stdout, mode}:
      Step.next{State{Sys.clobber(rs, W.U64.from_nat(count)), mem2, depth, pages, grows, calls, bits, rest_in, stdout, mode}}
    case None{} _:
      Step.trap{}

def Sys.read.if(ok: Bool, s: State, +rs: Regs, mem: M.Mem, +stdin: List<&2, Word(8n)>, buf: Word(64n), count: Nat) -> Step:
  match ok:
    case True{}:
      +chunk = List.take(&2, Word(8n), stdin, count)
      +got = List.length(&2, Word(8n), chunk)
      +rest_in = List.drop(&2, Word(8n), stdin, got)
      Sys.read.done(M.Mem.write_bytes(mem, buf, chunk), s, rs, got, rest_in)
    case False{}:
      Step.unsupported{}

def Sys.write.mode(
  mode: Mode, rs2: Regs, mem: M.Mem, depth: Nat, pages: Word(64n), grows: List<&2, Bool>,
  calls: List<&2, Nat>, bits: List<&2, Bool>, stdin: List<&2, Word(8n)>, out2: List<&2, Word(8n)>
) -> Step:
  match mode:
    case Mode.batch{}:
      Step.next{State{rs2, mem, depth, pages, grows, calls, bits, stdin, out2, Mode.batch{}}}
    case Mode.session{reqs, rs_q, halted}:
      Sys.write.session.check(rs2, mem, depth, pages, grows, calls, bits, stdin, out2, reqs, rs_q, halted)

def Sys.write.done(data: Maybe<&2, List<&2, Word(8n)>>, s: State, +rs: Regs, mem: M.Mem) -> Step:
  match data s:
    case Some{+bs} State{_, _, depth, pages, grows, calls, bits, stdin, stdout, mode}:
      Sys.write.mode(mode, Sys.clobber(rs, W.U64.from_nat(List.length(&2, Word(8n), bs))),
        mem, depth, pages, grows, calls, bits, stdin, List.append(&2, Word(8n), stdout, bs))
    case None{} _:
      Step.trap{}

def Sys.write.if(ok: Bool, s: State, rs: Regs, +mem: M.Mem, buf: Word(64n), count: Nat) -> Step:
  match ok:
    case True{}:
      Sys.write.done(M.Mem.read_bytes(mem, buf, count), s, rs, mem)
    case False{}:
      Step.unsupported{}

def Sys.limit_bytes(+pages: Word(64n)) -> Word(64n):
  +cap = W.U64.of_u32(65536)
  Sd.Word.shl_by(64n, 16n, If.u64(W.U64.le_u(pages, cap), pages, u => cap))

def Sys.mmap.done(s: State, +rs: Regs, res: Maybe<&2, M.MmapRes>) -> Step:
  match res:
    case Some{M.MmapRes{addr, mem2}}:
      Step.next{State.with_rm(s, Sys.clobber(rs, addr), mem2)}
    case None{}:
      Step.next{State.with_r(s, Sys.clobber(rs, Err.enomem()))}

def Sys.mmap.fit(fits: Bool, s: State, +rs: Regs, mem: M.Mem, len: Word(64n)) -> Step:
  match fits:
    case True{}:
      Sys.mmap.done(s, rs, M.Mem.mmap_anon(mem, len))
    case False{}:
      Step.next{State.with_r(s, Sys.clobber(rs, Err.enomem()))}

def Sys.mmap.if(ok: Bool, s: State, +rs: Regs, mem: M.Mem, pages: Word(64n), +len: Word(64n)) -> Step:
  match ok:
    case True{}:
      Sys.mmap.fit(W.U64.le_u(len, Sys.limit_bytes(pages)), s, rs, mem, len)
    case False{}:
      Step.unsupported{}

def Sys.mremap.done(s: State, +rs: Regs, addr: Word(64n), grows2: List<&2, Bool>, res: Maybe<&2, M.Mem>) -> Step:
  match s res:
    case State{_, _, depth, pages, _, calls, bits, stdin, stdout, mode} Some{mem2}:
      Step.next{State{Sys.clobber(rs, addr), mem2, depth, pages, grows2, calls, bits, stdin, stdout, mode}}
    case State{_, mem, depth, pages, _, calls, bits, stdin, stdout, mode} None{}:
      Step.next{State{Sys.clobber(rs, Err.enomem()), mem, depth, pages, grows2, calls, bits, stdin, stdout, mode}}

def Sys.mremap.grant(ok: Bool, s: State, +rs: Regs, mem: M.Mem, +addr: Word(64n), new_len: Word(64n), grows2: List<&2, Bool>) -> Step:
  match ok s:
    case True{} s0:
      Sys.mremap.done(s0, rs, addr, grows2, M.Mem.mremap(mem, addr, new_len))
    case False{} State{_, _, depth, pages, _, calls, bits, stdin, stdout, mode}:
      Step.next{State{Sys.clobber(rs, Err.enomem()), mem, depth, pages, grows2, calls, bits, stdin, stdout, mode}}

def Sys.mremap.fit(fits: Bool, s: State, +rs: Regs, mem: M.Mem, +addr: Word(64n), new_len: Word(64n), grows: List<&2, Bool>) -> Step:
  match fits grows:
    case False{} _:
      Step.next{State.with_r(s, Sys.clobber(rs, Err.enomem()))}
    case True{} Nil{}:
      Sys.mremap.grant(True{}, s, rs, mem, addr, new_len, Nil{})
    case True{} Con{g, gs}:
      Sys.mremap.grant(g, s, rs, mem, addr, new_len, gs)

def Sys.if(c: Bool, t: Unit -> Step, f: Unit -> Step) -> Step:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      f(Unit{})

def Exec.syscall(s: State, +rs: Regs) -> Step:
  match s:
    case State{_, +mem, +depth, +pages, +grows, +calls, +bits, +stdin, +stdout, +mode}:
      +s0: State = State{rs, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +nr = Regs.get(rs, 0)
      +a0 = Regs.get(rs, 7)
      +a1 = Regs.get(rs, 6)
      +a2 = Regs.get(rs, 2)
      +a3 = Regs.get(rs, 10)
      Sys.if(W.U64.eq(nr, W.U64.zero()),
        u => Sys.read.if(W.U64.eq(a0, W.U64.zero()), s0, rs, mem, stdin, a1, Word.to_nat(64n, a2)),
      u => Sys.if(W.U64.eq(nr, W.U64.one()),
        u => Sys.write.if(W.U64.eq(a0, W.U64.one()), s0, rs, mem, a1, Word.to_nat(64n, a2)),
      u => Sys.if(W.U64.eq(nr, W.U64.from_nat(9n)),
        u => Sys.mmap.if(Bool.and(W.U64.eq(a0, W.U64.zero()), Bool.and(W.U64.eq(a2, W.U64.from_nat(3n)), W.U64.eq(a3, W.U64.from_nat(34n)))),
          s0, rs, mem, pages, a1),
      u => Sys.if(W.U64.eq(nr, W.U64.from_nat(11n)),
        u => Step.next{State.with_rm(s0, Sys.clobber(rs, W.U64.zero()), M.Mem.munmap(mem, a0))},
      u => Sys.if(W.U64.eq(nr, W.U64.from_nat(25n)),
        u => Sys.mremap.fit(W.U64.le_u(a2, Sys.limit_bytes(pages)), s0, rs, mem, a0, a2, grows),
      u => Sys.if(W.U64.eq(nr, W.U64.from_nat(231n)),
        u => Step.exit{a0, stdout, mode},
      u => Step.unsupported{}))))))

# Instruction execution
# ---------------------

def Exec.push(s: State, +rs: Regs, mem: M.Mem, v: Word(64n)) -> Step:
  +rsp = Word.sub(64n, Regs.get(rs, 4), W.U64.from_nat(8n))
  Step.of_write(s, Maybe.map(&2, M.Mem, WriteRes, m => WriteRes{Regs.set(rs, 4, rsp), m}, M.Mem.store_u64(mem, rsp, v)))

def Exec.pop.of(s: State, +rs: Regs, mem: M.Mem, r: U32, rsp2: Word(64n), v: Maybe<&2, Word(64n)>) -> Step:
  match v:
    case Some{val}:
      Step.next{State.with_rm(s, Regs.set(Regs.set(rs, 4, rsp2), r, val), mem)}
    case None{}:
      Step.trap{}

def Exec.call.store(
  m: Maybe<&2, M.Mem>, rs2: Regs, depth: Nat, pages: Word(64n), grows: List<&2, Bool>,
  calls: List<&2, Nat>, bits: List<&2, Bool>, stdin: List<&2, Word(8n)>, stdout: List<&2, Word(8n)>, mode: Mode
) -> Step:
  match m:
    case Some{mem2}:
      Step.next{State{rs2, mem2, 1n+depth, pages, grows, calls, bits, stdin, stdout, mode}}
    case None{}:
      Step.trap{}

def Exec.call.if(
  ok: Bool, +rs: Regs, mem: M.Mem, target: Word(64n),
  depth: Nat, pages: Word(64n), grows: List<&2, Bool>, calls: List<&2, Nat>,
  bits: List<&2, Bool>, stdin: List<&2, Word(8n)>, stdout: List<&2, Word(8n)>, mode: Mode
) -> Step:
  match ok:
    case False{}:
      Step.out_of_stack{}
    case True{}:
      +rsp = Word.sub(64n, Regs.get(rs, 4), W.U64.from_nat(8n))
      +rs2 = Regs.set_rip(Regs.set(rs, 4, rsp), target)
      Exec.call.store(M.Mem.store_u64(mem, rsp, Regs.rip(rs)), rs2, depth, pages, grows, Calls.tail(calls), bits, stdin, stdout, mode)

def Exec.call.do(s: State, rs: Regs, mem: M.Mem, target: Word(64n)) -> Step:
  match s:
    case State{_, _, +depth, pages, grows, +calls, bits, stdin, stdout, mode}:
      Exec.call.if(Calls.grant(calls, 1n+depth), rs, mem, target, depth, pages, grows, calls, bits, stdin, stdout, mode)

def Exec.ret.of(v: Maybe<&2, Word(64n)>, s: State, +rs: Regs, mem: M.Mem, rsp2: Word(64n)) -> Step:
  match v s:
    case Some{ret_addr} State{_, _, depth, pages, grows, calls, bits, stdin, stdout, mode}:
      Step.next{State{Regs.set_rip(Regs.set(rs, 4, rsp2), ret_addr), mem, Nat.sub(depth, 1n), pages, grows, calls, bits, stdin, stdout, mode}}
    case None{} _:
      Step.trap{}

def Exec.shift.eval(w: S.Width, op: S.ShiftOp, a: Word(64n), b: Word(64n)) -> Word(64n):
  match w op:
    case S.Width.w64{} S.ShiftOp.shl{}:
      W.U64.shl6(a, b)
    case S.Width.w64{} S.ShiftOp.shr{}:
      W.U64.shr6(a, b)
    case S.Width.w64{} S.ShiftOp.sar{}:
      W.U64.sar6(a, b)
    case _ S.ShiftOp.shl{}:
      W.U64.shl5(a, b)
    case _ S.ShiftOp.shr{}:
      W.U64.shr5(a, b)
    case _ S.ShiftOp.sar{}:
      W.U64.sar5(a, b)

def Exec.shift.done(s: State, bits2: List<&2, Bool>, w: Maybe<&2, WriteRes>) -> Step:
  match w:
    case Some{WriteRes{rs2, m2}}:
      Step.next{State.with_rmb(s, rs2, m2, bits2)}
    case None{}:
      Step.trap{}

def Exec.shift.fb(s: State, rs: Regs, mem: M.Mem, w: S.Width, dst: S.Op, val: Word(64n), fb: W.Flags & List<&2, Bool>) -> Step:
  (fl, bits2) = fb
  Exec.shift.done(s, bits2, Op.write(Regs.set_flags(rs, fl), mem, w, dst, val))

def Exec.shift.of(s: State, rs: Regs, mem: M.Mem, +w: S.Width, op: S.ShiftOp, dst: S.Op, cnt: Word(64n), bits: List<&2, Bool>, v: Maybe<&2, Word(64n)>) -> Step:
  match v:
    case Some{a}:
      Exec.shift.fb(s, rs, mem, w, dst, Exec.shift.eval(w, op, a, cnt), W.Bits.flags(bits))
    case None{}:
      Step.trap{}

def Exec.imul.fb(s: State, rs: Regs, w: S.Width, dst: U32, prod: Word(64n), fb: W.Flags & List<&2, Bool>) -> Step:
  (fl, bits2) = fb
  Step.next{State.with_rb(s, Regs.set_flags(Regs.set_w(rs, w, dst, prod), fl), bits2)}

def Exec.imul.of(s: State, +rs: Regs, w: S.Width, +dst: U32, bits: List<&2, Bool>, v: Maybe<&2, Word(64n)>) -> Step:
  match v:
    case Some{b}:
      Exec.imul.fb(s, rs, w, dst, Word.mul(64n, Regs.get(rs, dst), b), W.Bits.flags(bits))
    case None{}:
      Step.trap{}

def Exec.div.fb(s: State, rs: Regs, q: Word(64n), r: Word(64n), fb: W.Flags & List<&2, Bool>) -> Step:
  (fl, bits2) = fb
  Step.next{State.with_rb(s, Regs.set_flags(Regs.set(Regs.set(rs, 0, q), 2, r), fl), bits2)}

def Exec.div.res(s: State, rs: Regs, bits: List<&2, Bool>, res: Maybe<&2, W.DivRes>) -> Step:
  match res:
    case Some{W.DivRes{q, r}}:
      Exec.div.fb(s, rs, q, r, W.Bits.flags(bits))
    case None{}:
      Step.trap{}

def Exec.div.of(s: State, +rs: Regs, signed: Bool, bits: List<&2, Bool>, v: Maybe<&2, Word(64n)>) -> Step:
  match signed v:
    case False{} Some{d}:
      Exec.div.res(s, rs, bits, W.U64.div_u128(Regs.get(rs, 2), Regs.get(rs, 0), d))
    case True{} Some{d}:
      Exec.div.res(s, rs, bits, W.U64.div_s128(Regs.get(rs, 2), Regs.get(rs, 0), d))
    case _ None{}:
      Step.trap{}

def Exec.mov.of(s: State, rs: Regs, mem: M.Mem, w: S.Width, dst: S.Op, v: Maybe<&2, Word(64n)>) -> Step:
  match v:
    case Some{val}:
      Step.of_write(s, Op.write(rs, mem, w, dst, val))
    case None{}:
      Step.trap{}

def Exec.movzx.of(s: State, rs: Regs, w: S.Width, dst: U32, v: Maybe<&2, Word(64n)>) -> Step:
  match v:
    case Some{val}:
      Step.next{State.with_r(s, Regs.set_w(rs, w, dst, val))}
    case None{}:
      Step.trap{}

def Exec.movsxd.of(s: State, rs: Regs, dst: U32, v: Maybe<&2, Word(64n)>) -> Step:
  match v:
    case Some{val}:
      Step.next{State.with_r(s, Regs.set(rs, dst, W.U64.sext32(W.U64.lo32(val))))}
    case None{}:
      Step.trap{}

def Exec.cmov.of(s: State, rs: Regs, take: Bool, dst: U32, v: Maybe<&2, Word(64n)>) -> Step:
  match take v:
    case True{} Some{val}:
      Step.next{State.with_r(s, Regs.set(rs, dst, val))}
    case False{} Some{_}:
      Step.next{State.with_r(s, rs)}
    case _ None{}:
      Step.trap{}

def Exec.alu2.of(s: State, rs: Regs, mem: M.Mem, op: S.AluOp, +w: S.Width, dst: S.Op, va: Maybe<&2, Word(64n)>, vb: Maybe<&2, Word(64n)>) -> Step:
  match va vb:
    case Some{a} Some{b}:
      Alu.apply(s, rs, mem, w, dst, Alu.eval(w, op, a, b))
    case _ _:
      Step.trap{}

def Exec.alu1.of(s: State, rs: Regs, mem: M.Mem, op: S.AluOp, +w: S.Width, dst: S.Op, b: Word(64n), va: Maybe<&2, Word(64n)>) -> Step:
  match va:
    case Some{a}:
      Alu.apply(s, rs, mem, w, dst, Alu.eval(w, op, a, b))
    case None{}:
      Step.trap{}

def Flags.cf(f: W.Flags) -> Bool:
  match f:
    case W.Flags{_, _, cf, _}:
      cf

def Exec.inc.clean(s: State, +rs: Regs, mem: M.Mem, dst: S.Op, va: Maybe<&2, Word(64n)>) -> Step:
  match va:
    case Some{+a}:
      +r = Word.add(64n, a, W.U64.one())
      Step.of_write(s, Op.write(Regs.set_flags(rs, W.Flags.inc(64n, a, r, Flags.cf(Regs.flags(rs)))), mem, S.Width.w64{}, dst, r))
    case None{}:
      Step.trap{}

def Exec.setcc.byte(b: Bool) -> Word(64n):
  match b:
    case True{}:
      W.U64.one()
    case False{}:
      W.U64.zero()

def Exec.jcc.if(take: Bool, s: State, +rs: Regs, disp: Word(64n)) -> Step:
  match take:
    case True{}:
      Step.next{State.with_r(s, Regs.set_rip(rs, Word.add(64n, Regs.rip(rs), disp)))}
    case False{}:
      Step.next{State.with_r(s, rs)}

def Exec.jmp_rm.of(s: State, rs: Regs, v: Maybe<&2, Word(64n)>) -> Step:
  match v:
    case Some{t}:
      Step.next{State.with_r(s, Regs.set_rip(rs, t))}
    case None{}:
      Step.trap{}

def Exec.call_rm.of(s: State, rs: Regs, mem: M.Mem, v: Maybe<&2, Word(64n)>) -> Step:
  match v:
    case Some{t}:
      Exec.call.do(s, rs, mem, t)
    case None{}:
      Step.trap{}

def Exec.cqo.hi(neg: Bool) -> Word(64n):
  match neg:
    case True{}:
      Word.sub(64n, W.U64.zero(), W.U64.one())
    case False{}:
      W.U64.zero()

def Exec.instr(ins: S.Instr, s: State, +rs: Regs, +mem: M.Mem, bits: List<&2, Bool>) -> Step:
  match ins:
    case S.Instr.mov{+w, dst, src}:
      Exec.mov.of(s, rs, mem, w, dst, Op.read(rs, mem, w, src))
    case S.Instr.mov_imm{w, dst, imm}:
      Step.of_write(s, Op.write(rs, mem, w, dst, imm))
    case S.Instr.movzx8{w, dst, src}:
      Exec.movzx.of(s, rs, w, dst, Op.read(rs, mem, S.Width.w8{}, src))
    case S.Instr.movsxd{dst, src}:
      Exec.movsxd.of(s, rs, dst, Op.read(rs, mem, S.Width.w32{}, src))
    case S.Instr.lea{dst, ea}:
      Step.next{State.with_r(s, Regs.set(rs, dst, Ea.addr(rs, ea)))}
    case S.Instr.cmov{cc, dst, src}:
      Exec.cmov.of(s, rs, W.Cond.holds(cc, Regs.flags(rs)), dst, Op.read(rs, mem, S.Width.w64{}, src))
    case S.Instr.push{r}:
      Exec.push(s, rs, mem, Regs.get(rs, r))
    case S.Instr.pop{r}:
      +rsp = Regs.get(rs, 4)
      Exec.pop.of(s, rs, mem, r, Word.add(64n, rsp, W.U64.from_nat(8n)), M.Mem.load_u64(mem, rsp))
    case S.Instr.alu{op, +w, +dst, src}:
      Exec.alu2.of(s, rs, mem, op, w, dst, Op.read(rs, mem, w, dst), Op.read(rs, mem, w, src))
    case S.Instr.alu_imm{op, +w, +dst, imm}:
      Exec.alu1.of(s, rs, mem, op, w, dst, imm, Op.read(rs, mem, w, dst))
    case S.Instr.inc{+dst}:
      Exec.inc.clean(s, rs, mem, dst, Op.read(rs, mem, S.Width.w64{}, dst))
    case S.Instr.imul2{+w, dst, src}:
      Exec.imul.of(s, rs, w, dst, bits, Op.read(rs, mem, w, src))
    case S.Instr.cqo{}:
      Step.next{State.with_r(s, Regs.set(rs, 2, Exec.cqo.hi(Sd.Word.msb(64n, Regs.get(rs, 0)))))}
    case S.Instr.div{signed, src}:
      Exec.div.of(s, rs, signed, bits, Op.read(rs, mem, S.Width.w64{}, src))
    case S.Instr.shift_imm{+w, op, +dst, imm}:
      Exec.shift.of(s, rs, mem, w, op, dst, W.U64.of_u32(imm), bits, Op.read(rs, mem, w, dst))
    case S.Instr.shift_cl{+w, op, +dst}:
      Exec.shift.of(s, rs, mem, w, op, dst, Regs.get(rs, 1), bits, Op.read(rs, mem, w, dst))
    case S.Instr.setcc{cc, dst}:
      Step.of_write(s, Op.write(rs, mem, S.Width.w8{}, dst, Exec.setcc.byte(W.Cond.holds(cc, Regs.flags(rs)))))
    case S.Instr.jmp_rel{disp}:
      Step.next{State.with_r(s, Regs.set_rip(rs, Word.add(64n, Regs.rip(rs), disp)))}
    case S.Instr.jmp_rm{target}:
      Exec.jmp_rm.of(s, rs, Op.read(rs, mem, S.Width.w64{}, target))
    case S.Instr.jcc_rel{cc, disp}:
      Exec.jcc.if(W.Cond.holds(cc, Regs.flags(rs)), s, rs, disp)
    case S.Instr.call_rel{disp}:
      Exec.call.do(s, rs, mem, Word.add(64n, Regs.rip(rs), disp))
    case S.Instr.call_rm{target}:
      Exec.call_rm.of(s, rs, mem, Op.read(rs, mem, S.Width.w64{}, target))
    case S.Instr.ret{}:
      +rsp = Regs.get(rs, 4)
      Exec.ret.of(M.Mem.load_u64(mem, rsp), s, rs, mem, Word.add(64n, rsp, W.U64.from_nat(8n)))
    case S.Instr.syscall{}:
      Exec.syscall(s, rs)
    case S.Instr.ud2{}:
      Step.trap{}

def Exec.decoded(d: Maybe<&2, D.Decoded>, s: State, +rs: Regs, mem: M.Mem, bits: List<&2, Bool>) -> Step:
  match d:
    case None{}:
      Step.unsupported{}
    case Some{D.Decoded{len, ins}}:
      +rs2 = Regs.set_rip(rs, Word.add(64n, Regs.rip(rs), W.U64.from_nat(len)))
      Exec.instr(ins, s, rs2, mem, bits)

def Exec.fetched(bs: List<&2, Word(8n)>, s: State, rs: Regs, mem: M.Mem, bits: List<&2, Bool>) -> Step:
  match bs:
    case Nil{}:
      Step.trap{}
    case Con{b, rest}:
      Exec.decoded(D.Decode.bytes(Con{b, rest}), s, rs, mem, bits)

def Exec.step(s: State) -> Step:
  match s:
    case State{+rs, +mem, depth, pages, grows, calls, +bits, stdin, stdout, mode}:
      +s0: State = State{rs, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
      Exec.fetched(M.Mem.fetch(mem, Regs.rip(rs)), s0, rs, mem, bits)

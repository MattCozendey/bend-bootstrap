import Base
import ../../Shared/shared.bend as Sd
import ../Value/impl.bend as Vl
import ./impl.bend as Ir

# Backend.Ir.sem
# ==============
#
# Pure operational semantics for target-independent 64-bit Bir over a flat
# word-indexed linear memory + local register bank + call table. Mirrors
# Cir/impl.bend's two-layer proof architecture:
#   - Layer A (WasmEmit/proof.bend + sim): Wasm 3.0 executes Bir identically
#   - Layer B (Lower -> Bir.sem -> Eval): Lowered Bir simulates Bend2 Eval
#
# Kept cleanly separate from Wasm 3.0 byte decoding so Bir proofs stay fast
# and reusable across future targets (Native C, GPU kernels).

type Bir.Outcome is Data:
  Bir.Outcome.ok{val: Word(64n)}
  Bir.Outcome.halt{status: U32}
  Bir.Outcome.trap{}
  Bir.Outcome.not_done{}

type Bir.Step is Data:
  Bir.Step.cont{regs: List<&2, Word(64n)>, mem: List<&2, Word(8n)>}
  Bir.Step.ret{val: Word(64n), mem: List<&2, Word(8n)>}
  Bir.Step.halt{status: U32, mem: List<&2, Word(8n)>}
  Bir.Step.trap{}
  Bir.Step.not_done{}

# Register & Memory Accessors
# ---------------------------

def Sem.reg_get(regs: List<&2, Word(64n)>, i: Nat) -> Word(64n):
  match regs i:
    case Nil{} _:
      Word.zero(64n)
    case Con{v, _} 0n:
      v
    case Con{_, rest} 1n+j:
      Sem.reg_get(rest, j)

def Sem.reg_set(regs: List<&2, Word(64n)>, i: Nat, v: Word(64n)) -> List<&2, Word(64n)>:
  match regs i:
    case Nil{} 0n:
      [v]
    case Nil{} 1n+j:
      Con{Word.zero(64n), Sem.reg_set([], j, v)}
    case Con{_, rest} 0n:
      Con{v, rest}
    case Con{h, rest} 1n+j:
      Con{h, Sem.reg_set(rest, j, v)}

def Sem.byte_get(mem: List<&2, Word(8n)>, addr: Nat) -> Word(8n):
  match mem addr:
    case Nil{} _:
      Word.zero(8n)
    case Con{b, _} 0n:
      b
    case Con{_, rest} 1n+j:
      Sem.byte_get(rest, j)

def Sem.byte_set(mem: List<&2, Word(8n)>, addr: Nat, b: Word(8n)) -> List<&2, Word(8n)>:
  match mem addr:
    case Nil{} 0n:
      [b]
    case Nil{} 1n+j:
      Con{Word.zero(8n), Sem.byte_set([], j, b)}
    case Con{_, rest} 0n:
      Con{b, rest}
    case Con{h, rest} 1n+j:
      Con{h, Sem.byte_set(rest, j, b)}

def Sem.load_le(n: Nat, +mem: List<&2, Word(8n)>, +addr: Nat) -> Word(Nat.mul(n, 8n)):
  match n:
    case 0n:
      WNil{}
    case 1n+(+p):
      Sd.Word.cat(8n, Nat.mul(p, 8n), Sem.byte_get(mem, addr), Sem.load_le(p, mem, 1n+addr))

def Sem.store_le(n: Nat, mem: List<&2, Word(8n)>, +addr: Nat, +w: Word(Nat.mul(n, 8n))) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      mem
    case 1n+(+p):
      +lo = Sd.Word.low(8n, Nat.mul(p, 8n), w)
      +hi = Sd.Word.high(8n, Nat.mul(p, 8n), w)
      Sem.store_le(p, Sem.byte_set(mem, addr, lo), 1n+addr, hi)

def Sem.load64(mem: List<&2, Word(8n)>, addr: Nat) -> Word(64n):
  Sem.load_le(8n, mem, addr)

def Sem.load32(mem: List<&2, Word(8n)>, addr: Nat) -> Word(64n):
  Sd.Word.pad(32n, 32n, Sem.load_le(4n, mem, addr))

def Sem.store64(mem: List<&2, Word(8n)>, addr: Nat, v: Word(64n)) -> List<&2, Word(8n)>:
  Sem.store_le(8n, mem, addr, v)

def Sem.store32(mem: List<&2, Word(8n)>, addr: Nat, v: Word(64n)) -> List<&2, Word(8n)>:
  Sem.store_le(4n, mem, addr, Sd.Word.low(32n, 32n, v))

def Sem.mem_copy.go(n: Nat, +mem: List<&2, Word(8n)>, +dst: Nat, +src: Nat) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      mem
    case 1n+(+p):
      +b = Sem.byte_get(mem, src)
      Sem.mem_copy.go(p, Sem.byte_set(mem, dst, b), 1n+dst, 1n+src)

# 64-bit Arithmetic & Bitwise Evaluation
# --------------------------------------

def Sem.w64_bool(b: Bool) -> Word(64n):
  match b:
    case True{}:
      Ir.Bir.u64(1, 0)
    case False{}:
      Word.zero(64n)

def Sem.shl_n(k: Nat, w: Word(64n)) -> Word(64n):
  match k:
    case 0n:
      w
    case 1n+(+p):
      Sem.shl_n(p, Word.shl(64n, w))

def Sem.shr_n(k: Nat, w: Word(64n)) -> Word(64n):
  match k:
    case 0n:
      w
    case 1n+(+p):
      Sem.shr_n(p, Word.shr(64n, w))

def Sem.shift_amt(b: Word(64n)) -> Nat:
  Word.to_nat(6n, Sd.Word.low(6n, 58n, b))

def Sem.eval_op(op: Ir.Bir.Op, a: Word(64n), b: Word(64n)) -> Word(64n):
  match op:
    case Ir.Bir.Op.add{}: Word.add(64n, a, b)
    case Ir.Bir.Op.sub{}: Word.sub(64n, a, b)
    case Ir.Bir.Op.mul{}: Word.mul(64n, a, b)
    case Ir.Bir.Op.and{}: Word.and(64n, a, b)
    case Ir.Bir.Op.or{}: Word.or(64n, a, b)
    case Ir.Bir.Op.xor{}: Word.xor(64n, a, b)
    case Ir.Bir.Op.shl{}: Sem.shl_n(Sem.shift_amt(b), a)
    case Ir.Bir.Op.shr_u{}: Sem.shr_n(Sem.shift_amt(b), a)
    case Ir.Bir.Op.eq{}: Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, a, b)))
    case Ir.Bir.Op.ne{}: Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, a, b))))
    case Ir.Bir.Op.lt_u{}: Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, a, b)))
    case Ir.Bir.Op.le_u{}: Sem.w64_bool(Bool.not(Cmp.is_gt(Word.cmp(64n, a, b))))
    case Ir.Bir.Op.gt_u{}: Sem.w64_bool(Cmp.is_gt(Word.cmp(64n, a, b)))
    case Ir.Bir.Op.ge_u{}: Sem.w64_bool(Bool.not(Cmp.is_lt(Word.cmp(64n, a, b))))

def Sem.addr32(v: Word(64n), off: U32) -> Nat:
  Nat.add(Word.to_nat(32n, Sd.Word.low(32n, 32n, v)), U32.to_nat(off))

def Sem.eq_bytes.go(n: Nat, +mem: List<&2, Word(8n)>, +a: Nat, +b: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Cmp.is_eq(Word.cmp(8n, Sem.byte_get(mem, a), Sem.byte_get(mem, b))) && Sem.eq_bytes.go(p, mem, 1n+a, 1n+b)

def Sem.hash_bytes.go(n: Nat, +mem: List<&2, Word(8n)>, +p: Nat, acc: Word(64n)) -> Word(64n):
  match n:
    case 0n:
      acc
    case 1n+m:
      +b = Sem.byte_get(mem, p)
      +acc2 = Word.mul(64n, Word.xor(64n, acc, Sd.Word.pad(8n, 56n, b)), Ir.Bir.u64(2135587861, 2654435769))
      Sem.hash_bytes.go(m, mem, 1n+p, acc2)

def Sem.eval_expr(e: Ir.Bir.Expr, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>) -> Word(64n):
  match e:
    case Ir.Bir.Expr.const64{v}:
      v
    case Ir.Bir.Expr.get{r}:
      Sem.reg_get(regs, r)
    case Ir.Bir.Expr.op{op, a, b}:
      Sem.eval_op(op, Sem.eval_expr(a, regs, mem), Sem.eval_expr(b, regs, mem))
    case Ir.Bir.Expr.eqz{a}:
      Sem.w64_bool(Sd.Word.is_zero(64n, Sem.eval_expr(a, regs, mem)))
    case Ir.Bir.Expr.load64{addr, off}:
      Sem.load64(mem, Sem.addr32(Sem.eval_expr(addr, regs, mem), off))
    case Ir.Bir.Expr.load32{addr, off}:
      Sem.load32(mem, Sem.addr32(Sem.eval_expr(addr, regs, mem), off))
    case Ir.Bir.Expr.simd_eq{a, b, len}:
      +pa = Sem.addr32(Sem.eval_expr(a, regs, mem), 0)
      +pb = Sem.addr32(Sem.eval_expr(b, regs, mem), 0)
      +n = Sem.addr32(Sem.eval_expr(len, regs, mem), 0)
      Sem.w64_bool(Sem.eq_bytes.go(n, mem, pa, pb))
    case Ir.Bir.Expr.hash64{ptr, len}:
      +p = Sem.addr32(Sem.eval_expr(ptr, regs, mem), 0)
      +n = Sem.addr32(Sem.eval_expr(len, regs, mem), 0)
      Sem.hash_bytes.go(n, mem, p, Ir.Bir.u64(656542357, 1367130551))

def Sem.eval_exprs(es: List<&2, Ir.Bir.Expr>, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>) -> List<&2, Word(64n)>:
  match es:
    case Nil{}:
      []
    case Con{h, t}:
      Con{Sem.eval_expr(h, regs, mem), Sem.eval_exprs(t, regs, mem)}

def Sem.is_nonzero(w: Word(64n)) -> Bool:
  Bool.not(Sd.Word.is_zero(64n, w))

# Statement Execution (parameterized by call oracle for modular proofs)
# ---------------------------------------------------------------------

def Sem.exec.if(cond: Bool, yes: Ir.Bir.Stmt, no: Ir.Bir.Stmt) -> Ir.Bir.Stmt:
  match cond:
    case True{}:
      yes
    case False{}:
      no

def Sem.exec.seq_next(
  r1: Bir.Step,
  cont: List<&2, Word(64n)> -> List<&2, Word(8n)> -> Bir.Step
) -> Bir.Step:
  match r1:
    case Bir.Step.cont{rs, mem}:
      cont(rs, mem)
    case Bir.Step.ret{v, mem}:
      Bir.Step.ret{v, mem}
    case Bir.Step.halt{st, mem}:
      Bir.Step.halt{st, mem}
    case Bir.Step.trap{}:
      Bir.Step.trap{}
    case Bir.Step.not_done{}:
      Bir.Step.not_done{}

def Sem.exec.call_done(dst: Nat, +regs: List<&2, Word(64n)>, res: Bir.Step) -> Bir.Step:
  match res:
    case Bir.Step.ret{v, mem2}:
      Bir.Step.cont{Sem.reg_set(regs, dst, v), mem2}
    case Bir.Step.halt{st, mem2}:
      Bir.Step.halt{st, mem2}
    case Bir.Step.trap{}:
      Bir.Step.trap{}
    case Bir.Step.not_done{}:
      Bir.Step.not_done{}
    case Bir.Step.cont{_, _}:
      Bir.Step.trap{}

def Sem.exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Bir.Step,
  fuel: Nat,
  s: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>
) -> Bir.Step:
  match fuel:
    case 0n:
      Bir.Step.not_done{}
    case 1n+f:
      match s:
        case Ir.Bir.Stmt.nop{}:
          Bir.Step.cont{regs, mem}
        case Ir.Bir.Stmt.seq{a, b}:
          +f1 = f
          Sem.exec.seq_next(Sem.exec(~on_call, f1, a, regs, mem),
            rs2 => mem2 => Sem.exec(~on_call, f1, b, rs2, mem2))
        case Ir.Bir.Stmt.set{r, val}:
          Bir.Step.cont{Sem.reg_set(regs, r, Sem.eval_expr(val, regs, mem)), mem}
        case Ir.Bir.Stmt.store64{addr, off, val}:
          +a = Sem.addr32(Sem.eval_expr(addr, regs, mem), off)
          +v = Sem.eval_expr(val, regs, mem)
          Bir.Step.cont{regs, Sem.store64(mem, a, v)}
        case Ir.Bir.Stmt.store32{addr, off, val}:
          +a = Sem.addr32(Sem.eval_expr(addr, regs, mem), off)
          +v = Sem.eval_expr(val, regs, mem)
          Bir.Step.cont{regs, Sem.store32(mem, a, v)}
        case Ir.Bir.Stmt.mem_copy{dst, src, len}:
          +d = Sem.addr32(Sem.eval_expr(dst, regs, mem), 0)
          +sc = Sem.addr32(Sem.eval_expr(src, regs, mem), 0)
          +n = Sem.addr32(Sem.eval_expr(len, regs, mem), 0)
          Bir.Step.cont{regs, Sem.mem_copy.go(n, mem, d, sc)}
        case Ir.Bir.Stmt.if{cond, yes, no}:
          Sem.exec(~on_call, f, Sem.exec.if(Sem.is_nonzero(Sem.eval_expr(cond, regs, mem)), yes, no), regs, mem)
        case Ir.Bir.Stmt.while{+cond, +body}:
          +f1 = f
          Sem.exec(~on_call, f1,
            Sem.exec.if(Sem.is_nonzero(Sem.eval_expr(cond, regs, mem)),
              Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}},
              Ir.Bir.Stmt.nop{}),
            regs, mem)
        case Ir.Bir.Stmt.call{fn_idx, args, dst}:
          Sem.exec.call_done(dst, regs, on_call(fn_idx, Sem.eval_exprs(args, regs, mem), mem))
        case Ir.Bir.Stmt.ret{val}:
          Bir.Step.ret{Sem.eval_expr(val, regs, mem), mem}
        case Ir.Bir.Stmt.halt{st}:
          Bir.Step.halt{st, mem}
        case _:
          Bir.Step.trap{}

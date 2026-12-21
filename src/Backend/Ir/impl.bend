import Base
import ../../Shared/shared.bend as Sd

# Backend.Ir (Bir)
# ================
#
# Target-independent 64-bit structured-loop IR designed from the Step 5
# measured winners:
#   - direct i64 value-passing calls (2.7x-3.5x vs heap frames)
#   - structured loops + br_table switch (2.3x-2.7x vs return_call_ref)
#   - typed call_ref for open closures (1.75x vs call_indirect on V8)
#   - v128 SIMD byte equality (18-22.5 GB/s) & i64 scalar hashing (8-9 GB/s)
#   - bulk memory.copy for incremental linking and trie node path copies
#
# Emits Wasm 3.0 now (and C/LLVM/GPU kernels later via the same IR).

type Bir.Op is Data:
  Bir.Op.add{}
  Bir.Op.sub{}
  Bir.Op.mul{}
  Bir.Op.and{}
  Bir.Op.or{}
  Bir.Op.xor{}
  Bir.Op.shl{}
  Bir.Op.shr_u{}
  Bir.Op.eq{}
  Bir.Op.ne{}
  Bir.Op.lt_u{}
  Bir.Op.le_u{}
  Bir.Op.gt_u{}
  Bir.Op.ge_u{}

type Bir.Expr is Data:
  Bir.Expr.const64{v: Word(64n)}
  Bir.Expr.get{reg: Nat}
  Bir.Expr.op{op: Bir.Op, a: Bir.Expr, b: Bir.Expr}
  Bir.Expr.eqz{a: Bir.Expr}
  Bir.Expr.load64{addr: Bir.Expr, offset: U32}
  Bir.Expr.load32{addr: Bir.Expr, offset: U32}
  Bir.Expr.simd_eq{a: Bir.Expr, b: Bir.Expr, len: Bir.Expr}
  Bir.Expr.hash64{ptr: Bir.Expr, len: Bir.Expr}

type Bir.Stmt is Data:
  Bir.Stmt.nop{}
  Bir.Stmt.seq{a: Bir.Stmt, b: Bir.Stmt}
  Bir.Stmt.set{reg: Nat, val: Bir.Expr}
  Bir.Stmt.store64{addr: Bir.Expr, offset: U32, val: Bir.Expr}
  Bir.Stmt.store32{addr: Bir.Expr, offset: U32, val: Bir.Expr}
  Bir.Stmt.mem_copy{dst: Bir.Expr, src: Bir.Expr, len: Bir.Expr}
  Bir.Stmt.if{cond: Bir.Expr, yes: Bir.Stmt, no: Bir.Stmt}
  Bir.Stmt.while{cond: Bir.Expr, body: Bir.Stmt}
  Bir.Stmt.switch{scrut: Bir.Expr, arms: Bir.Stmt, count: U32, fallback: Bir.Stmt}
  Bir.Stmt.arm{body: Bir.Stmt, next: Bir.Stmt, exit_depth: U32}
  Bir.Stmt.call{fn_idx: U32, args: List<&2, Bir.Expr>, dst: Nat}
  Bir.Stmt.call_ref{fn_ref: Bir.Expr, type_idx: U32, args: List<&2, Bir.Expr>, dst: Nat}
  Bir.Stmt.ret{val: Bir.Expr}
  Bir.Stmt.halt{status: U32}

# A target-independent function taking `params` i64 values and returning 1 i64
# value, tagged with an OriginId side-table index for name sections/flamegraphs.
type Bir.Func is Data:
  Bir.Func{params: Nat, locals: Nat, body: Bir.Stmt, origin: U32}

# Smart constructor: flatten sequential statements cleanly
def Bir.do(ss: List<&2, Bir.Stmt>) -> Bir.Stmt:
  match ss:
    case Nil{}:
      Bir.Stmt.nop{}
    case Con{s, Nil{}}:
      s
    case Con{s, rest}:
      Bir.Stmt.seq{s, Bir.do(rest)}

def Bir.u64(lo: U32, hi: U32) -> Word(64n):
  match lo hi:
    case U32{lw} U32{hw}:
      Sd.Word.cat(32n, 32n, lw, hw)

# Static RC-with-reuse node allocation:
# Checks tag==0 (heap ptr), then in ONE mask+eq checks rc==1 and arity==k
# ((hdr & 0xffffffff_0000ffff) == (1 << 32 | arity)). Reuses old_reg in place
# when unique; otherwise delegates to fallback_fn.
def Bir.reuse_or_alloc(
  +old_reg: Nat,
  arity: U32,
  +hdr_word: Word(64n),
  +fallback_fn: U32,
  +dst_reg: Nat,
  +tmp_hdr: Nat
) -> Bir.Stmt:
  +fb = {Bir.Stmt.call{fallback_fn, [Bir.Expr.get{old_reg}, Bir.Expr.const64{hdr_word}], dst_reg} : Bir.Stmt}
  Bir.Stmt.if{
    Bir.Expr.eqz{Bir.Expr.op{Bir.Op.and{}, Bir.Expr.get{old_reg}, Bir.Expr.const64{Bir.u64(7, 0)}}},
    Bir.Stmt.seq{
      Bir.Stmt.set{tmp_hdr, Bir.Expr.load64{Bir.Expr.get{old_reg}, 0}},
      Bir.Stmt.if{
        Bir.Expr.op{Bir.Op.eq{},
          Bir.Expr.op{Bir.Op.and{}, Bir.Expr.get{tmp_hdr}, Bir.Expr.const64{Bir.u64(65535, 4294967295)}},
          Bir.Expr.const64{Bir.u64(arity, 1)}},
        Bir.Stmt.seq{
          Bir.Stmt.set{dst_reg, Bir.Expr.get{old_reg}},
          Bir.Stmt.store64{Bir.Expr.get{dst_reg}, 0, Bir.Expr.const64{hdr_word}}
        },
        fb
      }
    },
    fb
  }

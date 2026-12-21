import Base
import ../../Shared/shared.bend as Sd
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em

# Backend.Runtime
# ===============
#
# 64-bit RC-with-in-place-reuse runtime routines for the Step 5 winning
# architecture, emitted as pre-encoded Wasm 3.0 function bodies:
#   0: alloc(size: i32) -> i32             (host export)
#   1: run(ptr: i32, len: i32) -> i32      (host export, status 0/1/2/3)
#   2: rt_alloc(arity: i64) -> i64         (size-class free-list + bump + grow)
#   3: rt_inc(v: i64) -> i64               (heap RC increment)
#   4: rt_dec(v: i64) -> i64               (heap RC decrement + free-list push)
#   5: rt_reuse_fb(old: i64, hdr: i64) -> i64 (Bir.reuse_or_alloc slow path)
#   6: rt_v128_eq(a, b, len: i64) -> i64   (v128 SIMD 16B equality + tail)
#   7: rt_hash64(ptr, len: i64) -> i64     (i64 scalar 8B mix + tail)
#
# Memory layout (page 0 = 0..65535):
#   [0..4]    : output bytes ptr (i32)
#   [4..8]    : output bytes len (i32)
#   [64..128] : size-class free-list heads for arity 1..8 (8 x i64)
#   [65536..] : linear heap (8-byte aligned nodes, bumped by global 0 heap_ptr)

def Rt.u64(lo: U32, hi: U32) -> Word(64n):
  Ir.Bir.u64(lo, hi)

# func 2: rt_alloc(arity: i64) -> ptr: i64 (0 on OOM)
# Checks free-list head at [64 + ((arity - 1) << 3)] for arity 1..8;
# else bumps global 0 (heap_ptr) by 8 + (arity << 3), growing memory if needed.
def Rt.body.rt_alloc() -> List<&2, Word(8n)>:
  # params: 0=arity(i64); locals: 1=slot(i64), 2=ptr(i64), 3=bytes(i64), 4=need(i64), 5=pages(i32)
  Em.Emit.sized(Em.Emit.cat([Em.Emit.b(2), Em.Emit.b(4), Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(127)], [
    # if (arity >= 1 && arity <= 8): try free-list pop
    Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(66), Em.Emit.b(1), Em.Emit.b(125), # arity - 1
    Em.Emit.b(34), Em.Emit.b(1), Em.Emit.b(66), Em.Emit.b(8), Em.Emit.b(84),  # (arity-1) <_u 8
    Em.Emit.b(4), Em.Emit.b(64),
      # slot = 64 + ((arity - 1) << 3)
      Em.Emit.b(66), Em.Emit.b(192), Em.Emit.b(0), Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(66), Em.Emit.b(3), Em.Emit.b(134), Em.Emit.b(124),
      Em.Emit.b(34), Em.Emit.b(1),
      Em.Emit.b(167), Em.Emit.b(41), Em.Emit.b(3), Em.Emit.b(0), # ptr = load64(slot)
      Em.Emit.b(34), Em.Emit.b(2), Em.Emit.b(80), Em.Emit.b(69), # if ptr != 0
      Em.Emit.b(4), Em.Emit.b(64),
        # store64(slot, load64(ptr + 8)) (next free pointer is stored in field 0)
        Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(167),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(167), Em.Emit.b(41), Em.Emit.b(3), Em.Emit.b(8),
        Em.Emit.b(55), Em.Emit.b(3), Em.Emit.b(0),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(15), # return ptr
      Em.Emit.b(11),
    Em.Emit.b(11),
    # bytes = 8 + (arity << 3)
    Em.Emit.b(66), Em.Emit.b(8), Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(66), Em.Emit.b(3), Em.Emit.b(134), Em.Emit.b(124),
    Em.Emit.b(33), Em.Emit.b(3),
    # ptr = heap_ptr; need = ptr + bytes
    Em.Emit.b(35), Em.Emit.b(0), Em.Emit.b(34), Em.Emit.b(2),
    Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(124), Em.Emit.b(34), Em.Emit.b(4),
    # if need > heap_end: grow memory
    Em.Emit.b(35), Em.Emit.b(1), Em.Emit.b(86),
    Em.Emit.b(4), Em.Emit.b(64),
      # pages = ((need - heap_end + 65535) >> 16) as i32
      Em.Emit.b(32), Em.Emit.b(4), Em.Emit.b(35), Em.Emit.b(1), Em.Emit.b(125),
      Em.Emit.b(66), Em.Emit.b(255), Em.Emit.b(255), Em.Emit.b(3), Em.Emit.b(124),
      Em.Emit.b(66), Em.Emit.b(16), Em.Emit.b(136), Em.Emit.b(167), Em.Emit.b(34), Em.Emit.b(5),
      Em.Emit.b(64), Em.Emit.b(0), # memory.grow 0
      Em.Emit.b(65), Em.Emit.b(127), Em.Emit.b(70), # == -1 -> OOM
      Em.Emit.b(4), Em.Emit.b(64),
        Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(15),
      Em.Emit.b(11),
      # heap_end += (pages << 16)
      Em.Emit.b(35), Em.Emit.b(1), Em.Emit.b(32), Em.Emit.b(5), Em.Emit.b(173),
      Em.Emit.b(66), Em.Emit.b(16), Em.Emit.b(134), Em.Emit.b(124), Em.Emit.b(36), Em.Emit.b(1),
    Em.Emit.b(11),
    # heap_ptr = need; return ptr
    Em.Emit.b(32), Em.Emit.b(4), Em.Emit.b(36), Em.Emit.b(0),
    Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(11)
  ]))

# func 3: rt_inc(v: i64) -> v: i64
# If (v & 7) == 0 and v != 0 and (hdr >> 32) != 0: hdr += (1 << 32)
def Rt.body.rt_inc() -> List<&2, Word(8n)>:
  # params: 0=v; locals: 1=hdr(i64)
  +one_hi = Em.Emit.sleb64(Rt.u64(0, 1))
  +code = Em.Emit.cat([
    Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(66), Em.Emit.b(7), Em.Emit.b(131), Em.Emit.b(80),
    Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(80), Em.Emit.b(69), Em.Emit.b(113),
    Em.Emit.b(4), Em.Emit.b(64),
      Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(167), Em.Emit.b(41), Em.Emit.b(3), Em.Emit.b(0), Em.Emit.b(34), Em.Emit.b(1),
      Em.Emit.b(66), Em.Emit.b(32), Em.Emit.b(136), Em.Emit.b(80), Em.Emit.b(69),
      Em.Emit.b(4), Em.Emit.b(64),
        Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(167),
        Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(66)
  ], Em.Emit.cat(one_hi, [
        Em.Emit.b(124), Em.Emit.b(55), Em.Emit.b(3), Em.Emit.b(0),
      Em.Emit.b(11),
    Em.Emit.b(11),
    Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(11)
  ]))
  Em.Emit.sized(Em.Emit.cat([Em.Emit.b(1), Em.Emit.b(1), Em.Emit.b(126)], code))

def Rt.bir.is_ptr(+r: Nat) -> Ir.Bir.Expr:
  Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Rt.u64(7, 0)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Word.zero(64n)}}}

# Iterative non-recursive cascading RC decrement (1 Wasm frame forever, 0 aux stack):
#   - Fast path (non-ptr, null, immortal rc == 0): no-op, returns 0
#   - Shared path (rc > 1): decrements rc in place, 0 loops, returns 0
#   - Unique path (rc == 1): intrusive 32-bit worklist in dead header word [node + 4],
#     cascades through all child pointers (skipping closure fn_idx and bytes payloads),
#     and pushes every dead arity 1..8 node onto its size-class free list [64..128].
def Rt.bir.rt_dec_child_step() -> Ir.Bir.Stmt:
  +one_hi = Rt.u64(0, 1)
  Ir.Bir.do([
    Ir.Bir.Stmt.set{7n, Ir.Bir.Expr.load64{
      Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{4n},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{6n}, Ir.Bir.Expr.const64{Rt.u64(3, 0)}}}, 8}},
    Ir.Bir.Stmt.if{
      Rt.bir.is_ptr(7n),
      Ir.Bir.do([
        Ir.Bir.Stmt.set{1n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n}, 0}},
        Ir.Bir.Stmt.set{2n, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.u64(32, 0)}}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Rt.u64(1, 0)}},
          Ir.Bir.do([
            Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{7n}, 4, Ir.Bir.Expr.get{3n}},
            Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.get{7n}}
          ]),
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{7n}, 0,
              Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{one_hi}}},
            Ir.Bir.Stmt.nop{}
          }
        }
      ]),
      Ir.Bir.Stmt.nop{}
    },
    Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{6n}, Ir.Bir.Expr.const64{Rt.u64(1, 0)}}}
  ])

def Rt.bir.rt_dec_push_fl() -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{5n}, Ir.Bir.Expr.const64{Rt.u64(1, 0)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{8n}, Ir.Bir.Expr.const64{Rt.u64(8, 0)}},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.const64{Rt.u64(64, 0)},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{8n}, Ir.Bir.Expr.const64{Rt.u64(3, 0)}}}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{4n}, 8, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{8n}, 0}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{8n}, 0, Ir.Bir.Expr.get{4n}}
      ]),
      Ir.Bir.Stmt.nop{}
    }
  ])

def Rt.bir.rt_dec_work_body() -> Ir.Bir.Stmt:
  +mask16 = Rt.u64(65535, 0)
  Ir.Bir.do([
    Ir.Bir.Stmt.set{4n, Ir.Bir.Expr.get{3n}},
    Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{4n}, 4}},
    Ir.Bir.Stmt.set{1n, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{4n}, 0}},
    Ir.Bir.Stmt.set{5n, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{mask16}}},
    Ir.Bir.Stmt.set{2n, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.u64(24, 0)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Rt.u64(3, 0)}},
      Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.get{5n}},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Rt.u64(1, 0)}},
        Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.const64{Rt.u64(1, 0)}},
        Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.const64{Word.zero(64n)}}
      }
    },
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n}, Ir.Bir.Expr.get{5n}},
      Rt.bir.rt_dec_child_step()
    },
    Rt.bir.rt_dec_push_fl()
  ])

def Rt.bir.rt_dec_body() -> Ir.Bir.Stmt:
  # params: 0=v; locals: 1=hdr, 2=rc/kind, 3=work, 4=cur, 5=arity, 6=i, 7=ch, 8=slot
  +one_hi = Rt.u64(0, 1)
  Ir.Bir.Stmt.if{
    Rt.bir.is_ptr(0n),
    Ir.Bir.do([
      Ir.Bir.Stmt.set{1n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{0n}, 0}},
      Ir.Bir.Stmt.set{2n, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.u64(32, 0)}}},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Rt.u64(1, 0)}},
        Ir.Bir.do([
          Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{0n}, 4, Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.get{0n}},
          Ir.Bir.Stmt.while{Ir.Bir.Expr.get{3n}, Rt.bir.rt_dec_work_body()}
        ]),
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{0n}, 0,
            Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{one_hi}}},
          Ir.Bir.Stmt.nop{}
        }
      }
    ]),
    Ir.Bir.Stmt.nop{}
  }

def Rt.bir.rt_dec() -> Ir.Bir.Func:
  Ir.Bir.Func{1n, 8n, Rt.bir.rt_dec_body(), 0}

# func 4: rt_dec(v: i64) -> 0
def Rt.body.rt_dec() -> List<&2, Word(8n)>:
  Em.Emit.func_body(Rt.bir.rt_dec())

# func 5: rt_reuse_fb(old: i64, hdr: i64) -> ptr: i64 (Bir.reuse_or_alloc slow path)
def Rt.body.rt_reuse_fb() -> List<&2, Word(8n)>:
  # params: 0=old, 1=hdr; locals: 2=ptr, 3=tmp
  +mask16 = Rt.u64(65535, 0)
  +body = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_dec(), [Ir.Bir.Expr.get{0n}], 3n},
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{mask16}}], 2n},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{2n}},
      Ir.Bir.Stmt.halt{1},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{2n}, 0, Ir.Bir.Expr.get{1n}}
    },
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{2n}}
  ])
  Em.Emit.func_body(Ir.Bir.Func{2n, 2n, body, 0})

# func 6: rt_v128_eq(a: i64, b: i64, len: i64) -> bool_i64
# Step 5 winner (20-21 GB/s): 16-byte v128 i8x16.eq + i8x16.all_true + byte tail
def Rt.body.rt_v128_eq() -> List<&2, Word(8n)>:
  # params: 0=a(i64), 1=b(i64), 2=len(i64); locals: 3=i(i64), 4=n16(i64)
  Em.Emit.sized(Em.Emit.cat([Em.Emit.b(1), Em.Emit.b(2), Em.Emit.b(126)], [
    # n16 = len & ~15
    Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(66), Em.Emit.b(112), Em.Emit.b(131), Em.Emit.b(33), Em.Emit.b(4),
    # SIMD loop: while i < n16
    Em.Emit.b(2), Em.Emit.b(64), Em.Emit.b(3), Em.Emit.b(64),
      Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(32), Em.Emit.b(4), Em.Emit.b(90), Em.Emit.b(13), Em.Emit.b(1),
      Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(124), Em.Emit.b(167), Em.Emit.b(253), Em.Emit.b(0), Em.Emit.b(0), Em.Emit.b(0),
      Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(124), Em.Emit.b(167), Em.Emit.b(253), Em.Emit.b(0), Em.Emit.b(0), Em.Emit.b(0),
      Em.Emit.b(253), Em.Emit.b(35), # i8x16.eq
      Em.Emit.b(253), Em.Emit.b(99), # i8x16.all_true
      Em.Emit.b(69),
      Em.Emit.b(4), Em.Emit.b(64), Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(15), Em.Emit.b(11),
      Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(66), Em.Emit.b(16), Em.Emit.b(124), Em.Emit.b(33), Em.Emit.b(3),
      Em.Emit.b(12), Em.Emit.b(0),
    Em.Emit.b(11), Em.Emit.b(11),
    # scalar tail: while i < len
    Em.Emit.b(2), Em.Emit.b(64), Em.Emit.b(3), Em.Emit.b(64),
      Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(90), Em.Emit.b(13), Em.Emit.b(1),
      Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(124), Em.Emit.b(167), Em.Emit.b(45), Em.Emit.b(0), Em.Emit.b(0),
      Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(124), Em.Emit.b(167), Em.Emit.b(45), Em.Emit.b(0), Em.Emit.b(0),
      Em.Emit.b(71),
      Em.Emit.b(4), Em.Emit.b(64), Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(15), Em.Emit.b(11),
      Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(66), Em.Emit.b(1), Em.Emit.b(124), Em.Emit.b(33), Em.Emit.b(3),
      Em.Emit.b(12), Em.Emit.b(0),
    Em.Emit.b(11), Em.Emit.b(11),
    Em.Emit.b(66), Em.Emit.b(1), Em.Emit.b(11)
  ]))

# func 7: rt_hash64(ptr: i64, len: i64) -> hash: i64
# Step 5 winner (7.7-8.1 GB/s): 8-byte i64 scalar multiply-xor + byte tail
def Rt.body.rt_hash64() -> List<&2, Word(8n)>:
  # params: 0=ptr, 1=len; locals: 2=i, 3=n8, 4=acc
  +seed = Em.Emit.sleb64(Rt.u64(656542357, 1367130551))   # 0x517cc1b727220a95
  +mul = Em.Emit.sleb64(Rt.u64(2135587861, 2654435769))   # 0x9e3779b97f4a7c15
  +code = Em.Emit.concat([
    [Em.Emit.b(66)], seed, [Em.Emit.b(33), Em.Emit.b(4)],
    [Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(66), Em.Emit.b(120), Em.Emit.b(131), Em.Emit.b(33), Em.Emit.b(3)],
    # 8-byte loop
    [
      Em.Emit.b(2), Em.Emit.b(64), Em.Emit.b(3), Em.Emit.b(64),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(90), Em.Emit.b(13), Em.Emit.b(1),
        Em.Emit.b(32), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(124), Em.Emit.b(167), Em.Emit.b(41), Em.Emit.b(0), Em.Emit.b(0),
        Em.Emit.b(133), Em.Emit.b(66)
    ],
    mul,
    [
        Em.Emit.b(126), Em.Emit.b(33), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(66), Em.Emit.b(8), Em.Emit.b(124), Em.Emit.b(33), Em.Emit.b(2),
        Em.Emit.b(12), Em.Emit.b(0),
      Em.Emit.b(11), Em.Emit.b(11),
      # byte tail
      Em.Emit.b(2), Em.Emit.b(64), Em.Emit.b(3), Em.Emit.b(64),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(90), Em.Emit.b(13), Em.Emit.b(1),
        Em.Emit.b(32), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(124), Em.Emit.b(167), Em.Emit.b(45), Em.Emit.b(0), Em.Emit.b(0), Em.Emit.b(173),
        Em.Emit.b(133), Em.Emit.b(66)
    ],
    mul,
    [
        Em.Emit.b(126), Em.Emit.b(33), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(66), Em.Emit.b(1), Em.Emit.b(124), Em.Emit.b(33), Em.Emit.b(2),
        Em.Emit.b(12), Em.Emit.b(0),
      Em.Emit.b(11), Em.Emit.b(11),
      Em.Emit.b(32), Em.Emit.b(4), Em.Emit.b(11)
    ]
  ])
  Em.Emit.sized(Em.Emit.cat([Em.Emit.b(1), Em.Emit.b(3), Em.Emit.b(126)], code))

# func 0: host export alloc(size: i32) -> addr: i32 (-1 on OOM)
def Rt.body.host_alloc() -> List<&2, Word(8n)>:
  # params: 0=size(i32); locals: 1=words(i64), 2=ptr(i64)
  Em.Emit.sized(Em.Emit.cat([Em.Emit.b(1), Em.Emit.b(2), Em.Emit.b(126)], [
    # words = (size + 7) >> 3
    Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(173), Em.Emit.b(66), Em.Emit.b(7), Em.Emit.b(124),
    Em.Emit.b(66), Em.Emit.b(3), Em.Emit.b(136), Em.Emit.b(33), Em.Emit.b(1),
    # ptr = rt_alloc(words)
    Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(16), Em.Emit.b(2), Em.Emit.b(34), Em.Emit.b(2),
    Em.Emit.b(80),
    Em.Emit.b(4), Em.Emit.b(127),
      Em.Emit.b(65), Em.Emit.b(127), # -1 on OOM
    Em.Emit.b(5),
      Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(66), Em.Emit.b(8), Em.Emit.b(124), Em.Emit.b(167),
    Em.Emit.b(11),
    Em.Emit.b(11)
  ]))

# func 1: host export run(ptr: i32, len: i32) -> status: i32
# Calls entry_fn(ptr_i64, len_i64) and returns global 3 (halt_status)
def Rt.body.host_run(entry_fn: U32) -> List<&2, Word(8n)>:
  +code = Em.Emit.concat([
    [
      Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(36), Em.Emit.b(3), # halt_status = 0
      Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(173),
      Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(173),
      Em.Emit.b(16)
    ],
    Em.Emit.uleb(entry_fn),
    [
      Em.Emit.b(26), # drop i64
      Em.Emit.b(35), Em.Emit.b(3), # return halt_status
      Em.Emit.b(11)
    ]
  ])
  Em.Emit.sized(Em.Emit.cat([Em.Emit.b(0)], code))

# All 8 fixed runtime function bodies (indices 0..7)
def Rt.bodies(entry_fn: U32) -> List<&2, List<&2, Word(8n)>>:
  [
    Rt.body.host_alloc(),
    Rt.body.host_run(entry_fn),
    Rt.body.rt_alloc(),
    Rt.body.rt_inc(),
    Rt.body.rt_dec(),
    Rt.body.rt_reuse_fb(),
    Rt.body.rt_v128_eq(),
    Rt.body.rt_hash64()
  ]

# Type indices for the 8 fixed runtime functions:
#   0:alloc=(i32)->i32 [0], 1:run=(i32,i32)->i32 [1],
#   2:rt_alloc=(i64)->i64 [3], 3:rt_inc=(i64)->i64 [3], 4:rt_dec=(i64)->i64 [3],
#   5:rt_reuse_fb=(i64,i64)->i64 [4], 6:rt_v128_eq=(i64^3)->i64 [5], 7:rt_hash64=(i64^2)->i64 [4]
def Rt.type_indices() -> List<&2, U32>:
  [0, 1, 3, 3, 3, 4, 5, 4]

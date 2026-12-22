import Base
import ../../Shared/shared.bend as Sd
import ../Value/impl.bend as Vl
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em
import ./impl.bend as Lw

# Backend.Lower.byteslice
# =======================
#
# O(1) lazy packed byte-slice representation for `List<Word(8n)>` using the
# reserved `NodeKind.bytes` (code 3) heap node layout:
#   [p + 0]  : header (rc=1, kind=NodeKind.bytes=3, flags=DATA|VALUE=3, arity=2)
#   [p + 8]  : ptr (i64 linear-memory byte address)
#   [p + 16] : len (i64 byte count)
#
# Eliminates upfront 67-node-per-byte bit-tuple unpacking on multi-MB books:
#   - `ByteSlice.emit_wrap`: O(1) 24-byte wrap of host `(ptr, len)`
#   - `ByteSlice.emit_force_head`: lazy 1-byte `Nil` / `Con{word8, tail_slice}`
#     materialization when `Prj` inspects a slice
#   - `ByteSlice.emit_encode_fast`: O(1) zero-copy output when the returned
#     value is a `NodeKind.bytes` slice, falling back to `Lower.emit_encode_bytes`
#     for materialized `Tup` byte lists.

def ByteSlice.header() -> Word(64n):
  Vl.Node.header(1, Vl.NodeKind.bytes{}, U32.or(Vl.NodeFlag.data(), Vl.NodeFlag.value()), 2)

# True iff register v_r holds a non-null 8-byte-aligned heap pointer to NodeKind.bytes
def ByteSlice.is_slice_expr(+v_r: Nat) -> Ir.Bir.Expr:
  Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}},
      Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Word.zero(64n)}}
    },
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{v_r}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(24)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.bytes{}))}
    }
  }

# O(1) wrap of linear-memory slice (ptr_r, len_r) into a 24-byte NodeKind.bytes node
def ByteSlice.emit_wrap(+ptr_r: Nat, +len_r: Nat, +dst_r: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(2)}], dst_r},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst_r}},
      Ir.Bir.Stmt.halt{1},
      Ir.Bir.do([
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 0, Ir.Bir.Expr.const64{ByteSlice.header()}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 8, Ir.Bir.Expr.get{ptr_r}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 16, Ir.Bir.Expr.get{len_r}}
      ])
    }
  ])

# Lazy 1-byte materialization of a NodeKind.bytes slice in val_r into a canonical
# `Nil{}` or `Con{Word(8n), tail_slice}` Tup{Q1} value in dst_r. Uses 8 scratch regs
# starting at tmp_base.
def ByteSlice.emit_force_head(+val_r: Nat, +dst_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +ptr_r = tmp_base
  +len_r = {1n+tmp_base : Nat}
  +byte_r = {2n+tmp_base : Nat}
  +bit_k_r = {3n+tmp_base : Nat}
  +word_r = {4n+tmp_base : Nat}
  +bit_r = {5n+tmp_base : Nat}
  +t1_r = {6n+tmp_base : Nat}
  +t2_r = {7n+tmp_base : Nat}
  +read_head_byte = Ir.Bir.do([
    Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(2)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(2)}}},
    Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.load32{Ir.Bir.Expr.get{t1_r}, 0},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lw.Lower.w64(3)}}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(255)}}}
  ])
  +build_word8 = Ir.Bir.do([
    Lw.Lower.emit_alloc_tup(Lw.Lower.imm_lab(Lw.Lower.lab.wnil()), Lw.Lower.imm_lab(Lw.Lower.lab.unit()), word_r),
    Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{bit_k_r},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{bit_k_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.and{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{byte_r}, Ir.Bir.Expr.get{bit_k_r}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
          Lw.Lower.emit_alloc_tup(Lw.Lower.imm_lab(Lw.Lower.lab.true()), Lw.Lower.imm_lab(Lw.Lower.lab.unit()), bit_r),
          Lw.Lower.emit_alloc_tup(Lw.Lower.imm_lab(Lw.Lower.lab.false()), Lw.Lower.imm_lab(Lw.Lower.lab.unit()), bit_r)
        },
        Lw.Lower.emit_alloc_tup(Ir.Bir.Expr.get{word_r}, Lw.Lower.imm_lab(Lw.Lower.lab.unit()), t1_r),
        Lw.Lower.emit_alloc_tup(Ir.Bir.Expr.get{bit_r}, Ir.Bir.Expr.get{t1_r}, t2_r),
        Lw.Lower.emit_alloc_tup(Lw.Lower.imm_lab(Lw.Lower.lab.wcon()), Ir.Bir.Expr.get{t2_r}, word_r)
      ])
    }
  ])
  +build_con = Ir.Bir.do([
    Ir.Bir.Stmt.set{ptr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
    Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{len_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
    ByteSlice.emit_wrap(ptr_r, len_r, bit_r),
    Lw.Lower.emit_alloc_tup(Ir.Bir.Expr.get{bit_r}, Lw.Lower.imm_lab(Lw.Lower.lab.unit()), t1_r),
    Lw.Lower.emit_alloc_tup(Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.get{t1_r}, t2_r),
    Lw.Lower.emit_alloc_tup(Lw.Lower.imm_lab(Lw.Lower.lab.con()), Ir.Bir.Expr.get{t2_r}, dst_r)
  ])
  Ir.Bir.do([
    Ir.Bir.Stmt.set{ptr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{val_r}, 8}},
    Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{val_r}, 16}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{len_r}},
      Lw.Lower.emit_alloc_tup(Lw.Lower.imm_lab(Lw.Lower.lab.nil()), Lw.Lower.imm_lab(Lw.Lower.lab.unit()), dst_r),
      Ir.Bir.do([read_head_byte, build_word8, build_con])
    }
  ])

# Fast-path host byte-list encoder:
#   - If val_r is a NodeKind.bytes slice -> O(1) zero-copy write of (ptr, len) to mem[0..8]!
#   - Otherwise -> falls back to full validating Lower.emit_encode_bytes.
def ByteSlice.emit_encode_fast(+val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.if{
    ByteSlice.is_slice_expr(val_r),
    Ir.Bir.do([
      Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{val_r}, 8}},
      Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{val_r}, 16}},
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}
    ]),
    Lw.Lower.emit_encode_bytes(val_r, out_ptr_r, out_len_r, tmp_base)
  }

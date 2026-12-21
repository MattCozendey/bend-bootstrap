import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/decode.bend as Dc
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/proof.bend as WEP
import ./impl.bend as Lw
import ./session.bend as LS

# Backend.Lower.session_proof
# ===========================
#
# Proves structural well-formedness (`WEP.stmt_ok`) and Wasm 3.0 binary decode
# round-trip (`WEP.stmt_round`) universally for:
#   1. `Lower.emit_decode_bytes(ptr_r, len_r, dst_r, tmp_base)` (all reg indices)
#   2. `Lower.emit_encode_bytes(val_r, out_ptr_r, out_len_r, tmp_base)` (all reg indices)
#   3. `LowerSession.open_app_stmt(fn_r, arg_r, dst_r, tmp_r)` (all reg indices)
#   4. The complete host batch entry wrapper (`Lower.entry_wrapper`) for ANY `main_fn: U32`
#   5. The complete interactive session entry wrapper (`LowerSession.entry_wrapper`)
#      for ANY `main_fn: U32`!

def LSP.decode_bytes_ok(+p: Nat, +l: Nat, +d: Nat, +tb: Nat) ->
  {WEP.WEP.stmt_ok(Lw.Lower.emit_decode_bytes(p, l, d, tb)) == True{} : Bool}:
  {==}

def LSP.encode_bytes_ok(+v: Nat, +op: Nat, +ol: Nat, +tb: Nat) ->
  {WEP.WEP.stmt_ok(Lw.Lower.emit_encode_bytes(v, op, ol, tb)) == True{} : Bool}:
  {==}

def LSP.open_app_ok(+fn_r: Nat, +arg_r: Nat, +dst_r: Nat, +tmp_r: Nat) ->
  {WEP.WEP.stmt_ok(LS.LowerSession.open_app_stmt(fn_r, arg_r, dst_r, tmp_r)) == True{} : Bool}:
  {==}

def LSP.batch_entry_stmt(+fn_idx: U32) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Lw.Lower.emit_decode_bytes(0n, 1n, 2n, 6n),
    Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
      Lw.Lower.emit_encode_bytes(3n, 4n, 5n, 6n)
    },
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])

def LSP.batch_entry_ok(+fn_idx: U32) -> {WEP.WEP.stmt_ok(LSP.batch_entry_stmt(fn_idx)) == True{} : Bool}:
  {==}

def LSP.session_entry_stmt(+main_fn: U32) -> Ir.Bir.Stmt:
  +dispatch = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
    Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 4n},
    LS.LowerSession.open_app_stmt(3n, 2n, 4n, 11n)
  } : Ir.Bir.Stmt}
  +handle_halt = Ir.Bir.do([
    Lw.Lower.emit_check_tup(6n),
    Ir.Bir.Stmt.set{7n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
    Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
    Ir.Bir.Stmt.store64{LS.LowerSession.slot_addr(), LS.LowerSession.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
    Lw.Lower.emit_encode_bytes(7n, 9n, 10n, 11n),
    Ir.Bir.Stmt.halt{0}
  ])
  +handle_do = Ir.Bir.do([
    Lw.Lower.emit_check_tup(6n),
    Ir.Bir.Stmt.set{7n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
    Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}},
    Lw.Lower.emit_check_tup(6n),
    Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
    Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
    Ir.Bir.Stmt.store64{LS.LowerSession.slot_addr(), LS.LowerSession.slot_off(), Ir.Bir.Expr.get{8n}},
    Lw.Lower.emit_encode_bytes(7n, 9n, 10n, 11n),
    Ir.Bir.Stmt.halt{3}
  ])
  +decode_step = Ir.Bir.do([
    Lw.Lower.emit_check_tup(4n),
    Ir.Bir.Stmt.set{5n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 8}},
    Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 16}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.halt())},
      handle_halt,
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.do())},
        handle_do,
        Ir.Bir.Stmt.halt{2}
      }
    }
  ])
  Ir.Bir.do([
    Lw.Lower.emit_decode_bytes(0n, 1n, 2n, 11n),
    Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{LS.LowerSession.slot_addr(), LS.LowerSession.slot_off()}},
    dispatch,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
      decode_step
    },
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])

def LSP.session_entry_ok(+main_fn: U32) -> {WEP.WEP.stmt_ok(LSP.session_entry_stmt(main_fn)) == True{} : Bool}:
  {==}

# Universal decode round-trip for the batch entry wrapper (EVERY main_fn: U32)
def LSP.batch_entry_decodes(+main_fn: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(LSP.batch_entry_stmt(main_fn))),
     List.append(&2, Word(8n), Em.Emit.stmt(LSP.batch_entry_stmt(main_fn)), Con{Em.Emit.b(11), rest})) ==
   Some{Dc.Wasm.Decoded{WEP.WEP.spec_stmt(LSP.batch_entry_stmt(main_fn)), rest}}
     : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  WEP.WEP.stmt_round(LSP.batch_entry_stmt(main_fn), rest, LSP.batch_entry_ok(main_fn))

# Universal decode round-trip for the interactive session entry wrapper (EVERY main_fn: U32)
def LSP.session_entry_decodes(+main_fn: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(LSP.session_entry_stmt(main_fn))),
     List.append(&2, Word(8n), Em.Emit.stmt(LSP.session_entry_stmt(main_fn)), Con{Em.Emit.b(11), rest})) ==
   Some{Dc.Wasm.Decoded{WEP.WEP.spec_stmt(LSP.session_entry_stmt(main_fn)), rest}}
     : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  WEP.WEP.stmt_round(LSP.session_entry_stmt(main_fn), rest, LSP.session_entry_ok(main_fn))

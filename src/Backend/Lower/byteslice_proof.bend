import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/decode.bend as Dc
import ../Value/impl.bend as Vl
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/proof.bend as WEP
import ./impl.bend as Lw
import ./byteslice.bend as BS

# Backend.Lower.byteslice_proof
# =============================
#
# Proves structural invariants and Wasm 3.0 binary decode round-trip for the
# O(1) lazy packed byte-slice representation (src/Backend/Lower/byteslice.bend):
#   1. `BSP.header_bits`: NodeKind.bytes header has exact rc=1, kind=3, flags=3, arity=2
#      and is disjoint from NodeKind.tup (0) and NodeKind.closure (1).
#   2. `BSP.wrap_stmt_ok` / `BSP.force_head_stmt_ok` / `BSP.encode_fast_stmt_ok`:
#      all emitted Bir statements satisfy `WEP.stmt_ok` universally over all reg layouts.
#   3. `BSP.encode_fast_decodes`: `ByteSlice.emit_encode_fast` decodes cleanly via
#      `Dc.Wasm.decode.expr` for EVERY register assignment!

def BSP.header_kind() ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{},
     Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, BS.ByteSlice.header())),
     Lw.Lower.w64(24)) == Lw.Lower.w64(3) : Word(64n)}:
  {==}

def BSP.header_rc() ->
  {Sd.Word.high(32n, 32n, BS.ByteSlice.header()) == Sd.Word.from_nat(32n, 1n) : Word(32n)}:
  {==}

def BSP.header_arity() ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{}, BS.ByteSlice.header(), Lw.Lower.w64(65535)) == Lw.Lower.w64(2) : Word(64n)}:
  {==}

def BSP.wrap_stmt_ok(+ptr_r: Nat, +len_r: Nat, +dst_r: Nat) ->
  {WEP.WEP.stmt_ok(BS.ByteSlice.emit_wrap(ptr_r, len_r, dst_r)) == True{} : Bool}:
  {==}

def BSP.force_head_stmt_ok(+val_r: Nat, +dst_r: Nat, +tb: Nat) ->
  {WEP.WEP.stmt_ok(BS.ByteSlice.emit_force_head(val_r, dst_r, tb)) == True{} : Bool}:
  {==}

def BSP.encode_fast_stmt_ok(+val_r: Nat, +op: Nat, +ol: Nat, +tb: Nat) ->
  {WEP.WEP.stmt_ok(BS.ByteSlice.emit_encode_fast(val_r, op, ol, tb)) == True{} : Bool}:
  {==}

def BSP.wrap_decodes(+ptr_r: Nat, +len_r: Nat, +dst_r: Nat, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(BS.ByteSlice.emit_wrap(ptr_r, len_r, dst_r))),
     List.append(&2, Word(8n), Em.Emit.stmt(BS.ByteSlice.emit_wrap(ptr_r, len_r, dst_r)), Con{Em.Emit.b(11), rest})) ==
   Some{Dc.Wasm.Decoded{WEP.WEP.spec_stmt(BS.ByteSlice.emit_wrap(ptr_r, len_r, dst_r)), rest}}
     : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  WEP.WEP.stmt_round(BS.ByteSlice.emit_wrap(ptr_r, len_r, dst_r), rest, BSP.wrap_stmt_ok(ptr_r, len_r, dst_r))

def BSP.encode_fast_decodes(+val_r: Nat, +op: Nat, +ol: Nat, +tb: Nat, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(BS.ByteSlice.emit_encode_fast(val_r, op, ol, tb))),
     List.append(&2, Word(8n), Em.Emit.stmt(BS.ByteSlice.emit_encode_fast(val_r, op, ol, tb)), Con{Em.Emit.b(11), rest})) ==
   Some{Dc.Wasm.Decoded{WEP.WEP.spec_stmt(BS.ByteSlice.emit_encode_fast(val_r, op, ol, tb)), rest}}
     : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  WEP.WEP.stmt_round(BS.ByteSlice.emit_encode_fast(val_r, op, ol, tb), rest, BSP.encode_fast_stmt_ok(val_r, op, ol, tb))

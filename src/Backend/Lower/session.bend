import Base
import ../../Shared/shared.bend as Sd
import ../impl.bend as BkEnd
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em
import ./impl.bend as Lw

# Backend.Lower.session
# =====================
#
# Native 64-bit interactive session entry wrapper for Bend2 session programs
# (README 1.3 session form: main(i) -> Halt{out} | Do{req, k}).
#
# Stores the live continuation value `k` in reserved page-0 slot mem[8..16]
# (zero-initialized on module instantiation; page-0 free lists start at 64):
#   - Turn 0 (mem[8..16] == 0): decodes host bytes -> calls `main(arg)`
#   - Turn n+1 (mem[8..16] != 0): decodes host bytes -> calls closure `k(arg)`
#     via `Lower.emit_open_app` (typed `call_ref`)
#   - On `Halt{out}`: clears mem[8..16], encodes `out` to mem[0..8], halts 0
#   - On `Do{req, k'}`: stores `k'` in mem[8..16], encodes `req` to mem[0..8],
#     halts 3 (keeping linear heap live for the next host `alloc + run` turn!)
#   - On any malformed value: halts 2 (`no_result`)

def LowerSession.slot_addr() -> Ir.Bir.Expr:
  Ir.Bir.Expr.const64{Word.zero(64n)}

def LowerSession.slot_off() -> U32:
  8

def LowerSession.open_app_stmt.of(lo: Lw.LowerOut, dst_r: Nat) -> Ir.Bir.Stmt:
  match lo:
    case Lw.LowerOut{_, st, res_r, _, _}:
      Ir.Bir.do([st, Ir.Bir.Stmt.set{dst_r, Ir.Bir.Expr.get{res_r}}])

def LowerSession.open_app_stmt(fn_r: Nat, arg_r: Nat, dst_r: Nat, tmp_r: Nat) -> Ir.Bir.Stmt:
  LowerSession.open_app_stmt.of(Lw.Lower.emit_open_app(fn_r, arg_r, tmp_r), dst_r)

def LowerSession.wrapper.body(ok: Bool, +main_fn: U32) -> BkEnd.CompiledUnit:
  match ok:
    case False{}:
      Em.Emit.unit(0, Word.zero(64n), [main_fn], Ir.Bir.Func{2n, 0n, Ir.Bir.Stmt.halt{2}, 0})
    case True{}:
      # params: 0=ptr, 1=len
      # locals: 2=arg, 3=k_cur, 4=res, 5=tag, 6=fs, 7=payload, 8=k_next,
      #         9=out_ptr, 10=out_len, 11..19=scratch (9 regs for encode/decode)
      +dispatch = {Ir.Bir.Stmt.if{
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
        Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 4n},
        LowerSession.open_app_stmt(3n, 2n, 4n, 11n)
      } : Ir.Bir.Stmt}
      +handle_halt = Ir.Bir.do([
        Lw.Lower.emit_check_tup(6n),
        Ir.Bir.Stmt.set{7n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
        Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
        Ir.Bir.Stmt.store64{LowerSession.slot_addr(), LowerSession.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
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
        Ir.Bir.Stmt.store64{LowerSession.slot_addr(), LowerSession.slot_off(), Ir.Bir.Expr.get{8n}},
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
      +body = Ir.Bir.do([
        Lw.Lower.emit_decode_bytes(0n, 1n, 2n, 11n),
        Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{LowerSession.slot_addr(), LowerSession.slot_off()}},
        dispatch,
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          decode_step
        },
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
      Em.Emit.unit(0, Word.zero(64n), [main_fn], Ir.Bir.Func{2n, 18n, body, 0})

def LowerSession.entry_wrapper(main_sig: Lw.DefSig) -> BkEnd.CompiledUnit:
  match main_sig:
    case Lw.DefSig{_, fn_idx, ar, qm}:
      LowerSession.wrapper.body(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx)

import Base
import ../../Shared/shared.bend as Sd
import ../../Program/impl.bend as Pg
import ../impl.bend as BkEnd
import ../Value/impl.bend as Vl
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/table.bend as ET
import ../Runtime/impl.bend as Rt
import ./impl.bend as Lw
import ./rc.bend as Rc

# Backend.Lower.session_rc
# ========================
#
# Option 1C unified batch-and-session Perceus-RC entry wrapper over the
# fast immortal Word(8) DAG codec (`Rc.emit_decode_bytes_fast` /
# `Rc.emit_encode_bytes_fast`) and typed Wasm 3.0 `call_ref` continuations
# (`Lower.emit_open_app`).
#
# Stores the live continuation pointer `session_k` in unused page-0 slot
# `mem[520..528]` (zero-initialized on module instantiation; untouched by
# `rt_alloc`, `rt_dec`, free lists `[64..128]`, and the immortal Word DAG
# `[256..352]`, `[512..520]`, `[4096..65536)`):
#
#   - Turn 0 (`load64(520, 0) == 0`):
#       decodes `(ptr, len)` -> calls `main(arg)` -> inspects `res`:
#         * `res == 0`         : `ret 0` (propagates `halt{1}` OOM / `halt{2}` trap)
#         * `Do{req, k}` Tup   : validates `k` is a `NodeKind.closure`, stores
#                                `store64(520, 0, k)`, encodes `req` to `mem[0..8]`,
#                                frees `req` via `rt_dec`, halts with status 3
#                                (keeps linear heap + `k` live for next turn)
#         * plain byte-list    : clears `store64(520, 0, 0)`, encodes `res` to
#                                `mem[0..8]`, frees `res` via `rt_dec`, `ret 0`
#                                (status 0 -> `Outcome.result{out}` in batch
#                                `Wasm.run` AND `SessionOutcome.halt{[], out}`!)
#   - Turn t >= 1 (`k = load64(520, 0) != 0`):
#       decodes turn input `next_arg`, clears `store64(520, 0, 0)`, invokes
#       `k(next_arg)` via `Lower.emit_open_app` (`call_ref` type 4), and
#       dispatches on `res` identically (`Do{req', k'} -> status 3` or plain
#       byte-list `-> status 0`).

# Live continuation slot address & offset: page-0 `mem[520..528]`
def SRc.slot_addr() -> Ir.Bir.Expr:
  Ir.Bir.Expr.const64{Lw.Lower.w64(520)}

def SRc.slot_off() -> U32:
  0

# Validate that register `r` holds a non-null 8-byte-aligned `NodeKind.closure`
# heap node; otherwise halt with status 2 (`no_result`).
def SRc.emit_check_closure(+r: Nat) -> Ir.Bir.Stmt:
  +is_ptr = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Word.zero(64n)}}
  } : Ir.Bir.Expr}
  +is_clos = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(24)}},
    Ir.Bir.Expr.const64{Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}
  } : Ir.Bir.Expr}
  Ir.Bir.Stmt.if{
    is_ptr,
    Ir.Bir.Stmt.if{is_clos, Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}},
    Ir.Bir.Stmt.halt{2}
  }

def SRc.open_app_stmt.of(lo: Lw.LowerOut, dst_r: Nat) -> Ir.Bir.Stmt:
  match lo:
    case Lw.LowerOut{_, st, res_r, _, _}:
      Ir.Bir.do([st, Ir.Bir.Stmt.set{dst_r, Ir.Bir.Expr.get{res_r}}])

def SRc.open_app_stmt(fn_r: Nat, arg_r: Nat, dst_r: Nat, tmp_r: Nat) -> Ir.Bir.Stmt:
  SRc.open_app_stmt.of(Lw.Lower.emit_open_app(fn_r, arg_r, tmp_r), dst_r)

# Turn dispatch:
#   - reg 3 == 0 (Turn 0): call `main_fn(reg 2)` -> reg 4
#   - reg 3 != 0 (Turn t >= 1): clear `mem[520]`, call closure `reg 3(reg 2)` -> reg 4
def SRc.dispatch_stmt(+main_fn: U32) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
    Ir.Bir.Stmt.call{main_fn, [Ir.Bir.Expr.get{2n}], 4n},
    Ir.Bir.do([
      Ir.Bir.Stmt.store64{SRc.slot_addr(), SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
      SRc.open_app_stmt(3n, 2n, 4n, 11n)
    ])
  }

# Interactive `Do{req, k}` handler:
# extracts `req` (reg 7) and `k` (reg 8), validates `k` is a closure, saves `k`
# at `mem[520]`, encodes `req` to `mem[0..8]`, frees `req`, and halts 3.
def SRc.handle_do_stmt() -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 16}},
    Lw.Lower.emit_check_tup(6n),
    Ir.Bir.Stmt.set{7n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
    Ir.Bir.Stmt.set{6n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}},
    Lw.Lower.emit_check_tup(6n),
    Ir.Bir.Stmt.set{8n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 8}},
    Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{6n}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
    SRc.emit_check_closure(8n),
    Ir.Bir.Stmt.store64{SRc.slot_addr(), SRc.slot_off(), Ir.Bir.Expr.get{8n}},
    Rc.Rc.emit_encode_bytes_fast(7n, 9n, 10n, 11n),
    Rc.Rc.emit_dec(7n, 11n),
    Ir.Bir.Stmt.halt{3}
  ])

# Batch / final turn handler (plain byte-list `Nil`/`Con`):
# clears `mem[520]`, encodes `res` (reg 4) to `mem[0..8]`, frees `res`, returns 0.
def SRc.handle_bytes_stmt() -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.store64{SRc.slot_addr(), SRc.slot_off(), Ir.Bir.Expr.const64{Word.zero(64n)}},
    Rc.Rc.emit_encode_bytes_fast(4n, 9n, 10n, 11n),
    Rc.Rc.emit_dec(4n, 11n),
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])

# Inspect non-zero `res` (reg 4): `Do{req, k}` -> status 3, else plain byte-list -> status 0.
def SRc.inspect_res_stmt() -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Lw.Lower.emit_check_tup(4n),
    Ir.Bir.Stmt.set{5n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{4n}, 8}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{5n}, Lw.Lower.imm_lab(Lw.Lower.lab.do())},
      SRc.handle_do_stmt(),
      SRc.handle_bytes_stmt()
    }
  ])

# Unified Option 1C Bir entry body:
# params: 0=ptr, 1=len
# locals: 2=arg, 3=k_cur, 4=res, 5=tag, 6=fs, 7=req, 8=k_next,
#         9=out_ptr, 10=out_len, 11..19=scratch (9 regs)
def SRc.unified_entry_body(+main_fn: U32) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 11n),
    Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.load64{SRc.slot_addr(), SRc.slot_off()}},
    SRc.dispatch_stmt(main_fn),
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{4n}},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
      SRc.inspect_res_stmt()
    },
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])

def SRc.unified_entry_func(+main_fn: U32) -> Ir.Bir.Func:
  Ir.Bir.Func{2n, 18n, SRc.unified_entry_body(main_fn), 0}

def SRc.unified_entry_wrapper.body(ok: Bool, +main_fn: U32) -> BkEnd.CompiledUnit:
  match ok:
    case False{}:
      Em.Emit.unit(0, Word.zero(64n), [main_fn], Ir.Bir.Func{2n, 0n, Ir.Bir.Stmt.halt{2}, 0})
    case True{}:
      Em.Emit.unit(0, Word.zero(64n), [main_fn], SRc.unified_entry_func(main_fn))

def SRc.unified_entry_wrapper(main_sig: Lw.DefSig) -> BkEnd.CompiledUnit:
  match main_sig:
    case Lw.DefSig{_, fn_idx, ar, qm}:
      SRc.unified_entry_wrapper.body(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx)

# Ensure table 0 `(ref null 4)` is always present so `call_ref 4` validates even
# for first-order batch books with zero user closures (`fn 7 = rt_hash64` has type 4).
def SRc.ensure_table(table_fns: List<&2, U32>) -> List<&2, U32>:
  match table_fns:
    case Nil{}:
      [Em.Emit.fn.rt_hash64()]
    case Con{h, t}:
      Con{h, t}

# Link a complete unified Option 1C batch-and-session Wasm 3.0 module via
# `EmitTable.link_with_table`.
def SRc.link_unified(
  lo: Lw.LowerBookOut,
  msig: Maybe<&2, Lw.DefSig>,
  table_fns: List<&2, U32>
) -> Maybe<&2, List<&2, Word(8n)>>:
  match lo msig:
    case Lw.LowerBookOut{+us, ts, nms, ma, True{}} Some{+sig}:
      +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
      +us2 = List.append(&2, BkEnd.CompiledUnit, us, [SRc.unified_entry_wrapper(sig)])
      +ts2 = List.append(&2, U32, ts, [4])
      +nms2 = List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])
      Some{ET.EmitTable.link_with_table(
        Nat.max(3n, ma),
        2,
        List.append(&2, U32, Rt.Rt.type_indices(), ts2),
        SRc.ensure_table(table_fns),
        Rt.Rt.bodies(entry_fn),
        us2,
        List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), nms2)
      )}
    case _ _:
      None{}

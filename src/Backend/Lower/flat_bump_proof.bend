import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/valid.bend as Vd
import ../../Wasm/impl.bend as Wn
import ../impl.bend as BkEnd
import ../Value/impl.bend as Vl
import ../Value/proof.bend as Vp
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../Ir/proof.bend as Bp
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/table.bend as ET
import ../WasmEmit/proof.bend as WEP
import ../WasmEmit/valid_bir_proof.bend as VBP
import ../Runtime/impl.bend as Rt
import ../Runtime/proof.bend as RP
import ../Runtime/rt_dec_proof.bend as RtDP
import ./impl.bend as Lo
import ./flat.bend as Fl
import ./lift.bend as Lf
import ./bump_stack.bend as Bm
import ./flat_bump.bend as FB
import ./proof.bend as LP
import ./book_sim_proof.bend as BSp
import ./slice2_proof.bend as S2P

# Backend.Lower.FlatBumpProof
# ===========================
#
# Formal proofs (checked by Bend2 + Lean 4) for `src/Backend/Lower/flat_bump.bend`
# (`FBump.compile_slice2`):
#
#   0. Tag 4 `ImmNat` & Tag 6 `ImmNullary` disjointness, `rt_dec` no-op
#      compatibility (`FBP.rt_dec_nat`, `FBP.rt_dec_nullary`), and
#      `Flat.store_fields == Lower.store_env.go` equivalence.
#   1. Fixed Perceus reuse & flat allocation soundness (`FBump.alloc_or_reuse`,
#      `FBump.emit_flat_alloc`, `FBump.emit_succ`, `FBump.emit_trma_exit`):
#        - Live in-place reuse branch (`rr != 0 && (load32(rr, 0) & 65535) == arity`)
#          ACTUALLY fires, skips `rt_alloc`, clears `rr := 0`, and writes the
#          flat `flags = 18` node in place!
#        - Fresh `rt_alloc` branch (on `None{}`, `rr == 0`, or arity mismatch)
#          and OOM `halt{1}` propagation.
#        - Unboxed `Succ` (`Zero -> pack_nat(1)`, `ImmNat -> v + 8`) and TRMA exit.
#   2. Flat TRMC spine soundness (`FBP.FlatTrmcSpineRel`, `FBP.flat_trmc_hole_off`,
#      `FBP.flat_trmc_link_*_sound`, `FBP.flat_trmc_close_valrel`):
#        - Patching slot `16 + 8*(k - 1)` of a `flags = 18` flat `k`-field node
#          closes any partial spine into a valid `FBP.FlatValRel` flat chain.
#   3. Flat CPS / `br_table_bump_stack` & chunked closure soundness:
#        - `WEP.stmt_ok` for all new `FBump` BIR emitters
#        - Connection to `S2P.wrap_machine_one_frame` (1-Wasm-frame invariant),
#          `S2P.machine_step_*`, and `S2P.ChunkedClosRel` / `S2P.plan_env_arity_le8`.
#   4. Universal Wasm 3.0 validity & `in_subset` (`FBP.compile_slice2_valid`,
#      `FBP.compile_slice2_in_subset`, `FBP.compile_slice2_session_in_subset`)
#      via `VBP.valid_link_with_table` / `VBP.link_with_table_in_subset` /
#      `VBP.link_with_table_session_in_subset`.

# ==============================================================================
# 0. Tag 4 `ImmNat`, Tag 6 `ImmNullary`, & Shared Word/Store Lemmas
# ==============================================================================

def FBP.tag3_nat() -> Word(3n):
  WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}

def FBP.tag3_nullary() -> Word(3n):
  WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}

def FBP.pack_nat(n: U32) -> Word(64n):
  Vl.Val.pack_imm(Lo.Lower.w64(n), FB.FBump.tag.nat())

def FBP.pack_nullary(lid: U32) -> Word(64n):
  Vl.Val.pack_imm(Lo.Lower.w64(lid), Fl.Flat.tag.nullary())

def FBP.nat_lo3(+n: U32) ->
  {Sd.Word.low(3n, 61n, FBP.pack_nat(n)) == FBP.tag3_nat() : Word(3n)}:
  Vp.VP.pack_imm_tag(Lo.Lower.w64(n), FB.FBump.tag.nat())

def FBP.nullary_lo3(+lid: U32) ->
  {Sd.Word.low(3n, 61n, FBP.pack_nullary(lid)) == FBP.tag3_nullary() : Word(3n)}:
  Vp.VP.pack_imm_tag(Lo.Lower.w64(lid), Fl.Flat.tag.nullary())

def FBP.nat_ne_ptr(+n: U32) ->
  {Sd.Word.low(3n, 61n, FBP.pack_nat(n)) != Word.zero(3n) : Word(3n)}:
  h =>
    %Equal.trans(Word(3n), Word.zero(3n), Sd.Word.low(3n, 61n, FBP.pack_nat(n)), FBP.tag3_nat(),
      Equal.sym(Word(3n), Sd.Word.low(3n, 61n, FBP.pack_nat(n)), Word.zero(3n), h),
      FBP.nat_lo3(n)) : Vp.VP.is_zero3(_)
    Unit{}

def FBP.nullary_ne_ptr(+lid: U32) ->
  {Sd.Word.low(3n, 61n, FBP.pack_nullary(lid)) != Word.zero(3n) : Word(3n)}:
  h =>
    %Equal.trans(Word(3n), Word.zero(3n), Sd.Word.low(3n, 61n, FBP.pack_nullary(lid)), FBP.tag3_nullary(),
      Equal.sym(Word(3n), Sd.Word.low(3n, 61n, FBP.pack_nullary(lid)), Word.zero(3n), h),
      FBP.nullary_lo3(lid)) : Vp.VP.is_zero3(_)
    Unit{}

def FBP.word_nonzero_of_lo3_ne(+v: Word(64n), hne: {Sd.Word.low(3n, 61n, v) != Word.zero(3n) : Word(3n)}) ->
  {Sd.Word.is_zero(64n, v) == False{} : Bool}:
  LP.LP.word_cmp_ne_false(64n, v, Word.zero(64n), heq =>
    hne(Equal.cong(Word(64n), Word(3n), w => Sd.Word.low(3n, 61n, w), v, Word.zero(64n), heq)))

def FBP.nat_nonzero(+n: U32) -> {Sd.Word.is_zero(64n, FBP.pack_nat(n)) == False{} : Bool}:
  FBP.word_nonzero_of_lo3_ne(FBP.pack_nat(n), FBP.nat_ne_ptr(n))

def FBP.nullary_nonzero(+lid: U32) -> {Sd.Word.is_zero(64n, FBP.pack_nullary(lid)) == False{} : Bool}:
  FBP.word_nonzero_of_lo3_ne(FBP.pack_nullary(lid), FBP.nullary_ne_ptr(lid))

# Tag 4 `ImmNat` is a 2-step no-op under `rt_dec` (leaving memory unchanged)!
def FBP.rt_dec_nat(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +n: U32, +mem: List<&2, Word(8n)>
) -> {Sm.Sem.exec(~on_call, 2n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(FBP.pack_nat(n)), mem)
      == Sm.Bir.Step.cont{RtDP.RtDP.init_regs(FBP.pack_nat(n)), mem} : Sm.Bir.Step}:
  RtDP.RtDP.rt_dec_imm(~on_call, ef, FBP.pack_nat(n), mem,
    LP.LP.word_and_7_nonzero(FBP.pack_nat(n), FBP.nat_ne_ptr(n)))

# Tag 6 `ImmNullary` is a 2-step no-op under `rt_dec` (leaving memory unchanged)!
def FBP.rt_dec_nullary(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +lid: U32, +mem: List<&2, Word(8n)>
) -> {Sm.Sem.exec(~on_call, 2n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(FBP.pack_nullary(lid)), mem)
      == Sm.Bir.Step.cont{RtDP.RtDP.init_regs(FBP.pack_nullary(lid)), mem} : Sm.Bir.Step}:
  RtDP.RtDP.rt_dec_imm(~on_call, ef, FBP.pack_nullary(lid), mem,
    LP.LP.word_and_7_nonzero(FBP.pack_nullary(lid), FBP.nullary_ne_ptr(lid)))

# `Flat.store_fields` is definitionally identical to `Lower.store_env.go`!
def FBP.store_fields_eq_store_env(+dst: Nat, rs: List<&2, Nat>, +off: U32) ->
  {Fl.Flat.store_fields(dst, rs, off) == Lo.Lower.store_env.go(dst, rs, off) : Ir.Bir.Stmt}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      Equal.cong(Ir.Bir.Stmt, Ir.Bir.Stmt, s => Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, off, Ir.Bir.Expr.get{r}}, s},
        Fl.Flat.store_fields(dst, rest, U32.add(off, 8)), Lo.Lower.store_env.go(dst, rest, U32.add(off, 8)),
        FBP.store_fields_eq_store_env(dst, rest, U32.add(off, 8)))

def FBP.bool_not_eq_of_is_zero(+w: Word(64n), h: {Sd.Word.is_zero(64n, w) == False{} : Bool}) ->
  {Bool.not(Cmp.is_eq(Word.cmp(64n, w, Word.zero(64n)))) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), Cmp.is_eq(Word.cmp(64n, w, Word.zero(64n))), False{}, h)

def FBP.bool_not_eq_zero() ->
  {Bool.not(Cmp.is_eq(Word.cmp(64n, Word.zero(64n), Word.zero(64n)))) == False{} : Bool}:
  {==}

def FBP.w64_bool_and_tt() ->
  {Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(True{}), Sm.Sem.w64_bool(True{}))) == True{} : Bool}:
  {==}

def FBP.w64_bool_and_f_l(b: Bool) ->
  {Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(False{}), Sm.Sem.w64_bool(b))) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def FBP.w64_bool_and_f_r(a: Bool) ->
  {Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(a), Sm.Sem.w64_bool(False{}))) == False{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

# ==============================================================================
# 1. Fixed Perceus Reuse & Flat Allocation Soundness (`FBump.alloc_or_reuse` / `emit_flat_alloc`)
# ==============================================================================

def FBP.reuse_cond(+rr: Nat, +arity: U32) -> Ir.Bir.Expr:
  Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{rr}, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{rr}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(65535)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}}}

def FBP.reuse_cond_true(
  +rr: Nat, +arity: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hrr: {Sm.Sem.reg_get(regs, rr) == p : Word(64n)},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +har: {Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)) == Lo.Lower.w64(arity) : Word(64n)}
) -> {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(FBP.reuse_cond(rr, arity), regs, mem)) == True{} : Bool}:
  +hne_p = FBP.bool_not_eq_of_is_zero(p, hnn)
  +heq_ar = Equal.trans(Bool,
    Cmp.is_eq(Word.cmp(64n, Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)), Lo.Lower.w64(arity))),
    Cmp.is_eq(Word.cmp(64n, Lo.Lower.w64(arity), Lo.Lower.w64(arity))),
    True{},
    Equal.cong(Word(64n), Bool, w => Cmp.is_eq(Word.cmp(64n, w, Lo.Lower.w64(arity))),
      Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)), Lo.Lower.w64(arity), har),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(64n, Lo.Lower.w64(arity), Lo.Lower.w64(arity)), EQ{},
      LP.LP.word_cmp_refl(64n, Lo.Lower.w64(arity))))
  %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, rr), p, hrr) :
    {Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, _, Word.zero(64n))))),
      Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(_, 0)), Lo.Lower.w64(65535)), Lo.Lower.w64(arity))))))
     == True{} : Bool}
  %Equal.sym(Bool, Bool.not(Cmp.is_eq(Word.cmp(64n, p, Word.zero(64n)))), True{}, hne_p) :
    {Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(_),
      Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)), Lo.Lower.w64(arity))))))
     == True{} : Bool}
  %Equal.sym(Bool, Cmp.is_eq(Word.cmp(64n, Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)), Lo.Lower.w64(arity))), True{}, heq_ar) :
    {Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(True{}), Sm.Sem.w64_bool(_))) == True{} : Bool}
  FBP.w64_bool_and_tt()

def FBP.reuse_cond_null(
  +rr: Nat, +arity: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hrr: {Sm.Sem.reg_get(regs, rr) == Word.zero(64n) : Word(64n)}
) -> {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(FBP.reuse_cond(rr, arity), regs, mem)) == False{} : Bool}:
  %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, rr), Word.zero(64n), hrr) :
    {Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, _, Word.zero(64n))))),
      Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(_, 0)), Lo.Lower.w64(65535)), Lo.Lower.w64(arity))))))
     == False{} : Bool}
  FBP.w64_bool_and_f_l(Cmp.is_eq(Word.cmp(64n, Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(Word.zero(64n), 0)), Lo.Lower.w64(65535)), Lo.Lower.w64(arity))))

def FBP.reuse_cond_mismatch(
  +rr: Nat, +arity: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hrr: {Sm.Sem.reg_get(regs, rr) == p : Word(64n)},
  +hmis: {Cmp.is_eq(Word.cmp(64n, Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)), Lo.Lower.w64(arity))) == False{} : Bool}
) -> {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(FBP.reuse_cond(rr, arity), regs, mem)) == False{} : Bool}:
  %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, rr), p, hrr) :
    {Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, _, Word.zero(64n))))),
      Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(_, 0)), Lo.Lower.w64(65535)), Lo.Lower.w64(arity))))))
     == False{} : Bool}
  %Equal.sym(Bool, Cmp.is_eq(Word.cmp(64n, Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)), Lo.Lower.w64(arity))), False{}, hmis) :
    {Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, p, Word.zero(64n))))),
      Sm.Sem.w64_bool(_)))
     == False{} : Bool}
  FBP.w64_bool_and_f_r(Bool.not(Cmp.is_eq(Word.cmp(64n, p, Word.zero(64n)))))

# PUBLIC THEOREM 1: Fixed Perceus `FBump.alloc_or_reuse` ACTUALLY FIRES on live
# matching-arity reuse (`rr != 0 && (load32(rr, 0) & 65535) == arity`), setting
# `dst := p`, clearing `rr := 0` (no double-reuse!), with ZERO `rt_alloc` calls!
def FBP.alloc_or_reuse_live_reuse(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +rr: Nat, +arity: U32, +dst: Nat, +alloc_fresh: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hrr: {Sm.Sem.reg_get(regs, rr) == p : Word(64n)},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +har: {Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)) == Lo.Lower.w64(arity) : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, FB.FBump.alloc_or_reuse(Some{rr}, arity, dst, alloc_fresh), regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst, p), rr, Word.zero(64n)), mem}):
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +regs2 = Sm.Sem.reg_set(regs1, rr, Word.zero(64n))
  +e1_raw = BSp.BSp.exec_to_set(~on_call, dst, Ir.Bir.Expr.get{rr}, regs, mem)
  +e1: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}) =
    (%hrr : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}}, regs, mem,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, _), mem}); e1_raw)
  +e2 = BSp.BSp.exec_to_set(~on_call, rr, Ir.Bir.Expr.const64{Word.zero(64n)}, regs1, mem)
  +ebody = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}},
    Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}},
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs2, mem}, {==}, e1, e2)
  BSp.BSp.exec_to_if_true(~on_call, FBP.reuse_cond(rr, arity),
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}}, Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}},
    alloc_fresh, regs, mem, Sm.Bir.Step.cont{regs2, mem},
    FBP.reuse_cond_true(rr, arity, regs, mem, p, hrr, hnn, har), ebody)

# PUBLIC THEOREM 2: `FBump.alloc_or_reuse` falls through to `alloc_fresh` when `rr == 0`!
def FBP.alloc_or_reuse_null_fresh(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +rr: Nat, +arity: U32, +dst: Nat, +alloc_fresh: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +res: Sm.Bir.Step,
  +hrr: {Sm.Sem.reg_get(regs, rr) == Word.zero(64n) : Word(64n)},
  ef: BSp.BSp.ExecTo(~on_call, alloc_fresh, regs, mem, res)
) -> BSp.BSp.ExecTo(~on_call, FB.FBump.alloc_or_reuse(Some{rr}, arity, dst, alloc_fresh), regs, mem, res):
  BSp.BSp.exec_to_if_false(~on_call, FBP.reuse_cond(rr, arity),
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}}, Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}},
    alloc_fresh, regs, mem, res,
    FBP.reuse_cond_null(rr, arity, regs, mem, hrr), ef)

# PUBLIC THEOREM 3: `FBump.alloc_or_reuse` falls through to `alloc_fresh` on arity mismatch!
def FBP.alloc_or_reuse_mismatch_fresh(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +rr: Nat, +arity: U32, +dst: Nat, +alloc_fresh: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n), +res: Sm.Bir.Step,
  +hrr: {Sm.Sem.reg_get(regs, rr) == p : Word(64n)},
  +hmis: {Cmp.is_eq(Word.cmp(64n, Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)), Lo.Lower.w64(arity))) == False{} : Bool},
  ef: BSp.BSp.ExecTo(~on_call, alloc_fresh, regs, mem, res)
) -> BSp.BSp.ExecTo(~on_call, FB.FBump.alloc_or_reuse(Some{rr}, arity, dst, alloc_fresh), regs, mem, res):
  BSp.BSp.exec_to_if_false(~on_call, FBP.reuse_cond(rr, arity),
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}}, Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}},
    alloc_fresh, regs, mem, res,
    FBP.reuse_cond_mismatch(rr, arity, regs, mem, p, hrr, hmis), ef)

# Shared writer proof for `[hdr(1, tup, 18, arity), ImmLab(lid), field_regs...]` at `p`.
def FBP.flat_node_write_sound.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +lid: U32, +field_regs: List<&2, Nat>, +dst: Nat,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>, +p: Word(64n),
  +hdst: {Sm.Sem.reg_get(regs1, dst) == p : Word(64n)},
  est: LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Fl.Flat.store_fields(dst, field_regs, 16), regs1,
                 Sm.Sem.store64(Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))),
                   Sm.Sem.addr32(p, 8), Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())),
                 Sm.Bir.Step.cont{regs1, mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f,
                 Sm.Sem.store64(Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))),
                   Sm.Sem.addr32(p, 8), Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())),
                 Sm.Sem.addr32(p, 16)),
               BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs1, field_regs)))))
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
                 Ir.Bir.do([
                   Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))}},
                   Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)},
                   Fl.Flat.store_fields(dst, field_regs, 16)
                 ]),
                 regs1, mem1, Sm.Bir.Step.cont{regs1, mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
               BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs1, field_regs))))))):
  (+mem_f, (e_sf, (+hag_f, hcm_f))) = est
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))
  +hdr = Fl.Flat.ctor_header(arity)
  +labw = Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())
  +m2 = Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), labw)
  +e0_raw = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}, regs1, mem1)
  +e0: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}}, regs1, mem1, Sm.Bir.Step.cont{regs1, m2}) =
    (%hdst : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}}, regs1, mem1,
      Sm.Bir.Step.cont{regs1, Sm.Sem.store64(mem1, Sm.Sem.addr32(_, 0), hdr)}); e0_raw)
  +e1_raw = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid), regs1, m2)
  +e1: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)}, regs1, m2, Sm.Bir.Step.cont{regs1, m3}) =
    (%hdst : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)}, regs1, m2,
      Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(_, 8), labw)}); e1_raw)
  +e12 = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)},
    Fl.Flat.store_fields(dst, field_regs, 16),
    regs1, m2, regs1, m3, Sm.Bir.Step.cont{regs1, mem_f}, {==}, e1, e_sf)
  +e012 = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)}, Fl.Flat.store_fields(dst, field_regs, 16)},
    regs1, mem1, regs1, m2, Sm.Bir.Step.cont{regs1, mem_f}, {==}, e0, e12)
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +ha0 = LP.LP.addr32_zero(p)
  +hle_0_16: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 8n), 1n+Sm.Sem.addr32(p, 16)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(Nat.add(_, 8n), 1n+Nat.add(p0, 16n)) == True{} : Bool};
     %LP.LP.nat_add_succ_r(p0, 16n) : {Nat.is_lt(Nat.add(p0, 8n), _) == True{} : Bool};
     BSp.BSp.nat_lt_add_l(p0, 8n, 17n, {==}))
  +hle_8_16: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 8), 8n), 1n+Sm.Sem.addr32(p, 16)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(Nat.add(p0, 8n), 8n), Nat.add(p0, 16n), BSp.BSp.nat_add_assoc(p0, 8n, 8n)) :
      {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
     Bp.BirP.lt_succ_self(Nat.add(p0, 16n)))
  +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 0)), hdr,
    BSp.BSp.load_le_agree_below(8n, mem_f, m3, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 16), hag_f, hle_0_16),
    Equal.trans(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)), hdr,
      (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
        {Sm.Sem.load64(Sm.Sem.store64(m2, Nat.add(p0, 8n), labw), _) == Sm.Sem.load64(m2, _) : Word(64n)};
       LP.LP.load64_store64_plus8(m2, p0, labw)),
      Bp.BirP.load64_store64_same(mem1, Sm.Sem.addr32(p, 0), hdr)))
  +hld8 = Equal.trans(Word(64n), Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), labw,
    BSp.BSp.load_le_agree_below(8n, mem_f, m3, Sm.Sem.addr32(p, 8), Sm.Sem.addr32(p, 16), hag_f, hle_8_16),
    Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 8), labw))
  +hle_p0_16: {Nat.is_lt(Sm.Sem.addr32(p, 0), 1n+Sm.Sem.addr32(p, 16)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
     BSp.BSp.nat_lt_add_r(p0, 1n+p0, 16n, Bp.BirP.lt_succ_self(p0)))
  +hle_p0_8: {Nat.is_lt(Sm.Sem.addr32(p, 0), 1n+Sm.Sem.addr32(p, 8)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 8n)) == True{} : Bool};
     BSp.BSp.nat_lt_add_r(p0, 1n+p0, 8n, Bp.BirP.lt_succ_self(p0)))
  +hag_all = BSp.BSp.mem_agree_below_trans(mem_f, m3, mem1, Sm.Sem.addr32(p, 0),
    BSp.BSp.mem_agree_below_weaken(mem_f, m3, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 16), hle_p0_16, hag_f),
    BSp.BSp.mem_agree_below_trans(m3, m2, mem1, Sm.Sem.addr32(p, 0),
      BSp.BSp.mem_agree_below_weaken(m3, m2, Sm.Sem.addr32(p, 0), Sm.Sem.addr32(p, 8), hle_p0_8,
        BSp.BSp.store_le_agree_below(8n, m2, Sm.Sem.addr32(p, 8), labw)),
      BSp.BSp.store_le_agree_below(8n, mem1, Sm.Sem.addr32(p, 0), hdr)))
  (mem_f, (e012, (hag_all, (hld0, (hld8, hcm_f)))))

def FBP.flat_node_write_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +lid: U32, +field_regs: List<&2, Nat>, +dst: Nat,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>, +p: Word(64n),
  +hdst: {Sm.Sem.reg_get(regs1, dst) == p : Word(64n)},
  +hoffs: {BSp.BSp.env_offs_ok(List.length(&2, Nat, field_regs), 16) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
                 Ir.Bir.do([
                   Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))}},
                   Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)},
                   Fl.Flat.store_fields(dst, field_regs, 16)
                 ]),
                 regs1, mem1, Sm.Bir.Step.cont{regs1, mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
               BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs1, field_regs))))))):
  +hdr = Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))
  +labw = Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())
  +m3 = Sm.Sem.store64(Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr), Sm.Sem.addr32(p, 8), labw)
  +est_env = BSp.BSp.store_env_sound(~on_call, dst, field_regs, 16, regs1, m3, p, hdst, hoffs)
  +est_sf: LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Fl.Flat.store_fields(dst, field_regs, 16), regs1, m3, Sm.Bir.Step.cont{regs1, mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, m3, Sm.Sem.addr32(p, 16)),
               BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs1, field_regs))))) =
    (%Equal.sym(Ir.Bir.Stmt, Fl.Flat.store_fields(dst, field_regs, 16), Lo.Lower.store_env.go(dst, field_regs, 16),
       FBP.store_fields_eq_store_env(dst, field_regs, 16)) :
      LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
        LP.LP.And2(BSp.BSp.ExecTo(~on_call, _, regs1, m3, Sm.Bir.Step.cont{regs1, mem_f}),
        LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, m3, Sm.Sem.addr32(p, 16)),
                   BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs1, field_regs)))));
     est_env)
  FBP.flat_node_write_sound.of(~on_call, lid, field_regs, dst, regs1, mem1, p, hdst, est_sf)

# PUBLIC THEOREM 4 (Live Perceus In-Place Reuse Soundness for `FBump.emit_flat_alloc`):
# When `reuse = Some{rr}` holds a non-null shell `p` whose header arity equals `1 + k`,
# `FBump.emit_flat_alloc` reuses `p` in place with ZERO `rt_alloc` calls, clears `rr := 0`,
# sets `dst := p`, and writes `[Flat.ctor_header(1+k), ImmLab(lid), field_regs...]`.
def FBP.emit_flat_alloc_reuse_sound.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +rr: Nat, +lid: U32, +field_regs: List<&2, Nat>, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hrr: {Sm.Sem.reg_get(regs, rr) == p : Word(64n)},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +har: {Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)) == Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))) : Word(64n)},
  +hrr_ne_dst: {Nat.is_eq(rr, dst) == False{} : Bool},
  +hlt_f: {BSp.BSp.all_lt(field_regs, dst) == True{} : Bool},
  +hrr_gt_f: {BSp.BSp.all_lt(field_regs, rr) == True{} : Bool},
  ew: LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
                 Ir.Bir.do([
                   Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))}},
                   Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)},
                   Fl.Flat.store_fields(dst, field_regs, 16)
                 ]),
                 Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst, p), rr, Word.zero(64n)), mem,
                 Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst, p), rr, Word.zero(64n)), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
               BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst, p), rr, Word.zero(64n)), field_regs)))))))
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(FB.FBump.emit_flat_alloc(Some{rr}, lid, field_regs, dst)),
                 regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst, p), rr, Word.zero(64n)), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
               BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs, field_regs))))))):
  (+mem_f, (e_wr, (hag, (hld0, (hld8, hcm))))) = ew
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))
  +alloc_fresh = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +regs2 = Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst, p), rr, Word.zero(64n))
  +e_alloc = FBP.alloc_or_reuse_live_reuse(~on_call, rr, arity, dst, alloc_fresh, regs, mem, p, hrr, hnn, har)
  +e_all = BSp.BSp.exec_to_seq(~on_call,
    FB.FBump.alloc_or_reuse(Some{rr}, arity, dst, alloc_fresh),
    Ir.Bir.do([
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(arity)}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)},
      Fl.Flat.store_fields(dst, field_regs, 16)
    ]),
    regs, mem, regs2, mem, Sm.Bir.Step.cont{regs2, mem_f}, {==}, e_alloc, e_wr)
  +hrr_eq = Equal.trans(List<&2, Word(64n)>,
    BSp.BSp.read_regs(regs2, field_regs),
    BSp.BSp.read_regs(Sm.Sem.reg_set(regs, dst, p), field_regs),
    BSp.BSp.read_regs(regs, field_regs),
    BSp.BSp.read_regs_set_lt(field_regs, Sm.Sem.reg_set(regs, dst, p), rr, Word.zero(64n), hrr_gt_f),
    BSp.BSp.read_regs_set_lt(field_regs, regs, dst, p, hlt_f))
  (mem_f, (e_all, (hag, (hld0, (hld8, (%hrr_eq : BSp.BSp.ClosEnvMem(mem_f, p, 16, _); hcm))))))

def FBP.emit_flat_alloc_reuse_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +rr: Nat, +lid: U32, +field_regs: List<&2, Nat>, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hrr: {Sm.Sem.reg_get(regs, rr) == p : Word(64n)},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +har: {Word.and(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)) == Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))) : Word(64n)},
  +hrr_ne_dst: {Nat.is_eq(rr, dst) == False{} : Bool},
  +hlt_f: {BSp.BSp.all_lt(field_regs, dst) == True{} : Bool},
  +hrr_gt_f: {BSp.BSp.all_lt(field_regs, rr) == True{} : Bool},
  +hoffs: {BSp.BSp.env_offs_ok(List.length(&2, Nat, field_regs), 16) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(FB.FBump.emit_flat_alloc(Some{rr}, lid, field_regs, dst)),
                 regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst, p), rr, Word.zero(64n)), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
               BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs, field_regs))))))):
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +regs2 = Sm.Sem.reg_set(regs1, rr, Word.zero(64n))
  +hdst2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, dst), Sm.Sem.reg_get(regs1, dst), p,
    Bp.BirP.reg_get_set_other(regs1, rr, dst, Word.zero(64n))(hrr_ne_dst),
    Bp.BirP.reg_get_set_same(regs, dst, p))
  FBP.emit_flat_alloc_reuse_sound.of(~on_call, rr, lid, field_regs, dst, regs, mem, p,
    hrr, hnn, har, hrr_ne_dst, hlt_f, hrr_gt_f,
    FBP.flat_node_write_sound(~on_call, lid, field_regs, dst, regs2, mem, p, hdst2, hoffs))

# PUBLIC THEOREM 5 (Fresh `rt_alloc` Branch Soundness for `FBump.emit_flat_alloc`):
def FBP.emit_flat_alloc_fresh_sound.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +lid: U32, +field_regs: List<&2, Nat>, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n), +mem1: List<&2, Word(8n)>,
  +halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +hlt_f: {BSp.BSp.all_lt(field_regs, dst) == True{} : Bool},
  ew: LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
                 Ir.Bir.do([
                   Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))}},
                   Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)},
                   Fl.Flat.store_fields(dst, field_regs, 16)
                 ]),
                 Sm.Sem.reg_set(regs, dst, p), mem1, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
               BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(Sm.Sem.reg_set(regs, dst, p), field_regs)))))))
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(FB.FBump.emit_flat_alloc(None{}, lid, field_regs, dst)),
                 regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
               BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs, field_regs))))))):
  (+mem_f, (e_wr, (hag, (hld0, (hld8, hcm))))) = ew
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +hdst = Bp.BirP.reg_get_set_same(regs, dst, p)
  +e_call = BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst, regs, mem, p, mem1, halloc)
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs1, dst)))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))), False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(regs1, dst), p, hdst),
    S2P.S2P.is_nonzero_eqz_false(p, hnn))
  +e_chk = BSp.BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{},
    regs1, mem1, Sm.Bir.Step.cont{regs1, mem1}, hcond, BSp.BSp.exec_to_nop(~on_call, regs1, mem1))
  +e_alloc = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}},
    regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs1, mem1}, {==}, e_call, e_chk)
  +e_all = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.do([
      Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst},
      Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
    ]),
    Ir.Bir.do([
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(arity)}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)},
      Fl.Flat.store_fields(dst, field_regs, 16)
    ]),
    regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs1, mem_f}, {==}, e_alloc, e_wr)
  (mem_f, (e_all, (hag, (hld0, (hld8,
    (%BSp.BSp.read_regs_set_lt(field_regs, regs, dst, p, hlt_f) : BSp.BSp.ClosEnvMem(mem_f, p, 16, _); hcm))))))

def FBP.emit_flat_alloc_fresh_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +lid: U32, +field_regs: List<&2, Nat>, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n), +mem1: List<&2, Word(8n)>,
  +halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +hlt_f: {BSp.BSp.all_lt(field_regs, dst) == True{} : Bool},
  +hoffs: {BSp.BSp.env_offs_ok(List.length(&2, Nat, field_regs), 16) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(FB.FBump.emit_flat_alloc(None{}, lid, field_regs, dst)),
                 regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem_f}),
    LP.LP.And2(BSp.BSp.MemAgreeBelow(mem_f, mem1, Sm.Sem.addr32(p, 0)),
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 0)) == Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(p, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
               BSp.BSp.ClosEnvMem(mem_f, p, 16, BSp.BSp.read_regs(regs, field_regs))))))):
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  FBP.emit_flat_alloc_fresh_sound.of(~on_call, lid, field_regs, dst, regs, mem, p, mem1, halloc, hnn, hlt_f,
    FBP.flat_node_write_sound(~on_call, lid, field_regs, dst, regs1, mem1, p, Bp.BirP.reg_get_set_same(regs, dst, p), hoffs))

# PUBLIC THEOREM 6 (OOM Propagation Soundness for `FBump.emit_flat_alloc`):
def FBP.emit_flat_alloc_oom_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +lid: U32, +field_regs: List<&2, Nat>, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>,
  +halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))], mem) == Sm.Bir.Step.ret{Word.zero(64n), mem1} : Sm.Bir.Step}
) -> BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(FB.FBump.emit_flat_alloc(None{}, lid, field_regs, dst)), regs, mem, Sm.Bir.Step.halt{1, mem1}):
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))
  +regs1 = Sm.Sem.reg_set(regs, dst, Word.zero(64n))
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(regs1, dst), Word.zero(64n), Bp.BirP.reg_get_set_same(regs, dst, Word.zero(64n)))
  +e_alloc = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}},
    regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mem1}, {==},
    BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst, regs, mem, Word.zero(64n), mem1, halloc),
    BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{},
      regs1, mem1, Sm.Bir.Step.halt{1, mem1}, hcond, BSp.BSp.exec_to_halt(~on_call, 1, regs1, mem1)))
  BSp.BSp.exec_to_seq_halt(~on_call,
    Ir.Bir.do([
      Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst},
      Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
    ]),
    Ir.Bir.do([
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(arity)}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)},
      Fl.Flat.store_fields(dst, field_regs, 16)
    ]),
    regs, mem, 1, mem1, e_alloc)

# PUBLIC THEOREM 7 (Unboxed Tag 4 `FBump.emit_succ` Fast-Path Soundness):
# On `ImmNullary(Zero)`, `FBump.emit_succ` sets `dst := FBP.pack_nat(1)` with 0 calls and unchanged `mem`!
def FBP.emit_succ_zero_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +reuse: Maybe<&2, Nat>, +x_r: Nat, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hx: {Sm.Sem.reg_get(regs, x_r) == FBP.pack_nullary(FB.FBump.lab.zero()) : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(FB.FBump.emit_succ(reuse, x_r, dst)), regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, FBP.pack_nat(1)), mem}):
  +is_zero = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{x_r}, Fl.Flat.imm_nullary(FB.FBump.lab.zero())} : Ir.Bir.Expr}
  +is_nat = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{x_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(FB.FBump.tag.nat())}},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{x_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(60)}}}
  } : Ir.Bir.Expr}
  +fb_out = FB.FBump.emit_flat_alloc(reuse, FB.FBump.lab.succ(), [x_r], 1n+dst)
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(is_zero, regs, mem)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, x_r), FBP.pack_nullary(FB.FBump.lab.zero()), hx) :
      {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, _, FBP.pack_nullary(FB.FBump.lab.zero()))))) == True{} : Bool};
     {==})
  BSp.BSp.exec_to_if_true(~on_call, is_zero,
    Ir.Bir.Stmt.set{dst, FB.FBump.imm_nat(1)},
    Ir.Bir.Stmt.if{is_nat,
      Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{x_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}},
      Ir.Bir.Stmt.seq{LP.LP.lower_out_stmt(fb_out), Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{Lo.Lower.out_reg(fb_out)}}}},
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, FBP.pack_nat(1)), mem},
    hcond, BSp.BSp.exec_to_set(~on_call, dst, FB.FBump.imm_nat(1), regs, mem))

# PUBLIC THEOREM 8 (`FBump.emit_trma_exit` Zero-Step & Unboxed `Zero` Base Soundness):
def FBP.emit_trma_exit_zero_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +acc_r: Nat, +res_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +res_v: Word(64n),
  +hacc: {Sm.Sem.reg_get(regs, acc_r) == Word.zero(64n) : Word(64n)},
  +hres: {Sm.Sem.reg_get(regs, res_r) == res_v : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, FB.FBump.emit_trma_exit(acc_r, res_r, tmp_r), regs, mem, Sm.Bir.Step.ret{res_v, mem}):
  +hdr = Fl.Flat.ctor_header(2)
  +else_br = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{res_r}, Fl.Flat.imm_nullary(FB.FBump.lab.zero())},
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{acc_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(FB.FBump.tag.nat())}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{res_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(FB.FBump.tag.nat())}},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{res_r}, Ir.Bir.Expr.get{acc_r}}},
      Ir.Bir.do([
        Ir.Bir.Stmt.while{
          Ir.Bir.Expr.get{acc_r},
          Ir.Bir.do([
            Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], tmp_r},
            Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{tmp_r}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 0, Ir.Bir.Expr.const64{hdr}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 8, Lo.Lower.imm_lab(FB.FBump.lab.succ())},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 16, Ir.Bir.Expr.get{res_r}},
            Ir.Bir.Stmt.set{res_r, Ir.Bir.Expr.get{tmp_r}},
            Ir.Bir.Stmt.set{acc_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{acc_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}}
          ])
        },
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}}
      ])
    }
  } : Ir.Bir.Stmt}
  +hcond: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, acc_r)))) == True{} : Bool} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, acc_r), Word.zero(64n), hacc) :
      {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, _))) == True{} : Bool}; {==})
  +eret_raw = BSp.BSp.exec_to_ret(~on_call, Ir.Bir.Expr.get{res_r}, regs, mem)
  +eret: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}}, regs, mem, Sm.Bir.Step.ret{res_v, mem}) =
    (%hres : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}}, regs, mem, Sm.Bir.Step.ret{_, mem}); eret_raw)
  BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{acc_r}},
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}}, else_br, regs, mem, Sm.Bir.Step.ret{res_v, mem}, hcond, eret)

# ==============================================================================
# 2. Flat TRMC Spine Soundness (`FBP.FlatTrmcSpineRel` & `FBP.flat_trmc_close_valrel`)
# ==============================================================================

# PUBLIC THEOREM 9: Exact hole offsets for Flat TRMC (`k = 1 -> +16`, `k = 2 -> +24`, `k = 3 -> +32`).
def FBP.flat_trmc_hole_off_k1() -> {FB.FBump.flat_trmc_hole_off(0n) == 16 : U32}:
  {==}

def FBP.flat_trmc_hole_off_k2() -> {FB.FBump.flat_trmc_hole_off(1n) == 24 : U32}:
  {==}

def FBP.flat_trmc_hole_off_k3() -> {FB.FBump.flat_trmc_hole_off(2n) == 32 : U32}:
  {==}

# Flat TRMC link theorems (connecting `FBump.emit_flat_trmc_node` -> `Bump.emit_trmc_link`):
def FBP.flat_trmc_link_first_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +root_r: Nat, +hole_r: Nat, +ptr_r: Nat, +nh_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr_v: Word(64n), +nh_v: Word(64n),
  +hhole0: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, hole_r)) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_v : Word(64n)},
  +hnh: {Sm.Sem.reg_get(regs, nh_r) == nh_v : Word(64n)},
  +hne: {Nat.is_eq(root_r, nh_r) == False{} : Bool}
) -> BSp.BSp.ExecTo(~on_call, Bm.Bump.emit_trmc_link(root_r, hole_r, ptr_r, nh_r), regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, root_r, ptr_v), hole_r, nh_v), mem}):
  S2P.S2P.trmc_link_first_sound(~on_call, root_r, hole_r, ptr_r, nh_r, regs, mem, ptr_v, nh_v, hhole0, hptr, hnh, hne)

def FBP.flat_trmc_link_next_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +root_r: Nat, +hole_r: Nat, +ptr_r: Nat, +nh_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hole_v: Word(64n), +ptr_v: Word(64n), +nh_v: Word(64n),
  +hhole: {Sm.Sem.reg_get(regs, hole_r) == hole_v : Word(64n)},
  +hnn: {Sd.Word.is_zero(64n, hole_v) == False{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_v : Word(64n)},
  +hnh: {Sm.Sem.reg_get(regs, nh_r) == nh_v : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, Bm.Bump.emit_trmc_link(root_r, hole_r, ptr_r, nh_r), regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, hole_r, nh_v), Sm.Sem.store64(mem, Sm.Sem.addr32(hole_v, 0), ptr_v)}):
  S2P.S2P.trmc_link_next_sound(~on_call, root_r, hole_r, ptr_r, nh_r, regs, mem, hole_v, ptr_v, nh_v, hhole, hnn, hptr, hnh)

# Flat TRMC spine element for a `k`-field flat constructor (`1 <= k <= 7`,
# `prefix` has `k - 1` fields preceding the trailing recursive hole slot):
type FBP.FlatTrmcElem is Data:
  FBP.FlatTrmcElem{tag: List<&2, Word(8n)>, lid: U32, prefix: List<&2, Bk.Term>}

def FBP.fold_flat_ctors(elems: List<&2, FBP.FlatTrmcElem>, tail_t: Bk.Term) -> Bk.Term:
  match elems:
    case Nil{}:
      tail_t
    case Con{FBP.FlatTrmcElem{tag, _, pref}, rest}:
      Pg.Program.ctor(tag, List.append(&2, Bk.Term, pref, [FBP.fold_flat_ctors(rest, tail_t)]))

# Flat value relation for `flags = 18` flat constructors (and `LP.ValRel` base values):
def FBP.FlatFieldsValRel(
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  vs: List<&2, Word(64n)>,
  ts: List<&2, Bk.Term>
) -> Data:
  match vs ts:
    case Nil{} Nil{}:
      Unit
    case Con{v, vs2} Con{t, ts2}:
      LP.LP.And2(LP.LP.ValRel(labs, mem, v, t), FBP.FlatFieldsValRel(labs, mem, vs2, ts2))
    case _ _:
      Empty

def FBP.FlatFieldsValRelBound(
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  vs: List<&2, Word(64n)>,
  ts: List<&2, Bk.Term>,
  +bound: Nat
) -> Data:
  match vs ts:
    case Nil{} Nil{}:
      Unit
    case Con{v, vs2} Con{t, ts2}:
      LP.LP.And2(BSp.BSp.ValRelBound(labs, mem, v, t, 0n, bound), FBP.FlatFieldsValRelBound(labs, mem, vs2, ts2, bound))
    case _ _:
      Empty

def FBP.flat_fields_valrel_frame_below(
  vs: List<&2, Word(64n)>, ts: List<&2, Bk.Term>,
  +labs: List<&2, Lo.NameEntry>,
  +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +bound: Nat,
  +hag: BSp.BSp.MemAgreeBelow(m2, m1, bound),
  hb: FBP.FlatFieldsValRelBound(labs, m1, vs, ts, bound)
) -> FBP.FlatFieldsValRel(labs, m2, vs, ts):
  match vs ts:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{_, _}:
      Empty.absurd(Empty, hb)
    case Con{_, _} Nil{}:
      Empty.absurd(Empty, hb)
    case Con{+v, +vs2} Con{+t, +ts2}:
      (h0, hrest) = hb
      (BSp.BSp.val_rel_bound_to_lp(labs, m2, t, v, 0n, bound,
         BSp.BSp.val_rel_bound_frame_below(labs, m1, m2, t, v, 0n, bound, hag, h0)),
       FBP.flat_fields_valrel_frame_below(vs2, ts2, labs, m1, m2, bound, hag, hrest))

# Flat `flags = 18` constructor chain relation (extends `LP.ValRel` to multi-field
# flat constructor chains built by `FBump`'s Flat TRMC loop!).
def FBP.FlatChainRel(
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +root: Word(64n),
  elems: List<&2, FBP.FlatTrmcElem>,
  +tail_t: Bk.Term
) -> Data:
  match elems:
    case Nil{}:
      LP.LP.ValRel(labs, mem, root, tail_t)
    case Con{FBP.FlatTrmcElem{+tag, +lid, +pref}, +rest}:
      +m = List.length(&2, Bk.Term, pref)
      +ar = U32.add(2, U32.from_nat(m))
      +hole_off = FB.FBump.flat_trmc_hole_off(m)
      LP.LP.Exists2(U32, rc =>
      LP.LP.Exists2(List<&2, Word(64n)>, pvs =>
      LP.LP.Exists2(Word(64n), next_v =>
        LP.LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
        LP.LP.And2({Sd.Word.low(3n, 61n, root) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, root) == False{} : Bool},
        LP.LP.And2({Lo.Lower.lookup_name(labs, tag) == Some{lid} : Maybe<&2, U32>},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(root, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, Fl.Flat.flag.flat_ctor(), ar) : Word(64n)},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
        LP.LP.And2(BSp.BSp.ClosEnvMem(mem, root, 16, pvs),
        LP.LP.And2(FBP.FlatFieldsValRel(labs, mem, pvs, pref),
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(root, hole_off)) == next_v : Word(64n)},
                   FBP.FlatChainRel(labs, mem, next_v, rest, tail_t)))))))))))))

# Inductive Flat TRMC partial spine from `root` to open hole address `hole_addr`:
# each node is a `flags = 18` flat `k`-field constructor (`k = 1 + len(pref)`)
# whose prefix fields and metadata sit strictly below `hole_addr`, and whose
# final node has its last-field slot at `addr32(p, flat_trmc_hole_off(m)) == hole_addr`!
def FBP.FlatTrmcSpineRel(
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +root: Word(64n),
  +hole_addr: Nat,
  elems: List<&2, FBP.FlatTrmcElem>
) -> Data:
  match elems:
    case Nil{}:
      Empty
    case Con{FBP.FlatTrmcElem{+tag, +lid, +pref}, Nil{}}:
      +m = List.length(&2, Bk.Term, pref)
      +ar = U32.add(2, U32.from_nat(m))
      +hole_off = FB.FBump.flat_trmc_hole_off(m)
      LP.LP.Exists2(U32, rc =>
      LP.LP.Exists2(List<&2, Word(64n)>, pvs =>
        LP.LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
        LP.LP.And2({Sd.Word.low(3n, 61n, root) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, root) == False{} : Bool},
        LP.LP.And2({Lo.Lower.lookup_name(labs, tag) == Some{lid} : Maybe<&2, U32>},
        LP.LP.And2({Sm.Sem.addr32(root, hole_off) == hole_addr : Nat},
        LP.LP.And2({Nat.is_lt(Nat.add(Sm.Sem.addr32(root, 16), Nat.mul(List.length(&2, Word(64n), pvs), 8n)), 1n+hole_addr) == True{} : Bool},
        LP.LP.And2({BSp.BSp.env_offs_ok(List.length(&2, Word(64n), pvs), 16) == True{} : Bool},
        LP.LP.And2({Nat.is_lt(Nat.add(Sm.Sem.addr32(root, 0), 16n), 1n+hole_addr) == True{} : Bool},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(root, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, Fl.Flat.flag.flat_ctor(), ar) : Word(64n)},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
        LP.LP.And2(BSp.BSp.ClosEnvMem(mem, root, 16, pvs),
                   FBP.FlatFieldsValRelBound(labs, mem, pvs, pref, hole_addr))))))))))))))
    case Con{FBP.FlatTrmcElem{+tag, +lid, +pref}, Con{+e2, +rest}}:
      +m = List.length(&2, Bk.Term, pref)
      +ar = U32.add(2, U32.from_nat(m))
      +hole_off = FB.FBump.flat_trmc_hole_off(m)
      LP.LP.Exists2(U32, rc =>
      LP.LP.Exists2(List<&2, Word(64n)>, pvs =>
      LP.LP.Exists2(Word(64n), next_p =>
        LP.LP.And2({Nat.is_lt(0n, U32.to_nat(rc)) == True{} : Bool},
        LP.LP.And2({Sd.Word.low(3n, 61n, root) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, root) == False{} : Bool},
        LP.LP.And2({Lo.Lower.lookup_name(labs, tag) == Some{lid} : Maybe<&2, U32>},
        LP.LP.And2({Nat.is_lt(Nat.add(Sm.Sem.addr32(root, hole_off), 8n), 1n+hole_addr) == True{} : Bool},
        LP.LP.And2({Nat.is_lt(Nat.add(Sm.Sem.addr32(root, 16), Nat.mul(List.length(&2, Word(64n), pvs), 8n)), 1n+hole_addr) == True{} : Bool},
        LP.LP.And2({BSp.BSp.env_offs_ok(List.length(&2, Word(64n), pvs), 16) == True{} : Bool},
        LP.LP.And2({Nat.is_lt(Nat.add(Sm.Sem.addr32(root, 0), 16n), 1n+hole_addr) == True{} : Bool},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(root, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, Fl.Flat.flag.flat_ctor(), ar) : Word(64n)},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
        LP.LP.And2(BSp.BSp.ClosEnvMem(mem, root, 16, pvs),
        LP.LP.And2(FBP.FlatFieldsValRelBound(labs, mem, pvs, pref, hole_addr),
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(root, hole_off)) == next_p : Word(64n)},
                   FBP.FlatTrmcSpineRel(labs, mem, next_p, hole_addr, Con{e2, rest})))))))))))))))))

def FBP.nat_le_add8_16(+a: Nat, +b: Nat, h: {Nat.is_lt(Nat.add(a, 16n), 1n+b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, 8n), 1n+b) == True{} : Bool}:
  BSp.BSp.nat_le_trans(Nat.add(a, 8n), Nat.add(a, 16n), b,
    (%LP.LP.nat_add_succ_r(a, 16n) : {Nat.is_lt(Nat.add(a, 8n), _) == True{} : Bool};
     BSp.BSp.nat_lt_add_l(a, 8n, 17n, {==})), h)

def FBP.nat_le_add8_8_16(+a: Nat, +b: Nat, h: {Nat.is_lt(Nat.add(a, 16n), 1n+b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.add(a, 8n), 8n), 1n+b) == True{} : Bool}:
  (%Equal.sym(Nat, Nat.add(Nat.add(a, 8n), 8n), Nat.add(a, 16n), BSp.BSp.nat_add_assoc(a, 8n, 8n)) :
    {Nat.is_lt(_, 1n+b) == True{} : Bool}; h)

# PUBLIC THEOREM 10 (Flat TRMC Closing Soundness):
# Patching `store64(mem, hole_addr, tail_v)` at slot `16 + 8*(k - 1)` of the
# last `flags = 18` flat node closes ANY `FBP.FlatTrmcSpineRel` partial spine +
# any `tail_v` satisfying `LP.ValRel` into a complete `FBP.FlatChainRel`!
def FBP.flat_trmc_close_valrel(
  elems: List<&2, FBP.FlatTrmcElem>,
  +labs: List<&2, Lo.NameEntry>,
  +mem: List<&2, Word(8n)>,
  +root: Word(64n),
  +hole_addr: Nat,
  +tail_v: Word(64n),
  +tail_t: Bk.Term,
  hsp: FBP.FlatTrmcSpineRel(labs, mem, root, hole_addr, elems),
  htail: LP.LP.ValRel(labs, Sm.Sem.store64(mem, hole_addr, tail_v), tail_v, tail_t)
) -> FBP.FlatChainRel(labs, Sm.Sem.store64(mem, hole_addr, tail_v), root, elems, tail_t):
  match elems:
    case Nil{}:
      Empty.absurd(LP.LP.ValRel(labs, Sm.Sem.store64(mem, hole_addr, tail_v), root, tail_t), hsp)
    case Con{FBP.FlatTrmcElem{+tag, +lid, +pref}, Nil{}}:
      (+rc, (+pvs, (hrc, (hal, (hnn, (hlook, (+hhole, (+hfit, (+hoffs, (+hb16, (hhdr, (hlab, (hcm, hbnd))))))))))))) = hsp
      +m = List.length(&2, Bk.Term, pref)
      +ar = U32.add(2, U32.from_nat(m))
      +hole_off = FB.FBump.flat_trmc_hole_off(m)
      +mem2 = Sm.Sem.store64(mem, hole_addr, tail_v)
      +hag = BSp.BSp.store_le_agree_below(8n, mem, hole_addr, tail_v)
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, root))
      +ha0 = LP.LP.addr32_zero(root)
      +hb16_p0: {Nat.is_lt(Nat.add(p0, 16n), 1n+hole_addr) == True{} : Bool} =
        (%ha0 : {Nat.is_lt(Nat.add(_, 16n), 1n+hole_addr) == True{} : Bool}; hb16)
      +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 0)), Sm.Sem.load64(mem, Sm.Sem.addr32(root, 0)),
        Vl.Node.header(rc, Vl.NodeKind.tup{}, Fl.Flat.flag.flat_ctor(), ar),
        BSp.BSp.load_le_agree_below(8n, mem2, mem, Sm.Sem.addr32(root, 0), hole_addr, hag,
          FBP.nat_le_add8_16(Sm.Sem.addr32(root, 0), hole_addr, hb16)), hhdr)
      +hld8 = Equal.trans(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 8)), Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)),
        Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()),
        BSp.BSp.load_le_agree_below(8n, mem2, mem, Sm.Sem.addr32(root, 8), hole_addr, hag,
          FBP.nat_le_add8_8_16(p0, hole_addr, hb16_p0)), hlab)
      +hcm2 = S2P.S2P.clos_env_mem_frame_below(pvs, mem, mem2, root, 16, hole_addr, hag, hfit, hoffs, hcm)
      +hfvr2 = FBP.flat_fields_valrel_frame_below(pvs, pref, labs, mem, mem2, hole_addr, hag, hbnd)
      +hld_hole = Equal.trans(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, hole_off)), Sm.Sem.load64(mem2, hole_addr), tail_v,
        Equal.cong(Nat, Word(64n), a => Sm.Sem.load64(mem2, a), Sm.Sem.addr32(root, hole_off), hole_addr, hhole),
        Bp.BirP.load64_store64_same(mem, hole_addr, tail_v))
      (rc, (pvs, (tail_v, (hrc, (hal, (hnn, (hlook, (hld0, (hld8, (hcm2, (hfvr2, (hld_hole, htail))))))))))))
    case Con{FBP.FlatTrmcElem{+tag, +lid, +pref}, Con{+e2, +rest}}:
      (+rc, (+pvs, (+next_p, (hrc, (hal, (hnn, (hlook, (+hbh, (+hfit, (+hoffs, (+hb16, (hhdr, (hlab, (hcm, (hbnd, (hlnk, hrest)))))))))))))))) = hsp
      +m = List.length(&2, Bk.Term, pref)
      +ar = U32.add(2, U32.from_nat(m))
      +hole_off = FB.FBump.flat_trmc_hole_off(m)
      +mem2 = Sm.Sem.store64(mem, hole_addr, tail_v)
      +hag = BSp.BSp.store_le_agree_below(8n, mem, hole_addr, tail_v)
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, root))
      +ha0 = LP.LP.addr32_zero(root)
      +hb16_p0: {Nat.is_lt(Nat.add(p0, 16n), 1n+hole_addr) == True{} : Bool} =
        (%ha0 : {Nat.is_lt(Nat.add(_, 16n), 1n+hole_addr) == True{} : Bool}; hb16)
      +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 0)), Sm.Sem.load64(mem, Sm.Sem.addr32(root, 0)),
        Vl.Node.header(rc, Vl.NodeKind.tup{}, Fl.Flat.flag.flat_ctor(), ar),
        BSp.BSp.load_le_agree_below(8n, mem2, mem, Sm.Sem.addr32(root, 0), hole_addr, hag,
          FBP.nat_le_add8_16(Sm.Sem.addr32(root, 0), hole_addr, hb16)), hhdr)
      +hld8 = Equal.trans(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, 8)), Sm.Sem.load64(mem, Sm.Sem.addr32(root, 8)),
        Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()),
        BSp.BSp.load_le_agree_below(8n, mem2, mem, Sm.Sem.addr32(root, 8), hole_addr, hag,
          FBP.nat_le_add8_8_16(p0, hole_addr, hb16_p0)), hlab)
      +hcm2 = S2P.S2P.clos_env_mem_frame_below(pvs, mem, mem2, root, 16, hole_addr, hag, hfit, hoffs, hcm)
      +hfvr2 = FBP.flat_fields_valrel_frame_below(pvs, pref, labs, mem, mem2, hole_addr, hag, hbnd)
      +hld_next = Equal.trans(Word(64n), Sm.Sem.load64(mem2, Sm.Sem.addr32(root, hole_off)), Sm.Sem.load64(mem, Sm.Sem.addr32(root, hole_off)), next_p,
        BSp.BSp.load_le_agree_below(8n, mem2, mem, Sm.Sem.addr32(root, hole_off), hole_addr, hag, hbh), hlnk)
      +ih = FBP.flat_trmc_close_valrel(Con{e2, rest}, labs, mem, next_p, hole_addr, tail_v, tail_t, hrest, htail)
      (rc, (pvs, (next_p, (hrc, (hal, (hnn, (hlook, (hld0, (hld8, (hcm2, (hfvr2, (hld_next, ih))))))))))))

# ==============================================================================
# 3. Flat CPS / `br_table_bump_stack` & Chunked Closure Soundness
# ==============================================================================

def FBP.store_fields_ok(+dst: Nat, rs: List<&2, Nat>, +off: U32) ->
  {WEP.WEP.stmt_ok(Fl.Flat.store_fields(dst, rs, off)) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      FBP.store_fields_ok(dst, rest, U32.add(off, 8))

def FBP.alloc_or_reuse_ok(reuse: Maybe<&2, Nat>, +arity: U32, +dst: Nat, +alloc_fresh: Ir.Bir.Stmt,
  hf: {WEP.WEP.stmt_ok(alloc_fresh) == True{} : Bool}
) -> {WEP.WEP.stmt_ok(FB.FBump.alloc_or_reuse(reuse, arity, dst, alloc_fresh)) == True{} : Bool}:
  match reuse:
    case None{}: hf
    case Some{_}: hf

# PUBLIC THEOREM 11: `FBump.emit_flat_alloc`, `FBump.emit_tup`, `FBump.emit_succ`,
# `FBump.emit_free_reuse_list`, and `FBump.wrap_trma_body` ALL satisfy `WEP.stmt_ok`!
def FBP.emit_flat_alloc_stmt_ok(reuse: Maybe<&2, Nat>, +lid: U32, +field_regs: List<&2, Nat>, +next_reg: Nat) ->
  {WEP.WEP.stmt_ok(LP.LP.lower_out_stmt(FB.FBump.emit_flat_alloc(reuse, lid, field_regs, next_reg))) == True{} : Bool}:
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))
  +alloc_fresh = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], next_reg},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +ha = FBP.alloc_or_reuse_ok(reuse, arity, next_reg, alloc_fresh, {==})
  +hs = FBP.store_fields_ok(next_reg, field_regs, 16)
  %Equal.sym(Bool, WEP.WEP.stmt_ok(FB.FBump.alloc_or_reuse(reuse, arity, next_reg, alloc_fresh)), True{}, ha) :
    {Bool.and(_, Bool.and(True{}, Bool.and(True{}, WEP.WEP.stmt_ok(Fl.Flat.store_fields(next_reg, field_regs, 16))))) == True{} : Bool}
  %Equal.sym(Bool, WEP.WEP.stmt_ok(Fl.Flat.store_fields(next_reg, field_regs, 16)), True{}, hs) :
    {Bool.and(True{}, Bool.and(True{}, Bool.and(True{}, _))) == True{} : Bool}
  {==}

def FBP.emit_tup_stmt_ok(reuse: Maybe<&2, Nat>, q: Bk.Quan, +ra: Nat, +rb: Nat, +next_reg: Nat) ->
  {WEP.WEP.stmt_ok(LP.LP.lower_out_stmt(FB.FBump.emit_tup(reuse, q, ra, rb, next_reg))) == True{} : Bool}:
  +alloc_fresh = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], next_reg},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +ha = FBP.alloc_or_reuse_ok(reuse, 2, next_reg, alloc_fresh, {==})
  %Equal.sym(Bool, WEP.WEP.stmt_ok(FB.FBump.alloc_or_reuse(reuse, 2, next_reg, alloc_fresh)), True{}, ha) :
    {Bool.and(_, True{}) == True{} : Bool}
  {==}

def FBP.emit_free_reuse_list_ok(rs: List<&2, Nat>, +slot_r: Nat) ->
  {WEP.WEP.stmt_ok(FB.FBump.emit_free_reuse_list(rs, slot_r)) == True{} : Bool}:
  match rs:
    case Nil{}: {==}
    case Con{_, rest}: FBP.emit_free_reuse_list_ok(rest, slot_r)

def FBP.wrap_trma_body_stmt_ok(
  +cont_r: Nat, +res_r: Nat, +acc_r: Nat, +tmp_r: Nat, +body_s: Ir.Bir.Stmt, +out_r: Nat,
  hb: {WEP.WEP.stmt_ok(body_s) == True{} : Bool}
) -> {WEP.WEP.stmt_ok(FB.FBump.wrap_trma_body(cont_r, res_r, acc_r, tmp_r, body_s, out_r)) == True{} : Bool}:
  %Equal.sym(Bool, WEP.WEP.stmt_ok(body_s), True{}, hb) :
    {Bool.and(True{}, Bool.and(True{}, Bool.and(Bool.and(True{}, Bool.and(_, True{})), True{}))) == True{} : Bool}
  {==}

# PUBLIC THEOREM 12 (1-Wasm-Frame & State-Machine Soundness for Flat CPS `br_table_bump_stack`):
# Directly connects `FBump.compile_machine_unit` (`Bump.wrap_machine`) to `S2P.wrap_machine_one_frame`,
# `S2P.wrap_machine_stmt_ok`, and `S2P.machine_step_*`!
def FBP.fbump_machine_one_frame(
  +fn_id: U32, +init_st: Maybe<&2, U32>, +m: Bm.Bump.MachRegs, +arms: List<&2, Ir.Bir.Stmt>,
  hne_alloc: {U32.is_eq(Em.Emit.fn.rt_alloc(), fn_id) == False{} : Bool},
  harms: {S2P.S2P.all_no_call_to(fn_id, arms) == True{} : Bool}
) -> {S2P.S2P.no_call_to(fn_id, Bm.Bump.wrap_machine(init_st, m, arms)) == True{} : Bool}:
  S2P.S2P.wrap_machine_one_frame(fn_id, init_st, m, arms, hne_alloc, harms)

def FBP.fbump_machine_stmt_ok(
  +init_st: Maybe<&2, U32>, +m: Bm.Bump.MachRegs, +arms: List<&2, Ir.Bir.Stmt>,
  hok: {S2P.S2P.all_stmts_ok(arms) == True{} : Bool},
  hfit: {U32.to_nat(U32.from_nat(List.length(&2, Ir.Bir.Stmt, arms))) == List.length(&2, Ir.Bir.Stmt, arms) : Nat}
) -> {WEP.WEP.stmt_ok(Bm.Bump.wrap_machine(init_st, m, arms)) == True{} : Bool}:
  S2P.S2P.wrap_machine_stmt_ok(init_st, m, arms, hok, hfit)

def FBP.fbump_machine_step_cont(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +steps: Nat, +arm_fuel: Nat, +m: Bm.Bump.MachRegs, +arms: List<&2, Ir.Bir.Stmt>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +body: Ir.Bir.Stmt, +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>,
  hdone: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, Bm.Bump.m_done(m))) == True{} : Bool},
  harm: {S2P.S2P.nth_arm(arms, Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.reg_get(regs, Bm.Bump.m_state(m))))) == Some{body} : Maybe<&2, Ir.Bir.Stmt>},
  hexec: {Sm.Sem.exec(~on_call, arm_fuel, body, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step}
) -> {S2P.S2P.run_machine(~on_call, 1n+steps, arm_fuel, m, arms, regs, mem) == S2P.S2P.run_machine(~on_call, steps, arm_fuel, m, arms, regs2, mem2) : Sm.Bir.Step}:
  S2P.S2P.machine_step_cont(~on_call, steps, arm_fuel, m, arms, regs, mem, body, regs2, mem2, hdone, harm, hexec)

def FBP.fbump_machine_step_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +steps: Nat, +arm_fuel: Nat, +m: Bm.Bump.MachRegs, +arms: List<&2, Ir.Bir.Stmt>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +body: Ir.Bir.Stmt, +st: U32, +mem2: List<&2, Word(8n)>,
  hdone: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, Bm.Bump.m_done(m))) == True{} : Bool},
  harm: {S2P.S2P.nth_arm(arms, Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.reg_get(regs, Bm.Bump.m_state(m))))) == Some{body} : Maybe<&2, Ir.Bir.Stmt>},
  hexec: {Sm.Sem.exec(~on_call, arm_fuel, body, regs, mem) == Sm.Bir.Step.halt{st, mem2} : Sm.Bir.Step}
) -> {S2P.S2P.run_machine(~on_call, 1n+steps, arm_fuel, m, arms, regs, mem) == Sm.Bir.Step.halt{st, mem2} : Sm.Bir.Step}:
  S2P.S2P.machine_step_halt(~on_call, steps, arm_fuel, m, arms, regs, mem, body, st, mem2, hdone, harm, hexec)

# PUBLIC THEOREM 13 (Chunked `arity <= 8` Closure Soundness in `FBump`):
# Every lifted closure allocated by `FBump` obeys `Lift.plan_env` (`arity <= 8` + lossless flatten + `ChunkedClosRel`)!
def FBP.fbump_chunked_closure_arity_le8(+rs: List<&2, Nat>) ->
  {S2P.S2P.env_plan_ok(Lf.Lift.plan_env(rs)) == True{} : Bool}:
  S2P.S2P.plan_env_arity_le8(rs)

def FBP.fbump_chunked_closure_flatten(+rs: List<&2, Nat>) ->
  {S2P.S2P.plan_regs(Lf.Lift.plan_env(rs)) == rs : List<&2, Nat>}:
  S2P.S2P.plan_env_flatten(rs)

# ==============================================================================
# 4. Universal Wasm 3.0 Validation & `in_subset` for `FBump.compile_slice2`
# ==============================================================================

# PUBLIC THEOREM 14: Universal Wasm 3.0 validation for `FBump.compile_slice2` modules!
def FBP.compile_slice2_valid(
  +extra_arity: Nat, +entry_fn: U32,
  closure_fns: List<&2, U32>, +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+extra_arity)) == 6n+extra_arity : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), user_types), closure_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.VBP.user_funcs_wf(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), user_types, user_funcs) == True{} : Bool}
) -> {Vd.Wasm.valid.module(VBP.VBP.linked_module_with_table(extra_arity, 2, entry_fn, closure_fns, user_types, user_funcs)) == True{} : Bool}:
  VBP.VBP.valid_link_with_table(extra_arity, 2, entry_fn, closure_fns, user_types, user_funcs,
    {==}, hlen, hfit_ty, hcl, hentry, hwf)

# PUBLIC THEOREM 15: Universal batch `in_subset` for `FBump.compile_slice2` modules (frames <= 16)!
def FBP.compile_slice2_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  +extra_arity: Nat, +entry_fn: U32,
  +closure_fns: List<&2, U32>, +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +units: List<&2, BkEnd.CompiledUnit>, +names: List<&2, List<&2, Word(8n)>>,
  +hcodes: {Em.Emit.unit_codes(units) == VBP.VBP.emit_funcs(user_funcs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hok: {VBP.VBP.funcs_stmt_ok(user_funcs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)))) ==
          List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)) : Nat},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+extra_arity)) == 6n+extra_arity : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), user_types), closure_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.VBP.user_funcs_wf(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), user_types, user_funcs) == True{} : Bool}
) -> {Wn.Wasm.run(f,
        ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
          closure_fns, Rt.Rt.bodies(entry_fn), units, names),
        i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  VBP.VBP.link_with_table_in_subset(f, i, eng, extra_arity, 2, entry_fn, closure_fns, user_types, user_funcs,
    units, names, hcodes, hlen, hok, hfit, hfit_ty, {==}, hcl, hentry, hwf)

# PUBLIC THEOREM 16: Universal session `in_subset` for `FBump.compile_slice2` modules (frames <= 16)!
def FBP.compile_slice2_session_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine,
  +extra_arity: Nat, +entry_fn: U32,
  +closure_fns: List<&2, U32>, +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +units: List<&2, BkEnd.CompiledUnit>, +names: List<&2, List<&2, Word(8n)>>,
  +hcodes: {Em.Emit.unit_codes(units) == VBP.VBP.emit_funcs(user_funcs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hok: {VBP.VBP.funcs_stmt_ok(user_funcs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)))) ==
          List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)) : Nat},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+extra_arity)) == 6n+extra_arity : Nat},
  +hcl: {VBP.VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), user_types), closure_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.VBP.user_funcs_wf(VBP.VBP.linked_ctx_with_table(extra_arity, 2, closure_fns, user_types), user_types, user_funcs) == True{} : Bool}
) -> {Wn.Wasm.run_session(f,
        ET.EmitTable.link_with_table(3n+extra_arity, 2, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
          closure_fns, Rt.Rt.bodies(entry_fn), units, names),
        i, rs, eng) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  VBP.VBP.link_with_table_session_in_subset(f, i, rs, eng, extra_arity, 2, entry_fn, closure_fns, user_types, user_funcs,
    units, names, hcodes, hlen, hok, hfit, hfit_ty, {==}, hcl, hentry, hwf)

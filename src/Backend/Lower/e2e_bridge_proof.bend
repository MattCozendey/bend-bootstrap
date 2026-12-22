import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/shared/memory.bend as Mm
import ../../Wasm/shared/decode.bend as Dc
import ../../Wasm/shared/exec.bend as Ex
import ../../Wasm/impl.bend as Wm
import ../Value/impl.bend as Vl
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/proof.bend as WEP
import ../WasmEmit/sim_proof.bend as Sim
import ./impl.bend as Lo
import ./proof.bend as LP
import ./session_proof.bend as LSP

# Backend.Lower.E2EBridgeProof
# ============================
#
# End-to-end 3-layer bridge composing all verified native-backend layers into a
# single Lean-4-checked theorem chain:
#   - Layer A1 (`WasmEmit/proof.bend`, `Lower/session_proof.bend`):
#       `Emit.stmt` / `Emit.func_body` -> `Wasm.decode.expr` / `Wasm.decode.code`
#   - Layer A2 (`WasmEmit/sim_proof.bend`):
#       `Sim.ast_stmt` -> multi-step `Wasm.step` / `Wasm.call.go` <-> `Bir.Sem.exec`
#   - Layer B (`Lower/proof.bend`):
#       `Lower.go` -> `Bir.Sem.exec` <-> Bend2 `Eval` under `LP.ValRel`
#
# Sections:
#   1. Layer A1 <-> Layer A2 AST equivalence (`E2E.ast_stmt_eq_spec`,
#      `E2E.ast_stmt_eq_decode`, `E2E.func_body_eq_decode`,
#      `E2E.batch_entry_ast_eq_decode`)
#   2. Binary-to-Semantics simulation (`E2E.emit_stmt_exec_sim`,
#      `E2E.emit_call_sim`, `E2E.emit_func_body_call_sim`,
#      `E2E.ret_wrap_func_call_sim`)
#   3. Full Bend2 Term -> Lower -> WasmEmit -> Wasm.decode -> Wasm.step -> Eval
#      bridge (`E2E.lower_term_wasm_sim`, `E2E.lower_term_wasm_func_sim`, and
#      concrete theorems for `Var`, `Lab`, `Rfl`, `Let` Q0/Q1/Q2, `Min`, `Rwt`,
#      `Mat` hit/Efq, and `Prj` live/Q0).

# ==============================================================================
# 0. Logic, Tuple & Register Utilities
# ==============================================================================

def E2E.bool_and_intro(a: Bool, b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) ->
  {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def E2E.use2(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  (a, b) = p
  k(a, b)

def E2E.use3(-A: Type, -B: Type, -C: Type, -R: Type, p: A & B & C, k: A -> B -> C -> R) -> R:
  (a, (b, c)) = p
  k(a, b, c)

def E2E.use4(-A: Type, -B: Type, -C: Type, -D: Type, -R: Type, p: A & B & C & D, k: A -> B -> C -> D -> R) -> R:
  (a, (b, (c, d))) = p
  k(a, b, c, d)

def E2E.lt_reg_set_len(regs: List<&2, Word(64n)>, r: Nat, +v: Word(64n)) ->
  {Nat.is_lt(r, List.length(&2, Word(64n), Sm.Sem.reg_set(regs, r, v))) == True{} : Bool}:
  match regs r:
    case Nil{} 0n: {==}
    case Nil{} 1n+j: E2E.lt_reg_set_len(Nil{}, j, v)
    case Con{_, _} 0n: {==}
    case Con{_, rest} 1n+j: E2E.lt_reg_set_len(rest, j, v)

def E2E.call_sim_with_rest(
  +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>, +pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +rem: Nat, +n: Nat, +cs: List<&2, Nat>, res: Sm.Bir.Step,
  m: Sim.Sim.StmtMatch(fx, rest_instrs, Nil{}, Nil{}, pages, max, f0, s0, res)
) -> Sim.Sim.CallMatch(fx, pages, max, f0, s0, rem, n, cs, res):
  match res:
    case Sm.Bir.Step.ret{+val, _}:
      (+k, (+s2, (bytes2, (hrun, (hm, ha))))) = m
      (k, (s2, (bytes2, (Sim.Sim.run_to_call_done(k, rem, n, fx, f0, s0, cs, [Sx.Wasm.Value.i64{val}], s2, hrun), (hm, ha)))))
    case Sm.Bir.Step.halt{_, _}:
      (+k, (+s2, (bytes2, (hrun, (hm, (hg, ha)))))) = m
      (k, (s2, (bytes2, (Sim.Sim.run_to_call_done(k, rem, n, fx, f0, s0, cs, [Sx.Wasm.Value.i64{Word.zero(64n)}], s2, hrun), (hm, (hg, ha))))))
    case Sm.Bir.Step.cont{_, _}:
      Unit{}
    case Sm.Bir.Step.trap{}:
      Unit{}
    case Sm.Bir.Step.not_done{}:
      Unit{}

# ==============================================================================
# 1. Layer A1 <-> Layer A2 AST Equivalence (`Sim.ast_* == WEP.spec_*`)
# ==============================================================================

# Structural predicate selecting the Bir.Stmt fragment whose AST is compiled
# identically by `Sim.ast_stmt` and `WEP.spec_stmt` (covers all of `Sim.stmt_sim`
# plus `mem_copy` and `call`).
def E2E.ast_ok(s: Ir.Bir.Stmt) -> Bool:
  match s:
    case Ir.Bir.Stmt.nop{}: True{}
    case Ir.Bir.Stmt.seq{a, b}: E2E.ast_ok(a) && E2E.ast_ok(b)
    case Ir.Bir.Stmt.set{_, _}: True{}
    case Ir.Bir.Stmt.store64{_, _, _}: True{}
    case Ir.Bir.Stmt.store32{_, _, _}: True{}
    case Ir.Bir.Stmt.mem_copy{_, _, _}: True{}
    case Ir.Bir.Stmt.if{_, yes, no}: E2E.ast_ok(yes) && E2E.ast_ok(no)
    case Ir.Bir.Stmt.while{_, body}: E2E.ast_ok(body)
    case Ir.Bir.Stmt.call{_, _, _}: True{}
    case Ir.Bir.Stmt.ret{_}: True{}
    case Ir.Bir.Stmt.halt{_}: True{}
    case Ir.Bir.Stmt.switch{_, _, _, _}: False{}
    case Ir.Bir.Stmt.arm{_, _, _}: False{}
    case Ir.Bir.Stmt.call_ref{_, _, _, _}: False{}

# Every Bir.Op compiles to the identical Wasm instruction list in Layer A1 and A2.
def E2E.ast_op_eq_spec(op: Ir.Bir.Op) ->
  {Sim.Sim.ast_op(op) == WEP.WEP.spec_op(op) : List<&2, Sx.Wasm.Instr>}:
  match op:
    case Ir.Bir.Op.add{}: {==}
    case Ir.Bir.Op.sub{}: {==}
    case Ir.Bir.Op.mul{}: {==}
    case Ir.Bir.Op.and{}: {==}
    case Ir.Bir.Op.or{}: {==}
    case Ir.Bir.Op.xor{}: {==}
    case Ir.Bir.Op.shl{}: {==}
    case Ir.Bir.Op.shr_u{}: {==}
    case Ir.Bir.Op.eq{}: {==}
    case Ir.Bir.Op.ne{}: {==}
    case Ir.Bir.Op.lt_u{}: {==}
    case Ir.Bir.Op.le_u{}: {==}
    case Ir.Bir.Op.gt_u{}: {==}
    case Ir.Bir.Op.ge_u{}: {==}

# Every Bir.Expr compiles to the identical Wasm instruction list in Layer A1 and A2.
def E2E.ast_expr_eq_spec(e: Ir.Bir.Expr) ->
  {Sim.Sim.ast_expr(e) == WEP.WEP.spec_expr(e) : List<&2, Sx.Wasm.Instr>}:
  match e:
    case Ir.Bir.Expr.const64{_}:
      {==}
    case Ir.Bir.Expr.get{_}:
      {==}
    case Ir.Bir.Expr.op{+op, +a, +b}:
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(a), WEP.WEP.spec_expr(a), E2E.ast_expr_eq_spec(a)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(b), Sim.Sim.ast_op(op))) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op))) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(b), WEP.WEP.spec_expr(b), E2E.ast_expr_eq_spec(b)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.ast_op(op))) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op))) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_op(op), WEP.WEP.spec_op(op), E2E.ast_op_eq_spec(op)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(b), _)) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op))) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Expr.eqz{+a}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs, [Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, WEP.WEP.i64_extend_i32_u()]),
        Sim.Sim.ast_expr(a), WEP.WEP.spec_expr(a), E2E.ast_expr_eq_spec(a))
    case Ir.Bir.Expr.load64{+addr, +off}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs,
          [WEP.WEP.i32_wrap_i64(),
           Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}]),
        Sim.Sim.ast_expr(addr), WEP.WEP.spec_expr(addr), E2E.ast_expr_eq_spec(addr))
    case Ir.Bir.Expr.load32{+addr, +off}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs,
          [WEP.WEP.i32_wrap_i64(),
           Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}]),
        Sim.Sim.ast_expr(addr), WEP.WEP.spec_expr(addr), E2E.ast_expr_eq_spec(addr))
    case Ir.Bir.Expr.simd_eq{+a, +b, +len}:
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(a), WEP.WEP.spec_expr(a), E2E.ast_expr_eq_spec(a)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(b),
           Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b),
           WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(b), WEP.WEP.spec_expr(b), E2E.ast_expr_eq_spec(b)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Sim.Sim.cat(Sx.Wasm.Instr, _,
           Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b),
           WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(len), WEP.WEP.spec_expr(len), E2E.ast_expr_eq_spec(len)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(b),
           Sim.Sim.cat(Sx.Wasm.Instr, _, [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b),
           WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Expr.hash64{+ptr, +len}:
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(ptr), WEP.WEP.spec_expr(ptr), E2E.ast_expr_eq_spec(ptr)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_hash64()}])) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(ptr), WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_hash64()}])) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(len), WEP.WEP.spec_expr(len), E2E.ast_expr_eq_spec(len)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(ptr), Sim.Sim.cat(Sx.Wasm.Instr, _, [Sx.Wasm.Instr.call{Em.Emit.fn.rt_hash64()}])) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(ptr), WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_hash64()}])) : List<&2, Sx.Wasm.Instr>}
      {==}

def E2E.ast_exprs_eq_spec(es: List<&2, Ir.Bir.Expr>) ->
  {Sim.Sim.ast_exprs(es) == WEP.WEP.spec_exprs(es) : List<&2, Sx.Wasm.Instr>}:
  match es:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(h), WEP.WEP.spec_expr(h), E2E.ast_expr_eq_spec(h)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.ast_exprs(t)) == WEP.WEP.ic(WEP.WEP.spec_expr(h), WEP.WEP.spec_exprs(t)) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_exprs(t), WEP.WEP.spec_exprs(t), E2E.ast_exprs_eq_spec(t)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(h), _) == WEP.WEP.ic(WEP.WEP.spec_expr(h), WEP.WEP.spec_exprs(t)) : List<&2, Sx.Wasm.Instr>}
      {==}

# Every `E2E.ast_ok` Bir.Stmt compiles to the identical Wasm AST in `Sim.ast_stmt` and `WEP.spec_stmt`.
def E2E.ast_stmt_eq_spec(s: Ir.Bir.Stmt, +hok: {E2E.ast_ok(s) == True{} : Bool}) ->
  {Sim.Sim.ast_stmt(s) == WEP.WEP.spec_stmt(s) : List<&2, Sx.Wasm.Instr>}:
  match s:
    case Ir.Bir.Stmt.nop{}:
      {==}
    case Ir.Bir.Stmt.seq{+a, +b}:
      +ha = Sim.Sim.and_l(E2E.ast_ok(a), E2E.ast_ok(b), hok)
      +hb = Sim.Sim.and_r(E2E.ast_ok(a), E2E.ast_ok(b), hok)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_stmt(a), WEP.WEP.spec_stmt(a), E2E.ast_stmt_eq_spec(a, ha)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.ast_stmt(b)) == WEP.WEP.ic(WEP.WEP.spec_stmt(a), WEP.WEP.spec_stmt(b)) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_stmt(b), WEP.WEP.spec_stmt(b), E2E.ast_stmt_eq_spec(b, hb)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_stmt(a), _) == WEP.WEP.ic(WEP.WEP.spec_stmt(a), WEP.WEP.spec_stmt(b)) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.set{+r, +val}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs, [Sx.Wasm.Instr.local_set{U32.from_nat(r)}]),
        Sim.Sim.ast_expr(val), WEP.WEP.spec_expr(val), E2E.ast_expr_eq_spec(val))
    case Ir.Bir.Stmt.store64{+addr, +off, +val}:
      +tail = {[Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}] : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(addr), WEP.WEP.spec_expr(addr), E2E.ast_expr_eq_spec(addr)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Con{WEP.WEP.i32_wrap_i64(), Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail)}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), WEP.WEP.ic(WEP.WEP.spec_expr(val), tail)}) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(val), WEP.WEP.spec_expr(val), E2E.ast_expr_eq_spec(val)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), Sim.Sim.cat(Sx.Wasm.Instr, _, tail)}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), WEP.WEP.ic(WEP.WEP.spec_expr(val), tail)}) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.store32{+addr, +off, +val}:
      +tail = {[Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}] : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(addr), WEP.WEP.spec_expr(addr), E2E.ast_expr_eq_spec(addr)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Con{WEP.WEP.i32_wrap_i64(), Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail)}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), WEP.WEP.ic(WEP.WEP.spec_expr(val), tail)}) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(val), WEP.WEP.spec_expr(val), E2E.ast_expr_eq_spec(val)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), Sim.Sim.cat(Sx.Wasm.Instr, _, tail)}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), WEP.WEP.ic(WEP.WEP.spec_expr(val), tail)}) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.mem_copy{+dst, +src, +len}:
      +tail = {[WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.memory_copy{0, 0}] : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(dst), WEP.WEP.spec_expr(dst), E2E.ast_expr_eq_spec(dst)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Con{WEP.WEP.i32_wrap_i64(),
           Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(src), Con{WEP.WEP.i32_wrap_i64(),
             Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), tail)})}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(dst), Con{WEP.WEP.i32_wrap_i64(),
           WEP.WEP.ic(WEP.WEP.spec_expr(src), Con{WEP.WEP.i32_wrap_i64(),
             WEP.WEP.ic(WEP.WEP.spec_expr(len), tail)})}) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(src), WEP.WEP.spec_expr(src), E2E.ast_expr_eq_spec(src)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(dst), Con{WEP.WEP.i32_wrap_i64(),
           Sim.Sim.cat(Sx.Wasm.Instr, _, Con{WEP.WEP.i32_wrap_i64(),
             Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), tail)})}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(dst), Con{WEP.WEP.i32_wrap_i64(),
           WEP.WEP.ic(WEP.WEP.spec_expr(src), Con{WEP.WEP.i32_wrap_i64(),
             WEP.WEP.ic(WEP.WEP.spec_expr(len), tail)})}) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(len), WEP.WEP.spec_expr(len), E2E.ast_expr_eq_spec(len)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(dst), Con{WEP.WEP.i32_wrap_i64(),
           Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(src), Con{WEP.WEP.i32_wrap_i64(),
             Sim.Sim.cat(Sx.Wasm.Instr, _, tail)})}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(dst), Con{WEP.WEP.i32_wrap_i64(),
           WEP.WEP.ic(WEP.WEP.spec_expr(src), Con{WEP.WEP.i32_wrap_i64(),
             WEP.WEP.ic(WEP.WEP.spec_expr(len), tail)})}) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.if{+cond, +yes, +no}:
      +hy = Sim.Sim.and_l(E2E.ast_ok(yes), E2E.ast_ok(no), hok)
      +hn = Sim.Sim.and_r(E2E.ast_ok(yes), E2E.ast_ok(no), hok)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(cond), WEP.WEP.spec_expr(cond), E2E.ast_expr_eq_spec(cond)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, Sim.Sim.ast_stmt(yes), Sim.Sim.ast_stmt(no)}]) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(cond), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt(yes), WEP.WEP.spec_stmt(no)}]) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_stmt(yes), WEP.WEP.spec_stmt(yes), E2E.ast_stmt_eq_spec(yes, hy)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(cond), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, _, Sim.Sim.ast_stmt(no)}]) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(cond), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt(yes), WEP.WEP.spec_stmt(no)}]) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_stmt(no), WEP.WEP.spec_stmt(no), E2E.ast_stmt_eq_spec(no, hn)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(cond), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt(yes), _}]) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(cond), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt(yes), WEP.WEP.spec_stmt(no)}]) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.while{+cond, +body}:
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(cond), WEP.WEP.spec_expr(cond), E2E.ast_expr_eq_spec(cond)) :
        {[Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{},
           [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{},
              Sim.Sim.cat(Sx.Wasm.Instr, _, Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Con{Sx.Wasm.Instr.br_if{1},
                Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_stmt(body), [Sx.Wasm.Instr.br{0}])}})}]}] ==
         WEP.WEP.spec_stmt(Ir.Bir.Stmt.while{cond, body}) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_stmt(body), WEP.WEP.spec_stmt(body), E2E.ast_stmt_eq_spec(body, hok)) :
        {[Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{},
           [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{},
              Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(cond), Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Con{Sx.Wasm.Instr.br_if{1},
                Sim.Sim.cat(Sx.Wasm.Instr, _, [Sx.Wasm.Instr.br{0}])}})}]}] ==
         WEP.WEP.spec_stmt(Ir.Bir.Stmt.while{cond, body}) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.call{+fn_idx, +args, +dst}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs, [Sx.Wasm.Instr.call{fn_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}]),
        Sim.Sim.ast_exprs(args), WEP.WEP.spec_exprs(args), E2E.ast_exprs_eq_spec(args))
    case Ir.Bir.Stmt.ret{+val}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs, [Sx.Wasm.Instr.return{}]),
        Sim.Sim.ast_expr(val), WEP.WEP.spec_expr(val), E2E.ast_expr_eq_spec(val))
    case Ir.Bir.Stmt.halt{_}:
      {==}
    case Ir.Bir.Stmt.switch{sc, arms, cnt, fb}:
      Sim.Sim.ft({Sim.Sim.ast_stmt(Ir.Bir.Stmt.switch{sc, arms, cnt, fb}) == WEP.WEP.spec_stmt(Ir.Bir.Stmt.switch{sc, arms, cnt, fb}) : List<&2, Sx.Wasm.Instr>}, hok)
    case Ir.Bir.Stmt.arm{bd, nx, dp}:
      Sim.Sim.ft({Sim.Sim.ast_stmt(Ir.Bir.Stmt.arm{bd, nx, dp}) == WEP.WEP.spec_stmt(Ir.Bir.Stmt.arm{bd, nx, dp}) : List<&2, Sx.Wasm.Instr>}, hok)
    case Ir.Bir.Stmt.call_ref{fr, ti, args, dst}:
      Sim.Sim.ft({Sim.Sim.ast_stmt(Ir.Bir.Stmt.call_ref{fr, ti, args, dst}) == WEP.WEP.spec_stmt(Ir.Bir.Stmt.call_ref{fr, ti, args, dst}) : List<&2, Sx.Wasm.Instr>}, hok)

# Theorem 1: Decoding `Emit.stmt(s) ++ [0x0B] ++ rest` via `Wasm.decode.expr`
# (i.e. `Wasm.decode.instrs.go(..., Nil{}, Nil{})`) yields exact `Sim.ast_stmt(s)`!
def E2E.ast_stmt_eq_decode(
  +s: Ir.Bir.Stmt, +rest: List<&2, Word(8n)>,
  +hwep: {WEP.WEP.stmt_ok(s) == True{} : Bool},
  +hast: {E2E.ast_ok(s) == True{} : Bool}
) ->
  {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(s)),
     List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest})) ==
   Some{Dc.Wasm.Decoded{Sim.Sim.ast_stmt(s), rest}}
     : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
    Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(s)),
      List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest})),
    Some{Dc.Wasm.Decoded{WEP.WEP.spec_stmt(s), rest}},
    Some{Dc.Wasm.Decoded{Sim.Sim.ast_stmt(s), rest}},
    WEP.WEP.stmt_round(s, rest, hwep),
    Equal.cong(List<&2, Sx.Wasm.Instr>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
      xs => Some{Dc.Wasm.Decoded{xs, rest}},
      WEP.WEP.spec_stmt(s), Sim.Sim.ast_stmt(s),
      Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_stmt(s), WEP.WEP.spec_stmt(s), E2E.ast_stmt_eq_spec(s, hast))))

# Function-body decode bridge: `Wasm.decode.code` on `Emit.func_body` produces
# `Wasm.Code{spec_locals(locals), Sim.ast_stmt(body) ++ [i64.const 0]}`.
def E2E.func_body_eq_decode(
  params: Nat, +locals: Nat, +body: Ir.Bir.Stmt, origin: U32, +rest: List<&2, Word(8n)>,
  +hwep: {WEP.WEP.stmt_ok(body) == True{} : Bool},
  +hast: {E2E.ast_ok(body) == True{} : Bool},
  +hfit: {U32.to_nat(Em.Emit.len(Word(8n), WEP.WEP.func_inner_bytes(locals, body))) ==
    List.length(&2, Word(8n), WEP.WEP.func_inner_bytes(locals, body)) : Nat}
) ->
  {Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)),
     List.append(&2, Word(8n), Em.Emit.func_body(Ir.Bir.Func{params, locals, body, origin}), rest)) ==
   Some{Dc.Wasm.Decoded{
     Dc.Wasm.Code{WEP.WEP.spec_locals(locals),
       Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])},
     rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  Equal.trans(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
    Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)),
      List.append(&2, Word(8n), Em.Emit.func_body(Ir.Bir.Func{params, locals, body, origin}), rest)),
    Some{Dc.Wasm.Decoded{WEP.WEP.spec_func_code(locals, body), rest}},
    Some{Dc.Wasm.Decoded{
      Dc.Wasm.Code{WEP.WEP.spec_locals(locals),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])},
      rest}},
    WEP.WEP.func_body_round(params, locals, body, origin, rest, hwep, hfit),
    Equal.cong(List<&2, Sx.Wasm.Instr>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
      xs => Some{Dc.Wasm.Decoded{
        Dc.Wasm.Code{WEP.WEP.spec_locals(locals),
          Sim.Sim.cat(Sx.Wasm.Instr, xs, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])},
        rest}},
      WEP.WEP.spec_stmt(body), Sim.Sim.ast_stmt(body),
      Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_stmt(body), WEP.WEP.spec_stmt(body), E2E.ast_stmt_eq_spec(body, hast))))

# Corollary: the complete host batch entry wrapper (`LSP.batch_entry_stmt`)
# decodes directly to `Sim.ast_stmt` for EVERY `main_fn: U32`!
def E2E.batch_entry_ast_eq_decode(+main_fn: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(LSP.LSP.batch_entry_stmt(main_fn))),
     List.append(&2, Word(8n), Em.Emit.stmt(LSP.LSP.batch_entry_stmt(main_fn)), Con{Em.Emit.b(11), rest})) ==
   Some{Dc.Wasm.Decoded{Sim.Sim.ast_stmt(LSP.LSP.batch_entry_stmt(main_fn)), rest}}
     : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  E2E.ast_stmt_eq_decode(LSP.LSP.batch_entry_stmt(main_fn), rest, LSP.LSP.batch_entry_ok(main_fn), {==})

# ==============================================================================
# 2. Binary-to-Semantics Simulation (`Emit` -> `Wasm.decode` -> `Wasm.step`/`call`)
# ==============================================================================

# Theorem 2a: Given ANY `s: Bir.Stmt` with `WEP.stmt_ok(s)`, `E2E.ast_ok(s)`, and
# `Sim.stmt_ok(~on_call, fuel, s, regs, mem, pages)`, decoding `Emit.stmt(s)` via
# `Wasm.decode.expr` yields `instrs` whose multi-step `Wasm.step` (`Sim.run`)
# execution matches `Sem.exec(~on_call, fuel, s, regs, mem)` with exact
# `Sim.MemAgree`, memory 0, and global-3 status.
def E2E.emit_stmt_exec_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +s: Ir.Bir.Stmt, +rest_bytes: List<&2, Word(8n)>,
  +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hwep: {WEP.WEP.stmt_ok(s) == True{} : Bool},
  +hast: {E2E.ast_ok(s) == True{} : Bool},
  +hsim: {Sim.Sim.stmt_ok(~on_call, fuel, s, regs, mem, pages) == True{} : Bool}
) ->
  &instrs:List<&2, Sx.Wasm.Instr> ->
    {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(s)),
       List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest_bytes})) ==
     Some{Dc.Wasm.Decoded{instrs, rest_bytes}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>} &
    Sim.Sim.StmtMatch(fx, rest_instrs, labels, stack, pages, max,
      Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, instrs, rest_instrs), labels, 1n, stack, Sim.Sim.locals_of(regs)},
      st, Sm.Sem.exec(~on_call, fuel, s, regs, mem)):
  (Sim.Sim.ast_stmt(s),
   (E2E.ast_stmt_eq_decode(s, rest_bytes, hwep, hast),
    Sim.Sim.stmt_sim(~on_call, fuel, s, fx, rest_instrs, labels, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hsim)))

# Theorem 2b: Binary-to-`Wasm.call.go` simulation for returning & halting statements.
def E2E.emit_call_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +s: Ir.Bir.Stmt, +rest_bytes: List<&2, Word(8n)>,
  +fx: Ex.Wasm.Fixed, +rem: Nat, +n: Nat, +cs: List<&2, Nat>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hwep: {WEP.WEP.stmt_ok(s) == True{} : Bool},
  +hast: {E2E.ast_ok(s) == True{} : Bool},
  +hsim: {Sim.Sim.stmt_ok(~on_call, fuel, s, regs, mem, pages) == True{} : Bool}
) ->
  &instrs:List<&2, Sx.Wasm.Instr> ->
    {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(s)),
       List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest_bytes})) ==
     Some{Dc.Wasm.Decoded{instrs, rest_bytes}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>} &
    Sim.Sim.CallMatch(fx, pages, max,
      Ex.Wasm.Frame{instrs, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, rem, n, cs,
      Sm.Sem.exec(~on_call, fuel, s, regs, mem)):
  (Sim.Sim.ast_stmt(s),
   (E2E.ast_stmt_eq_decode(s, rest_bytes, hwep, hast),
    Sim.Sim.call_sim(~on_call, fuel, s, fx, rem, n, cs, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hsim)))

# Theorem 2c: Complete Wasm 3.0 function-body decode (`Wasm.decode.code`) ->
# `Wasm.call.go` execution simulation for ANY `Bir.Func{params, locals, body, origin}`.
def E2E.emit_func_body_call_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, params: Nat, +locals: Nat, +body: Ir.Bir.Stmt, origin: U32, +rest_bytes: List<&2, Word(8n)>,
  +fx: Ex.Wasm.Fixed, +rem: Nat, +n: Nat, +cs: List<&2, Nat>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hwep: {WEP.WEP.stmt_ok(body) == True{} : Bool},
  +hast: {E2E.ast_ok(body) == True{} : Bool},
  +hfit: {U32.to_nat(Em.Emit.len(Word(8n), WEP.WEP.func_inner_bytes(locals, body))) ==
    List.length(&2, Word(8n), WEP.WEP.func_inner_bytes(locals, body)) : Nat},
  +hsim: {Sim.Sim.stmt_ok(~on_call, fuel, body, regs, mem, pages) == True{} : Bool}
) ->
  &code_body:List<&2, Sx.Wasm.Instr> ->
    {Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)),
       List.append(&2, Word(8n), Em.Emit.func_body(Ir.Bir.Func{params, locals, body, origin}), rest_bytes)) ==
     Some{Dc.Wasm.Decoded{Dc.Wasm.Code{WEP.WEP.spec_locals(locals), code_body}, rest_bytes}}
       : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>} &
    Sim.Sim.CallMatch(fx, pages, max,
      Ex.Wasm.Frame{code_body, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, rem, n, cs,
      Sm.Sem.exec(~on_call, fuel, body, regs, mem)):
  +tail = {[Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}] : List<&2, Sx.Wasm.Instr>}
  +cb = Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_stmt(body), tail)
  m = Sim.Sim.stmt_sim(~on_call, fuel, body, fx, tail, Nil{}, Nil{}, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hsim)
  (cb,
   (E2E.func_body_eq_decode(params, locals, body, origin, rest_bytes, hwep, hast, hfit),
    E2E.call_sim_with_rest(fx, tail, pages, max,
      Ex.Wasm.Frame{cb, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, rem, n, cs,
      Sm.Sem.exec(~on_call, fuel, body, regs, mem), m)))

# Helper: lift `Sim.stmt_ok` across `seq{s, ret{get{dst}}}`.
def E2E.stmt_ok_ret_wrap(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +s: Ir.Bir.Stmt, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +pages: Word(64n),
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>,
  +hsim: {Sim.Sim.stmt_ok(~on_call, 1n+ef, s, regs, mem, pages) == True{} : Bool},
  +hex: {Sm.Sem.exec(~on_call, 1n+ef, s, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs2)) == True{} : Bool},
  +hu32: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool}
) ->
  {Sim.Sim.stmt_ok(~on_call, 2n+ef, Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}}, regs, mem, pages) == True{} : Bool}:
  %Equal.sym(Bool, Sim.Sim.stmt_ok(~on_call, 1n+ef, s, regs, mem, pages), True{}, hsim) :
    {Bool.and(_, Sim.Sim.stmt_ok.seq(Sm.Sem.exec(~on_call, 1n+ef, s, regs, mem),
       regs1 => mem1 => Sim.Sim.stmt_ok(~on_call, 1n+ef, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}, regs1, mem1, pages))) == True{} : Bool}
  %Equal.sym(Sm.Bir.Step, Sm.Sem.exec(~on_call, 1n+ef, s, regs, mem), Sm.Bir.Step.cont{regs2, mem2}, hex) :
    {Sim.Sim.stmt_ok.seq(_,
       regs1 => mem1 => Sim.Sim.stmt_ok(~on_call, 1n+ef, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}, regs1, mem1, pages)) == True{} : Bool}
  E2E.bool_and_intro(Nat.is_lt(dst, List.length(&2, Word(64n), regs2)), Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst), hlt, hu32)

# Theorem 2d: Wrapping any continuing Bir.Stmt `s` with `ret{get{dst}}` yields
# a full binary `Emit.func_body` -> `Wasm.decode.code` -> `Wasm.call.go` witness
# returning `[Wasm.Value.i64{Sem.reg_get(regs2, dst)}]`!
def E2E.ret_wrap_func_call_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, params: Nat, +locals: Nat, +s: Ir.Bir.Stmt, +dst: Nat, origin: U32, +rest_bytes: List<&2, Word(8n)>,
  +fx: Ex.Wasm.Fixed, +rem: Nat, +n: Nat, +cs: List<&2, Nat>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hwep: {WEP.WEP.stmt_ok(s) == True{} : Bool},
  +hast: {E2E.ast_ok(s) == True{} : Bool},
  +hsim: {Sim.Sim.stmt_ok(~on_call, 1n+ef, s, regs, mem, pages) == True{} : Bool},
  +hex: {Sm.Sem.exec(~on_call, 1n+ef, s, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs2)) == True{} : Bool},
  +hu32: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  +hfit: {U32.to_nat(Em.Emit.len(Word(8n), WEP.WEP.func_inner_bytes(locals, Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}}))) ==
    List.length(&2, Word(8n), WEP.WEP.func_inner_bytes(locals, Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}})) : Nat}
) ->
  &code_body:List<&2, Sx.Wasm.Instr> ->
    {Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}})),
       List.append(&2, Word(8n), Em.Emit.func_body(Ir.Bir.Func{params, locals, Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}}, origin}), rest_bytes)) ==
     Some{Dc.Wasm.Decoded{Dc.Wasm.Code{WEP.WEP.spec_locals(locals), code_body}, rest_bytes}}
       : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>} &
    (&k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
      Sim.Sim.CallDone(Wm.Wasm.call.go(Nat.add(k, rem), n, fx,
          [Ex.Wasm.Frame{code_body, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}], st, cs),
        [Sx.Wasm.Value.i64{Sm.Sem.reg_get(regs2, dst)}], s2, cs) &
      {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
      Sim.Sim.MemAgree(mem2, bytes2)):
  +s_ret = {Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}} : Ir.Bir.Stmt}
  +tail = {[Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}] : List<&2, Sx.Wasm.Instr>}
  +cb = Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_stmt(s_ret), tail)
  +hwep2 = E2E.bool_and_intro(WEP.WEP.stmt_ok(s), True{}, hwep, {==})
  +hast2 = E2E.bool_and_intro(E2E.ast_ok(s), True{}, hast, {==})
  +hsim2 = E2E.stmt_ok_ret_wrap(~on_call, ef, s, dst, regs, mem, pages, regs2, mem2, hsim, hex, hlt, hu32)
  +hex2 = LP.LP.sem_exec_seq(~on_call, 1n+ef, s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}, regs, mem, regs2, mem2,
    Sm.Bir.Step.ret{Sm.Sem.reg_get(regs2, dst), mem2}, hex, {==})
  m = Sim.Sim.stmt_sim(~on_call, 2n+ef, s_ret, fx, tail, Nil{}, Nil{}, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hsim2)
  mc = E2E.call_sim_with_rest(fx, tail, pages, max,
    Ex.Wasm.Frame{cb, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, rem, n, cs,
    Sm.Sem.exec(~on_call, 2n+ef, s_ret, regs, mem), m)
  (cb,
   (E2E.func_body_eq_decode(params, locals, s_ret, origin, rest_bytes, hwep2, hast2, hfit),
    (%hex2 :
      Sim.Sim.CallMatch(fx, pages, max,
        Ex.Wasm.Frame{cb, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, rem, n, cs, _);
     mc)))

# ==============================================================================
# 3. Full 3-Layer Bridge: Bend2 Term -> Lower -> Emit -> Decode -> Wasm.step -> Eval
# ==============================================================================

# Complete 3-layer execution & value-representation witness for a lowered term:
#   1. `Lower.go` produces `LowerOut{True, s, dst, nr, ul}`
#   2. `Wasm.decode.expr` decodes `Emit.stmt(s) ++ [0x0B] ++ rest_bytes` to `instrs`
#   3. Multi-step `Wasm.step` (`Sim.run(k, ...)`) runs `instrs ++ rest_instrs` to
#      `locals2` & store `s2` with memory 0 = `bytes2`, unchanged globals, and
#      `Sim.MemAgree(mem2, bytes2)`
#   4. Wasm local `dst` in `locals2` holds `Some{i64{v64}}` where `v64` satisfies
#      `LP.ValRel(labs, mem2, v64, eval_val)` against `Eval`!
def E2E.WasmTermSim(
  +fuel: Nat, +mode: Lo.LowerMode, +ctx: Lo.LowerCtx, +next_reg: Nat,
  +s: Ir.Bir.Stmt, +dst: Nat, +nr: Nat, +ul: Bool, +rest_bytes: List<&2, Word(8n)>,
  +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +mem2: List<&2, Word(8n)>, +eval_val: Bk.Term
) -> Type:
  {Lo.Lower.go(fuel, mode, ctx, next_reg) == Lo.LowerOut{True{}, s, dst, nr, ul} : Lo.LowerOut} &
  (&instrs:List<&2, Sx.Wasm.Instr> ->
    {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(s)),
       List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest_bytes})) ==
     Some{Dc.Wasm.Decoded{instrs, rest_bytes}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>} &
    (&k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes -> &locals2:List<&2, Sx.Wasm.Value> -> &v64:Word(64n) ->
      {Sim.Sim.run(k, fx,
         Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, instrs, rest_instrs), labels, 1n, stack, Sim.Sim.locals_of(regs)}, st) ==
       Ex.Wasm.Step.next{Ex.Wasm.Frame{rest_instrs, labels, 1n, stack, locals2}, s2} : Ex.Wasm.Step} &
      {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
      {Ex.Wasm.Store.globals(s2) == Ex.Wasm.Store.globals(st) : List<&2, Sx.Wasm.Value>} &
      Sim.Sim.MemAgree(mem2, bytes2) &
      {Ex.Wasm.at(Sx.Wasm.Value, locals2, U32.from_nat(dst)) == Some{Sx.Wasm.Value.i64{v64}} : Maybe<&2, Sx.Wasm.Value>} &
      LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, v64, eval_val)))

# Helper: pack a continuing `Sim.StmtMatch` into the inner `WasmTermSim` witness.
def E2E.pack_cont_match(
  +labs: List<&2, Lo.NameEntry>, +dst: Nat, +fx: Ex.Wasm.Fixed,
  +instrs: List<&2, Sx.Wasm.Instr>, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>, +eval_val: Bk.Term,
  m: Sim.Sim.StmtMatch(fx, rest_instrs, labels, stack, pages, max,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, instrs, rest_instrs), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, Sm.Bir.Step.cont{regs2, mem2}),
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs2)) == True{} : Bool},
  +hu32: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  hrel: LP.LP.ValRel(labs, mem2, Sm.Sem.reg_get(regs2, dst), eval_val)
) ->
  &k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes -> &locals2:List<&2, Sx.Wasm.Value> -> &v64:Word(64n) ->
    {Sim.Sim.run(k, fx,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, instrs, rest_instrs), labels, 1n, stack, Sim.Sim.locals_of(regs)}, st) ==
     Ex.Wasm.Step.next{Ex.Wasm.Frame{rest_instrs, labels, 1n, stack, locals2}, s2} : Ex.Wasm.Step} &
    {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
    {Ex.Wasm.Store.globals(s2) == Ex.Wasm.Store.globals(st) : List<&2, Sx.Wasm.Value>} &
    Sim.Sim.MemAgree(mem2, bytes2) &
    {Ex.Wasm.at(Sx.Wasm.Value, locals2, U32.from_nat(dst)) == Some{Sx.Wasm.Value.i64{v64}} : Maybe<&2, Sx.Wasm.Value>} &
    LP.LP.ValRel(labs, mem2, v64, eval_val):
  (+k, (+s2, (+bytes2, (hrun, (hm2, (hg2, ha2)))))) = m
  +hat = Sim.Sim.reg_get_ok(regs2, dst, hlt, hu32)
  (k, (s2, (bytes2, (Sim.Sim.locals_of(regs2), (Sm.Sem.reg_get(regs2, dst),
    (hrun, (hm2, (hg2, (ha2, (hat, hrel))))))))))

# Helper: pack a returning `Sim.CallMatch` with `LP.ValRel`.
def E2E.pack_func_call_rel(
  +labs: List<&2, Lo.NameEntry>, +fx: Ex.Wasm.Fixed, +code_body: List<&2, Sx.Wasm.Instr>,
  +regs: List<&2, Word(64n)>, +st: Ex.Wasm.Store, +rem: Nat, +n: Nat, +cs: List<&2, Nat>,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +v64: Word(64n), +mem2: List<&2, Word(8n)>, +eval_val: Bk.Term,
  mc: Sim.Sim.CallMatch(fx, pages, max,
        Ex.Wasm.Frame{code_body, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, rem, n, cs,
        Sm.Bir.Step.ret{v64, mem2}),
  hrel: LP.LP.ValRel(labs, mem2, v64, eval_val)
) ->
  &k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes -> &ret_v:Word(64n) ->
    Sim.Sim.CallDone(Wm.Wasm.call.go(Nat.add(k, rem), n, fx,
        [Ex.Wasm.Frame{code_body, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}], st, cs),
      [Sx.Wasm.Value.i64{ret_v}], s2, cs) &
    {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
    Sim.Sim.MemAgree(mem2, bytes2) &
    LP.LP.ValRel(labs, mem2, ret_v, eval_val):
  (+k, (+s2, (+bytes2, (hcall, (hm2, ha2))))) = mc
  (k, (s2, (bytes2, (v64, (hcall, (hm2, (ha2, hrel)))))))

# Helper: build `E2E.WasmTermSim` for any `mode` given Layer B `hlo`, `hex`, `hrel`.
def E2E.lower_mode_wasm_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +mode: Lo.LowerMode, +ctx: Lo.LowerCtx, +next_reg: Nat,
  +s: Ir.Bir.Stmt, +dst: Nat, +nr: Nat, +ul: Bool, +rest_bytes: List<&2, Word(8n)>,
  +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>, +eval_val: Bk.Term,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  hlo: {Lo.Lower.go(fuel, mode, ctx, next_reg) == Lo.LowerOut{True{}, s, dst, nr, ul} : Lo.LowerOut},
  +hex: {Sm.Sem.exec(~on_call, efuel, s, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  hrel: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, Sm.Sem.reg_get(regs2, dst), eval_val),
  +hwep: {WEP.WEP.stmt_ok(s) == True{} : Bool},
  +hast: {E2E.ast_ok(s) == True{} : Bool},
  +hsim: {Sim.Sim.stmt_ok(~on_call, efuel, s, regs, mem, pages) == True{} : Bool},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs2)) == True{} : Bool},
  +hu32: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool}
) ->
  E2E.WasmTermSim(fuel, mode, ctx, next_reg,
    s, dst, nr, ul, rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem2, eval_val):
  +instrs = Sim.Sim.ast_stmt(s)
  hdec = E2E.ast_stmt_eq_decode(s, rest_bytes, hwep, hast)
  m = Sim.Sim.stmt_sim(~on_call, efuel, s, fx, rest_instrs, labels, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hsim)
  m_cont = {(%hex :
    Sim.Sim.StmtMatch(fx, rest_instrs, labels, stack, pages, max,
      Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, instrs, rest_instrs), labels, 1n, stack, Sim.Sim.locals_of(regs)}, st, _);
    m) :
    Sim.Sim.StmtMatch(fx, rest_instrs, labels, stack, pages, max,
      Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, instrs, rest_instrs), labels, 1n, stack, Sim.Sim.locals_of(regs)},
      st, Sm.Bir.Step.cont{regs2, mem2})}
  (hlo, (instrs, (hdec, E2E.pack_cont_match(Lo.Lower.ctx_labs(ctx), dst, fx, instrs, rest_instrs, labels, stack,
    regs, st, pages, max, regs2, mem2, eval_val, m_cont, hlt, hu32, hrel))))

# Theorem 3a: Universal Master 3-Layer Bridge (`E2E.lower_term_wasm_sim`).
# Composes ANY Layer B lowering soundness proof (`Lower.go` + `Sem.exec` + `ValRel` + `Eval`)
# with Layer A1 (`WasmEmit/proof.bend`) and Layer A2 (`WasmEmit/sim_proof.bend`).
def E2E.lower_term_wasm_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +ev_steps: Nat, +ds: List<&2, Bk.Def>,
  +t: Bk.Term, +tail_pos: Bool, +ctx: Lo.LowerCtx, +next_reg: Nat,
  +s: Ir.Bir.Stmt, +dst: Nat, +nr: Nat, +ul: Bool, +rest_bytes: List<&2, Word(8n)>,
  +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>, +eval_val: Bk.Term,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  hlo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{t, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, s, dst, nr, ul} : Lo.LowerOut},
  +hex: {Sm.Sem.exec(~on_call, efuel, s, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  hev: {El.Eval.steps(ev_steps, ds, t) == Some{eval_val} : Maybe<Bk.Term>},
  hrel: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, Sm.Sem.reg_get(regs2, dst), eval_val),
  +hwep: {WEP.WEP.stmt_ok(s) == True{} : Bool},
  +hast: {E2E.ast_ok(s) == True{} : Bool},
  +hsim: {Sim.Sim.stmt_ok(~on_call, efuel, s, regs, mem, pages) == True{} : Bool},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs2)) == True{} : Bool},
  +hu32: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool}
) ->
  {El.Eval.steps(ev_steps, ds, t) == Some{eval_val} : Maybe<Bk.Term>} &
  E2E.WasmTermSim(fuel, Lo.LowerMode.expr{t, tail_pos}, ctx, next_reg,
    s, dst, nr, ul, rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem2, eval_val):
  (hev,
   E2E.lower_mode_wasm_sim(~on_call, fuel, efuel, Lo.LowerMode.expr{t, tail_pos}, ctx, next_reg,
     s, dst, nr, ul, rest_bytes, fx, rest_instrs, labels, stack, regs, mem, st, pages, max, bytes,
     regs2, mem2, eval_val, hmem0, hp, hagree, hlo, hex, hrel, hwep, hast, hsim, hlt, hu32))

# Theorem 3b: Universal Master 3-Layer Function-Body Bridge (`E2E.lower_term_wasm_func_sim`).
# Lowers Bend2 term `t` -> wraps with `ret{get{dst}}` -> emits Wasm 3.0 `func_body` ->
# decodes with `Wasm.decode.code` -> runs `Wasm.call.go` -> returns `[i64{v64}]`
# satisfying `LP.ValRel(labs, mem2, v64, eval_val)` against `Eval.steps`!
def E2E.lower_term_wasm_func_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +ef: Nat, +ev_steps: Nat, +ds: List<&2, Bk.Def>,
  +t: Bk.Term, +tail_pos: Bool, +ctx: Lo.LowerCtx, +next_reg: Nat,
  params: Nat, +locals: Nat, +s: Ir.Bir.Stmt, +dst: Nat, +nr: Nat, +ul: Bool, origin: U32, +rest_bytes: List<&2, Word(8n)>,
  +fx: Ex.Wasm.Fixed, +rem: Nat, +n: Nat, +cs: List<&2, Nat>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>, +eval_val: Bk.Term,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  hlo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{t, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, s, dst, nr, ul} : Lo.LowerOut},
  +hex: {Sm.Sem.exec(~on_call, 1n+ef, s, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  hev: {El.Eval.steps(ev_steps, ds, t) == Some{eval_val} : Maybe<Bk.Term>},
  hrel: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, Sm.Sem.reg_get(regs2, dst), eval_val),
  +hwep: {WEP.WEP.stmt_ok(s) == True{} : Bool},
  +hast: {E2E.ast_ok(s) == True{} : Bool},
  +hsim: {Sim.Sim.stmt_ok(~on_call, 1n+ef, s, regs, mem, pages) == True{} : Bool},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs2)) == True{} : Bool},
  +hu32: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  +hfit: {U32.to_nat(Em.Emit.len(Word(8n), WEP.WEP.func_inner_bytes(locals, Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}}))) ==
    List.length(&2, Word(8n), WEP.WEP.func_inner_bytes(locals, Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}})) : Nat}
) ->
  {Lo.Lower.go(fuel, Lo.LowerMode.expr{t, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, s, dst, nr, ul} : Lo.LowerOut} &
  {El.Eval.steps(ev_steps, ds, t) == Some{eval_val} : Maybe<Bk.Term>} &
  (&code_body:List<&2, Sx.Wasm.Instr> ->
    {Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}})),
       List.append(&2, Word(8n), Em.Emit.func_body(Ir.Bir.Func{params, locals, Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}}, origin}), rest_bytes)) ==
     Some{Dc.Wasm.Decoded{Dc.Wasm.Code{WEP.WEP.spec_locals(locals), code_body}, rest_bytes}}
       : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>} &
    (&k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes -> &v64:Word(64n) ->
      Sim.Sim.CallDone(Wm.Wasm.call.go(Nat.add(k, rem), n, fx,
          [Ex.Wasm.Frame{code_body, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}], st, cs),
        [Sx.Wasm.Value.i64{v64}], s2, cs) &
      {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
      Sim.Sim.MemAgree(mem2, bytes2) &
      LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, v64, eval_val))):
  +s_ret = {Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}} : Ir.Bir.Stmt}
  +tail = {[Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}] : List<&2, Sx.Wasm.Instr>}
  +cb = Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_stmt(s_ret), tail)
  +hwep2 = E2E.bool_and_intro(WEP.WEP.stmt_ok(s), True{}, hwep, {==})
  +hast2 = E2E.bool_and_intro(E2E.ast_ok(s), True{}, hast, {==})
  +hsim2 = E2E.stmt_ok_ret_wrap(~on_call, ef, s, dst, regs, mem, pages, regs2, mem2, hsim, hex, hlt, hu32)
  +hex2 = LP.LP.sem_exec_seq(~on_call, 1n+ef, s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}, regs, mem, regs2, mem2,
    Sm.Bir.Step.ret{Sm.Sem.reg_get(regs2, dst), mem2}, hex, {==})
  m = Sim.Sim.stmt_sim(~on_call, 2n+ef, s_ret, fx, tail, Nil{}, Nil{}, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hsim2)
  mc = E2E.call_sim_with_rest(fx, tail, pages, max,
    Ex.Wasm.Frame{cb, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, rem, n, cs,
    Sm.Sem.exec(~on_call, 2n+ef, s_ret, regs, mem), m)
  mc_ret = {(%hex2 :
    Sim.Sim.CallMatch(fx, pages, max,
      Ex.Wasm.Frame{cb, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, rem, n, cs, _);
    mc) :
    Sim.Sim.CallMatch(fx, pages, max,
      Ex.Wasm.Frame{cb, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, rem, n, cs,
      Sm.Bir.Step.ret{Sm.Sem.reg_get(regs2, dst), mem2})}
  (hlo, (hev, (cb,
    (E2E.func_body_eq_decode(params, locals, s_ret, origin, rest_bytes, hwep2, hast2, hfit),
     E2E.pack_func_call_rel(Lo.Lower.ctx_labs(ctx), fx, cb, regs, st, rem, n, cs, pages, max,
       Sm.Sem.reg_get(regs2, dst), mem2, eval_val, mc_ret, hrel)))))

# ------------------------------------------------------------------------------
# 3.1 Var: Lower -> Emit.stmt -> Wasm.decode -> Wasm.step -> LP.ValRel
# ------------------------------------------------------------------------------
def E2E.lower_var_wasm_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +ctx: Lo.LowerCtx, +i: Nat, +r: Nat, +tail_pos: Bool, +next_reg: Nat,
  +rest_bytes: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes, +tenv: List<&2, Bk.Term>,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +henv: {Lo.Lower.env_get(Lo.Lower.ctx_env(ctx), i) == Some{r} : Maybe<&2, Nat>},
  hrel: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem, Sm.Sem.reg_get(regs, r), El.Env.sub(tenv, i)),
  +hlt: {Nat.is_lt(r, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +hu32: {Nat.is_eq(U32.to_nat(U32.from_nat(r)), r) == True{} : Bool}
) ->
  E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Var{i}, tail_pos}, ctx, next_reg,
    Ir.Bir.Stmt.nop{}, r, next_reg, False{}, rest_bytes, fx, rest_instrs, labels, stack,
    regs, st, pages, max, mem, El.Env.sub(tenv, i)):
  E2E.use3(
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Var{i}, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, Ir.Bir.Stmt.nop{}, r, next_reg, False{}} : Lo.LowerOut},
    {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.nop{}, regs, mem) == Sm.Bir.Step.cont{regs, mem} : Sm.Bir.Step},
    LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem, Sm.Sem.reg_get(regs, r), El.Env.sub(tenv, i)),
    E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Var{i}, tail_pos}, ctx, next_reg,
      Ir.Bir.Stmt.nop{}, r, next_reg, False{}, rest_bytes, fx, rest_instrs, labels, stack,
      regs, st, pages, max, mem, El.Env.sub(tenv, i)),
    LP.LP.lower_var_sound(~on_call, fuel, efuel, ctx, i, r, tail_pos, next_reg, regs, mem, tenv, henv, hrel),
    hlo => hex => hrel2 =>
      E2E.lower_mode_wasm_sim(~on_call, 1n+fuel, 1n+efuel, Lo.LowerMode.expr{Bk.Term.Var{i}, tail_pos}, ctx, next_reg,
        Ir.Bir.Stmt.nop{}, r, next_reg, False{}, rest_bytes, fx, rest_instrs, labels, stack,
        regs, mem, st, pages, max, bytes, regs, mem, El.Env.sub(tenv, i),
        hmem0, hp, hagree, hlo, hex, hrel2, {==}, {==}, {==}, hlt, hu32))

# ------------------------------------------------------------------------------
# 3.2 Lab: Lower -> Emit.stmt -> Wasm.decode -> Wasm.step -> Eval & LP.ValRel
# ------------------------------------------------------------------------------
def E2E.lower_lab_wasm_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +ds: List<&2, Bk.Def>, +ctx: Lo.LowerCtx,
  +k_name: List<&2, Word(8n)>, +id: U32, +tail_pos: Bool, +next_reg: Nat,
  +rest_bytes: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hlook: {Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k_name) == Some{id} : Maybe<&2, U32>},
  +hlt: {Nat.is_lt(next_reg, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +hu32: {Nat.is_eq(U32.to_nat(U32.from_nat(next_reg)), next_reg) == True{} : Bool}
) ->
  {El.Eval.steps(0n, ds, Bk.Term.Lab{k_name}) == Some{Bk.Term.Lab{k_name}} : Maybe<Bk.Term>} &
  E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Lab{k_name}, tail_pos}, ctx, next_reg,
    Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_lab(id)}, next_reg, 1n+next_reg, False{},
    rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem, Bk.Term.Lab{k_name}):
  +v = Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())
  +regs2 = Sm.Sem.reg_set(regs, next_reg, v)
  +hsim = E2E.bool_and_intro(Nat.is_lt(next_reg, List.length(&2, Word(64n), regs)), Nat.is_eq(U32.to_nat(U32.from_nat(next_reg)), next_reg), hlt, hu32)
  E2E.use4(
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Lab{k_name}, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_lab(id)}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut},
    {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_lab(id)}, regs, mem) == Sm.Bir.Step.cont{regs2, mem} : Sm.Bir.Step},
    {El.Eval.steps(0n, ds, Bk.Term.Lab{k_name}) == Some{Bk.Term.Lab{k_name}} : Maybe<Bk.Term>},
    LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem, Sm.Sem.reg_get(regs2, next_reg), Bk.Term.Lab{k_name}),
    {El.Eval.steps(0n, ds, Bk.Term.Lab{k_name}) == Some{Bk.Term.Lab{k_name}} : Maybe<Bk.Term>} &
    E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Lab{k_name}, tail_pos}, ctx, next_reg,
      Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_lab(id)}, next_reg, 1n+next_reg, False{},
      rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem, Bk.Term.Lab{k_name}),
    LP.LP.lower_lab_sound(~on_call, fuel, efuel, ds, ctx, k_name, id, tail_pos, next_reg, regs, mem, hlook),
    hlo => hex => hev => hrel =>
      E2E.lower_term_wasm_sim(~on_call, 1n+fuel, 1n+efuel, 0n, ds,
        Bk.Term.Lab{k_name}, tail_pos, ctx, next_reg,
        Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_lab(id)}, next_reg, 1n+next_reg, False{},
        rest_bytes, fx, rest_instrs, labels, stack, regs, mem, st, pages, max, bytes,
        regs2, mem, Bk.Term.Lab{k_name},
        hmem0, hp, hagree, hlo, hex, hev, hrel, {==}, {==}, hsim,
        E2E.lt_reg_set_len(regs, next_reg, v), hu32))

# ------------------------------------------------------------------------------
# 3.3 Rfl: Lower -> Emit.stmt -> Wasm.decode -> Wasm.step -> Eval & LP.ValRel
# ------------------------------------------------------------------------------
def E2E.lower_rfl_wasm_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +ds: List<&2, Bk.Def>, +ctx: Lo.LowerCtx,
  +tail_pos: Bool, +next_reg: Nat,
  +rest_bytes: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hlt: {Nat.is_lt(next_reg, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +hu32: {Nat.is_eq(U32.to_nat(U32.from_nat(next_reg)), next_reg) == True{} : Bool}
) ->
  {El.Eval.steps(0n, ds, Bk.Term.Rfl{}) == Some{Bk.Term.Rfl{}} : Maybe<Bk.Term>} &
  E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Rfl{}, tail_pos}, ctx, next_reg,
    Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_rfl()}, next_reg, 1n+next_reg, False{},
    rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem, Bk.Term.Rfl{}):
  +v = Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec())
  +regs2 = Sm.Sem.reg_set(regs, next_reg, v)
  +hsim = E2E.bool_and_intro(Nat.is_lt(next_reg, List.length(&2, Word(64n), regs)), Nat.is_eq(U32.to_nat(U32.from_nat(next_reg)), next_reg), hlt, hu32)
  E2E.use4(
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Rfl{}, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_rfl()}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut},
    {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_rfl()}, regs, mem) == Sm.Bir.Step.cont{regs2, mem} : Sm.Bir.Step},
    {El.Eval.steps(0n, ds, Bk.Term.Rfl{}) == Some{Bk.Term.Rfl{}} : Maybe<Bk.Term>},
    LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem, Sm.Sem.reg_get(regs2, next_reg), Bk.Term.Rfl{}),
    {El.Eval.steps(0n, ds, Bk.Term.Rfl{}) == Some{Bk.Term.Rfl{}} : Maybe<Bk.Term>} &
    E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Rfl{}, tail_pos}, ctx, next_reg,
      Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_rfl()}, next_reg, 1n+next_reg, False{},
      rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem, Bk.Term.Rfl{}),
    LP.LP.lower_rfl_sound(~on_call, fuel, efuel, ds, ctx, tail_pos, next_reg, regs, mem),
    hlo => hex => hev => hrel =>
      E2E.lower_term_wasm_sim(~on_call, 1n+fuel, 1n+efuel, 0n, ds,
        Bk.Term.Rfl{}, tail_pos, ctx, next_reg,
        Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_rfl()}, next_reg, 1n+next_reg, False{},
        rest_bytes, fx, rest_instrs, labels, stack, regs, mem, st, pages, max, bytes,
        regs2, mem, Bk.Term.Rfl{},
        hmem0, hp, hagree, hlo, hex, hev, hrel, {==}, {==}, hsim,
        E2E.lt_reg_set_len(regs, next_reg, v), hu32))

# ------------------------------------------------------------------------------
# 3.4 Let (Q0 & Live Q1/Q2): Lower -> Emit.stmt -> Wasm.decode -> Wasm.step -> Eval
# ------------------------------------------------------------------------------
def E2E.lower_let_q0_wasm_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +ds: List<&2, Bk.Def>, +ctx: Lo.LowerCtx,
  +v: Bk.Term, +f_body: Bk.Term, +tail_pos: Bool, +next_reg: Nat,
  +rest_bytes: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +sf: Ir.Bir.Stmt, +rf: Nat, +nrf: Nat, +ulf: Bool,
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>, +res_val: Bk.Term, +ev_rest: Nat,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hf_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, Lo.Lower.ctx_push(ctx, next_reg), 1n+next_reg)
           == Lo.LowerOut{True{}, sf, rf, nrf, ulf} : Lo.LowerOut},
  +hf_ex: {Sm.Sem.exec(~on_call, 1n+efuel, sf, Sm.Sem.reg_set(regs, next_reg, Vl.Val.pack_imm(Word.zero(64n), Vl.Val.tag.q0())), mem)
           == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  +hev_rest: {El.Eval.steps(ev_rest, ds, El.Term.inst(f_body, v)) == Some{res_val} : Maybe<Bk.Term>},
  hrel: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, Sm.Sem.reg_get(regs2, rf), res_val),
  +hwep_f: {WEP.WEP.stmt_ok(sf) == True{} : Bool},
  +hast_f: {E2E.ast_ok(sf) == True{} : Bool},
  +hlt_n: {Nat.is_lt(next_reg, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +hu32_n: {Nat.is_eq(U32.to_nat(U32.from_nat(next_reg)), next_reg) == True{} : Bool},
  +hsim_f: {Sim.Sim.stmt_ok(~on_call, 1n+efuel, sf, Sm.Sem.reg_set(regs, next_reg, Vl.Val.pack_imm(Word.zero(64n), Vl.Val.tag.q0())), mem, pages) == True{} : Bool},
  +hlt_rf: {Nat.is_lt(rf, List.length(&2, Word(64n), regs2)) == True{} : Bool},
  +hu32_rf: {Nat.is_eq(U32.to_nat(U32.from_nat(rf)), rf) == True{} : Bool}
) ->
  {El.Eval.steps(1n+ev_rest, ds, Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}) == Some{res_val} : Maybe<Bk.Term>} &
  E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}, tail_pos}, ctx, next_reg,
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_q0()}, sf}, rf, nrf, ulf,
    rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem2, res_val):
  +s_let = {Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_q0()}, sf} : Ir.Bir.Stmt}
  +hsim_set = E2E.bool_and_intro(Nat.is_lt(next_reg, List.length(&2, Word(64n), regs)), Nat.is_eq(U32.to_nat(U32.from_nat(next_reg)), next_reg), hlt_n, hu32_n)
  +hsim = E2E.bool_and_intro(
    Sim.Sim.stmt_ok(~on_call, 1n+efuel, Ir.Bir.Stmt.set{next_reg, Lo.Lower.imm_q0()}, regs, mem, pages),
    Sim.Sim.stmt_ok(~on_call, 1n+efuel, sf, Sm.Sem.reg_set(regs, next_reg, Vl.Val.pack_imm(Word.zero(64n), Vl.Val.tag.q0())), mem, pages),
    hsim_set, hsim_f)
  E2E.use3(
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, s_let, rf, nrf, ulf} : Lo.LowerOut},
    {Sm.Sem.exec(~on_call, 2n+efuel, s_let, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
    {El.Eval.step(ds, Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}) == Some{El.Term.inst(f_body, v)} : Maybe<Bk.Term>},
    {El.Eval.steps(1n+ev_rest, ds, Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}) == Some{res_val} : Maybe<Bk.Term>} &
    E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}, tail_pos}, ctx, next_reg,
      s_let, rf, nrf, ulf, rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem2, res_val),
    LP.LP.lower_let_q0_sound(~on_call, fuel, efuel, ds, ctx, v, f_body, tail_pos, next_reg, regs, mem,
      sf, rf, nrf, ulf, Sm.Bir.Step.cont{regs2, mem2}, hf_lo, hf_ex),
    hlo => hex => hstep =>
      +hev = Equal.trans(Maybe<Bk.Term>,
        El.Eval.steps(1n+ev_rest, ds, Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}),
        El.Eval.steps(ev_rest, ds, El.Term.inst(f_body, v)),
        Some{res_val},
        LP.LP.eval_steps_trans(1n, ev_rest, ds, Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}, El.Term.inst(f_body, v), hstep),
        hev_rest)
      E2E.lower_term_wasm_sim(~on_call, 1n+fuel, 2n+efuel, 1n+ev_rest, ds,
        Bk.Term.Let{Bk.Quan.Q0{}, v, f_body}, tail_pos, ctx, next_reg,
        s_let, rf, nrf, ulf, rest_bytes, fx, rest_instrs, labels, stack, regs, mem, st, pages, max, bytes,
        regs2, mem2, res_val, hmem0, hp, hagree, hlo, hex, hev, hrel, hwep_f, hast_f, hsim, hlt_rf, hu32_rf))

def E2E.lower_let_live_wasm_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +nv: Nat, +ev_rest: Nat, +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx, +q: Bk.Quan, +v: Bk.Term, +f_body: Bk.Term, +vv: Bk.Term,
  +tail_pos: Bool, +next_reg: Nat,
  +rest_bytes: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +sv: Ir.Bir.Stmt, +rv: Nat, +nrv: Nat, +ulv: Bool,
  +sf: Ir.Bir.Stmt, +rf: Nat, +nrf: Nat, +ulf: Bool,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>, +res_val: Bk.Term,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hlive: {El.Quan.live(q) == True{} : Bool},
  +hv_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{v, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg)
           == Lo.LowerOut{True{}, sv, rv, nrv, ulv} : Lo.LowerOut},
  +hf_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, Lo.Lower.ctx_push(ctx, rv), nrv)
           == Lo.LowerOut{True{}, sf, rf, nrf, ulf} : Lo.LowerOut},
  +hv_ex: {Sm.Sem.exec(~on_call, efuel, sv, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  +hf_ex: {Sm.Sem.exec(~on_call, efuel, sf, regs1, mem1) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  +hv_ev: {El.Eval.steps(nv, ds, v) == Some{vv} : Maybe<Bk.Term>},
  hrel_v: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs1, rv), vv),
  +hev_rest: {El.Eval.steps(ev_rest, ds, El.Term.inst(f_body, vv)) == Some{res_val} : Maybe<Bk.Term>},
  hrel_res: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, Sm.Sem.reg_get(regs2, rf), res_val),
  +hwep_v: {WEP.WEP.stmt_ok(sv) == True{} : Bool},
  +hwep_f: {WEP.WEP.stmt_ok(sf) == True{} : Bool},
  +hast_v: {E2E.ast_ok(sv) == True{} : Bool},
  +hast_f: {E2E.ast_ok(sf) == True{} : Bool},
  +hsim_v: {Sim.Sim.stmt_ok(~on_call, efuel, sv, regs, mem, pages) == True{} : Bool},
  +hsim_f: {Sim.Sim.stmt_ok(~on_call, efuel, sf, regs1, mem1, pages) == True{} : Bool},
  +hlt_rf: {Nat.is_lt(rf, List.length(&2, Word(64n), regs2)) == True{} : Bool},
  +hu32_rf: {Nat.is_eq(U32.to_nat(U32.from_nat(rf)), rf) == True{} : Bool}
) ->
  {El.Eval.steps(Nat.add(Nat.add(nv, 1n), ev_rest), ds, Bk.Term.Let{q, v, f_body}) == Some{res_val} : Maybe<Bk.Term>} &
  E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Let{q, v, f_body}, tail_pos}, ctx, next_reg,
    Ir.Bir.Stmt.seq{sv, sf}, rf, nrf, ulv || ulf,
    rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem2, res_val):
  +hwep = E2E.bool_and_intro(WEP.WEP.stmt_ok(sv), WEP.WEP.stmt_ok(sf), hwep_v, hwep_f)
  +hast = E2E.bool_and_intro(E2E.ast_ok(sv), E2E.ast_ok(sf), hast_v, hast_f)
  +hsim = {(%Equal.sym(Bool, Sim.Sim.stmt_ok(~on_call, efuel, sv, regs, mem, pages), True{}, hsim_v) :
    {Bool.and(_, Sim.Sim.stmt_ok.seq(Sm.Sem.exec(~on_call, efuel, sv, regs, mem),
       r1 => m1 => Sim.Sim.stmt_ok(~on_call, efuel, sf, r1, m1, pages))) == True{} : Bool};
    %Equal.sym(Sm.Bir.Step, Sm.Sem.exec(~on_call, efuel, sv, regs, mem), Sm.Bir.Step.cont{regs1, mem1}, hv_ex) :
    {Sim.Sim.stmt_ok.seq(_, r1 => m1 => Sim.Sim.stmt_ok(~on_call, efuel, sf, r1, m1, pages)) == True{} : Bool};
    hsim_f) : {Sim.Sim.stmt_ok(~on_call, 1n+efuel, Ir.Bir.Stmt.seq{sv, sf}, regs, mem, pages) == True{} : Bool}}
  E2E.use3(
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Let{q, v, f_body}, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{sv, sf}, rf, nrf, ulv || ulf} : Lo.LowerOut},
    {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.seq{sv, sf}, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
    {El.Eval.steps(Nat.add(nv, 1n), ds, Bk.Term.Let{q, v, f_body}) == Some{El.Term.inst(f_body, vv)} : Maybe<Bk.Term>},
    {El.Eval.steps(Nat.add(Nat.add(nv, 1n), ev_rest), ds, Bk.Term.Let{q, v, f_body}) == Some{res_val} : Maybe<Bk.Term>} &
    E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Let{q, v, f_body}, tail_pos}, ctx, next_reg,
      Ir.Bir.Stmt.seq{sv, sf}, rf, nrf, ulv || ulf,
      rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem2, res_val),
    LP.LP.lower_let_live_sound(~on_call, fuel, efuel, nv, ds, ctx, q, v, f_body, vv, tail_pos, next_reg,
      regs, mem, sv, rv, nrv, ulv, sf, rf, nrf, ulf, regs1, mem1, Sm.Bir.Step.cont{regs2, mem2},
      hlive, hv_lo, hf_lo, hv_ex, hf_ex, hv_ev, hrel_v),
    hlo => hex => hev1 =>
      +hev = Equal.trans(Maybe<Bk.Term>,
        El.Eval.steps(Nat.add(Nat.add(nv, 1n), ev_rest), ds, Bk.Term.Let{q, v, f_body}),
        El.Eval.steps(ev_rest, ds, El.Term.inst(f_body, vv)),
        Some{res_val},
        LP.LP.eval_steps_trans(Nat.add(nv, 1n), ev_rest, ds, Bk.Term.Let{q, v, f_body}, El.Term.inst(f_body, vv), hev1),
        hev_rest)
      E2E.lower_term_wasm_sim(~on_call, 1n+fuel, 1n+efuel, Nat.add(Nat.add(nv, 1n), ev_rest), ds,
        Bk.Term.Let{q, v, f_body}, tail_pos, ctx, next_reg,
        Ir.Bir.Stmt.seq{sv, sf}, rf, nrf, ulv || ulf,
        rest_bytes, fx, rest_instrs, labels, stack, regs, mem, st, pages, max, bytes,
        regs2, mem2, res_val, hmem0, hp, hagree, hlo, hex, hev, hrel_res, hwep, hast, hsim, hlt_rf, hu32_rf))

# ------------------------------------------------------------------------------
# 3.5 Min: Lower -> Emit.stmt -> Wasm.decode -> Wasm.step <-> Eval.meet
#     (produces exact LP.ValRel on all 9 quantity pairs AND halts global 3 = 2
#      on every non-quantity value!)
# ------------------------------------------------------------------------------
def E2E.MinWasmOutcome(
  +labs: List<&2, Lo.NameEntry>, +mem2: List<&2, Word(8n)>, +dst: Nat,
  +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store,
  meet_res: Maybe<Bk.Term>
) -> Type:
  match meet_res:
    case Some{res}:
      &regs3:List<&2, Word(64n)> -> &k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
        {Sim.Sim.run(k, fx, f0, s0) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest_instrs, labels, 1n, stack, Sim.Sim.locals_of(regs3)}, s2} : Ex.Wasm.Step} &
        {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
        {Ex.Wasm.Store.globals(s2) == Ex.Wasm.Store.globals(s0) : List<&2, Sx.Wasm.Value>} &
        Sim.Sim.MemAgree(mem2, bytes2) &
        LP.LP.ValRel(labs, mem2, Sm.Sem.reg_get(regs3, dst), res)
    case None{}:
      &k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
        {Sim.Sim.run(k, fx, f0, s0) == Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{Word.zero(64n)}], s2} : Ex.Wasm.Step} &
        {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
        {Ex.Wasm.Store.globals(s2) == Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s0), 3, Sx.Wasm.Value.i32{2}) : List<&2, Sx.Wasm.Value>} &
        Sim.Sim.MemAgree(mem2, bytes2)

def E2E.pack_min_cont(
  +labs: List<&2, Lo.NameEntry>, +mem2: List<&2, Word(8n)>, +dst: Nat,
  +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store,
  +regs3: List<&2, Word(64n)>, +res: Bk.Term,
  m_cont: Sim.Sim.StmtMatch(fx, rest_instrs, labels, stack, pages, max, f0, s0, Sm.Bir.Step.cont{regs3, mem2}),
  hrel: LP.LP.ValRel(labs, mem2, Sm.Sem.reg_get(regs3, dst), res)
) ->
  &k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
    {Sim.Sim.run(k, fx, f0, s0) ==
      Ex.Wasm.Step.next{Ex.Wasm.Frame{rest_instrs, labels, 1n, stack, Sim.Sim.locals_of(regs3)}, s2} : Ex.Wasm.Step} &
    {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
    {Ex.Wasm.Store.globals(s2) == Ex.Wasm.Store.globals(s0) : List<&2, Sx.Wasm.Value>} &
    Sim.Sim.MemAgree(mem2, bytes2) &
    LP.LP.ValRel(labs, mem2, Sm.Sem.reg_get(regs3, dst), res):
  (+k, (+s2, (+bytes2, (hrun, (hm2, (hg2, ha2)))))) = m_cont
  (k, (s2, (bytes2, (hrun, (hm2, (hg2, (ha2, hrel)))))))

def E2E.min_outcome_to_wasm(
  +labs: List<&2, Lo.NameEntry>, +mem2: List<&2, Word(8n)>, +dst: Nat,
  +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store,
  +bir_step: Sm.Bir.Step, meet_res: Maybe<Bk.Term>,
  hout: LP.LP.MinOutcome(labs, mem2, dst, bir_step, meet_res),
  msim: Sim.Sim.StmtMatch(fx, rest_instrs, labels, stack, pages, max, f0, s0, bir_step)
) -> E2E.MinWasmOutcome(labs, mem2, dst, fx, rest_instrs, labels, stack, pages, max, f0, s0, meet_res):
  match meet_res:
    case Some{+res}:
      (+regs3, (hstep, hrel)) = hout
      m_cont = {(%hstep : Sim.Sim.StmtMatch(fx, rest_instrs, labels, stack, pages, max, f0, s0, _); msim) :
        Sim.Sim.StmtMatch(fx, rest_instrs, labels, stack, pages, max, f0, s0, Sm.Bir.Step.cont{regs3, mem2})}
      (regs3, E2E.pack_min_cont(labs, mem2, dst, fx, rest_instrs, labels, stack, pages, max, f0, s0, regs3, res, m_cont, hrel))
    case None{}:
      %hout : Sim.Sim.StmtMatch(fx, rest_instrs, labels, stack, pages, max, f0, s0, _)
      msim

def E2E.lower_min_wasm_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +ds: List<&2, Bk.Def>, +ctx: Lo.LowerCtx,
  +a: Bk.Term, +b: Bk.Term, +va: Bk.Term, +vb: Bk.Term, +tail_pos: Bool, +next_reg: Nat,
  +rest_bytes: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +sa: Ir.Bir.Stmt, +ra: Nat, +nra: Nat, +ula: Bool,
  +sb: Ir.Bir.Stmt, +rb: Nat, +nrb: Nat, +ulb: Bool,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hq: LP.LP.LabsHasQuan(Lo.Lower.ctx_labs(ctx)),
  +hlok: {LP.LP.labs_quan_ok(Lo.Lower.ctx_labs(ctx)) == True{} : Bool},
  +ha_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{a, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg)
           == Lo.LowerOut{True{}, sa, ra, nra, ula} : Lo.LowerOut},
  +hb_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{b, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), nra)
           == Lo.LowerOut{True{}, sb, rb, nrb, ulb} : Lo.LowerOut},
  +ha_ex: {Sm.Sem.exec(~on_call, 4n+efuel, sa, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  +hb_ex: {Sm.Sem.exec(~on_call, 3n+efuel, sb, regs1, mem1) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  +hrela: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, Sm.Sem.reg_get(regs2, ra), va),
  +hrelb: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, Sm.Sem.reg_get(regs2, rb), vb),
  +hwep_a: {WEP.WEP.stmt_ok(sa) == True{} : Bool},
  +hwep_b: {WEP.WEP.stmt_ok(sb) == True{} : Bool},
  +hast_a: {E2E.ast_ok(sa) == True{} : Bool},
  +hast_b: {E2E.ast_ok(sb) == True{} : Bool},
  +hsim_all: {Sim.Sim.stmt_ok(~on_call, 5n+efuel,
    Ir.Bir.Stmt.seq{sa, Ir.Bir.Stmt.seq{sb, LP.LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, nrb))}},
    regs, mem, pages) == True{} : Bool}
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Min{a, b}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{sa, Ir.Bir.Stmt.seq{sb, LP.LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, nrb))}}, nrb, 1n+nrb, ula || (ulb || False{})} : Lo.LowerOut} &
  (&instrs:List<&2, Sx.Wasm.Instr> ->
    {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.seq{sa, Ir.Bir.Stmt.seq{sb, LP.LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, nrb))}})),
       List.append(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.seq{sa, Ir.Bir.Stmt.seq{sb, LP.LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, nrb))}}), Con{Em.Emit.b(11), rest_bytes})) ==
     Some{Dc.Wasm.Decoded{instrs, rest_bytes}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>} &
    E2E.MinWasmOutcome(Lo.Lower.ctx_labs(ctx), mem2, nrb, fx, rest_instrs, labels, stack, pages, max,
      Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, instrs, rest_instrs), labels, 1n, stack, Sim.Sim.locals_of(regs)},
      st, El.Eval.meet(va, vb))):
  +smin = LP.LP.lower_out_stmt(Lo.Lower.emit_min(ra, rb, nrb))
  +s_all = {Ir.Bir.Stmt.seq{sa, Ir.Bir.Stmt.seq{sb, smin}} : Ir.Bir.Stmt}
  +instrs = Sim.Sim.ast_stmt(s_all)
  +hwep = E2E.bool_and_intro(WEP.WEP.stmt_ok(sa), WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{sb, smin}),
    hwep_a, E2E.bool_and_intro(WEP.WEP.stmt_ok(sb), True{}, hwep_b, {==}))
  +hast = E2E.bool_and_intro(E2E.ast_ok(sa), E2E.ast_ok(Ir.Bir.Stmt.seq{sb, smin}),
    hast_a, E2E.bool_and_intro(E2E.ast_ok(sb), True{}, hast_b, {==}))
  hdec = E2E.ast_stmt_eq_decode(s_all, rest_bytes, hwep, hast)
  msim = Sim.Sim.stmt_sim(~on_call, 5n+efuel, s_all, fx, rest_instrs, labels, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hsim_all)
  E2E.use2(
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Min{a, b}, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, s_all, nrb, 1n+nrb, ula || (ulb || False{})} : Lo.LowerOut},
    LP.LP.MinOutcome(Lo.Lower.ctx_labs(ctx), mem2, nrb, Sm.Sem.exec(~on_call, 5n+efuel, s_all, regs, mem), El.Eval.meet(va, vb)),
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Min{a, b}, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, s_all, nrb, 1n+nrb, ula || (ulb || False{})} : Lo.LowerOut} &
    (&ins:List<&2, Sx.Wasm.Instr> ->
      {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(s_all)),
         List.append(&2, Word(8n), Em.Emit.stmt(s_all), Con{Em.Emit.b(11), rest_bytes})) ==
       Some{Dc.Wasm.Decoded{ins, rest_bytes}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>} &
      E2E.MinWasmOutcome(Lo.Lower.ctx_labs(ctx), mem2, nrb, fx, rest_instrs, labels, stack, pages, max,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, ins, rest_instrs), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        st, El.Eval.meet(va, vb))),
    LP.LP.lower_min_sound(~on_call, fuel, efuel, ds, ctx, a, b, va, vb, tail_pos, next_reg,
      regs, mem, sa, ra, nra, ula, sb, rb, nrb, ulb, regs1, mem1, regs2, mem2,
      hq, hlok, ha_lo, hb_lo, ha_ex, hb_ex, hrela, hrelb),
    hlo => hout =>
      (hlo, (instrs, (hdec, E2E.min_outcome_to_wasm(Lo.Lower.ctx_labs(ctx), mem2, nrb,
        fx, rest_instrs, labels, stack, pages, max,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, instrs, rest_instrs), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        st, Sm.Sem.exec(~on_call, 5n+efuel, s_all, regs, mem), El.Eval.meet(va, vb), hout, msim)))))

# ------------------------------------------------------------------------------
# 3.6 Rwt: Lower -> Emit.stmt -> Wasm.decode -> Wasm.step -> Eval & LP.ValRel
# ------------------------------------------------------------------------------
def E2E.lower_rwt_wasm_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +ne: Nat, +ev_rest: Nat, +ds: List<&2, Bk.Def>,
  +ctx: Lo.LowerCtx, +e: Bk.Term, +P: Bk.Term, +f_body: Bk.Term,
  +tail_pos: Bool, +next_reg: Nat,
  +rest_bytes: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +se: Ir.Bir.Stmt, +re: Nat, +nre: Nat, +ule: Bool,
  +sf: Ir.Bir.Stmt, +rf: Nat, +nrf: Nat, +ulf: Bool,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>, +res_val: Bk.Term,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +he_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{e, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg)
           == Lo.LowerOut{True{}, se, re, nre, ule} : Lo.LowerOut},
  +hf_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{f_body, tail_pos}, ctx, nre)
           == Lo.LowerOut{True{}, sf, rf, nrf, ulf} : Lo.LowerOut},
  +he_ex: {Sm.Sem.exec(~on_call, 1n+efuel, se, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  +hf_ex: {Sm.Sem.exec(~on_call, efuel, sf, regs1, mem1) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  +he_ev: {El.Eval.steps(ne, ds, e) == Some{Bk.Term.Rfl{}} : Maybe<Bk.Term>},
  +hrel_e: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs1, re), Bk.Term.Rfl{}),
  +hev_rest: {El.Eval.steps(ev_rest, ds, f_body) == Some{res_val} : Maybe<Bk.Term>},
  hrel_res: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, Sm.Sem.reg_get(regs2, rf), res_val),
  +hwep_e: {WEP.WEP.stmt_ok(se) == True{} : Bool},
  +hwep_f: {WEP.WEP.stmt_ok(sf) == True{} : Bool},
  +hast_e: {E2E.ast_ok(se) == True{} : Bool},
  +hast_f: {E2E.ast_ok(sf) == True{} : Bool},
  +hsim_all: {Sim.Sim.stmt_ok(~on_call, 2n+efuel, Ir.Bir.Stmt.seq{se, LP.LP.rwt_chk(re, sf)}, regs, mem, pages) == True{} : Bool},
  +hlt_rf: {Nat.is_lt(rf, List.length(&2, Word(64n), regs2)) == True{} : Bool},
  +hu32_rf: {Nat.is_eq(U32.to_nat(U32.from_nat(rf)), rf) == True{} : Bool}
) ->
  {El.Eval.steps(Nat.add(Nat.add(ne, 1n), ev_rest), ds, Bk.Term.Rwt{e, P, f_body}) == Some{res_val} : Maybe<Bk.Term>} &
  E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Rwt{e, P, f_body}, tail_pos}, ctx, next_reg,
    Ir.Bir.Stmt.seq{se, LP.LP.rwt_chk(re, sf)}, rf, nrf, ule || ulf,
    rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem2, res_val):
  +s_rwt = {Ir.Bir.Stmt.seq{se, LP.LP.rwt_chk(re, sf)} : Ir.Bir.Stmt}
  +hwep = E2E.bool_and_intro(WEP.WEP.stmt_ok(se), WEP.WEP.stmt_ok(LP.LP.rwt_chk(re, sf)),
    hwep_e, E2E.bool_and_intro(WEP.WEP.stmt_ok(sf), True{}, hwep_f, {==}))
  +hast = E2E.bool_and_intro(E2E.ast_ok(se), E2E.ast_ok(LP.LP.rwt_chk(re, sf)),
    hast_e, E2E.bool_and_intro(E2E.ast_ok(sf), True{}, hast_f, {==}))
  E2E.use3(
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.Rwt{e, P, f_body}, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, s_rwt, rf, nrf, ule || ulf} : Lo.LowerOut},
    {Sm.Sem.exec(~on_call, 2n+efuel, s_rwt, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
    {El.Eval.steps(Nat.add(ne, 1n), ds, Bk.Term.Rwt{e, P, f_body}) == Some{f_body} : Maybe<Bk.Term>},
    {El.Eval.steps(Nat.add(Nat.add(ne, 1n), ev_rest), ds, Bk.Term.Rwt{e, P, f_body}) == Some{res_val} : Maybe<Bk.Term>} &
    E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.Rwt{e, P, f_body}, tail_pos}, ctx, next_reg,
      s_rwt, rf, nrf, ule || ulf,
      rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem2, res_val),
    LP.LP.lower_rwt_sound(~on_call, fuel, efuel, ne, ds, ctx, e, P, f_body, tail_pos, next_reg,
      regs, mem, se, re, nre, ule, sf, rf, nrf, ulf, regs1, mem1, Sm.Bir.Step.cont{regs2, mem2},
      he_lo, hf_lo, he_ex, hf_ex, he_ev, hrel_e),
    hlo => hex => hev1 =>
      +hev = Equal.trans(Maybe<Bk.Term>,
        El.Eval.steps(Nat.add(Nat.add(ne, 1n), ev_rest), ds, Bk.Term.Rwt{e, P, f_body}),
        El.Eval.steps(ev_rest, ds, f_body),
        Some{res_val},
        LP.LP.eval_steps_trans(Nat.add(ne, 1n), ev_rest, ds, Bk.Term.Rwt{e, P, f_body}, f_body, hev1),
        hev_rest)
      E2E.lower_term_wasm_sim(~on_call, 1n+fuel, 2n+efuel, Nat.add(Nat.add(ne, 1n), ev_rest), ds,
        Bk.Term.Rwt{e, P, f_body}, tail_pos, ctx, next_reg,
        s_rwt, rf, nrf, ule || ulf,
        rest_bytes, fx, rest_instrs, labels, stack, regs, mem, st, pages, max, bytes,
        regs2, mem2, res_val, hmem0, hp, hagree, hlo, hex, hev, hrel_res, hwep, hast, hsim_all, hlt_rf, hu32_rf))

# ------------------------------------------------------------------------------
# 3.7 Mat (matching label & Efq halt): Lower -> Emit -> Decode -> Wasm.step/call
# ------------------------------------------------------------------------------
def E2E.lower_mat_hit_wasm_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +ds: List<&2, Bk.Def>, +ctx: Lo.LowerCtx,
  +k_lab: List<&2, Word(8n)>, +j_lab: List<&2, Word(8n)>, +lid: U32, +q: Bk.Quan,
  +h: Bk.Term, +rest_m: Bk.Term, +sr: Nat, +tail_pos: Bool, +next_reg: Nat,
  +rest_bytes: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +sh: Ir.Bir.Stmt, +rh: Nat, +nrh: Nat, +ulh: Bool,
  +sm: Ir.Bir.Stmt, +rm: Nat, +nrm: Nat, +ulm: Bool,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>, +res_t: Bk.Term,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hlive: {El.Quan.live(q) == True{} : Bool},
  +heq_jk: {Sd.Name.is_eq(j_lab, k_lab) == True{} : Bool},
  +hlook: {Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k_lab) == Some{lid} : Maybe<&2, U32>},
  hscrut: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem, Sm.Sem.reg_get(regs, sr), Bk.Term.Lab{j_lab}),
  +hh_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{h, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, sh, rh, nrh, ulh} : Lo.LowerOut},
  +hm_lo: {Lo.Lower.go(fuel, Lo.LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg) == Lo.LowerOut{True{}, sm, rm, nrm, ulm} : Lo.LowerOut},
  +hh_ex: {Sm.Sem.exec(~on_call, 1n+efuel, sh, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  hrel_res: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs1, rh), res_t),
  +hwep_h: {WEP.WEP.stmt_ok(sh) == True{} : Bool},
  +hwep_m: {WEP.WEP.stmt_ok(sm) == True{} : Bool},
  +hast_h: {E2E.ast_ok(sh) == True{} : Bool},
  +hast_m: {E2E.ast_ok(sm) == True{} : Bool},
  +hsim_all: {Sim.Sim.stmt_ok(~on_call, 3n+efuel, LP.LP.mat_stmt(sr, lid, sh, rh, sm, rm, Nat.max(nrh, nrm)), regs, mem, pages) == True{} : Bool},
  +hu32_dst: {Nat.is_eq(U32.to_nat(U32.from_nat(Nat.max(nrh, nrm))), Nat.max(nrh, nrm)) == True{} : Bool}
) ->
  {El.Eval.redex(ds, q, Bk.Term.Mat{k_lab, h, rest_m}, Bk.Term.Lab{j_lab}) == Some{h} : Maybe<Bk.Term>} &
  E2E.WasmTermSim(1n+fuel, Lo.LowerMode.mat{Bk.Term.Mat{k_lab, h, rest_m}, sr, tail_pos}, ctx, next_reg,
    LP.LP.mat_stmt(sr, lid, sh, rh, sm, rm, Nat.max(nrh, nrm)), Nat.max(nrh, nrm), 1n+Nat.max(nrh, nrm), ulh || ulm,
    rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem1, res_t):
  +dst = Nat.max(nrh, nrm)
  +s_mat = LP.LP.mat_stmt(sr, lid, sh, rh, sm, rm, dst)
  +regs2 = Sm.Sem.reg_set(regs1, dst, Sm.Sem.reg_get(regs1, rh))
  +hwep = E2E.bool_and_intro(
    WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}}),
    WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}),
    E2E.bool_and_intro(WEP.WEP.stmt_ok(sh), True{}, hwep_h, {==}),
    E2E.bool_and_intro(WEP.WEP.stmt_ok(sm), True{}, hwep_m, {==}))
  +hast = E2E.bool_and_intro(
    E2E.ast_ok(Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}}),
    E2E.ast_ok(Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}),
    E2E.bool_and_intro(E2E.ast_ok(sh), True{}, hast_h, {==}),
    E2E.bool_and_intro(E2E.ast_ok(sm), True{}, hast_m, {==}))
  E2E.use4(
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.mat{Bk.Term.Mat{k_lab, h, rest_m}, sr, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, s_mat, dst, 1n+dst, ulh || ulm} : Lo.LowerOut},
    {Sm.Sem.exec(~on_call, 3n+efuel, s_mat, regs, mem) == Sm.Bir.Step.cont{regs2, mem1} : Sm.Bir.Step},
    {El.Eval.redex(ds, q, Bk.Term.Mat{k_lab, h, rest_m}, Bk.Term.Lab{j_lab}) == Some{h} : Maybe<Bk.Term>},
    LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs2, dst), res_t),
    {El.Eval.redex(ds, q, Bk.Term.Mat{k_lab, h, rest_m}, Bk.Term.Lab{j_lab}) == Some{h} : Maybe<Bk.Term>} &
    E2E.WasmTermSim(1n+fuel, Lo.LowerMode.mat{Bk.Term.Mat{k_lab, h, rest_m}, sr, tail_pos}, ctx, next_reg,
      s_mat, dst, 1n+dst, ulh || ulm, rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem1, res_t),
    LP.LP.lower_mat_hit_sound(~on_call, fuel, efuel, ds, ctx, k_lab, j_lab, lid, q, h, rest_m, sr, tail_pos, next_reg,
      regs, mem, sh, rh, nrh, ulh, sm, rm, nrm, ulm, regs1, mem1, res_t,
      hlive, heq_jk, hlook, hscrut, hh_lo, hm_lo, hh_ex, hrel_res),
    hlo => hex => hred => hrel2 =>
      (hred,
       E2E.lower_mode_wasm_sim(~on_call, 1n+fuel, 3n+efuel, Lo.LowerMode.mat{Bk.Term.Mat{k_lab, h, rest_m}, sr, tail_pos}, ctx, next_reg,
         s_mat, dst, 1n+dst, ulh || ulm, rest_bytes, fx, rest_instrs, labels, stack,
         regs, mem, st, pages, max, bytes, regs2, mem1, res_t,
         hmem0, hp, hagree, hlo, hex, hrel2, hwep, hast, hsim_all,
         E2E.lt_reg_set_len(regs1, dst, Sm.Sem.reg_get(regs1, rh)), hu32_dst)))

def E2E.lower_mat_efq_wasm_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +ctx: Lo.LowerCtx, +sr: Nat, +tail_pos: Bool, +next_reg: Nat,
  +rest_bytes: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +rem: Nat, +n: Nat, +cs: List<&2, Nat>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes)
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.mat{Bk.Term.Efq{}, sr, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut} &
  (&instrs:List<&2, Sx.Wasm.Instr> ->
    {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.halt{2})),
       List.append(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.halt{2}), Con{Em.Emit.b(11), rest_bytes})) ==
     Some{Dc.Wasm.Decoded{instrs, rest_bytes}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>} &
    (&k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
      Sim.Sim.CallDone(Wm.Wasm.call.go(Nat.add(k, rem), n, fx,
          [Ex.Wasm.Frame{instrs, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}], st, cs),
        [Sx.Wasm.Value.i64{Word.zero(64n)}], s2, cs) &
      {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
      {Ex.Wasm.Store.globals(s2) == Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(st), 3, Sx.Wasm.Value.i32{2}) : List<&2, Sx.Wasm.Value>} &
      Sim.Sim.MemAgree(mem, bytes2))):
  E2E.use2(
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.mat{Bk.Term.Efq{}, sr, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut},
    {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.halt{2}, regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step},
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.mat{Bk.Term.Efq{}, sr, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut} &
    (&instrs:List<&2, Sx.Wasm.Instr> ->
      {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.halt{2})),
         List.append(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.halt{2}), Con{Em.Emit.b(11), rest_bytes})) ==
       Some{Dc.Wasm.Decoded{instrs, rest_bytes}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>} &
      (&k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
        Sim.Sim.CallDone(Wm.Wasm.call.go(Nat.add(k, rem), n, fx,
            [Ex.Wasm.Frame{instrs, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}], st, cs),
          [Sx.Wasm.Value.i64{Word.zero(64n)}], s2, cs) &
        {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
        {Ex.Wasm.Store.globals(s2) == Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(st), 3, Sx.Wasm.Value.i32{2}) : List<&2, Sx.Wasm.Value>} &
        Sim.Sim.MemAgree(mem, bytes2))),
    LP.LP.lower_mat_efq_halt(~on_call, fuel, efuel, ctx, sr, tail_pos, next_reg, regs, mem),
    hlo => _ =>
      (hlo, E2E.emit_call_sim(~on_call, 1n+efuel, Ir.Bir.Stmt.halt{2}, rest_bytes,
        fx, rem, n, cs, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, {==}, {==}, {==})))

# ------------------------------------------------------------------------------
# 3.8 Prj (live projection & Q0 halt): Lower -> Emit -> Decode -> Wasm.step/call
# ------------------------------------------------------------------------------
def E2E.lower_app_prj_wasm_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +ds: List<&2, Bk.Def>, +ctx: Lo.LowerCtx,
  +q: Bk.Quan, +p1: Bk.Quan, +p2: Bk.Quan, +body: Bk.Term, +scrut: Bk.Term,
  +tail_pos: Bool, +next_reg: Nat,
  +rest_bytes: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +rest_instrs: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +ss: Ir.Bir.Stmt, +sr: Nat, +nrs: Nat, +uls: Bool,
  +sb: Ir.Bir.Stmt, +rb_out: Nat, +nrb: Nat, +ulb: Bool,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>,
  +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +res_val: Bk.Term,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hlive: {El.Quan.live(q) == True{} : Bool},
  +hne_sr: {Nat.is_eq(nrs, sr) == False{} : Bool},
  +hs_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{scrut, False{}}, Lo.Lower.ctx_with_reuse(ctx, None{}), next_reg)
           == Lo.LowerOut{True{}, ss, sr, nrs, uls} : Lo.LowerOut},
  +hb_lo: {Lo.Lower.go(fuel, Lo.LowerMode.expr{body, tail_pos},
             Lo.Lower.ctx_push(Lo.Lower.ctx_push(Lo.Lower.ctx_with_reuse(ctx, Some{sr}), nrs), 1n+nrs), 2n+nrs)
           == Lo.LowerOut{True{}, sb, rb_out, nrb, ulb} : Lo.LowerOut},
  +hs_ex: {Sm.Sem.exec(~on_call, 3n+efuel, ss, regs, mem) == Sm.Bir.Step.cont{regs1, mem1} : Sm.Bir.Step},
  hrel_tup: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(regs1, sr), Bk.Term.Tup{r, a, b}),
  +hb_ex: {Sm.Sem.exec(~on_call, 2n+efuel, sb, LP.LP.prj_regs(regs1, mem1, sr, nrs), mem1) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
  hrel_res: LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem2, Sm.Sem.reg_get(regs2, rb_out), res_val),
  +hwep_s: {WEP.WEP.stmt_ok(ss) == True{} : Bool},
  +hwep_b: {WEP.WEP.stmt_ok(sb) == True{} : Bool},
  +hast_s: {E2E.ast_ok(ss) == True{} : Bool},
  +hast_b: {E2E.ast_ok(sb) == True{} : Bool},
  +hsim_all: {Sim.Sim.stmt_ok(~on_call, 4n+efuel, Ir.Bir.Stmt.seq{ss, Ir.Bir.Stmt.seq{LP.LP.prj_load_stmt(sr, nrs), sb}}, regs, mem, pages) == True{} : Bool},
  +hlt_out: {Nat.is_lt(rb_out, List.length(&2, Word(64n), regs2)) == True{} : Bool},
  +hu32_out: {Nat.is_eq(U32.to_nat(U32.from_nat(rb_out)), rb_out) == True{} : Bool}
) ->
  {El.Eval.redex(ds, q, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, Bk.Term.Tup{r, a, b})
    == Some{Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}, a}, b}} : Maybe<Bk.Term>} &
  LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(LP.LP.prj_regs(regs1, mem1, sr, nrs), nrs), a) &
  LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(LP.LP.prj_regs(regs1, mem1, sr, nrs), 1n+nrs), b) &
  E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, scrut}, tail_pos}, ctx, next_reg,
    Ir.Bir.Stmt.seq{ss, Ir.Bir.Stmt.seq{LP.LP.prj_load_stmt(sr, nrs), sb}}, rb_out, nrb, uls || (False{} || ulb),
    rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem2, res_val):
  +s_prj = {Ir.Bir.Stmt.seq{ss, Ir.Bir.Stmt.seq{LP.LP.prj_load_stmt(sr, nrs), sb}} : Ir.Bir.Stmt}
  +hred = LP.LP.eval_redex_prj_live(ds, q, Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}, r, a, b, hlive)
  +hwep = E2E.bool_and_intro(WEP.WEP.stmt_ok(ss), WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{LP.LP.prj_load_stmt(sr, nrs), sb}), hwep_s, hwep_b)
  +hast = E2E.bool_and_intro(E2E.ast_ok(ss), E2E.ast_ok(Ir.Bir.Stmt.seq{LP.LP.prj_load_stmt(sr, nrs), sb}), hast_s, hast_b)
  E2E.use4(
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, scrut}, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, s_prj, rb_out, nrb, uls || (False{} || ulb)} : Lo.LowerOut},
    {Sm.Sem.exec(~on_call, 4n+efuel, s_prj, regs, mem) == Sm.Bir.Step.cont{regs2, mem2} : Sm.Bir.Step},
    LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(LP.LP.prj_regs(regs1, mem1, sr, nrs), nrs), a),
    LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(LP.LP.prj_regs(regs1, mem1, sr, nrs), 1n+nrs), b),
    {El.Eval.redex(ds, q, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, Bk.Term.Tup{r, a, b})
      == Some{Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}, a}, b}} : Maybe<Bk.Term>} &
    LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(LP.LP.prj_regs(regs1, mem1, sr, nrs), nrs), a) &
    LP.LP.ValRel(Lo.Lower.ctx_labs(ctx), mem1, Sm.Sem.reg_get(LP.LP.prj_regs(regs1, mem1, sr, nrs), 1n+nrs), b) &
    E2E.WasmTermSim(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, scrut}, tail_pos}, ctx, next_reg,
      s_prj, rb_out, nrb, uls || (False{} || ulb),
      rest_bytes, fx, rest_instrs, labels, stack, regs, st, pages, max, mem2, res_val),
    LP.LP.lower_app_prj_sound(~on_call, fuel, efuel, ctx, q, p1, p2, body, scrut, tail_pos, next_reg,
      regs, mem, ss, sr, nrs, uls, sb, rb_out, nrb, ulb, regs1, mem1, r, a, b, Sm.Bir.Step.cont{regs2, mem2},
      hlive, hne_sr, hs_lo, hb_lo, hs_ex, hrel_tup, hb_ex),
    hlo => hex => hrela => hrelb =>
      (hred, (hrela, (hrelb,
        E2E.lower_mode_wasm_sim(~on_call, 1n+fuel, 4n+efuel,
          Lo.LowerMode.expr{Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, scrut}, tail_pos},
          ctx, next_reg, s_prj, rb_out, nrb, uls || (False{} || ulb),
          rest_bytes, fx, rest_instrs, labels, stack, regs, mem, st, pages, max, bytes,
          regs2, mem2, res_val, hmem0, hp, hagree, hlo, hex, hrel_res, hwep, hast, hsim_all, hlt_out, hu32_out)))))

def E2E.lower_app_prj_q0_wasm_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +efuel: Nat, +ds: List<&2, Bk.Def>, +ctx: Lo.LowerCtx,
  +p1: Bk.Quan, +p2: Bk.Quan, +body: Bk.Term, +scrut: Bk.Term,
  +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +tail_pos: Bool, +next_reg: Nat,
  +rest_bytes: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +rem: Nat, +n: Nat, +cs: List<&2, Nat>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes)
) ->
  {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, scrut}, tail_pos}, ctx, next_reg)
    == Lo.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut} &
  {El.Eval.redex(ds, Bk.Quan.Q0{}, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, Bk.Term.Tup{r, a, b}) == None{} : Maybe<Bk.Term>} &
  (&instrs:List<&2, Sx.Wasm.Instr> ->
    {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.halt{2})),
       List.append(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.halt{2}), Con{Em.Emit.b(11), rest_bytes})) ==
     Some{Dc.Wasm.Decoded{instrs, rest_bytes}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>} &
    (&k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
      Sim.Sim.CallDone(Wm.Wasm.call.go(Nat.add(k, rem), n, fx,
          [Ex.Wasm.Frame{instrs, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}], st, cs),
        [Sx.Wasm.Value.i64{Word.zero(64n)}], s2, cs) &
      {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
      {Ex.Wasm.Store.globals(s2) == Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(st), 3, Sx.Wasm.Value.i32{2}) : List<&2, Sx.Wasm.Value>} &
      Sim.Sim.MemAgree(mem, bytes2))):
  E2E.use3(
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, scrut}, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut},
    {Sm.Sem.exec(~on_call, 1n+efuel, Ir.Bir.Stmt.halt{2}, regs, mem) == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step},
    {El.Eval.redex(ds, Bk.Quan.Q0{}, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, Bk.Term.Tup{r, a, b}) == None{} : Maybe<Bk.Term>},
    {Lo.Lower.go(1n+fuel, Lo.LowerMode.expr{Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, scrut}, tail_pos}, ctx, next_reg)
      == Lo.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}} : Lo.LowerOut} &
    {El.Eval.redex(ds, Bk.Quan.Q0{}, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Lam{p2, body}}}, Bk.Term.Tup{r, a, b}) == None{} : Maybe<Bk.Term>} &
    (&instrs:List<&2, Sx.Wasm.Instr> ->
      {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.halt{2})),
         List.append(&2, Word(8n), Em.Emit.stmt(Ir.Bir.Stmt.halt{2}), Con{Em.Emit.b(11), rest_bytes})) ==
       Some{Dc.Wasm.Decoded{instrs, rest_bytes}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>} &
      (&k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
        Sim.Sim.CallDone(Wm.Wasm.call.go(Nat.add(k, rem), n, fx,
            [Ex.Wasm.Frame{instrs, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}], st, cs),
          [Sx.Wasm.Value.i64{Word.zero(64n)}], s2, cs) &
        {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
        {Ex.Wasm.Store.globals(s2) == Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(st), 3, Sx.Wasm.Value.i32{2}) : List<&2, Sx.Wasm.Value>} &
        Sim.Sim.MemAgree(mem, bytes2))),
    LP.LP.lower_app_prj_q0_halt(~on_call, fuel, efuel, ds, ctx, p1, p2, body, scrut, r, a, b, tail_pos, next_reg, regs, mem),
    hlo => _ => hred =>
      (hlo, (hred, E2E.emit_call_sim(~on_call, 1n+efuel, Ir.Bir.Stmt.halt{2}, rest_bytes,
        fx, rem, n, cs, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, {==}, {==}, {==}))))

import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/shared/memory.bend as Mm
import ../../Wasm/shared/shared/num/int.bend as In
import ../../Wasm/shared/decode.bend as Dc
import ../../Wasm/shared/exec.bend as Ex
import ../../Wasm/impl.bend as Wm
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ./impl.bend as Em
import ./proof.bend as WEP
import ./table_proof.bend as ETP
import ./sim_proof.bend as Sim

# Backend.WasmEmit.CallSimProof
# =============================
#
# Multi-frame Wasm 3.0 execution simulation lifting `WasmEmit/sim_proof.bend`
# from single-frame `Ex.Wasm.step` (`Sim.run`) to multi-frame `Wm.Wasm.call.go`,
# supporting all `Bir.Stmt` constructors needed for multi-def lowered Bend2
# books, runtime calls (`rt_alloc`, etc.), bulk `memory.copy`, and higher-order
# `call_ref` closures:
#   1. AST compiler `CSim.ast_stmt` + decode round-trip equivalence with
#      `WEP.spec_stmt` / `WEP.stmt_round` / `WEP.func_body_round` (including
#      `call`, `call_ref`, and `mem_copy`).
#   2. Extended Bir semantics `CSim.exec` (adding `call_ref`) + exact
#      equivalence `CSim.exec_eq_sem` to `Sm.Sem.exec` on `call_ref`-free code.
#   3. Bulk `Bir.Stmt.mem_copy{dst, src, len}` simulation matching Wasm 3.0's
#      `memory.copy 0 0` (`Wasm.Mem.copy` / `Sd.Word.times`) against
#      `Sm.Sem.mem_copy.go` under `Sim.MemAgree` for arbitrary 32-bit `len`.
#   4. Table 0 lookup & active element bridge connecting `ETP.elem_entry_round`
#      / `Wm.Wasm.init.table` to `CSim.TableEntry` and `table.get 0`.
#   5. Multi-frame `Wm.Wasm.call.go` simulation (`CSim.stmt_sim`, `CSim.call_sim`,
#      `CSim.sem_stmt_sim`, `CSim.sem_call_sim`, `CSim.call_tail_sim`,
#      `CSim.call_ref_tail_sim`, `CSim.call_callee_halt_step`,
#      `CSim.call_ref_callee_halt_step`, `CSim.callee_from_bir_func`)
#      parameterized by abstract `CSim.CalleeSpec` & `CSim.TableSpec` oracles.

# ==============================================================================
# 1. Pure AST Compiler (`CSim.ast_stmt`) & Layer A1 Decode Equivalence
# ==============================================================================

def CSim.ast_while_body(cond: Ir.Bir.Expr, body: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(cond),
    Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
      Con{Sx.Wasm.Instr.br_if{1},
        Sim.Sim.cat(Sx.Wasm.Instr, body, [Sx.Wasm.Instr.br{0}])}})

def CSim.ast_stmt(s: Ir.Bir.Stmt) -> List<&2, Sx.Wasm.Instr>:
  match s:
    case Ir.Bir.Stmt.nop{}:
      Nil{}
    case Ir.Bir.Stmt.seq{a, b}:
      Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(a), CSim.ast_stmt(b))
    case Ir.Bir.Stmt.set{r, val}:
      Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), [Sx.Wasm.Instr.local_set{U32.from_nat(r)}])
    case Ir.Bir.Stmt.store64{addr, off, val}:
      Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr),
        Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
          Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}])})
    case Ir.Bir.Stmt.store32{addr, off, val}:
      Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr),
        Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
          Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}])})
    case Ir.Bir.Stmt.mem_copy{dst, src, len}:
      Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(dst),
        Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
          Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(src),
            Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
              Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len),
                [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
                 Sx.Wasm.Instr.memory_copy{0, 0}])})})
    case Ir.Bir.Stmt.if{cond, yes, no}:
      Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(cond),
        [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
         Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, CSim.ast_stmt(yes), CSim.ast_stmt(no)}])
    case Ir.Bir.Stmt.while{cond, body}:
      [Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{},
        [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, CSim.ast_while_body(cond, CSim.ast_stmt(body))}]}]
    case Ir.Bir.Stmt.call{fn_idx, args, dst}:
      Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args),
        [Sx.Wasm.Instr.call{fn_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}])
    case Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}:
      Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref),
          [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.table_get{0},
           Sx.Wasm.Instr.call_ref{type_idx},
           Sx.Wasm.Instr.local_set{U32.from_nat(dst)}]))
    case Ir.Bir.Stmt.ret{val}:
      Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), [Sx.Wasm.Instr.return{}])
    case Ir.Bir.Stmt.halt{status}:
      [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{status}},
       Sx.Wasm.Instr.global_set{3},
       Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}},
       Sx.Wasm.Instr.return{}]
    case _:
      Nil{}

def CSim.ast_ok(s: Ir.Bir.Stmt) -> Bool:
  match s:
    case Ir.Bir.Stmt.nop{}: True{}
    case Ir.Bir.Stmt.seq{a, b}: CSim.ast_ok(a) && CSim.ast_ok(b)
    case Ir.Bir.Stmt.set{_, _}: True{}
    case Ir.Bir.Stmt.store64{_, _, _}: True{}
    case Ir.Bir.Stmt.store32{_, _, _}: True{}
    case Ir.Bir.Stmt.mem_copy{_, _, _}: True{}
    case Ir.Bir.Stmt.if{_, yes, no}: CSim.ast_ok(yes) && CSim.ast_ok(no)
    case Ir.Bir.Stmt.while{_, body}: CSim.ast_ok(body)
    case Ir.Bir.Stmt.call{_, _, _}: True{}
    case Ir.Bir.Stmt.call_ref{_, _, _, _}: True{}
    case Ir.Bir.Stmt.ret{_}: True{}
    case Ir.Bir.Stmt.halt{_}: True{}
    case Ir.Bir.Stmt.switch{_, _, _, _}: False{}
    case Ir.Bir.Stmt.arm{_, _, _}: False{}

def CSim.ast_op_eq_spec(op: Ir.Bir.Op) ->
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

def CSim.ast_expr_eq_spec(e: Ir.Bir.Expr) ->
  {Sim.Sim.ast_expr(e) == WEP.WEP.spec_expr(e) : List<&2, Sx.Wasm.Instr>}:
  match e:
    case Ir.Bir.Expr.const64{_}:
      {==}
    case Ir.Bir.Expr.get{_}:
      {==}
    case Ir.Bir.Expr.op{+op, +a, +b}:
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(a), WEP.WEP.spec_expr(a), CSim.ast_expr_eq_spec(a)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(b), Sim.Sim.ast_op(op))) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op))) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(b), WEP.WEP.spec_expr(b), CSim.ast_expr_eq_spec(b)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.ast_op(op))) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op))) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_op(op), WEP.WEP.spec_op(op), CSim.ast_op_eq_spec(op)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(b), _)) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op))) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Expr.eqz{+a}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs, [Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, WEP.WEP.i64_extend_i32_u()]),
        Sim.Sim.ast_expr(a), WEP.WEP.spec_expr(a), CSim.ast_expr_eq_spec(a))
    case Ir.Bir.Expr.load64{+addr, +off}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs,
          [WEP.WEP.i32_wrap_i64(),
           Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}]),
        Sim.Sim.ast_expr(addr), WEP.WEP.spec_expr(addr), CSim.ast_expr_eq_spec(addr))
    case Ir.Bir.Expr.load32{+addr, +off}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs,
          [WEP.WEP.i32_wrap_i64(),
           Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}]),
        Sim.Sim.ast_expr(addr), WEP.WEP.spec_expr(addr), CSim.ast_expr_eq_spec(addr))
    case Ir.Bir.Expr.simd_eq{+a, +b, +len}:
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(a), WEP.WEP.spec_expr(a), CSim.ast_expr_eq_spec(a)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(b),
           Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b),
           WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(b), WEP.WEP.spec_expr(b), CSim.ast_expr_eq_spec(b)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Sim.Sim.cat(Sx.Wasm.Instr, _,
           Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b),
           WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(len), WEP.WEP.spec_expr(len), CSim.ast_expr_eq_spec(len)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(b),
           Sim.Sim.cat(Sx.Wasm.Instr, _, [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b),
           WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}]))) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Expr.hash64{+ptr, +len}:
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(ptr), WEP.WEP.spec_expr(ptr), CSim.ast_expr_eq_spec(ptr)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_hash64()}])) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(ptr), WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_hash64()}])) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(len), WEP.WEP.spec_expr(len), CSim.ast_expr_eq_spec(len)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(ptr), Sim.Sim.cat(Sx.Wasm.Instr, _, [Sx.Wasm.Instr.call{Em.Emit.fn.rt_hash64()}])) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(ptr), WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_hash64()}])) : List<&2, Sx.Wasm.Instr>}
      {==}

def CSim.ast_exprs_eq_spec(es: List<&2, Ir.Bir.Expr>) ->
  {Sim.Sim.ast_exprs(es) == WEP.WEP.spec_exprs(es) : List<&2, Sx.Wasm.Instr>}:
  match es:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(h), WEP.WEP.spec_expr(h), CSim.ast_expr_eq_spec(h)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.ast_exprs(t)) == WEP.WEP.ic(WEP.WEP.spec_expr(h), WEP.WEP.spec_exprs(t)) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_exprs(t), WEP.WEP.spec_exprs(t), CSim.ast_exprs_eq_spec(t)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(h), _) == WEP.WEP.ic(WEP.WEP.spec_expr(h), WEP.WEP.spec_exprs(t)) : List<&2, Sx.Wasm.Instr>}
      {==}

# Theorem 1a: Exact AST equivalence between `CSim.ast_stmt` and `WEP.spec_stmt`
# on all 12 supported Bir.Stmt constructors (including call, call_ref, mem_copy).
def CSim.ast_stmt_eq_spec(s: Ir.Bir.Stmt, +hok: {CSim.ast_ok(s) == True{} : Bool}) ->
  {CSim.ast_stmt(s) == WEP.WEP.spec_stmt(s) : List<&2, Sx.Wasm.Instr>}:
  match s:
    case Ir.Bir.Stmt.nop{}:
      {==}
    case Ir.Bir.Stmt.seq{+a, +b}:
      +ha = Sim.Sim.and_l(CSim.ast_ok(a), CSim.ast_ok(b), hok)
      +hb = Sim.Sim.and_r(CSim.ast_ok(a), CSim.ast_ok(b), hok)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, CSim.ast_stmt(a), WEP.WEP.spec_stmt(a), CSim.ast_stmt_eq_spec(a, ha)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, CSim.ast_stmt(b)) == WEP.WEP.ic(WEP.WEP.spec_stmt(a), WEP.WEP.spec_stmt(b)) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, CSim.ast_stmt(b), WEP.WEP.spec_stmt(b), CSim.ast_stmt_eq_spec(b, hb)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_stmt(a), _) == WEP.WEP.ic(WEP.WEP.spec_stmt(a), WEP.WEP.spec_stmt(b)) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.set{+r, +val}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs, [Sx.Wasm.Instr.local_set{U32.from_nat(r)}]),
        Sim.Sim.ast_expr(val), WEP.WEP.spec_expr(val), CSim.ast_expr_eq_spec(val))
    case Ir.Bir.Stmt.store64{+addr, +off, +val}:
      +tail = {[Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}] : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(addr), WEP.WEP.spec_expr(addr), CSim.ast_expr_eq_spec(addr)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Con{WEP.WEP.i32_wrap_i64(), Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail)}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), WEP.WEP.ic(WEP.WEP.spec_expr(val), tail)}) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(val), WEP.WEP.spec_expr(val), CSim.ast_expr_eq_spec(val)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), Sim.Sim.cat(Sx.Wasm.Instr, _, tail)}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), WEP.WEP.ic(WEP.WEP.spec_expr(val), tail)}) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.store32{+addr, +off, +val}:
      +tail = {[Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}] : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(addr), WEP.WEP.spec_expr(addr), CSim.ast_expr_eq_spec(addr)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Con{WEP.WEP.i32_wrap_i64(), Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail)}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), WEP.WEP.ic(WEP.WEP.spec_expr(val), tail)}) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(val), WEP.WEP.spec_expr(val), CSim.ast_expr_eq_spec(val)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), Sim.Sim.cat(Sx.Wasm.Instr, _, tail)}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(addr), Con{WEP.WEP.i32_wrap_i64(), WEP.WEP.ic(WEP.WEP.spec_expr(val), tail)}) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.mem_copy{+dst, +src, +len}:
      +tail = {[WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.memory_copy{0, 0}] : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(dst), WEP.WEP.spec_expr(dst), CSim.ast_expr_eq_spec(dst)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Con{WEP.WEP.i32_wrap_i64(),
           Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(src), Con{WEP.WEP.i32_wrap_i64(),
             Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), tail)})}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(dst), Con{WEP.WEP.i32_wrap_i64(),
           WEP.WEP.ic(WEP.WEP.spec_expr(src), Con{WEP.WEP.i32_wrap_i64(),
             WEP.WEP.ic(WEP.WEP.spec_expr(len), tail)})}) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(src), WEP.WEP.spec_expr(src), CSim.ast_expr_eq_spec(src)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(dst), Con{WEP.WEP.i32_wrap_i64(),
           Sim.Sim.cat(Sx.Wasm.Instr, _, Con{WEP.WEP.i32_wrap_i64(),
             Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), tail)})}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(dst), Con{WEP.WEP.i32_wrap_i64(),
           WEP.WEP.ic(WEP.WEP.spec_expr(src), Con{WEP.WEP.i32_wrap_i64(),
             WEP.WEP.ic(WEP.WEP.spec_expr(len), tail)})}) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(len), WEP.WEP.spec_expr(len), CSim.ast_expr_eq_spec(len)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(dst), Con{WEP.WEP.i32_wrap_i64(),
           Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(src), Con{WEP.WEP.i32_wrap_i64(),
             Sim.Sim.cat(Sx.Wasm.Instr, _, tail)})}) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(dst), Con{WEP.WEP.i32_wrap_i64(),
           WEP.WEP.ic(WEP.WEP.spec_expr(src), Con{WEP.WEP.i32_wrap_i64(),
             WEP.WEP.ic(WEP.WEP.spec_expr(len), tail)})}) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.if{+cond, +yes, +no}:
      +hy = Sim.Sim.and_l(CSim.ast_ok(yes), CSim.ast_ok(no), hok)
      +hn = Sim.Sim.and_r(CSim.ast_ok(yes), CSim.ast_ok(no), hok)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(cond), WEP.WEP.spec_expr(cond), CSim.ast_expr_eq_spec(cond)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, CSim.ast_stmt(yes), CSim.ast_stmt(no)}]) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(cond), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt(yes), WEP.WEP.spec_stmt(no)}]) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, CSim.ast_stmt(yes), WEP.WEP.spec_stmt(yes), CSim.ast_stmt_eq_spec(yes, hy)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(cond), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, _, CSim.ast_stmt(no)}]) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(cond), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt(yes), WEP.WEP.spec_stmt(no)}]) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, CSim.ast_stmt(no), WEP.WEP.spec_stmt(no), CSim.ast_stmt_eq_spec(no, hn)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(cond), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt(yes), _}]) ==
         WEP.WEP.ic(WEP.WEP.spec_expr(cond), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt(yes), WEP.WEP.spec_stmt(no)}]) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.while{+cond, +body}:
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(cond), WEP.WEP.spec_expr(cond), CSim.ast_expr_eq_spec(cond)) :
        {[Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{},
            Sim.Sim.cat(Sx.Wasm.Instr, _, Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Con{Sx.Wasm.Instr.br_if{1},
              Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(body), [Sx.Wasm.Instr.br{0}])}})}]}] ==
         [Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{},
            WEP.WEP.ic(WEP.WEP.spec_expr(cond), Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Con{Sx.Wasm.Instr.br_if{1},
              WEP.WEP.ic(WEP.WEP.spec_stmt(body), [Sx.Wasm.Instr.br{0}])}})}]}] : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, CSim.ast_stmt(body), WEP.WEP.spec_stmt(body), CSim.ast_stmt_eq_spec(body, hok)) :
        {[Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{},
            Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_expr(cond), Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Con{Sx.Wasm.Instr.br_if{1},
              Sim.Sim.cat(Sx.Wasm.Instr, _, [Sx.Wasm.Instr.br{0}])}})}]}] ==
         [Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{},
            WEP.WEP.ic(WEP.WEP.spec_expr(cond), Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Con{Sx.Wasm.Instr.br_if{1},
              WEP.WEP.ic(WEP.WEP.spec_stmt(body), [Sx.Wasm.Instr.br{0}])}})}]}] : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.call{+fn_idx, +args, +dst}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs, [Sx.Wasm.Instr.call{fn_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}]),
        Sim.Sim.ast_exprs(args), WEP.WEP.spec_exprs(args), CSim.ast_exprs_eq_spec(args))
    case Ir.Bir.Stmt.call_ref{+fn_ref, +type_idx, +args, +dst}:
      +tail = {[WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.table_get{0}, Sx.Wasm.Instr.call_ref{type_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}] : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_exprs(args), WEP.WEP.spec_exprs(args), CSim.ast_exprs_eq_spec(args)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, _, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref), tail)) ==
         WEP.WEP.ic(WEP.WEP.spec_exprs(args), WEP.WEP.ic(WEP.WEP.spec_expr(fn_ref), tail)) : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.ast_expr(fn_ref), WEP.WEP.spec_expr(fn_ref), CSim.ast_expr_eq_spec(fn_ref)) :
        {Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_exprs(args), Sim.Sim.cat(Sx.Wasm.Instr, _, tail)) ==
         WEP.WEP.ic(WEP.WEP.spec_exprs(args), WEP.WEP.ic(WEP.WEP.spec_expr(fn_ref), tail)) : List<&2, Sx.Wasm.Instr>}
      {==}
    case Ir.Bir.Stmt.ret{+val}:
      Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
        xs => Sim.Sim.cat(Sx.Wasm.Instr, xs, [Sx.Wasm.Instr.return{}]),
        Sim.Sim.ast_expr(val), WEP.WEP.spec_expr(val), CSim.ast_expr_eq_spec(val))
    case Ir.Bir.Stmt.halt{_}:
      {==}
    case Ir.Bir.Stmt.switch{sc, arms, cnt, fb}:
      Sim.Sim.ft({CSim.ast_stmt(Ir.Bir.Stmt.switch{sc, arms, cnt, fb}) == WEP.WEP.spec_stmt(Ir.Bir.Stmt.switch{sc, arms, cnt, fb}) : List<&2, Sx.Wasm.Instr>}, hok)
    case Ir.Bir.Stmt.arm{bd, nx, dp}:
      Sim.Sim.ft({CSim.ast_stmt(Ir.Bir.Stmt.arm{bd, nx, dp}) == WEP.WEP.spec_stmt(Ir.Bir.Stmt.arm{bd, nx, dp}) : List<&2, Sx.Wasm.Instr>}, hok)

# Theorem 1b: Binary decode round-trip directly into `CSim.ast_stmt(s)`.
def CSim.emit_stmt_round(
  +s: Ir.Bir.Stmt, +rest: List<&2, Word(8n)>,
  +hast: {CSim.ast_ok(s) == True{} : Bool},
  +hwep: {WEP.WEP.stmt_ok(s) == True{} : Bool}
) -> {Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(s)),
        List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest})) ==
      Some{Dc.Wasm.Decoded{CSim.ast_stmt(s), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
    Dc.Wasm.decode.expr(1n+List.length(&2, Word(8n), Em.Emit.stmt(s)),
      List.append(&2, Word(8n), Em.Emit.stmt(s), Con{Em.Emit.b(11), rest})),
    Some{Dc.Wasm.Decoded{WEP.WEP.spec_stmt(s), rest}},
    Some{Dc.Wasm.Decoded{CSim.ast_stmt(s), rest}},
    WEP.WEP.stmt_round(s, rest, hwep),
    Equal.cong(List<&2, Sx.Wasm.Instr>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
      xs => Some{Dc.Wasm.Decoded{xs, rest}},
      WEP.WEP.spec_stmt(s), CSim.ast_stmt(s),
      Equal.sym(List<&2, Sx.Wasm.Instr>, CSim.ast_stmt(s), WEP.WEP.spec_stmt(s), CSim.ast_stmt_eq_spec(s, hast))))

# Theorem 1c: Function body binary decode round-trip directly into `CSim.ast_stmt(body)`.
def CSim.emit_func_body_round(
  params: Nat, +locals: Nat, +body: Ir.Bir.Stmt, origin: U32, +rest: List<&2, Word(8n)>,
  +hast: {CSim.ast_ok(body) == True{} : Bool},
  +hwep: {WEP.WEP.stmt_ok(body) == True{} : Bool},
  +hfit: {U32.to_nat(Em.Emit.len(Word(8n), WEP.WEP.func_inner_bytes(locals, body))) ==
          List.length(&2, Word(8n), WEP.WEP.func_inner_bytes(locals, body)) : Nat}
) -> {Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)),
        List.append(&2, Word(8n), Em.Emit.func_body(Ir.Bir.Func{params, locals, body, origin}), rest)) ==
      Some{Dc.Wasm.Decoded{
        Dc.Wasm.Code{WEP.WEP.spec_locals(locals),
          Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])},
        rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  Equal.trans(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
    Dc.Wasm.decode.code(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)),
      List.append(&2, Word(8n), Em.Emit.func_body(Ir.Bir.Func{params, locals, body, origin}), rest)),
    Some{Dc.Wasm.Decoded{WEP.WEP.spec_func_code(locals, body), rest}},
    Some{Dc.Wasm.Decoded{
      Dc.Wasm.Code{WEP.WEP.spec_locals(locals),
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])},
      rest}},
    WEP.WEP.func_body_round(params, locals, body, origin, rest, hwep, hfit),
    Equal.cong(List<&2, Sx.Wasm.Instr>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
      xs => Some{Dc.Wasm.Decoded{Dc.Wasm.Code{WEP.WEP.spec_locals(locals),
        Sim.Sim.cat(Sx.Wasm.Instr, xs, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])}, rest}},
      WEP.WEP.spec_stmt(body), CSim.ast_stmt(body),
      Equal.sym(List<&2, Sx.Wasm.Instr>, CSim.ast_stmt(body), WEP.WEP.spec_stmt(body), CSim.ast_stmt_eq_spec(body, hast))))

# ==============================================================================
# 2. Extended Bir Semantics (`CSim.exec`) & Equivalence to `Sm.Sem.exec`
# ==============================================================================

def CSim.no_ref_oracle(idx: U32, ty: U32, args: List<&2, Word(64n)>, mem: List<&2, Word(8n)>) -> Sm.Bir.Step:
  Sm.Bir.Step.trap{}

def CSim.no_call_ref(s: Ir.Bir.Stmt) -> Bool:
  match s:
    case Ir.Bir.Stmt.nop{}: True{}
    case Ir.Bir.Stmt.seq{a, b}: CSim.no_call_ref(a) && CSim.no_call_ref(b)
    case Ir.Bir.Stmt.set{_, _}: True{}
    case Ir.Bir.Stmt.store64{_, _, _}: True{}
    case Ir.Bir.Stmt.store32{_, _, _}: True{}
    case Ir.Bir.Stmt.mem_copy{_, _, _}: True{}
    case Ir.Bir.Stmt.if{_, yes, no}: CSim.no_call_ref(yes) && CSim.no_call_ref(no)
    case Ir.Bir.Stmt.while{_, body}: CSim.no_call_ref(body)
    case Ir.Bir.Stmt.call{_, _, _}: True{}
    case Ir.Bir.Stmt.call_ref{_, _, _, _}: False{}
    case Ir.Bir.Stmt.ret{_}: True{}
    case Ir.Bir.Stmt.halt{_}: True{}
    case Ir.Bir.Stmt.switch{_, _, _, _}: True{}
    case Ir.Bir.Stmt.arm{_, _, _}: True{}

# Operational semantics extending `Sm.Sem.exec` with `Bir.Stmt.call_ref`.
def CSim.exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  fuel: Nat,
  s: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>
) -> Sm.Bir.Step:
  match fuel:
    case 0n:
      Sm.Bir.Step.not_done{}
    case 1n+f:
      match s:
        case Ir.Bir.Stmt.nop{}:
          Sm.Bir.Step.cont{regs, mem}
        case Ir.Bir.Stmt.seq{a, b}:
          +f1 = f
          Sm.Sem.exec.seq_next(CSim.exec(~on_call, ~on_call_ref, f1, a, regs, mem),
            rs2 => mem2 => CSim.exec(~on_call, ~on_call_ref, f1, b, rs2, mem2))
        case Ir.Bir.Stmt.set{r, val}:
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, r, Sm.Sem.eval_expr(val, regs, mem)), mem}
        case Ir.Bir.Stmt.store64{addr, off, val}:
          +a = Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off)
          +v = Sm.Sem.eval_expr(val, regs, mem)
          Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, a, v)}
        case Ir.Bir.Stmt.store32{addr, off, val}:
          +a = Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off)
          +v = Sm.Sem.eval_expr(val, regs, mem)
          Sm.Bir.Step.cont{regs, Sm.Sem.store32(mem, a, v)}
        case Ir.Bir.Stmt.mem_copy{dst, src, len}:
          +d = Sm.Sem.addr32(Sm.Sem.eval_expr(dst, regs, mem), 0)
          +sc = Sm.Sem.addr32(Sm.Sem.eval_expr(src, regs, mem), 0)
          +n = Sm.Sem.addr32(Sm.Sem.eval_expr(len, regs, mem), 0)
          Sm.Bir.Step.cont{regs, Sm.Sem.mem_copy.go(n, mem, d, sc)}
        case Ir.Bir.Stmt.if{cond, yes, no}:
          CSim.exec(~on_call, ~on_call_ref, f,
            Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), yes, no), regs, mem)
        case Ir.Bir.Stmt.while{+cond, +body}:
          +f1 = f
          CSim.exec(~on_call, ~on_call_ref, f1,
            Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)),
              Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}},
              Ir.Bir.Stmt.nop{}),
            regs, mem)
        case Ir.Bir.Stmt.call{fn_idx, args, dst}:
          Sm.Sem.exec.call_done(dst, regs, on_call(fn_idx, Sm.Sem.eval_exprs(args, regs, mem), mem))
        case Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}:
          +idx32 = {U32{Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(fn_ref, regs, mem))} : U32}
          Sm.Sem.exec.call_done(dst, regs, on_call_ref(idx32, type_idx, Sm.Sem.eval_exprs(args, regs, mem), mem))
        case Ir.Bir.Stmt.ret{val}:
          Sm.Bir.Step.ret{Sm.Sem.eval_expr(val, regs, mem), mem}
        case Ir.Bir.Stmt.halt{st}:
          Sm.Bir.Step.halt{st, mem}
        case _:
          Sm.Bir.Step.trap{}

def CSim.seq_next_cong.go(
  r1: Sm.Bir.Step,
  k1: List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  k2: List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  hk: @rs:List<&2, Word(64n)> -> @m:List<&2, Word(8n)> -> {k1(rs, m) == k2(rs, m) : Sm.Bir.Step}
) -> {Sm.Sem.exec.seq_next(r1, k1) == Sm.Sem.exec.seq_next(r1, k2) : Sm.Bir.Step}:
  match r1:
    case Sm.Bir.Step.cont{rs, m}: hk(rs, m)
    case Sm.Bir.Step.ret{_, _}: {==}
    case Sm.Bir.Step.halt{_, _}: {==}
    case Sm.Bir.Step.trap{}: {==}
    case Sm.Bir.Step.not_done{}: {==}

def CSim.seq_next_cong(
  +r1: Sm.Bir.Step, +r2: Sm.Bir.Step,
  k1: List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  k2: List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  hr: {r1 == r2 : Sm.Bir.Step},
  hk: @rs:List<&2, Word(64n)> -> @m:List<&2, Word(8n)> -> {k1(rs, m) == k2(rs, m) : Sm.Bir.Step}
) -> {Sm.Sem.exec.seq_next(r1, k1) == Sm.Sem.exec.seq_next(r2, k2) : Sm.Bir.Step}:
  %hr : {Sm.Sem.exec.seq_next(r1, k1) == Sm.Sem.exec.seq_next(_, k2) : Sm.Bir.Step}
  CSim.seq_next_cong.go(r1, k1, k2, hk)

def CSim.exec_if_no_call_ref(b: Bool, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt,
  hy: {CSim.no_call_ref(yes) == True{} : Bool}, hn: {CSim.no_call_ref(no) == True{} : Bool}
) -> {CSim.no_call_ref(Sm.Sem.exec.if(b, yes, no)) == True{} : Bool}:
  match b:
    case True{}: hy
    case False{}: hn

# Theorem 2: On any `call_ref`-free statement, `CSim.exec` equals `Sm.Sem.exec`.
def CSim.exec_eq_sem(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  fuel: Nat, s: Ir.Bir.Stmt, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hncr: {CSim.no_call_ref(s) == True{} : Bool}
) -> {CSim.exec(~on_call, ~on_call_ref, fuel, s, regs, mem) == Sm.Sem.exec(~on_call, fuel, s, regs, mem) : Sm.Bir.Step}:
  match fuel s:
    case 0n _:
      {==}
    case 1n+_ Ir.Bir.Stmt.nop{}:
      {==}
    case 1n+(+f) Ir.Bir.Stmt.seq{+a, +b}:
      +ha = Sim.Sim.and_l(CSim.no_call_ref(a), CSim.no_call_ref(b), hncr)
      +hb = Sim.Sim.and_r(CSim.no_call_ref(a), CSim.no_call_ref(b), hncr)
      CSim.seq_next_cong(
        CSim.exec(~on_call, ~on_call_ref, f, a, regs, mem),
        Sm.Sem.exec(~on_call, f, a, regs, mem),
        rs2 => m2 => CSim.exec(~on_call, ~on_call_ref, f, b, rs2, m2),
        rs2 => m2 => Sm.Sem.exec(~on_call, f, b, rs2, m2),
        CSim.exec_eq_sem(~on_call, ~on_call_ref, f, a, regs, mem, ha),
        rs2 => m2 => CSim.exec_eq_sem(~on_call, ~on_call_ref, f, b, rs2, m2, hb))
    case 1n+_ Ir.Bir.Stmt.set{_, _}:
      {==}
    case 1n+_ Ir.Bir.Stmt.store64{_, _, _}:
      {==}
    case 1n+_ Ir.Bir.Stmt.store32{_, _, _}:
      {==}
    case 1n+_ Ir.Bir.Stmt.mem_copy{_, _, _}:
      {==}
    case 1n+(+f) Ir.Bir.Stmt.if{+cond, +yes, +no}:
      +hy = Sim.Sim.and_l(CSim.no_call_ref(yes), CSim.no_call_ref(no), hncr)
      +hn = Sim.Sim.and_r(CSim.no_call_ref(yes), CSim.no_call_ref(no), hncr)
      +b = Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem))
      CSim.exec_eq_sem(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(b, yes, no), regs, mem,
        CSim.exec_if_no_call_ref(b, yes, no, hy, hn))
    case 1n+(+f) Ir.Bir.Stmt.while{+cond, +body}:
      +b = Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem))
      +hseq : {CSim.no_call_ref(Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}) == True{} : Bool} =
        (%Equal.sym(Bool, CSim.no_call_ref(body), True{}, hncr) : {Bool.and(_, _) == True{} : Bool}; {==})
      CSim.exec_eq_sem(~on_call, ~on_call_ref, f,
        Sm.Sem.exec.if(b, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
        regs, mem, CSim.exec_if_no_call_ref(b, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}, hseq, {==}))
    case 1n+_ Ir.Bir.Stmt.call{_, _, _}:
      {==}
    case 1n+(+f) Ir.Bir.Stmt.call_ref{fr, ti, args, dst}:
      Sim.Sim.ft({CSim.exec(~on_call, ~on_call_ref, 1n+f, Ir.Bir.Stmt.call_ref{fr, ti, args, dst}, regs, mem) ==
        Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.call_ref{fr, ti, args, dst}, regs, mem) : Sm.Bir.Step}, hncr)
    case 1n+_ Ir.Bir.Stmt.ret{_}:
      {==}
    case 1n+_ Ir.Bir.Stmt.halt{_}:
      {==}
    case 1n+_ Ir.Bir.Stmt.switch{_, _, _, _}:
      {==}
    case 1n+_ Ir.Bir.Stmt.arm{_, _, _}:
      {==}

# ==============================================================================
# 3. Core Nat, List, Store, Monotonicity, `exprs_sim`, and `call.go` Helpers
# ==============================================================================

def CSim.nat_add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, Sim.Sim.nat_add_zero_r(b))
    case 1n+(+p):
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, b), Nat.add(b, p), CSim.nat_add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), Sim.Sim.nat_add_succ_r(b, p)))

def CSim.nat_add_reassoc_mid(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.add(b, Nat.add(a, c)) == Nat.add(Nat.add(a, b), c) : Nat}:
  Equal.trans(Nat, Nat.add(b, Nat.add(a, c)), Nat.add(Nat.add(b, a), c), Nat.add(Nat.add(a, b), c),
    Equal.sym(Nat, Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)), Sim.Sim.nat_add_assoc(b, a, c)),
    Equal.cong(Nat, Nat, x => Nat.add(x, c), Nat.add(b, a), Nat.add(a, b), CSim.nat_add_comm(b, a)))

def CSim.nat_pred(x: Nat) -> Nat:
  match x:
    case 0n: 0n
    case 1n+p: p

def CSim.nat_pred_inj(+a: Nat, +b: Nat, h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, x => CSim.nat_pred(x), 1n+a, 1n+b, h)

def CSim.nat_zero_ne_succ(-G: Type, +p: Nat, h: {0n == 1n+p : Nat}) -> G:
  Sim.Sim.ft(G, Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), 0n, 1n+p, h))

def CSim.nat_le_refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: CSim.nat_le_refl(p)

def CSim.nat_le_succ_r(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+ap 0n: Sim.Sim.ft({Nat.is_le(1n+ap, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: CSim.nat_le_succ_r(ap, bp, h)

def CSim.nat_lt_of_le_lt(a: Nat, b: Nat, c: Nat,
  h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}
) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case _ 0n 0n: Sim.Sim.ft({Nat.is_lt(a, 0n) == True{} : Bool}, h2)
    case _ 1n+_ 0n: Sim.Sim.ft({Nat.is_lt(a, 0n) == True{} : Bool}, h2)
    case 0n _ 1n+_: {==}
    case 1n+ap 0n 1n+cp: Sim.Sim.ft({Nat.is_lt(1n+ap, 1n+cp) == True{} : Bool}, h1)
    case 1n+ap 1n+bp 1n+cp: CSim.nat_lt_of_le_lt(ap, bp, cp, h1, h2)

def CSim.nat_lt_of_lt_le(a: Nat, b: Nat, c: Nat,
  h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_le(b, c) == True{} : Bool}
) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case _ 0n _: Sim.Sim.ft({Nat.is_lt(a, c) == True{} : Bool}, h1)
    case 0n 1n+_ 0n: Sim.Sim.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+_ 1n+_: {==}
    case 1n+ap 1n+bp 0n: Sim.Sim.ft({Nat.is_lt(1n+ap, 0n) == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp: CSim.nat_lt_of_lt_le(ap, bp, cp, h1, h2)

def CSim.nat_lt_add_succ(a: Nat, +j: Nat) -> {Nat.is_lt(a, Nat.add(a, 1n+j)) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: CSim.nat_lt_add_succ(p, j)

def CSim.nat_add_lt_l(a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(b, c) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, b), Nat.add(a, c)) == True{} : Bool}:
  match a:
    case 0n: h
    case 1n+p: CSim.nat_add_lt_l(p, b, c, h)

def CSim.nat_ne_of_lt(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case _ 0n: Sim.Sim.ft({Nat.is_eq(a, 0n) == False{} : Bool}, h)
    case 0n 1n+_: {==}
    case 1n+ap 1n+bp: CSim.nat_ne_of_lt(ap, bp, h)

def CSim.nat_ne_sym(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n: h
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: CSim.nat_ne_sym(ap, bp, h)

def CSim.bool_or_cases(-G: Type, a: Bool, b: Bool,
  hor: {Bool.or(a, b) == True{} : Bool},
  ha: {a == True{} : Bool} -> G,
  hb: {b == True{} : Bool} -> G
) -> G:
  match a:
    case True{}: ha({==})
    case False{}: hb(hor)

def CSim.bool_or_r_true(a: Bool, +b: Bool, hb: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: hb

# List helpers for argument passing (`take`, `drop`, `reverse`, `locals_of`)
def CSim.len_locals_of(vs: List<&2, Word(64n)>) ->
  {List.length(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vs)) == List.length(&2, Word(64n), vs) : Nat}:
  match vs:
    case Nil{}: {==}
    case Con{_, t}:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, Sx.Wasm.Value, Sim.Sim.locals_of(t)), List.length(&2, Word(64n), t),
        CSim.len_locals_of(t))

def CSim.rev_go_append(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +acc: List<&2, A>) ->
  {List.reverse.go(&2, A, xs, List.append(&2, A, ys, acc)) ==
   List.append(&2, A, List.reverse.go(&2, A, xs, ys), acc) : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{h, t}: CSim.rev_go_append(A, t, Con{h, ys}, acc)

def CSim.rev_go_eq(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
  {List.reverse.go(&2, A, xs, acc) == List.append(&2, A, List.reverse(&2, A, xs), acc) : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{h, t}: CSim.rev_go_append(A, t, [h], acc)

def CSim.rev_go_len(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
  {List.length(&2, A, List.reverse.go(&2, A, xs, acc)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, acc)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{h, +t}:
      Equal.trans(Nat,
        List.length(&2, A, List.reverse.go(&2, A, t, Con{h, acc})),
        Nat.add(List.length(&2, A, t), 1n+List.length(&2, A, acc)),
        1n+Nat.add(List.length(&2, A, t), List.length(&2, A, acc)),
        CSim.rev_go_len(A, t, Con{h, acc}),
        Sim.Sim.nat_add_succ_r(List.length(&2, A, t), List.length(&2, A, acc)))

def CSim.len_rev(-A: Data, +xs: List<&2, A>) ->
  {List.length(&2, A, List.reverse(&2, A, xs)) == List.length(&2, A, xs) : Nat}:
  Equal.trans(Nat,
    List.length(&2, A, List.reverse.go(&2, A, xs, Nil{})),
    Nat.add(List.length(&2, A, xs), 0n),
    List.length(&2, A, xs),
    CSim.rev_go_len(A, xs, Nil{}),
    Sim.Sim.nat_add_zero_r(List.length(&2, A, xs)))

def CSim.rev_go_rev(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
  {List.reverse(&2, A, List.reverse.go(&2, A, xs, acc)) == List.append(&2, A, List.reverse(&2, A, acc), xs) : List<&2, A>}:
  match xs:
    case Nil{}:
      Equal.sym(List<&2, A>, List.append(&2, A, List.reverse(&2, A, acc), Nil{}), List.reverse(&2, A, acc),
        Sim.Sim.append_nil_r(A, List.reverse(&2, A, acc)))
    case Con{+h, +t}:
      Equal.trans(List<&2, A>,
        List.reverse(&2, A, List.reverse.go(&2, A, t, Con{h, acc})),
        List.append(&2, A, List.reverse(&2, A, Con{h, acc}), t),
        List.append(&2, A, List.reverse(&2, A, acc), Con{h, t}),
        CSim.rev_go_rev(A, t, Con{h, acc}),
        Equal.trans(List<&2, A>,
          List.append(&2, A, List.reverse.go(&2, A, acc, [h]), t),
          List.append(&2, A, List.append(&2, A, List.reverse(&2, A, acc), [h]), t),
          List.append(&2, A, List.reverse(&2, A, acc), Con{h, t}),
          Equal.cong(List<&2, A>, List<&2, A>, z => List.append(&2, A, z, t),
            List.reverse.go(&2, A, acc, [h]), List.append(&2, A, List.reverse(&2, A, acc), [h]),
            CSim.rev_go_eq(A, acc, [h])),
          Sim.Sim.append_assoc(A, List.reverse(&2, A, acc), [h], t)))

def CSim.rev_rev(-A: Data, xs: List<&2, A>) ->
  {List.reverse(&2, A, List.reverse(&2, A, xs)) == xs : List<&2, A>}:
  CSim.rev_go_rev(A, xs, Nil{})

def CSim.take_append_exact(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.take(&2, A, List.append(&2, A, xs, ys), List.length(&2, A, xs)) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      Sim.Sim.list_take_zero(A, ys)
    case Con{h, t}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{h, r},
        List.take(&2, A, List.append(&2, A, t, ys), List.length(&2, A, t)), t,
        CSim.take_append_exact(A, t, ys))

def CSim.drop_append_exact(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.drop(&2, A, List.append(&2, A, xs, ys), List.length(&2, A, xs)) == ys : List<&2, A>}:
  match xs:
    case Nil{}:
      Sim.Sim.list_drop_zero(A, ys)
    case Con{_, t}:
      CSim.drop_append_exact(A, t, ys)

# Store, global 3, and page-monotonicity helpers
def CSim.store_tables_with_mem(s: Ex.Wasm.Store, x: U32, m: Mm.Wasm.Mem) ->
  {Ex.Wasm.Store.tables(Ex.Wasm.Store.with_mem(s, x, m)) == Ex.Wasm.Store.tables(s) : List<&2, Ex.Wasm.Tab>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def CSim.store_tables_with_globals(s: Ex.Wasm.Store, gs: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.Store.tables(Ex.Wasm.Store.with_globals(s, gs)) == Ex.Wasm.Store.tables(s) : List<&2, Ex.Wasm.Tab>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def CSim.len_put_if(-A: Data, z: Bool, x: A, y: A, +rest: List<&2, A>, more: Unit -> List<&2, A>,
  hm: {List.length(&2, A, more(Unit{})) == List.length(&2, A, rest) : Nat}
) -> {List.length(&2, A, Ex.Wasm.put.if(A, z, x, y, rest, more)) == 1n+List.length(&2, A, rest) : Nat}:
  match z:
    case True{}: {==}
    case False{}: Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, A, more(Unit{})), List.length(&2, A, rest), hm)

def CSim.len_put(-A: Data, xs: List<&2, A>, +i: U32, +y: A) ->
  {List.length(&2, A, Ex.Wasm.put(A, xs, i, y)) == List.length(&2, A, xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{x, +rest}:
      CSim.len_put_if(A, U32.is_zero(i), x, y, rest, u => Ex.Wasm.put(A, rest, U32.sub(i, 1), y),
        CSim.len_put(A, rest, U32.sub(i, 1), y))

def CSim.at_put_same3(gs: List<&2, Sx.Wasm.Value>, +v: Sx.Wasm.Value,
  hlt: {Nat.is_lt(3n, List.length(&2, Sx.Wasm.Value, gs)) == True{} : Bool}
) -> {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put(Sx.Wasm.Value, gs, 3, v), 3) == Some{v} : Maybe<&2, Sx.Wasm.Value>}:
  match gs:
    case Nil{}:
      Sim.Sim.ft({None{} == Some{v} : Maybe<&2, Sx.Wasm.Value>}, hlt)
    case Con{_, Nil{}}:
      Sim.Sim.ft({None{} == Some{v} : Maybe<&2, Sx.Wasm.Value>}, hlt)
    case Con{_, Con{_, Nil{}}}:
      Sim.Sim.ft({None{} == Some{v} : Maybe<&2, Sx.Wasm.Value>}, hlt)
    case Con{_, Con{_, Con{_, Nil{}}}}:
      Sim.Sim.ft({None{} == Some{v} : Maybe<&2, Sx.Wasm.Value>}, hlt)
    case Con{_, Con{_, Con{_, Con{_, _}}}}:
      {==}

def CSim.size_bytes_mono(+p1: Word(64n), +p2: Word(64n),
  hp: {Cmp.is_le(Word.cmp(64n, p1, p2)) == True{} : Bool}
) -> {Cmp.is_le(Word.cmp(80n, Mm.Wasm.Mem.size_bytes(p1), Mm.Wasm.Mem.size_bytes(p2))) == True{} : Bool}:
  +ec = Equal.trans(Cmp,
    Word.cmp(80n, Mm.Wasm.Mem.size_bytes(p1), Mm.Wasm.Mem.size_bytes(p2)),
    Sim.Sim.cmp_seq(Word.cmp(16n, Word.zero(16n), Word.zero(16n)), Word.cmp(64n, p1, p2)),
    Word.cmp(64n, p1, p2),
    Sim.Sim.word_cmp_cat(16n, 64n, Word.zero(16n), p1, Word.zero(16n), p2),
    Sim.Sim.cmp_seq_eq_l(Word.cmp(64n, p1, p2)))
  Equal.trans(Bool,
    Cmp.is_le(Word.cmp(80n, Mm.Wasm.Mem.size_bytes(p1), Mm.Wasm.Mem.size_bytes(p2))),
    Cmp.is_le(Word.cmp(64n, p1, p2)), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c),
      Word.cmp(80n, Mm.Wasm.Mem.size_bytes(p1), Mm.Wasm.Mem.size_bytes(p2)), Word.cmp(64n, p1, p2), ec), hp)

def CSim.mem_fits_mono(+p1: Word(64n), +p2: Word(64n), +start: Word(80n), +len: Word(64n),
  hp: {Cmp.is_le(Word.cmp(64n, p1, p2)) == True{} : Bool},
  hf: {Mm.Wasm.Mem.fits(p1, start, len) == True{} : Bool}
) -> {Mm.Wasm.Mem.fits(p2, start, len) == True{} : Bool}:
  Sim.Sim.word_cmp_le_trans(80n, Word.add(80n, start, Mm.Wasm.Mem.wide(len)),
    Mm.Wasm.Mem.size_bytes(p1), Mm.Wasm.Mem.size_bytes(p2), hf, CSim.size_bytes_mono(p1, p2, hp))

def CSim.expr_ok_mono(
  e: Ir.Bir.Expr, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p1: Word(64n), +p2: Word(64n),
  +hp: {Cmp.is_le(Word.cmp(64n, p1, p2)) == True{} : Bool},
  +hok: {Sim.Sim.expr_ok(e, regs, mem, p1) == True{} : Bool}
) -> {Sim.Sim.expr_ok(e, regs, mem, p2) == True{} : Bool}:
  match e:
    case Ir.Bir.Expr.const64{_}: {==}
    case Ir.Bir.Expr.get{_}: hok
    case Ir.Bir.Expr.op{_, +a, +b}:
      +ha = CSim.expr_ok_mono(a, regs, mem, p1, p2, hp, Sim.Sim.and_l(Sim.Sim.expr_ok(a, regs, mem, p1), Sim.Sim.expr_ok(b, regs, mem, p1), hok))
      +hb = CSim.expr_ok_mono(b, regs, mem, p1, p2, hp, Sim.Sim.and_r(Sim.Sim.expr_ok(a, regs, mem, p1), Sim.Sim.expr_ok(b, regs, mem, p1), hok))
      %Equal.sym(Bool, Sim.Sim.expr_ok(a, regs, mem, p2), True{}, ha) : {Bool.and(_, Sim.Sim.expr_ok(b, regs, mem, p2)) == True{} : Bool}
      hb
    case Ir.Bir.Expr.eqz{+a}:
      CSim.expr_ok_mono(a, regs, mem, p1, p2, hp, hok)
    case Ir.Bir.Expr.load64{+addr, +off}:
      +va = Sm.Sem.eval_expr(addr, regs, mem)
      +a64 = Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))
      +st = Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off)))
      +ha = CSim.expr_ok_mono(addr, regs, mem, p1, p2, hp,
        Sim.Sim.and_l(Sim.Sim.expr_ok(addr, regs, mem, p1), Mm.Wasm.Mem.fits(p1, st, Sd.Word.from_nat(64n, 8n)), hok))
      +hf = CSim.mem_fits_mono(p1, p2, st, Sd.Word.from_nat(64n, 8n), hp,
        Sim.Sim.and_r(Sim.Sim.expr_ok(addr, regs, mem, p1), Mm.Wasm.Mem.fits(p1, st, Sd.Word.from_nat(64n, 8n)), hok))
      %Equal.sym(Bool, Sim.Sim.expr_ok(addr, regs, mem, p2), True{}, ha) :
        {Bool.and(_, Mm.Wasm.Mem.fits(p2, st, Sd.Word.from_nat(64n, 8n))) == True{} : Bool}
      hf
    case Ir.Bir.Expr.load32{+addr, +off}:
      +va = Sm.Sem.eval_expr(addr, regs, mem)
      +a64 = Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))
      +st = Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off)))
      +ha = CSim.expr_ok_mono(addr, regs, mem, p1, p2, hp,
        Sim.Sim.and_l(Sim.Sim.expr_ok(addr, regs, mem, p1), Mm.Wasm.Mem.fits(p1, st, Sd.Word.from_nat(64n, 4n)), hok))
      +hf = CSim.mem_fits_mono(p1, p2, st, Sd.Word.from_nat(64n, 4n), hp,
        Sim.Sim.and_r(Sim.Sim.expr_ok(addr, regs, mem, p1), Mm.Wasm.Mem.fits(p1, st, Sd.Word.from_nat(64n, 4n)), hok))
      %Equal.sym(Bool, Sim.Sim.expr_ok(addr, regs, mem, p2), True{}, ha) :
        {Bool.and(_, Mm.Wasm.Mem.fits(p2, st, Sd.Word.from_nat(64n, 4n))) == True{} : Bool}
      hf
    case Ir.Bir.Expr.simd_eq{_, _, _}: hok
    case Ir.Bir.Expr.hash64{_, _}: hok

# Multi-expression argument list evaluation (`CSim.exprs_sim`)
def CSim.exprs_steps(es: List<&2, Ir.Bir.Expr>) -> Nat:
  match es:
    case Nil{}: 0n
    case Con{h, t}: Nat.add(Sim.Sim.expr_steps(h), CSim.exprs_steps(t))

def CSim.exprs_ok(es: List<&2, Ir.Bir.Expr>, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +pages: Word(64n)) -> Bool:
  match es:
    case Nil{}: True{}
    case Con{h, t}: Sim.Sim.expr_ok(h, regs, mem, pages) && CSim.exprs_ok(t, regs, mem, pages)

def CSim.exprs_ok_mono(
  es: List<&2, Ir.Bir.Expr>, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p1: Word(64n), +p2: Word(64n),
  +hp: {Cmp.is_le(Word.cmp(64n, p1, p2)) == True{} : Bool},
  +hok: {CSim.exprs_ok(es, regs, mem, p1) == True{} : Bool}
) -> {CSim.exprs_ok(es, regs, mem, p2) == True{} : Bool}:
  match es:
    case Nil{}: {==}
    case Con{+h, +t}:
      +hh = CSim.expr_ok_mono(h, regs, mem, p1, p2, hp, Sim.Sim.and_l(Sim.Sim.expr_ok(h, regs, mem, p1), CSim.exprs_ok(t, regs, mem, p1), hok))
      +ht = CSim.exprs_ok_mono(t, regs, mem, p1, p2, hp, Sim.Sim.and_r(Sim.Sim.expr_ok(h, regs, mem, p1), CSim.exprs_ok(t, regs, mem, p1), hok))
      %Equal.sym(Bool, Sim.Sim.expr_ok(h, regs, mem, p2), True{}, hh) : {Bool.and(_, CSim.exprs_ok(t, regs, mem, p2)) == True{} : Bool}
      ht

def CSim.exprs_sim(
  es: List<&2, Ir.Bir.Expr>, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +s: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(s, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes),
  +hok: {CSim.exprs_ok(es, regs, mem, pages) == True{} : Bool}
) -> {Sim.Sim.run(CSim.exprs_steps(es), fx,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(es), rest), labels, results, stack, Sim.Sim.locals_of(regs)}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results,
          List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(Sm.Sem.eval_exprs(es, regs, mem))), stack),
          Sim.Sim.locals_of(regs)}, s}
      : Ex.Wasm.Step}:
  match es:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hokh = Sim.Sim.and_l(Sim.Sim.expr_ok(h, regs, mem, pages), CSim.exprs_ok(t, regs, mem, pages), hok)
      +hokt = Sim.Sim.and_r(Sim.Sim.expr_ok(h, regs, mem, pages), CSim.exprs_ok(t, regs, mem, pages), hok)
      +vh = Sm.Sem.eval_expr(h, regs, mem)
      +vt = Sm.Sem.eval_exprs(t, regs, mem)
      +rest_h = Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(t), rest)
      +eassoc = Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(h), Sim.Sim.ast_exprs(t), rest)
      +es_eq = Equal.trans(List<&2, Sx.Wasm.Value>,
        List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt)), Con{Sx.Wasm.Value.i64{vh}, stack}),
        List.append(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt)), [Sx.Wasm.Value.i64{vh}]), stack),
        List.append(&2, Sx.Wasm.Value, List.reverse.go(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt), [Sx.Wasm.Value.i64{vh}]), stack),
        Equal.sym(List<&2, Sx.Wasm.Value>,
          List.append(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt)), [Sx.Wasm.Value.i64{vh}]), stack),
          List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt)), Con{Sx.Wasm.Value.i64{vh}, stack}),
          Sim.Sim.append_assoc(Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt)), [Sx.Wasm.Value.i64{vh}], stack)),
        Equal.cong(List<&2, Sx.Wasm.Value>, List<&2, Sx.Wasm.Value>, z => List.append(&2, Sx.Wasm.Value, z, stack),
          List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt)), [Sx.Wasm.Value.i64{vh}]),
          List.reverse.go(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt), [Sx.Wasm.Value.i64{vh}]),
          Equal.sym(List<&2, Sx.Wasm.Value>,
            List.reverse.go(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt), [Sx.Wasm.Value.i64{vh}]),
            List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt)), [Sx.Wasm.Value.i64{vh}]),
            CSim.rev_go_eq(Sx.Wasm.Value, Sim.Sim.locals_of(vt), [Sx.Wasm.Value.i64{vh}]))))
      %Equal.sym(List<&2, Sx.Wasm.Instr>,
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(Con{h, t}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(h), rest_h), eassoc) :
        {Sim.Sim.run(Nat.add(Sim.Sim.expr_steps(h), CSim.exprs_steps(t)), fx,
          Ex.Wasm.Frame{_, labels, results, stack, Sim.Sim.locals_of(regs)}, s) ==
         Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results,
           List.append(&2, Sx.Wasm.Value, List.reverse.go(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt), [Sx.Wasm.Value.i64{vh}]), stack),
           Sim.Sim.locals_of(regs)}, s} : Ex.Wasm.Step}
      %es_eq :
        {Sim.Sim.run(Nat.add(Sim.Sim.expr_steps(h), CSim.exprs_steps(t)), fx,
          Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(h), rest_h), labels, results, stack, Sim.Sim.locals_of(regs)}, s) ==
         Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, _, Sim.Sim.locals_of(regs)}, s} : Ex.Wasm.Step}
      Sim.Sim.run_compose_next(Sim.Sim.expr_steps(h), CSim.exprs_steps(t), fx,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(h), rest_h), labels, results, stack, Sim.Sim.locals_of(regs)}, s,
        Ex.Wasm.Frame{rest_h, labels, results, Con{Sx.Wasm.Value.i64{vh}, stack}, Sim.Sim.locals_of(regs)}, s,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results,
          List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vt)), Con{Sx.Wasm.Value.i64{vh}, stack}),
          Sim.Sim.locals_of(regs)}, s},
        Sim.Sim.expr_sim(h, fx, rest_h, labels, results, stack, regs, mem, s, pages, max, bytes, hmem0, hp, hagree, hokh),
        CSim.exprs_sim(t, fx, rest, labels, results, Con{Sx.Wasm.Value.i64{vh}, stack}, regs, mem, s, pages, max, bytes, hmem0, hp, hagree, hokt))

# Multi-frame `Wasm.call.go` return & stepping primitives
def CSim.call_after_return(
  rem: Nat, n: Nat, fx: Ex.Wasm.Fixed, rs: List<&2, Sx.Wasm.Value>,
  callers: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>
) -> Wm.Wasm.Call:
  match callers:
    case Nil{}:
      Wm.Wasm.Call.done{rs, s, cs, n}
    case Con{Ex.Wasm.Frame{code, labels, results, stack, locals}, rest}:
      Wm.Wasm.call.go(rem, n, fx,
        Con{Ex.Wasm.Frame{code, labels, results,
          List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack), locals}, rest},
        s, cs)

def CSim.step_to_call_next(
  +rem: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +f1: Ex.Wasm.Frame, +callers: List<&2, Ex.Wasm.Frame>,
  +s1: Ex.Wasm.Store, +cs: List<&2, Nat>, +f2: Ex.Wasm.Frame, +s2: Ex.Wasm.Store,
  h: {Ex.Wasm.step(fx, f1, s1) == Ex.Wasm.Step.next{f2, s2} : Ex.Wasm.Step}
) -> {Wm.Wasm.call.go(1n+rem, n, fx, Con{f1, callers}, s1, cs) ==
      Wm.Wasm.call.go(rem, 1n+n, fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call}:
  %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step(fx, f1, s1), Ex.Wasm.Step.next{f2, s2}, h) :
    {Wm.Wasm.call.stepped(_, callers, cs, 1n+n, fs => st => c => Wm.Wasm.call.go(rem, 1n+n, fx, fs, st, c)) ==
     Wm.Wasm.call.go(rem, 1n+n, fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call}
  {==}

def CSim.call_return_eq_after(
  +rem: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +rs: List<&2, Sx.Wasm.Value>,
  callers: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>
) -> {Wm.Wasm.call.return(rs, callers, s, cs, n, fs => st => c => Wm.Wasm.call.go(rem, n, fx, fs, st, c)) ==
      CSim.call_after_return(rem, n, fx, rs, callers, s, cs) : Wm.Wasm.Call}:
  match callers:
    case Nil{}: {==}
    case Con{Ex.Wasm.Frame{_, _, _, _, _}, _}: {==}

def CSim.step_to_call_done(
  +rem: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +f1: Ex.Wasm.Frame, +callers: List<&2, Ex.Wasm.Frame>,
  +s1: Ex.Wasm.Store, +cs: List<&2, Nat>, +rs: List<&2, Sx.Wasm.Value>, +s2: Ex.Wasm.Store,
  h: {Ex.Wasm.step(fx, f1, s1) == Ex.Wasm.Step.done{rs, s2} : Ex.Wasm.Step}
) -> {Wm.Wasm.call.go(1n+rem, n, fx, Con{f1, callers}, s1, cs) ==
      CSim.call_after_return(rem, 1n+n, fx, rs, callers, s2, cs) : Wm.Wasm.Call}:
  %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step(fx, f1, s1), Ex.Wasm.Step.done{rs, s2}, h) :
    {Wm.Wasm.call.stepped(_, callers, cs, 1n+n, fs => st => c => Wm.Wasm.call.go(rem, 1n+n, fx, fs, st, c)) ==
     CSim.call_after_return(rem, 1n+n, fx, rs, callers, s2, cs) : Wm.Wasm.Call}
  CSim.call_return_eq_after(rem, 1n+n, fx, rs, callers, s2, cs)

def CSim.step_halt_call(
  +rem: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +status: U32, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>
) -> {Wm.Wasm.call.go(Nat.add(4n, rem), n, fx,
        Con{Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{status}},
            Con{Sx.Wasm.Instr.global_set{3},
              Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}},
                Con{Sx.Wasm.Instr.return{}, rest}}}},
          labels, 1n, stack, locals}, callers}, s, cs) ==
      CSim.call_after_return(rem, Nat.add(4n, n), fx, [Sx.Wasm.Value.i64{Word.zero(64n)}], callers,
        Ex.Wasm.Store.with_globals(s, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), 3, Sx.Wasm.Value.i32{status})), cs)
      : Wm.Wasm.Call}:
  +s2 = Ex.Wasm.Store.with_globals(s, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), 3, Sx.Wasm.Value.i32{status}))
  +f3 = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return{}, rest}, labels, 1n, Con{Sx.Wasm.Value.i64{Word.zero(64n)}, stack}, locals} : Ex.Wasm.Frame}
  +hret : {Ex.Wasm.step(fx, f3, s2) == Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{Word.zero(64n)}], s2} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.results(Con{Sx.Wasm.Value.i64{Word.zero(64n)}, stack}, 1n),
       [Sx.Wasm.Value.i64{Word.zero(64n)}], Sim.Sim.results_one(Sx.Wasm.Value.i64{Word.zero(64n)}, stack)) :
       {Ex.Wasm.Step.done{_, s2} == Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{Word.zero(64n)}], s2} : Ex.Wasm.Step}; {==})
  Equal.trans(Wm.Wasm.Call,
    Wm.Wasm.call.go(Nat.add(4n, rem), n, fx,
      Con{Ex.Wasm.Frame{
        Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{status}},
          Con{Sx.Wasm.Instr.global_set{3},
            Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}},
              Con{Sx.Wasm.Instr.return{}, rest}}}},
        labels, 1n, stack, locals}, callers}, s, cs),
    Wm.Wasm.call.go(1n+rem, 3n+n, fx, Con{f3, callers}, s2, cs),
    CSim.call_after_return(rem, Nat.add(4n, n), fx, [Sx.Wasm.Value.i64{Word.zero(64n)}], callers, s2, cs),
    {==},
    CSim.step_to_call_done(rem, 3n+n, fx, f3, callers, s2, cs, [Sx.Wasm.Value.i64{Word.zero(64n)}], s2, hret))

# ==============================================================================
# 4. Bulk `Bir.Stmt.mem_copy{dst, src, len}` Proof (`memory.copy 0 0`)
# ==============================================================================

# Safe non-overlap (or downward copy) condition under which Wasm's buffered
# `memory.copy` and Bir's in-place `Sem.mem_copy.go` produce identical bytes.
def CSim.mem_copy_nonoverlap(+d: Nat, +s: Nat, n: Nat) -> Bool:
  Nat.is_le(d, s) || Nat.is_le(Nat.add(s, n), d)

def CSim.byte_get_set_ne(mem: List<&2, Word(8n)>, a: Nat, b: Nat, +v: Word(8n),
  hne: {Nat.is_eq(a, b) == False{} : Bool}
) -> {Sm.Sem.byte_get(Sm.Sem.byte_set(mem, a, v), b) == Sm.Sem.byte_get(mem, b) : Word(8n)}:
  match mem a b:
    case Nil{} 0n 0n: Sim.Sim.tf({v == Word.zero(8n) : Word(8n)}, hne)
    case Nil{} 0n 1n+_: {==}
    case Nil{} 1n+_ 0n: {==}
    case Nil{} 1n+ap 1n+bp: CSim.byte_get_set_ne(Nil{}, ap, bp, v, hne)
    case Con{_, _} 0n 0n: Sim.Sim.tf({v == Sm.Sem.byte_get(mem, 0n) : Word(8n)}, hne)
    case Con{_, _} 0n 1n+_: {==}
    case Con{_, _} 1n+_ 0n: {==}
    case Con{_, rest} 1n+ap 1n+bp: CSim.byte_get_set_ne(rest, ap, bp, v, hne)

# Unary iteration corresponding to `Sd.Word.times(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, ...)`
def CSim.iter_step(r: Mm.Wasm.Mem.Run) -> Mm.Wasm.Mem.Run:
  match r:
    case Mm.Wasm.Mem.Run{+is64, +a, m, s}:
      match s:
        case Mm.Wasm.Mem.Src.bytes{+s64, +sa, +sm}:
          Mm.Wasm.Mem.Run{is64, Word.inc(64n, a), Mm.Wasm.Bytes.set(is64, a, m, Mm.Wasm.Bytes.get(s64, sa, sm)),
            Mm.Wasm.Mem.Src.bytes{s64, Word.inc(64n, sa), sm}}
        case other:
          Mm.Wasm.Mem.Run{is64, a, m, other}

def CSim.iter_run(k: Nat, r: Mm.Wasm.Mem.Run) -> Mm.Wasm.Mem.Run:
  match k:
    case 0n: r
    case 1n+p: CSim.iter_run(p, CSim.iter_step(r))

def CSim.iter_run_add(k1: Nat, +k2: Nat, r: Mm.Wasm.Mem.Run) ->
  {CSim.iter_run(Nat.add(k1, k2), r) == CSim.iter_run(k2, CSim.iter_run(k1, r)) : Mm.Wasm.Mem.Run}:
  match k1:
    case 0n: {==}
    case 1n+p: CSim.iter_run_add(p, k2, CSim.iter_step(r))

def CSim.nat_double_eq_add(k: Nat) -> {Nat.double(k) == Nat.add(k, k) : Nat}:
  match k:
    case 0n: {==}
    case 1n+(+p):
      Equal.trans(Nat, 2n+Nat.double(p), 2n+Nat.add(p, p), 1n+Nat.add(p, 1n+p),
        Equal.cong(Nat, Nat, x => 2n+x, Nat.double(p), Nat.add(p, p), CSim.nat_double_eq_add(p)),
        Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(p, p), Nat.add(p, 1n+p),
          Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), Sim.Sim.nat_add_succ_r(p, p))))

def CSim.iter_run_double(+k: Nat, +r: Mm.Wasm.Mem.Run) ->
  {CSim.iter_run(Nat.double(k), r) == CSim.iter_run(k, CSim.iter_run(k, r)) : Mm.Wasm.Mem.Run}:
  Equal.trans(Mm.Wasm.Mem.Run, CSim.iter_run(Nat.double(k), r), CSim.iter_run(Nat.add(k, k), r), CSim.iter_run(k, CSim.iter_run(k, r)),
    Equal.cong(Nat, Mm.Wasm.Mem.Run, n => CSim.iter_run(n, r), Nat.double(k), Nat.add(k, k), CSim.nat_double_eq_add(k)),
    CSim.iter_run_add(k, k, r))

def CSim.run_is_bytes(r: Mm.Wasm.Mem.Run) -> Bool:
  match r:
    case Mm.Wasm.Mem.Run{_, _, _, Mm.Wasm.Mem.Src.bytes{_, _, _}}: True{}
    case _: False{}

def CSim.iter_step_pres_bytes(r: Mm.Wasm.Mem.Run, hb: {CSim.run_is_bytes(r) == True{} : Bool}) ->
  {CSim.run_is_bytes(CSim.iter_step(r)) == True{} : Bool}:
  match r:
    case Mm.Wasm.Mem.Run{_, _, _, Mm.Wasm.Mem.Src.bytes{_, _, _}}: {==}
    case Mm.Wasm.Mem.Run{_, _, _, Mm.Wasm.Mem.Src.byte{_}}: hb
    case Mm.Wasm.Mem.Run{_, _, _, Mm.Wasm.Mem.Src.list{_}}: hb

def CSim.iter_run_pres_bytes(k: Nat, +r: Mm.Wasm.Mem.Run, hb: {CSim.run_is_bytes(r) == True{} : Bool}) ->
  {CSim.run_is_bytes(CSim.iter_run(k, r)) == True{} : Bool}:
  match k:
    case 0n: hb
    case 1n+p: CSim.iter_run_pres_bytes(p, CSim.iter_step(r), CSim.iter_step_pres_bytes(r, hb))

def CSim.run_step_eq_iter(r: Mm.Wasm.Mem.Run, hb: {CSim.run_is_bytes(r) == True{} : Bool}) ->
  {Mm.Wasm.Mem.Run.step(r) == Some{CSim.iter_step(r)} : Maybe<&2, Mm.Wasm.Mem.Run>}:
  match r:
    case Mm.Wasm.Mem.Run{_, _, _, Mm.Wasm.Mem.Src.bytes{_, _, _}}: {==}
    case Mm.Wasm.Mem.Run{a, b, c, Mm.Wasm.Mem.Src.byte{d}}:
      Sim.Sim.ft({Mm.Wasm.Mem.Run.step(Mm.Wasm.Mem.Run{a, b, c, Mm.Wasm.Mem.Src.byte{d}}) ==
        Some{CSim.iter_step(Mm.Wasm.Mem.Run{a, b, c, Mm.Wasm.Mem.Src.byte{d}})} : Maybe<&2, Mm.Wasm.Mem.Run>}, hb)
    case Mm.Wasm.Mem.Run{a, b, c, Mm.Wasm.Mem.Src.list{d}}:
      Sim.Sim.ft({Mm.Wasm.Mem.Run.step(Mm.Wasm.Mem.Run{a, b, c, Mm.Wasm.Mem.Src.list{d}}) ==
        Some{CSim.iter_step(Mm.Wasm.Mem.Run{a, b, c, Mm.Wasm.Mem.Src.list{d}})} : Maybe<&2, Mm.Wasm.Mem.Run>}, hb)

def CSim.word_times_go_iter(
  q: Nat, n: Word(q), z: Bool, +r: Mm.Wasm.Mem.Run,
  +ez: {Sd.Word.is_zero(q, n) == z : Bool},
  +hb: {CSim.run_is_bytes(r) == True{} : Bool}
) -> {Sd.Word.times.go(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, q, n, z, Some{r}) ==
      Some{CSim.iter_run(Word.to_nat(q, n), r)} : Maybe<&2, Mm.Wasm.Mem.Run>}:
  match q n z:
    case 0n WNil{} _:
      {==}
    case 1n+(+p) WCon{+b, +t} True{}:
      +hnz = Sim.Sim.word_cmp_eq(1n+p, WCon{b, t}, Word.zero(1n+p), ez)
      +h0 = Equal.trans(Nat, Word.to_nat(1n+p, WCon{b, t}), Word.to_nat(1n+p, Word.zero(1n+p)), 0n,
        Equal.cong(Word(1n+p), Nat, w => Word.to_nat(1n+p, w), WCon{b, t}, Word.zero(1n+p), hnz),
        Sim.Sim.word_to_nat_zero(1n+p))
      %Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), 0n, h0) : {Some{r} == Some{CSim.iter_run(_, r)} : Maybe<&2, Mm.Wasm.Mem.Run>}
      {==}
    case 1n+(+p) WCon{False{}, +t} False{}:
      +zt = Sd.Word.is_zero(p, t)
      +r1 = CSim.iter_run(Word.to_nat(p, t), r)
      +h1 = CSim.word_times_go_iter(p, t, zt, r, {==}, hb)
      +h2 = CSim.word_times_go_iter(p, t, zt, r1, {==}, CSim.iter_run_pres_bytes(Word.to_nat(p, t), r, hb))
      Equal.trans(Maybe<&2, Mm.Wasm.Mem.Run>,
        Sd.Word.times.go(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, p, t, zt,
          Sd.Word.times.go(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, p, t, zt, Some{r})),
        Some{CSim.iter_run(Word.to_nat(p, t), r1)},
        Some{CSim.iter_run(Nat.double(Word.to_nat(p, t)), r)},
        (%Equal.sym(Maybe<&2, Mm.Wasm.Mem.Run>,
           Sd.Word.times.go(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, p, t, zt, Some{r}), Some{r1}, h1) :
           {Sd.Word.times.go(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, p, t, zt, _) == Some{CSim.iter_run(Word.to_nat(p, t), r1)} : Maybe<&2, Mm.Wasm.Mem.Run>}; h2),
        Equal.cong(Mm.Wasm.Mem.Run, Maybe<&2, Mm.Wasm.Mem.Run>, x => Some{x},
          CSim.iter_run(Word.to_nat(p, t), r1), CSim.iter_run(Nat.double(Word.to_nat(p, t)), r),
          Equal.sym(Mm.Wasm.Mem.Run, CSim.iter_run(Nat.double(Word.to_nat(p, t)), r),
            CSim.iter_run(Word.to_nat(p, t), r1), CSim.iter_run_double(Word.to_nat(p, t), r))))
    case 1n+(+p) WCon{True{}, +t} False{}:
      +zt = Sd.Word.is_zero(p, t)
      +r0 = CSim.iter_step(r)
      +hb0 = CSim.iter_step_pres_bytes(r, hb)
      +r1 = CSim.iter_run(Word.to_nat(p, t), r0)
      +h0 = CSim.run_step_eq_iter(r, hb)
      +h1 = CSim.word_times_go_iter(p, t, zt, r0, {==}, hb0)
      +h2 = CSim.word_times_go_iter(p, t, zt, r1, {==}, CSim.iter_run_pres_bytes(Word.to_nat(p, t), r0, hb0))
      %Equal.sym(Maybe<&2, Mm.Wasm.Mem.Run>, Mm.Wasm.Mem.Run.step(r), Some{r0}, h0) :
        {Sd.Word.times.go(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, p, t, zt,
          Sd.Word.times.go(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, p, t, zt, _)) ==
         Some{CSim.iter_run(Nat.double(Word.to_nat(p, t)), r0)} : Maybe<&2, Mm.Wasm.Mem.Run>}
      %Equal.sym(Maybe<&2, Mm.Wasm.Mem.Run>,
        Sd.Word.times.go(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, p, t, zt, Some{r0}), Some{r1}, h1) :
        {Sd.Word.times.go(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, p, t, zt, _) ==
         Some{CSim.iter_run(Nat.double(Word.to_nat(p, t)), r0)} : Maybe<&2, Mm.Wasm.Mem.Run>}
      Equal.trans(Maybe<&2, Mm.Wasm.Mem.Run>,
        Sd.Word.times.go(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, p, t, zt, Some{r1}),
        Some{CSim.iter_run(Word.to_nat(p, t), r1)},
        Some{CSim.iter_run(Nat.double(Word.to_nat(p, t)), r0)},
        h2,
        Equal.cong(Mm.Wasm.Mem.Run, Maybe<&2, Mm.Wasm.Mem.Run>, x => Some{x},
          CSim.iter_run(Word.to_nat(p, t), r1), CSim.iter_run(Nat.double(Word.to_nat(p, t)), r0),
          Equal.sym(Mm.Wasm.Mem.Run, CSim.iter_run(Nat.double(Word.to_nat(p, t)), r0),
            CSim.iter_run(Word.to_nat(p, t), r1), CSim.iter_run_double(Word.to_nat(p, t), r0))))

# Predecessor on arbitrary-width Words with zero-overflow guarantee into wider words
def CSim.word_pred_pad.even.of(
  +k: Nat, +m: Nat, +t: Word(k), +q: Nat, +p: Nat,
  +ep: {1n+Nat.double(q) == p : Nat},
  r: &tp:Word(k) ->
       {Word.inc(Nat.add(k, m), Sd.Word.pad(k, m, tp)) == Sd.Word.pad(k, m, t) : Word(Nat.add(k, m))} &
       {Word.to_nat(k, tp) == q : Nat}
) -> &wp:Word(1n+k) ->
       {Word.inc(1n+Nat.add(k, m), Sd.Word.pad(1n+k, m, wp)) == Sd.Word.pad(1n+k, m, WCon{False{}, t}) : Word(1n+Nat.add(k, m))} &
       {Word.to_nat(1n+k, wp) == p : Nat}:
  (+tp, (einc, enat)) = r
  (WCon{True{}, tp},
    (Equal.cong(Word(Nat.add(k, m)), Word(1n+Nat.add(k, m)), z => WCon{False{}, z},
       Word.inc(Nat.add(k, m), Sd.Word.pad(k, m, tp)), Sd.Word.pad(k, m, t), einc),
     Equal.trans(Nat, 1n+Nat.double(Word.to_nat(k, tp)), 1n+Nat.double(q), p,
       Equal.cong(Nat, Nat, x => 1n+Nat.double(x), Word.to_nat(k, tp), q, enat), ep)))

def CSim.word_pred_pad.even(
  +k: Nat, +m: Nat, +t: Word(k), nt: Nat, +p: Nat,
  +ent: {Word.to_nat(k, t) == nt : Nat},
  h: {Nat.double(Word.to_nat(k, t)) == 1n+p : Nat},
  ih: @q:Nat -> {Word.to_nat(k, t) == 1n+q : Nat} ->
    &tp:Word(k) ->
      {Word.inc(Nat.add(k, m), Sd.Word.pad(k, m, tp)) == Sd.Word.pad(k, m, t) : Word(Nat.add(k, m))} &
      {Word.to_nat(k, tp) == q : Nat}
) -> &wp:Word(1n+k) ->
       {Word.inc(1n+Nat.add(k, m), Sd.Word.pad(1n+k, m, wp)) == Sd.Word.pad(1n+k, m, WCon{False{}, t}) : Word(1n+Nat.add(k, m))} &
       {Word.to_nat(1n+k, wp) == p : Nat}:
  match nt:
    case 0n:
      +h0 : {0n == 1n+p : Nat} =
        (%ent : {Nat.double(_) == 1n+p : Nat}; h)
      CSim.nat_zero_ne_succ(
        &wp:Word(1n+k) ->
          {Word.inc(1n+Nat.add(k, m), Sd.Word.pad(1n+k, m, wp)) == Sd.Word.pad(1n+k, m, WCon{False{}, t}) : Word(1n+Nat.add(k, m))} &
          {Word.to_nat(1n+k, wp) == p : Nat},
        p, h0)
    case 1n+(+q):
      +h2 : {2n+Nat.double(q) == 1n+p : Nat} =
        (%ent : {Nat.double(_) == 1n+p : Nat}; h)
      CSim.word_pred_pad.even.of(k, m, t, q, p, CSim.nat_pred_inj(1n+Nat.double(q), p, h2), ih(q, ent))

def CSim.word_pred_pad(n: Nat, +m: Nat, w: Word(n), +p: Nat, h: {Word.to_nat(n, w) == 1n+p : Nat}) ->
  &wp:Word(n) ->
    {Word.inc(Nat.add(n, m), Sd.Word.pad(n, m, wp)) == Sd.Word.pad(n, m, w) : Word(Nat.add(n, m))} &
    {Word.to_nat(n, wp) == p : Nat}:
  match n w:
    case 0n WNil{}:
      CSim.nat_zero_ne_succ(
        &wp:Word(0n) -> {Word.inc(m, Sd.Word.pad(0n, m, wp)) == Sd.Word.pad(0n, m, WNil{}) : Word(m)} & {Word.to_nat(0n, wp) == p : Nat},
        p, h)
    case 1n+(+k) WCon{True{}, +t}:
      (WCon{False{}, t}, ({==}, CSim.nat_pred_inj(Nat.double(Word.to_nat(k, t)), p, h)))
    case 1n+(+k) WCon{False{}, +t}:
      CSim.word_pred_pad.even(k, m, t, Word.to_nat(k, t), p, {==}, h,
        q => hq => CSim.word_pred_pad(k, m, t, q, hq))

def CSim.word_pad32_48_is_pad34(w: Word(32n)) ->
  {Sd.Word.pad(32n, 48n, w) == Sd.Word.pad(34n, 46n, Sd.Word.pad(32n, 2n, w)) : Word(80n)}:
  Equal.sym(Word(80n), Sd.Word.pad(34n, 46n, Sd.Word.pad(32n, 2n, w)), Sd.Word.pad(32n, 48n, w),
    Sim.Sim.word_pad_pad(32n, 2n, 46n, w))

# General 33-bit address step bound for arbitrary 32-bit remaining length `rem_w`
def CSim.addr33_step_rem(
  +w: Word(33n), +rem_p: Word(32n), +rem_w: Word(32n),
  +einc_rem: {Word.inc(80n, Sd.Word.pad(32n, 48n, rem_p)) == Sd.Word.pad(32n, 48n, rem_w) : Word(80n)},
  +hfit: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, w), Sd.Word.pad(32n, 48n, rem_w)), Sim.Sim.pow2_32_80())) == True{} : Bool}
) -> {w == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, w)) : Word(33n)} &
     {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, w)), Sd.Word.pad(32n, 48n, rem_p)), Sim.Sim.pow2_32_80())) == True{} : Bool}:
  +x80 = Sd.Word.pad(33n, 47n, w)
  +rp80 = Sd.Word.pad(32n, 48n, rem_p)
  +rw80 = Sd.Word.pad(32n, 48n, rem_w)
  +e1 = Equal.trans(Word(80n),
    Word.add(80n, Word.inc(80n, x80), rp80),
    Word.inc(80n, Word.add(80n, x80, rp80)),
    Word.add(80n, x80, rw80),
    Sim.Sim.word_add_inc_l(80n, x80, rp80),
    Equal.trans(Word(80n), Word.inc(80n, Word.add(80n, x80, rp80)), Word.add(80n, x80, Word.inc(80n, rp80)), Word.add(80n, x80, rw80),
      Equal.sym(Word(80n), Word.add(80n, x80, Word.inc(80n, rp80)), Word.inc(80n, Word.add(80n, x80, rp80)), Sim.Sim.word_add_inc_r(80n, x80, rp80)),
      Equal.cong(Word(80n), Word(80n), z => Word.add(80n, x80, z), Word.inc(80n, rp80), rw80, einc_rem)))
  +hfit2 = Equal.trans(Bool,
    Cmp.is_le(Word.cmp(80n, Word.add(80n, Word.inc(80n, x80), rp80), Sim.Sim.pow2_32_80())),
    Cmp.is_le(Word.cmp(80n, Word.add(80n, x80, rw80), Sim.Sim.pow2_32_80())), True{},
    Equal.cong(Word(80n), Bool, z => Cmp.is_le(Word.cmp(80n, z, Sim.Sim.pow2_32_80())),
      Word.add(80n, Word.inc(80n, x80), rp80), Word.add(80n, x80, rw80), e1), hfit)
  +inc34 = Word.inc(34n, Sd.Word.pad(33n, 1n, w))
  +einc = Sim.Sim.word_inc_pad(33n, 46n, w)
  +erp = CSim.word_pad32_48_is_pad34(rem_p)
  +hle_add = Equal.trans(Bool,
    Cmp.is_le(Word.cmp(80n, Word.inc(80n, x80), Word.add(80n, Word.inc(80n, x80), rp80))),
    Cmp.is_le(Word.cmp(80n, Sd.Word.pad(34n, 46n, inc34), Word.add(80n, Sd.Word.pad(34n, 46n, inc34), Sd.Word.pad(34n, 46n, Sd.Word.pad(32n, 2n, rem_p))))),
    True{},
    Equal.trans(Bool,
      Cmp.is_le(Word.cmp(80n, Word.inc(80n, x80), Word.add(80n, Word.inc(80n, x80), rp80))),
      Cmp.is_le(Word.cmp(80n, Sd.Word.pad(34n, 46n, inc34), Word.add(80n, Sd.Word.pad(34n, 46n, inc34), rp80))),
      Cmp.is_le(Word.cmp(80n, Sd.Word.pad(34n, 46n, inc34), Word.add(80n, Sd.Word.pad(34n, 46n, inc34), Sd.Word.pad(34n, 46n, Sd.Word.pad(32n, 2n, rem_p))))),
      Equal.cong(Word(80n), Bool, z => Cmp.is_le(Word.cmp(80n, z, Word.add(80n, z, rp80))),
        Word.inc(80n, x80), Sd.Word.pad(34n, 46n, inc34), einc),
      Equal.cong(Word(80n), Bool, z => Cmp.is_le(Word.cmp(80n, Sd.Word.pad(34n, 46n, inc34), Word.add(80n, Sd.Word.pad(34n, 46n, inc34), z))),
        rp80, Sd.Word.pad(34n, 46n, Sd.Word.pad(32n, 2n, rem_p)), erp)),
    Sim.Sim.word_le_add_pad34(inc34, Sd.Word.pad(32n, 2n, rem_p)))
  +hinc_le = Sim.Sim.word_cmp_le_trans(80n, Word.inc(80n, x80), Word.add(80n, Word.inc(80n, x80), rp80), Sim.Sim.pow2_32_80(), hle_add, hfit2)
  +hlt = Sim.Sim.word_cmp_lt_le_trans(80n, x80, Word.inc(80n, x80), Sim.Sim.pow2_32_80(), Sim.Sim.word_lt_inc_pad33(w), hinc_le)
  +hw = Sim.Sim.word_pad33_low32_high0(w, Sim.Sim.lt_pow2_32_high_zero(x80, hlt))
  +hfit_next = Equal.trans(Bool,
    Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, w)), rp80), Sim.Sim.pow2_32_80())),
    Cmp.is_le(Word.cmp(80n, Word.add(80n, Word.inc(80n, x80), rp80), Sim.Sim.pow2_32_80())), True{},
    Equal.cong(Word(80n), Bool, z => Cmp.is_le(Word.cmp(80n, Word.add(80n, z, rp80), Sim.Sim.pow2_32_80())),
      Sd.Word.pad(33n, 47n, Word.inc(33n, w)), Word.inc(80n, x80),
      Equal.sym(Word(80n), Word.inc(80n, x80), Sd.Word.pad(33n, 47n, Word.inc(33n, w)), Sim.Sim.addr33_inc_80(w, hw))),
    hfit2)
  (hw, hfit_next)

def CSim.run_bytes(r: Mm.Wasm.Mem.Run) -> Mm.Wasm.Bytes:
  match r:
    case Mm.Wasm.Mem.Run{_, _, m, _}: m

def CSim.nat_lt_succ_of_le(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+ap 0n: Sim.Sim.ft({Nat.is_lt(1n+ap, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: CSim.nat_lt_succ_of_le(ap, bp, h)

def CSim.mem_slice(k: Nat, +mem: List<&2, Word(8n)>, +s: Nat) -> List<&2, Word(8n)>:
  match k:
    case 0n: Nil{}
    case 1n+p: Con{Sm.Sem.byte_get(mem, s), CSim.mem_slice(p, mem, 1n+s)}

def CSim.list_head_or(-A: Data, xs: List<&2, A>, +d: A) -> A:
  match xs:
    case Nil{}: d
    case Con{h, _}: h

def CSim.list_tail_or(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}: Nil{}
    case Con{_, t}: t

def CSim.mem_slice_set_outside(
  k: Nat, +mem: List<&2, Word(8n)>, +d: Nat, +b: Word(8n), +s: Nat,
  +h: {Bool.or(Nat.is_lt(d, s), Nat.is_le(Nat.add(s, k), d)) == True{} : Bool}
) -> {CSim.mem_slice(k, Sm.Sem.byte_set(mem, d, b), s) == CSim.mem_slice(k, mem, s) : List<&2, Word(8n)>}:
  match k:
    case 0n: {==}
    case 1n+(+p):
      +hne : {Nat.is_eq(d, s) == False{} : Bool} =
        CSim.bool_or_cases({Nat.is_eq(d, s) == False{} : Bool}, Nat.is_lt(d, s), Nat.is_le(Nat.add(s, 1n+p), d), h,
          hlt => CSim.nat_ne_of_lt(d, s, hlt),
          hge => CSim.nat_ne_sym(s, d, CSim.nat_ne_of_lt(s, d,
            CSim.nat_lt_of_lt_le(s, Nat.add(s, 1n+p), d, CSim.nat_lt_add_succ(s, p), hge))))
      +hnext : {Bool.or(Nat.is_lt(d, 1n+s), Nat.is_le(Nat.add(1n+s, p), d)) == True{} : Bool} =
        CSim.bool_or_cases({Bool.or(Nat.is_lt(d, 1n+s), Nat.is_le(Nat.add(1n+s, p), d)) == True{} : Bool},
          Nat.is_lt(d, s), Nat.is_le(Nat.add(s, 1n+p), d), h,
          hlt => (%Equal.sym(Bool, Nat.is_lt(d, 1n+s), True{}, CSim.nat_lt_of_lt_le(d, s, 1n+s, hlt, CSim.nat_le_succ_r(s, s, CSim.nat_le_refl(s)))) :
                    {Bool.or(_, Nat.is_le(Nat.add(1n+s, p), d)) == True{} : Bool}; {==}),
          hge => CSim.bool_or_r_true(Nat.is_lt(d, 1n+s), Nat.is_le(Nat.add(1n+s, p), d),
            (%Sim.Sim.nat_add_succ_r(s, p) : {Nat.is_le(_, d) == True{} : Bool}; hge)))
      %Equal.sym(Word(8n), Sm.Sem.byte_get(Sm.Sem.byte_set(mem, d, b), s), Sm.Sem.byte_get(mem, s), CSim.byte_get_set_ne(mem, d, s, b, hne)) :
        {Con{_, CSim.mem_slice(p, Sm.Sem.byte_set(mem, d, b), 1n+s)} == Con{Sm.Sem.byte_get(mem, s), CSim.mem_slice(p, mem, 1n+s)} : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Con{Sm.Sem.byte_get(mem, s), t},
        CSim.mem_slice(p, Sm.Sem.byte_set(mem, d, b), 1n+s), CSim.mem_slice(p, mem, 1n+s),
        CSim.mem_slice_set_outside(p, mem, d, b, 1n+s, hnext))

# Core inductive agreement between `CSim.iter_run` and `Sm.Sem.mem_copy.go`
def CSim.iter_run_mem_copy_agree.step2(
  +p: Nat, +rem_p: Word(32n), +d33: Word(33n), +s33: Word(33n),
  +orig_mem: List<&2, Word(8n)>, +orig_bytes: Mm.Wasm.Bytes,
  +cur_mem: List<&2, Word(8n)>, +cur_bytes: Mm.Wasm.Bytes,
  +hp_nat: {Word.to_nat(32n, rem_p) == p : Nat},
  rd: {d33 == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, d33)) : Word(33n)} &
      {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, d33)), Sd.Word.pad(32n, 48n, rem_p)), Sim.Sim.pow2_32_80())) == True{} : Bool},
  rs: {s33 == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, s33)) : Word(33n)} &
      {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, s33)), Sd.Word.pad(32n, 48n, rem_p)), Sim.Sim.pow2_32_80())) == True{} : Bool},
  +hno: {CSim.mem_copy_nonoverlap(Word.to_nat(33n, d33), Word.to_nat(33n, s33), 1n+p) == True{} : Bool},
  +horig: Sim.Sim.MemAgree(orig_mem, orig_bytes),
  +hcur: Sim.Sim.MemAgree(cur_mem, cur_bytes),
  +hsnap: {CSim.mem_slice(1n+p, cur_mem, Word.to_nat(33n, s33)) == CSim.mem_slice(1n+p, orig_mem, Word.to_nat(33n, s33)) : List<&2, Word(8n)>},
  ih: @+rem_p2:Word(32n) -> @+cm1:List<&2, Word(8n)> -> @+cb1:Mm.Wasm.Bytes ->
    {Word.to_nat(32n, rem_p2) == p : Nat} ->
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, d33)), Sd.Word.pad(32n, 48n, rem_p2)), Sim.Sim.pow2_32_80())) == True{} : Bool} ->
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, s33)), Sd.Word.pad(32n, 48n, rem_p2)), Sim.Sim.pow2_32_80())) == True{} : Bool} ->
    {CSim.mem_copy_nonoverlap(Word.to_nat(33n, Word.inc(33n, d33)), Word.to_nat(33n, Word.inc(33n, s33)), p) == True{} : Bool} ->
    Sim.Sim.MemAgree(cm1, cb1) ->
    {CSim.mem_slice(p, cm1, Word.to_nat(33n, Word.inc(33n, s33))) == CSim.mem_slice(p, orig_mem, Word.to_nat(33n, Word.inc(33n, s33))) : List<&2, Word(8n)>} ->
    Sim.Sim.MemAgree(
      Sm.Sem.mem_copy.go(p, cm1, Word.to_nat(33n, Word.inc(33n, d33)), Word.to_nat(33n, Word.inc(33n, s33))),
      CSim.run_bytes(CSim.iter_run(p,
        Mm.Wasm.Mem.Run{False{}, Sd.Word.pad(33n, 31n, Word.inc(33n, d33)), cb1,
          Mm.Wasm.Mem.Src.bytes{False{}, Sd.Word.pad(33n, 31n, Word.inc(33n, s33)), orig_bytes}})))
) -> Sim.Sim.MemAgree(
       Sm.Sem.mem_copy.go(1n+p, cur_mem, Word.to_nat(33n, d33), Word.to_nat(33n, s33)),
       CSim.run_bytes(CSim.iter_run(1n+p,
         Mm.Wasm.Mem.Run{False{}, Sd.Word.pad(33n, 31n, d33), cur_bytes,
           Mm.Wasm.Mem.Src.bytes{False{}, Sd.Word.pad(33n, 31n, s33), orig_bytes}}))):
  (+hdw, +hfd_next) = rd
  (+hsw, +hfs_next) = rs
  +dn = Word.to_nat(33n, d33)
  +sn = Word.to_nat(33n, s33)
  +d64 = Sd.Word.pad(33n, 31n, d33)
  +s64 = Sd.Word.pad(33n, 31n, s33)
  +ed_lo = Sim.Sim.addr33_low32(d33, hdw)
  +es_lo = Sim.Sim.addr33_low32(s33, hsw)
  +ed_inc64 = Sim.Sim.addr33_inc_64(d33, hdw)
  +es_inc64 = Sim.Sim.addr33_inc_64(s33, hsw)
  +ed_incn = Sim.Sim.addr33_inc_nat(d33, hdw)
  +es_incn = Sim.Sim.addr33_inc_nat(s33, hsw)
  +b_cur = Sm.Sem.byte_get(cur_mem, sn)
  +b_wasm = Mm.Wasm.Bytes.get(False{}, s64, orig_bytes)
  +esnap0 : {b_cur == Sm.Sem.byte_get(orig_mem, sn) : Word(8n)} =
    Equal.cong(List<&2, Word(8n)>, Word(8n), xs => CSim.list_head_or(Word(8n), xs, Word.zero(8n)),
      CSim.mem_slice(1n+p, cur_mem, sn), CSim.mem_slice(1n+p, orig_mem, sn), hsnap)
  +eb = Equal.trans(Word(8n), b_wasm, Sm.Sem.byte_get(orig_mem, sn), b_cur,
    Equal.trans(Word(8n), b_wasm, Sm.Sem.byte_get(orig_mem, Word.to_nat(32n, Sd.Word.low(32n, 32n, s64))), Sm.Sem.byte_get(orig_mem, sn),
      Sim.Sim.bytes_get_agree(orig_mem, orig_bytes, s64, horig),
      Equal.cong(Nat, Word(8n), z => Sm.Sem.byte_get(orig_mem, z), Word.to_nat(32n, Sd.Word.low(32n, 32n, s64)), sn, es_lo)),
    Equal.sym(Word(8n), b_cur, Sm.Sem.byte_get(orig_mem, sn), esnap0))
  +mem1 = Sm.Sem.byte_set(cur_mem, dn, b_cur)
  +bs1 = Mm.Wasm.Bytes.set(False{}, d64, cur_bytes, b_cur)
  +hcur1 : Sim.Sim.MemAgree(mem1, bs1) =
    (%ed_lo : Sim.Sim.MemAgree(Sm.Sem.byte_set(cur_mem, _, b_cur), bs1);
     Sim.Sim.bytes_set_agree(cur_mem, cur_bytes, d64, b_cur, hcur))
  +hno_next : {CSim.mem_copy_nonoverlap(Word.to_nat(33n, Word.inc(33n, d33)), Word.to_nat(33n, Word.inc(33n, s33)), p) == True{} : Bool} =
    (%Equal.sym(Nat, Word.to_nat(33n, Word.inc(33n, d33)), 1n+dn, ed_incn) :
       {CSim.mem_copy_nonoverlap(_, Word.to_nat(33n, Word.inc(33n, s33)), p) == True{} : Bool};
     %Equal.sym(Nat, Word.to_nat(33n, Word.inc(33n, s33)), 1n+sn, es_incn) :
       {CSim.mem_copy_nonoverlap(1n+dn, _, p) == True{} : Bool};
     CSim.bool_or_cases({Bool.or(Nat.is_le(1n+dn, 1n+sn), Nat.is_le(Nat.add(1n+sn, p), 1n+dn)) == True{} : Bool},
       Nat.is_le(dn, sn), Nat.is_le(Nat.add(sn, 1n+p), dn), hno,
       hle => (%Equal.sym(Bool, Nat.is_le(dn, sn), True{}, hle) : {Bool.or(_, Nat.is_le(Nat.add(1n+sn, p), 1n+dn)) == True{} : Bool}; {==}),
       hge =>
         +hge2 : {Nat.is_le(1n+Nat.add(sn, p), 1n+dn) == True{} : Bool} =
           CSim.nat_le_succ_r(1n+Nat.add(sn, p), dn,
             (%Sim.Sim.nat_add_succ_r(sn, p) : {Nat.is_le(_, dn) == True{} : Bool}; hge))
         CSim.bool_or_r_true(Nat.is_le(dn, sn), Nat.is_le(1n+Nat.add(sn, p), 1n+dn), hge2)))
  +hout : {Bool.or(Nat.is_lt(dn, 1n+sn), Nat.is_le(Nat.add(1n+sn, p), dn)) == True{} : Bool} =
    CSim.bool_or_cases({Bool.or(Nat.is_lt(dn, 1n+sn), Nat.is_le(Nat.add(1n+sn, p), dn)) == True{} : Bool},
      Nat.is_le(dn, sn), Nat.is_le(Nat.add(sn, 1n+p), dn), hno,
      hle => (%Equal.sym(Bool, Nat.is_lt(dn, 1n+sn), True{}, CSim.nat_lt_succ_of_le(dn, sn, hle)) :
                {Bool.or(_, Nat.is_le(Nat.add(1n+sn, p), dn)) == True{} : Bool}; {==}),
      hge => CSim.bool_or_r_true(Nat.is_lt(dn, 1n+sn), Nat.is_le(Nat.add(1n+sn, p), dn),
        (%Sim.Sim.nat_add_succ_r(sn, p) : {Nat.is_le(_, dn) == True{} : Bool}; hge)))
  +hsnap1_base = Equal.trans(List<&2, Word(8n)>,
    CSim.mem_slice(p, mem1, 1n+sn),
    CSim.mem_slice(p, cur_mem, 1n+sn),
    CSim.mem_slice(p, orig_mem, 1n+sn),
    CSim.mem_slice_set_outside(p, cur_mem, dn, b_cur, 1n+sn, hout),
    Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => CSim.list_tail_or(Word(8n), xs),
      CSim.mem_slice(1n+p, cur_mem, sn), CSim.mem_slice(1n+p, orig_mem, sn), hsnap))
  +hsnap1 : {CSim.mem_slice(p, mem1, Word.to_nat(33n, Word.inc(33n, s33))) == CSim.mem_slice(p, orig_mem, Word.to_nat(33n, Word.inc(33n, s33))) : List<&2, Word(8n)>} =
    (%Equal.sym(Nat, Word.to_nat(33n, Word.inc(33n, s33)), 1n+sn, es_incn) :
       {CSim.mem_slice(p, mem1, _) == CSim.mem_slice(p, orig_mem, _) : List<&2, Word(8n)>}; hsnap1_base)
  +ih_res = ih(rem_p, mem1, bs1, hp_nat, hfd_next, hfs_next, hno_next, hcur1, hsnap1)
  %Equal.sym(Word(8n), b_wasm, b_cur, eb) :
    Sim.Sim.MemAgree(
      Sm.Sem.mem_copy.go(p, mem1, 1n+dn, 1n+sn),
      CSim.run_bytes(CSim.iter_run(p,
        Mm.Wasm.Mem.Run{False{}, Word.inc(64n, d64), Mm.Wasm.Bytes.set(False{}, d64, cur_bytes, _),
          Mm.Wasm.Mem.Src.bytes{False{}, Word.inc(64n, s64), orig_bytes}})))
  %Equal.sym(Word(64n), Word.inc(64n, d64), Sd.Word.pad(33n, 31n, Word.inc(33n, d33)), ed_inc64) :
    Sim.Sim.MemAgree(
      Sm.Sem.mem_copy.go(p, mem1, 1n+dn, 1n+sn),
      CSim.run_bytes(CSim.iter_run(p,
        Mm.Wasm.Mem.Run{False{}, _, bs1, Mm.Wasm.Mem.Src.bytes{False{}, Word.inc(64n, s64), orig_bytes}})))
  %Equal.sym(Word(64n), Word.inc(64n, s64), Sd.Word.pad(33n, 31n, Word.inc(33n, s33)), es_inc64) :
    Sim.Sim.MemAgree(
      Sm.Sem.mem_copy.go(p, mem1, 1n+dn, 1n+sn),
      CSim.run_bytes(CSim.iter_run(p,
        Mm.Wasm.Mem.Run{False{}, Sd.Word.pad(33n, 31n, Word.inc(33n, d33)), bs1,
          Mm.Wasm.Mem.Src.bytes{False{}, _, orig_bytes}})))
  %ed_incn :
    Sim.Sim.MemAgree(
      Sm.Sem.mem_copy.go(p, mem1, _, 1n+sn),
      CSim.run_bytes(CSim.iter_run(p,
        Mm.Wasm.Mem.Run{False{}, Sd.Word.pad(33n, 31n, Word.inc(33n, d33)), bs1,
          Mm.Wasm.Mem.Src.bytes{False{}, Sd.Word.pad(33n, 31n, Word.inc(33n, s33)), orig_bytes}})))
  %es_incn :
    Sim.Sim.MemAgree(
      Sm.Sem.mem_copy.go(p, mem1, Word.to_nat(33n, Word.inc(33n, d33)), _),
      CSim.run_bytes(CSim.iter_run(p,
        Mm.Wasm.Mem.Run{False{}, Sd.Word.pad(33n, 31n, Word.inc(33n, d33)), bs1,
          Mm.Wasm.Mem.Src.bytes{False{}, Sd.Word.pad(33n, 31n, Word.inc(33n, s33)), orig_bytes}})))
  ih_res

def CSim.iter_run_mem_copy_agree.step(
  +p: Nat, +rem_w: Word(32n), +d33: Word(33n), +s33: Word(33n),
  +orig_mem: List<&2, Word(8n)>, +orig_bytes: Mm.Wasm.Bytes,
  +cur_mem: List<&2, Word(8n)>, +cur_bytes: Mm.Wasm.Bytes,
  r_pred: &wp:Word(32n) ->
    {Word.inc(80n, Sd.Word.pad(32n, 48n, wp)) == Sd.Word.pad(32n, 48n, rem_w) : Word(80n)} &
    {Word.to_nat(32n, wp) == p : Nat},
  +hfd: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, d33), Sd.Word.pad(32n, 48n, rem_w)), Sim.Sim.pow2_32_80())) == True{} : Bool},
  +hfs: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, s33), Sd.Word.pad(32n, 48n, rem_w)), Sim.Sim.pow2_32_80())) == True{} : Bool},
  +hno: {CSim.mem_copy_nonoverlap(Word.to_nat(33n, d33), Word.to_nat(33n, s33), 1n+p) == True{} : Bool},
  +horig: Sim.Sim.MemAgree(orig_mem, orig_bytes),
  +hcur: Sim.Sim.MemAgree(cur_mem, cur_bytes),
  +hsnap: {CSim.mem_slice(1n+p, cur_mem, Word.to_nat(33n, s33)) == CSim.mem_slice(1n+p, orig_mem, Word.to_nat(33n, s33)) : List<&2, Word(8n)>},
  ih: @+rem_p:Word(32n) -> @+cm1:List<&2, Word(8n)> -> @+cb1:Mm.Wasm.Bytes ->
    {Word.to_nat(32n, rem_p) == p : Nat} ->
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, d33)), Sd.Word.pad(32n, 48n, rem_p)), Sim.Sim.pow2_32_80())) == True{} : Bool} ->
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, s33)), Sd.Word.pad(32n, 48n, rem_p)), Sim.Sim.pow2_32_80())) == True{} : Bool} ->
    {CSim.mem_copy_nonoverlap(Word.to_nat(33n, Word.inc(33n, d33)), Word.to_nat(33n, Word.inc(33n, s33)), p) == True{} : Bool} ->
    Sim.Sim.MemAgree(cm1, cb1) ->
    {CSim.mem_slice(p, cm1, Word.to_nat(33n, Word.inc(33n, s33))) == CSim.mem_slice(p, orig_mem, Word.to_nat(33n, Word.inc(33n, s33))) : List<&2, Word(8n)>} ->
    Sim.Sim.MemAgree(
      Sm.Sem.mem_copy.go(p, cm1, Word.to_nat(33n, Word.inc(33n, d33)), Word.to_nat(33n, Word.inc(33n, s33))),
      CSim.run_bytes(CSim.iter_run(p,
        Mm.Wasm.Mem.Run{False{}, Sd.Word.pad(33n, 31n, Word.inc(33n, d33)), cb1,
          Mm.Wasm.Mem.Src.bytes{False{}, Sd.Word.pad(33n, 31n, Word.inc(33n, s33)), orig_bytes}})))
) -> Sim.Sim.MemAgree(
       Sm.Sem.mem_copy.go(1n+p, cur_mem, Word.to_nat(33n, d33), Word.to_nat(33n, s33)),
       CSim.run_bytes(CSim.iter_run(1n+p,
         Mm.Wasm.Mem.Run{False{}, Sd.Word.pad(33n, 31n, d33), cur_bytes,
           Mm.Wasm.Mem.Src.bytes{False{}, Sd.Word.pad(33n, 31n, s33), orig_bytes}}))):
  (+rem_p, (+einc_rem, +hp_nat)) = r_pred
  CSim.iter_run_mem_copy_agree.step2(p, rem_p, d33, s33, orig_mem, orig_bytes, cur_mem, cur_bytes, hp_nat,
    CSim.addr33_step_rem(d33, rem_p, rem_w, einc_rem, hfd),
    CSim.addr33_step_rem(s33, rem_p, rem_w, einc_rem, hfs),
    hno, horig, hcur, hsnap, ih)

def CSim.iter_run_mem_copy_agree(
  k: Nat, +rem_w: Word(32n), +d33: Word(33n), +s33: Word(33n),
  +orig_mem: List<&2, Word(8n)>, +orig_bytes: Mm.Wasm.Bytes,
  +cur_mem: List<&2, Word(8n)>, +cur_bytes: Mm.Wasm.Bytes,
  +hk: {Word.to_nat(32n, rem_w) == k : Nat},
  +hfd: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, d33), Sd.Word.pad(32n, 48n, rem_w)), Sim.Sim.pow2_32_80())) == True{} : Bool},
  +hfs: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, s33), Sd.Word.pad(32n, 48n, rem_w)), Sim.Sim.pow2_32_80())) == True{} : Bool},
  +hno: {CSim.mem_copy_nonoverlap(Word.to_nat(33n, d33), Word.to_nat(33n, s33), k) == True{} : Bool},
  +horig: Sim.Sim.MemAgree(orig_mem, orig_bytes),
  +hcur: Sim.Sim.MemAgree(cur_mem, cur_bytes),
  +hsnap: {CSim.mem_slice(k, cur_mem, Word.to_nat(33n, s33)) == CSim.mem_slice(k, orig_mem, Word.to_nat(33n, s33)) : List<&2, Word(8n)>}
) -> Sim.Sim.MemAgree(
       Sm.Sem.mem_copy.go(k, cur_mem, Word.to_nat(33n, d33), Word.to_nat(33n, s33)),
       CSim.run_bytes(CSim.iter_run(k,
         Mm.Wasm.Mem.Run{False{}, Sd.Word.pad(33n, 31n, d33), cur_bytes,
           Mm.Wasm.Mem.Src.bytes{False{}, Sd.Word.pad(33n, 31n, s33), orig_bytes}}))):
  match k:
    case 0n:
      hcur
    case 1n+(+p):
      CSim.iter_run_mem_copy_agree.step(p, rem_w, d33, s33, orig_mem, orig_bytes, cur_mem, cur_bytes,
        CSim.word_pred_pad(32n, 48n, rem_w, p, hk), hfd, hfs, hno, horig, hcur, hsnap,
        rem_p => cm1 => cb1 => hp => hfd1 => hfs1 => hno1 => hcur1 => hsnap1 =>
          CSim.iter_run_mem_copy_agree(p, rem_p, Word.inc(33n, d33), Word.inc(33n, s33),
            orig_mem, orig_bytes, cm1, cb1, hp, hfd1, hfs1, hno1, horig, hcur1, hsnap1))

def CSim.mem_fits_to_pow2_32(
  +a32: Word(32n), +n32: Word(32n), +pages: Word(64n),
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hf: {Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Sd.Word.pad(32n, 32n, n32)) == True{} : Bool}
) -> {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Sd.Word.pad(32n, 1n, a32)), Sd.Word.pad(32n, 48n, n32)), Sim.Sim.pow2_32_80())) == True{} : Bool}:
  +ea = Equal.trans(Word(80n),
    Sd.Word.pad(33n, 47n, Sd.Word.pad(32n, 1n, a32)),
    Sd.Word.pad(32n, 48n, a32),
    Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)),
    Sim.Sim.word_pad_pad(32n, 1n, 47n, a32),
    Equal.sym(Word(80n), Sd.Word.pad(64n, 16n, Sd.Word.pad(32n, 32n, a32)), Sd.Word.pad(32n, 48n, a32),
      Sim.Sim.word_pad_pad(32n, 32n, 16n, a32)))
  +en = Equal.sym(Word(80n), Sd.Word.pad(64n, 16n, Sd.Word.pad(32n, 32n, n32)), Sd.Word.pad(32n, 48n, n32),
    Sim.Sim.word_pad_pad(32n, 32n, 16n, n32))
  %Equal.sym(Word(80n), Sd.Word.pad(33n, 47n, Sd.Word.pad(32n, 1n, a32)), Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), ea) :
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, _, Sd.Word.pad(32n, 48n, n32)), Sim.Sim.pow2_32_80())) == True{} : Bool}
  %Equal.sym(Word(80n), Sd.Word.pad(32n, 48n, n32), Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, n32)), en) :
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), _), Sim.Sim.pow2_32_80())) == True{} : Bool}
  Sim.Sim.word_cmp_le_trans(80n,
    Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, n32))),
    Mm.Wasm.Mem.size_bytes(pages), Sim.Sim.pow2_32_80(),
    hf, Sim.Sim.size_bytes_le_pow2_32(pages, hp))

def CSim.run_is64(r: Mm.Wasm.Mem.Run) -> Bool:
  match r:
    case Mm.Wasm.Mem.Run{is64, _, _, _}: is64

def CSim.iter_step_is64(r: Mm.Wasm.Mem.Run) -> {CSim.run_is64(CSim.iter_step(r)) == CSim.run_is64(r) : Bool}:
  match r:
    case Mm.Wasm.Mem.Run{_, _, _, Mm.Wasm.Mem.Src.bytes{_, _, _}}: {==}
    case Mm.Wasm.Mem.Run{_, _, _, Mm.Wasm.Mem.Src.byte{_}}: {==}
    case Mm.Wasm.Mem.Run{_, _, _, Mm.Wasm.Mem.Src.list{_}}: {==}

def CSim.iter_run_is64(k: Nat, +r: Mm.Wasm.Mem.Run) -> {CSim.run_is64(CSim.iter_run(k, r)) == CSim.run_is64(r) : Bool}:
  match k:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Bool, CSim.run_is64(CSim.iter_run(p, CSim.iter_step(r))), CSim.run_is64(CSim.iter_step(r)), CSim.run_is64(r),
        CSim.iter_run_is64(p, CSim.iter_step(r)), CSim.iter_step_is64(r))

def CSim.run_done_false(+pages: Word(64n), +max: Maybe<&2, Word(64n)>, r: Mm.Wasm.Mem.Run,
  h: {CSim.run_is64(r) == False{} : Bool}
) -> {Mm.Wasm.Mem.run.done(pages, max, Some{r}) == Some{Mm.Wasm.Mem{False{}, pages, max, CSim.run_bytes(r)}} : Maybe<&2, Mm.Wasm.Mem>}:
  match r:
    case Mm.Wasm.Mem.Run{False{}, _, _, _}: {==}
    case Mm.Wasm.Mem.Run{True{}, _, m, _}:
      Sim.Sim.tf({Some{Mm.Wasm.Mem{True{}, pages, max, m}} == Some{Mm.Wasm.Mem{False{}, pages, max, m}} : Maybe<&2, Mm.Wasm.Mem>}, h)

# Theorem 3a: `Wasm.Mem.copy` on memory 0 preserves `Sim.MemAgree` with `Sm.Sem.mem_copy.go`.
def CSim.mem_copy_agree(
  +mem: List<&2, Word(8n)>, +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +d32: Word(32n), +s32: Word(32n), +n32: Word(32n),
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hfd: {Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, d32)), Sd.Word.pad(32n, 32n, n32)) == True{} : Bool},
  +hfs: {Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, s32)), Sd.Word.pad(32n, 32n, n32)) == True{} : Bool},
  +hno: {CSim.mem_copy_nonoverlap(Word.to_nat(32n, d32), Word.to_nat(32n, s32), Word.to_nat(32n, n32)) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes)
) -> &bytes2:Mm.Wasm.Bytes ->
       {Mm.Wasm.Mem.copy(Mm.Wasm.Mem{False{}, pages, max, bytes}, Sd.Word.pad(32n, 32n, d32),
          Mm.Wasm.Mem{False{}, pages, max, bytes}, Sd.Word.pad(32n, 32n, s32), Sd.Word.pad(32n, 32n, n32)) ==
        Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
       Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Word.to_nat(32n, n32), mem, Word.to_nat(32n, d32), Word.to_nat(32n, s32)), bytes2):
  +d64 = Sd.Word.pad(32n, 32n, d32)
  +s64 = Sd.Word.pad(32n, 32n, s32)
  +n64 = Sd.Word.pad(32n, 32n, n32)
  +d33 = Sd.Word.pad(32n, 1n, d32)
  +s33 = Sd.Word.pad(32n, 1n, s32)
  +r0 = {Mm.Wasm.Mem.Run{False{}, d64, bytes, Mm.Wasm.Mem.Src.bytes{False{}, s64, bytes}} : Mm.Wasm.Mem.Run}
  +rf = CSim.iter_run(Word.to_nat(32n, n32), r0)
  +bytes2 = CSim.run_bytes(rf)
  +hok : {Bool.and(Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(d64), n64), Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(s64), n64)) == True{} : Bool} =
    (%Equal.sym(Bool, Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(d64), n64), True{}, hfd) :
       {Bool.and(_, Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(s64), n64)) == True{} : Bool}; hfs)
  +htimes : {Sd.Word.times(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, 64n, n64, Some{r0}) == Some{rf} : Maybe<&2, Mm.Wasm.Mem.Run>} =
    Equal.trans(Maybe<&2, Mm.Wasm.Mem.Run>,
      Sd.Word.times(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, 64n, n64, Some{r0}),
      Some{CSim.iter_run(Word.to_nat(64n, n64), r0)},
      Some{rf},
      CSim.word_times_go_iter(64n, n64, Sd.Word.is_zero(64n, n64), r0, {==}, {==}),
      Equal.cong(Nat, Maybe<&2, Mm.Wasm.Mem.Run>, k => Some{CSim.iter_run(k, r0)},
        Word.to_nat(64n, n64), Word.to_nat(32n, n32), Sim.Sim.word_to_nat_pad(32n, 32n, n32)))
  +hcopy : {Mm.Wasm.Mem.copy(Mm.Wasm.Mem{False{}, pages, max, bytes}, d64,
              Mm.Wasm.Mem{False{}, pages, max, bytes}, s64, n64) ==
            Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} =
    (%Equal.sym(Bool, Bool.and(Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(d64), n64), Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(s64), n64)), True{}, hok) :
       {Mm.Wasm.Mem.run(_, False{}, pages, max, bytes, d64, Mm.Wasm.Mem.Src.bytes{False{}, s64, bytes}, n64) ==
        Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>};
     %Equal.sym(Maybe<&2, Mm.Wasm.Mem.Run>, Sd.Word.times(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, 64n, n64, Some{r0}), Some{rf}, htimes) :
       {Mm.Wasm.Mem.run.done(pages, max, _) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>};
     CSim.run_done_false(pages, max, rf, CSim.iter_run_is64(Word.to_nat(32n, n32), r0)))
  +ed33 = Sim.Sim.word_pad_pad(32n, 1n, 31n, d32)
  +es33 = Sim.Sim.word_pad_pad(32n, 1n, 31n, s32)
  +edn = Sim.Sim.word_to_nat_pad(32n, 1n, d32)
  +esn = Sim.Sim.word_to_nat_pad(32n, 1n, s32)
  +hag : Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Word.to_nat(32n, n32), mem, Word.to_nat(32n, d32), Word.to_nat(32n, s32)), bytes2) =
    (%ed33 :
       Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Word.to_nat(32n, n32), mem, Word.to_nat(32n, d32), Word.to_nat(32n, s32)),
         CSim.run_bytes(CSim.iter_run(Word.to_nat(32n, n32), Mm.Wasm.Mem.Run{False{}, _, bytes, Mm.Wasm.Mem.Src.bytes{False{}, s64, bytes}})));
     %es33 :
       Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Word.to_nat(32n, n32), mem, Word.to_nat(32n, d32), Word.to_nat(32n, s32)),
         CSim.run_bytes(CSim.iter_run(Word.to_nat(32n, n32), Mm.Wasm.Mem.Run{False{}, Sd.Word.pad(33n, 31n, d33), bytes, Mm.Wasm.Mem.Src.bytes{False{}, _, bytes}})));
     %edn :
       Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Word.to_nat(32n, n32), mem, _, Word.to_nat(32n, s32)),
         CSim.run_bytes(CSim.iter_run(Word.to_nat(32n, n32), Mm.Wasm.Mem.Run{False{}, Sd.Word.pad(33n, 31n, d33), bytes, Mm.Wasm.Mem.Src.bytes{False{}, Sd.Word.pad(33n, 31n, s33), bytes}})));
     %esn :
       Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Word.to_nat(32n, n32), mem, Word.to_nat(33n, d33), _),
         CSim.run_bytes(CSim.iter_run(Word.to_nat(32n, n32), Mm.Wasm.Mem.Run{False{}, Sd.Word.pad(33n, 31n, d33), bytes, Mm.Wasm.Mem.Src.bytes{False{}, Sd.Word.pad(33n, 31n, s33), bytes}})));
     CSim.iter_run_mem_copy_agree(Word.to_nat(32n, n32), n32, d33, s33, mem, bytes, mem, bytes, {==},
       CSim.mem_fits_to_pow2_32(d32, n32, pages, hp, hfd),
       CSim.mem_fits_to_pow2_32(s32, n32, pages, hp, hfs),
       (%Equal.sym(Nat, Word.to_nat(33n, d33), Word.to_nat(32n, d32), edn) :
          {CSim.mem_copy_nonoverlap(_, Word.to_nat(33n, s33), Word.to_nat(32n, n32)) == True{} : Bool};
        %Equal.sym(Nat, Word.to_nat(33n, s33), Word.to_nat(32n, s32), esn) :
          {CSim.mem_copy_nonoverlap(Word.to_nat(32n, d32), _, Word.to_nat(32n, n32)) == True{} : Bool}; hno),
       hagree, hagree, {==}))
  (bytes2, (hcopy, hag))

# Theorem 3b: Single-step `memory.copy 0 0` simulation under `Sim.MemAgree`.
def CSim.step_mem_copy.of(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +d32: Word(32n), +s32: Word(32n), +n32: Word(32n), +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>,
  +s: Ex.Wasm.Store, +mem: List<&2, Word(8n)>, +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(s, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  rc: &bytes2:Mm.Wasm.Bytes ->
        {Mm.Wasm.Mem.copy(Mm.Wasm.Mem{False{}, pages, max, bytes}, Sd.Word.pad(32n, 32n, d32),
           Mm.Wasm.Mem{False{}, pages, max, bytes}, Sd.Word.pad(32n, 32n, s32), Sd.Word.pad(32n, 32n, n32)) ==
         Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
        Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Word.to_nat(32n, n32), mem, Word.to_nat(32n, d32), Word.to_nat(32n, s32)), bytes2)
) -> &bytes2:Mm.Wasm.Bytes ->
       {Ex.Wasm.step(fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_copy{0, 0}, rest}, labels, results,
            Con{Sx.Wasm.Value.i32{U32{n32}}, Con{Sx.Wasm.Value.i32{U32{s32}}, Con{Sx.Wasm.Value.i32{U32{d32}}, stack}}},
            locals}, s) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals},
          Ex.Wasm.Store.with_mem(s, 0, Mm.Wasm.Mem{False{}, pages, max, bytes2})} : Ex.Wasm.Step} &
       Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Word.to_nat(32n, n32), mem, Word.to_nat(32n, d32), Word.to_nat(32n, s32)), bytes2):
  (+bytes2, (+hcopy, +hag)) = rc
  +hstep : {Ex.Wasm.step(fx,
              Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_copy{0, 0}, rest}, labels, results,
                Con{Sx.Wasm.Value.i32{U32{n32}}, Con{Sx.Wasm.Value.i32{U32{s32}}, Con{Sx.Wasm.Value.i32{U32{d32}}, stack}}},
                locals}, s) ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals},
              Ex.Wasm.Store.with_mem(s, 0, Mm.Wasm.Mem{False{}, pages, max, bytes2})} : Ex.Wasm.Step} =
    (%Equal.sym(Maybe<&2, Mm.Wasm.Mem>, Ex.Wasm.Store.mem(s, 0), Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, hmem0) :
       {Ex.Wasm.step.plain(Ex.Wasm.exec.memory_copy.of(_, _, 0, Sd.Word.pad(32n, 32n, d32), Sd.Word.pad(32n, 32n, s32), Sd.Word.pad(32n, 32n, n32), stack, s),
          rest, labels, results, locals) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals},
          Ex.Wasm.Store.with_mem(s, 0, Mm.Wasm.Mem{False{}, pages, max, bytes2})} : Ex.Wasm.Step};
     %Equal.sym(Maybe<&2, Mm.Wasm.Mem>,
        Mm.Wasm.Mem.copy(Mm.Wasm.Mem{False{}, pages, max, bytes}, Sd.Word.pad(32n, 32n, d32),
          Mm.Wasm.Mem{False{}, pages, max, bytes}, Sd.Word.pad(32n, 32n, s32), Sd.Word.pad(32n, 32n, n32)),
        Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}}, hcopy) :
       {Ex.Wasm.step.plain(Ex.Wasm.stored(_, 0, stack, s), rest, labels, results, locals) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals},
          Ex.Wasm.Store.with_mem(s, 0, Mm.Wasm.Mem{False{}, pages, max, bytes2})} : Ex.Wasm.Step};
     {==})
  (bytes2, (hstep, hag))

def CSim.step_mem_copy(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +d32: Word(32n), +s32: Word(32n), +n32: Word(32n), +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>,
  +s: Ex.Wasm.Store, +mem: List<&2, Word(8n)>, +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(s, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +hfd: {Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, d32)), Sd.Word.pad(32n, 32n, n32)) == True{} : Bool},
  +hfs: {Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, s32)), Sd.Word.pad(32n, 32n, n32)) == True{} : Bool},
  +hno: {CSim.mem_copy_nonoverlap(Word.to_nat(32n, d32), Word.to_nat(32n, s32), Word.to_nat(32n, n32)) == True{} : Bool},
  +hagree: Sim.Sim.MemAgree(mem, bytes)
) -> &bytes2:Mm.Wasm.Bytes ->
       {Ex.Wasm.step(fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_copy{0, 0}, rest}, labels, results,
            Con{Sx.Wasm.Value.i32{U32{n32}}, Con{Sx.Wasm.Value.i32{U32{s32}}, Con{Sx.Wasm.Value.i32{U32{d32}}, stack}}},
            locals}, s) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals},
          Ex.Wasm.Store.with_mem(s, 0, Mm.Wasm.Mem{False{}, pages, max, bytes2})} : Ex.Wasm.Step} &
       Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Word.to_nat(32n, n32), mem, Word.to_nat(32n, d32), Word.to_nat(32n, s32)), bytes2):
  CSim.step_mem_copy.of(fx, rest, labels, results, d32, s32, n32, stack, locals, s, mem, pages, max, bytes, hmem0,
    CSim.mem_copy_agree(mem, pages, max, bytes, d32, s32, n32, hp, hfd, hfs, hno, hagree))

# ==============================================================================
# 5. Table 0 Lookup & Active Element Bridge (`table_proof.bend` / `table.get 0`)
# ==============================================================================

# Witness that table 0 has valid slot `idx` holding `Sx.Wasm.Value.func{fn_idx}`.
type CSim.TableEntry<tables: List<&2, Ex.Wasm.Tab>, idx: U32, fn_idx: U32> is Data:
  CSim.TableEntry.mk{
    is64: Bool,
    size: Word(64n),
    tmax: Maybe<&2, Word(64n)>,
    refs: Ex.Wasm.Refs,
    hat: {Ex.Wasm.at(Ex.Wasm.Tab, tables, 0) == Some{Ex.Wasm.Tab{is64, size, tmax, refs}} : Maybe<&2, Ex.Wasm.Tab>},
    hfit: {Ex.Wasm.fits64(size, Em.Emit.u32_to_w64(idx), Ex.Wasm.one()) == True{} : Bool},
    href: {Ex.Wasm.Refs.get(refs, Em.Emit.u32_to_w64(idx)) == Sx.Wasm.Value.func{fn_idx} : Sx.Wasm.Value}
  }

def CSim.step_table_get0(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  idx: U32, +fn_idx: U32, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>,
  +s: Ex.Wasm.Store,
  htab: CSim.TableEntry<Ex.Wasm.Store.tables(s), idx, fn_idx>
) -> {Ex.Wasm.step(fx,
        Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_get{0}, rest}, labels, results, Con{Sx.Wasm.Value.i32{idx}, stack}, locals}, s) ==
      Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.func{fn_idx}, stack}, locals}, s} : Ex.Wasm.Step}:
  match idx htab:
    case U32{+iw} CSim.TableEntry.mk{is64, size, tmax, refs, hat, hfit, href}:
      %Equal.sym(Maybe<&2, Ex.Wasm.Tab>, Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), 0),
        Some{Ex.Wasm.Tab{is64, size, tmax, refs}}, hat) :
        {Ex.Wasm.step.plain(Ex.Wasm.exec.table_get.of(_, Sd.Word.pad(32n, 32n, iw), stack, s), rest, labels, results, locals) ==
         Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.func{fn_idx}, stack}, locals}, s} : Ex.Wasm.Step}
      %Equal.sym(Bool, Ex.Wasm.fits64(size, Sd.Word.pad(32n, 32n, iw), Ex.Wasm.one()), True{}, hfit) :
        {Ex.Wasm.step.plain(
          Bool.pick(Ex.Wasm.Plain, _, Ex.Wasm.Plain.ok{Con{Ex.Wasm.Refs.get(refs, Sd.Word.pad(32n, 32n, iw)), stack}, s}, Ex.Wasm.Plain.trap{s}),
          rest, labels, results, locals) ==
         Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.func{fn_idx}, stack}, locals}, s} : Ex.Wasm.Step}
      %Equal.sym(Sx.Wasm.Value, Ex.Wasm.Refs.get(refs, Sd.Word.pad(32n, 32n, iw)), Sx.Wasm.Value.func{fn_idx}, href) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{_, stack}, locals}, s} ==
         Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.func{fn_idx}, stack}, locals}, s} : Ex.Wasm.Step}
      {==}

# MSB-first lexicographic comparison matching `Ex.Wasm.Refs.splice.go`
def CSim.lex_cmp(n: Nat, a: Word(n), b: Word(n)) -> Cmp:
  match n a b:
    case 0n WNil{} WNil{}: EQ{}
    case 1n+p WCon{False{}, _} WCon{True{}, _}: LT{}
    case 1n+p WCon{True{}, _} WCon{False{}, _}: GT{}
    case 1n+p WCon{False{}, at} WCon{False{}, bt}: CSim.lex_cmp(p, at, bt)
    case 1n+p WCon{True{}, at} WCon{True{}, bt}: CSim.lex_cmp(p, at, bt)

def CSim.lex_cmp_push(n: Nat, a: Word(n), b: Word(n), +ca: Bool, +cb: Bool) ->
  {CSim.lex_cmp(1n+n, Sd.Word.push(n, ca, a), Sd.Word.push(n, cb, b)) == Word.cmp.fin(ca, cb, CSim.lex_cmp(n, a, b)) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      match ca cb:
        case False{} False{}: {==}
        case False{} True{}: {==}
        case True{} False{}: {==}
        case True{} True{}: {==}
    case 1n+p WCon{False{}, _} WCon{True{}, _}: {==}
    case 1n+p WCon{True{}, _} WCon{False{}, _}: {==}
    case 1n+p WCon{False{}, at} WCon{False{}, bt}: CSim.lex_cmp_push(p, at, bt, ca, cb)
    case 1n+p WCon{True{}, at} WCon{True{}, bt}: CSim.lex_cmp_push(p, at, bt, ca, cb)

def CSim.lex_cmp_rev(n: Nat, a: Word(n), b: Word(n)) ->
  {CSim.lex_cmp(n, In.Int.rev(n, a), In.Int.rev(n, b)) == Word.cmp(n, a, b) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n+(+p) WCon{+ca, +at} WCon{+cb, +bt}:
      Equal.trans(Cmp,
        CSim.lex_cmp(1n+p, Sd.Word.push(p, ca, In.Int.rev(p, at)), Sd.Word.push(p, cb, In.Int.rev(p, bt))),
        Word.cmp.fin(ca, cb, CSim.lex_cmp(p, In.Int.rev(p, at), In.Int.rev(p, bt))),
        Word.cmp.fin(ca, cb, Word.cmp(p, at, bt)),
        CSim.lex_cmp_push(p, In.Int.rev(p, at), In.Int.rev(p, bt), ca, cb),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(ca, cb, c),
          CSim.lex_cmp(p, In.Int.rev(p, at), In.Int.rev(p, bt)), Word.cmp(p, at, bt),
          CSim.lex_cmp_rev(p, at, bt)))

def CSim.refs_get_lo(p: Nat, rest: Word(p), t: Ex.Wasm.Refs) ->
  {Ex.Wasm.Refs.get.go(p, rest, Ex.Wasm.Refs.lo(t)) == Ex.Wasm.Refs.get.go(1n+p, WCon{False{}, rest}, t) : Sx.Wasm.Value}:
  match p rest t:
    case 0n WNil{} Ex.Wasm.Refs.all{_}: {==}
    case 0n WNil{} Ex.Wasm.Refs.node{_, _}: {==}
    case 1n+_ WCon{False{}, _} Ex.Wasm.Refs.all{_}: {==}
    case 1n+_ WCon{True{}, _} Ex.Wasm.Refs.all{_}: {==}
    case 1n+_ _ Ex.Wasm.Refs.node{_, _}: {==}

def CSim.refs_get_hi(p: Nat, rest: Word(p), t: Ex.Wasm.Refs) ->
  {Ex.Wasm.Refs.get.go(p, rest, Ex.Wasm.Refs.hi(t)) == Ex.Wasm.Refs.get.go(1n+p, WCon{True{}, rest}, t) : Sx.Wasm.Value}:
  match p rest t:
    case 0n WNil{} Ex.Wasm.Refs.all{_}: {==}
    case 0n WNil{} Ex.Wasm.Refs.node{_, _}: {==}
    case 1n+_ WCon{False{}, _} Ex.Wasm.Refs.all{_}: {==}
    case 1n+_ WCon{True{}, _} Ex.Wasm.Refs.all{_}: {==}
    case 1n+_ _ Ex.Wasm.Refs.node{_, _}: {==}

def CSim.refs_get_all(n: Nat, w: Word(n), +v: Sx.Wasm.Value) ->
  {Ex.Wasm.Refs.get.go(n, w, Ex.Wasm.Refs.all{v}) == v : Sx.Wasm.Value}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+_ WCon{False{}, _}: {==}
    case 1n+_ WCon{True{}, _}: {==}

def CSim.refs_get_splice_go(n: Nat, k: Word(n), w: Word(n), +a: Ex.Wasm.Refs, +b: Ex.Wasm.Refs) ->
  {Ex.Wasm.Refs.get.go(n, k, Ex.Wasm.Refs.splice.go(n, w, a, b)) ==
   Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(n, k, w)),
     Ex.Wasm.Refs.get.go(n, k, a), Ex.Wasm.Refs.get.go(n, k, b)) : Sx.Wasm.Value}:
  match n k w:
    case 0n WNil{} WNil{}: {==}
    case 1n+(+p) WCon{False{}, +kt} WCon{False{}, +wt}:
      Equal.trans(Sx.Wasm.Value,
        Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.splice.go(p, wt, Ex.Wasm.Refs.lo(a), Ex.Wasm.Refs.lo(b))),
        Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)),
          Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.lo(a)), Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.lo(b))),
        Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)),
          Ex.Wasm.Refs.get.go(1n+p, WCon{False{}, kt}, a), Ex.Wasm.Refs.get.go(1n+p, WCon{False{}, kt}, b)),
        CSim.refs_get_splice_go(p, kt, wt, Ex.Wasm.Refs.lo(a), Ex.Wasm.Refs.lo(b)),
        (%Equal.sym(Sx.Wasm.Value, Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.lo(a)), Ex.Wasm.Refs.get.go(1n+p, WCon{False{}, kt}, a), CSim.refs_get_lo(p, kt, a)) :
           {Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)), _, Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.lo(b))) ==
            Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)), Ex.Wasm.Refs.get.go(1n+p, WCon{False{}, kt}, a), Ex.Wasm.Refs.get.go(1n+p, WCon{False{}, kt}, b)) : Sx.Wasm.Value};
         %Equal.sym(Sx.Wasm.Value, Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.lo(b)), Ex.Wasm.Refs.get.go(1n+p, WCon{False{}, kt}, b), CSim.refs_get_lo(p, kt, b)) :
           {Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)), Ex.Wasm.Refs.get.go(1n+p, WCon{False{}, kt}, a), _) ==
            Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)), Ex.Wasm.Refs.get.go(1n+p, WCon{False{}, kt}, a), Ex.Wasm.Refs.get.go(1n+p, WCon{False{}, kt}, b)) : Sx.Wasm.Value};
         {==}))
    case 1n+(+p) WCon{False{}, +kt} WCon{True{}, _}:
      CSim.refs_get_lo(p, kt, a)
    case 1n+(+p) WCon{True{}, +kt} WCon{False{}, _}:
      CSim.refs_get_hi(p, kt, b)
    case 1n+(+p) WCon{True{}, +kt} WCon{True{}, +wt}:
      Equal.trans(Sx.Wasm.Value,
        Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.splice.go(p, wt, Ex.Wasm.Refs.hi(a), Ex.Wasm.Refs.hi(b))),
        Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)),
          Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.hi(a)), Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.hi(b))),
        Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)),
          Ex.Wasm.Refs.get.go(1n+p, WCon{True{}, kt}, a), Ex.Wasm.Refs.get.go(1n+p, WCon{True{}, kt}, b)),
        CSim.refs_get_splice_go(p, kt, wt, Ex.Wasm.Refs.hi(a), Ex.Wasm.Refs.hi(b)),
        (%Equal.sym(Sx.Wasm.Value, Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.hi(a)), Ex.Wasm.Refs.get.go(1n+p, WCon{True{}, kt}, a), CSim.refs_get_hi(p, kt, a)) :
           {Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)), _, Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.hi(b))) ==
            Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)), Ex.Wasm.Refs.get.go(1n+p, WCon{True{}, kt}, a), Ex.Wasm.Refs.get.go(1n+p, WCon{True{}, kt}, b)) : Sx.Wasm.Value};
         %Equal.sym(Sx.Wasm.Value, Ex.Wasm.Refs.get.go(p, kt, Ex.Wasm.Refs.hi(b)), Ex.Wasm.Refs.get.go(1n+p, WCon{True{}, kt}, b), CSim.refs_get_hi(p, kt, b)) :
           {Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)), Ex.Wasm.Refs.get.go(1n+p, WCon{True{}, kt}, a), _) ==
            Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(p, kt, wt)), Ex.Wasm.Refs.get.go(1n+p, WCon{True{}, kt}, a), Ex.Wasm.Refs.get.go(1n+p, WCon{True{}, kt}, b)) : Sx.Wasm.Value};
         {==}))

def CSim.refs_get_splice(+k: Word(64n), +w: Word(64n), +a: Ex.Wasm.Refs, +b: Ex.Wasm.Refs) ->
  {Ex.Wasm.Refs.get(Ex.Wasm.Refs.splice(a, b, w), k) ==
   Bool.pick(Sx.Wasm.Value, Cmp.is_lt(Word.cmp(64n, k, w)), Ex.Wasm.Refs.get(a, k), Ex.Wasm.Refs.get(b, k)) : Sx.Wasm.Value}:
  Equal.trans(Sx.Wasm.Value,
    Ex.Wasm.Refs.get.go(64n, In.Int.rev(64n, k), Ex.Wasm.Refs.splice.go(64n, In.Int.rev(64n, w), a, b)),
    Bool.pick(Sx.Wasm.Value, Cmp.is_lt(CSim.lex_cmp(64n, In.Int.rev(64n, k), In.Int.rev(64n, w))), Ex.Wasm.Refs.get(a, k), Ex.Wasm.Refs.get(b, k)),
    Bool.pick(Sx.Wasm.Value, Cmp.is_lt(Word.cmp(64n, k, w)), Ex.Wasm.Refs.get(a, k), Ex.Wasm.Refs.get(b, k)),
    CSim.refs_get_splice_go(64n, In.Int.rev(64n, k), In.Int.rev(64n, w), a, b),
    Equal.cong(Cmp, Sx.Wasm.Value, c => Bool.pick(Sx.Wasm.Value, Cmp.is_lt(c), Ex.Wasm.Refs.get(a, k), Ex.Wasm.Refs.get(b, k)),
      CSim.lex_cmp(64n, In.Int.rev(64n, k), In.Int.rev(64n, w)), Word.cmp(64n, k, w), CSim.lex_cmp_rev(64n, k, w)))

def CSim.word_cmp_refl(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+(+p) WCon{+b, +t}:
      Equal.trans(Cmp, Word.cmp.fin(b, b, Word.cmp(p, t, t)), Word.cmp.fin(b, b, EQ{}), EQ{},
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(b, b, c), Word.cmp(p, t, t), EQ{}, CSim.word_cmp_refl(p, t)),
        Sim.Sim.cmp_fin_same(b, EQ{}))

def CSim.refs_get_set_same(+t: Ex.Wasm.Refs, +i: Word(64n), +v: Sx.Wasm.Value,
  hlt: {Cmp.is_lt(Word.cmp(64n, i, Word.inc(64n, i))) == True{} : Bool}
) -> {Ex.Wasm.Refs.get(Ex.Wasm.Refs.set(t, i, v), i) == v : Sx.Wasm.Value}:
  +e1 = CSim.refs_get_splice(i, i, t, Ex.Wasm.Refs.splice(Ex.Wasm.Refs.all{v}, t, Word.inc(64n, i)))
  +e2 = CSim.refs_get_splice(i, Word.inc(64n, i), Ex.Wasm.Refs.all{v}, t)
  %Equal.sym(Sx.Wasm.Value, Ex.Wasm.Refs.get(Ex.Wasm.Refs.set(t, i, v), i),
    Bool.pick(Sx.Wasm.Value, Cmp.is_lt(Word.cmp(64n, i, i)), Ex.Wasm.Refs.get(t, i),
      Ex.Wasm.Refs.get(Ex.Wasm.Refs.splice(Ex.Wasm.Refs.all{v}, t, Word.inc(64n, i)), i)), e1) :
    {_ == v : Sx.Wasm.Value}
  %Equal.sym(Cmp, Word.cmp(64n, i, i), EQ{}, CSim.word_cmp_refl(64n, i)) :
    {Bool.pick(Sx.Wasm.Value, Cmp.is_lt(_), Ex.Wasm.Refs.get(t, i),
      Ex.Wasm.Refs.get(Ex.Wasm.Refs.splice(Ex.Wasm.Refs.all{v}, t, Word.inc(64n, i)), i)) == v : Sx.Wasm.Value}
  %Equal.sym(Sx.Wasm.Value, Ex.Wasm.Refs.get(Ex.Wasm.Refs.splice(Ex.Wasm.Refs.all{v}, t, Word.inc(64n, i)), i),
    Bool.pick(Sx.Wasm.Value, Cmp.is_lt(Word.cmp(64n, i, Word.inc(64n, i))), Ex.Wasm.Refs.get(Ex.Wasm.Refs.all{v}, i), Ex.Wasm.Refs.get(t, i)), e2) :
    {_ == v : Sx.Wasm.Value}
  %Equal.sym(Bool, Cmp.is_lt(Word.cmp(64n, i, Word.inc(64n, i))), True{}, hlt) :
    {Bool.pick(Sx.Wasm.Value, _, Ex.Wasm.Refs.get(Ex.Wasm.Refs.all{v}, i), Ex.Wasm.Refs.get(t, i)) == v : Sx.Wasm.Value}
  CSim.refs_get_all(64n, In.Int.rev(64n, i), v)

def CSim.refs_get_set_lt(+t: Ex.Wasm.Refs, +k: Word(64n), +i: Word(64n), +v: Sx.Wasm.Value,
  hlt: {Cmp.is_lt(Word.cmp(64n, k, i)) == True{} : Bool}
) -> {Ex.Wasm.Refs.get(Ex.Wasm.Refs.set(t, i, v), k) == Ex.Wasm.Refs.get(t, k) : Sx.Wasm.Value}:
  +e1 = CSim.refs_get_splice(k, i, t, Ex.Wasm.Refs.splice(Ex.Wasm.Refs.all{v}, t, Word.inc(64n, i)))
  %Equal.sym(Sx.Wasm.Value, Ex.Wasm.Refs.get(Ex.Wasm.Refs.set(t, i, v), k),
    Bool.pick(Sx.Wasm.Value, Cmp.is_lt(Word.cmp(64n, k, i)), Ex.Wasm.Refs.get(t, k),
      Ex.Wasm.Refs.get(Ex.Wasm.Refs.splice(Ex.Wasm.Refs.all{v}, t, Word.inc(64n, i)), k)), e1) :
    {_ == Ex.Wasm.Refs.get(t, k) : Sx.Wasm.Value}
  %Equal.sym(Bool, Cmp.is_lt(Word.cmp(64n, k, i)), True{}, hlt) :
    {Bool.pick(Sx.Wasm.Value, _, Ex.Wasm.Refs.get(t, k),
      Ex.Wasm.Refs.get(Ex.Wasm.Refs.splice(Ex.Wasm.Refs.all{v}, t, Word.inc(64n, i)), k)) == Ex.Wasm.Refs.get(t, k) : Sx.Wasm.Value}
  {==}

def CSim.word_lt_inc_pad33_64(+w: Word(33n)) ->
  {Cmp.is_lt(Word.cmp(64n, Sd.Word.pad(33n, 31n, w), Word.inc(64n, Sd.Word.pad(33n, 31n, w)))) == True{} : Bool}:
  +w34 = Word.inc(34n, Sd.Word.pad(33n, 1n, w))
  %Equal.sym(Word(64n), Word.inc(64n, Sd.Word.pad(33n, 31n, w)), Sd.Word.pad(34n, 30n, w34), Sim.Sim.word_inc_pad(33n, 30n, w)) :
    {Cmp.is_lt(Word.cmp(64n, Sd.Word.pad(33n, 31n, w), _)) == True{} : Bool}
  %Sim.Sim.word_cmp_nat(64n, Sd.Word.pad(33n, 31n, w), Sd.Word.pad(34n, 30n, w34)) :
    {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Nat, Word.to_nat(64n, Sd.Word.pad(33n, 31n, w)), Word.to_nat(33n, w), Sim.Sim.word_to_nat_pad(33n, 31n, w)) :
    {Cmp.is_lt(Nat.cmp(_, Word.to_nat(64n, Sd.Word.pad(34n, 30n, w34)))) == True{} : Bool}
  +en = Equal.trans(Nat, Word.to_nat(64n, Sd.Word.pad(34n, 30n, w34)), Word.to_nat(34n, w34), 1n+Word.to_nat(33n, w),
    Sim.Sim.word_to_nat_pad(34n, 30n, w34), Sim.Sim.word_inc_to_nat_pad(33n, w))
  %Equal.sym(Nat, Word.to_nat(64n, Sd.Word.pad(34n, 30n, w34)), 1n+Word.to_nat(33n, w), en) :
    {Cmp.is_lt(Nat.cmp(Word.to_nat(33n, w), _)) == True{} : Bool}
  Sim.Sim.nat_cmp_lt_succ(Word.to_nat(33n, w))

def CSim.word_cmp_lt_pad33_64(+a: Word(33n), +b: Word(33n),
  h: {Cmp.is_lt(Word.cmp(33n, a, b)) == True{} : Bool}
) -> {Cmp.is_lt(Word.cmp(64n, Sd.Word.pad(33n, 31n, a), Sd.Word.pad(33n, 31n, b))) == True{} : Bool}:
  %Sim.Sim.word_cmp_nat(64n, Sd.Word.pad(33n, 31n, a), Sd.Word.pad(33n, 31n, b)) : {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Nat, Word.to_nat(64n, Sd.Word.pad(33n, 31n, a)), Word.to_nat(33n, a), Sim.Sim.word_to_nat_pad(33n, 31n, a)) :
    {Cmp.is_lt(Nat.cmp(_, Word.to_nat(64n, Sd.Word.pad(33n, 31n, b)))) == True{} : Bool}
  %Equal.sym(Nat, Word.to_nat(64n, Sd.Word.pad(33n, 31n, b)), Word.to_nat(33n, b), Sim.Sim.word_to_nat_pad(33n, 31n, b)) :
    {Cmp.is_lt(Nat.cmp(Word.to_nat(33n, a), _)) == True{} : Bool}
  %Equal.sym(Cmp, Nat.cmp(Word.to_nat(33n, a), Word.to_nat(33n, b)), Word.cmp(33n, a, b), Sim.Sim.word_cmp_nat(33n, a, b)) :
    {Cmp.is_lt(_) == True{} : Bool}
  h

def CSim.word_lt_inc_pad33_33(+w: Word(33n), hw: {w == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, w)) : Word(33n)}) ->
  {Cmp.is_lt(Word.cmp(33n, w, Word.inc(33n, w))) == True{} : Bool}:
  %Sim.Sim.word_cmp_nat(33n, w, Word.inc(33n, w)) : {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Nat, Word.to_nat(33n, Word.inc(33n, w)), 1n+Word.to_nat(33n, w), Sim.Sim.addr33_inc_nat(w, hw)) :
    {Cmp.is_lt(Nat.cmp(Word.to_nat(33n, w), _)) == True{} : Bool}
  Sim.Sim.nat_cmp_lt_succ(Word.to_nat(33n, w))

def CSim.cmp_lt_to_le(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: h

def CSim.word_cmp_lt_trans(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n),
  h1: {Cmp.is_lt(Word.cmp(n, a, b)) == True{} : Bool},
  h2: {Cmp.is_lt(Word.cmp(n, b, c)) == True{} : Bool}
) -> {Cmp.is_lt(Word.cmp(n, a, c)) == True{} : Bool}:
  +h2le : {Cmp.is_le(Word.cmp(n, b, c)) == True{} : Bool} =
    CSim.cmp_lt_to_le(Word.cmp(n, b, c), h2)
  Sim.Sim.word_cmp_lt_le_trans(n, a, b, c, h1, h2le)

def CSim.refs_get_write_lt.step2(
  +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>, +rem_p: Word(32n), +base: Word(33n), +k: Word(33n), +t: Ex.Wasm.Refs,
  +hp_nat: {Word.to_nat(32n, rem_p) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  rb: {base == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, base)) : Word(33n)} &
      {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, base)), Sd.Word.pad(32n, 48n, rem_p)), Sim.Sim.pow2_32_80())) == True{} : Bool},
  +hlt: {Cmp.is_lt(Word.cmp(33n, k, base)) == True{} : Bool},
  ih: @+rp:Word(32n) -> @+t2:Ex.Wasm.Refs ->
    {Word.to_nat(32n, rp) == List.length(&2, Sx.Wasm.Value, rest) : Nat} ->
    {Cmp.is_lt(Word.cmp(33n, k, Word.inc(33n, base))) == True{} : Bool} ->
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, base)), Sd.Word.pad(32n, 48n, rp)), Sim.Sim.pow2_32_80())) == True{} : Bool} ->
    {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(rest, Sd.Word.pad(33n, 31n, Word.inc(33n, base)), t2), Sd.Word.pad(33n, 31n, k)) ==
     Ex.Wasm.Refs.get(t2, Sd.Word.pad(33n, 31n, k)) : Sx.Wasm.Value}
) -> {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(Con{x, rest}, Sd.Word.pad(33n, 31n, base), t), Sd.Word.pad(33n, 31n, k)) ==
      Ex.Wasm.Refs.get(t, Sd.Word.pad(33n, 31n, k)) : Sx.Wasm.Value}:
  (+hbw, +hfit_next) = rb
  +b64 = Sd.Word.pad(33n, 31n, base)
  +k64 = Sd.Word.pad(33n, 31n, k)
  +einc = Sim.Sim.addr33_inc_64(base, hbw)
  +hlt_next = CSim.word_cmp_lt_trans(33n, k, base, Word.inc(33n, base), hlt, CSim.word_lt_inc_pad33_33(base, hbw))
  +t1 = Ex.Wasm.Refs.set(t, b64, x)
  %Equal.sym(Word(64n), Word.inc(64n, b64), Sd.Word.pad(33n, 31n, Word.inc(33n, base)), einc) :
    {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(rest, _, t1), k64) == Ex.Wasm.Refs.get(t, k64) : Sx.Wasm.Value}
  Equal.trans(Sx.Wasm.Value,
    Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(rest, Sd.Word.pad(33n, 31n, Word.inc(33n, base)), t1), k64),
    Ex.Wasm.Refs.get(t1, k64),
    Ex.Wasm.Refs.get(t, k64),
    ih(rem_p, t1, hp_nat, hlt_next, hfit_next),
    CSim.refs_get_set_lt(t, k64, b64, x, CSim.word_cmp_lt_pad33_64(k, base, hlt)))

def CSim.refs_get_write_lt.step(
  +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>, +rem_w: Word(32n), +base: Word(33n), +k: Word(33n), +t: Ex.Wasm.Refs,
  r_pred: &wp:Word(32n) ->
    {Word.inc(80n, Sd.Word.pad(32n, 48n, wp)) == Sd.Word.pad(32n, 48n, rem_w) : Word(80n)} &
    {Word.to_nat(32n, wp) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hlt: {Cmp.is_lt(Word.cmp(33n, k, base)) == True{} : Bool},
  +hfit: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, base), Sd.Word.pad(32n, 48n, rem_w)), Sim.Sim.pow2_32_80())) == True{} : Bool},
  ih: @+rp:Word(32n) -> @+t2:Ex.Wasm.Refs ->
    {Word.to_nat(32n, rp) == List.length(&2, Sx.Wasm.Value, rest) : Nat} ->
    {Cmp.is_lt(Word.cmp(33n, k, Word.inc(33n, base))) == True{} : Bool} ->
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, base)), Sd.Word.pad(32n, 48n, rp)), Sim.Sim.pow2_32_80())) == True{} : Bool} ->
    {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(rest, Sd.Word.pad(33n, 31n, Word.inc(33n, base)), t2), Sd.Word.pad(33n, 31n, k)) ==
     Ex.Wasm.Refs.get(t2, Sd.Word.pad(33n, 31n, k)) : Sx.Wasm.Value}
) -> {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(Con{x, rest}, Sd.Word.pad(33n, 31n, base), t), Sd.Word.pad(33n, 31n, k)) ==
      Ex.Wasm.Refs.get(t, Sd.Word.pad(33n, 31n, k)) : Sx.Wasm.Value}:
  (+rem_p, (+einc_rem, +hp_nat)) = r_pred
  CSim.refs_get_write_lt.step2(x, rest, rem_p, base, k, t, hp_nat,
    CSim.addr33_step_rem(base, rem_p, rem_w, einc_rem, hfit), hlt, ih)

def CSim.refs_get_write_lt(
  vs: List<&2, Sx.Wasm.Value>, +rem_w: Word(32n), +base: Word(33n), +k: Word(33n), +t: Ex.Wasm.Refs,
  +hlen: {Word.to_nat(32n, rem_w) == List.length(&2, Sx.Wasm.Value, vs) : Nat},
  +hlt: {Cmp.is_lt(Word.cmp(33n, k, base)) == True{} : Bool},
  +hfit: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, base), Sd.Word.pad(32n, 48n, rem_w)), Sim.Sim.pow2_32_80())) == True{} : Bool}
) -> {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(vs, Sd.Word.pad(33n, 31n, base), t), Sd.Word.pad(33n, 31n, k)) ==
      Ex.Wasm.Refs.get(t, Sd.Word.pad(33n, 31n, k)) : Sx.Wasm.Value}:
  match vs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      CSim.refs_get_write_lt.step(x, rest, rem_w, base, k, t,
        CSim.word_pred_pad(32n, 48n, rem_w, List.length(&2, Sx.Wasm.Value, rest), hlen), hlt, hfit,
        rp => t2 => hln => hlt2 => hft2 => CSim.refs_get_write_lt(rest, rp, Word.inc(33n, base), k, t2, hln, hlt2, hft2))

def CSim.func_vals(fns: List<&2, U32>) -> List<&2, Sx.Wasm.Value>:
  match fns:
    case Nil{}: Nil{}
    case Con{f, rest}: Con{Sx.Wasm.Value.func{f}, CSim.func_vals(rest)}

def CSim.len_func_vals(fns: List<&2, U32>) ->
  {List.length(&2, Sx.Wasm.Value, CSim.func_vals(fns)) == List.length(&2, U32, fns) : Nat}:
  match fns:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, Sx.Wasm.Value, CSim.func_vals(rest)), List.length(&2, U32, rest),
        CSim.len_func_vals(rest))

# Evaluates `ETP.spec_ref_exprs(fns)` (from `WasmEmit/table_proof.bend`) into `[Value.func{f}, ...]`.
def CSim.eval_ref_func_exprs(fns: List<&2, U32>, +s: Ex.Wasm.Store) ->
  {Wm.Wasm.values(ETP.ETP.spec_ref_exprs(fns), s) == Some{CSim.func_vals(fns)} : Maybe<&2, List<&2, Sx.Wasm.Value>>}:
  match fns:
    case Nil{}: {==}
    case Con{+f, +rest}:
      %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Value>>, Wm.Wasm.values(ETP.ETP.spec_ref_exprs(rest), s), Some{CSim.func_vals(rest)},
        CSim.eval_ref_func_exprs(rest, s)) :
        {Wm.Wasm.values.con(Sx.Wasm.Value.func{f}, _) == Some{Con{Sx.Wasm.Value.func{f}, CSim.func_vals(rest)}} : Maybe<&2, List<&2, Sx.Wasm.Value>>}
      {==}

def CSim.nat_cmp_refl_eq(n: Nat) -> {Cmp.is_eq(Nat.cmp(n, n)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: CSim.nat_cmp_refl_eq(p)

def CSim.word_eq_of_to_nat(+n: Nat, +a: Word(n), +b: Word(n), h: {Word.to_nat(n, a) == Word.to_nat(n, b) : Nat}) ->
  {a == b : Word(n)}:
  +heq : {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool} =
    (%Sim.Sim.word_cmp_nat(n, a, b) : {Cmp.is_eq(_) == True{} : Bool};
     %Equal.sym(Nat, Word.to_nat(n, a), Word.to_nat(n, b), h) : {Cmp.is_eq(Nat.cmp(_, Word.to_nat(n, b))) == True{} : Bool};
     CSim.nat_cmp_refl_eq(Word.to_nat(n, b)))
  Sim.Sim.word_cmp_eq(n, a, b, heq)

def CSim.some_inj(-A: Data, +x: A, +y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, x), Some{x}, Some{y}, h)

def CSim.refs_get_write_nth.branch(
  +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>, +rem_p: Word(32n), +base: Word(33n), off: Nat, +t: Ex.Wasm.Refs, +v: Sx.Wasm.Value,
  +hp_nat: {Word.to_nat(32n, rem_p) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +hbw: {base == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, base)) : Word(33n)},
  +hfit_next: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, base)), Sd.Word.pad(32n, 48n, rem_p)), Sim.Sim.pow2_32_80())) == True{} : Bool},
  +k: Word(33n),
  +hk: {Word.to_nat(33n, k) == Nat.add(Word.to_nat(33n, base), off) : Nat},
  +hat: {Sim.Sim.nth(Sx.Wasm.Value, Con{x, rest}, off) == Some{v} : Maybe<&2, Sx.Wasm.Value>},
  ih: @+rp:Word(32n) -> @+off2:Nat -> @+t2:Ex.Wasm.Refs ->
    {Word.to_nat(32n, rp) == List.length(&2, Sx.Wasm.Value, rest) : Nat} ->
    {Word.to_nat(33n, k) == Nat.add(Word.to_nat(33n, Word.inc(33n, base)), off2) : Nat} ->
    {Sim.Sim.nth(Sx.Wasm.Value, rest, off2) == Some{v} : Maybe<&2, Sx.Wasm.Value>} ->
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, base)), Sd.Word.pad(32n, 48n, rp)), Sim.Sim.pow2_32_80())) == True{} : Bool} ->
    {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(rest, Sd.Word.pad(33n, 31n, Word.inc(33n, base)), t2), Sd.Word.pad(33n, 31n, k)) == v : Sx.Wasm.Value}
) -> {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(rest, Sd.Word.pad(33n, 31n, Word.inc(33n, base)), Ex.Wasm.Refs.set(t, Sd.Word.pad(33n, 31n, base), x)), Sd.Word.pad(33n, 31n, k)) == v : Sx.Wasm.Value}:
  match off:
    case 0n:
      +ek_nat = Equal.trans(Nat, Word.to_nat(33n, k), Nat.add(Word.to_nat(33n, base), 0n), Word.to_nat(33n, base),
        hk, Sim.Sim.nat_add_zero_r(Word.to_nat(33n, base)))
      +ek = CSim.word_eq_of_to_nat(33n, k, base, ek_nat)
      +exv = CSim.some_inj(Sx.Wasm.Value, x, v, hat)
      +b64 = Sd.Word.pad(33n, 31n, base)
      +t1 = Ex.Wasm.Refs.set(t, b64, x)
      %Equal.sym(Word(33n), k, base, ek) :
        {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(rest, Sd.Word.pad(33n, 31n, Word.inc(33n, base)), t1), Sd.Word.pad(33n, 31n, _)) == v : Sx.Wasm.Value}
      Equal.trans(Sx.Wasm.Value,
        Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(rest, Sd.Word.pad(33n, 31n, Word.inc(33n, base)), t1), b64),
        Ex.Wasm.Refs.get(t1, b64), v,
        CSim.refs_get_write_lt(rest, rem_p, Word.inc(33n, base), base, t1, hp_nat, CSim.word_lt_inc_pad33_33(base, hbw), hfit_next),
        Equal.trans(Sx.Wasm.Value, Ex.Wasm.Refs.get(t1, b64), x, v,
          CSim.refs_get_set_same(t, b64, x, CSim.word_lt_inc_pad33_64(base)), exv))
    case 1n+(+off2):
      +hk2 = Equal.trans(Nat, Word.to_nat(33n, k), Nat.add(Word.to_nat(33n, base), 1n+off2),
        Nat.add(Word.to_nat(33n, Word.inc(33n, base)), off2),
        hk,
        Equal.trans(Nat, Nat.add(Word.to_nat(33n, base), 1n+off2), 1n+Nat.add(Word.to_nat(33n, base), off2),
          Nat.add(Word.to_nat(33n, Word.inc(33n, base)), off2),
          Sim.Sim.nat_add_succ_r(Word.to_nat(33n, base), off2),
          Equal.cong(Nat, Nat, z => Nat.add(z, off2), 1n+Word.to_nat(33n, base), Word.to_nat(33n, Word.inc(33n, base)),
            Equal.sym(Nat, Word.to_nat(33n, Word.inc(33n, base)), 1n+Word.to_nat(33n, base), Sim.Sim.addr33_inc_nat(base, hbw)))))
      ih(rem_p, off2, Ex.Wasm.Refs.set(t, Sd.Word.pad(33n, 31n, base), x), hp_nat, hk2, hat, hfit_next)

def CSim.refs_get_write_nth.step2(
  +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>, +rem_p: Word(32n), +base: Word(33n), +off: Nat, +t: Ex.Wasm.Refs, +v: Sx.Wasm.Value,
  +hp_nat: {Word.to_nat(32n, rem_p) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  rb: {base == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, base)) : Word(33n)} &
      {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, base)), Sd.Word.pad(32n, 48n, rem_p)), Sim.Sim.pow2_32_80())) == True{} : Bool},
  +k: Word(33n),
  +hk: {Word.to_nat(33n, k) == Nat.add(Word.to_nat(33n, base), off) : Nat},
  +hat: {Sim.Sim.nth(Sx.Wasm.Value, Con{x, rest}, off) == Some{v} : Maybe<&2, Sx.Wasm.Value>},
  ih: @+rp:Word(32n) -> @+off2:Nat -> @+t2:Ex.Wasm.Refs ->
    {Word.to_nat(32n, rp) == List.length(&2, Sx.Wasm.Value, rest) : Nat} ->
    {Word.to_nat(33n, k) == Nat.add(Word.to_nat(33n, Word.inc(33n, base)), off2) : Nat} ->
    {Sim.Sim.nth(Sx.Wasm.Value, rest, off2) == Some{v} : Maybe<&2, Sx.Wasm.Value>} ->
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, base)), Sd.Word.pad(32n, 48n, rp)), Sim.Sim.pow2_32_80())) == True{} : Bool} ->
    {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(rest, Sd.Word.pad(33n, 31n, Word.inc(33n, base)), t2), Sd.Word.pad(33n, 31n, k)) == v : Sx.Wasm.Value}
) -> {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(Con{x, rest}, Sd.Word.pad(33n, 31n, base), t), Sd.Word.pad(33n, 31n, k)) == v : Sx.Wasm.Value}:
  (+hbw, +hfit_next) = rb
  +b64 = Sd.Word.pad(33n, 31n, base)
  +k64 = Sd.Word.pad(33n, 31n, k)
  +einc64 = Sim.Sim.addr33_inc_64(base, hbw)
  +eincn = Sim.Sim.addr33_inc_nat(base, hbw)
  +t1 = Ex.Wasm.Refs.set(t, b64, x)
  %Equal.sym(Word(64n), Word.inc(64n, b64), Sd.Word.pad(33n, 31n, Word.inc(33n, base)), einc64) :
    {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(rest, _, t1), k64) == v : Sx.Wasm.Value}
  CSim.refs_get_write_nth.branch(x, rest, rem_p, base, off, t, v, hp_nat, hbw, hfit_next, k, hk, hat, ih)

def CSim.refs_get_write_nth.step(
  +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>, +rem_w: Word(32n), +base: Word(33n), +off: Nat, +t: Ex.Wasm.Refs, +v: Sx.Wasm.Value,
  r_pred: &wp:Word(32n) ->
    {Word.inc(80n, Sd.Word.pad(32n, 48n, wp)) == Sd.Word.pad(32n, 48n, rem_w) : Word(80n)} &
    {Word.to_nat(32n, wp) == List.length(&2, Sx.Wasm.Value, rest) : Nat},
  +k: Word(33n),
  +hk: {Word.to_nat(33n, k) == Nat.add(Word.to_nat(33n, base), off) : Nat},
  +hat: {Sim.Sim.nth(Sx.Wasm.Value, Con{x, rest}, off) == Some{v} : Maybe<&2, Sx.Wasm.Value>},
  +hfit: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, base), Sd.Word.pad(32n, 48n, rem_w)), Sim.Sim.pow2_32_80())) == True{} : Bool},
  ih: @+rp:Word(32n) -> @+off2:Nat -> @+t2:Ex.Wasm.Refs ->
    {Word.to_nat(32n, rp) == List.length(&2, Sx.Wasm.Value, rest) : Nat} ->
    {Word.to_nat(33n, k) == Nat.add(Word.to_nat(33n, Word.inc(33n, base)), off2) : Nat} ->
    {Sim.Sim.nth(Sx.Wasm.Value, rest, off2) == Some{v} : Maybe<&2, Sx.Wasm.Value>} ->
    {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, base)), Sd.Word.pad(32n, 48n, rp)), Sim.Sim.pow2_32_80())) == True{} : Bool} ->
    {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(rest, Sd.Word.pad(33n, 31n, Word.inc(33n, base)), t2), Sd.Word.pad(33n, 31n, k)) == v : Sx.Wasm.Value}
) -> {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(Con{x, rest}, Sd.Word.pad(33n, 31n, base), t), Sd.Word.pad(33n, 31n, k)) == v : Sx.Wasm.Value}:
  (+rem_p, (+einc_rem, +hp_nat)) = r_pred
  CSim.refs_get_write_nth.step2(x, rest, rem_p, base, off, t, v, hp_nat,
    CSim.addr33_step_rem(base, rem_p, rem_w, einc_rem, hfit), k, hk, hat, ih)

def CSim.refs_get_write_nth(
  vs: List<&2, Sx.Wasm.Value>, +rem_w: Word(32n), +base: Word(33n), +off: Nat, +t: Ex.Wasm.Refs, +v: Sx.Wasm.Value, +k: Word(33n),
  +hlen: {Word.to_nat(32n, rem_w) == List.length(&2, Sx.Wasm.Value, vs) : Nat},
  +hk: {Word.to_nat(33n, k) == Nat.add(Word.to_nat(33n, base), off) : Nat},
  +hat: {Sim.Sim.nth(Sx.Wasm.Value, vs, off) == Some{v} : Maybe<&2, Sx.Wasm.Value>},
  +hfit: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, base), Sd.Word.pad(32n, 48n, rem_w)), Sim.Sim.pow2_32_80())) == True{} : Bool}
) -> {Ex.Wasm.Refs.get(Ex.Wasm.Refs.write(vs, Sd.Word.pad(33n, 31n, base), t), Sd.Word.pad(33n, 31n, k)) == v : Sx.Wasm.Value}:
  match vs:
    case Nil{}:
      Sim.Sim.ft({Ex.Wasm.Refs.get(t, Sd.Word.pad(33n, 31n, k)) == v : Sx.Wasm.Value},
        Equal.cong(Maybe<&2, Sx.Wasm.Value>, Bool, m => Sim.Sim.maybe_is_some(Sx.Wasm.Value, m), None{}, Some{v}, hat))
    case Con{+x, +rest}:
      CSim.refs_get_write_nth.step(x, rest, rem_w, base, off, t, v,
        CSim.word_pred_pad(32n, 48n, rem_w, List.length(&2, Sx.Wasm.Value, rest), hlen), k, hk, hat, hfit,
        rp => off2 => t2 => hln => hk2 => hat2 => hft2 =>
          CSim.refs_get_write_nth(rest, rp, Word.inc(33n, base), off2, t2, v, k, hln, hk2, hat2, hft2))

def CSim.nth_func_vals(fns: List<&2, U32>, i: Nat, +fn_idx: U32,
  h: {Sim.Sim.nth(U32, fns, i) == Some{fn_idx} : Maybe<&2, U32>}
) -> {Sim.Sim.nth(Sx.Wasm.Value, CSim.func_vals(fns), i) == Some{Sx.Wasm.Value.func{fn_idx}} : Maybe<&2, Sx.Wasm.Value>}:
  match fns i:
    case Nil{} _:
      Sim.Sim.ft({None{} == Some{Sx.Wasm.Value.func{fn_idx}} : Maybe<&2, Sx.Wasm.Value>},
        Equal.cong(Maybe<&2, U32>, Bool, m => Sim.Sim.maybe_is_some(U32, m), None{}, Some{fn_idx}, h))
    case Con{+f, _} 0n:
      Equal.cong(U32, Maybe<&2, Sx.Wasm.Value>, z => Some{Sx.Wasm.Value.func{z}}, f, fn_idx, CSim.some_inj(U32, f, fn_idx, h))
    case Con{_, rest} 1n+j:
      CSim.nth_func_vals(rest, j, fn_idx, h)

def CSim.word_pad_eq_cat(n: Nat, +m: Nat, w: Word(n)) ->
  {Sd.Word.pad(n, m, w) == Sd.Word.cat(n, m, w, Word.zero(m)) : Word(Nat.add(n, m))}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{b, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{b, r},
        Sd.Word.pad(p, m, t), Sd.Word.cat(p, m, t, Word.zero(m)), CSim.word_pad_eq_cat(p, m, t))

def CSim.word_pad32_48_le_pow2_32(+w: Word(32n)) ->
  {Cmp.is_le(Word.cmp(80n, Sd.Word.pad(32n, 48n, w), Sim.Sim.pow2_32_80())) == True{} : Bool}:
  +ec = Equal.trans(Cmp,
    Word.cmp(80n, Sd.Word.pad(32n, 48n, w), Sim.Sim.pow2_32_80()),
    Word.cmp(80n, Sd.Word.cat(32n, 48n, w, Word.zero(48n)), Sim.Sim.pow2_32_80()),
    LT{},
    Equal.cong(Word(80n), Cmp, x => Word.cmp(80n, x, Sim.Sim.pow2_32_80()),
      Sd.Word.pad(32n, 48n, w), Sd.Word.cat(32n, 48n, w, Word.zero(48n)), CSim.word_pad_eq_cat(32n, 48n, w)),
    Equal.trans(Cmp,
      Word.cmp(80n, Sd.Word.cat(32n, 48n, w, Word.zero(48n)), Sim.Sim.pow2_32_80()),
      Sim.Sim.cmp_seq(Word.cmp(32n, w, Word.zero(32n)), Word.cmp(48n, Word.zero(48n), WCon{True{}, Word.zero(47n)})),
      LT{},
      Sim.Sim.word_cmp_cat(32n, 48n, w, Word.zero(48n), Word.zero(32n), WCon{True{}, Word.zero(47n)}),
      {==}))
  Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(80n, Sd.Word.pad(32n, 48n, w), Sim.Sim.pow2_32_80()), LT{}, ec)

def CSim.word_add_zero_l(n: Nat, w: Word(n)) -> {Word.add(n, Word.zero(n), w) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.add(p, Word.zero(p), t), t, CSim.word_add_zero_l(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r}, Word.add(p, Word.zero(p), t), t, CSim.word_add_zero_l(p, t))

# Theorem 4: Active element segment initialization (matching `ETP.elem_entry_round`
# in `WasmEmit/table_proof.bend`) yields a valid `CSim.TableEntry` for every slot `idx`.
def CSim.table_entry_from_active_elem(
  +fns: List<&2, U32>, size32: U32, idx: U32, +fn_idx: U32, +v0: Sx.Wasm.Value, +tmax: Maybe<&2, Word(64n)>, +rest_tabs: List<&2, Ex.Wasm.Tab>,
  +hlen: {U32.to_nat(size32) == List.length(&2, U32, fns) : Nat},
  +hat: {Ex.Wasm.at(U32, fns, idx) == Some{fn_idx} : Maybe<&2, U32>},
  +hfits: {Ex.Wasm.fits64(Em.Emit.u32_to_w64(size32), Em.Emit.u32_to_w64(idx), Ex.Wasm.one()) == True{} : Bool}
) -> CSim.TableEntry<
       Con{Ex.Wasm.Tab{False{}, Em.Emit.u32_to_w64(size32), tmax,
             Ex.Wasm.Refs.write(CSim.func_vals(fns), Word.zero(64n), Ex.Wasm.Refs.all{v0})}, rest_tabs},
       idx, fn_idx>:
  match size32 idx:
    case U32{+sw} U32{+iw}:
      +refs = Ex.Wasm.Refs.write(CSim.func_vals(fns), Word.zero(64n), Ex.Wasm.Refs.all{v0})
      +hnth_u = Equal.trans(Maybe<&2, U32>, Sim.Sim.nth(U32, fns, Word.to_nat(32n, iw)),
        Ex.Wasm.at(U32, fns, U32{iw}), Some{fn_idx},
        Equal.sym(Maybe<&2, U32>, Ex.Wasm.at(U32, fns, U32{iw}), Sim.Sim.nth(U32, fns, Word.to_nat(32n, iw)),
          Sim.Sim.wasm_at_nth(U32, fns, U32{iw})), hat)
      +hnth_v = CSim.nth_func_vals(fns, Word.to_nat(32n, iw), fn_idx, hnth_u)
      +hfit0 : {Cmp.is_le(Word.cmp(80n, Word.add(80n, Word.zero(80n), Sd.Word.pad(32n, 48n, sw)), Sim.Sim.pow2_32_80())) == True{} : Bool} =
        (%Equal.sym(Word(80n), Word.add(80n, Word.zero(80n), Sd.Word.pad(32n, 48n, sw)), Sd.Word.pad(32n, 48n, sw),
           CSim.word_add_zero_l(80n, Sd.Word.pad(32n, 48n, sw))) :
           {Cmp.is_le(Word.cmp(80n, _, Sim.Sim.pow2_32_80())) == True{} : Bool};
         CSim.word_pad32_48_le_pow2_32(sw))
      +hlen_v = Equal.trans(Nat, Word.to_nat(32n, sw), List.length(&2, U32, fns), List.length(&2, Sx.Wasm.Value, CSim.func_vals(fns)),
        hlen, Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, CSim.func_vals(fns)), List.length(&2, U32, fns), CSim.len_func_vals(fns)))
      +ek = Sim.Sim.word_to_nat_pad(32n, 1n, iw)
      +e64 = Sim.Sim.word_pad_pad(32n, 1n, 31n, iw)
      +href : {Ex.Wasm.Refs.get(refs, Sd.Word.pad(32n, 32n, iw)) == Sx.Wasm.Value.func{fn_idx} : Sx.Wasm.Value} =
        (%e64 : {Ex.Wasm.Refs.get(refs, _) == Sx.Wasm.Value.func{fn_idx} : Sx.Wasm.Value};
         CSim.refs_get_write_nth(CSim.func_vals(fns), sw, Word.zero(33n), Word.to_nat(32n, iw),
           Ex.Wasm.Refs.all{v0}, Sx.Wasm.Value.func{fn_idx}, Sd.Word.pad(32n, 1n, iw),
           hlen_v, ek, hnth_v, hfit0))
      CSim.TableEntry.mk{False{}, Sd.Word.pad(32n, 32n, sw), tmax, refs, {==}, hfits, href}

# ==============================================================================
# 6. Multi-Frame `Wasm.call.go` Simulation (`call`, `call_ref`, `mem_copy`, all Stmts)
# ==============================================================================

# First-order store invariant tying Wasm memory 0 (with growable page count
# `min_pages <= cur_pages <= max_pages32()`), table bank, global-3 presence,
# and `Sim.MemAgree(mem, bytes)`.
type CSim.StoreOk<s: Ex.Wasm.Store, mem: List<&2, Word(8n)>, min_pages: Word(64n), max: Maybe<&2, Word(64n)>, tables: List<&2, Ex.Wasm.Tab>> is Data:
  CSim.StoreOk.mk{
    cur_pages: Word(64n),
    bytes: Mm.Wasm.Bytes,
    hmem0: {Ex.Wasm.Store.mem(s, 0) == Some{Mm.Wasm.Mem{False{}, cur_pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
    hmin: {Cmp.is_le(Word.cmp(64n, min_pages, cur_pages)) == True{} : Bool},
    hp32: {Cmp.is_le(Word.cmp(64n, cur_pages, Sim.Sim.max_pages32())) == True{} : Bool},
    htab: {Ex.Wasm.Store.tables(s) == tables : List<&2, Ex.Wasm.Tab>},
    hg3: {Nat.is_lt(3n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s))) == True{} : Bool},
    hagree: Sim.Sim.MemAgree(mem, bytes)
  }

def CSim.store_ok_with_mem(
  +s: Ex.Wasm.Store, +mem: List<&2, Word(8n)>, +mem2: List<&2, Word(8n)>,
  +min_pages: Word(64n), +cur_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +tables: List<&2, Ex.Wasm.Tab>, +bytes: Mm.Wasm.Bytes, +bytes2: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(s, 0) == Some{Mm.Wasm.Mem{False{}, cur_pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hmin: {Cmp.is_le(Word.cmp(64n, min_pages, cur_pages)) == True{} : Bool},
  +hp32: {Cmp.is_le(Word.cmp(64n, cur_pages, Sim.Sim.max_pages32())) == True{} : Bool},
  +htab: {Ex.Wasm.Store.tables(s) == tables : List<&2, Ex.Wasm.Tab>},
  +hg3: {Nat.is_lt(3n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s))) == True{} : Bool},
  +hagree2: Sim.Sim.MemAgree(mem2, bytes2)
) -> CSim.StoreOk<Ex.Wasm.Store.with_mem(s, 0, Mm.Wasm.Mem{False{}, cur_pages, max, bytes2}), mem2, min_pages, max, tables>:
  +m2 = {Mm.Wasm.Mem{False{}, cur_pages, max, bytes2} : Mm.Wasm.Mem}
  +hm2 = Sim.Sim.store_mem_with_mem0(s, Mm.Wasm.Mem{False{}, cur_pages, max, bytes}, m2, hmem0)
  +ht2 = Equal.trans(List<&2, Ex.Wasm.Tab>,
    Ex.Wasm.Store.tables(Ex.Wasm.Store.with_mem(s, 0, m2)), Ex.Wasm.Store.tables(s), tables,
    CSim.store_tables_with_mem(s, 0, m2), htab)
  +eg = Sim.Sim.store_globals_with_mem(s, 0, m2)
  +hg3_2 : {Nat.is_lt(3n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(Ex.Wasm.Store.with_mem(s, 0, m2)))) == True{} : Bool} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(Ex.Wasm.Store.with_mem(s, 0, m2)), Ex.Wasm.Store.globals(s), eg) :
       {Nat.is_lt(3n, List.length(&2, Sx.Wasm.Value, _)) == True{} : Bool}; hg3)
  CSim.StoreOk.mk{cur_pages, bytes2, hm2, hmin, hp32, ht2, hg3_2, hagree2}

def CSim.store_ok_with_g3(
  +s: Ex.Wasm.Store, +mem: List<&2, Word(8n)>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +tables: List<&2, Ex.Wasm.Tab>, +status: U32,
  hs: CSim.StoreOk<s, mem, min_pages, max, tables>
) -> CSim.StoreOk<Ex.Wasm.Store.with_globals(s, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), 3, Sx.Wasm.Value.i32{status})),
       mem, min_pages, max, tables>:
  match hs:
    case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, +htab, +hg3, +hag}:
      +gs2 = Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), 3, Sx.Wasm.Value.i32{status})
      +s2 = Ex.Wasm.Store.with_globals(s, gs2)
      +hm2 = Equal.trans(Maybe<&2, Mm.Wasm.Mem>, Ex.Wasm.Store.mem(s2, 0), Ex.Wasm.Store.mem(s, 0),
        Some{Mm.Wasm.Mem{False{}, cp, max, bs}}, Sim.Sim.store_mem_with_globals(s, gs2, 0), hm0)
      +ht2 = Equal.trans(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(s2), Ex.Wasm.Store.tables(s), tables,
        CSim.store_tables_with_globals(s, gs2), htab)
      +eg = Sim.Sim.store_globals_with_globals(s, gs2)
      +elen = CSim.len_put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), 3, Sx.Wasm.Value.i32{status})
      +hg3_2 : {Nat.is_lt(3n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s2))) == True{} : Bool} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), gs2, eg) :
           {Nat.is_lt(3n, List.length(&2, Sx.Wasm.Value, _)) == True{} : Bool};
         %Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, gs2), List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s)), elen) :
           {Nat.is_lt(3n, _) == True{} : Bool}; hg3)
      CSim.StoreOk.mk{cp, bs, hm2, hmin, hp32, ht2, hg3_2, hag}

def CSim.at_g3_with_g3(
  +s: Ex.Wasm.Store, +mem: List<&2, Word(8n)>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +tables: List<&2, Ex.Wasm.Tab>, +status: U32,
  hs: CSim.StoreOk<s, mem, min_pages, max, tables>
) -> {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(
        Ex.Wasm.Store.with_globals(s, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), 3, Sx.Wasm.Value.i32{status}))), 3) ==
      Some{Sx.Wasm.Value.i32{status}} : Maybe<&2, Sx.Wasm.Value>}:
  match hs:
    case CSim.StoreOk.mk{_, _, _, _, _, _, +hg3, _}:
      +gs2 = Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), 3, Sx.Wasm.Value.i32{status})
      %Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(Ex.Wasm.Store.with_globals(s, gs2)), gs2,
        Sim.Sim.store_globals_with_globals(s, gs2)) :
        {Ex.Wasm.at(Sx.Wasm.Value, _, 3) == Some{Sx.Wasm.Value.i32{status}} : Maybe<&2, Sx.Wasm.Value>}
      CSim.at_put_same3(Ex.Wasm.Store.globals(s), Sx.Wasm.Value.i32{status}, hg3)

# Multi-frame outcome witnesses (`ContOut`, `RetOut`, `HaltOut`, `HaltContOut`)
type CSim.ContOut<fx: Ex.Wasm.Fixed, f0: Ex.Wasm.Frame, f2: Ex.Wasm.Frame, callers: List<&2, Ex.Wasm.Frame>, s0: Ex.Wasm.Store, cs0: List<&2, Nat>, mem2: List<&2, Word(8n)>, min_pages: Word(64n), max: Maybe<&2, Word(64n)>, tables: List<&2, Ex.Wasm.Tab>> is Type:
  CSim.ContOut.ok{
    k: Nat,
    s2: Ex.Wasm.Store,
    cs2: List<&2, Nat>,
    hcall: @+rem:Nat -> @+n:Nat ->
      {Wm.Wasm.call.go(Nat.add(k, rem), n, fx, Con{f0, callers}, s0, cs0) ==
       Wm.Wasm.call.go(rem, Nat.add(k, n), fx, Con{f2, callers}, s2, cs2) : Wm.Wasm.Call},
    hs2: CSim.StoreOk<s2, mem2, min_pages, max, tables>,
    hg3_eq: {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s2), 3) ==
             Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s0), 3) : Maybe<&2, Sx.Wasm.Value>}
  }
  CSim.ContOut.oos{
    k: Nat,
    s2: Ex.Wasm.Store,
    cs2: List<&2, Nat>,
    hcall: @+rem:Nat -> @+n:Nat ->
      {Wm.Wasm.call.go(Nat.add(k, rem), n, fx, Con{f0, callers}, s0, cs0) ==
       Wm.Wasm.Call.out_of_stack{s2, cs2} : Wm.Wasm.Call}
  }

type CSim.RetOut<fx: Ex.Wasm.Fixed, f0: Ex.Wasm.Frame, callers: List<&2, Ex.Wasm.Frame>, s0: Ex.Wasm.Store, cs0: List<&2, Nat>, val: Word(64n), mem2: List<&2, Word(8n)>, min_pages: Word(64n), max: Maybe<&2, Word(64n)>, tables: List<&2, Ex.Wasm.Tab>> is Type:
  CSim.RetOut.ok{
    k: Nat,
    s2: Ex.Wasm.Store,
    cs2: List<&2, Nat>,
    hcall: @+rem:Nat -> @+n:Nat ->
      {Wm.Wasm.call.go(Nat.add(k, rem), n, fx, Con{f0, callers}, s0, cs0) ==
       CSim.call_after_return(rem, Nat.add(k, n), fx, [Sx.Wasm.Value.i64{val}], callers, s2, cs2) : Wm.Wasm.Call},
    hs2: CSim.StoreOk<s2, mem2, min_pages, max, tables>,
    hg3_eq: {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s2), 3) ==
             Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s0), 3) : Maybe<&2, Sx.Wasm.Value>}
  }
  CSim.RetOut.oos{
    k: Nat,
    s2: Ex.Wasm.Store,
    cs2: List<&2, Nat>,
    hcall: @+rem:Nat -> @+n:Nat ->
      {Wm.Wasm.call.go(Nat.add(k, rem), n, fx, Con{f0, callers}, s0, cs0) ==
       Wm.Wasm.Call.out_of_stack{s2, cs2} : Wm.Wasm.Call}
  }

type CSim.HaltOut<fx: Ex.Wasm.Fixed, f0: Ex.Wasm.Frame, callers: List<&2, Ex.Wasm.Frame>, s0: Ex.Wasm.Store, cs0: List<&2, Nat>, status: U32, mem2: List<&2, Word(8n)>, min_pages: Word(64n), max: Maybe<&2, Word(64n)>, tables: List<&2, Ex.Wasm.Tab>> is Type:
  CSim.HaltOut.ok{
    k: Nat,
    s2: Ex.Wasm.Store,
    cs2: List<&2, Nat>,
    hcall: @+rem:Nat -> @+n:Nat ->
      {Wm.Wasm.call.go(Nat.add(k, rem), n, fx, Con{f0, callers}, s0, cs0) ==
       CSim.call_after_return(rem, Nat.add(k, n), fx, [Sx.Wasm.Value.i64{Word.zero(64n)}], callers, s2, cs2) : Wm.Wasm.Call},
    hs2: CSim.StoreOk<s2, mem2, min_pages, max, tables>,
    hg3_set: {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s2), 3) ==
              Some{Sx.Wasm.Value.i32{status}} : Maybe<&2, Sx.Wasm.Value>}
  }
  CSim.HaltOut.oos{
    k: Nat,
    s2: Ex.Wasm.Store,
    cs2: List<&2, Nat>,
    hcall: @+rem:Nat -> @+n:Nat ->
      {Wm.Wasm.call.go(Nat.add(k, rem), n, fx, Con{f0, callers}, s0, cs0) ==
       Wm.Wasm.Call.out_of_stack{s2, cs2} : Wm.Wasm.Call}
  }

# Exact continuation outcome when a callee halts during a non-tail `call`/`call_ref`:
# caller continues at `f2` with `dst := 0` and `global 3 == status` (or hits `out_of_stack`).
type CSim.HaltContOut<fx: Ex.Wasm.Fixed, f0: Ex.Wasm.Frame, f2: Ex.Wasm.Frame, callers: List<&2, Ex.Wasm.Frame>, s0: Ex.Wasm.Store, cs0: List<&2, Nat>, status: U32, mem2: List<&2, Word(8n)>, min_pages: Word(64n), max: Maybe<&2, Word(64n)>, tables: List<&2, Ex.Wasm.Tab>> is Type:
  CSim.HaltContOut.ok{
    k: Nat,
    s2: Ex.Wasm.Store,
    cs2: List<&2, Nat>,
    hcall: @+rem:Nat -> @+n:Nat ->
      {Wm.Wasm.call.go(Nat.add(k, rem), n, fx, Con{f0, callers}, s0, cs0) ==
       Wm.Wasm.call.go(rem, Nat.add(k, n), fx, Con{f2, callers}, s2, cs2) : Wm.Wasm.Call},
    hs2: CSim.StoreOk<s2, mem2, min_pages, max, tables>,
    hg3_set: {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s2), 3) ==
              Some{Sx.Wasm.Value.i32{status}} : Maybe<&2, Sx.Wasm.Value>}
  }
  CSim.HaltContOut.oos{
    k: Nat,
    s2: Ex.Wasm.Store,
    cs2: List<&2, Nat>,
    hcall: @+rem:Nat -> @+n:Nat ->
      {Wm.Wasm.call.go(Nat.add(k, rem), n, fx, Con{f0, callers}, s0, cs0) ==
       Wm.Wasm.Call.out_of_stack{s2, cs2} : Wm.Wasm.Call}
  }

def CSim.is_ret(st: Sm.Bir.Step) -> Bool:
  match st:
    case Sm.Bir.Step.ret{_, _}: True{}
    case _: False{}

def CSim.is_ret_or_halt(st: Sm.Bir.Step) -> Bool:
  match st:
    case Sm.Bir.Step.ret{_, _}: True{}
    case Sm.Bir.Step.halt{_, _}: True{}
    case _: False{}

def CSim.is_ret_implies_ret_or_halt(st: Sm.Bir.Step, h: {CSim.is_ret(st) == True{} : Bool}) ->
  {CSim.is_ret_or_halt(st) == True{} : Bool}:
  match st:
    case Sm.Bir.Step.ret{_, _}: {==}
    case Sm.Bir.Step.halt{_, _}: {==}
    case Sm.Bir.Step.cont{_, _}: h
    case Sm.Bir.Step.trap{}: h
    case Sm.Bir.Step.not_done{}: h

def CSim.CalleeOut(
  +fx: Ex.Wasm.Fixed,
  +f_callee: Ex.Wasm.Frame,
  +callers: List<&2, Ex.Wasm.Frame>,
  +s0: Ex.Wasm.Store,
  +cs0: List<&2, Nat>,
  +min_pages: Word(64n),
  +max: Maybe<&2, Word(64n)>,
  +tables: List<&2, Ex.Wasm.Tab>,
  res: Sm.Bir.Step
) -> Type:
  match res:
    case Sm.Bir.Step.ret{val, mem2}:
      CSim.RetOut<fx, f_callee, callers, s0, cs0, val, mem2, min_pages, max, tables>
    case Sm.Bir.Step.halt{st, mem2}:
      CSim.HaltOut<fx, f_callee, callers, s0, cs0, st, mem2, min_pages, max, tables>
    case _:
      Unit

# Abstract callee execution witness — instantiable by BOTH runtime functions
# (`rt_alloc`, `rt_hash64`, `rt_v128_eq` with arbitrary locals & page growth)
# AND lowered user `Bir.Func`s (`CSim.callee_from_bir_func`).
type CSim.FuncCallOk<fx: Ex.Wasm.Fixed, tables: List<&2, Ex.Wasm.Tab>, min_pages: Word(64n), max: Maybe<&2, Word(64n)>, fn_idx: U32, args: List<&2, Word(64n)>, s0: Ex.Wasm.Store, res: Sm.Bir.Step> is Type:
  CSim.FuncCallOk.mk{
    ty_idx: U32,
    ls: List<&2, Sx.Wasm.Valtype>,
    body: List<&2, Sx.Wasm.Instr>,
    ps: List<&2, Sx.Wasm.Valtype>,
    qs: List<&2, Sx.Wasm.Valtype>,
    hfn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), fn_idx) == Some{Sx.Wasm.Func{ty_idx, ls, body}} : Maybe<&2, Sx.Wasm.Func>},
    hty: {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), ty_idx) == Some{Sx.Wasm.Functype{ps, qs}} : Maybe<&2, Sx.Wasm.Functype>},
    har: {List.length(&2, Sx.Wasm.Valtype, ps) == List.length(&2, Word(64n), args) : Nat},
    hres: {List.length(&2, Sx.Wasm.Valtype, qs) == 1n : Nat},
    hexec: @+callers:List<&2, Ex.Wasm.Frame> -> @+cs:List<&2, Nat> ->
      CSim.CalleeOut(fx,
        Ex.Wasm.Frame{body, Nil{}, 1n, Nil{},
          List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(ls))},
        callers, s0, cs, min_pages, max, tables, res)
  }

# Abstract indirect table-0 callee witness for `Bir.Stmt.call_ref`.
type CSim.TableCallOk<fx: Ex.Wasm.Fixed, tables: List<&2, Ex.Wasm.Tab>, min_pages: Word(64n), max: Maybe<&2, Word(64n)>, idx: U32, ty_idx: U32, args: List<&2, Word(64n)>, s0: Ex.Wasm.Store, res: Sm.Bir.Step> is Type:
  CSim.TableCallOk.mk{
    fn_idx: U32,
    htab: CSim.TableEntry<tables, idx, fn_idx>,
    hcall: CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, res>
  }

def CSim.no_table_spec(
  u: Unit, +fx: Ex.Wasm.Fixed, +tables: List<&2, Ex.Wasm.Tab>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +idx: U32, +ty_idx: U32, +args: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +s0: Ex.Wasm.Store,
  hs0: CSim.StoreOk<s0, mem, min_pages, max, tables>,
  hok: {CSim.is_ret_or_halt(CSim.no_ref_oracle(idx, ty_idx, args, mem)) == True{} : Bool}
) -> CSim.TableCallOk<fx, tables, min_pages, max, idx, ty_idx, args, s0, CSim.no_ref_oracle(idx, ty_idx, args, mem)>:
  Sim.Sim.ft(CSim.TableCallOk<fx, tables, min_pages, max, idx, ty_idx, args, s0, CSim.no_ref_oracle(idx, ty_idx, args, mem)>, hok)

def CSim.StmtMatch(
  +fx: Ex.Wasm.Fixed,
  +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>,
  +min_pages: Word(64n),
  +max: Maybe<&2, Word(64n)>,
  +tables: List<&2, Ex.Wasm.Tab>,
  +f0: Ex.Wasm.Frame,
  +s0: Ex.Wasm.Store,
  +cs0: List<&2, Nat>,
  res: Sm.Bir.Step
) -> Type:
  match res:
    case Sm.Bir.Step.cont{regs2, mem2}:
      CSim.ContOut<fx, f0, Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs2)},
        callers, s0, cs0, mem2, min_pages, max, tables>
    case Sm.Bir.Step.ret{val, mem2}:
      CSim.RetOut<fx, f0, callers, s0, cs0, val, mem2, min_pages, max, tables>
    case Sm.Bir.Step.halt{st, mem2}:
      CSim.HaltOut<fx, f0, callers, s0, cs0, st, mem2, min_pages, max, tables>
    case Sm.Bir.Step.trap{}:
      Unit
    case Sm.Bir.Step.not_done{}:
      Unit

# Combinators on `ContOut` / `RetOut` / `HaltOut` / `StmtMatch`
def CSim.cont_out_prepend_call(
  +k1: Nat, +fx: Ex.Wasm.Fixed, +f0: Ex.Wasm.Frame, +f1: Ex.Wasm.Frame, +f2: Ex.Wasm.Frame,
  +callers: List<&2, Ex.Wasm.Frame>, +s0: Ex.Wasm.Store, +s1: Ex.Wasm.Store, +cs0: List<&2, Nat>, +cs1: List<&2, Nat>,
  +mem2: List<&2, Word(8n)>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  hc1: @+rem:Nat -> @+n:Nat ->
    {Wm.Wasm.call.go(Nat.add(k1, rem), n, fx, Con{f0, callers}, s0, cs0) ==
     Wm.Wasm.call.go(rem, Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1) : Wm.Wasm.Call},
  +hg1: {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s1), 3) ==
         Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s0), 3) : Maybe<&2, Sx.Wasm.Value>},
  c2: CSim.ContOut<fx, f1, f2, callers, s1, cs1, mem2, min_pages, max, tables>
) -> CSim.ContOut<fx, f0, f2, callers, s0, cs0, mem2, min_pages, max, tables>:
  match c2:
    case CSim.ContOut.ok{+k2, +s2, +cs2, hc2, hs2, +hg2}:
      CSim.ContOut.ok{Nat.add(k1, k2), s2, cs2,
        rem => n =>
          Equal.trans(Wm.Wasm.Call,
            Wm.Wasm.call.go(Nat.add(Nat.add(k1, k2), rem), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(rem, Nat.add(Nat.add(k1, k2), n), fx, Con{f2, callers}, s2, cs2),
            Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(z, n, fx, Con{f0, callers}, s0, cs0),
              Nat.add(Nat.add(k1, k2), rem), Nat.add(k1, Nat.add(k2, rem)), Sim.Sim.nat_add_assoc(k1, k2, rem)),
            Equal.trans(Wm.Wasm.Call,
              Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
              Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
              Wm.Wasm.call.go(rem, Nat.add(Nat.add(k1, k2), n), fx, Con{f2, callers}, s2, cs2),
              hc1(Nat.add(k2, rem), n),
              Equal.trans(Wm.Wasm.Call,
                Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
                Wm.Wasm.call.go(rem, Nat.add(k2, Nat.add(k1, n)), fx, Con{f2, callers}, s2, cs2),
                Wm.Wasm.call.go(rem, Nat.add(Nat.add(k1, k2), n), fx, Con{f2, callers}, s2, cs2),
                hc2(rem, Nat.add(k1, n)),
                Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(rem, z, fx, Con{f2, callers}, s2, cs2),
                  Nat.add(k2, Nat.add(k1, n)), Nat.add(Nat.add(k1, k2), n), CSim.nat_add_reassoc_mid(k1, k2, n))))),
        hs2,
        Equal.trans(Maybe<&2, Sx.Wasm.Value>,
          Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s2), 3),
          Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s1), 3),
          Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s0), 3), hg2, hg1)}
    case CSim.ContOut.oos{+k2, +s2, +cs2, hc2}:
      CSim.ContOut.oos{Nat.add(k1, k2), s2, cs2,
        rem => n =>
          Equal.trans(Wm.Wasm.Call,
            Wm.Wasm.call.go(Nat.add(Nat.add(k1, k2), rem), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.Call.out_of_stack{s2, cs2},
            Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(z, n, fx, Con{f0, callers}, s0, cs0),
              Nat.add(Nat.add(k1, k2), rem), Nat.add(k1, Nat.add(k2, rem)), Sim.Sim.nat_add_assoc(k1, k2, rem)),
            Equal.trans(Wm.Wasm.Call,
              Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
              Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
              Wm.Wasm.Call.out_of_stack{s2, cs2},
              hc1(Nat.add(k2, rem), n), hc2(rem, Nat.add(k1, n))))}

def CSim.ret_out_prepend_call(
  +k1: Nat, +fx: Ex.Wasm.Fixed, +f0: Ex.Wasm.Frame, +f1: Ex.Wasm.Frame,
  +callers: List<&2, Ex.Wasm.Frame>, +s0: Ex.Wasm.Store, +s1: Ex.Wasm.Store, +cs0: List<&2, Nat>, +cs1: List<&2, Nat>,
  +val: Word(64n), +mem2: List<&2, Word(8n)>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  hc1: @+rem:Nat -> @+n:Nat ->
    {Wm.Wasm.call.go(Nat.add(k1, rem), n, fx, Con{f0, callers}, s0, cs0) ==
     Wm.Wasm.call.go(rem, Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1) : Wm.Wasm.Call},
  +hg1: {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s1), 3) ==
         Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s0), 3) : Maybe<&2, Sx.Wasm.Value>},
  r2: CSim.RetOut<fx, f1, callers, s1, cs1, val, mem2, min_pages, max, tables>
) -> CSim.RetOut<fx, f0, callers, s0, cs0, val, mem2, min_pages, max, tables>:
  match r2:
    case CSim.RetOut.ok{+k2, +s2, +cs2, hc2, hs2, +hg2}:
      CSim.RetOut.ok{Nat.add(k1, k2), s2, cs2,
        rem => n =>
          Equal.trans(Wm.Wasm.Call,
            Wm.Wasm.call.go(Nat.add(Nat.add(k1, k2), rem), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
            CSim.call_after_return(rem, Nat.add(Nat.add(k1, k2), n), fx, [Sx.Wasm.Value.i64{val}], callers, s2, cs2),
            Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(z, n, fx, Con{f0, callers}, s0, cs0),
              Nat.add(Nat.add(k1, k2), rem), Nat.add(k1, Nat.add(k2, rem)), Sim.Sim.nat_add_assoc(k1, k2, rem)),
            Equal.trans(Wm.Wasm.Call,
              Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
              Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
              CSim.call_after_return(rem, Nat.add(Nat.add(k1, k2), n), fx, [Sx.Wasm.Value.i64{val}], callers, s2, cs2),
              hc1(Nat.add(k2, rem), n),
              Equal.trans(Wm.Wasm.Call,
                Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
                CSim.call_after_return(rem, Nat.add(k2, Nat.add(k1, n)), fx, [Sx.Wasm.Value.i64{val}], callers, s2, cs2),
                CSim.call_after_return(rem, Nat.add(Nat.add(k1, k2), n), fx, [Sx.Wasm.Value.i64{val}], callers, s2, cs2),
                hc2(rem, Nat.add(k1, n)),
                Equal.cong(Nat, Wm.Wasm.Call, z => CSim.call_after_return(rem, z, fx, [Sx.Wasm.Value.i64{val}], callers, s2, cs2),
                  Nat.add(k2, Nat.add(k1, n)), Nat.add(Nat.add(k1, k2), n), CSim.nat_add_reassoc_mid(k1, k2, n))))),
        hs2,
        Equal.trans(Maybe<&2, Sx.Wasm.Value>,
          Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s2), 3),
          Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s1), 3),
          Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s0), 3), hg2, hg1)}
    case CSim.RetOut.oos{+k2, +s2, +cs2, hc2}:
      CSim.RetOut.oos{Nat.add(k1, k2), s2, cs2,
        rem => n =>
          Equal.trans(Wm.Wasm.Call,
            Wm.Wasm.call.go(Nat.add(Nat.add(k1, k2), rem), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.Call.out_of_stack{s2, cs2},
            Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(z, n, fx, Con{f0, callers}, s0, cs0),
              Nat.add(Nat.add(k1, k2), rem), Nat.add(k1, Nat.add(k2, rem)), Sim.Sim.nat_add_assoc(k1, k2, rem)),
            Equal.trans(Wm.Wasm.Call,
              Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
              Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
              Wm.Wasm.Call.out_of_stack{s2, cs2},
              hc1(Nat.add(k2, rem), n), hc2(rem, Nat.add(k1, n))))}

def CSim.halt_out_prepend_call(
  +k1: Nat, +fx: Ex.Wasm.Fixed, +f0: Ex.Wasm.Frame, +f1: Ex.Wasm.Frame,
  +callers: List<&2, Ex.Wasm.Frame>, +s0: Ex.Wasm.Store, +s1: Ex.Wasm.Store, +cs0: List<&2, Nat>, +cs1: List<&2, Nat>,
  +st: U32, +mem2: List<&2, Word(8n)>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  hc1: @+rem:Nat -> @+n:Nat ->
    {Wm.Wasm.call.go(Nat.add(k1, rem), n, fx, Con{f0, callers}, s0, cs0) ==
     Wm.Wasm.call.go(rem, Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1) : Wm.Wasm.Call},
  h2: CSim.HaltOut<fx, f1, callers, s1, cs1, st, mem2, min_pages, max, tables>
) -> CSim.HaltOut<fx, f0, callers, s0, cs0, st, mem2, min_pages, max, tables>:
  match h2:
    case CSim.HaltOut.ok{+k2, +s2, +cs2, hc2, hs2, +hg2}:
      CSim.HaltOut.ok{Nat.add(k1, k2), s2, cs2,
        rem => n =>
          Equal.trans(Wm.Wasm.Call,
            Wm.Wasm.call.go(Nat.add(Nat.add(k1, k2), rem), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
            CSim.call_after_return(rem, Nat.add(Nat.add(k1, k2), n), fx, [Sx.Wasm.Value.i64{Word.zero(64n)}], callers, s2, cs2),
            Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(z, n, fx, Con{f0, callers}, s0, cs0),
              Nat.add(Nat.add(k1, k2), rem), Nat.add(k1, Nat.add(k2, rem)), Sim.Sim.nat_add_assoc(k1, k2, rem)),
            Equal.trans(Wm.Wasm.Call,
              Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
              Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
              CSim.call_after_return(rem, Nat.add(Nat.add(k1, k2), n), fx, [Sx.Wasm.Value.i64{Word.zero(64n)}], callers, s2, cs2),
              hc1(Nat.add(k2, rem), n),
              Equal.trans(Wm.Wasm.Call,
                Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
                CSim.call_after_return(rem, Nat.add(k2, Nat.add(k1, n)), fx, [Sx.Wasm.Value.i64{Word.zero(64n)}], callers, s2, cs2),
                CSim.call_after_return(rem, Nat.add(Nat.add(k1, k2), n), fx, [Sx.Wasm.Value.i64{Word.zero(64n)}], callers, s2, cs2),
                hc2(rem, Nat.add(k1, n)),
                Equal.cong(Nat, Wm.Wasm.Call, z => CSim.call_after_return(rem, z, fx, [Sx.Wasm.Value.i64{Word.zero(64n)}], callers, s2, cs2),
                  Nat.add(k2, Nat.add(k1, n)), Nat.add(Nat.add(k1, k2), n), CSim.nat_add_reassoc_mid(k1, k2, n))))),
        hs2, hg2}
    case CSim.HaltOut.oos{+k2, +s2, +cs2, hc2}:
      CSim.HaltOut.oos{Nat.add(k1, k2), s2, cs2,
        rem => n =>
          Equal.trans(Wm.Wasm.Call,
            Wm.Wasm.call.go(Nat.add(Nat.add(k1, k2), rem), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.Call.out_of_stack{s2, cs2},
            Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(z, n, fx, Con{f0, callers}, s0, cs0),
              Nat.add(Nat.add(k1, k2), rem), Nat.add(k1, Nat.add(k2, rem)), Sim.Sim.nat_add_assoc(k1, k2, rem)),
            Equal.trans(Wm.Wasm.Call,
              Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
              Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
              Wm.Wasm.Call.out_of_stack{s2, cs2},
              hc1(Nat.add(k2, rem), n), hc2(rem, Nat.add(k1, n))))}

def CSim.halt_cont_out_prepend_call(
  +k1: Nat, +fx: Ex.Wasm.Fixed, +f0: Ex.Wasm.Frame, +f1: Ex.Wasm.Frame, +f2: Ex.Wasm.Frame,
  +callers: List<&2, Ex.Wasm.Frame>, +s0: Ex.Wasm.Store, +s1: Ex.Wasm.Store, +cs0: List<&2, Nat>, +cs1: List<&2, Nat>,
  +st: U32, +mem2: List<&2, Word(8n)>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  hc1: @+rem:Nat -> @+n:Nat ->
    {Wm.Wasm.call.go(Nat.add(k1, rem), n, fx, Con{f0, callers}, s0, cs0) ==
     Wm.Wasm.call.go(rem, Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1) : Wm.Wasm.Call},
  h2: CSim.HaltContOut<fx, f1, f2, callers, s1, cs1, st, mem2, min_pages, max, tables>
) -> CSim.HaltContOut<fx, f0, f2, callers, s0, cs0, st, mem2, min_pages, max, tables>:
  match h2:
    case CSim.HaltContOut.ok{+k2, +s2, +cs2, hc2, hs2, +hg2}:
      CSim.HaltContOut.ok{Nat.add(k1, k2), s2, cs2,
        rem => n =>
          Equal.trans(Wm.Wasm.Call,
            Wm.Wasm.call.go(Nat.add(Nat.add(k1, k2), rem), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(rem, Nat.add(Nat.add(k1, k2), n), fx, Con{f2, callers}, s2, cs2),
            Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(z, n, fx, Con{f0, callers}, s0, cs0),
              Nat.add(Nat.add(k1, k2), rem), Nat.add(k1, Nat.add(k2, rem)), Sim.Sim.nat_add_assoc(k1, k2, rem)),
            Equal.trans(Wm.Wasm.Call,
              Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
              Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
              Wm.Wasm.call.go(rem, Nat.add(Nat.add(k1, k2), n), fx, Con{f2, callers}, s2, cs2),
              hc1(Nat.add(k2, rem), n),
              Equal.trans(Wm.Wasm.Call,
                Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
                Wm.Wasm.call.go(rem, Nat.add(k2, Nat.add(k1, n)), fx, Con{f2, callers}, s2, cs2),
                Wm.Wasm.call.go(rem, Nat.add(Nat.add(k1, k2), n), fx, Con{f2, callers}, s2, cs2),
                hc2(rem, Nat.add(k1, n)),
                Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(rem, z, fx, Con{f2, callers}, s2, cs2),
                  Nat.add(k2, Nat.add(k1, n)), Nat.add(Nat.add(k1, k2), n), CSim.nat_add_reassoc_mid(k1, k2, n))))),
        hs2, hg2}
    case CSim.HaltContOut.oos{+k2, +s2, +cs2, hc2}:
      CSim.HaltContOut.oos{Nat.add(k1, k2), s2, cs2,
        rem => n =>
          Equal.trans(Wm.Wasm.Call,
            Wm.Wasm.call.go(Nat.add(Nat.add(k1, k2), rem), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.Call.out_of_stack{s2, cs2},
            Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(z, n, fx, Con{f0, callers}, s0, cs0),
              Nat.add(Nat.add(k1, k2), rem), Nat.add(k1, Nat.add(k2, rem)), Sim.Sim.nat_add_assoc(k1, k2, rem)),
            Equal.trans(Wm.Wasm.Call,
              Wm.Wasm.call.go(Nat.add(k1, Nat.add(k2, rem)), n, fx, Con{f0, callers}, s0, cs0),
              Wm.Wasm.call.go(Nat.add(k2, rem), Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
              Wm.Wasm.Call.out_of_stack{s2, cs2},
              hc1(Nat.add(k2, rem), n), hc2(rem, Nat.add(k1, n))))}

def CSim.stmt_match_shift_store(
  +k1: Nat, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +f1: Ex.Wasm.Frame, +s1: Ex.Wasm.Store, +cs1: List<&2, Nat>,
  res: Sm.Bir.Step,
  hc1: @+rem:Nat -> @+n:Nat ->
    {Wm.Wasm.call.go(Nat.add(k1, rem), n, fx, Con{f0, callers}, s0, cs0) ==
     Wm.Wasm.call.go(rem, Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1) : Wm.Wasm.Call},
  +hg1: {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s1), 3) ==
         Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s0), 3) : Maybe<&2, Sx.Wasm.Value>},
  m: CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, f1, s1, cs1, res)
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, f0, s0, cs0, res):
  match res:
    case Sm.Bir.Step.cont{regs2, mem2}:
      CSim.cont_out_prepend_call(k1, fx, f0, f1, Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs2)},
        callers, s0, s1, cs0, cs1, mem2, min_pages, max, tables, hc1, hg1, m)
    case Sm.Bir.Step.ret{val, mem2}:
      CSim.ret_out_prepend_call(k1, fx, f0, f1, callers, s0, s1, cs0, cs1, val, mem2, min_pages, max, tables, hc1, hg1, m)
    case Sm.Bir.Step.halt{st, mem2}:
      CSim.halt_out_prepend_call(k1, fx, f0, f1, callers, s0, s1, cs0, cs1, st, mem2, min_pages, max, tables, hc1, m)
    case Sm.Bir.Step.trap{}:
      Unit{}
    case Sm.Bir.Step.not_done{}:
      Unit{}

def CSim.stmt_match_prepend(
  +k1: Nat, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +f0: Ex.Wasm.Frame, +f1: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  res: Sm.Bir.Step,
  +hrun: {Sim.Sim.run(k1, fx, f0, s0) == Ex.Wasm.Step.next{f1, s0} : Ex.Wasm.Step},
  m: CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, f1, s0, cs0, res)
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, f0, s0, cs0, res):
  CSim.stmt_match_shift_store(k1, fx, rest, labels, stack, callers, min_pages, max, tables,
    f0, s0, cs0, f1, s0, cs0, res,
    rem => n => Sim.Sim.run_to_call_next(k1, rem, n, fx, f0, callers, s0, cs0, f1, s0, hrun), {==}, m)

def CSim.stmt_match_oos(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  res: Sm.Bir.Step,
  +k1: Nat, +s1: Ex.Wasm.Store, +cs1: List<&2, Nat>,
  hc1: @+rem:Nat -> @+n:Nat ->
    {Wm.Wasm.call.go(Nat.add(k1, rem), n, fx, Con{f0, callers}, s0, cs0) ==
     Wm.Wasm.Call.out_of_stack{s1, cs1} : Wm.Wasm.Call}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, f0, s0, cs0, res):
  match res:
    case Sm.Bir.Step.cont{_, _}: CSim.ContOut.oos{k1, s1, cs1, hc1}
    case Sm.Bir.Step.ret{_, _}: CSim.RetOut.oos{k1, s1, cs1, hc1}
    case Sm.Bir.Step.halt{_, _}: CSim.HaltOut.oos{k1, s1, cs1, hc1}
    case Sm.Bir.Step.trap{}: Unit{}
    case Sm.Bir.Step.not_done{}: Unit{}

def CSim.cont_out_append_step(
  +fx: Ex.Wasm.Fixed, +f0: Ex.Wasm.Frame, +f1: Ex.Wasm.Frame, +f2: Ex.Wasm.Frame,
  +callers: List<&2, Ex.Wasm.Frame>, +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +mem2: List<&2, Word(8n)>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  c1: CSim.ContOut<fx, f0, f1, callers, s0, cs0, mem2, min_pages, max, tables>,
  hstep: @+s:Ex.Wasm.Store -> {Ex.Wasm.step(fx, f1, s) == Ex.Wasm.Step.next{f2, s} : Ex.Wasm.Step}
) -> CSim.ContOut<fx, f0, f2, callers, s0, cs0, mem2, min_pages, max, tables>:
  match c1:
    case CSim.ContOut.ok{+k1, +s1, +cs1, hc1, hs1, +hg1}:
      CSim.ContOut.ok{Nat.add(k1, 1n), s1, cs1,
        rem => n =>
          Equal.trans(Wm.Wasm.Call,
            Wm.Wasm.call.go(Nat.add(Nat.add(k1, 1n), rem), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(Nat.add(k1, 1n+rem), n, fx, Con{f0, callers}, s0, cs0),
            Wm.Wasm.call.go(rem, Nat.add(Nat.add(k1, 1n), n), fx, Con{f2, callers}, s1, cs1),
            Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(z, n, fx, Con{f0, callers}, s0, cs0),
              Nat.add(Nat.add(k1, 1n), rem), Nat.add(k1, 1n+rem), Sim.Sim.nat_add_assoc(k1, 1n, rem)),
            Equal.trans(Wm.Wasm.Call,
              Wm.Wasm.call.go(Nat.add(k1, 1n+rem), n, fx, Con{f0, callers}, s0, cs0),
              Wm.Wasm.call.go(1n+rem, Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
              Wm.Wasm.call.go(rem, Nat.add(Nat.add(k1, 1n), n), fx, Con{f2, callers}, s1, cs1),
              hc1(1n+rem, n),
              Equal.trans(Wm.Wasm.Call,
                Wm.Wasm.call.go(1n+rem, Nat.add(k1, n), fx, Con{f1, callers}, s1, cs1),
                Wm.Wasm.call.go(rem, 1n+Nat.add(k1, n), fx, Con{f2, callers}, s1, cs1),
                Wm.Wasm.call.go(rem, Nat.add(Nat.add(k1, 1n), n), fx, Con{f2, callers}, s1, cs1),
                CSim.step_to_call_next(rem, Nat.add(k1, n), fx, f1, callers, s1, cs1, f2, s1, hstep(s1)),
                Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(rem, z, fx, Con{f2, callers}, s1, cs1),
                  1n+Nat.add(k1, n), Nat.add(Nat.add(k1, 1n), n), CSim.nat_add_reassoc_mid(k1, 1n, n))))),
        hs1, hg1}
    case CSim.ContOut.oos{+k1, +s1, +cs1, hc1}:
      CSim.ContOut.oos{k1, s1, cs1, hc1}

def CSim.stmt_match_if_end(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>, res: Sm.Bir.Step,
  m: CSim.StmtMatch(fx, Nil{},
       Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels},
       stack, callers, min_pages, max, tables, f0, s0, cs0, res)
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, f0, s0, cs0, res):
  match res:
    case Sm.Bir.Step.cont{+regs2, mem2}:
      CSim.cont_out_append_step(fx, f0,
        Ex.Wasm.Frame{Nil{}, Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels},
          1n, stack, Sim.Sim.locals_of(regs2)},
        Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs2)},
        callers, s0, cs0, mem2, min_pages, max, tables, m, s => {==})
    case Sm.Bir.Step.ret{_, _}: m
    case Sm.Bir.Step.halt{_, _}: m
    case Sm.Bir.Step.trap{}: Unit{}
    case Sm.Bir.Step.not_done{}: Unit{}

# Single-step call invocation lemmas (`Instr.call` & `Instr.call_ref`)
def CSim.step_call_invoke(
  +fx: Ex.Wasm.Fixed, +fn_idx: U32, +ty_idx: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>,
  +ps: List<&2, Sx.Wasm.Valtype>, +qs: List<&2, Sx.Wasm.Valtype>, +args: List<&2, Word(64n)>,
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +hfn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), fn_idx) == Some{Sx.Wasm.Func{ty_idx, ls, body}} : Maybe<&2, Sx.Wasm.Func>},
  +hty: {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), ty_idx) == Some{Sx.Wasm.Functype{ps, qs}} : Maybe<&2, Sx.Wasm.Functype>},
  +har: {List.length(&2, Sx.Wasm.Valtype, ps) == List.length(&2, Word(64n), args) : Nat},
  +hres: {List.length(&2, Sx.Wasm.Valtype, qs) == 1n : Nat}
) -> {Ex.Wasm.step(fx,
        Ex.Wasm.Frame{Con{Sx.Wasm.Instr.call{fn_idx}, rest}, labels, results,
          List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args)), stack), locals}, s) ==
      Ex.Wasm.Step.call{
        Ex.Wasm.Frame{body, Nil{}, 1n, Nil{},
          List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(ls))},
        Ex.Wasm.Frame{rest, labels, results, stack, locals}, s} : Ex.Wasm.Step}:
  +rargs = List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args))
  +st_in = List.append(&2, Sx.Wasm.Value, rargs, stack)
  +elen : {List.length(&2, Sx.Wasm.Valtype, ps) == List.length(&2, Sx.Wasm.Value, rargs) : Nat} =
    Equal.trans(Nat, List.length(&2, Sx.Wasm.Valtype, ps), List.length(&2, Word(64n), args),
      List.length(&2, Sx.Wasm.Value, rargs), har,
      Equal.trans(Nat, List.length(&2, Word(64n), args), List.length(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args)),
        List.length(&2, Sx.Wasm.Value, rargs),
        Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args)), List.length(&2, Word(64n), args), CSim.len_locals_of(args)),
        Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, rargs), List.length(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args)),
          CSim.len_rev(Sx.Wasm.Value, Sim.Sim.locals_of(args)))))
  +etake = Equal.trans(List<&2, Sx.Wasm.Value>,
    List.take(&2, Sx.Wasm.Value, st_in, List.length(&2, Sx.Wasm.Valtype, ps)),
    List.take(&2, Sx.Wasm.Value, st_in, List.length(&2, Sx.Wasm.Value, rargs)), rargs,
    Equal.cong(Nat, List<&2, Sx.Wasm.Value>, k => List.take(&2, Sx.Wasm.Value, st_in, k),
      List.length(&2, Sx.Wasm.Valtype, ps), List.length(&2, Sx.Wasm.Value, rargs), elen),
    CSim.take_append_exact(Sx.Wasm.Value, rargs, stack))
  +erev = Equal.trans(List<&2, Sx.Wasm.Value>,
    List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, st_in, List.length(&2, Sx.Wasm.Valtype, ps))),
    List.reverse(&2, Sx.Wasm.Value, rargs), Sim.Sim.locals_of(args),
    Equal.cong(List<&2, Sx.Wasm.Value>, List<&2, Sx.Wasm.Value>, xs => List.reverse(&2, Sx.Wasm.Value, xs),
      List.take(&2, Sx.Wasm.Value, st_in, List.length(&2, Sx.Wasm.Valtype, ps)), rargs, etake),
    CSim.rev_rev(Sx.Wasm.Value, Sim.Sim.locals_of(args)))
  +edrop = Equal.trans(List<&2, Sx.Wasm.Value>,
    List.drop(&2, Sx.Wasm.Value, st_in, List.length(&2, Sx.Wasm.Valtype, ps)),
    List.drop(&2, Sx.Wasm.Value, st_in, List.length(&2, Sx.Wasm.Value, rargs)), stack,
    Equal.cong(Nat, List<&2, Sx.Wasm.Value>, k => List.drop(&2, Sx.Wasm.Value, st_in, k),
      List.length(&2, Sx.Wasm.Valtype, ps), List.length(&2, Sx.Wasm.Value, rargs), elen),
    CSim.drop_append_exact(Sx.Wasm.Value, rargs, stack))
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), fn_idx),
    Some{Sx.Wasm.Func{ty_idx, ls, body}}, hfn) :
    {Ex.Wasm.step.invoke(fx, _, False{}, rest, labels, results, st_in, locals, s) ==
     Ex.Wasm.Step.call{
       Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(ls))},
       Ex.Wasm.Frame{rest, labels, results, stack, locals}, s} : Ex.Wasm.Step}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), ty_idx),
    Some{Sx.Wasm.Functype{ps, qs}}, hty) :
    {Ex.Wasm.step.invoke.of(_, ls, body, False{}, rest, labels, results, st_in, locals, s) ==
     Ex.Wasm.Step.call{
       Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(ls))},
       Ex.Wasm.Frame{rest, labels, results, stack, locals}, s} : Ex.Wasm.Step}
  %Equal.sym(Nat, List.length(&2, Sx.Wasm.Valtype, qs), 1n, hres) :
    {Ex.Wasm.Step.call{
       Ex.Wasm.Frame{body, Nil{}, _, Nil{},
         List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, st_in, List.length(&2, Sx.Wasm.Valtype, ps))), Ex.Wasm.defaults(ls))},
       Ex.Wasm.Frame{rest, labels, results, List.drop(&2, Sx.Wasm.Value, st_in, List.length(&2, Sx.Wasm.Valtype, ps)), locals}, s} ==
     Ex.Wasm.Step.call{
       Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(ls))},
       Ex.Wasm.Frame{rest, labels, results, stack, locals}, s} : Ex.Wasm.Step}
  %Equal.sym(List<&2, Sx.Wasm.Value>,
     List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, st_in, List.length(&2, Sx.Wasm.Valtype, ps))),
     Sim.Sim.locals_of(args), erev) :
    {Ex.Wasm.Step.call{
       Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, _, Ex.Wasm.defaults(ls))},
       Ex.Wasm.Frame{rest, labels, results, List.drop(&2, Sx.Wasm.Value, st_in, List.length(&2, Sx.Wasm.Valtype, ps)), locals}, s} ==
     Ex.Wasm.Step.call{
       Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(ls))},
       Ex.Wasm.Frame{rest, labels, results, stack, locals}, s} : Ex.Wasm.Step}
  %Equal.sym(List<&2, Sx.Wasm.Value>, List.drop(&2, Sx.Wasm.Value, st_in, List.length(&2, Sx.Wasm.Valtype, ps)), stack, edrop) :
    {Ex.Wasm.Step.call{
       Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(ls))},
       Ex.Wasm.Frame{rest, labels, results, _, locals}, s} ==
     Ex.Wasm.Step.call{
       Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(ls))},
       Ex.Wasm.Frame{rest, labels, results, stack, locals}, s} : Ex.Wasm.Step}
  {==}

def CSim.step_call_ref_invoke(
  +fx: Ex.Wasm.Fixed, +call_ty: U32, +fn_idx: U32, +ty_idx: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>,
  +ps: List<&2, Sx.Wasm.Valtype>, +qs: List<&2, Sx.Wasm.Valtype>, +args: List<&2, Word(64n)>,
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +hfn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), fn_idx) == Some{Sx.Wasm.Func{ty_idx, ls, body}} : Maybe<&2, Sx.Wasm.Func>},
  +hty: {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), ty_idx) == Some{Sx.Wasm.Functype{ps, qs}} : Maybe<&2, Sx.Wasm.Functype>},
  +har: {List.length(&2, Sx.Wasm.Valtype, ps) == List.length(&2, Word(64n), args) : Nat},
  +hres: {List.length(&2, Sx.Wasm.Valtype, qs) == 1n : Nat}
) -> {Ex.Wasm.step(fx,
        Ex.Wasm.Frame{Con{Sx.Wasm.Instr.call_ref{call_ty}, rest}, labels, results,
          Con{Sx.Wasm.Value.func{fn_idx},
            List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args)), stack)}, locals}, s) ==
      Ex.Wasm.Step.call{
        Ex.Wasm.Frame{body, Nil{}, 1n, Nil{},
          List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(ls))},
        Ex.Wasm.Frame{rest, labels, results, stack, locals}, s} : Ex.Wasm.Step}:
  CSim.step_call_invoke(fx, fn_idx, ty_idx, ls, body, ps, qs, args, rest, labels, results, stack, locals, s, hfn, hty, har, hres)

# Dispatch helper for `call` / `call_ref` when callee returns `ret{val, mem2}`:
# handles `Wasm.grants.call` (OOS), callee OOS, and `local.set dst` on return.
def CSim.dispatch_call_ret.go(
  grant: Bool,
  +fx: Ex.Wasm.Fixed, +f_call: Ex.Wasm.Frame, +callee: Ex.Wasm.Frame,
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +dst: Nat, +callers: List<&2, Ex.Wasm.Frame>,
  +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>, +val: Word(64n), +mem2: List<&2, Word(8n)>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hgrant: {Wm.Wasm.grants.call(cs0, 2n+List.length(&2, Ex.Wasm.Frame, callers)) == grant : Bool},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +heq: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  +hstep_call: {Ex.Wasm.step(fx, f_call, s0) ==
    Ex.Wasm.Step.call{callee,
      Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)}, s0} : Ex.Wasm.Step},
  hcallee: CSim.RetOut<fx, callee,
    Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)}, callers},
    s0, List.drop(&2, Nat, cs0, 1n), val, mem2, min_pages, max, tables>
) -> CSim.ContOut<fx, f_call,
       Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, val))},
       callers, s0, cs0, mem2, min_pages, max, tables>:
  match grant:
    case False{}:
      +caller = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +cs_in = List.drop(&2, Nat, cs0, 1n)
      CSim.ContOut.oos{1n, s0, cs_in,
        rem => n =>
          (%Equal.sym(Ex.Wasm.Step, Ex.Wasm.step(fx, f_call, s0), Ex.Wasm.Step.call{callee, caller, s0}, hstep_call) :
             {Wm.Wasm.call.stepped(_, callers, cs0, 1n+n, fs => st => c => Wm.Wasm.call.go(rem, 1n+n, fx, fs, st, c)) ==
              Wm.Wasm.Call.out_of_stack{s0, cs_in} : Wm.Wasm.Call};
           %Equal.sym(Bool, Wm.Wasm.grants.call(cs0, 2n+List.length(&2, Ex.Wasm.Frame, callers)), False{}, hgrant) :
             {Wm.Wasm.call.pushed(_, Con{callee, Con{caller, callers}}, s0, cs_in, fs => st => c => Wm.Wasm.call.go(rem, 1n+n, fx, fs, st, c)) ==
              Wm.Wasm.Call.out_of_stack{s0, cs_in} : Wm.Wasm.Call};
           {==})}
    case True{}:
      match hcallee:
        case CSim.RetOut.oos{+kc, +s2, +cs2, hcc}:
          +caller = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
          +cs_in = List.drop(&2, Nat, cs0, 1n)
          CSim.ContOut.oos{1n+kc, s2, cs2,
            rem => n =>
              (%Equal.sym(Ex.Wasm.Step, Ex.Wasm.step(fx, f_call, s0), Ex.Wasm.Step.call{callee, caller, s0}, hstep_call) :
                 {Wm.Wasm.call.stepped(_, callers, cs0, 1n+n, fs => st => c => Wm.Wasm.call.go(Nat.add(kc, rem), 1n+n, fx, fs, st, c)) ==
                  Wm.Wasm.Call.out_of_stack{s2, cs2} : Wm.Wasm.Call};
               %Equal.sym(Bool, Wm.Wasm.grants.call(cs0, 2n+List.length(&2, Ex.Wasm.Frame, callers)), True{}, hgrant) :
                 {Wm.Wasm.call.pushed(_, Con{callee, Con{caller, callers}}, s0, cs_in, fs => st => c => Wm.Wasm.call.go(Nat.add(kc, rem), 1n+n, fx, fs, st, c)) ==
                  Wm.Wasm.Call.out_of_stack{s2, cs2} : Wm.Wasm.Call};
               hcc(rem, 1n+n))}
        case CSim.RetOut.ok{+kc, +s2, +cs2, hcc, hs2, +hg2}:
          +caller = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
          +cs_in = List.drop(&2, Nat, cs0, 1n)
          +f_set = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, Con{Sx.Wasm.Value.i64{val}, stack}, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
          +f_end = {Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, val))} : Ex.Wasm.Frame}
          +hset : {Ex.Wasm.step(fx, f_set, s2) == Ex.Wasm.Step.next{f_end, s2} : Ex.Wasm.Step} =
            (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.put(Sx.Wasm.Value, Sim.Sim.locals_of(regs), U32.from_nat(dst), Sx.Wasm.Value.i64{val}),
               Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, val)), Sim.Sim.reg_set_ok(regs, dst, val, hlt, heq)) :
               {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, _}, s2} == Ex.Wasm.Step.next{f_end, s2} : Ex.Wasm.Step}; {==})
          +ktot = Nat.add(1n+kc, 1n)
          CSim.ContOut.ok{ktot, s2, cs2,
            rem => n =>
              +efuel = Sim.Sim.nat_add_assoc(1n+kc, 1n, rem)
              +en = Equal.trans(Nat, 1n+Nat.add(kc, 1n+n), 2n+Nat.add(kc, n), Nat.add(ktot, n),
                Equal.cong(Nat, Nat, x => 1n+x, Nat.add(kc, 1n+n), 1n+Nat.add(kc, n), Sim.Sim.nat_add_succ_r(kc, n)),
                Equal.sym(Nat, Nat.add(ktot, n), 2n+Nat.add(kc, n),
                  Equal.trans(Nat, Nat.add(Nat.add(1n+kc, 1n), n), Nat.add(1n+kc, 1n+n), 2n+Nat.add(kc, n),
                    Sim.Sim.nat_add_assoc(1n+kc, 1n, n),
                    Equal.cong(Nat, Nat, x => 1n+x, Nat.add(kc, 1n+n), 1n+Nat.add(kc, n), Sim.Sim.nat_add_succ_r(kc, n)))))
              Equal.trans(Wm.Wasm.Call,
                Wm.Wasm.call.go(Nat.add(ktot, rem), n, fx, Con{f_call, callers}, s0, cs0),
                Wm.Wasm.call.go(1n+Nat.add(kc, 1n+rem), n, fx, Con{f_call, callers}, s0, cs0),
                Wm.Wasm.call.go(rem, Nat.add(ktot, n), fx, Con{f_end, callers}, s2, cs2),
                Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(z, n, fx, Con{f_call, callers}, s0, cs0),
                  Nat.add(ktot, rem), 1n+Nat.add(kc, 1n+rem), efuel),
                (%Equal.sym(Ex.Wasm.Step, Ex.Wasm.step(fx, f_call, s0), Ex.Wasm.Step.call{callee, caller, s0}, hstep_call) :
                   {Wm.Wasm.call.stepped(_, callers, cs0, 1n+n, fs => st => c => Wm.Wasm.call.go(Nat.add(kc, 1n+rem), 1n+n, fx, fs, st, c)) ==
                    Wm.Wasm.call.go(rem, Nat.add(ktot, n), fx, Con{f_end, callers}, s2, cs2) : Wm.Wasm.Call};
                 %Equal.sym(Bool, Wm.Wasm.grants.call(cs0, 2n+List.length(&2, Ex.Wasm.Frame, callers)), True{}, hgrant) :
                   {Wm.Wasm.call.pushed(_, Con{callee, Con{caller, callers}}, s0, cs_in, fs => st => c => Wm.Wasm.call.go(Nat.add(kc, 1n+rem), 1n+n, fx, fs, st, c)) ==
                    Wm.Wasm.call.go(rem, Nat.add(ktot, n), fx, Con{f_end, callers}, s2, cs2) : Wm.Wasm.Call};
                 Equal.trans(Wm.Wasm.Call,
                   Wm.Wasm.call.go(Nat.add(kc, 1n+rem), 1n+n, fx, Con{callee, Con{caller, callers}}, s0, cs_in),
                   Wm.Wasm.call.go(1n+rem, Nat.add(kc, 1n+n), fx, Con{f_set, callers}, s2, cs2),
                   Wm.Wasm.call.go(rem, Nat.add(ktot, n), fx, Con{f_end, callers}, s2, cs2),
                   hcc(1n+rem, 1n+n),
                   Equal.trans(Wm.Wasm.Call,
                     Wm.Wasm.call.go(1n+rem, Nat.add(kc, 1n+n), fx, Con{f_set, callers}, s2, cs2),
                     Wm.Wasm.call.go(rem, 1n+Nat.add(kc, 1n+n), fx, Con{f_end, callers}, s2, cs2),
                     Wm.Wasm.call.go(rem, Nat.add(ktot, n), fx, Con{f_end, callers}, s2, cs2),
                     CSim.step_to_call_next(rem, Nat.add(kc, 1n+n), fx, f_set, callers, s2, cs2, f_end, s2, hset),
                     Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(rem, z, fx, Con{f_end, callers}, s2, cs2),
                       1n+Nat.add(kc, 1n+n), Nat.add(ktot, n), en))))),
            hs2, hg2}

# Dispatch helper for `call` / `call_ref` when callee halts with `halt{st, mem2}`:
# caller receives `i64(0)`, sets `dst := 0`, with `global 3 == st` (or hits `out_of_stack`).
def CSim.dispatch_call_halt.go(
  grant: Bool,
  +fx: Ex.Wasm.Fixed, +f_call: Ex.Wasm.Frame, +callee: Ex.Wasm.Frame,
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +dst: Nat, +callers: List<&2, Ex.Wasm.Frame>,
  +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>, +st: U32, +mem2: List<&2, Word(8n)>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hgrant: {Wm.Wasm.grants.call(cs0, 2n+List.length(&2, Ex.Wasm.Frame, callers)) == grant : Bool},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +heq: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  +hstep_call: {Ex.Wasm.step(fx, f_call, s0) ==
    Ex.Wasm.Step.call{callee,
      Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)}, s0} : Ex.Wasm.Step},
  hcallee: CSim.HaltOut<fx, callee,
    Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)}, callers},
    s0, List.drop(&2, Nat, cs0, 1n), st, mem2, min_pages, max, tables>
) -> CSim.HaltContOut<fx, f_call,
       Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, Word.zero(64n)))},
       callers, s0, cs0, st, mem2, min_pages, max, tables>:
  match grant:
    case False{}:
      +caller = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +cs_in = List.drop(&2, Nat, cs0, 1n)
      CSim.HaltContOut.oos{1n, s0, cs_in,
        rem => n =>
          (%Equal.sym(Ex.Wasm.Step, Ex.Wasm.step(fx, f_call, s0), Ex.Wasm.Step.call{callee, caller, s0}, hstep_call) :
             {Wm.Wasm.call.stepped(_, callers, cs0, 1n+n, fs => st2 => c => Wm.Wasm.call.go(rem, 1n+n, fx, fs, st2, c)) ==
              Wm.Wasm.Call.out_of_stack{s0, cs_in} : Wm.Wasm.Call};
           %Equal.sym(Bool, Wm.Wasm.grants.call(cs0, 2n+List.length(&2, Ex.Wasm.Frame, callers)), False{}, hgrant) :
             {Wm.Wasm.call.pushed(_, Con{callee, Con{caller, callers}}, s0, cs_in, fs => st2 => c => Wm.Wasm.call.go(rem, 1n+n, fx, fs, st2, c)) ==
              Wm.Wasm.Call.out_of_stack{s0, cs_in} : Wm.Wasm.Call};
           {==})}
    case True{}:
      match hcallee:
        case CSim.HaltOut.oos{+kc, +s2, +cs2, hcc}:
          +caller = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
          +cs_in = List.drop(&2, Nat, cs0, 1n)
          CSim.HaltContOut.oos{1n+kc, s2, cs2,
            rem => n =>
              (%Equal.sym(Ex.Wasm.Step, Ex.Wasm.step(fx, f_call, s0), Ex.Wasm.Step.call{callee, caller, s0}, hstep_call) :
                 {Wm.Wasm.call.stepped(_, callers, cs0, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(kc, rem), 1n+n, fx, fs, st2, c)) ==
                  Wm.Wasm.Call.out_of_stack{s2, cs2} : Wm.Wasm.Call};
               %Equal.sym(Bool, Wm.Wasm.grants.call(cs0, 2n+List.length(&2, Ex.Wasm.Frame, callers)), True{}, hgrant) :
                 {Wm.Wasm.call.pushed(_, Con{callee, Con{caller, callers}}, s0, cs_in, fs => st2 => c => Wm.Wasm.call.go(Nat.add(kc, rem), 1n+n, fx, fs, st2, c)) ==
                  Wm.Wasm.Call.out_of_stack{s2, cs2} : Wm.Wasm.Call};
               hcc(rem, 1n+n))}
        case CSim.HaltOut.ok{+kc, +s2, +cs2, hcc, hs2, +hg2}:
          +caller = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
          +cs_in = List.drop(&2, Nat, cs0, 1n)
          +f_set = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, Con{Sx.Wasm.Value.i64{Word.zero(64n)}, stack}, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
          +f_end = {Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, Word.zero(64n)))} : Ex.Wasm.Frame}
          +hset : {Ex.Wasm.step(fx, f_set, s2) == Ex.Wasm.Step.next{f_end, s2} : Ex.Wasm.Step} =
            (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.put(Sx.Wasm.Value, Sim.Sim.locals_of(regs), U32.from_nat(dst), Sx.Wasm.Value.i64{Word.zero(64n)}),
               Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, Word.zero(64n))), Sim.Sim.reg_set_ok(regs, dst, Word.zero(64n), hlt, heq)) :
               {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, _}, s2} == Ex.Wasm.Step.next{f_end, s2} : Ex.Wasm.Step}; {==})
          +ktot = Nat.add(1n+kc, 1n)
          CSim.HaltContOut.ok{ktot, s2, cs2,
            rem => n =>
              +efuel = Sim.Sim.nat_add_assoc(1n+kc, 1n, rem)
              +en = Equal.trans(Nat, 1n+Nat.add(kc, 1n+n), 2n+Nat.add(kc, n), Nat.add(ktot, n),
                Equal.cong(Nat, Nat, x => 1n+x, Nat.add(kc, 1n+n), 1n+Nat.add(kc, n), Sim.Sim.nat_add_succ_r(kc, n)),
                Equal.sym(Nat, Nat.add(ktot, n), 2n+Nat.add(kc, n),
                  Equal.trans(Nat, Nat.add(Nat.add(1n+kc, 1n), n), Nat.add(1n+kc, 1n+n), 2n+Nat.add(kc, n),
                    Sim.Sim.nat_add_assoc(1n+kc, 1n, n),
                    Equal.cong(Nat, Nat, x => 1n+x, Nat.add(kc, 1n+n), 1n+Nat.add(kc, n), Sim.Sim.nat_add_succ_r(kc, n)))))
              Equal.trans(Wm.Wasm.Call,
                Wm.Wasm.call.go(Nat.add(ktot, rem), n, fx, Con{f_call, callers}, s0, cs0),
                Wm.Wasm.call.go(1n+Nat.add(kc, 1n+rem), n, fx, Con{f_call, callers}, s0, cs0),
                Wm.Wasm.call.go(rem, Nat.add(ktot, n), fx, Con{f_end, callers}, s2, cs2),
                Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(z, n, fx, Con{f_call, callers}, s0, cs0),
                  Nat.add(ktot, rem), 1n+Nat.add(kc, 1n+rem), efuel),
                (%Equal.sym(Ex.Wasm.Step, Ex.Wasm.step(fx, f_call, s0), Ex.Wasm.Step.call{callee, caller, s0}, hstep_call) :
                   {Wm.Wasm.call.stepped(_, callers, cs0, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(kc, 1n+rem), 1n+n, fx, fs, st2, c)) ==
                    Wm.Wasm.call.go(rem, Nat.add(ktot, n), fx, Con{f_end, callers}, s2, cs2) : Wm.Wasm.Call};
                 %Equal.sym(Bool, Wm.Wasm.grants.call(cs0, 2n+List.length(&2, Ex.Wasm.Frame, callers)), True{}, hgrant) :
                   {Wm.Wasm.call.pushed(_, Con{callee, Con{caller, callers}}, s0, cs_in, fs => st2 => c => Wm.Wasm.call.go(Nat.add(kc, 1n+rem), 1n+n, fx, fs, st2, c)) ==
                    Wm.Wasm.call.go(rem, Nat.add(ktot, n), fx, Con{f_end, callers}, s2, cs2) : Wm.Wasm.Call};
                 Equal.trans(Wm.Wasm.Call,
                   Wm.Wasm.call.go(Nat.add(kc, 1n+rem), 1n+n, fx, Con{callee, Con{caller, callers}}, s0, cs_in),
                   Wm.Wasm.call.go(1n+rem, Nat.add(kc, 1n+n), fx, Con{f_set, callers}, s2, cs2),
                   Wm.Wasm.call.go(rem, Nat.add(ktot, n), fx, Con{f_end, callers}, s2, cs2),
                   hcc(1n+rem, 1n+n),
                   Equal.trans(Wm.Wasm.Call,
                     Wm.Wasm.call.go(1n+rem, Nat.add(kc, 1n+n), fx, Con{f_set, callers}, s2, cs2),
                     Wm.Wasm.call.go(rem, 1n+Nat.add(kc, 1n+n), fx, Con{f_end, callers}, s2, cs2),
                     Wm.Wasm.call.go(rem, Nat.add(ktot, n), fx, Con{f_end, callers}, s2, cs2),
                     CSim.step_to_call_next(rem, Nat.add(kc, 1n+n), fx, f_set, callers, s2, cs2, f_end, s2, hset),
                     Equal.cong(Nat, Wm.Wasm.Call, z => Wm.Wasm.call.go(rem, z, fx, Con{f_end, callers}, s2, cs2),
                       1n+Nat.add(kc, 1n+n), Nat.add(ktot, n), en))))),
            hs2, hg2}

# Dispatch `FuncCallOk` on a `ret`-guaranteed callee result into `StmtMatch` for `call_done`.
def CSim.dispatch_func_ret(
  +fx: Ex.Wasm.Fixed, +tables: List<&2, Ex.Wasm.Tab>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +fn_idx: U32, +args: List<&2, Word(64n)>, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>, +regs: List<&2, Word(64n)>, +dst: Nat, +callers: List<&2, Ex.Wasm.Frame>,
  +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>, +f_call: Ex.Wasm.Frame,
  res: Sm.Bir.Step,
  +hisret: {CSim.is_ret(res) == True{} : Bool},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +heq: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  hfok: CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, res>,
  hmk_step: @+ty_idx:U32 -> @+ls:List<&2, Sx.Wasm.Valtype> -> @+body:List<&2, Sx.Wasm.Instr> ->
    @+ps:List<&2, Sx.Wasm.Valtype> -> @+qs:List<&2, Sx.Wasm.Valtype> ->
    {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), fn_idx) == Some{Sx.Wasm.Func{ty_idx, ls, body}} : Maybe<&2, Sx.Wasm.Func>} ->
    {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), ty_idx) == Some{Sx.Wasm.Functype{ps, qs}} : Maybe<&2, Sx.Wasm.Functype>} ->
    {List.length(&2, Sx.Wasm.Valtype, ps) == List.length(&2, Word(64n), args) : Nat} ->
    {List.length(&2, Sx.Wasm.Valtype, qs) == 1n : Nat} ->
    {Ex.Wasm.step(fx, f_call, s0) == Ex.Wasm.Step.call{
       Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(ls))},
       Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)}, s0} : Ex.Wasm.Step}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, f_call, s0, cs0,
       Sm.Sem.exec.call_done(dst, regs, res)):
  match res:
    case Sm.Bir.Step.ret{+val, +mem2}:
      match hfok:
        case CSim.FuncCallOk.mk{+ty_idx, +ls, +body, +ps, +qs, +hfn, +hty, +har, +hres, hexec}:
          +callee = {Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(ls))} : Ex.Wasm.Frame}
          +caller = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest}, labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
          CSim.dispatch_call_ret.go(Wm.Wasm.grants.call(cs0, 2n+List.length(&2, Ex.Wasm.Frame, callers)),
            fx, f_call, callee, rest, labels, stack, regs, dst, callers, s0, cs0, val, mem2, min_pages, max, tables,
            {==}, hlt, heq, hmk_step(ty_idx, ls, body, ps, qs, hfn, hty, har, hres),
            hexec(Con{caller, callers}, List.drop(&2, Nat, cs0, 1n)))
    case Sm.Bir.Step.halt{st, mem2}:
      Sim.Sim.ft(CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, f_call, s0, cs0, Sm.Bir.Step.halt{st, mem2}), hisret)
    case Sm.Bir.Step.cont{_, _}: Unit{}
    case Sm.Bir.Step.trap{}: Unit{}
    case Sm.Bir.Step.not_done{}: Unit{}

# Statement well-formedness & `while`-loop framing over `CSim.ast_stmt`
def CSim.stmt_ok(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  fuel: Nat, s: Ir.Bir.Stmt, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +min_pages: Word(64n)
) -> Bool:
  match fuel:
    case 0n: True{}
    case 1n+f:
      match s:
        case Ir.Bir.Stmt.nop{}: True{}
        case Ir.Bir.Stmt.seq{+a, b}:
          +f1 = f
          CSim.stmt_ok(~on_call, ~on_call_ref, f1, a, regs, mem, min_pages) &&
          Sim.Sim.stmt_ok.seq(CSim.exec(~on_call, ~on_call_ref, f1, a, regs, mem),
            regs1 => mem1 => CSim.stmt_ok(~on_call, ~on_call_ref, f1, b, regs1, mem1, min_pages))
        case Ir.Bir.Stmt.set{+r, val}:
          Sim.Sim.expr_ok(val, regs, mem, min_pages) &&
          (Nat.is_lt(r, List.length(&2, Word(64n), regs)) &&
           Nat.is_eq(U32.to_nat(U32.from_nat(r)), r))
        case Ir.Bir.Stmt.store64{+addr, +off, val}:
          +va = Sm.Sem.eval_expr(addr, regs, mem)
          +a64 = Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))
          +o64 = Em.Emit.u32_to_w64(off)
          Sim.Sim.expr_ok(addr, regs, mem, min_pages) &&
          (Sim.Sim.expr_ok(val, regs, mem, min_pages) &&
           Mm.Wasm.Mem.fits(min_pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 8n)))
        case Ir.Bir.Stmt.store32{+addr, +off, val}:
          +va = Sm.Sem.eval_expr(addr, regs, mem)
          +a64 = Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))
          +o64 = Em.Emit.u32_to_w64(off)
          Sim.Sim.expr_ok(addr, regs, mem, min_pages) &&
          (Sim.Sim.expr_ok(val, regs, mem, min_pages) &&
           Mm.Wasm.Mem.fits(min_pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 4n)))
        case Ir.Bir.Stmt.mem_copy{+dst, +src, +len}:
          +vd = Sm.Sem.eval_expr(dst, regs, mem)
          +vs = Sm.Sem.eval_expr(src, regs, mem)
          +vn = Sm.Sem.eval_expr(len, regs, mem)
          +d32 = Sd.Word.low(32n, 32n, vd)
          +s32 = Sd.Word.low(32n, 32n, vs)
          +n32 = Sd.Word.low(32n, 32n, vn)
          +d64 = Sd.Word.pad(32n, 32n, d32)
          +s64 = Sd.Word.pad(32n, 32n, s32)
          +n64 = Sd.Word.pad(32n, 32n, n32)
          Sim.Sim.expr_ok(dst, regs, mem, min_pages) &&
          (Sim.Sim.expr_ok(src, regs, mem, min_pages) &&
           (Sim.Sim.expr_ok(len, regs, mem, min_pages) &&
            (Mm.Wasm.Mem.fits(min_pages, Mm.Wasm.Mem.wide(d64), n64) &&
             (Mm.Wasm.Mem.fits(min_pages, Mm.Wasm.Mem.wide(s64), n64) &&
              CSim.mem_copy_nonoverlap(Word.to_nat(32n, d32), Word.to_nat(32n, s32), Word.to_nat(32n, n32))))))
        case Ir.Bir.Stmt.if{+cond, yes, no}:
          +vc = Sm.Sem.eval_expr(cond, regs, mem)
          Sim.Sim.expr_ok(cond, regs, mem, min_pages) &&
          (Sim.Sim.bool_eq(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), Sd.Word.is_zero(64n, vc)) &&
           CSim.stmt_ok(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem, min_pages))
        case Ir.Bir.Stmt.while{+cond, +body}:
          +f1 = f
          +vc = Sm.Sem.eval_expr(cond, regs, mem)
          Sim.Sim.expr_ok(cond, regs, mem, min_pages) &&
          CSim.stmt_ok(~on_call, ~on_call_ref, f1,
            Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
            regs, mem, min_pages)
        case Ir.Bir.Stmt.call{fn_idx, +args, +dst}:
          CSim.exprs_ok(args, regs, mem, min_pages) &&
          (Nat.is_lt(dst, List.length(&2, Word(64n), regs)) &&
           (Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) &&
            CSim.is_ret(on_call(fn_idx, Sm.Sem.eval_exprs(args, regs, mem), mem))))
        case Ir.Bir.Stmt.call_ref{+fn_ref, type_idx, +args, +dst}:
          +idx32 = {U32{Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(fn_ref, regs, mem))} : U32}
          CSim.exprs_ok(args, regs, mem, min_pages) &&
          (Sim.Sim.expr_ok(fn_ref, regs, mem, min_pages) &&
           (Nat.is_lt(dst, List.length(&2, Word(64n), regs)) &&
            (Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) &&
             CSim.is_ret(on_call_ref(idx32, type_idx, Sm.Sem.eval_exprs(args, regs, mem), mem)))))
        case Ir.Bir.Stmt.ret{val}:
          Sim.Sim.expr_ok(val, regs, mem, min_pages)
        case Ir.Bir.Stmt.halt{_}:
          True{}
        case _:
          False{}

def CSim.while_labels(cond: Ir.Bir.Expr, body: Ir.Bir.Stmt, rest: List<&2, Sx.Wasm.Instr>,
  labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>
) -> List<&2, Ex.Wasm.Label>:
  +h = List.length(&2, Sx.Wasm.Value, stack)
  Con{Ex.Wasm.Label{0n, Some{CSim.ast_while_body(cond, CSim.ast_stmt(body))}, Nil{}, h, Nil{}},
    Con{Ex.Wasm.Label{0n, None{}, rest, h, Nil{}}, labels}}

def CSim.stmt_frame(enter: Nat, s: Ir.Bir.Stmt, rest: List<&2, Sx.Wasm.Instr>,
  labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, regs: List<&2, Word(64n)>
) -> Ex.Wasm.Frame:
  match enter s:
    case 0n Ir.Bir.Stmt.while{+cond, +body}:
      Ex.Wasm.Frame{CSim.ast_while_body(cond, CSim.ast_stmt(body)),
        CSim.while_labels(cond, body, rest, labels, stack), 1n, stack, Sim.Sim.locals_of(regs)}
    case _ s2:
      Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(s2), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)}

def CSim.stmt_frame_std(enter: Nat, s: Ir.Bir.Stmt, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +regs: List<&2, Word(64n)>,
  h: {Sim.Sim.is_while(s) == False{} : Bool}
) -> {CSim.stmt_frame(enter, s, rest, labels, stack, regs) ==
      Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(s), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}:
  match enter s:
    case 1n+_ _: {==}
    case 0n Ir.Bir.Stmt.while{cond, body}:
      Sim.Sim.tf({CSim.stmt_frame(0n, Ir.Bir.Stmt.while{cond, body}, rest, labels, stack, regs) ==
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.while{cond, body}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}, h)
    case 0n Ir.Bir.Stmt.nop{}: {==}
    case 0n Ir.Bir.Stmt.seq{_, _}: {==}
    case 0n Ir.Bir.Stmt.set{_, _}: {==}
    case 0n Ir.Bir.Stmt.store64{_, _, _}: {==}
    case 0n Ir.Bir.Stmt.store32{_, _, _}: {==}
    case 0n Ir.Bir.Stmt.mem_copy{_, _, _}: {==}
    case 0n Ir.Bir.Stmt.if{_, _, _}: {==}
    case 0n Ir.Bir.Stmt.switch{_, _, _, _}: {==}
    case 0n Ir.Bir.Stmt.arm{_, _, _}: {==}
    case 0n Ir.Bir.Stmt.call{_, _, _}: {==}
    case 0n Ir.Bir.Stmt.call_ref{_, _, _, _}: {==}
    case 0n Ir.Bir.Stmt.ret{_}: {==}
    case 0n Ir.Bir.Stmt.halt{_}: {==}

def CSim.step_enter_while(
  +fx: Ex.Wasm.Fixed, +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store
) -> {Sim.Sim.run(2n, fx,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.while{cond, body}), rest), labels, 1n, stack, locals}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{CSim.ast_while_body(cond, CSim.ast_stmt(body)),
          CSim.while_labels(cond, body, rest, labels, stack), 1n, stack, locals}, s} : Ex.Wasm.Step}:
  +h = List.length(&2, Sx.Wasm.Value, stack)
  %Equal.sym(Nat, Nat.sub(h, 0n), h, Sim.Sim.nat_sub_zero(h)) :
    {Ex.Wasm.Step.next{
      Ex.Wasm.Frame{CSim.ast_while_body(cond, CSim.ast_stmt(body)),
        Con{Ex.Wasm.Label{0n, Some{CSim.ast_while_body(cond, CSim.ast_stmt(body))}, Nil{}, _, Nil{}},
          Con{Ex.Wasm.Label{0n, None{}, rest, _, Nil{}}, labels}},
        1n, stack, locals}, s} ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{CSim.ast_while_body(cond, CSim.ast_stmt(body)),
          CSim.while_labels(cond, body, rest, labels, stack), 1n, stack, locals}, s} : Ex.Wasm.Step}
  {==}

def CSim.exec_pick_comm(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, b: Bool, +s1: Ir.Bir.Stmt, +s2: Ir.Bir.Stmt, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> {CSim.exec(~on_call, ~on_call_ref, fuel, Bool.pick(Ir.Bir.Stmt, b, s1, s2), regs, mem) ==
      Bool.pick(Sm.Bir.Step, b, CSim.exec(~on_call, ~on_call_ref, fuel, s1, regs, mem), CSim.exec(~on_call, ~on_call_ref, fuel, s2, regs, mem)) : Sm.Bir.Step}:
  match b:
    case True{}: {==}
    case False{}: {==}

# Structural composition helpers for `seq`, `if`, `while`
def CSim.stmt_match_seq(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat, +b: Ir.Bir.Stmt,
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +rest_a: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  r1: Sm.Bir.Step,
  +hokb: {Sim.Sim.stmt_ok.seq(r1, regs1 => mem1 => CSim.stmt_ok(~on_call, ~on_call_ref, f, b, regs1, mem1, min_pages)) == True{} : Bool},
  ma: CSim.StmtMatch(fx, rest_a, labels, stack, callers, min_pages, max, tables, f0, s0, cs0, r1),
  mb: @+regs1:List<&2, Word(64n)> -> @+mem1:List<&2, Word(8n)> -> @+s1:Ex.Wasm.Store -> @+cs1:List<&2, Nat> ->
      CSim.StoreOk<s1, mem1, min_pages, max, tables> ->
      {CSim.stmt_ok(~on_call, ~on_call_ref, f, b, regs1, mem1, min_pages) == True{} : Bool} ->
      CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
        Ex.Wasm.Frame{rest_a, labels, 1n, stack, Sim.Sim.locals_of(regs1)}, s1, cs1,
        CSim.exec(~on_call, ~on_call_ref, f, b, regs1, mem1))
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, f0, s0, cs0,
       Sm.Sem.exec.seq_next(r1, regs1 => mem1 => CSim.exec(~on_call, ~on_call_ref, f, b, regs1, mem1))):
  match r1:
    case Sm.Bir.Step.cont{+regs1, +mem1}:
      match ma:
        case CSim.ContOut.ok{+k1, +s1, +cs1, hc1, hs1, +hg1}:
          CSim.stmt_match_shift_store(k1, fx, rest, labels, stack, callers, min_pages, max, tables,
            f0, s0, cs0, Ex.Wasm.Frame{rest_a, labels, 1n, stack, Sim.Sim.locals_of(regs1)}, s1, cs1,
            CSim.exec(~on_call, ~on_call_ref, f, b, regs1, mem1),
            hc1, hg1, mb(regs1, mem1, s1, cs1, hs1, hokb))
        case CSim.ContOut.oos{+k1, +s1, +cs1, hc1}:
          CSim.stmt_match_oos(fx, rest, labels, stack, callers, min_pages, max, tables, f0, s0, cs0,
            CSim.exec(~on_call, ~on_call_ref, f, b, regs1, mem1), k1, s1, cs1, hc1)
    case Sm.Bir.Step.ret{_, _}: ma
    case Sm.Bir.Step.halt{_, _}: ma
    case Sm.Bir.Step.trap{}: Unit{}
    case Sm.Bir.Step.not_done{}: Unit{}

def CSim.stmt_match_while_seq.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f1: Nat,
  +fx: Ex.Wasm.Fixed, +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  +hokb: {CSim.stmt_ok(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1, min_pages) == True{} : Bool},
  c1: CSim.ContOut<fx, f0,
        Ex.Wasm.Frame{CSim.ast_while_body(cond, CSim.ast_stmt(body)), CSim.while_labels(cond, body, rest, labels, stack), 1n, stack, Sim.Sim.locals_of(regs1)},
        callers, s0, cs0, mem1, min_pages, max, tables>,
  mb: @+regs2:List<&2, Word(64n)> -> @+mem2:List<&2, Word(8n)> -> @+s1:Ex.Wasm.Store -> @+cs1:List<&2, Nat> ->
      CSim.StoreOk<s1, mem2, min_pages, max, tables> ->
      {CSim.stmt_ok(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, regs2, mem2, min_pages) == True{} : Bool} ->
      CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
        Ex.Wasm.Frame{CSim.ast_while_body(cond, CSim.ast_stmt(body)), CSim.while_labels(cond, body, rest, labels, stack), 1n, stack, Sim.Sim.locals_of(regs2)},
        s1, cs1, CSim.exec(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, regs2, mem2))
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, f0, s0, cs0,
       CSim.exec(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1)):
  match c1:
    case CSim.ContOut.ok{+k1, +s1, +cs1, hc1, hs1, +hg1}:
      CSim.stmt_match_shift_store(k1, fx, rest, labels, stack, callers, min_pages, max, tables,
        f0, s0, cs0,
        Ex.Wasm.Frame{CSim.ast_while_body(cond, CSim.ast_stmt(body)), CSim.while_labels(cond, body, rest, labels, stack), 1n, stack, Sim.Sim.locals_of(regs1)},
        s1, cs1, CSim.exec(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1),
        hc1, hg1, mb(regs1, mem1, s1, cs1, hs1, hokb))
    case CSim.ContOut.oos{+k1, +s1, +cs1, hc1}:
      CSim.stmt_match_oos(fx, rest, labels, stack, callers, min_pages, max, tables, f0, s0, cs0,
        CSim.exec(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1), k1, s1, cs1, hc1)

def CSim.stmt_match_while_seq(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f1: Nat,
  +fx: Ex.Wasm.Fixed, +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  r1: Sm.Bir.Step,
  +hokb: {Sim.Sim.stmt_ok.seq(r1, regs1 => mem1 => CSim.stmt_ok(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1, min_pages)) == True{} : Bool},
  ma: CSim.StmtMatch(fx, [Sx.Wasm.Instr.br{0}], CSim.while_labels(cond, body, rest, labels, stack), stack, callers, min_pages, max, tables, f0, s0, cs0, r1),
  mb: @+regs1:List<&2, Word(64n)> -> @+mem1:List<&2, Word(8n)> -> @+s1:Ex.Wasm.Store -> @+cs1:List<&2, Nat> ->
      CSim.StoreOk<s1, mem1, min_pages, max, tables> ->
      {CSim.stmt_ok(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1, min_pages) == True{} : Bool} ->
      CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
        Ex.Wasm.Frame{CSim.ast_while_body(cond, CSim.ast_stmt(body)), CSim.while_labels(cond, body, rest, labels, stack), 1n, stack, Sim.Sim.locals_of(regs1)},
        s1, cs1, CSim.exec(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1))
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, f0, s0, cs0,
       Sm.Sem.exec.seq_next(r1, regs1 => mem1 => CSim.exec(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1))):
  match r1:
    case Sm.Bir.Step.cont{+regs1, +mem1}:
      +wb = CSim.ast_while_body(cond, CSim.ast_stmt(body))
      +wl = CSim.while_labels(cond, body, rest, labels, stack)
      +h = List.length(&2, Sx.Wasm.Value, stack)
      CSim.stmt_match_while_seq.of(~on_call, ~on_call_ref, f1, fx, cond, body, rest, labels, stack, callers,
        min_pages, max, tables, f0, s0, cs0, regs1, mem1, hokb,
        CSim.cont_out_append_step(fx, f0,
          Ex.Wasm.Frame{[Sx.Wasm.Instr.br{0}], wl, 1n, stack, Sim.Sim.locals_of(regs1)},
          Ex.Wasm.Frame{wb, wl, 1n, stack, Sim.Sim.locals_of(regs1)},
          callers, s0, cs0, mem1, min_pages, max, tables, ma,
          s => Sim.Sim.step_br_empty(fx, Some{wb}, Nil{},
                 Con{Ex.Wasm.Label{0n, None{}, rest, h, Nil{}}, labels}, stack, Sim.Sim.locals_of(regs1), s)),
        mb)
    case Sm.Bir.Step.ret{_, _}: ma
    case Sm.Bir.Step.halt{_, _}: ma
    case Sm.Bir.Step.trap{}: Unit{}
    case Sm.Bir.Step.not_done{}: Unit{}

def CSim.stmt_if_branch(
  zc: Bool, +fx: Ex.Wasm.Fixed, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt,
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +st: Ex.Wasm.Store, +cs0: List<&2, Nat>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +vc: Word(64n), +ez32: {Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)) == zc : Bool},
  +res_yes: Sm.Bir.Step, +res_no: Sm.Bir.Step,
  m_yes: {zc == False{} : Bool} -> CSim.StmtMatch(fx, Nil{},
    Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels},
    stack, callers, min_pages, max, tables,
    Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(yes), Nil{}),
      Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels}, 1n, stack, Sim.Sim.locals_of(regs)},
    st, cs0, res_yes),
  m_no: {zc == True{} : Bool} -> CSim.StmtMatch(fx, Nil{},
    Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels},
    stack, callers, min_pages, max, tables,
    Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(no), Nil{}),
      Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels}, 1n, stack, Sim.Sim.locals_of(regs)},
    st, cs0, res_no)
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{
         Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, CSim.ast_stmt(yes), CSim.ast_stmt(no)}, rest},
         labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.Sim.locals_of(regs)},
       st, cs0, Bool.pick(Sm.Bir.Step, zc, res_no, res_yes)):
  match zc:
    case True{}:
      +h = List.length(&2, Sx.Wasm.Value, stack)
      +lbl = {Ex.Wasm.Label{0n, None{}, rest, h, Nil{}} : Ex.Wasm.Label}
      +hstep = {(%Equal.sym(Bool, U32.is_zero(U32{Sd.Word.low(32n, 32n, vc)}), True{}, ez32) :
        {Ex.Wasm.step.block(Some{Sx.Wasm.Functype{Nil{}, Nil{}}}, None{}, Nil{},
          Bool.pick(List<&2, Sx.Wasm.Instr>, _, CSim.ast_stmt(no), CSim.ast_stmt(yes)), rest, labels, 1n, stack, Sim.Sim.locals_of(regs), st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{CSim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st} : Ex.Wasm.Step};
        %Equal.sym(Nat, Nat.sub(h, 0n), h, Sim.Sim.nat_sub_zero(h)) :
          {Ex.Wasm.Step.next{Ex.Wasm.Frame{CSim.ast_stmt(no), Con{Ex.Wasm.Label{0n, None{}, rest, _, Nil{}}, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st} ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{CSim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st} : Ex.Wasm.Step};
        {==}) :
        {Ex.Wasm.step(fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, CSim.ast_stmt(yes), CSim.ast_stmt(no)}, rest},
            labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.Sim.locals_of(regs)}, st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{CSim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st} : Ex.Wasm.Step}}
      m1 = {(%Sim.Sim.append_nil_r(Sx.Wasm.Instr, CSim.ast_stmt(no)) :
        CSim.StmtMatch(fx, Nil{}, Con{lbl, labels}, stack, callers, min_pages, max, tables,
          Ex.Wasm.Frame{_, Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0, res_no);
        m_no({==})) :
        CSim.StmtMatch(fx, Nil{}, Con{lbl, labels}, stack, callers, min_pages, max, tables,
          Ex.Wasm.Frame{CSim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0, res_no)}
      CSim.stmt_match_prepend(1n, fx, rest, labels, stack, callers, min_pages, max, tables,
        Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, CSim.ast_stmt(yes), CSim.ast_stmt(no)}, rest},
          labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.Sim.locals_of(regs)},
        Ex.Wasm.Frame{CSim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)},
        st, cs0, res_no,
        Sim.Sim.run_step(0n, fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, CSim.ast_stmt(yes), CSim.ast_stmt(no)}, rest},
            labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{CSim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{CSim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st},
          hstep, {==}),
        CSim.stmt_match_if_end(fx, rest, labels, stack, callers, min_pages, max, tables,
          Ex.Wasm.Frame{CSim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0, res_no, m1))
    case False{}:
      +h = List.length(&2, Sx.Wasm.Value, stack)
      +lbl = {Ex.Wasm.Label{0n, None{}, rest, h, Nil{}} : Ex.Wasm.Label}
      +hstep = {(%Equal.sym(Bool, U32.is_zero(U32{Sd.Word.low(32n, 32n, vc)}), False{}, ez32) :
        {Ex.Wasm.step.block(Some{Sx.Wasm.Functype{Nil{}, Nil{}}}, None{}, Nil{},
          Bool.pick(List<&2, Sx.Wasm.Instr>, _, CSim.ast_stmt(no), CSim.ast_stmt(yes)), rest, labels, 1n, stack, Sim.Sim.locals_of(regs), st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{CSim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st} : Ex.Wasm.Step};
        %Equal.sym(Nat, Nat.sub(h, 0n), h, Sim.Sim.nat_sub_zero(h)) :
          {Ex.Wasm.Step.next{Ex.Wasm.Frame{CSim.ast_stmt(yes), Con{Ex.Wasm.Label{0n, None{}, rest, _, Nil{}}, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st} ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{CSim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st} : Ex.Wasm.Step};
        {==}) :
        {Ex.Wasm.step(fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, CSim.ast_stmt(yes), CSim.ast_stmt(no)}, rest},
            labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.Sim.locals_of(regs)}, st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{CSim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st} : Ex.Wasm.Step}}
      m1 = {(%Sim.Sim.append_nil_r(Sx.Wasm.Instr, CSim.ast_stmt(yes)) :
        CSim.StmtMatch(fx, Nil{}, Con{lbl, labels}, stack, callers, min_pages, max, tables,
          Ex.Wasm.Frame{_, Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0, res_yes);
        m_yes({==})) :
        CSim.StmtMatch(fx, Nil{}, Con{lbl, labels}, stack, callers, min_pages, max, tables,
          Ex.Wasm.Frame{CSim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0, res_yes)}
      CSim.stmt_match_prepend(1n, fx, rest, labels, stack, callers, min_pages, max, tables,
        Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, CSim.ast_stmt(yes), CSim.ast_stmt(no)}, rest},
          labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.Sim.locals_of(regs)},
        Ex.Wasm.Frame{CSim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)},
        st, cs0, res_yes,
        Sim.Sim.run_step(0n, fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, CSim.ast_stmt(yes), CSim.ast_stmt(no)}, rest},
            labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{CSim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{CSim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st},
          hstep, {==}),
        CSim.stmt_match_if_end(fx, rest, labels, stack, callers, min_pages, max, tables,
          Ex.Wasm.Frame{CSim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0, res_yes, m1))

def CSim.stmt_while_iter(
  zc: Bool, +fx: Ex.Wasm.Fixed, +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt,
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +st: Ex.Wasm.Store, +cs0: List<&2, Nat>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +vc: Word(64n), +ezc: {Sd.Word.is_zero(64n, vc) == zc : Bool},
  +res_body: Sm.Bir.Step,
  m_body: {zc == False{} : Bool} -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
    Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(body), [Sx.Wasm.Instr.br{0}]),
      CSim.while_labels(cond, body, rest, labels, stack), 1n, stack, Sim.Sim.locals_of(regs)},
    st, cs0, res_body)
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{
         Con{Sx.Wasm.Instr.br_if{1}, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(body), [Sx.Wasm.Instr.br{0}])},
         CSim.while_labels(cond, body, rest, labels, stack), 1n,
         Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, vc)), stack}, Sim.Sim.locals_of(regs)},
       st, cs0, Bool.pick(Sm.Bir.Step, zc, Sm.Bir.Step.cont{regs, mem}, res_body)):
  match zc:
    case True{}:
      +wl = CSim.while_labels(cond, body, rest, labels, stack)
      +tail = Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(body), [Sx.Wasm.Instr.br{0}])
      +f_br = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_if{1}, tail}, wl, 1n, Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, vc)), stack}, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +f_end = {Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +hstep = {(%Equal.sym(Bool, Sd.Word.is_zero(64n, vc), True{}, ezc) :
        {Ex.Wasm.step.br_if(1, tail, wl, 1n, Con{Ex.Wasm.bool(_), stack}, Sim.Sim.locals_of(regs), st) ==
          Ex.Wasm.Step.next{f_end, st} : Ex.Wasm.Step};
        Sim.Sim.step_br_empty(fx, None{}, rest, labels, stack, Sim.Sim.locals_of(regs), st)) :
        {Ex.Wasm.step(fx, f_br, st) == Ex.Wasm.Step.next{f_end, st} : Ex.Wasm.Step}}
      CSim.ContOut.ok{1n, st, cs0, rem => n => CSim.step_to_call_next(rem, n, fx, f_br, callers, st, cs0, f_end, st, hstep), hs0, {==}}
    case False{}:
      +wl = CSim.while_labels(cond, body, rest, labels, stack)
      +tail = Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(body), [Sx.Wasm.Instr.br{0}])
      +f_br = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_if{1}, tail}, wl, 1n, Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, vc)), stack}, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +f_t = {Ex.Wasm.Frame{tail, wl, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +hstep = {(%Equal.sym(Bool, Sd.Word.is_zero(64n, vc), False{}, ezc) :
        {Ex.Wasm.step.br_if(1, tail, wl, 1n, Con{Ex.Wasm.bool(_), stack}, Sim.Sim.locals_of(regs), st) ==
          Ex.Wasm.Step.next{f_t, st} : Ex.Wasm.Step};
        {==}) :
        {Ex.Wasm.step(fx, f_br, st) == Ex.Wasm.Step.next{f_t, st} : Ex.Wasm.Step}}
      CSim.stmt_match_prepend(1n, fx, rest, labels, stack, callers, min_pages, max, tables, f_br, f_t, st, cs0, res_body,
        Sim.Sim.run_step(0n, fx, f_br, st, f_t, st, Ex.Wasm.Step.next{f_t, st}, hstep, {==}), m_body({==}))

# Per-statement simulation helpers (small, modular proofs)
def CSim.stmt_sim.set(
  +r: Nat, +val: Ir.Bir.Expr, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {Sim.Sim.expr_ok(val, regs, mem, min_pages) && (Nat.is_lt(r, List.length(&2, Word(64n), regs)) && Nat.is_eq(U32.to_nat(U32.from_nat(r)), r)) == True{} : Bool}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.set{r, val}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, r, Sm.Sem.eval_expr(val, regs, mem)), mem}):
  match hs0:
    case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, +htab, +hg3, +hag}:
      +hok1 = Sim.Sim.and_l(Sim.Sim.expr_ok(val, regs, mem, min_pages),
        Nat.is_lt(r, List.length(&2, Word(64n), regs)) && Nat.is_eq(U32.to_nat(U32.from_nat(r)), r), hok)
      +hok2 = Sim.Sim.and_r(Sim.Sim.expr_ok(val, regs, mem, min_pages),
        Nat.is_lt(r, List.length(&2, Word(64n), regs)) && Nat.is_eq(U32.to_nat(U32.from_nat(r)), r), hok)
      +hlt = Sim.Sim.and_l(Nat.is_lt(r, List.length(&2, Word(64n), regs)), Nat.is_eq(U32.to_nat(U32.from_nat(r)), r), hok2)
      +heq = Sim.Sim.and_r(Nat.is_lt(r, List.length(&2, Word(64n), regs)), Nat.is_eq(U32.to_nat(U32.from_nat(r)), r), hok2)
      +vv = Sm.Sem.eval_expr(val, regs, mem)
      +tail = {Con{Sx.Wasm.Instr.local_set{U32.from_nat(r)}, rest} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), [Sx.Wasm.Instr.local_set{U32.from_nat(r)}], rest)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.set{r, val}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail), eassoc) :
        CSim.ContOut<fx, Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)},
          Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, r, vv))},
          callers, st, cs0, mem, min_pages, max, tables>
      +hrun = Sim.Sim.run_compose_next(Sim.Sim.expr_steps(val), 1n, fx,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail), labels, 1n, stack, Sim.Sim.locals_of(regs)}, st,
        Ex.Wasm.Frame{tail, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, stack}, Sim.Sim.locals_of(regs)}, st,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, r, vv))}, st},
        Sim.Sim.expr_sim(val, fx, tail, labels, 1n, stack, regs, mem, st, cp, max, bs, hm0, hp32, hag,
          CSim.expr_ok_mono(val, regs, mem, min_pages, cp, hmin, hok1)),
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.put(Sx.Wasm.Value, Sim.Sim.locals_of(regs), U32.from_nat(r), Sx.Wasm.Value.i64{vv}),
          Sim.Sim.locals_of(Sm.Sem.reg_set(regs, r, vv)), Sim.Sim.reg_set_ok(regs, r, vv, hlt, heq)) :
          {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, _}, st} ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, r, vv))}, st} : Ex.Wasm.Step}; {==}))
      CSim.ContOut.ok{Nat.add(Sim.Sim.expr_steps(val), 1n), st, cs0,
        rem => n => Sim.Sim.run_to_call_next(Nat.add(Sim.Sim.expr_steps(val), 1n), rem, n, fx,
          Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail), labels, 1n, stack, Sim.Sim.locals_of(regs)},
          callers, st, cs0, Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, r, vv))}, st, hrun),
        CSim.StoreOk.mk{cp, bs, hm0, hmin, hp32, htab, hg3, hag}, {==}}

def CSim.stmt_sim.store64(
  +addr: Ir.Bir.Expr, +off: U32, +val: Ir.Bir.Expr, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {Sim.Sim.expr_ok(addr, regs, mem, min_pages) &&
         (Sim.Sim.expr_ok(val, regs, mem, min_pages) &&
          Mm.Wasm.Mem.fits(min_pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(addr, regs, mem)))),
            Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 8n))) == True{} : Bool}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.store64{addr, off, val}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off), Sm.Sem.eval_expr(val, regs, mem))}):
  match hs0:
    case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, +htab, +hg3, +hag}:
      +va = Sm.Sem.eval_expr(addr, regs, mem)
      +vv = Sm.Sem.eval_expr(val, regs, mem)
      +a32 = Sd.Word.low(32n, 32n, va)
      +a64 = Sd.Word.pad(32n, 32n, a32)
      +o64 = Em.Emit.u32_to_w64(off)
      +start = Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64))
      +hoka = CSim.expr_ok_mono(addr, regs, mem, min_pages, cp, hmin,
        Sim.Sim.and_l(Sim.Sim.expr_ok(addr, regs, mem, min_pages),
          Sim.Sim.expr_ok(val, regs, mem, min_pages) && Mm.Wasm.Mem.fits(min_pages, start, Sd.Word.from_nat(64n, 8n)), hok))
      +hok2 = Sim.Sim.and_r(Sim.Sim.expr_ok(addr, regs, mem, min_pages),
        Sim.Sim.expr_ok(val, regs, mem, min_pages) && Mm.Wasm.Mem.fits(min_pages, start, Sd.Word.from_nat(64n, 8n)), hok)
      +hokv = CSim.expr_ok_mono(val, regs, mem, min_pages, cp, hmin,
        Sim.Sim.and_l(Sim.Sim.expr_ok(val, regs, mem, min_pages), Mm.Wasm.Mem.fits(min_pages, start, Sd.Word.from_nat(64n, 8n)), hok2))
      +hf = CSim.mem_fits_mono(min_pages, cp, start, Sd.Word.from_nat(64n, 8n), hmin,
        Sim.Sim.and_r(Sim.Sim.expr_ok(val, regs, mem, min_pages), Mm.Wasm.Mem.fits(min_pages, start, Sd.Word.from_nat(64n, 8n)), hok2))
      +tail_s = {Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}, rest} : List<&2, Sx.Wasm.Instr>}
      +tail_v = Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail_s)
      +tail_w = {Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, tail_v} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Equal.trans(List<&2, Sx.Wasm.Instr>,
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.store64{addr, off, val}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr),
          Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
            Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val),
              [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}]), rest)}),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr), tail_w),
        Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr),
          Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
            Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val),
              [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}])}, rest),
        Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
          z => Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr),
            Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, z}),
          Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}]), rest),
          tail_v,
          Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}], rest)))
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.store64{addr, off, val}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr), tail_w), eassoc) :
        CSim.ContOut<fx, Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)},
          Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)},
          callers, st, cs0, Sm.Sem.store64(mem, Sm.Sem.addr32(va, off), vv), min_pages, max, tables>
      +bs2 = Mm.Wasm.Bytes.write(8n, False{}, Word.add(64n, a64, o64), bs, vv)
      +m2 = {Mm.Wasm.Mem{False{}, cp, max, bs2} : Mm.Wasm.Mem}
      +st2 = Ex.Wasm.Store.with_mem(st, 0, m2)
      +ktot = Nat.add(Sim.Sim.expr_steps(addr), 1n+Nat.add(Sim.Sim.expr_steps(val), 1n))
      +hrun = Sim.Sim.run_compose_next(Sim.Sim.expr_steps(addr), 1n+Nat.add(Sim.Sim.expr_steps(val), 1n), fx,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr), tail_w), labels, 1n, stack, Sim.Sim.locals_of(regs)}, st,
        Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.Sim.locals_of(regs)}, st,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
        Sim.Sim.expr_sim(addr, fx, tail_w, labels, 1n, stack, regs, mem, st, cp, max, bs, hm0, hp32, hag, hoka),
        Sim.Sim.run_step(Nat.add(Sim.Sim.expr_steps(val), 1n), fx,
          Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{tail_v, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, Sim.Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
          Sim.Sim.step_wrap(fx, tail_v, labels, 1n, va, stack, Sim.Sim.locals_of(regs), st),
          Sim.Sim.run_compose_next(Sim.Sim.expr_steps(val), 1n, fx,
            Ex.Wasm.Frame{tail_v, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, Sim.Sim.locals_of(regs)}, st,
            Ex.Wasm.Frame{tail_s, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}}, Sim.Sim.locals_of(regs)}, st,
            Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
            Sim.Sim.expr_sim(val, fx, tail_s, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, regs, mem, st, cp, max, bs, hm0, hp32, hag, hokv),
            Sim.Sim.run_step(0n, fx,
              Ex.Wasm.Frame{tail_s, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}}, Sim.Sim.locals_of(regs)}, st,
              Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2,
              Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
              Sim.Sim.step_store64(fx, off, rest, labels, 1n, a32, vv, stack, Sim.Sim.locals_of(regs), st, cp, max, bs, hm0, hf), {==}))))
      +hs2 = CSim.store_ok_with_mem(st, mem, Sm.Sem.store64(mem, Sm.Sem.addr32(va, off), vv), min_pages, cp, max, tables, bs, bs2,
        hm0, hmin, hp32, htab, hg3, Sim.Sim.bytes_write8_agree(mem, bs, a32, off, vv, cp, hp32, hf, hag))
      +hg3_eq = Equal.cong(List<&2, Sx.Wasm.Value>, Maybe<&2, Sx.Wasm.Value>, gs => Ex.Wasm.at(Sx.Wasm.Value, gs, 3),
        Ex.Wasm.Store.globals(st2), Ex.Wasm.Store.globals(st), Sim.Sim.store_globals_with_mem(st, 0, m2))
      CSim.ContOut.ok{ktot, st2, cs0,
        rem => n => Sim.Sim.run_to_call_next(ktot, rem, n, fx,
          Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr), tail_w), labels, 1n, stack, Sim.Sim.locals_of(regs)},
          callers, st, cs0, Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2, hrun),
        hs2, hg3_eq}

def CSim.stmt_sim.store32(
  +addr: Ir.Bir.Expr, +off: U32, +val: Ir.Bir.Expr, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {Sim.Sim.expr_ok(addr, regs, mem, min_pages) &&
         (Sim.Sim.expr_ok(val, regs, mem, min_pages) &&
          Mm.Wasm.Mem.fits(min_pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(addr, regs, mem)))),
            Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 4n))) == True{} : Bool}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.store32{addr, off, val}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, Sm.Bir.Step.cont{regs, Sm.Sem.store32(mem, Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off), Sm.Sem.eval_expr(val, regs, mem))}):
  match hs0:
    case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, +htab, +hg3, +hag}:
      +va = Sm.Sem.eval_expr(addr, regs, mem)
      +vv = Sm.Sem.eval_expr(val, regs, mem)
      +a32 = Sd.Word.low(32n, 32n, va)
      +a64 = Sd.Word.pad(32n, 32n, a32)
      +o64 = Em.Emit.u32_to_w64(off)
      +start = Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64))
      +hoka = CSim.expr_ok_mono(addr, regs, mem, min_pages, cp, hmin,
        Sim.Sim.and_l(Sim.Sim.expr_ok(addr, regs, mem, min_pages),
          Sim.Sim.expr_ok(val, regs, mem, min_pages) && Mm.Wasm.Mem.fits(min_pages, start, Sd.Word.from_nat(64n, 4n)), hok))
      +hok2 = Sim.Sim.and_r(Sim.Sim.expr_ok(addr, regs, mem, min_pages),
        Sim.Sim.expr_ok(val, regs, mem, min_pages) && Mm.Wasm.Mem.fits(min_pages, start, Sd.Word.from_nat(64n, 4n)), hok)
      +hokv = CSim.expr_ok_mono(val, regs, mem, min_pages, cp, hmin,
        Sim.Sim.and_l(Sim.Sim.expr_ok(val, regs, mem, min_pages), Mm.Wasm.Mem.fits(min_pages, start, Sd.Word.from_nat(64n, 4n)), hok2))
      +hf = CSim.mem_fits_mono(min_pages, cp, start, Sd.Word.from_nat(64n, 4n), hmin,
        Sim.Sim.and_r(Sim.Sim.expr_ok(val, regs, mem, min_pages), Mm.Wasm.Mem.fits(min_pages, start, Sd.Word.from_nat(64n, 4n)), hok2))
      +tail_s = {Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, o64}}, rest} : List<&2, Sx.Wasm.Instr>}
      +tail_v = Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail_s)
      +tail_w = {Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, tail_v} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Equal.trans(List<&2, Sx.Wasm.Instr>,
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.store32{addr, off, val}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr),
          Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
            Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val),
              [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, o64}}]), rest)}),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr), tail_w),
        Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr),
          Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
            Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val),
              [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, o64}}])}, rest),
        Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
          z => Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr),
            Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, z}),
          Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, o64}}]), rest),
          tail_v,
          Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, o64}}], rest)))
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.store32{addr, off, val}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr), tail_w), eassoc) :
        CSim.ContOut<fx, Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)},
          Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)},
          callers, st, cs0, Sm.Sem.store32(mem, Sm.Sem.addr32(va, off), vv), min_pages, max, tables>
      +bs2 = Mm.Wasm.Bytes.write(4n, False{}, Word.add(64n, a64, o64), bs, Sd.Word.low(32n, 32n, vv))
      +m2 = {Mm.Wasm.Mem{False{}, cp, max, bs2} : Mm.Wasm.Mem}
      +st2 = Ex.Wasm.Store.with_mem(st, 0, m2)
      +ktot = Nat.add(Sim.Sim.expr_steps(addr), 1n+Nat.add(Sim.Sim.expr_steps(val), 1n))
      +hrun = Sim.Sim.run_compose_next(Sim.Sim.expr_steps(addr), 1n+Nat.add(Sim.Sim.expr_steps(val), 1n), fx,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr), tail_w), labels, 1n, stack, Sim.Sim.locals_of(regs)}, st,
        Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.Sim.locals_of(regs)}, st,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
        Sim.Sim.expr_sim(addr, fx, tail_w, labels, 1n, stack, regs, mem, st, cp, max, bs, hm0, hp32, hag, hoka),
        Sim.Sim.run_step(Nat.add(Sim.Sim.expr_steps(val), 1n), fx,
          Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{tail_v, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, Sim.Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
          Sim.Sim.step_wrap(fx, tail_v, labels, 1n, va, stack, Sim.Sim.locals_of(regs), st),
          Sim.Sim.run_compose_next(Sim.Sim.expr_steps(val), 1n, fx,
            Ex.Wasm.Frame{tail_v, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, Sim.Sim.locals_of(regs)}, st,
            Ex.Wasm.Frame{tail_s, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}}, Sim.Sim.locals_of(regs)}, st,
            Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
            Sim.Sim.expr_sim(val, fx, tail_s, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, regs, mem, st, cp, max, bs, hm0, hp32, hag, hokv),
            Sim.Sim.run_step(0n, fx,
              Ex.Wasm.Frame{tail_s, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}}, Sim.Sim.locals_of(regs)}, st,
              Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2,
              Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
              Sim.Sim.step_store32(fx, off, rest, labels, 1n, a32, vv, stack, Sim.Sim.locals_of(regs), st, cp, max, bs, hm0, hf), {==}))))
      +hs2 = CSim.store_ok_with_mem(st, mem, Sm.Sem.store32(mem, Sm.Sem.addr32(va, off), vv), min_pages, cp, max, tables, bs, bs2,
        hm0, hmin, hp32, htab, hg3, Sim.Sim.bytes_write4_agree(mem, bs, a32, off, Sd.Word.low(32n, 32n, vv), cp, hp32, hf, hag))
      +hg3_eq = Equal.cong(List<&2, Sx.Wasm.Value>, Maybe<&2, Sx.Wasm.Value>, gs => Ex.Wasm.at(Sx.Wasm.Value, gs, 3),
        Ex.Wasm.Store.globals(st2), Ex.Wasm.Store.globals(st), Sim.Sim.store_globals_with_mem(st, 0, m2))
      CSim.ContOut.ok{ktot, st2, cs0,
        rem => n => Sim.Sim.run_to_call_next(ktot, rem, n, fx,
          Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(addr), tail_w), labels, 1n, stack, Sim.Sim.locals_of(regs)},
          callers, st, cs0, Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2, hrun),
        hs2, hg3_eq}

def CSim.stmt_sim.mem_copy.of(
  +dst: Ir.Bir.Expr, +src: Ir.Bir.Expr, +len: Ir.Bir.Expr, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +cp: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>, +bs: Mm.Wasm.Bytes,
  +hm0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, cp, max, bs}} : Maybe<&2, Mm.Wasm.Mem>},
  +hmin: {Cmp.is_le(Word.cmp(64n, min_pages, cp)) == True{} : Bool},
  +hp32: {Cmp.is_le(Word.cmp(64n, cp, Sim.Sim.max_pages32())) == True{} : Bool},
  +htab: {Ex.Wasm.Store.tables(st) == tables : List<&2, Ex.Wasm.Tab>},
  +hg3: {Nat.is_lt(3n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(st))) == True{} : Bool},
  +hag: Sim.Sim.MemAgree(mem, bs),
  +hokd: {Sim.Sim.expr_ok(dst, regs, mem, cp) == True{} : Bool},
  +hoks: {Sim.Sim.expr_ok(src, regs, mem, cp) == True{} : Bool},
  +hokl: {Sim.Sim.expr_ok(len, regs, mem, cp) == True{} : Bool},
  rmc: &bytes2:Mm.Wasm.Bytes ->
         {Ex.Wasm.step(fx,
            Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_copy{0, 0}, rest}, labels, 1n,
              Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(len, regs, mem))}},
                Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(src, regs, mem))}},
                  Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(dst, regs, mem))}}, stack}}},
              Sim.Sim.locals_of(regs)}, st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)},
            Ex.Wasm.Store.with_mem(st, 0, Mm.Wasm.Mem{False{}, cp, max, bytes2})} : Ex.Wasm.Step} &
         Sim.Sim.MemAgree(
           Sm.Sem.mem_copy.go(
             Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(len, regs, mem))), mem,
             Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(dst, regs, mem))),
             Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(src, regs, mem)))), bytes2)
) -> CSim.ContOut<fx,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.mem_copy{dst, src, len}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)},
       callers, st, cs0,
       Sm.Sem.mem_copy.go(Sm.Sem.addr32(Sm.Sem.eval_expr(len, regs, mem), 0), mem,
         Sm.Sem.addr32(Sm.Sem.eval_expr(dst, regs, mem), 0), Sm.Sem.addr32(Sm.Sem.eval_expr(src, regs, mem), 0)),
       min_pages, max, tables>:
  (+bs2, (+hstep_mc, +hag2)) = rmc
  +vd = Sm.Sem.eval_expr(dst, regs, mem)
  +vs = Sm.Sem.eval_expr(src, regs, mem)
  +vn = Sm.Sem.eval_expr(len, regs, mem)
  +d32 = Sd.Word.low(32n, 32n, vd)
  +s32 = Sd.Word.low(32n, 32n, vs)
  +n32 = Sd.Word.low(32n, 32n, vn)
  +wr = {Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}} : Sx.Wasm.Instr}
  +t_mc = {Con{Sx.Wasm.Instr.memory_copy{0, 0}, rest} : List<&2, Sx.Wasm.Instr>}
  +t_wl = {Con{wr, t_mc} : List<&2, Sx.Wasm.Instr>}
  +t_l = Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), t_wl)
  +t_ws = {Con{wr, t_l} : List<&2, Sx.Wasm.Instr>}
  +t_s = Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(src), t_ws)
  +t_wd = {Con{wr, t_s} : List<&2, Sx.Wasm.Instr>}
  +eassoc = Equal.trans(List<&2, Sx.Wasm.Instr>,
    Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.mem_copy{dst, src, len}), rest),
    Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(dst),
      Con{wr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(src),
        Con{wr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [wr, Sx.Wasm.Instr.memory_copy{0, 0}])}), rest)}),
    Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(dst), t_wd),
    Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(dst),
      Con{wr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(src),
        Con{wr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [wr, Sx.Wasm.Instr.memory_copy{0, 0}])})}, rest),
    Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>, z => Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(dst), Con{wr, z}),
      Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(src),
        Con{wr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [wr, Sx.Wasm.Instr.memory_copy{0, 0}])}), rest),
      t_s,
      Equal.trans(List<&2, Sx.Wasm.Instr>,
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(src),
          Con{wr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [wr, Sx.Wasm.Instr.memory_copy{0, 0}])}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(src),
          Con{wr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [wr, Sx.Wasm.Instr.memory_copy{0, 0}]), rest)}),
        t_s,
        Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(src),
          Con{wr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [wr, Sx.Wasm.Instr.memory_copy{0, 0}])}, rest),
        Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>, z => Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(src), Con{wr, z}),
          Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [wr, Sx.Wasm.Instr.memory_copy{0, 0}]), rest),
          t_l,
          Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(len), [wr, Sx.Wasm.Instr.memory_copy{0, 0}], rest)))))
  +m2 = {Mm.Wasm.Mem{False{}, cp, max, bs2} : Mm.Wasm.Mem}
  +st2 = Ex.Wasm.Store.with_mem(st, 0, m2)
  +st_d = {Con{Sx.Wasm.Value.i32{U32{d32}}, stack} : List<&2, Sx.Wasm.Value>}
  +st_s = {Con{Sx.Wasm.Value.i32{U32{s32}}, st_d} : List<&2, Sx.Wasm.Value>}
  +st_n = {Con{Sx.Wasm.Value.i32{U32{n32}}, st_s} : List<&2, Sx.Wasm.Value>}
  +k_l = Nat.add(Sim.Sim.expr_steps(len), 2n)
  +k_s = Nat.add(Sim.Sim.expr_steps(src), 1n+k_l)
  +ktot = Nat.add(Sim.Sim.expr_steps(dst), 1n+k_s)
  +hrun = Sim.Sim.run_compose_next(Sim.Sim.expr_steps(dst), 1n+k_s, fx,
    Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(dst), t_wd), labels, 1n, stack, Sim.Sim.locals_of(regs)}, st,
    Ex.Wasm.Frame{t_wd, labels, 1n, Con{Sx.Wasm.Value.i64{vd}, stack}, Sim.Sim.locals_of(regs)}, st,
    Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
    Sim.Sim.expr_sim(dst, fx, t_wd, labels, 1n, stack, regs, mem, st, cp, max, bs, hm0, hp32, hag, hokd),
    Sim.Sim.run_step(k_s, fx,
      Ex.Wasm.Frame{t_wd, labels, 1n, Con{Sx.Wasm.Value.i64{vd}, stack}, Sim.Sim.locals_of(regs)}, st,
      Ex.Wasm.Frame{t_s, labels, 1n, st_d, Sim.Sim.locals_of(regs)}, st,
      Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
      Sim.Sim.step_wrap(fx, t_s, labels, 1n, vd, stack, Sim.Sim.locals_of(regs), st),
      Sim.Sim.run_compose_next(Sim.Sim.expr_steps(src), 1n+k_l, fx,
        Ex.Wasm.Frame{t_s, labels, 1n, st_d, Sim.Sim.locals_of(regs)}, st,
        Ex.Wasm.Frame{t_ws, labels, 1n, Con{Sx.Wasm.Value.i64{vs}, st_d}, Sim.Sim.locals_of(regs)}, st,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
        Sim.Sim.expr_sim(src, fx, t_ws, labels, 1n, st_d, regs, mem, st, cp, max, bs, hm0, hp32, hag, hoks),
        Sim.Sim.run_step(k_l, fx,
          Ex.Wasm.Frame{t_ws, labels, 1n, Con{Sx.Wasm.Value.i64{vs}, st_d}, Sim.Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{t_l, labels, 1n, st_s, Sim.Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
          Sim.Sim.step_wrap(fx, t_l, labels, 1n, vs, st_d, Sim.Sim.locals_of(regs), st),
          Sim.Sim.run_compose_next(Sim.Sim.expr_steps(len), 2n, fx,
            Ex.Wasm.Frame{t_l, labels, 1n, st_s, Sim.Sim.locals_of(regs)}, st,
            Ex.Wasm.Frame{t_wl, labels, 1n, Con{Sx.Wasm.Value.i64{vn}, st_s}, Sim.Sim.locals_of(regs)}, st,
            Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
            Sim.Sim.expr_sim(len, fx, t_wl, labels, 1n, st_s, regs, mem, st, cp, max, bs, hm0, hp32, hag, hokl),
            Sim.Sim.run_step(1n, fx,
              Ex.Wasm.Frame{t_wl, labels, 1n, Con{Sx.Wasm.Value.i64{vn}, st_s}, Sim.Sim.locals_of(regs)}, st,
              Ex.Wasm.Frame{t_mc, labels, 1n, st_n, Sim.Sim.locals_of(regs)}, st,
              Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
              Sim.Sim.step_wrap(fx, t_mc, labels, 1n, vn, st_s, Sim.Sim.locals_of(regs), st),
              Sim.Sim.run_step(0n, fx,
                Ex.Wasm.Frame{t_mc, labels, 1n, st_n, Sim.Sim.locals_of(regs)}, st,
                Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2,
                Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2},
                hstep_mc, {==})))))))
  +hag2_addr : Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Sm.Sem.addr32(vn, 0), mem, Sm.Sem.addr32(vd, 0), Sm.Sem.addr32(vs, 0)), bs2) =
    (%Equal.sym(Nat, Nat.add(Word.to_nat(32n, n32), 0n), Word.to_nat(32n, n32), Sim.Sim.nat_add_zero_r(Word.to_nat(32n, n32))) :
       Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(_, mem, Sm.Sem.addr32(vd, 0), Sm.Sem.addr32(vs, 0)), bs2);
     %Equal.sym(Nat, Nat.add(Word.to_nat(32n, d32), 0n), Word.to_nat(32n, d32), Sim.Sim.nat_add_zero_r(Word.to_nat(32n, d32))) :
       Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Word.to_nat(32n, n32), mem, _, Sm.Sem.addr32(vs, 0)), bs2);
     %Equal.sym(Nat, Nat.add(Word.to_nat(32n, s32), 0n), Word.to_nat(32n, s32), Sim.Sim.nat_add_zero_r(Word.to_nat(32n, s32))) :
       Sim.Sim.MemAgree(Sm.Sem.mem_copy.go(Word.to_nat(32n, n32), mem, Word.to_nat(32n, d32), _), bs2);
     hag2)
  +hs2 = CSim.store_ok_with_mem(st, mem, Sm.Sem.mem_copy.go(Sm.Sem.addr32(vn, 0), mem, Sm.Sem.addr32(vd, 0), Sm.Sem.addr32(vs, 0)),
    min_pages, cp, max, tables, bs, bs2, hm0, hmin, hp32, htab, hg3, hag2_addr)
  +hg3_eq = Equal.cong(List<&2, Sx.Wasm.Value>, Maybe<&2, Sx.Wasm.Value>, gs => Ex.Wasm.at(Sx.Wasm.Value, gs, 3),
    Ex.Wasm.Store.globals(st2), Ex.Wasm.Store.globals(st), Sim.Sim.store_globals_with_mem(st, 0, m2))
  %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.mem_copy{dst, src, len}), rest),
    Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(dst), t_wd), eassoc) :
    CSim.ContOut<fx, Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)},
      Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)},
      callers, st, cs0, Sm.Sem.mem_copy.go(Sm.Sem.addr32(vn, 0), mem, Sm.Sem.addr32(vd, 0), Sm.Sem.addr32(vs, 0)), min_pages, max, tables>
  CSim.ContOut.ok{ktot, st2, cs0,
    rem => n => Sim.Sim.run_to_call_next(ktot, rem, n, fx,
      Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(dst), t_wd), labels, 1n, stack, Sim.Sim.locals_of(regs)},
      callers, st, cs0, Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st2, hrun),
    hs2, hg3_eq}

def CSim.stmt_sim.mem_copy(
  +dst: Ir.Bir.Expr, +src: Ir.Bir.Expr, +len: Ir.Bir.Expr, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {Sim.Sim.expr_ok(dst, regs, mem, min_pages) &&
         (Sim.Sim.expr_ok(src, regs, mem, min_pages) &&
          (Sim.Sim.expr_ok(len, regs, mem, min_pages) &&
           (Mm.Wasm.Mem.fits(min_pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(dst, regs, mem)))),
              Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(len, regs, mem)))) &&
            (Mm.Wasm.Mem.fits(min_pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(src, regs, mem)))),
               Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(len, regs, mem)))) &&
             CSim.mem_copy_nonoverlap(
               Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(dst, regs, mem))),
               Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(src, regs, mem))),
               Word.to_nat(32n, Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(len, regs, mem)))))))) == True{} : Bool}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.mem_copy{dst, src, len}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, Sm.Bir.Step.cont{regs,
         Sm.Sem.mem_copy.go(Sm.Sem.addr32(Sm.Sem.eval_expr(len, regs, mem), 0), mem,
           Sm.Sem.addr32(Sm.Sem.eval_expr(dst, regs, mem), 0), Sm.Sem.addr32(Sm.Sem.eval_expr(src, regs, mem), 0))}):
  match hs0:
    case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, +htab, +hg3, +hag}:
      +d32 = Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(dst, regs, mem))
      +s32 = Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(src, regs, mem))
      +n32 = Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(len, regs, mem))
      +d64 = Sd.Word.pad(32n, 32n, d32)
      +s64 = Sd.Word.pad(32n, 32n, s32)
      +n64 = Sd.Word.pad(32n, 32n, n32)
      +b5 = CSim.mem_copy_nonoverlap(Word.to_nat(32n, d32), Word.to_nat(32n, s32), Word.to_nat(32n, n32))
      +b4 = Mm.Wasm.Mem.fits(min_pages, Mm.Wasm.Mem.wide(s64), n64)
      +b3 = Mm.Wasm.Mem.fits(min_pages, Mm.Wasm.Mem.wide(d64), n64)
      +b2 = Sim.Sim.expr_ok(len, regs, mem, min_pages)
      +b1 = Sim.Sim.expr_ok(src, regs, mem, min_pages)
      +b0 = Sim.Sim.expr_ok(dst, regs, mem, min_pages)
      +hokd = CSim.expr_ok_mono(dst, regs, mem, min_pages, cp, hmin, Sim.Sim.and_l(b0, b1 && (b2 && (b3 && (b4 && b5))), hok))
      +hr1 = Sim.Sim.and_r(b0, b1 && (b2 && (b3 && (b4 && b5))), hok)
      +hoks = CSim.expr_ok_mono(src, regs, mem, min_pages, cp, hmin, Sim.Sim.and_l(b1, b2 && (b3 && (b4 && b5)), hr1))
      +hr2 = Sim.Sim.and_r(b1, b2 && (b3 && (b4 && b5)), hr1)
      +hokl = CSim.expr_ok_mono(len, regs, mem, min_pages, cp, hmin, Sim.Sim.and_l(b2, b3 && (b4 && b5), hr2))
      +hr3 = Sim.Sim.and_r(b2, b3 && (b4 && b5), hr2)
      +hfd = CSim.mem_fits_mono(min_pages, cp, Mm.Wasm.Mem.wide(d64), n64, hmin, Sim.Sim.and_l(b3, b4 && b5, hr3))
      +hr4 = Sim.Sim.and_r(b3, b4 && b5, hr3)
      +hfs = CSim.mem_fits_mono(min_pages, cp, Mm.Wasm.Mem.wide(s64), n64, hmin, Sim.Sim.and_l(b4, b5, hr4))
      +hno = Sim.Sim.and_r(b4, b5, hr4)
      CSim.stmt_sim.mem_copy.of(dst, src, len, fx, rest, labels, stack, callers, regs, mem, st, cs0,
        min_pages, cp, max, tables, bs, hm0, hmin, hp32, htab, hg3, hag, hokd, hoks, hokl,
        CSim.step_mem_copy(fx, rest, labels, 1n, d32, s32, n32, stack, Sim.Sim.locals_of(regs), st, mem, cp, max, bs, hm0, hp32, hfd, hfs, hno, hag))

def CSim.stmt_sim.ret(
  +val: Ir.Bir.Expr, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {Sim.Sim.expr_ok(val, regs, mem, min_pages) == True{} : Bool}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.ret{val}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, Sm.Bir.Step.ret{Sm.Sem.eval_expr(val, regs, mem), mem}):
  match hs0:
    case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, +htab, +hg3, +hag}:
      +vv = Sm.Sem.eval_expr(val, regs, mem)
      +tail = {Con{Sx.Wasm.Instr.return{}, rest} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), [Sx.Wasm.Instr.return{}], rest)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.ret{val}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail), eassoc) :
        CSim.RetOut<fx, Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)}, callers, st, cs0, vv, mem, min_pages, max, tables>
      +f_ret = {Ex.Wasm.Frame{tail, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, stack}, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +hstep_ret : {Ex.Wasm.step(fx, f_ret, st) == Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{vv}], st} : Ex.Wasm.Step} =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.results(Con{Sx.Wasm.Value.i64{vv}, stack}, 1n),
          [Sx.Wasm.Value.i64{vv}], Sim.Sim.results_one(Sx.Wasm.Value.i64{vv}, stack)) :
          {Ex.Wasm.Step.done{_, st} == Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{vv}], st} : Ex.Wasm.Step}; {==})
      +hpre = Sim.Sim.expr_sim(val, fx, tail, labels, 1n, stack, regs, mem, st, cp, max, bs, hm0, hp32, hag,
        CSim.expr_ok_mono(val, regs, mem, min_pages, cp, hmin, hok))
      CSim.ret_out_prepend_call(Sim.Sim.expr_steps(val), fx,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        f_ret, callers, st, st, cs0, cs0, vv, mem, min_pages, max, tables,
        rem => n => Sim.Sim.run_to_call_next(Sim.Sim.expr_steps(val), rem, n, fx,
          Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(val), tail), labels, 1n, stack, Sim.Sim.locals_of(regs)},
          callers, st, cs0, f_ret, st, hpre),
        {==},
        CSim.RetOut.ok{1n, st, cs0,
          rem => n => CSim.step_to_call_done(rem, n, fx, f_ret, callers, st, cs0, [Sx.Wasm.Value.i64{vv}], st, hstep_ret),
          CSim.StoreOk.mk{cp, bs, hm0, hmin, hp32, htab, hg3, hag}, {==}})

def CSim.stmt_sim.halt(
  +status: U32, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.halt{status}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, Sm.Bir.Step.halt{status, mem}):
  +st2 = Ex.Wasm.Store.with_globals(st, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(st), 3, Sx.Wasm.Value.i32{status}))
  CSim.HaltOut.ok{4n, st2, cs0,
    rem => n => CSim.step_halt_call(rem, n, fx, status, rest, labels, stack, Sim.Sim.locals_of(regs), callers, st, cs0),
    CSim.store_ok_with_g3(st, mem, min_pages, max, tables, status, hs0),
    CSim.at_g3_with_g3(st, mem, min_pages, max, tables, status, hs0)}

def CSim.stmt_sim.call(
  +fn_idx: U32, +args: List<&2, Ir.Bir.Expr>, +dst: Nat, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +res: Sm.Bir.Step,
  hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.exprs_ok(args, regs, mem, min_pages) &&
         (Nat.is_lt(dst, List.length(&2, Word(64n), regs)) &&
          (Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) &&
           CSim.is_ret(res))) == True{} : Bool},
  hfok: CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, Sm.Sem.eval_exprs(args, regs, mem), st, res>
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call{fn_idx, args, dst}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, Sm.Sem.exec.call_done(dst, regs, res)):
  match hs0:
    case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, _, _, +hag}:
      +b0 = CSim.exprs_ok(args, regs, mem, min_pages)
      +b1 = Nat.is_lt(dst, List.length(&2, Word(64n), regs))
      +b2 = Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst)
      +b3 = CSim.is_ret(res)
      +hargs = CSim.exprs_ok_mono(args, regs, mem, min_pages, cp, hmin, Sim.Sim.and_l(b0, b1 && (b2 && b3), hok))
      +hr1 = Sim.Sim.and_r(b0, b1 && (b2 && b3), hok)
      +hlt = Sim.Sim.and_l(b1, b2 && b3, hr1)
      +hr2 = Sim.Sim.and_r(b1, b2 && b3, hr1)
      +heq = Sim.Sim.and_l(b2, b3, hr2)
      +hisret = Sim.Sim.and_r(b2, b3, hr2)
      +vs = Sm.Sem.eval_exprs(args, regs, mem)
      +tail_set = {Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest} : List<&2, Sx.Wasm.Instr>}
      +tail_call = {Con{Sx.Wasm.Instr.call{fn_idx}, tail_set} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args),
        [Sx.Wasm.Instr.call{fn_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}], rest)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call{fn_idx, args, dst}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), tail_call), eassoc) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
          Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0, Sm.Sem.exec.call_done(dst, regs, res))
      +f0 = {Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), tail_call), labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +st_args = List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vs)), stack)
      +f_call = {Ex.Wasm.Frame{tail_call, labels, 1n, st_args, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +hpre = CSim.exprs_sim(args, fx, tail_call, labels, 1n, stack, regs, mem, st, cp, max, bs, hm0, hp32, hag, hargs)
      CSim.stmt_match_prepend(CSim.exprs_steps(args), fx, rest, labels, stack, callers, min_pages, max, tables,
        f0, f_call, st, cs0, Sm.Sem.exec.call_done(dst, regs, res), hpre,
        CSim.dispatch_func_ret(fx, tables, min_pages, max, fn_idx, vs, rest, labels, stack, regs, dst, callers, st, cs0,
          f_call, res, hisret, hlt, heq, hfok,
          ty_idx => ls => body => ps => qs => hfn => hty => har => hres =>
            CSim.step_call_invoke(fx, fn_idx, ty_idx, ls, body, ps, qs, vs, tail_set, labels, 1n, stack, Sim.Sim.locals_of(regs), st, hfn, hty, har, hres)))

def CSim.stmt_sim.call_ref(
  +fn_ref: Ir.Bir.Expr, +type_idx: U32, +args: List<&2, Ir.Bir.Expr>, +dst: Nat, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +res: Sm.Bir.Step,
  hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.exprs_ok(args, regs, mem, min_pages) &&
         (Sim.Sim.expr_ok(fn_ref, regs, mem, min_pages) &&
          (Nat.is_lt(dst, List.length(&2, Word(64n), regs)) &&
           (Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) &&
            CSim.is_ret(res)))) == True{} : Bool},
  htok: CSim.TableCallOk<fx, tables, min_pages, max,
          U32{Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(fn_ref, regs, mem))}, type_idx, Sm.Sem.eval_exprs(args, regs, mem), st, res>
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, Sm.Sem.exec.call_done(dst, regs, res)):
  match hs0 htok:
    case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, +htab, _, +hag} CSim.TableCallOk.mk{+fn_idx, +htentry, hfok}:
      +b0 = CSim.exprs_ok(args, regs, mem, min_pages)
      +b1 = Sim.Sim.expr_ok(fn_ref, regs, mem, min_pages)
      +b2 = Nat.is_lt(dst, List.length(&2, Word(64n), regs))
      +b3 = Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst)
      +b4 = CSim.is_ret(res)
      +hargs = CSim.exprs_ok_mono(args, regs, mem, min_pages, cp, hmin, Sim.Sim.and_l(b0, b1 && (b2 && (b3 && b4)), hok))
      +hr1 = Sim.Sim.and_r(b0, b1 && (b2 && (b3 && b4)), hok)
      +href_ok = CSim.expr_ok_mono(fn_ref, regs, mem, min_pages, cp, hmin, Sim.Sim.and_l(b1, b2 && (b3 && b4), hr1))
      +hr2 = Sim.Sim.and_r(b1, b2 && (b3 && b4), hr1)
      +hlt = Sim.Sim.and_l(b2, b3 && b4, hr2)
      +hr3 = Sim.Sim.and_r(b2, b3 && b4, hr2)
      +heq = Sim.Sim.and_l(b3, b4, hr3)
      +hisret = Sim.Sim.and_r(b3, b4, hr3)
      +vs = Sm.Sem.eval_exprs(args, regs, mem)
      +vref = Sm.Sem.eval_expr(fn_ref, regs, mem)
      +idx32 = {U32{Sd.Word.low(32n, 32n, vref)} : U32}
      +wr = {Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}} : Sx.Wasm.Instr}
      +tail_set = {Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest} : List<&2, Sx.Wasm.Instr>}
      +tail_cr = {Con{Sx.Wasm.Instr.call_ref{type_idx}, tail_set} : List<&2, Sx.Wasm.Instr>}
      +tail_tg = {Con{Sx.Wasm.Instr.table_get{0}, tail_cr} : List<&2, Sx.Wasm.Instr>}
      +tail_wr = {Con{wr, tail_tg} : List<&2, Sx.Wasm.Instr>}
      +tail_ref = Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref), tail_wr)
      +raw_tail = {[wr, Sx.Wasm.Instr.table_get{0}, Sx.Wasm.Instr.call_ref{type_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}] : List<&2, Sx.Wasm.Instr>}
      +eassoc = Equal.trans(List<&2, Sx.Wasm.Instr>,
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args),
          Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref), raw_tail), rest)),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), tail_ref),
        Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref), raw_tail), rest),
        Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>, z => Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), z),
          Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref), raw_tail), rest),
          tail_ref, Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref), raw_tail, rest)))
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), tail_ref), eassoc) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
          Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0, Sm.Sem.exec.call_done(dst, regs, res))
      +st_args = List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vs)), stack)
      +f0 = {Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), tail_ref), labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +f_ref = {Ex.Wasm.Frame{tail_ref, labels, 1n, st_args, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +f_wr = {Ex.Wasm.Frame{tail_wr, labels, 1n, Con{Sx.Wasm.Value.i64{vref}, st_args}, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +f_tg = {Ex.Wasm.Frame{tail_tg, labels, 1n, Con{Sx.Wasm.Value.i32{idx32}, st_args}, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +f_cr = {Ex.Wasm.Frame{tail_cr, labels, 1n, Con{Sx.Wasm.Value.func{fn_idx}, st_args}, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +htentry_s : CSim.TableEntry<Ex.Wasm.Store.tables(st), idx32, fn_idx> =
        (%Equal.sym(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(st), tables, htab) : CSim.TableEntry<_, idx32, fn_idx>; htentry)
      +k_pre = Nat.add(CSim.exprs_steps(args), Nat.add(Sim.Sim.expr_steps(fn_ref), 2n))
      +hpre = Sim.Sim.run_compose_next(CSim.exprs_steps(args), Nat.add(Sim.Sim.expr_steps(fn_ref), 2n), fx,
        f0, st, f_ref, st, Ex.Wasm.Step.next{f_cr, st},
        CSim.exprs_sim(args, fx, tail_ref, labels, 1n, stack, regs, mem, st, cp, max, bs, hm0, hp32, hag, hargs),
        Sim.Sim.run_compose_next(Sim.Sim.expr_steps(fn_ref), 2n, fx,
          f_ref, st, f_wr, st, Ex.Wasm.Step.next{f_cr, st},
          Sim.Sim.expr_sim(fn_ref, fx, tail_wr, labels, 1n, st_args, regs, mem, st, cp, max, bs, hm0, hp32, hag, href_ok),
          Sim.Sim.run_step(1n, fx, f_wr, st, f_tg, st, Ex.Wasm.Step.next{f_cr, st},
            Sim.Sim.step_wrap(fx, tail_tg, labels, 1n, vref, st_args, Sim.Sim.locals_of(regs), st),
            Sim.Sim.run_step(0n, fx, f_tg, st, f_cr, st, Ex.Wasm.Step.next{f_cr, st},
              CSim.step_table_get0(fx, tail_cr, labels, 1n, idx32, fn_idx, st_args, Sim.Sim.locals_of(regs), st, htentry_s), {==}))))
      CSim.stmt_match_prepend(k_pre, fx, rest, labels, stack, callers, min_pages, max, tables,
        f0, f_cr, st, cs0, Sm.Sem.exec.call_done(dst, regs, res), hpre,
        CSim.dispatch_func_ret(fx, tables, min_pages, max, fn_idx, vs, rest, labels, stack, regs, dst, callers, st, cs0,
          f_cr, res, hisret, hlt, heq, hfok,
          ty_idx => ls => body => ps => qs => hfn => hty => har => hres =>
            CSim.step_call_ref_invoke(fx, type_idx, fn_idx, ty_idx, ls, body, ps, qs, vs, tail_set, labels, 1n, stack, Sim.Sim.locals_of(regs), st, hfn, hty, har, hres)))

# Main multi-frame statement simulation induction (`CSim.stmt_sim.go` & `CSim.stmt_sim`)
def CSim.stmt_sim.go(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~CCtx: Data,
  ~TCtx: Data,
  ~callee_spec: CCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+fn_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.is_ret_or_halt(on_call(fn_idx, args, mem)) == True{} : Bool} ->
    CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, on_call(fn_idx, args, mem)>,
  ~table_spec: TCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+idx:U32 -> @+ty_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.is_ret_or_halt(on_call_ref(idx, ty_idx, args, mem)) == True{} : Bool} ->
    CSim.TableCallOk<fx, tables, min_pages, max, idx, ty_idx, args, s0, on_call_ref(idx, ty_idx, args, mem)>,
  fuel: Nat, enter: Nat, s: Ir.Bir.Stmt,
  +cctx: CCtx, +tctx: TCtx, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.stmt_ok(~on_call, ~on_call_ref, fuel, s, regs, mem, min_pages) == True{} : Bool}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       CSim.stmt_frame(enter, s, rest, labels, stack, regs), st, cs0,
       CSim.exec(~on_call, ~on_call_ref, fuel, s, regs, mem)):
  match fuel enter s:
    case 0n _ _:
      Unit{}
    case 1n+(+f) 1n+0n Ir.Bir.Stmt.while{+cond, +body}:
      CSim.stmt_match_prepend(2n, fx, rest, labels, stack, callers, min_pages, max, tables,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.while{cond, body}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        CSim.stmt_frame(0n, Ir.Bir.Stmt.while{cond, body}, rest, labels, stack, regs), st, cs0,
        CSim.exec(~on_call, ~on_call_ref, 1n+f, Ir.Bir.Stmt.while{cond, body}, regs, mem),
        CSim.step_enter_while(fx, cond, body, rest, labels, stack, Sim.Sim.locals_of(regs), st),
        CSim.stmt_sim.go(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
          1n+f, 0n, Ir.Bir.Stmt.while{cond, body}, cctx, tctx, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hok))
    case 1n+(+f) 1n+(1n+e) Ir.Bir.Stmt.while{+cond, +body}:
      CSim.stmt_sim.go(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
        1n+f, 1n+e, Ir.Bir.Stmt.while{cond, body}, cctx, tctx, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)
    case 1n+0n 0n Ir.Bir.Stmt.while{_, _}:
      Unit{}
    case 1n+(1n+(+f1)) 0n Ir.Bir.Stmt.while{+cond, +body}:
      match hs0:
        case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, +htab, +hg3, +hag}:
          +vc = Sm.Sem.eval_expr(cond, regs, mem)
          +zc = Sd.Word.is_zero(64n, vc)
          +hokc = CSim.expr_ok_mono(cond, regs, mem, min_pages, cp, hmin,
            Sim.Sim.and_l(Sim.Sim.expr_ok(cond, regs, mem, min_pages),
              CSim.stmt_ok(~on_call, ~on_call_ref, 1n+f1,
                Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
                regs, mem, min_pages), hok))
          +hokb = Sim.Sim.and_r(Sim.Sim.expr_ok(cond, regs, mem, min_pages),
            CSim.stmt_ok(~on_call, ~on_call_ref, 1n+f1,
              Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
              regs, mem, min_pages), hok)
          +wl = CSim.while_labels(cond, body, rest, labels, stack)
          +tail_body = Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(body), [Sx.Wasm.Instr.br{0}])
          +tail_br = {Con{Sx.Wasm.Instr.br_if{1}, tail_body} : List<&2, Sx.Wasm.Instr>}
          +tail_eqz = {Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, tail_br} : List<&2, Sx.Wasm.Instr>}
          +hpre = Sim.Sim.run_compose_next(Sim.Sim.expr_steps(cond), 1n, fx,
            Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(cond), tail_eqz), wl, 1n, stack, Sim.Sim.locals_of(regs)}, st,
            Ex.Wasm.Frame{tail_eqz, wl, 1n, Con{Sx.Wasm.Value.i64{vc}, stack}, Sim.Sim.locals_of(regs)}, st,
            Ex.Wasm.Step.next{Ex.Wasm.Frame{tail_br, wl, 1n, Con{Ex.Wasm.bool(zc), stack}, Sim.Sim.locals_of(regs)}, st},
            Sim.Sim.expr_sim(cond, fx, tail_eqz, wl, 1n, stack, regs, mem, st, cp, max, bs, hm0, hp32, hag, hokc),
            Sim.Sim.run_step(0n, fx,
              Ex.Wasm.Frame{tail_eqz, wl, 1n, Con{Sx.Wasm.Value.i64{vc}, stack}, Sim.Sim.locals_of(regs)}, st,
              Ex.Wasm.Frame{tail_br, wl, 1n, Con{Ex.Wasm.bool(zc), stack}, Sim.Sim.locals_of(regs)}, st,
              Ex.Wasm.Step.next{Ex.Wasm.Frame{tail_br, wl, 1n, Con{Ex.Wasm.bool(zc), stack}, Sim.Sim.locals_of(regs)}, st},
              Sim.Sim.step_eqz_raw(fx, tail_br, wl, 1n, vc, stack, Sim.Sim.locals_of(regs), st), {==}))
          +res_seq = CSim.exec(~on_call, ~on_call_ref, 1n+f1, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, regs, mem)
          +eif = Equal.trans(Sm.Bir.Step,
            CSim.exec(~on_call, ~on_call_ref, 1n+f1,
              Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}), regs, mem),
            CSim.exec(~on_call, ~on_call_ref, 1n+f1,
              Bool.pick(Ir.Bir.Stmt, zc, Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}), regs, mem),
            Bool.pick(Sm.Bir.Step, zc, Sm.Bir.Step.cont{regs, mem}, res_seq),
            Equal.cong(Ir.Bir.Stmt, Sm.Bir.Step, s2 => CSim.exec(~on_call, ~on_call_ref, 1n+f1, s2, regs, mem),
              Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
              Bool.pick(Ir.Bir.Stmt, zc, Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}),
              Sim.Sim.exec_if_pick(zc, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{})),
            CSim.exec_pick_comm(~on_call, ~on_call_ref, 1n+f1, zc, Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, regs, mem))
          %Equal.sym(Sm.Bir.Step,
            CSim.exec(~on_call, ~on_call_ref, 1n+f1,
              Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}), regs, mem),
            Bool.pick(Sm.Bir.Step, zc, Sm.Bir.Step.cont{regs, mem}, res_seq), eif) :
            CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
              Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(cond), tail_eqz), wl, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0, _)
          +hs0_mk : CSim.StoreOk<st, mem, min_pages, max, tables> = CSim.StoreOk.mk{cp, bs, hm0, hmin, hp32, htab, hg3, hag}
          CSim.stmt_match_prepend(Nat.add(Sim.Sim.expr_steps(cond), 1n), fx, rest, labels, stack, callers, min_pages, max, tables,
            Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(cond), tail_eqz), wl, 1n, stack, Sim.Sim.locals_of(regs)},
            Ex.Wasm.Frame{tail_br, wl, 1n, Con{Ex.Wasm.bool(zc), stack}, Sim.Sim.locals_of(regs)},
            st, cs0, Bool.pick(Sm.Bir.Step, zc, Sm.Bir.Step.cont{regs, mem}, res_seq), hpre,
            CSim.stmt_while_iter(zc, fx, cond, body, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables,
              hs0_mk, vc, {==}, res_seq,
              hf =>
                +hseq_ok : {CSim.stmt_ok(~on_call, ~on_call_ref, 1n+f1, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, regs, mem, min_pages) == True{} : Bool} =
                  (%hf : {CSim.stmt_ok(~on_call, ~on_call_ref, 1n+f1,
                    Sm.Sem.exec.if(Bool.not(_), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}), regs, mem, min_pages) == True{} : Bool}; hokb)
                +hbody_ok = Sim.Sim.and_l(CSim.stmt_ok(~on_call, ~on_call_ref, f1, body, regs, mem, min_pages),
                  Sim.Sim.stmt_ok.seq(CSim.exec(~on_call, ~on_call_ref, f1, body, regs, mem),
                    r1 => m1 => CSim.stmt_ok(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, r1, m1, min_pages)), hseq_ok)
                +hnext_ok = Sim.Sim.and_r(CSim.stmt_ok(~on_call, ~on_call_ref, f1, body, regs, mem, min_pages),
                  Sim.Sim.stmt_ok.seq(CSim.exec(~on_call, ~on_call_ref, f1, body, regs, mem),
                    r1 => m1 => CSim.stmt_ok(~on_call, ~on_call_ref, f1, Ir.Bir.Stmt.while{cond, body}, r1, m1, min_pages)), hseq_ok)
                CSim.stmt_match_while_seq(~on_call, ~on_call_ref, f1, fx, cond, body, rest, labels, stack, callers, min_pages, max, tables,
                  Ex.Wasm.Frame{tail_body, wl, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0,
                  CSim.exec(~on_call, ~on_call_ref, f1, body, regs, mem), hnext_ok,
                  CSim.stmt_sim.go(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
                    f1, 1n, body, cctx, tctx, fx, [Sx.Wasm.Instr.br{0}], wl, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0_mk, hbody_ok),
                  regs1 => mem1 => s1 => cs1 => hs1 => hokw =>
                    CSim.stmt_sim.go(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
                      f1, 0n, Ir.Bir.Stmt.while{cond, body}, cctx, tctx, fx, rest, labels, stack, callers, regs1, mem1, s1, cs1, min_pages, max, tables, hs1, hokw))))
    case 1n+_ ent Ir.Bir.Stmt.nop{}:
      %Equal.sym(Ex.Wasm.Frame, CSim.stmt_frame(ent, Ir.Bir.Stmt.nop{}, rest, labels, stack, regs),
        Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)},
        CSim.stmt_frame_std(ent, Ir.Bir.Stmt.nop{}, rest, labels, stack, regs, {==})) :
        CSim.ContOut<fx, _, Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(regs)}, callers, st, cs0, mem, min_pages, max, tables>
      CSim.ContOut.ok{0n, st, cs0, rem => n => {==}, hs0, {==}}
    case 1n+(+f) ent Ir.Bir.Stmt.seq{+a, +b}:
      %Equal.sym(Ex.Wasm.Frame, CSim.stmt_frame(ent, Ir.Bir.Stmt.seq{a, b}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.seq{a, b}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        CSim.stmt_frame_std(ent, Ir.Bir.Stmt.seq{a, b}, rest, labels, stack, regs, {==})) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, _, st, cs0,
          CSim.exec(~on_call, ~on_call_ref, 1n+f, Ir.Bir.Stmt.seq{a, b}, regs, mem))
      +hoka = Sim.Sim.and_l(CSim.stmt_ok(~on_call, ~on_call_ref, f, a, regs, mem, min_pages),
        Sim.Sim.stmt_ok.seq(CSim.exec(~on_call, ~on_call_ref, f, a, regs, mem),
          r1 => m1 => CSim.stmt_ok(~on_call, ~on_call_ref, f, b, r1, m1, min_pages)), hok)
      +hokb = Sim.Sim.and_r(CSim.stmt_ok(~on_call, ~on_call_ref, f, a, regs, mem, min_pages),
        Sim.Sim.stmt_ok.seq(CSim.exec(~on_call, ~on_call_ref, f, a, regs, mem),
          r1 => m1 => CSim.stmt_ok(~on_call, ~on_call_ref, f, b, r1, m1, min_pages)), hok)
      +rest_a = Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(b), rest)
      +eassoc = Sim.Sim.append_assoc(Sx.Wasm.Instr, CSim.ast_stmt(a), CSim.ast_stmt(b), rest)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.seq{a, b}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(a), rest_a), eassoc) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
          Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0,
          CSim.exec(~on_call, ~on_call_ref, 1n+f, Ir.Bir.Stmt.seq{a, b}, regs, mem))
      CSim.stmt_match_seq(~on_call, ~on_call_ref, f, b, fx, rest, rest_a, labels, stack, callers, min_pages, max, tables,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(a), rest_a), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        st, cs0, CSim.exec(~on_call, ~on_call_ref, f, a, regs, mem), hokb,
        CSim.stmt_sim.go(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
          f, 1n, a, cctx, tctx, fx, rest_a, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hoka),
        regs1 => mem1 => s1 => cs1 => hs1 => hokb1 =>
          CSim.stmt_sim.go(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
            f, 1n, b, cctx, tctx, fx, rest, labels, stack, callers, regs1, mem1, s1, cs1, min_pages, max, tables, hs1, hokb1))
    case 1n+_ ent Ir.Bir.Stmt.set{+r, +val}:
      %Equal.sym(Ex.Wasm.Frame, CSim.stmt_frame(ent, Ir.Bir.Stmt.set{r, val}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.set{r, val}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        CSim.stmt_frame_std(ent, Ir.Bir.Stmt.set{r, val}, rest, labels, stack, regs, {==})) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, _, st, cs0,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, r, Sm.Sem.eval_expr(val, regs, mem)), mem})
      CSim.stmt_sim.set(r, val, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)
    case 1n+_ ent Ir.Bir.Stmt.store64{+addr, +off, +val}:
      %Equal.sym(Ex.Wasm.Frame, CSim.stmt_frame(ent, Ir.Bir.Stmt.store64{addr, off, val}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.store64{addr, off, val}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        CSim.stmt_frame_std(ent, Ir.Bir.Stmt.store64{addr, off, val}, rest, labels, stack, regs, {==})) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, _, st, cs0,
          Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off), Sm.Sem.eval_expr(val, regs, mem))})
      CSim.stmt_sim.store64(addr, off, val, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)
    case 1n+_ ent Ir.Bir.Stmt.store32{+addr, +off, +val}:
      %Equal.sym(Ex.Wasm.Frame, CSim.stmt_frame(ent, Ir.Bir.Stmt.store32{addr, off, val}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.store32{addr, off, val}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        CSim.stmt_frame_std(ent, Ir.Bir.Stmt.store32{addr, off, val}, rest, labels, stack, regs, {==})) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, _, st, cs0,
          Sm.Bir.Step.cont{regs, Sm.Sem.store32(mem, Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off), Sm.Sem.eval_expr(val, regs, mem))})
      CSim.stmt_sim.store32(addr, off, val, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)
    case 1n+_ ent Ir.Bir.Stmt.mem_copy{+dst, +src, +len}:
      %Equal.sym(Ex.Wasm.Frame, CSim.stmt_frame(ent, Ir.Bir.Stmt.mem_copy{dst, src, len}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.mem_copy{dst, src, len}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        CSim.stmt_frame_std(ent, Ir.Bir.Stmt.mem_copy{dst, src, len}, rest, labels, stack, regs, {==})) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, _, st, cs0,
          Sm.Bir.Step.cont{regs, Sm.Sem.mem_copy.go(Sm.Sem.addr32(Sm.Sem.eval_expr(len, regs, mem), 0), mem,
            Sm.Sem.addr32(Sm.Sem.eval_expr(dst, regs, mem), 0), Sm.Sem.addr32(Sm.Sem.eval_expr(src, regs, mem), 0))})
      CSim.stmt_sim.mem_copy(dst, src, len, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)
    case 1n+(+f) ent Ir.Bir.Stmt.if{+cond, +yes, +no}:
      match hs0:
        case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, +htab, +hg3, +hag}:
          %Equal.sym(Ex.Wasm.Frame, CSim.stmt_frame(ent, Ir.Bir.Stmt.if{cond, yes, no}, rest, labels, stack, regs),
            Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.if{cond, yes, no}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
            CSim.stmt_frame_std(ent, Ir.Bir.Stmt.if{cond, yes, no}, rest, labels, stack, regs, {==})) :
            CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, _, st, cs0,
              CSim.exec(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), yes, no), regs, mem))
          +vc = Sm.Sem.eval_expr(cond, regs, mem)
          +zc = Sd.Word.is_zero(64n, vc)
          +hokc = CSim.expr_ok_mono(cond, regs, mem, min_pages, cp, hmin,
            Sim.Sim.and_l(Sim.Sim.expr_ok(cond, regs, mem, min_pages),
              Sim.Sim.bool_eq(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), zc) &&
              CSim.stmt_ok(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem, min_pages), hok))
          +hok2 = Sim.Sim.and_r(Sim.Sim.expr_ok(cond, regs, mem, min_pages),
            Sim.Sim.bool_eq(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), zc) &&
            CSim.stmt_ok(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem, min_pages), hok)
          +hz = Sim.Sim.and_l(Sim.Sim.bool_eq(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), zc),
            CSim.stmt_ok(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem, min_pages), hok2)
          +hokb = Sim.Sim.and_r(Sim.Sim.bool_eq(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), zc),
            CSim.stmt_ok(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem, min_pages), hok2)
          +ez32 = Sim.Sim.bool_eq_true(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), zc, hz)
          +tail_if = {Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, CSim.ast_stmt(yes), CSim.ast_stmt(no)}, rest} : List<&2, Sx.Wasm.Instr>}
          +tail_w = {Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, tail_if} : List<&2, Sx.Wasm.Instr>}
          +eassoc = Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(cond),
            [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
             Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, CSim.ast_stmt(yes), CSim.ast_stmt(no)}], rest)
          +hpre = Sim.Sim.run_compose_next(Sim.Sim.expr_steps(cond), 1n, fx,
            Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(cond), tail_w), labels, 1n, stack, Sim.Sim.locals_of(regs)}, st,
            Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{vc}, stack}, Sim.Sim.locals_of(regs)}, st,
            Ex.Wasm.Step.next{Ex.Wasm.Frame{tail_if, labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.Sim.locals_of(regs)}, st},
            Sim.Sim.expr_sim(cond, fx, tail_w, labels, 1n, stack, regs, mem, st, cp, max, bs, hm0, hp32, hag, hokc),
            Sim.Sim.run_step(0n, fx,
              Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{vc}, stack}, Sim.Sim.locals_of(regs)}, st,
              Ex.Wasm.Frame{tail_if, labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.Sim.locals_of(regs)}, st,
              Ex.Wasm.Step.next{Ex.Wasm.Frame{tail_if, labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.Sim.locals_of(regs)}, st},
              Sim.Sim.step_wrap(fx, tail_if, labels, 1n, vc, stack, Sim.Sim.locals_of(regs), st), {==}))
          +lbl = {Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}} : Ex.Wasm.Label}
          +res_y = CSim.exec(~on_call, ~on_call_ref, f, yes, regs, mem)
          +res_n = CSim.exec(~on_call, ~on_call_ref, f, no, regs, mem)
          +eif = Equal.trans(Sm.Bir.Step,
            CSim.exec(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem),
            CSim.exec(~on_call, ~on_call_ref, f, Bool.pick(Ir.Bir.Stmt, zc, no, yes), regs, mem),
            Bool.pick(Sm.Bir.Step, zc, res_n, res_y),
            Equal.cong(Ir.Bir.Stmt, Sm.Bir.Step, s2 => CSim.exec(~on_call, ~on_call_ref, f, s2, regs, mem),
              Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), Bool.pick(Ir.Bir.Stmt, zc, no, yes), Sim.Sim.exec_if_pick(zc, yes, no)),
            CSim.exec_pick_comm(~on_call, ~on_call_ref, f, zc, no, yes, regs, mem))
          %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.if{cond, yes, no}), rest),
            Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(cond), tail_w), eassoc) :
            CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
              Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0,
              CSim.exec(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem))
          %Equal.sym(Sm.Bir.Step,
            CSim.exec(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem),
            Bool.pick(Sm.Bir.Step, zc, res_n, res_y), eif) :
            CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
              Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(cond), tail_w), labels, 1n, stack, Sim.Sim.locals_of(regs)}, st, cs0, _)
          +hs0_mk : CSim.StoreOk<st, mem, min_pages, max, tables> = CSim.StoreOk.mk{cp, bs, hm0, hmin, hp32, htab, hg3, hag}
          CSim.stmt_match_prepend(Nat.add(Sim.Sim.expr_steps(cond), 1n), fx, rest, labels, stack, callers, min_pages, max, tables,
            Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(cond), tail_w), labels, 1n, stack, Sim.Sim.locals_of(regs)},
            Ex.Wasm.Frame{tail_if, labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.Sim.locals_of(regs)},
            st, cs0, Bool.pick(Sm.Bir.Step, zc, res_n, res_y), hpre,
            CSim.stmt_if_branch(zc, fx, yes, no, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, vc, ez32, res_y, res_n,
              hf => CSim.stmt_sim.go(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
                f, 1n, yes, cctx, tctx, fx, Nil{}, Con{lbl, labels}, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0_mk,
                (%hf : {CSim.stmt_ok(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(Bool.not(_), yes, no), regs, mem, min_pages) == True{} : Bool}; hokb)),
              ht => CSim.stmt_sim.go(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
                f, 1n, no, cctx, tctx, fx, Nil{}, Con{lbl, labels}, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0_mk,
                (%ht : {CSim.stmt_ok(~on_call, ~on_call_ref, f, Sm.Sem.exec.if(Bool.not(_), yes, no), regs, mem, min_pages) == True{} : Bool}; hokb))))
    case 1n+_ ent Ir.Bir.Stmt.call{+fn_idx, +args, +dst}:
      %Equal.sym(Ex.Wasm.Frame, CSim.stmt_frame(ent, Ir.Bir.Stmt.call{fn_idx, args, dst}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call{fn_idx, args, dst}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        CSim.stmt_frame_std(ent, Ir.Bir.Stmt.call{fn_idx, args, dst}, rest, labels, stack, regs, {==})) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, _, st, cs0,
          Sm.Sem.exec.call_done(dst, regs, on_call(fn_idx, Sm.Sem.eval_exprs(args, regs, mem), mem)))
      +vs = Sm.Sem.eval_exprs(args, regs, mem)
      +hisret = Sim.Sim.and_r(Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst), CSim.is_ret(on_call(fn_idx, vs, mem)),
        Sim.Sim.and_r(Nat.is_lt(dst, List.length(&2, Word(64n), regs)),
          Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) && CSim.is_ret(on_call(fn_idx, vs, mem)),
          Sim.Sim.and_r(CSim.exprs_ok(args, regs, mem, min_pages),
            Nat.is_lt(dst, List.length(&2, Word(64n), regs)) && (Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) && CSim.is_ret(on_call(fn_idx, vs, mem))), hok)))
      CSim.stmt_sim.call(fn_idx, args, dst, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables,
        on_call(fn_idx, vs, mem), hs0, hok,
        callee_spec(cctx, fx, tables, min_pages, max, fn_idx, vs, mem, st, hs0,
          CSim.is_ret_implies_ret_or_halt(on_call(fn_idx, vs, mem), hisret)))
    case 1n+_ ent Ir.Bir.Stmt.call_ref{+fn_ref, +type_idx, +args, +dst}:
      %Equal.sym(Ex.Wasm.Frame, CSim.stmt_frame(ent, Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        CSim.stmt_frame_std(ent, Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}, rest, labels, stack, regs, {==})) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, _, st, cs0,
          Sm.Sem.exec.call_done(dst, regs, on_call_ref(U32{Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(fn_ref, regs, mem))}, type_idx, Sm.Sem.eval_exprs(args, regs, mem), mem)))
      +vs = Sm.Sem.eval_exprs(args, regs, mem)
      +idx32 = {U32{Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(fn_ref, regs, mem))} : U32}
      +res = on_call_ref(idx32, type_idx, vs, mem)
      +b0 = CSim.exprs_ok(args, regs, mem, min_pages)
      +b1 = Sim.Sim.expr_ok(fn_ref, regs, mem, min_pages)
      +b2 = Nat.is_lt(dst, List.length(&2, Word(64n), regs))
      +b3 = Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst)
      +b4 = CSim.is_ret(res)
      +hisret = Sim.Sim.and_r(b3, b4, Sim.Sim.and_r(b2, b3 && b4, Sim.Sim.and_r(b1, b2 && (b3 && b4), Sim.Sim.and_r(b0, b1 && (b2 && (b3 && b4)), hok))))
      CSim.stmt_sim.call_ref(fn_ref, type_idx, args, dst, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables,
        res, hs0, hok,
        table_spec(tctx, fx, tables, min_pages, max, idx32, type_idx, vs, mem, st, hs0,
          CSim.is_ret_implies_ret_or_halt(res, hisret)))
    case 1n+_ ent Ir.Bir.Stmt.ret{+val}:
      %Equal.sym(Ex.Wasm.Frame, CSim.stmt_frame(ent, Ir.Bir.Stmt.ret{val}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.ret{val}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        CSim.stmt_frame_std(ent, Ir.Bir.Stmt.ret{val}, rest, labels, stack, regs, {==})) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, _, st, cs0,
          Sm.Bir.Step.ret{Sm.Sem.eval_expr(val, regs, mem), mem})
      CSim.stmt_sim.ret(val, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)
    case 1n+_ ent Ir.Bir.Stmt.halt{+status}:
      %Equal.sym(Ex.Wasm.Frame, CSim.stmt_frame(ent, Ir.Bir.Stmt.halt{status}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.halt{status}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        CSim.stmt_frame_std(ent, Ir.Bir.Stmt.halt{status}, rest, labels, stack, regs, {==})) :
        CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables, _, st, cs0,
          Sm.Bir.Step.halt{status, mem})
      CSim.stmt_sim.halt(status, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0)
    case 1n+(+f) ent Ir.Bir.Stmt.switch{sc, arms, cnt, fb}:
      Sim.Sim.ft(CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
        CSim.stmt_frame(ent, Ir.Bir.Stmt.switch{sc, arms, cnt, fb}, rest, labels, stack, regs), st, cs0,
        CSim.exec(~on_call, ~on_call_ref, 1n+f, Ir.Bir.Stmt.switch{sc, arms, cnt, fb}, regs, mem)), hok)
    case 1n+(+f) ent Ir.Bir.Stmt.arm{bd, nx, dp}:
      Sim.Sim.ft(CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
        CSim.stmt_frame(ent, Ir.Bir.Stmt.arm{bd, nx, dp}, rest, labels, stack, regs), st, cs0,
        CSim.exec(~on_call, ~on_call_ref, 1n+f, Ir.Bir.Stmt.arm{bd, nx, dp}, regs, mem)), hok)

# Theorem 5: Full multi-frame `Wasm.call.go` statement simulation for ALL 12
# `Bir.Stmt` constructors (`nop`, `seq`, `set`, `store64`, `store32`, `mem_copy`,
# `if`, `while`, `call`, `call_ref`, `ret`, `halt`) under arbitrary `callers`.
def CSim.stmt_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~CCtx: Data,
  ~TCtx: Data,
  ~callee_spec: CCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+fn_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.is_ret_or_halt(on_call(fn_idx, args, mem)) == True{} : Bool} ->
    CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, on_call(fn_idx, args, mem)>,
  ~table_spec: TCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+idx:U32 -> @+ty_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.is_ret_or_halt(on_call_ref(idx, ty_idx, args, mem)) == True{} : Bool} ->
    CSim.TableCallOk<fx, tables, min_pages, max, idx, ty_idx, args, s0, on_call_ref(idx, ty_idx, args, mem)>,
  fuel: Nat, s: Ir.Bir.Stmt,
  +cctx: CCtx, +tctx: TCtx, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.stmt_ok(~on_call, ~on_call_ref, fuel, s, regs, mem, min_pages) == True{} : Bool}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(s), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, CSim.exec(~on_call, ~on_call_ref, fuel, s, regs, mem)):
  CSim.stmt_sim.go(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
    fuel, 1n, s, cctx, tctx, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)

# ==============================================================================
# 7. Public Top-Level Corollaries (`call_sim`, `sem_stmt_sim`, `sem_call_sim`,
#    Tail-Call Halt Propagation, Non-Tail Halt Step, & `Bir.Func` Callee Lifting)
# ==============================================================================

# Top-level (`callers == Nil{}`) execution outcome matching `Wasm.call.go(..., [f0], ...)`.
def CSim.CallOut(
  +fx: Ex.Wasm.Fixed, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>, res: Sm.Bir.Step
) -> Type:
  match res:
    case Sm.Bir.Step.ret{val, mem2}:
      CSim.RetOut<fx, f0, Nil{}, s0, cs0, val, mem2, min_pages, max, tables>
    case Sm.Bir.Step.halt{st, mem2}:
      CSim.HaltOut<fx, f0, Nil{}, s0, cs0, st, mem2, min_pages, max, tables>
    case _:
      Unit

def CSim.stmt_match_to_call_out(
  +fx: Ex.Wasm.Fixed, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>, res: Sm.Bir.Step,
  m: CSim.StmtMatch(fx, Nil{}, Nil{}, Nil{}, Nil{}, min_pages, max, tables, f0, s0, cs0, res)
) -> CSim.CallOut(fx, min_pages, max, tables, f0, s0, cs0, res):
  match res:
    case Sm.Bir.Step.ret{_, _}: m
    case Sm.Bir.Step.halt{_, _}: m
    case Sm.Bir.Step.cont{_, _}: Unit{}
    case Sm.Bir.Step.trap{}: Unit{}
    case Sm.Bir.Step.not_done{}: Unit{}

# Theorem 6: Top-level (`callers == Nil{}`) `Wasm.call.go` simulation for all 12
# `Bir.Stmt` constructors under `CSim.exec`, yielding `Wasm.Call.done` or `out_of_stack`.
def CSim.call_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~CCtx: Data,
  ~TCtx: Data,
  ~callee_spec: CCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+fn_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.is_ret_or_halt(on_call(fn_idx, args, mem)) == True{} : Bool} ->
    CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, on_call(fn_idx, args, mem)>,
  ~table_spec: TCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+idx:U32 -> @+ty_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.is_ret_or_halt(on_call_ref(idx, ty_idx, args, mem)) == True{} : Bool} ->
    CSim.TableCallOk<fx, tables, min_pages, max, idx, ty_idx, args, s0, on_call_ref(idx, ty_idx, args, mem)>,
  +fuel: Nat, +s: Ir.Bir.Stmt,
  +cctx: CCtx, +tctx: TCtx, +fx: Ex.Wasm.Fixed,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.stmt_ok(~on_call, ~on_call_ref, fuel, s, regs, mem, min_pages) == True{} : Bool}
) -> CSim.CallOut(fx, min_pages, max, tables,
       Ex.Wasm.Frame{CSim.ast_stmt(s), Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, cs0,
       CSim.exec(~on_call, ~on_call_ref, fuel, s, regs, mem)):
  m = CSim.stmt_sim(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
    fuel, s, cctx, tctx, fx, Nil{}, Nil{}, Nil{}, Nil{}, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)
  CSim.stmt_match_to_call_out(fx, min_pages, max, tables,
    Ex.Wasm.Frame{CSim.ast_stmt(s), Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, cs0,
    CSim.exec(~on_call, ~on_call_ref, fuel, s, regs, mem),
    (%Sim.Sim.append_nil_r(Sx.Wasm.Instr, CSim.ast_stmt(s)) :
       CSim.StmtMatch(fx, Nil{}, Nil{}, Nil{}, Nil{}, min_pages, max, tables,
         Ex.Wasm.Frame{_, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, cs0,
         CSim.exec(~on_call, ~on_call_ref, fuel, s, regs, mem)); m))

# Theorem 7a: Direct multi-frame `Wasm.call.go` statement simulation directly
# against `Sm.Sem.exec` for all 11 `call_ref`-free Bir statements (including `call` & `mem_copy`).
def CSim.sem_stmt_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~CCtx: Data,
  ~callee_spec: CCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+fn_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.is_ret_or_halt(on_call(fn_idx, args, mem)) == True{} : Bool} ->
    CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, on_call(fn_idx, args, mem)>,
  +fuel: Nat, +s: Ir.Bir.Stmt,
  +cctx: CCtx, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hncr: {CSim.no_call_ref(s) == True{} : Bool},
  +hok: {CSim.stmt_ok(~on_call, ~CSim.no_ref_oracle, fuel, s, regs, mem, min_pages) == True{} : Bool}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(s), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, Sm.Sem.exec(~on_call, fuel, s, regs, mem)):
  %CSim.exec_eq_sem(~on_call, ~CSim.no_ref_oracle, fuel, s, regs, mem, hncr) :
    CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
      Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(s), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
      st, cs0, _)
  CSim.stmt_sim(~on_call, ~CSim.no_ref_oracle, ~CCtx, ~Unit, ~callee_spec, ~CSim.no_table_spec,
    fuel, s, cctx, Unit{}, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)

# Theorem 7b: Top-level (`callers == Nil{}`) `Wasm.call.go` simulation directly against `Sm.Sem.exec`.
def CSim.sem_call_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~CCtx: Data,
  ~callee_spec: CCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+fn_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.is_ret_or_halt(on_call(fn_idx, args, mem)) == True{} : Bool} ->
    CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, on_call(fn_idx, args, mem)>,
  +fuel: Nat, +s: Ir.Bir.Stmt,
  +cctx: CCtx, +fx: Ex.Wasm.Fixed,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hncr: {CSim.no_call_ref(s) == True{} : Bool},
  +hok: {CSim.stmt_ok(~on_call, ~CSim.no_ref_oracle, fuel, s, regs, mem, min_pages) == True{} : Bool}
) -> CSim.CallOut(fx, min_pages, max, tables,
       Ex.Wasm.Frame{CSim.ast_stmt(s), Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, cs0,
       Sm.Sem.exec(~on_call, fuel, s, regs, mem)):
  %CSim.exec_eq_sem(~on_call, ~CSim.no_ref_oracle, fuel, s, regs, mem, hncr) :
    CSim.CallOut(fx, min_pages, max, tables,
      Ex.Wasm.Frame{CSim.ast_stmt(s), Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, cs0, _)
  CSim.call_sim(~on_call, ~CSim.no_ref_oracle, ~CCtx, ~Unit, ~callee_spec, ~CSim.no_table_spec,
    fuel, s, cctx, Unit{}, fx, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)

# Theorem 8a: Exact non-tail callee halt continuation for `Bir.Stmt.call{fn_idx, args, dst}`.
def CSim.call_callee_halt_step(
  +fn_idx: U32, +args: List<&2, Ir.Bir.Expr>, +dst: Nat,
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +status: U32, +mem2: List<&2, Word(8n)>,
  hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hargs_ok: {CSim.exprs_ok(args, regs, mem, min_pages) == True{} : Bool},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +heq: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  hfok: CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, Sm.Sem.eval_exprs(args, regs, mem), st, Sm.Bir.Step.halt{status, mem2}>
) -> CSim.HaltContOut<fx,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call{fn_idx, args, dst}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, Word.zero(64n)))},
       callers, st, cs0, status, mem2, min_pages, max, tables>:
  match hs0 hfok:
    case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, _, _, +hag} CSim.FuncCallOk.mk{+ty_idx, +ls, +body, +ps, +qs, +hfn, +hty, +har, +hres, hexec}:
      +vs = Sm.Sem.eval_exprs(args, regs, mem)
      +tail_set = {Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest} : List<&2, Sx.Wasm.Instr>}
      +tail_call = {Con{Sx.Wasm.Instr.call{fn_idx}, tail_set} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args),
        [Sx.Wasm.Instr.call{fn_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}], rest)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call{fn_idx, args, dst}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), tail_call), eassoc) :
        CSim.HaltContOut<fx, Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)},
          Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, Word.zero(64n)))},
          callers, st, cs0, status, mem2, min_pages, max, tables>
      +f0 = {Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), tail_call), labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +st_args = List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vs)), stack)
      +f_call = {Ex.Wasm.Frame{tail_call, labels, 1n, st_args, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +callee = {Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vs), Ex.Wasm.defaults(ls))} : Ex.Wasm.Frame}
      +caller = {Ex.Wasm.Frame{tail_set, labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +hpre = CSim.exprs_sim(args, fx, tail_call, labels, 1n, stack, regs, mem, st, cp, max, bs, hm0, hp32, hag,
        CSim.exprs_ok_mono(args, regs, mem, min_pages, cp, hmin, hargs_ok))
      +hstep_call = CSim.step_call_invoke(fx, fn_idx, ty_idx, ls, body, ps, qs, vs, tail_set, labels, 1n, stack, Sim.Sim.locals_of(regs), st, hfn, hty, har, hres)
      CSim.halt_cont_out_prepend_call(CSim.exprs_steps(args), fx, f0, f_call,
        Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, Word.zero(64n)))},
        callers, st, st, cs0, cs0, status, mem2, min_pages, max, tables,
        rem => n => Sim.Sim.run_to_call_next(CSim.exprs_steps(args), rem, n, fx, f0, callers, st, cs0, f_call, st, hpre),
        CSim.dispatch_call_halt.go(Wm.Wasm.grants.call(cs0, 2n+List.length(&2, Ex.Wasm.Frame, callers)),
          fx, f_call, callee, rest, labels, stack, regs, dst, callers, st, cs0, status, mem2, min_pages, max, tables,
          {==}, hlt, heq, hstep_call, hexec(Con{caller, callers}, List.drop(&2, Nat, cs0, 1n))))

# Theorem 8b: Exact non-tail callee halt continuation for `Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}`.
def CSim.call_ref_callee_halt_step(
  +fn_ref: Ir.Bir.Expr, +type_idx: U32, +args: List<&2, Ir.Bir.Expr>, +dst: Nat,
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +status: U32, +mem2: List<&2, Word(8n)>,
  hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hargs_ok: {CSim.exprs_ok(args, regs, mem, min_pages) == True{} : Bool},
  +href_ok: {Sim.Sim.expr_ok(fn_ref, regs, mem, min_pages) == True{} : Bool},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +heq: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  htok: CSim.TableCallOk<fx, tables, min_pages, max,
          U32{Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(fn_ref, regs, mem))}, type_idx, Sm.Sem.eval_exprs(args, regs, mem), st, Sm.Bir.Step.halt{status, mem2}>
) -> CSim.HaltContOut<fx,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, Word.zero(64n)))},
       callers, st, cs0, status, mem2, min_pages, max, tables>:
  match hs0 htok:
    case CSim.StoreOk.mk{+cp, +bs, +hm0, +hmin, +hp32, +htab, _, +hag} CSim.TableCallOk.mk{+fn_idx, +htentry, CSim.FuncCallOk.mk{+ty_idx, +ls, +body, +ps, +qs, +hfn, +hty, +har, +hres, hexec}}:
      +vs = Sm.Sem.eval_exprs(args, regs, mem)
      +vref = Sm.Sem.eval_expr(fn_ref, regs, mem)
      +idx32 = {U32{Sd.Word.low(32n, 32n, vref)} : U32}
      +wr = {Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}} : Sx.Wasm.Instr}
      +tail_set = {Con{Sx.Wasm.Instr.local_set{U32.from_nat(dst)}, rest} : List<&2, Sx.Wasm.Instr>}
      +tail_cr = {Con{Sx.Wasm.Instr.call_ref{type_idx}, tail_set} : List<&2, Sx.Wasm.Instr>}
      +tail_tg = {Con{Sx.Wasm.Instr.table_get{0}, tail_cr} : List<&2, Sx.Wasm.Instr>}
      +tail_wr = {Con{wr, tail_tg} : List<&2, Sx.Wasm.Instr>}
      +tail_ref = Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref), tail_wr)
      +raw_tail = {[wr, Sx.Wasm.Instr.table_get{0}, Sx.Wasm.Instr.call_ref{type_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}] : List<&2, Sx.Wasm.Instr>}
      +eassoc = Equal.trans(List<&2, Sx.Wasm.Instr>,
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args),
          Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref), raw_tail), rest)),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), tail_ref),
        Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref), raw_tail), rest),
        Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>, z => Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), z),
          Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref), raw_tail), rest),
          tail_ref, Sim.Sim.append_assoc(Sx.Wasm.Instr, Sim.Sim.ast_expr(fn_ref), raw_tail, rest)))
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), tail_ref), eassoc) :
        CSim.HaltContOut<fx, Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)},
          Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, Word.zero(64n)))},
          callers, st, cs0, status, mem2, min_pages, max, tables>
      +st_args = List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vs)), stack)
      +f0 = {Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, Sim.Sim.ast_exprs(args), tail_ref), labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +f_ref = {Ex.Wasm.Frame{tail_ref, labels, 1n, st_args, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +f_wr = {Ex.Wasm.Frame{tail_wr, labels, 1n, Con{Sx.Wasm.Value.i64{vref}, st_args}, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +f_tg = {Ex.Wasm.Frame{tail_tg, labels, 1n, Con{Sx.Wasm.Value.i32{idx32}, st_args}, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +f_cr = {Ex.Wasm.Frame{tail_cr, labels, 1n, Con{Sx.Wasm.Value.func{fn_idx}, st_args}, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +callee = {Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(vs), Ex.Wasm.defaults(ls))} : Ex.Wasm.Frame}
      +caller = {Ex.Wasm.Frame{tail_set, labels, 1n, stack, Sim.Sim.locals_of(regs)} : Ex.Wasm.Frame}
      +htentry_s : CSim.TableEntry<Ex.Wasm.Store.tables(st), idx32, fn_idx> =
        (%Equal.sym(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(st), tables, htab) : CSim.TableEntry<_, idx32, fn_idx>; htentry)
      +k_pre = Nat.add(CSim.exprs_steps(args), Nat.add(Sim.Sim.expr_steps(fn_ref), 2n))
      +hpre = Sim.Sim.run_compose_next(CSim.exprs_steps(args), Nat.add(Sim.Sim.expr_steps(fn_ref), 2n), fx,
        f0, st, f_ref, st, Ex.Wasm.Step.next{f_cr, st},
        CSim.exprs_sim(args, fx, tail_ref, labels, 1n, stack, regs, mem, st, cp, max, bs, hm0, hp32, hag,
          CSim.exprs_ok_mono(args, regs, mem, min_pages, cp, hmin, hargs_ok)),
        Sim.Sim.run_compose_next(Sim.Sim.expr_steps(fn_ref), 2n, fx,
          f_ref, st, f_wr, st, Ex.Wasm.Step.next{f_cr, st},
          Sim.Sim.expr_sim(fn_ref, fx, tail_wr, labels, 1n, st_args, regs, mem, st, cp, max, bs, hm0, hp32, hag,
            CSim.expr_ok_mono(fn_ref, regs, mem, min_pages, cp, hmin, href_ok)),
          Sim.Sim.run_step(1n, fx, f_wr, st, f_tg, st, Ex.Wasm.Step.next{f_cr, st},
            Sim.Sim.step_wrap(fx, tail_tg, labels, 1n, vref, st_args, Sim.Sim.locals_of(regs), st),
            Sim.Sim.run_step(0n, fx, f_tg, st, f_cr, st, Ex.Wasm.Step.next{f_cr, st},
              CSim.step_table_get0(fx, tail_cr, labels, 1n, idx32, fn_idx, st_args, Sim.Sim.locals_of(regs), st, htentry_s), {==}))))
      +hstep_cr = CSim.step_call_ref_invoke(fx, type_idx, fn_idx, ty_idx, ls, body, ps, qs, vs, tail_set, labels, 1n, stack, Sim.Sim.locals_of(regs), st, hfn, hty, har, hres)
      CSim.halt_cont_out_prepend_call(k_pre, fx, f0, f_cr,
        Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, Word.zero(64n)))},
        callers, st, st, cs0, cs0, status, mem2, min_pages, max, tables,
        rem => n => Sim.Sim.run_to_call_next(k_pre, rem, n, fx, f0, callers, st, cs0, f_cr, st, hpre),
        CSim.dispatch_call_halt.go(Wm.Wasm.grants.call(cs0, 2n+List.length(&2, Ex.Wasm.Frame, callers)),
          fx, f_cr, callee, rest, labels, stack, regs, dst, callers, st, cs0, status, mem2, min_pages, max, tables,
          {==}, hlt, heq, hstep_cr, hexec(Con{caller, callers}, List.drop(&2, Nat, cs0, 1n))))

# Helpers for tail-return propagation (`local.get dst; return` after `call`/`call_ref`)
def CSim.len_reg_set(regs: List<&2, Word(64n)>, r: Nat, +v: Word(64n),
  hlt: {Nat.is_lt(r, List.length(&2, Word(64n), regs)) == True{} : Bool}
) -> {List.length(&2, Word(64n), Sm.Sem.reg_set(regs, r, v)) == List.length(&2, Word(64n), regs) : Nat}:
  match regs r:
    case Nil{} 0n: Sim.Sim.ft({1n == 0n : Nat}, hlt)
    case Nil{} 1n+j: Sim.Sim.ft({List.length(&2, Word(64n), Sm.Sem.reg_set(Nil{}, 1n+j, v)) == 0n : Nat}, hlt)
    case Con{_, _} 0n: {==}
    case Con{_, t} 1n+j:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Word(64n), Sm.Sem.reg_set(t, j, v)), List.length(&2, Word(64n), t),
        CSim.len_reg_set(t, j, v, hlt))

def CSim.reg_get_set_same(regs: List<&2, Word(64n)>, r: Nat, +v: Word(64n),
  hlt: {Nat.is_lt(r, List.length(&2, Word(64n), regs)) == True{} : Bool}
) -> {Sm.Sem.reg_get(Sm.Sem.reg_set(regs, r, v), r) == v : Word(64n)}:
  match regs r:
    case Nil{} 0n: Sim.Sim.ft({v == v : Word(64n)}, hlt)
    case Nil{} 1n+j: Sim.Sim.ft({Sm.Sem.reg_get(Sm.Sem.reg_set(Nil{}, 1n+j, v), 1n+j) == v : Word(64n)}, hlt)
    case Con{_, _} 0n: {==}
    case Con{_, t} 1n+j: CSim.reg_get_set_same(t, j, v, hlt)

def CSim.step_local_get_ret(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>, +regs: List<&2, Word(64n)>, +dst: Nat, +val: Word(64n),
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +rem: Nat, +n: Nat,
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +heq: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool}
) -> {Wm.Wasm.call.go(Nat.add(2n, rem), n, fx,
        Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.return{}, rest}},
          labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, val))}, callers}, s, cs) ==
      CSim.call_after_return(rem, Nat.add(2n, n), fx, [Sx.Wasm.Value.i64{val}], callers, s, cs) : Wm.Wasm.Call}:
  +regs2 = Sm.Sem.reg_set(regs, dst, val)
  +hlt2 : {Nat.is_lt(dst, List.length(&2, Word(64n), regs2)) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Word(64n), regs2), List.length(&2, Word(64n), regs), CSim.len_reg_set(regs, dst, val, hlt)) :
       {Nat.is_lt(dst, _) == True{} : Bool}; hlt)
  +hat = Equal.trans(Maybe<&2, Sx.Wasm.Value>,
    Ex.Wasm.at(Sx.Wasm.Value, Sim.Sim.locals_of(regs2), U32.from_nat(dst)),
    Some{Sx.Wasm.Value.i64{Sm.Sem.reg_get(regs2, dst)}}, Some{Sx.Wasm.Value.i64{val}},
    Sim.Sim.reg_get_ok(regs2, dst, hlt2, heq),
    Equal.cong(Word(64n), Maybe<&2, Sx.Wasm.Value>, w => Some{Sx.Wasm.Value.i64{w}},
      Sm.Sem.reg_get(regs2, dst), val, CSim.reg_get_set_same(regs, dst, val, hlt)))
  +f_get = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.return{}, rest}},
    labels, 1n, stack, Sim.Sim.locals_of(regs2)} : Ex.Wasm.Frame}
  +f_ret = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return{}, rest}, labels, 1n, Con{Sx.Wasm.Value.i64{val}, stack}, Sim.Sim.locals_of(regs2)} : Ex.Wasm.Frame}
  +hget : {Ex.Wasm.step(fx, f_get, s) == Ex.Wasm.Step.next{f_ret, s} : Ex.Wasm.Step} =
    (%Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, Sim.Sim.locals_of(regs2), U32.from_nat(dst)),
       Some{Sx.Wasm.Value.i64{val}}, hat) :
       {Ex.Wasm.Step.next{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return{}, rest}, labels, 1n,
          Con{Maybe.default(&2, Sx.Wasm.Value, _, Sx.Wasm.Value.i32{0}), stack}, Sim.Sim.locals_of(regs2)}, s} ==
        Ex.Wasm.Step.next{f_ret, s} : Ex.Wasm.Step}; {==})
  +hret : {Ex.Wasm.step(fx, f_ret, s) == Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{val}], s} : Ex.Wasm.Step} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.results(Con{Sx.Wasm.Value.i64{val}, stack}, 1n),
       [Sx.Wasm.Value.i64{val}], Sim.Sim.results_one(Sx.Wasm.Value.i64{val}, stack)) :
       {Ex.Wasm.Step.done{_, s} == Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{val}], s} : Ex.Wasm.Step}; {==})
  Equal.trans(Wm.Wasm.Call,
    Wm.Wasm.call.go(Nat.add(2n, rem), n, fx, Con{f_get, callers}, s, cs),
    Wm.Wasm.call.go(1n+rem, 1n+n, fx, Con{f_ret, callers}, s, cs),
    CSim.call_after_return(rem, Nat.add(2n, n), fx, [Sx.Wasm.Value.i64{val}], callers, s, cs),
    CSim.step_to_call_next(1n+rem, n, fx, f_get, callers, s, cs, f_ret, s, hget),
    CSim.step_to_call_done(rem, 1n+n, fx, f_ret, callers, s, cs, [Sx.Wasm.Value.i64{val}], s, hret))

def CSim.cont_to_tail_ret(
  +fx: Ex.Wasm.Fixed, +f0: Ex.Wasm.Frame, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>, +regs: List<&2, Word(64n)>, +dst: Nat,
  +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>, +val: Word(64n), +mem2: List<&2, Word(8n)>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +heq: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  c: CSim.ContOut<fx, f0,
       Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.return{}, rest}},
         labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, val))},
       callers, s0, cs0, mem2, min_pages, max, tables>
) -> CSim.RetOut<fx, f0, callers, s0, cs0, val, mem2, min_pages, max, tables>:
  match c:
    case CSim.ContOut.ok{+k1, +s2, +cs2, hc1, hs2, +hg2}:
      +f_get = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.return{}, rest}},
        labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, val))} : Ex.Wasm.Frame}
      CSim.ret_out_prepend_call(k1, fx, f0, f_get, callers, s0, s2, cs0, cs2, val, mem2, min_pages, max, tables, hc1, hg2,
        CSim.RetOut.ok{2n, s2, cs2,
          rem => n => CSim.step_local_get_ret(fx, rest, labels, stack, callers, regs, dst, val, s2, cs2, rem, n, hlt, heq),
          hs2, {==}})
    case CSim.ContOut.oos{+k1, +s2, +cs2, hc1}:
      CSim.RetOut.oos{k1, s2, cs2, hc1}

def CSim.halt_cont_to_tail_halt(
  +fx: Ex.Wasm.Fixed, +f0: Ex.Wasm.Frame, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>, +regs: List<&2, Word(64n)>, +dst: Nat,
  +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>, +status: U32, +mem2: List<&2, Word(8n)>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +heq: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  c: CSim.HaltContOut<fx, f0,
       Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.return{}, rest}},
         labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, Word.zero(64n)))},
       callers, s0, cs0, status, mem2, min_pages, max, tables>
) -> CSim.HaltOut<fx, f0, callers, s0, cs0, status, mem2, min_pages, max, tables>:
  match c:
    case CSim.HaltContOut.ok{+k1, +s2, +cs2, hc1, hs2, +hg2}:
      +f_get = {Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.return{}, rest}},
        labels, 1n, stack, Sim.Sim.locals_of(Sm.Sem.reg_set(regs, dst, Word.zero(64n)))} : Ex.Wasm.Frame}
      CSim.halt_out_prepend_call(k1, fx, f0, f_get, callers, s0, s2, cs0, cs2, status, mem2, min_pages, max, tables, hc1,
        CSim.HaltOut.ok{2n, s2, cs2,
          rem => n => CSim.step_local_get_ret(fx, rest, labels, stack, callers, regs, dst, Word.zero(64n), s2, cs2, rem, n, hlt, heq),
          hs2, hg2})
    case CSim.HaltContOut.oos{+k1, +s2, +cs2, hc1}:
      CSim.HaltOut.oos{k1, s2, cs2, hc1}

# Theorem 9a: Tail-return `Bir.Stmt.seq{Bir.Stmt.call{fn_idx, args, dst}, Bir.Stmt.ret{Bir.Expr.get{dst}}}`
# handles BOTH callee `ret{val, mem2}` AND callee `halt{st, mem2}` propagation AND `out_of_stack`!
def CSim.call_tail_sim(
  +fn_idx: U32, +args: List<&2, Ir.Bir.Expr>, +dst: Nat,
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  res: Sm.Bir.Step,
  hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hargs_ok: {CSim.exprs_ok(args, regs, mem, min_pages) == True{} : Bool},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +heq: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  hfok: CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, Sm.Sem.eval_exprs(args, regs, mem), st, res>
) -> CSim.CalleeOut(fx,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr,
         CSim.ast_stmt(Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call{fn_idx, args, dst}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}}), rest),
         labels, 1n, stack, Sim.Sim.locals_of(regs)},
       callers, st, cs0, min_pages, max, tables, res):
  match res:
    case Sm.Bir.Step.ret{+val, +mem2}:
      +rest_c = {Con{Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.return{}, rest}} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Sim.Sim.append_assoc(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call{fn_idx, args, dst}),
        [Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Sx.Wasm.Instr.return{}], rest)
      +hok_c : {CSim.exprs_ok(args, regs, mem, min_pages) && (Nat.is_lt(dst, List.length(&2, Word(64n), regs)) && (Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) && CSim.is_ret(Sm.Bir.Step.ret{val, mem2}))) == True{} : Bool} =
        (%Equal.sym(Bool, CSim.exprs_ok(args, regs, mem, min_pages), True{}, hargs_ok) :
           {Bool.and(_, Bool.and(Nat.is_lt(dst, List.length(&2, Word(64n), regs)), Bool.and(Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst), True{}))) == True{} : Bool};
         %Equal.sym(Bool, Nat.is_lt(dst, List.length(&2, Word(64n), regs)), True{}, hlt) :
           {Bool.and(_, Bool.and(Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst), True{})) == True{} : Bool};
         %Equal.sym(Bool, Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst), True{}, heq) :
           {Bool.and(_, True{}) == True{} : Bool}; {==})
      %Equal.sym(List<&2, Sx.Wasm.Instr>,
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call{fn_idx, args, dst}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call{fn_idx, args, dst}), rest_c), eassoc) :
        CSim.RetOut<fx, Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)}, callers, st, cs0, val, mem2, min_pages, max, tables>
      CSim.cont_to_tail_ret(fx,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call{fn_idx, args, dst}), rest_c), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        rest, labels, stack, callers, regs, dst, st, cs0, val, mem2, min_pages, max, tables, hlt, heq,
        CSim.stmt_sim.call(fn_idx, args, dst, fx, rest_c, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables,
          Sm.Bir.Step.ret{val, mem2}, hs0, hok_c, hfok))
    case Sm.Bir.Step.halt{+status, +mem2}:
      +rest_c = {Con{Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.return{}, rest}} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Sim.Sim.append_assoc(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call{fn_idx, args, dst}),
        [Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Sx.Wasm.Instr.return{}], rest)
      %Equal.sym(List<&2, Sx.Wasm.Instr>,
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call{fn_idx, args, dst}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call{fn_idx, args, dst}), rest_c), eassoc) :
        CSim.HaltOut<fx, Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)}, callers, st, cs0, status, mem2, min_pages, max, tables>
      CSim.halt_cont_to_tail_halt(fx,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call{fn_idx, args, dst}), rest_c), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        rest, labels, stack, callers, regs, dst, st, cs0, status, mem2, min_pages, max, tables, hlt, heq,
        CSim.call_callee_halt_step(fn_idx, args, dst, fx, rest_c, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables,
          status, mem2, hs0, hargs_ok, hlt, heq, hfok))
    case Sm.Bir.Step.cont{_, _}: Unit{}
    case Sm.Bir.Step.trap{}: Unit{}
    case Sm.Bir.Step.not_done{}: Unit{}

# Theorem 9b: Tail-return `Bir.Stmt.seq{Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}, Bir.Stmt.ret{Bir.Expr.get{dst}}}`
# handles BOTH callee `ret{val, mem2}` AND callee `halt{st, mem2}` propagation AND `out_of_stack`!
def CSim.call_ref_tail_sim(
  +fn_ref: Ir.Bir.Expr, +type_idx: U32, +args: List<&2, Ir.Bir.Expr>, +dst: Nat,
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  res: Sm.Bir.Step,
  hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hargs_ok: {CSim.exprs_ok(args, regs, mem, min_pages) == True{} : Bool},
  +href_ok: {Sim.Sim.expr_ok(fn_ref, regs, mem, min_pages) == True{} : Bool},
  +hlt: {Nat.is_lt(dst, List.length(&2, Word(64n), regs)) == True{} : Bool},
  +heq: {Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) == True{} : Bool},
  htok: CSim.TableCallOk<fx, tables, min_pages, max,
          U32{Sd.Word.low(32n, 32n, Sm.Sem.eval_expr(fn_ref, regs, mem))}, type_idx, Sm.Sem.eval_exprs(args, regs, mem), st, res>
) -> CSim.CalleeOut(fx,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr,
         CSim.ast_stmt(Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}}), rest),
         labels, 1n, stack, Sim.Sim.locals_of(regs)},
       callers, st, cs0, min_pages, max, tables, res):
  match res:
    case Sm.Bir.Step.ret{+val, +mem2}:
      +rest_c = {Con{Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.return{}, rest}} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Sim.Sim.append_assoc(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}),
        [Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Sx.Wasm.Instr.return{}], rest)
      +hok_c : {CSim.exprs_ok(args, regs, mem, min_pages) && (Sim.Sim.expr_ok(fn_ref, regs, mem, min_pages) && (Nat.is_lt(dst, List.length(&2, Word(64n), regs)) && (Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst) && CSim.is_ret(Sm.Bir.Step.ret{val, mem2})))) == True{} : Bool} =
        (%Equal.sym(Bool, CSim.exprs_ok(args, regs, mem, min_pages), True{}, hargs_ok) :
           {Bool.and(_, Bool.and(Sim.Sim.expr_ok(fn_ref, regs, mem, min_pages), Bool.and(Nat.is_lt(dst, List.length(&2, Word(64n), regs)), Bool.and(Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst), True{})))) == True{} : Bool};
         %Equal.sym(Bool, Sim.Sim.expr_ok(fn_ref, regs, mem, min_pages), True{}, href_ok) :
           {Bool.and(_, Bool.and(Nat.is_lt(dst, List.length(&2, Word(64n), regs)), Bool.and(Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst), True{}))) == True{} : Bool};
         %Equal.sym(Bool, Nat.is_lt(dst, List.length(&2, Word(64n), regs)), True{}, hlt) :
           {Bool.and(_, Bool.and(Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst), True{})) == True{} : Bool};
         %Equal.sym(Bool, Nat.is_eq(U32.to_nat(U32.from_nat(dst)), dst), True{}, heq) :
           {Bool.and(_, True{}) == True{} : Bool}; {==})
      %Equal.sym(List<&2, Sx.Wasm.Instr>,
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}), rest_c), eassoc) :
        CSim.RetOut<fx, Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)}, callers, st, cs0, val, mem2, min_pages, max, tables>
      CSim.cont_to_tail_ret(fx,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}), rest_c), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        rest, labels, stack, callers, regs, dst, st, cs0, val, mem2, min_pages, max, tables, hlt, heq,
        CSim.stmt_sim.call_ref(fn_ref, type_idx, args, dst, fx, rest_c, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables,
          Sm.Bir.Step.ret{val, mem2}, hs0, hok_c, htok))
    case Sm.Bir.Step.halt{+status, +mem2}:
      +rest_c = {Con{Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Con{Sx.Wasm.Instr.return{}, rest}} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Sim.Sim.append_assoc(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}),
        [Sx.Wasm.Instr.local_get{U32.from_nat(dst)}, Sx.Wasm.Instr.return{}], rest)
      %Equal.sym(List<&2, Sx.Wasm.Instr>,
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{dst}}}), rest),
        Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}), rest_c), eassoc) :
        CSim.HaltOut<fx, Ex.Wasm.Frame{_, labels, 1n, stack, Sim.Sim.locals_of(regs)}, callers, st, cs0, status, mem2, min_pages, max, tables>
      CSim.halt_cont_to_tail_halt(fx,
        Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}), rest_c), labels, 1n, stack, Sim.Sim.locals_of(regs)},
        rest, labels, stack, callers, regs, dst, st, cs0, status, mem2, min_pages, max, tables, hlt, heq,
        CSim.call_ref_callee_halt_step(fn_ref, type_idx, args, dst, fx, rest_c, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables,
          status, mem2, hs0, hargs_ok, href_ok, hlt, heq, htok))
    case Sm.Bir.Step.cont{_, _}: Unit{}
    case Sm.Bir.Step.trap{}: Unit{}
    case Sm.Bir.Step.not_done{}: Unit{}

# Layer C Helper: Lift any lowered `Bir.Func` (matching `CSim.emit_func_body_round`)
# directly into `CSim.FuncCallOk` so user functions instantiate `callee_spec` cleanly.
def CSim.zero_regs(n: Nat) -> List<&2, Word(64n)>:
  match n:
    case 0n: Nil{}
    case 1n+p: Con{Word.zero(64n), CSim.zero_regs(p)}

def CSim.defaults_rep_i64(n: Nat) ->
  {Ex.Wasm.defaults(List.replicate(Sx.Wasm.Valtype, n, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}})) ==
   Sim.Sim.locals_of(CSim.zero_regs(n)) : List<&2, Sx.Wasm.Value>}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(List<&2, Sx.Wasm.Value>, List<&2, Sx.Wasm.Value>, xs => Con{Sx.Wasm.Value.i64{Word.zero(64n)}, xs},
        Ex.Wasm.defaults(List.replicate(Sx.Wasm.Valtype, p, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}})),
        Sim.Sim.locals_of(CSim.zero_regs(p)), CSim.defaults_rep_i64(p))

def CSim.spec_locals_defaults(n: Nat, hfit: {U32.to_nat(U32.from_nat(n)) == n : Nat}) ->
  {Ex.Wasm.defaults(WEP.WEP.spec_locals(n)) == Sim.Sim.locals_of(CSim.zero_regs(n)) : List<&2, Sx.Wasm.Value>}:
  match n:
    case 0n: {==}
    case 1n+(+m):
      Equal.trans(List<&2, Sx.Wasm.Value>,
        Ex.Wasm.defaults(List.replicate(Sx.Wasm.Valtype, U32.to_nat(U32.from_nat(1n+m)), Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}})),
        Ex.Wasm.defaults(List.replicate(Sx.Wasm.Valtype, 1n+m, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}})),
        Sim.Sim.locals_of(CSim.zero_regs(1n+m)),
        Equal.cong(Nat, List<&2, Sx.Wasm.Value>,
          k => Ex.Wasm.defaults(List.replicate(Sx.Wasm.Valtype, k, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}})),
          U32.to_nat(U32.from_nat(1n+m)), 1n+m, hfit),
        CSim.defaults_rep_i64(1n+m))

def CSim.locals_of_append(a: List<&2, Word(64n)>, +b: List<&2, Word(64n)>) ->
  {List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(a), Sim.Sim.locals_of(b)) ==
   Sim.Sim.locals_of(List.append(&2, Word(64n), a, b)) : List<&2, Sx.Wasm.Value>}:
  match a:
    case Nil{}: {==}
    case Con{w, t}:
      Equal.cong(List<&2, Sx.Wasm.Value>, List<&2, Sx.Wasm.Value>, xs => Con{Sx.Wasm.Value.i64{w}, xs},
        List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(t), Sim.Sim.locals_of(b)),
        Sim.Sim.locals_of(List.append(&2, Word(64n), t, b)),
        CSim.locals_of_append(t, b))

def CSim.stmt_match_to_callee_out(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +callers: List<&2, Ex.Wasm.Frame>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +cs0: List<&2, Nat>, res: Sm.Bir.Step,
  m: CSim.StmtMatch(fx, rest, Nil{}, Nil{}, callers, min_pages, max, tables, f0, s0, cs0, res)
) -> CSim.CalleeOut(fx, f0, callers, s0, cs0, min_pages, max, tables, res):
  match res:
    case Sm.Bir.Step.ret{_, _}: m
    case Sm.Bir.Step.halt{_, _}: m
    case Sm.Bir.Step.cont{_, _}: Unit{}
    case Sm.Bir.Step.trap{}: Unit{}
    case Sm.Bir.Step.not_done{}: Unit{}

# Theorem 10a: Lift any lowered `Bir.Func` into `CSim.FuncCallOk` via `CSim.stmt_sim`.
def CSim.callee_from_bir_func(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~on_call_ref: U32 -> U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~CCtx: Data,
  ~TCtx: Data,
  ~callee_spec: CCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+fn_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.is_ret_or_halt(on_call(fn_idx, args, mem)) == True{} : Bool} ->
    CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, on_call(fn_idx, args, mem)>,
  ~table_spec: TCtx -> @+fx:Ex.Wasm.Fixed -> @+tables:List<&2, Ex.Wasm.Tab> ->
    @+min_pages:Word(64n) -> @+max:Maybe<&2, Word(64n)> ->
    @+idx:U32 -> @+ty_idx:U32 -> @+args:List<&2, Word(64n)> -> @+mem:List<&2, Word(8n)> -> @+s0:Ex.Wasm.Store ->
    CSim.StoreOk<s0, mem, min_pages, max, tables> ->
    {CSim.is_ret_or_halt(on_call_ref(idx, ty_idx, args, mem)) == True{} : Bool} ->
    CSim.TableCallOk<fx, tables, min_pages, max, idx, ty_idx, args, s0, on_call_ref(idx, ty_idx, args, mem)>,
  +fuel: Nat, +cctx: CCtx, +tctx: TCtx,
  +fx: Ex.Wasm.Fixed, +tables: List<&2, Ex.Wasm.Tab>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +fn_idx: U32, +ty_idx: U32, +locals: Nat, +bir_body: Ir.Bir.Stmt,
  +ps: List<&2, Sx.Wasm.Valtype>, +qs: List<&2, Sx.Wasm.Valtype>,
  +args: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +s0: Ex.Wasm.Store,
  +hs0: CSim.StoreOk<s0, mem, min_pages, max, tables>,
  +hfn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), fn_idx) ==
         Some{Sx.Wasm.Func{ty_idx, WEP.WEP.spec_locals(locals),
           Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(bir_body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])}} : Maybe<&2, Sx.Wasm.Func>},
  +hty: {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), ty_idx) == Some{Sx.Wasm.Functype{ps, qs}} : Maybe<&2, Sx.Wasm.Functype>},
  +har: {List.length(&2, Sx.Wasm.Valtype, ps) == List.length(&2, Word(64n), args) : Nat},
  +hres: {List.length(&2, Sx.Wasm.Valtype, qs) == 1n : Nat},
  +hloc_fit: {U32.to_nat(U32.from_nat(locals)) == locals : Nat},
  +hok: {CSim.stmt_ok(~on_call, ~on_call_ref, fuel, bir_body, List.append(&2, Word(64n), args, CSim.zero_regs(locals)), mem, min_pages) == True{} : Bool}
) -> CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0,
       CSim.exec(~on_call, ~on_call_ref, fuel, bir_body, List.append(&2, Word(64n), args, CSim.zero_regs(locals)), mem)>:
  +regs = List.append(&2, Word(64n), args, CSim.zero_regs(locals))
  +eloc : {List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(WEP.WEP.spec_locals(locals))) ==
           Sim.Sim.locals_of(regs) : List<&2, Sx.Wasm.Value>} =
    Equal.trans(List<&2, Sx.Wasm.Value>,
      List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(WEP.WEP.spec_locals(locals))),
      List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Sim.Sim.locals_of(CSim.zero_regs(locals))),
      Sim.Sim.locals_of(regs),
      Equal.cong(List<&2, Sx.Wasm.Value>, List<&2, Sx.Wasm.Value>, xs => List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), xs),
        Ex.Wasm.defaults(WEP.WEP.spec_locals(locals)), Sim.Sim.locals_of(CSim.zero_regs(locals)),
        CSim.spec_locals_defaults(locals, hloc_fit)),
      CSim.locals_of_append(args, CSim.zero_regs(locals)))
  +rest0 = {[Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}] : List<&2, Sx.Wasm.Instr>}
  +body = Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(bir_body), rest0)
  CSim.FuncCallOk.mk{ty_idx, WEP.WEP.spec_locals(locals), body, ps, qs, hfn, hty, har, hres,
    callers => cs =>
      (%Equal.sym(List<&2, Sx.Wasm.Value>,
         List.append(&2, Sx.Wasm.Value, Sim.Sim.locals_of(args), Ex.Wasm.defaults(WEP.WEP.spec_locals(locals))),
         Sim.Sim.locals_of(regs), eloc) :
         CSim.CalleeOut(fx, Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, _}, callers, s0, cs, min_pages, max, tables,
           CSim.exec(~on_call, ~on_call_ref, fuel, bir_body, regs, mem));
       CSim.stmt_match_to_callee_out(fx, rest0, callers, min_pages, max, tables,
         Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, s0, cs,
         CSim.exec(~on_call, ~on_call_ref, fuel, bir_body, regs, mem),
         CSim.stmt_sim(~on_call, ~on_call_ref, ~CCtx, ~TCtx, ~callee_spec, ~table_spec,
           fuel, bir_body, cctx, tctx, fx, rest0, Nil{}, Nil{}, callers, regs, mem, s0, cs, min_pages, max, tables, hs0, hok)))}

# Theorem 10b: Combine a `CSim.TableEntry` and `CSim.FuncCallOk` into `CSim.TableCallOk`.
def CSim.table_call_from_callee(
  +fx: Ex.Wasm.Fixed, +tables: List<&2, Ex.Wasm.Tab>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +idx: U32, +ty_idx: U32, +fn_idx: U32, +args: List<&2, Word(64n)>, +s0: Ex.Wasm.Store, +res: Sm.Bir.Step,
  htab: CSim.TableEntry<tables, idx, fn_idx>,
  hcall: CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, res>
) -> CSim.TableCallOk<fx, tables, min_pages, max, idx, ty_idx, args, s0, res>:
  CSim.TableCallOk.mk{fn_idx, htab, hcall}

# Leaf (call-free) oracle & corollaries — directly usable for call-free Bir
# statements & leaf `Bir.Func`s, and providing closed BendTT models for all
# template callee/table specs.
def CSim.no_call_oracle(fn_idx: U32, args: List<&2, Word(64n)>, mem: List<&2, Word(8n)>) -> Sm.Bir.Step:
  Sm.Bir.Step.trap{}

def CSim.no_callee_spec(
  u: Unit, +fx: Ex.Wasm.Fixed, +tables: List<&2, Ex.Wasm.Tab>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +fn_idx: U32, +args: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +s0: Ex.Wasm.Store,
  hs0: CSim.StoreOk<s0, mem, min_pages, max, tables>,
  hok: {CSim.is_ret_or_halt(CSim.no_call_oracle(fn_idx, args, mem)) == True{} : Bool}
) -> CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, CSim.no_call_oracle(fn_idx, args, mem)>:
  Sim.Sim.ft(CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0, CSim.no_call_oracle(fn_idx, args, mem)>, hok)

def CSim.pure_stmt_sim.go(
  fuel: Nat, enter: Nat, s: Ir.Bir.Stmt,
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.stmt_ok(~CSim.no_call_oracle, ~CSim.no_ref_oracle, fuel, s, regs, mem, min_pages) == True{} : Bool}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       CSim.stmt_frame(enter, s, rest, labels, stack, regs), st, cs0,
       CSim.exec(~CSim.no_call_oracle, ~CSim.no_ref_oracle, fuel, s, regs, mem)):
  CSim.stmt_sim.go(~CSim.no_call_oracle, ~CSim.no_ref_oracle, ~Unit, ~Unit, ~CSim.no_callee_spec, ~CSim.no_table_spec,
    fuel, enter, s, Unit{}, Unit{}, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)

def CSim.pure_stmt_sim(
  fuel: Nat, s: Ir.Bir.Stmt,
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.stmt_ok(~CSim.no_call_oracle, ~CSim.no_ref_oracle, fuel, s, regs, mem, min_pages) == True{} : Bool}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(s), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, CSim.exec(~CSim.no_call_oracle, ~CSim.no_ref_oracle, fuel, s, regs, mem)):
  CSim.stmt_sim(~CSim.no_call_oracle, ~CSim.no_ref_oracle, ~Unit, ~Unit, ~CSim.no_callee_spec, ~CSim.no_table_spec,
    fuel, s, Unit{}, Unit{}, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)

def CSim.pure_call_sim(
  +fuel: Nat, +s: Ir.Bir.Stmt, +fx: Ex.Wasm.Fixed,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hok: {CSim.stmt_ok(~CSim.no_call_oracle, ~CSim.no_ref_oracle, fuel, s, regs, mem, min_pages) == True{} : Bool}
) -> CSim.CallOut(fx, min_pages, max, tables,
       Ex.Wasm.Frame{CSim.ast_stmt(s), Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, cs0,
       CSim.exec(~CSim.no_call_oracle, ~CSim.no_ref_oracle, fuel, s, regs, mem)):
  CSim.call_sim(~CSim.no_call_oracle, ~CSim.no_ref_oracle, ~Unit, ~Unit, ~CSim.no_callee_spec, ~CSim.no_table_spec,
    fuel, s, Unit{}, Unit{}, fx, regs, mem, st, cs0, min_pages, max, tables, hs0, hok)

def CSim.pure_sem_stmt_sim(
  +fuel: Nat, +s: Ir.Bir.Stmt, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +callers: List<&2, Ex.Wasm.Frame>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hncr: {CSim.no_call_ref(s) == True{} : Bool},
  +hok: {CSim.stmt_ok(~CSim.no_call_oracle, ~CSim.no_ref_oracle, fuel, s, regs, mem, min_pages) == True{} : Bool}
) -> CSim.StmtMatch(fx, rest, labels, stack, callers, min_pages, max, tables,
       Ex.Wasm.Frame{Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(s), rest), labels, 1n, stack, Sim.Sim.locals_of(regs)},
       st, cs0, Sm.Sem.exec(~CSim.no_call_oracle, fuel, s, regs, mem)):
  CSim.sem_stmt_sim(~CSim.no_call_oracle, ~Unit, ~CSim.no_callee_spec,
    fuel, s, Unit{}, fx, rest, labels, stack, callers, regs, mem, st, cs0, min_pages, max, tables, hs0, hncr, hok)

def CSim.pure_sem_call_sim(
  +fuel: Nat, +s: Ir.Bir.Stmt, +fx: Ex.Wasm.Fixed,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store, +cs0: List<&2, Nat>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>, +tables: List<&2, Ex.Wasm.Tab>,
  +hs0: CSim.StoreOk<st, mem, min_pages, max, tables>,
  +hncr: {CSim.no_call_ref(s) == True{} : Bool},
  +hok: {CSim.stmt_ok(~CSim.no_call_oracle, ~CSim.no_ref_oracle, fuel, s, regs, mem, min_pages) == True{} : Bool}
) -> CSim.CallOut(fx, min_pages, max, tables,
       Ex.Wasm.Frame{CSim.ast_stmt(s), Nil{}, 1n, Nil{}, Sim.Sim.locals_of(regs)}, st, cs0,
       Sm.Sem.exec(~CSim.no_call_oracle, fuel, s, regs, mem)):
  CSim.sem_call_sim(~CSim.no_call_oracle, ~Unit, ~CSim.no_callee_spec,
    fuel, s, Unit{}, fx, regs, mem, st, cs0, min_pages, max, tables, hs0, hncr, hok)

def CSim.pure_callee_from_bir_func(
  +fuel: Nat, +fx: Ex.Wasm.Fixed, +tables: List<&2, Ex.Wasm.Tab>, +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +fn_idx: U32, +ty_idx: U32, +locals: Nat, +bir_body: Ir.Bir.Stmt,
  +ps: List<&2, Sx.Wasm.Valtype>, +qs: List<&2, Sx.Wasm.Valtype>,
  +args: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +s0: Ex.Wasm.Store,
  +hs0: CSim.StoreOk<s0, mem, min_pages, max, tables>,
  +hfn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), fn_idx) ==
         Some{Sx.Wasm.Func{ty_idx, WEP.WEP.spec_locals(locals),
           Sim.Sim.cat(Sx.Wasm.Instr, CSim.ast_stmt(bir_body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])}} : Maybe<&2, Sx.Wasm.Func>},
  +hty: {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), ty_idx) == Some{Sx.Wasm.Functype{ps, qs}} : Maybe<&2, Sx.Wasm.Functype>},
  +har: {List.length(&2, Sx.Wasm.Valtype, ps) == List.length(&2, Word(64n), args) : Nat},
  +hres: {List.length(&2, Sx.Wasm.Valtype, qs) == 1n : Nat},
  +hloc_fit: {U32.to_nat(U32.from_nat(locals)) == locals : Nat},
  +hok: {CSim.stmt_ok(~CSim.no_call_oracle, ~CSim.no_ref_oracle, fuel, bir_body, List.append(&2, Word(64n), args, CSim.zero_regs(locals)), mem, min_pages) == True{} : Bool}
) -> CSim.FuncCallOk<fx, tables, min_pages, max, fn_idx, args, s0,
       CSim.exec(~CSim.no_call_oracle, ~CSim.no_ref_oracle, fuel, bir_body, List.append(&2, Word(64n), args, CSim.zero_regs(locals)), mem)>:
  CSim.callee_from_bir_func(~CSim.no_call_oracle, ~CSim.no_ref_oracle, ~Unit, ~Unit, ~CSim.no_callee_spec, ~CSim.no_table_spec,
    fuel, Unit{}, Unit{}, fx, tables, min_pages, max, fn_idx, ty_idx, locals, bir_body, ps, qs, args, mem, s0, hs0, hfn, hty, har, hres, hloc_fit, hok)

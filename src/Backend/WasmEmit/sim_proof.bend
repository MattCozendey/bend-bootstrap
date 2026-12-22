import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/shared/memory.bend as Mm
import ../../Wasm/shared/shared/num/int.bend as In
import ../../Wasm/shared/exec.bend as Ex
import ../../Wasm/impl.bend as Wm
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ./impl.bend as Em

# Backend.WasmEmit.SimProof
# =========================
#
# Layer A2 exact multi-step Wasm 3.0 execution simulation connecting our
# 64-bit Bir operational semantics (Backend/Ir/sem.bend) to the canonical
# Wasm 3.0 executor (Wasm/shared/exec.bend & Wasm/impl.bend):
#   1. Pure AST compiler `Sim.ast_op`, `Sim.ast_expr`, `Sim.ast_stmt`
#      matching the exact instruction sequence of `Emit.op`, `Emit.expr`,
#      `Emit.stmt`.
#   2. `Sim.op_sim`: exact simulation for all 14 Bir.Op operations
#      (including `Int.mod_width(64n, b) == Sem.shift_amt(b)`, shifts, and
#      all 6 unsigned comparisons + `i64.extend_i32_u`).
#   3. `Sim.expr_sim`: exact multi-step simulation for pure Bir expressions
#      (`const64`, `get`, `op`, `eqz`, plus in-bounds `load64`/`load32`).
#   4. `Sim.stmt_sim` & `Sim.call_sim`: exact multi-step `Wasm.step` /
#      `Wasm.call` simulation for `nop`, `seq`, `set`, `store64`, `store32`,
#      `if`, `while`, `ret`, `halt`.

# 1. Pure AST Compiler (matching WasmEmit/impl.bend)
# --------------------------------------------------

def Sim.cat(-A: Data, a: List<&2, A>, b: List<&2, A>) -> List<&2, A>:
  List.append(&2, A, a, b)

def Sim.ast_op(op: Ir.Bir.Op) -> List<&2, Sx.Wasm.Instr>:
  match op:
    case Ir.Bir.Op.add{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}]
    case Ir.Bir.Op.sub{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}}]
    case Ir.Bir.Op.mul{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}}]
    case Ir.Bir.Op.and{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}}]
    case Ir.Bir.Op.or{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.or{}}]
    case Ir.Bir.Op.xor{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.xor{}}]
    case Ir.Bir.Op.shl{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}]
    case Ir.Bir.Op.shr_u{}:
      [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}]
    case Ir.Bir.Op.eq{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.eq{}},
       Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}]
    case Ir.Bir.Op.ne{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ne{}},
       Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}]
    case Ir.Bir.Op.lt_u{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{False{}}},
       Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}]
    case Ir.Bir.Op.le_u{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.le{False{}}},
       Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}]
    case Ir.Bir.Op.gt_u{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.gt{False{}}},
       Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}]
    case Ir.Bir.Op.ge_u{}:
      [Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}},
       Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}]

def Sim.ast_expr(e: Ir.Bir.Expr) -> List<&2, Sx.Wasm.Instr>:
  match e:
    case Ir.Bir.Expr.const64{v}:
      [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{v}}]
    case Ir.Bir.Expr.get{r}:
      [Sx.Wasm.Instr.local_get{U32.from_nat(r)}]
    case Ir.Bir.Expr.op{op, a, b}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(a), Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(b), Sim.ast_op(op)))
    case Ir.Bir.Expr.eqz{a}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(a),
        [Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
         Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}])
    case Ir.Bir.Expr.load64{addr, off}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr),
        [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
         Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}])
    case Ir.Bir.Expr.load32{addr, off}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr),
        [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
         Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}])
    case Ir.Bir.Expr.simd_eq{a, b, len}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(a),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(b),
          Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_v128_eq()}])))
    case Ir.Bir.Expr.hash64{ptr, len}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(ptr),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(len), [Sx.Wasm.Instr.call{Em.Emit.fn.rt_hash64()}]))

def Sim.ast_exprs(es: List<&2, Ir.Bir.Expr>) -> List<&2, Sx.Wasm.Instr>:
  match es:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(h), Sim.ast_exprs(t))

def Sim.ast_while_body(cond: Ir.Bir.Expr, body: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(cond),
    Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
      Con{Sx.Wasm.Instr.br_if{1},
        Sim.cat(Sx.Wasm.Instr, body, [Sx.Wasm.Instr.br{0}])}})

def Sim.ast_stmt(s: Ir.Bir.Stmt) -> List<&2, Sx.Wasm.Instr>:
  match s:
    case Ir.Bir.Stmt.nop{}:
      Nil{}
    case Ir.Bir.Stmt.seq{a, b}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(a), Sim.ast_stmt(b))
    case Ir.Bir.Stmt.set{r, val}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val), [Sx.Wasm.Instr.local_set{U32.from_nat(r)}])
    case Ir.Bir.Stmt.store64{addr, off, val}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr),
        Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
          Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}])})
    case Ir.Bir.Stmt.store32{addr, off, val}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr),
        Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
          Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}])})
    case Ir.Bir.Stmt.mem_copy{dst, src, len}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(dst),
        Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
          Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(src),
            Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
              Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(len),
                [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
                 Sx.Wasm.Instr.memory_copy{0, 0}])})})
    case Ir.Bir.Stmt.if{cond, yes, no}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(cond),
        [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
         Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, Sim.ast_stmt(yes), Sim.ast_stmt(no)}])
    case Ir.Bir.Stmt.while{cond, body}:
      [Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{},
        [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, Sim.ast_while_body(cond, Sim.ast_stmt(body))}]}]
    case Ir.Bir.Stmt.call{fn_idx, args, dst}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_exprs(args),
        [Sx.Wasm.Instr.call{fn_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}])
    case Ir.Bir.Stmt.ret{val}:
      Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val), [Sx.Wasm.Instr.return{}])
    case Ir.Bir.Stmt.halt{status}:
      [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{status}},
       Sx.Wasm.Instr.global_set{3},
       Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}},
       Sx.Wasm.Instr.return{}]
    case _:
      Nil{}

# 2. Core Bool / Nat / List / Store Helpers
# -----------------------------------------

def Sim.T(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def Sim.ft_empty(h: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool, False{}, True{}, h) : Sim.T(_)
  Unit{}

def Sim.ft(-G: Type, h: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, Sim.ft_empty(h))

def Sim.tf(-G: Type, h: {True{} == False{} : Bool}) -> G:
  Sim.ft(G, Equal.sym(Bool, True{}, False{}, h))

def Sim.and_l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      {==}

def Sim.and_r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      Sim.ft({b == True{} : Bool}, h)
    case True{}:
      h

def Sim.nat_add_zero_r(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, Sim.nat_add_zero_r(p))

def Sim.nat_add_succ_r(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), Sim.nat_add_succ_r(p, b))

def Sim.nat_add_assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), Sim.nat_add_assoc(p, b, c))

def Sim.nat_sub_zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def Sim.nat_sub_self(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Sim.nat_sub_self(p)

def Sim.nat_is_eq_true(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Sim.ft({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      Sim.ft({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, x => 1n+x, p, q, Sim.nat_is_eq_true(p, q, h))

def Sim.append_assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{x, r},
        List.append(&2, A, List.append(&2, A, t, ys), zs),
        List.append(&2, A, t, List.append(&2, A, ys, zs)),
        Sim.append_assoc(A, t, ys, zs))

def Sim.append_nil_r(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{x, r},
        List.append(&2, A, t, Nil{}), t, Sim.append_nil_r(A, t))

def Sim.store_with_bits_same(s: Ex.Wasm.Store) -> {Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)) == s : Ex.Wasm.Store}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

# 3. Multi-Step Wasm Execution (`Sim.run`) & Bridge to `Wasm.call.go` / `Wasm.call`
# ---------------------------------------------------------------------------------

def Sim.run.next(
  st: Ex.Wasm.Step,
  more: Ex.Wasm.Frame -> Ex.Wasm.Store -> Ex.Wasm.Step
) -> Ex.Wasm.Step:
  match st:
    case Ex.Wasm.Step.next{f2, s2}:
      more(f2, s2)
    case other:
      other

# Run at most `k` single-frame steps of `Wasm.step`.
def Sim.run(k: Nat, +fx: Ex.Wasm.Fixed, f: Ex.Wasm.Frame, s: Ex.Wasm.Store) -> Ex.Wasm.Step:
  match k:
    case 0n:
      Ex.Wasm.Step.next{f, s}
    case 1n+p:
      Sim.run.next(Ex.Wasm.step(fx, f, s), f2 => s2 => Sim.run(p, fx, f2, s2))

def Sim.step_is_next(st: Ex.Wasm.Step) -> Bool:
  match st:
    case Ex.Wasm.Step.next{_, _}:
      True{}
    case _:
      False{}

def Sim.step_is_done(st: Ex.Wasm.Step) -> Bool:
  match st:
    case Ex.Wasm.Step.done{_, _}:
      True{}
    case _:
      False{}

def Sim.next_not_done(-G: Type, +f: Ex.Wasm.Frame, +s: Ex.Wasm.Store, +rs: List<&2, Sx.Wasm.Value>, +s2: Ex.Wasm.Store,
  h: {Ex.Wasm.Step.next{f, s} == Ex.Wasm.Step.done{rs, s2} : Ex.Wasm.Step}) -> G:
  Sim.tf(G, Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_next(x), Ex.Wasm.Step.next{f, s}, Ex.Wasm.Step.done{rs, s2}, h))

def Sim.run_step(
  +k: Nat, +fx: Ex.Wasm.Fixed, +f1: Ex.Wasm.Frame, +s1: Ex.Wasm.Store, +f2: Ex.Wasm.Frame, +s2: Ex.Wasm.Store, +r: Ex.Wasm.Step,
  h1: {Ex.Wasm.step(fx, f1, s1) == Ex.Wasm.Step.next{f2, s2} : Ex.Wasm.Step},
  h2: {Sim.run(k, fx, f2, s2) == r : Ex.Wasm.Step}
) -> {Sim.run(1n+k, fx, f1, s1) == r : Ex.Wasm.Step}:
  %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step(fx, f1, s1), Ex.Wasm.Step.next{f2, s2}, h1) :
    {Sim.run.next(_, fa => sa => Sim.run(k, fx, fa, sa)) == r : Ex.Wasm.Step}
  h2

def Sim.run_compose.step(
  p: Nat, +k2: Nat, +fx: Ex.Wasm.Fixed, +f2: Ex.Wasm.Frame, +s2: Ex.Wasm.Store, st: Ex.Wasm.Step,
  h: {Sim.run.next(st, fa => sa => Sim.run(p, fx, fa, sa)) == Ex.Wasm.Step.next{f2, s2} : Ex.Wasm.Step},
  ih: @fa:Ex.Wasm.Frame -> @sa:Ex.Wasm.Store -> {Sim.run(p, fx, fa, sa) == Ex.Wasm.Step.next{f2, s2} : Ex.Wasm.Step} ->
    {Sim.run(Nat.add(p, k2), fx, fa, sa) == Sim.run(k2, fx, f2, s2) : Ex.Wasm.Step}
) -> {Sim.run.next(st, fa => sa => Sim.run(Nat.add(p, k2), fx, fa, sa)) == Sim.run(k2, fx, f2, s2) : Ex.Wasm.Step}:
  match st:
    case Ex.Wasm.Step.next{fa, sa}:
      ih(fa, sa, h)
    case Ex.Wasm.Step.call{c1, c2, cs}:
      Sim.ft({Ex.Wasm.Step.call{c1, c2, cs} == Sim.run(k2, fx, f2, s2) : Ex.Wasm.Step},
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_next(x), Ex.Wasm.Step.call{c1, c2, cs}, Ex.Wasm.Step.next{f2, s2}, h))
    case Ex.Wasm.Step.tail{c1, cs}:
      Sim.ft({Ex.Wasm.Step.tail{c1, cs} == Sim.run(k2, fx, f2, s2) : Ex.Wasm.Step},
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_next(x), Ex.Wasm.Step.tail{c1, cs}, Ex.Wasm.Step.next{f2, s2}, h))
    case Ex.Wasm.Step.done{rs, cs}:
      Sim.ft({Ex.Wasm.Step.done{rs, cs} == Sim.run(k2, fx, f2, s2) : Ex.Wasm.Step},
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_next(x), Ex.Wasm.Step.done{rs, cs}, Ex.Wasm.Step.next{f2, s2}, h))
    case Ex.Wasm.Step.trap{cs}:
      Sim.ft({Ex.Wasm.Step.trap{cs} == Sim.run(k2, fx, f2, s2) : Ex.Wasm.Step},
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_next(x), Ex.Wasm.Step.trap{cs}, Ex.Wasm.Step.next{f2, s2}, h))
    case Ex.Wasm.Step.throw{a, cs}:
      Sim.ft({Ex.Wasm.Step.throw{a, cs} == Sim.run(k2, fx, f2, s2) : Ex.Wasm.Step},
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_next(x), Ex.Wasm.Step.throw{a, cs}, Ex.Wasm.Step.next{f2, s2}, h))

def Sim.next_frame(st: Ex.Wasm.Step, d: Ex.Wasm.Frame) -> Ex.Wasm.Frame:
  match st:
    case Ex.Wasm.Step.next{f, _}:
      f
    case _:
      d

def Sim.next_store(st: Ex.Wasm.Step, d: Ex.Wasm.Store) -> Ex.Wasm.Store:
  match st:
    case Ex.Wasm.Step.next{_, s}:
      s
    case _:
      d

# Composition of multi-step runs: if `k1` steps reach `next{f2, s2}`, then
# `k1 + k2` steps equals running `k2` steps from `f2, s2`.
def Sim.run_compose(
  k1: Nat, +k2: Nat, +fx: Ex.Wasm.Fixed, +f1: Ex.Wasm.Frame, +s1: Ex.Wasm.Store, +f2: Ex.Wasm.Frame, +s2: Ex.Wasm.Store,
  +h: {Sim.run(k1, fx, f1, s1) == Ex.Wasm.Step.next{f2, s2} : Ex.Wasm.Step}
) -> {Sim.run(Nat.add(k1, k2), fx, f1, s1) == Sim.run(k2, fx, f2, s2) : Ex.Wasm.Step}:
  match k1:
    case 0n:
      +ef = Equal.cong(Ex.Wasm.Step, Ex.Wasm.Frame, x => Sim.next_frame(x, f1), Ex.Wasm.Step.next{f1, s1}, Ex.Wasm.Step.next{f2, s2}, h)
      +es = Equal.cong(Ex.Wasm.Step, Ex.Wasm.Store, x => Sim.next_store(x, s1), Ex.Wasm.Step.next{f1, s1}, Ex.Wasm.Step.next{f2, s2}, h)
      %Equal.sym(Ex.Wasm.Frame, f1, f2, ef) : {Sim.run(k2, fx, _, s1) == Sim.run(k2, fx, f2, s2) : Ex.Wasm.Step}
      %Equal.sym(Ex.Wasm.Store, s1, s2, es) : {Sim.run(k2, fx, f2, _) == Sim.run(k2, fx, f2, s2) : Ex.Wasm.Step}
      {==}
    case 1n+(+p):
      Sim.run_compose.step(p, k2, fx, f2, s2, Ex.Wasm.step(fx, f1, s1), h,
        fa => sa => h2 => Sim.run_compose(p, k2, fx, fa, sa, f2, s2, h2))

def Sim.run_compose_next(
  k1: Nat, k2: Nat, +fx: Ex.Wasm.Fixed, +f1: Ex.Wasm.Frame, +s1: Ex.Wasm.Store, +f2: Ex.Wasm.Frame, +s2: Ex.Wasm.Store, +r: Ex.Wasm.Step,
  h1: {Sim.run(k1, fx, f1, s1) == Ex.Wasm.Step.next{f2, s2} : Ex.Wasm.Step},
  h2: {Sim.run(k2, fx, f2, s2) == r : Ex.Wasm.Step}
) -> {Sim.run(Nat.add(k1, k2), fx, f1, s1) == r : Ex.Wasm.Step}:
  Equal.trans(Ex.Wasm.Step, Sim.run(Nat.add(k1, k2), fx, f1, s1), Sim.run(k2, fx, f2, s2), r,
    Sim.run_compose(k1, k2, fx, f1, s1, f2, s2, h1), h2)

def Sim.run_to_call_next.step(
  p: Nat, +rem: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  +f2: Ex.Wasm.Frame, +s2: Ex.Wasm.Store, st: Ex.Wasm.Step,
  h: {Sim.run.next(st, fa => sa => Sim.run(p, fx, fa, sa)) == Ex.Wasm.Step.next{f2, s2} : Ex.Wasm.Step},
  ih: @fa:Ex.Wasm.Frame -> @sa:Ex.Wasm.Store -> {Sim.run(p, fx, fa, sa) == Ex.Wasm.Step.next{f2, s2} : Ex.Wasm.Step} ->
    {Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, Con{fa, callers}, sa, cs) ==
      Wm.Wasm.call.go(rem, Nat.add(p, 1n+n), fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call}
) -> {Wm.Wasm.call.stepped(st, callers, cs, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, fs, st2, c)) ==
      Wm.Wasm.call.go(rem, 1n+Nat.add(p, n), fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call}:
  match st:
    case Ex.Wasm.Step.next{fa, sa}:
      Equal.trans(Wm.Wasm.Call,
        Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, Con{fa, callers}, sa, cs),
        Wm.Wasm.call.go(rem, Nat.add(p, 1n+n), fx, Con{f2, callers}, s2, cs),
        Wm.Wasm.call.go(rem, 1n+Nat.add(p, n), fx, Con{f2, callers}, s2, cs),
        ih(fa, sa, h),
        Equal.cong(Nat, Wm.Wasm.Call, m => Wm.Wasm.call.go(rem, m, fx, Con{f2, callers}, s2, cs),
          Nat.add(p, 1n+n), 1n+Nat.add(p, n), Sim.nat_add_succ_r(p, n)))
    case Ex.Wasm.Step.call{c1, c2, cs2}:
      Sim.ft({Wm.Wasm.call.stepped(Ex.Wasm.Step.call{c1, c2, cs2}, callers, cs, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, fs, st2, c)) ==
        Wm.Wasm.call.go(rem, 1n+Nat.add(p, n), fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call},
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_next(x), Ex.Wasm.Step.call{c1, c2, cs2}, Ex.Wasm.Step.next{f2, s2}, h))
    case Ex.Wasm.Step.tail{c1, cs2}:
      Sim.ft({Wm.Wasm.call.stepped(Ex.Wasm.Step.tail{c1, cs2}, callers, cs, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, fs, st2, c)) ==
        Wm.Wasm.call.go(rem, 1n+Nat.add(p, n), fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call},
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_next(x), Ex.Wasm.Step.tail{c1, cs2}, Ex.Wasm.Step.next{f2, s2}, h))
    case Ex.Wasm.Step.done{rs, cs2}:
      Sim.ft({Wm.Wasm.call.stepped(Ex.Wasm.Step.done{rs, cs2}, callers, cs, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, fs, st2, c)) ==
        Wm.Wasm.call.go(rem, 1n+Nat.add(p, n), fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call},
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_next(x), Ex.Wasm.Step.done{rs, cs2}, Ex.Wasm.Step.next{f2, s2}, h))
    case Ex.Wasm.Step.trap{cs2}:
      Sim.ft({Wm.Wasm.call.stepped(Ex.Wasm.Step.trap{cs2}, callers, cs, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, fs, st2, c)) ==
        Wm.Wasm.call.go(rem, 1n+Nat.add(p, n), fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call},
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_next(x), Ex.Wasm.Step.trap{cs2}, Ex.Wasm.Step.next{f2, s2}, h))
    case Ex.Wasm.Step.throw{a, cs2}:
      Sim.ft({Wm.Wasm.call.stepped(Ex.Wasm.Step.throw{a, cs2}, callers, cs, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, fs, st2, c)) ==
        Wm.Wasm.call.go(rem, 1n+Nat.add(p, n), fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call},
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_next(x), Ex.Wasm.Step.throw{a, cs2}, Ex.Wasm.Step.next{f2, s2}, h))

# Bridge from `Sim.run == next` to `Wasm.call.go`.
def Sim.run_to_call_next(
  k: Nat, +rem: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +f1: Ex.Wasm.Frame, +callers: List<&2, Ex.Wasm.Frame>,
  +s1: Ex.Wasm.Store, +cs: List<&2, Nat>, +f2: Ex.Wasm.Frame, +s2: Ex.Wasm.Store,
  +h: {Sim.run(k, fx, f1, s1) == Ex.Wasm.Step.next{f2, s2} : Ex.Wasm.Step}
) -> {Wm.Wasm.call.go(Nat.add(k, rem), n, fx, Con{f1, callers}, s1, cs) ==
      Wm.Wasm.call.go(rem, Nat.add(k, n), fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call}:
  match k:
    case 0n:
      +ef = Equal.cong(Ex.Wasm.Step, Ex.Wasm.Frame, x => Sim.next_frame(x, f1), Ex.Wasm.Step.next{f1, s1}, Ex.Wasm.Step.next{f2, s2}, h)
      +es = Equal.cong(Ex.Wasm.Step, Ex.Wasm.Store, x => Sim.next_store(x, s1), Ex.Wasm.Step.next{f1, s1}, Ex.Wasm.Step.next{f2, s2}, h)
      %Equal.sym(Ex.Wasm.Frame, f1, f2, ef) : {Wm.Wasm.call.go(rem, n, fx, Con{_, callers}, s1, cs) == Wm.Wasm.call.go(rem, n, fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call}
      %Equal.sym(Ex.Wasm.Store, s1, s2, es) : {Wm.Wasm.call.go(rem, n, fx, Con{f2, callers}, _, cs) == Wm.Wasm.call.go(rem, n, fx, Con{f2, callers}, s2, cs) : Wm.Wasm.Call}
      {==}
    case 1n+(+p):
      Sim.run_to_call_next.step(p, rem, n, fx, callers, cs, f2, s2, Ex.Wasm.step(fx, f1, s1), h,
        fa => sa => h2 => Sim.run_to_call_next(p, rem, 1n+n, fx, fa, callers, sa, cs, f2, s2, h2))

def Sim.CallDone(c: Wm.Wasm.Call, rs: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, cs: List<&2, Nat>) -> Type:
  &steps:Nat -> {c == Wm.Wasm.Call.done{rs, s, cs, steps} : Wm.Wasm.Call}

def Sim.done_res(st: Ex.Wasm.Step, d: List<&2, Sx.Wasm.Value>) -> List<&2, Sx.Wasm.Value>:
  match st:
    case Ex.Wasm.Step.done{rs, _}:
      rs
    case _:
      d

def Sim.done_store(st: Ex.Wasm.Step, d: Ex.Wasm.Store) -> Ex.Wasm.Store:
  match st:
    case Ex.Wasm.Step.done{_, s}:
      s
    case _:
      d

def Sim.run_to_call_done.step(
  p: Nat, +rem: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +cs: List<&2, Nat>,
  +rs: List<&2, Sx.Wasm.Value>, +s2: Ex.Wasm.Store, st: Ex.Wasm.Step,
  +h: {Sim.run.next(st, fa => sa => Sim.run(p, fx, fa, sa)) == Ex.Wasm.Step.done{rs, s2} : Ex.Wasm.Step},
  ih: @fa:Ex.Wasm.Frame -> @sa:Ex.Wasm.Store -> {Sim.run(p, fx, fa, sa) == Ex.Wasm.Step.done{rs, s2} : Ex.Wasm.Step} ->
    Sim.CallDone(Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, [fa], sa, cs), rs, s2, cs)
) -> Sim.CallDone(Wm.Wasm.call.stepped(st, Nil{}, cs, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, fs, st2, c)), rs, s2, cs):
  match st:
    case Ex.Wasm.Step.next{fa, sa}:
      ih(fa, sa, h)
    case Ex.Wasm.Step.done{+rs1, +s1}:
      +er = Equal.cong(Ex.Wasm.Step, List<&2, Sx.Wasm.Value>, x => Sim.done_res(x, rs1), Ex.Wasm.Step.done{rs1, s1}, Ex.Wasm.Step.done{rs, s2}, h)
      +es = Equal.cong(Ex.Wasm.Step, Ex.Wasm.Store, x => Sim.done_store(x, s1), Ex.Wasm.Step.done{rs1, s1}, Ex.Wasm.Step.done{rs, s2}, h)
      (1n+n,
        (%Equal.sym(List<&2, Sx.Wasm.Value>, rs1, rs, er) : {Wm.Wasm.Call.done{_, s1, cs, 1n+n} == Wm.Wasm.Call.done{rs, s2, cs, 1n+n} : Wm.Wasm.Call};
         %Equal.sym(Ex.Wasm.Store, s1, s2, es) : {Wm.Wasm.Call.done{rs, _, cs, 1n+n} == Wm.Wasm.Call.done{rs, s2, cs, 1n+n} : Wm.Wasm.Call};
         {==}))
    case Ex.Wasm.Step.call{c1, c2, cs2}:
      Sim.ft(Sim.CallDone(Wm.Wasm.call.stepped(Ex.Wasm.Step.call{c1, c2, cs2}, Nil{}, cs, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, fs, st2, c)), rs, s2, cs),
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_done(x), Ex.Wasm.Step.call{c1, c2, cs2}, Ex.Wasm.Step.done{rs, s2}, h))
    case Ex.Wasm.Step.tail{c1, cs2}:
      Sim.ft(Sim.CallDone(Wm.Wasm.call.stepped(Ex.Wasm.Step.tail{c1, cs2}, Nil{}, cs, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, fs, st2, c)), rs, s2, cs),
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_done(x), Ex.Wasm.Step.tail{c1, cs2}, Ex.Wasm.Step.done{rs, s2}, h))
    case Ex.Wasm.Step.trap{cs2}:
      Sim.ft(Sim.CallDone(Wm.Wasm.call.stepped(Ex.Wasm.Step.trap{cs2}, Nil{}, cs, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, fs, st2, c)), rs, s2, cs),
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_done(x), Ex.Wasm.Step.trap{cs2}, Ex.Wasm.Step.done{rs, s2}, h))
    case Ex.Wasm.Step.throw{a, cs2}:
      Sim.ft(Sim.CallDone(Wm.Wasm.call.stepped(Ex.Wasm.Step.throw{a, cs2}, Nil{}, cs, 1n+n, fs => st2 => c => Wm.Wasm.call.go(Nat.add(p, rem), 1n+n, fx, fs, st2, c)), rs, s2, cs),
        Equal.cong(Ex.Wasm.Step, Bool, x => Sim.step_is_done(x), Ex.Wasm.Step.throw{a, cs2}, Ex.Wasm.Step.done{rs, s2}, h))

# Bridge from `Sim.run == done` to `Wasm.call.go == Wasm.Call.done`.
def Sim.run_to_call_done(
  k: Nat, +rem: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +f1: Ex.Wasm.Frame, +s1: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +rs: List<&2, Sx.Wasm.Value>, +s2: Ex.Wasm.Store,
  h: {Sim.run(k, fx, f1, s1) == Ex.Wasm.Step.done{rs, s2} : Ex.Wasm.Step}
) -> Sim.CallDone(Wm.Wasm.call.go(Nat.add(k, rem), n, fx, [f1], s1, cs), rs, s2, cs):
  match k:
    case 0n:
      Sim.next_not_done(Sim.CallDone(Wm.Wasm.call.go(rem, n, fx, [f1], s1, cs), rs, s2, cs), f1, s1, rs, s2, h)
    case 1n+(+p):
      Sim.run_to_call_done.step(p, rem, n, fx, cs, rs, s2, Ex.Wasm.step(fx, f1, s1), h,
        fa => sa => h2 => Sim.run_to_call_done(p, rem, 1n+n, fx, fa, sa, cs, rs, s2, h2))

# 4. Theorem 1: `Sim.op_sim` (All 14 Bir.Op Operations)
# -----------------------------------------------------

# 6-bit shift register for proving `Int.mod_width(64n, b) == Sem.shift_amt(b)`.
def Sim.w6_step(w: Word(6n), b: Bool) -> Word(6n):
  match w:
    case WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{_, WNil{}}}}}}}:
      WCon{b, WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WNil{}}}}}}}

def Sim.mod_w6(m: Nat, w: Word(m)) -> Word(6n):
  match m w:
    case 0n WNil{}:
      Word.zero(6n)
    case 1n+p WCon{b, t}:
      Sim.w6_step(Sim.mod_w6(p, t), b)

def Sim.nat_double_add(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 2n+x, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), Sim.nat_double_add(p, b))

def Sim.nat_sub_add_cancel(a: Nat, b: Nat) -> {Nat.sub(Nat.add(a, b), a) == b : Nat}:
  match a:
    case 0n:
      Sim.nat_sub_zero(b)
    case 1n+p:
      Sim.nat_sub_add_cancel(p, b)

def Sim.nat_is_ge_add(a: Nat, b: Nat) -> {Nat.is_ge(Nat.add(a, b), a) == True{} : Bool}:
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case 1n+p:
      Sim.nat_is_ge_add(p, b)

def Sim.nat_ge_false_of_lt(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_ge(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Sim.ft({True{} == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      Sim.ft({True{} == False{} : Bool}, h)
    case 1n+p 1n+q:
      Sim.nat_ge_false_of_lt(p, q, h)

def Sim.nat_lt_double(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+p 1n+q:
      Sim.nat_lt_double(p, q, h)

def Sim.nat_lt_double_succ(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(1n+Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+p 1n+q:
      Sim.nat_lt_double_succ(p, q, h)

def Sim.pow2(n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+p:
      Nat.double(Sim.pow2(p))

def Sim.word_to_nat_lt(n: Nat, w: Word(n)) -> {Nat.is_lt(Word.to_nat(n, w), Sim.pow2(n)) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      Sim.nat_lt_double(Word.to_nat(p, t), Sim.pow2(p), Sim.word_to_nat_lt(p, t))
    case 1n+(+p) WCon{True{}, +t}:
      Sim.nat_lt_double_succ(Word.to_nat(p, t), Sim.pow2(p), Sim.word_to_nat_lt(p, t))

def Sim.word_to_nat_push(n: Nat, w: Word(n), +c: Bool) ->
  {Word.to_nat(1n+n, Sd.Word.push(n, c, w)) ==
    Bool.pick(Nat, c, Nat.add(Sim.pow2(n), Word.to_nat(n, w)), Word.to_nat(n, w)) : Nat}:
  match n w c:
    case 0n WNil{} False{}:
      {==}
    case 0n WNil{} True{}:
      {==}
    case 1n+(+p) WCon{False{}, +t} False{}:
      Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(1n+p, Sd.Word.push(p, False{}, t)), Word.to_nat(p, t),
        Sim.word_to_nat_push(p, t, False{}))
    case 1n+(+p) WCon{False{}, +t} True{}:
      Equal.trans(Nat,
        Nat.double(Word.to_nat(1n+p, Sd.Word.push(p, True{}, t))),
        Nat.double(Nat.add(Sim.pow2(p), Word.to_nat(p, t))),
        Nat.add(Nat.double(Sim.pow2(p)), Nat.double(Word.to_nat(p, t))),
        Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(1n+p, Sd.Word.push(p, True{}, t)),
          Nat.add(Sim.pow2(p), Word.to_nat(p, t)), Sim.word_to_nat_push(p, t, True{})),
        Sim.nat_double_add(Sim.pow2(p), Word.to_nat(p, t)))
    case 1n+(+p) WCon{True{}, +t} False{}:
      Equal.cong(Nat, Nat, x => 1n+Nat.double(x), Word.to_nat(1n+p, Sd.Word.push(p, False{}, t)), Word.to_nat(p, t),
        Sim.word_to_nat_push(p, t, False{}))
    case 1n+(+p) WCon{True{}, +t} True{}:
      Equal.trans(Nat,
        1n+Nat.double(Word.to_nat(1n+p, Sd.Word.push(p, True{}, t))),
        1n+Nat.add(Nat.double(Sim.pow2(p)), Nat.double(Word.to_nat(p, t))),
        Nat.add(Nat.double(Sim.pow2(p)), 1n+Nat.double(Word.to_nat(p, t))),
        Equal.cong(Nat, Nat, x => 1n+x,
          Nat.double(Word.to_nat(1n+p, Sd.Word.push(p, True{}, t))),
          Nat.add(Nat.double(Sim.pow2(p)), Nat.double(Word.to_nat(p, t))),
          Equal.trans(Nat,
            Nat.double(Word.to_nat(1n+p, Sd.Word.push(p, True{}, t))),
            Nat.double(Nat.add(Sim.pow2(p), Word.to_nat(p, t))),
            Nat.add(Nat.double(Sim.pow2(p)), Nat.double(Word.to_nat(p, t))),
            Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(1n+p, Sd.Word.push(p, True{}, t)),
              Nat.add(Sim.pow2(p), Word.to_nat(p, t)), Sim.word_to_nat_push(p, t, True{})),
            Sim.nat_double_add(Sim.pow2(p), Word.to_nat(p, t)))),
        Equal.sym(Nat, Nat.add(Nat.double(Sim.pow2(p)), 1n+Nat.double(Word.to_nat(p, t))),
          1n+Nat.add(Nat.double(Sim.pow2(p)), Nat.double(Word.to_nat(p, t))),
          Sim.nat_add_succ_r(Nat.double(Sim.pow2(p)), Nat.double(Word.to_nat(p, t)))))

def Sim.mod64_step_w6_false(+u: Word(5n), b: Bool) ->
  {In.Int.mod_width.step(64n, Bool.pick(Nat, b, 1n+Nat.double(Word.to_nat(6n, Sd.Word.push(5n, False{}, u))),
      Nat.double(Word.to_nat(6n, Sd.Word.push(5n, False{}, u))))) == Word.to_nat(6n, WCon{b, u}) : Nat}:
  match b:
    case False{}:
      +ep = Sim.word_to_nat_push(5n, u, False{})
      +hlt = Sim.word_to_nat_lt(5n, u)
      %Equal.sym(Nat, Word.to_nat(6n, Sd.Word.push(5n, False{}, u)), Word.to_nat(5n, u), ep) :
        {In.Int.mod_width.step(64n, Nat.double(_)) == Nat.double(Word.to_nat(5n, u)) : Nat}
      %Equal.sym(Bool, Nat.is_ge(Nat.double(Word.to_nat(5n, u)), 64n), False{},
        Sim.nat_ge_false_of_lt(Nat.double(Word.to_nat(5n, u)), 64n, Sim.nat_lt_double(Word.to_nat(5n, u), 32n, hlt))) :
        {Bool.pick(Nat, _, Nat.sub(Nat.double(Word.to_nat(5n, u)), 64n), Nat.double(Word.to_nat(5n, u))) == Nat.double(Word.to_nat(5n, u)) : Nat}
      {==}
    case True{}:
      +ep = Sim.word_to_nat_push(5n, u, False{})
      +hlt = Sim.word_to_nat_lt(5n, u)
      %Equal.sym(Nat, Word.to_nat(6n, Sd.Word.push(5n, False{}, u)), Word.to_nat(5n, u), ep) :
        {In.Int.mod_width.step(64n, 1n+Nat.double(_)) == 1n+Nat.double(Word.to_nat(5n, u)) : Nat}
      %Equal.sym(Bool, Nat.is_ge(1n+Nat.double(Word.to_nat(5n, u)), 64n), False{},
        Sim.nat_ge_false_of_lt(1n+Nat.double(Word.to_nat(5n, u)), 64n, Sim.nat_lt_double_succ(Word.to_nat(5n, u), 32n, hlt))) :
        {Bool.pick(Nat, _, Nat.sub(1n+Nat.double(Word.to_nat(5n, u)), 64n), 1n+Nat.double(Word.to_nat(5n, u))) == 1n+Nat.double(Word.to_nat(5n, u)) : Nat}
      {==}

def Sim.mod64_step_w6_true(+u: Word(5n), b: Bool) ->
  {In.Int.mod_width.step(64n, Bool.pick(Nat, b, 1n+Nat.double(Word.to_nat(6n, Sd.Word.push(5n, True{}, u))),
      Nat.double(Word.to_nat(6n, Sd.Word.push(5n, True{}, u))))) == Word.to_nat(6n, WCon{b, u}) : Nat}:
  match b:
    case False{}:
      +ep = Sim.word_to_nat_push(5n, u, True{})
      +nu = Word.to_nat(5n, u)
      +ed = Equal.trans(Nat, Nat.double(Word.to_nat(6n, Sd.Word.push(5n, True{}, u))),
        Nat.double(Nat.add(32n, nu)), Nat.add(64n, Nat.double(nu)),
        Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(6n, Sd.Word.push(5n, True{}, u)), Nat.add(32n, nu), ep),
        Sim.nat_double_add(32n, nu))
      %Equal.sym(Nat, Nat.double(Word.to_nat(6n, Sd.Word.push(5n, True{}, u))), Nat.add(64n, Nat.double(nu)), ed) :
        {In.Int.mod_width.step(64n, _) == Nat.double(nu) : Nat}
      %Equal.sym(Bool, Nat.is_ge(Nat.add(64n, Nat.double(nu)), 64n), True{}, Sim.nat_is_ge_add(64n, Nat.double(nu))) :
        {Bool.pick(Nat, _, Nat.sub(Nat.add(64n, Nat.double(nu)), 64n), Nat.add(64n, Nat.double(nu))) == Nat.double(nu) : Nat}
      Sim.nat_sub_add_cancel(64n, Nat.double(nu))
    case True{}:
      +ep = Sim.word_to_nat_push(5n, u, True{})
      +nu = Word.to_nat(5n, u)
      +ed = Equal.trans(Nat, 1n+Nat.double(Word.to_nat(6n, Sd.Word.push(5n, True{}, u))),
        1n+Nat.add(64n, Nat.double(nu)), Nat.add(64n, 1n+Nat.double(nu)),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.double(Word.to_nat(6n, Sd.Word.push(5n, True{}, u))), Nat.add(64n, Nat.double(nu)),
          Equal.trans(Nat, Nat.double(Word.to_nat(6n, Sd.Word.push(5n, True{}, u))),
            Nat.double(Nat.add(32n, nu)), Nat.add(64n, Nat.double(nu)),
            Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(6n, Sd.Word.push(5n, True{}, u)), Nat.add(32n, nu), ep),
            Sim.nat_double_add(32n, nu))),
        Equal.sym(Nat, Nat.add(64n, 1n+Nat.double(nu)), 1n+Nat.add(64n, Nat.double(nu)), Sim.nat_add_succ_r(64n, Nat.double(nu))))
      %Equal.sym(Nat, 1n+Nat.double(Word.to_nat(6n, Sd.Word.push(5n, True{}, u))), Nat.add(64n, 1n+Nat.double(nu)), ed) :
        {In.Int.mod_width.step(64n, _) == 1n+Nat.double(nu) : Nat}
      %Equal.sym(Bool, Nat.is_ge(Nat.add(64n, 1n+Nat.double(nu)), 64n), True{}, Sim.nat_is_ge_add(64n, 1n+Nat.double(nu))) :
        {Bool.pick(Nat, _, Nat.sub(Nat.add(64n, 1n+Nat.double(nu)), 64n), Nat.add(64n, 1n+Nat.double(nu))) == 1n+Nat.double(nu) : Nat}
      Sim.nat_sub_add_cancel(64n, 1n+Nat.double(nu))

def Sim.mod64_step_w6(w: Word(6n), b: Bool) ->
  {In.Int.mod_width.step(64n, Bool.pick(Nat, b, 1n+Nat.double(Word.to_nat(6n, w)), Nat.double(Word.to_nat(6n, w)))) ==
    Word.to_nat(6n, Sim.w6_step(w, b)) : Nat}:
  match w:
    case WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{False{}, WNil{}}}}}}}:
      Sim.mod64_step_w6_false(WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WNil{}}}}}}, b)
    case WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{True{}, WNil{}}}}}}}:
      Sim.mod64_step_w6_true(WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WNil{}}}}}}, b)

def Sim.mod_width64_go(m: Nat, w: Word(m)) -> {In.Int.mod_width.go(64n, m, w) == Word.to_nat(6n, Sim.mod_w6(m, w)) : Nat}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      %Equal.sym(Nat, In.Int.mod_width.go(64n, p, t), Word.to_nat(6n, Sim.mod_w6(p, t)), Sim.mod_width64_go(p, t)) :
        {In.Int.mod_width.step(64n, Nat.double(_)) == Word.to_nat(6n, Sim.w6_step(Sim.mod_w6(p, t), False{})) : Nat}
      Sim.mod64_step_w6(Sim.mod_w6(p, t), False{})
    case 1n+(+p) WCon{True{}, +t}:
      %Equal.sym(Nat, In.Int.mod_width.go(64n, p, t), Word.to_nat(6n, Sim.mod_w6(p, t)), Sim.mod_width64_go(p, t)) :
        {In.Int.mod_width.step(64n, 1n+Nat.double(_)) == Word.to_nat(6n, Sim.w6_step(Sim.mod_w6(p, t), True{})) : Nat}
      Sim.mod64_step_w6(Sim.mod_w6(p, t), True{})

def Sim.w6_step6(r: Word(6n), b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool) ->
  {Sim.w6_step(Sim.w6_step(Sim.w6_step(Sim.w6_step(Sim.w6_step(Sim.w6_step(r, b5), b4), b3), b2), b1), b0) ==
    WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}} : Word(6n)}:
  match r:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}:
      {==}

# Shift amount equivalence: `Int.mod_width(64n, b) == Sem.shift_amt(b)`.
def Sim.mod_width64_eq_shift_amt(b: Word(64n)) -> {In.Int.mod_width(64n, b) == Sm.Sem.shift_amt(b) : Nat}:
  match b:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, +hi}}}}}}:
      Equal.trans(Nat,
        In.Int.mod_width(64n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, hi}}}}}}),
        Word.to_nat(6n, Sim.mod_w6(64n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, hi}}}}}})),
        Word.to_nat(6n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}}),
        Sim.mod_width64_go(64n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, hi}}}}}}),
        Equal.cong(Word(6n), Nat, x => Word.to_nat(6n, x),
          Sim.mod_w6(64n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, hi}}}}}}),
          WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}},
          Sim.w6_step6(Sim.mod_w6(58n, hi), b0, b1, b2, b3, b4, b5)))

def Sim.shl_by_eq_shl_n(k: Nat, w: Word(64n)) -> {Sd.Word.shl_by(64n, k, w) == Sm.Sem.shl_n(k, w) : Word(64n)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Sim.shl_by_eq_shl_n(p, Word.shl(64n, w))

def Sim.shr_by_eq_shr_n(k: Nat, w: Word(64n)) -> {Sd.Word.shr_by(64n, k, w) == Sm.Sem.shr_n(k, w) : Word(64n)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Sim.shr_by_eq_shr_n(p, Word.shr(64n, w))

def Sim.int_shl_eq(+a: Word(64n), +b: Word(64n)) -> {In.Int.shl(64n, a, b) == Sm.Sem.shl_n(Sm.Sem.shift_amt(b), a) : Word(64n)}:
  Equal.trans(Word(64n), Sd.Word.shl_by(64n, In.Int.mod_width(64n, b), a),
    Sd.Word.shl_by(64n, Sm.Sem.shift_amt(b), a), Sm.Sem.shl_n(Sm.Sem.shift_amt(b), a),
    Equal.cong(Nat, Word(64n), k => Sd.Word.shl_by(64n, k, a), In.Int.mod_width(64n, b), Sm.Sem.shift_amt(b),
      Sim.mod_width64_eq_shift_amt(b)),
    Sim.shl_by_eq_shl_n(Sm.Sem.shift_amt(b), a))

def Sim.int_shr_u_eq(+a: Word(64n), +b: Word(64n)) -> {In.Int.shr_u(64n, a, b) == Sm.Sem.shr_n(Sm.Sem.shift_amt(b), a) : Word(64n)}:
  Equal.trans(Word(64n), Sd.Word.shr_by(64n, In.Int.mod_width(64n, b), a),
    Sd.Word.shr_by(64n, Sm.Sem.shift_amt(b), a), Sm.Sem.shr_n(Sm.Sem.shift_amt(b), a),
    Equal.cong(Nat, Word(64n), k => Sd.Word.shr_by(64n, k, a), In.Int.mod_width(64n, b), Sm.Sem.shift_amt(b),
      Sim.mod_width64_eq_shift_amt(b)),
    Sim.shr_by_eq_shr_n(Sm.Sem.shift_amt(b), a))

def Sim.extend_bool(b: Bool) ->
  {Ex.Wasm.extend(False{}, Ex.Wasm.bool(b)) == Some{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(b)}} : Maybe<&2, Sx.Wasm.Value>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Sim.cmp_le_not_gt(c: Cmp) -> {Cmp.is_le(c) == Bool.not(Cmp.is_gt(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def Sim.cmp_ge_not_lt(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def Sim.op_steps(op: Ir.Bir.Op) -> Nat:
  match op:
    case Ir.Bir.Op.add{}: 1n
    case Ir.Bir.Op.sub{}: 1n
    case Ir.Bir.Op.mul{}: 1n
    case Ir.Bir.Op.and{}: 1n
    case Ir.Bir.Op.or{}: 1n
    case Ir.Bir.Op.xor{}: 1n
    case Ir.Bir.Op.shl{}: 1n
    case Ir.Bir.Op.shr_u{}: 1n
    case Ir.Bir.Op.eq{}: 2n
    case Ir.Bir.Op.ne{}: 2n
    case Ir.Bir.Op.lt_u{}: 2n
    case Ir.Bir.Op.le_u{}: 2n
    case Ir.Bir.Op.gt_u{}: 2n
    case Ir.Bir.Op.ge_u{}: 2n

def Sim.step_relop_extend(
  +fx: Ex.Wasm.Fixed, op: Sx.Wasm.Relop, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +results: Nat, +a: Word(64n), +b: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>,
  +s: Ex.Wasm.Store
) -> {Sim.run(2n, fx,
        Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, op},
            Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}, rest}},
          labels, results, Con{Sx.Wasm.Value.i64{b}, Con{Sx.Wasm.Value.i64{a}, stack}}, locals}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(Ex.Wasm.irelop(64n, op, a, b))}, stack}, locals}, s}
      : Ex.Wasm.Step}:
  +c = Ex.Wasm.irelop(64n, op, a, b)
  %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.extend(False{}, Ex.Wasm.bool(c)), Some{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(c)}},
    Sim.extend_bool(c)) :
    {Sim.run.next(Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.Got{_, Ex.Wasm.Store.bits(s)}, stack, s), rest, labels, results, locals),
      f2 => s2 => Ex.Wasm.Step.next{f2, s2}) ==
      Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(c)}, stack}, locals}, s} : Ex.Wasm.Step}
  %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
    {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(c)}, stack}, locals}, _} ==
      Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(c)}, stack}, locals}, s} : Ex.Wasm.Step}
  {==}

# Theorem 1: Exact simulation for all 14 `Bir.Op` operations.
def Sim.op_sim(
  op: Ir.Bir.Op, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +results: Nat, +a: Word(64n), +b: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>,
  +s: Ex.Wasm.Store
) -> {Sim.run(Sim.op_steps(op), fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_op(op), rest), labels, results,
          Con{Sx.Wasm.Value.i64{b}, Con{Sx.Wasm.Value.i64{a}, stack}}, locals}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.eval_op(op, a, b)}, stack}, locals}, s}
      : Ex.Wasm.Step}:
  match op:
    case Ir.Bir.Op.add{}:
      %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.add(64n, a, b)}, stack}, locals}, _} ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.add(64n, a, b)}, stack}, locals}, s} : Ex.Wasm.Step}
      {==}
    case Ir.Bir.Op.sub{}:
      %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.sub(64n, a, b)}, stack}, locals}, _} ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.sub(64n, a, b)}, stack}, locals}, s} : Ex.Wasm.Step}
      {==}
    case Ir.Bir.Op.mul{}:
      %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.mul(64n, a, b)}, stack}, locals}, _} ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.mul(64n, a, b)}, stack}, locals}, s} : Ex.Wasm.Step}
      {==}
    case Ir.Bir.Op.and{}:
      %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.and(64n, a, b)}, stack}, locals}, _} ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.and(64n, a, b)}, stack}, locals}, s} : Ex.Wasm.Step}
      {==}
    case Ir.Bir.Op.or{}:
      %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.or(64n, a, b)}, stack}, locals}, _} ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.or(64n, a, b)}, stack}, locals}, s} : Ex.Wasm.Step}
      {==}
    case Ir.Bir.Op.xor{}:
      %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.xor(64n, a, b)}, stack}, locals}, _} ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Word.xor(64n, a, b)}, stack}, locals}, s} : Ex.Wasm.Step}
      {==}
    case Ir.Bir.Op.shl{}:
      %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{In.Int.shl(64n, a, b)}, stack}, locals}, _} ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.shl_n(Sm.Sem.shift_amt(b), a)}, stack}, locals}, s} : Ex.Wasm.Step}
      %Equal.sym(Word(64n), In.Int.shl(64n, a, b), Sm.Sem.shl_n(Sm.Sem.shift_amt(b), a), Sim.int_shl_eq(a, b)) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{_}, stack}, locals}, s} ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.shl_n(Sm.Sem.shift_amt(b), a)}, stack}, locals}, s} : Ex.Wasm.Step}
      {==}
    case Ir.Bir.Op.shr_u{}:
      %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{In.Int.shr_u(64n, a, b)}, stack}, locals}, _} ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.shr_n(Sm.Sem.shift_amt(b), a)}, stack}, locals}, s} : Ex.Wasm.Step}
      %Equal.sym(Word(64n), In.Int.shr_u(64n, a, b), Sm.Sem.shr_n(Sm.Sem.shift_amt(b), a), Sim.int_shr_u_eq(a, b)) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{_}, stack}, locals}, s} ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.shr_n(Sm.Sem.shift_amt(b), a)}, stack}, locals}, s} : Ex.Wasm.Step}
      {==}
    case Ir.Bir.Op.eq{}:
      Sim.step_relop_extend(fx, Sx.Wasm.Relop.eq{}, rest, labels, results, a, b, stack, locals, s)
    case Ir.Bir.Op.ne{}:
      Sim.step_relop_extend(fx, Sx.Wasm.Relop.ne{}, rest, labels, results, a, b, stack, locals, s)
    case Ir.Bir.Op.lt_u{}:
      Sim.step_relop_extend(fx, Sx.Wasm.Relop.lt{False{}}, rest, labels, results, a, b, stack, locals, s)
    case Ir.Bir.Op.le_u{}:
      %Sim.cmp_le_not_gt(Word.cmp(64n, a, b)) :
        {Sim.run(2n, fx,
            Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_op(Ir.Bir.Op.le_u{}), rest), labels, results,
              Con{Sx.Wasm.Value.i64{b}, Con{Sx.Wasm.Value.i64{a}, stack}}, locals}, s) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(_)}, stack}, locals}, s} : Ex.Wasm.Step}
      Sim.step_relop_extend(fx, Sx.Wasm.Relop.le{False{}}, rest, labels, results, a, b, stack, locals, s)
    case Ir.Bir.Op.gt_u{}:
      Sim.step_relop_extend(fx, Sx.Wasm.Relop.gt{False{}}, rest, labels, results, a, b, stack, locals, s)
    case Ir.Bir.Op.ge_u{}:
      %Sim.cmp_ge_not_lt(Word.cmp(64n, a, b)) :
        {Sim.run(2n, fx,
            Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_op(Ir.Bir.Op.ge_u{}), rest), labels, results,
              Con{Sx.Wasm.Value.i64{b}, Con{Sx.Wasm.Value.i64{a}, stack}}, locals}, s) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(_)}, stack}, locals}, s} : Ex.Wasm.Step}
      Sim.step_relop_extend(fx, Sx.Wasm.Relop.ge{False{}}, rest, labels, results, a, b, stack, locals, s)

# 5. Register / Local Bank Correspondence
# ---------------------------------------

def Sim.locals_of(regs: List<&2, Word(64n)>) -> List<&2, Sx.Wasm.Value>:
  match regs:
    case Nil{}:
      Nil{}
    case Con{w, rest}:
      Con{Sx.Wasm.Value.i64{w}, Sim.locals_of(rest)}

def Sim.nth(-A: Data, xs: List<&2, A>, i: Nat) -> Maybe<&2, A>:
  match xs i:
    case Nil{} _:
      None{}
    case Con{x, _} 0n:
      Some{x}
    case Con{_, rest} 1n+j:
      Sim.nth(A, rest, j)

def Sim.list_set(-A: Data, xs: List<&2, A>, i: Nat, +y: A) -> List<&2, A>:
  match xs i:
    case Nil{} _:
      Nil{}
    case Con{_, rest} 0n:
      Con{y, rest}
    case Con{x, rest} 1n+j:
      Con{x, Sim.list_set(A, rest, j, y)}

def Sim.cmp_fin_eq(x: Bool, y: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      h
    case EQ{}:
      {==}
    case GT{}:
      h

def Sim.cmp_fin_bit(c: Cmp, x: Bool, y: Bool, h: {Cmp.is_eq(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> {x == y : Bool}:
  match c x y:
    case LT{} _ _:
      Sim.ft({x == y : Bool}, h)
    case GT{} _ _:
      Sim.ft({x == y : Bool}, h)
    case EQ{} True{} True{}:
      {==}
    case EQ{} False{} False{}:
      {==}
    case EQ{} True{} False{}:
      Sim.ft({True{} == False{} : Bool}, h)
    case EQ{} False{} True{}:
      Sim.ft({False{} == True{} : Bool}, h)

def Sim.word_cmp_eq(n: Nat, a: Word(n), b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +at} WCon{+y, +bt}:
      +c = Word.cmp(p, at, bt)
      %Sim.cmp_fin_bit(c, x, y, h) : {WCon{x, at} == WCon{_, bt} : Word(1n+p)}
      %Sim.word_cmp_eq(p, at, bt, Sim.cmp_fin_eq(x, y, c, h)) : {WCon{x, at} == WCon{x, _} : Word(1n+p)}
      {==}

def Sim.u32_zero_to_nat(u: U32, h: {U32.is_zero(u) == True{} : Bool}) -> {U32.to_nat(u) == 0n : Nat}:
  match u:
    case U32{+w}:
      %Equal.sym(Word(32n), w, Word.zero(32n), Sim.word_cmp_eq(32n, w, Word.zero(32n), h)) : {Word.to_nat(32n, _) == 0n : Nat}
      {==}

def Sim.word_adc_sub_zero_t(n: Nat, w: Word(n)) -> {Word.adc(n, w, Word.zero(n), True{}, True{}) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, Sim.word_adc_sub_zero_t(p, t))
    case 1n+(+p) WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, Sim.word_adc_sub_zero_t(p, t))

def Sim.word_sub_one(p: Nat, w: Word(1n+p)) ->
  {Word.sub(1n+p, w, WCon{True{}, Word.zero(p)}) == Word.adc(1n+p, w, Word.zero(1n+p), True{}, False{}) : Word(1n+p)}:
  match w:
    case WCon{False{}, _}:
      {==}
    case WCon{True{}, _}:
      {==}

def Sim.cmp_fin_ff(c: Cmp) -> {Cmp.is_eq(c) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def Sim.word_dec_to_nat(n: Nat, w: Word(n), h: {Cmp.is_eq(Word.cmp(n, w, Word.zero(n))) == False{} : Bool}) ->
  {Word.to_nat(n, w) == 1n+Word.to_nat(n, Word.adc(n, w, Word.zero(n), True{}, False{})) : Nat}:
  match n w:
    case 0n WNil{}:
      Sim.tf({0n == 1n : Nat}, h)
    case 1n+(+p) WCon{True{}, +t}:
      %Equal.sym(Word(p), Word.adc(p, t, Word.zero(p), True{}, True{}), t, Sim.word_adc_sub_zero_t(p, t)) :
        {1n+Nat.double(Word.to_nat(p, t)) == 1n+Nat.double(Word.to_nat(p, _)) : Nat}
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, t, Word.zero(p))),
        Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t, Word.zero(p)))), False{},
        Sim.cmp_fin_ff(Word.cmp(p, t, Word.zero(p))), h)
      Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(p, t), 1n+Word.to_nat(p, Word.adc(p, t, Word.zero(p), True{}, False{})),
        Sim.word_dec_to_nat(p, t, ht))

def Sim.u32_nonzero_sub1(u: U32, h: {U32.is_zero(u) == False{} : Bool}) -> {U32.to_nat(u) == 1n+U32.to_nat(U32.sub(u, 1)) : Nat}:
  match u:
    case U32{+w}:
      %Equal.sym(Word(32n), Word.sub(32n, w, WCon{True{}, Word.zero(31n)}), Word.adc(32n, w, Word.zero(32n), True{}, False{}),
        Sim.word_sub_one(31n, w)) : {Word.to_nat(32n, w) == 1n+Word.to_nat(32n, _) : Nat}
      Sim.word_dec_to_nat(32n, w, h)

def Sim.wasm_at_nth.if(
  -A: Data, z: Bool, +x: A, +rest: List<&2, A>, +u: U32,
  ez: {U32.is_zero(u) == z : Bool},
  ih: {Ex.Wasm.at(A, rest, U32.sub(u, 1)) == Sim.nth(A, rest, U32.to_nat(U32.sub(u, 1))) : Maybe<&2, A>}
) -> {Ex.Wasm.at.if(A, z, x, v => Ex.Wasm.at(A, rest, U32.sub(u, 1))) == Sim.nth(A, Con{x, rest}, U32.to_nat(u)) : Maybe<&2, A>}:
  match z:
    case True{}:
      %Equal.sym(Nat, U32.to_nat(u), 0n, Sim.u32_zero_to_nat(u, ez)) : {Some{x} == Sim.nth(A, Con{x, rest}, _) : Maybe<&2, A>}
      {==}
    case False{}:
      %Equal.sym(Nat, U32.to_nat(u), 1n+U32.to_nat(U32.sub(u, 1)), Sim.u32_nonzero_sub1(u, ez)) :
        {Ex.Wasm.at(A, rest, U32.sub(u, 1)) == Sim.nth(A, Con{x, rest}, _) : Maybe<&2, A>}
      ih

def Sim.wasm_at_nth(-A: Data, xs: List<&2, A>, +u: U32) -> {Ex.Wasm.at(A, xs, u) == Sim.nth(A, xs, U32.to_nat(u)) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Sim.wasm_at_nth.if(A, U32.is_zero(u), x, rest, u, {==}, Sim.wasm_at_nth(A, rest, U32.sub(u, 1)))

def Sim.wasm_put_set.if(
  -A: Data, z: Bool, +x: A, +y: A, +rest: List<&2, A>, +u: U32,
  ez: {U32.is_zero(u) == z : Bool},
  ih: {Ex.Wasm.put(A, rest, U32.sub(u, 1), y) == Sim.list_set(A, rest, U32.to_nat(U32.sub(u, 1)), y) : List<&2, A>}
) -> {Ex.Wasm.put.if(A, z, x, y, rest, v => Ex.Wasm.put(A, rest, U32.sub(u, 1), y)) ==
      Sim.list_set(A, Con{x, rest}, U32.to_nat(u), y) : List<&2, A>}:
  match z:
    case True{}:
      %Equal.sym(Nat, U32.to_nat(u), 0n, Sim.u32_zero_to_nat(u, ez)) : {Con{y, rest} == Sim.list_set(A, Con{x, rest}, _, y) : List<&2, A>}
      {==}
    case False{}:
      %Equal.sym(Nat, U32.to_nat(u), 1n+U32.to_nat(U32.sub(u, 1)), Sim.u32_nonzero_sub1(u, ez)) :
        {Con{x, Ex.Wasm.put(A, rest, U32.sub(u, 1), y)} == Sim.list_set(A, Con{x, rest}, _, y) : List<&2, A>}
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{x, r},
        Ex.Wasm.put(A, rest, U32.sub(u, 1), y), Sim.list_set(A, rest, U32.to_nat(U32.sub(u, 1)), y), ih)

def Sim.wasm_put_set(-A: Data, xs: List<&2, A>, +u: U32, +y: A) ->
  {Ex.Wasm.put(A, xs, u, y) == Sim.list_set(A, xs, U32.to_nat(u), y) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Sim.wasm_put_set.if(A, U32.is_zero(u), x, y, rest, u, {==}, Sim.wasm_put_set(A, rest, U32.sub(u, 1), y))

def Sim.nth_locals_of(regs: List<&2, Word(64n)>, r: Nat, h: {Nat.is_lt(r, List.length(&2, Word(64n), regs)) == True{} : Bool}) ->
  {Sim.nth(Sx.Wasm.Value, Sim.locals_of(regs), r) == Some{Sx.Wasm.Value.i64{Sm.Sem.reg_get(regs, r)}} : Maybe<&2, Sx.Wasm.Value>}:
  match regs r:
    case Nil{} 0n:
      Sim.ft({None{} == Some{Sx.Wasm.Value.i64{Word.zero(64n)}} : Maybe<&2, Sx.Wasm.Value>}, h)
    case Nil{} 1n+_:
      Sim.ft({None{} == Some{Sx.Wasm.Value.i64{Word.zero(64n)}} : Maybe<&2, Sx.Wasm.Value>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      Sim.nth_locals_of(rest, j, h)

def Sim.list_set_locals_of(regs: List<&2, Word(64n)>, r: Nat, +v: Word(64n),
  h: {Nat.is_lt(r, List.length(&2, Word(64n), regs)) == True{} : Bool}
) -> {Sim.list_set(Sx.Wasm.Value, Sim.locals_of(regs), r, Sx.Wasm.Value.i64{v}) == Sim.locals_of(Sm.Sem.reg_set(regs, r, v)) : List<&2, Sx.Wasm.Value>}:
  match regs r:
    case Nil{} 0n:
      Sim.ft({Nil{} == [Sx.Wasm.Value.i64{v}] : List<&2, Sx.Wasm.Value>}, h)
    case Nil{} 1n+j:
      Sim.ft({Nil{} == Con{Sx.Wasm.Value.i64{Word.zero(64n)}, Sim.locals_of(Sm.Sem.reg_set(Nil{}, j, v))} : List<&2, Sx.Wasm.Value>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{w, rest} 1n+j:
      Equal.cong(List<&2, Sx.Wasm.Value>, List<&2, Sx.Wasm.Value>, t => Con{Sx.Wasm.Value.i64{w}, t},
        Sim.list_set(Sx.Wasm.Value, Sim.locals_of(rest), j, Sx.Wasm.Value.i64{v}),
        Sim.locals_of(Sm.Sem.reg_set(rest, j, v)),
        Sim.list_set_locals_of(rest, j, v, h))

def Sim.reg_get_ok(+regs: List<&2, Word(64n)>, +r: Nat,
  hlt: {Nat.is_lt(r, List.length(&2, Word(64n), regs)) == True{} : Bool},
  heq: {Nat.is_eq(U32.to_nat(U32.from_nat(r)), r) == True{} : Bool}
) -> {Ex.Wasm.at(Sx.Wasm.Value, Sim.locals_of(regs), U32.from_nat(r)) == Some{Sx.Wasm.Value.i64{Sm.Sem.reg_get(regs, r)}} : Maybe<&2, Sx.Wasm.Value>}:
  Equal.trans(Maybe<&2, Sx.Wasm.Value>,
    Ex.Wasm.at(Sx.Wasm.Value, Sim.locals_of(regs), U32.from_nat(r)),
    Sim.nth(Sx.Wasm.Value, Sim.locals_of(regs), U32.to_nat(U32.from_nat(r))),
    Some{Sx.Wasm.Value.i64{Sm.Sem.reg_get(regs, r)}},
    Sim.wasm_at_nth(Sx.Wasm.Value, Sim.locals_of(regs), U32.from_nat(r)),
    (%Equal.sym(Nat, U32.to_nat(U32.from_nat(r)), r, Sim.nat_is_eq_true(U32.to_nat(U32.from_nat(r)), r, heq)) :
      {Sim.nth(Sx.Wasm.Value, Sim.locals_of(regs), _) == Some{Sx.Wasm.Value.i64{Sm.Sem.reg_get(regs, r)}} : Maybe<&2, Sx.Wasm.Value>};
     Sim.nth_locals_of(regs, r, hlt)))

def Sim.reg_set_ok(+regs: List<&2, Word(64n)>, +r: Nat, +v: Word(64n),
  hlt: {Nat.is_lt(r, List.length(&2, Word(64n), regs)) == True{} : Bool},
  heq: {Nat.is_eq(U32.to_nat(U32.from_nat(r)), r) == True{} : Bool}
) -> {Ex.Wasm.put(Sx.Wasm.Value, Sim.locals_of(regs), U32.from_nat(r), Sx.Wasm.Value.i64{v}) == Sim.locals_of(Sm.Sem.reg_set(regs, r, v)) : List<&2, Sx.Wasm.Value>}:
  Equal.trans(List<&2, Sx.Wasm.Value>,
    Ex.Wasm.put(Sx.Wasm.Value, Sim.locals_of(regs), U32.from_nat(r), Sx.Wasm.Value.i64{v}),
    Sim.list_set(Sx.Wasm.Value, Sim.locals_of(regs), U32.to_nat(U32.from_nat(r)), Sx.Wasm.Value.i64{v}),
    Sim.locals_of(Sm.Sem.reg_set(regs, r, v)),
    Sim.wasm_put_set(Sx.Wasm.Value, Sim.locals_of(regs), U32.from_nat(r), Sx.Wasm.Value.i64{v}),
    (%Equal.sym(Nat, U32.to_nat(U32.from_nat(r)), r, Sim.nat_is_eq_true(U32.to_nat(U32.from_nat(r)), r, heq)) :
      {Sim.list_set(Sx.Wasm.Value, Sim.locals_of(regs), _, Sx.Wasm.Value.i64{v}) == Sim.locals_of(Sm.Sem.reg_set(regs, r, v)) : List<&2, Sx.Wasm.Value>};
     Sim.list_set_locals_of(regs, r, v, hlt)))

# 6. Linear Memory Correspondence & 80/64/32-Bit Address Proofs
# -------------------------------------------------------------

# Maximum valid page count for a 32-bit Wasm memory (2^16 = 65536 pages = 2^32 bytes).
def Sim.max_pages32() -> Word(64n):
  Sd.Word.cat(16n, 48n, Word.zero(16n), WCon{True{}, Word.zero(47n)})

# 2^32 as an 80-bit word.
def Sim.pow2_32_80() -> Word(80n):
  Sd.Word.cat(32n, 48n, Word.zero(32n), WCon{True{}, Word.zero(47n)})

# Canonical 32-bit Wasm.Bytes trie & canonical projection of Bir flat memory
def Sim.node_norm(lo: Mm.Wasm.Bytes, hi: Mm.Wasm.Bytes) -> Mm.Wasm.Bytes:
  match lo hi:
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.zero{}:
      Mm.Wasm.Bytes.zero{}
    case a b:
      Mm.Wasm.Bytes.node{a, b}

def Sim.byte_norm(+b: Word(8n)) -> Mm.Wasm.Bytes:
  Bool.pick(Mm.Wasm.Bytes, Sd.Word.is_zero(8n, b), Mm.Wasm.Bytes.zero{}, Mm.Wasm.Bytes.byte{b})

def Sim.bytes_canon(d: Nat, m: Mm.Wasm.Bytes) -> Mm.Wasm.Bytes:
  match d m:
    case 0n Mm.Wasm.Bytes.byte{b}:
      Sim.byte_norm(b)
    case 0n _:
      Mm.Wasm.Bytes.zero{}
    case 1n+(+p) Mm.Wasm.Bytes.node{lo, hi}:
      Sim.node_norm(Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi))
    case 1n+_ _:
      Mm.Wasm.Bytes.zero{}

def Sim.evens(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, Nil{}}:
      Con{x, Nil{}}
    case Con{x, Con{_, rest}}:
      Con{x, Sim.evens(rest)}

def Sim.odds(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, Nil{}}:
      Nil{}
    case Con{_, Con{y, rest}}:
      Con{y, Sim.odds(rest)}

def Sim.trim.cons(+b: Word(8n), rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match rest:
    case Nil{}:
      Bool.pick(List<&2, Word(8n)>, Sd.Word.is_zero(8n, b), Nil{}, Con{b, Nil{}})
    case Con{h, t}:
      Con{b, Con{h, t}}

def Sim.trim(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Sim.trim.cons(b, Sim.trim(rest))

def Sim.mem_trie(d: Nat, xs: List<&2, Word(8n)>) -> Mm.Wasm.Bytes:
  match d xs:
    case 0n Nil{}:
      Mm.Wasm.Bytes.zero{}
    case 0n Con{b, _}:
      Sim.byte_norm(b)
    case 1n+_ Nil{}:
      Mm.Wasm.Bytes.zero{}
    case 1n+(+p) Con{+b, +rest}:
      Sim.node_norm(
        Sim.mem_trie(p, Sim.trim(Sim.evens(Con{b, rest}))),
        Sim.mem_trie(p, Sim.trim(Sim.odds(Con{b, rest}))))

def Sim.mem_trie_zero(xs: List<&2, Word(8n)>) ->
  {Sim.mem_trie(0n, xs) == Sim.byte_norm(Sm.Sem.byte_get(xs, 0n)) : Mm.Wasm.Bytes}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def Sim.mem_trie_nil(d: Nat) -> {Sim.mem_trie(d, Nil{}) == Mm.Wasm.Bytes.zero{} : Mm.Wasm.Bytes}:
  match d:
    case 0n: {==}
    case 1n+_: {==}

def Sim.mem_trie_succ(+p: Nat, xs: List<&2, Word(8n)>) ->
  {Sim.mem_trie(1n+p, xs) == Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))) : Mm.Wasm.Bytes}:
  match xs:
    case Nil{}:
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(p, Nil{}), Mm.Wasm.Bytes.zero{}, Sim.mem_trie_nil(p)) :
        {Mm.Wasm.Bytes.zero{} == Sim.node_norm(_, _) : Mm.Wasm.Bytes}
      {==}
    case Con{_, _}: {==}

# Data-kinded memory agreement: Wasm 32-bit memory `bytes` has the exact same
# canonical byte contents as Bir flat memory `mem`.
def Sim.MemAgree(mem: List<&2, Word(8n)>, bytes: Mm.Wasm.Bytes) -> Data:
  {Sim.bytes_canon(32n, bytes) == Sim.mem_trie(32n, mem) : Mm.Wasm.Bytes}

# Word comparison & Nat.cmp bridge
def Sim.tn(b: Bool, n: Nat) -> Nat:
  match b:
    case False{}:
      Nat.double(n)
    case True{}:
      1n+Nat.double(n)

def Sim.nat_cmp_double(a: Nat, b: Nat) -> {Nat.cmp(Nat.double(a), Nat.double(b)) == Nat.cmp(a, b) : Cmp}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: Sim.nat_cmp_double(p, q)

def Sim.nat_cmp_double_lt(a: Nat, b: Nat) -> {Nat.cmp(Nat.double(a), 1n+Nat.double(b)) == Word.cmp.fin(False{}, True{}, Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: Sim.nat_cmp_double_lt(p, q)

def Sim.nat_cmp_double_gt(a: Nat, b: Nat) -> {Nat.cmp(1n+Nat.double(a), Nat.double(b)) == Word.cmp.fin(True{}, False{}, Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: Sim.nat_cmp_double_gt(p, q)

def Sim.cmp_fin_same(x: Bool, c: Cmp) -> {Word.cmp.fin(x, x, c) == c : Cmp}:
  match x c:
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def Sim.nat_cmp_tn(x: Bool, y: Bool, +a: Nat, +b: Nat) -> {Nat.cmp(Sim.tn(x, a), Sim.tn(y, b)) == Word.cmp.fin(x, y, Nat.cmp(a, b)) : Cmp}:
  match x y:
    case False{} False{}:
      Equal.trans(Cmp, Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), Word.cmp.fin(False{}, False{}, Nat.cmp(a, b)),
        Sim.nat_cmp_double(a, b), Equal.sym(Cmp, Word.cmp.fin(False{}, False{}, Nat.cmp(a, b)), Nat.cmp(a, b), Sim.cmp_fin_same(False{}, Nat.cmp(a, b))))
    case True{} True{}:
      Equal.trans(Cmp, Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), Word.cmp.fin(True{}, True{}, Nat.cmp(a, b)),
        Sim.nat_cmp_double(a, b), Equal.sym(Cmp, Word.cmp.fin(True{}, True{}, Nat.cmp(a, b)), Nat.cmp(a, b), Sim.cmp_fin_same(True{}, Nat.cmp(a, b))))
    case False{} True{}:
      Sim.nat_cmp_double_lt(a, b)
    case True{} False{}:
      Sim.nat_cmp_double_gt(a, b)

def Sim.word_to_nat_tn(-p: Nat, b: Bool, t: Word(p)) -> {Word.to_nat(1n+p, WCon{b, t}) == Sim.tn(b, Word.to_nat(p, t)) : Nat}:
  match b:
    case False{}: {==}
    case True{}: {==}

def Sim.word_cmp_nat(n: Nat, a: Word(n), b: Word(n)) -> {Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)) == Word.cmp(n, a, b) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +at} WCon{+y, +bt}:
      %Equal.sym(Nat, Word.to_nat(1n+p, WCon{x, at}), Sim.tn(x, Word.to_nat(p, at)), Sim.word_to_nat_tn(p, x, at)) :
        {Nat.cmp(_, Word.to_nat(1n+p, WCon{y, bt})) == Word.cmp.fin(x, y, Word.cmp(p, at, bt)) : Cmp}
      %Equal.sym(Nat, Word.to_nat(1n+p, WCon{y, bt}), Sim.tn(y, Word.to_nat(p, bt)), Sim.word_to_nat_tn(p, y, bt)) :
        {Nat.cmp(Sim.tn(x, Word.to_nat(p, at)), _) == Word.cmp.fin(x, y, Word.cmp(p, at, bt)) : Cmp}
      Equal.trans(Cmp,
        Nat.cmp(Sim.tn(x, Word.to_nat(p, at)), Sim.tn(y, Word.to_nat(p, bt))),
        Word.cmp.fin(x, y, Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))),
        Word.cmp.fin(x, y, Word.cmp(p, at, bt)),
        Sim.nat_cmp_tn(x, y, Word.to_nat(p, at), Word.to_nat(p, bt)),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(x, y, c), Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)), Word.cmp(p, at, bt),
          Sim.word_cmp_nat(p, at, bt)))

def Sim.nat_cmp_le_trans(a: Nat, b: Nat, c: Nat,
  h1: {Cmp.is_le(Nat.cmp(a, b)) == True{} : Bool},
  h2: {Cmp.is_le(Nat.cmp(b, c)) == True{} : Bool}
) -> {Cmp.is_le(Nat.cmp(a, c)) == True{} : Bool}:
  match a b c:
    case 0n _ 0n: {==}
    case 0n _ 1n+_: {==}
    case 1n+ap 0n _: Sim.ft({Cmp.is_le(Nat.cmp(1n+ap, c)) == True{} : Bool}, h1)
    case 1n+_ 1n+_ 0n: Sim.ft({False{} == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp: Sim.nat_cmp_le_trans(ap, bp, cp, h1, h2)

def Sim.nat_cmp_lt_le_trans(a: Nat, b: Nat, c: Nat,
  h1: {Cmp.is_lt(Nat.cmp(a, b)) == True{} : Bool},
  h2: {Cmp.is_le(Nat.cmp(b, c)) == True{} : Bool}
) -> {Cmp.is_lt(Nat.cmp(a, c)) == True{} : Bool}:
  match a b c:
    case 0n 0n _: Sim.ft({Cmp.is_lt(Nat.cmp(0n, c)) == True{} : Bool}, h1)
    case 0n 1n+_ 0n: Sim.ft({False{} == True{} : Bool}, h2)
    case 0n 1n+_ 1n+_: {==}
    case 1n+ap 0n _: Sim.ft({Cmp.is_lt(Nat.cmp(1n+ap, c)) == True{} : Bool}, h1)
    case 1n+_ 1n+_ 0n: Sim.ft({False{} == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp: Sim.nat_cmp_lt_le_trans(ap, bp, cp, h1, h2)

def Sim.word_cmp_le_trans(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n),
  h1: {Cmp.is_le(Word.cmp(n, a, b)) == True{} : Bool},
  h2: {Cmp.is_le(Word.cmp(n, b, c)) == True{} : Bool}
) -> {Cmp.is_le(Word.cmp(n, a, c)) == True{} : Bool}:
  +e1 = Equal.trans(Bool, Cmp.is_le(Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b))), Cmp.is_le(Word.cmp(n, a, b)), True{},
    Equal.cong(Cmp, Bool, x => Cmp.is_le(x), Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)), Word.cmp(n, a, b), Sim.word_cmp_nat(n, a, b)), h1)
  +e2 = Equal.trans(Bool, Cmp.is_le(Nat.cmp(Word.to_nat(n, b), Word.to_nat(n, c))), Cmp.is_le(Word.cmp(n, b, c)), True{},
    Equal.cong(Cmp, Bool, x => Cmp.is_le(x), Nat.cmp(Word.to_nat(n, b), Word.to_nat(n, c)), Word.cmp(n, b, c), Sim.word_cmp_nat(n, b, c)), h2)
  Equal.trans(Bool, Cmp.is_le(Word.cmp(n, a, c)), Cmp.is_le(Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, c))), True{},
    Equal.cong(Cmp, Bool, x => Cmp.is_le(x), Word.cmp(n, a, c), Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, c)),
      Equal.sym(Cmp, Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, c)), Word.cmp(n, a, c), Sim.word_cmp_nat(n, a, c))),
    Sim.nat_cmp_le_trans(Word.to_nat(n, a), Word.to_nat(n, b), Word.to_nat(n, c), e1, e2))

def Sim.word_cmp_lt_le_trans(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n),
  h1: {Cmp.is_lt(Word.cmp(n, a, b)) == True{} : Bool},
  h2: {Cmp.is_le(Word.cmp(n, b, c)) == True{} : Bool}
) -> {Cmp.is_lt(Word.cmp(n, a, c)) == True{} : Bool}:
  +e1 = Equal.trans(Bool, Cmp.is_lt(Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b))), Cmp.is_lt(Word.cmp(n, a, b)), True{},
    Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)), Word.cmp(n, a, b), Sim.word_cmp_nat(n, a, b)), h1)
  +e2 = Equal.trans(Bool, Cmp.is_le(Nat.cmp(Word.to_nat(n, b), Word.to_nat(n, c))), Cmp.is_le(Word.cmp(n, b, c)), True{},
    Equal.cong(Cmp, Bool, x => Cmp.is_le(x), Nat.cmp(Word.to_nat(n, b), Word.to_nat(n, c)), Word.cmp(n, b, c), Sim.word_cmp_nat(n, b, c)), h2)
  Equal.trans(Bool, Cmp.is_lt(Word.cmp(n, a, c)), Cmp.is_lt(Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, c))), True{},
    Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), Word.cmp(n, a, c), Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, c)),
      Equal.sym(Cmp, Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, c)), Word.cmp(n, a, c), Sim.word_cmp_nat(n, a, c))),
    Sim.nat_cmp_lt_le_trans(Word.to_nat(n, a), Word.to_nat(n, b), Word.to_nat(n, c), e1, e2))

def Sim.word_split_cat(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) ->
  {Sd.Word.cat(n, m, Sd.Word.low(n, m, w), Sd.Word.high(n, m, w)) == w : Word(Nat.add(n, m))}:
  match n w:
    case 0n _: {==}
    case 1n+p WCon{h, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{h, r},
        Sd.Word.cat(p, m, Sd.Word.low(p, m, t), Sd.Word.high(p, m, t)), t, Sim.word_split_cat(p, m, t))

def Sim.cmp_seq(lo: Cmp, hi: Cmp) -> Cmp:
  match hi:
    case LT{}: LT{}
    case EQ{}: lo
    case GT{}: GT{}

def Sim.cmp_fin_seq(x: Bool, y: Bool, lo: Cmp, hi: Cmp) ->
  {Word.cmp.fin(x, y, Sim.cmp_seq(lo, hi)) == Sim.cmp_seq(Word.cmp.fin(x, y, lo), hi) : Cmp}:
  match hi:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def Sim.cmp_seq_eq_l(c: Cmp) -> {Sim.cmp_seq(EQ{}, c) == c : Cmp}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def Sim.word_cmp_cat(k: Nat, +m: Nat, a1: Word(k), +a2: Word(m), b1: Word(k), +b2: Word(m)) ->
  {Word.cmp(Nat.add(k, m), Sd.Word.cat(k, m, a1, a2), Sd.Word.cat(k, m, b1, b2)) ==
    Sim.cmp_seq(Word.cmp(k, a1, b1), Word.cmp(m, a2, b2)) : Cmp}:
  match k a1 b1:
    case 0n WNil{} WNil{}:
      Equal.sym(Cmp, Sim.cmp_seq(EQ{}, Word.cmp(m, a2, b2)), Word.cmp(m, a2, b2), Sim.cmp_seq_eq_l(Word.cmp(m, a2, b2)))
    case 1n+(+p) WCon{+x, +t1} WCon{+y, +t2}:
      Equal.trans(Cmp,
        Word.cmp.fin(x, y, Word.cmp(Nat.add(p, m), Sd.Word.cat(p, m, t1, a2), Sd.Word.cat(p, m, t2, b2))),
        Word.cmp.fin(x, y, Sim.cmp_seq(Word.cmp(p, t1, t2), Word.cmp(m, a2, b2))),
        Sim.cmp_seq(Word.cmp.fin(x, y, Word.cmp(p, t1, t2)), Word.cmp(m, a2, b2)),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(x, y, c),
          Word.cmp(Nat.add(p, m), Sd.Word.cat(p, m, t1, a2), Sd.Word.cat(p, m, t2, b2)),
          Sim.cmp_seq(Word.cmp(p, t1, t2), Word.cmp(m, a2, b2)),
          Sim.word_cmp_cat(p, m, t1, a2, t2, b2)),
        Sim.cmp_fin_seq(x, y, Word.cmp(p, t1, t2), Word.cmp(m, a2, b2)))

def Sim.nlt_zero_fin(c: Cmp, x: Bool, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(x, False{}, c)) == False{} : Bool}:
  match c x:
    case LT{} _: Sim.tf({True{} == False{} : Bool}, h)
    case GT{} _: {==}
    case EQ{} False{}: {==}
    case EQ{} True{}: {==}

def Sim.word_nlt_zero(n: Nat, w: Word(n)) -> {Cmp.is_lt(Word.cmp(n, w, Word.zero(n))) == False{} : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+(+p) WCon{x, +t}: Sim.nlt_zero_fin(Word.cmp(p, t, Word.zero(p)), x, Sim.word_nlt_zero(p, t))

def Sim.word_lt_one_fin_eq(c: Cmp, x: Bool, hnlt: {Cmp.is_lt(c) == False{} : Bool},
  h: {Cmp.is_lt(Word.cmp.fin(x, True{}, c)) == True{} : Bool}
) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c x:
    case LT{} _: Sim.tf({False{} == True{} : Bool}, hnlt)
    case GT{} _: h
    case EQ{} False{}: {==}
    case EQ{} True{}: Sim.ft({True{} == True{} : Bool}, h)

def Sim.word_lt_one_fin_bit(c: Cmp, x: Bool, hnlt: {Cmp.is_lt(c) == False{} : Bool},
  h: {Cmp.is_lt(Word.cmp.fin(x, True{}, c)) == True{} : Bool}
) -> {x == False{} : Bool}:
  match c x:
    case LT{} _: Sim.tf({x == False{} : Bool}, hnlt)
    case GT{} _: Sim.ft({x == False{} : Bool}, h)
    case EQ{} False{}: {==}
    case EQ{} True{}: Sim.ft({True{} == False{} : Bool}, h)

def Sim.word_lt_one(+m: Nat, w: Word(1n+m), +h: {Cmp.is_lt(Word.cmp(1n+m, w, WCon{True{}, Word.zero(m)})) == True{} : Bool}) ->
  {w == Word.zero(1n+m) : Word(1n+m)}:
  match w:
    case WCon{+x, +t}:
      +heq = Sim.word_lt_one_fin_eq(Word.cmp(m, t, Word.zero(m)), x, Sim.word_nlt_zero(m, t), h)
      +hx = Sim.word_lt_one_fin_bit(Word.cmp(m, t, Word.zero(m)), x, Sim.word_nlt_zero(m, t), h)
      %Equal.sym(Bool, x, False{}, hx) : {WCon{_, t} == WCon{False{}, Word.zero(m)} : Word(1n+m)}
      %Equal.sym(Word(m), t, Word.zero(m), Sim.word_cmp_eq(m, t, Word.zero(m), heq)) : {WCon{False{}, _} == WCon{False{}, Word.zero(m)} : Word(1n+m)}
      {==}

def Sim.cmp_seq_lt_of_nlt(lo: Cmp, hi: Cmp, hnlt: {Cmp.is_lt(lo) == False{} : Bool},
  h: {Cmp.is_lt(Sim.cmp_seq(lo, hi)) == True{} : Bool}
) -> {Cmp.is_lt(hi) == True{} : Bool}:
  match hi:
    case LT{}: {==}
    case GT{}: h
    case EQ{}:
      Sim.tf({False{} == True{} : Bool}, Equal.trans(Bool, True{}, Cmp.is_lt(lo), False{}, Equal.sym(Bool, Cmp.is_lt(lo), True{}, h), hnlt))

def Sim.lt_pow2_32_high_zero(+w: Word(80n), h: {Cmp.is_lt(Word.cmp(80n, w, Sim.pow2_32_80())) == True{} : Bool}) ->
  {Sd.Word.high(32n, 48n, w) == Word.zero(48n) : Word(48n)}:
  +lo = Sd.Word.low(32n, 48n, w)
  +hi = Sd.Word.high(32n, 48n, w)
  +ec = Equal.trans(Cmp,
    Word.cmp(80n, w, Sim.pow2_32_80()),
    Word.cmp(80n, Sd.Word.cat(32n, 48n, lo, hi), Sim.pow2_32_80()),
    Sim.cmp_seq(Word.cmp(32n, lo, Word.zero(32n)), Word.cmp(48n, hi, WCon{True{}, Word.zero(47n)})),
    Equal.cong(Word(80n), Cmp, x => Word.cmp(80n, x, Sim.pow2_32_80()), w, Sd.Word.cat(32n, 48n, lo, hi),
      Equal.sym(Word(80n), Sd.Word.cat(32n, 48n, lo, hi), w, Sim.word_split_cat(32n, 48n, w))),
    Sim.word_cmp_cat(32n, 48n, lo, hi, Word.zero(32n), WCon{True{}, Word.zero(47n)}))
  +hseq = Equal.trans(Bool, Cmp.is_lt(Sim.cmp_seq(Word.cmp(32n, lo, Word.zero(32n)), Word.cmp(48n, hi, WCon{True{}, Word.zero(47n)}))),
    Cmp.is_lt(Word.cmp(80n, w, Sim.pow2_32_80())), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c),
      Sim.cmp_seq(Word.cmp(32n, lo, Word.zero(32n)), Word.cmp(48n, hi, WCon{True{}, Word.zero(47n)})),
      Word.cmp(80n, w, Sim.pow2_32_80()),
      Equal.sym(Cmp, Word.cmp(80n, w, Sim.pow2_32_80()),
        Sim.cmp_seq(Word.cmp(32n, lo, Word.zero(32n)), Word.cmp(48n, hi, WCon{True{}, Word.zero(47n)})), ec)), h)
  Sim.word_lt_one(47n, hi, Sim.cmp_seq_lt_of_nlt(Word.cmp(32n, lo, Word.zero(32n)), Word.cmp(48n, hi, WCon{True{}, Word.zero(47n)}),
    Sim.word_nlt_zero(32n, lo), hseq))

def Sim.size_bytes_le_pow2_32(+pages: Word(64n), h: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp(80n, Mm.Wasm.Mem.size_bytes(pages), Sim.pow2_32_80())) == True{} : Bool}:
  +ec = Equal.trans(Cmp,
    Word.cmp(80n, Mm.Wasm.Mem.size_bytes(pages), Sim.pow2_32_80()),
    Sim.cmp_seq(Word.cmp(16n, Word.zero(16n), Word.zero(16n)), Word.cmp(64n, pages, Sim.max_pages32())),
    Word.cmp(64n, pages, Sim.max_pages32()),
    Sim.word_cmp_cat(16n, 64n, Word.zero(16n), pages, Word.zero(16n), Sim.max_pages32()),
    Sim.cmp_seq_eq_l(Word.cmp(64n, pages, Sim.max_pages32())))
  Equal.trans(Bool, Cmp.is_le(Word.cmp(80n, Mm.Wasm.Mem.size_bytes(pages), Sim.pow2_32_80())),
    Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(80n, Mm.Wasm.Mem.size_bytes(pages), Sim.pow2_32_80()),
      Word.cmp(64n, pages, Sim.max_pages32()), ec), h)

# Word pad / add / inc / to_nat lemmas
def Sim.word_to_nat_zero(n: Nat) -> {Word.to_nat(n, Word.zero(n)) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(p, Word.zero(p)), 0n, Sim.word_to_nat_zero(p))

def Sim.word_to_nat_pad(n: Nat, +m: Nat, w: Word(n)) -> {Word.to_nat(Nat.add(n, m), Sd.Word.pad(n, m, w)) == Word.to_nat(n, w) : Nat}:
  match n w:
    case 0n WNil{}: Sim.word_to_nat_zero(m)
    case 1n+p WCon{False{}, t}:
      Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t), Sim.word_to_nat_pad(p, m, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Nat, Nat, x => 1n+Nat.double(x), Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t), Sim.word_to_nat_pad(p, m, t))

def Sim.word_adc_zero_zero(m: Nat, c: Bool) ->
  {Word.adc(1n+m, Word.zero(1n+m), Word.zero(1n+m), False{}, c) == WCon{c, Word.zero(m)} : Word(1n+m)}:
  match m c:
    case 0n False{}: {==}
    case 0n True{}: {==}
    case 1n+p False{}:
      Equal.cong(Word(1n+p), Word(2n+p), r => WCon{False{}, r},
        Word.adc(1n+p, Word.zero(1n+p), Word.zero(1n+p), False{}, False{}), WCon{False{}, Word.zero(p)},
        Sim.word_adc_zero_zero(p, False{}))
    case 1n+p True{}:
      Equal.cong(Word(1n+p), Word(2n+p), r => WCon{True{}, r},
        Word.adc(1n+p, Word.zero(1n+p), Word.zero(1n+p), False{}, False{}), WCon{False{}, Word.zero(p)},
        Sim.word_adc_zero_zero(p, False{}))

def Sim.wcon_cast(+a: Nat, +b: Nat, e: {a == b : Nat}, h: Bool, w: Word(a)) ->
  {WCon{h, (%e : Word(_); w)} == (%Equal.cong(Nat, Nat, x => 1n+x, a, b, e) : Word(_); WCon{h, w}) : Word(1n+b)}:
  %q@e :
    {WCon{h, (%q : Word(_); w)} == (%Equal.cong(Nat, Nat, x => 1n+x, a, _, q) : Word(_); WCon{h, w}) : Word(1n+_)}
  {==}

def Sim.wcon_cast_sym.go(+a: Nat, +b: Nat, e: {a == b : Nat}, h: Bool) ->
  @w1:Word(b) ->
    {WCon{h, (%Equal.sym(Nat, a, b, e) : Word(_); w1)} ==
      (%Equal.sym(Nat, 1n+a, 1n+b, Equal.cong(Nat, Nat, x => 1n+x, a, b, e)) : Word(_); WCon{h, w1}) : Word(1n+a)}:
  %q@e : @w1:Word(_) ->
    {WCon{h, (%Equal.sym(Nat, a, _, q) : Word(_); w1)} ==
      (%Equal.sym(Nat, 1n+a, 1n+_, Equal.cong(Nat, Nat, x => 1n+x, a, _, q)) : Word(_); WCon{h, w1}) : Word(1n+a)}
  w0 => {==}

def Sim.wcon_cast_sym(+a: Nat, +b: Nat, e: {a == b : Nat}, h: Bool, w: Word(b)) ->
  {WCon{h, (%Equal.sym(Nat, a, b, e) : Word(_); w)} ==
    (%Equal.sym(Nat, 1n+a, 1n+b, Equal.cong(Nat, Nat, x => 1n+x, a, b, e)) : Word(_); WCon{h, w}) : Word(1n+a)}:
  Sim.wcon_cast_sym.go(a, b, e, h, w)

def Sim.cast_sym_eq.go(+a: Nat, +b: Nat, e: {a == b : Nat}, +x: Word(a)) ->
  @y1:Word(b) -> @h1:{x == (%Equal.sym(Nat, a, b, e) : Word(_); y1) : Word(a)} -> {y1 == (%e : Word(_); x) : Word(b)}:
  %q@e : @y1:Word(_) -> @h1:{x == (%Equal.sym(Nat, a, _, q) : Word(_); y1) : Word(a)} -> {y1 == (%q : Word(_); x) : Word(_)}
  y0 => h0 => Equal.sym(Word(a), x, y0, h0)

def Sim.cast_sym_eq(+a: Nat, +b: Nat, e: {a == b : Nat}, +x: Word(a), +y: Word(b),
  h: {x == (%Equal.sym(Nat, a, b, e) : Word(_); y) : Word(a)}
) -> {y == (%e : Word(_); x) : Word(b)}:
  Sim.cast_sym_eq.go(a, b, e, x, y, h)

def Sim.word_adc_pad.con(
  +p: Nat, +m: Nat, +at: Word(p), +bt: Word(p), sk: Bool & Bool,
  ih: @c2:Bool -> {Word.adc(Nat.add(p, 1n+m), Sd.Word.pad(p, 1n+m, at), Sd.Word.pad(p, 1n+m, bt), False{}, c2) ==
    (%Sim.nat_add_assoc(p, 1n, m) : Word(_);
     Sd.Word.pad(Nat.add(p, 1n), m, Word.adc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, c2))) : Word(Nat.add(p, 1n+m))}
) -> {Word.adc.con(Nat.add(p, 1n+m), Sd.Word.pad(p, 1n+m, at), Sd.Word.pad(p, 1n+m, bt), False{}, sk) ==
      (%Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, 1n), m), Nat.add(p, 1n+m), Sim.nat_add_assoc(p, 1n, m)) : Word(_);
       Sd.Word.pad(1n+Nat.add(p, 1n), m, Word.adc.con(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, sk))) : Word(1n+Nat.add(p, 1n+m))}:
  (+s, +k) = sk
  Equal.trans(Word(1n+Nat.add(p, 1n+m)),
    WCon{s, Word.adc(Nat.add(p, 1n+m), Sd.Word.pad(p, 1n+m, at), Sd.Word.pad(p, 1n+m, bt), False{}, k)},
    WCon{s, (%Sim.nat_add_assoc(p, 1n, m) : Word(_);
      Sd.Word.pad(Nat.add(p, 1n), m, Word.adc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, k)))},
    (%Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, 1n), m), Nat.add(p, 1n+m), Sim.nat_add_assoc(p, 1n, m)) : Word(_);
     WCon{s, Sd.Word.pad(Nat.add(p, 1n), m, Word.adc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, k))}),
    Equal.cong(Word(Nat.add(p, 1n+m)), Word(1n+Nat.add(p, 1n+m)), r => WCon{s, r},
      Word.adc(Nat.add(p, 1n+m), Sd.Word.pad(p, 1n+m, at), Sd.Word.pad(p, 1n+m, bt), False{}, k),
      (%Sim.nat_add_assoc(p, 1n, m) : Word(_);
       Sd.Word.pad(Nat.add(p, 1n), m, Word.adc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, k))),
      ih(k)),
    Sim.wcon_cast(Nat.add(Nat.add(p, 1n), m), Nat.add(p, 1n+m), Sim.nat_add_assoc(p, 1n, m), s,
      Sd.Word.pad(Nat.add(p, 1n), m, Word.adc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, k))))

def Sim.word_adc_pad(n: Nat, +m: Nat, a: Word(n), b: Word(n), c: Bool) ->
  {Word.adc(Nat.add(n, 1n+m), Sd.Word.pad(n, 1n+m, a), Sd.Word.pad(n, 1n+m, b), False{}, c) ==
    (%Sim.nat_add_assoc(n, 1n, m) : Word(_);
     Sd.Word.pad(Nat.add(n, 1n), m, Word.adc(Nat.add(n, 1n), Sd.Word.pad(n, 1n, a), Sd.Word.pad(n, 1n, b), False{}, c))) : Word(Nat.add(n, 1n+m))}:
  match n a b:
    case 0n WNil{} WNil{}:
      Sim.word_adc_zero_zero(m, c)
    case 1n+(+p) WCon{ab, +at} WCon{bb, +bt}:
      Sim.word_adc_pad.con(p, m, at, bt, Bool.full_add(ab, bb, c),
        c2 => Sim.word_adc_pad(p, m, at, bt, c2))

def Sim.b2n(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def Sim.nat_double_add3(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.double(Nat.add(a, Nat.add(b, c))) == Nat.add(Nat.double(a), Nat.add(Nat.double(b), Nat.double(c))) : Nat}:
  Equal.trans(Nat,
    Nat.double(Nat.add(a, Nat.add(b, c))),
    Nat.add(Nat.double(a), Nat.double(Nat.add(b, c))),
    Nat.add(Nat.double(a), Nat.add(Nat.double(b), Nat.double(c))),
    Sim.nat_double_add(a, Nat.add(b, c)),
    Equal.cong(Nat, Nat, x => Nat.add(Nat.double(a), x), Nat.double(Nat.add(b, c)),
      Nat.add(Nat.double(b), Nat.double(c)), Sim.nat_double_add(b, c)))

def Sim.full_add_nat(ab: Bool, bb: Bool, c: Bool, +a: Nat, +b: Nat) ->
  {Sim.tn(Pair.fst(Bool, Bool, Bool.full_add(ab, bb, c)), Nat.add(a, Nat.add(b, Sim.b2n(Pair.snd(Bool, Bool, Bool.full_add(ab, bb, c)))))) ==
    Nat.add(Sim.tn(ab, a), Nat.add(Sim.tn(bb, b), Sim.b2n(c))) : Nat}:
  match ab bb c:
    case False{} False{} False{}:
      Sim.nat_double_add3(a, b, 0n)
    case False{} False{} True{}:
      +da = Nat.double(a)
      +db = Nat.double(b)
      Equal.trans(Nat, 1n+Nat.double(Nat.add(a, Nat.add(b, 0n))), 1n+Nat.add(da, Nat.add(db, 0n)), Nat.add(da, Nat.add(db, 1n)),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.double(Nat.add(a, Nat.add(b, 0n))), Nat.add(da, Nat.add(db, 0n)), Sim.nat_double_add3(a, b, 0n)),
        Equal.trans(Nat, 1n+Nat.add(da, Nat.add(db, 0n)), Nat.add(da, 1n+Nat.add(db, 0n)), Nat.add(da, Nat.add(db, 1n)),
          Equal.sym(Nat, Nat.add(da, 1n+Nat.add(db, 0n)), 1n+Nat.add(da, Nat.add(db, 0n)), Sim.nat_add_succ_r(da, Nat.add(db, 0n))),
          Equal.cong(Nat, Nat, x => Nat.add(da, x), 1n+Nat.add(db, 0n), Nat.add(db, 1n),
            Equal.sym(Nat, Nat.add(db, 1n), 1n+Nat.add(db, 0n), Sim.nat_add_succ_r(db, 0n)))))
    case False{} True{} False{}:
      +da = Nat.double(a)
      +db = Nat.double(b)
      Equal.trans(Nat, 1n+Nat.double(Nat.add(a, Nat.add(b, 0n))), 1n+Nat.add(da, Nat.add(db, 0n)), Nat.add(da, 1n+Nat.add(db, 0n)),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.double(Nat.add(a, Nat.add(b, 0n))), Nat.add(da, Nat.add(db, 0n)), Sim.nat_double_add3(a, b, 0n)),
        Equal.sym(Nat, Nat.add(da, 1n+Nat.add(db, 0n)), 1n+Nat.add(da, Nat.add(db, 0n)), Sim.nat_add_succ_r(da, Nat.add(db, 0n))))
    case False{} True{} True{}:
      +da = Nat.double(a)
      +db = Nat.double(b)
      Equal.trans(Nat, Nat.double(Nat.add(a, Nat.add(b, 1n))), Nat.add(da, Nat.add(db, 2n)), Nat.add(da, 1n+Nat.add(db, 1n)),
        Sim.nat_double_add3(a, b, 1n),
        Equal.cong(Nat, Nat, x => Nat.add(da, x), Nat.add(db, 2n), 1n+Nat.add(db, 1n), Sim.nat_add_succ_r(db, 1n)))
    case True{} False{} False{}:
      +da = Nat.double(a)
      +db = Nat.double(b)
      Equal.cong(Nat, Nat, x => 1n+x, Nat.double(Nat.add(a, Nat.add(b, 0n))), Nat.add(da, Nat.add(db, 0n)), Sim.nat_double_add3(a, b, 0n))
    case True{} False{} True{}:
      +da = Nat.double(a)
      +db = Nat.double(b)
      Equal.trans(Nat, Nat.double(Nat.add(a, Nat.add(b, 1n))), Nat.add(da, Nat.add(db, 2n)), 1n+Nat.add(da, Nat.add(db, 1n)),
        Sim.nat_double_add3(a, b, 1n),
        Equal.trans(Nat, Nat.add(da, Nat.add(db, 2n)), Nat.add(da, 1n+Nat.add(db, 1n)), 1n+Nat.add(da, Nat.add(db, 1n)),
          Equal.cong(Nat, Nat, x => Nat.add(da, x), Nat.add(db, 2n), 1n+Nat.add(db, 1n), Sim.nat_add_succ_r(db, 1n)),
          Sim.nat_add_succ_r(da, Nat.add(db, 1n))))
    case True{} True{} False{}:
      +da = Nat.double(a)
      +db = Nat.double(b)
      Equal.trans(Nat, Nat.double(Nat.add(a, Nat.add(b, 1n))), Nat.add(da, Nat.add(db, 2n)), 1n+Nat.add(da, 1n+Nat.add(db, 0n)),
        Sim.nat_double_add3(a, b, 1n),
        Equal.trans(Nat, Nat.add(da, Nat.add(db, 2n)), Nat.add(da, 1n+Nat.add(db, 1n)), 1n+Nat.add(da, 1n+Nat.add(db, 0n)),
          Equal.cong(Nat, Nat, x => Nat.add(da, x), Nat.add(db, 2n), 1n+Nat.add(db, 1n), Sim.nat_add_succ_r(db, 1n)),
          Equal.trans(Nat, Nat.add(da, 1n+Nat.add(db, 1n)), 1n+Nat.add(da, Nat.add(db, 1n)), 1n+Nat.add(da, 1n+Nat.add(db, 0n)),
            Sim.nat_add_succ_r(da, Nat.add(db, 1n)),
            Equal.cong(Nat, Nat, x => 1n+Nat.add(da, x), Nat.add(db, 1n), 1n+Nat.add(db, 0n), Sim.nat_add_succ_r(db, 0n)))))
    case True{} True{} True{}:
      +da = Nat.double(a)
      +db = Nat.double(b)
      Equal.trans(Nat, 1n+Nat.double(Nat.add(a, Nat.add(b, 1n))), 1n+Nat.add(da, Nat.add(db, 2n)), 1n+Nat.add(da, 1n+Nat.add(db, 1n)),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.double(Nat.add(a, Nat.add(b, 1n))), Nat.add(da, Nat.add(db, 2n)), Sim.nat_double_add3(a, b, 1n)),
        Equal.cong(Nat, Nat, x => 1n+Nat.add(da, x), Nat.add(db, 2n), 1n+Nat.add(db, 1n), Sim.nat_add_succ_r(db, 1n)))

def Sim.word_adc_to_nat.con(
  +p: Nat, +at: Word(p), +bt: Word(p), +ab: Bool, +bb: Bool, +c: Bool,
  sk: Bool & Bool, +esk: {Bool.full_add(ab, bb, c) == sk : Bool & Bool},
  ih: @c2:Bool -> {Word.to_nat(Nat.add(p, 1n), Word.adc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, c2)) ==
    Nat.add(Word.to_nat(p, at), Nat.add(Word.to_nat(p, bt), Sim.b2n(c2))) : Nat}
) -> {Word.to_nat(1n+Nat.add(p, 1n), Word.adc.con(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, Bool.full_add(ab, bb, c))) ==
      Nat.add(Sim.tn(ab, Word.to_nat(p, at)), Nat.add(Sim.tn(bb, Word.to_nat(p, bt)), Sim.b2n(c))) : Nat}:
  (+s, +k) = sk
  %Equal.sym(Bool & Bool, Bool.full_add(ab, bb, c), (s, k), esk) :
    {Word.to_nat(1n+Nat.add(p, 1n), Word.adc.con(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, _)) ==
      Nat.add(Sim.tn(ab, Word.to_nat(p, at)), Nat.add(Sim.tn(bb, Word.to_nat(p, bt)), Sim.b2n(c))) : Nat}
  Equal.trans(Nat,
    Word.to_nat(1n+Nat.add(p, 1n), WCon{s, Word.adc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, k)}),
    Sim.tn(s, Nat.add(Word.to_nat(p, at), Nat.add(Word.to_nat(p, bt), Sim.b2n(k)))),
    Nat.add(Sim.tn(ab, Word.to_nat(p, at)), Nat.add(Sim.tn(bb, Word.to_nat(p, bt)), Sim.b2n(c))),
    Equal.trans(Nat,
      Word.to_nat(1n+Nat.add(p, 1n), WCon{s, Word.adc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, k)}),
      Sim.tn(s, Word.to_nat(Nat.add(p, 1n), Word.adc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, k))),
      Sim.tn(s, Nat.add(Word.to_nat(p, at), Nat.add(Word.to_nat(p, bt), Sim.b2n(k)))),
      Sim.word_to_nat_tn(Nat.add(p, 1n), s, Word.adc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, k)),
      Equal.cong(Nat, Nat, x => Sim.tn(s, x),
        Word.to_nat(Nat.add(p, 1n), Word.adc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, k)),
        Nat.add(Word.to_nat(p, at), Nat.add(Word.to_nat(p, bt), Sim.b2n(k))), ih(k))),
    (%esk :
      {Sim.tn(Pair.fst(Bool, Bool, _), Nat.add(Word.to_nat(p, at), Nat.add(Word.to_nat(p, bt), Sim.b2n(Pair.snd(Bool, Bool, _))))) ==
        Nat.add(Sim.tn(ab, Word.to_nat(p, at)), Nat.add(Sim.tn(bb, Word.to_nat(p, bt)), Sim.b2n(c))) : Nat};
     Sim.full_add_nat(ab, bb, c, Word.to_nat(p, at), Word.to_nat(p, bt))))

def Sim.word_adc_to_nat(n: Nat, a: Word(n), b: Word(n), +c: Bool) ->
  {Word.to_nat(Nat.add(n, 1n), Word.adc(Nat.add(n, 1n), Sd.Word.pad(n, 1n, a), Sd.Word.pad(n, 1n, b), False{}, c)) ==
    Nat.add(Word.to_nat(n, a), Nat.add(Word.to_nat(n, b), Sim.b2n(c))) : Nat}:
  match n a b:
    case 0n WNil{} WNil{}:
      match c:
        case False{}: {==}
        case True{}: {==}
    case 1n+(+p) WCon{+ab, +at} WCon{+bb, +bt}:
      %Equal.sym(Nat, Word.to_nat(1n+p, WCon{ab, at}), Sim.tn(ab, Word.to_nat(p, at)), Sim.word_to_nat_tn(p, ab, at)) :
        {Word.to_nat(1n+Nat.add(p, 1n), Word.adc.con(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, Bool.full_add(ab, bb, c))) ==
          Nat.add(_, Nat.add(Word.to_nat(1n+p, WCon{bb, bt}), Sim.b2n(c))) : Nat}
      %Equal.sym(Nat, Word.to_nat(1n+p, WCon{bb, bt}), Sim.tn(bb, Word.to_nat(p, bt)), Sim.word_to_nat_tn(p, bb, bt)) :
        {Word.to_nat(1n+Nat.add(p, 1n), Word.adc.con(Nat.add(p, 1n), Sd.Word.pad(p, 1n, at), Sd.Word.pad(p, 1n, bt), False{}, Bool.full_add(ab, bb, c))) ==
          Nat.add(Sim.tn(ab, Word.to_nat(p, at)), Nat.add(_, Sim.b2n(c))) : Nat}
      Sim.word_adc_to_nat.con(p, at, bt, ab, bb, c, Bool.full_add(ab, bb, c), {==}, c2 => Sim.word_adc_to_nat(p, at, bt, c2))

def Sim.word_add_pad_to_nat(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Word.to_nat(Nat.add(n, 1n), Word.add(Nat.add(n, 1n), Sd.Word.pad(n, 1n, a), Sd.Word.pad(n, 1n, b))) ==
    Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  Equal.trans(Nat,
    Word.to_nat(Nat.add(n, 1n), Word.add(Nat.add(n, 1n), Sd.Word.pad(n, 1n, a), Sd.Word.pad(n, 1n, b))),
    Nat.add(Word.to_nat(n, a), Nat.add(Word.to_nat(n, b), 0n)),
    Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)),
    Sim.word_adc_to_nat(n, a, b, False{}),
    Equal.cong(Nat, Nat, x => Nat.add(Word.to_nat(n, a), x), Nat.add(Word.to_nat(n, b), 0n), Word.to_nat(n, b),
      Sim.nat_add_zero_r(Word.to_nat(n, b))))

def Sim.word_pad_zero(b: Nat, +c: Nat) -> {Sd.Word.pad(b, c, Word.zero(b)) == Word.zero(Nat.add(b, c)) : Word(Nat.add(b, c))}:
  match b:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Word(Nat.add(p, c)), Word(1n+Nat.add(p, c)), r => WCon{False{}, r},
        Sd.Word.pad(p, c, Word.zero(p)), Word.zero(Nat.add(p, c)), Sim.word_pad_zero(p, c))

def Sim.word_pad_pad(a: Nat, +b: Nat, +c: Nat, w: Word(a)) ->
  {Sd.Word.pad(Nat.add(a, b), c, Sd.Word.pad(a, b, w)) ==
    (%Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), Sim.nat_add_assoc(a, b, c)) : Word(_);
     Sd.Word.pad(a, Nat.add(b, c), w)) : Word(Nat.add(Nat.add(a, b), c))}:
  match a w:
    case 0n WNil{}: Sim.word_pad_zero(b, c)
    case 1n+(+p) WCon{h, +t}:
      Equal.trans(Word(1n+Nat.add(Nat.add(p, b), c)),
        WCon{h, Sd.Word.pad(Nat.add(p, b), c, Sd.Word.pad(p, b, t))},
        WCon{h, (%Equal.sym(Nat, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), Sim.nat_add_assoc(p, b, c)) : Word(_);
          Sd.Word.pad(p, Nat.add(b, c), t))},
        (%Equal.sym(Nat, 1n+Nat.add(Nat.add(p, b), c), 1n+Nat.add(p, Nat.add(b, c)),
          Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), Sim.nat_add_assoc(p, b, c))) : Word(_);
         WCon{h, Sd.Word.pad(p, Nat.add(b, c), t)}),
        Equal.cong(Word(Nat.add(Nat.add(p, b), c)), Word(1n+Nat.add(Nat.add(p, b), c)), r => WCon{h, r},
          Sd.Word.pad(Nat.add(p, b), c, Sd.Word.pad(p, b, t)),
          (%Equal.sym(Nat, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), Sim.nat_add_assoc(p, b, c)) : Word(_);
           Sd.Word.pad(p, Nat.add(b, c), t)),
          Sim.word_pad_pad(p, b, c, t)),
        Sim.wcon_cast_sym(Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), Sim.nat_add_assoc(p, b, c), h,
          Sd.Word.pad(p, Nat.add(b, c), t)))

def Sim.word_inc_pad(n: Nat, +m: Nat, w: Word(n)) ->
  {Word.inc(Nat.add(n, 1n+m), Sd.Word.pad(n, 1n+m, w)) ==
    (%Sim.nat_add_assoc(n, 1n, m) : Word(_);
     Sd.Word.pad(Nat.add(n, 1n), m, Word.inc(Nat.add(n, 1n), Sd.Word.pad(n, 1n, w)))) : Word(Nat.add(n, 1n+m))}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+(+p) WCon{False{}, +t}:
      Equal.trans(Word(1n+Nat.add(p, 1n+m)),
        WCon{True{}, Sd.Word.pad(p, 1n+m, t)},
        WCon{True{}, (%Sim.nat_add_assoc(p, 1n, m) : Word(_); Sd.Word.pad(Nat.add(p, 1n), m, Sd.Word.pad(p, 1n, t)))},
        (%Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, 1n), m), Nat.add(p, 1n+m), Sim.nat_add_assoc(p, 1n, m)) : Word(_);
         WCon{True{}, Sd.Word.pad(Nat.add(p, 1n), m, Sd.Word.pad(p, 1n, t))}),
        Equal.cong(Word(Nat.add(p, 1n+m)), Word(1n+Nat.add(p, 1n+m)), r => WCon{True{}, r},
          Sd.Word.pad(p, 1n+m, t),
          (%Sim.nat_add_assoc(p, 1n, m) : Word(_); Sd.Word.pad(Nat.add(p, 1n), m, Sd.Word.pad(p, 1n, t))),
          Sim.cast_sym_eq(Nat.add(Nat.add(p, 1n), m), Nat.add(p, 1n+m), Sim.nat_add_assoc(p, 1n, m),
            Sd.Word.pad(Nat.add(p, 1n), m, Sd.Word.pad(p, 1n, t)), Sd.Word.pad(p, 1n+m, t),
            Sim.word_pad_pad(p, 1n, m, t))),
        Sim.wcon_cast(Nat.add(Nat.add(p, 1n), m), Nat.add(p, 1n+m), Sim.nat_add_assoc(p, 1n, m), True{},
          Sd.Word.pad(Nat.add(p, 1n), m, Sd.Word.pad(p, 1n, t))))
    case 1n+(+p) WCon{True{}, +t}:
      Equal.trans(Word(1n+Nat.add(p, 1n+m)),
        WCon{False{}, Word.inc(Nat.add(p, 1n+m), Sd.Word.pad(p, 1n+m, t))},
        WCon{False{}, (%Sim.nat_add_assoc(p, 1n, m) : Word(_);
          Sd.Word.pad(Nat.add(p, 1n), m, Word.inc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, t))))},
        (%Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, 1n), m), Nat.add(p, 1n+m), Sim.nat_add_assoc(p, 1n, m)) : Word(_);
         WCon{False{}, Sd.Word.pad(Nat.add(p, 1n), m, Word.inc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, t)))}),
        Equal.cong(Word(Nat.add(p, 1n+m)), Word(1n+Nat.add(p, 1n+m)), r => WCon{False{}, r},
          Word.inc(Nat.add(p, 1n+m), Sd.Word.pad(p, 1n+m, t)),
          (%Sim.nat_add_assoc(p, 1n, m) : Word(_);
           Sd.Word.pad(Nat.add(p, 1n), m, Word.inc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, t)))),
          Sim.word_inc_pad(p, m, t)),
        Sim.wcon_cast(Nat.add(Nat.add(p, 1n), m), Nat.add(p, 1n+m), Sim.nat_add_assoc(p, 1n, m), False{},
          Sd.Word.pad(Nat.add(p, 1n), m, Word.inc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, t)))))

def Sim.word_inc_to_nat_pad(n: Nat, w: Word(n)) ->
  {Word.to_nat(Nat.add(n, 1n), Word.inc(Nat.add(n, 1n), Sd.Word.pad(n, 1n, w))) == 1n+Word.to_nat(n, w) : Nat}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Nat, Nat, x => 1n+Nat.double(x), Word.to_nat(Nat.add(p, 1n), Sd.Word.pad(p, 1n, t)), Word.to_nat(p, t),
        Sim.word_to_nat_pad(p, 1n, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(Nat.add(p, 1n), Word.inc(Nat.add(p, 1n), Sd.Word.pad(p, 1n, t))), 1n+Word.to_nat(p, t),
        Sim.word_inc_to_nat_pad(p, t))

def Sim.word_adc_carry(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.adc(n, a, b, False{}, True{}) == Word.inc(n, Word.adc(n, a, b, False{}, False{})) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n+p WCon{False{}, at} WCon{False{}, bt}: {==}
    case 1n+p WCon{False{}, at} WCon{True{}, bt}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})),
        Sim.word_adc_carry(p, at, bt))
    case 1n+p WCon{True{}, at} WCon{False{}, bt}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})),
        Sim.word_adc_carry(p, at, bt))
    case 1n+p WCon{True{}, at} WCon{True{}, bt}: {==}

def Sim.word_add_inc_r(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.add(n, a, Word.inc(n, b)) == Word.inc(n, Word.add(n, a, b)) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n+p WCon{False{}, at} WCon{False{}, bt}: {==}
    case 1n+p WCon{False{}, at} WCon{True{}, bt}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.add(p, at, Word.inc(p, bt)), Word.inc(p, Word.add(p, at, bt)),
        Sim.word_add_inc_r(p, at, bt))
    case 1n+(+p) WCon{True{}, +at} WCon{False{}, +bt}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.add(p, at, bt)),
        Sim.word_adc_carry(p, at, bt))
    case 1n+(+p) WCon{True{}, +at} WCon{True{}, +bt}:
      Equal.trans(Word(1n+p),
        WCon{True{}, Word.add(p, at, Word.inc(p, bt))},
        WCon{True{}, Word.inc(p, Word.add(p, at, bt))},
        WCon{True{}, Word.adc(p, at, bt, False{}, True{})},
        Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r},
          Word.add(p, at, Word.inc(p, bt)), Word.inc(p, Word.add(p, at, bt)),
          Sim.word_add_inc_r(p, at, bt)),
        Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r},
          Word.inc(p, Word.add(p, at, bt)), Word.adc(p, at, bt, False{}, True{}),
          Equal.sym(Word(p), Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.add(p, at, bt)),
            Sim.word_adc_carry(p, at, bt))))

def Sim.word_add_inc_l(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.add(n, Word.inc(n, a), b) == Word.inc(n, Word.add(n, a, b)) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n+p WCon{False{}, at} WCon{False{}, bt}: {==}
    case 1n+(+p) WCon{True{}, +at} WCon{False{}, +bt}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.add(p, Word.inc(p, at), bt), Word.inc(p, Word.add(p, at, bt)),
        Sim.word_add_inc_l(p, at, bt))
    case 1n+(+p) WCon{False{}, +at} WCon{True{}, +bt}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.add(p, at, bt)),
        Sim.word_adc_carry(p, at, bt))
    case 1n+(+p) WCon{True{}, +at} WCon{True{}, +bt}:
      Equal.trans(Word(1n+p),
        WCon{True{}, Word.add(p, Word.inc(p, at), bt)},
        WCon{True{}, Word.inc(p, Word.add(p, at, bt))},
        WCon{True{}, Word.adc(p, at, bt, False{}, True{})},
        Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r},
          Word.add(p, Word.inc(p, at), bt), Word.inc(p, Word.add(p, at, bt)),
          Sim.word_add_inc_l(p, at, bt)),
        Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r},
          Word.inc(p, Word.add(p, at, bt)), Word.adc(p, at, bt, False{}, True{}),
          Equal.sym(Word(p), Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.add(p, at, bt)),
            Sim.word_adc_carry(p, at, bt))))

def Sim.nat_cmp_le_add(a: Nat, b: Nat) -> {Cmp.is_le(Nat.cmp(a, Nat.add(a, b))) == True{} : Bool}:
  match a:
    case 0n:
      match b:
        case 0n: {==}
        case 1n+_: {==}
    case 1n+p:
      Sim.nat_cmp_le_add(p, b)

def Sim.nat_cmp_lt_succ(a: Nat) -> {Cmp.is_lt(Nat.cmp(a, 1n+a)) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: Sim.nat_cmp_lt_succ(p)

def Sim.word_le_add_pad34(+a: Word(34n), +b: Word(34n)) ->
  {Cmp.is_le(Word.cmp(80n, Sd.Word.pad(34n, 46n, a), Word.add(80n, Sd.Word.pad(34n, 46n, a), Sd.Word.pad(34n, 46n, b)))) == True{} : Bool}:
  +s35 = Word.add(35n, Sd.Word.pad(34n, 1n, a), Sd.Word.pad(34n, 1n, b))
  +ea = Sim.word_adc_pad(34n, 45n, a, b, False{})
  %Equal.sym(Word(80n), Word.add(80n, Sd.Word.pad(34n, 46n, a), Sd.Word.pad(34n, 46n, b)), Sd.Word.pad(35n, 45n, s35), ea) :
    {Cmp.is_le(Word.cmp(80n, Sd.Word.pad(34n, 46n, a), _)) == True{} : Bool}
  %Sim.word_cmp_nat(80n, Sd.Word.pad(34n, 46n, a), Sd.Word.pad(35n, 45n, s35)) :
    {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Nat, Word.to_nat(80n, Sd.Word.pad(34n, 46n, a)), Word.to_nat(34n, a), Sim.word_to_nat_pad(34n, 46n, a)) :
    {Cmp.is_le(Nat.cmp(_, Word.to_nat(80n, Sd.Word.pad(35n, 45n, s35)))) == True{} : Bool}
  +en = Equal.trans(Nat, Word.to_nat(80n, Sd.Word.pad(35n, 45n, s35)), Word.to_nat(35n, s35),
    Nat.add(Word.to_nat(34n, a), Word.to_nat(34n, b)),
    Sim.word_to_nat_pad(35n, 45n, s35), Sim.word_add_pad_to_nat(34n, a, b))
  %Equal.sym(Nat, Word.to_nat(80n, Sd.Word.pad(35n, 45n, s35)), Nat.add(Word.to_nat(34n, a), Word.to_nat(34n, b)), en) :
    {Cmp.is_le(Nat.cmp(Word.to_nat(34n, a), _)) == True{} : Bool}
  Sim.nat_cmp_le_add(Word.to_nat(34n, a), Word.to_nat(34n, b))

def Sim.word_lt_inc_pad33(+a: Word(33n)) ->
  {Cmp.is_lt(Word.cmp(80n, Sd.Word.pad(33n, 47n, a), Word.inc(80n, Sd.Word.pad(33n, 47n, a)))) == True{} : Bool}:
  +a34 = Word.inc(34n, Sd.Word.pad(33n, 1n, a))
  %Equal.sym(Word(80n), Word.inc(80n, Sd.Word.pad(33n, 47n, a)), Sd.Word.pad(34n, 46n, a34), Sim.word_inc_pad(33n, 46n, a)) :
    {Cmp.is_lt(Word.cmp(80n, Sd.Word.pad(33n, 47n, a), _)) == True{} : Bool}
  %Sim.word_cmp_nat(80n, Sd.Word.pad(33n, 47n, a), Sd.Word.pad(34n, 46n, a34)) :
    {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Nat, Word.to_nat(80n, Sd.Word.pad(33n, 47n, a)), Word.to_nat(33n, a), Sim.word_to_nat_pad(33n, 47n, a)) :
    {Cmp.is_lt(Nat.cmp(_, Word.to_nat(80n, Sd.Word.pad(34n, 46n, a34)))) == True{} : Bool}
  +en = Equal.trans(Nat, Word.to_nat(80n, Sd.Word.pad(34n, 46n, a34)), Word.to_nat(34n, a34), 1n+Word.to_nat(33n, a),
    Sim.word_to_nat_pad(34n, 46n, a34), Sim.word_inc_to_nat_pad(33n, a))
  %Equal.sym(Nat, Word.to_nat(80n, Sd.Word.pad(34n, 46n, a34)), 1n+Word.to_nat(33n, a), en) :
    {Cmp.is_lt(Nat.cmp(Word.to_nat(33n, a), _)) == True{} : Bool}
  Sim.nat_cmp_lt_succ(Word.to_nat(33n, a))

def Sim.wide_from_nat_le8(p: Nat, h: {Nat.is_le(p, 8n) == True{} : Bool}) ->
  {Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, p)) == Sd.Word.pad(34n, 46n, Sd.Word.from_nat(34n, p)) : Word(80n)}:
  match p:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n+q:
      Sim.ft({Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, 9n+q)) == Sd.Word.pad(34n, 46n, Sd.Word.from_nat(34n, 9n+q)) : Word(80n)}, h)

def Sim.wide_inc_le7(p: Nat, h: {Nat.is_le(1n+p, 8n) == True{} : Bool}) ->
  {Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, 1n+p)) == Word.inc(80n, Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, p))) : Word(80n)}:
  match p:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n+q:
      Sim.ft({Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, 9n+q)) == Word.inc(80n, Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, 8n+q))) : Word(80n)}, h)

def Sim.nat_le_pred(p: Nat, n: Nat, h: {Nat.is_le(1n+p, n) == True{} : Bool}) -> {Nat.is_le(p, n) == True{} : Bool}:
  match p n:
    case _ 0n: Sim.ft({Nat.is_le(p, 0n) == True{} : Bool}, h)
    case 0n 1n+_: {==}
    case 1n+pp 1n+np: Sim.nat_le_pred(pp, np, h)

def Sim.word_hd(-p: Nat, w: Word(1n+p)) -> Bool:
  match w:
    case WCon{x, _}: x

def Sim.word_pad_low_high0(n: Nat, +m: Nat, w: Word(Nat.add(n, 1n)),
  h: {Sd.Word.high(n, 1n+m, (%Sim.nat_add_assoc(n, 1n, m) : Word(_); Sd.Word.pad(Nat.add(n, 1n), m, w))) == Word.zero(1n+m) : Word(1n+m)}
) -> {w == Sd.Word.pad(n, 1n, Sd.Word.low(n, 1n, w)) : Word(Nat.add(n, 1n))}:
  match n w:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      Sim.tf({WCon{True{}, WNil{}} == WCon{False{}, WNil{}} : Word(1n)},
        Equal.cong(Word(1n+m), Bool, z => Sim.word_hd(m, z), WCon{True{}, Word.zero(m)}, Word.zero(1n+m), h))
    case 1n+(+p) WCon{b, +t}:
      +ht = Equal.trans(Word(1n+m),
        Sd.Word.high(p, 1n+m, (%Sim.nat_add_assoc(p, 1n, m) : Word(_); Sd.Word.pad(Nat.add(p, 1n), m, t))),
        Sd.Word.high(1n+p, 1n+m, (%Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, 1n), m), Nat.add(p, 1n+m), Sim.nat_add_assoc(p, 1n, m)) : Word(_);
          WCon{b, Sd.Word.pad(Nat.add(p, 1n), m, t)})),
        Word.zero(1n+m),
        Equal.cong(Word(1n+Nat.add(p, 1n+m)), Word(1n+m), z => Sd.Word.high(1n+p, 1n+m, z),
          WCon{b, (%Sim.nat_add_assoc(p, 1n, m) : Word(_); Sd.Word.pad(Nat.add(p, 1n), m, t))},
          (%Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, 1n), m), Nat.add(p, 1n+m), Sim.nat_add_assoc(p, 1n, m)) : Word(_);
            WCon{b, Sd.Word.pad(Nat.add(p, 1n), m, t)}),
          Sim.wcon_cast(Nat.add(Nat.add(p, 1n), m), Nat.add(p, 1n+m), Sim.nat_add_assoc(p, 1n, m), b,
            Sd.Word.pad(Nat.add(p, 1n), m, t))),
        h)
      Equal.cong(Word(Nat.add(p, 1n)), Word(1n+Nat.add(p, 1n)), r => WCon{b, r},
        t, Sd.Word.pad(p, 1n, Sd.Word.low(p, 1n, t)), Sim.word_pad_low_high0(p, m, t, ht))

def Sim.word_pad33_low32_high0(w: Word(33n), h: {Sd.Word.high(32n, 48n, Sd.Word.pad(33n, 47n, w)) == Word.zero(48n) : Word(48n)}) ->
  {w == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, w)) : Word(33n)}:
  Sim.word_pad_low_high0(32n, 47n, w, h)

def Sim.word_low_pad(n: Nat, +m: Nat, w: Word(n)) -> {Sd.Word.low(n, m, Sd.Word.pad(n, m, w)) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{h, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{h, r}, Sd.Word.low(p, m, Sd.Word.pad(p, m, t)), t, Sim.word_low_pad(p, m, t))

def Sim.addr33_step_w32(
  +p: Nat, +w: Word(33n),
  +hlep: {Nat.is_le(1n+p, 8n) == True{} : Bool},
  +hfit: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, w), Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, 1n+p))), Sim.pow2_32_80())) == True{} : Bool}
) -> {w == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, w)) : Word(33n)}:
  +x80 = Sd.Word.pad(33n, 47n, w)
  +bp = Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, p))
  +b1 = Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, 1n+p))
  +e1 = Equal.trans(Word(80n),
    Word.add(80n, x80, b1),
    Word.inc(80n, Word.add(80n, x80, bp)),
    Word.add(80n, Word.inc(80n, x80), bp),
    Equal.trans(Word(80n), Word.add(80n, x80, b1), Word.add(80n, x80, Word.inc(80n, bp)), Word.inc(80n, Word.add(80n, x80, bp)),
      Equal.cong(Word(80n), Word(80n), z => Word.add(80n, x80, z), b1, Word.inc(80n, bp), Sim.wide_inc_le7(p, hlep)),
      Sim.word_add_inc_r(80n, x80, bp)),
    Equal.sym(Word(80n), Word.add(80n, Word.inc(80n, x80), bp), Word.inc(80n, Word.add(80n, x80, bp)),
      Sim.word_add_inc_l(80n, x80, bp)))
  +hfit2 = Equal.trans(Bool,
    Cmp.is_le(Word.cmp(80n, Word.add(80n, Word.inc(80n, x80), bp), Sim.pow2_32_80())),
    Cmp.is_le(Word.cmp(80n, Word.add(80n, x80, b1), Sim.pow2_32_80())), True{},
    Equal.cong(Word(80n), Bool, z => Cmp.is_le(Word.cmp(80n, z, Sim.pow2_32_80())),
      Word.add(80n, Word.inc(80n, x80), bp), Word.add(80n, x80, b1),
      Equal.sym(Word(80n), Word.add(80n, x80, b1), Word.add(80n, Word.inc(80n, x80), bp), e1)), hfit)
  +inc34 = Word.inc(34n, Sd.Word.pad(33n, 1n, w))
  +einc = Sim.word_inc_pad(33n, 46n, w)
  +ebp = Sim.wide_from_nat_le8(p, Sim.nat_le_pred(p, 8n, hlep))
  +hle_add = Equal.trans(Bool,
    Cmp.is_le(Word.cmp(80n, Word.inc(80n, x80), Word.add(80n, Word.inc(80n, x80), bp))),
    Cmp.is_le(Word.cmp(80n, Sd.Word.pad(34n, 46n, inc34), Word.add(80n, Sd.Word.pad(34n, 46n, inc34), Sd.Word.pad(34n, 46n, Sd.Word.from_nat(34n, p))))),
    True{},
    Equal.trans(Bool,
      Cmp.is_le(Word.cmp(80n, Word.inc(80n, x80), Word.add(80n, Word.inc(80n, x80), bp))),
      Cmp.is_le(Word.cmp(80n, Sd.Word.pad(34n, 46n, inc34), Word.add(80n, Sd.Word.pad(34n, 46n, inc34), bp))),
      Cmp.is_le(Word.cmp(80n, Sd.Word.pad(34n, 46n, inc34), Word.add(80n, Sd.Word.pad(34n, 46n, inc34), Sd.Word.pad(34n, 46n, Sd.Word.from_nat(34n, p))))),
      Equal.cong(Word(80n), Bool, z => Cmp.is_le(Word.cmp(80n, z, Word.add(80n, z, bp))),
        Word.inc(80n, x80), Sd.Word.pad(34n, 46n, inc34), einc),
      Equal.cong(Word(80n), Bool, z => Cmp.is_le(Word.cmp(80n, Sd.Word.pad(34n, 46n, inc34), Word.add(80n, Sd.Word.pad(34n, 46n, inc34), z))),
        bp, Sd.Word.pad(34n, 46n, Sd.Word.from_nat(34n, p)), ebp)),
    Sim.word_le_add_pad34(inc34, Sd.Word.from_nat(34n, p)))
  +hinc_le = Sim.word_cmp_le_trans(80n, Word.inc(80n, x80), Word.add(80n, Word.inc(80n, x80), bp), Sim.pow2_32_80(), hle_add, hfit2)
  +hlt = Sim.word_cmp_lt_le_trans(80n, x80, Word.inc(80n, x80), Sim.pow2_32_80(), Sim.word_lt_inc_pad33(w), hinc_le)
  Sim.word_pad33_low32_high0(w, Sim.lt_pow2_32_high_zero(x80, hlt))

# Canonical trie / trim / evens / odds lemmas
def Sim.bytes_get_zero(d: Nat, +k: Nat, w: Word(Nat.add(d, k))) ->
  {Mm.Wasm.Bytes.get.go(d, k, w, Mm.Wasm.Bytes.zero{}) == Word.zero(8n) : Word(8n)}:
  match d w:
    case 0n _: {==}
    case 1n+p WCon{False{}, _}: {==}
    case 1n+p WCon{True{}, _}: {==}

def Sim.bytes_get_byte_norm.if(z: Bool, +b: Word(8n), +k: Nat, +w: Word(k), ez: {Sd.Word.is_zero(8n, b) == z : Bool}) ->
  {Mm.Wasm.Bytes.get.go(0n, k, w, Bool.pick(Mm.Wasm.Bytes, z, Mm.Wasm.Bytes.zero{}, Mm.Wasm.Bytes.byte{b})) == b : Word(8n)}:
  match z:
    case False{}: {==}
    case True{}: Equal.sym(Word(8n), b, Word.zero(8n), Sim.word_cmp_eq(8n, b, Word.zero(8n), ez))

def Sim.bytes_get_byte_norm(+b: Word(8n), +k: Nat, +w: Word(k)) ->
  {Mm.Wasm.Bytes.get.go(0n, k, w, Sim.byte_norm(b)) == b : Word(8n)}:
  Sim.bytes_get_byte_norm.if(Sd.Word.is_zero(8n, b), b, k, w, {==})

def Sim.bytes_get_node_norm_lo(p: Nat, +k: Nat, +t: Word(Nat.add(p, k)), lo: Mm.Wasm.Bytes, hi: Mm.Wasm.Bytes) ->
  {Mm.Wasm.Bytes.get.go(1n+p, k, WCon{False{}, t}, Sim.node_norm(lo, hi)) == Mm.Wasm.Bytes.get.go(p, k, t, lo) : Word(8n)}:
  match lo hi:
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.zero{}:
      Equal.sym(Word(8n), Mm.Wasm.Bytes.get.go(p, k, t, Mm.Wasm.Bytes.zero{}), Word.zero(8n), Sim.bytes_get_zero(p, k, t))
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.byte{_}: {==}
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.node{_, _}: {==}
    case Mm.Wasm.Bytes.byte{_} _: {==}
    case Mm.Wasm.Bytes.node{_, _} _: {==}

def Sim.bytes_get_node_norm_hi(p: Nat, +k: Nat, +t: Word(Nat.add(p, k)), lo: Mm.Wasm.Bytes, hi: Mm.Wasm.Bytes) ->
  {Mm.Wasm.Bytes.get.go(1n+p, k, WCon{True{}, t}, Sim.node_norm(lo, hi)) == Mm.Wasm.Bytes.get.go(p, k, t, hi) : Word(8n)}:
  match lo hi:
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.zero{}:
      Equal.sym(Word(8n), Mm.Wasm.Bytes.get.go(p, k, t, Mm.Wasm.Bytes.zero{}), Word.zero(8n), Sim.bytes_get_zero(p, k, t))
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.byte{_}: {==}
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.node{_, _}: {==}
    case Mm.Wasm.Bytes.byte{_} _: {==}
    case Mm.Wasm.Bytes.node{_, _} _: {==}

def Sim.bytes_get_canon(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: Mm.Wasm.Bytes) ->
  {Mm.Wasm.Bytes.get.go(d, k, w, Sim.bytes_canon(d, m)) == Mm.Wasm.Bytes.get.go(d, k, w, m) : Word(8n)}:
  match d w m:
    case 0n w0 Mm.Wasm.Bytes.byte{b}: Sim.bytes_get_byte_norm(b, k, w0)
    case 0n _ Mm.Wasm.Bytes.zero{}: {==}
    case 0n _ Mm.Wasm.Bytes.node{_, _}: {==}
    case 1n+(+p) WCon{False{}, +t} Mm.Wasm.Bytes.node{+lo, +hi}:
      Equal.trans(Word(8n),
        Mm.Wasm.Bytes.get.go(1n+p, k, WCon{False{}, t}, Sim.node_norm(Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi))),
        Mm.Wasm.Bytes.get.go(p, k, t, Sim.bytes_canon(p, lo)),
        Mm.Wasm.Bytes.get.go(p, k, t, lo),
        Sim.bytes_get_node_norm_lo(p, k, t, Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi)),
        Sim.bytes_get_canon(p, k, t, lo))
    case 1n+(+p) WCon{True{}, +t} Mm.Wasm.Bytes.node{+lo, +hi}:
      Equal.trans(Word(8n),
        Mm.Wasm.Bytes.get.go(1n+p, k, WCon{True{}, t}, Sim.node_norm(Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi))),
        Mm.Wasm.Bytes.get.go(p, k, t, Sim.bytes_canon(p, hi)),
        Mm.Wasm.Bytes.get.go(p, k, t, hi),
        Sim.bytes_get_node_norm_hi(p, k, t, Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi)),
        Sim.bytes_get_canon(p, k, t, hi))
    case 1n+_ WCon{False{}, _} Mm.Wasm.Bytes.zero{}: {==}
    case 1n+_ WCon{False{}, _} Mm.Wasm.Bytes.byte{_}: {==}
    case 1n+_ WCon{True{}, _} Mm.Wasm.Bytes.zero{}: {==}
    case 1n+_ WCon{True{}, _} Mm.Wasm.Bytes.byte{_}: {==}

def Sim.byte_norm_idem.if(z: Bool, +b: Word(8n), ez: {Sd.Word.is_zero(8n, b) == z : Bool}) ->
  {Sim.bytes_canon(0n, Bool.pick(Mm.Wasm.Bytes, z, Mm.Wasm.Bytes.zero{}, Mm.Wasm.Bytes.byte{b})) ==
    Bool.pick(Mm.Wasm.Bytes, z, Mm.Wasm.Bytes.zero{}, Mm.Wasm.Bytes.byte{b}) : Mm.Wasm.Bytes}:
  match z:
    case True{}: {==}
    case False{}:
      %Equal.sym(Bool, Sd.Word.is_zero(8n, b), False{}, ez) :
        {Bool.pick(Mm.Wasm.Bytes, _, Mm.Wasm.Bytes.zero{}, Mm.Wasm.Bytes.byte{b}) == Mm.Wasm.Bytes.byte{b} : Mm.Wasm.Bytes}
      {==}

def Sim.byte_norm_idem(+b: Word(8n)) -> {Sim.bytes_canon(0n, Sim.byte_norm(b)) == Sim.byte_norm(b) : Mm.Wasm.Bytes}:
  Sim.byte_norm_idem.if(Sd.Word.is_zero(8n, b), b, {==})

def Sim.bytes_canon_node_norm(p: Nat, lo: Mm.Wasm.Bytes, hi: Mm.Wasm.Bytes,
  elo: {Sim.bytes_canon(p, lo) == lo : Mm.Wasm.Bytes},
  ehi: {Sim.bytes_canon(p, hi) == hi : Mm.Wasm.Bytes}
) -> {Sim.bytes_canon(1n+p, Sim.node_norm(lo, hi)) == Sim.node_norm(lo, hi) : Mm.Wasm.Bytes}:
  match lo hi:
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.zero{}: {==}
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.byte{b}:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.byte{b}), Mm.Wasm.Bytes.byte{b}, ehi) :
        {Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.zero{}), _) == Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.zero{}, Mm.Wasm.Bytes.byte{b}} : Mm.Wasm.Bytes}
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.zero{}), Mm.Wasm.Bytes.zero{}, elo) :
        {Sim.node_norm(_, Mm.Wasm.Bytes.byte{b}) == Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.zero{}, Mm.Wasm.Bytes.byte{b}} : Mm.Wasm.Bytes}
      {==}
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.node{l2, h2}:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.node{l2, h2}), Mm.Wasm.Bytes.node{l2, h2}, ehi) :
        {Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.zero{}), _) == Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.zero{}, Mm.Wasm.Bytes.node{l2, h2}} : Mm.Wasm.Bytes}
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.zero{}), Mm.Wasm.Bytes.zero{}, elo) :
        {Sim.node_norm(_, Mm.Wasm.Bytes.node{l2, h2}) == Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.zero{}, Mm.Wasm.Bytes.node{l2, h2}} : Mm.Wasm.Bytes}
      {==}
    case Mm.Wasm.Bytes.byte{b} h:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.byte{b}), Mm.Wasm.Bytes.byte{b}, elo) :
        {Sim.node_norm(_, Sim.bytes_canon(p, h)) == Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.byte{b}, h} : Mm.Wasm.Bytes}
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, h), h, ehi) :
        {Sim.node_norm(Mm.Wasm.Bytes.byte{b}, _) == Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.byte{b}, h} : Mm.Wasm.Bytes}
      {==}
    case Mm.Wasm.Bytes.node{l1, h1} h:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.node{l1, h1}), Mm.Wasm.Bytes.node{l1, h1}, elo) :
        {Sim.node_norm(_, Sim.bytes_canon(p, h)) == Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.node{l1, h1}, h} : Mm.Wasm.Bytes}
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, h), h, ehi) :
        {Sim.node_norm(Mm.Wasm.Bytes.node{l1, h1}, _) == Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.node{l1, h1}, h} : Mm.Wasm.Bytes}
      {==}

def Sim.bytes_canon_zero(d: Nat) -> {Sim.bytes_canon(d, Mm.Wasm.Bytes.zero{}) == Mm.Wasm.Bytes.zero{} : Mm.Wasm.Bytes}:
  match d:
    case 0n: {==}
    case 1n+_: {==}

def Sim.bytes_canon_idem(d: Nat, m: Mm.Wasm.Bytes) -> {Sim.bytes_canon(d, Sim.bytes_canon(d, m)) == Sim.bytes_canon(d, m) : Mm.Wasm.Bytes}:
  match d m:
    case 0n Mm.Wasm.Bytes.byte{b}: Sim.byte_norm_idem(b)
    case 0n Mm.Wasm.Bytes.zero{}: {==}
    case 0n Mm.Wasm.Bytes.node{_, _}: {==}
    case 1n+(+p) Mm.Wasm.Bytes.node{+lo, +hi}:
      Sim.bytes_canon_node_norm(p, Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi),
        Sim.bytes_canon_idem(p, lo), Sim.bytes_canon_idem(p, hi))
    case 1n+_ Mm.Wasm.Bytes.zero{}: {==}
    case 1n+_ Mm.Wasm.Bytes.byte{_}: {==}

def Sim.bytes_canon_set_node_norm_lo(p: Nat, +k: Nat, +t: Word(Nat.add(p, k)), +b: Word(8n), lo: Mm.Wasm.Bytes, hi: Mm.Wasm.Bytes,
  elo: {Sim.bytes_canon(p, lo) == lo : Mm.Wasm.Bytes},
  ehi: {Sim.bytes_canon(p, hi) == hi : Mm.Wasm.Bytes}
) -> {Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{False{}, t}, Sim.node_norm(lo, hi), b)) ==
      Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, lo, b)), hi) : Mm.Wasm.Bytes}:
  match lo hi:
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.zero{}:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.zero{}), Mm.Wasm.Bytes.zero{}, Sim.bytes_canon_zero(p)) :
        {Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b)), _) ==
          Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b)), Mm.Wasm.Bytes.zero{}) : Mm.Wasm.Bytes}
      {==}
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.byte{x}:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.byte{x}), Mm.Wasm.Bytes.byte{x}, ehi) :
        {Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b)), _) ==
          Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b)), Mm.Wasm.Bytes.byte{x}) : Mm.Wasm.Bytes}
      {==}
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.node{l2, h2}:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.node{l2, h2}), Mm.Wasm.Bytes.node{l2, h2}, ehi) :
        {Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b)), _) ==
          Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b)), Mm.Wasm.Bytes.node{l2, h2}) : Mm.Wasm.Bytes}
      {==}
    case Mm.Wasm.Bytes.byte{x} h:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, h), h, ehi) :
        {Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.byte{x}, b)), _) ==
          Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.byte{x}, b)), h) : Mm.Wasm.Bytes}
      {==}
    case Mm.Wasm.Bytes.node{l1, h1} h:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, h), h, ehi) :
        {Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.node{l1, h1}, b)), _) ==
          Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.node{l1, h1}, b)), h) : Mm.Wasm.Bytes}
      {==}

def Sim.bytes_canon_set_node_norm_hi(p: Nat, +k: Nat, +t: Word(Nat.add(p, k)), +b: Word(8n), lo: Mm.Wasm.Bytes, hi: Mm.Wasm.Bytes,
  elo: {Sim.bytes_canon(p, lo) == lo : Mm.Wasm.Bytes},
  ehi: {Sim.bytes_canon(p, hi) == hi : Mm.Wasm.Bytes}
) -> {Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{True{}, t}, Sim.node_norm(lo, hi), b)) ==
      Sim.node_norm(lo, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, hi, b))) : Mm.Wasm.Bytes}:
  match lo hi:
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.zero{}:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.zero{}), Mm.Wasm.Bytes.zero{}, Sim.bytes_canon_zero(p)) :
        {Sim.node_norm(_, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b))) ==
          Sim.node_norm(Mm.Wasm.Bytes.zero{}, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b))) : Mm.Wasm.Bytes}
      {==}
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.byte{x}:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.zero{}), Mm.Wasm.Bytes.zero{}, Sim.bytes_canon_zero(p)) :
        {Sim.node_norm(_, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.byte{x}, b))) ==
          Sim.node_norm(Mm.Wasm.Bytes.zero{}, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.byte{x}, b))) : Mm.Wasm.Bytes}
      {==}
    case Mm.Wasm.Bytes.zero{} Mm.Wasm.Bytes.node{l2, h2}:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.zero{}), Mm.Wasm.Bytes.zero{}, Sim.bytes_canon_zero(p)) :
        {Sim.node_norm(_, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.node{l2, h2}, b))) ==
          Sim.node_norm(Mm.Wasm.Bytes.zero{}, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.node{l2, h2}, b))) : Mm.Wasm.Bytes}
      {==}
    case Mm.Wasm.Bytes.byte{x} h:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.byte{x}), Mm.Wasm.Bytes.byte{x}, elo) :
        {Sim.node_norm(_, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, h, b))) ==
          Sim.node_norm(Mm.Wasm.Bytes.byte{x}, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, h, b))) : Mm.Wasm.Bytes}
      {==}
    case Mm.Wasm.Bytes.node{l1, h1} h:
      %Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.node{l1, h1}), Mm.Wasm.Bytes.node{l1, h1}, elo) :
        {Sim.node_norm(_, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, h, b))) ==
          Sim.node_norm(Mm.Wasm.Bytes.node{l1, h1}, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, h, b))) : Mm.Wasm.Bytes}
      {==}

def Sim.bytes_canon_set(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: Mm.Wasm.Bytes, +b: Word(8n)) ->
  {Sim.bytes_canon(d, Mm.Wasm.Bytes.set.go(d, k, w, m, b)) ==
    Sim.bytes_canon(d, Mm.Wasm.Bytes.set.go(d, k, w, Sim.bytes_canon(d, m), b)) : Mm.Wasm.Bytes}:
  match d w m:
    case 0n _ _: {==}
    case 1n+(+p) WCon{False{}, +t} Mm.Wasm.Bytes.node{+lo, +hi}:
      Equal.trans(Mm.Wasm.Bytes,
        Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, lo, b)), Sim.bytes_canon(p, hi)),
        Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Sim.bytes_canon(p, lo), b)), Sim.bytes_canon(p, hi)),
        Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{False{}, t}, Sim.node_norm(Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi)), b)),
        Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, z => Sim.node_norm(z, Sim.bytes_canon(p, hi)),
          Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, lo, b)),
          Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Sim.bytes_canon(p, lo), b)),
          Sim.bytes_canon_set(p, k, t, lo, b)),
        Equal.sym(Mm.Wasm.Bytes,
          Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{False{}, t}, Sim.node_norm(Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi)), b)),
          Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Sim.bytes_canon(p, lo), b)), Sim.bytes_canon(p, hi)),
          Sim.bytes_canon_set_node_norm_lo(p, k, t, b, Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi),
            Sim.bytes_canon_idem(p, lo), Sim.bytes_canon_idem(p, hi))))
    case 1n+(+p) WCon{True{}, +t} Mm.Wasm.Bytes.node{+lo, +hi}:
      Equal.trans(Mm.Wasm.Bytes,
        Sim.node_norm(Sim.bytes_canon(p, lo), Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, hi, b))),
        Sim.node_norm(Sim.bytes_canon(p, lo), Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Sim.bytes_canon(p, hi), b))),
        Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{True{}, t}, Sim.node_norm(Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi)), b)),
        Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, z => Sim.node_norm(Sim.bytes_canon(p, lo), z),
          Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, hi, b)),
          Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Sim.bytes_canon(p, hi), b)),
          Sim.bytes_canon_set(p, k, t, hi, b)),
        Equal.sym(Mm.Wasm.Bytes,
          Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{True{}, t}, Sim.node_norm(Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi)), b)),
          Sim.node_norm(Sim.bytes_canon(p, lo), Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, Sim.bytes_canon(p, hi), b))),
          Sim.bytes_canon_set_node_norm_hi(p, k, t, b, Sim.bytes_canon(p, lo), Sim.bytes_canon(p, hi),
            Sim.bytes_canon_idem(p, lo), Sim.bytes_canon_idem(p, hi))))
    case 1n+_ WCon{False{}, _} Mm.Wasm.Bytes.zero{}: {==}
    case 1n+_ WCon{False{}, _} Mm.Wasm.Bytes.byte{_}: {==}
    case 1n+_ WCon{True{}, _} Mm.Wasm.Bytes.zero{}: {==}
    case 1n+_ WCon{True{}, _} Mm.Wasm.Bytes.byte{_}: {==}

def Sim.mem_trie_canon(d: Nat, +xs: List<&2, Word(8n)>) ->
  {Sim.bytes_canon(d, Sim.mem_trie(d, xs)) == Sim.mem_trie(d, xs) : Mm.Wasm.Bytes}:
  match d:
    case 0n:
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(0n, xs), Sim.byte_norm(Sm.Sem.byte_get(xs, 0n)), Sim.mem_trie_zero(xs)) :
        {Sim.bytes_canon(0n, _) == _ : Mm.Wasm.Bytes}
      Sim.byte_norm_idem(Sm.Sem.byte_get(xs, 0n))
    case 1n+(+p):
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(1n+p, xs),
        Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))),
        Sim.mem_trie_succ(p, xs)) :
        {Sim.bytes_canon(1n+p, _) == _ : Mm.Wasm.Bytes}
      Sim.bytes_canon_node_norm(p, Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs))),
        Sim.mem_trie_canon(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie_canon(p, Sim.trim(Sim.odds(xs))))

# Trim / evens / odds lemmas for byte_get and byte_set
def Sim.byte_get_trim_cons.if(z: Bool, +b: Word(8n), i: Nat, ez: {Sd.Word.is_zero(8n, b) == z : Bool}) ->
  {Sm.Sem.byte_get(Bool.pick(List<&2, Word(8n)>, z, Nil{}, Con{b, Nil{}}), i) == Sm.Sem.byte_get(Con{b, Nil{}}, i) : Word(8n)}:
  match z i:
    case False{} _: {==}
    case True{} 0n: Equal.sym(Word(8n), b, Word.zero(8n), Sim.word_cmp_eq(8n, b, Word.zero(8n), ez))
    case True{} 1n+_: {==}

def Sim.byte_get_trim_cons(+b: Word(8n), r: List<&2, Word(8n)>, i: Nat,
  ih: {Sm.Sem.byte_get(r, i) == Sm.Sem.byte_get(r, i) : Word(8n)}
) -> {Sm.Sem.byte_get(Sim.trim.cons(b, r), i) == Sm.Sem.byte_get(Con{b, r}, i) : Word(8n)}:
  match r:
    case Nil{}: Sim.byte_get_trim_cons.if(Sd.Word.is_zero(8n, b), b, i, {==})
    case Con{_, _}: {==}

def Sim.byte_get_trim(xs: List<&2, Word(8n)>, i: Nat) -> {Sm.Sem.byte_get(Sim.trim(xs), i) == Sm.Sem.byte_get(xs, i) : Word(8n)}:
  match xs i:
    case Nil{} _: {==}
    case Con{+b, +rest} 0n:
      Sim.byte_get_trim_cons(b, Sim.trim(rest), 0n, {==})
    case Con{+b, +rest} 1n+(+j):
      Equal.trans(Word(8n),
        Sm.Sem.byte_get(Sim.trim.cons(b, Sim.trim(rest)), 1n+j),
        Sm.Sem.byte_get(Con{b, Sim.trim(rest)}, 1n+j),
        Sm.Sem.byte_get(rest, j),
        Sim.byte_get_trim_cons(b, Sim.trim(rest), 1n+j, {==}),
        Sim.byte_get_trim(rest, j))

def Sim.byte_get_evens(xs: List<&2, Word(8n)>, j: Nat) ->
  {Sm.Sem.byte_get(Sim.evens(xs), j) == Sm.Sem.byte_get(xs, Nat.double(j)) : Word(8n)}:
  match xs j:
    case Nil{} _: {==}
    case Con{_, Nil{}} 0n: {==}
    case Con{_, Nil{}} 1n+_: {==}
    case Con{_, Con{_, _}} 0n: {==}
    case Con{_, Con{_, rest}} 1n+p: Sim.byte_get_evens(rest, p)

def Sim.byte_get_odds(xs: List<&2, Word(8n)>, j: Nat) ->
  {Sm.Sem.byte_get(Sim.odds(xs), j) == Sm.Sem.byte_get(xs, 1n+Nat.double(j)) : Word(8n)}:
  match xs j:
    case Nil{} _: {==}
    case Con{_, Nil{}} _: {==}
    case Con{_, Con{_, _}} 0n: {==}
    case Con{_, Con{_, rest}} 1n+p: Sim.byte_get_odds(rest, p)

def Sim.bytes_get_mem_trie(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), +xs: List<&2, Word(8n)>) ->
  {Mm.Wasm.Bytes.get.go(d, k, w, Sim.mem_trie(d, xs)) == Sm.Sem.byte_get(xs, Word.to_nat(d, Sd.Word.low(d, k, w))) : Word(8n)}:
  match d w:
    case 0n w0:
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(0n, xs), Sim.byte_norm(Sm.Sem.byte_get(xs, 0n)), Sim.mem_trie_zero(xs)) :
        {Mm.Wasm.Bytes.get.go(0n, k, w0, _) == Sm.Sem.byte_get(xs, 0n) : Word(8n)}
      Sim.bytes_get_byte_norm(Sm.Sem.byte_get(xs, 0n), k, w0)
    case 1n+(+p) WCon{False{}, +t}:
      +j = Word.to_nat(p, Sd.Word.low(p, k, t))
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(1n+p, xs),
        Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))),
        Sim.mem_trie_succ(p, xs)) :
        {Mm.Wasm.Bytes.get.go(1n+p, k, WCon{False{}, t}, _) == Sm.Sem.byte_get(xs, Nat.double(j)) : Word(8n)}
      Equal.trans(Word(8n),
        Mm.Wasm.Bytes.get.go(1n+p, k, WCon{False{}, t}, Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs))))),
        Mm.Wasm.Bytes.get.go(p, k, t, Sim.mem_trie(p, Sim.trim(Sim.evens(xs)))),
        Sm.Sem.byte_get(xs, Nat.double(j)),
        Sim.bytes_get_node_norm_lo(p, k, t, Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))),
        Equal.trans(Word(8n),
          Mm.Wasm.Bytes.get.go(p, k, t, Sim.mem_trie(p, Sim.trim(Sim.evens(xs)))),
          Sm.Sem.byte_get(Sim.trim(Sim.evens(xs)), j),
          Sm.Sem.byte_get(xs, Nat.double(j)),
          Sim.bytes_get_mem_trie(p, k, t, Sim.trim(Sim.evens(xs))),
          Equal.trans(Word(8n),
            Sm.Sem.byte_get(Sim.trim(Sim.evens(xs)), j),
            Sm.Sem.byte_get(Sim.evens(xs), j),
            Sm.Sem.byte_get(xs, Nat.double(j)),
            Sim.byte_get_trim(Sim.evens(xs), j),
            Sim.byte_get_evens(xs, j))))
    case 1n+(+p) WCon{True{}, +t}:
      +j = Word.to_nat(p, Sd.Word.low(p, k, t))
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(1n+p, xs),
        Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))),
        Sim.mem_trie_succ(p, xs)) :
        {Mm.Wasm.Bytes.get.go(1n+p, k, WCon{True{}, t}, _) == Sm.Sem.byte_get(xs, 1n+Nat.double(j)) : Word(8n)}
      Equal.trans(Word(8n),
        Mm.Wasm.Bytes.get.go(1n+p, k, WCon{True{}, t}, Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs))))),
        Mm.Wasm.Bytes.get.go(p, k, t, Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))),
        Sm.Sem.byte_get(xs, 1n+Nat.double(j)),
        Sim.bytes_get_node_norm_hi(p, k, t, Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))),
        Equal.trans(Word(8n),
          Mm.Wasm.Bytes.get.go(p, k, t, Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))),
          Sm.Sem.byte_get(Sim.trim(Sim.odds(xs)), j),
          Sm.Sem.byte_get(xs, 1n+Nat.double(j)),
          Sim.bytes_get_mem_trie(p, k, t, Sim.trim(Sim.odds(xs))),
          Equal.trans(Word(8n),
            Sm.Sem.byte_get(Sim.trim(Sim.odds(xs)), j),
            Sm.Sem.byte_get(Sim.odds(xs), j),
            Sm.Sem.byte_get(xs, 1n+Nat.double(j)),
            Sim.byte_get_trim(Sim.odds(xs), j),
            Sim.byte_get_odds(xs, j))))

def Sim.bytes_get_agree(+mem: List<&2, Word(8n)>, +bytes: Mm.Wasm.Bytes, +a: Word(64n),
  hagree: Sim.MemAgree(mem, bytes)
) -> {Mm.Wasm.Bytes.get(False{}, a, bytes) == Sm.Sem.byte_get(mem, Word.to_nat(32n, Sd.Word.low(32n, 32n, a))) : Word(8n)}:
  Equal.trans(Word(8n),
    Mm.Wasm.Bytes.get(False{}, a, bytes),
    Mm.Wasm.Bytes.get.go(32n, 32n, a, Sim.bytes_canon(32n, bytes)),
    Sm.Sem.byte_get(mem, Word.to_nat(32n, Sd.Word.low(32n, 32n, a))),
    Equal.sym(Word(8n), Mm.Wasm.Bytes.get.go(32n, 32n, a, Sim.bytes_canon(32n, bytes)), Mm.Wasm.Bytes.get.go(32n, 32n, a, bytes),
      Sim.bytes_get_canon(32n, 32n, a, bytes)),
    Equal.trans(Word(8n),
      Mm.Wasm.Bytes.get.go(32n, 32n, a, Sim.bytes_canon(32n, bytes)),
      Mm.Wasm.Bytes.get.go(32n, 32n, a, Sim.mem_trie(32n, mem)),
      Sm.Sem.byte_get(mem, Word.to_nat(32n, Sd.Word.low(32n, 32n, a))),
      Equal.cong(Mm.Wasm.Bytes, Word(8n), z => Mm.Wasm.Bytes.get.go(32n, 32n, a, z),
        Sim.bytes_canon(32n, bytes), Sim.mem_trie(32n, mem), hagree),
      Sim.bytes_get_mem_trie(32n, 32n, a, mem)))

# Trim / byte_set / evens / odds commutation lemmas
def Sim.trim_cons_zero_nil() -> {Sim.trim.cons(Word.zero(8n), Nil{}) == Nil{} : List<&2, Word(8n)>}:
  {==}

def Sim.trim_byte_set_trim.if(z: Bool, +x: Word(8n), +j: Nat, +b: Word(8n), ez: {Sd.Word.is_zero(8n, x) == z : Bool}) ->
  {Sim.trim(Sm.Sem.byte_set(Bool.pick(List<&2, Word(8n)>, z, Nil{}, Con{x, Nil{}}), j, b)) ==
    Sim.trim(Sm.Sem.byte_set(Con{x, Nil{}}, j, b)) : List<&2, Word(8n)>}:
  match z j:
    case False{} _: {==}
    case True{} 0n: {==}
    case True{} 1n+p:
      %Equal.sym(Word(8n), x, Word.zero(8n), Sim.word_cmp_eq(8n, x, Word.zero(8n), ez)) :
        {Sim.trim.cons(Word.zero(8n), Sim.trim(Sm.Sem.byte_set(Nil{}, p, b))) ==
          Sim.trim.cons(_, Sim.trim(Sm.Sem.byte_set(Nil{}, p, b))) : List<&2, Word(8n)>}
      {==}

def Sim.trim_idem.if(z: Bool, +x: Word(8n), ez: {Sd.Word.is_zero(8n, x) == z : Bool}) ->
  {Sim.trim(Bool.pick(List<&2, Word(8n)>, z, Nil{}, Con{x, Nil{}})) == Bool.pick(List<&2, Word(8n)>, z, Nil{}, Con{x, Nil{}}) : List<&2, Word(8n)>}:
  match z:
    case True{}: {==}
    case False{}:
      %Equal.sym(Bool, Sd.Word.is_zero(8n, x), False{}, ez) :
        {Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{x, Nil{}}) == Con{x, Nil{}} : List<&2, Word(8n)>}
      {==}

def Sim.trim_idem.cons(+x: Word(8n), r: List<&2, Word(8n)>, hr: {Sim.trim(r) == r : List<&2, Word(8n)>}) ->
  {Sim.trim(Sim.trim.cons(x, r)) == Sim.trim.cons(x, r) : List<&2, Word(8n)>}:
  match r:
    case Nil{}: Sim.trim_idem.if(Sd.Word.is_zero(8n, x), x, {==})
    case Con{h, t}:
      %Equal.sym(List<&2, Word(8n)>, Sim.trim(Con{h, t}), Con{h, t}, hr) :
        {Sim.trim.cons(x, _) == Con{x, Con{h, t}} : List<&2, Word(8n)>}
      {==}

def Sim.trim_idem(xs: List<&2, Word(8n)>) -> {Sim.trim(Sim.trim(xs)) == Sim.trim(xs) : List<&2, Word(8n)>}:
  match xs:
    case Nil{}: {==}
    case Con{x, +rest}: Sim.trim_idem.cons(x, Sim.trim(rest), Sim.trim_idem(rest))

def Sim.trim_byte_set_trim.go(+x: Word(8n), r: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>, j: Nat, +b: Word(8n),
  er: {Sim.trim(rest) == r : List<&2, Word(8n)>},
  ih: @p:Nat -> {Sim.trim(Sm.Sem.byte_set(Sim.trim(rest), p, b)) == Sim.trim(Sm.Sem.byte_set(rest, p, b)) : List<&2, Word(8n)>}
) -> {Sim.trim(Sm.Sem.byte_set(Sim.trim.cons(x, r), j, b)) == Sim.trim(Sm.Sem.byte_set(Con{x, rest}, j, b)) : List<&2, Word(8n)>}:
  match r j:
    case Nil{} 0n:
      Equal.trans(List<&2, Word(8n)>,
        Sim.trim(Sm.Sem.byte_set(Sim.trim.cons(x, Nil{}), 0n, b)),
        Sim.trim(Sm.Sem.byte_set(Con{x, Nil{}}, 0n, b)),
        Sim.trim.cons(b, Sim.trim(rest)),
        Sim.trim_byte_set_trim.if(Sd.Word.is_zero(8n, x), x, 0n, b, {==}),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(b, z), Nil{}, Sim.trim(rest),
          Equal.sym(List<&2, Word(8n)>, Sim.trim(rest), Nil{}, er)))
    case Nil{} 1n+(+p):
      Equal.trans(List<&2, Word(8n)>,
        Sim.trim(Sm.Sem.byte_set(Sim.trim.cons(x, Nil{}), 1n+p, b)),
        Sim.trim(Sm.Sem.byte_set(Con{x, Nil{}}, 1n+p, b)),
        Sim.trim.cons(x, Sim.trim(Sm.Sem.byte_set(rest, p, b))),
        Sim.trim_byte_set_trim.if(Sd.Word.is_zero(8n, x), x, 1n+p, b, {==}),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(x, z),
          Sim.trim(Sm.Sem.byte_set(Nil{}, p, b)), Sim.trim(Sm.Sem.byte_set(rest, p, b)),
          Equal.trans(List<&2, Word(8n)>, Sim.trim(Sm.Sem.byte_set(Nil{}, p, b)),
            Sim.trim(Sm.Sem.byte_set(Sim.trim(rest), p, b)), Sim.trim(Sm.Sem.byte_set(rest, p, b)),
            Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim(Sm.Sem.byte_set(z, p, b)), Nil{}, Sim.trim(rest),
              Equal.sym(List<&2, Word(8n)>, Sim.trim(rest), Nil{}, er)),
            ih(p))))
    case Con{h, t} 0n:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(b, z), Sim.trim(Con{h, t}), Sim.trim(rest),
        Equal.trans(List<&2, Word(8n)>, Sim.trim(Con{h, t}), Sim.trim(Sim.trim(rest)), Sim.trim(rest),
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim(z), Con{h, t}, Sim.trim(rest),
            Equal.sym(List<&2, Word(8n)>, Sim.trim(rest), Con{h, t}, er)),
          Sim.trim_idem(rest)))
    case Con{h, t} 1n+(+p):
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(x, z),
        Sim.trim(Sm.Sem.byte_set(Con{h, t}, p, b)), Sim.trim(Sm.Sem.byte_set(rest, p, b)),
        Equal.trans(List<&2, Word(8n)>, Sim.trim(Sm.Sem.byte_set(Con{h, t}, p, b)),
          Sim.trim(Sm.Sem.byte_set(Sim.trim(rest), p, b)), Sim.trim(Sm.Sem.byte_set(rest, p, b)),
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim(Sm.Sem.byte_set(z, p, b)), Con{h, t}, Sim.trim(rest),
            Equal.sym(List<&2, Word(8n)>, Sim.trim(rest), Con{h, t}, er)),
          ih(p)))

def Sim.trim_byte_set_trim(xs: List<&2, Word(8n)>, +j: Nat, +b: Word(8n)) ->
  {Sim.trim(Sm.Sem.byte_set(Sim.trim(xs), j, b)) == Sim.trim(Sm.Sem.byte_set(xs, j, b)) : List<&2, Word(8n)>}:
  match xs:
    case Nil{}: {==}
    case Con{x, +rest}:
      Sim.trim_byte_set_trim.go(x, Sim.trim(rest), rest, j, b, {==}, p => Sim.trim_byte_set_trim(rest, p, b))

def Sim.trim_evens_set_even(xs: List<&2, Word(8n)>, j: Nat, +b: Word(8n)) ->
  {Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, Nat.double(j), b))) == Sim.trim(Sm.Sem.byte_set(Sim.evens(xs), j, b)) : List<&2, Word(8n)>}:
  match xs j:
    case Nil{} 0n: {==}
    case Nil{} 1n+p:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(Word.zero(8n), z),
        Sim.trim(Sim.evens(Sm.Sem.byte_set(Nil{}, Nat.double(p), b))),
        Sim.trim(Sm.Sem.byte_set(Nil{}, p, b)),
        Sim.trim_evens_set_even(Nil{}, p, b))
    case Con{_, Nil{}} 0n: {==}
    case Con{h, Nil{}} 1n+p:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(h, z),
        Sim.trim(Sim.evens(Sm.Sem.byte_set(Nil{}, Nat.double(p), b))),
        Sim.trim(Sm.Sem.byte_set(Nil{}, p, b)),
        Sim.trim_evens_set_even(Nil{}, p, b))
    case Con{_, Con{_, _}} 0n: {==}
    case Con{h, Con{_, rest}} 1n+p:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(h, z),
        Sim.trim(Sim.evens(Sm.Sem.byte_set(rest, Nat.double(p), b))),
        Sim.trim(Sm.Sem.byte_set(Sim.evens(rest), p, b)),
        Sim.trim_evens_set_even(rest, p, b))

def Sim.trim_odds_set_even(xs: List<&2, Word(8n)>, j: Nat, +b: Word(8n)) ->
  {Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, Nat.double(j), b))) == Sim.trim(Sim.odds(xs)) : List<&2, Word(8n)>}:
  match xs j:
    case Nil{} 0n: {==}
    case Nil{} 1n+p:
      Equal.trans(List<&2, Word(8n)>,
        Sim.trim.cons(Word.zero(8n), Sim.trim(Sim.odds(Sm.Sem.byte_set(Nil{}, Nat.double(p), b)))),
        Sim.trim.cons(Word.zero(8n), Nil{}),
        Nil{},
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(Word.zero(8n), z),
          Sim.trim(Sim.odds(Sm.Sem.byte_set(Nil{}, Nat.double(p), b))), Nil{}, Sim.trim_odds_set_even(Nil{}, p, b)),
        {==})
    case Con{_, Nil{}} 0n: {==}
    case Con{_, Nil{}} 1n+p:
      Equal.trans(List<&2, Word(8n)>,
        Sim.trim.cons(Word.zero(8n), Sim.trim(Sim.odds(Sm.Sem.byte_set(Nil{}, Nat.double(p), b)))),
        Sim.trim.cons(Word.zero(8n), Nil{}),
        Nil{},
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(Word.zero(8n), z),
          Sim.trim(Sim.odds(Sm.Sem.byte_set(Nil{}, Nat.double(p), b))), Nil{}, Sim.trim_odds_set_even(Nil{}, p, b)),
        {==})
    case Con{_, Con{_, _}} 0n: {==}
    case Con{_, Con{k, rest}} 1n+p:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(k, z),
        Sim.trim(Sim.odds(Sm.Sem.byte_set(rest, Nat.double(p), b))),
        Sim.trim(Sim.odds(rest)),
        Sim.trim_odds_set_even(rest, p, b))

def Sim.trim_evens_set_odd(xs: List<&2, Word(8n)>, j: Nat, +b: Word(8n)) ->
  {Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))) == Sim.trim(Sim.evens(xs)) : List<&2, Word(8n)>}:
  match xs j:
    case Nil{} 0n: {==}
    case Nil{} 1n+p:
      Equal.trans(List<&2, Word(8n)>,
        Sim.trim.cons(Word.zero(8n), Sim.trim(Sim.evens(Sm.Sem.byte_set(Nil{}, 1n+Nat.double(p), b)))),
        Sim.trim.cons(Word.zero(8n), Nil{}),
        Nil{},
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(Word.zero(8n), z),
          Sim.trim(Sim.evens(Sm.Sem.byte_set(Nil{}, 1n+Nat.double(p), b))), Nil{}, Sim.trim_evens_set_odd(Nil{}, p, b)),
        {==})
    case Con{_, Nil{}} 0n: {==}
    case Con{h, Nil{}} 1n+p:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(h, z),
        Sim.trim(Sim.evens(Sm.Sem.byte_set(Nil{}, 1n+Nat.double(p), b))), Nil{}, Sim.trim_evens_set_odd(Nil{}, p, b))
    case Con{_, Con{_, _}} 0n: {==}
    case Con{h, Con{_, rest}} 1n+p:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(h, z),
        Sim.trim(Sim.evens(Sm.Sem.byte_set(rest, 1n+Nat.double(p), b))),
        Sim.trim(Sim.evens(rest)),
        Sim.trim_evens_set_odd(rest, p, b))

def Sim.trim_odds_set_odd(xs: List<&2, Word(8n)>, j: Nat, +b: Word(8n)) ->
  {Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))) == Sim.trim(Sm.Sem.byte_set(Sim.odds(xs), j, b)) : List<&2, Word(8n)>}:
  match xs j:
    case Nil{} 0n: {==}
    case Nil{} 1n+p:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(Word.zero(8n), z),
        Sim.trim(Sim.odds(Sm.Sem.byte_set(Nil{}, 1n+Nat.double(p), b))),
        Sim.trim(Sm.Sem.byte_set(Nil{}, p, b)),
        Sim.trim_odds_set_odd(Nil{}, p, b))
    case Con{_, Nil{}} 0n: {==}
    case Con{_, Nil{}} 1n+p:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(Word.zero(8n), z),
        Sim.trim(Sim.odds(Sm.Sem.byte_set(Nil{}, 1n+Nat.double(p), b))),
        Sim.trim(Sm.Sem.byte_set(Nil{}, p, b)),
        Sim.trim_odds_set_odd(Nil{}, p, b))
    case Con{_, Con{_, _}} 0n: {==}
    case Con{_, Con{k, rest}} 1n+p:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(k, z),
        Sim.trim(Sim.odds(Sm.Sem.byte_set(rest, 1n+Nat.double(p), b))),
        Sim.trim(Sm.Sem.byte_set(Sim.odds(rest), p, b)),
        Sim.trim_odds_set_odd(rest, p, b))

def Sim.trim_evens_trim.one(z: Bool, +x: Word(8n), ez: {Sd.Word.is_zero(8n, x) == z : Bool}) ->
  {Sim.trim(Sim.evens(Bool.pick(List<&2, Word(8n)>, z, Nil{}, Con{x, Nil{}}))) ==
    Bool.pick(List<&2, Word(8n)>, z, Nil{}, Con{x, Nil{}}) : List<&2, Word(8n)>}:
  match z:
    case True{}: {==}
    case False{}:
      %Equal.sym(Bool, Sd.Word.is_zero(8n, x), False{}, ez) :
        {Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{x, Nil{}}) == Con{x, Nil{}} : List<&2, Word(8n)>}
      {==}

def Sim.trim_odds_trim.one(z: Bool, +x: Word(8n)) ->
  {Sim.trim(Sim.odds(Bool.pick(List<&2, Word(8n)>, z, Nil{}, Con{x, Nil{}}))) == Nil{} : List<&2, Word(8n)>}:
  match z:
    case True{}: {==}
    case False{}: {==}

def Sim.trim_evens_trim.two(zx: Bool, zy: Bool, +x: Word(8n), +y: Word(8n),
  +ezx: {Sd.Word.is_zero(8n, x) == zx : Bool}, ezy: {Sd.Word.is_zero(8n, y) == zy : Bool}
) -> {Sim.trim(Sim.evens(Sim.trim.cons(x, Bool.pick(List<&2, Word(8n)>, zy, Nil{}, Con{y, Nil{}})))) ==
      Sim.trim.cons(x, Nil{}) : List<&2, Word(8n)>}:
  match zx zy:
    case _ False{}: {==}
    case True{} True{}:
      %Equal.sym(Bool, Sd.Word.is_zero(8n, x), True{}, ezx) :
        {Sim.trim(Sim.evens(Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{x, Nil{}}))) == Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{x, Nil{}}) : List<&2, Word(8n)>}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, Sd.Word.is_zero(8n, x), False{}, ezx) :
        {Sim.trim(Sim.evens(Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{x, Nil{}}))) == Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{x, Nil{}}) : List<&2, Word(8n)>}
      Sim.trim_evens_trim.one(False{}, x, ezx)

def Sim.trim_odds_trim.two(zx: Bool, zy: Bool, +x: Word(8n), +y: Word(8n),
  ezx: {Sd.Word.is_zero(8n, x) == zx : Bool}, ezy: {Sd.Word.is_zero(8n, y) == zy : Bool}
) -> {Sim.trim(Sim.odds(Sim.trim.cons(x, Bool.pick(List<&2, Word(8n)>, zy, Nil{}, Con{y, Nil{}})))) ==
      Sim.trim.cons(y, Nil{}) : List<&2, Word(8n)>}:
  match zx zy:
    case _ False{}:
      %Equal.sym(Bool, Sd.Word.is_zero(8n, y), False{}, ezy) :
        {Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{y, Nil{}}) == Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{y, Nil{}}) : List<&2, Word(8n)>}
      {==}
    case True{} True{}:
      %Equal.sym(Bool, Sd.Word.is_zero(8n, x), True{}, ezx) :
        {Sim.trim(Sim.odds(Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{x, Nil{}}))) == Sim.trim.cons(y, Nil{}) : List<&2, Word(8n)>}
      %Equal.sym(Bool, Sd.Word.is_zero(8n, y), True{}, ezy) :
        {Nil{} == Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{y, Nil{}}) : List<&2, Word(8n)>}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, Sd.Word.is_zero(8n, x), False{}, ezx) :
        {Sim.trim(Sim.odds(Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{x, Nil{}}))) == Sim.trim.cons(y, Nil{}) : List<&2, Word(8n)>}
      %Equal.sym(Bool, Sd.Word.is_zero(8n, y), True{}, ezy) :
        {Nil{} == Bool.pick(List<&2, Word(8n)>, _, Nil{}, Con{y, Nil{}}) : List<&2, Word(8n)>}
      {==}

def Sim.trim_evens_trim.step(+x: Word(8n), +y: Word(8n), r: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>,
  er: {Sim.trim(rest) == r : List<&2, Word(8n)>},
  ih: {Sim.trim(Sim.evens(Sim.trim(rest))) == Sim.trim(Sim.evens(rest)) : List<&2, Word(8n)>}
) -> {Sim.trim(Sim.evens(Sim.trim.cons(x, Sim.trim.cons(y, r)))) == Sim.trim.cons(x, Sim.trim(Sim.evens(rest))) : List<&2, Word(8n)>}:
  match r:
    case Nil{}:
      +he = Equal.trans(List<&2, Word(8n)>, Sim.trim(Sim.evens(rest)), Sim.trim(Sim.evens(Sim.trim(rest))), Nil{},
        Equal.sym(List<&2, Word(8n)>, Sim.trim(Sim.evens(Sim.trim(rest))), Sim.trim(Sim.evens(rest)), ih),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim(Sim.evens(z)), Sim.trim(rest), Nil{}, er))
      Equal.trans(List<&2, Word(8n)>,
        Sim.trim(Sim.evens(Sim.trim.cons(x, Sim.trim.cons(y, Nil{})))),
        Sim.trim.cons(x, Nil{}),
        Sim.trim.cons(x, Sim.trim(Sim.evens(rest))),
        Sim.trim_evens_trim.two(Sd.Word.is_zero(8n, x), Sd.Word.is_zero(8n, y), x, y, {==}, {==}),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(x, z), Nil{}, Sim.trim(Sim.evens(rest)),
          Equal.sym(List<&2, Word(8n)>, Sim.trim(Sim.evens(rest)), Nil{}, he)))
    case Con{h, t}:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(x, z),
        Sim.trim(Sim.evens(Con{h, t})), Sim.trim(Sim.evens(rest)),
        Equal.trans(List<&2, Word(8n)>, Sim.trim(Sim.evens(Con{h, t})), Sim.trim(Sim.evens(Sim.trim(rest))), Sim.trim(Sim.evens(rest)),
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim(Sim.evens(z)), Con{h, t}, Sim.trim(rest),
            Equal.sym(List<&2, Word(8n)>, Sim.trim(rest), Con{h, t}, er)),
          ih))

def Sim.trim_odds_trim.step(+x: Word(8n), +y: Word(8n), r: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>,
  er: {Sim.trim(rest) == r : List<&2, Word(8n)>},
  ih: {Sim.trim(Sim.odds(Sim.trim(rest))) == Sim.trim(Sim.odds(rest)) : List<&2, Word(8n)>}
) -> {Sim.trim(Sim.odds(Sim.trim.cons(x, Sim.trim.cons(y, r)))) == Sim.trim.cons(y, Sim.trim(Sim.odds(rest))) : List<&2, Word(8n)>}:
  match r:
    case Nil{}:
      +ho = Equal.trans(List<&2, Word(8n)>, Sim.trim(Sim.odds(rest)), Sim.trim(Sim.odds(Sim.trim(rest))), Nil{},
        Equal.sym(List<&2, Word(8n)>, Sim.trim(Sim.odds(Sim.trim(rest))), Sim.trim(Sim.odds(rest)), ih),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim(Sim.odds(z)), Sim.trim(rest), Nil{}, er))
      Equal.trans(List<&2, Word(8n)>,
        Sim.trim(Sim.odds(Sim.trim.cons(x, Sim.trim.cons(y, Nil{})))),
        Sim.trim.cons(y, Nil{}),
        Sim.trim.cons(y, Sim.trim(Sim.odds(rest))),
        Sim.trim_odds_trim.two(Sd.Word.is_zero(8n, x), Sd.Word.is_zero(8n, y), x, y, {==}, {==}),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(y, z), Nil{}, Sim.trim(Sim.odds(rest)),
          Equal.sym(List<&2, Word(8n)>, Sim.trim(Sim.odds(rest)), Nil{}, ho)))
    case Con{h, t}:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim.cons(y, z),
        Sim.trim(Sim.odds(Con{h, t})), Sim.trim(Sim.odds(rest)),
        Equal.trans(List<&2, Word(8n)>, Sim.trim(Sim.odds(Con{h, t})), Sim.trim(Sim.odds(Sim.trim(rest))), Sim.trim(Sim.odds(rest)),
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Sim.trim(Sim.odds(z)), Con{h, t}, Sim.trim(rest),
            Equal.sym(List<&2, Word(8n)>, Sim.trim(rest), Con{h, t}, er)),
          ih))

def Sim.trim_evens_trim(xs: List<&2, Word(8n)>) ->
  {Sim.trim(Sim.evens(Sim.trim(xs))) == Sim.trim(Sim.evens(xs)) : List<&2, Word(8n)>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, Nil{}}: Sim.trim_evens_trim.one(Sd.Word.is_zero(8n, x), x, {==})
    case Con{x, Con{y, +rest}}: Sim.trim_evens_trim.step(x, y, Sim.trim(rest), rest, {==}, Sim.trim_evens_trim(rest))

def Sim.trim_odds_trim(xs: List<&2, Word(8n)>) ->
  {Sim.trim(Sim.odds(Sim.trim(xs))) == Sim.trim(Sim.odds(xs)) : List<&2, Word(8n)>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, Nil{}}: Sim.trim_odds_trim.one(Sd.Word.is_zero(8n, x), x)
    case Con{x, Con{y, +rest}}: Sim.trim_odds_trim.step(x, y, Sim.trim(rest), rest, {==}, Sim.trim_odds_trim(rest))

def Sim.mem_trie_trim(d: Nat, +xs: List<&2, Word(8n)>) ->
  {Sim.mem_trie(d, Sim.trim(xs)) == Sim.mem_trie(d, xs) : Mm.Wasm.Bytes}:
  match d:
    case 0n:
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(0n, Sim.trim(xs)), Sim.byte_norm(Sm.Sem.byte_get(Sim.trim(xs), 0n)), Sim.mem_trie_zero(Sim.trim(xs))) :
        {_ == Sim.mem_trie(0n, xs) : Mm.Wasm.Bytes}
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(0n, xs), Sim.byte_norm(Sm.Sem.byte_get(xs, 0n)), Sim.mem_trie_zero(xs)) :
        {Sim.byte_norm(Sm.Sem.byte_get(Sim.trim(xs), 0n)) == _ : Mm.Wasm.Bytes}
      Equal.cong(Word(8n), Mm.Wasm.Bytes, z => Sim.byte_norm(z), Sm.Sem.byte_get(Sim.trim(xs), 0n), Sm.Sem.byte_get(xs, 0n),
        Sim.byte_get_trim(xs, 0n))
    case 1n+(+p):
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(1n+p, Sim.trim(xs)),
        Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(Sim.trim(xs)))), Sim.mem_trie(p, Sim.trim(Sim.odds(Sim.trim(xs))))),
        Sim.mem_trie_succ(p, Sim.trim(xs))) :
        {_ == Sim.mem_trie(1n+p, xs) : Mm.Wasm.Bytes}
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(1n+p, xs),
        Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))),
        Sim.mem_trie_succ(p, xs)) :
        {Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(Sim.trim(xs)))), Sim.mem_trie(p, Sim.trim(Sim.odds(Sim.trim(xs))))) == _ : Mm.Wasm.Bytes}
      %Equal.sym(List<&2, Word(8n)>, Sim.trim(Sim.evens(Sim.trim(xs))), Sim.trim(Sim.evens(xs)), Sim.trim_evens_trim(xs)) :
        {Sim.node_norm(Sim.mem_trie(p, _), Sim.mem_trie(p, Sim.trim(Sim.odds(Sim.trim(xs))))) ==
          Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))) : Mm.Wasm.Bytes}
      %Equal.sym(List<&2, Word(8n)>, Sim.trim(Sim.odds(Sim.trim(xs))), Sim.trim(Sim.odds(xs)), Sim.trim_odds_trim(xs)) :
        {Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, _)) ==
          Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))) : Mm.Wasm.Bytes}
      {==}

def Sim.sem_byte_get_set_zero(xs: List<&2, Word(8n)>, +b: Word(8n)) ->
  {Sm.Sem.byte_get(Sm.Sem.byte_set(xs, 0n, b), 0n) == b : Word(8n)}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

# Exact single-byte write preservation on `Sim.mem_trie`!
def Sim.bytes_set_mem_trie(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), +xs: List<&2, Word(8n)>, +b: Word(8n)) ->
  {Sim.bytes_canon(d, Mm.Wasm.Bytes.set.go(d, k, w, Sim.mem_trie(d, xs), b)) ==
    Sim.mem_trie(d, Sm.Sem.byte_set(xs, Word.to_nat(d, Sd.Word.low(d, k, w)), b)) : Mm.Wasm.Bytes}:
  match d w:
    case 0n _:
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(0n, Sm.Sem.byte_set(xs, 0n, b)), Sim.byte_norm(Sm.Sem.byte_get(Sm.Sem.byte_set(xs, 0n, b), 0n)),
        Sim.mem_trie_zero(Sm.Sem.byte_set(xs, 0n, b))) :
        {Sim.byte_norm(b) == _ : Mm.Wasm.Bytes}
      Equal.cong(Word(8n), Mm.Wasm.Bytes, z => Sim.byte_norm(z), b, Sm.Sem.byte_get(Sm.Sem.byte_set(xs, 0n, b), 0n),
        Equal.sym(Word(8n), Sm.Sem.byte_get(Sm.Sem.byte_set(xs, 0n, b), 0n), b, Sim.sem_byte_get_set_zero(xs, b)))
    case 1n+(+p) WCon{False{}, +t}:
      +j = Word.to_nat(p, Sd.Word.low(p, k, t))
      +lo = Sim.mem_trie(p, Sim.trim(Sim.evens(xs)))
      +hi = Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(1n+p, xs), Sim.node_norm(lo, hi), Sim.mem_trie_succ(p, xs)) :
        {Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{False{}, t}, _, b)) ==
          Sim.mem_trie(1n+p, Sm.Sem.byte_set(xs, Nat.double(j), b)) : Mm.Wasm.Bytes}
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(1n+p, Sm.Sem.byte_set(xs, Nat.double(j), b)),
        Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, Nat.double(j), b)))),
          Sim.mem_trie(p, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, Nat.double(j), b))))),
        Sim.mem_trie_succ(p, Sm.Sem.byte_set(xs, Nat.double(j), b))) :
        {Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{False{}, t}, Sim.node_norm(lo, hi), b)) == _ : Mm.Wasm.Bytes}
      +e1 = Sim.bytes_canon_set_node_norm_lo(p, k, t, b, lo, hi,
        Sim.mem_trie_canon(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie_canon(p, Sim.trim(Sim.odds(xs))))
      +elo = Equal.trans(Mm.Wasm.Bytes,
        Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, lo, b)),
        Sim.mem_trie(p, Sm.Sem.byte_set(Sim.trim(Sim.evens(xs)), j, b)),
        Sim.mem_trie(p, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, Nat.double(j), b)))),
        Sim.bytes_set_mem_trie(p, k, t, Sim.trim(Sim.evens(xs)), b),
        Equal.trans(Mm.Wasm.Bytes,
          Sim.mem_trie(p, Sm.Sem.byte_set(Sim.trim(Sim.evens(xs)), j, b)),
          Sim.mem_trie(p, Sim.trim(Sm.Sem.byte_set(Sim.trim(Sim.evens(xs)), j, b))),
          Sim.mem_trie(p, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, Nat.double(j), b)))),
          Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(p, Sim.trim(Sm.Sem.byte_set(Sim.trim(Sim.evens(xs)), j, b))),
            Sim.mem_trie(p, Sm.Sem.byte_set(Sim.trim(Sim.evens(xs)), j, b)),
            Sim.mem_trie_trim(p, Sm.Sem.byte_set(Sim.trim(Sim.evens(xs)), j, b))),
          Equal.cong(List<&2, Word(8n)>, Mm.Wasm.Bytes, z => Sim.mem_trie(p, z),
            Sim.trim(Sm.Sem.byte_set(Sim.trim(Sim.evens(xs)), j, b)),
            Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, Nat.double(j), b))),
            Equal.trans(List<&2, Word(8n)>,
              Sim.trim(Sm.Sem.byte_set(Sim.trim(Sim.evens(xs)), j, b)),
              Sim.trim(Sm.Sem.byte_set(Sim.evens(xs), j, b)),
              Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, Nat.double(j), b))),
              Sim.trim_byte_set_trim(Sim.evens(xs), j, b),
              Equal.sym(List<&2, Word(8n)>, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, Nat.double(j), b))),
                Sim.trim(Sm.Sem.byte_set(Sim.evens(xs), j, b)), Sim.trim_evens_set_even(xs, j, b))))))
      +ehi = Equal.cong(List<&2, Word(8n)>, Mm.Wasm.Bytes, z => Sim.mem_trie(p, z),
        Sim.trim(Sim.odds(xs)), Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, Nat.double(j), b))),
        Equal.sym(List<&2, Word(8n)>, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, Nat.double(j), b))),
          Sim.trim(Sim.odds(xs)), Sim.trim_odds_set_even(xs, j, b)))
      Equal.trans(Mm.Wasm.Bytes,
        Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{False{}, t}, Sim.node_norm(lo, hi), b)),
        Sim.node_norm(Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, lo, b)), hi),
        Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, Nat.double(j), b)))),
          Sim.mem_trie(p, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, Nat.double(j), b))))),
        e1,
        (%Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, lo, b)),
          Sim.mem_trie(p, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, Nat.double(j), b)))), elo) :
          {Sim.node_norm(_, hi) == Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, Nat.double(j), b)))),
            Sim.mem_trie(p, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, Nat.double(j), b))))) : Mm.Wasm.Bytes};
         Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, z => Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, Nat.double(j), b)))), z),
           hi, Sim.mem_trie(p, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, Nat.double(j), b)))), ehi)))
    case 1n+(+p) WCon{True{}, +t}:
      +j = Word.to_nat(p, Sd.Word.low(p, k, t))
      +lo = Sim.mem_trie(p, Sim.trim(Sim.evens(xs)))
      +hi = Sim.mem_trie(p, Sim.trim(Sim.odds(xs)))
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(1n+p, xs), Sim.node_norm(lo, hi), Sim.mem_trie_succ(p, xs)) :
        {Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{True{}, t}, _, b)) ==
          Sim.mem_trie(1n+p, Sm.Sem.byte_set(xs, 1n+Nat.double(j), b)) : Mm.Wasm.Bytes}
      %Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(1n+p, Sm.Sem.byte_set(xs, 1n+Nat.double(j), b)),
        Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b)))),
          Sim.mem_trie(p, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))))),
        Sim.mem_trie_succ(p, Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))) :
        {Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{True{}, t}, Sim.node_norm(lo, hi), b)) == _ : Mm.Wasm.Bytes}
      +e1 = Sim.bytes_canon_set_node_norm_hi(p, k, t, b, lo, hi,
        Sim.mem_trie_canon(p, Sim.trim(Sim.evens(xs))), Sim.mem_trie_canon(p, Sim.trim(Sim.odds(xs))))
      +ehi = Equal.trans(Mm.Wasm.Bytes,
        Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, hi, b)),
        Sim.mem_trie(p, Sm.Sem.byte_set(Sim.trim(Sim.odds(xs)), j, b)),
        Sim.mem_trie(p, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b)))),
        Sim.bytes_set_mem_trie(p, k, t, Sim.trim(Sim.odds(xs)), b),
        Equal.trans(Mm.Wasm.Bytes,
          Sim.mem_trie(p, Sm.Sem.byte_set(Sim.trim(Sim.odds(xs)), j, b)),
          Sim.mem_trie(p, Sim.trim(Sm.Sem.byte_set(Sim.trim(Sim.odds(xs)), j, b))),
          Sim.mem_trie(p, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b)))),
          Equal.sym(Mm.Wasm.Bytes, Sim.mem_trie(p, Sim.trim(Sm.Sem.byte_set(Sim.trim(Sim.odds(xs)), j, b))),
            Sim.mem_trie(p, Sm.Sem.byte_set(Sim.trim(Sim.odds(xs)), j, b)),
            Sim.mem_trie_trim(p, Sm.Sem.byte_set(Sim.trim(Sim.odds(xs)), j, b))),
          Equal.cong(List<&2, Word(8n)>, Mm.Wasm.Bytes, z => Sim.mem_trie(p, z),
            Sim.trim(Sm.Sem.byte_set(Sim.trim(Sim.odds(xs)), j, b)),
            Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))),
            Equal.trans(List<&2, Word(8n)>,
              Sim.trim(Sm.Sem.byte_set(Sim.trim(Sim.odds(xs)), j, b)),
              Sim.trim(Sm.Sem.byte_set(Sim.odds(xs), j, b)),
              Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))),
              Sim.trim_byte_set_trim(Sim.odds(xs), j, b),
              Equal.sym(List<&2, Word(8n)>, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))),
                Sim.trim(Sm.Sem.byte_set(Sim.odds(xs), j, b)), Sim.trim_odds_set_odd(xs, j, b))))))
      +elo = Equal.cong(List<&2, Word(8n)>, Mm.Wasm.Bytes, z => Sim.mem_trie(p, z),
        Sim.trim(Sim.evens(xs)), Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))),
        Equal.sym(List<&2, Word(8n)>, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))),
          Sim.trim(Sim.evens(xs)), Sim.trim_evens_set_odd(xs, j, b)))
      Equal.trans(Mm.Wasm.Bytes,
        Sim.bytes_canon(1n+p, Mm.Wasm.Bytes.set.go(1n+p, k, WCon{True{}, t}, Sim.node_norm(lo, hi), b)),
        Sim.node_norm(lo, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, hi, b))),
        Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b)))),
          Sim.mem_trie(p, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))))),
        e1,
        (%Equal.sym(Mm.Wasm.Bytes, Sim.bytes_canon(p, Mm.Wasm.Bytes.set.go(p, k, t, hi, b)),
          Sim.mem_trie(p, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b)))), ehi) :
          {Sim.node_norm(lo, _) == Sim.node_norm(Sim.mem_trie(p, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b)))),
            Sim.mem_trie(p, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))))) : Mm.Wasm.Bytes};
         Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, z => Sim.node_norm(z, Sim.mem_trie(p, Sim.trim(Sim.odds(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b))))),
           lo, Sim.mem_trie(p, Sim.trim(Sim.evens(Sm.Sem.byte_set(xs, 1n+Nat.double(j), b)))), elo)))

def Sim.bytes_set_agree(
  +mem: List<&2, Word(8n)>, +bytes: Mm.Wasm.Bytes, +ea: Word(64n), +b: Word(8n),
  hagree: Sim.MemAgree(mem, bytes)
) -> Sim.MemAgree(Sm.Sem.byte_set(mem, Word.to_nat(32n, Sd.Word.low(32n, 32n, ea)), b), Mm.Wasm.Bytes.set(False{}, ea, bytes, b)):
  Equal.trans(Mm.Wasm.Bytes,
    Sim.bytes_canon(32n, Mm.Wasm.Bytes.set.go(32n, 32n, ea, bytes, b)),
    Sim.bytes_canon(32n, Mm.Wasm.Bytes.set.go(32n, 32n, ea, Sim.bytes_canon(32n, bytes), b)),
    Sim.mem_trie(32n, Sm.Sem.byte_set(mem, Word.to_nat(32n, Sd.Word.low(32n, 32n, ea)), b)),
    Sim.bytes_canon_set(32n, 32n, ea, bytes, b),
    Equal.trans(Mm.Wasm.Bytes,
      Sim.bytes_canon(32n, Mm.Wasm.Bytes.set.go(32n, 32n, ea, Sim.bytes_canon(32n, bytes), b)),
      Sim.bytes_canon(32n, Mm.Wasm.Bytes.set.go(32n, 32n, ea, Sim.mem_trie(32n, mem), b)),
      Sim.mem_trie(32n, Sm.Sem.byte_set(mem, Word.to_nat(32n, Sd.Word.low(32n, 32n, ea)), b)),
      Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, z => Sim.bytes_canon(32n, Mm.Wasm.Bytes.set.go(32n, 32n, ea, z, b)),
        Sim.bytes_canon(32n, bytes), Sim.mem_trie(32n, mem), hagree),
      Sim.bytes_set_mem_trie(32n, 32n, ea, mem, b)))

# Multi-byte little-endian read & write agreement (k <= 8)
def Sim.bytes_bits_eq(k: Nat) -> {Mm.Wasm.Bytes.bits(k) == Nat.mul(k, 8n) : Nat}:
  match k:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 8n+x, Mm.Wasm.Bytes.bits(p), Nat.mul(p, 8n), Sim.bytes_bits_eq(p))

def Sim.addr33_low32(+w: Word(33n), hw: {w == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, w)) : Word(33n)}) ->
  {Word.to_nat(32n, Sd.Word.low(32n, 32n, Sd.Word.pad(33n, 31n, w))) == Word.to_nat(33n, w) : Nat}:
  +lo = Sd.Word.low(32n, 1n, w)
  %Equal.sym(Word(33n), w, Sd.Word.pad(32n, 1n, lo), hw) :
    {Word.to_nat(32n, Sd.Word.low(32n, 32n, Sd.Word.pad(33n, 31n, _))) == Word.to_nat(33n, _) : Nat}
  %Equal.sym(Word(64n), Sd.Word.pad(33n, 31n, Sd.Word.pad(32n, 1n, lo)), Sd.Word.pad(32n, 32n, lo),
    Sim.word_pad_pad(32n, 1n, 31n, lo)) :
    {Word.to_nat(32n, Sd.Word.low(32n, 32n, _)) == Word.to_nat(33n, Sd.Word.pad(32n, 1n, lo)) : Nat}
  %Equal.sym(Word(32n), Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, lo)), lo, Sim.word_low_pad(32n, 32n, lo)) :
    {Word.to_nat(32n, _) == Word.to_nat(33n, Sd.Word.pad(32n, 1n, lo)) : Nat}
  Equal.sym(Nat, Word.to_nat(33n, Sd.Word.pad(32n, 1n, lo)), Word.to_nat(32n, lo), Sim.word_to_nat_pad(32n, 1n, lo))

def Sim.addr33_inc_64(+w: Word(33n), hw: {w == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, w)) : Word(33n)}) ->
  {Word.inc(64n, Sd.Word.pad(33n, 31n, w)) == Sd.Word.pad(33n, 31n, Word.inc(33n, w)) : Word(64n)}:
  +lo = Sd.Word.low(32n, 1n, w)
  %Equal.sym(Word(33n), w, Sd.Word.pad(32n, 1n, lo), hw) :
    {Word.inc(64n, Sd.Word.pad(33n, 31n, _)) == Sd.Word.pad(33n, 31n, Word.inc(33n, _)) : Word(64n)}
  %Equal.sym(Word(64n), Sd.Word.pad(33n, 31n, Sd.Word.pad(32n, 1n, lo)), Sd.Word.pad(32n, 32n, lo),
    Sim.word_pad_pad(32n, 1n, 31n, lo)) :
    {Word.inc(64n, _) == Sd.Word.pad(33n, 31n, Word.inc(33n, Sd.Word.pad(32n, 1n, lo))) : Word(64n)}
  Sim.word_inc_pad(32n, 31n, lo)

def Sim.addr33_inc_80(+w: Word(33n), hw: {w == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, w)) : Word(33n)}) ->
  {Word.inc(80n, Sd.Word.pad(33n, 47n, w)) == Sd.Word.pad(33n, 47n, Word.inc(33n, w)) : Word(80n)}:
  +lo = Sd.Word.low(32n, 1n, w)
  %Equal.sym(Word(33n), w, Sd.Word.pad(32n, 1n, lo), hw) :
    {Word.inc(80n, Sd.Word.pad(33n, 47n, _)) == Sd.Word.pad(33n, 47n, Word.inc(33n, _)) : Word(80n)}
  %Equal.sym(Word(80n), Sd.Word.pad(33n, 47n, Sd.Word.pad(32n, 1n, lo)), Sd.Word.pad(32n, 48n, lo),
    Sim.word_pad_pad(32n, 1n, 47n, lo)) :
    {Word.inc(80n, _) == Sd.Word.pad(33n, 47n, Word.inc(33n, Sd.Word.pad(32n, 1n, lo))) : Word(80n)}
  Sim.word_inc_pad(32n, 47n, lo)

def Sim.addr33_inc_nat(+w: Word(33n), hw: {w == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, w)) : Word(33n)}) ->
  {Word.to_nat(33n, Word.inc(33n, w)) == 1n+Word.to_nat(33n, w) : Nat}:
  +lo = Sd.Word.low(32n, 1n, w)
  %Equal.sym(Word(33n), w, Sd.Word.pad(32n, 1n, lo), hw) :
    {Word.to_nat(33n, Word.inc(33n, _)) == 1n+Word.to_nat(33n, _) : Nat}
  Equal.trans(Nat, Word.to_nat(33n, Word.inc(33n, Sd.Word.pad(32n, 1n, lo))), 1n+Word.to_nat(32n, lo),
    1n+Word.to_nat(33n, Sd.Word.pad(32n, 1n, lo)),
    Sim.word_inc_to_nat_pad(32n, lo),
    Equal.cong(Nat, Nat, x => 1n+x, Word.to_nat(32n, lo), Word.to_nat(33n, Sd.Word.pad(32n, 1n, lo)),
      Equal.sym(Nat, Word.to_nat(33n, Sd.Word.pad(32n, 1n, lo)), Word.to_nat(32n, lo), Sim.word_to_nat_pad(32n, 1n, lo))))

def Sim.addr33_fit_next(
  +p: Nat, +w: Word(33n),
  +hlep: {Nat.is_le(1n+p, 8n) == True{} : Bool},
  +hw: {w == Sd.Word.pad(32n, 1n, Sd.Word.low(32n, 1n, w)) : Word(33n)},
  +hfit: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, w), Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, 1n+p))), Sim.pow2_32_80())) == True{} : Bool}
) -> {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, w)), Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, p))), Sim.pow2_32_80())) == True{} : Bool}:
  +x80 = Sd.Word.pad(33n, 47n, w)
  +bp = Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, p))
  +b1 = Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, 1n+p))
  +e1 = Equal.trans(Word(80n),
    Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, w)), bp),
    Word.add(80n, Word.inc(80n, x80), bp),
    Word.add(80n, x80, b1),
    Equal.cong(Word(80n), Word(80n), z => Word.add(80n, z, bp),
      Sd.Word.pad(33n, 47n, Word.inc(33n, w)), Word.inc(80n, x80),
      Equal.sym(Word(80n), Word.inc(80n, x80), Sd.Word.pad(33n, 47n, Word.inc(33n, w)), Sim.addr33_inc_80(w, hw))),
    Equal.trans(Word(80n), Word.add(80n, Word.inc(80n, x80), bp), Word.inc(80n, Word.add(80n, x80, bp)), Word.add(80n, x80, b1),
      Sim.word_add_inc_l(80n, x80, bp),
      Equal.trans(Word(80n), Word.inc(80n, Word.add(80n, x80, bp)), Word.add(80n, x80, Word.inc(80n, bp)), Word.add(80n, x80, b1),
        Equal.sym(Word(80n), Word.add(80n, x80, Word.inc(80n, bp)), Word.inc(80n, Word.add(80n, x80, bp)), Sim.word_add_inc_r(80n, x80, bp)),
        Equal.cong(Word(80n), Word(80n), z => Word.add(80n, x80, z), Word.inc(80n, bp), b1,
          Equal.sym(Word(80n), b1, Word.inc(80n, bp), Sim.wide_inc_le7(p, hlep))))))
  Equal.trans(Bool,
    Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, w)), bp), Sim.pow2_32_80())),
    Cmp.is_le(Word.cmp(80n, Word.add(80n, x80, b1), Sim.pow2_32_80())), True{},
    Equal.cong(Word(80n), Bool, z => Cmp.is_le(Word.cmp(80n, z, Sim.pow2_32_80())),
      Word.add(80n, Sd.Word.pad(33n, 47n, Word.inc(33n, w)), bp), Word.add(80n, x80, b1), e1), hfit)

def Sim.bytes_read_step.cast.go(+m: Nat, +n: Nat, e: {m == n : Nat}, +b: Word(8n)) ->
  @v1:Word(n) ->
    {Sd.Word.cat(8n, m, b, (%Equal.sym(Nat, m, n, e) : Word(_); v1)) ==
      (%Equal.sym(Nat, 8n+m, 8n+n, Equal.cong(Nat, Nat, x => 8n+x, m, n, e)) : Word(_); Sd.Word.cat(8n, n, b, v1)) : Word(8n+m)}:
  %q@e : @v1:Word(_) ->
    {Sd.Word.cat(8n, m, b, (%Equal.sym(Nat, m, _, q) : Word(_); v1)) ==
      (%Equal.sym(Nat, 8n+m, 8n+_, Equal.cong(Nat, Nat, x => 8n+x, m, _, q)) : Word(_); Sd.Word.cat(8n, _, b, v1)) : Word(8n+m)}
  v0 => {==}

def Sim.bytes_read_step.cast(+m: Nat, +n: Nat, e: {m == n : Nat}, +b: Word(8n), +v: Word(n)) ->
  {Sd.Word.cat(8n, m, b, (%Equal.sym(Nat, m, n, e) : Word(_); v)) ==
    (%Equal.sym(Nat, 8n+m, 8n+n, Equal.cong(Nat, Nat, x => 8n+x, m, n, e)) : Word(_); Sd.Word.cat(8n, n, b, v)) : Word(8n+m)}:
  Sim.bytes_read_step.cast.go(m, n, e, b, v)

def Sim.bytes_read_step(
  +p: Nat, +mem: List<&2, Word(8n)>, +bytes: Mm.Wasm.Bytes, +w: Word(33n),
  +hlep: {Nat.is_le(1n+p, 8n) == True{} : Bool},
  +hfit: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, w), Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, 1n+p))), Sim.pow2_32_80())) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes),
  ih: {Mm.Wasm.Bytes.read(p, False{}, bytes, Sd.Word.pad(33n, 31n, Word.inc(33n, w))) ==
    (%Equal.sym(Nat, Mm.Wasm.Bytes.bits(p), Nat.mul(p, 8n), Sim.bytes_bits_eq(p)) : Word(_);
     Sm.Sem.load_le(p, mem, Word.to_nat(33n, Word.inc(33n, w)))) : Word(Mm.Wasm.Bytes.bits(p))}
) -> {Mm.Wasm.Bytes.read(1n+p, False{}, bytes, Sd.Word.pad(33n, 31n, w)) ==
      (%Equal.sym(Nat, Mm.Wasm.Bytes.bits(1n+p), Nat.mul(1n+p, 8n), Sim.bytes_bits_eq(1n+p)) : Word(_);
       Sm.Sem.load_le(1n+p, mem, Word.to_nat(33n, w))) : Word(Mm.Wasm.Bytes.bits(1n+p))}:
  +hw = Sim.addr33_step_w32(p, w, hlep, hfit)
  +ea = Sd.Word.pad(33n, 31n, w)
  +eb = Equal.trans(Word(8n),
    Mm.Wasm.Bytes.get(False{}, ea, bytes),
    Sm.Sem.byte_get(mem, Word.to_nat(32n, Sd.Word.low(32n, 32n, ea))),
    Sm.Sem.byte_get(mem, Word.to_nat(33n, w)),
    Sim.bytes_get_agree(mem, bytes, ea, hagree),
    Equal.cong(Nat, Word(8n), z => Sm.Sem.byte_get(mem, z),
      Word.to_nat(32n, Sd.Word.low(32n, 32n, ea)), Word.to_nat(33n, w), Sim.addr33_low32(w, hw)))
  +einc = Sim.addr33_inc_64(w, hw)
  +enat = Sim.addr33_inc_nat(w, hw)
  %Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, ea, bytes), Sm.Sem.byte_get(mem, Word.to_nat(33n, w)), eb) :
    {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), _, Mm.Wasm.Bytes.read(p, False{}, bytes, Word.inc(64n, ea))) ==
      (%Equal.sym(Nat, Mm.Wasm.Bytes.bits(1n+p), Nat.mul(1n+p, 8n), Sim.bytes_bits_eq(1n+p)) : Word(_);
       Sm.Sem.load_le(1n+p, mem, Word.to_nat(33n, w))) : Word(8n+Mm.Wasm.Bytes.bits(p))}
  %Equal.sym(Word(64n), Word.inc(64n, ea), Sd.Word.pad(33n, 31n, Word.inc(33n, w)), einc) :
    {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sm.Sem.byte_get(mem, Word.to_nat(33n, w)), Mm.Wasm.Bytes.read(p, False{}, bytes, _)) ==
      (%Equal.sym(Nat, Mm.Wasm.Bytes.bits(1n+p), Nat.mul(1n+p, 8n), Sim.bytes_bits_eq(1n+p)) : Word(_);
       Sm.Sem.load_le(1n+p, mem, Word.to_nat(33n, w))) : Word(8n+Mm.Wasm.Bytes.bits(p))}
  %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)),
    Mm.Wasm.Bytes.read(p, False{}, bytes, Sd.Word.pad(33n, 31n, Word.inc(33n, w))),
    (%Equal.sym(Nat, Mm.Wasm.Bytes.bits(p), Nat.mul(p, 8n), Sim.bytes_bits_eq(p)) : Word(_);
     Sm.Sem.load_le(p, mem, Word.to_nat(33n, Word.inc(33n, w)))), ih) :
    {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sm.Sem.byte_get(mem, Word.to_nat(33n, w)), _) ==
      (%Equal.sym(Nat, Mm.Wasm.Bytes.bits(1n+p), Nat.mul(1n+p, 8n), Sim.bytes_bits_eq(1n+p)) : Word(_);
       Sm.Sem.load_le(1n+p, mem, Word.to_nat(33n, w))) : Word(8n+Mm.Wasm.Bytes.bits(p))}
  %Equal.sym(Nat, Word.to_nat(33n, Word.inc(33n, w)), 1n+Word.to_nat(33n, w), enat) :
    {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Sm.Sem.byte_get(mem, Word.to_nat(33n, w)),
      (%Equal.sym(Nat, Mm.Wasm.Bytes.bits(p), Nat.mul(p, 8n), Sim.bytes_bits_eq(p)) : Word(_); Sm.Sem.load_le(p, mem, _))) ==
      (%Equal.sym(Nat, Mm.Wasm.Bytes.bits(1n+p), Nat.mul(1n+p, 8n), Sim.bytes_bits_eq(1n+p)) : Word(_);
       Sm.Sem.load_le(1n+p, mem, Word.to_nat(33n, w))) : Word(8n+Mm.Wasm.Bytes.bits(p))}
  Sim.bytes_read_step.cast(Mm.Wasm.Bytes.bits(p), Nat.mul(p, 8n), Sim.bytes_bits_eq(p),
    Sm.Sem.byte_get(mem, Word.to_nat(33n, w)), Sm.Sem.load_le(p, mem, 1n+Word.to_nat(33n, w)))

def Sim.bytes_read_eq(
  k: Nat, +mem: List<&2, Word(8n)>, +bytes: Mm.Wasm.Bytes, +w: Word(33n),
  +hlek: {Nat.is_le(k, 8n) == True{} : Bool},
  +hfit: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, w), Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, k))), Sim.pow2_32_80())) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes)
) -> {Mm.Wasm.Bytes.read(k, False{}, bytes, Sd.Word.pad(33n, 31n, w)) ==
      (%Equal.sym(Nat, Mm.Wasm.Bytes.bits(k), Nat.mul(k, 8n), Sim.bytes_bits_eq(k)) : Word(_);
       Sm.Sem.load_le(k, mem, Word.to_nat(33n, w))) : Word(Mm.Wasm.Bytes.bits(k))}:
  match k:
    case 0n: {==}
    case 1n+(+p):
      +hw = Sim.addr33_step_w32(p, w, hlek, hfit)
      Sim.bytes_read_step(p, mem, bytes, w, hlek, hfit, hagree,
        Sim.bytes_read_eq(p, mem, bytes, Word.inc(33n, w), Sim.nat_le_pred(p, 8n, hlek),
          Sim.addr33_fit_next(p, w, hlek, hw, hfit), hagree))

# Shared helper: convert `a32 + off` fit into 33-bit word fit <= 2^32.
def Sim.addr32_fit_pow2(
  +k: Nat, +a32: Word(32n), +ow: Word(32n), +pages: Word(64n),
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool},
  +hf: {Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, ow))), Sd.Word.from_nat(64n, k)) == True{} : Bool}
) -> {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, Word.add(33n, Sd.Word.pad(32n, 1n, a32), Sd.Word.pad(32n, 1n, ow))), Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, k))), Sim.pow2_32_80())) == True{} : Bool}:
  +s33 = Word.add(33n, Sd.Word.pad(32n, 1n, a32), Sd.Word.pad(32n, 1n, ow))
  +e80 = Equal.trans(Word(80n),
    Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, ow))),
    Word.add(80n, Sd.Word.pad(32n, 48n, a32), Sd.Word.pad(32n, 48n, ow)),
    Sd.Word.pad(33n, 47n, s33),
    Equal.trans(Word(80n),
      Word.add(80n, Sd.Word.pad(64n, 16n, Sd.Word.pad(32n, 32n, a32)), Sd.Word.pad(64n, 16n, Sd.Word.pad(32n, 32n, ow))),
      Word.add(80n, Sd.Word.pad(32n, 48n, a32), Sd.Word.pad(64n, 16n, Sd.Word.pad(32n, 32n, ow))),
      Word.add(80n, Sd.Word.pad(32n, 48n, a32), Sd.Word.pad(32n, 48n, ow)),
      Equal.cong(Word(80n), Word(80n), z => Word.add(80n, z, Sd.Word.pad(64n, 16n, Sd.Word.pad(32n, 32n, ow))),
        Sd.Word.pad(64n, 16n, Sd.Word.pad(32n, 32n, a32)), Sd.Word.pad(32n, 48n, a32), Sim.word_pad_pad(32n, 32n, 16n, a32)),
      Equal.cong(Word(80n), Word(80n), z => Word.add(80n, Sd.Word.pad(32n, 48n, a32), z),
        Sd.Word.pad(64n, 16n, Sd.Word.pad(32n, 32n, ow)), Sd.Word.pad(32n, 48n, ow), Sim.word_pad_pad(32n, 32n, 16n, ow))),
    Sim.word_adc_pad(32n, 47n, a32, ow, False{}))
  Sim.word_cmp_le_trans(80n,
    Word.add(80n, Sd.Word.pad(33n, 47n, s33), Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, k))),
    Mm.Wasm.Mem.size_bytes(pages), Sim.pow2_32_80(),
    Equal.trans(Bool,
      Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, s33), Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, k))), Mm.Wasm.Mem.size_bytes(pages))),
      Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, ow))), Sd.Word.from_nat(64n, k)),
      True{},
      Equal.cong(Word(80n), Bool, z => Mm.Wasm.Mem.fits(pages, z, Sd.Word.from_nat(64n, k)),
        Sd.Word.pad(33n, 47n, s33),
        Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, ow))),
        Equal.sym(Word(80n), Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, ow))),
          Sd.Word.pad(33n, 47n, s33), e80)), hf),
    Sim.size_bytes_le_pow2_32(pages, hp))

def Sim.bytes_read8_eq(
  +mem: List<&2, Word(8n)>, +bytes: Mm.Wasm.Bytes, +a32: Word(32n), +off: U32, +pages: Word(64n),
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool},
  +hf: {Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 8n)) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes)
) -> {Mm.Wasm.Bytes.read(8n, False{}, bytes, Word.add(64n, Sd.Word.pad(32n, 32n, a32), Em.Emit.u32_to_w64(off))) ==
      Sm.Sem.load64(mem, Nat.add(Word.to_nat(32n, a32), U32.to_nat(off))) : Word(64n)}:
  match off:
    case U32{+ow}:
      +s33 = Word.add(33n, Sd.Word.pad(32n, 1n, a32), Sd.Word.pad(32n, 1n, ow))
      %Equal.sym(Word(64n), Word.add(64n, Sd.Word.pad(32n, 32n, a32), Sd.Word.pad(32n, 32n, ow)), Sd.Word.pad(33n, 31n, s33),
        Sim.word_adc_pad(32n, 31n, a32, ow, False{})) :
        {Mm.Wasm.Bytes.read(8n, False{}, bytes, _) == Sm.Sem.load_le(8n, mem, Nat.add(Word.to_nat(32n, a32), Word.to_nat(32n, ow))) : Word(64n)}
      %Sim.word_add_pad_to_nat(32n, a32, ow) :
        {Mm.Wasm.Bytes.read(8n, False{}, bytes, Sd.Word.pad(33n, 31n, s33)) == Sm.Sem.load_le(8n, mem, _) : Word(64n)}
      Sim.bytes_read_eq(8n, mem, bytes, s33, {==}, Sim.addr32_fit_pow2(8n, a32, ow, pages, hp, hf), hagree)

def Sim.bytes_read4_eq(
  +mem: List<&2, Word(8n)>, +bytes: Mm.Wasm.Bytes, +a32: Word(32n), +off: U32, +pages: Word(64n),
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool},
  +hf: {Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 4n)) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes)
) -> {Mm.Wasm.Bytes.read(4n, False{}, bytes, Word.add(64n, Sd.Word.pad(32n, 32n, a32), Em.Emit.u32_to_w64(off))) ==
      Sm.Sem.load_le(4n, mem, Nat.add(Word.to_nat(32n, a32), U32.to_nat(off))) : Word(32n)}:
  match off:
    case U32{+ow}:
      +s33 = Word.add(33n, Sd.Word.pad(32n, 1n, a32), Sd.Word.pad(32n, 1n, ow))
      %Equal.sym(Word(64n), Word.add(64n, Sd.Word.pad(32n, 32n, a32), Sd.Word.pad(32n, 32n, ow)), Sd.Word.pad(33n, 31n, s33),
        Sim.word_adc_pad(32n, 31n, a32, ow, False{})) :
        {Mm.Wasm.Bytes.read(4n, False{}, bytes, _) == Sm.Sem.load_le(4n, mem, Nat.add(Word.to_nat(32n, a32), Word.to_nat(32n, ow))) : Word(32n)}
      %Sim.word_add_pad_to_nat(32n, a32, ow) :
        {Mm.Wasm.Bytes.read(4n, False{}, bytes, Sd.Word.pad(33n, 31n, s33)) == Sm.Sem.load_le(4n, mem, _) : Word(32n)}
      Sim.bytes_read_eq(4n, mem, bytes, s33, {==}, Sim.addr32_fit_pow2(4n, a32, ow, pages, hp, hf), hagree)

def Sim.bytes_write_cast(+m: Nat, +n: Nat, e: {m == n : Nat},
  +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +hi: Word(m)
) -> {(%Equal.cong(Nat, Nat, x => 8n+x, m, n, e) : Word(_);
       WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, hi}}}}}}}}) ==
      WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, (%e : Word(_); hi)}}}}}}}} : Word(8n+n)}:
  %q@e :
    {(%Equal.cong(Nat, Nat, x => 8n+x, m, _, q) : Word(_);
      WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, hi}}}}}}}}) ==
     WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, (%q : Word(_); hi)}}}}}}}} : Word(8n+_)}
  {==}

# Multi-byte write preservation (for store64 and store32)
def Sim.bytes_write_agree(
  k: Nat, +mem: List<&2, Word(8n)>, +bytes: Mm.Wasm.Bytes, +w: Word(33n),
  v: Word(Mm.Wasm.Bytes.bits(k)),
  +hlek: {Nat.is_le(k, 8n) == True{} : Bool},
  +hfit: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Sd.Word.pad(33n, 47n, w), Mm.Wasm.Mem.wide(Sd.Word.from_nat(64n, k))), Sim.pow2_32_80())) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes)
) -> Sim.MemAgree(
      Sm.Sem.store_le(k, mem, Word.to_nat(33n, w), (%Sim.bytes_bits_eq(k) : Word(_); v)),
      Mm.Wasm.Bytes.write(k, False{}, Sd.Word.pad(33n, 31n, w), bytes, v)):
  match k v:
    case 0n WNil{}:
      hagree
    case 1n+(+p) WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, +hi}}}}}}}}:
      +b = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      +ea = Sd.Word.pad(33n, 31n, w)
      +hw = Sim.addr33_step_w32(p, w, hlek, hfit)
      +elo = Sim.addr33_low32(w, hw)
      +einc = Sim.addr33_inc_64(w, hw)
      +enat = Sim.addr33_inc_nat(w, hw)
      +hagree1 = {(%Sim.addr33_low32(w, hw) : Sim.MemAgree(Sm.Sem.byte_set(mem, _, b), Mm.Wasm.Bytes.set(False{}, ea, bytes, b));
        Sim.bytes_set_agree(mem, bytes, ea, b, hagree)) : Sim.MemAgree(Sm.Sem.byte_set(mem, Word.to_nat(33n, w), b), Mm.Wasm.Bytes.set(False{}, ea, bytes, b))}
      +m1 = Sm.Sem.byte_set(mem, Word.to_nat(33n, w), b)
      +bs1 = Mm.Wasm.Bytes.set(False{}, ea, bytes, b)
      +ih = Sim.bytes_write_agree(p, m1, bs1, Word.inc(33n, w), hi,
        Sim.nat_le_pred(p, 8n, hlek), Sim.addr33_fit_next(p, w, hlek, hw, hfit), hagree1)
      %Equal.sym(Word(64n), Word.inc(64n, ea), Sd.Word.pad(33n, 31n, Word.inc(33n, w)), einc) :
        Sim.MemAgree(
          Sm.Sem.store_le(1n+p, mem, Word.to_nat(33n, w), (%Sim.bytes_bits_eq(1n+p) : Word(_); WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, hi}}}}}}}})),
          Mm.Wasm.Bytes.write(p, False{}, _, bs1, hi))
      %Equal.sym(Word(8n+Nat.mul(p, 8n)),
        (%Equal.cong(Nat, Nat, x => 8n+x, Mm.Wasm.Bytes.bits(p), Nat.mul(p, 8n), Sim.bytes_bits_eq(p)) : Word(_);
         WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, hi}}}}}}}}),
        WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, (%Sim.bytes_bits_eq(p) : Word(_); hi)}}}}}}}},
        Sim.bytes_write_cast(Mm.Wasm.Bytes.bits(p), Nat.mul(p, 8n), Sim.bytes_bits_eq(p), b0, b1, b2, b3, b4, b5, b6, b7, hi)) :
        Sim.MemAgree(Sm.Sem.store_le(1n+p, mem, Word.to_nat(33n, w), _),
          Mm.Wasm.Bytes.write(p, False{}, Sd.Word.pad(33n, 31n, Word.inc(33n, w)), bs1, hi))
      %enat :
        Sim.MemAgree(Sm.Sem.store_le(p, m1, _, (%Sim.bytes_bits_eq(p) : Word(_); hi)),
          Mm.Wasm.Bytes.write(p, False{}, Sd.Word.pad(33n, 31n, Word.inc(33n, w)), bs1, hi))
      ih

def Sim.bytes_write8_agree(
  +mem: List<&2, Word(8n)>, +bytes: Mm.Wasm.Bytes, +a32: Word(32n), +off: U32, +v: Word(64n), +pages: Word(64n),
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool},
  +hf: {Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 8n)) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes)
) -> Sim.MemAgree(
      Sm.Sem.store64(mem, Nat.add(Word.to_nat(32n, a32), U32.to_nat(off)), v),
      Mm.Wasm.Bytes.write(8n, False{}, Word.add(64n, Sd.Word.pad(32n, 32n, a32), Em.Emit.u32_to_w64(off)), bytes, v)):
  match off:
    case U32{+ow}:
      +s33 = Word.add(33n, Sd.Word.pad(32n, 1n, a32), Sd.Word.pad(32n, 1n, ow))
      %Equal.sym(Word(64n), Word.add(64n, Sd.Word.pad(32n, 32n, a32), Sd.Word.pad(32n, 32n, ow)), Sd.Word.pad(33n, 31n, s33),
        Sim.word_adc_pad(32n, 31n, a32, ow, False{})) :
        Sim.MemAgree(Sm.Sem.store_le(8n, mem, Nat.add(Word.to_nat(32n, a32), Word.to_nat(32n, ow)), v),
          Mm.Wasm.Bytes.write(8n, False{}, _, bytes, v))
      %Sim.word_add_pad_to_nat(32n, a32, ow) :
        Sim.MemAgree(Sm.Sem.store_le(8n, mem, _, v), Mm.Wasm.Bytes.write(8n, False{}, Sd.Word.pad(33n, 31n, s33), bytes, v))
      Sim.bytes_write_agree(8n, mem, bytes, s33, v, {==}, Sim.addr32_fit_pow2(8n, a32, ow, pages, hp, hf), hagree)

def Sim.bytes_write4_agree(
  +mem: List<&2, Word(8n)>, +bytes: Mm.Wasm.Bytes, +a32: Word(32n), +off: U32, +v: Word(32n), +pages: Word(64n),
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool},
  +hf: {Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 4n)) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes)
) -> Sim.MemAgree(
      Sm.Sem.store_le(4n, mem, Nat.add(Word.to_nat(32n, a32), U32.to_nat(off)), v),
      Mm.Wasm.Bytes.write(4n, False{}, Word.add(64n, Sd.Word.pad(32n, 32n, a32), Em.Emit.u32_to_w64(off)), bytes, v)):
  match off:
    case U32{+ow}:
      +s33 = Word.add(33n, Sd.Word.pad(32n, 1n, a32), Sd.Word.pad(32n, 1n, ow))
      %Equal.sym(Word(64n), Word.add(64n, Sd.Word.pad(32n, 32n, a32), Sd.Word.pad(32n, 32n, ow)), Sd.Word.pad(33n, 31n, s33),
        Sim.word_adc_pad(32n, 31n, a32, ow, False{})) :
        Sim.MemAgree(Sm.Sem.store_le(4n, mem, Nat.add(Word.to_nat(32n, a32), Word.to_nat(32n, ow)), v),
          Mm.Wasm.Bytes.write(4n, False{}, _, bytes, v))
      %Sim.word_add_pad_to_nat(32n, a32, ow) :
        Sim.MemAgree(Sm.Sem.store_le(4n, mem, _, v), Mm.Wasm.Bytes.write(4n, False{}, Sd.Word.pad(33n, 31n, s33), bytes, v))
      Sim.bytes_write_agree(4n, mem, bytes, s33, v, {==}, Sim.addr32_fit_pow2(4n, a32, ow, pages, hp, hf), hagree)

# 7. Theorem 2: `Sim.expr_sim` (Pure Bir Expressions + In-Bounds Loads)
# ---------------------------------------------------------------------

def Sim.expr_steps(e: Ir.Bir.Expr) -> Nat:
  match e:
    case Ir.Bir.Expr.const64{_}: 1n
    case Ir.Bir.Expr.get{_}: 1n
    case Ir.Bir.Expr.op{op, a, b}: Nat.add(Sim.expr_steps(a), Nat.add(Sim.expr_steps(b), Sim.op_steps(op)))
    case Ir.Bir.Expr.eqz{a}: Nat.add(Sim.expr_steps(a), 2n)
    case Ir.Bir.Expr.load64{addr, _}: Nat.add(Sim.expr_steps(addr), 2n)
    case Ir.Bir.Expr.load32{addr, _}: Nat.add(Sim.expr_steps(addr), 2n)
    case _: 0n

def Sim.expr_ok(e: Ir.Bir.Expr, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +pages: Word(64n)) -> Bool:
  match e:
    case Ir.Bir.Expr.const64{_}:
      True{}
    case Ir.Bir.Expr.get{+r}:
      Nat.is_lt(r, List.length(&2, Word(64n), regs)) && Nat.is_eq(U32.to_nat(U32.from_nat(r)), r)
    case Ir.Bir.Expr.op{_, a, b}:
      Sim.expr_ok(a, regs, mem, pages) && Sim.expr_ok(b, regs, mem, pages)
    case Ir.Bir.Expr.eqz{a}:
      Sim.expr_ok(a, regs, mem, pages)
    case Ir.Bir.Expr.load64{+addr, +off}:
      +va = Sm.Sem.eval_expr(addr, regs, mem)
      +a64 = Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))
      Sim.expr_ok(addr, regs, mem, pages) &&
        Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 8n))
    case Ir.Bir.Expr.load32{+addr, +off}:
      +va = Sm.Sem.eval_expr(addr, regs, mem)
      +a64 = Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))
      Sim.expr_ok(addr, regs, mem, pages) &&
        Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 4n))
    case Ir.Bir.Expr.simd_eq{_, _, _}:
      False{}
    case Ir.Bir.Expr.hash64{_, _}:
      False{}

def Sim.step_eqz_extend(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +v: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store
) -> {Sim.run(2n, fx,
        Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
            Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}, rest}},
          labels, results, Con{Sx.Wasm.Value.i64{v}, stack}, locals}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(Sd.Word.is_zero(64n, v))}, stack}, locals}, s}
      : Ex.Wasm.Step}:
  +c = Sd.Word.is_zero(64n, v)
  %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.extend(False{}, Ex.Wasm.bool(c)), Some{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(c)}},
    Sim.extend_bool(c)) :
    {Sim.run.next(Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.Got{_, Ex.Wasm.Store.bits(s)}, stack, s), rest, labels, results, locals),
      f2 => s2 => Ex.Wasm.Step.next{f2, s2}) ==
      Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(c)}, stack}, locals}, s} : Ex.Wasm.Step}
  %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
    {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(c)}, stack}, locals}, _} ==
      Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(c)}, stack}, locals}, s} : Ex.Wasm.Step}
  {==}

def Sim.step_wrap_load64(
  +fx: Ex.Wasm.Fixed, +off: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +va: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +mem: List<&2, Word(8n)>, +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(s, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool},
  +hf: {Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 8n)) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes)
) -> {Sim.run(2n, fx,
        Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
            Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}, rest}},
          labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, locals}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load64(mem, Sm.Sem.addr32(va, off))}, stack}, locals}, s}
      : Ex.Wasm.Step}:
  +a32 = Sd.Word.low(32n, 32n, va)
  +a64 = Sd.Word.pad(32n, 32n, a32)
  +o64 = Em.Emit.u32_to_w64(off)
  +f1 = {Ex.Wasm.Frame{
    Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}, rest},
    labels, results, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, locals} : Ex.Wasm.Frame}
  +s1 = {(%Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
    {Ex.Wasm.Step.next{f1, _} == Ex.Wasm.Step.next{f1, s} : Ex.Wasm.Step}; {==}) :
    {Ex.Wasm.step(fx, Ex.Wasm.Frame{
      Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
        Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}, rest}},
      labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, locals}, s) == Ex.Wasm.Step.next{f1, s} : Ex.Wasm.Step}}
  Sim.run_step(1n, fx,
    Ex.Wasm.Frame{
      Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
        Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}, rest}},
      labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, locals}, s, f1, s,
    Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load64(mem, Sm.Sem.addr32(va, off))}, stack}, locals}, s},
    s1,
    (%Equal.sym(Maybe<&2, Mm.Wasm.Mem>, Ex.Wasm.Store.mem(s, 0), Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, hmem0) :
      {Sim.run.next(Ex.Wasm.step.plain(
        Ex.Wasm.load.mem(_, 0, Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Value.i32{U32{a32}}, o64, stack, s),
        rest, labels, results, locals), fa => sa => Ex.Wasm.Step.next{fa, sa}) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load64(mem, Sm.Sem.addr32(va, off))}, stack}, locals}, s} : Ex.Wasm.Step};
     %Equal.sym(Bool, Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 8n)), True{}, hf) :
      {Sim.run.next(Ex.Wasm.step.plain(
        Ex.Wasm.loaded(64n, Mm.Wasm.Mem.load.if(_, 8n, False{}, bytes, Word.add(64n, a64, o64)), w => Sx.Wasm.Value.i64{w}, stack, s),
        rest, labels, results, locals), fa => sa => Ex.Wasm.Step.next{fa, sa}) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load64(mem, Sm.Sem.addr32(va, off))}, stack}, locals}, s} : Ex.Wasm.Step};
     %Equal.sym(Word(64n), Mm.Wasm.Bytes.read(8n, False{}, bytes, Word.add(64n, a64, o64)), Sm.Sem.load64(mem, Sm.Sem.addr32(va, off)),
       Sim.bytes_read8_eq(mem, bytes, a32, off, pages, hp, hf, hagree)) :
      {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{_}, stack}, locals}, s} ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load64(mem, Sm.Sem.addr32(va, off))}, stack}, locals}, s} : Ex.Wasm.Step};
     {==}))

def Sim.step_wrap_load32(
  +fx: Ex.Wasm.Fixed, +off: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +va: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +mem: List<&2, Word(8n)>, +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(s, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool},
  +hf: {Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 4n)) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes)
) -> {Sim.run(2n, fx,
        Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
            Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}, rest}},
          labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, locals}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load32(mem, Sm.Sem.addr32(va, off))}, stack}, locals}, s}
      : Ex.Wasm.Step}:
  +a32 = Sd.Word.low(32n, 32n, va)
  +a64 = Sd.Word.pad(32n, 32n, a32)
  +o64 = Em.Emit.u32_to_w64(off)
  +f1 = {Ex.Wasm.Frame{
    Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, o64}}, rest},
    labels, results, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, locals} : Ex.Wasm.Frame}
  +s1 = {(%Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
    {Ex.Wasm.Step.next{f1, _} == Ex.Wasm.Step.next{f1, s} : Ex.Wasm.Step}; {==}) :
    {Ex.Wasm.step(fx, Ex.Wasm.Frame{
      Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
        Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, o64}}, rest}},
      labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, locals}, s) == Ex.Wasm.Step.next{f1, s} : Ex.Wasm.Step}}
  Sim.run_step(1n, fx,
    Ex.Wasm.Frame{
      Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
        Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, o64}}, rest}},
      labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, locals}, s, f1, s,
    Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load32(mem, Sm.Sem.addr32(va, off))}, stack}, locals}, s},
    s1,
    (%Equal.sym(Maybe<&2, Mm.Wasm.Mem>, Ex.Wasm.Store.mem(s, 0), Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, hmem0) :
      {Sim.run.next(Ex.Wasm.step.plain(
        Ex.Wasm.load.mem(_, 0, Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Value.i32{U32{a32}}, o64, stack, s),
        rest, labels, results, locals), fa => sa => Ex.Wasm.Step.next{fa, sa}) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load32(mem, Sm.Sem.addr32(va, off))}, stack}, locals}, s} : Ex.Wasm.Step};
     %Equal.sym(Bool, Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 4n)), True{}, hf) :
      {Sim.run.next(Ex.Wasm.step.plain(
        Ex.Wasm.loaded(32n, Mm.Wasm.Mem.load.if(_, 4n, False{}, bytes, Word.add(64n, a64, o64)), w => Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, w)}, stack, s),
        rest, labels, results, locals), fa => sa => Ex.Wasm.Step.next{fa, sa}) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load32(mem, Sm.Sem.addr32(va, off))}, stack}, locals}, s} : Ex.Wasm.Step};
     %Equal.sym(Word(32n), Mm.Wasm.Bytes.read(4n, False{}, bytes, Word.add(64n, a64, o64)), Sm.Sem.load_le(4n, mem, Sm.Sem.addr32(va, off)),
       Sim.bytes_read4_eq(mem, bytes, a32, off, pages, hp, hf, hagree)) :
      {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, _)}, stack}, locals}, s} ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load32(mem, Sm.Sem.addr32(va, off))}, stack}, locals}, s} : Ex.Wasm.Step};
     {==}))

# Theorem 2: Exact multi-step simulation for pure Bir expressions
# (`const64`, `get`, `op`, `eqz`, plus in-bounds `load64`/`load32`).
def Sim.expr_sim(
  e: Ir.Bir.Expr, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +stack: List<&2, Sx.Wasm.Value>, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +s: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(s, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes),
  +hok: {Sim.expr_ok(e, regs, mem, pages) == True{} : Bool}
) -> {Sim.run(Sim.expr_steps(e), fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(e), rest), labels, results, stack, Sim.locals_of(regs)}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.eval_expr(e, regs, mem)}, stack}, Sim.locals_of(regs)}, s}
      : Ex.Wasm.Step}:
  match e:
    case Ir.Bir.Expr.const64{_}:
      {==}
    case Ir.Bir.Expr.get{+r}:
      +hlt = Sim.and_l(Nat.is_lt(r, List.length(&2, Word(64n), regs)), Nat.is_eq(U32.to_nat(U32.from_nat(r)), r), hok)
      +heq = Sim.and_r(Nat.is_lt(r, List.length(&2, Word(64n), regs)), Nat.is_eq(U32.to_nat(U32.from_nat(r)), r), hok)
      %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, Sim.locals_of(regs), U32.from_nat(r)),
        Some{Sx.Wasm.Value.i64{Sm.Sem.reg_get(regs, r)}}, Sim.reg_get_ok(regs, r, hlt, heq)) :
        {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results,
          Con{Maybe.default(&2, Sx.Wasm.Value, _, Sx.Wasm.Value.i32{0}), stack}, Sim.locals_of(regs)}, s} ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.reg_get(regs, r)}, stack}, Sim.locals_of(regs)}, s} : Ex.Wasm.Step}
      {==}
    case Ir.Bir.Expr.op{+op, +a, +b}:
      +hoka = Sim.and_l(Sim.expr_ok(a, regs, mem, pages), Sim.expr_ok(b, regs, mem, pages), hok)
      +hokb = Sim.and_r(Sim.expr_ok(a, regs, mem, pages), Sim.expr_ok(b, regs, mem, pages), hok)
      +va = Sm.Sem.eval_expr(a, regs, mem)
      +vb = Sm.Sem.eval_expr(b, regs, mem)
      +rest_b = Sim.cat(Sx.Wasm.Instr, Sim.ast_op(op), rest)
      +rest_a = Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(b), rest_b)
      +eassoc = Equal.trans(List<&2, Sx.Wasm.Instr>,
        Sim.cat(Sx.Wasm.Instr, Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(a), Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(b), Sim.ast_op(op))), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(a), Sim.cat(Sx.Wasm.Instr, Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(b), Sim.ast_op(op)), rest)),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(a), rest_a),
        Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(a), Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(b), Sim.ast_op(op)), rest),
        Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>, z => Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(a), z),
          Sim.cat(Sx.Wasm.Instr, Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(b), Sim.ast_op(op)), rest), rest_a,
          Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(b), Sim.ast_op(op), rest)))
      %Equal.sym(List<&2, Sx.Wasm.Instr>,
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(Ir.Bir.Expr.op{op, a, b}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(a), rest_a), eassoc) :
        {Sim.run(Nat.add(Sim.expr_steps(a), Nat.add(Sim.expr_steps(b), Sim.op_steps(op))), fx,
          Ex.Wasm.Frame{_, labels, results, stack, Sim.locals_of(regs)}, s) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.eval_op(op, va, vb)}, stack}, Sim.locals_of(regs)}, s} : Ex.Wasm.Step}
      Sim.run_compose_next(Sim.expr_steps(a), Nat.add(Sim.expr_steps(b), Sim.op_steps(op)), fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(a), rest_a), labels, results, stack, Sim.locals_of(regs)}, s,
        Ex.Wasm.Frame{rest_a, labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.locals_of(regs)}, s,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.eval_op(op, va, vb)}, stack}, Sim.locals_of(regs)}, s},
        Sim.expr_sim(a, fx, rest_a, labels, results, stack, regs, mem, s, pages, max, bytes, hmem0, hp, hagree, hoka),
        Sim.run_compose_next(Sim.expr_steps(b), Sim.op_steps(op), fx,
          Ex.Wasm.Frame{rest_a, labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.locals_of(regs)}, s,
          Ex.Wasm.Frame{rest_b, labels, results, Con{Sx.Wasm.Value.i64{vb}, Con{Sx.Wasm.Value.i64{va}, stack}}, Sim.locals_of(regs)}, s,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.eval_op(op, va, vb)}, stack}, Sim.locals_of(regs)}, s},
          Sim.expr_sim(b, fx, rest_b, labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, regs, mem, s, pages, max, bytes, hmem0, hp, hagree, hokb),
          Sim.op_sim(op, fx, rest, labels, results, va, vb, stack, Sim.locals_of(regs), s)))
    case Ir.Bir.Expr.eqz{+a}:
      +va = Sm.Sem.eval_expr(a, regs, mem)
      +tail = {Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
        Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}, rest}} : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(Ir.Bir.Expr.eqz{a}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(a), tail),
        Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(a),
          [Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}], rest)) :
        {Sim.run(Nat.add(Sim.expr_steps(a), 2n), fx, Ex.Wasm.Frame{_, labels, results, stack, Sim.locals_of(regs)}, s) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(Sd.Word.is_zero(64n, va))}, stack}, Sim.locals_of(regs)}, s} : Ex.Wasm.Step}
      Sim.run_compose_next(Sim.expr_steps(a), 2n, fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(a), tail), labels, results, stack, Sim.locals_of(regs)}, s,
        Ex.Wasm.Frame{tail, labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.locals_of(regs)}, s,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.w64_bool(Sd.Word.is_zero(64n, va))}, stack}, Sim.locals_of(regs)}, s},
        Sim.expr_sim(a, fx, tail, labels, results, stack, regs, mem, s, pages, max, bytes, hmem0, hp, hagree, hok),
        Sim.step_eqz_extend(fx, rest, labels, results, va, stack, Sim.locals_of(regs), s))
    case Ir.Bir.Expr.load64{+addr, +off}:
      +va = Sm.Sem.eval_expr(addr, regs, mem)
      +a64 = Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))
      +hoka = Sim.and_l(Sim.expr_ok(addr, regs, mem, pages),
        Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 8n)), hok)
      +hf = Sim.and_r(Sim.expr_ok(addr, regs, mem, pages),
        Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 8n)), hok)
      +tail = {Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
        Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}, rest}} : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(Ir.Bir.Expr.load64{addr, off}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr), tail),
        Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(addr),
          [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}], rest)) :
        {Sim.run(Nat.add(Sim.expr_steps(addr), 2n), fx, Ex.Wasm.Frame{_, labels, results, stack, Sim.locals_of(regs)}, s) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load64(mem, Sm.Sem.addr32(va, off))}, stack}, Sim.locals_of(regs)}, s} : Ex.Wasm.Step}
      Sim.run_compose_next(Sim.expr_steps(addr), 2n, fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr), tail), labels, results, stack, Sim.locals_of(regs)}, s,
        Ex.Wasm.Frame{tail, labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.locals_of(regs)}, s,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load64(mem, Sm.Sem.addr32(va, off))}, stack}, Sim.locals_of(regs)}, s},
        Sim.expr_sim(addr, fx, tail, labels, results, stack, regs, mem, s, pages, max, bytes, hmem0, hp, hagree, hoka),
        Sim.step_wrap_load64(fx, off, rest, labels, results, va, stack, Sim.locals_of(regs), s, mem, pages, max, bytes, hmem0, hp, hf, hagree))
    case Ir.Bir.Expr.load32{+addr, +off}:
      +va = Sm.Sem.eval_expr(addr, regs, mem)
      +a64 = Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))
      +hoka = Sim.and_l(Sim.expr_ok(addr, regs, mem, pages),
        Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 4n)), hok)
      +hf = Sim.and_r(Sim.expr_ok(addr, regs, mem, pages),
        Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 4n)), hok)
      +tail = {Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
        Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}, rest}} : List<&2, Sx.Wasm.Instr>}
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(Ir.Bir.Expr.load32{addr, off}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr), tail),
        Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(addr),
          [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}], rest)) :
        {Sim.run(Nat.add(Sim.expr_steps(addr), 2n), fx, Ex.Wasm.Frame{_, labels, results, stack, Sim.locals_of(regs)}, s) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load32(mem, Sm.Sem.addr32(va, off))}, stack}, Sim.locals_of(regs)}, s} : Ex.Wasm.Step}
      Sim.run_compose_next(Sim.expr_steps(addr), 2n, fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr), tail), labels, results, stack, Sim.locals_of(regs)}, s,
        Ex.Wasm.Frame{tail, labels, results, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.locals_of(regs)}, s,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.load32(mem, Sm.Sem.addr32(va, off))}, stack}, Sim.locals_of(regs)}, s},
        Sim.expr_sim(addr, fx, tail, labels, results, stack, regs, mem, s, pages, max, bytes, hmem0, hp, hagree, hoka),
        Sim.step_wrap_load32(fx, off, rest, labels, results, va, stack, Sim.locals_of(regs), s, mem, pages, max, bytes, hmem0, hp, hf, hagree))
    case Ir.Bir.Expr.simd_eq{a, b, len}:
      Sim.ft({Sim.run(0n, fx, Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(Ir.Bir.Expr.simd_eq{a, b, len}), rest), labels, results, stack, Sim.locals_of(regs)}, s) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.eval_expr(Ir.Bir.Expr.simd_eq{a, b, len}, regs, mem)}, stack}, Sim.locals_of(regs)}, s} : Ex.Wasm.Step}, hok)
    case Ir.Bir.Expr.hash64{ptr, len}:
      Sim.ft({Sim.run(0n, fx, Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(Ir.Bir.Expr.hash64{ptr, len}), rest), labels, results, stack, Sim.locals_of(regs)}, s) ==
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i64{Sm.Sem.eval_expr(Ir.Bir.Expr.hash64{ptr, len}, regs, mem)}, stack}, Sim.locals_of(regs)}, s} : Ex.Wasm.Step}, hok)


# 8. Theorems 3 & 4: `Sim.stmt_sim` & `Sim.call_sim`
# --------------------------------------------------
# Exact multi-step `Wasm.step` & `Wasm.call.go` simulation for Bir statements
# (`nop`, `seq`, `set`, `store64`, `store32`, `if`, `while`, `ret`, `halt`).

def Sim.bool_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case False{} False{}: True{}
    case True{} True{}: True{}
    case _ _: False{}

def Sim.bool_eq_true(a: Bool, b: Bool, h: {Sim.bool_eq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}: Sim.ft({False{} == True{} : Bool}, h)
    case True{} False{}: Sim.ft({True{} == False{} : Bool}, h)

def Sim.list_take_zero(-A: Data, xs: List<&2, A>) -> {List.take(&2, A, xs, 0n) == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def Sim.list_drop_zero(-A: Data, xs: List<&2, A>) -> {List.drop(&2, A, xs, 0n) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def Sim.maybe_is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

def Sim.store_mem_with_mem0(s: Ex.Wasm.Store, +m0: Mm.Wasm.Mem, +m1: Mm.Wasm.Mem,
  h: {Ex.Wasm.Store.mem(s, 0) == Some{m0} : Maybe<&2, Mm.Wasm.Mem>}
) -> {Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s, 0, m1), 0) == Some{m1} : Maybe<&2, Mm.Wasm.Mem>}:
  match s:
    case Ex.Wasm.Store{_, ms, _, _, _, _, _, _}:
      match ms:
        case Nil{}:
          Sim.ft({None{} == Some{m1} : Maybe<&2, Mm.Wasm.Mem>},
            Equal.cong(Maybe<&2, Mm.Wasm.Mem>, Bool, x => Sim.maybe_is_some(Mm.Wasm.Mem, x), None{}, Some{m0}, h))
        case Con{_, _}:
          {==}

def Sim.store_globals_with_mem(s: Ex.Wasm.Store, x: U32, m: Mm.Wasm.Mem) ->
  {Ex.Wasm.Store.globals(Ex.Wasm.Store.with_mem(s, x, m)) == Ex.Wasm.Store.globals(s) : List<&2, Sx.Wasm.Value>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def Sim.store_mem_with_globals(s: Ex.Wasm.Store, gs: List<&2, Sx.Wasm.Value>, x: U32) ->
  {Ex.Wasm.Store.mem(Ex.Wasm.Store.with_globals(s, gs), x) == Ex.Wasm.Store.mem(s, x) : Maybe<&2, Mm.Wasm.Mem>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def Sim.store_globals_with_globals(s: Ex.Wasm.Store, gs: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.Store.globals(Ex.Wasm.Store.with_globals(s, gs)) == gs : List<&2, Sx.Wasm.Value>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def Sim.u32_is_zero_w(w: Word(32n)) -> {U32.is_zero(U32{w}) == Sd.Word.is_zero(32n, w) : Bool}:
  {==}

def Sim.step_wrap(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +v: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store
) -> {Ex.Wasm.step(fx,
        Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, rest},
          labels, results, Con{Sx.Wasm.Value.i64{v}, stack}, locals}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, v)}}, stack}, locals}, s}
      : Ex.Wasm.Step}:
  %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)), s, Sim.store_with_bits_same(s)) :
    {Ex.Wasm.Step.next{
      Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, v)}}, stack}, locals}, _} ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, v)}}, stack}, locals}, s} : Ex.Wasm.Step}
  {==}

def Sim.step_eqz_raw(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +v: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store
) -> {Ex.Wasm.step(fx,
        Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, rest},
          labels, results, Con{Sx.Wasm.Value.i64{v}, stack}, locals}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results, Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, v)), stack}, locals}, s}
      : Ex.Wasm.Step}:
  {==}

def Sim.step_store64(
  +fx: Ex.Wasm.Fixed, +off: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +a32: Word(32n), +vv: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(s, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hf: {Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 8n)) == True{} : Bool}
) -> {Ex.Wasm.step(fx,
        Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}, rest},
          labels, results, Con{Sx.Wasm.Value.i64{vv}, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}}, locals}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results, stack, locals},
        Ex.Wasm.Store.with_mem(s, 0,
          Mm.Wasm.Mem{False{}, pages, max,
            Mm.Wasm.Bytes.write(8n, False{}, Word.add(64n, Sd.Word.pad(32n, 32n, a32), Em.Emit.u32_to_w64(off)), bytes, vv)})}
      : Ex.Wasm.Step}:
  +a64 = Sd.Word.pad(32n, 32n, a32)
  +o64 = Em.Emit.u32_to_w64(off)
  +bytes2 = Mm.Wasm.Bytes.write(8n, False{}, Word.add(64n, a64, o64), bytes, vv)
  %Equal.sym(Maybe<&2, Mm.Wasm.Mem>, Ex.Wasm.Store.mem(s, 0), Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, hmem0) :
    {Ex.Wasm.step.plain(
      Ex.Wasm.store.mem(_, 0, None{}, Sx.Wasm.Value.i64{vv}, Sx.Wasm.Value.i32{U32{a32}}, o64, stack, s),
      rest, labels, results, locals) ==
      Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals},
        Ex.Wasm.Store.with_mem(s, 0, Mm.Wasm.Mem{False{}, pages, max, bytes2})} : Ex.Wasm.Step}
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 8n)), True{}, hf) :
    {Ex.Wasm.step.plain(
      Ex.Wasm.stored(Mm.Wasm.Mem.store.if(_, 8n, False{}, pages, max, bytes, Word.add(64n, a64, o64), vv), 0, stack, s),
      rest, labels, results, locals) ==
      Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals},
        Ex.Wasm.Store.with_mem(s, 0, Mm.Wasm.Mem{False{}, pages, max, bytes2})} : Ex.Wasm.Step}
  {==}

def Sim.step_store32(
  +fx: Ex.Wasm.Fixed, +off: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat,
  +a32: Word(32n), +vv: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(s, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hf: {Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a32)), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 4n)) == True{} : Bool}
) -> {Ex.Wasm.step(fx,
        Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}, rest},
          labels, results, Con{Sx.Wasm.Value.i64{vv}, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}}, locals}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{rest, labels, results, stack, locals},
        Ex.Wasm.Store.with_mem(s, 0,
          Mm.Wasm.Mem{False{}, pages, max,
            Mm.Wasm.Bytes.write(4n, False{}, Word.add(64n, Sd.Word.pad(32n, 32n, a32), Em.Emit.u32_to_w64(off)), bytes, Sd.Word.low(32n, 32n, vv))})}
      : Ex.Wasm.Step}:
  +a64 = Sd.Word.pad(32n, 32n, a32)
  +o64 = Em.Emit.u32_to_w64(off)
  +bytes2 = Mm.Wasm.Bytes.write(4n, False{}, Word.add(64n, a64, o64), bytes, Sd.Word.low(32n, 32n, vv))
  %Equal.sym(Maybe<&2, Mm.Wasm.Mem>, Ex.Wasm.Store.mem(s, 0), Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, hmem0) :
    {Ex.Wasm.step.plain(
      Ex.Wasm.store.mem(_, 0, Some{32n}, Sx.Wasm.Value.i64{vv}, Sx.Wasm.Value.i32{U32{a32}}, o64, stack, s),
      rest, labels, results, locals) ==
      Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals},
        Ex.Wasm.Store.with_mem(s, 0, Mm.Wasm.Mem{False{}, pages, max, bytes2})} : Ex.Wasm.Step}
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 4n)), True{}, hf) :
    {Ex.Wasm.step.plain(
      Ex.Wasm.stored(Mm.Wasm.Mem.store.if(_, 4n, False{}, pages, max, bytes, Word.add(64n, a64, o64), Sd.Word.low(32n, 32n, vv)), 0, stack, s),
      rest, labels, results, locals) ==
      Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, results, stack, locals},
        Ex.Wasm.Store.with_mem(s, 0, Mm.Wasm.Mem{False{}, pages, max, bytes2})} : Ex.Wasm.Step}
  {==}

def Sim.results_one(+v: Sx.Wasm.Value, +stack: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.results(Con{v, stack}, 1n) == [v] : List<&2, Sx.Wasm.Value>}:
  %Equal.sym(List<&2, Sx.Wasm.Value>, List.take(&2, Sx.Wasm.Value, stack, 0n), Nil{}, Sim.list_take_zero(Sx.Wasm.Value, stack)) :
    {List.reverse(&2, Sx.Wasm.Value, Con{v, _}) == [v] : List<&2, Sx.Wasm.Value>}
  {==}

def Sim.step_halt(
  +fx: Ex.Wasm.Fixed, +status: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store
) -> {Sim.run(4n, fx,
        Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{status}},
            Con{Sx.Wasm.Instr.global_set{3},
              Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}},
                Con{Sx.Wasm.Instr.return{}, rest}}}},
          labels, 1n, stack, locals}, s) ==
      Ex.Wasm.Step.done{
        [Sx.Wasm.Value.i64{Word.zero(64n)}],
        Ex.Wasm.Store.with_globals(s, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), 3, Sx.Wasm.Value.i32{status}))}
      : Ex.Wasm.Step}:
  %Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.results(Con{Sx.Wasm.Value.i64{Word.zero(64n)}, stack}, 1n),
    [Sx.Wasm.Value.i64{Word.zero(64n)}], Sim.results_one(Sx.Wasm.Value.i64{Word.zero(64n)}, stack)) :
    {Ex.Wasm.Step.done{_, Ex.Wasm.Store.with_globals(s, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), 3, Sx.Wasm.Value.i32{status}))} ==
      Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{Word.zero(64n)}], Ex.Wasm.Store.with_globals(s, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), 3, Sx.Wasm.Value.i32{status}))} : Ex.Wasm.Step}
  {==}

def Sim.while_labels(cond: Ir.Bir.Expr, body: Ir.Bir.Stmt, rest: List<&2, Sx.Wasm.Instr>,
  labels: List<&2, Ex.Wasm.Label>, stack: List<&2, Sx.Wasm.Value>
) -> List<&2, Ex.Wasm.Label>:
  +h = List.length(&2, Sx.Wasm.Value, stack)
  +wb = Sim.ast_while_body(cond, Sim.ast_stmt(body))
  Con{Ex.Wasm.Label{0n, Some{wb}, Nil{}, h, Nil{}},
    Con{Ex.Wasm.Label{0n, None{}, rest, h, Nil{}}, labels}}

def Sim.stmt_frame(enter: Nat, s: Ir.Bir.Stmt, rest: List<&2, Sx.Wasm.Instr>,
  labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, regs: List<&2, Word(64n)>
) -> Ex.Wasm.Frame:
  match enter:
    case 0n:
      match s:
        case Ir.Bir.Stmt.while{+cond, +body}:
          Ex.Wasm.Frame{Sim.ast_while_body(cond, Sim.ast_stmt(body)),
            Sim.while_labels(cond, body, rest, labels, stack), 1n, stack, Sim.locals_of(regs)}
        case other:
          Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(other), rest), labels, 1n, stack, Sim.locals_of(regs)}
    case 1n+_:
      Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(s), rest), labels, 1n, stack, Sim.locals_of(regs)}

def Sim.step_br_empty(
  +fx: Ex.Wasm.Fixed, +loop: Maybe<&2, List<&2, Sx.Wasm.Instr>>, +after: List<&2, Sx.Wasm.Instr>,
  +outer: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store
) -> {Ex.Wasm.step.br(
        Con{Ex.Wasm.Label{0n, loop, after, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, outer},
        1n, stack, locals, s) ==
      Ex.Wasm.step.br.to(0n, loop, after, List.length(&2, Sx.Wasm.Value, stack), outer, 1n, stack, locals, s) : Ex.Wasm.Step}:
  +h = List.length(&2, Sx.Wasm.Value, stack)
  %Equal.sym(List<&2, Sx.Wasm.Value>, List.take(&2, Sx.Wasm.Value, stack, 0n), Nil{}, Sim.list_take_zero(Sx.Wasm.Value, stack)) :
    {Ex.Wasm.step.br.to(0n, loop, after, h, outer, 1n,
      List.append(&2, Sx.Wasm.Value, _, List.drop(&2, Sx.Wasm.Value, stack, Nat.sub(h, h))), locals, s) ==
      Ex.Wasm.step.br.to(0n, loop, after, h, outer, 1n, stack, locals, s) : Ex.Wasm.Step}
  %Equal.sym(Nat, Nat.sub(h, h), 0n, Sim.nat_sub_self(h)) :
    {Ex.Wasm.step.br.to(0n, loop, after, h, outer, 1n, List.drop(&2, Sx.Wasm.Value, stack, _), locals, s) ==
      Ex.Wasm.step.br.to(0n, loop, after, h, outer, 1n, stack, locals, s) : Ex.Wasm.Step}
  %Equal.sym(List<&2, Sx.Wasm.Value>, List.drop(&2, Sx.Wasm.Value, stack, 0n), stack, Sim.list_drop_zero(Sx.Wasm.Value, stack)) :
    {Ex.Wasm.step.br.to(0n, loop, after, h, outer, 1n, _, locals, s) ==
      Ex.Wasm.step.br.to(0n, loop, after, h, outer, 1n, stack, locals, s) : Ex.Wasm.Step}
  {==}

def Sim.step_enter_while(
  +fx: Ex.Wasm.Fixed, +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store
) -> {Sim.run(2n, fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.while{cond, body}), rest), labels, 1n, stack, locals}, s) ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{Sim.ast_while_body(cond, Sim.ast_stmt(body)),
          Sim.while_labels(cond, body, rest, labels, stack), 1n, stack, locals}, s}
      : Ex.Wasm.Step}:
  +h = List.length(&2, Sx.Wasm.Value, stack)
  %Equal.sym(Nat, Nat.sub(h, 0n), h, Sim.nat_sub_zero(h)) :
    {Ex.Wasm.Step.next{
      Ex.Wasm.Frame{Sim.ast_while_body(cond, Sim.ast_stmt(body)),
        Con{Ex.Wasm.Label{0n, Some{Sim.ast_while_body(cond, Sim.ast_stmt(body))}, Nil{}, _, Nil{}},
          Con{Ex.Wasm.Label{0n, None{}, rest, _, Nil{}}, labels}},
        1n, stack, locals}, s} ==
      Ex.Wasm.Step.next{
        Ex.Wasm.Frame{Sim.ast_while_body(cond, Sim.ast_stmt(body)),
          Sim.while_labels(cond, body, rest, labels, stack), 1n, stack, locals}, s} : Ex.Wasm.Step}
  {==}

def Sim.stmt_ok.seq(r1: Sm.Bir.Step, more: List<&2, Word(64n)> -> List<&2, Word(8n)> -> Bool) -> Bool:
  match r1:
    case Sm.Bir.Step.cont{regs1, mem1}:
      more(regs1, mem1)
    case _:
      True{}

# Statement validity predicate along the Bir execution trace.
def Sim.stmt_ok(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  fuel: Nat, s: Ir.Bir.Stmt, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +pages: Word(64n)
) -> Bool:
  match fuel:
    case 0n:
      True{}
    case 1n+(+f):
      match s:
        case Ir.Bir.Stmt.nop{}:
          True{}
        case Ir.Bir.Stmt.seq{+a, +b}:
          Sim.stmt_ok(~on_call, f, a, regs, mem, pages) &&
            Sim.stmt_ok.seq(Sm.Sem.exec(~on_call, f, a, regs, mem),
              regs1 => mem1 => Sim.stmt_ok(~on_call, f, b, regs1, mem1, pages))
        case Ir.Bir.Stmt.set{+r, +val}:
          Sim.expr_ok(val, regs, mem, pages) &&
            (Nat.is_lt(r, List.length(&2, Word(64n), regs)) &&
             Nat.is_eq(U32.to_nat(U32.from_nat(r)), r))
        case Ir.Bir.Stmt.store64{+addr, +off, +val}:
          +va = Sm.Sem.eval_expr(addr, regs, mem)
          +a64 = Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))
          Sim.expr_ok(addr, regs, mem, pages) &&
            (Sim.expr_ok(val, regs, mem, pages) &&
             Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 8n)))
        case Ir.Bir.Stmt.store32{+addr, +off, +val}:
          +va = Sm.Sem.eval_expr(addr, regs, mem)
          +a64 = Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, va))
          Sim.expr_ok(addr, regs, mem, pages) &&
            (Sim.expr_ok(val, regs, mem, pages) &&
             Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(Em.Emit.u32_to_w64(off))), Sd.Word.from_nat(64n, 4n)))
        case Ir.Bir.Stmt.if{+cond, +yes, +no}:
          +vc = Sm.Sem.eval_expr(cond, regs, mem)
          Sim.expr_ok(cond, regs, mem, pages) &&
            (Sim.bool_eq(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), Sd.Word.is_zero(64n, vc)) &&
             Sim.stmt_ok(~on_call, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem, pages))
        case Ir.Bir.Stmt.while{+cond, +body}:
          +vc = Sm.Sem.eval_expr(cond, regs, mem)
          Sim.expr_ok(cond, regs, mem, pages) &&
            Sim.stmt_ok(~on_call, f,
              Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
              regs, mem, pages)
        case Ir.Bir.Stmt.ret{val}:
          Sim.expr_ok(val, regs, mem, pages)
        case Ir.Bir.Stmt.halt{_}:
          True{}
        case _:
          False{}

# Exact statement simulation witness relating `Sm.Bir.Step` to multi-step `Sim.run`.
def Sim.StmtMatch(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, res: Sm.Bir.Step
) -> Type:
  match res:
    case Sm.Bir.Step.cont{regs2, mem2}:
      &k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
        {Sim.run(k, fx, f0, s0) == Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs2)}, s2} : Ex.Wasm.Step} &
        {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
        {Ex.Wasm.Store.globals(s2) == Ex.Wasm.Store.globals(s0) : List<&2, Sx.Wasm.Value>} &
        Sim.MemAgree(mem2, bytes2)
    case Sm.Bir.Step.ret{val, mem2}:
      &k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
        {Sim.run(k, fx, f0, s0) == Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{val}], s2} : Ex.Wasm.Step} &
        {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
        Sim.MemAgree(mem2, bytes2)
    case Sm.Bir.Step.halt{st, mem2}:
      &k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
        {Sim.run(k, fx, f0, s0) == Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{Word.zero(64n)}], s2} : Ex.Wasm.Step} &
        {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
        {Ex.Wasm.Store.globals(s2) == Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s0), 3, Sx.Wasm.Value.i32{st}) : List<&2, Sx.Wasm.Value>} &
        Sim.MemAgree(mem2, bytes2)
    case Sm.Bir.Step.trap{}:
      Unit
    case Sm.Bir.Step.not_done{}:
      Unit

def Sim.stmt_match_prepend(
  +k1: Nat, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>, +pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +f0: Ex.Wasm.Frame, +f1: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, res: Sm.Bir.Step,
  h1: {Sim.run(k1, fx, f0, s0) == Ex.Wasm.Step.next{f1, s0} : Ex.Wasm.Step},
  m: Sim.StmtMatch(fx, rest, labels, stack, pages, max, f1, s0, res)
) -> Sim.StmtMatch(fx, rest, labels, stack, pages, max, f0, s0, res):
  match res:
    case Sm.Bir.Step.cont{regs2, mem2}:
      (+k2, (+s2, (bytes2, (hrun, (hm, (hg, ha)))))) = m
      (Nat.add(k1, k2), (s2, (bytes2,
        (Sim.run_compose_next(k1, k2, fx, f0, s0, f1, s0,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs2)}, s2}, h1, hrun),
         (hm, (hg, ha))))))
    case Sm.Bir.Step.ret{val, mem2}:
      (+k2, (+s2, (bytes2, (hrun, (hm, ha))))) = m
      (Nat.add(k1, k2), (s2, (bytes2,
        (Sim.run_compose_next(k1, k2, fx, f0, s0, f1, s0,
          Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{val}], s2}, h1, hrun),
         (hm, ha)))))
    case Sm.Bir.Step.halt{st, mem2}:
      (+k2, (+s2, (bytes2, (hrun, (hm, (hg, ha)))))) = m
      (Nat.add(k1, k2), (s2, (bytes2,
        (Sim.run_compose_next(k1, k2, fx, f0, s0, f1, s0,
          Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{Word.zero(64n)}], s2}, h1, hrun),
         (hm, (hg, ha))))))
    case Sm.Bir.Step.trap{}:
      Unit{}
    case Sm.Bir.Step.not_done{}:
      Unit{}

def Sim.stmt_match_shift_store(
  +k1: Nat, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>, +pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +f1: Ex.Wasm.Frame, +s1: Ex.Wasm.Store, res: Sm.Bir.Step,
  h1: {Sim.run(k1, fx, f0, s0) == Ex.Wasm.Step.next{f1, s1} : Ex.Wasm.Step},
  hg1: {Ex.Wasm.Store.globals(s1) == Ex.Wasm.Store.globals(s0) : List<&2, Sx.Wasm.Value>},
  m: Sim.StmtMatch(fx, rest, labels, stack, pages, max, f1, s1, res)
) -> Sim.StmtMatch(fx, rest, labels, stack, pages, max, f0, s0, res):
  match res:
    case Sm.Bir.Step.cont{regs2, mem2}:
      (+k2, (+s2, (bytes2, (hrun, (hm, (hg2, ha)))))) = m
      (Nat.add(k1, k2), (s2, (bytes2,
        (Sim.run_compose_next(k1, k2, fx, f0, s0, f1, s1,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs2)}, s2}, h1, hrun),
         (hm, (Equal.trans(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s1), Ex.Wasm.Store.globals(s0), hg2, hg1), ha))))))
    case Sm.Bir.Step.ret{val, mem2}:
      (+k2, (+s2, (bytes2, (hrun, (hm, ha))))) = m
      (Nat.add(k1, k2), (s2, (bytes2,
        (Sim.run_compose_next(k1, k2, fx, f0, s0, f1, s1,
          Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{val}], s2}, h1, hrun),
         (hm, ha)))))
    case Sm.Bir.Step.halt{st, mem2}:
      (+k2, (+s2, (bytes2, (hrun, (hm, (hg2, ha)))))) = m
      (Nat.add(k1, k2), (s2, (bytes2,
        (Sim.run_compose_next(k1, k2, fx, f0, s0, f1, s1,
          Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{Word.zero(64n)}], s2}, h1, hrun),
         (hm,
          (Equal.trans(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2),
            Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s1), 3, Sx.Wasm.Value.i32{st}),
            Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s0), 3, Sx.Wasm.Value.i32{st}),
            hg2,
            Equal.cong(List<&2, Sx.Wasm.Value>, List<&2, Sx.Wasm.Value>, gs => Ex.Wasm.put(Sx.Wasm.Value, gs, 3, Sx.Wasm.Value.i32{st}),
              Ex.Wasm.Store.globals(s1), Ex.Wasm.Store.globals(s0), hg1)),
           ha))))))
    case Sm.Bir.Step.trap{}:
      Unit{}
    case Sm.Bir.Step.not_done{}:
      Unit{}

def Sim.stmt_match_if_end(
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>,
  +stack: List<&2, Sx.Wasm.Value>, +pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, res: Sm.Bir.Step,
  m: Sim.StmtMatch(fx, Nil{},
       Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels},
       stack, pages, max, f0, s0, res)
) -> Sim.StmtMatch(fx, rest, labels, stack, pages, max, f0, s0, res):
  match res:
    case Sm.Bir.Step.cont{+regs2, mem2}:
      (+k1, (+s2, (bytes2, (hrun, (hm, (hg, ha)))))) = m
      (Nat.add(k1, 1n), (s2, (bytes2,
        (Sim.run_compose_next(k1, 1n, fx, f0, s0,
          Ex.Wasm.Frame{Nil{}, Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels}, 1n, stack, Sim.locals_of(regs2)}, s2,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs2)}, s2},
          hrun, {==}),
         (hm, (hg, ha))))))
    case Sm.Bir.Step.ret{_, _}:
      m
    case Sm.Bir.Step.halt{_, _}:
      m
    case Sm.Bir.Step.trap{}:
      Unit{}
    case Sm.Bir.Step.not_done{}:
      Unit{}

def Sim.stmt_match_seq(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f: Nat, +b: Ir.Bir.Stmt,
  +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>, +rest_a: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store,
  r1: Sm.Bir.Step,
  +hokb: {Sim.stmt_ok.seq(r1, regs1 => mem1 => Sim.stmt_ok(~on_call, f, b, regs1, mem1, pages)) == True{} : Bool},
  ma: Sim.StmtMatch(fx, rest_a, labels, stack, pages, max, f0, s0, r1),
  mb: @regs1:List<&2, Word(64n)> -> @mem1:List<&2, Word(8n)> -> @s1:Ex.Wasm.Store -> @bytes1:Mm.Wasm.Bytes ->
      {Ex.Wasm.Store.mem(s1, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes1}} : Maybe<&2, Mm.Wasm.Mem>} ->
      Sim.MemAgree(mem1, bytes1) ->
      {Sim.stmt_ok(~on_call, f, b, regs1, mem1, pages) == True{} : Bool} ->
      Sim.StmtMatch(fx, rest, labels, stack, pages, max,
        Ex.Wasm.Frame{rest_a, labels, 1n, stack, Sim.locals_of(regs1)}, s1, Sm.Sem.exec(~on_call, f, b, regs1, mem1))
) -> Sim.StmtMatch(fx, rest, labels, stack, pages, max, f0, s0,
       Sm.Sem.exec.seq_next(r1, regs1 => mem1 => Sm.Sem.exec(~on_call, f, b, regs1, mem1))):
  match r1:
    case Sm.Bir.Step.cont{+regs1, +mem1}:
      (+k1, (+s1, (bytes1, (hrun, (hm, (hg, ha)))))) = ma
      Sim.stmt_match_shift_store(k1, fx, rest, labels, stack, pages, max, f0, s0,
        Ex.Wasm.Frame{rest_a, labels, 1n, stack, Sim.locals_of(regs1)}, s1, Sm.Sem.exec(~on_call, f, b, regs1, mem1),
        hrun, hg, mb(regs1, mem1, s1, bytes1, hm, ha, hokb))
    case Sm.Bir.Step.ret{_, _}:
      ma
    case Sm.Bir.Step.halt{_, _}:
      ma
    case Sm.Bir.Step.trap{}:
      Unit{}
    case Sm.Bir.Step.not_done{}:
      Unit{}

def Sim.stmt_match_while_seq(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +f1: Nat,
  +fx: Ex.Wasm.Fixed, +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store,
  r1: Sm.Bir.Step,
  +hokb: {Sim.stmt_ok.seq(r1, regs1 => mem1 => Sim.stmt_ok(~on_call, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1, pages)) == True{} : Bool},
  ma: Sim.StmtMatch(fx, [Sx.Wasm.Instr.br{0}], Sim.while_labels(cond, body, rest, labels, stack), stack, pages, max, f0, s0, r1),
  mb: @regs1:List<&2, Word(64n)> -> @mem1:List<&2, Word(8n)> -> @s1:Ex.Wasm.Store -> @bytes1:Mm.Wasm.Bytes ->
      {Ex.Wasm.Store.mem(s1, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes1}} : Maybe<&2, Mm.Wasm.Mem>} ->
      Sim.MemAgree(mem1, bytes1) ->
      {Sim.stmt_ok(~on_call, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1, pages) == True{} : Bool} ->
      Sim.StmtMatch(fx, rest, labels, stack, pages, max,
        Ex.Wasm.Frame{Sim.ast_while_body(cond, Sim.ast_stmt(body)), Sim.while_labels(cond, body, rest, labels, stack), 1n, stack, Sim.locals_of(regs1)},
        s1, Sm.Sem.exec(~on_call, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1))
) -> Sim.StmtMatch(fx, rest, labels, stack, pages, max, f0, s0,
       Sm.Sem.exec.seq_next(r1, regs1 => mem1 => Sm.Sem.exec(~on_call, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1))):
  match r1:
    case Sm.Bir.Step.cont{+regs1, +mem1}:
      (+k1, (+s1, (bytes1, (hrun, (hm, (hg, ha)))))) = ma
      +wb = Sim.ast_while_body(cond, Sim.ast_stmt(body))
      +wl = Sim.while_labels(cond, body, rest, labels, stack)
      +h = List.length(&2, Sx.Wasm.Value, stack)
      +hbr = Sim.step_br_empty(fx, Some{wb}, Nil{}, Con{Ex.Wasm.Label{0n, None{}, rest, h, Nil{}}, labels}, stack, Sim.locals_of(regs1), s1)
      +hstep = Sim.run_compose_next(k1, 1n, fx, f0, s0,
        Ex.Wasm.Frame{[Sx.Wasm.Instr.br{0}], wl, 1n, stack, Sim.locals_of(regs1)}, s1,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{wb, wl, 1n, stack, Sim.locals_of(regs1)}, s1},
        hrun,
        Sim.run_step(0n, fx,
          Ex.Wasm.Frame{[Sx.Wasm.Instr.br{0}], wl, 1n, stack, Sim.locals_of(regs1)}, s1,
          Ex.Wasm.Frame{wb, wl, 1n, stack, Sim.locals_of(regs1)}, s1,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{wb, wl, 1n, stack, Sim.locals_of(regs1)}, s1},
          hbr, {==}))
      Sim.stmt_match_shift_store(Nat.add(k1, 1n), fx, rest, labels, stack, pages, max, f0, s0,
        Ex.Wasm.Frame{wb, wl, 1n, stack, Sim.locals_of(regs1)}, s1, Sm.Sem.exec(~on_call, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1),
        hstep, hg, mb(regs1, mem1, s1, bytes1, hm, ha, hokb))
    case Sm.Bir.Step.ret{_, _}:
      ma
    case Sm.Bir.Step.halt{_, _}:
      ma
    case Sm.Bir.Step.trap{}:
      Unit{}
    case Sm.Bir.Step.not_done{}:
      Unit{}

def Sim.is_while(s: Ir.Bir.Stmt) -> Bool:
  match s:
    case Ir.Bir.Stmt.while{_, _}: True{}
    case _: False{}

def Sim.stmt_frame_std(enter: Nat, s: Ir.Bir.Stmt, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>, +regs: List<&2, Word(64n)>,
  h: {Sim.is_while(s) == False{} : Bool}
) -> {Sim.stmt_frame(enter, s, rest, labels, stack, regs) ==
      Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(s), rest), labels, 1n, stack, Sim.locals_of(regs)} : Ex.Wasm.Frame}:
  match enter s:
    case 1n+_ _: {==}
    case 0n Ir.Bir.Stmt.while{cond, body}:
      Sim.tf({Sim.stmt_frame(0n, Ir.Bir.Stmt.while{cond, body}, rest, labels, stack, regs) ==
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.while{cond, body}), rest), labels, 1n, stack, Sim.locals_of(regs)} : Ex.Wasm.Frame}, h)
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

def Sim.exec_pick_comm(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, b: Bool, +s1: Ir.Bir.Stmt, +s2: Ir.Bir.Stmt, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> {Sm.Sem.exec(~on_call, fuel, Bool.pick(Ir.Bir.Stmt, b, s1, s2), regs, mem) ==
      Bool.pick(Sm.Bir.Step, b, Sm.Sem.exec(~on_call, fuel, s1, regs, mem), Sm.Sem.exec(~on_call, fuel, s2, regs, mem)) : Sm.Bir.Step}:
  match b:
    case True{}: {==}
    case False{}: {==}

def Sim.stmt_if_branch(
  zc: Bool, +fx: Ex.Wasm.Fixed, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt,
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +vc: Word(64n),
  +ezc: {Sd.Word.is_zero(64n, vc) == zc : Bool},
  +ez32: {Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)) == zc : Bool},
  +res_yes: Sm.Bir.Step, +res_no: Sm.Bir.Step,
  m_yes: {zc == False{} : Bool} -> Sim.StmtMatch(fx, Nil{},
    Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels},
    stack, pages, max,
    Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(yes), Nil{}),
      Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels}, 1n, stack, Sim.locals_of(regs)},
    st, res_yes),
  m_no: {zc == True{} : Bool} -> Sim.StmtMatch(fx, Nil{},
    Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels},
    stack, pages, max,
    Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(no), Nil{}),
      Con{Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}}, labels}, 1n, stack, Sim.locals_of(regs)},
    st, res_no)
) -> Sim.StmtMatch(fx, rest, labels, stack, pages, max,
       Ex.Wasm.Frame{
         Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, Sim.ast_stmt(yes), Sim.ast_stmt(no)}, rest},
         labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.locals_of(regs)},
       st, Bool.pick(Sm.Bir.Step, zc, res_no, res_yes)):
  match zc:
    case True{}:
      +h = List.length(&2, Sx.Wasm.Value, stack)
      +lbl = {Ex.Wasm.Label{0n, None{}, rest, h, Nil{}} : Ex.Wasm.Label}
      +hstep = {(%Equal.sym(Bool, U32.is_zero(U32{Sd.Word.low(32n, 32n, vc)}), True{}, ez32) :
        {Ex.Wasm.step.block(Some{Sx.Wasm.Functype{Nil{}, Nil{}}}, None{}, Nil{},
          Bool.pick(List<&2, Sx.Wasm.Instr>, _, Sim.ast_stmt(no), Sim.ast_stmt(yes)), rest, labels, 1n, stack, Sim.locals_of(regs), st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{Sim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st} : Ex.Wasm.Step};
        %Equal.sym(Nat, Nat.sub(h, 0n), h, Sim.nat_sub_zero(h)) :
          {Ex.Wasm.Step.next{Ex.Wasm.Frame{Sim.ast_stmt(no), Con{Ex.Wasm.Label{0n, None{}, rest, _, Nil{}}, labels}, 1n, stack, Sim.locals_of(regs)}, st} ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{Sim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st} : Ex.Wasm.Step};
        {==}) :
        {Ex.Wasm.step(fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, Sim.ast_stmt(yes), Sim.ast_stmt(no)}, rest},
            labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.locals_of(regs)}, st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{Sim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st} : Ex.Wasm.Step}}
      m1 = {(%Sim.append_nil_r(Sx.Wasm.Instr, Sim.ast_stmt(no)) :
        Sim.StmtMatch(fx, Nil{}, Con{lbl, labels}, stack, pages, max,
          Ex.Wasm.Frame{_, Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st, res_no);
        m_no({==})) :
        Sim.StmtMatch(fx, Nil{}, Con{lbl, labels}, stack, pages, max,
          Ex.Wasm.Frame{Sim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st, res_no)}
      Sim.stmt_match_prepend(1n, fx, rest, labels, stack, pages, max,
        Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, Sim.ast_stmt(yes), Sim.ast_stmt(no)}, rest},
          labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.locals_of(regs)},
        Ex.Wasm.Frame{Sim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)},
        st, res_no,
        Sim.run_step(0n, fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, Sim.ast_stmt(yes), Sim.ast_stmt(no)}, rest},
            labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{Sim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{Sim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st},
          hstep, {==}),
        Sim.stmt_match_if_end(fx, rest, labels, stack, pages, max,
          Ex.Wasm.Frame{Sim.ast_stmt(no), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st, res_no, m1))
    case False{}:
      +h = List.length(&2, Sx.Wasm.Value, stack)
      +lbl = {Ex.Wasm.Label{0n, None{}, rest, h, Nil{}} : Ex.Wasm.Label}
      +hstep = {(%Equal.sym(Bool, U32.is_zero(U32{Sd.Word.low(32n, 32n, vc)}), False{}, ez32) :
        {Ex.Wasm.step.block(Some{Sx.Wasm.Functype{Nil{}, Nil{}}}, None{}, Nil{},
          Bool.pick(List<&2, Sx.Wasm.Instr>, _, Sim.ast_stmt(no), Sim.ast_stmt(yes)), rest, labels, 1n, stack, Sim.locals_of(regs), st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{Sim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st} : Ex.Wasm.Step};
        %Equal.sym(Nat, Nat.sub(h, 0n), h, Sim.nat_sub_zero(h)) :
          {Ex.Wasm.Step.next{Ex.Wasm.Frame{Sim.ast_stmt(yes), Con{Ex.Wasm.Label{0n, None{}, rest, _, Nil{}}, labels}, 1n, stack, Sim.locals_of(regs)}, st} ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{Sim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st} : Ex.Wasm.Step};
        {==}) :
        {Ex.Wasm.step(fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, Sim.ast_stmt(yes), Sim.ast_stmt(no)}, rest},
            labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.locals_of(regs)}, st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{Sim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st} : Ex.Wasm.Step}}
      m1 = {(%Sim.append_nil_r(Sx.Wasm.Instr, Sim.ast_stmt(yes)) :
        Sim.StmtMatch(fx, Nil{}, Con{lbl, labels}, stack, pages, max,
          Ex.Wasm.Frame{_, Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st, res_yes);
        m_yes({==})) :
        Sim.StmtMatch(fx, Nil{}, Con{lbl, labels}, stack, pages, max,
          Ex.Wasm.Frame{Sim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st, res_yes)}
      Sim.stmt_match_prepend(1n, fx, rest, labels, stack, pages, max,
        Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, Sim.ast_stmt(yes), Sim.ast_stmt(no)}, rest},
          labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.locals_of(regs)},
        Ex.Wasm.Frame{Sim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)},
        st, res_yes,
        Sim.run_step(0n, fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, Sim.ast_stmt(yes), Sim.ast_stmt(no)}, rest},
            labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{Sim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{Sim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st},
          hstep, {==}),
        Sim.stmt_match_if_end(fx, rest, labels, stack, pages, max,
          Ex.Wasm.Frame{Sim.ast_stmt(yes), Con{lbl, labels}, 1n, stack, Sim.locals_of(regs)}, st, res_yes, m1))

def Sim.stmt_while_iter(
  zc: Bool, +fx: Ex.Wasm.Fixed, +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt,
  +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hagree: Sim.MemAgree(mem, bytes),
  +vc: Word(64n), +ezc: {Sd.Word.is_zero(64n, vc) == zc : Bool},
  +res_body: Sm.Bir.Step,
  m_body: {zc == False{} : Bool} -> Sim.StmtMatch(fx, rest, labels, stack, pages, max,
    Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(body), [Sx.Wasm.Instr.br{0}]),
      Sim.while_labels(cond, body, rest, labels, stack), 1n, stack, Sim.locals_of(regs)},
    st, res_body)
) -> Sim.StmtMatch(fx, rest, labels, stack, pages, max,
       Ex.Wasm.Frame{
         Con{Sx.Wasm.Instr.br_if{1}, Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(body), [Sx.Wasm.Instr.br{0}])},
         Sim.while_labels(cond, body, rest, labels, stack), 1n,
         Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, vc)), stack}, Sim.locals_of(regs)},
       st, Bool.pick(Sm.Bir.Step, zc, Sm.Bir.Step.cont{regs, mem}, res_body)):
  match zc:
    case True{}:
      +wl = Sim.while_labels(cond, body, rest, labels, stack)
      +tail = Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(body), [Sx.Wasm.Instr.br{0}])
      +hstep = {(%Equal.sym(Bool, Sd.Word.is_zero(64n, vc), True{}, ezc) :
        {Ex.Wasm.step.br_if(1, tail, wl, 1n, Con{Ex.Wasm.bool(_), stack}, Sim.locals_of(regs), st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st} : Ex.Wasm.Step};
        Sim.step_br_empty(fx, None{}, rest, labels, stack, Sim.locals_of(regs), st)) :
        {Ex.Wasm.step(fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_if{1}, tail}, wl, 1n, Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, vc)), stack}, Sim.locals_of(regs)}, st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st} : Ex.Wasm.Step}}
      (1n, (st, (bytes,
        (Sim.run_step(0n, fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_if{1}, tail}, wl, 1n, Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, vc)), stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st},
          hstep, {==}),
         (hmem0, ({==}, hagree))))))
    case False{}:
      +wl = Sim.while_labels(cond, body, rest, labels, stack)
      +tail = Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(body), [Sx.Wasm.Instr.br{0}])
      +hstep = {(%Equal.sym(Bool, Sd.Word.is_zero(64n, vc), False{}, ezc) :
        {Ex.Wasm.step.br_if(1, tail, wl, 1n, Con{Ex.Wasm.bool(_), stack}, Sim.locals_of(regs), st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{tail, wl, 1n, stack, Sim.locals_of(regs)}, st} : Ex.Wasm.Step};
        {==}) :
        {Ex.Wasm.step(fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_if{1}, tail}, wl, 1n, Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, vc)), stack}, Sim.locals_of(regs)}, st) ==
          Ex.Wasm.Step.next{Ex.Wasm.Frame{tail, wl, 1n, stack, Sim.locals_of(regs)}, st} : Ex.Wasm.Step}}
      Sim.stmt_match_prepend(1n, fx, rest, labels, stack, pages, max,
        Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_if{1}, tail}, wl, 1n, Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, vc)), stack}, Sim.locals_of(regs)},
        Ex.Wasm.Frame{tail, wl, 1n, stack, Sim.locals_of(regs)},
        st, res_body,
        Sim.run_step(0n, fx,
          Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_if{1}, tail}, wl, 1n, Con{Ex.Wasm.bool(Sd.Word.is_zero(64n, vc)), stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{tail, wl, 1n, stack, Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{tail, wl, 1n, stack, Sim.locals_of(regs)}, st},
          hstep, {==}),
        m_body({==}))

def Sim.bool_not_pick(-A: Data, b: Bool, x: A, y: A) ->
  {Bool.pick(A, Bool.not(b), x, y) == Bool.pick(A, b, y, x) : A}:
  match b:
    case False{}: {==}
    case True{}: {==}

def Sim.exec_if_pick(b: Bool, yes: Ir.Bir.Stmt, no: Ir.Bir.Stmt) ->
  {Sm.Sem.exec.if(Bool.not(b), yes, no) == Bool.pick(Ir.Bir.Stmt, b, no, yes) : Ir.Bir.Stmt}:
  match b:
    case False{}: {==}
    case True{}: {==}

def Sim.stmt_sim.go(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  fuel: Nat, enter: Nat, s: Ir.Bir.Stmt, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes),
  +hok: {Sim.stmt_ok(~on_call, fuel, s, regs, mem, pages) == True{} : Bool}
) -> Sim.StmtMatch(fx, rest, labels, stack, pages, max,
       Sim.stmt_frame(enter, s, rest, labels, stack, regs), st,
       Sm.Sem.exec(~on_call, fuel, s, regs, mem)):
  match fuel enter s:
    case 0n _ _:
      Unit{}
    case 1n+(+f) 1n+0n Ir.Bir.Stmt.while{+cond, +body}:
      Sim.stmt_match_prepend(2n, fx, rest, labels, stack, pages, max,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.while{cond, body}), rest), labels, 1n, stack, Sim.locals_of(regs)},
        Sim.stmt_frame(0n, Ir.Bir.Stmt.while{cond, body}, rest, labels, stack, regs), st,
        Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.while{cond, body}, regs, mem),
        Sim.step_enter_while(fx, cond, body, rest, labels, stack, Sim.locals_of(regs), st),
        Sim.stmt_sim.go(~on_call, 1n+f, 0n, Ir.Bir.Stmt.while{cond, body}, fx, rest, labels, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hok))
    case 1n+(+f) 1n+(1n+e) Ir.Bir.Stmt.while{+cond, +body}:
      Sim.stmt_sim.go(~on_call, 1n+f, 1n+e, Ir.Bir.Stmt.while{cond, body}, fx, rest, labels, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hok)
    case 1n+0n 0n Ir.Bir.Stmt.while{_, _}:
      Unit{}
    case 1n+(1n+(+f1)) 0n Ir.Bir.Stmt.while{+cond, +body}:
      +vc = Sm.Sem.eval_expr(cond, regs, mem)
      +zc = Sd.Word.is_zero(64n, vc)
      +hokc = Sim.and_l(Sim.expr_ok(cond, regs, mem, pages),
        Sim.stmt_ok(~on_call, 1n+f1,
          Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
          regs, mem, pages), hok)
      +hokb = Sim.and_r(Sim.expr_ok(cond, regs, mem, pages),
        Sim.stmt_ok(~on_call, 1n+f1,
          Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
          regs, mem, pages), hok)
      +wl = Sim.while_labels(cond, body, rest, labels, stack)
      +tail_b = Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(body), [Sx.Wasm.Instr.br{0}])
      +tail_br = {Con{Sx.Wasm.Instr.br_if{1}, tail_b} : List<&2, Sx.Wasm.Instr>}
      +tail_eqz = {Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, tail_br} : List<&2, Sx.Wasm.Instr>}
      +hpre = Sim.run_compose_next(Sim.expr_steps(cond), 1n, fx,
        Ex.Wasm.Frame{Sim.ast_while_body(cond, Sim.ast_stmt(body)), wl, 1n, stack, Sim.locals_of(regs)}, st,
        Ex.Wasm.Frame{tail_eqz, wl, 1n, Con{Sx.Wasm.Value.i64{vc}, stack}, Sim.locals_of(regs)}, st,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{tail_br, wl, 1n, Con{Ex.Wasm.bool(zc), stack}, Sim.locals_of(regs)}, st},
        Sim.expr_sim(cond, fx, tail_eqz, wl, 1n, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hokc),
        Sim.run_step(0n, fx,
          Ex.Wasm.Frame{tail_eqz, wl, 1n, Con{Sx.Wasm.Value.i64{vc}, stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{tail_br, wl, 1n, Con{Ex.Wasm.bool(zc), stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{tail_br, wl, 1n, Con{Ex.Wasm.bool(zc), stack}, Sim.locals_of(regs)}, st},
          Sim.step_eqz_raw(fx, tail_br, wl, 1n, vc, stack, Sim.locals_of(regs), st), {==}))
      +res_b = Sm.Sem.exec.seq_next(Sm.Sem.exec(~on_call, f1, body, regs, mem),
        regs1 => mem1 => Sm.Sem.exec(~on_call, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1))
      +ewh = Equal.trans(Sm.Bir.Step,
        Sm.Sem.exec(~on_call, 1n+f1,
          Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
          regs, mem),
        Sm.Sem.exec(~on_call, 1n+f1,
          Bool.pick(Ir.Bir.Stmt, zc, Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}),
          regs, mem),
        Bool.pick(Sm.Bir.Step, zc, Sm.Bir.Step.cont{regs, mem}, res_b),
        Equal.cong(Ir.Bir.Stmt, Sm.Bir.Step, s2 => Sm.Sem.exec(~on_call, 1n+f1, s2, regs, mem),
          Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
          Bool.pick(Ir.Bir.Stmt, zc, Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}),
          Sim.exec_if_pick(zc, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{})),
        Sim.exec_pick_comm(~on_call, 1n+f1, zc, Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, regs, mem))
      %Equal.sym(Sm.Bir.Step,
        Sm.Sem.exec(~on_call, 1n+f1,
          Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
          regs, mem),
        Bool.pick(Sm.Bir.Step, zc, Sm.Bir.Step.cont{regs, mem}, res_b), ewh) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max,
          Ex.Wasm.Frame{Sim.ast_while_body(cond, Sim.ast_stmt(body)), wl, 1n, stack, Sim.locals_of(regs)}, st, _)
      Sim.stmt_match_prepend(Nat.add(Sim.expr_steps(cond), 1n), fx, rest, labels, stack, pages, max,
        Ex.Wasm.Frame{Sim.ast_while_body(cond, Sim.ast_stmt(body)), wl, 1n, stack, Sim.locals_of(regs)},
        Ex.Wasm.Frame{tail_br, wl, 1n, Con{Ex.Wasm.bool(zc), stack}, Sim.locals_of(regs)},
        st, Bool.pick(Sm.Bir.Step, zc, Sm.Bir.Step.cont{regs, mem}, res_b), hpre,
        Sim.stmt_while_iter(zc, fx, cond, body, rest, labels, stack, regs, mem, st, pages, max, bytes, hmem0, hagree, vc, {==}, res_b,
          hf =>
            +hok_seq = {(%hf :
              {Sim.stmt_ok(~on_call, 1n+f1,
                Sm.Sem.exec.if(Bool.not(_), Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, Ir.Bir.Stmt.nop{}),
                regs, mem, pages) == True{} : Bool}; hokb) :
              {Sim.stmt_ok(~on_call, 1n+f1, Ir.Bir.Stmt.seq{body, Ir.Bir.Stmt.while{cond, body}}, regs, mem, pages) == True{} : Bool}}
            +hok_body = Sim.and_l(Sim.stmt_ok(~on_call, f1, body, regs, mem, pages),
              Sim.stmt_ok.seq(Sm.Sem.exec(~on_call, f1, body, regs, mem),
                regs1 => mem1 => Sim.stmt_ok(~on_call, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1, pages)), hok_seq)
            +hok_next = Sim.and_r(Sim.stmt_ok(~on_call, f1, body, regs, mem, pages),
              Sim.stmt_ok.seq(Sm.Sem.exec(~on_call, f1, body, regs, mem),
                regs1 => mem1 => Sim.stmt_ok(~on_call, f1, Ir.Bir.Stmt.while{cond, body}, regs1, mem1, pages)), hok_seq)
            Sim.stmt_match_while_seq(
              ~on_call, f1,
              fx, cond, body, rest, labels, stack, pages, max,
              Ex.Wasm.Frame{tail_b, wl, 1n, stack, Sim.locals_of(regs)}, st,
              Sm.Sem.exec(~on_call, f1, body, regs, mem),
              hok_next,
              Sim.stmt_sim.go(~on_call, f1, 1n, body, fx, [Sx.Wasm.Instr.br{0}], wl, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hok_body),
              regs1 => mem1 => s1 => bytes1 => hm1 => ha1 => hokw1 =>
                Sim.stmt_sim.go(~on_call, f1, 0n, Ir.Bir.Stmt.while{cond, body}, fx, rest, labels, stack, regs1, mem1, s1, pages, max, bytes1, hm1, hp, ha1, hokw1))))
    case 1n+(+f) ent Ir.Bir.Stmt.nop{}:
      %Equal.sym(Ex.Wasm.Frame, Sim.stmt_frame(ent, Ir.Bir.Stmt.nop{}, rest, labels, stack, regs),
        Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)},
        Sim.stmt_frame_std(ent, Ir.Bir.Stmt.nop{}, rest, labels, stack, regs, {==})) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max, _, st, Sm.Bir.Step.cont{regs, mem})
      (0n, (st, (bytes, ({==}, (hmem0, ({==}, hagree))))))
    case 1n+(+f) ent Ir.Bir.Stmt.seq{+a, +b}:
      %Equal.sym(Ex.Wasm.Frame, Sim.stmt_frame(ent, Ir.Bir.Stmt.seq{a, b}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.seq{a, b}), rest), labels, 1n, stack, Sim.locals_of(regs)},
        Sim.stmt_frame_std(ent, Ir.Bir.Stmt.seq{a, b}, rest, labels, stack, regs, {==})) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max, _, st,
          Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.seq{a, b}, regs, mem))
      +hoka = Sim.and_l(Sim.stmt_ok(~on_call, f, a, regs, mem, pages),
        Sim.stmt_ok.seq(Sm.Sem.exec(~on_call, f, a, regs, mem), regs1 => mem1 => Sim.stmt_ok(~on_call, f, b, regs1, mem1, pages)), hok)
      +hokb = Sim.and_r(Sim.stmt_ok(~on_call, f, a, regs, mem, pages),
        Sim.stmt_ok.seq(Sm.Sem.exec(~on_call, f, a, regs, mem), regs1 => mem1 => Sim.stmt_ok(~on_call, f, b, regs1, mem1, pages)), hok)
      +rest_a = Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(b), rest)
      +eassoc = Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_stmt(a), Sim.ast_stmt(b), rest)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.seq{a, b}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(a), rest_a), eassoc) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max,
          Ex.Wasm.Frame{_, labels, 1n, stack, Sim.locals_of(regs)}, st,
          Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.seq{a, b}, regs, mem))
      Sim.stmt_match_seq(
        ~on_call, f, b,
        fx, rest, rest_a, labels, stack, pages, max,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(a), rest_a), labels, 1n, stack, Sim.locals_of(regs)}, st,
        Sm.Sem.exec(~on_call, f, a, regs, mem),
        hokb,
        Sim.stmt_sim.go(~on_call, f, 1n, a, fx, rest_a, labels, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hoka),
        regs1 => mem1 => s1 => bytes1 => hm1 => ha1 => hokb1 =>
          Sim.stmt_sim.go(~on_call, f, 1n, b, fx, rest, labels, stack, regs1, mem1, s1, pages, max, bytes1, hm1, hp, ha1, hokb1))
    case 1n+(+f) ent Ir.Bir.Stmt.set{+r, +val}:
      %Equal.sym(Ex.Wasm.Frame, Sim.stmt_frame(ent, Ir.Bir.Stmt.set{r, val}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.set{r, val}), rest), labels, 1n, stack, Sim.locals_of(regs)},
        Sim.stmt_frame_std(ent, Ir.Bir.Stmt.set{r, val}, rest, labels, stack, regs, {==})) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max, _, st,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, r, Sm.Sem.eval_expr(val, regs, mem)), mem})
      +hok1 = Sim.and_l(Sim.expr_ok(val, regs, mem, pages),
        Nat.is_lt(r, List.length(&2, Word(64n), regs)) && Nat.is_eq(U32.to_nat(U32.from_nat(r)), r), hok)
      +hok2 = Sim.and_r(Sim.expr_ok(val, regs, mem, pages),
        Nat.is_lt(r, List.length(&2, Word(64n), regs)) && Nat.is_eq(U32.to_nat(U32.from_nat(r)), r), hok)
      +hlt = Sim.and_l(Nat.is_lt(r, List.length(&2, Word(64n), regs)), Nat.is_eq(U32.to_nat(U32.from_nat(r)), r), hok2)
      +heq = Sim.and_r(Nat.is_lt(r, List.length(&2, Word(64n), regs)), Nat.is_eq(U32.to_nat(U32.from_nat(r)), r), hok2)
      +vv = Sm.Sem.eval_expr(val, regs, mem)
      +tail = {Con{Sx.Wasm.Instr.local_set{U32.from_nat(r)}, rest} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(val), [Sx.Wasm.Instr.local_set{U32.from_nat(r)}], rest)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.set{r, val}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val), tail), eassoc) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max,
          Ex.Wasm.Frame{_, labels, 1n, stack, Sim.locals_of(regs)}, st,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, r, vv), mem})
      +hrun = Sim.run_compose_next(Sim.expr_steps(val), 1n, fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val), tail), labels, 1n, stack, Sim.locals_of(regs)}, st,
        Ex.Wasm.Frame{tail, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, stack}, Sim.locals_of(regs)}, st,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(Sm.Sem.reg_set(regs, r, vv))}, st},
        Sim.expr_sim(val, fx, tail, labels, 1n, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hok1),
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.put(Sx.Wasm.Value, Sim.locals_of(regs), U32.from_nat(r), Sx.Wasm.Value.i64{vv}),
          Sim.locals_of(Sm.Sem.reg_set(regs, r, vv)), Sim.reg_set_ok(regs, r, vv, hlt, heq)) :
          {Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, _}, st} ==
            Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(Sm.Sem.reg_set(regs, r, vv))}, st} : Ex.Wasm.Step};
         {==}))
      (Nat.add(Sim.expr_steps(val), 1n), (st, (bytes, (hrun, (hmem0, ({==}, hagree))))))
    case 1n+(+f) ent Ir.Bir.Stmt.store64{+addr, +off, +val}:
      %Equal.sym(Ex.Wasm.Frame, Sim.stmt_frame(ent, Ir.Bir.Stmt.store64{addr, off, val}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.store64{addr, off, val}), rest), labels, 1n, stack, Sim.locals_of(regs)},
        Sim.stmt_frame_std(ent, Ir.Bir.Stmt.store64{addr, off, val}, rest, labels, stack, regs, {==})) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max, _, st,
          Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off), Sm.Sem.eval_expr(val, regs, mem))})
      +va = Sm.Sem.eval_expr(addr, regs, mem)
      +vv = Sm.Sem.eval_expr(val, regs, mem)
      +a32 = Sd.Word.low(32n, 32n, va)
      +a64 = Sd.Word.pad(32n, 32n, a32)
      +o64 = Em.Emit.u32_to_w64(off)
      +hoka = Sim.and_l(Sim.expr_ok(addr, regs, mem, pages),
        Sim.expr_ok(val, regs, mem, pages) && Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 8n)), hok)
      +hok2 = Sim.and_r(Sim.expr_ok(addr, regs, mem, pages),
        Sim.expr_ok(val, regs, mem, pages) && Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 8n)), hok)
      +hokv = Sim.and_l(Sim.expr_ok(val, regs, mem, pages),
        Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 8n)), hok2)
      +hf = Sim.and_r(Sim.expr_ok(val, regs, mem, pages),
        Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 8n)), hok2)
      +tail_s = {Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}, rest} : List<&2, Sx.Wasm.Instr>}
      +tail_v = Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val), tail_s)
      +tail_w = {Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, tail_v} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Equal.trans(List<&2, Sx.Wasm.Instr>,
        Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.store64{addr, off, val}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr),
          Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
            Sim.cat(Sx.Wasm.Instr, Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val),
              [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}]), rest)}),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr), tail_w),
        Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(addr),
          Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
            Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val),
              [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}])}, rest),
        Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
          z => Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr),
            Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, z}),
          Sim.cat(Sx.Wasm.Instr, Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}]), rest),
          tail_v,
          Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, o64}}], rest)))
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.store64{addr, off, val}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr), tail_w), eassoc) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max,
          Ex.Wasm.Frame{_, labels, 1n, stack, Sim.locals_of(regs)}, st,
          Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(va, off), vv)})
      +bytes2 = Mm.Wasm.Bytes.write(8n, False{}, Word.add(64n, a64, o64), bytes, vv)
      +m2 = {Mm.Wasm.Mem{False{}, pages, max, bytes2} : Mm.Wasm.Mem}
      +st2 = Ex.Wasm.Store.with_mem(st, 0, m2)
      +hrun = Sim.run_compose_next(Sim.expr_steps(addr), 1n+Nat.add(Sim.expr_steps(val), 1n), fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr), tail_w), labels, 1n, stack, Sim.locals_of(regs)}, st,
        Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.locals_of(regs)}, st,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st2},
        Sim.expr_sim(addr, fx, tail_w, labels, 1n, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hoka),
        Sim.run_step(Nat.add(Sim.expr_steps(val), 1n), fx,
          Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{tail_v, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st2},
          Sim.step_wrap(fx, tail_v, labels, 1n, va, stack, Sim.locals_of(regs), st),
          Sim.run_compose_next(Sim.expr_steps(val), 1n, fx,
            Ex.Wasm.Frame{tail_v, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, Sim.locals_of(regs)}, st,
            Ex.Wasm.Frame{tail_s, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}}, Sim.locals_of(regs)}, st,
            Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st2},
            Sim.expr_sim(val, fx, tail_s, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hokv),
            Sim.run_step(0n, fx,
              Ex.Wasm.Frame{tail_s, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}}, Sim.locals_of(regs)}, st,
              Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st2,
              Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st2},
              Sim.step_store64(fx, off, rest, labels, 1n, a32, vv, stack, Sim.locals_of(regs), st, pages, max, bytes, hmem0, hf), {==}))))
      +hmem2 = Sim.store_mem_with_mem0(st, Mm.Wasm.Mem{False{}, pages, max, bytes}, m2, hmem0)
      +hg2 = Sim.store_globals_with_mem(st, 0, m2)
      +ha2 = Sim.bytes_write8_agree(mem, bytes, a32, off, vv, pages, hp, hf, hagree)
      (Nat.add(Sim.expr_steps(addr), 1n+Nat.add(Sim.expr_steps(val), 1n)), (st2, (bytes2, (hrun, (hmem2, (hg2, ha2))))))
    case 1n+(+f) ent Ir.Bir.Stmt.store32{+addr, +off, +val}:
      %Equal.sym(Ex.Wasm.Frame, Sim.stmt_frame(ent, Ir.Bir.Stmt.store32{addr, off, val}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.store32{addr, off, val}), rest), labels, 1n, stack, Sim.locals_of(regs)},
        Sim.stmt_frame_std(ent, Ir.Bir.Stmt.store32{addr, off, val}, rest, labels, stack, regs, {==})) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max, _, st,
          Sm.Bir.Step.cont{regs, Sm.Sem.store32(mem, Sm.Sem.addr32(Sm.Sem.eval_expr(addr, regs, mem), off), Sm.Sem.eval_expr(val, regs, mem))})
      +va = Sm.Sem.eval_expr(addr, regs, mem)
      +vv = Sm.Sem.eval_expr(val, regs, mem)
      +a32 = Sd.Word.low(32n, 32n, va)
      +a64 = Sd.Word.pad(32n, 32n, a32)
      +o64 = Em.Emit.u32_to_w64(off)
      +hoka = Sim.and_l(Sim.expr_ok(addr, regs, mem, pages),
        Sim.expr_ok(val, regs, mem, pages) && Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 4n)), hok)
      +hok2 = Sim.and_r(Sim.expr_ok(addr, regs, mem, pages),
        Sim.expr_ok(val, regs, mem, pages) && Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 4n)), hok)
      +hokv = Sim.and_l(Sim.expr_ok(val, regs, mem, pages),
        Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 4n)), hok2)
      +hf = Sim.and_r(Sim.expr_ok(val, regs, mem, pages),
        Mm.Wasm.Mem.fits(pages, Word.add(80n, Mm.Wasm.Mem.wide(a64), Mm.Wasm.Mem.wide(o64)), Sd.Word.from_nat(64n, 4n)), hok2)
      +tail_s = {Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, o64}}, rest} : List<&2, Sx.Wasm.Instr>}
      +tail_v = Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val), tail_s)
      +tail_w = {Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, tail_v} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Equal.trans(List<&2, Sx.Wasm.Instr>,
        Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.store32{addr, off, val}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr),
          Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
            Sim.cat(Sx.Wasm.Instr, Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val),
              [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, o64}}]), rest)}),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr), tail_w),
        Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(addr),
          Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
            Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val),
              [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, o64}}])}, rest),
        Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
          z => Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr),
            Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, z}),
          Sim.cat(Sx.Wasm.Instr, Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, o64}}]), rest),
          tail_v,
          Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(val),
            [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, o64}}], rest)))
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.store32{addr, off, val}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr), tail_w), eassoc) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max,
          Ex.Wasm.Frame{_, labels, 1n, stack, Sim.locals_of(regs)}, st,
          Sm.Bir.Step.cont{regs, Sm.Sem.store32(mem, Sm.Sem.addr32(va, off), vv)})
      +bytes2 = Mm.Wasm.Bytes.write(4n, False{}, Word.add(64n, a64, o64), bytes, Sd.Word.low(32n, 32n, vv))
      +m2 = {Mm.Wasm.Mem{False{}, pages, max, bytes2} : Mm.Wasm.Mem}
      +st2 = Ex.Wasm.Store.with_mem(st, 0, m2)
      +hrun = Sim.run_compose_next(Sim.expr_steps(addr), 1n+Nat.add(Sim.expr_steps(val), 1n), fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(addr), tail_w), labels, 1n, stack, Sim.locals_of(regs)}, st,
        Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.locals_of(regs)}, st,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st2},
        Sim.expr_sim(addr, fx, tail_w, labels, 1n, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hoka),
        Sim.run_step(Nat.add(Sim.expr_steps(val), 1n), fx,
          Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{va}, stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{tail_v, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st2},
          Sim.step_wrap(fx, tail_v, labels, 1n, va, stack, Sim.locals_of(regs), st),
          Sim.run_compose_next(Sim.expr_steps(val), 1n, fx,
            Ex.Wasm.Frame{tail_v, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, Sim.locals_of(regs)}, st,
            Ex.Wasm.Frame{tail_s, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}}, Sim.locals_of(regs)}, st,
            Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st2},
            Sim.expr_sim(val, fx, tail_s, labels, 1n, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hokv),
            Sim.run_step(0n, fx,
              Ex.Wasm.Frame{tail_s, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, Con{Sx.Wasm.Value.i32{U32{a32}}, stack}}, Sim.locals_of(regs)}, st,
              Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st2,
              Ex.Wasm.Step.next{Ex.Wasm.Frame{rest, labels, 1n, stack, Sim.locals_of(regs)}, st2},
              Sim.step_store32(fx, off, rest, labels, 1n, a32, vv, stack, Sim.locals_of(regs), st, pages, max, bytes, hmem0, hf), {==}))))
      +hmem2 = Sim.store_mem_with_mem0(st, Mm.Wasm.Mem{False{}, pages, max, bytes}, m2, hmem0)
      +hg2 = Sim.store_globals_with_mem(st, 0, m2)
      +ha2 = Sim.bytes_write4_agree(mem, bytes, a32, off, Sd.Word.low(32n, 32n, vv), pages, hp, hf, hagree)
      (Nat.add(Sim.expr_steps(addr), 1n+Nat.add(Sim.expr_steps(val), 1n)), (st2, (bytes2, (hrun, (hmem2, (hg2, ha2))))))
    case 1n+(+f) ent Ir.Bir.Stmt.if{+cond, +yes, +no}:
      %Equal.sym(Ex.Wasm.Frame, Sim.stmt_frame(ent, Ir.Bir.Stmt.if{cond, yes, no}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.if{cond, yes, no}), rest), labels, 1n, stack, Sim.locals_of(regs)},
        Sim.stmt_frame_std(ent, Ir.Bir.Stmt.if{cond, yes, no}, rest, labels, stack, regs, {==})) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max, _, st,
          Sm.Sem.exec(~on_call, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)), yes, no), regs, mem))
      +vc = Sm.Sem.eval_expr(cond, regs, mem)
      +zc = Sd.Word.is_zero(64n, vc)
      +hokc = Sim.and_l(Sim.expr_ok(cond, regs, mem, pages),
        Sim.bool_eq(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), zc) &&
        Sim.stmt_ok(~on_call, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem, pages), hok)
      +hok2 = Sim.and_r(Sim.expr_ok(cond, regs, mem, pages),
        Sim.bool_eq(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), zc) &&
        Sim.stmt_ok(~on_call, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem, pages), hok)
      +hz = Sim.and_l(Sim.bool_eq(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), zc),
        Sim.stmt_ok(~on_call, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem, pages), hok2)
      +hokb = Sim.and_r(Sim.bool_eq(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), zc),
        Sim.stmt_ok(~on_call, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem, pages), hok2)
      +ez32 = Sim.bool_eq_true(Sd.Word.is_zero(32n, Sd.Word.low(32n, 32n, vc)), zc, hz)
      +tail_if = {Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, Sim.ast_stmt(yes), Sim.ast_stmt(no)}, rest} : List<&2, Sx.Wasm.Instr>}
      +tail_w = {Con{Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}, tail_if} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(cond),
        [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
         Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, Sim.ast_stmt(yes), Sim.ast_stmt(no)}], rest)
      +hpre = Sim.run_compose_next(Sim.expr_steps(cond), 1n, fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(cond), tail_w), labels, 1n, stack, Sim.locals_of(regs)}, st,
        Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{vc}, stack}, Sim.locals_of(regs)}, st,
        Ex.Wasm.Step.next{Ex.Wasm.Frame{tail_if, labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.locals_of(regs)}, st},
        Sim.expr_sim(cond, fx, tail_w, labels, 1n, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hokc),
        Sim.run_step(0n, fx,
          Ex.Wasm.Frame{tail_w, labels, 1n, Con{Sx.Wasm.Value.i64{vc}, stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Frame{tail_if, labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.locals_of(regs)}, st,
          Ex.Wasm.Step.next{Ex.Wasm.Frame{tail_if, labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.locals_of(regs)}, st},
          Sim.step_wrap(fx, tail_if, labels, 1n, vc, stack, Sim.locals_of(regs), st), {==}))
      +lbl = {Ex.Wasm.Label{0n, None{}, rest, List.length(&2, Sx.Wasm.Value, stack), Nil{}} : Ex.Wasm.Label}
      +res_y = Sm.Sem.exec(~on_call, f, yes, regs, mem)
      +res_n = Sm.Sem.exec(~on_call, f, no, regs, mem)
      +eif = Equal.trans(Sm.Bir.Step,
        Sm.Sem.exec(~on_call, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem),
        Sm.Sem.exec(~on_call, f, Bool.pick(Ir.Bir.Stmt, zc, no, yes), regs, mem),
        Bool.pick(Sm.Bir.Step, zc, res_n, res_y),
        Equal.cong(Ir.Bir.Stmt, Sm.Bir.Step, s2 => Sm.Sem.exec(~on_call, f, s2, regs, mem),
          Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), Bool.pick(Ir.Bir.Stmt, zc, no, yes), Sim.exec_if_pick(zc, yes, no)),
        Sim.exec_pick_comm(~on_call, f, zc, no, yes, regs, mem))
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.if{cond, yes, no}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(cond), tail_w), eassoc) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max,
          Ex.Wasm.Frame{_, labels, 1n, stack, Sim.locals_of(regs)}, st,
          Sm.Sem.exec(~on_call, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem))
      %Equal.sym(Sm.Bir.Step,
        Sm.Sem.exec(~on_call, f, Sm.Sem.exec.if(Sm.Sem.is_nonzero(vc), yes, no), regs, mem),
        Bool.pick(Sm.Bir.Step, zc, res_n, res_y), eif) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max,
          Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(cond), tail_w), labels, 1n, stack, Sim.locals_of(regs)}, st, _)
      Sim.stmt_match_prepend(Nat.add(Sim.expr_steps(cond), 1n), fx, rest, labels, stack, pages, max,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(cond), tail_w), labels, 1n, stack, Sim.locals_of(regs)},
        Ex.Wasm.Frame{tail_if, labels, 1n, Con{Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, vc)}}, stack}, Sim.locals_of(regs)},
        st, Bool.pick(Sm.Bir.Step, zc, res_n, res_y), hpre,
        Sim.stmt_if_branch(zc, fx, yes, no, rest, labels, stack, regs, mem, st, pages, max, vc, {==}, ez32, res_y, res_n,
          hf => Sim.stmt_sim.go(~on_call, f, 1n, yes, fx, Nil{}, Con{lbl, labels}, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree,
            (%hf :
              {Sim.stmt_ok(~on_call, f, Sm.Sem.exec.if(Bool.not(_), yes, no), regs, mem, pages) == True{} : Bool}; hokb)),
          ht => Sim.stmt_sim.go(~on_call, f, 1n, no, fx, Nil{}, Con{lbl, labels}, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree,
            (%ht :
              {Sim.stmt_ok(~on_call, f, Sm.Sem.exec.if(Bool.not(_), yes, no), regs, mem, pages) == True{} : Bool}; hokb))))
    case 1n+(+f) ent Ir.Bir.Stmt.ret{+val}:
      %Equal.sym(Ex.Wasm.Frame, Sim.stmt_frame(ent, Ir.Bir.Stmt.ret{val}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.ret{val}), rest), labels, 1n, stack, Sim.locals_of(regs)},
        Sim.stmt_frame_std(ent, Ir.Bir.Stmt.ret{val}, rest, labels, stack, regs, {==})) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max, _, st, Sm.Bir.Step.ret{Sm.Sem.eval_expr(val, regs, mem), mem})
      +vv = Sm.Sem.eval_expr(val, regs, mem)
      +tail = {Con{Sx.Wasm.Instr.return{}, rest} : List<&2, Sx.Wasm.Instr>}
      +eassoc = Sim.append_assoc(Sx.Wasm.Instr, Sim.ast_expr(val), [Sx.Wasm.Instr.return{}], rest)
      %Equal.sym(List<&2, Sx.Wasm.Instr>, Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.ret{val}), rest),
        Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val), tail), eassoc) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max,
          Ex.Wasm.Frame{_, labels, 1n, stack, Sim.locals_of(regs)}, st, Sm.Bir.Step.ret{vv, mem})
      +hrun = Sim.run_compose_next(Sim.expr_steps(val), 1n, fx,
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_expr(val), tail), labels, 1n, stack, Sim.locals_of(regs)}, st,
        Ex.Wasm.Frame{tail, labels, 1n, Con{Sx.Wasm.Value.i64{vv}, stack}, Sim.locals_of(regs)}, st,
        Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{vv}], st},
        Sim.expr_sim(val, fx, tail, labels, 1n, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hok),
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.results(Con{Sx.Wasm.Value.i64{vv}, stack}, 1n),
          [Sx.Wasm.Value.i64{vv}], Sim.results_one(Sx.Wasm.Value.i64{vv}, stack)) :
          {Ex.Wasm.Step.done{_, st} == Ex.Wasm.Step.done{[Sx.Wasm.Value.i64{vv}], st} : Ex.Wasm.Step};
         {==}))
      (Nat.add(Sim.expr_steps(val), 1n), (st, (bytes, (hrun, (hmem0, hagree)))))
    case 1n+(+f) ent Ir.Bir.Stmt.halt{+status}:
      %Equal.sym(Ex.Wasm.Frame, Sim.stmt_frame(ent, Ir.Bir.Stmt.halt{status}, rest, labels, stack, regs),
        Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(Ir.Bir.Stmt.halt{status}), rest), labels, 1n, stack, Sim.locals_of(regs)},
        Sim.stmt_frame_std(ent, Ir.Bir.Stmt.halt{status}, rest, labels, stack, regs, {==})) :
        Sim.StmtMatch(fx, rest, labels, stack, pages, max, _, st, Sm.Bir.Step.halt{status, mem})
      +gs2 = Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(st), 3, Sx.Wasm.Value.i32{status})
      +st2 = Ex.Wasm.Store.with_globals(st, gs2)
      +hmem2 = Equal.trans(Maybe<&2, Mm.Wasm.Mem>, Ex.Wasm.Store.mem(st2, 0), Ex.Wasm.Store.mem(st, 0),
        Some{Mm.Wasm.Mem{False{}, pages, max, bytes}},
        Sim.store_mem_with_globals(st, gs2, 0), hmem0)
      +hg2 = Sim.store_globals_with_globals(st, gs2)
      (4n, (st2, (bytes, (Sim.step_halt(fx, status, rest, labels, stack, Sim.locals_of(regs), st), (hmem2, (hg2, hagree))))))
    case 1n+(+f) ent Ir.Bir.Stmt.mem_copy{a, b, c}:
      Sim.ft(Sim.StmtMatch(fx, rest, labels, stack, pages, max,
        Sim.stmt_frame(ent, Ir.Bir.Stmt.mem_copy{a, b, c}, rest, labels, stack, regs), st,
        Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.mem_copy{a, b, c}, regs, mem)), hok)
    case 1n+(+f) ent Ir.Bir.Stmt.switch{sc, arms, cnt, fb}:
      Sim.ft(Sim.StmtMatch(fx, rest, labels, stack, pages, max,
        Sim.stmt_frame(ent, Ir.Bir.Stmt.switch{sc, arms, cnt, fb}, rest, labels, stack, regs), st,
        Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.switch{sc, arms, cnt, fb}, regs, mem)), hok)
    case 1n+(+f) ent Ir.Bir.Stmt.arm{bd, nx, dp}:
      Sim.ft(Sim.StmtMatch(fx, rest, labels, stack, pages, max,
        Sim.stmt_frame(ent, Ir.Bir.Stmt.arm{bd, nx, dp}, rest, labels, stack, regs), st,
        Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.arm{bd, nx, dp}, regs, mem)), hok)
    case 1n+(+f) ent Ir.Bir.Stmt.call{fn_idx, args, dst}:
      Sim.ft(Sim.StmtMatch(fx, rest, labels, stack, pages, max,
        Sim.stmt_frame(ent, Ir.Bir.Stmt.call{fn_idx, args, dst}, rest, labels, stack, regs), st,
        Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.call{fn_idx, args, dst}, regs, mem)), hok)
    case 1n+(+f) ent Ir.Bir.Stmt.call_ref{fr, ti, args, dst}:
      Sim.ft(Sim.StmtMatch(fx, rest, labels, stack, pages, max,
        Sim.stmt_frame(ent, Ir.Bir.Stmt.call_ref{fr, ti, args, dst}, rest, labels, stack, regs), st,
        Sm.Sem.exec(~on_call, 1n+f, Ir.Bir.Stmt.call_ref{fr, ti, args, dst}, regs, mem)), hok)

# Theorem 3: Exact multi-step Wasm.step simulation for Bir statements
# (`nop`, `seq`, `set`, `store64`, `store32`, `if`, `while`, `ret`, `halt`).
def Sim.stmt_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  fuel: Nat, s: Ir.Bir.Stmt, +fx: Ex.Wasm.Fixed, +rest: List<&2, Sx.Wasm.Instr>,
  +labels: List<&2, Ex.Wasm.Label>, +stack: List<&2, Sx.Wasm.Value>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes),
  +hok: {Sim.stmt_ok(~on_call, fuel, s, regs, mem, pages) == True{} : Bool}
) -> Sim.StmtMatch(fx, rest, labels, stack, pages, max,
       Ex.Wasm.Frame{Sim.cat(Sx.Wasm.Instr, Sim.ast_stmt(s), rest), labels, 1n, stack, Sim.locals_of(regs)}, st,
       Sm.Sem.exec(~on_call, fuel, s, regs, mem)):
  Sim.stmt_sim.go(~on_call, fuel, 1n, s, fx, rest, labels, stack, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hok)

# Theorem 4: Exact `Wasm.call.go` simulation for returning & halting Bir statements.
def Sim.CallMatch(
  +fx: Ex.Wasm.Fixed, +pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +rem: Nat, +n: Nat, +cs: List<&2, Nat>, res: Sm.Bir.Step
) -> Type:
  match res:
    case Sm.Bir.Step.ret{val, mem2}:
      &k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
        Sim.CallDone(Wm.Wasm.call.go(Nat.add(k, rem), n, fx, [f0], s0, cs), [Sx.Wasm.Value.i64{val}], s2, cs) &
        {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
        Sim.MemAgree(mem2, bytes2)
    case Sm.Bir.Step.halt{st, mem2}:
      &k:Nat -> &s2:Ex.Wasm.Store -> &bytes2:Mm.Wasm.Bytes ->
        Sim.CallDone(Wm.Wasm.call.go(Nat.add(k, rem), n, fx, [f0], s0, cs), [Sx.Wasm.Value.i64{Word.zero(64n)}], s2, cs) &
        {Ex.Wasm.Store.mem(s2, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes2}} : Maybe<&2, Mm.Wasm.Mem>} &
        {Ex.Wasm.Store.globals(s2) == Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s0), 3, Sx.Wasm.Value.i32{st}) : List<&2, Sx.Wasm.Value>} &
        Sim.MemAgree(mem2, bytes2)
    case _:
      Unit

def Sim.call_sim.of(
  +fx: Ex.Wasm.Fixed, +pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +f0: Ex.Wasm.Frame, +s0: Ex.Wasm.Store, +rem: Nat, +n: Nat, +cs: List<&2, Nat>, res: Sm.Bir.Step,
  m: Sim.StmtMatch(fx, Nil{}, Nil{}, Nil{}, pages, max, f0, s0, res)
) -> Sim.CallMatch(fx, pages, max, f0, s0, rem, n, cs, res):
  match res:
    case Sm.Bir.Step.ret{+val, _}:
      (+k, (+s2, (bytes2, (hrun, (hm, ha))))) = m
      (k, (s2, (bytes2, (Sim.run_to_call_done(k, rem, n, fx, f0, s0, cs, [Sx.Wasm.Value.i64{val}], s2, hrun), (hm, ha)))))
    case Sm.Bir.Step.halt{_, _}:
      (+k, (+s2, (bytes2, (hrun, (hm, (hg, ha)))))) = m
      (k, (s2, (bytes2, (Sim.run_to_call_done(k, rem, n, fx, f0, s0, cs, [Sx.Wasm.Value.i64{Word.zero(64n)}], s2, hrun), (hm, (hg, ha))))))
    case Sm.Bir.Step.cont{_, _}:
      Unit{}
    case Sm.Bir.Step.trap{}:
      Unit{}
    case Sm.Bir.Step.not_done{}:
      Unit{}

def Sim.call_sim(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fuel: Nat, +s: Ir.Bir.Stmt, +fx: Ex.Wasm.Fixed, +rem: Nat, +n: Nat, +cs: List<&2, Nat>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +st: Ex.Wasm.Store,
  +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes,
  +hmem0: {Ex.Wasm.Store.mem(st, 0) == Some{Mm.Wasm.Mem{False{}, pages, max, bytes}} : Maybe<&2, Mm.Wasm.Mem>},
  +hp: {Cmp.is_le(Word.cmp(64n, pages, Sim.max_pages32())) == True{} : Bool},
  +hagree: Sim.MemAgree(mem, bytes),
  +hok: {Sim.stmt_ok(~on_call, fuel, s, regs, mem, pages) == True{} : Bool}
) -> Sim.CallMatch(fx, pages, max,
       Ex.Wasm.Frame{Sim.ast_stmt(s), Nil{}, 1n, Nil{}, Sim.locals_of(regs)}, st, rem, n, cs,
       Sm.Sem.exec(~on_call, fuel, s, regs, mem)):
  m = Sim.stmt_sim(~on_call, fuel, s, fx, Nil{}, Nil{}, Nil{}, regs, mem, st, pages, max, bytes, hmem0, hp, hagree, hok)
  Sim.call_sim.of(fx, pages, max, Ex.Wasm.Frame{Sim.ast_stmt(s), Nil{}, 1n, Nil{}, Sim.locals_of(regs)}, st, rem, n, cs,
    Sm.Sem.exec(~on_call, fuel, s, regs, mem),
    (%Sim.append_nil_r(Sx.Wasm.Instr, Sim.ast_stmt(s)) :
      Sim.StmtMatch(fx, Nil{}, Nil{}, Nil{}, pages, max,
        Ex.Wasm.Frame{_, Nil{}, 1n, Nil{}, Sim.locals_of(regs)}, st,
        Sm.Sem.exec(~on_call, fuel, s, regs, mem));
     m))

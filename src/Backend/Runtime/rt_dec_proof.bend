import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/exec.bend as Ex
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../Ir/proof.bend as Bp
import ../WasmEmit/proof.bend as WEP
import ../WasmEmit/sim_proof.bend as Sim
import ../WasmEmit/call_sim_proof.bend as CSim
import ./impl.bend as Rt

# Backend.Runtime.rt_dec_proof
# ============================
#
# Operational semantics and Wasm 3.0 simulation proofs for the iterative
# non-recursive cascading `Rt.bir.rt_dec()` (1 Wasm frame forever, 0 aux stack):
#   1. `RtDP.rt_dec_null`: `v == 0` returns immediately with `mem` unchanged.
#   2. `RtDP.rt_dec_imm`: any non-pointer immediate (`(v & 7) != 0`) returns
#      immediately with `mem` unchanged.
#   3. `RtDP.rt_dec_immortal`: any heap ptr with `rc == 0` returns with `mem` unchanged.
#   4. `RtDP.rt_dec_shared`: any heap ptr with `rc >= 2` (`rc != 1` and `rc != 0`)
#      decrements `[v+0..8]` by `1 << 32` in O(1) (zero loops) leaving all other
#      memory untouched.
#   5. `RtDP.rt_dec_wasm_callee`: lifts `Rt.bir.rt_dec()` directly to Wasm 3.0
#      `CSim.FuncCallOk` via `CSim.pure_callee_from_bir_func`.

def RtDP.init_regs(v: Word(64n)) -> List<&2, Word(64n)>:
  List.append(&2, Word(64n), [v], CSim.CSim.zero_regs(8n))

def RtDP.word_and_zero_l(n: Nat, b: Word(n)) -> {Word.and(n, Word.zero(n), b) == Word.zero(n) : Word(n)}:
  match n b:
    case 0n WNil{}: {==}
    case 1n+p WCon{_, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.and(p, Word.zero(p), t), Word.zero(p),
        RtDP.word_and_zero_l(p, t))

def RtDP.is_ptr_eval_null(mem: List<&2, Word(8n)>) ->
  {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Rt.Rt.bir.is_ptr(0n), RtDP.init_regs(Word.zero(64n)), mem)) == False{} : Bool}:
  {==}

def RtDP.is_ptr_eval_imm(
  +v: Word(64n), +mem: List<&2, Word(8n)>,
  hnz: {Sd.Word.is_zero(64n, Word.and(64n, v, Rt.Rt.u64(7, 0))) == False{} : Bool}
) -> {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Rt.Rt.bir.is_ptr(0n), RtDP.init_regs(v), mem)) == False{} : Bool}:
  +rhs = Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n)))))
  Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Rt.Rt.u64(7, 0)))), rhs)),
    Sm.Sem.is_nonzero(Word.and(64n, Word.zero(64n), rhs)),
    False{},
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(b), rhs)),
      Sd.Word.is_zero(64n, Word.and(64n, v, Rt.Rt.u64(7, 0))), False{}, hnz),
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
      Word.and(64n, Word.zero(64n), rhs), Word.zero(64n), RtDP.word_and_zero_l(64n, rhs)))

# Theorem 1: `rt_dec(0)` is a 2-step no-op leaving memory unchanged.
def RtDP.rt_dec_null(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +mem: List<&2, Word(8n)>
) -> {Sm.Sem.exec(~on_call, 2n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.init_regs(Word.zero(64n)), mem) ==
      Sm.Bir.Step.cont{RtDP.init_regs(Word.zero(64n)), mem} : Sm.Bir.Step}:
  {==}

# Theorem 2: `rt_dec(v)` on any immediate (`(v & 7) != 0`) is a 2-step no-op leaving memory unchanged.
def RtDP.rt_dec_imm(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +v: Word(64n), +mem: List<&2, Word(8n)>,
  hnz: {Sd.Word.is_zero(64n, Word.and(64n, v, Rt.Rt.u64(7, 0))) == False{} : Bool}
) -> {Sm.Sem.exec(~on_call, 2n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.init_regs(v), mem) ==
      Sm.Bir.Step.cont{RtDP.init_regs(v), mem} : Sm.Bir.Step}:
  %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Rt.Rt.bir.is_ptr(0n), RtDP.init_regs(v), mem)), False{},
    RtDP.is_ptr_eval_imm(v, mem, hnz)) :
    {Sm.Sem.exec(~on_call, 1n+ef, Sm.Sem.exec.if(_,
      Ir.Bir.do([
        Ir.Bir.Stmt.set{1n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{0n}, 0}},
        Ir.Bir.Stmt.set{2n, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(32, 0)}}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Rt.Rt.u64(1, 0)}},
          Ir.Bir.do([
            Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{0n}, 4, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.get{0n}},
            Ir.Bir.Stmt.while{Ir.Bir.Expr.get{3n}, Rt.Rt.bir.rt_dec_work_body()}
          ]),
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{0n}, 0,
              Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(0, 1)}}},
            Ir.Bir.Stmt.nop{}
          }
        }
      ]),
      Ir.Bir.Stmt.nop{}), RtDP.init_regs(v), mem) == Sm.Bir.Step.cont{RtDP.init_regs(v), mem} : Sm.Bir.Step}
  {==}

def RtDP.after_hdr_regs(v: Word(64n), hdr: Word(64n), rc: Word(64n)) -> List<&2, Word(64n)>:
  Sm.Sem.reg_set(Sm.Sem.reg_set(RtDP.init_regs(v), 1n, hdr), 2n, rc)

# Theorem 3: `rt_dec(v)` on an immortal node (`rc == 0`) leaves memory unchanged in 7 steps.
def RtDP.rt_dec_immortal(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +v: Word(64n), +mem: List<&2, Word(8n)>, +hdr: Word(64n),
  hptr: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Rt.Rt.bir.is_ptr(0n), RtDP.init_regs(v), mem)) == True{} : Bool},
  hhdr: {Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)) == hdr : Word(64n)},
  hrc0: {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Rt.Rt.u64(32, 0)) == Word.zero(64n) : Word(64n)}
) -> {Sm.Sem.exec(~on_call, 7n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.init_regs(v), mem) ==
      Sm.Bir.Step.cont{RtDP.after_hdr_regs(v, hdr, Word.zero(64n)), mem} : Sm.Bir.Step}:
  %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Rt.Rt.bir.is_ptr(0n), RtDP.init_regs(v), mem)), True{}, hptr) :
    {Sm.Sem.exec(~on_call, 6n+ef, Sm.Sem.exec.if(_,
      Ir.Bir.do([
        Ir.Bir.Stmt.set{1n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{0n}, 0}},
        Ir.Bir.Stmt.set{2n, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(32, 0)}}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Rt.Rt.u64(1, 0)}},
          Ir.Bir.do([
            Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{0n}, 4, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.get{0n}},
            Ir.Bir.Stmt.while{Ir.Bir.Expr.get{3n}, Rt.Rt.bir.rt_dec_work_body()}
          ]),
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{0n}, 0,
              Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(0, 1)}}},
            Ir.Bir.Stmt.nop{}
          }
        }
      ]),
      Ir.Bir.Stmt.nop{}), RtDP.init_regs(v), mem) ==
      Sm.Bir.Step.cont{RtDP.after_hdr_regs(v, hdr, Word.zero(64n)), mem} : Sm.Bir.Step}
  %Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)), hdr, hhdr) :
    {Sm.Sem.exec(~on_call, 5n+ef,
      Ir.Bir.do([
        Ir.Bir.Stmt.set{2n, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(32, 0)}}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Rt.Rt.u64(1, 0)}},
          Ir.Bir.do([
            Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{0n}, 4, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.get{0n}},
            Ir.Bir.Stmt.while{Ir.Bir.Expr.get{3n}, Rt.Rt.bir.rt_dec_work_body()}
          ]),
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{0n}, 0,
              Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(0, 1)}}},
            Ir.Bir.Stmt.nop{}
          }
        }
      ]),
      Sm.Sem.reg_set(RtDP.init_regs(v), 1n, _), mem) ==
      Sm.Bir.Step.cont{RtDP.after_hdr_regs(v, hdr, Word.zero(64n)), mem} : Sm.Bir.Step}
  %Equal.sym(Word(64n), Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Rt.Rt.u64(32, 0)), Word.zero(64n), hrc0) :
    {Sm.Sem.exec(~on_call, 4n+ef,
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Rt.Rt.u64(1, 0)}},
        Ir.Bir.do([
          Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{0n}, 4, Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.get{0n}},
          Ir.Bir.Stmt.while{Ir.Bir.Expr.get{3n}, Rt.Rt.bir.rt_dec_work_body()}
        ]),
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{0n}, 0,
            Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(0, 1)}}},
          Ir.Bir.Stmt.nop{}
        }
      },
      RtDP.after_hdr_regs(v, hdr, _), mem) ==
      Sm.Bir.Step.cont{RtDP.after_hdr_regs(v, hdr, Word.zero(64n)), mem} : Sm.Bir.Step}
  {==}

# Theorem 4: `rt_dec(v)` on a shared node (`rc != 1` and `rc != 0`) decrements `[v+0..8]`
# by `1 << 32` in O(1) (zero loops) and leaves every other byte of memory untouched!
def RtDP.rt_dec_shared(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +v: Word(64n), +mem: List<&2, Word(8n)>, +hdr: Word(64n), +rc: Word(64n),
  hptr: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Rt.Rt.bir.is_ptr(0n), RtDP.init_regs(v), mem)) == True{} : Bool},
  hhdr: {Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)) == hdr : Word(64n)},
  hrc: {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Rt.Rt.u64(32, 0)) == rc : Word(64n)},
  hne1: {Cmp.is_eq(Word.cmp(64n, rc, Rt.Rt.u64(1, 0))) == False{} : Bool},
  hne0: {Cmp.is_eq(Word.cmp(64n, rc, Word.zero(64n))) == False{} : Bool}
) -> {Sm.Sem.exec(~on_call, 7n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.init_regs(v), mem) ==
      Sm.Bir.Step.cont{RtDP.after_hdr_regs(v, hdr, rc),
        Sm.Sem.store64(mem, Sm.Sem.addr32(v, 0), Word.sub(64n, hdr, Rt.Rt.u64(0, 1)))} : Sm.Bir.Step}:
  +mem2 = Sm.Sem.store64(mem, Sm.Sem.addr32(v, 0), Word.sub(64n, hdr, Rt.Rt.u64(0, 1)))
  %Equal.sym(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Rt.Rt.bir.is_ptr(0n), RtDP.init_regs(v), mem)), True{}, hptr) :
    {Sm.Sem.exec(~on_call, 6n+ef, Sm.Sem.exec.if(_,
      Ir.Bir.do([
        Ir.Bir.Stmt.set{1n, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{0n}, 0}},
        Ir.Bir.Stmt.set{2n, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(32, 0)}}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Rt.Rt.u64(1, 0)}},
          Ir.Bir.do([
            Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{0n}, 4, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.get{0n}},
            Ir.Bir.Stmt.while{Ir.Bir.Expr.get{3n}, Rt.Rt.bir.rt_dec_work_body()}
          ]),
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{0n}, 0,
              Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(0, 1)}}},
            Ir.Bir.Stmt.nop{}
          }
        }
      ]),
      Ir.Bir.Stmt.nop{}), RtDP.init_regs(v), mem) ==
      Sm.Bir.Step.cont{RtDP.after_hdr_regs(v, hdr, rc), mem2} : Sm.Bir.Step}
  %Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)), hdr, hhdr) :
    {Sm.Sem.exec(~on_call, 5n+ef,
      Ir.Bir.do([
        Ir.Bir.Stmt.set{2n, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(32, 0)}}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Rt.Rt.u64(1, 0)}},
          Ir.Bir.do([
            Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{0n}, 4, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.get{0n}},
            Ir.Bir.Stmt.while{Ir.Bir.Expr.get{3n}, Rt.Rt.bir.rt_dec_work_body()}
          ]),
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{0n}, 0,
              Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(0, 1)}}},
            Ir.Bir.Stmt.nop{}
          }
        }
      ]),
      Sm.Sem.reg_set(RtDP.init_regs(v), 1n, _), mem) ==
      Sm.Bir.Step.cont{RtDP.after_hdr_regs(v, hdr, rc), mem2} : Sm.Bir.Step}
  %Equal.sym(Word(64n), Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Rt.Rt.u64(32, 0)), rc, hrc) :
    {Sm.Sem.exec(~on_call, 4n+ef,
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Rt.Rt.u64(1, 0)}},
        Ir.Bir.do([
          Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{0n}, 4, Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.get{0n}},
          Ir.Bir.Stmt.while{Ir.Bir.Expr.get{3n}, Rt.Rt.bir.rt_dec_work_body()}
        ]),
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{0n}, 0,
            Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(0, 1)}}},
          Ir.Bir.Stmt.nop{}
        }
      },
      RtDP.after_hdr_regs(v, hdr, _), mem) ==
      Sm.Bir.Step.cont{RtDP.after_hdr_regs(v, hdr, rc), mem2} : Sm.Bir.Step}
  %Equal.sym(Bool, Cmp.is_eq(Word.cmp(64n, rc, Rt.Rt.u64(1, 0))), False{}, hne1) :
    {Sm.Sem.exec(~on_call, 3n+ef, Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.w64_bool(_)),
      Ir.Bir.do([
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{0n}, 4, Ir.Bir.Expr.const64{Word.zero(64n)}},
        Ir.Bir.Stmt.set{3n, Ir.Bir.Expr.get{0n}},
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{3n}, Rt.Rt.bir.rt_dec_work_body()}
      ]),
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{2n}, Ir.Bir.Expr.const64{Word.zero(64n)}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{0n}, 0,
          Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(0, 1)}}},
        Ir.Bir.Stmt.nop{}
      }),
      RtDP.after_hdr_regs(v, hdr, rc), mem) ==
      Sm.Bir.Step.cont{RtDP.after_hdr_regs(v, hdr, rc), mem2} : Sm.Bir.Step}
  %Equal.sym(Bool, Cmp.is_eq(Word.cmp(64n, rc, Word.zero(64n))), False{}, hne0) :
    {Sm.Sem.exec(~on_call, 2n+ef, Sm.Sem.exec.if(Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Bool.not(_))),
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{0n}, 0,
        Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{1n}, Ir.Bir.Expr.const64{Rt.Rt.u64(0, 1)}}},
      Ir.Bir.Stmt.nop{}),
      RtDP.after_hdr_regs(v, hdr, rc), mem) ==
      Sm.Bir.Step.cont{RtDP.after_hdr_regs(v, hdr, rc), mem2} : Sm.Bir.Step}
  {==}

def RtDP.rt_dec_ast_eq_spec() ->
  {CSim.CSim.ast_stmt(Rt.Rt.bir.rt_dec_body()) == WEP.WEP.spec_stmt(Rt.Rt.bir.rt_dec_body()) : List<&2, Sx.Wasm.Instr>}:
  CSim.CSim.ast_stmt_eq_spec(Rt.Rt.bir.rt_dec_body(), {==})

# Theorem 5: Direct Wasm 3.0 `FuncCallOk` lifting for `Rt.bir.rt_dec()` (func 4, type 3)
# via `CSim.pure_callee_from_bir_func` — ZERO manual Wasm stepping!
def RtDP.rt_dec_wasm_callee(
  +fuel: Nat, +fx: Ex.Wasm.Fixed, +tables: List<&2, Ex.Wasm.Tab>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +v: Word(64n), +mem: List<&2, Word(8n)>, +s0: Ex.Wasm.Store,
  +hs0: CSim.CSim.StoreOk<s0, mem, min_pages, max, tables>,
  +hfn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), 4) ==
         Some{Sx.Wasm.Func{3, WEP.WEP.spec_locals(8n),
           Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_stmt(Rt.Rt.bir.rt_dec_body()),
             [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])}} : Maybe<&2, Sx.Wasm.Func>},
  +hty: {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), 3) ==
         Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}]}}
           : Maybe<&2, Sx.Wasm.Functype>},
  +hok: {CSim.CSim.stmt_ok(~CSim.CSim.no_call_oracle, ~CSim.CSim.no_ref_oracle, fuel,
           Rt.Rt.bir.rt_dec_body(), RtDP.init_regs(v), mem, min_pages) == True{} : Bool}
) -> CSim.CSim.FuncCallOk<fx, tables, min_pages, max, 4, [v], s0,
       Sm.Sem.exec(~CSim.CSim.no_call_oracle, fuel, Rt.Rt.bir.rt_dec_body(), RtDP.init_regs(v), mem)>:
  +hfn_ast: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), 4) ==
             Some{Sx.Wasm.Func{3, WEP.WEP.spec_locals(8n),
               Sim.Sim.cat(Sx.Wasm.Instr, CSim.CSim.ast_stmt(Rt.Rt.bir.rt_dec_body()),
                 [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])}} : Maybe<&2, Sx.Wasm.Func>} =
    (%RtDP.rt_dec_ast_eq_spec() :
      {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), 4) ==
       Some{Sx.Wasm.Func{3, WEP.WEP.spec_locals(8n),
         Sim.Sim.cat(Sx.Wasm.Instr, _, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])}} : Maybe<&2, Sx.Wasm.Func>};
     hfn)
  %CSim.CSim.exec_eq_sem(~CSim.CSim.no_call_oracle, ~CSim.CSim.no_ref_oracle, fuel, Rt.Rt.bir.rt_dec_body(), RtDP.init_regs(v), mem, {==}) :
    CSim.CSim.FuncCallOk<fx, tables, min_pages, max, 4, [v], s0, _>
  CSim.CSim.pure_callee_from_bir_func(fuel, fx, tables, min_pages, max, 4, 3, 8n, Rt.Rt.bir.rt_dec_body(),
    [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}],
    [v], mem, s0, hs0, hfn_ast, hty, {==}, {==}, {==}, hok)

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Value/impl.bend as Vl
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em
import ./impl.bend as Lw
import ./analysis.bend as An
import ./rc.bend as Rc

# Backend.Lower.Lift
# ==================
#
# Automatic lambda-lifting and partial-application lifting pass over a
# live-pruned Bend2 Core book (`List<&2, Bk.Def>`):
#   1. Exact arity & quantity-mask peeling (`Lift.peel_sig`) through `Lam`,
#      `Prj`, `Mat` (including default catch-all arms), `Let`, `Ann`, `Rwt`,
#      and inline `App` spines headed by `Lam`/`Prj`/`Mat`.
#   2. Chunked `arity <= 8` closure environment planning, allocation, and
#      unpacking (`Lift.plan_env`, `Lift.emit_closure_alloc`,
#      `Lift.emit_unpack_env`) so 100% of closure and linked `NodeKind.pap`
#      env-block allocations hit `rt_alloc`'s O(1) `1..8` free lists.
#   3. Perceus RC closure prologue (`Lift.emit_closure_rc_prologue`) that
#      increments each unpacked captured variable by its exact `Analysis.uses`
#      count and decrements `clos_ptr` once (automatically cascading linked
#      `NodeKind.pap` blocks and preserving `rc == 1` uniqueness on last call).
#   4. Whole-book lambda & partial-application lifting (`Lift.book`) turning
#      every nested `Lam`, unapplied `Prj`/`Mat`, and partial application of a
#      known def into a top-level type-4 `(clos_ptr, arg) -> i64` closure unit
#      registered in table 0 for `EmitTable.link_with_table`.

# 1. Data Types
# -------------

type Lift.Closure is Data:
  Lift.Closure{
    name: List<&2, Word(8n)>,
    table_idx: U32,
    fn_idx: U32,
    param_q: Bk.Quan,
    env_len: Nat,
    body: Bk.Term
  }

type Lift.Result is Data:
  Lift.Result{
    defs: List<&2, Bk.Def>,
    sigs: List<&2, Lw.DefSig>,
    closures: List<&2, Lift.Closure>,
    closure_fns: List<&2, U32>
  }

type Lift.EnvPlan is Data:
  Lift.EnvPlan.inline{regs: List<&2, Nat>}
  Lift.EnvPlan.chunked{head6: List<&2, Nat>, blocks: List<&2, List<&2, Nat>>}

# 2. Chunked `arity <= 8` Closure Env Planning, Allocation, & Unpacking
# ---------------------------------------------------------------------

def Lift.split_blocks.if(
  fits: Bool,
  +all: List<&2, Nat>,
  more: Unit -> List<&2, List<&2, Nat>>
) -> List<&2, List<&2, Nat>>:
  match fits:
    case True{}:
      [all]
    case False{}:
      Con{List.take(&2, Nat, all, 7n), more(Unit{})}

def Lift.split_blocks.go(fuel: Nat, xs: List<&2, Nat>) -> List<&2, List<&2, Nat>>:
  match fuel xs:
    case 0n _:
      []
    case _ Nil{}:
      []
    case 1n+f Con{h, t}:
      +all = {Con{h, t} : List<&2, Nat>}
      Lift.split_blocks.if(Nat.is_le(List.length(&2, Nat, all), 8n), all,
        _ => Lift.split_blocks.go(f, List.drop(&2, Nat, all, 7n)))

# Split an overflow env list into linked `NodeKind.pap` blocks:
# non-final blocks carry 7 fields + 1 next-block link (`arity = 8`),
# final block carries 1..8 fields (`arity <= 8`).
def Lift.split_blocks(+xs: List<&2, Nat>) -> List<&2, List<&2, Nat>>:
  Lift.split_blocks.go(1n+List.length(&2, Nat, xs), xs)

def Lift.plan_env.if(fits: Bool, +rs: List<&2, Nat>) -> Lift.EnvPlan:
  match fits:
    case True{}:
      Lift.EnvPlan.inline{rs}
    case False{}:
      Lift.EnvPlan.chunked{List.take(&2, Nat, rs, 6n), Lift.split_blocks(List.drop(&2, Nat, rs, 6n))}

# Plan closure storage: `<= 7` captures stay inline in one `NodeKind.closure`
# node (`arity = 1 + k <= 8`); `> 7` captures place 6 in the root closure +
# 1 link pointer (`arity = 8`) pointing to a linked chain of `arity <= 8`
# `NodeKind.pap` env blocks.
def Lift.plan_env(+rs: List<&2, Nat>) -> Lift.EnvPlan:
  Lift.plan_env.if(Nat.is_le(List.length(&2, Nat, rs), 7n), rs)

def Lift.emit_pap_block(+dst: Nat, +fields: List<&2, Nat>, next_ptr: Maybe<&2, Nat>) -> Ir.Bir.Stmt:
  match next_ptr:
    case None{}:
      +ar = U32.from_nat(List.length(&2, Nat, fields))
      +hdr = Vl.Node.header(1, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), ar)
      Ir.Bir.do([
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(ar)}], dst},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
          Ir.Bir.Stmt.halt{1},
          Ir.Bir.do([
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
            Lw.Lower.store_env.go(dst, fields, 8)
          ])
        }
      ])
    case Some{np}:
      +hdr = Vl.Node.header(1, Vl.NodeKind.pap{}, Vl.NodeFlag.value(), 8)
      Ir.Bir.do([
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(8)}], dst},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
          Ir.Bir.Stmt.halt{1},
          Ir.Bir.do([
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
            Lw.Lower.store_env.go(dst, fields, 8),
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{np}}
          ])
        }
      ])

# Allocate linked `NodeKind.pap` chain from tail to head using 2 scratch regs
# (`dst` and `tmp`), leaving the head block pointer in `dst`.
def Lift.emit_pap_chain(blocks: List<&2, List<&2, Nat>>, +dst: Nat, +tmp: Nat) -> Ir.Bir.Stmt:
  match blocks:
    case Nil{}:
      Ir.Bir.Stmt.nop{}
    case Con{blk, Nil{}}:
      Lift.emit_pap_block(dst, blk, None{})
    case Con{blk, Con{b2, rest}}:
      Ir.Bir.do([
        Lift.emit_pap_chain(Con{b2, rest}, dst, tmp),
        Ir.Bir.Stmt.set{tmp, Ir.Bir.Expr.get{dst}},
        Lift.emit_pap_block(dst, blk, Some{tmp})
      ])

# Allocate a closure for `table_idx` capturing `env_regs`, guaranteeing every
# `rt_alloc` call has `1 <= arity <= 8`.
def Lift.emit_closure_alloc.plan(
  table_idx: U32,
  plan: Lift.EnvPlan,
  +next_reg: Nat
) -> Lw.LowerOut:
  match plan:
    case Lift.EnvPlan.inline{rs}:
      Lw.Lower.emit_closure_alloc(table_idx, rs, next_reg)
    case Lift.EnvPlan.chunked{head6, blocks}:
      +dst = next_reg
      +tmp = {1n+next_reg : Nat}
      +hdr = Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), 8)
      +s = Ir.Bir.do([
        Lift.emit_pap_chain(blocks, dst, tmp),
        Ir.Bir.Stmt.set{tmp, Ir.Bir.Expr.get{dst}},
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(8)}], dst},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
          Ir.Bir.Stmt.halt{1},
          Ir.Bir.do([
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lw.Lower.w64(table_idx)}},
            Lw.Lower.store_env.go(dst, head6, 16),
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 64, Ir.Bir.Expr.get{tmp}}
          ])
        }
      ])
      Lw.LowerOut{True{}, s, dst, 2n+next_reg, False{}}

def Lift.emit_closure_alloc(
  table_idx: U32,
  +env_regs: List<&2, Nat>,
  +next_reg: Nat
) -> Lw.LowerOut:
  Lift.emit_closure_alloc.plan(table_idx, Lift.plan_env(env_regs), next_reg)

def Lift.load_fields_at(+ptr_r: Nat, n: Nat, +reg: Nat, +off: U32) -> Ir.Bir.Stmt:
  match n:
    case 0n:
      Ir.Bir.Stmt.nop{}
    case 1n+m:
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.set{reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{ptr_r}, off}},
        Lift.load_fields_at(ptr_r, m, 1n+reg, U32.add(off, 8))
      }

def Lift.emit_unpack_pap_chain.if(
  fits: Bool,
  +n: Nat,
  +cur_r: Nat,
  +reg: Nat,
  more: Unit -> Ir.Bir.Stmt
) -> Ir.Bir.Stmt:
  match fits:
    case True{}:
      Lift.load_fields_at(cur_r, n, reg, 8)
    case False{}:
      Ir.Bir.do([
        Lift.load_fields_at(cur_r, 7n, reg, 8),
        Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 64}},
        more(Unit{})
      ])

def Lift.emit_unpack_pap_chain.go(fuel: Nat, rem: Nat, +cur_r: Nat, +reg: Nat) -> Ir.Bir.Stmt:
  match fuel rem:
    case 0n _:
      Ir.Bir.Stmt.nop{}
    case _ 0n:
      Ir.Bir.Stmt.nop{}
    case 1n+f 1n+p:
      +n = {1n+p : Nat}
      Lift.emit_unpack_pap_chain.if(Nat.is_le(n, 8n), n, cur_r, reg,
        _ => Lift.emit_unpack_pap_chain.go(f, Nat.sub(n, 7n), cur_r, Nat.add(7n, reg)))

def Lift.emit_unpack_env.if(fits: Bool, +env_len: Nat, +first_reg: Nat, +cur_r: Nat) -> Ir.Bir.Stmt:
  match fits:
    case True{}:
      Lw.Lower.unpack_env.go(env_len, first_reg, 16)
    case False{}:
      +rem = Nat.sub(env_len, 6n)
      Ir.Bir.do([
        Lw.Lower.unpack_env.go(6n, first_reg, 16),
        Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{0n}, 64}},
        Lift.emit_unpack_pap_chain.go(rem, rem, cur_r, Nat.add(6n, first_reg))
      ])

# Unpack `env_len` captured values from `clos_ptr` (reg 0) into contiguous
# registers `first_reg .. first_reg + env_len - 1`, traversing linked
# `NodeKind.pap` blocks via `cur_r` whenever `env_len > 7`.
def Lift.emit_unpack_env(+env_len: Nat, +first_reg: Nat, +cur_r: Nat) -> Ir.Bir.Stmt:
  Lift.emit_unpack_env.if(Nat.is_le(env_len, 7n), env_len, first_reg, cur_r)

# Perceus RC prologue for a lifted closure body:
#   - `rt_inc` each unpacked captured var `env_k` by `Analysis.uses(body, 1 + k)`
#   - `rt_dec(clos_ptr)` once (frees closure + linked `NodeKind.pap` blocks when
#     unique and decrements each `env_k` back to its exact owned use count!)
#   - `Rc.adjust_ref` on live parameter `arg` (reg 1, `Var 0`).
def Lift.emit_inc_env.go(
  rem: Nat,
  +idx: Nat,
  +reg: Nat,
  +body: Bk.Term,
  +tmp_r: Nat
) -> Ir.Bir.Stmt:
  match rem:
    case 0n:
      Ir.Bir.Stmt.nop{}
    case 1n+m:
      Ir.Bir.Stmt.seq{
        Rc.Rc.emit_inc_n(An.Analysis.uses(body, idx), reg, tmp_r),
        Lift.emit_inc_env.go(m, 1n+idx, 1n+reg, body, tmp_r)
      }

def Lift.emit_arg_rc.if(live: Bool, body: Bk.Term, tmp_r: Nat) -> Ir.Bir.Stmt:
  match live:
    case False{}:
      Ir.Bir.Stmt.nop{}
    case True{}:
      Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), 1n, tmp_r)

def Lift.emit_arg_rc(param_q: Bk.Quan, body: Bk.Term, tmp_r: Nat) -> Ir.Bir.Stmt:
  Lift.emit_arg_rc.if(Lw.Lower.is_live(param_q), body, tmp_r)

def Lift.emit_closure_rc_prologue(
  env_len: Nat,
  param_q: Bk.Quan,
  +body: Bk.Term,
  first_reg: Nat,
  +tmp_r: Nat
) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Lift.emit_inc_env.go(env_len, 1n, first_reg, body, tmp_r),
    Rc.Rc.emit_dec(0n, tmp_r),
    Lift.emit_arg_rc(param_q, body, tmp_r)
  ])

# 3. Exact Arity Peeling Through Lam / Prj / Mat / Inline App Spines
# ------------------------------------------------------------------

def Lift.is_case_head(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lam{_, _}:
      True{}
    case Bk.Term.Prj{_}:
      True{}
    case Bk.Term.Mat{_, _, _}:
      True{}
    case Bk.Term.Ann{x, _}:
      Lift.is_case_head(x)
    case _:
      False{}

def Lift.sig_drop.if(ok: Bool, ar: Nat, qm: U32, +drop_n: Nat) -> An.Analysis.SigInfo:
  match ok:
    case True{}:
      An.Analysis.SigInfo{Nat.sub(ar, drop_n), U32.shrn(qm, drop_n)}
    case False{}:
      An.Analysis.SigInfo{0n, 0}

def Lift.sig_drop(m: Maybe<&2, An.Analysis.SigInfo>, +drop_n: Nat) -> Maybe<&2, An.Analysis.SigInfo>:
  match m:
    case None{}:
      None{}
    case Some{An.Analysis.SigInfo{+ar, qm}}:
      Some{Lift.sig_drop.if(Nat.is_le(drop_n, ar), ar, qm, drop_n)}

def Lift.peel_sig.app_if(
  is_ch: Bool,
  n_args: Nat,
  peel_hd: Unit -> Maybe<&2, An.Analysis.SigInfo>
) -> Maybe<&2, An.Analysis.SigInfo>:
  match is_ch:
    case True{}:
      Lift.sig_drop(peel_hd(Unit{}), n_args)
    case False{}:
      Some{An.Analysis.SigInfo{0n, 0}}

def Lift.peel_sig.app(
  sp: Lw.Spine,
  peel_hd: Bk.Term -> Maybe<&2, An.Analysis.SigInfo>
) -> Maybe<&2, An.Analysis.SigInfo>:
  match sp:
    case Lw.Spine{+hd, args}:
      Lift.peel_sig.app_if(Lift.is_case_head(hd), List.length(&2, Lw.SpineArg, args), _ => peel_hd(hd))

def Lift.peel_sig.go(fuel: Nat, t: Bk.Term, in_mat: Bool) -> Maybe<&2, An.Analysis.SigInfo>:
  match fuel t in_mat:
    case 0n _ _:
      Some{An.Analysis.SigInfo{0n, 0}}
    case 1n+f Bk.Term.Mat{_, h, m} True{}:
      +f1 = f
      An.Analysis.sig_opt_min(Lift.peel_sig.go(f1, h, False{}), Lift.peel_sig.go(f1, m, True{}))
    case 1n+f Bk.Term.Mat{_, h, m} False{}:
      +f1 = f
      An.Analysis.sig_cons(1, An.Analysis.sig_opt_min(Lift.peel_sig.go(f1, h, False{}), Lift.peel_sig.go(f1, m, True{})))
    case 1n+_ Bk.Term.Efq{} True{}:
      None{}
    case 1n+_ Bk.Term.Efq{} False{}:
      Some{An.Analysis.SigInfo{0n, 0}}
    case 1n+f Bk.Term.Lam{_, body} True{}:
      Lift.peel_sig.go(f, body, False{})
    case 1n+f Bk.Term.Lam{q, body} False{}:
      An.Analysis.sig_cons(Lw.Lower.qbit(q), Lift.peel_sig.go(f, body, False{}))
    case 1n+f Bk.Term.Prj{h} False{}:
      An.Analysis.sig_prj(Lift.peel_sig.go(f, h, False{}))
    case 1n+f Bk.Term.Ann{x, _} False{}:
      Lift.peel_sig.go(f, x, False{})
    case 1n+f Bk.Term.Let{_, _, body} False{}:
      Lift.peel_sig.go(f, body, False{})
    case 1n+f Bk.Term.Rwt{_, _, body} False{}:
      Lift.peel_sig.go(f, body, False{})
    case 1n+f Bk.Term.App{q, fn_t, x} False{}:
      +f1 = f
      Lift.peel_sig.app(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), hd => Lift.peel_sig.go(f1, hd, False{}))
    case _ _ _:
      Some{An.Analysis.SigInfo{0n, 0}}

def Lift.peel_sig(+t: Bk.Term) -> An.Analysis.SigInfo:
  An.Analysis.peel_sig.unwrap(Lift.peel_sig.go(2n+Pg.Term.size(t), t, False{}))

def Lift.collect_sigs.one(
  k: List<&2, Word(8n)>, idx: U32, si: An.Analysis.SigInfo, rest: List<&2, Lw.DefSig>
) -> List<&2, Lw.DefSig>:
  match si:
    case An.Analysis.SigInfo{ar, qm}:
      Con{Lw.DefSig{k, idx, ar, qm}, rest}

def Lift.collect_sigs.go(ds: List<&2, Bk.Def>, +idx: U32) -> List<&2, Lw.DefSig>:
  match ds:
    case Nil{}:
      []
    case Con{Bk.Def{k, _, v, _}, rest}:
      Lift.collect_sigs.one(k, idx, Lift.peel_sig(v), Lift.collect_sigs.go(rest, U32.add(idx, 1)))

def Lift.collect_sigs(ds: List<&2, Bk.Def>, base_idx: U32) -> List<&2, Lw.DefSig>:
  Lift.collect_sigs.go(ds, base_idx)

# 4. Free-Variable Analysis, Variable Remapping, & Shifting
# ---------------------------------------------------------

def Lift.insert_nat.lt(is_lt: Bool, x: Nat, h: Nat, t: List<&2, Nat>, more: Unit -> List<&2, Nat>) -> List<&2, Nat>:
  match is_lt:
    case True{}:
      Con{x, Con{h, t}}
    case False{}:
      Con{h, more(Unit{})}

def Lift.insert_nat.eq(is_eq: Bool, +x: Nat, +h: Nat, +t: List<&2, Nat>, more: Unit -> List<&2, Nat>) -> List<&2, Nat>:
  match is_eq:
    case True{}:
      Con{h, t}
    case False{}:
      Lift.insert_nat.lt(Nat.is_lt(x, h), x, h, t, more)

def Lift.insert_nat(+x: Nat, xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      [x]
    case Con{+h, +t}:
      Lift.insert_nat.eq(Nat.is_eq(x, h), x, h, t, _ => Lift.insert_nat(x, t))

def Lift.free_vars.var(ge: Bool, i: Nat, depth: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match ge:
    case True{}:
      Lift.insert_nat(Nat.sub(i, depth), acc)
    case False{}:
      acc

def Lift.free_vars(t: Bk.Term, +depth: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case Bk.Term.Var{+i}:
      Lift.free_vars.var(Nat.is_le(depth, i), i, depth, acc)
    case Bk.Term.Ann{x, _}:
      Lift.free_vars(x, depth, acc)
    case Bk.Term.Let{Bk.Quan.Q0{}, _, f}:
      Lift.free_vars(f, 1n+depth, acc)
    case Bk.Term.Let{_, v, f}:
      Lift.free_vars(f, 1n+depth, Lift.free_vars(v, depth, acc))
    case Bk.Term.Lam{_, f}:
      Lift.free_vars(f, 1n+depth, acc)
    case Bk.Term.App{Bk.Quan.Q0{}, f, _}:
      Lift.free_vars(f, depth, acc)
    case Bk.Term.App{_, f, x}:
      Lift.free_vars(x, depth, Lift.free_vars(f, depth, acc))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, b}:
      Lift.free_vars(b, depth, acc)
    case Bk.Term.Tup{_, a, b}:
      Lift.free_vars(b, depth, Lift.free_vars(a, depth, acc))
    case Bk.Term.Prj{h}:
      Lift.free_vars(h, depth, acc)
    case Bk.Term.Mat{_, h, m}:
      Lift.free_vars(m, depth, Lift.free_vars(h, depth, acc))
    case Bk.Term.Rwt{e, _, f}:
      Lift.free_vars(f, depth, Lift.free_vars(e, depth, acc))
    case Bk.Term.Min{a, b}:
      Lift.free_vars(b, depth, Lift.free_vars(a, depth, acc))
    case _:
      acc

def Lift.index_of.if(hit: Bool, pos: Nat, more: Unit -> Nat) -> Nat:
  match hit:
    case True{}:
      pos
    case False{}:
      more(Unit{})

def Lift.index_of(+x: Nat, xs: List<&2, Nat>, +pos: Nat) -> Nat:
  match xs:
    case Nil{}:
      pos
    case Con{h, rest}:
      Lift.index_of.if(Nat.is_eq(x, h), pos, _ => Lift.index_of(x, rest, 1n+pos))

def Lift.remap.var(bound: Bool, i: Nat, +depth: Nat, fvs: List<&2, Nat>) -> Bk.Term:
  match bound:
    case True{}:
      Bk.Term.Var{i}
    case False{}:
      Bk.Term.Var{Nat.add(depth, Lift.index_of(Nat.sub(i, depth), fvs, 0n))}

def Lift.remap(t: Bk.Term, +depth: Nat, +fvs: List<&2, Nat>) -> Bk.Term:
  match t:
    case Bk.Term.Var{+i}:
      Lift.remap.var(Nat.is_lt(i, depth), i, depth, fvs)
    case Bk.Term.Ann{x, T}:
      Bk.Term.Ann{Lift.remap(x, depth, fvs), T}
    case Bk.Term.Let{Bk.Quan.Q0{}, v, f}:
      Bk.Term.Let{Bk.Quan.Q0{}, v, Lift.remap(f, 1n+depth, fvs)}
    case Bk.Term.Let{q, v, f}:
      Bk.Term.Let{q, Lift.remap(v, depth, fvs), Lift.remap(f, 1n+depth, fvs)}
    case Bk.Term.Lam{q, f}:
      Bk.Term.Lam{q, Lift.remap(f, 1n+depth, fvs)}
    case Bk.Term.App{Bk.Quan.Q0{}, f, x}:
      Bk.Term.App{Bk.Quan.Q0{}, Lift.remap(f, depth, fvs), x}
    case Bk.Term.App{q, f, x}:
      Bk.Term.App{q, Lift.remap(f, depth, fvs), Lift.remap(x, depth, fvs)}
    case Bk.Term.Tup{Bk.Quan.Q0{}, a, b}:
      Bk.Term.Tup{Bk.Quan.Q0{}, a, Lift.remap(b, depth, fvs)}
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{q, Lift.remap(a, depth, fvs), Lift.remap(b, depth, fvs)}
    case Bk.Term.Prj{h}:
      Bk.Term.Prj{Lift.remap(h, depth, fvs)}
    case Bk.Term.Mat{k, h, m}:
      Bk.Term.Mat{k, Lift.remap(h, depth, fvs), Lift.remap(m, depth, fvs)}
    case Bk.Term.Rwt{e, P, f}:
      Bk.Term.Rwt{Lift.remap(e, depth, fvs), P, Lift.remap(f, depth, fvs)}
    case Bk.Term.Min{a, b}:
      Bk.Term.Min{Lift.remap(a, depth, fvs), Lift.remap(b, depth, fvs)}
    case other:
      other

def Lift.shift.var(ge: Bool, i: Nat, amt: Nat) -> Bk.Term:
  match ge:
    case True{}:
      Bk.Term.Var{Nat.add(i, amt)}
    case False{}:
      Bk.Term.Var{i}

def Lift.shift(t: Bk.Term, +amt: Nat, +cutoff: Nat) -> Bk.Term:
  match t:
    case Bk.Term.Var{+i}:
      Lift.shift.var(Nat.is_le(cutoff, i), i, amt)
    case Bk.Term.Ann{x, T}:
      Bk.Term.Ann{Lift.shift(x, amt, cutoff), T}
    case Bk.Term.Let{Bk.Quan.Q0{}, v, f}:
      Bk.Term.Let{Bk.Quan.Q0{}, v, Lift.shift(f, amt, 1n+cutoff)}
    case Bk.Term.Let{q, v, f}:
      Bk.Term.Let{q, Lift.shift(v, amt, cutoff), Lift.shift(f, amt, 1n+cutoff)}
    case Bk.Term.Lam{q, f}:
      Bk.Term.Lam{q, Lift.shift(f, amt, 1n+cutoff)}
    case Bk.Term.App{Bk.Quan.Q0{}, f, x}:
      Bk.Term.App{Bk.Quan.Q0{}, Lift.shift(f, amt, cutoff), x}
    case Bk.Term.App{q, f, x}:
      Bk.Term.App{q, Lift.shift(f, amt, cutoff), Lift.shift(x, amt, cutoff)}
    case Bk.Term.Tup{Bk.Quan.Q0{}, a, b}:
      Bk.Term.Tup{Bk.Quan.Q0{}, a, Lift.shift(b, amt, cutoff)}
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{q, Lift.shift(a, amt, cutoff), Lift.shift(b, amt, cutoff)}
    case Bk.Term.Prj{h}:
      Bk.Term.Prj{Lift.shift(h, amt, cutoff)}
    case Bk.Term.Mat{k, h, m}:
      Bk.Term.Mat{k, Lift.shift(h, amt, cutoff), Lift.shift(m, amt, cutoff)}
    case Bk.Term.Rwt{e, P, f}:
      Bk.Term.Rwt{Lift.shift(e, amt, cutoff), P, Lift.shift(f, amt, cutoff)}
    case Bk.Term.Min{a, b}:
      Bk.Term.Min{Lift.shift(a, amt, cutoff), Lift.shift(b, amt, cutoff)}
    case other:
      other

# 5. Synthetic Closure Naming & Book Lifting Pass
# -----------------------------------------------

def Lift.u32_digits.if(done: Bool, acc: List<&2, Word(8n)>, more: Unit -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match done:
    case True{}:
      acc
    case False{}:
      more(Unit{})

def Lift.u32_digits.go(fuel: Nat, +n: U32, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match fuel:
    case 0n:
      acc
    case 1n+f:
      +d = U32.mod(n, 10)
      +q = U32.div(n, 10)
      +acc2 = {Con{Em.Emit.b(U32.add(48, d)), acc} : List<&2, Word(8n)>}
      Lift.u32_digits.if(U32.is_zero(q), acc2, _ => Lift.u32_digits.go(f, q, acc2))

# Unique synthetic name "$c<id>" for a lifted closure constructor
def Lift.clos_name(id: U32) -> List<&2, Word(8n)>:
  Con{Em.Emit.b(36), Con{Em.Emit.b(99), Lift.u32_digits.go(12n, id, [])}}

def Lift.apply_vars(fvs: List<&2, Nat>, hd: Bk.Term) -> Bk.Term:
  match fvs:
    case Nil{}:
      hd
    case Con{v, rest}:
      Lift.apply_vars(rest, Bk.Term.App{Bk.Quan.Q1{}, hd, Bk.Term.Var{v}})

def Lift.apply_spine(args: List<&2, Lw.SpineArg>, hd: Bk.Term) -> Bk.Term:
  match args:
    case Nil{}:
      hd
    case Con{Lw.SpineArg{q, x}, rest}:
      Lift.apply_spine(rest, Bk.Term.App{q, hd, x})

def Lift.q_of_zero(z: Bool) -> Bk.Quan:
  match z:
    case True{}:
      Bk.Quan.Q0{}
    case False{}:
      Bk.Quan.Q1{}

def Lift.qmask_at(qm: U32, idx: Nat) -> Bk.Quan:
  Lift.q_of_zero(U32.is_zero(U32.and(U32.shrn(qm, idx), 1)))

def Lift.pick_q(use_qm: Bool, qm: U32, pos: Nat) -> Bk.Quan:
  match use_qm:
    case True{}:
      Lift.qmask_at(qm, pos)
    case False{}:
      Bk.Quan.Q1{}

# Build `Ref{fn}(Var 1, Var 2, ..., Var k, Var 0)` with exact quantities from `qm`
def Lift.apply_env_and_arg.go(
  rem: Nat,
  hd: Bk.Term,
  +var_idx: Nat,
  +qm: U32,
  +pos: Nat,
  +use_qm: Bool
) -> Bk.Term:
  match rem:
    case 0n:
      Bk.Term.App{Lift.pick_q(use_qm, qm, pos), hd, Bk.Term.Var{0n}}
    case 1n+m:
      Lift.apply_env_and_arg.go(
        m,
        Bk.Term.App{Lift.pick_q(use_qm, qm, pos), hd, Bk.Term.Var{var_idx}},
        1n+var_idx, qm, 1n+pos, use_qm)

type Lift.St is Data:
  Lift.St{next_tidx: U32, base_fn_idx: U32, closures_rev: List<&2, Lift.Closure>}

type Lift.TermOut is Data:
  Lift.TermOut{term: Bk.Term, st: Lift.St}

def Lift.bind_out(o: Lift.TermOut, k: Bk.Term -> Lift.St -> Lift.TermOut) -> Lift.TermOut:
  match o:
    case Lift.TermOut{t, st}:
      k(t, st)

def Lift.add_closure(
  param_q: Bk.Quan,
  env_len: Nat,
  body: Bk.Term,
  st: Lift.St
) -> Lift.TermOut:
  match st:
    case Lift.St{+tidx, +base_fn, rev}:
      +nm = Lift.clos_name(tidx)
      +cl = {Lift.Closure{nm, tidx, U32.add(base_fn, tidx), param_q, env_len, body} : Lift.Closure}
      Lift.TermOut{Bk.Term.Ref{nm}, Lift.St{U32.add(tidx, 1), base_fn, Con{cl, rev}}}

def Lift.mk_pap_chain.if(
  is_last: Bool,
  k: List<&2, Word(8n)>,
  qm: U32,
  pq: Bk.Quan,
  +given: Nat,
  st: Lift.St,
  more: Lift.St -> Lift.TermOut
) -> Lift.TermOut:
  match is_last:
    case True{}:
      Lift.add_closure(pq, given, Lift.apply_env_and_arg.go(given, Bk.Term.Ref{k}, 1n, qm, 0n, True{}), st)
    case False{}:
      Lift.bind_out(more(st), next_ref => st1 =>
        Lift.add_closure(pq, given, Lift.apply_env_and_arg.go(given, next_ref, 1n, qm, 0n, False{}), st1))

# Build a chain of partial-application closures for known def `k` of arity `ar`
# applied to `given < ar` arguments. Returns `Ref{entry_clos_name}` + updated state.
def Lift.mk_pap_chain.go(
  fuel: Nat,
  +k: List<&2, Word(8n)>,
  +ar: Nat,
  +qm: U32,
  +given: Nat,
  st: Lift.St
) -> Lift.TermOut:
  match fuel:
    case 0n:
      Lift.TermOut{Bk.Term.Ref{k}, st}
    case 1n+f:
      Lift.mk_pap_chain.if(Nat.is_eq(1n+given, ar), k, qm, Lift.qmask_at(qm, given), given, st,
        s => Lift.mk_pap_chain.go(f, k, ar, qm, 1n+given, s))

type Lift.Mode is Data:
  Lift.Mode.term{t: Bk.Term, top_ar: Nat, in_mat: Bool}
  Lift.Mode.args{hd: Bk.Term, args: List<&2, Lw.SpineArg>, acc_rev: List<&2, Lw.SpineArg>, top_ar: Nat}

def Lift.rev_spine.go(xs: List<&2, Lw.SpineArg>, acc: List<&2, Lw.SpineArg>) -> List<&2, Lw.SpineArg>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      Lift.rev_spine.go(t, Con{h, acc})

def Lift.lift_args_ref.if(
  is_pap: Bool,
  k: List<&2, Word(8n)>,
  +ar: Nat,
  qm: U32,
  +m: Nat,
  lifted_args: List<&2, Lw.SpineArg>,
  st: Lift.St
) -> Lift.TermOut:
  match is_pap:
    case True{}:
      Lift.bind_out(Lift.mk_pap_chain.go(Nat.sub(ar, m), k, ar, qm, m, st), cref => st1 =>
        Lift.TermOut{Lift.apply_spine(lifted_args, cref), st1})
    case False{}:
      Lift.TermOut{Lift.apply_spine(lifted_args, Bk.Term.Ref{k}), st}

def Lift.lift_args_ref(
  found: Maybe<&2, Lw.DefSig>,
  k: List<&2, Word(8n)>,
  +m: Nat,
  lifted_args: List<&2, Lw.SpineArg>,
  st: Lift.St
) -> Lift.TermOut:
  match found:
    case None{}:
      Lift.TermOut{Lift.apply_spine(lifted_args, Bk.Term.Ref{k}), st}
    case Some{Lw.DefSig{_, _, +ar, qm}}:
      Lift.lift_args_ref.if(Nat.is_lt(m, ar), k, ar, qm, m, lifted_args, st)

def Lift.lift_args_other(
  is_ch: Bool,
  other: Bk.Term,
  lifted_args: List<&2, Lw.SpineArg>,
  top_ar: Nat,
  m: Nat,
  st: Lift.St,
  lift_term_fn: Bk.Term -> Nat -> Lift.St -> Lift.TermOut
) -> Lift.TermOut:
  match is_ch:
    case True{}:
      Lift.bind_out(lift_term_fn(other, Nat.add(top_ar, m), st), hd2 => st1 =>
        Lift.TermOut{Lift.apply_spine(lifted_args, hd2), st1})
    case False{}:
      Lift.bind_out(lift_term_fn(other, 0n, st), hd2 => st1 =>
        Lift.TermOut{Lift.apply_spine(lifted_args, hd2), st1})

def Lift.lift_args_done(
  hd: Bk.Term,
  +lifted_args: List<&2, Lw.SpineArg>,
  top_ar: Nat,
  +sigs: List<&2, Lw.DefSig>,
  st: Lift.St,
  lift_term_fn: Bk.Term -> Nat -> Lift.St -> Lift.TermOut
) -> Lift.TermOut:
  match hd:
    case Bk.Term.Ref{+k}:
      Lift.lift_args_ref(Lw.Lower.lookup_sig(sigs, k), k, List.length(&2, Lw.SpineArg, lifted_args), lifted_args, st)
    case +other:
      Lift.lift_args_other(Lift.is_case_head(other), other, lifted_args, top_ar, List.length(&2, Lw.SpineArg, lifted_args), st, lift_term_fn)

def Lift.lift_lam_val(
  q: Bk.Quan,
  +body: Bk.Term,
  st: Lift.St,
  lift_body_fn: Bk.Term -> Lift.St -> Lift.TermOut
) -> Lift.TermOut:
  +fvs = Lift.free_vars(body, 1n, [])
  +remapped = Lift.remap(body, 1n, fvs)
  Lift.bind_out(lift_body_fn(remapped, st), body2 => st1 =>
    Lift.bind_out(Lift.add_closure(q, List.length(&2, Nat, fvs), body2, st1), cref => st2 =>
      Lift.TermOut{Lift.apply_vars(fvs, cref), st2}))

def Lift.lift_ref_bare.if(is_pap: Bool, k: List<&2, Word(8n)>, +ar: Nat, qm: U32, st: Lift.St) -> Lift.TermOut:
  match is_pap:
    case True{}:
      Lift.mk_pap_chain.go(ar, k, ar, qm, 0n, st)
    case False{}:
      Lift.TermOut{Bk.Term.Ref{k}, st}

def Lift.lift_ref_bare(found: Maybe<&2, Lw.DefSig>, k: List<&2, Word(8n)>, st: Lift.St) -> Lift.TermOut:
  match found:
    case None{}:
      Lift.TermOut{Bk.Term.Ref{k}, st}
    case Some{Lw.DefSig{_, _, +ar, qm}}:
      Lift.lift_ref_bare.if(Nat.is_lt(0n, ar), k, ar, qm, st)

def Lift.lift_app_spine(
  sp: Lw.Spine,
  top_ar: Nat,
  cont: Bk.Term -> List<&2, Lw.SpineArg> -> Nat -> Lift.TermOut
) -> Lift.TermOut:
  match sp:
    case Lw.Spine{hd, args}:
      cont(hd, args, top_ar)

def Lift.lift_go(
  fuel: Nat,
  mode: Lift.Mode,
  +sigs: List<&2, Lw.DefSig>,
  st: Lift.St
) -> Lift.TermOut:
  match fuel mode:
    case 0n Lift.Mode.term{t, _, _}:
      Lift.TermOut{t, st}
    case 0n Lift.Mode.args{hd, args, acc_rev, _}:
      Lift.TermOut{Lift.apply_spine(Lift.rev_spine.go(acc_rev, args), hd), st}
    case 1n+f Lift.Mode.args{hd, Nil{}, acc_rev, top_ar}:
      +f1 = f
      Lift.lift_args_done(hd, Lift.rev_spine.go(acc_rev, []), top_ar, sigs, st,
        t2 => ar2 => s2 => Lift.lift_go(f1, Lift.Mode.term{t2, ar2, False{}}, sigs, s2))
    case 1n+f Lift.Mode.args{hd, Con{Lw.SpineArg{Bk.Quan.Q0{}, x}, rest}, acc_rev, top_ar}:
      Lift.lift_go(f, Lift.Mode.args{hd, rest, Con{Lw.SpineArg{Bk.Quan.Q0{}, x}, acc_rev}, top_ar}, sigs, st)
    case 1n+f Lift.Mode.args{hd, Con{Lw.SpineArg{q, x}, rest}, acc_rev, top_ar}:
      +f1 = f
      Lift.bind_out(Lift.lift_go(f1, Lift.Mode.term{x, 0n, False{}}, sigs, st), x2 => st1 =>
        Lift.lift_go(f1, Lift.Mode.args{hd, rest, Con{Lw.SpineArg{q, x2}, acc_rev}, top_ar}, sigs, st1))
    case 1n+f Lift.Mode.term{t, +top_ar, in_mat}:
      match t:
        case Bk.Term.Var{i}:
          Lift.TermOut{Bk.Term.Var{i}, st}
        case Bk.Term.Lab{k}:
          Lift.TermOut{Bk.Term.Lab{k}, st}
        case Bk.Term.Rfl{}:
          Lift.TermOut{Bk.Term.Rfl{}, st}
        case Bk.Term.Efq{}:
          Lift.TermOut{Bk.Term.Efq{}, st}
        case Bk.Term.Ref{+k}:
          Lift.lift_ref_bare(Lw.Lower.lookup_sig(sigs, k), k, st)
        case Bk.Term.Ann{x, T}:
          Lift.bind_out(Lift.lift_go(f, Lift.Mode.term{x, top_ar, in_mat}, sigs, st), x2 => st1 =>
            Lift.TermOut{Bk.Term.Ann{x2, T}, st1})
        case Bk.Term.Let{Bk.Quan.Q0{}, v, body}:
          Lift.bind_out(Lift.lift_go(f, Lift.Mode.term{body, top_ar, in_mat}, sigs, st), b2 => st1 =>
            Lift.TermOut{Bk.Term.Let{Bk.Quan.Q0{}, v, b2}, st1})
        case Bk.Term.Let{q, v, body}:
          +f1 = f
          Lift.bind_out(Lift.lift_go(f1, Lift.Mode.term{v, 0n, False{}}, sigs, st), v2 => st1 =>
            Lift.bind_out(Lift.lift_go(f1, Lift.Mode.term{body, top_ar, in_mat}, sigs, st1), b2 => st2 =>
              Lift.TermOut{Bk.Term.Let{q, v2, b2}, st2}))
        case Bk.Term.Rwt{e, P, body}:
          +f1 = f
          Lift.bind_out(Lift.lift_go(f1, Lift.Mode.term{e, 0n, False{}}, sigs, st), e2 => st1 =>
            Lift.bind_out(Lift.lift_go(f1, Lift.Mode.term{body, top_ar, in_mat}, sigs, st1), b2 => st2 =>
              Lift.TermOut{Bk.Term.Rwt{e2, P, b2}, st2}))
        case Bk.Term.Min{a, b}:
          +f1 = f
          Lift.bind_out(Lift.lift_go(f1, Lift.Mode.term{a, 0n, False{}}, sigs, st), a2 => st1 =>
            Lift.bind_out(Lift.lift_go(f1, Lift.Mode.term{b, 0n, False{}}, sigs, st1), b2 => st2 =>
              Lift.TermOut{Bk.Term.Min{a2, b2}, st2}))
        case Bk.Term.Tup{Bk.Quan.Q0{}, a, b}:
          Lift.bind_out(Lift.lift_go(f, Lift.Mode.term{b, 0n, False{}}, sigs, st), b2 => st1 =>
            Lift.TermOut{Bk.Term.Tup{Bk.Quan.Q0{}, a, b2}, st1})
        case Bk.Term.Tup{q, a, b}:
          +f1 = f
          Lift.bind_out(Lift.lift_go(f1, Lift.Mode.term{a, 0n, False{}}, sigs, st), a2 => st1 =>
            Lift.bind_out(Lift.lift_go(f1, Lift.Mode.term{b, 0n, False{}}, sigs, st1), b2 => st2 =>
              Lift.TermOut{Bk.Term.Tup{q, a2, b2}, st2}))
        case Bk.Term.Lam{q, body}:
          match top_ar:
            case 0n:
              Lift.lift_lam_val(q, body, st, b => s => Lift.lift_go(f, Lift.Mode.term{b, 0n, False{}}, sigs, s))
            case 1n+p:
              Lift.bind_out(Lift.lift_go(f, Lift.Mode.term{body, p, False{}}, sigs, st), b2 => st1 =>
                Lift.TermOut{Bk.Term.Lam{q, b2}, st1})
        case Bk.Term.Prj{h}:
          match top_ar:
            case 0n:
              +eta = {Bk.Term.App{Bk.Quan.Q1{}, Lift.shift(Bk.Term.Prj{h}, 1n, 0n), Bk.Term.Var{0n}} : Bk.Term}
              Lift.lift_lam_val(Bk.Quan.Q1{}, eta, st, b => s => Lift.lift_go(f, Lift.Mode.term{b, 0n, False{}}, sigs, s))
            case 1n+p:
              Lift.bind_out(Lift.lift_go(f, Lift.Mode.term{h, 2n+p, False{}}, sigs, st), h2 => st1 =>
                Lift.TermOut{Bk.Term.Prj{h2}, st1})
        case Bk.Term.Mat{k, h, m}:
          match top_ar:
            case 0n:
              +eta = {Bk.Term.App{Bk.Quan.Q1{}, Lift.shift(Bk.Term.Mat{k, h, m}, 1n, 0n), Bk.Term.Var{0n}} : Bk.Term}
              Lift.lift_lam_val(Bk.Quan.Q1{}, eta, st, b => s => Lift.lift_go(f, Lift.Mode.term{b, 0n, False{}}, sigs, s))
            case 1n+p:
              +f1 = f
              Lift.bind_out(Lift.lift_go(f1, Lift.Mode.term{h, p, False{}}, sigs, st), h2 => st1 =>
                Lift.bind_out(Lift.lift_go(f1, Lift.Mode.term{m, 1n+p, True{}}, sigs, st1), m2 => st2 =>
                  Lift.TermOut{Bk.Term.Mat{k, h2, m2}, st2}))
        case Bk.Term.App{q, fn_t, x}:
          Lift.lift_app_spine(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), top_ar,
            hd => args => ta => Lift.lift_go(f, Lift.Mode.args{hd, args, [], ta}, sigs, st))
        case other:
          Lift.TermOut{other, st}

type Lift.DefOut is Data:
  Lift.DefOut{def_out: Bk.Def, st: Lift.St}

type Lift.DefsOut is Data:
  Lift.DefsOut{defs: List<&2, Bk.Def>, st: Lift.St}

def Lift.lift_def.of(k: List<&2, Word(8n)>, T: Bk.Term, o: Bool, out: Lift.TermOut) -> Lift.DefOut:
  match out:
    case Lift.TermOut{v2, st1}:
      Lift.DefOut{Bk.Def{k, T, v2, o}, st1}

def Lift.lift_def(
  d: Bk.Def,
  +sigs: List<&2, Lw.DefSig>,
  st: Lift.St
) -> Lift.DefOut:
  match d:
    case Bk.Def{k, T, +v, o}:
      +ar = Rc.Rc.sig_arity(Lift.peel_sig(v))
      +fuel = Nat.add(8n, Nat.mul(4n, Pg.Term.size(v)))
      Lift.lift_def.of(k, T, o, Lift.lift_go(fuel, Lift.Mode.term{v, ar, False{}}, sigs, st))

def Lift.lift_defs.cons(d2: Bk.Def, rest_out: Lift.DefsOut) -> Lift.DefsOut:
  match rest_out:
    case Lift.DefsOut{rest2, st2}:
      Lift.DefsOut{Con{d2, rest2}, st2}

def Lift.lift_defs.step(
  one: Lift.DefOut,
  cont: Lift.St -> Lift.DefsOut
) -> Lift.DefsOut:
  match one:
    case Lift.DefOut{d2, st1}:
      Lift.lift_defs.cons(d2, cont(st1))

def Lift.lift_defs.go(
  ds: List<&2, Bk.Def>,
  +sigs: List<&2, Lw.DefSig>,
  st: Lift.St
) -> Lift.DefsOut:
  match ds:
    case Nil{}:
      Lift.DefsOut{[], st}
    case Con{d, rest}:
      Lift.lift_defs.step(Lift.lift_def(d, sigs, st),
        s => Lift.lift_defs.go(rest, sigs, s))

def Lift.rev_closures.go(xs: List<&2, Lift.Closure>, acc: List<&2, Lift.Closure>) -> List<&2, Lift.Closure>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      Lift.rev_closures.go(t, Con{h, acc})

def Lift.closure_fn_indices(cs: List<&2, Lift.Closure>) -> List<&2, U32>:
  match cs:
    case Nil{}:
      []
    case Con{Lift.Closure{_, _, fi, _, _, _}, rest}:
      Con{fi, Lift.closure_fn_indices(rest)}

def Lift.lookup_closure.if(hit: Bool, c: Lift.Closure, rest: Maybe<&2, Lift.Closure>) -> Maybe<&2, Lift.Closure>:
  match hit:
    case True{}:
      Some{c}
    case False{}:
      rest

def Lift.lookup_closure(cs: List<&2, Lift.Closure>, +k: List<&2, Word(8n)>) -> Maybe<&2, Lift.Closure>:
  match cs:
    case Nil{}:
      None{}
    case Con{Lift.Closure{+nm, tidx, fi, pq, el, bd}, rest}:
      Lift.lookup_closure.if(Sd.Name.is_eq(nm, k), Lift.Closure{nm, tidx, fi, pq, el, bd}, Lift.lookup_closure(rest, k))

def Lift.book.fin(
  out: Lift.DefsOut,
  sigs: List<&2, Lw.DefSig>
) -> Lift.Result:
  match out:
    case Lift.DefsOut{ds2, Lift.St{_, _, rev}}:
      +cs = Lift.rev_closures.go(rev, [])
      Lift.Result{ds2, sigs, cs, Lift.closure_fn_indices(cs)}

# Lift all nested lambdas, unapplied Prj/Mat values, and partial applications
# across `ds`, assigning lifted closures consecutive Wasm function indices
# starting at `user_base + len(ds)` and consecutive table-0 indices `0..C-1`.
def Lift.book(+ds: List<&2, Bk.Def>) -> Lift.Result:
  +sigs = Lift.collect_sigs(ds, Em.Emit.fn.user_base())
  +base_cl = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, Bk.Def, ds)))
  Lift.book.fin(Lift.lift_defs.go(ds, sigs, Lift.St{0, base_cl, []}), sigs)

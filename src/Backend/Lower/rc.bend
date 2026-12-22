import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../impl.bend as BkEnd
import ../Value/impl.bend as Vl
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em
import ../Runtime/impl.bend as Rt
import ./impl.bend as Lw
import ./analysis.bend as An

# Backend.Lower.Rc
# ================
#
# Perceus reference-counted native lowering with safe `drop_reuse` at `Prj`,
# eliminating shared-cell overwrite bugs while preserving zero RC overhead on
# linear Q1 paths and exact live-heap reclamation via iterative cascading
# `rt_dec` (1 Wasm frame forever, 0 aux stack).
#
# Owned-reference invariant:
#   - Every live variable `i` in `env` at register `r_i` enters subterm `t`
#     with exactly `Analysis.uses(t, i)` owned references in the heap.
#   - Every live function parameter is owned by the callee; every expression
#     and function returns exactly 1 owned reference.
#   - At `Prj`, `(hdr >> 32) == 1` is checked ONCE:
#       * unique (`rc == 1`): children inherit ownership (0 rt_inc, 0 rt_dec)
#         and `reuse_r = sr` is passed to the body for in-place `Tup` reuse;
#         if unconsumed at body exit (or before a self-tail jump), the shell
#         is pushed directly onto `free_list[2]` (addr 72) with 0 cascading.
#       * shared (`rc > 1` or immortal `rc == 0`): `rt_inc(ra); rt_inc(rb);
#         rt_dec(sr); reuse_r = 0` (never overwrites a shared cell!).

# 1. Perceus RC Primitives
# ------------------------

def Rc.emit_dec(+reg: Nat, +tmp_r: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.call{Em.Emit.fn.rt_dec(), [Ir.Bir.Expr.get{reg}], tmp_r}

def Rc.emit_inc(+reg: Nat, +tmp_r: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.call{Em.Emit.fn.rt_inc(), [Ir.Bir.Expr.get{reg}], tmp_r}

def Rc.emit_inc_n(n: Nat, +reg: Nat, +tmp_r: Nat) -> Ir.Bir.Stmt:
  match n:
    case 0n:
      Ir.Bir.Stmt.nop{}
    case 1n+k:
      Ir.Bir.Stmt.seq{Rc.emit_inc(reg, tmp_r), Rc.emit_inc_n(k, reg, tmp_r)}

def Rc.emit_dec_n(n: Nat, +reg: Nat, +tmp_r: Nat) -> Ir.Bir.Stmt:
  match n:
    case 0n:
      Ir.Bir.Stmt.nop{}
    case 1n+k:
      Ir.Bir.Stmt.seq{Rc.emit_dec(reg, tmp_r), Rc.emit_dec_n(k, reg, tmp_r)}

# Adjust a newly bound register holding 1 owned ref to `uses` owned refs:
#   0 -> rt_dec(reg)
#   1 -> nop (zero overhead on linear Q1 paths!)
#   k+2 -> (k+1) * rt_inc(reg)
def Rc.adjust_ref(uses: Nat, +reg: Nat, +tmp_r: Nat) -> Ir.Bir.Stmt:
  match uses:
    case 0n:
      Rc.emit_dec(reg, tmp_r)
    case 1n+0n:
      Ir.Bir.Stmt.nop{}
    case 1n+(1n+k):
      Rc.emit_inc_n(1n+k, reg, tmp_r)

# Emit branch-entry drops for outer env variables used fewer times in `branch`
# than in `other_branch`: drops `Nat.sub(Nat.max(u_this, u_other), u_this)` refs.
def Rc.drop_branch_diff.go(
  env: List<&2, Nat>,
  +idx: Nat,
  +this_t: Bk.Term,
  +other_t: Bk.Term,
  +tmp_r: Nat
) -> Ir.Bir.Stmt:
  match env:
    case Nil{}:
      Ir.Bir.Stmt.nop{}
    case Con{r, rest}:
      +u_this = An.Analysis.uses(this_t, idx)
      +u_other = An.Analysis.uses(other_t, idx)
      +diff = Nat.sub(Nat.max(u_this, u_other), u_this)
      Ir.Bir.Stmt.seq{
        Rc.emit_dec_n(diff, r, tmp_r),
        Rc.drop_branch_diff.go(rest, 1n+idx, this_t, other_t, tmp_r)
      }

# Push an unconsumed unique arity-2 `Tup` shell onto `free_list[2]` (mem[72])
# without cascading children (children already inherited ownership at `Prj`).
def Rc.emit_free_reuse_shell(+reuse_r: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.get{reuse_r},
    Ir.Bir.do([
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{reuse_r}, 8, Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lw.Lower.w64(72)}, 0}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(72)}, 0, Ir.Bir.Expr.get{reuse_r}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
    ]),
    Ir.Bir.Stmt.nop{}
  }

def Rc.emit_free_reuse_opt(reuse: Maybe<&2, Nat>) -> Ir.Bir.Stmt:
  match reuse:
    case None{}:
      Ir.Bir.Stmt.nop{}
    case Some{rr}:
      Rc.emit_free_reuse_shell(rr)

# Allocate a `Tup` cell, consuming `reuse_r` in place iff `reuse_r != 0`
# (and clearing `reuse_r = 0` so no cell can ever be reused twice!).
def Rc.emit_tup(
  reuse: Maybe<&2, Nat>,
  q: Bk.Quan,
  +reg_a: Nat,
  +reg_b: Nat,
  +next_reg: Nat
) -> Lw.LowerOut:
  match reuse:
    case None{}:
      Lw.Lower.emit_tup(None{}, q, reg_a, reg_b, next_reg)
    case Some{+rr}:
      +dst = next_reg
      +hdr = Lw.Lower.tup_header(q)
      +s = Ir.Bir.do([
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.get{rr},
          Ir.Bir.do([
            Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}},
            Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}
          ]),
          Ir.Bir.do([
            Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(2)}], dst},
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
              Ir.Bir.Stmt.halt{1},
              Ir.Bir.Stmt.nop{}
            }
          ])
        },
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}}
      ])
      Lw.LowerOut{True{}, s, dst, 1n+next_reg, False{}}

# Safe `drop_reuse` at `Prj`: validates `sr` is a non-null `NodeKind.tup`
# pointer, extracts `(ra, rb)`, checks `(hdr >> 32) == 1` ONCE, and either
# transfers ownership with `reuse_r = sr` (0 RC calls) or increments children
# + decrements `sr` with `reuse_r = 0`.
def Rc.emit_prj_setup(
  +sr: Nat,
  +ra: Nat,
  +rb: Nat,
  +reuse_r: Nat,
  +hdr_r: Nat,
  +tmp_r: Nat
) -> Ir.Bir.Stmt:
  +is_ptr = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}
  } : Ir.Bir.Expr}
  +is_tup = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{sr}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(24)}},
    Ir.Bir.Expr.const64{Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{}))}
  } : Ir.Bir.Expr}
  +body = Ir.Bir.do([
    Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
    Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}},
    Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(32)}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
      Ir.Bir.do([
        Rc.emit_inc(ra, tmp_r),
        Rc.emit_inc(rb, tmp_r),
        Rc.emit_dec(sr, tmp_r),
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
    }
  ])
  Ir.Bir.Stmt.if{
    is_ptr,
    Ir.Bir.Stmt.if{is_tup, body, Ir.Bir.Stmt.halt{2}},
    Ir.Bir.Stmt.halt{2}
  }

# 2. Perceus-RC Term Lowering
# ---------------------------

def Rc.emit_call.self(
  is_self: Bool,
  fn_idx: U32,
  +args_s: Ir.Bir.Stmt,
  +arg_regs: List<&2, Nat>,
  +ctx: Lw.LowerCtx,
  +next_reg: Nat
) -> Lw.LowerOut:
  match is_self:
    case True{}:
      +n = List.length(&2, Nat, arg_regs)
      +step_s = Ir.Bir.do([
        args_s,
        Rc.emit_free_reuse_opt(Lw.Lower.ctx_reuse(ctx)),
        Lw.Lower.assign_params.go(arg_regs, next_reg),
        Lw.Lower.copy_from_temps.go(n, next_reg, 0n),
        Ir.Bir.Stmt.set{Lw.Lower.ctx_cont(ctx), Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}
      ])
      Lw.LowerOut{True{}, step_s, Lw.Lower.ctx_res(ctx), Nat.add(next_reg, n), True{}}
    case False{}:
      +dst = next_reg
      +s = Ir.Bir.do([
        args_s,
        Ir.Bir.Stmt.call{fn_idx, Lw.Lower.regs_to_exprs(arg_regs), dst},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Stmt.nop{}
        }
      ])
      Lw.LowerOut{True{}, s, dst, 1n+next_reg, False{}}

def Rc.emit_call.ar(
  ar_ok: Bool,
  fi: U32,
  ar: Nat,
  tail_pos: Bool,
  k: List<&2, Word(8n)>,
  args_s: Ir.Bir.Stmt,
  arg_regs: List<&2, Nat>,
  +ctx: Lw.LowerCtx,
  next_reg: Nat
) -> Lw.LowerOut:
  match ar_ok:
    case False{}:
      Lw.Lower.fail(next_reg)
    case True{}:
      +is_self = tail_pos && Sd.Name.is_eq(k, Lw.Lower.ctx_self_k(ctx)) && Nat.is_eq(ar, Lw.Lower.ctx_self_ar(ctx))
      Rc.emit_call.self(is_self, fi, args_s, arg_regs, ctx, next_reg)

def Rc.emit_call.sig(
  m: Maybe<&2, Lw.DefSig>,
  tail_pos: Bool,
  k: List<&2, Word(8n)>,
  args_s: Ir.Bir.Stmt,
  +arg_regs: List<&2, Nat>,
  ctx: Lw.LowerCtx,
  next_reg: Nat
) -> Lw.LowerOut:
  match m:
    case None{}:
      Lw.Lower.fail(next_reg)
    case Some{Lw.DefSig{_, fi, +ar, _}}:
      Rc.emit_call.ar(Nat.is_eq(ar, List.length(&2, Nat, arg_regs)), fi, ar, tail_pos, k, args_s, arg_regs, ctx, next_reg)

def Rc.mat_if(
  lab_m: Maybe<&2, U32>,
  sr: Nat,
  drop_h: Ir.Bir.Stmt,
  oh: Lw.LowerOut,
  drop_m: Ir.Bir.Stmt,
  om: Lw.LowerOut,
  +next_reg: Nat
) -> Lw.LowerOut:
  match lab_m oh om:
    case Some{lid} Lw.LowerOut{True{}, sh, rh, nrh, ulh} Lw.LowerOut{True{}, sm, rm, nrm, ulm}:
      +dst = Nat.max(nrh, nrm)
      +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{sr}, Lw.Lower.imm_lab(lid)} : Ir.Bir.Expr}
      +s = {Ir.Bir.Stmt.if{
        cond,
        Ir.Bir.do([drop_h, sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}]),
        Ir.Bir.do([drop_m, sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}])
      } : Ir.Bir.Stmt}
      Lw.LowerOut{True{}, s, dst, 1n+dst, ulh || ulm}
    case _ _ _:
      Lw.Lower.fail(next_reg)

def Rc.prj_wrap_exit(reuse_r: Nat, out: Lw.LowerOut) -> Lw.LowerOut:
  match out:
    case Lw.LowerOut{ok, s, r, nr, ul}:
      Lw.LowerOut{ok, Ir.Bir.Stmt.seq{s, Rc.emit_free_reuse_shell(reuse_r)}, r, nr, ul}

type Rc.Mode is Data:
  Rc.Mode.apply{args: List<&2, Nat>, t: Bk.Term, tail: Bool}
  Rc.Mode.args{k: List<&2, Word(8n)>, args: List<&2, Lw.SpineArg>, acc_s: Ir.Bir.Stmt, acc_regs: List<&2, Nat>, tail: Bool}

def Rc.saturated_mode.if(hit: Bool, k: List<&2, Word(8n)>, args: List<&2, Lw.SpineArg>, tail: Bool) -> Maybe<&2, Rc.Mode>:
  match hit:
    case True{}:
      Some{Rc.Mode.args{k, args, Ir.Bir.Stmt.nop{}, [], tail}}
    case False{}:
      None{}

def Rc.saturated_mode(sp: Lw.Spine, sigs: List<&2, Lw.DefSig>, tail: Bool) -> Maybe<&2, Rc.Mode>:
  match sp:
    case Lw.Spine{Bk.Term.Ref{+k}, +args}:
      Rc.saturated_mode.if(
        Lw.Lower.sig_arity_matches(Lw.Lower.lookup_sig(sigs, k), List.length(&2, Lw.SpineArg, args)),
        k, args, tail)
    case _:
      None{}

def Rc.run_mode_opt(m: Maybe<&2, Rc.Mode>, cont: Rc.Mode -> Lw.LowerOut, next_reg: Nat) -> Lw.LowerOut:
  match m:
    case None{}:
      Lw.Lower.fail(next_reg)
    case Some{mode}:
      cont(mode)

def Rc.go(fuel: Nat, mode: Rc.Mode, +ctx: Lw.LowerCtx, +next_reg: Nat) -> Lw.LowerOut:
  match fuel mode:
    case 0n _:
      Lw.Lower.fail(next_reg)
    case 1n+f Rc.Mode.apply{Nil{}, t, +tail_pos}:
      match t:
        case Bk.Term.Var{i}:
          Lw.Lower.bind_var(Lw.Lower.env_get(Lw.Lower.ctx_env(ctx), i), next_reg)
        case Bk.Term.Ref{+k}:
          Rc.emit_call.sig(Lw.Lower.lookup_sig(Lw.Lower.ctx_sigs(ctx), k), tail_pos, k, Ir.Bir.Stmt.nop{}, [], ctx, next_reg)
        case Bk.Term.Lab{k}:
          Lw.Lower.bind_lab(Lw.Lower.lookup_name(Lw.Lower.ctx_labs(ctx), k), next_reg)
        case Bk.Term.Rfl{}:
          Lw.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_rfl()}, next_reg, 1n+next_reg, False{}}
        case Bk.Term.Ann{x, _}:
          Rc.go(f, Rc.Mode.apply{[], x, tail_pos}, ctx, next_reg)
        case Bk.Term.Min{a, b}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], a, False{}}, ctx_nr, next_reg), +oa =>
            Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], b, False{}}, ctx_nr, Lw.Lower.out_next(oa)), +ob =>
              Lw.Lower.emit_min(Lw.Lower.out_reg(oa), Lw.Lower.out_reg(ob), Lw.Lower.out_next(ob))))
        case Bk.Term.Rwt{e, _, f_body}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], e, False{}}, ctx_nr, next_reg), +oe =>
            Lw.Lower.rwt.wrap(Lw.Lower.out_reg(oe), Rc.go(f1, Rc.Mode.apply{[], f_body, tail_pos}, ctx, Lw.Lower.out_next(oe))))
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Lw.Lower.seq2(
            Lw.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
            _ => Rc.go(f, Rc.Mode.apply{[], f_body, tail_pos}, Lw.Lower.ctx_push(ctx, next_reg), 1n+next_reg))
        case Bk.Term.Let{_, v, +f_body}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], v, False{}}, ctx_nr, next_reg), +ov =>
            +rv = Lw.Lower.out_reg(ov)
            +tmp = Lw.Lower.out_next(ov)
            +adj = Rc.adjust_ref(An.Analysis.uses(f_body, 0n), rv, tmp)
            Lw.Lower.seq2(Lw.LowerOut{True{}, adj, rv, 1n+tmp, False{}}, _ =>
              Rc.go(f1, Rc.Mode.apply{[], f_body, tail_pos}, Lw.Lower.ctx_push(ctx, rv), 1n+tmp)))
        case Bk.Term.Tup{Bk.Quan.Q0{}, _, b}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(
            Lw.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
            +oa =>
              Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], b, False{}}, ctx_nr, Lw.Lower.out_next(oa)), +ob =>
                Rc.emit_tup(Lw.Lower.ctx_reuse(ctx), Bk.Quan.Q0{}, Lw.Lower.out_reg(oa), Lw.Lower.out_reg(ob), Lw.Lower.out_next(ob))))
        case Bk.Term.Tup{q, a, b}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], a, False{}}, ctx_nr, next_reg), +oa =>
            Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], b, False{}}, ctx_nr, Lw.Lower.out_next(oa)), +ob =>
              Rc.emit_tup(Lw.Lower.ctx_reuse(ctx), q, Lw.Lower.out_reg(oa), Lw.Lower.out_reg(ob), Lw.Lower.out_next(ob))))
        case Bk.Term.App{+q, Bk.Term.Lam{p, +body}, x}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.live_guard(Lw.Lower.lives_as(p, q), next_reg, _ =>
            Lw.Lower.by_live(Lw.Lower.is_live(q),
              _ => Lw.Lower.seq2(
                Lw.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
                _ => Rc.go(f1, Rc.Mode.apply{[], body, tail_pos}, Lw.Lower.ctx_push(ctx, next_reg), 1n+next_reg)),
              _ => Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], x, False{}}, ctx_nr, next_reg), +ox =>
                +rx = Lw.Lower.out_reg(ox)
                +tmp = Lw.Lower.out_next(ox)
                +adj = Rc.adjust_ref(An.Analysis.uses(body, 0n), rx, tmp)
                Lw.Lower.seq2(Lw.LowerOut{True{}, adj, rx, 1n+tmp, False{}}, _ =>
                  Rc.go(f1, Rc.Mode.apply{[], body, tail_pos}, Lw.Lower.ctx_push(ctx, rx), 1n+tmp)))))
        case Bk.Term.App{q, Bk.Term.Mat{k, h, m}, scrut}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.live_guard(Lw.Lower.is_live(q), next_reg, _ =>
            Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], scrut, False{}}, ctx_nr, next_reg), +os =>
              Rc.go(f1, Rc.Mode.apply{[Lw.Lower.out_reg(os)], Bk.Term.Mat{k, h, m}, tail_pos}, ctx, Lw.Lower.out_next(os))))
        case Bk.Term.App{q, Bk.Term.Prj{h}, scrut}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.live_guard(Lw.Lower.is_live(q), next_reg, _ =>
            Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], scrut, False{}}, ctx_nr, next_reg), +os =>
              Rc.go(f1, Rc.Mode.apply{[Lw.Lower.out_reg(os)], Bk.Term.Prj{h}, tail_pos}, ctx, Lw.Lower.out_next(os))))
        case Bk.Term.App{+q, +fn_t, +x}:
          +f1 = f
          Rc.run_mode_opt(
            Rc.saturated_mode(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), Lw.Lower.ctx_sigs(ctx), tail_pos),
            m => Rc.go(f1, m, ctx, next_reg),
            next_reg)
        case _:
          Lw.Lower.fail(next_reg)
    case 1n+f Rc.Mode.apply{Con{+arg_r, +rest_args}, t, +tail_pos}:
      match t:
        case Bk.Term.Lam{Bk.Quan.Q0{}, body}:
          Rc.go(f, Rc.Mode.apply{rest_args, body, tail_pos}, Lw.Lower.ctx_push(ctx, arg_r), next_reg)
        case Bk.Term.Lam{_, +body}:
          +f1 = f
          +tmp = next_reg
          +adj = Rc.adjust_ref(An.Analysis.uses(body, 0n), arg_r, tmp)
          Lw.Lower.seq2(Lw.LowerOut{True{}, adj, arg_r, 1n+tmp, False{}}, _ =>
            Rc.go(f1, Rc.Mode.apply{rest_args, body, tail_pos}, Lw.Lower.ctx_push(ctx, arg_r), 1n+tmp))
        case Bk.Term.Prj{h}:
          +f1 = f
          +ra = next_reg
          +rb = {1n+next_reg : Nat}
          +rr = {2n+next_reg : Nat}
          +hdr_r = {3n+next_reg : Nat}
          +tmp_r = {4n+next_reg : Nat}
          +setup = Rc.emit_prj_setup(arg_r, ra, rb, rr, hdr_r, tmp_r)
          +ctx_r = Lw.Lower.ctx_with_reuse(ctx, Some{rr})
          Lw.Lower.seq2(Lw.LowerOut{True{}, setup, ra, 5n+next_reg, False{}}, _ =>
            Rc.prj_wrap_exit(rr,
              Rc.go(f1, Rc.Mode.apply{Con{ra, Con{rb, rest_args}}, h, tail_pos}, ctx_r, 5n+next_reg)))
        case Bk.Term.Mat{k, +h, +rest_m}:
          +f1 = f
          +tmp_r = next_reg
          +nr1 = {1n+next_reg : Nat}
          +drop_h = Rc.drop_branch_diff.go(Lw.Lower.ctx_env(ctx), 0n, h, rest_m, tmp_r)
          +drop_m = Rc.drop_branch_diff.go(Lw.Lower.ctx_env(ctx), 0n, rest_m, h, tmp_r)
          Rc.mat_if(
            Lw.Lower.lookup_name(Lw.Lower.ctx_labs(ctx), k),
            arg_r,
            drop_h,
            Rc.go(f1, Rc.Mode.apply{rest_args, h, tail_pos}, ctx, nr1),
            drop_m,
            Rc.go(f1, Rc.Mode.apply{Con{arg_r, rest_args}, rest_m, tail_pos}, ctx, nr1),
            next_reg)
        case Bk.Term.Efq{}:
          Lw.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}}
        case Bk.Term.Ann{x, _}:
          Rc.go(f, Rc.Mode.apply{Con{arg_r, rest_args}, x, tail_pos}, ctx, next_reg)
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Lw.Lower.seq2(
            Lw.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
            _ => Rc.go(f, Rc.Mode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, Lw.Lower.ctx_push(ctx, next_reg), 1n+next_reg))
        case Bk.Term.Let{_, v, +f_body}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], v, False{}}, ctx_nr, next_reg), +ov =>
            +rv = Lw.Lower.out_reg(ov)
            +tmp = Lw.Lower.out_next(ov)
            +adj = Rc.adjust_ref(An.Analysis.uses(f_body, 0n), rv, tmp)
            Lw.Lower.seq2(Lw.LowerOut{True{}, adj, rv, 1n+tmp, False{}}, _ =>
              Rc.go(f1, Rc.Mode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, Lw.Lower.ctx_push(ctx, rv), 1n+tmp)))
        case Bk.Term.Rwt{e, _, f_body}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], e, False{}}, ctx_nr, next_reg), +oe =>
            Lw.Lower.rwt.wrap(Lw.Lower.out_reg(oe), Rc.go(f1, Rc.Mode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, ctx, Lw.Lower.out_next(oe))))
        case _:
          Lw.Lower.fail(next_reg)
    case 1n+f Rc.Mode.args{+k, args, acc_s, acc_regs, tail_pos}:
      match args:
        case Nil{}:
          Rc.emit_call.sig(Lw.Lower.lookup_sig(Lw.Lower.ctx_sigs(ctx), k), tail_pos, k, acc_s,
            Lw.Lower.rev_regs.go(acc_regs, []), ctx, next_reg)
        case Con{Lw.SpineArg{Bk.Quan.Q0{}, _}, rest}:
          +s1 = {Ir.Bir.Stmt.seq{acc_s, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}} : Ir.Bir.Stmt}
          Rc.go(f, Rc.Mode.args{k, rest, s1, Con{next_reg, acc_regs}, tail_pos}, ctx, 1n+next_reg)
        case Con{Lw.SpineArg{_, x}, +rest}:
          +f1 = f
          Lw.Lower.seq2(Rc.go(f1, Rc.Mode.apply{[], x, False{}}, Lw.Lower.arg_ctx_reuse(rest, ctx), next_reg), +ox =>
            Rc.go(f1, Rc.Mode.args{k, rest, acc_s, Con{Lw.Lower.out_reg(ox), acc_regs}, tail_pos},
              Lw.Lower.ctx_with_reuse(ctx, None{}), Lw.Lower.out_next(ox)))

def Rc.param_regs.go(n: Nat, +cur: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      []
    case 1n+m:
      Con{cur, Rc.param_regs.go(m, 1n+cur)}

def Rc.term_apply(+t: Bk.Term, args: List<&2, Nat>, ctx: Lw.LowerCtx, next_reg: Nat, tail_pos: Bool) -> Lw.LowerOut:
  Rc.go(Nat.add(4n, Nat.mul(4n, Pg.Term.size(t))), Rc.Mode.apply{args, t, tail_pos}, ctx, next_reg)

def Rc.def_to_unit.fin(
  +ar: Nat, cont_r: Nat, res_r: Nat,
  id: U32, body_hash: Word(64n), origin: U32, out: Lw.LowerOut
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match out:
    case Lw.LowerOut{False{}, _, _, _, _}:
      None{}
    case Lw.LowerOut{True{}, s, out_r, nr, ul}:
      +full = Lw.Lower.wrap_body(ul, cont_r, res_r, s, out_r)
      +fn = {Ir.Bir.Func{ar, Nat.sub(nr, ar), full, origin} : Ir.Bir.Func}
      Some{Em.Emit.unit(id, body_hash, [], fn)}

def Rc.def_to_unit.sig(
  k: List<&2, Word(8n)>,
  v: Bk.Term,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  id: U32,
  body_hash: Word(64n),
  origin: U32,
  si: An.Analysis.SigInfo
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match si:
    case An.Analysis.SigInfo{+ar, _}:
      +cont_r = ar
      +res_r = {1n+ar : Nat}
      +ctx = {Lw.LowerCtx{k, ar, cont_r, res_r, sigs, labs, [], None{}, None{}} : Lw.LowerCtx}
      Rc.def_to_unit.fin(ar, cont_r, res_r, id, body_hash, origin,
        Rc.term_apply(v, Rc.param_regs.go(ar, 0n), ctx, 2n+ar, True{}))

def Rc.def_to_unit(
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  d: Bk.Def,
  id: U32,
  body_hash: Word(64n),
  origin: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match d:
    case Bk.Def{k, _, +v, _}:
      Rc.def_to_unit.sig(k, v, sigs, labs, id, body_hash, origin, An.Analysis.peel_sig(v))

def Rc.sig_arity(si: An.Analysis.SigInfo) -> Nat:
  match si:
    case An.Analysis.SigInfo{ar, _}:
      ar

def Rc.book.go(
  ds: List<&2, Bk.Def>,
  +sigs: List<&2, Lw.DefSig>,
  +labs: List<&2, Lw.NameEntry>,
  +next_id: U32
) -> Lw.LowerBookOut:
  match ds:
    case Nil{}:
      Lw.LowerBookOut{[], [], [], 0n, True{}}
    case Con{Bk.Def{+k, T, +v, o}, rest}:
      +ar = Rc.sig_arity(An.Analysis.peel_sig(v))
      +mu = Rc.def_to_unit(sigs, labs, Bk.Def{k, T, v, o}, next_id, Word.zero(64n), next_id)
      Lw.Lower.book.cons(k, ar, mu, Rc.book.go(rest, sigs, labs, U32.add(next_id, 1)))

def Rc.book(+ds: List<&2, Bk.Def>) -> Lw.LowerBookOut:
  Rc.book.go(ds, An.Analysis.collect_sigs(ds, Em.Emit.fn.user_base()), Lw.Lower.build_labs(ds), 0)

def Rc.immortal_tup_hdr() -> Word(64n):
  Vl.Node.header(0, Vl.NodeKind.tup{}, Vl.NodeFlag.value(), 2)

# Write an immortal (rc == 0) Q1 Tup node at constant/computed address `addr_e`.
def Rc.emit_write_imm_tup(+addr_e: Ir.Bir.Expr, a_e: Ir.Bir.Expr, b_e: Ir.Bir.Expr) -> Ir.Bir.Stmt:
  +hdr = Rc.immortal_tup_hdr()
  Ir.Bir.do([
    Ir.Bir.Stmt.store64{addr_e, 0, Ir.Bir.Expr.const64{hdr}},
    Ir.Bir.Stmt.store64{addr_e, 8, a_e},
    Ir.Bir.Stmt.store64{addr_e, 16, b_e}
  ])

# Write an immortal WCon{bit_e, tail_e} constructor (3 Tups = 72 bytes) at `addr_r`.
def Rc.emit_write_imm_wcon(+addr_r: Nat, bit_e: Ir.Bir.Expr, tail_e: Ir.Bir.Expr) -> Ir.Bir.Stmt:
  +p1 = {Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{addr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(24)}} : Ir.Bir.Expr}
  +p2 = {Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{addr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(48)}} : Ir.Bir.Expr}
  Ir.Bir.do([
    Rc.emit_write_imm_tup(Ir.Bir.Expr.get{addr_r}, Lw.Lower.imm_lab(Lw.Lower.lab.wcon()), p1),
    Rc.emit_write_imm_tup(p1, bit_e, p2),
    Rc.emit_write_imm_tup(p2, tail_e, Lw.Lower.imm_lab(Lw.Lower.lab.unit()))
  ])

# One-time initialization of the shared immortal Word(0..8) DAG in unused page 0:
#   [256..280]    : False{}
#   [280..304]    : True{}
#   [304..328]    : WNil{}
#   [328..352]    : Nil{}
#   [512..520]    : initialized flag (1 once built)
#   [4096..22384] : Word(1..7) shared DAG (254 WCon nodes x 72 B)
#   [32768..65536): Word(8) table at 32768 + (byte << 7) (256 x 128 B stride)
# Uses 7 scratch regs starting at tmp_base.
def Rc.emit_init_word_dag(+tmp_base: Nat) -> Ir.Bir.Stmt:
  +lvl_r = tmp_base
  +cnt_r = {1n+tmp_base : Nat}
  +prev_r = {2n+tmp_base : Nat}
  +cur_r = {3n+tmp_base : Nat}
  +v_r = {4n+tmp_base : Nat}
  +addr_r = {5n+tmp_base : Nat}
  +bit_r = {6n+tmp_base : Nat}
  +pick_bit = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
    Ir.Bir.Stmt.set{bit_r, Ir.Bir.Expr.const64{Lw.Lower.w64(280)}},
    Ir.Bir.Stmt.set{bit_r, Ir.Bir.Expr.const64{Lw.Lower.w64(256)}}
  } : Ir.Bir.Stmt}
  +tail_expr = {Ir.Bir.Expr.op{Ir.Bir.Op.add{},
    Ir.Bir.Expr.get{prev_r},
    Ir.Bir.Expr.op{Ir.Bir.Op.mul{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(72)}}} : Ir.Bir.Expr}
  +init_levels_1_7 = Ir.Bir.do([
    Ir.Bir.Stmt.set{lvl_r, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
    Ir.Bir.Stmt.set{cnt_r, Ir.Bir.Expr.const64{Lw.Lower.w64(2)}},
    Ir.Bir.Stmt.set{prev_r, Ir.Bir.Expr.const64{Lw.Lower.w64(304)}},
    Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.const64{Lw.Lower.w64(4096)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, Ir.Bir.Expr.get{lvl_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{v_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
        Ir.Bir.Stmt.while{
          Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.get{cnt_r}},
          Ir.Bir.do([
            Ir.Bir.Stmt.set{addr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
              Ir.Bir.Expr.get{cur_r},
              Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(72)}}}},
            pick_bit,
            Rc.emit_write_imm_wcon(addr_r, Ir.Bir.Expr.get{bit_r}, tail_expr),
            Ir.Bir.Stmt.set{v_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}}
          ])
        },
        Ir.Bir.Stmt.set{prev_r, Ir.Bir.Expr.get{cur_r}},
        Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
          Ir.Bir.Expr.get{cur_r},
          Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{cnt_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(72)}}}},
        Ir.Bir.Stmt.set{cnt_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{cnt_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
        Ir.Bir.Stmt.set{lvl_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{lvl_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}}
      ])
    }
  ])
  +init_level_8 = Ir.Bir.do([
    Ir.Bir.Stmt.set{v_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(256)}},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{addr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
          Ir.Bir.Expr.const64{Lw.Lower.w64(32768)},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}}},
        pick_bit,
        Rc.emit_write_imm_wcon(addr_r, Ir.Bir.Expr.get{bit_r}, tail_expr),
        Ir.Bir.Stmt.set{v_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}}
      ])
    }
  ])
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lw.Lower.w64(512)}, 0}},
    Ir.Bir.do([
      Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lw.Lower.w64(256)}, Lw.Lower.imm_lab(Lw.Lower.lab.false()), Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
      Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lw.Lower.w64(280)}, Lw.Lower.imm_lab(Lw.Lower.lab.true()), Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
      Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lw.Lower.w64(304)}, Lw.Lower.imm_lab(Lw.Lower.lab.wnil()), Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
      Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lw.Lower.w64(328)}, Lw.Lower.imm_lab(Lw.Lower.lab.nil()), Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
      init_levels_1_7,
      init_level_8,
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(512)}, 0, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}
    ]),
    Ir.Bir.Stmt.nop{}
  }

# Fast host byte-list decoder using the immortal Word(8) table in page 0:
# O(1) word lookup (`32768 + (b << 7)`), allocating only 3 Con Tups per byte
# (12x less memory & 12x fewer rt_alloc calls than per-bit allocation).
def Rc.emit_decode_bytes_fast(+ptr_r: Nat, +len_r: Nat, +dst_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +i_r = tmp_base
  +byte_r = {1n+tmp_base : Nat}
  +word_r = {2n+tmp_base : Nat}
  +t1_r = {3n+tmp_base : Nat}
  +t2_r = {4n+tmp_base : Nat}
  +read_byte = Ir.Bir.do([
    Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{i_r}}},
    Ir.Bir.Stmt.set{t2_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(2)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(2)}}},
    Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.load32{Ir.Bir.Expr.get{t2_r}, 0},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lw.Lower.w64(3)}}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(255)}}}
  ])
  Ir.Bir.do([
    Rc.emit_init_word_dag(tmp_base),
    Ir.Bir.Stmt.set{dst_r, Ir.Bir.Expr.const64{Lw.Lower.w64(328)}},
    Ir.Bir.Stmt.set{i_r, Ir.Bir.Expr.get{len_r}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{i_r},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{i_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{i_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
        read_byte,
        Ir.Bir.Stmt.set{word_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
          Ir.Bir.Expr.const64{Lw.Lower.w64(32768)},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{byte_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}}},
        Lw.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lw.Lower.imm_lab(Lw.Lower.lab.unit()), t1_r),
        Lw.Lower.emit_alloc_tup(Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.get{t1_r}, t2_r),
        Lw.Lower.emit_alloc_tup(Lw.Lower.imm_lab(Lw.Lower.lab.con()), Ir.Bir.Expr.get{t2_r}, dst_r)
      ])
    }
  ])

# Fast host byte-list encoder: O(1) reverse lookup `(word_r - 32768) >> 7` for
# immortal table words, falling back to full 8-bit `decode_word` for dynamic words.
def Rc.emit_encode_bytes_fast(+val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +cur_r = tmp_base
  +tag_r = {1n+tmp_base : Nat}
  +fs_r = {2n+tmp_base : Nat}
  +word_r = {3n+tmp_base : Nat}
  +byte_r = {4n+tmp_base : Nat}
  +bit_k_r = {5n+tmp_base : Nat}
  +idx_r = {6n+tmp_base : Nat}
  +bit_r = {7n+tmp_base : Nat}
  +done_r = {8n+tmp_base : Nat}
  +count_pass = Ir.Bir.do([
    Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.get{val_r}},
    Ir.Bir.Stmt.set{done_r, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{done_r},
      Ir.Bir.do([
        Lw.Lower.emit_check_tup(cur_r),
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 8}},
        Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 16}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lw.Lower.imm_lab(Lw.Lower.lab.nil())},
          Ir.Bir.do([
            Lw.Lower.emit_expect_eq(Ir.Bir.Expr.get{fs_r}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
            Ir.Bir.Stmt.set{done_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
          ]),
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lw.Lower.imm_lab(Lw.Lower.lab.con())},
            Ir.Bir.do([
              Lw.Lower.emit_check_tup(fs_r),
              Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}},
              Lw.Lower.emit_check_tup(fs_r),
              Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
              Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
              Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}}
            ]),
            Ir.Bir.Stmt.halt{2}
          }
        }
      ])
    }
  ])
  +alloc_buf = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_len_r}},
    Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.do([
      Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(3)}}},
      Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.get{tag_r}], out_ptr_r},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_ptr_r}},
        Ir.Bir.Stmt.halt{1},
        Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}}}
      }
    ])
  } : Ir.Bir.Stmt}
  +decode_word_slow = Ir.Bir.do([
    Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{bit_k_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}},
      Ir.Bir.do([
        Lw.Lower.emit_check_tup(word_r),
        Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 8}, Lw.Lower.imm_lab(Lw.Lower.lab.wcon())),
        Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 16}},
        Lw.Lower.emit_check_tup(fs_r),
        Ir.Bir.Stmt.set{bit_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
        Lw.Lower.emit_check_tup(bit_r),
        Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{bit_r}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{bit_r}, 8}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lw.Lower.imm_lab(Lw.Lower.lab.true())},
          Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
            Ir.Bir.Expr.get{byte_r},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}, Ir.Bir.Expr.get{bit_k_r}}}},
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lw.Lower.imm_lab(Lw.Lower.lab.false())},
            Ir.Bir.Stmt.nop{},
            Ir.Bir.Stmt.halt{2}
          }
        },
        Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}},
        Lw.Lower.emit_check_tup(fs_r),
        Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit())),
        Ir.Bir.Stmt.set{word_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
        Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{bit_k_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}}
      ])
    },
    Lw.Lower.emit_check_tup(word_r),
    Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 8}, Lw.Lower.imm_lab(Lw.Lower.lab.wnil())),
    Lw.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 16}, Lw.Lower.imm_lab(Lw.Lower.lab.unit()))
  ])
  +is_tbl_word = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.op{Ir.Bir.Op.ge_u{}, Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(32768)}},
      Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(65536)}}},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(127)}}}
  } : Ir.Bir.Expr}
  +decode_word = {Ir.Bir.Stmt.if{
    is_tbl_word,
    Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
      Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(32768)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}},
    decode_word_slow
  } : Ir.Bir.Stmt}
  +store_byte = Ir.Bir.do([
    Ir.Bir.Stmt.set{bit_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.get{idx_r}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(2)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(2)}}},
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{idx_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(3)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{tag_r}},
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{bit_r}, 0, Ir.Bir.Expr.get{byte_r}},
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{bit_r}, 0,
        Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.load32{Ir.Bir.Expr.get{bit_r}, 0},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
            Ir.Bir.Expr.get{byte_r},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{tag_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(3)}}}}}
    }
  ])
  +write_pass = Ir.Bir.do([
    Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.get{val_r}},
    Ir.Bir.Stmt.set{idx_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{idx_r}, Ir.Bir.Expr.get{out_len_r}},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 16}},
        Ir.Bir.Stmt.set{word_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
        Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}},
        Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
        decode_word,
        store_byte,
        Ir.Bir.Stmt.set{idx_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{idx_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}}
      ])
    }
  ])
  Ir.Bir.do([
    count_pass,
    alloc_buf,
    write_pass,
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}
  ])

# Entry wrapper with fast immortal Word(8) table codec + post-encode `rt_dec(res)`.
def Rc.entry_wrapper.body(ok: Bool, +fn_idx: U32) -> BkEnd.CompiledUnit:
  match ok:
    case False{}:
      Em.Emit.unit(0, Word.zero(64n), [fn_idx], Ir.Bir.Func{2n, 0n, Ir.Bir.Stmt.halt{2}, 0})
    case True{}:
      # params: 0=ptr, 1=len; locals: 2=arg, 3=res, 4=out_ptr, 5=out_len, 6..14=scratch
      +body = Ir.Bir.do([
        Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n),
        Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([
            Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n),
            Rc.emit_dec(3n, 6n)
          ])
        },
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
      Em.Emit.unit(0, Word.zero(64n), [fn_idx], Ir.Bir.Func{2n, 13n, body, 0})

def Rc.entry_wrapper(main_sig: Lw.DefSig) -> BkEnd.CompiledUnit:
  match main_sig:
    case Lw.DefSig{_, fn_idx, ar, qm}:
      Rc.entry_wrapper.body(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx)

# Standard runtime function names for Wasm name section / flamegraphs
def Rc.rt_names() -> List<&2, List<&2, Word(8n)>>:
  [
    Em.Emit.name.alloc(),
    Em.Emit.name.run(),
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(97), Em.Emit.b(108), Em.Emit.b(108), Em.Emit.b(111), Em.Emit.b(99)],
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(105), Em.Emit.b(110), Em.Emit.b(99)],
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(100), Em.Emit.b(101), Em.Emit.b(99)],
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(114), Em.Emit.b(101), Em.Emit.b(117), Em.Emit.b(115), Em.Emit.b(101)],
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(118), Em.Emit.b(49), Em.Emit.b(50), Em.Emit.b(56), Em.Emit.b(95), Em.Emit.b(101), Em.Emit.b(113)],
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(104), Em.Emit.b(97), Em.Emit.b(115), Em.Emit.b(104), Em.Emit.b(54), Em.Emit.b(52)]
  ]

def Rc.sig_is_main_bytes(m: Maybe<&2, Lw.DefSig>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Lw.DefSig{_, _, ar, qm}}:
      Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1)

def Rc.link_slice1.of(
  lo: Lw.LowerBookOut,
  msig: Maybe<&2, Lw.DefSig>
) -> Maybe<&2, List<&2, Word(8n)>>:
  match lo msig:
    case Lw.LowerBookOut{+us, ts, nms, ma, True{}} Some{+sig}:
      +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
      +us2 = List.append(&2, BkEnd.CompiledUnit, us, [Rc.entry_wrapper(sig)])
      +ts2 = List.append(&2, U32, ts, [4])
      +nms2 = List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])
      Some{Em.Emit.link(
        Nat.max(3n, ma),
        2,
        List.append(&2, U32, Rt.Rt.type_indices(), ts2),
        Rt.Rt.bodies(entry_fn),
        us2,
        List.append(&2, List<&2, Word(8n)>, Rc.rt_names(), nms2)
      )}
    case _ _:
      None{}

def Rc.compile_slice1.if(ok: Bool, +ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ok:
    case False{}:
      None{}
    case True{}:
      +msig = Lw.Lower.lookup_sig(An.Analysis.collect_sigs(ds, Em.Emit.fn.user_base()), Pg.Program.name.main())
      Rc.link_slice1.of(Rc.book(ds), msig)

# Compile a Slice 1 book (first-order shallow direct calls + self-tail loops,
# bytes-to-bytes `main`) via live-pruning + Perceus RC + safe `drop_reuse`.
def Rc.compile_slice1(ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  +live_ds = An.Analysis.prune_live(ds)
  +msig = Lw.Lower.lookup_sig(An.Analysis.collect_sigs(live_ds, Em.Emit.fn.user_base()), Pg.Program.name.main())
  Rc.compile_slice1.if(An.Analysis.is_slice1_book(live_ds) && Rc.sig_is_main_bytes(msig), live_ds)

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../impl.bend as BkEnd
import ../Value/impl.bend as Vl
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/table.bend as ET
import ../Runtime/impl.bend as Rt
import ./impl.bend as Lw
import ./analysis.bend as An
import ./rc.bend as Rc
import ./lift.bend as Lf

# Backend.Lower.BumpStack
# =======================
#
# Option D `br_table_bump_stack` + TRMC + Perceus-RC + Lambda-Lifted Slice 2
# native Wasm 3.0 compiler:
#   1. TRMC detector & destination-pointer hole-patching loop compiler for
#      constructor-context self-recursion (`Con{x, f(rest)}`, `Succ{f(n)}`,
#      `WCon{b, f(w)}`, etc.) executing in O(1) Wasm stack frames.
#   2. Extended Perceus-RC direct/self-loop/TRMC lowerer supporting lifted
#      chunked `arity <= 8` closures, `call_ref` open higher-order calls,
#      over-applications, and inline case-tree `App` redexes.
#   3. Option D `br_table_bump_stack` SCC compiler compiling non-tail recursive
#      defs, mutual recursion SCCs, and deep `> 10` chains into a single Wasm
#      function (`Bir.Stmt.while` + `Bir.Stmt.switch` + linked 4KB linear-memory
#      continuation bump stack) -> 1 Wasm frame forever (`<= 16 = Program.frames()`).
#   4. Whole-book `Bump.compile_slice2` pipeline combining `Analysis.prune_live`,
#      `Lift.book`, `Analysis.plan_book`, TRMC, Perceus RC, `br_table_bump_stack`,
#      and `EmitTable.link_with_table`.

# 1. TRMC Detection (Tail Recursion Modulo Constructor)
# -----------------------------------------------------

def Bump.is_trivial(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Var{_}:
      True{}
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Ann{x, _}:
      Bump.is_trivial(x)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, b}:
      Bump.is_trivial(b)
    case Bk.Term.Tup{_, a, b}:
      Bump.is_trivial(a) && Bump.is_trivial(b)
    case _:
      False{}

def Bump.is_self_call(+k: List<&2, Word(8n)>, +ar: Nat, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{r}:
      Sd.Name.is_eq(r, k) && Nat.is_eq(ar, 0n)
    case Bk.Term.App{q, f, x}:
      An.Analysis.is_self_tail_spine(k, ar, Lw.Lower.spine(Bk.Term.App{q, f, x}))
    case Bk.Term.Ann{x, _}:
      Bump.is_self_call(k, ar, x)
    case _:
      False{}

# True iff `t` is a right-nested Tup constructor context around a single
# saturated self-call `k(args)` with no other live refs to `k` and only
# trivial siblings to the right of the hole.
def Bump.is_trmc_expr(+k: List<&2, Word(8n)>, +ar: Nat, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ann{x, _}:
      Bump.is_trmc_expr(k, ar, x)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, b}:
      Bump.is_trmc_expr(k, ar, b)
    case Bk.Term.Tup{_, +a, +b}:
      (An.Analysis.no_ref(k, a) && Bump.is_trmc_expr(k, ar, b)) ||
        (Bump.is_trmc_expr(k, ar, a) && Bump.is_trivial(b) && An.Analysis.no_ref(k, b))
    case other:
      Bump.is_self_call(k, ar, other)

def Bump.is_trmc_only.app_hd(
  +k: List<&2, Word(8n)>,
  +ar: Nat,
  sp: Lw.Spine,
  check_hd: Bk.Term -> Bool
) -> Bool:
  match sp:
    case Lw.Spine{+hd, +args}:
      (An.Analysis.is_self_tail_spine(k, ar, Lw.Spine{hd, args})) ||
        (Lf.Lift.is_case_head(hd) && An.Analysis.args_no_ref(k, args) && check_hd(hd)) ||
        (An.Analysis.no_ref(k, hd) && An.Analysis.args_no_ref(k, args))

def Bump.is_trmc_only.go(fuel: Nat, t: Bk.Term, +k: List<&2, Word(8n)>, +ar: Nat) -> Bool:
  match fuel t:
    case 0n _:
      False{}
    case 1n+f Bk.Term.Lam{_, body}:
      Bump.is_trmc_only.go(f, body, k, ar)
    case 1n+f Bk.Term.Prj{h}:
      Bump.is_trmc_only.go(f, h, k, ar)
    case 1n+f Bk.Term.Mat{_, h, m}:
      +f1 = f
      Bump.is_trmc_only.go(f1, h, k, ar) && Bump.is_trmc_only.go(f1, m, k, ar)
    case 1n+_ Bk.Term.Efq{}:
      True{}
    case 1n+f Bk.Term.Ann{x, _}:
      Bump.is_trmc_only.go(f, x, k, ar)
    case 1n+f Bk.Term.Let{Bk.Quan.Q0{}, _, body}:
      Bump.is_trmc_only.go(f, body, k, ar)
    case 1n+f Bk.Term.Let{_, v, body}:
      An.Analysis.no_ref(k, v) && Bump.is_trmc_only.go(f, body, k, ar)
    case 1n+f Bk.Term.Rwt{e, _, body}:
      An.Analysis.no_ref(k, e) && Bump.is_trmc_only.go(f, body, k, ar)
    case 1n+f Bk.Term.App{q, fn_t, x}:
      +f1 = f
      Bump.is_trmc_only.app_hd(k, ar, Lw.Lower.spine(Bk.Term.App{q, fn_t, x}),
        hd => Bump.is_trmc_only.go(f1, hd, k, ar))
    case 1n+_ +other:
      An.Analysis.no_ref(k, other) || Bump.is_trmc_expr(k, ar, other)

# True iff every live reference to `k` in `t` is either a saturated self-tail
# call or a TRMC Tup-context call (compilable to an O(1)-frame `while` loop).
def Bump.is_trmc_only(+t: Bk.Term, +k: List<&2, Word(8n)>, +ar: Nat) -> Bool:
  Bump.is_trmc_only.go(4n+Pg.Term.size(t), t, k, ar)

# 2. Extended Perceus-RC Lowerer (Direct / Self-Loop / TRMC / Closures / Open Calls)
# ----------------------------------------------------------------------------------

type Bump.DirectCtx is Data:
  Bump.DirectCtx{
    self_k: List<&2, Word(8n)>,
    self_ar: Nat,
    cont_r: Nat,
    res_r: Nat,
    root_r: Nat,
    hole_r: Nat,
    trmc_on: Bool,
    sigs: List<&2, Lw.DefSig>,
    labs: List<&2, Lw.NameEntry>,
    closures: List<&2, Lf.Lift.Closure>,
    env: List<&2, Nat>,
    reuse_r: Maybe<&2, Nat>
  }

type Bump.DirectOut is Data:
  Bump.DirectOut{
    ok: Bool,
    stmt: Ir.Bir.Stmt,
    reg: Nat,
    next_reg: Nat,
    uses_loop: Bool,
    uses_trmc: Bool
  }

def Bump.dfail(next_reg: Nat) -> Bump.DirectOut:
  Bump.DirectOut{False{}, Ir.Bir.Stmt.nop{}, 0n, next_reg, False{}, False{}}

def Bump.dctx_push(ctx: Bump.DirectCtx, r: Nat) -> Bump.DirectCtx:
  match ctx:
    case Bump.DirectCtx{sk, sa, cr, rr, rt, hl, tm, sg, lb, cl, env, ru}:
      Bump.DirectCtx{sk, sa, cr, rr, rt, hl, tm, sg, lb, cl, Con{r, env}, ru}

def Bump.dctx_reuse(ctx: Bump.DirectCtx, ru: Maybe<&2, Nat>) -> Bump.DirectCtx:
  match ctx:
    case Bump.DirectCtx{sk, sa, cr, rr, rt, hl, tm, sg, lb, cl, env, _}:
      Bump.DirectCtx{sk, sa, cr, rr, rt, hl, tm, sg, lb, cl, env, ru}

def Bump.dctx_self_k(ctx: Bump.DirectCtx) -> List<&2, Word(8n)>:
  match ctx:
    case Bump.DirectCtx{sk, _, _, _, _, _, _, _, _, _, _, _}: sk

def Bump.dctx_self_ar(ctx: Bump.DirectCtx) -> Nat:
  match ctx:
    case Bump.DirectCtx{_, sa, _, _, _, _, _, _, _, _, _, _}: sa

def Bump.dctx_cont(ctx: Bump.DirectCtx) -> Nat:
  match ctx:
    case Bump.DirectCtx{_, _, cr, _, _, _, _, _, _, _, _, _}: cr

def Bump.dctx_res(ctx: Bump.DirectCtx) -> Nat:
  match ctx:
    case Bump.DirectCtx{_, _, _, rr, _, _, _, _, _, _, _, _}: rr

def Bump.dctx_root(ctx: Bump.DirectCtx) -> Nat:
  match ctx:
    case Bump.DirectCtx{_, _, _, _, rt, _, _, _, _, _, _, _}: rt

def Bump.dctx_hole(ctx: Bump.DirectCtx) -> Nat:
  match ctx:
    case Bump.DirectCtx{_, _, _, _, _, hl, _, _, _, _, _, _}: hl

def Bump.dctx_trmc(ctx: Bump.DirectCtx) -> Bool:
  match ctx:
    case Bump.DirectCtx{_, _, _, _, _, _, tm, _, _, _, _, _}: tm

def Bump.dctx_sigs(ctx: Bump.DirectCtx) -> List<&2, Lw.DefSig>:
  match ctx:
    case Bump.DirectCtx{_, _, _, _, _, _, _, sg, _, _, _, _}: sg

def Bump.dctx_labs(ctx: Bump.DirectCtx) -> List<&2, Lw.NameEntry>:
  match ctx:
    case Bump.DirectCtx{_, _, _, _, _, _, _, _, lb, _, _, _}: lb

def Bump.dctx_closures(ctx: Bump.DirectCtx) -> List<&2, Lf.Lift.Closure>:
  match ctx:
    case Bump.DirectCtx{_, _, _, _, _, _, _, _, _, cl, _, _}: cl

def Bump.dctx_env(ctx: Bump.DirectCtx) -> List<&2, Nat>:
  match ctx:
    case Bump.DirectCtx{_, _, _, _, _, _, _, _, _, _, env, _}: env

def Bump.dctx_get_reuse(ctx: Bump.DirectCtx) -> Maybe<&2, Nat>:
  match ctx:
    case Bump.DirectCtx{_, _, _, _, _, _, _, _, _, _, _, ru}: ru

def Bump.dout_reg(o: Bump.DirectOut) -> Nat:
  match o:
    case Bump.DirectOut{_, _, r, _, _, _}: r

def Bump.dout_next(o: Bump.DirectOut) -> Nat:
  match o:
    case Bump.DirectOut{_, _, _, nr, _, _}: nr

def Bump.from_lower(o: Lw.LowerOut) -> Bump.DirectOut:
  match o:
    case Lw.LowerOut{ok, s, r, nr, ul}:
      Bump.DirectOut{ok, s, r, nr, ul, False{}}

def Bump.dseq.join(s1: Ir.Bir.Stmt, ul1: Bool, ut1: Bool, o2: Bump.DirectOut) -> Bump.DirectOut:
  match o2:
    case Bump.DirectOut{ok2, s2, r2, nr2, ul2, ut2}:
      Bump.DirectOut{ok2, Ir.Bir.Stmt.seq{s1, s2}, r2, nr2, ul1 || ul2, ut1 || ut2}

def Bump.dseq(o1: Bump.DirectOut, k: Bump.DirectOut -> Bump.DirectOut) -> Bump.DirectOut:
  match o1:
    case Bump.DirectOut{False{}, _, _, nr, _, _}:
      Bump.dfail(nr)
    case Bump.DirectOut{True{}, s1, r1, nr1, ul1, ut1}:
      Bump.dseq.join(s1, ul1, ut1, k(Bump.DirectOut{True{}, Ir.Bir.Stmt.nop{}, r1, nr1, False{}, False{}}))

def Bump.dlive_guard(live: Bool, +next_reg: Nat, k: Unit -> Bump.DirectOut) -> Bump.DirectOut:
  match live:
    case False{}:
      Bump.DirectOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}, False{}}
    case True{}:
      k(Unit{})

def Bump.dby_live(live: Bool, on_q0: Unit -> Bump.DirectOut, on_live: Unit -> Bump.DirectOut) -> Bump.DirectOut:
  match live:
    case False{}:
      on_q0(Unit{})
    case True{}:
      on_live(Unit{})

def Bump.drwt_wrap(re: Nat, of_f: Bump.DirectOut) -> Bump.DirectOut:
  match of_f:
    case Bump.DirectOut{okf, sf, rf, nrf, ulf, utf}:
      +chk = {Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{re}, Lw.Lower.imm_rfl()},
        sf,
        Ir.Bir.Stmt.halt{2}
      } : Ir.Bir.Stmt}
      Bump.DirectOut{okf, chk, rf, nrf, ulf, utf}

def Bump.dprj_wrap(reuse_r: Nat, out: Bump.DirectOut) -> Bump.DirectOut:
  match out:
    case Bump.DirectOut{ok, s, r, nr, ul, ut}:
      Bump.DirectOut{ok, Ir.Bir.Stmt.seq{s, Rc.Rc.emit_free_reuse_shell(reuse_r)}, r, nr, ul, ut}

def Bump.dmat_if(
  lab_m: Maybe<&2, U32>,
  sr: Nat,
  drop_h: Ir.Bir.Stmt,
  oh: Bump.DirectOut,
  drop_m: Ir.Bir.Stmt,
  om: Bump.DirectOut,
  +next_reg: Nat
) -> Bump.DirectOut:
  match lab_m oh om:
    case Some{lid} Bump.DirectOut{True{}, sh, rh, nrh, ulh, uth} Bump.DirectOut{True{}, sm, rm, nrm, ulm, utm}:
      +dst = Nat.max(nrh, nrm)
      +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{sr}, Lw.Lower.imm_lab(lid)} : Ir.Bir.Expr}
      +s = {Ir.Bir.Stmt.if{
        cond,
        Ir.Bir.do([drop_h, sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}]),
        Ir.Bir.do([drop_m, sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}])
      } : Ir.Bir.Stmt}
      Bump.DirectOut{True{}, s, dst, 1n+dst, ulh || ulm, uth || utm}
    case _ _ _:
      Bump.dfail(next_reg)

# Open application via `call_ref` type 4 with OOM/halt propagation check (`if eqz(dst) ret 0`).
def Bump.emit_open_app_rc(+fn_r: Nat, +arg_r: Nat, +next_reg: Nat) -> Bump.DirectOut:
  +idx_r = next_reg
  +dst = {1n+next_reg : Nat}
  +is_ptr = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.const64{Word.zero(64n)}}
  } : Ir.Bir.Expr}
  +is_clos = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{fn_r}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(24)}},
    Ir.Bir.Expr.const64{Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}
  } : Ir.Bir.Expr}
  +do_call = Ir.Bir.do([
    Ir.Bir.Stmt.set{idx_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}},
    Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{idx_r}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], dst},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
      Ir.Bir.Stmt.nop{}
    }
  ])
  +s = {Ir.Bir.Stmt.if{
    is_ptr,
    Ir.Bir.Stmt.if{is_clos, do_call, Ir.Bir.Stmt.halt{2}},
    Ir.Bir.Stmt.halt{2}
  } : Ir.Bir.Stmt}
  Bump.DirectOut{True{}, s, dst, 2n+next_reg, False{}, False{}}

def Bump.apply_open_regs(rs: List<&2, Nat>, fn_r: Nat, next_reg: Nat) -> Bump.DirectOut:
  match rs:
    case Nil{}:
      Bump.DirectOut{True{}, Ir.Bir.Stmt.nop{}, fn_r, next_reg, False{}, False{}}
    case Con{ar, rest}:
      Bump.dseq(Bump.emit_open_app_rc(fn_r, ar, next_reg), +o1 =>
        Bump.apply_open_regs(rest, Bump.dout_reg(o1), Bump.dout_next(o1)))

def Bump.emit_self_jump(
  +arg_regs: List<&2, Nat>,
  +ctx: Bump.DirectCtx,
  +next_reg: Nat,
  uses_trmc: Bool
) -> Bump.DirectOut:
  +n = List.length(&2, Nat, arg_regs)
  +step_s = Ir.Bir.do([
    Rc.Rc.emit_free_reuse_opt(Bump.dctx_get_reuse(ctx)),
    Lw.Lower.assign_params.go(arg_regs, next_reg),
    Lw.Lower.copy_from_temps.go(n, next_reg, 0n),
    Ir.Bir.Stmt.set{Bump.dctx_cont(ctx), Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}
  ])
  Bump.DirectOut{True{}, step_s, Bump.dctx_res(ctx), Nat.add(next_reg, n), True{}, uses_trmc}

def Bump.emit_direct_or_over.if(
  is_self: Bool,
  fn_idx: U32,
  +ar: Nat,
  +arg_regs: List<&2, Nat>,
  +ctx: Bump.DirectCtx,
  +next_reg: Nat
) -> Bump.DirectOut:
  match is_self:
    case True{}:
      Bump.emit_self_jump(arg_regs, ctx, next_reg, False{})
    case False{}:
      +first = List.take(&2, Nat, arg_regs, ar)
      +extra = List.drop(&2, Nat, arg_regs, ar)
      +dst = next_reg
      +s = Ir.Bir.do([
        Ir.Bir.Stmt.call{fn_idx, Lw.Lower.regs_to_exprs(first), dst},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Stmt.nop{}
        }
      ])
      Bump.dseq(Bump.DirectOut{True{}, s, dst, 1n+next_reg, False{}, False{}}, +o1 =>
        Bump.apply_open_regs(extra, Bump.dout_reg(o1), Bump.dout_next(o1)))

def Bump.emit_direct_or_over.check(
  ge: Bool,
  fn_idx: U32,
  +ar: Nat,
  tail_pos: Bool,
  k: List<&2, Word(8n)>,
  +arg_regs: List<&2, Nat>,
  +ctx: Bump.DirectCtx,
  next_reg: Nat
) -> Bump.DirectOut:
  match ge:
    case False{}:
      Bump.dfail(next_reg)
    case True{}:
      +is_self = tail_pos &&
        Nat.is_eq(ar, List.length(&2, Nat, arg_regs)) &&
        Sd.Name.is_eq(k, Bump.dctx_self_k(ctx)) &&
        Nat.is_eq(ar, Bump.dctx_self_ar(ctx))
      Bump.emit_direct_or_over.if(is_self, fn_idx, ar, arg_regs, ctx, next_reg)

def Bump.emit_ref_call.clos(
  mc: Maybe<&2, Lf.Lift.Closure>,
  +arg_regs: List<&2, Nat>,
  +next_reg: Nat
) -> Bump.DirectOut:
  match mc:
    case None{}:
      Bump.dfail(next_reg)
    case Some{Lf.Lift.Closure{_, tidx, _, _, +el, _}}:
      +captured = List.take(&2, Nat, arg_regs, el)
      +extra = List.drop(&2, Nat, arg_regs, el)
      Bump.dseq(Bump.from_lower(Lf.Lift.emit_closure_alloc(tidx, captured, next_reg)), +oc =>
        Bump.apply_open_regs(extra, Bump.dout_reg(oc), Bump.dout_next(oc)))

def Bump.emit_ref_call.sig(
  ms: Maybe<&2, Lw.DefSig>,
  tail_pos: Bool,
  +k: List<&2, Word(8n)>,
  +arg_regs: List<&2, Nat>,
  +ctx: Bump.DirectCtx,
  next_reg: Nat
) -> Bump.DirectOut:
  match ms:
    case Some{Lw.DefSig{_, fi, +ar, _}}:
      Bump.emit_direct_or_over.check(Nat.is_le(ar, List.length(&2, Nat, arg_regs)),
        fi, ar, tail_pos, k, arg_regs, ctx, next_reg)
    case None{}:
      Bump.emit_ref_call.clos(Lf.Lift.lookup_closure(Bump.dctx_closures(ctx), k), arg_regs, next_reg)

# TRMC hole-linking primitive: patches previous hole (if `hole_r != 0`) or
# sets `root_r = top_r`, then updates `hole_r = new_hole_r`.
def Bump.emit_trmc_link(+root_r: Nat, +hole_r: Nat, +top_r: Nat, new_hole_r: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.get{hole_r},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{top_r}},
      Ir.Bir.Stmt.set{root_r, Ir.Bir.Expr.get{top_r}}
    },
    Ir.Bir.Stmt.set{hole_r, Ir.Bir.Expr.get{new_hole_r}}
  ])

# TRMC loop epilogue: patches final hole with `res_r` and returns `root_r`,
# or returns `res_r` directly when 0 TRMC steps executed.
def Bump.emit_trmc_exit(+root_r: Nat, +hole_r: Nat, +res_r: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.get{hole_r},
    Ir.Bir.do([
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{hole_r}, 0, Ir.Bir.Expr.get{res_r}},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{root_r}}
    ]),
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}}
  }

def Bump.wrap_direct_body(
  uses_loop: Bool,
  uses_trmc: Bool,
  +cont_r: Nat,
  +res_r: Nat,
  +root_r: Nat,
  +hole_r: Nat,
  body_s: Ir.Bir.Stmt,
  out_r: Nat
) -> Ir.Bir.Stmt:
  match uses_loop uses_trmc:
    case _ True{}:
      Ir.Bir.do([
        Ir.Bir.Stmt.set{root_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
        Ir.Bir.Stmt.set{hole_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
        Ir.Bir.Stmt.set{cont_r, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
        Ir.Bir.Stmt.while{
          Ir.Bir.Expr.get{cont_r},
          Ir.Bir.do([
            Ir.Bir.Stmt.set{cont_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
            body_s,
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{cont_r}},
              Ir.Bir.Stmt.set{res_r, Ir.Bir.Expr.get{out_r}},
              Ir.Bir.Stmt.nop{}
            }
          ])
        },
        Bump.emit_trmc_exit(root_r, hole_r, res_r)
      ])
    case True{} False{}:
      Lw.Lower.wrap_body(True{}, cont_r, res_r, body_s, out_r)
    case False{} False{}:
      Ir.Bir.Stmt.seq{body_s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{out_r}}}

type Bump.TrmcLayer is Data:
  Bump.TrmcLayer.q0{}
  Bump.TrmcLayer.right{q: Bk.Quan, ra: Nat}
  Bump.TrmcLayer.left{q: Bk.Quan, rb: Nat}

type Bump.DMode is Data:
  Bump.DMode.apply{args: List<&2, Nat>, t: Bk.Term, tail: Bool}
  Bump.DMode.spine{hd: Bk.Term, args: List<&2, Lw.SpineArg>, acc_regs: List<&2, Nat>, tail: Bool, outer_args: List<&2, Nat>}
  Bump.DMode.trmc{t: Bk.Term, layers: List<&2, Bump.TrmcLayer>}
  Bump.DMode.trmc_args{args: List<&2, Lw.SpineArg>, acc_regs: List<&2, Nat>}

def Bump.spine_args_of.sp(sp: Lw.Spine) -> List<&2, Lw.SpineArg>:
  match sp:
    case Lw.Spine{_, args}:
      args

def Bump.spine_args_of(t: Bk.Term) -> List<&2, Lw.SpineArg>:
  match t:
    case Bk.Term.Ann{x, _}:
      Bump.spine_args_of(x)
    case Bk.Term.App{q, f, x}:
      Bump.spine_args_of.sp(Lw.Lower.spine(Bk.Term.App{q, f, x}))
    case _:
      []

def Bump.dgo_trmc.check(
  is_trmc: Bool,
  t: Bk.Term,
  on_trmc: Bk.Term -> Bump.DirectOut,
  on_norm: Bk.Term -> Bump.DirectOut
) -> Bump.DirectOut:
  match is_trmc:
    case True{}:
      on_trmc(t)
    case False{}:
      on_norm(t)

# Fold `layers` (inner-to-outer) around `child_r`, emitting each enclosing `Tup`
# (reusing `reuse_r` on the outermost layer if available).
def Bump.emit_trmc_layers(
  layers: List<&2, Bump.TrmcLayer>,
  child_r: Nat,
  reuse_r: Maybe<&2, Nat>,
  +next_reg: Nat
) -> Bump.DirectOut:
  match layers:
    case Nil{}:
      Bump.DirectOut{True{}, Ir.Bir.Stmt.nop{}, child_r, next_reg, True{}, True{}}
    case Con{Bump.TrmcLayer.q0{}, Nil{}}:
      +s0 = {Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()} : Ir.Bir.Stmt}
      Bump.dseq(Bump.DirectOut{True{}, s0, next_reg, 1n+next_reg, True{}, True{}}, _ =>
        Bump.from_lower(Rc.Rc.emit_tup(reuse_r, Bk.Quan.Q0{}, next_reg, child_r, 1n+next_reg)))
    case Con{Bump.TrmcLayer.right{q, ra}, Nil{}}:
      Bump.from_lower(Rc.Rc.emit_tup(reuse_r, q, ra, child_r, next_reg))
    case Con{Bump.TrmcLayer.left{q, rb}, Nil{}}:
      Bump.from_lower(Rc.Rc.emit_tup(reuse_r, q, child_r, rb, next_reg))
    case Con{Bump.TrmcLayer.q0{}, Con{l2, rest}}:
      +s0 = {Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()} : Ir.Bir.Stmt}
      Bump.dseq(Bump.DirectOut{True{}, s0, next_reg, 1n+next_reg, True{}, True{}}, _ =>
        Bump.dseq(Bump.from_lower(Rc.Rc.emit_tup(None{}, Bk.Quan.Q0{}, next_reg, child_r, 1n+next_reg)), +ot =>
          Bump.emit_trmc_layers(Con{l2, rest}, Bump.dout_reg(ot), reuse_r, Bump.dout_next(ot))))
    case Con{Bump.TrmcLayer.right{q, ra}, Con{l2, rest}}:
      Bump.dseq(Bump.from_lower(Rc.Rc.emit_tup(None{}, q, ra, child_r, next_reg)), +ot =>
        Bump.emit_trmc_layers(Con{l2, rest}, Bump.dout_reg(ot), reuse_r, Bump.dout_next(ot)))
    case Con{Bump.TrmcLayer.left{q, rb}, Con{l2, rest}}:
      Bump.dseq(Bump.from_lower(Rc.Rc.emit_tup(None{}, q, child_r, rb, next_reg)), +ot =>
        Bump.emit_trmc_layers(Con{l2, rest}, Bump.dout_reg(ot), reuse_r, Bump.dout_next(ot)))

def Bump.trmc_leaf_tup(hole_is_right: Bool, q: Bk.Quan, sib_r: Nat, z_r: Nat, next_reg: Nat) -> Lw.LowerOut:
  match hole_is_right:
    case True{}:
      Rc.Rc.emit_tup(None{}, q, sib_r, z_r, next_reg)
    case False{}:
      Rc.Rc.emit_tup(None{}, q, z_r, sib_r, next_reg)

def Bump.trmc_hole_off(hole_is_right: Bool) -> U32:
  match hole_is_right:
    case True{}: 16
    case False{}: 8

# Emit leaf Tup with 0 in hole slot (offset 8 for left, 16 for right), wrap
# enclosing `layers`, link into `(root_r, hole_r)`, then run `on_args`.
def Bump.emit_trmc_leaf_and_link(
  q: Bk.Quan,
  +hole_is_right: Bool,
  sib_r: Nat,
  layers: List<&2, Bump.TrmcLayer>,
  sargs: List<&2, Lw.SpineArg>,
  +ctx: Bump.DirectCtx,
  +next_reg: Nat,
  on_args: List<&2, Lw.SpineArg> -> Nat -> Bump.DirectOut
) -> Bump.DirectOut:
  +z_r = next_reg
  +s_z = {Ir.Bir.Stmt.set{z_r, Ir.Bir.Expr.const64{Word.zero(64n)}} : Ir.Bir.Stmt}
  +leaf_lo = Bump.trmc_leaf_tup(hole_is_right, q, sib_r, z_r, 1n+z_r)
  +hole_off = Bump.trmc_hole_off(hole_is_right)
  Bump.dseq(Bump.DirectOut{True{}, s_z, z_r, 1n+z_r, True{}, True{}}, _ =>
    Bump.dseq(Bump.from_lower(leaf_lo), +ol =>
      +leaf_r = Bump.dout_reg(ol)
      +nh_r = Bump.dout_next(ol)
      +s_nh = {Ir.Bir.Stmt.set{nh_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{leaf_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(hole_off)}}} : Ir.Bir.Stmt}
      Bump.dseq(Bump.DirectOut{True{}, s_nh, nh_r, 1n+nh_r, True{}, True{}}, _ =>
        Bump.dseq(Bump.emit_trmc_layers(layers, leaf_r, Bump.dctx_get_reuse(ctx), 1n+nh_r), +otop =>
          +s_link = Bump.emit_trmc_link(Bump.dctx_root(ctx), Bump.dctx_hole(ctx), Bump.dout_reg(otop), nh_r)
          Bump.dseq(Bump.DirectOut{True{}, s_link, Bump.dout_reg(otop), Bump.dout_next(otop), True{}, True{}}, _ =>
            on_args(sargs, Bump.dout_next(otop)))))))

def Bump.dgo_trmc_if(
  cond: Bool,
  on_t: Unit -> Bump.DirectOut,
  on_f: Unit -> Bump.DirectOut
) -> Bump.DirectOut:
  match cond:
    case True{}:
      on_t(Unit{})
    case False{}:
      on_f(Unit{})

def Bump.dgo_spine_done.other(
  is_ch: Bool,
  hd: Bk.Term,
  arg_regs: List<&2, Nat>,
  outer_args: List<&2, Nat>,
  tail: Bool,
  ctx: Bump.DirectCtx,
  next_reg: Nat,
  on_case: Bk.Term -> List<&2, Nat> -> Bump.DirectOut,
  on_open: Bk.Term -> List<&2, Nat> -> Bump.DirectOut
) -> Bump.DirectOut:
  match is_ch:
    case True{}:
      on_case(hd, List.append(&2, Nat, arg_regs, outer_args))
    case False{}:
      on_open(hd, List.append(&2, Nat, arg_regs, outer_args))

def Bump.dgo_spine_done(
  hd: Bk.Term,
  arg_regs: List<&2, Nat>,
  outer_args: List<&2, Nat>,
  tail: Bool,
  +ctx: Bump.DirectCtx,
  next_reg: Nat,
  on_case: Bk.Term -> List<&2, Nat> -> Bump.DirectOut,
  on_open: Bk.Term -> List<&2, Nat> -> Bump.DirectOut
) -> Bump.DirectOut:
  match hd:
    case Bk.Term.Ref{+k}:
      Bump.emit_ref_call.sig(Lw.Lower.lookup_sig(Bump.dctx_sigs(ctx), k), tail, k,
        List.append(&2, Nat, arg_regs, outer_args), ctx, next_reg)
    case +other:
      Bump.dgo_spine_done.other(Lf.Lift.is_case_head(other), other, arg_regs, outer_args, tail, ctx, next_reg, on_case, on_open)

def Bump.dgo_app_dispatch(
  sp: Lw.Spine,
  outer_args: List<&2, Nat>,
  tail: Bool,
  cont: Bk.Term -> List<&2, Lw.SpineArg> -> List<&2, Nat> -> Bool -> Bump.DirectOut
) -> Bump.DirectOut:
  match sp:
    case Lw.Spine{hd, args}:
      cont(hd, args, outer_args, tail)

def Bump.dgo(fuel: Nat, mode: Bump.DMode, +ctx: Bump.DirectCtx, +next_reg: Nat) -> Bump.DirectOut:
  match fuel mode:
    case 0n _:
      Bump.dfail(next_reg)
    case 1n+f Bump.DMode.trmc{t, +layers}:
      match t:
        case Bk.Term.Ann{x, _}:
          Bump.dgo(f, Bump.DMode.trmc{x, layers}, ctx, next_reg)
        case Bk.Term.Tup{Bk.Quan.Q0{}, _, b}:
          Bump.dgo(f, Bump.DMode.trmc{b, Con{Bump.TrmcLayer.q0{}, layers}}, ctx, next_reg)
        case Bk.Term.Tup{+q, +a, +b}:
          +f1 = f
          +sk = Bump.dctx_self_k(ctx)
          +sar = Bump.dctx_self_ar(ctx)
          +ctx_nr = Bump.dctx_reuse(ctx, None{})
          Bump.dgo_trmc_if(An.Analysis.no_ref(sk, a),
            _ => Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], a, False{}}, ctx_nr, next_reg), +oa =>
              Bump.dgo_trmc_if(Bump.is_self_call(sk, sar, b),
                _ => Bump.emit_trmc_leaf_and_link(q, True{}, Bump.dout_reg(oa), layers, Bump.spine_args_of(b), ctx, Bump.dout_next(oa),
                  sargs => nr1 => Bump.dgo(f1, Bump.DMode.trmc_args{sargs, []}, ctx, nr1)),
                _ => Bump.dgo(f1, Bump.DMode.trmc{b, Con{Bump.TrmcLayer.right{q, Bump.dout_reg(oa)}, layers}}, ctx, Bump.dout_next(oa)))),
            _ => Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], b, False{}}, ctx_nr, next_reg), +ob =>
              Bump.dgo_trmc_if(Bump.is_self_call(sk, sar, a),
                _ => Bump.emit_trmc_leaf_and_link(q, False{}, Bump.dout_reg(ob), layers, Bump.spine_args_of(a), ctx, Bump.dout_next(ob),
                  sargs => nr1 => Bump.dgo(f1, Bump.DMode.trmc_args{sargs, []}, ctx, nr1)),
                _ => Bump.dgo(f1, Bump.DMode.trmc{a, Con{Bump.TrmcLayer.left{q, Bump.dout_reg(ob)}, layers}}, ctx, Bump.dout_next(ob)))))
        case _:
          Bump.dfail(next_reg)
    case 1n+f Bump.DMode.trmc_args{Nil{}, acc_regs}:
      Bump.emit_self_jump(Lw.Lower.rev_regs.go(acc_regs, []), ctx, next_reg, True{})
    case 1n+f Bump.DMode.trmc_args{Con{Lw.SpineArg{Bk.Quan.Q0{}, _}, rest}, acc_regs}:
      +s1 = {Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()} : Ir.Bir.Stmt}
      Bump.dseq(Bump.DirectOut{True{}, s1, next_reg, 1n+next_reg, True{}, True{}}, _ =>
        Bump.dgo(f, Bump.DMode.trmc_args{rest, Con{next_reg, acc_regs}}, ctx, 1n+next_reg))
    case 1n+f Bump.DMode.trmc_args{Con{Lw.SpineArg{_, x}, rest}, acc_regs}:
      +f1 = f
      Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], x, False{}}, Bump.dctx_reuse(ctx, None{}), next_reg), +ox =>
        Bump.dgo(f1, Bump.DMode.trmc_args{rest, Con{Bump.dout_reg(ox), acc_regs}}, ctx, Bump.dout_next(ox)))
    case 1n+f Bump.DMode.spine{hd, Nil{}, acc_regs, +tail, outer_args}:
      +f1 = f
      Bump.dgo_spine_done(hd, Lw.Lower.rev_regs.go(acc_regs, []), outer_args, tail, ctx, next_reg,
        ch => all_args => Bump.dgo(f1, Bump.DMode.apply{all_args, ch, tail}, ctx, next_reg),
        fn_t => all_args => Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], fn_t, False{}}, Bump.dctx_reuse(ctx, None{}), next_reg), +of =>
          Bump.apply_open_regs(all_args, Bump.dout_reg(of), Bump.dout_next(of))))
    case 1n+f Bump.DMode.spine{hd, Con{Lw.SpineArg{Bk.Quan.Q0{}, _}, rest}, acc_regs, tail, outer_args}:
      +s1 = {Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()} : Ir.Bir.Stmt}
      Bump.dseq(Bump.DirectOut{True{}, s1, next_reg, 1n+next_reg, False{}, False{}}, _ =>
        Bump.dgo(f, Bump.DMode.spine{hd, rest, Con{next_reg, acc_regs}, tail, outer_args}, ctx, 1n+next_reg))
    case 1n+f Bump.DMode.spine{hd, Con{Lw.SpineArg{_, x}, rest}, acc_regs, tail, outer_args}:
      +f1 = f
      Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], x, False{}}, Bump.dctx_reuse(ctx, None{}), next_reg), +ox =>
        Bump.dgo(f1, Bump.DMode.spine{hd, rest, Con{Bump.dout_reg(ox), acc_regs}, tail, outer_args}, ctx, Bump.dout_next(ox)))
    case 1n+f Bump.DMode.apply{Nil{}, t, +tail_pos}:
      match t:
        case Bk.Term.Var{i}:
          Bump.from_lower(Lw.Lower.bind_var(Lw.Lower.env_get(Bump.dctx_env(ctx), i), next_reg))
        case Bk.Term.Ref{+k}:
          Bump.emit_ref_call.sig(Lw.Lower.lookup_sig(Bump.dctx_sigs(ctx), k), tail_pos, k, [], ctx, next_reg)
        case Bk.Term.Lab{k}:
          Bump.from_lower(Lw.Lower.bind_lab(Lw.Lower.lookup_name(Bump.dctx_labs(ctx), k), next_reg))
        case Bk.Term.Rfl{}:
          Bump.DirectOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_rfl()}, next_reg, 1n+next_reg, False{}, False{}}
        case Bk.Term.Ann{x, _}:
          Bump.dgo(f, Bump.DMode.apply{[], x, tail_pos}, ctx, next_reg)
        case Bk.Term.Min{a, b}:
          +f1 = f
          +ctx_nr = Bump.dctx_reuse(ctx, None{})
          Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], a, False{}}, ctx_nr, next_reg), +oa =>
            Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], b, False{}}, ctx_nr, Bump.dout_next(oa)), +ob =>
              Bump.from_lower(Lw.Lower.emit_min(Bump.dout_reg(oa), Bump.dout_reg(ob), Bump.dout_next(ob)))))
        case Bk.Term.Rwt{e, _, f_body}:
          +f1 = f
          +ctx_nr = Bump.dctx_reuse(ctx, None{})
          Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], e, False{}}, ctx_nr, next_reg), +oe =>
            Bump.drwt_wrap(Bump.dout_reg(oe), Bump.dgo(f1, Bump.DMode.apply{[], f_body, tail_pos}, ctx, Bump.dout_next(oe))))
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Bump.dseq(
            Bump.DirectOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}, False{}},
            _ => Bump.dgo(f, Bump.DMode.apply{[], f_body, tail_pos}, Bump.dctx_push(ctx, next_reg), 1n+next_reg))
        case Bk.Term.Let{_, v, +f_body}:
          +f1 = f
          +ctx_nr = Bump.dctx_reuse(ctx, None{})
          Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], v, False{}}, ctx_nr, next_reg), +ov =>
            +rv = Bump.dout_reg(ov)
            +tmp = Bump.dout_next(ov)
            +adj = Rc.Rc.adjust_ref(An.Analysis.uses(f_body, 0n), rv, tmp)
            Bump.dseq(Bump.DirectOut{True{}, adj, rv, 1n+tmp, False{}, False{}}, _ =>
              Bump.dgo(f1, Bump.DMode.apply{[], f_body, tail_pos}, Bump.dctx_push(ctx, rv), 1n+tmp)))
        case Bk.Term.Tup{+q, +a, +b}:
          +f1 = f
          +tup = {Bk.Term.Tup{q, a, b} : Bk.Term}
          +do_trmc = tail_pos && Bump.dctx_trmc(ctx) && Bump.is_trmc_expr(Bump.dctx_self_k(ctx), Bump.dctx_self_ar(ctx), tup)
          +ctx_nr = Bump.dctx_reuse(ctx, None{})
          Bump.dgo_trmc.check(do_trmc, tup,
            tt => Bump.dgo(f1, Bump.DMode.trmc{tt, []}, ctx, next_reg),
            _ => Bump.dby_live(Lw.Lower.is_live(q),
              _ => Bump.dseq(
                Bump.DirectOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}, False{}},
                +oa => Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], b, False{}}, ctx_nr, Bump.dout_next(oa)), +ob =>
                  Bump.from_lower(Rc.Rc.emit_tup(Bump.dctx_get_reuse(ctx), Bk.Quan.Q0{}, Bump.dout_reg(oa), Bump.dout_reg(ob), Bump.dout_next(ob))))),
              _ => Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], a, False{}}, ctx_nr, next_reg), +oa =>
                Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], b, False{}}, ctx_nr, Bump.dout_next(oa)), +ob =>
                  Bump.from_lower(Rc.Rc.emit_tup(Bump.dctx_get_reuse(ctx), q, Bump.dout_reg(oa), Bump.dout_reg(ob), Bump.dout_next(ob)))))))
        case Bk.Term.App{q, fn_t, x}:
          +f1 = f
          Bump.dgo_app_dispatch(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), [], tail_pos,
            hd => args => oa => tp => Bump.dgo(f1, Bump.DMode.spine{hd, args, [], tp, oa}, ctx, next_reg))
        case _:
          Bump.dfail(next_reg)
    case 1n+f Bump.DMode.apply{Con{+arg_r, +rest_args}, t, +tail_pos}:
      match t:
        case Bk.Term.Lam{Bk.Quan.Q0{}, body}:
          Bump.dgo(f, Bump.DMode.apply{rest_args, body, tail_pos}, Bump.dctx_push(ctx, arg_r), next_reg)
        case Bk.Term.Lam{_, +body}:
          +f1 = f
          +tmp = next_reg
          +adj = Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), arg_r, tmp)
          Bump.dseq(Bump.DirectOut{True{}, adj, arg_r, 1n+tmp, False{}, False{}}, _ =>
            Bump.dgo(f1, Bump.DMode.apply{rest_args, body, tail_pos}, Bump.dctx_push(ctx, arg_r), 1n+tmp))
        case Bk.Term.Prj{h}:
          +f1 = f
          +ra = next_reg
          +rb = {1n+next_reg : Nat}
          +rr = {2n+next_reg : Nat}
          +hdr_r = {3n+next_reg : Nat}
          +tmp_r = {4n+next_reg : Nat}
          +setup = Rc.Rc.emit_prj_setup(arg_r, ra, rb, rr, hdr_r, tmp_r)
          +ctx_r = Bump.dctx_reuse(ctx, Some{rr})
          Bump.dseq(Bump.DirectOut{True{}, setup, ra, 5n+next_reg, False{}, False{}}, _ =>
            Bump.dprj_wrap(rr,
              Bump.dgo(f1, Bump.DMode.apply{Con{ra, Con{rb, rest_args}}, h, tail_pos}, ctx_r, 5n+next_reg)))
        case Bk.Term.Mat{k, +h, +rest_m}:
          +f1 = f
          +tmp_r = next_reg
          +nr1 = {1n+next_reg : Nat}
          +drop_h = Rc.Rc.drop_branch_diff.go(Bump.dctx_env(ctx), 0n, h, rest_m, tmp_r)
          +drop_m = Rc.Rc.drop_branch_diff.go(Bump.dctx_env(ctx), 0n, rest_m, h, tmp_r)
          Bump.dmat_if(
            Lw.Lower.lookup_name(Bump.dctx_labs(ctx), k),
            arg_r,
            drop_h,
            Bump.dgo(f1, Bump.DMode.apply{rest_args, h, tail_pos}, ctx, nr1),
            drop_m,
            Bump.dgo(f1, Bump.DMode.apply{Con{arg_r, rest_args}, rest_m, tail_pos}, ctx, nr1),
            next_reg)
        case Bk.Term.Efq{}:
          Bump.DirectOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}, False{}}
        case Bk.Term.Ann{x, _}:
          Bump.dgo(f, Bump.DMode.apply{Con{arg_r, rest_args}, x, tail_pos}, ctx, next_reg)
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Bump.dseq(
            Bump.DirectOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}, False{}},
            _ => Bump.dgo(f, Bump.DMode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, Bump.dctx_push(ctx, next_reg), 1n+next_reg))
        case Bk.Term.Let{_, v, +f_body}:
          +f1 = f
          +ctx_nr = Bump.dctx_reuse(ctx, None{})
          Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], v, False{}}, ctx_nr, next_reg), +ov =>
            +rv = Bump.dout_reg(ov)
            +tmp = Bump.dout_next(ov)
            +adj = Rc.Rc.adjust_ref(An.Analysis.uses(f_body, 0n), rv, tmp)
            Bump.dseq(Bump.DirectOut{True{}, adj, rv, 1n+tmp, False{}, False{}}, _ =>
              Bump.dgo(f1, Bump.DMode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, Bump.dctx_push(ctx, rv), 1n+tmp)))
        case Bk.Term.Rwt{e, _, f_body}:
          +f1 = f
          +ctx_nr = Bump.dctx_reuse(ctx, None{})
          Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], e, False{}}, ctx_nr, next_reg), +oe =>
            Bump.drwt_wrap(Bump.dout_reg(oe), Bump.dgo(f1, Bump.DMode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, ctx, Bump.dout_next(oe))))
        case Bk.Term.App{q, fn_t, x}:
          +f1 = f
          Bump.dgo_app_dispatch(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), Con{arg_r, rest_args}, tail_pos,
            hd => args => oa => tp => Bump.dgo(f1, Bump.DMode.spine{hd, args, [], tp, oa}, ctx, next_reg))
        case other:
          +f1 = f
          Bump.dseq(Bump.dgo(f1, Bump.DMode.apply{[], other, False{}}, Bump.dctx_reuse(ctx, None{}), next_reg), +of =>
            Bump.apply_open_regs(Con{arg_r, rest_args}, Bump.dout_reg(of), Bump.dout_next(of)))

def Bump.compile_direct_unit.fin(
  +ar: Nat, cont_r: Nat, res_r: Nat, root_r: Nat, hole_r: Nat,
  id: U32, origin: U32, out: Bump.DirectOut
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match out:
    case Bump.DirectOut{False{}, _, _, _, _, _}:
      None{}
    case Bump.DirectOut{True{}, s, out_r, nr, ul, ut}:
      +full = Bump.wrap_direct_body(ul, ut, cont_r, res_r, root_r, hole_r, s, out_r)
      Some{Em.Emit.unit(id, Word.zero(64n), [], Ir.Bir.Func{ar, Nat.sub(nr, ar), full, origin})}

def Bump.compile_direct_unit(
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  trmc_on: Bool,
  d: Bk.Def,
  +id: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match d:
    case Bk.Def{k, _, +v, _}:
      +ar = Rc.Rc.sig_arity(Lf.Lift.peel_sig(v))
      +cont_r = ar
      +res_r = {1n+ar : Nat}
      +root_r = {2n+ar : Nat}
      +hole_r = {3n+ar : Nat}
      +ctx = {Bump.DirectCtx{k, ar, cont_r, res_r, root_r, hole_r, trmc_on, sigs, labs, closures, [], None{}} : Bump.DirectCtx}
      +fuel = Nat.add(8n, Nat.mul(6n, Pg.Term.size(v)))
      Bump.compile_direct_unit.fin(ar, cont_r, res_r, root_r, hole_r, id, id,
        Bump.dgo(fuel, Bump.DMode.apply{Rc.Rc.param_regs.go(ar, 0n), v, True{}}, ctx, 4n+ar))

def Bump.compile_closure_unit.fin(
  prologue: Ir.Bir.Stmt,
  +id: U32,
  out: Bump.DirectOut
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match out:
    case Bump.DirectOut{False{}, _, _, _, _, _}:
      None{}
    case Bump.DirectOut{True{}, body_s, out_r, nr, _, _}:
      +full = Ir.Bir.do([prologue, body_s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{out_r}}])
      Some{Em.Emit.unit(id, Word.zero(64n), [], Ir.Bir.Func{2n, Nat.sub(nr, 2n), full, id})}

# Compile a lifted closure `Lift.Closure` into a type-4 `(clos_ptr, arg) -> i64`
# unit with chunked `arity <= 8` env unpacking + Perceus RC prologue.
def Bump.compile_closure_unit(
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  cl: Lf.Lift.Closure,
  id: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match cl:
    case Lf.Lift.Closure{_, _, _, pq, +env_len, +body}:
      +cur_r = {2n+env_len : Nat}
      +tmp_r = {3n+env_len : Nat}
      +cont_r = {4n+env_len : Nat}
      +res_r = {5n+env_len : Nat}
      +root_r = {6n+env_len : Nat}
      +hole_r = {7n+env_len : Nat}
      +unpack_s = Lf.Lift.emit_unpack_env(env_len, 2n, cur_r)
      +rc_s = Lf.Lift.emit_closure_rc_prologue(env_len, pq, body, 2n, tmp_r)
      +env = {Con{1n, Lw.Lower.unpack_regs.go(env_len, 2n)} : List<&2, Nat>}
      +ctx = {Bump.DirectCtx{[], 0n, cont_r, res_r, root_r, hole_r, False{}, sigs, labs, closures, env, None{}} : Bump.DirectCtx}
      +fuel = Nat.add(8n, Nat.mul(6n, Pg.Term.size(body)))
      Bump.compile_closure_unit.fin(Ir.Bir.Stmt.seq{unpack_s, rc_s}, id,
        Bump.dgo(fuel, Bump.DMode.apply{[], body, False{}}, ctx, 8n+env_len))

# 3. Option D `br_table_bump_stack` State Machine Compiler
# --------------------------------------------------------

# Page-0 linear memory slots for the re-entrant linked 4KB bump stack
def Bump.slot.sp() -> U32:
  520

def Bump.slot.limit() -> U32:
  528

def Bump.slot.chunk() -> U32:
  536

def Bump.chunk_words() -> U32:
  512

def Bump.chunk_hdr_bytes() -> U32:
  32

def Bump.chunk_end_bytes() -> U32:
  4104

type Bump.MachRegs is Data:
  Bump.MachRegs{
    param_base: Nat,
    state_r: Nat,
    done_r: Nat,
    ret_r: Nat,
    sp_r: Nat,
    limit_r: Nat,
    chunk_r: Nat,
    base_sp_r: Nat,
    base_chunk_r: Nat,
    tmp_r: Nat,
    work_base: Nat
  }

def Bump.mach_regs(param_base: Nat, +max_ar: Nat) -> Bump.MachRegs:
  match param_base:
    case 0n:
      Bump.MachRegs{0n, max_ar, 1n+max_ar, 2n+max_ar, 3n+max_ar, 4n+max_ar, 5n+max_ar, 6n+max_ar, 7n+max_ar, 8n+max_ar, 9n+max_ar}
    case 1n+p:
      +pb = {1n+p : Nat}
      +base = Nat.add(pb, max_ar)
      Bump.MachRegs{pb, 0n, base, 1n+base, 2n+base, 3n+base, 4n+base, 5n+base, 6n+base, 7n+base, 8n+base}

def Bump.m_pbase(m: Bump.MachRegs) -> Nat:
  match m:
    case Bump.MachRegs{pb, _, _, _, _, _, _, _, _, _, _}: pb

def Bump.m_state(m: Bump.MachRegs) -> Nat:
  match m:
    case Bump.MachRegs{_, st, _, _, _, _, _, _, _, _, _}: st

def Bump.m_done(m: Bump.MachRegs) -> Nat:
  match m:
    case Bump.MachRegs{_, _, dn, _, _, _, _, _, _, _, _}: dn

def Bump.m_ret(m: Bump.MachRegs) -> Nat:
  match m:
    case Bump.MachRegs{_, _, _, rt, _, _, _, _, _, _, _}: rt

def Bump.m_sp(m: Bump.MachRegs) -> Nat:
  match m:
    case Bump.MachRegs{_, _, _, _, sp, _, _, _, _, _, _}: sp

def Bump.m_limit(m: Bump.MachRegs) -> Nat:
  match m:
    case Bump.MachRegs{_, _, _, _, _, lm, _, _, _, _, _}: lm

def Bump.m_chunk(m: Bump.MachRegs) -> Nat:
  match m:
    case Bump.MachRegs{_, _, _, _, _, _, ch, _, _, _, _}: ch

def Bump.m_base_sp(m: Bump.MachRegs) -> Nat:
  match m:
    case Bump.MachRegs{_, _, _, _, _, _, _, bs, _, _, _}: bs

def Bump.m_base_chunk(m: Bump.MachRegs) -> Nat:
  match m:
    case Bump.MachRegs{_, _, _, _, _, _, _, _, bc, _, _}: bc

def Bump.m_tmp(m: Bump.MachRegs) -> Nat:
  match m:
    case Bump.MachRegs{_, _, _, _, _, _, _, _, _, tp, _}: tp

def Bump.m_work(m: Bump.MachRegs) -> Nat:
  match m:
    case Bump.MachRegs{_, _, _, _, _, _, _, _, _, _, wb}: wb

# Lazily initialize the first 4KB bump-stack chunk on first entry and save
# `(base_sp_r, base_chunk_r)` for 100% re-entrant return detection.
def Bump.emit_stack_init(+m: Bump.MachRegs) -> Ir.Bir.Stmt:
  +sp_r = Bump.m_sp(m)
  +limit_r = Bump.m_limit(m)
  +chunk_r = Bump.m_chunk(m)
  +base_sp_r = Bump.m_base_sp(m)
  +base_chunk_r = Bump.m_base_chunk(m)
  +tmp_r = Bump.m_tmp(m)
  +hdr = Vl.Node.header(1, Vl.NodeKind.bytes{}, Vl.NodeFlag.data(), Bump.chunk_words())
  Ir.Bir.do([
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.sp())}, 0}},
      Ir.Bir.do([
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.chunk_words())}], tmp_r},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{tmp_r}},
          Ir.Bir.Stmt.halt{1},
          Ir.Bir.do([
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 0, Ir.Bir.Expr.const64{hdr}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 8, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 16, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 24, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.sp())}, 0,
              Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{tmp_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.chunk_hdr_bytes())}}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.limit())}, 0,
              Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{tmp_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.chunk_end_bytes())}}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.chunk())}, 0, Ir.Bir.Expr.get{tmp_r}}
          ])
        }
      ]),
      Ir.Bir.Stmt.nop{}
    },
    Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.sp())}, 0}},
    Ir.Bir.Stmt.set{limit_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.limit())}, 0}},
    Ir.Bir.Stmt.set{chunk_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.chunk())}, 0}},
    Ir.Bir.Stmt.set{base_sp_r, Ir.Bir.Expr.get{sp_r}},
    Ir.Bir.Stmt.set{base_chunk_r, Ir.Bir.Expr.get{chunk_r}}
  ])

# Push continuation frame `[live_regs[0..k-1], (words << 32) | cont_tag]` onto
# the linear-memory bump stack, chaining a fresh 4KB chunk via `rt_alloc(512)`
# on overflow (halting with status 1 on OOM).
def Bump.emit_push_frame(
  cont_tag: U32,
  +live_regs: List<&2, Nat>,
  +m: Bump.MachRegs
) -> Ir.Bir.Stmt:
  +sp_r = Bump.m_sp(m)
  +limit_r = Bump.m_limit(m)
  +chunk_r = Bump.m_chunk(m)
  +tmp_r = Bump.m_tmp(m)
  +k = List.length(&2, Nat, live_regs)
  +words = U32.from_nat(1n+k)
  +bytes = U32.shln(words, 3n)
  +trailer_off = U32.shln(U32.from_nat(k), 3n)
  +trailer = Ir.Bir.u64(cont_tag, words)
  +hdr = Vl.Node.header(1, Vl.NodeKind.bytes{}, Vl.NodeFlag.data(), Bump.chunk_words())
  Ir.Bir.do([
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.gt_u{},
        Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(bytes)}},
        Ir.Bir.Expr.get{limit_r}},
      Ir.Bir.do([
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.chunk_words())}], tmp_r},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{tmp_r}},
          Ir.Bir.Stmt.halt{1},
          Ir.Bir.do([
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 0, Ir.Bir.Expr.const64{hdr}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 8, Ir.Bir.Expr.get{chunk_r}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 16, Ir.Bir.Expr.get{sp_r}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 24, Ir.Bir.Expr.get{limit_r}},
            Ir.Bir.Stmt.set{chunk_r, Ir.Bir.Expr.get{tmp_r}},
            Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{tmp_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.chunk_hdr_bytes())}}},
            Ir.Bir.Stmt.set{limit_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{tmp_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.chunk_end_bytes())}}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.limit())}, 0, Ir.Bir.Expr.get{limit_r}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.chunk())}, 0, Ir.Bir.Expr.get{chunk_r}}
          ])
        }
      ]),
      Ir.Bir.Stmt.nop{}
    },
    Lw.Lower.store_env.go(sp_r, live_regs, 0),
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{sp_r}, trailer_off, Ir.Bir.Expr.const64{trailer}},
    Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(bytes)}}}
  ])

# Return `val_r` from the current state: either terminate the `while` loop
# (`done_r = 0`) when back at `(base_sp_r, base_chunk_r)`, or pop the top
# continuation frame trailer, rewind `sp_r`, and set `state_r = cont_tag`.
def Bump.emit_pop_or_done(val_r: Nat, +m: Bump.MachRegs) -> Ir.Bir.Stmt:
  +ret_r = Bump.m_ret(m)
  +done_r = Bump.m_done(m)
  +state_r = Bump.m_state(m)
  +sp_r = Bump.m_sp(m)
  +limit_r = Bump.m_limit(m)
  +chunk_r = Bump.m_chunk(m)
  +base_sp_r = Bump.m_base_sp(m)
  +base_chunk_r = Bump.m_base_chunk(m)
  +tmp_r = Bump.m_tmp(m)
  +at_base = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.get{base_sp_r}},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{chunk_r}, Ir.Bir.Expr.get{base_chunk_r}}
  } : Ir.Bir.Expr}
  +at_chunk_bot = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.get{sp_r},
    Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{chunk_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.chunk_hdr_bytes())}}
  } : Ir.Bir.Expr}
  Ir.Bir.do([
    Ir.Bir.Stmt.set{ret_r, Ir.Bir.Expr.get{val_r}},
    Ir.Bir.Stmt.if{
      at_base,
      Ir.Bir.Stmt.set{done_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
      Ir.Bir.do([
        Ir.Bir.Stmt.if{
          at_chunk_bot,
          Ir.Bir.do([
            Ir.Bir.Stmt.set{tmp_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{chunk_r}, 8}},
            Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{chunk_r}, 16}},
            Ir.Bir.Stmt.set{limit_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{chunk_r}, 24}},
            Ir.Bir.Stmt.set{chunk_r, Ir.Bir.Expr.get{tmp_r}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.limit())}, 0, Ir.Bir.Expr.get{limit_r}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.chunk())}, 0, Ir.Bir.Expr.get{chunk_r}}
          ]),
          Ir.Bir.Stmt.nop{}
        },
        Ir.Bir.Stmt.set{tmp_r, Ir.Bir.Expr.load64{
          Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{sp_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}}, 0}},
        Ir.Bir.Stmt.set{state_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{tmp_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(4294967295)}}},
        Ir.Bir.Stmt.set{sp_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{sp_r},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{tmp_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(32)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(3)}}}}
      ])
    }
  ])

def Bump.emit_pop_regs(n: Nat, +first_reg: Nat, +sp_r: Nat) -> Ir.Bir.Stmt:
  Lf.Lift.load_fields_at(sp_r, n, first_reg, 0)

def Bump.emit_tail_jump(
  target_state: U32,
  +arg_regs: List<&2, Nat>,
  +m: Bump.MachRegs,
  +next_reg: Nat
) -> Ir.Bir.Stmt:
  +n = List.length(&2, Nat, arg_regs)
  Ir.Bir.do([
    Lw.Lower.assign_params.go(arg_regs, next_reg),
    Lw.Lower.copy_from_temps.go(n, next_reg, Bump.m_pbase(m)),
    Ir.Bir.Stmt.set{Bump.m_state(m), Ir.Bir.Expr.const64{Lw.Lower.w64(target_state)}}
  ])

def Bump.emit_free_reuse_list(rs: List<&2, Nat>) -> Ir.Bir.Stmt:
  match rs:
    case Nil{}:
      Ir.Bir.Stmt.nop{}
    case Con{r, rest}:
      Ir.Bir.Stmt.seq{Rc.Rc.emit_free_reuse_shell(r), Bump.emit_free_reuse_list(rest)}

def Bump.build_arms(arms: List<&2, Ir.Bir.Stmt>) -> Ir.Bir.Stmt:
  match arms:
    case Nil{}:
      Ir.Bir.Stmt.nop{}
    case Con{body, +rest}:
      Ir.Bir.Stmt.arm{body, Bump.build_arms(rest), U32.from_nat(1n+List.length(&2, Ir.Bir.Stmt, rest))}

def Bump.init_state_stmt(init_st: Maybe<&2, U32>, state_r: Nat) -> Ir.Bir.Stmt:
  match init_st:
    case None{}:
      Ir.Bir.Stmt.nop{}
    case Some{s0}:
      Ir.Bir.Stmt.set{state_r, Ir.Bir.Expr.const64{Lw.Lower.w64(s0)}}

# Wrap compiled state arms into the single 1-frame `while (done_r) switch (state_r)`
# Wasm function with stack initialization and re-entrant epilogue restore.
def Bump.wrap_machine(
  init_st: Maybe<&2, U32>,
  +m: Bump.MachRegs,
  +arms: List<&2, Ir.Bir.Stmt>
) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Bump.emit_stack_init(m),
    Bump.init_state_stmt(init_st, Bump.m_state(m)),
    Ir.Bir.Stmt.set{Bump.m_done(m), Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{Bump.m_done(m)},
      Ir.Bir.Stmt.switch{
        Ir.Bir.Expr.get{Bump.m_state(m)},
        Bump.build_arms(arms),
        U32.from_nat(List.length(&2, Ir.Bir.Stmt, arms)),
        Ir.Bir.Stmt.halt{2}
      }
    },
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.sp())}, 0, Ir.Bir.Expr.get{Bump.m_base_sp(m)}},
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{Bump.m_ret(m)}}
  ])

# 4. CPS-to-States Compilation for Arbitrary `bump_stack` SCCs
# ------------------------------------------------------------

type Bump.SccEntry is Data:
  Bump.SccEntry{name: List<&2, Word(8n)>, entry_state: U32, arity: Nat}

def Bump.lookup_scc.if(hit: Bool, e: Bump.SccEntry, rest: Maybe<&2, Bump.SccEntry>) -> Maybe<&2, Bump.SccEntry>:
  match hit:
    case True{}:
      Some{e}
    case False{}:
      rest

def Bump.lookup_scc(es: List<&2, Bump.SccEntry>, +k: List<&2, Word(8n)>) -> Maybe<&2, Bump.SccEntry>:
  match es:
    case Nil{}:
      None{}
    case Con{Bump.SccEntry{+nm, st, ar}, rest}:
      Bump.lookup_scc.if(Sd.Name.is_eq(nm, k), Bump.SccEntry{nm, st, ar}, Bump.lookup_scc(rest, k))

type Bump.CallKind is Data:
  Bump.CallKind.scc{target_state: U32, arity: Nat}
  Bump.CallKind.direct{fn_idx: U32, arity: Nat}
  Bump.CallKind.clos{table_idx: U32, env_len: Nat}
  Bump.CallKind.case_hd{head: Bk.Term, head_env: List<&2, Nat>}
  Bump.CallKind.open_hd{fn_r: Nat}

type Bump.ContFrame is Data:
  Bump.ContFrame.let_body{body: Bk.Term, env: List<&2, Nat>}
  Bump.ContFrame.tup_fst{q: Bk.Quan, b: Bk.Term, env: List<&2, Nat>}
  Bump.ContFrame.tup_snd{q: Bk.Quan, ra: Nat}
  Bump.ContFrame.rwt_body{body: Bk.Term, env: List<&2, Nat>}
  Bump.ContFrame.min_a{b: Bk.Term, env: List<&2, Nat>}
  Bump.ContFrame.min_b{ra: Nat}
  Bump.ContFrame.args{kind: Bump.CallKind, done_rev: List<&2, Nat>, rest: List<&2, Lw.SpineArg>, outer: List<&2, Nat>, env: List<&2, Nat>}
  Bump.ContFrame.open_fn{args: List<&2, Lw.SpineArg>, outer: List<&2, Nat>, env: List<&2, Nat>}

type Bump.StateArm is Data:
  Bump.StateArm{id: U32, body: Ir.Bir.Stmt}

type Bump.CpsSt is Data:
  Bump.CpsSt{next_id: U32, max_reg: Nat, arms: List<&2, Bump.StateArm>, ok: Bool}

type Bump.CpsOut is Data:
  Bump.CpsOut{stmt: Ir.Bir.Stmt, st: Bump.CpsSt}

type Bump.CpsCtx is Data:
  Bump.CpsCtx{
    mach: Bump.MachRegs,
    scc: List<&2, Bump.SccEntry>,
    sigs: List<&2, Lw.DefSig>,
    labs: List<&2, Lw.NameEntry>,
    closures: List<&2, Lf.Lift.Closure>,
    env: List<&2, Nat>,
    reuse_stack: List<&2, Nat>
  }

def Bump.cctx_mach(c: Bump.CpsCtx) -> Bump.MachRegs:
  match c:
    case Bump.CpsCtx{m, _, _, _, _, _, _}: m

def Bump.cctx_scc(c: Bump.CpsCtx) -> List<&2, Bump.SccEntry>:
  match c:
    case Bump.CpsCtx{_, sc, _, _, _, _, _}: sc

def Bump.cctx_sigs(c: Bump.CpsCtx) -> List<&2, Lw.DefSig>:
  match c:
    case Bump.CpsCtx{_, _, sg, _, _, _, _}: sg

def Bump.cctx_labs(c: Bump.CpsCtx) -> List<&2, Lw.NameEntry>:
  match c:
    case Bump.CpsCtx{_, _, _, lb, _, _, _}: lb

def Bump.cctx_closures(c: Bump.CpsCtx) -> List<&2, Lf.Lift.Closure>:
  match c:
    case Bump.CpsCtx{_, _, _, _, cl, _, _}: cl

def Bump.cctx_env(c: Bump.CpsCtx) -> List<&2, Nat>:
  match c:
    case Bump.CpsCtx{_, _, _, _, _, env, _}: env

def Bump.cctx_reuse(c: Bump.CpsCtx) -> List<&2, Nat>:
  match c:
    case Bump.CpsCtx{_, _, _, _, _, _, rs}: rs

def Bump.cctx_with_env(c: Bump.CpsCtx, env: List<&2, Nat>) -> Bump.CpsCtx:
  match c:
    case Bump.CpsCtx{m, sc, sg, lb, cl, _, rs}:
      Bump.CpsCtx{m, sc, sg, lb, cl, env, rs}

def Bump.cctx_push_env(c: Bump.CpsCtx, r: Nat) -> Bump.CpsCtx:
  match c:
    case Bump.CpsCtx{m, sc, sg, lb, cl, env, rs}:
      Bump.CpsCtx{m, sc, sg, lb, cl, Con{r, env}, rs}

def Bump.cctx_push_reuse(c: Bump.CpsCtx, r: Nat) -> Bump.CpsCtx:
  match c:
    case Bump.CpsCtx{m, sc, sg, lb, cl, env, rs}:
      Bump.CpsCtx{m, sc, sg, lb, cl, env, Con{r, rs}}

def Bump.cctx_clear_reuse(c: Bump.CpsCtx) -> Bump.CpsCtx:
  match c:
    case Bump.CpsCtx{m, sc, sg, lb, cl, env, _}:
      Bump.CpsCtx{m, sc, sg, lb, cl, env, []}

def Bump.head_opt(rs: List<&2, Nat>) -> Maybe<&2, Nat>:
  match rs:
    case Nil{}:
      None{}
    case Con{r, _}:
      Some{r}

def Bump.cctx_top_reuse(c: Bump.CpsCtx) -> Maybe<&2, Nat>:
  Bump.head_opt(Bump.cctx_reuse(c))

def Bump.cps_fail(st: Bump.CpsSt) -> Bump.CpsOut:
  match st:
    case Bump.CpsSt{nid, mr, arms, _}:
      Bump.CpsOut{Ir.Bir.Stmt.nop{}, Bump.CpsSt{nid, mr, arms, False{}}}

def Bump.st_bump_reg(st: Bump.CpsSt, nr: Nat) -> Bump.CpsSt:
  match st:
    case Bump.CpsSt{nid, mr, arms, ok}:
      Bump.CpsSt{nid, Nat.max(mr, nr), arms, ok}

def Bump.insert_arm.if(lt: Bool, a: Bump.StateArm, h: Bump.StateArm, t: List<&2, Bump.StateArm>, more: Unit -> List<&2, Bump.StateArm>) -> List<&2, Bump.StateArm>:
  match lt:
    case True{}:
      Con{a, Con{h, t}}
    case False{}:
      Con{h, more(Unit{})}

def Bump.arm_id(a: Bump.StateArm) -> U32:
  match a:
    case Bump.StateArm{id, _}: id

def Bump.insert_arm(+a: Bump.StateArm, xs: List<&2, Bump.StateArm>) -> List<&2, Bump.StateArm>:
  match xs:
    case Nil{}:
      [a]
    case Con{+h, +t}:
      Bump.insert_arm.if(U32.is_lt(Bump.arm_id(a), Bump.arm_id(h)), a, h, t, _ => Bump.insert_arm(a, t))

def Bump.st_add_arm(id: U32, body: Ir.Bir.Stmt, st: Bump.CpsSt) -> Bump.CpsSt:
  match st:
    case Bump.CpsSt{nid, mr, arms, ok}:
      Bump.CpsSt{nid, mr, Bump.insert_arm(Bump.StateArm{id, body}, arms), ok}

# Live-register collection and remapping across `List<&2, Bump.ContFrame>`
def Bump.add_regs(rs: List<&2, Nat>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match rs:
    case Nil{}:
      acc
    case Con{r, rest}:
      Bump.add_regs(rest, Lf.Lift.insert_nat(r, acc))

def Bump.add_env_if_nonempty(rest: List<&2, Lw.SpineArg>, env: List<&2, Nat>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match rest:
    case Nil{}:
      acc
    case Con{_, _}:
      Bump.add_regs(env, acc)

def Bump.kind_live_regs(k: Bump.CallKind, acc: List<&2, Nat>) -> List<&2, Nat>:
  match k:
    case Bump.CallKind.case_hd{_, henv}:
      Bump.add_regs(henv, acc)
    case Bump.CallKind.open_hd{fn_r}:
      Lf.Lift.insert_nat(fn_r, acc)
    case _:
      acc

def Bump.cont_live_regs(c: Bump.ContFrame, acc: List<&2, Nat>) -> List<&2, Nat>:
  match c:
    case Bump.ContFrame.let_body{_, env}:
      Bump.add_regs(env, acc)
    case Bump.ContFrame.tup_fst{_, _, env}:
      Bump.add_regs(env, acc)
    case Bump.ContFrame.tup_snd{_, ra}:
      Lf.Lift.insert_nat(ra, acc)
    case Bump.ContFrame.rwt_body{_, env}:
      Bump.add_regs(env, acc)
    case Bump.ContFrame.min_a{_, env}:
      Bump.add_regs(env, acc)
    case Bump.ContFrame.min_b{ra}:
      Lf.Lift.insert_nat(ra, acc)
    case Bump.ContFrame.args{kind, done_rev, rest, outer, env}:
      Bump.kind_live_regs(kind,
        Bump.add_regs(done_rev,
          Bump.add_regs(outer,
            Bump.add_env_if_nonempty(rest, env, acc))))
    case Bump.ContFrame.open_fn{args, outer, env}:
      Bump.add_regs(outer, Bump.add_env_if_nonempty(args, env, acc))

def Bump.conts_live_regs(ks: List<&2, Bump.ContFrame>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      acc
    case Con{c, rest}:
      Bump.conts_live_regs(rest, Bump.cont_live_regs(c, acc))

def Bump.remap_reg(r: Nat, live: List<&2, Nat>, base: Nat) -> Nat:
  Nat.add(base, Lf.Lift.index_of(r, live, 0n))

def Bump.remap_regs(rs: List<&2, Nat>, +live: List<&2, Nat>, +base: Nat) -> List<&2, Nat>:
  match rs:
    case Nil{}:
      []
    case Con{r, rest}:
      Con{Bump.remap_reg(r, live, base), Bump.remap_regs(rest, live, base)}

def Bump.remap_kind(k: Bump.CallKind, +live: List<&2, Nat>, +base: Nat) -> Bump.CallKind:
  match k:
    case Bump.CallKind.case_hd{hd, henv}:
      Bump.CallKind.case_hd{hd, Bump.remap_regs(henv, live, base)}
    case Bump.CallKind.open_hd{fn_r}:
      Bump.CallKind.open_hd{Bump.remap_reg(fn_r, live, base)}
    case other:
      other

def Bump.remap_cont(c: Bump.ContFrame, +live: List<&2, Nat>, +base: Nat) -> Bump.ContFrame:
  match c:
    case Bump.ContFrame.let_body{bd, env}:
      Bump.ContFrame.let_body{bd, Bump.remap_regs(env, live, base)}
    case Bump.ContFrame.tup_fst{q, b, env}:
      Bump.ContFrame.tup_fst{q, b, Bump.remap_regs(env, live, base)}
    case Bump.ContFrame.tup_snd{q, ra}:
      Bump.ContFrame.tup_snd{q, Bump.remap_reg(ra, live, base)}
    case Bump.ContFrame.rwt_body{bd, env}:
      Bump.ContFrame.rwt_body{bd, Bump.remap_regs(env, live, base)}
    case Bump.ContFrame.min_a{b, env}:
      Bump.ContFrame.min_a{b, Bump.remap_regs(env, live, base)}
    case Bump.ContFrame.min_b{ra}:
      Bump.ContFrame.min_b{Bump.remap_reg(ra, live, base)}
    case Bump.ContFrame.args{kind, done_rev, rest, outer, env}:
      Bump.ContFrame.args{
        Bump.remap_kind(kind, live, base),
        Bump.remap_regs(done_rev, live, base),
        rest,
        Bump.remap_regs(outer, live, base),
        Bump.remap_regs(env, live, base)
      }
    case Bump.ContFrame.open_fn{args, outer, env}:
      Bump.ContFrame.open_fn{args, Bump.remap_regs(outer, live, base), Bump.remap_regs(env, live, base)}

def Bump.remap_conts(ks: List<&2, Bump.ContFrame>, +live: List<&2, Nat>, +base: Nat) -> List<&2, Bump.ContFrame>:
  match ks:
    case Nil{}:
      []
    case Con{c, rest}:
      Con{Bump.remap_cont(c, live, base), Bump.remap_conts(rest, live, base)}

# Spill `sp_r` to `mem[520]` before any external `call`/`call_ref` so nested
# re-entrant calls into the bump stack push strictly above our frames, then
# reload `(limit_r, chunk_r)` after return.
def Bump.emit_ext_call(
  fn_idx: U32,
  args: List<&2, Ir.Bir.Expr>,
  +dst: Nat,
  +m: Bump.MachRegs
) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.sp())}, 0, Ir.Bir.Expr.get{Bump.m_sp(m)}},
    Ir.Bir.Stmt.call{fn_idx, args, dst},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
      Ir.Bir.Stmt.nop{}
    },
    Ir.Bir.Stmt.set{Bump.m_limit(m), Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.limit())}, 0}},
    Ir.Bir.Stmt.set{Bump.m_chunk(m), Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.chunk())}, 0}}
  ])

def Bump.emit_ext_open_app(+fn_r: Nat, +arg_r: Nat, +next_reg: Nat, +m: Bump.MachRegs) -> Lw.LowerOut:
  +idx_r = next_reg
  +dst = {1n+next_reg : Nat}
  +is_ptr = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.const64{Word.zero(64n)}}
  } : Ir.Bir.Expr}
  +is_clos = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{fn_r}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(24)}},
    Ir.Bir.Expr.const64{Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}
  } : Ir.Bir.Expr}
  +do_call = Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.sp())}, 0, Ir.Bir.Expr.get{Bump.m_sp(m)}},
    Ir.Bir.Stmt.set{idx_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}},
    Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{idx_r}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], dst},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
      Ir.Bir.Stmt.nop{}
    },
    Ir.Bir.Stmt.set{Bump.m_limit(m), Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.limit())}, 0}},
    Ir.Bir.Stmt.set{Bump.m_chunk(m), Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lw.Lower.w64(Bump.slot.chunk())}, 0}}
  ])
  +s = {Ir.Bir.Stmt.if{
    is_ptr,
    Ir.Bir.Stmt.if{is_clos, do_call, Ir.Bir.Stmt.halt{2}},
    Ir.Bir.Stmt.halt{2}
  } : Ir.Bir.Stmt}
  Lw.LowerOut{True{}, s, dst, 2n+next_reg, False{}}

def Bump.emit_ext_open_regs(rs: List<&2, Nat>, fn_r: Nat, next_reg: Nat, +m: Bump.MachRegs) -> Lw.LowerOut:
  match rs:
    case Nil{}:
      Lw.LowerOut{True{}, Ir.Bir.Stmt.nop{}, fn_r, next_reg, False{}}
    case Con{ar, rest}:
      Lw.Lower.seq2(Bump.emit_ext_open_app(fn_r, ar, next_reg, m), +o1 =>
        Bump.emit_ext_open_regs(rest, Lw.Lower.out_reg(o1), Lw.Lower.out_next(o1), m))

def Bump.cprepend(pre: Ir.Bir.Stmt, o: Bump.CpsOut) -> Bump.CpsOut:
  match o:
    case Bump.CpsOut{s, st}:
      Bump.CpsOut{Ir.Bir.Stmt.seq{pre, s}, st}

def Bump.cjoin_if(cond: Ir.Bir.Expr, drop_h: Ir.Bir.Stmt, oh: Bump.CpsOut, drop_m: Ir.Bir.Stmt, om: Bump.CpsOut) -> Bump.CpsOut:
  match oh om:
    case Bump.CpsOut{sh, _} Bump.CpsOut{sm, st2}:
      Bump.CpsOut{Ir.Bir.Stmt.if{cond, Ir.Bir.Stmt.seq{drop_h, sh}, Ir.Bir.Stmt.seq{drop_m, sm}}, st2}

def Bump.cmat_branch.of(
  cond: Ir.Bir.Expr,
  drop_h: Ir.Bir.Stmt,
  drop_m: Ir.Bir.Stmt,
  run_m: Bump.CpsSt -> Bump.CpsOut,
  oh: Bump.CpsOut
) -> Bump.CpsOut:
  match oh:
    case Bump.CpsOut{sh, +st1}:
      Bump.cjoin_if(cond, drop_h, Bump.CpsOut{sh, st1}, drop_m, run_m(st1))

def Bump.cmat_branch(
  lab_m: Maybe<&2, U32>,
  sr: Nat,
  drop_h: Ir.Bir.Stmt,
  drop_m: Ir.Bir.Stmt,
  st: Bump.CpsSt,
  run_h: Bump.CpsSt -> Bump.CpsOut,
  run_m: Bump.CpsSt -> Bump.CpsOut
) -> Bump.CpsOut:
  match lab_m:
    case None{}:
      Bump.cps_fail(st)
    case Some{lid}:
      +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{sr}, Lw.Lower.imm_lab(lid)} : Ir.Bir.Expr}
      Bump.cmat_branch.of(cond, drop_h, drop_m, run_m, run_h(st))

def Bump.cwith_lower(lo: Lw.LowerOut, st: Bump.CpsSt, k: Nat -> Nat -> Bump.CpsSt -> Bump.CpsOut) -> Bump.CpsOut:
  match lo:
    case Lw.LowerOut{False{}, _, _, _, _}:
      Bump.cps_fail(st)
    case Lw.LowerOut{True{}, s, r, +nr, _}:
      Bump.cprepend(s, k(r, nr, Bump.st_bump_reg(st, nr)))

def Bump.cwith_var(m: Maybe<&2, Nat>, st: Bump.CpsSt, k: Nat -> Bump.CpsSt -> Bump.CpsOut) -> Bump.CpsOut:
  match m:
    case None{}:
      Bump.cps_fail(st)
    case Some{r}:
      k(r, st)

def Bump.cwith_lab(m: Maybe<&2, U32>, +nr: Nat, st: Bump.CpsSt, k: Nat -> Nat -> Bump.CpsSt -> Bump.CpsOut) -> Bump.CpsOut:
  match m:
    case None{}:
      Bump.cps_fail(st)
    case Some{lid}:
      Bump.cprepend(Ir.Bir.Stmt.set{nr, Lw.Lower.imm_lab(lid)}, k(nr, 1n+nr, Bump.st_bump_reg(st, 1n+nr)))

def Bump.cwith_rwt(re: Nat, o: Bump.CpsOut) -> Bump.CpsOut:
  match o:
    case Bump.CpsOut{sf, st}:
      +chk = {Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{re}, Lw.Lower.imm_rfl()},
        sf,
        Ir.Bir.Stmt.halt{2}
      } : Ir.Bir.Stmt}
      Bump.CpsOut{chk, st}

type Bump.CMode is Data:
  Bump.CMode.eval{args: List<&2, Nat>, t: Bk.Term, ks: List<&2, Bump.ContFrame>}
  Bump.CMode.resume{val_r: Nat, ks: List<&2, Bump.ContFrame>}
  Bump.CMode.args{kind: Bump.CallKind, done_rev: List<&2, Nat>, rest: List<&2, Lw.SpineArg>, outer: List<&2, Nat>, ks: List<&2, Bump.ContFrame>}

# Suspend onto the bump stack when calling `target_state` with non-empty `ks`,
# or emit a 0-push tail jump when `ks == Nil{}`!
def Bump.emit_scc_call.cont(
  +cont_id: U32,
  +live: List<&2, Nat>,
  target_state: U32,
  +arg_regs: List<&2, Nat>,
  +ctx: Bump.CpsCtx,
  +next_reg: Nat,
  st_after_cont: Bump.CpsOut
) -> Bump.CpsOut:
  match st_after_cont:
    case Bump.CpsOut{cont_body, st2}:
      +m = Bump.cctx_mach(ctx)
      +wb = Bump.m_work(m)
      +k_live = List.length(&2, Nat, live)
      +val_r = Nat.add(wb, k_live)
      +full_cont = Ir.Bir.do([
        Bump.emit_pop_regs(k_live, wb, Bump.m_sp(m)),
        Ir.Bir.Stmt.set{val_r, Ir.Bir.Expr.get{Bump.m_ret(m)}},
        cont_body
      ])
      +st3 = Bump.st_add_arm(cont_id, full_cont, Bump.st_bump_reg(st2, Nat.add(next_reg, List.length(&2, Nat, arg_regs))))
      +jump_s = Ir.Bir.do([
        Bump.emit_free_reuse_list(Bump.cctx_reuse(ctx)),
        Bump.emit_push_frame(cont_id, live, m),
        Bump.emit_tail_jump(target_state, arg_regs, m, next_reg)
      ])
      Bump.CpsOut{jump_s, st3}

def Bump.emit_scc_call.alloc(
  target_state: U32,
  +arg_regs: List<&2, Nat>,
  +ks: List<&2, Bump.ContFrame>,
  +ctx: Bump.CpsCtx,
  +next_reg: Nat,
  st: Bump.CpsSt,
  compile_cont: List<&2, Bump.ContFrame> -> Nat -> Nat -> Bump.CpsSt -> Bump.CpsOut
) -> Bump.CpsOut:
  match st:
    case Bump.CpsSt{+cid, mr, arms, ok}:
      +live = Bump.conts_live_regs(ks, [])
      +m = Bump.cctx_mach(ctx)
      +wb = Bump.m_work(m)
      +k_live = List.length(&2, Nat, live)
      +val_r = Nat.add(wb, k_live)
      +ks_r = Bump.remap_conts(ks, live, wb)
      +st1 = {Bump.CpsSt{U32.add(cid, 1), Nat.max(mr, 1n+val_r), arms, ok} : Bump.CpsSt}
      Bump.emit_scc_call.cont(cid, live, target_state, arg_regs, ctx, next_reg,
        compile_cont(ks_r, val_r, 1n+val_r, st1))

def Bump.emit_scc_call(
  target_state: U32,
  +arg_regs: List<&2, Nat>,
  ks: List<&2, Bump.ContFrame>,
  +ctx: Bump.CpsCtx,
  +next_reg: Nat,
  st: Bump.CpsSt,
  compile_cont: List<&2, Bump.ContFrame> -> Nat -> Nat -> Bump.CpsSt -> Bump.CpsOut
) -> Bump.CpsOut:
  match ks:
    case Nil{}:
      +m = Bump.cctx_mach(ctx)
      +s = Ir.Bir.do([
        Bump.emit_free_reuse_list(Bump.cctx_reuse(ctx)),
        Bump.emit_tail_jump(target_state, arg_regs, m, next_reg)
      ])
      Bump.CpsOut{s, Bump.st_bump_reg(st, Nat.add(next_reg, List.length(&2, Nat, arg_regs)))}
    case Con{k0, krest}:
      Bump.emit_scc_call.alloc(target_state, arg_regs, Con{k0, krest}, ctx, next_reg, st, compile_cont)

def Bump.cps_over_ks(extra: List<&2, Nat>, ks: List<&2, Bump.ContFrame>) -> List<&2, Bump.ContFrame>:
  match extra:
    case Nil{}:
      ks
    case Con{e0, erest}:
      Con{Bump.ContFrame.open_fn{[], Con{e0, erest}, []}, ks}

def Bump.cps_call_done.scc(
  ge: Bool,
  target_state: U32,
  +ar: Nat,
  +all_regs: List<&2, Nat>,
  ks: List<&2, Bump.ContFrame>,
  +ctx: Bump.CpsCtx,
  next_reg: Nat,
  st: Bump.CpsSt,
  compile_cont: List<&2, Bump.ContFrame> -> Nat -> Nat -> Bump.CpsSt -> Bump.CpsOut
) -> Bump.CpsOut:
  match ge:
    case False{}:
      Bump.cps_fail(st)
    case True{}:
      +first = List.take(&2, Nat, all_regs, ar)
      +extra = List.drop(&2, Nat, all_regs, ar)
      Bump.emit_scc_call(target_state, first, Bump.cps_over_ks(extra, ks), ctx, next_reg, st, compile_cont)

def Bump.cps_call_done.direct(
  ge: Bool,
  fn_idx: U32,
  +ar: Nat,
  +all_regs: List<&2, Nat>,
  +ctx: Bump.CpsCtx,
  +next_reg: Nat,
  st: Bump.CpsSt,
  resume_fn: Nat -> Nat -> Bump.CpsSt -> Bump.CpsOut
) -> Bump.CpsOut:
  match ge:
    case False{}:
      Bump.cps_fail(st)
    case True{}:
      +m = Bump.cctx_mach(ctx)
      +first = List.take(&2, Nat, all_regs, ar)
      +extra = List.drop(&2, Nat, all_regs, ar)
      +dst = next_reg
      +s_call = Bump.emit_ext_call(fn_idx, Lw.Lower.regs_to_exprs(first), dst, m)
      Bump.cprepend(s_call,
        Bump.cwith_lower(Bump.emit_ext_open_regs(extra, dst, 1n+dst, m), Bump.st_bump_reg(st, 1n+dst), resume_fn))

def Bump.cps_call_done(
  kind: Bump.CallKind,
  +all_regs: List<&2, Nat>,
  ks: List<&2, Bump.ContFrame>,
  +ctx: Bump.CpsCtx,
  +next_reg: Nat,
  st: Bump.CpsSt,
  resume_fn: Nat -> Nat -> Bump.CpsSt -> Bump.CpsOut,
  case_fn: Bk.Term -> List<&2, Nat> -> List<&2, Nat> -> Bump.CpsSt -> Bump.CpsOut,
  compile_cont: List<&2, Bump.ContFrame> -> Nat -> Nat -> Bump.CpsSt -> Bump.CpsOut
) -> Bump.CpsOut:
  match kind:
    case Bump.CallKind.scc{ts, +ar}:
      Bump.cps_call_done.scc(Nat.is_le(ar, List.length(&2, Nat, all_regs)), ts, ar, all_regs, ks, ctx, next_reg, st, compile_cont)
    case Bump.CallKind.direct{fi, +ar}:
      Bump.cps_call_done.direct(Nat.is_le(ar, List.length(&2, Nat, all_regs)), fi, ar, all_regs, ctx, next_reg, st, resume_fn)
    case Bump.CallKind.clos{tidx, +el}:
      +m = Bump.cctx_mach(ctx)
      +captured = List.take(&2, Nat, all_regs, el)
      +extra = List.drop(&2, Nat, all_regs, el)
      Bump.cwith_lower(Lf.Lift.emit_closure_alloc(tidx, captured, next_reg), st,
        cr => nr1 => st1 => Bump.cwith_lower(Bump.emit_ext_open_regs(extra, cr, nr1, m), st1, resume_fn))
    case Bump.CallKind.case_hd{hd, henv}:
      case_fn(hd, all_regs, henv, st)
    case Bump.CallKind.open_hd{fn_r}:
      Bump.cwith_lower(Bump.emit_ext_open_regs(all_regs, fn_r, next_reg, Bump.cctx_mach(ctx)), st, resume_fn)

def Bump.cps_ref_kind.clos(mc: Maybe<&2, Lf.Lift.Closure>) -> Maybe<&2, Bump.CallKind>:
  match mc:
    case None{}:
      None{}
    case Some{Lf.Lift.Closure{_, tidx, _, _, el, _}}:
      Some{Bump.CallKind.clos{tidx, el}}

def Bump.cps_ref_kind.sig(ms: Maybe<&2, Lw.DefSig>, closures: List<&2, Lf.Lift.Closure>, k: List<&2, Word(8n)>) -> Maybe<&2, Bump.CallKind>:
  match ms:
    case Some{Lw.DefSig{_, fi, ar, _}}:
      Some{Bump.CallKind.direct{fi, ar}}
    case None{}:
      Bump.cps_ref_kind.clos(Lf.Lift.lookup_closure(closures, k))

def Bump.cps_ref_kind.scc(
  mscc: Maybe<&2, Bump.SccEntry>,
  sigs: List<&2, Lw.DefSig>,
  closures: List<&2, Lf.Lift.Closure>,
  +k: List<&2, Word(8n)>
) -> Maybe<&2, Bump.CallKind>:
  match mscc:
    case Some{Bump.SccEntry{_, st, ar}}:
      Some{Bump.CallKind.scc{st, ar}}
    case None{}:
      Bump.cps_ref_kind.sig(Lw.Lower.lookup_sig(sigs, k), closures, k)

def Bump.cps_ref_kind(+ctx: Bump.CpsCtx, +k: List<&2, Word(8n)>) -> Maybe<&2, Bump.CallKind>:
  Bump.cps_ref_kind.scc(
    Bump.lookup_scc(Bump.cctx_scc(ctx), k),
    Bump.cctx_sigs(ctx),
    Bump.cctx_closures(ctx),
    k)

def Bump.cps_with_kind(
  mk: Maybe<&2, Bump.CallKind>,
  st: Bump.CpsSt,
  k: Bump.CallKind -> Bump.CpsOut
) -> Bump.CpsOut:
  match mk:
    case None{}:
      Bump.cps_fail(st)
    case Some{kind}:
      k(kind)

def Bump.cps_app_other(
  is_ch: Bool,
  hd: Bk.Term,
  args: List<&2, Lw.SpineArg>,
  outer: List<&2, Nat>,
  on_case: Bk.Term -> List<&2, Lw.SpineArg> -> List<&2, Nat> -> Bump.CpsOut,
  on_open: Bk.Term -> List<&2, Lw.SpineArg> -> List<&2, Nat> -> Bump.CpsOut
) -> Bump.CpsOut:
  match is_ch:
    case True{}:
      on_case(hd, args, outer)
    case False{}:
      on_open(hd, args, outer)

def Bump.cps_app_dispatch(
  sp: Lw.Spine,
  outer: List<&2, Nat>,
  +ctx: Bump.CpsCtx,
  st: Bump.CpsSt,
  on_kind: Bump.CallKind -> List<&2, Lw.SpineArg> -> List<&2, Nat> -> Bump.CpsOut,
  on_open: Bk.Term -> List<&2, Lw.SpineArg> -> List<&2, Nat> -> Bump.CpsOut
) -> Bump.CpsOut:
  match sp:
    case Lw.Spine{Bk.Term.Ref{k}, args}:
      Bump.cps_with_kind(Bump.cps_ref_kind(ctx, k), st, kd => on_kind(kd, args, outer))
    case Lw.Spine{+hd, args}:
      Bump.cps_app_other(Lf.Lift.is_case_head(hd), hd, args, outer,
        h => ag => oa => on_kind(Bump.CallKind.case_hd{h, Bump.cctx_env(ctx)}, ag, oa),
        on_open)

def Bump.cps_go(
  fuel: Nat,
  mode: Bump.CMode,
  +ctx: Bump.CpsCtx,
  +next_reg: Nat,
  +st: Bump.CpsSt
) -> Bump.CpsOut:
  match fuel mode:
    case 0n _:
      Bump.cps_fail(st)
    case 1n+f Bump.CMode.resume{val_r, Nil{}}:
      +m = Bump.cctx_mach(ctx)
      +s = Ir.Bir.do([
        Bump.emit_free_reuse_list(Bump.cctx_reuse(ctx)),
        Bump.emit_pop_or_done(val_r, m)
      ])
      Bump.CpsOut{s, Bump.st_bump_reg(st, next_reg)}
    case 1n+f Bump.CMode.resume{+val_r, Con{frame, ks}}:
      match frame:
        case Bump.ContFrame.let_body{+body, env}:
          +adj = Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), val_r, next_reg)
          Bump.cprepend(adj,
            Bump.cps_go(f, Bump.CMode.eval{[], body, ks},
              Bump.cctx_with_env(ctx, Con{val_r, env}), 1n+next_reg, Bump.st_bump_reg(st, 1n+next_reg)))
        case Bump.ContFrame.tup_fst{q, b, env}:
          Bump.cps_go(f, Bump.CMode.eval{[], b, Con{Bump.ContFrame.tup_snd{q, val_r}, ks}},
            Bump.cctx_with_env(ctx, env), next_reg, st)
        case Bump.ContFrame.tup_snd{q, ra}:
          Bump.cwith_lower(Rc.Rc.emit_tup(Bump.cctx_top_reuse(ctx), q, ra, val_r, next_reg), st,
            tr => nr1 => st1 => Bump.cps_go(f, Bump.CMode.resume{tr, ks}, ctx, nr1, st1))
        case Bump.ContFrame.rwt_body{body, env}:
          Bump.cwith_rwt(val_r,
            Bump.cps_go(f, Bump.CMode.eval{[], body, ks}, Bump.cctx_with_env(ctx, env), next_reg, st))
        case Bump.ContFrame.min_a{b, env}:
          Bump.cps_go(f, Bump.CMode.eval{[], b, Con{Bump.ContFrame.min_b{val_r}, ks}},
            Bump.cctx_with_env(ctx, env), next_reg, st)
        case Bump.ContFrame.min_b{ra}:
          Bump.cwith_lower(Lw.Lower.emit_min(ra, val_r, next_reg), st,
            mr => nr1 => st1 => Bump.cps_go(f, Bump.CMode.resume{mr, ks}, ctx, nr1, st1))
        case Bump.ContFrame.args{kind, done_rev, rest, outer, env}:
          Bump.cps_go(f, Bump.CMode.args{kind, Con{val_r, done_rev}, rest, outer, ks},
            Bump.cctx_with_env(ctx, env), next_reg, st)
        case Bump.ContFrame.open_fn{args, outer, env}:
          Bump.cps_go(f, Bump.CMode.args{Bump.CallKind.open_hd{val_r}, [], args, outer, ks},
            Bump.cctx_with_env(ctx, env), next_reg, st)
    case 1n+f Bump.CMode.args{kind, done_rev, Nil{}, outer, +ks}:
      +f1 = f
      +all_regs = List.append(&2, Nat, Lw.Lower.rev_regs.go(done_rev, []), outer)
      Bump.cps_call_done(kind, all_regs, ks, ctx, next_reg, st,
        vr => nr1 => st1 => Bump.cps_go(f1, Bump.CMode.resume{vr, ks}, ctx, nr1, st1),
        hd => args => henv => st1 => Bump.cps_go(f1, Bump.CMode.eval{args, hd, ks}, Bump.cctx_with_env(ctx, henv), next_reg, st1),
        ks_r => vr => nr1 => st1 => Bump.cps_go(f1, Bump.CMode.resume{vr, ks_r}, Bump.cctx_clear_reuse(ctx), nr1, st1))
    case 1n+f Bump.CMode.args{kind, done_rev, Con{Lw.SpineArg{Bk.Quan.Q0{}, _}, rest}, outer, ks}:
      +s1 = {Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()} : Ir.Bir.Stmt}
      Bump.cprepend(s1,
        Bump.cps_go(f, Bump.CMode.args{kind, Con{next_reg, done_rev}, rest, outer, ks},
          ctx, 1n+next_reg, Bump.st_bump_reg(st, 1n+next_reg)))
    case 1n+f Bump.CMode.args{kind, done_rev, Con{Lw.SpineArg{_, x}, rest}, outer, ks}:
      Bump.cps_go(f, Bump.CMode.eval{[], x, Con{Bump.ContFrame.args{kind, done_rev, rest, outer, Bump.cctx_env(ctx)}, ks}},
        ctx, next_reg, st)
    case 1n+f Bump.CMode.eval{Nil{}, t, +ks}:
      match t:
        case Bk.Term.Var{i}:
          Bump.cwith_var(Lw.Lower.env_get(Bump.cctx_env(ctx), i), st,
            r => st1 => Bump.cps_go(f, Bump.CMode.resume{r, ks}, ctx, next_reg, st1))
        case Bk.Term.Ref{k}:
          Bump.cps_with_kind(Bump.cps_ref_kind(ctx, k), st,
            kd => Bump.cps_go(f, Bump.CMode.args{kd, [], [], [], ks}, ctx, next_reg, st))
        case Bk.Term.Lab{k}:
          Bump.cwith_lab(Lw.Lower.lookup_name(Bump.cctx_labs(ctx), k), next_reg, st,
            r => nr1 => st1 => Bump.cps_go(f, Bump.CMode.resume{r, ks}, ctx, nr1, st1))
        case Bk.Term.Rfl{}:
          Bump.cprepend(Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_rfl()},
            Bump.cps_go(f, Bump.CMode.resume{next_reg, ks}, ctx, 1n+next_reg, Bump.st_bump_reg(st, 1n+next_reg)))
        case Bk.Term.Ann{x, _}:
          Bump.cps_go(f, Bump.CMode.eval{[], x, ks}, ctx, next_reg, st)
        case Bk.Term.Min{a, b}:
          Bump.cps_go(f, Bump.CMode.eval{[], a, Con{Bump.ContFrame.min_a{b, Bump.cctx_env(ctx)}, ks}},
            ctx, next_reg, st)
        case Bk.Term.Rwt{e, _, f_body}:
          Bump.cps_go(f, Bump.CMode.eval{[], e, Con{Bump.ContFrame.rwt_body{f_body, Bump.cctx_env(ctx)}, ks}},
            ctx, next_reg, st)
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Bump.cprepend(Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()},
            Bump.cps_go(f, Bump.CMode.eval{[], f_body, ks},
              Bump.cctx_push_env(ctx, next_reg), 1n+next_reg, Bump.st_bump_reg(st, 1n+next_reg)))
        case Bk.Term.Let{_, v, f_body}:
          Bump.cps_go(f, Bump.CMode.eval{[], v, Con{Bump.ContFrame.let_body{f_body, Bump.cctx_env(ctx)}, ks}},
            ctx, next_reg, st)
        case Bk.Term.Tup{Bk.Quan.Q0{}, _, b}:
          Bump.cprepend(Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()},
            Bump.cps_go(f, Bump.CMode.eval{[], b, Con{Bump.ContFrame.tup_snd{Bk.Quan.Q0{}, next_reg}, ks}},
              ctx, 1n+next_reg, Bump.st_bump_reg(st, 1n+next_reg)))
        case Bk.Term.Tup{+q, +a, +b}:
          Bump.cps_go(f, Bump.CMode.eval{[], a, Con{Bump.ContFrame.tup_fst{q, b, Bump.cctx_env(ctx)}, ks}},
            ctx, next_reg, st)
        case Bk.Term.App{q, fn_t, x}:
          +f1 = f
          Bump.cps_app_dispatch(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), [], ctx, st,
            kd => ag => oa => Bump.cps_go(f1, Bump.CMode.args{kd, [], ag, oa, ks}, ctx, next_reg, st),
            hd => ag => oa => Bump.cps_go(f1, Bump.CMode.eval{[], hd, Con{Bump.ContFrame.open_fn{ag, oa, Bump.cctx_env(ctx)}, ks}}, ctx, next_reg, st))
        case _:
          Bump.cps_fail(st)
    case 1n+f Bump.CMode.eval{Con{+arg_r, +rest_args}, t, +ks}:
      match t:
        case Bk.Term.Lam{Bk.Quan.Q0{}, body}:
          Bump.cps_go(f, Bump.CMode.eval{rest_args, body, ks}, Bump.cctx_push_env(ctx, arg_r), next_reg, st)
        case Bk.Term.Lam{_, +body}:
          +adj = Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), arg_r, next_reg)
          Bump.cprepend(adj,
            Bump.cps_go(f, Bump.CMode.eval{rest_args, body, ks},
              Bump.cctx_push_env(ctx, arg_r), 1n+next_reg, Bump.st_bump_reg(st, 1n+next_reg)))
        case Bk.Term.Prj{h}:
          +ra = next_reg
          +rb = {1n+next_reg : Nat}
          +rr = {2n+next_reg : Nat}
          +hdr_r = {3n+next_reg : Nat}
          +tmp_r = {4n+next_reg : Nat}
          +setup = Rc.Rc.emit_prj_setup(arg_r, ra, rb, rr, hdr_r, tmp_r)
          Bump.cprepend(setup,
            Bump.cps_go(f, Bump.CMode.eval{Con{ra, Con{rb, rest_args}}, h, ks},
              Bump.cctx_push_reuse(ctx, rr), 5n+next_reg, Bump.st_bump_reg(st, 5n+next_reg)))
        case Bk.Term.Mat{k, +h, +rest_m}:
          +f1 = f
          +ks1 = ks
          +tmp_r = next_reg
          +nr1 = {1n+next_reg : Nat}
          +drop_h = Rc.Rc.drop_branch_diff.go(Bump.cctx_env(ctx), 0n, h, rest_m, tmp_r)
          +drop_m = Rc.Rc.drop_branch_diff.go(Bump.cctx_env(ctx), 0n, rest_m, h, tmp_r)
          Bump.cmat_branch(
            Lw.Lower.lookup_name(Bump.cctx_labs(ctx), k),
            arg_r,
            drop_h,
            drop_m,
            Bump.st_bump_reg(st, nr1),
            st1 => Bump.cps_go(f1, Bump.CMode.eval{rest_args, h, ks1}, ctx, nr1, st1),
            st1 => Bump.cps_go(f1, Bump.CMode.eval{Con{arg_r, rest_args}, rest_m, ks1}, ctx, nr1, st1))
        case Bk.Term.Efq{}:
          Bump.CpsOut{Ir.Bir.Stmt.halt{2}, st}
        case Bk.Term.Ann{x, _}:
          Bump.cps_go(f, Bump.CMode.eval{Con{arg_r, rest_args}, x, ks}, ctx, next_reg, st)
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Bump.cprepend(Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()},
            Bump.cps_go(f, Bump.CMode.eval{Con{arg_r, rest_args}, f_body, ks},
              Bump.cctx_push_env(ctx, next_reg), 1n+next_reg, Bump.st_bump_reg(st, 1n+next_reg)))
        case Bk.Term.Let{_, v, f_body}:
          # Push `v` evaluation first via `ContFrame.let_body`? Wait: we have `arg_r, rest_args` pending!
          # Bind `Let` inside `eval` by lowering `v` first only when `args == Nil{}`; in `Bend -o`, `Let`
          # never appears before `Lam`/`Prj`/`Mat` when `args` is non-empty, or we fail cleanly.
          Bump.cps_fail(st)
        case Bk.Term.App{q, fn_t, x}:
          +f1 = f
          Bump.cps_app_dispatch(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), Con{arg_r, rest_args}, ctx, st,
            kd => ag => oa => Bump.cps_go(f1, Bump.CMode.args{kd, [], ag, oa, ks}, ctx, next_reg, st),
            hd => ag => oa => Bump.cps_go(f1, Bump.CMode.eval{[], hd, Con{Bump.ContFrame.open_fn{ag, oa, Bump.cctx_env(ctx)}, ks}}, ctx, next_reg, st))
        case other:
          Bump.cps_go(f, Bump.CMode.eval{[], other, Con{Bump.ContFrame.open_fn{[], Con{arg_r, rest_args}, Bump.cctx_env(ctx)}, ks}},
            ctx, next_reg, st)

# 5. Compiling a `bump_stack` Group (Single-Def Direct or Multi-Def Shared Machine)
# ---------------------------------------------------------------------------------

def Bump.max_arity_defs(ds: List<&2, Bk.Def>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{Bk.Def{_, _, v, _}, rest}:
      Nat.max(Rc.Rc.sig_arity(Lf.Lift.peel_sig(v)), Bump.max_arity_defs(rest))

def Bump.build_scc_entries.go(ds: List<&2, Bk.Def>, +st_id: U32) -> List<&2, Bump.SccEntry>:
  match ds:
    case Nil{}:
      []
    case Con{Bk.Def{k, _, v, _}, rest}:
      Con{Bump.SccEntry{k, st_id, Rc.Rc.sig_arity(Lf.Lift.peel_sig(v))},
        Bump.build_scc_entries.go(rest, U32.add(st_id, 1))}

def Bump.arms_bodies(xs: List<&2, Bump.StateArm>) -> List<&2, Ir.Bir.Stmt>:
  match xs:
    case Nil{}:
      []
    case Con{Bump.StateArm{_, bd}, rest}:
      Con{bd, Bump.arms_bodies(rest)}

def Bump.compile_scc_entries.step(
  st_id: U32,
  out: Bump.CpsOut,
  cont: Bump.CpsSt -> Bump.CpsSt
) -> Bump.CpsSt:
  match out:
    case Bump.CpsOut{bd, st1}:
      cont(Bump.st_add_arm(st_id, bd, st1))

def Bump.compile_scc_entries.go(
  ds: List<&2, Bk.Def>,
  +st_id: U32,
  +m: Bump.MachRegs,
  +scc: List<&2, Bump.SccEntry>,
  +sigs: List<&2, Lw.DefSig>,
  +labs: List<&2, Lw.NameEntry>,
  +closures: List<&2, Lf.Lift.Closure>,
  st: Bump.CpsSt
) -> Bump.CpsSt:
  match ds:
    case Nil{}:
      st
    case Con{Bk.Def{_, _, +v, _}, rest}:
      +ar = Rc.Rc.sig_arity(Lf.Lift.peel_sig(v))
      +p_regs = Rc.Rc.param_regs.go(ar, Bump.m_pbase(m))
      +ctx = {Bump.CpsCtx{m, scc, sigs, labs, closures, [], []} : Bump.CpsCtx}
      +fuel = Nat.add(16n, Nat.mul(8n, Pg.Term.size(v)))
      Bump.compile_scc_entries.step(st_id,
        Bump.cps_go(fuel, Bump.CMode.eval{p_regs, v, []}, ctx, Bump.m_work(m), st),
        st2 => Bump.compile_scc_entries.go(rest, U32.add(st_id, 1), m, scc, sigs, labs, closures, st2))

def Bump.compile_machine_unit.fin(
  +n_params: Nat,
  init_st: Maybe<&2, U32>,
  m: Bump.MachRegs,
  +id: U32,
  st: Bump.CpsSt
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match st:
    case Bump.CpsSt{_, _, _, False{}}:
      None{}
    case Bump.CpsSt{_, mr, arms, True{}}:
      +body = Bump.wrap_machine(init_st, m, Bump.arms_bodies(arms))
      Some{Em.Emit.unit(id, Word.zero(64n), [], Ir.Bir.Func{n_params, Nat.sub(mr, n_params), body, id})}

def Bump.machine_pbase(single_def: Bool) -> Nat:
  match single_def:
    case True{}: 0n
    case False{}: 1n

def Bump.machine_init_st(single_def: Bool) -> Maybe<&2, U32>:
  match single_def:
    case True{}: Some{0}
    case False{}: None{}

# Compile 1+ `bump_stack` defs into ONE 1-frame `br_table_bump_stack` unit.
def Bump.compile_machine_unit(
  +bump_ds: List<&2, Bk.Def>,
  +scc: List<&2, Bump.SccEntry>,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  +single_def: Bool,
  id: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  +max_ar = Bump.max_arity_defs(bump_ds)
  +pbase = Bump.machine_pbase(single_def)
  +n_params = Nat.add(pbase, max_ar)
  +init_st = Bump.machine_init_st(single_def)
  +m = Bump.mach_regs(pbase, max_ar)
  +n_defs = U32.from_nat(List.length(&2, Bk.Def, bump_ds))
  +st0 = {Bump.CpsSt{n_defs, Bump.m_work(m), [], True{}} : Bump.CpsSt}
  +st_fin = Bump.compile_scc_entries.go(bump_ds, 0, m, scc, sigs, labs, closures, st0)
  Bump.compile_machine_unit.fin(n_params, init_st, m, id, st_fin)

def Bump.pad_zeros(n: Nat) -> List<&2, Ir.Bir.Expr>:
  match n:
    case 0n:
      []
    case 1n+p:
      Con{Ir.Bir.Expr.const64{Word.zero(64n)}, Bump.pad_zeros(p)}

# Thin wrapper for one def inside a multi-def `bump_stack` machine:
# forwards `(entry_state, p_0, ..., p_{ar-1}, 0, ...)` to `machine_fn_idx`.
def Bump.compile_scc_wrapper(
  +machine_fn_idx: U32,
  entry_state: U32,
  +ar: Nat,
  max_ar: Nat,
  +id: U32
) -> BkEnd.CompiledUnit:
  +args = {Con{Ir.Bir.Expr.const64{Lw.Lower.w64(entry_state)},
    List.append(&2, Ir.Bir.Expr,
      Lw.Lower.regs_to_exprs(Rc.Rc.param_regs.go(ar, 0n)),
      Bump.pad_zeros(Nat.sub(max_ar, ar)))} : List<&2, Ir.Bir.Expr>}
  +body = Ir.Bir.do([
    Ir.Bir.Stmt.call{machine_fn_idx, args, ar},
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{ar}}
  ])
  Em.Emit.unit(id, Word.zero(64n), [machine_fn_idx], Ir.Bir.Func{ar, 1n, body, id})

# 6. Slice 2 Whole-Book Pipeline (`Bump.compile_slice2`)
# ------------------------------------------------------

type Bump.DefKind is Data:
  Bump.DefKind.direct{}
  Bump.DefKind.trmc{}
  Bump.DefKind.bump{}

def Bump.classify_def.if(ok: Bool) -> Bump.DefKind:
  match ok:
    case True{}:
      Bump.DefKind.trmc{}
    case False{}:
      Bump.DefKind.bump{}

def Bump.classify_def.of(
  m: Maybe<&2, An.Analysis.DefPlan>,
  +k: List<&2, Word(8n)>,
  +v: Bk.Term
) -> Bump.DefKind:
  match m:
    case Some{An.Analysis.DefPlan{_, An.Analysis.CallMode.direct{}, _}}:
      Bump.DefKind.direct{}
    case Some{An.Analysis.DefPlan{_, An.Analysis.CallMode.self_loop{}, _}}:
      Bump.DefKind.direct{}
    case Some{An.Analysis.DefPlan{_, An.Analysis.CallMode.bump_stack{}, depth}}:
      +ar = Rc.Rc.sig_arity(Lf.Lift.peel_sig(v))
      Bump.classify_def.if(Nat.is_le(depth, An.Analysis.max_direct_depth()) && Bump.is_trmc_only(v, k, ar))
    case None{}:
      Bump.DefKind.bump{}

def Bump.classify_def(
  plans: List<&2, An.Analysis.DefPlan>,
  +k: List<&2, Word(8n)>,
  +v: Bk.Term
) -> Bump.DefKind:
  Bump.classify_def.of(An.Analysis.lookup_plan(plans, k), k, v)

def Bump.collect_bump_defs.if(kd: Bump.DefKind, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match kd:
    case Bump.DefKind.bump{}:
      Con{d, rest}
    case _:
      rest

def Bump.collect_bump_defs(ds: List<&2, Bk.Def>, +plans: List<&2, An.Analysis.DefPlan>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      []
    case Con{Bk.Def{+k, T, +v, o}, rest}:
      Bump.collect_bump_defs.if(
        Bump.classify_def(plans, k, v),
        Bk.Def{k, T, v, o},
        Bump.collect_bump_defs(rest, plans))

def Bump.compile_one_def.wrap(
  m: Maybe<&2, Bump.SccEntry>,
  machine_fn_idx: U32,
  ar: Nat,
  max_ar: Nat,
  id: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match m:
    case None{}:
      None{}
    case Some{Bump.SccEntry{_, st_id, _}}:
      Some{Bump.compile_scc_wrapper(machine_fn_idx, st_id, ar, max_ar, id)}

def Bump.compile_one_def.bump(
  bump_ds: List<&2, Bk.Def>,
  +scc: List<&2, Bump.SccEntry>,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  machine_fn_idx: U32,
  +k: List<&2, Word(8n)>,
  +ar: Nat,
  id: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match bump_ds:
    case Con{d0, Nil{}}:
      Bump.compile_machine_unit([d0], scc, sigs, labs, closures, True{}, id)
    case other:
      Bump.compile_one_def.wrap(Bump.lookup_scc(scc, k), machine_fn_idx, ar, Bump.max_arity_defs(other), id)

def Bump.compile_one_def(
  kd: Bump.DefKind,
  +bump_ds: List<&2, Bk.Def>,
  +scc: List<&2, Bump.SccEntry>,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  machine_fn_idx: U32,
  d: Bk.Def,
  id: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match kd d:
    case Bump.DefKind.direct{} d0:
      Bump.compile_direct_unit(sigs, labs, closures, False{}, d0, id)
    case Bump.DefKind.trmc{} d0:
      Bump.compile_direct_unit(sigs, labs, closures, True{}, d0, id)
    case Bump.DefKind.bump{} Bk.Def{k, _, v, _}:
      Bump.compile_one_def.bump(bump_ds, scc, sigs, labs, closures, machine_fn_idx, k, Rc.Rc.sig_arity(Lf.Lift.peel_sig(v)), id)

def Bump.compile_defs.go(
  ds: List<&2, Bk.Def>,
  +plans: List<&2, An.Analysis.DefPlan>,
  +bump_ds: List<&2, Bk.Def>,
  +scc: List<&2, Bump.SccEntry>,
  +sigs: List<&2, Lw.DefSig>,
  +labs: List<&2, Lw.NameEntry>,
  +closures: List<&2, Lf.Lift.Closure>,
  +machine_fn_idx: U32,
  +next_id: U32
) -> Lw.LowerBookOut:
  match ds:
    case Nil{}:
      Lw.LowerBookOut{[], [], [], 0n, True{}}
    case Con{Bk.Def{+k, T, +v, o}, rest}:
      +ar = Rc.Rc.sig_arity(Lf.Lift.peel_sig(v))
      +kd = Bump.classify_def(plans, k, v)
      +mu = Bump.compile_one_def(kd, bump_ds, scc, sigs, labs, closures, machine_fn_idx, Bk.Def{k, T, v, o}, next_id)
      Lw.Lower.book.cons(k, ar, mu,
        Bump.compile_defs.go(rest, plans, bump_ds, scc, sigs, labs, closures, machine_fn_idx, U32.add(next_id, 1)))

def Bump.compile_closures.cons(
  nm: List<&2, Word(8n)>,
  mu: Maybe<&2, BkEnd.CompiledUnit>,
  rest: Lw.LowerBookOut
) -> Lw.LowerBookOut:
  match mu rest:
    case Some{u} Lw.LowerBookOut{us, ts, nms, ma, ok}:
      Lw.LowerBookOut{Con{u, us}, Con{4, ts}, Con{nm, nms}, Nat.max(2n, ma), ok}
    case None{} Lw.LowerBookOut{us, ts, nms, ma, _}:
      Lw.LowerBookOut{us, ts, nms, ma, False{}}

def Bump.compile_closures.go(
  cs: List<&2, Lf.Lift.Closure>,
  +sigs: List<&2, Lw.DefSig>,
  +labs: List<&2, Lw.NameEntry>,
  +all_closures: List<&2, Lf.Lift.Closure>,
  +next_id: U32
) -> Lw.LowerBookOut:
  match cs:
    case Nil{}:
      Lw.LowerBookOut{[], [], [], 0n, True{}}
    case Con{Lf.Lift.Closure{+nm, tidx, fi, pq, el, bd}, rest}:
      +mu = Bump.compile_closure_unit(sigs, labs, all_closures, Lf.Lift.Closure{nm, tidx, fi, pq, el, bd}, next_id)
      Bump.compile_closures.cons(nm, mu,
        Bump.compile_closures.go(rest, sigs, labs, all_closures, U32.add(next_id, 1)))

def Bump.machine_name() -> List<&2, Word(8n)>:
  [Em.Emit.b(36), Em.Emit.b(115), Em.Emit.b(99), Em.Emit.b(99)]

def Bump.link_with_shared(
  +defs_out: Lw.LowerBookOut,
  +clos_out: Lw.LowerBookOut,
  shared_mu: Maybe<&2, BkEnd.CompiledUnit>,
  +shared_ar: Nat,
  closure_fns: List<&2, U32>,
  msig: Maybe<&2, Lw.DefSig>
) -> Maybe<&2, List<&2, Word(8n)>>:
  match defs_out clos_out shared_mu msig:
    case Lw.LowerBookOut{us1, ts1, nms1, ma1, True{}} Lw.LowerBookOut{us2, ts2, nms2, ma2, True{}} Some{um} Some{sig}:
      +us12 = List.append(&2, BkEnd.CompiledUnit, us1, us2)
      +us_pre = List.append(&2, BkEnd.CompiledUnit, us12, [um])
      +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us_pre)))
      +all_us = List.append(&2, BkEnd.CompiledUnit, us_pre, [Rc.Rc.entry_wrapper(sig)])
      +all_ts = List.append(&2, U32, Rt.Rt.type_indices(),
        List.append(&2, U32, ts1,
          List.append(&2, U32, ts2, [Lw.Lower.arity_type_idx(shared_ar), 4])))
      +all_nms = List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(),
        List.append(&2, List<&2, Word(8n)>, nms1,
          List.append(&2, List<&2, Word(8n)>, nms2, [Bump.machine_name(), Pg.Program.name.main()])))
      Some{ET.EmitTable.link_with_table(
        Nat.max(3n, Nat.max(ma1, Nat.max(ma2, shared_ar))),
        2, all_ts, closure_fns, Rt.Rt.bodies(entry_fn), all_us, all_nms
      )}
    case _ _ _ _:
      None{}

def Bump.link_no_shared(
  +defs_out: Lw.LowerBookOut,
  +clos_out: Lw.LowerBookOut,
  closure_fns: List<&2, U32>,
  msig: Maybe<&2, Lw.DefSig>
) -> Maybe<&2, List<&2, Word(8n)>>:
  match defs_out clos_out msig:
    case Lw.LowerBookOut{us1, ts1, nms1, ma1, True{}} Lw.LowerBookOut{us2, ts2, nms2, ma2, True{}} Some{sig}:
      +us12 = List.append(&2, BkEnd.CompiledUnit, us1, us2)
      +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us12)))
      +all_us = List.append(&2, BkEnd.CompiledUnit, us12, [Rc.Rc.entry_wrapper(sig)])
      +all_ts = List.append(&2, U32, Rt.Rt.type_indices(),
        List.append(&2, U32, ts1, List.append(&2, U32, ts2, [4])))
      +all_nms = List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(),
        List.append(&2, List<&2, Word(8n)>, nms1,
          List.append(&2, List<&2, Word(8n)>, nms2, [Pg.Program.name.main()])))
      Some{ET.EmitTable.link_with_table(
        Nat.max(3n, Nat.max(ma1, ma2)),
        2, all_ts, closure_fns, Rt.Rt.bodies(entry_fn), all_us, all_nms
      )}
    case _ _ _:
      None{}

def Bump.compile_lifted.link(
  need_shared: Bool,
  +bump_ds: List<&2, Bk.Def>,
  +scc: List<&2, Bump.SccEntry>,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  closure_fns: List<&2, U32>,
  defs_out: Lw.LowerBookOut,
  clos_out: Lw.LowerBookOut,
  shared_id: U32,
  msig: Maybe<&2, Lw.DefSig>
) -> Maybe<&2, List<&2, Word(8n)>>:
  match need_shared:
    case False{}:
      Bump.link_no_shared(defs_out, clos_out, closure_fns, msig)
    case True{}:
      +shared_ar = {1n+Bump.max_arity_defs(bump_ds) : Nat}
      +shared_mu = Bump.compile_machine_unit(bump_ds, scc, sigs, labs, closures, False{}, shared_id)
      Bump.link_with_shared(defs_out, clos_out, shared_mu, shared_ar, closure_fns, msig)

def Bump.compile_lifted(+labs: List<&2, Lw.NameEntry>, res: Lf.Lift.Result) -> Maybe<&2, List<&2, Word(8n)>>:
  match res:
    case Lf.Lift.Result{+ds1, +sigs, +closures, +closure_fns}:
      +msig = Lw.Lower.lookup_sig(sigs, Pg.Program.name.main())
      +plans = An.Analysis.plan_book(ds1)
      +bump_ds = Bump.collect_bump_defs(ds1, plans)
      +scc = Bump.build_scc_entries.go(bump_ds, 0)
      +n_ds = List.length(&2, Bk.Def, ds1)
      +n_cl = List.length(&2, Lf.Lift.Closure, closures)
      +shared_id = U32.from_nat(Nat.add(n_ds, n_cl))
      +machine_fn_idx = U32.add(Em.Emit.fn.user_base(), shared_id)
      +defs_out = Bump.compile_defs.go(ds1, plans, bump_ds, scc, sigs, labs, closures, machine_fn_idx, 0)
      +clos_out = Bump.compile_closures.go(closures, sigs, labs, closures, U32.from_nat(n_ds))
      +need_shared = Nat.is_le(2n, List.length(&2, Bk.Def, bump_ds))
      Bump.compile_lifted.link(need_shared, bump_ds, scc, sigs, labs, closures, closure_fns, defs_out, clos_out, shared_id, msig)

def Bump.compile_slice2.if(ok: Bool, +ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Bump.compile_lifted(Lw.Lower.build_labs(ds), Lf.Lift.book(ds))

# Compile a Slice 2 book (arbitrary non-tail recursion, mutual recursion, deep
# chains > 10 frames, TRMC, nested lambdas, partial applications, higher-order
# `call_ref` closures) to a validated Wasm 3.0 binary in <= 16 Wasm frames!
def Bump.compile_slice2(ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  +live_ds = An.Analysis.prune_live(ds)
  +msig = Lw.Lower.lookup_sig(Lf.Lift.collect_sigs(live_ds, Em.Emit.fn.user_base()), Pg.Program.name.main())
  Bump.compile_slice2.if(Rc.Rc.sig_is_main_bytes(msig), live_ds)

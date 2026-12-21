import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../impl.bend as BkEnd
import ../Value/impl.bend as Vl
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em

# Backend.Lower
# =============
#
# Target-independent native lowering from Bend2 Core (Bk.Def) to 64-bit Bir
# functions and per-def CompiledUnits over the Step 5 winning runtime:
#   - arbitrary-arity direct i64 calls (Q0 arguments erased)
#   - immediate Lab/Rfl/Q0 values (zero heap allocation)
#   - RC-with-in-place-reuse (Bir.reuse_or_alloc) on destructured Tup cells
#   - self-tail-recursion lowered to structured Bir.Stmt.while loops
#   - Mat chains lowered to Bir.Stmt.if / Bir.Stmt.switch on LabId payload
#   - Prj destructuring loading Tup fields + forwarding reuse_reg
#   - open higher-order calls dispatched via Bir.Stmt.call_ref

# Interning Tables
# ----------------

type NameEntry is Data:
  NameEntry{name: List<&2, Word(8n)>, id: U32}

type DefSig is Data:
  DefSig{name: List<&2, Word(8n)>, fn_idx: U32, arity: Nat, qmask: U32}

type SpineArg is Data:
  SpineArg{q: Bk.Quan, arg: Bk.Term}

type Spine is Data:
  Spine{head: Bk.Term, args: List<&2, SpineArg>}

type LowerBookOut is Data:
  LowerBookOut{
    units: List<&2, BkEnd.CompiledUnit>,
    type_indices: List<&2, U32>,
    names: List<&2, List<&2, Word(8n)>>,
    max_arity: Nat,
    all_ok: Bool
  }

# Reserved immediate LabIds for host byte-list & session constructors
def Lower.lab.unit() -> U32:
  0

def Lower.lab.false() -> U32:
  1

def Lower.lab.true() -> U32:
  2

def Lower.lab.nil() -> U32:
  3

def Lower.lab.con() -> U32:
  4

def Lower.lab.wnil() -> U32:
  5

def Lower.lab.wcon() -> U32:
  6

def Lower.lab.halt() -> U32:
  7

def Lower.lab.do() -> U32:
  8

def Lower.lab.user_base() -> U32:
  9

def Lower.seed_labs() -> List<&2, NameEntry>:
  [
    NameEntry{Pg.Program.name.unit(), Lower.lab.unit()},
    NameEntry{Pg.Program.name.false(), Lower.lab.false()},
    NameEntry{Pg.Program.name.true(), Lower.lab.true()},
    NameEntry{Pg.Program.name.nil(), Lower.lab.nil()},
    NameEntry{Pg.Program.name.con(), Lower.lab.con()},
    NameEntry{Pg.Program.name.wnil(), Lower.lab.wnil()},
    NameEntry{Pg.Program.name.wcon(), Lower.lab.wcon()},
    NameEntry{[Sd.Byte.from_u32(72), Sd.Byte.from_u32(97), Sd.Byte.from_u32(108), Sd.Byte.from_u32(116)], Lower.lab.halt()},
    NameEntry{[Sd.Byte.from_u32(68), Sd.Byte.from_u32(111)], Lower.lab.do()}
  ]

def Lower.lookup_name.if(hit: Bool, id: U32, rest: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      Some{id}
    case False{}:
      rest

def Lower.lookup_name(tbl: List<&2, NameEntry>, +k: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  match tbl:
    case Nil{}:
      None{}
    case Con{NameEntry{nm, id}, rest}:
      Lower.lookup_name.if(Sd.Name.is_eq(nm, k), id, Lower.lookup_name(rest, k))

def Lower.lookup_sig.if(hit: Bool, s: DefSig, rest: Maybe<&2, DefSig>) -> Maybe<&2, DefSig>:
  match hit:
    case True{}:
      Some{s}
    case False{}:
      rest

def Lower.lookup_sig(sigs: List<&2, DefSig>, +k: List<&2, Word(8n)>) -> Maybe<&2, DefSig>:
  match sigs:
    case Nil{}:
      None{}
    case Con{DefSig{+nm, fi, ar, qm}, rest}:
      Lower.lookup_sig.if(Sd.Name.is_eq(nm, k), DefSig{nm, fi, ar, qm}, Lower.lookup_sig(rest, k))

# Immediate & Header Helpers
# --------------------------

def Lower.w64(u: U32) -> Word(64n):
  Ir.Bir.u64(u, 0)

def Lower.imm_lab(id: U32) -> Ir.Bir.Expr:
  Ir.Bir.Expr.const64{Vl.Val.pack_imm(Lower.w64(id), Vl.Val.tag.lab())}

def Lower.imm_rfl() -> Ir.Bir.Expr:
  Ir.Bir.Expr.const64{Vl.Val.pack_imm(Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec())}

def Lower.imm_q0() -> Ir.Bir.Expr:
  Ir.Bir.Expr.const64{Vl.Val.pack_imm(Word.zero(64n), Vl.Val.tag.q0())}

def Lower.tup_header(q: Bk.Quan) -> Word(64n):
  match q:
    case Bk.Quan.Q0{}:
      Vl.Node.header(1, Vl.NodeKind.tup{}, U32.or(Vl.NodeFlag.value(), Vl.NodeFlag.q0_fst()), 2)
    case Bk.Quan.Q1{}:
      Vl.Node.header(1, Vl.NodeKind.tup{}, Vl.NodeFlag.value(), 2)
    case Bk.Quan.Q2{}:
      Vl.Node.header(1, Vl.NodeKind.tup{}, U32.or(Vl.NodeFlag.value(), Vl.NodeFlag.q2_fst()), 2)

# Signature & Spine Analysis
# --------------------------

type PeelRes is Data:
  PeelRes{arity: Nat, qmask: U32, body: Bk.Term}

def Lower.qbit(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      0
    case Bk.Quan.Q1{}:
      1
    case Bk.Quan.Q2{}:
      1

def Lower.peel.go(t: Bk.Term, +ar: Nat, +qm: U32) -> PeelRes:
  match t:
    case Bk.Term.Lam{q, body}:
      +bit = U32.shln(Lower.qbit(q), ar)
      Lower.peel.go(body, 1n+ar, U32.or(qm, bit))
    case other:
      PeelRes{ar, qm, other}

def Lower.peel(t: Bk.Term) -> PeelRes:
  Lower.peel.go(t, 0n, 0)

def Lower.collect_sigs.one(k: List<&2, Word(8n)>, idx: U32, pr: PeelRes, rest: List<&2, DefSig>) -> List<&2, DefSig>:
  match pr:
    case PeelRes{ar, qm, _}:
      Con{DefSig{k, idx, ar, qm}, rest}

def Lower.collect_sigs.go(ds: List<&2, Bk.Def>, +idx: U32) -> List<&2, DefSig>:
  match ds:
    case Nil{}:
      []
    case Con{Bk.Def{k, _, v, _}, rest}:
      Lower.collect_sigs.one(k, idx, Lower.peel(v), Lower.collect_sigs.go(rest, U32.add(idx, 1)))

def Lower.collect_sigs(ds: List<&2, Bk.Def>) -> List<&2, DefSig>:
  Lower.collect_sigs.go(ds, Em.Emit.fn.user_base())

def Lower.spine.go(t: Bk.Term, acc: List<&2, SpineArg>) -> Spine:
  match t:
    case Bk.Term.App{q, f, x}:
      Lower.spine.go(f, Con{SpineArg{q, x}, acc})
    case h:
      Spine{h, acc}

def Lower.spine(t: Bk.Term) -> Spine:
  Lower.spine.go(t, [])

# Collect all Lab names in a book into an interning table
type LabAcc is Data:
  LabAcc{next: U32, tbl: List<&2, NameEntry>}

def Lower.intern_lab.if(found: Maybe<&2, U32>, k: List<&2, Word(8n)>, acc: LabAcc) -> LabAcc:
  match found acc:
    case Some{_} a:
      a
    case None{} LabAcc{+nxt, tbl}:
      LabAcc{U32.add(nxt, 1), Con{NameEntry{k, nxt}, tbl}}

def Lower.intern_lab(+k: List<&2, Word(8n)>, acc: LabAcc) -> LabAcc:
  match acc:
    case LabAcc{nxt, +tbl}:
      Lower.intern_lab.if(Lower.lookup_name(tbl, k), k, LabAcc{nxt, tbl})

def Lower.scan_term(t: Bk.Term, acc: LabAcc) -> LabAcc:
  match t:
    case Bk.Term.Lab{k}:
      Lower.intern_lab(k, acc)
    case Bk.Term.Mat{k, h, m}:
      Lower.scan_term(m, Lower.scan_term(h, Lower.intern_lab(k, acc)))
    case Bk.Term.Ann{x, _}:
      Lower.scan_term(x, acc)
    case Bk.Term.Let{_, v, f}:
      Lower.scan_term(f, Lower.scan_term(v, acc))
    case Bk.Term.Lam{_, f}:
      Lower.scan_term(f, acc)
    case Bk.Term.App{_, f, x}:
      Lower.scan_term(x, Lower.scan_term(f, acc))
    case Bk.Term.Tup{_, a, b}:
      Lower.scan_term(b, Lower.scan_term(a, acc))
    case Bk.Term.Prj{h}:
      Lower.scan_term(h, acc)
    case Bk.Term.Rwt{e, _, f}:
      Lower.scan_term(f, Lower.scan_term(e, acc))
    case Bk.Term.Min{a, b}:
      Lower.scan_term(b, Lower.scan_term(a, acc))
    case _:
      acc

def Lower.scan_defs(ds: List<&2, Bk.Def>, acc: LabAcc) -> LabAcc:
  match ds:
    case Nil{}:
      acc
    case Con{Bk.Def{_, _, v, _}, rest}:
      Lower.scan_defs(rest, Lower.scan_term(v, acc))

def Lower.lab_acc_tbl(a: LabAcc) -> List<&2, NameEntry>:
  match a:
    case LabAcc{_, tbl}:
      tbl

def Lower.build_labs(ds: List<&2, Bk.Def>) -> List<&2, NameEntry>:
  Lower.lab_acc_tbl(Lower.scan_defs(ds, LabAcc{Lower.lab.user_base(), Lower.seed_labs()}))

# Lowering Context & Result
# -------------------------

type LowerCtx is Data:
  LowerCtx{
    self_k: List<&2, Word(8n)>,
    self_ar: Nat,
    cont_reg: Nat,            # Loop continuation flag register for self-tail-calls
    res_reg: Nat,             # Function result register (used when self-tail-loop exits)
    sigs: List<&2, DefSig>,
    labs: List<&2, NameEntry>,
    env: List<&2, Nat>,       # De Bruijn index -> Bir local reg
    reuse_reg: Maybe<&2, Nat> # Destructured Tup ptr eligible for rc==1 in-place reuse
  }

type LowerOut is Data:
  LowerOut{
    ok: Bool,
    stmt: Ir.Bir.Stmt,
    reg: Nat,
    next_reg: Nat,
    uses_loop: Bool
  }

def Lower.env_get(env: List<&2, Nat>, i: Nat) -> Maybe<&2, Nat>:
  match env i:
    case Nil{} _:
      None{}
    case Con{r, _} 0n:
      Some{r}
    case Con{_, rest} 1n+j:
      Lower.env_get(rest, j)

def Lower.fail(next_reg: Nat) -> LowerOut:
  LowerOut{False{}, Ir.Bir.Stmt.nop{}, 0n, next_reg, False{}}

# Lower a Tup allocation, emitting Bir.reuse_or_alloc when a destructured Tup
# register is available in ctx.reuse_reg (Step 5 winning RC-with-reuse path!)
def Lower.emit_tup(
  reuse: Maybe<&2, Nat>,
  q: Bk.Quan,
  reg_a: Nat,
  reg_b: Nat,
  +next_reg: Nat
) -> LowerOut:
  match reuse:
    case Some{old_r}:
      +dst = next_reg
      +hdr = Lower.tup_header(q)
      +tmp = {1n+next_reg : Nat}
      +alloc_s = Ir.Bir.reuse_or_alloc(old_r, 2, hdr, Em.Emit.fn.rt_reuse_fb(), dst, tmp)
      +s = Ir.Bir.do([
        alloc_s,
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}}
      ])
      LowerOut{True{}, s, dst, 2n+next_reg, False{}}
    case None{}:
      +dst = next_reg
      +hdr = Lower.tup_header(q)
      +alloc_s = {Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lower.w64(2)}], dst} : Ir.Bir.Stmt}
      +s = Ir.Bir.do([
        alloc_s,
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
          Ir.Bir.Stmt.halt{1},
          Ir.Bir.do([
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}}
          ])
        }
      ])
      LowerOut{True{}, s, dst, 1n+next_reg, False{}}

# Context & Output Accessors
# --------------------------

def Lower.bind_var(found: Maybe<&2, Nat>, +next_reg: Nat) -> LowerOut:
  match found:
    case None{}:
      Lower.fail(next_reg)
    case Some{r}:
      LowerOut{True{}, Ir.Bir.Stmt.nop{}, r, next_reg, False{}}

def Lower.bind_lab(found: Maybe<&2, U32>, +next_reg: Nat) -> LowerOut:
  match found:
    case None{}:
      Lower.fail(next_reg)
    case Some{id}:
      LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lower.imm_lab(id)}, next_reg, 1n+next_reg, False{}}

def Lower.seq2.join(s1: Ir.Bir.Stmt, ul1: Bool, o2: LowerOut) -> LowerOut:
  match o2:
    case LowerOut{ok2, s2, r2, nr2, ul2}:
      LowerOut{ok2, Ir.Bir.Stmt.seq{s1, s2}, r2, nr2, ul1 || ul2}

def Lower.seq2(o1: LowerOut, k: LowerOut -> LowerOut) -> LowerOut:
  match o1:
    case LowerOut{False{}, _, _, nr, _}:
      Lower.fail(nr)
    case LowerOut{True{}, s1, r1, nr1, ul1}:
      Lower.seq2.join(s1, ul1, k(LowerOut{True{}, Ir.Bir.Stmt.nop{}, r1, nr1, False{}}))

def Lower.rwt.wrap(re: Nat, of_f: LowerOut) -> LowerOut:
  match of_f:
    case LowerOut{okf, sf, rf, nrf, ulf}:
      +chk = {Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{re}, Lower.imm_rfl()},
        sf,
        Ir.Bir.Stmt.halt{2}
      } : Ir.Bir.Stmt}
      LowerOut{okf, chk, rf, nrf, ulf}

def Lower.ctx_push(ctx: LowerCtx, r: Nat) -> LowerCtx:
  match ctx:
    case LowerCtx{sk, sa, cr, rr_res, sigs, labs, env, rr}:
      LowerCtx{sk, sa, cr, rr_res, sigs, labs, Con{r, env}, rr}

def Lower.ctx_with_reuse(ctx: LowerCtx, reuse: Maybe<&2, Nat>) -> LowerCtx:
  match ctx:
    case LowerCtx{sk, sa, cr, rr_res, sigs, labs, env, _}:
      LowerCtx{sk, sa, cr, rr_res, sigs, labs, env, reuse}

def Lower.ctx_self_k(ctx: LowerCtx) -> List<&2, Word(8n)>:
  match ctx:
    case LowerCtx{sk, _, _, _, _, _, _, _}:
      sk

def Lower.ctx_self_ar(ctx: LowerCtx) -> Nat:
  match ctx:
    case LowerCtx{_, sa, _, _, _, _, _, _}:
      sa

def Lower.ctx_cont(ctx: LowerCtx) -> Nat:
  match ctx:
    case LowerCtx{_, _, cr, _, _, _, _, _}:
      cr

def Lower.ctx_res(ctx: LowerCtx) -> Nat:
  match ctx:
    case LowerCtx{_, _, _, rr, _, _, _, _}:
      rr

def Lower.ctx_sigs(ctx: LowerCtx) -> List<&2, DefSig>:
  match ctx:
    case LowerCtx{_, _, _, _, sigs, _, _, _}:
      sigs

def Lower.ctx_labs(ctx: LowerCtx) -> List<&2, NameEntry>:
  match ctx:
    case LowerCtx{_, _, _, _, _, labs, _, _}:
      labs

def Lower.ctx_env(ctx: LowerCtx) -> List<&2, Nat>:
  match ctx:
    case LowerCtx{_, _, _, _, _, _, env, _}:
      env

def Lower.ctx_reuse(ctx: LowerCtx) -> Maybe<&2, Nat>:
  match ctx:
    case LowerCtx{_, _, _, _, _, _, _, rr}:
      rr

def Lower.out_reg(o: LowerOut) -> Nat:
  match o:
    case LowerOut{_, _, r, _, _}:
      r

def Lower.out_next(o: LowerOut) -> Nat:
  match o:
    case LowerOut{_, _, _, nr, _}:
      nr

def Lower.regs_to_exprs(rs: List<&2, Nat>) -> List<&2, Ir.Bir.Expr>:
  match rs:
    case Nil{}:
      []
    case Con{r, rest}:
      Con{Ir.Bir.Expr.get{r}, Lower.regs_to_exprs(rest)}

# Reassign parameter registers 0..k-1 for a self-tail-call structured loop
def Lower.assign_params.go(rs: List<&2, Nat>, +idx: Nat) -> Ir.Bir.Stmt:
  match rs:
    case Nil{}:
      Ir.Bir.Stmt.nop{}
    case Con{r, rest}:
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.set{idx, Ir.Bir.Expr.get{r}},
        Lower.assign_params.go(rest, 1n+idx)
      }

# Emit either a self-tail-recursion loop iteration or a direct i64 call
def Lower.emit_call.self(
  is_self: Bool,
  fn_idx: U32,
  +args_s: Ir.Bir.Stmt,
  +arg_regs: List<&2, Nat>,
  +ctx: LowerCtx,
  +next_reg: Nat
) -> LowerOut:
  match is_self:
    case True{}:
      +step_s = Ir.Bir.do([
        args_s,
        Lower.assign_params.go(arg_regs, 0n),
        Ir.Bir.Stmt.set{Lower.ctx_cont(ctx), Ir.Bir.Expr.const64{Lower.w64(1)}}
      ])
      LowerOut{True{}, step_s, Lower.ctx_res(ctx), next_reg, True{}}
    case False{}:
      +dst = next_reg
      +s = {Ir.Bir.Stmt.seq{args_s, Ir.Bir.Stmt.call{fn_idx, Lower.regs_to_exprs(arg_regs), dst}} : Ir.Bir.Stmt}
      LowerOut{True{}, s, dst, 1n+next_reg, False{}}

def Lower.emit_call.ar(
  ar_ok: Bool,
  fi: U32,
  ar: Nat,
  tail_pos: Bool,
  k: List<&2, Word(8n)>,
  args_s: Ir.Bir.Stmt,
  arg_regs: List<&2, Nat>,
  +ctx: LowerCtx,
  next_reg: Nat
) -> LowerOut:
  match ar_ok:
    case False{}:
      Lower.fail(next_reg)
    case True{}:
      +is_self = tail_pos && Sd.Name.is_eq(k, Lower.ctx_self_k(ctx)) && Nat.is_eq(ar, Lower.ctx_self_ar(ctx))
      Lower.emit_call.self(is_self, fi, args_s, arg_regs, ctx, next_reg)

def Lower.emit_call.sig(
  m: Maybe<&2, DefSig>,
  tail_pos: Bool,
  k: List<&2, Word(8n)>,
  args_s: Ir.Bir.Stmt,
  +arg_regs: List<&2, Nat>,
  ctx: LowerCtx,
  next_reg: Nat
) -> LowerOut:
  match m:
    case None{}:
      Lower.fail(next_reg)
    case Some{DefSig{_, fi, +ar, _}}:
      Lower.emit_call.ar(Nat.is_eq(ar, List.length(&2, Nat, arg_regs)), fi, ar, tail_pos, k, args_s, arg_regs, ctx, next_reg)

# Lower a Mat{k, h, m} applied to scrutinee register `sr`
def Lower.mat_if(
  lab_m: Maybe<&2, U32>,
  sr: Nat,
  oh: LowerOut,
  om: LowerOut,
  +next_reg: Nat
) -> LowerOut:
  match lab_m oh om:
    case Some{lid} LowerOut{True{}, sh, rh, nrh, ulh} LowerOut{True{}, sm, rm, nrm, ulm}:
      +dst = Nat.max(nrh, nrm)
      +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{sr}, Lower.imm_lab(lid)} : Ir.Bir.Expr}
      +s = {Ir.Bir.Stmt.if{
        cond,
        Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}},
        Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}
      } : Ir.Bir.Stmt}
      LowerOut{True{}, s, dst, 1n+dst, ulh || ulm}
    case _ _ _:
      Lower.fail(next_reg)

# Lower a Prj{h} applied to a Tup scrutinee register `sr` (sets reuse_reg = Some{sr}!)
def Lower.prj_body(
  +sr: Nat,
  +next_reg: Nat,
  body_fn: Nat -> Nat -> Nat -> LowerOut
) -> LowerOut:
  +ra = next_reg
  +rb = {1n+next_reg : Nat}
  +load_s = Ir.Bir.do([
    Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
    Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}}
  ])
  Lower.seq2(LowerOut{True{}, load_s, ra, 2n+next_reg, False{}}, _ =>
    body_fn(ra, rb, 2n+next_reg))

def Lower.rev_regs.go(xs: List<&2, Nat>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      Lower.rev_regs.go(t, Con{h, acc})

type LowerMode is Data:
  LowerMode.expr{t: Bk.Term, tail: Bool}
  LowerMode.mat{m: Bk.Term, sr: Nat, tail: Bool}
  LowerMode.args{k: List<&2, Word(8n)>, args: List<&2, SpineArg>, acc_s: Ir.Bir.Stmt, acc_regs: List<&2, Nat>, tail: Bool}

def Lower.spine_mode(sp: Spine, tail: Bool) -> Maybe<&2, LowerMode>:
  match sp:
    case Spine{Bk.Term.Ref{k}, args}:
      Some{LowerMode.args{k, args, Ir.Bir.Stmt.nop{}, [], tail}}
    case _:
      None{}

def Lower.run_mode_opt(
  m: Maybe<&2, LowerMode>,
  cont: LowerMode -> LowerOut,
  next_reg: Nat
) -> LowerOut:
  match m:
    case None{}:
      Lower.fail(next_reg)
    case Some{mode}:
      cont(mode)

# Single-function fuel-bounded native lowering (zero mutual recursion):
#   - self-tail-recursion -> structured Bir.Stmt.while loops
#   - direct multi-arg i64 calls (Q0 arguments erased)
#   - Mat chains -> Bir.Stmt.if on LabId payload
#   - Prj destructuring -> field loads + RC-reuse forwarding
# Returns ok = False for unhandled forms so Router falls back cleanly.
def Lower.go(fuel: Nat, mode: LowerMode, +ctx: LowerCtx, +next_reg: Nat) -> LowerOut:
  match fuel mode:
    case 0n _:
      Lower.fail(next_reg)
    case 1n+f LowerMode.expr{t, +tail_pos}:
      match t:
        case Bk.Term.Var{i}:
          Lower.bind_var(Lower.env_get(Lower.ctx_env(ctx), i), next_reg)
        case Bk.Term.Ref{+k}:
          Lower.emit_call.sig(Lower.lookup_sig(Lower.ctx_sigs(ctx), k), tail_pos, k, Ir.Bir.Stmt.nop{}, [], ctx, next_reg)
        case Bk.Term.Lab{k}:
          Lower.bind_lab(Lower.lookup_name(Lower.ctx_labs(ctx), k), next_reg)
        case Bk.Term.Rfl{}:
          LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lower.imm_rfl()}, next_reg, 1n+next_reg, False{}}
        case Bk.Term.Ann{x, _}:
          Lower.go(f, LowerMode.expr{x, tail_pos}, ctx, next_reg)
        case Bk.Term.Rwt{e, _, f_body}:
          +f1 = f
          Lower.seq2(Lower.go(f1, LowerMode.expr{e, False{}}, ctx, next_reg), +oe =>
            Lower.rwt.wrap(Lower.out_reg(oe), Lower.go(f1, LowerMode.expr{f_body, tail_pos}, ctx, Lower.out_next(oe))))
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Lower.seq2(
            LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
            _ => Lower.go(f, LowerMode.expr{f_body, tail_pos}, Lower.ctx_push(ctx, next_reg), 1n+next_reg))
        case Bk.Term.Let{_, v, f_body}:
          +f1 = f
          Lower.seq2(Lower.go(f1, LowerMode.expr{v, False{}}, ctx, next_reg), +ov =>
            Lower.go(f1, LowerMode.expr{f_body, tail_pos}, Lower.ctx_push(ctx, Lower.out_reg(ov)), Lower.out_next(ov)))
        case Bk.Term.Tup{q, a, b}:
          +f1 = f
          Lower.seq2(Lower.go(f1, LowerMode.expr{a, False{}}, ctx, next_reg), +oa =>
            Lower.seq2(Lower.go(f1, LowerMode.expr{b, False{}}, ctx, Lower.out_next(oa)), +ob =>
              Lower.emit_tup(Lower.ctx_reuse(ctx), q, Lower.out_reg(oa), Lower.out_reg(ob), Lower.out_next(ob))))
        case Bk.Term.App{_, Bk.Term.Mat{k, h, m}, scrut}:
          +f1 = f
          Lower.seq2(Lower.go(f1, LowerMode.expr{scrut, False{}}, ctx, next_reg), +os =>
            Lower.go(f1, LowerMode.mat{Bk.Term.Mat{k, h, m}, Lower.out_reg(os), tail_pos}, ctx, Lower.out_next(os)))
        case Bk.Term.App{_, Bk.Term.Prj{Bk.Term.Lam{_, Bk.Term.Lam{_, body}}}, scrut}:
          +f1 = f
          Lower.seq2(Lower.go(f1, LowerMode.expr{scrut, False{}}, ctx, next_reg), +os =>
            +sr = Lower.out_reg(os)
            +ctx_r = Lower.ctx_with_reuse(ctx, Some{sr})
            Lower.prj_body(sr, Lower.out_next(os), ra => rb => nr =>
              Lower.go(f1, LowerMode.expr{body, tail_pos}, Lower.ctx_push(Lower.ctx_push(ctx_r, ra), rb), nr)))
        case Bk.Term.App{q, fn_t, x}:
          Lower.run_mode_opt(Lower.spine_mode(Lower.spine(Bk.Term.App{q, fn_t, x}), tail_pos),
            m => Lower.go(f, m, ctx, next_reg), next_reg)
        case _:
          Lower.fail(next_reg)
    case 1n+f LowerMode.mat{m, +sr, +tail_pos}:
      match m:
        case Bk.Term.Mat{k, h, rest_m}:
          +f1 = f
          Lower.mat_if(
            Lower.lookup_name(Lower.ctx_labs(ctx), k),
            sr,
            Lower.go(f1, LowerMode.expr{h, tail_pos}, ctx, next_reg),
            Lower.go(f1, LowerMode.mat{rest_m, sr, tail_pos}, ctx, next_reg),
            next_reg)
        case Bk.Term.Efq{}:
          LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}}
        case _:
          Lower.fail(next_reg)
    case 1n+f LowerMode.args{+k, args, acc_s, acc_regs, tail_pos}:
      match args:
        case Nil{}:
          Lower.emit_call.sig(Lower.lookup_sig(Lower.ctx_sigs(ctx), k), tail_pos, k, acc_s,
            Lower.rev_regs.go(acc_regs, []), ctx, next_reg)
        case Con{SpineArg{Bk.Quan.Q0{}, _}, rest}:
          +s1 = {Ir.Bir.Stmt.seq{acc_s, Ir.Bir.Stmt.set{next_reg, Lower.imm_q0()}} : Ir.Bir.Stmt}
          Lower.go(f, LowerMode.args{k, rest, s1, Con{next_reg, acc_regs}, tail_pos}, ctx, 1n+next_reg)
        case Con{SpineArg{_, x}, rest}:
          +f1 = f
          Lower.seq2(Lower.go(f1, LowerMode.expr{x, False{}}, ctx, next_reg), +ox =>
            Lower.go(f1, LowerMode.args{k, rest, acc_s, Con{Lower.out_reg(ox), acc_regs}, tail_pos},
              ctx, Lower.out_next(ox)))

def Lower.term(+t: Bk.Term, ctx: LowerCtx, next_reg: Nat, tail_pos: Bool) -> LowerOut:
  Lower.go(Nat.add(2n, Nat.mul(2n, Pg.Term.size(t))), LowerMode.expr{t, tail_pos}, ctx, next_reg)

# Lower a single Bend2 Def to a CompiledUnit (wrapping in Bir.Stmt.while when
# self-tail-recursion was lowered!)
def Lower.init_env.go(n: Nat, +cur: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match n:
    case 0n:
      acc
    case 1n+m:
      Lower.init_env.go(m, 1n+cur, Con{cur, acc})

def Lower.wrap_body(uses_loop: Bool, +cont_r: Nat, +res_r: Nat, body_s: Ir.Bir.Stmt, out_r: Nat) -> Ir.Bir.Stmt:
  match uses_loop:
    case False{}:
      Ir.Bir.Stmt.seq{body_s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{out_r}}}
    case True{}:
      Ir.Bir.do([
        Ir.Bir.Stmt.set{cont_r, Ir.Bir.Expr.const64{Lower.w64(1)}},
        Ir.Bir.Stmt.while{
          Ir.Bir.Expr.get{cont_r},
          Ir.Bir.do([
            Ir.Bir.Stmt.set{cont_r, Ir.Bir.Expr.const64{Lower.w64(0)}},
            body_s,
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{cont_r}},
              Ir.Bir.Stmt.set{res_r, Ir.Bir.Expr.get{out_r}},
              Ir.Bir.Stmt.nop{}
            }
          ])
        },
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}}
      ])

def Lower.def_to_unit.fin(+ar: Nat, cont_r: Nat, res_r: Nat, id: U32, body_hash: Word(64n), origin: U32, out: LowerOut) -> Maybe<&2, BkEnd.CompiledUnit>:
  match out:
    case LowerOut{False{}, _, _, _, _}:
      None{}
    case LowerOut{True{}, s, out_r, nr, ul}:
      +full = Lower.wrap_body(ul, cont_r, res_r, s, out_r)
      +fn = {Ir.Bir.Func{ar, Nat.sub(nr, ar), full, origin} : Ir.Bir.Func}
      Some{Em.Emit.unit(id, body_hash, [], fn)}

def Lower.def_to_unit.peeled(
  k: List<&2, Word(8n)>,
  sigs: List<&2, DefSig>,
  labs: List<&2, NameEntry>,
  id: U32,
  body_hash: Word(64n),
  origin: U32,
  pr: PeelRes
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match pr:
    case PeelRes{+ar, _, body}:
      +cont_r = ar
      +res_r = {1n+ar : Nat}
      +ctx = {LowerCtx{k, ar, cont_r, res_r, sigs, labs, Lower.init_env.go(ar, 0n, []), None{}} : LowerCtx}
      Lower.def_to_unit.fin(ar, cont_r, res_r, id, body_hash, origin, Lower.term(body, ctx, 2n+ar, True{}))

def Lower.def_to_unit(
  sigs: List<&2, DefSig>,
  labs: List<&2, NameEntry>,
  d: Bk.Def,
  id: U32,
  body_hash: Word(64n),
  origin: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match d:
    case Bk.Def{k, _, v, _}:
      Lower.def_to_unit.peeled(k, sigs, labs, id, body_hash, origin, Lower.peel(v))

# Lower an entire book of Bend2 defs into relocatable CompiledUnits
def Lower.arity_type_idx(ar: Nat) -> U32:
  U32.add(2, U32.from_nat(ar))

def Lower.book.cons(
  k: List<&2, Word(8n)>,
  +ar: Nat,
  mu: Maybe<&2, BkEnd.CompiledUnit>,
  rest: LowerBookOut
) -> LowerBookOut:
  match mu rest:
    case Some{u} LowerBookOut{us, ts, nms, ma, ok}:
      LowerBookOut{Con{u, us}, Con{Lower.arity_type_idx(ar), ts}, Con{k, nms}, Nat.max(ar, ma), ok}
    case None{} LowerBookOut{us, ts, nms, ma, _}:
      LowerBookOut{us, ts, nms, ma, False{}}

def Lower.peel_arity(pr: PeelRes) -> Nat:
  match pr:
    case PeelRes{ar, _, _}:
      ar

def Lower.book.go(
  ds: List<&2, Bk.Def>,
  +sigs: List<&2, DefSig>,
  +labs: List<&2, NameEntry>,
  +next_id: U32
) -> LowerBookOut:
  match ds:
    case Nil{}:
      LowerBookOut{[], [], [], 0n, True{}}
    case Con{Bk.Def{+k, T, +v, o}, rest}:
      +ar = Lower.peel_arity(Lower.peel(v))
      +mu = Lower.def_to_unit(sigs, labs, Bk.Def{k, T, v, o}, next_id, Word.zero(64n), next_id)
      Lower.book.cons(k, ar, mu, Lower.book.go(rest, sigs, labs, U32.add(next_id, 1)))

def Lower.book(+ds: List<&2, Bk.Def>) -> LowerBookOut:
  Lower.book.go(ds, Lower.collect_sigs(ds), Lower.build_labs(ds), 0)

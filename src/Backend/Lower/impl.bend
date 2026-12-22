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

def Lower.lab.q0() -> U32:
  9

def Lower.lab.q1() -> U32:
  10

def Lower.lab.q2() -> U32:
  11

def Lower.lab.user_base() -> U32:
  12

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
    NameEntry{[Sd.Byte.from_u32(68), Sd.Byte.from_u32(111)], Lower.lab.do()},
    NameEntry{[Sd.Byte.from_u32(81), Sd.Byte.from_u32(48)], Lower.lab.q0()},
    NameEntry{[Sd.Byte.from_u32(81), Sd.Byte.from_u32(49)], Lower.lab.q1()},
    NameEntry{[Sd.Byte.from_u32(81), Sd.Byte.from_u32(50)], Lower.lab.q2()}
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

def Lower.tup_q1_lo() -> U32:
  U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.tup{}), 24n), U32.shln(Vl.NodeFlag.value(), 16n)), 2)

def Lower.is_live(q: Bk.Quan) -> Bool:
  match q:
    case Bk.Quan.Q0{}:
      False{}
    case Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{}:
      True{}

def Lower.lives_as(p: Bk.Quan, q: Bk.Quan) -> Bool:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      True{}
    case Bk.Quan.Q0{} _:
      False{}
    case _ Bk.Quan.Q0{}:
      False{}
    case _ _:
      True{}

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
    cont_reg: Nat,             # Loop continuation flag register for self-tail-calls
    res_reg: Nat,              # Function result register (used when self-tail-loop exits)
    sigs: List<&2, DefSig>,
    labs: List<&2, NameEntry>,
    env: List<&2, Nat>,        # De Bruijn index -> Bir local reg
    reuse_reg: Maybe<&2, Nat>, # Destructured Tup ptr eligible for rc==1 in-place reuse
    clos_idx: Maybe<&2, U32>   # Optional table 0 slot for a lifted nested Lam closure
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

# Quantity Meet (Bk.Term.Min) Lowering
# ------------------------------------

def Lower.is_quan_expr(+r: Nat) -> Ir.Bir.Expr:
  Ir.Bir.Expr.op{Ir.Bir.Op.or{},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{r}, Lower.imm_lab(Lower.lab.q0())},
    Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{r}, Lower.imm_lab(Lower.lab.q1())},
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{r}, Lower.imm_lab(Lower.lab.q2())}}}

# Exact quantity meet: Q2 identity, Q0 absorbing, Q1 /\ Q1 = Q1; halts 2 on
# non-quantity labels. Since imm_lab(q0) < imm_lab(q1) < imm_lab(q2), meet is
# unsigned minimum once both operands are validated as quantity labels.
def Lower.emit_min(+ra: Nat, +rb: Nat, +next_reg: Nat) -> LowerOut:
  +dst = next_reg
  +both_ok = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Lower.is_quan_expr(ra), Lower.is_quan_expr(rb)} : Ir.Bir.Expr}
  +pick = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{ra}, Ir.Bir.Expr.get{rb}},
    Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{ra}},
    Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rb}}
  } : Ir.Bir.Stmt}
  +s = {Ir.Bir.Stmt.if{both_ok, pick, Ir.Bir.Stmt.halt{2}} : Ir.Bir.Stmt}
  LowerOut{True{}, s, dst, 1n+next_reg, False{}}

# Closure Allocation & Open Higher-Order Dispatch (Bir.Stmt.call_ref)
# -------------------------------------------------------------------

def Lower.store_env.go(+dst: Nat, rs: List<&2, Nat>, +off: U32) -> Ir.Bir.Stmt:
  match rs:
    case Nil{}:
      Ir.Bir.Stmt.nop{}
    case Con{r, rest}:
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, off, Ir.Bir.Expr.get{r}},
        Lower.store_env.go(dst, rest, U32.add(off, 8))
      }

# Allocate a NodeKind.closure heap node: [hdr, table_fn_idx, env_0, env_1, ...]
def Lower.emit_closure_alloc(
  fn_idx: U32,
  +env_regs: List<&2, Nat>,
  +next_reg: Nat
) -> LowerOut:
  +dst = next_reg
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, env_regs)))
  +hdr = Vl.Node.header(1, Vl.NodeKind.closure{}, Vl.NodeFlag.value(), arity)
  +s = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lower.w64(arity)}], dst},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}},
      Ir.Bir.Stmt.halt{1},
      Ir.Bir.do([
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.const64{Lower.w64(fn_idx)}},
        Lower.store_env.go(dst, env_regs, 16)
      ])
    }
  ])
  LowerOut{True{}, s, dst, 1n+next_reg, False{}}

# Open application via typed Wasm 3.0 call_ref (type 4 = (clos_ptr, arg) -> i64).
# Validates fn_r is a non-null NodeKind.closure heap node, else halts with status 2.
def Lower.emit_open_app(+fn_r: Nat, +arg_r: Nat, +next_reg: Nat) -> LowerOut:
  +idx_r = next_reg
  +dst = {1n+next_reg : Nat}
  +is_ptr = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.const64{Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.const64{Word.zero(64n)}}
  } : Ir.Bir.Expr}
  +is_clos = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{fn_r}, 0}, Ir.Bir.Expr.const64{Lower.w64(24)}},
    Ir.Bir.Expr.const64{Lower.w64(Vl.NodeKind.code(Vl.NodeKind.closure{}))}
  } : Ir.Bir.Expr}
  +do_call = Ir.Bir.do([
    Ir.Bir.Stmt.set{idx_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fn_r}, 8}},
    Ir.Bir.Stmt.call_ref{Ir.Bir.Expr.get{idx_r}, 4, [Ir.Bir.Expr.get{fn_r}, Ir.Bir.Expr.get{arg_r}], dst}
  ])
  +s = {Ir.Bir.Stmt.if{
    is_ptr,
    Ir.Bir.Stmt.if{is_clos, do_call, Ir.Bir.Stmt.halt{2}},
    Ir.Bir.Stmt.halt{2}
  } : Ir.Bir.Stmt}
  LowerOut{True{}, s, dst, 2n+next_reg, False{}}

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
    case LowerCtx{sk, sa, cr, rr_res, sigs, labs, env, rr, ci}:
      LowerCtx{sk, sa, cr, rr_res, sigs, labs, Con{r, env}, rr, ci}

def Lower.ctx_with_reuse(ctx: LowerCtx, reuse: Maybe<&2, Nat>) -> LowerCtx:
  match ctx:
    case LowerCtx{sk, sa, cr, rr_res, sigs, labs, env, _, ci}:
      LowerCtx{sk, sa, cr, rr_res, sigs, labs, env, reuse, ci}

def Lower.ctx_self_k(ctx: LowerCtx) -> List<&2, Word(8n)>:
  match ctx:
    case LowerCtx{sk, _, _, _, _, _, _, _, _}:
      sk

def Lower.ctx_self_ar(ctx: LowerCtx) -> Nat:
  match ctx:
    case LowerCtx{_, sa, _, _, _, _, _, _, _}:
      sa

def Lower.ctx_cont(ctx: LowerCtx) -> Nat:
  match ctx:
    case LowerCtx{_, _, cr, _, _, _, _, _, _}:
      cr

def Lower.ctx_res(ctx: LowerCtx) -> Nat:
  match ctx:
    case LowerCtx{_, _, _, rr, _, _, _, _, _}:
      rr

def Lower.ctx_sigs(ctx: LowerCtx) -> List<&2, DefSig>:
  match ctx:
    case LowerCtx{_, _, _, _, sigs, _, _, _, _}:
      sigs

def Lower.ctx_labs(ctx: LowerCtx) -> List<&2, NameEntry>:
  match ctx:
    case LowerCtx{_, _, _, _, _, labs, _, _, _}:
      labs

def Lower.ctx_env(ctx: LowerCtx) -> List<&2, Nat>:
  match ctx:
    case LowerCtx{_, _, _, _, _, _, env, _, _}:
      env

def Lower.ctx_reuse(ctx: LowerCtx) -> Maybe<&2, Nat>:
  match ctx:
    case LowerCtx{_, _, _, _, _, _, _, rr, _}:
      rr

def Lower.ctx_clos_idx(ctx: LowerCtx) -> Maybe<&2, U32>:
  match ctx:
    case LowerCtx{_, _, _, _, _, _, _, _, ci}:
      ci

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

def Lower.copy_from_temps.go(n: Nat, +src: Nat, +dst: Nat) -> Ir.Bir.Stmt:
  match n:
    case 0n:
      Ir.Bir.Stmt.nop{}
    case 1n+m:
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{src}},
        Lower.copy_from_temps.go(m, 1n+src, 1n+dst)
      }

# Emit either a self-tail-recursion loop iteration or a direct i64 call.
# Stages parameter updates through fresh temporaries so swapped params never clobber.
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
      +n = List.length(&2, Nat, arg_regs)
      +step_s = Ir.Bir.do([
        args_s,
        Lower.assign_params.go(arg_regs, next_reg),
        Lower.copy_from_temps.go(n, next_reg, 0n),
        Ir.Bir.Stmt.set{Lower.ctx_cont(ctx), Ir.Bir.Expr.const64{Lower.w64(1)}}
      ])
      LowerOut{True{}, step_s, Lower.ctx_res(ctx), Nat.add(next_reg, n), True{}}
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

def Lower.sig_arity_matches(m: Maybe<&2, DefSig>, n: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{DefSig{_, _, ar, _}}:
      Nat.is_eq(ar, n)

def Lower.saturated_spine_mode.if(hit: Bool, k: List<&2, Word(8n)>, args: List<&2, SpineArg>, tail: Bool) -> Maybe<&2, LowerMode>:
  match hit:
    case True{}:
      Some{LowerMode.args{k, args, Ir.Bir.Stmt.nop{}, [], tail}}
    case False{}:
      None{}

def Lower.saturated_spine_mode(sp: Spine, sigs: List<&2, DefSig>, tail: Bool) -> Maybe<&2, LowerMode>:
  match sp:
    case Spine{Bk.Term.Ref{+k}, +args}:
      Lower.saturated_spine_mode.if(
        Lower.sig_arity_matches(Lower.lookup_sig(sigs, k), List.length(&2, SpineArg, args)),
        k, args, tail)
    case _:
      None{}

def Lower.lam_in_ctx(m: Maybe<&2, U32>, env: List<&2, Nat>, next_reg: Nat) -> LowerOut:
  match m:
    case None{}:
      Lower.fail(next_reg)
    case Some{tidx}:
      Lower.emit_closure_alloc(tidx, env, next_reg)

def Lower.live_guard(live: Bool, +next_reg: Nat, cont: Unit -> LowerOut) -> LowerOut:
  match live:
    case False{}:
      LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}}
    case True{}:
      cont(Unit{})

def Lower.by_live(live: Bool, on_q0: Unit -> LowerOut, on_live: Unit -> LowerOut) -> LowerOut:
  match live:
    case False{}:
      on_q0(Unit{})
    case True{}:
      on_live(Unit{})

def Lower.dispatch_mode(
  m: Maybe<&2, LowerMode>,
  on_some: LowerMode -> LowerOut,
  on_none: Unit -> LowerOut
) -> LowerOut:
  match m:
    case Some{mode}:
      on_some(mode)
    case None{}:
      on_none(Unit{})

def Lower.arg_ctx_reuse(rest: List<&2, SpineArg>, ctx: LowerCtx) -> LowerCtx:
  match rest:
    case Nil{}:
      ctx
    case Con{_, _}:
      Lower.ctx_with_reuse(ctx, None{})

# Single-function fuel-bounded native lowering (zero mutual recursion):
#   - self-tail-recursion -> structured Bir.Stmt.while loops
#   - direct multi-arg i64 calls (Q0 arguments erased)
#   - Min quantity meet -> validated unsigned min on Q0/Q1/Q2 LabIds
#   - Mat chains -> Bir.Stmt.if on LabId payload
#   - Prj destructuring -> field loads + RC-reuse forwarding
#   - Lam beta-redexes, closure allocation, & open App -> Bir.Stmt.call_ref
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
        case Bk.Term.Min{a, b}:
          +f1 = f
          +ctx_nr = Lower.ctx_with_reuse(ctx, None{})
          Lower.seq2(Lower.go(f1, LowerMode.expr{a, False{}}, ctx_nr, next_reg), +oa =>
            Lower.seq2(Lower.go(f1, LowerMode.expr{b, False{}}, ctx_nr, Lower.out_next(oa)), +ob =>
              Lower.emit_min(Lower.out_reg(oa), Lower.out_reg(ob), Lower.out_next(ob))))
        case Bk.Term.Rwt{e, _, f_body}:
          +f1 = f
          +ctx_nr = Lower.ctx_with_reuse(ctx, None{})
          Lower.seq2(Lower.go(f1, LowerMode.expr{e, False{}}, ctx_nr, next_reg), +oe =>
            Lower.rwt.wrap(Lower.out_reg(oe), Lower.go(f1, LowerMode.expr{f_body, tail_pos}, ctx, Lower.out_next(oe))))
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Lower.seq2(
            LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
            _ => Lower.go(f, LowerMode.expr{f_body, tail_pos}, Lower.ctx_push(ctx, next_reg), 1n+next_reg))
        case Bk.Term.Let{_, v, f_body}:
          +f1 = f
          +ctx_nr = Lower.ctx_with_reuse(ctx, None{})
          Lower.seq2(Lower.go(f1, LowerMode.expr{v, False{}}, ctx_nr, next_reg), +ov =>
            Lower.go(f1, LowerMode.expr{f_body, tail_pos}, Lower.ctx_push(ctx, Lower.out_reg(ov)), Lower.out_next(ov)))
        case Bk.Term.Lam{_, _}:
          Lower.lam_in_ctx(Lower.ctx_clos_idx(ctx), Lower.ctx_env(ctx), next_reg)
        case Bk.Term.Tup{q, a, b}:
          +f1 = f
          +ctx_nr = Lower.ctx_with_reuse(ctx, None{})
          Lower.seq2(Lower.go(f1, LowerMode.expr{a, False{}}, ctx_nr, next_reg), +oa =>
            Lower.seq2(Lower.go(f1, LowerMode.expr{b, False{}}, ctx_nr, Lower.out_next(oa)), +ob =>
              Lower.emit_tup(Lower.ctx_reuse(ctx), q, Lower.out_reg(oa), Lower.out_reg(ob), Lower.out_next(ob))))
        case Bk.Term.App{+q, Bk.Term.Lam{p, body}, x}:
          +f1 = f
          +ctx_nr = Lower.ctx_with_reuse(ctx, None{})
          Lower.live_guard(Lower.lives_as(p, q), next_reg, _ =>
            Lower.by_live(Lower.is_live(q),
              _ => Lower.seq2(
                LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
                _ => Lower.go(f1, LowerMode.expr{body, tail_pos}, Lower.ctx_push(ctx, next_reg), 1n+next_reg)),
              _ => Lower.seq2(Lower.go(f1, LowerMode.expr{x, False{}}, ctx_nr, next_reg), +ox =>
                Lower.go(f1, LowerMode.expr{body, tail_pos}, Lower.ctx_push(ctx, Lower.out_reg(ox)), Lower.out_next(ox)))))
        case Bk.Term.App{q, Bk.Term.Mat{k, h, m}, scrut}:
          +f1 = f
          +ctx_nr = Lower.ctx_with_reuse(ctx, None{})
          Lower.live_guard(Lower.is_live(q), next_reg, _ =>
            Lower.seq2(Lower.go(f1, LowerMode.expr{scrut, False{}}, ctx_nr, next_reg), +os =>
              Lower.go(f1, LowerMode.mat{Bk.Term.Mat{k, h, m}, Lower.out_reg(os), tail_pos}, ctx, Lower.out_next(os))))
        case Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Lam{_, Bk.Term.Lam{_, body}}}, scrut}:
          +f1 = f
          +ctx_nr = Lower.ctx_with_reuse(ctx, None{})
          Lower.live_guard(Lower.is_live(q), next_reg, _ =>
            Lower.seq2(Lower.go(f1, LowerMode.expr{scrut, False{}}, ctx_nr, next_reg), +os =>
              +sr = Lower.out_reg(os)
              +ctx_r = Lower.ctx_with_reuse(ctx, Some{sr})
              Lower.prj_body(sr, Lower.out_next(os), ra => rb => nr =>
                Lower.go(f1, LowerMode.expr{body, tail_pos}, Lower.ctx_push(Lower.ctx_push(ctx_r, ra), rb), nr))))
        case Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Ref{+k}}, scrut}:
          +f1 = f
          +ctx_nr = Lower.ctx_with_reuse(ctx, None{})
          Lower.live_guard(Lower.is_live(q), next_reg, _ =>
            Lower.seq2(Lower.go(f1, LowerMode.expr{scrut, False{}}, ctx_nr, next_reg), +os =>
              +sr = Lower.out_reg(os)
              Lower.prj_body(sr, Lower.out_next(os), ra => rb => nr =>
                Lower.emit_call.sig(Lower.lookup_sig(Lower.ctx_sigs(ctx), k), tail_pos, k, Ir.Bir.Stmt.nop{}, [ra, rb], ctx, nr))))
        case Bk.Term.App{+q, +fn_t, +x}:
          +f1 = f
          +ctx_nr = Lower.ctx_with_reuse(ctx, None{})
          Lower.dispatch_mode(
            Lower.saturated_spine_mode(Lower.spine(Bk.Term.App{q, fn_t, x}), Lower.ctx_sigs(ctx), tail_pos),
            m => Lower.go(f1, m, ctx, next_reg),
            _ => Lower.seq2(Lower.go(f1, LowerMode.expr{fn_t, False{}}, ctx_nr, next_reg), +of =>
              Lower.by_live(Lower.is_live(q),
                _ => Lower.seq2(
                  LowerOut{True{}, Ir.Bir.Stmt.set{Lower.out_next(of), Lower.imm_q0()}, Lower.out_next(of), 1n+Lower.out_next(of), False{}},
                  +oq => Lower.emit_open_app(Lower.out_reg(of), Lower.out_reg(oq), Lower.out_next(oq))),
                _ => Lower.seq2(Lower.go(f1, LowerMode.expr{x, False{}}, ctx_nr, Lower.out_next(of)), +ox =>
                  Lower.emit_open_app(Lower.out_reg(of), Lower.out_reg(ox), Lower.out_next(ox))))))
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
        case Con{SpineArg{_, x}, +rest}:
          +f1 = f
          Lower.seq2(Lower.go(f1, LowerMode.expr{x, False{}}, Lower.arg_ctx_reuse(rest, ctx), next_reg), +ox =>
            Lower.go(f1, LowerMode.args{k, rest, acc_s, Con{Lower.out_reg(ox), acc_regs}, tail_pos},
              Lower.ctx_with_reuse(ctx, None{}), Lower.out_next(ox)))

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
      +ctx = {LowerCtx{k, ar, cont_r, res_r, sigs, labs, Lower.init_env.go(ar, 0n, []), None{}, None{}} : LowerCtx}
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

# Lifted Closure Compilation (type 4: (clos_ptr, arg) -> i64)
# -----------------------------------------------------------

def Lower.unpack_env.go(n: Nat, +reg: Nat, +off: U32) -> Ir.Bir.Stmt:
  match n:
    case 0n:
      Ir.Bir.Stmt.nop{}
    case 1n+m:
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.set{reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{0n}, off}},
        Lower.unpack_env.go(m, 1n+reg, U32.add(off, 8))
      }

def Lower.unpack_regs.go(n: Nat, +reg: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      []
    case 1n+m:
      Con{reg, Lower.unpack_regs.go(m, 1n+reg)}

def Lower.closure_to_unit.fin(
  unpack_s: Ir.Bir.Stmt,
  id: U32,
  body_hash: Word(64n),
  origin: U32,
  out: LowerOut
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match out:
    case LowerOut{False{}, _, _, _, _}:
      None{}
    case LowerOut{True{}, body_s, out_r, nr, _}:
      +full = Ir.Bir.do([unpack_s, body_s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{out_r}}])
      Some{Em.Emit.unit(id, body_hash, [], Ir.Bir.Func{2n, Nat.sub(nr, 2n), full, origin})}

# Compile a lifted nested Lam body into a type-4 (clos_ptr, arg) -> i64 unit.
# param 0 = clos_ptr ([hdr, fn_idx, env_0, ...]), param 1 = arg (Var 0).
def Lower.closure_to_unit(
  +env_len: Nat,
  body: Bk.Term,
  sigs: List<&2, DefSig>,
  labs: List<&2, NameEntry>,
  id: U32,
  body_hash: Word(64n),
  origin: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  +unpack_s = Lower.unpack_env.go(env_len, 2n, 16)
  +env = {Con{1n, Lower.unpack_regs.go(env_len, 2n)} : List<&2, Nat>}
  +cont_r = {2n+env_len : Nat}
  +res_r = {3n+env_len : Nat}
  +ctx = {LowerCtx{[], 0n, cont_r, res_r, sigs, labs, env, None{}, None{}} : LowerCtx}
  Lower.closure_to_unit.fin(unpack_s, id, body_hash, origin, Lower.term(body, ctx, 4n+env_len, False{}))

# Host Byte-List Codec & Entry Wrapper
# ------------------------------------
#
# Decodes raw linear-memory bytes mem[ptr..ptr+len) into Bend2 List<Word(8n)>
# heap nodes (matching src/Program/impl.bend: Program.bytes), and encodes a
# Bend2 List<Word(8n)> heap value back to linear memory writing (out_ptr, out_len)
# to mem[0..8], halting with status 1 on OOM or status 2 on invalid values.

def Lower.emit_alloc_tup(a_e: Ir.Bir.Expr, b_e: Ir.Bir.Expr, +dst_r: Nat) -> Ir.Bir.Stmt:
  +hdr = Lower.tup_header(Bk.Quan.Q1{})
  Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lower.w64(2)}], dst_r},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst_r}},
      Ir.Bir.Stmt.halt{1},
      Ir.Bir.do([
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 0, Ir.Bir.Expr.const64{hdr}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 8, a_e},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 16, b_e}
      ])
    }
  ])

def Lower.emit_check_tup(+r: Nat) -> Ir.Bir.Stmt:
  +is_ptr = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Word.zero(64n)}}
  } : Ir.Bir.Expr}
  Ir.Bir.Stmt.if{
    is_ptr,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lower.w64(Lower.tup_q1_lo())}},
      Ir.Bir.Stmt.nop{},
      Ir.Bir.Stmt.halt{2}
    },
    Ir.Bir.Stmt.halt{2}
  }

def Lower.emit_expect_eq(lhs: Ir.Bir.Expr, rhs: Ir.Bir.Expr) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lhs, rhs},
    Ir.Bir.Stmt.nop{},
    Ir.Bir.Stmt.halt{2}
  }

# Number of temporary registers used by Lower.emit_decode_bytes (tmp_base..tmp_base+6)
def Lower.decode_temps() -> Nat:
  7n

# Decode linear-memory slice mem[ptr_r .. ptr_r + len_r) into a Bend2
# List<Word(8n)> value stored in dst_r. Uses 7 scratch regs starting at tmp_base.
def Lower.emit_decode_bytes(+ptr_r: Nat, +len_r: Nat, +dst_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +i_r = tmp_base
  +byte_r = {1n+tmp_base : Nat}
  +bit_k_r = {2n+tmp_base : Nat}
  +word_r = {3n+tmp_base : Nat}
  +bit_r = {4n+tmp_base : Nat}
  +t1_r = {5n+tmp_base : Nat}
  +t2_r = {6n+tmp_base : Nat}
  +read_byte = Ir.Bir.do([
    Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{i_r}}},
    Ir.Bir.Stmt.set{t2_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lower.w64(2)}},
      Ir.Bir.Expr.const64{Lower.w64(2)}}},
    Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.load32{Ir.Bir.Expr.get{t2_r}, 0},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lower.w64(3)}}},
      Ir.Bir.Expr.const64{Lower.w64(255)}}}
  ])
  +bit_loop = Ir.Bir.do([
    Lower.emit_alloc_tup(Lower.imm_lab(Lower.lab.wnil()), Lower.imm_lab(Lower.lab.unit()), word_r),
    Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.const64{Lower.w64(8)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{bit_k_r},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{bit_k_r}, Ir.Bir.Expr.const64{Lower.w64(1)}}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.and{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{byte_r}, Ir.Bir.Expr.get{bit_k_r}},
            Ir.Bir.Expr.const64{Lower.w64(1)}},
          Lower.emit_alloc_tup(Lower.imm_lab(Lower.lab.true()), Lower.imm_lab(Lower.lab.unit()), bit_r),
          Lower.emit_alloc_tup(Lower.imm_lab(Lower.lab.false()), Lower.imm_lab(Lower.lab.unit()), bit_r)
        },
        Lower.emit_alloc_tup(Ir.Bir.Expr.get{word_r}, Lower.imm_lab(Lower.lab.unit()), t1_r),
        Lower.emit_alloc_tup(Ir.Bir.Expr.get{bit_r}, Ir.Bir.Expr.get{t1_r}, t2_r),
        Lower.emit_alloc_tup(Lower.imm_lab(Lower.lab.wcon()), Ir.Bir.Expr.get{t2_r}, word_r)
      ])
    }
  ])
  +cons_byte = Ir.Bir.do([
    Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lower.imm_lab(Lower.lab.unit()), t1_r),
    Lower.emit_alloc_tup(Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.get{t1_r}, t2_r),
    Lower.emit_alloc_tup(Lower.imm_lab(Lower.lab.con()), Ir.Bir.Expr.get{t2_r}, dst_r)
  ])
  Ir.Bir.do([
    Lower.emit_alloc_tup(Lower.imm_lab(Lower.lab.nil()), Lower.imm_lab(Lower.lab.unit()), dst_r),
    Ir.Bir.Stmt.set{i_r, Ir.Bir.Expr.get{len_r}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{i_r},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{i_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{i_r}, Ir.Bir.Expr.const64{Lower.w64(1)}}},
        read_byte,
        bit_loop,
        cons_byte
      ])
    }
  ])

# Number of temporary registers used by Lower.emit_encode_bytes (tmp_base..tmp_base+8)
def Lower.encode_temps() -> Nat:
  9n

# Validate & encode a Bend2 List<Word(8n)> value in val_r into a newly allocated
# linear-memory byte buffer (out_ptr_r, out_len_r), writing (out_ptr, out_len)
# to mem[0..8]. Halts with status 1 on OOM, status 2 on non-byte-list values.
# Uses 9 scratch regs starting at tmp_base.
def Lower.emit_encode_bytes(+val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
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
    Ir.Bir.Stmt.set{done_r, Ir.Bir.Expr.const64{Lower.w64(1)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{done_r},
      Ir.Bir.do([
        Lower.emit_check_tup(cur_r),
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 8}},
        Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 16}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lower.imm_lab(Lower.lab.nil())},
          Ir.Bir.do([
            Lower.emit_expect_eq(Ir.Bir.Expr.get{fs_r}, Lower.imm_lab(Lower.lab.unit())),
            Ir.Bir.Stmt.set{done_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
          ]),
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lower.imm_lab(Lower.lab.con())},
            Ir.Bir.do([
              Lower.emit_check_tup(fs_r),
              Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}},
              Lower.emit_check_tup(fs_r),
              Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}, Lower.imm_lab(Lower.lab.unit())),
              Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
              Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lower.w64(1)}}}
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
        Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lower.w64(7)}},
        Ir.Bir.Expr.const64{Lower.w64(3)}}},
      Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.get{tag_r}], out_ptr_r},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{out_ptr_r}},
        Ir.Bir.Stmt.halt{1},
        Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.const64{Lower.w64(8)}}}
      }
    ])
  } : Ir.Bir.Stmt}
  +decode_word = Ir.Bir.do([
    Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{bit_k_r}, Ir.Bir.Expr.const64{Lower.w64(8)}},
      Ir.Bir.do([
        Lower.emit_check_tup(word_r),
        Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 8}, Lower.imm_lab(Lower.lab.wcon())),
        Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 16}},
        Lower.emit_check_tup(fs_r),
        Ir.Bir.Stmt.set{bit_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
        Lower.emit_check_tup(bit_r),
        Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{bit_r}, 16}, Lower.imm_lab(Lower.lab.unit())),
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{bit_r}, 8}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lower.imm_lab(Lower.lab.true())},
          Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
            Ir.Bir.Expr.get{byte_r},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lower.w64(1)}, Ir.Bir.Expr.get{bit_k_r}}}},
          Ir.Bir.Stmt.if{
            Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lower.imm_lab(Lower.lab.false())},
            Ir.Bir.Stmt.nop{},
            Ir.Bir.Stmt.halt{2}
          }
        },
        Ir.Bir.Stmt.set{fs_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}},
        Lower.emit_check_tup(fs_r),
        Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 16}, Lower.imm_lab(Lower.lab.unit())),
        Ir.Bir.Stmt.set{word_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{fs_r}, 8}},
        Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{bit_k_r}, Ir.Bir.Expr.const64{Lower.w64(1)}}}
      ])
    },
    Lower.emit_check_tup(word_r),
    Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 8}, Lower.imm_lab(Lower.lab.wnil())),
    Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{word_r}, 16}, Lower.imm_lab(Lower.lab.unit()))
  ])
  +store_byte = Ir.Bir.do([
    Ir.Bir.Stmt.set{bit_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_ptr_r}, Ir.Bir.Expr.get{idx_r}},
        Ir.Bir.Expr.const64{Lower.w64(2)}},
      Ir.Bir.Expr.const64{Lower.w64(2)}}},
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{idx_r}, Ir.Bir.Expr.const64{Lower.w64(3)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{tag_r}},
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{bit_r}, 0, Ir.Bir.Expr.get{byte_r}},
      Ir.Bir.Stmt.store32{Ir.Bir.Expr.get{bit_r}, 0,
        Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.load32{Ir.Bir.Expr.get{bit_r}, 0},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
            Ir.Bir.Expr.get{byte_r},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{tag_r}, Ir.Bir.Expr.const64{Lower.w64(3)}}}}}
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
        Ir.Bir.Stmt.set{idx_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{idx_r}, Ir.Bir.Expr.const64{Lower.w64(1)}}}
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

def Lower.entry_wrapper.body(ok: Bool, +fn_idx: U32) -> BkEnd.CompiledUnit:
  match ok:
    case False{}:
      Em.Emit.unit(0, Word.zero(64n), [fn_idx], Ir.Bir.Func{2n, 0n, Ir.Bir.Stmt.halt{2}, 0})
    case True{}:
      # params: 0=ptr, 1=len; locals: 2=arg, 3=res, 4=out_ptr, 5=out_len, 6..14=scratch
      +body = Ir.Bir.do([
        Lower.emit_decode_bytes(0n, 1n, 2n, 6n),
        Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Lower.emit_encode_bytes(3n, 4n, 5n, 6n)
        },
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
      Em.Emit.unit(0, Word.zero(64n), [fn_idx], Ir.Bir.Func{2n, 13n, body, 0})

# Emit a host (ptr, len) -> i64 entry CompiledUnit calling:
#   Lower.emit_decode_bytes -> main(arg) -> Lower.emit_encode_bytes
def Lower.entry_wrapper(main_sig: DefSig, labs: List<&2, NameEntry>) -> BkEnd.CompiledUnit:
  match main_sig:
    case DefSig{_, fn_idx, ar, qm}:
      Lower.entry_wrapper.body(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx)

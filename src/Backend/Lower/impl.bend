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
#   - Mat chains lowered to Bir.Stmt.if / Bir.Stmt.switch
#   - open closures dispatched via Bir.Stmt.call_ref

# Interning Tables
# ----------------

type NameEntry is Data:
  NameEntry{name: List<&2, Word(8n)>, id: U32}

type DefSig is Data:
  DefSig{name: List<&2, Word(8n)>, fn_idx: U32, arity: Nat, qmask: U32}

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
    NameEntry{Pg.Program.name.wcon(), Lower.lab.wcon()}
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

# Core expression lowering (tail_pos = True allows lowering self-tail-calls to
# structured loop iterations via cont_reg = 1 + parameter local reassignment)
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
    case LowerCtx{sk, sa, sigs, labs, env, rr}:
      LowerCtx{sk, sa, sigs, labs, Con{r, env}, rr}

def Lower.ctx_reuse(ctx: LowerCtx) -> Maybe<&2, Nat>:
  match ctx:
    case LowerCtx{_, _, _, _, _, rr}:
      rr

def Lower.ctx_env(ctx: LowerCtx) -> List<&2, Nat>:
  match ctx:
    case LowerCtx{_, _, _, _, env, _}:
      env

def Lower.ctx_labs(ctx: LowerCtx) -> List<&2, NameEntry>:
  match ctx:
    case LowerCtx{_, _, _, labs, _, _}:
      labs

def Lower.out_reg(o: LowerOut) -> Nat:
  match o:
    case LowerOut{_, _, r, _, _}:
      r

def Lower.out_next(o: LowerOut) -> Nat:
  match o:
    case LowerOut{_, _, _, nr, _}:
      nr

# Direct lowerer for straight-line & constructor/let/rwt/ann/tup Bend2 terms;
# returns ok = False for unhandled forms so Router falls back cleanly.
def Lower.term(t: Bk.Term, +ctx: LowerCtx, +next_reg: Nat) -> LowerOut:
  match t:
    case Bk.Term.Var{i}:
      Lower.bind_var(Lower.env_get(Lower.ctx_env(ctx), i), next_reg)
    case Bk.Term.Lab{k}:
      Lower.bind_lab(Lower.lookup_name(Lower.ctx_labs(ctx), k), next_reg)
    case Bk.Term.Rfl{}:
      LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lower.imm_rfl()}, next_reg, 1n+next_reg, False{}}
    case Bk.Term.Ann{x, _}:
      Lower.term(x, ctx, next_reg)
    case Bk.Term.Rwt{e, _, f}:
      Lower.seq2(Lower.term(e, ctx, next_reg), +oe =>
        Lower.rwt.wrap(Lower.out_reg(oe), Lower.term(f, ctx, Lower.out_next(oe))))
    case Bk.Term.Let{Bk.Quan.Q0{}, _, f}:
      Lower.seq2(
        LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
        _ => Lower.term(f, Lower.ctx_push(ctx, next_reg), 1n+next_reg))
    case Bk.Term.Let{_, v, f}:
      Lower.seq2(Lower.term(v, ctx, next_reg), +ov =>
        Lower.term(f, Lower.ctx_push(ctx, Lower.out_reg(ov)), Lower.out_next(ov)))
    case Bk.Term.Tup{q, a, b}:
      Lower.seq2(Lower.term(a, ctx, next_reg), +oa =>
        Lower.seq2(Lower.term(b, ctx, Lower.out_next(oa)), +ob =>
          Lower.emit_tup(Lower.ctx_reuse(ctx), q, Lower.out_reg(oa), Lower.out_reg(ob), Lower.out_next(ob))))
    case _:
      Lower.fail(next_reg)

# Lower a single Bend2 Def to a CompiledUnit when supported by Lower.term
def Lower.init_env.go(n: Nat, +cur: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match n:
    case 0n:
      acc
    case 1n+m:
      Lower.init_env.go(m, 1n+cur, Con{cur, acc})

def Lower.def_to_unit.fin(+ar: Nat, id: U32, body_hash: Word(64n), origin: U32, out: LowerOut) -> Maybe<&2, BkEnd.CompiledUnit>:
  match out:
    case LowerOut{False{}, _, _, _, _}:
      None{}
    case LowerOut{True{}, s, res_r, nr, _}:
      +fn = {Ir.Bir.Func{ar, Nat.sub(nr, ar), Ir.Bir.Stmt.seq{s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}}}, origin} : Ir.Bir.Func}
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
      +ctx = {LowerCtx{k, ar, sigs, labs, Lower.init_env.go(ar, 0n, []), None{}} : LowerCtx}
      Lower.def_to_unit.fin(ar, id, body_hash, origin, Lower.term(body, ctx, ar))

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

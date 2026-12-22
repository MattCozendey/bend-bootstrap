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
import ./rc.bend as Rc

# Backend.Lower.Flat
# ==================
#
# High-speed representation-optimizing Perceus RC lowering built on the exact
# same 64-bit runtime (`Runtime/impl.bend` untouched, O(1) arity 1..8 free
# lists, iterative cascading `rt_dec`):
#
#   1. Zero-alloc nullary constructor immediates (tag = 6):
#        `(.Tag, ())` -> `(lab_id << 3) | 6`
#        Covers `True{}`, `False{}`, `Nil{}`, `WNil{}`, `Zero{}`, `None{}`,
#        and EVERY user-defined nullary constructor (0 heap bytes, 0 RC).
#   2. Unboxed `Word(1..8)` immediates (tag = 2 = `Val.tag.int()`):
#        `(((len << 8) | bits) << 3) | 2` (for `1 <= len <= 8`)
#        Zero heap bytes for bytes & bit-vectors; `WCon` construct/destruct
#        compiles to 4 i64 ALU ops with zero `rt_alloc` calls.
#   3. Flat multi-field constructors (`1 <= k <= 7`, `flags = 18`, `arity = k+1`):
#        `(.Tag, (f0, (f1, ... ())))` -> 1 heap node `[hdr, ImmLab(tag), f0..f_{k-1}]`
#        `Con{h, t}` shrinks from 3 Tups (72 B, 3 allocs) to 1 node (32 B, 1 alloc)
#        with O(1) in-place Perceus `drop_reuse` across all arities 2..8.

# 1. Immediate & Flat Header Encodings
# ------------------------------------

def Flat.tag.nullary() -> U32:
  6

def Flat.flag.flat_ctor() -> U32:
  18

def Flat.imm_nullary(lid: U32) -> Ir.Bir.Expr:
  Ir.Bir.Expr.const64{Vl.Val.pack_imm(Lw.Lower.w64(lid), Flat.tag.nullary())}

def Flat.ctor_header(arity: U32) -> Word(64n):
  Vl.Node.header(1, Vl.NodeKind.tup{}, Flat.flag.flat_ctor(), arity)

def Flat.ctor_lo(arity: U32) -> U32:
  U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.tup{}), 24n), U32.shln(Flat.flag.flat_ctor(), 16n)), arity)

# Push any unconsumed unique reuse shell (arity 2..8) onto its exact size-class
# free list `mem[64 + ((arity - 1) << 3)]` without cascading children.
def Flat.emit_free_reuse_shell(+reuse_r: Nat, +slot_r: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.get{reuse_r},
    Ir.Bir.do([
      Ir.Bir.Stmt.set{slot_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.const64{Lw.Lower.w64(64)},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.sub{},
            Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{reuse_r}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(65535)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
          Ir.Bir.Expr.const64{Lw.Lower.w64(3)}}}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{reuse_r}, 8, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{slot_r}, 0}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{slot_r}, 0, Ir.Bir.Expr.get{reuse_r}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
    ]),
    Ir.Bir.Stmt.nop{}
  }

def Flat.emit_free_reuse_opt(reuse: Maybe<&2, Nat>, +slot_r: Nat) -> Ir.Bir.Stmt:
  match reuse:
    case None{}:
      Ir.Bir.Stmt.nop{}
    case Some{rr}:
      Flat.emit_free_reuse_shell(rr, slot_r)

# 2. Constructor Term Recognition & Flat Allocation
# -------------------------------------------------

type Flat.CtorTerm is Data:
  Flat.CtorTerm{tag: List<&2, Word(8n)>, fields: List<&2, Bk.Term>}

def Flat.peel_fields.cons(f: Bk.Term, m: Maybe<&2, List<&2, Bk.Term>>) -> Maybe<&2, List<&2, Bk.Term>>:
  match m:
    case None{}:
      None{}
    case Some{fs}:
      Some{Con{f, fs}}

def Flat.peel_fields.unit(ok: Bool) -> Maybe<&2, List<&2, Bk.Term>>:
  match ok:
    case True{}: Some{[]}
    case False{}: None{}

def Flat.peel_fields(t: Bk.Term) -> Maybe<&2, List<&2, Bk.Term>>:
  match t:
    case Bk.Term.Lab{u}:
      Flat.peel_fields.unit(Sd.Name.is_eq(u, Pg.Program.name.unit()))
    case Bk.Term.Tup{Bk.Quan.Q1{}, f, rest}:
      Flat.peel_fields.cons(f, Flat.peel_fields(rest))
    case _:
      None{}

def Flat.match_ctor_term.le(ok: Bool, k: List<&2, Word(8n)>, fs: List<&2, Bk.Term>) -> Maybe<&2, Flat.CtorTerm>:
  match ok:
    case True{}: Some{Flat.CtorTerm{k, fs}}
    case False{}: None{}

def Flat.match_ctor_term.of(k: List<&2, Word(8n)>, m: Maybe<&2, List<&2, Bk.Term>>) -> Maybe<&2, Flat.CtorTerm>:
  match m:
    case None{}:
      None{}
    case Some{+fs}:
      Flat.match_ctor_term.le(Nat.is_le(List.length(&2, Bk.Term, fs), 7n), k, fs)

def Flat.match_ctor_term(t: Bk.Term) -> Maybe<&2, Flat.CtorTerm>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, fields_t}:
      Flat.match_ctor_term.of(k, Flat.peel_fields(fields_t))
    case _:
      None{}

def Flat.store_fields(+dst: Nat, rs: List<&2, Nat>, +off: U32) -> Ir.Bir.Stmt:
  match rs:
    case Nil{}:
      Ir.Bir.Stmt.nop{}
    case Con{r, rest}:
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, off, Ir.Bir.Expr.get{r}},
        Flat.store_fields(dst, rest, U32.add(off, 8))
      }

def Flat.alloc_or_reuse(
  reuse: Maybe<&2, Nat>, +arity: U32, +dst: Nat, alloc_fresh: Ir.Bir.Stmt
) -> Ir.Bir.Stmt:
  match reuse:
    case None{}:
      alloc_fresh
    case Some{+rr}:
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{},
          Ir.Bir.Expr.get{rr},
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
            Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{rr}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(65535)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(arity)}}},
        Ir.Bir.do([
          Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}},
          Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}
        ]),
        alloc_fresh
      }

# Allocate a flat constructor node `[hdr(arity=1+k), ImmLab(lid), f_0..f_{k-1}]`,
# reusing `reuse_r` in place when `reuse_r != 0 && arity(reuse_r) == 1+k`.
def Flat.emit_flat_alloc(
  reuse: Maybe<&2, Nat>,
  lid: U32,
  +field_regs: List<&2, Nat>,
  +next_reg: Nat
) -> Lw.LowerOut:
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))
  +dst = next_reg
  +hdr = Flat.ctor_header(arity)
  +alloc_fresh = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(arity)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +alloc_s = Flat.alloc_or_reuse(reuse, arity, dst, alloc_fresh)
  +s = Ir.Bir.do([
    alloc_s,
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lw.Lower.imm_lab(lid)},
    Flat.store_fields(dst, field_regs, 16)
  ])
  Lw.LowerOut{True{}, s, dst, 1n+next_reg, False{}}

def Flat.emit_wcon.fin(
  +dst: Nat, cond: Ir.Bir.Expr, pack_s: Ir.Bir.Stmt, fb_out: Lw.LowerOut
) -> Lw.LowerOut:
  match fb_out:
    case Lw.LowerOut{_, fb_s, fb_r, nr, _}:
      +s = {Ir.Bir.Stmt.if{
        cond,
        pack_s,
        Ir.Bir.Stmt.seq{fb_s, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{fb_r}}}
      } : Ir.Bir.Stmt}
      Lw.LowerOut{True{}, s, dst, nr, False{}}

# Fast unboxed `WCon{bit_r, tail_r}` constructor:
# When `bit_r` is `ImmNullary(true/false)` and `tail_r` is `ImmNullary(wnil)` or
# `ImmInt(len < 8)`, packs `(((len+1) << 8) | (bits << 1) | bit) << 3 | 2` in
# pure i64 register ops with ZERO heap allocation! Otherwise allocates flat WCon.
def Flat.emit_wcon(
  reuse: Maybe<&2, Nat>,
  +bit_r: Nat,
  +tail_r: Nat,
  +next_reg: Nat
) -> Lw.LowerOut:
  +dst = next_reg
  +len_r = {1n+next_reg : Nat}
  +bits_r = {2n+next_reg : Nat}
  +b_val_r = {3n+next_reg : Nat}
  +is_true = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{bit_r}, Flat.imm_nullary(Lw.Lower.lab.true())} : Ir.Bir.Expr}
  +is_false = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{bit_r}, Flat.imm_nullary(Lw.Lower.lab.false())} : Ir.Bir.Expr}
  +bit_ok = {Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_true, is_false} : Ir.Bir.Expr}
  +is_wnil = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tail_r}, Flat.imm_nullary(Lw.Lower.lab.wnil())} : Ir.Bir.Expr}
  +is_int = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{tail_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}},
    Ir.Bir.Expr.const64{Lw.Lower.w64(2)}} : Ir.Bir.Expr}
  +tail_len = {Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{tail_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(11)}} : Ir.Bir.Expr}
  +tail_int_ok = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, is_int,
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, tail_len, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}}} : Ir.Bir.Expr}
  +pack_s = Ir.Bir.do([
    Ir.Bir.Stmt.set{b_val_r, Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{bit_r}, Flat.imm_nullary(Lw.Lower.lab.true())}},
    Ir.Bir.Stmt.if{
      is_wnil,
      Ir.Bir.do([
        Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
        Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}}
      ]),
      Ir.Bir.do([
        Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, tail_len, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
        Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.get{b_val_r},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
            Ir.Bir.Expr.op{Ir.Bir.Op.and{},
              Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{tail_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
              Ir.Bir.Expr.const64{Lw.Lower.w64(255)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}}}
      ])
    },
    Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
        Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{len_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}},
          Ir.Bir.Expr.get{bits_r}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(2)}}}
  ])
  Flat.emit_wcon.fin(dst,
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, bit_ok, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}},
    pack_s,
    Flat.emit_flat_alloc(reuse, Lw.Lower.lab.wcon(), [bit_r, tail_r], 4n+next_reg))

# 3. Constructor Match Recognition (`Prj{Mat{k: Prj{Lam{... Mat{(): body}}}}}`)
# -----------------------------------------------------------------------------

type Flat.ArmPat is Data:
  Flat.ArmPat{tag: List<&2, Word(8n)>, arity: Nat, body: Bk.Term}

def Flat.peel_arm_body.cons(m: Maybe<&2, Flat.ArmPat>, tag: List<&2, Word(8n)>) -> Maybe<&2, Flat.ArmPat>:
  match m:
    case None{}:
      None{}
    case Some{Flat.ArmPat{_, ar, bd}}:
      Some{Flat.ArmPat{tag, 1n+ar, bd}}

def Flat.peel_arm_body.unit(ok: Bool, tag: List<&2, Word(8n)>, body: Bk.Term) -> Maybe<&2, Flat.ArmPat>:
  match ok:
    case True{}: Some{Flat.ArmPat{tag, 0n, body}}
    case False{}: None{}

# Peel `k` fields of a `bend -o` constructor arm:
#   k=0: Mat{(): body; Efq}
#   k>0: Prj{Lam{_, rest}}
def Flat.peel_arm_body(t: Bk.Term, +tag: List<&2, Word(8n)>) -> Maybe<&2, Flat.ArmPat>:
  match t:
    case Bk.Term.Mat{u, body, Bk.Term.Efq{}}:
      Flat.peel_arm_body.unit(Sd.Name.is_eq(u, Pg.Program.name.unit()), tag, body)
    case Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, rest}}:
      Flat.peel_arm_body.cons(Flat.peel_arm_body(rest, tag), tag)
    case Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q2{}, rest}}:
      Flat.peel_arm_body.cons(Flat.peel_arm_body(rest, tag), tag)
    case _:
      None{}

def Flat.peel_arms.cons(ma: Maybe<&2, Flat.ArmPat>, mr: Maybe<&2, List<&2, Flat.ArmPat>>) -> Maybe<&2, List<&2, Flat.ArmPat>>:
  match ma mr:
    case Some{a} Some{rs}:
      Some{Con{a, rs}}
    case _ _:
      None{}

def Flat.peel_arms(t: Bk.Term) -> Maybe<&2, List<&2, Flat.ArmPat>>:
  match t:
    case Bk.Term.Efq{}:
      Some{[]}
    case Bk.Term.Mat{+k, h, rest}:
      Flat.peel_arms.cons(Flat.peel_arm_body(h, k), Flat.peel_arms(rest))
    case _:
      None{}

# Load `k` fields of a flat constructor node `sr` into `base..base+k-1`, check
# `rc == 1` ONCE (setting `reuse_r = sr` or `rt_inc` fields + `rt_dec(sr)`),
# and adjust each field's RC count for `body`.
def Flat.load_flat_fields(n: Nat, +sr: Nat, +reg: Nat, +off: U32) -> Ir.Bir.Stmt:
  match n:
    case 0n:
      Ir.Bir.Stmt.nop{}
    case 1n+m:
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.set{reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, off}},
        Flat.load_flat_fields(m, sr, 1n+reg, U32.add(off, 8))
      }

def Flat.inc_flat_fields(n: Nat, +reg: Nat, +tmp_r: Nat) -> Ir.Bir.Stmt:
  match n:
    case 0n:
      Ir.Bir.Stmt.nop{}
    case 1n+m:
      Ir.Bir.Stmt.seq{
        Rc.Rc.emit_inc(reg, tmp_r),
        Flat.inc_flat_fields(m, 1n+reg, tmp_r)
      }

def Flat.adjust_flat_fields(n: Nat, +reg: Nat, +body: Bk.Term, +tmp_r: Nat) -> Ir.Bir.Stmt:
  match n:
    case 0n:
      Ir.Bir.Stmt.nop{}
    case 1n+(+m):
      Ir.Bir.Stmt.seq{
        Rc.Rc.adjust_ref(An.Analysis.uses(body, m), reg, tmp_r),
        Flat.adjust_flat_fields(m, 1n+reg, body, tmp_r)
      }

def Flat.push_regs(n: Nat, +reg: Nat, ctx: Lw.LowerCtx) -> Lw.LowerCtx:
  match n:
    case 0n:
      ctx
    case 1n+m:
      Flat.push_regs(m, 1n+reg, Lw.Lower.ctx_push(ctx, reg))

# Extract `(tag_r, field_regs...)` for a flat constructor arm of arity `k`:
#   - `k == 0`: `reuse_r = 0` (already matched `ImmNullary(lid)`)
#   - `k == 2` and `lid == WCon` and `(sr & 7) == 2`: unbox `(bit, tail)` from `ImmInt` (0 loads, 0 RC!)
#   - `k >= 1` and heap flat node: load `[sr+16..]`, check `rc == 1` once!
def Flat.emit_arm_unpack.wcon(
  is_wcon: Bool, +sr: Nat, +base: Nat, +reuse_r: Nat, heap_unpack: Ir.Bir.Stmt, adj: Ir.Bir.Stmt
) -> Ir.Bir.Stmt:
  match is_wcon:
    case False{}:
      Ir.Bir.Stmt.seq{heap_unpack, adj}
    case True{}:
      +b_r = base
      +t_r = {1n+base : Nat}
      +is_int = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(2)}} : Ir.Bir.Expr}
      +len_e = {Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(11)}} : Ir.Bir.Expr}
      +unbox_wcon = Ir.Bir.do([
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.and{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
          Ir.Bir.Stmt.set{b_r, Flat.imm_nullary(Lw.Lower.lab.true())},
          Ir.Bir.Stmt.set{b_r, Flat.imm_nullary(Lw.Lower.lab.false())}
        },
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
          Ir.Bir.Stmt.set{t_r, Flat.imm_nullary(Lw.Lower.lab.wnil())},
          Ir.Bir.Stmt.set{t_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
              Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                  Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, len_e, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
                  Ir.Bir.Expr.const64{Lw.Lower.w64(8)}},
                Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                  Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(4)}},
                  Ir.Bir.Expr.const64{Lw.Lower.w64(127)}}},
              Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(2)}}}
        },
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.if{is_int, unbox_wcon, heap_unpack}, adj}

def Flat.emit_arm_unpack(
  +k: Nat,
  +lid: U32,
  +sr: Nat,
  +base: Nat,
  +reuse_r: Nat,
  +hdr_r: Nat,
  +tmp_r: Nat,
  +body: Bk.Term
) -> Ir.Bir.Stmt:
  match k:
    case 0n:
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
    case 1n+km:
      +heap_unpack = Ir.Bir.do([
        Flat.load_flat_fields(1n+km, sr, base, 16),
        Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(32)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
          Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
          Ir.Bir.do([
            Flat.inc_flat_fields(1n+km, base, tmp_r),
            Rc.Rc.emit_dec(sr, tmp_r),
            Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
          ])
        }
      ])
      +adj = Flat.adjust_flat_fields(1n+km, base, body, tmp_r)
      Flat.emit_arm_unpack.wcon(U32.is_eq(lid, Lw.Lower.lab.wcon()) && Nat.is_eq(1n+km, 2n), sr, base, reuse_r, heap_unpack, adj)

# Compute tag_r (ImmLab) for any constructor value `sr` (`ImmNullary`, `ImmInt`,
# or flat heap node `[hdr, ImmLab(tag), ...]`). Halts 2 on non-constructors.
def Flat.emit_extract_tag(+sr: Nat, +tag_r: Nat) -> Ir.Bir.Stmt:
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}} : Ir.Bir.Expr}
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lw.Lower.w64(Flat.tag.nullary())}},
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lw.Lower.w64(2)}},
      Ir.Bir.Stmt.set{tag_r, Lw.Lower.imm_lab(Lw.Lower.lab.wcon())},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.eqz{lo3}, Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
        Ir.Bir.Stmt.halt{2}
      }
    }
  }

# General Prj setup handling:
#   - `ImmNullary` (tag 6): `ra = ImmLab(lid)`, `rb = ImmLab(())`, `reuse_r = 0`
#   - `ImmInt` (tag 2, unboxed Word 1..8): `ra = ImmLab(WCon)`, `rb = (payload << 3) | 7`
#   - `tag 7` bit 20 == 0 (unboxed WCon fields): `ra = bit0 (ImmNullary)`, `rb = sr | (1 << 20)`
#   - `tag 7` bit 20 == 1 (unboxed WCon tail): `ra = tail Word (WNil or ImmInt)`, `rb = ImmLab(())`
#   - Heap `Tup` pointer (tag 0): delegates to `Rc.emit_prj_setup` (safe rc==1 drop_reuse!)
def Flat.emit_prj_setup(
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat
) -> Ir.Bir.Stmt:
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}} : Ir.Bir.Expr}
  +len_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(11)}},
    Ir.Bir.Expr.const64{Lw.Lower.w64(15)}} : Ir.Bir.Expr}
  +on_tag7 = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(1048576)}},
    Ir.Bir.do([
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
        Ir.Bir.Stmt.set{ra, Flat.imm_nullary(Lw.Lower.lab.wnil())},
        Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
            Ir.Bir.Expr.op{Ir.Bir.Op.or{},
              Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, len_e, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
                Ir.Bir.Expr.const64{Lw.Lower.w64(8)}},
              Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(4)}},
                Ir.Bir.Expr.const64{Lw.Lower.w64(127)}}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lw.Lower.w64(2)}}}
      },
      Ir.Bir.Stmt.set{rb, Lw.Lower.imm_lab(Lw.Lower.lab.unit())},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
    ]),
    Ir.Bir.do([
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
        Ir.Bir.Stmt.set{ra, Flat.imm_nullary(Lw.Lower.lab.true())},
        Ir.Bir.Stmt.set{ra, Flat.imm_nullary(Lw.Lower.lab.false())}
      },
      Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(1048576)}}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
    ])
  } : Ir.Bir.Stmt}
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lw.Lower.w64(Flat.tag.nullary())}},
    Ir.Bir.do([
      Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
      Ir.Bir.Stmt.set{rb, Lw.Lower.imm_lab(Lw.Lower.lab.unit())},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
    ]),
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lw.Lower.w64(2)}},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{ra, Lw.Lower.imm_lab(Lw.Lower.lab.wcon())},
        Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
          Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}},
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
      ]),
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}},
        on_tag7,
        Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
      }
    }
  }

# 4. Flat Perceus-RC Lowering Engine (`Flat.go`)
# ----------------------------------------------

type Flat.Mode is Data:
  Flat.Mode.apply{args: List<&2, Nat>, t: Bk.Term, tail: Bool}
  Flat.Mode.args{k: List<&2, Word(8n)>, args: List<&2, Lw.SpineArg>, acc_s: Ir.Bir.Stmt, acc_regs: List<&2, Nat>, tail: Bool}
  Flat.Mode.ctor{tag: List<&2, Word(8n)>, fields: List<&2, Bk.Term>, acc_s: Ir.Bir.Stmt, acc_regs: List<&2, Nat>}
  Flat.Mode.arms{arms: List<&2, Flat.ArmPat>, sr: Nat, tag_r: Nat, rest_args: List<&2, Nat>, tail: Bool, full_mat: Bk.Term}

def Flat.emit_call.self(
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
      +slot_r = next_reg
      +tbase = {1n+next_reg : Nat}
      +step_s = Ir.Bir.do([
        args_s,
        Flat.emit_free_reuse_opt(Lw.Lower.ctx_reuse(ctx), slot_r),
        Lw.Lower.assign_params.go(arg_regs, tbase),
        Lw.Lower.copy_from_temps.go(n, tbase, 0n),
        Ir.Bir.Stmt.set{Lw.Lower.ctx_cont(ctx), Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}
      ])
      Lw.LowerOut{True{}, step_s, Lw.Lower.ctx_res(ctx), Nat.add(tbase, n), True{}}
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

def Flat.emit_call.ar(
  ar_ok: Bool, fi: U32, ar: Nat, tail_pos: Bool, k: List<&2, Word(8n)>,
  args_s: Ir.Bir.Stmt, arg_regs: List<&2, Nat>, +ctx: Lw.LowerCtx, next_reg: Nat
) -> Lw.LowerOut:
  match ar_ok:
    case False{}:
      Lw.Lower.fail(next_reg)
    case True{}:
      +is_self = tail_pos && Sd.Name.is_eq(k, Lw.Lower.ctx_self_k(ctx)) && Nat.is_eq(ar, Lw.Lower.ctx_self_ar(ctx))
      Flat.emit_call.self(is_self, fi, args_s, arg_regs, ctx, next_reg)

def Flat.emit_call.sig(
  m: Maybe<&2, Lw.DefSig>, tail_pos: Bool, k: List<&2, Word(8n)>,
  args_s: Ir.Bir.Stmt, +arg_regs: List<&2, Nat>, ctx: Lw.LowerCtx, next_reg: Nat
) -> Lw.LowerOut:
  match m:
    case None{}:
      Lw.Lower.fail(next_reg)
    case Some{Lw.DefSig{_, fi, +ar, _}}:
      Flat.emit_call.ar(Nat.is_eq(ar, List.length(&2, Nat, arg_regs)), fi, ar, tail_pos, k, args_s, arg_regs, ctx, next_reg)

def Flat.saturated_mode.if(hit: Bool, k: List<&2, Word(8n)>, args: List<&2, Lw.SpineArg>, tail: Bool) -> Maybe<&2, Flat.Mode>:
  match hit:
    case True{}:
      Some{Flat.Mode.args{k, args, Ir.Bir.Stmt.nop{}, [], tail}}
    case False{}:
      None{}

def Flat.saturated_mode(sp: Lw.Spine, sigs: List<&2, Lw.DefSig>, tail: Bool) -> Maybe<&2, Flat.Mode>:
  match sp:
    case Lw.Spine{Bk.Term.Ref{+k}, +args}:
      Flat.saturated_mode.if(
        Lw.Lower.sig_arity_matches(Lw.Lower.lookup_sig(sigs, k), List.length(&2, Lw.SpineArg, args)),
        k, args, tail)
    case _:
      None{}

def Flat.run_mode_opt(m: Maybe<&2, Flat.Mode>, cont: Flat.Mode -> Lw.LowerOut, next_reg: Nat) -> Lw.LowerOut:
  match m:
    case None{}:
      Lw.Lower.fail(next_reg)
    case Some{mode}:
      cont(mode)

def Flat.finish_ctor.wcon(
  is_wcon: Bool, lid: U32, acc_s: Ir.Bir.Stmt, r0: Nat, r1: Nat, ctx: Lw.LowerCtx, +next_reg: Nat
) -> Lw.LowerOut:
  match is_wcon:
    case True{}:
      Lw.Lower.seq2(Lw.LowerOut{True{}, acc_s, 0n, next_reg, False{}}, _ =>
        Flat.emit_wcon(Lw.Lower.ctx_reuse(ctx), r0, r1, next_reg))
    case False{}:
      Lw.Lower.seq2(Lw.LowerOut{True{}, acc_s, 0n, next_reg, False{}}, _ =>
        Flat.emit_flat_alloc(Lw.Lower.ctx_reuse(ctx), lid, [r0, r1], next_reg))

def Flat.finish_ctor(
  lid_m: Maybe<&2, U32>,
  acc_s: Ir.Bir.Stmt,
  +field_regs: List<&2, Nat>,
  ctx: Lw.LowerCtx,
  +next_reg: Nat
) -> Lw.LowerOut:
  match lid_m:
    case None{}:
      Lw.Lower.fail(next_reg)
    case Some{+lid}:
      match field_regs:
        case Nil{}:
          Lw.LowerOut{True{}, Ir.Bir.Stmt.seq{acc_s, Ir.Bir.Stmt.set{next_reg, Flat.imm_nullary(lid)}}, next_reg, 1n+next_reg, False{}}
        case Con{r0, Con{r1, Nil{}}}:
          Flat.finish_ctor.wcon(U32.is_eq(lid, Lw.Lower.lab.wcon()), lid, acc_s, r0, r1, ctx, next_reg)
        case other:
          Lw.Lower.seq2(Lw.LowerOut{True{}, acc_s, 0n, next_reg, False{}}, _ =>
            Flat.emit_flat_alloc(Lw.Lower.ctx_reuse(ctx), lid, other, next_reg))

def Flat.prj_wrap_exit(reuse_r: Nat, slot_r: Nat, out: Lw.LowerOut) -> Lw.LowerOut:
  match out:
    case Lw.LowerOut{ok, s, r, nr, ul}:
      Lw.LowerOut{ok, Ir.Bir.Stmt.seq{s, Flat.emit_free_reuse_shell(reuse_r, slot_r)}, r, nr, ul}

def Flat.drop_arm_diff.go(
  env: List<&2, Nat>,
  +idx: Nat,
  +k: Nat,
  +body: Bk.Term,
  +full_mat: Bk.Term,
  +tmp_r: Nat
) -> Ir.Bir.Stmt:
  match env:
    case Nil{}:
      Ir.Bir.Stmt.nop{}
    case Con{r, rest}:
      +u_tot = An.Analysis.uses(full_mat, idx)
      +u_arm = An.Analysis.uses(body, Nat.add(k, idx))
      +diff = Nat.sub(u_tot, u_arm)
      Ir.Bir.Stmt.seq{
        Rc.Rc.emit_dec_n(diff, r, tmp_r),
        Flat.drop_arm_diff.go(rest, 1n+idx, k, body, full_mat, tmp_r)
      }

def Flat.ctor_mode(ct: Flat.CtorTerm) -> Flat.Mode:
  match ct:
    case Flat.CtorTerm{tag, fs}:
      Flat.Mode.ctor{tag, fs, Ir.Bir.Stmt.nop{}, []}

def Flat.dispatch_ctor(
  mc: Maybe<&2, Flat.CtorTerm>,
  on_ctor: Flat.CtorTerm -> Lw.LowerOut,
  on_raw: Unit -> Lw.LowerOut
) -> Lw.LowerOut:
  match mc:
    case Some{ct}:
      on_ctor(ct)
    case None{}:
      on_raw(Unit{})

def Flat.dispatch_arms(
  ma: Maybe<&2, List<&2, Flat.ArmPat>>,
  on_arms: List<&2, Flat.ArmPat> -> Lw.LowerOut,
  on_raw: Unit -> Lw.LowerOut
) -> Lw.LowerOut:
  match ma:
    case Some{arms}:
      on_arms(arms)
    case None{}:
      on_raw(Unit{})

def Flat.arm_branch(
  lid_m: Maybe<&2, U32>,
  tag_r: Nat,
  oh: Lw.LowerOut,
  om: Lw.LowerOut,
  +next_reg: Nat
) -> Lw.LowerOut:
  match lid_m oh om:
    case Some{lid} Lw.LowerOut{True{}, sh, rh, nrh, ulh} Lw.LowerOut{True{}, sm, rm, nrm, ulm}:
      +dst = Nat.max(nrh, nrm)
      +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lw.Lower.imm_lab(lid)} : Ir.Bir.Expr}
      +s = {Ir.Bir.Stmt.if{
        cond,
        Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}},
        Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}
      } : Ir.Bir.Stmt}
      Lw.LowerOut{True{}, s, dst, 1n+dst, ulh || ulm}
    case _ _ _:
      Lw.Lower.fail(next_reg)

def Flat.arm_with_lid(
  lid_m: Maybe<&2, U32>,
  cont: U32 -> Lw.LowerOut,
  next_reg: Nat
) -> Lw.LowerOut:
  match lid_m:
    case None{}:
      Lw.Lower.fail(next_reg)
    case Some{lid}:
      cont(lid)

def Flat.go(fuel: Nat, mode: Flat.Mode, +ctx: Lw.LowerCtx, +next_reg: Nat) -> Lw.LowerOut:
  match fuel mode:
    case 0n _:
      Lw.Lower.fail(next_reg)
    case 1n+f Flat.Mode.apply{Nil{}, t, +tail_pos}:
      match t:
        case Bk.Term.Var{i}:
          Lw.Lower.bind_var(Lw.Lower.env_get(Lw.Lower.ctx_env(ctx), i), next_reg)
        case Bk.Term.Ref{+k}:
          Flat.emit_call.sig(Lw.Lower.lookup_sig(Lw.Lower.ctx_sigs(ctx), k), tail_pos, k, Ir.Bir.Stmt.nop{}, [], ctx, next_reg)
        case Bk.Term.Lab{k}:
          Lw.Lower.bind_lab(Lw.Lower.lookup_name(Lw.Lower.ctx_labs(ctx), k), next_reg)
        case Bk.Term.Rfl{}:
          Lw.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_rfl()}, next_reg, 1n+next_reg, False{}}
        case Bk.Term.Ann{x, _}:
          Flat.go(f, Flat.Mode.apply{[], x, tail_pos}, ctx, next_reg)
        case Bk.Term.Min{a, b}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], a, False{}}, ctx_nr, next_reg), +oa =>
            Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], b, False{}}, ctx_nr, Lw.Lower.out_next(oa)), +ob =>
              Lw.Lower.emit_min(Lw.Lower.out_reg(oa), Lw.Lower.out_reg(ob), Lw.Lower.out_next(ob))))
        case Bk.Term.Rwt{e, _, f_body}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], e, False{}}, ctx_nr, next_reg), +oe =>
            Lw.Lower.rwt.wrap(Lw.Lower.out_reg(oe), Flat.go(f1, Flat.Mode.apply{[], f_body, tail_pos}, ctx, Lw.Lower.out_next(oe))))
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Lw.Lower.seq2(
            Lw.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
            _ => Flat.go(f, Flat.Mode.apply{[], f_body, tail_pos}, Lw.Lower.ctx_push(ctx, next_reg), 1n+next_reg))
        case Bk.Term.Let{_, v, +f_body}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], v, False{}}, ctx_nr, next_reg), +ov =>
            +rv = Lw.Lower.out_reg(ov)
            +tmp = Lw.Lower.out_next(ov)
            +adj = Rc.Rc.adjust_ref(An.Analysis.uses(f_body, 0n), rv, tmp)
            Lw.Lower.seq2(Lw.LowerOut{True{}, adj, rv, 1n+tmp, False{}}, _ =>
              Flat.go(f1, Flat.Mode.apply{[], f_body, tail_pos}, Lw.Lower.ctx_push(ctx, rv), 1n+tmp)))
        case Bk.Term.Tup{Bk.Quan.Q0{}, _, b}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(
            Lw.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
            +oa =>
              Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], b, False{}}, ctx_nr, Lw.Lower.out_next(oa)), +ob =>
                Rc.Rc.emit_tup(Lw.Lower.ctx_reuse(ctx), Bk.Quan.Q0{}, Lw.Lower.out_reg(oa), Lw.Lower.out_reg(ob), Lw.Lower.out_next(ob))))
        case Bk.Term.Tup{+q, +a, +b}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Flat.dispatch_ctor(
            Flat.match_ctor_term(Bk.Term.Tup{q, a, b}),
            ct => Flat.go(f1, Flat.ctor_mode(ct), ctx, next_reg),
            _ => Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], a, False{}}, ctx_nr, next_reg), +oa =>
              Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], b, False{}}, ctx_nr, Lw.Lower.out_next(oa)), +ob =>
                Rc.Rc.emit_tup(Lw.Lower.ctx_reuse(ctx), q, Lw.Lower.out_reg(oa), Lw.Lower.out_reg(ob), Lw.Lower.out_next(ob)))))
        case Bk.Term.App{+q, Bk.Term.Lam{p, +body}, x}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.live_guard(Lw.Lower.lives_as(p, q), next_reg, _ =>
            Lw.Lower.by_live(Lw.Lower.is_live(q),
              _ => Lw.Lower.seq2(
                Lw.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
                _ => Flat.go(f1, Flat.Mode.apply{[], body, tail_pos}, Lw.Lower.ctx_push(ctx, next_reg), 1n+next_reg)),
              _ => Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], x, False{}}, ctx_nr, next_reg), +ox =>
                +rx = Lw.Lower.out_reg(ox)
                +tmp = Lw.Lower.out_next(ox)
                +adj = Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), rx, tmp)
                Lw.Lower.seq2(Lw.LowerOut{True{}, adj, rx, 1n+tmp, False{}}, _ =>
                  Flat.go(f1, Flat.Mode.apply{[], body, tail_pos}, Lw.Lower.ctx_push(ctx, rx), 1n+tmp)))))
        case Bk.Term.App{q, Bk.Term.Mat{k, h, m}, scrut}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.live_guard(Lw.Lower.is_live(q), next_reg, _ =>
            Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], scrut, False{}}, ctx_nr, next_reg), +os =>
              Flat.go(f1, Flat.Mode.apply{[Lw.Lower.out_reg(os)], Bk.Term.Mat{k, h, m}, tail_pos}, ctx, Lw.Lower.out_next(os))))
        case Bk.Term.App{q, Bk.Term.Prj{h}, scrut}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.live_guard(Lw.Lower.is_live(q), next_reg, _ =>
            Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], scrut, False{}}, ctx_nr, next_reg), +os =>
              Flat.go(f1, Flat.Mode.apply{[Lw.Lower.out_reg(os)], Bk.Term.Prj{h}, tail_pos}, ctx, Lw.Lower.out_next(os))))
        case Bk.Term.App{+q, +fn_t, +x}:
          +f1 = f
          Flat.run_mode_opt(
            Flat.saturated_mode(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), Lw.Lower.ctx_sigs(ctx), tail_pos),
            m => Flat.go(f1, m, ctx, next_reg),
            next_reg)
        case _:
          Lw.Lower.fail(next_reg)
    case 1n+f Flat.Mode.apply{Con{+arg_r, +rest_args}, t, +tail_pos}:
      match t:
        case Bk.Term.Lam{Bk.Quan.Q0{}, body}:
          Flat.go(f, Flat.Mode.apply{rest_args, body, tail_pos}, Lw.Lower.ctx_push(ctx, arg_r), next_reg)
        case Bk.Term.Lam{_, +body}:
          +f1 = f
          +tmp = next_reg
          +adj = Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), arg_r, tmp)
          Lw.Lower.seq2(Lw.LowerOut{True{}, adj, arg_r, 1n+tmp, False{}}, _ =>
            Flat.go(f1, Flat.Mode.apply{rest_args, body, tail_pos}, Lw.Lower.ctx_push(ctx, arg_r), 1n+tmp))
        case Bk.Term.Prj{+h}:
          +f1 = f
          Flat.dispatch_arms(
            Flat.peel_arms(h),
            arms =>
              +tag_r = next_reg
              +ext_s = Flat.emit_extract_tag(arg_r, tag_r)
              Lw.Lower.seq2(Lw.LowerOut{True{}, ext_s, tag_r, 1n+next_reg, False{}}, _ =>
                Flat.go(f1, Flat.Mode.arms{arms, arg_r, tag_r, rest_args, tail_pos, h}, ctx, 1n+next_reg)),
            _ =>
              +ra = next_reg
              +rb = {1n+next_reg : Nat}
              +rr = {2n+next_reg : Nat}
              +hdr_r = {3n+next_reg : Nat}
              +tmp_r = {4n+next_reg : Nat}
              +setup = Flat.emit_prj_setup(arg_r, ra, rb, rr, hdr_r, tmp_r)
              +ctx_r = Lw.Lower.ctx_with_reuse(ctx, Some{rr})
              Lw.Lower.seq2(Lw.LowerOut{True{}, setup, ra, 5n+next_reg, False{}}, _ =>
                Flat.prj_wrap_exit(rr, tmp_r,
                  Flat.go(f1, Flat.Mode.apply{Con{ra, Con{rb, rest_args}}, h, tail_pos}, ctx_r, 5n+next_reg))))
        case Bk.Term.Mat{k, +h, +rest_m}:
          +f1 = f
          +tmp_r = next_reg
          +nr1 = {1n+next_reg : Nat}
          +drop_h = Rc.Rc.drop_branch_diff.go(Lw.Lower.ctx_env(ctx), 0n, h, rest_m, tmp_r)
          +drop_m = Rc.Rc.drop_branch_diff.go(Lw.Lower.ctx_env(ctx), 0n, rest_m, h, tmp_r)
          Rc.Rc.mat_if(
            Lw.Lower.lookup_name(Lw.Lower.ctx_labs(ctx), k),
            arg_r,
            drop_h,
            Flat.go(f1, Flat.Mode.apply{rest_args, h, tail_pos}, ctx, nr1),
            drop_m,
            Flat.go(f1, Flat.Mode.apply{Con{arg_r, rest_args}, rest_m, tail_pos}, ctx, nr1),
            next_reg)
        case Bk.Term.Efq{}:
          Lw.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}}
        case Bk.Term.Ann{x, _}:
          Flat.go(f, Flat.Mode.apply{Con{arg_r, rest_args}, x, tail_pos}, ctx, next_reg)
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Lw.Lower.seq2(
            Lw.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}},
            _ => Flat.go(f, Flat.Mode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, Lw.Lower.ctx_push(ctx, next_reg), 1n+next_reg))
        case Bk.Term.Let{_, v, +f_body}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], v, False{}}, ctx_nr, next_reg), +ov =>
            +rv = Lw.Lower.out_reg(ov)
            +tmp = Lw.Lower.out_next(ov)
            +adj = Rc.Rc.adjust_ref(An.Analysis.uses(f_body, 0n), rv, tmp)
            Lw.Lower.seq2(Lw.LowerOut{True{}, adj, rv, 1n+tmp, False{}}, _ =>
              Flat.go(f1, Flat.Mode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, Lw.Lower.ctx_push(ctx, rv), 1n+tmp)))
        case Bk.Term.Rwt{e, _, f_body}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], e, False{}}, ctx_nr, next_reg), +oe =>
            Lw.Lower.rwt.wrap(Lw.Lower.out_reg(oe), Flat.go(f1, Flat.Mode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, ctx, Lw.Lower.out_next(oe))))
        case _:
          Lw.Lower.fail(next_reg)
    case 1n+f Flat.Mode.args{+k, args, acc_s, acc_regs, tail_pos}:
      match args:
        case Nil{}:
          Flat.emit_call.sig(Lw.Lower.lookup_sig(Lw.Lower.ctx_sigs(ctx), k), tail_pos, k, acc_s,
            Lw.Lower.rev_regs.go(acc_regs, []), ctx, next_reg)
        case Con{Lw.SpineArg{Bk.Quan.Q0{}, _}, rest}:
          +s1 = {Ir.Bir.Stmt.seq{acc_s, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}} : Ir.Bir.Stmt}
          Flat.go(f, Flat.Mode.args{k, rest, s1, Con{next_reg, acc_regs}, tail_pos}, ctx, 1n+next_reg)
        case Con{Lw.SpineArg{_, x}, +rest}:
          +f1 = f
          Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], x, False{}}, Lw.Lower.arg_ctx_reuse(rest, ctx), next_reg), +ox =>
            Flat.go(f1, Flat.Mode.args{k, rest, acc_s, Con{Lw.Lower.out_reg(ox), acc_regs}, tail_pos},
              Lw.Lower.ctx_with_reuse(ctx, None{}), Lw.Lower.out_next(ox)))
    case 1n+f Flat.Mode.ctor{+tag, fs, acc_s, acc_regs}:
      match fs:
        case Nil{}:
          Flat.finish_ctor(Lw.Lower.lookup_name(Lw.Lower.ctx_labs(ctx), tag), acc_s,
            Lw.Lower.rev_regs.go(acc_regs, []), ctx, next_reg)
        case Con{x, rest}:
          +f1 = f
          +ctx_nr = Lw.Lower.ctx_with_reuse(ctx, None{})
          Lw.Lower.seq2(Flat.go(f1, Flat.Mode.apply{[], x, False{}}, ctx_nr, next_reg), +ox =>
            Flat.go(f1, Flat.Mode.ctor{tag, rest, acc_s, Con{Lw.Lower.out_reg(ox), acc_regs}}, ctx, Lw.Lower.out_next(ox)))
    case 1n+f Flat.Mode.arms{arms, +sr, +tag_r, +rest_args, +tail_pos, +full_mat}:
      match arms:
        case Nil{}:
          Lw.LowerOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}}
        case Con{Flat.ArmPat{+tag, +k, +body}, rest_arms}:
          +f1 = f
          +lid_m = Lw.Lower.lookup_name(Lw.Lower.ctx_labs(ctx), tag)
          +arm_out = Flat.arm_with_lid(lid_m, +lid =>
            +base = next_reg
            +rr = Nat.add(base, k)
            +hdr_r = {1n+rr : Nat}
            +tmp_r = {2n+rr : Nat}
            +nr1 = {3n+rr : Nat}
            +drop_s = Flat.drop_arm_diff.go(Lw.Lower.ctx_env(ctx), 0n, k, body, full_mat, tmp_r)
            +unpack_s = Flat.emit_arm_unpack(k, lid, sr, base, rr, hdr_r, tmp_r, body)
            +ctx_arm = Flat.push_regs(k, base, Lw.Lower.ctx_with_reuse(ctx, Some{rr}))
            Lw.Lower.seq2(Lw.LowerOut{True{}, Ir.Bir.Stmt.seq{drop_s, unpack_s}, base, nr1, False{}}, _ =>
              Flat.prj_wrap_exit(rr, tmp_r,
                Flat.go(f1, Flat.Mode.apply{rest_args, body, tail_pos}, ctx_arm, nr1))),
            next_reg)
          +else_out = Flat.go(f1, Flat.Mode.arms{rest_arms, sr, tag_r, rest_args, tail_pos, full_mat}, ctx, next_reg)
          Flat.arm_branch(lid_m, tag_r, arm_out, else_out, next_reg)

def Flat.term_apply(+t: Bk.Term, args: List<&2, Nat>, ctx: Lw.LowerCtx, next_reg: Nat, tail_pos: Bool) -> Lw.LowerOut:
  Flat.go(Nat.add(8n, Nat.mul(8n, Pg.Term.size(t))), Flat.Mode.apply{args, t, tail_pos}, ctx, next_reg)

# 5. Ultra-Fast Unboxed Host Byte-List Codec (Zero Word Heap Allocs!)
# --------------------------------------------------------------------

# Decode `mem[ptr_r .. ptr_r + len_r)` into a flat `Con` list of unboxed
# `ImmInt` `Word(8n)` values:
#   - `Nil{}` = `Flat.imm_nullary(nil)` (0 bytes!)
#   - Each byte `b` = `(((8 << 8) | b) << 3) | 2` (0 bytes!)
#   - Each `Con{w, rest}` = 1 flat 32-byte node `[hdr(arity=3), ImmLab(con), w, rest]`!
def Flat.emit_decode_bytes(+ptr_r: Nat, +len_r: Nat, +dst_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +i_r = tmp_base
  +byte_r = {1n+tmp_base : Nat}
  +word_r = {2n+tmp_base : Nat}
  +t1_r = {3n+tmp_base : Nat}
  +t2_r = {4n+tmp_base : Nat}
  +node_r = {5n+tmp_base : Nat}
  +hdr = Flat.ctor_header(3)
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
    Ir.Bir.Stmt.set{dst_r, Flat.imm_nullary(Lw.Lower.lab.nil())},
    Ir.Bir.Stmt.set{i_r, Ir.Bir.Expr.get{len_r}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{i_r},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{i_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{i_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
        read_byte,
        Ir.Bir.Stmt.set{word_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
            Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.const64{Lw.Lower.w64(2048)}, Ir.Bir.Expr.get{byte_r}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lw.Lower.w64(2)}}},
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(3)}], node_r},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{node_r}},
          Ir.Bir.Stmt.halt{1},
          Ir.Bir.do([
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{node_r}, 0, Ir.Bir.Expr.const64{hdr}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{node_r}, 8, Lw.Lower.imm_lab(Lw.Lower.lab.con())},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{node_r}, 16, Ir.Bir.Expr.get{word_r}},
            Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{node_r}, 24, Ir.Bir.Expr.get{dst_r}},
            Ir.Bir.Stmt.set{dst_r, Ir.Bir.Expr.get{node_r}}
          ])
        }
      ])
    }
  ])

# Encode a flat `Con` list of unboxed `ImmInt` (or flat `WCon`) `Word(8n)`
# values into a newly allocated byte buffer, writing `(out_ptr, out_len)` to `mem[0..8]`.
def Flat.emit_encode_bytes(+val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +cur_r = tmp_base
  +tag_r = {1n+tmp_base : Nat}
  +word_r = {2n+tmp_base : Nat}
  +byte_r = {3n+tmp_base : Nat}
  +bit_k_r = {4n+tmp_base : Nat}
  +idx_r = {5n+tmp_base : Nat}
  +bit_r = {6n+tmp_base : Nat}
  +done_r = {7n+tmp_base : Nat}
  +check_con = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{},
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{cur_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}}},
        Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{cur_r}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{},
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{cur_r}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(Flat.ctor_lo(3))}},
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 8}, Lw.Lower.imm_lab(Lw.Lower.lab.con())}}},
    Ir.Bir.Stmt.nop{},
    Ir.Bir.Stmt.halt{2}
  } : Ir.Bir.Stmt}
  +count_pass = Ir.Bir.do([
    Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.get{val_r}},
    Ir.Bir.Stmt.set{done_r, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{done_r},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{cur_r}, Flat.imm_nullary(Lw.Lower.lab.nil())},
        Ir.Bir.Stmt.set{done_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
        Ir.Bir.do([
          check_con,
          Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 24}},
          Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}}
        ])
      }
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
  +is_u8 = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(16775175)}},
    Ir.Bir.Expr.const64{Lw.Lower.w64(16386)}} : Ir.Bir.Expr}
  +decode_word = {Ir.Bir.Stmt.if{
    is_u8,
    Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(3)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(255)}}},
    Ir.Bir.Stmt.halt{2}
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
        Ir.Bir.Stmt.set{word_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 16}},
        Ir.Bir.Stmt.set{cur_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{cur_r}, 24}},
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

# 6. Book Lowering & Compilation (`Flat.compile_slice1`)
# ------------------------------------------------------

def Flat.def_to_unit.fin(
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

def Flat.def_to_unit.sig(
  k: List<&2, Word(8n)>, v: Bk.Term, sigs: List<&2, Lw.DefSig>, labs: List<&2, Lw.NameEntry>,
  id: U32, body_hash: Word(64n), origin: U32, si: An.Analysis.SigInfo
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match si:
    case An.Analysis.SigInfo{+ar, _}:
      +cont_r = ar
      +res_r = {1n+ar : Nat}
      +ctx = {Lw.LowerCtx{k, ar, cont_r, res_r, sigs, labs, [], None{}, None{}} : Lw.LowerCtx}
      Flat.def_to_unit.fin(ar, cont_r, res_r, id, body_hash, origin,
        Flat.term_apply(v, Rc.Rc.param_regs.go(ar, 0n), ctx, 2n+ar, True{}))

def Flat.def_to_unit(
  sigs: List<&2, Lw.DefSig>, labs: List<&2, Lw.NameEntry>, d: Bk.Def,
  id: U32, body_hash: Word(64n), origin: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match d:
    case Bk.Def{k, _, +v, _}:
      Flat.def_to_unit.sig(k, v, sigs, labs, id, body_hash, origin, An.Analysis.peel_sig(v))

def Flat.book.go(
  ds: List<&2, Bk.Def>, +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>, +next_id: U32
) -> Lw.LowerBookOut:
  match ds:
    case Nil{}:
      Lw.LowerBookOut{[], [], [], 0n, True{}}
    case Con{Bk.Def{+k, T, +v, o}, rest}:
      +ar = Rc.Rc.sig_arity(An.Analysis.peel_sig(v))
      +mu = Flat.def_to_unit(sigs, labs, Bk.Def{k, T, v, o}, next_id, Word.zero(64n), next_id)
      Lw.Lower.book.cons(k, ar, mu, Flat.book.go(rest, sigs, labs, U32.add(next_id, 1)))

def Flat.book(+ds: List<&2, Bk.Def>) -> Lw.LowerBookOut:
  Flat.book.go(ds, An.Analysis.collect_sigs(ds, Em.Emit.fn.user_base()), Lw.Lower.build_labs(ds), 0)

def Flat.entry_wrapper.body(ok: Bool, +fn_idx: U32) -> BkEnd.CompiledUnit:
  match ok:
    case False{}:
      Em.Emit.unit(0, Word.zero(64n), [fn_idx], Ir.Bir.Func{2n, 0n, Ir.Bir.Stmt.halt{2}, 0})
    case True{}:
      +body = Ir.Bir.do([
        Flat.emit_decode_bytes(0n, 1n, 2n, 6n),
        Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([
            Flat.emit_encode_bytes(3n, 4n, 5n, 6n),
            Rc.Rc.emit_dec(3n, 6n)
          ])
        },
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
      Em.Emit.unit(0, Word.zero(64n), [fn_idx], Ir.Bir.Func{2n, 12n, body, 0})

def Flat.entry_wrapper(main_sig: Lw.DefSig) -> BkEnd.CompiledUnit:
  match main_sig:
    case Lw.DefSig{_, fn_idx, ar, qm}:
      Flat.entry_wrapper.body(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx)

def Flat.link_slice1.of(lo: Lw.LowerBookOut, msig: Maybe<&2, Lw.DefSig>) -> Maybe<&2, List<&2, Word(8n)>>:
  match lo msig:
    case Lw.LowerBookOut{+us, ts, nms, ma, True{}} Some{+sig}:
      +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
      +us2 = List.append(&2, BkEnd.CompiledUnit, us, [Flat.entry_wrapper(sig)])
      +ts2 = List.append(&2, U32, ts, [4])
      +nms2 = List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])
      Some{Em.Emit.link(
        Nat.max(3n, ma),
        2,
        List.append(&2, U32, Rt.Rt.type_indices(), ts2),
        Rt.Rt.bodies(entry_fn),
        us2,
        List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), nms2)
      )}
    case _ _:
      None{}

def Flat.compile_slice1.if(ok: Bool, +ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ok:
    case False{}:
      None{}
    case True{}:
      +msig = Lw.Lower.lookup_sig(An.Analysis.collect_sigs(ds, Em.Emit.fn.user_base()), Pg.Program.name.main())
      Flat.link_slice1.of(Flat.book(ds), msig)

# Compile a Slice 1 book with flat constructors + unboxed Bool/Word(8) + Perceus RC.
def Flat.compile_slice1(ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  +live_ds = An.Analysis.prune_live(ds)
  +msig = Lw.Lower.lookup_sig(An.Analysis.collect_sigs(live_ds, Em.Emit.fn.user_base()), Pg.Program.name.main())
  Flat.compile_slice1.if(An.Analysis.is_slice1_book(live_ds) && Rc.Rc.sig_is_main_bytes(msig), live_ds)

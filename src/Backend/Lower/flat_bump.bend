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
import ./flat.bend as Fl
import ./lift.bend as Lf
import ./bump_stack.bend as Bm

# Backend.Lower.FlatBump
# ======================
#
# Unified Flat-Constructor + Unboxed `Bool`/`Word(1..8)`/`Nat` + Fixed Perceus
# Reuse + Flat TRMC + `Succ` TRMA + Lambda-Lifted Option D `br_table_bump_stack`
# Slice 2 compiler:
#
#   1. Unified 64-bit tagged representation across direct, TRMC, TRMA,
#      `br_table_bump_stack` SCC, and lifted closure code:
#        - Nullary constructors (`k = 0`)  -> Tag 6 `ImmNullary` (`(lid << 3) | 6`)
#        - `Word(1..8)` (`WCon`)           -> Tag 2 `ImmInt` + Tag 7 cursor
#        - Positive `Nat` (`Succ^n Zero`)  -> Tag 4 `ImmNat` (`(n << 3) | 4`)
#        - Multi-field constructors (1..7) -> 1 flat `flags = 18` heap node
#                                             `[hdr(rc, tup, 18, 1+k), ImmLab(tag), f_0..f_{k-1}]`
#        - Closures / overflow env blocks  -> `NodeKind.closure` / `NodeKind.pap`
#                                             (`arity <= 8`, disjoint from flat data)
#   2. Fixed O(1) in-place Perceus reuse (`FBump.alloc_or_reuse`): checks
#      `Op.and{Op.ne{rr, 0}, Op.eq{load32(rr, 0) & 65535, arity}}` so matching
#      flat constructors (and raw `Tup`s) actually reuse in place!
#   3. Constant folding for closed `Nat` (`Succ^n Zero`) and `Word(1..8)`
#      literals into single `const64` immediates (0 allocs, 0 runtime work).
#   4. Flat TRMC (`FBump.is_trmc_expr`) patching slot `ptr + 16 + 8*(k - 1)`
#      plus `Succ` TRMA (`FBump.is_trma_expr`) accumulating `+8` in one register
#      for `List.length` / `Nat.add` in O(1) Wasm frames and 0 heap allocations.
#   5. Whole-book `FBump.compile_slice2` using `Flat.entry_wrapper` (zero-alloc
#      unboxed byte-list codec) and `EmitTable.link_with_table`.

# 0. Tag 4 Unboxed `Nat` Constants & Interning Table
# --------------------------------------------------

def FBump.tag.nat() -> U32:
  4

def FBump.lab.zero() -> U32:
  12

def FBump.lab.succ() -> U32:
  13

def FBump.name.zero() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(90), Sd.Byte.from_u32(101), Sd.Byte.from_u32(114), Sd.Byte.from_u32(111)]

def FBump.name.succ() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(83), Sd.Byte.from_u32(117), Sd.Byte.from_u32(99), Sd.Byte.from_u32(99)]

def FBump.imm_nat(n: U32) -> Ir.Bir.Expr:
  Ir.Bir.Expr.const64{Vl.Val.pack_imm(Lw.Lower.w64(n), FBump.tag.nat())}

def FBump.seed_labs() -> List<&2, Lw.NameEntry>:
  Con{Lw.NameEntry{FBump.name.zero(), FBump.lab.zero()},
  Con{Lw.NameEntry{FBump.name.succ(), FBump.lab.succ()},
      Lw.Lower.seed_labs()}}

def FBump.build_labs(ds: List<&2, Bk.Def>) -> List<&2, Lw.NameEntry>:
  Lw.Lower.lab_acc_tbl(Lw.Lower.scan_defs(ds, Lw.LabAcc{14, FBump.seed_labs()}))

# Constant folding for closed `Nat` (`Succ^n Zero`, `1 <= n <= 65535`) and
# closed `Word(1..8)` (`WCon(b_0, ... WNil)`).
def FBump.const_nat_opt.zero(ok: Bool) -> Maybe<&2, U32>:
  match ok:
    case True{}: Some{0}
    case False{}: None{}

def FBump.const_nat_opt.succ_fit(ok: Bool, n: U32) -> Maybe<&2, U32>:
  match ok:
    case True{}: Some{U32.add(1, n)}
    case False{}: None{}

def FBump.const_nat_opt.succ_rec(m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match m:
    case None{}: None{}
    case Some{+n}: FBump.const_nat_opt.succ_fit(U32.is_lt(n, 65535), n)

def FBump.const_nat_opt.succ(ok: Bool, x: Bk.Term, rec: Bk.Term -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match ok:
    case True{}: FBump.const_nat_opt.succ_rec(rec(x))
    case False{}: None{}

def FBump.const_nat_opt.ctor(m: Maybe<&2, Fl.Flat.CtorTerm>, rec: Bk.Term -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match m:
    case Some{Fl.Flat.CtorTerm{tag, Nil{}}}:
      FBump.const_nat_opt.zero(Sd.Name.is_eq(tag, FBump.name.zero()))
    case Some{Fl.Flat.CtorTerm{tag, Con{x, Nil{}}}}:
      FBump.const_nat_opt.succ(Sd.Name.is_eq(tag, FBump.name.succ()), x, rec)
    case _:
      None{}

def FBump.const_nat_opt.go(fuel: Nat, t: Bk.Term) -> Maybe<&2, U32>:
  match fuel t:
    case 0n _:
      None{}
    case 1n+f Bk.Term.Ann{x, _}:
      FBump.const_nat_opt.go(f, x)
    case 1n+f other:
      FBump.const_nat_opt.ctor(Fl.Flat.match_ctor_term(other), x => FBump.const_nat_opt.go(f, x))

def FBump.const_nat_opt(t: Bk.Term) -> Maybe<&2, U32>:
  FBump.const_nat_opt.go(256n, t)

def FBump.const_bit_opt.if(is_t: Bool, is_f: Bool) -> Maybe<&2, U32>:
  match is_t is_f:
    case True{} _: Some{1}
    case False{} True{}: Some{0}
    case False{} False{}: None{}

def FBump.const_bit_opt.of(m: Maybe<&2, Fl.Flat.CtorTerm>) -> Maybe<&2, U32>:
  match m:
    case Some{Fl.Flat.CtorTerm{+tag, Nil{}}}:
      FBump.const_bit_opt.if(Sd.Name.is_eq(tag, Pg.Program.name.true()), Sd.Name.is_eq(tag, Pg.Program.name.false()))
    case _:
      None{}

def FBump.const_bit_opt(t: Bk.Term) -> Maybe<&2, U32>:
  FBump.const_bit_opt.of(Fl.Flat.match_ctor_term(t))

type FBump.ConstWord is Data:
  FBump.ConstWord{len: U32, bits: U32}

def FBump.const_word_opt.fit(ok: Bool, b: U32, ln: U32, bits: U32) -> Maybe<&2, FBump.ConstWord>:
  match ok:
    case True{}: Some{FBump.ConstWord{U32.add(1, ln), U32.or(b, U32.shln(bits, 1n))}}
    case False{}: None{}

def FBump.const_word_opt.step(mb: Maybe<&2, U32>, mr: Maybe<&2, FBump.ConstWord>) -> Maybe<&2, FBump.ConstWord>:
  match mb mr:
    case Some{b} Some{FBump.ConstWord{+ln, bits}}:
      FBump.const_word_opt.fit(U32.is_lt(ln, 8), b, ln, bits)
    case _ _:
      None{}

def FBump.const_word_opt.wnil(ok: Bool) -> Maybe<&2, FBump.ConstWord>:
  match ok:
    case True{}: Some{FBump.ConstWord{0, 0}}
    case False{}: None{}

def FBump.const_word_opt.wcon(ok: Bool, bt: Bk.Term, tl: Bk.Term, rec: Bk.Term -> Maybe<&2, FBump.ConstWord>) -> Maybe<&2, FBump.ConstWord>:
  match ok:
    case True{}: FBump.const_word_opt.step(FBump.const_bit_opt(bt), rec(tl))
    case False{}: None{}

def FBump.const_word_opt.ctor(m: Maybe<&2, Fl.Flat.CtorTerm>, rec: Bk.Term -> Maybe<&2, FBump.ConstWord>) -> Maybe<&2, FBump.ConstWord>:
  match m:
    case Some{Fl.Flat.CtorTerm{tag, Nil{}}}:
      FBump.const_word_opt.wnil(Sd.Name.is_eq(tag, Pg.Program.name.wnil()))
    case Some{Fl.Flat.CtorTerm{tag, Con{bt, Con{tl, Nil{}}}}}:
      FBump.const_word_opt.wcon(Sd.Name.is_eq(tag, Pg.Program.name.wcon()), bt, tl, rec)
    case _:
      None{}

def FBump.const_word_opt.go(fuel: Nat, t: Bk.Term) -> Maybe<&2, FBump.ConstWord>:
  match fuel t:
    case 0n _:
      None{}
    case 1n+f Bk.Term.Ann{x, _}:
      FBump.const_word_opt.go(f, x)
    case 1n+f other:
      FBump.const_word_opt.ctor(Fl.Flat.match_ctor_term(other), x => FBump.const_word_opt.go(f, x))

def FBump.const_imm_opt.word_nz(is_z: Bool, ln: U32, bits: U32) -> Maybe<&2, Word(64n)>:
  match is_z:
    case True{}: None{}
    case False{}: Some{Vl.Val.pack_imm(Lw.Lower.w64(U32.or(U32.shln(ln, 8n), bits)), 2)}

def FBump.const_imm_opt.word(mw: Maybe<&2, FBump.ConstWord>) -> Maybe<&2, Word(64n)>:
  match mw:
    case Some{FBump.ConstWord{+ln, bits}}:
      FBump.const_imm_opt.word_nz(U32.is_zero(ln), ln, bits)
    case None{}:
      None{}

def FBump.const_imm_opt.nat_nz(is_z: Bool, n: U32) -> Maybe<&2, Word(64n)>:
  match is_z:
    case True{}: None{}
    case False{}: Some{Vl.Val.pack_imm(Lw.Lower.w64(n), FBump.tag.nat())}

def FBump.const_imm_opt.nat(mn: Maybe<&2, U32>, t: Bk.Term) -> Maybe<&2, Word(64n)>:
  match mn:
    case Some{+n}:
      FBump.const_imm_opt.nat_nz(U32.is_zero(n), n)
    case None{}:
      FBump.const_imm_opt.word(FBump.const_word_opt.go(16n, t))

def FBump.const_imm_opt(+t: Bk.Term) -> Maybe<&2, Word(64n)>:
  FBump.const_imm_opt.nat(FBump.const_nat_opt(t), t)

# 1. Fixed Perceus Reuse & Universal Flat Primitives
# --------------------------------------------------

def FBump.alloc_or_reuse(
  reuse: Maybe<&2, Nat>, +arity: U32, +dst: Nat, alloc_fresh: Ir.Bir.Stmt
) -> Ir.Bir.Stmt:
  match reuse:
    case None{}:
      alloc_fresh
    case Some{+rr}:
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{},
          Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{rr}, Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
            Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{rr}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(65535)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(arity)}}},
        Ir.Bir.do([
          Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}},
          Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}
        ]),
        alloc_fresh
      }

# Allocate flat constructor node `[hdr(1, tup, 18, 1+k), ImmLab(lid), f_0..f_{k-1}]`,
# reusing `reuse_r` in place whenever `reuse_r != 0 && arity(reuse_r) == 1+k`.
def FBump.emit_flat_alloc(
  reuse: Maybe<&2, Nat>,
  lid: U32,
  +field_regs: List<&2, Nat>,
  +next_reg: Nat
) -> Lw.LowerOut:
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))
  +dst = next_reg
  +hdr = Fl.Flat.ctor_header(arity)
  +alloc_fresh = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(arity)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +alloc_s = FBump.alloc_or_reuse(reuse, arity, dst, alloc_fresh)
  +s = Ir.Bir.do([
    alloc_s,
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lw.Lower.imm_lab(lid)},
    Fl.Flat.store_fields(dst, field_regs, 16)
  ])
  Lw.LowerOut{True{}, s, dst, 1n+next_reg, False{}}

# Raw 2-field `Tup` allocation with arity-checked reuse (`arity == 2` only).
def FBump.emit_tup(
  reuse: Maybe<&2, Nat>,
  q: Bk.Quan,
  +reg_a: Nat,
  +reg_b: Nat,
  +next_reg: Nat
) -> Lw.LowerOut:
  +dst = next_reg
  +hdr = Lw.Lower.tup_header(q)
  +alloc_fresh = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(2)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +alloc_s = FBump.alloc_or_reuse(reuse, 2, dst, alloc_fresh)
  +s = Ir.Bir.do([
    alloc_s,
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}}
  ])
  Lw.LowerOut{True{}, s, dst, 1n+next_reg, False{}}

# Fast unboxed `Succ{x_r}` constructor (Tag 4 `ImmNat`):
#   - `x_r == ImmNullary(Zero)` -> `(1 << 3) | 4`
#   - `(x_r & 7) == 4 && (x_r >> 60) == 0` -> `x_r + 8`
#   - Otherwise allocates flat `Succ` node with fixed reuse.
def FBump.emit_succ.fin(
  +dst: Nat,
  is_zero: Ir.Bir.Expr,
  is_nat: Ir.Bir.Expr,
  +x_r: Nat,
  fb_out: Lw.LowerOut
) -> Lw.LowerOut:
  match fb_out:
    case Lw.LowerOut{_, fb_s, fb_r, nr, _}:
      +s = {Ir.Bir.Stmt.if{
        is_zero,
        Ir.Bir.Stmt.set{dst, FBump.imm_nat(1)},
        Ir.Bir.Stmt.if{
          is_nat,
          Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{x_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}}},
          Ir.Bir.Stmt.seq{fb_s, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{fb_r}}}
        }
      } : Ir.Bir.Stmt}
      Lw.LowerOut{True{}, s, dst, nr, False{}}

def FBump.emit_succ(
  reuse: Maybe<&2, Nat>,
  +x_r: Nat,
  +next_reg: Nat
) -> Lw.LowerOut:
  +dst = next_reg
  +is_zero = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{x_r}, Fl.Flat.imm_nullary(FBump.lab.zero())} : Ir.Bir.Expr}
  +is_nat = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{x_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(FBump.tag.nat())}},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{x_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(60)}}}
  } : Ir.Bir.Expr}
  FBump.emit_succ.fin(dst, is_zero, is_nat, x_r,
    FBump.emit_flat_alloc(reuse, FBump.lab.succ(), [x_r], 1n+next_reg))

# Fast unboxed `WCon{bit_r, tail_r}` with fixed-reuse flat heap fallback (`len >= 8`).
def FBump.emit_wcon(
  reuse: Maybe<&2, Nat>,
  +bit_r: Nat,
  +tail_r: Nat,
  +next_reg: Nat
) -> Lw.LowerOut:
  +dst = next_reg
  +len_r = {1n+next_reg : Nat}
  +bits_r = {2n+next_reg : Nat}
  +b_val_r = {3n+next_reg : Nat}
  +is_true = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{bit_r}, Fl.Flat.imm_nullary(Lw.Lower.lab.true())} : Ir.Bir.Expr}
  +is_false = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{bit_r}, Fl.Flat.imm_nullary(Lw.Lower.lab.false())} : Ir.Bir.Expr}
  +bit_ok = {Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_true, is_false} : Ir.Bir.Expr}
  +is_wnil = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tail_r}, Fl.Flat.imm_nullary(Lw.Lower.lab.wnil())} : Ir.Bir.Expr}
  +is_int = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{tail_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}},
    Ir.Bir.Expr.const64{Lw.Lower.w64(2)}} : Ir.Bir.Expr}
  +tail_len = {Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{tail_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(11)}} : Ir.Bir.Expr}
  +tail_int_ok = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, is_int,
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, tail_len, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}}} : Ir.Bir.Expr}
  +pack_s = Ir.Bir.do([
    Ir.Bir.Stmt.set{b_val_r, Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{bit_r}, Fl.Flat.imm_nullary(Lw.Lower.lab.true())}},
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
  Fl.Flat.emit_wcon.fin(dst,
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, bit_ok, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}},
    pack_s,
    FBump.emit_flat_alloc(reuse, Lw.Lower.lab.wcon(), [bit_r, tail_r], 4n+next_reg))

def FBump.emit_free_reuse_list(rs: List<&2, Nat>, +slot_r: Nat) -> Ir.Bir.Stmt:
  match rs:
    case Nil{}:
      Ir.Bir.Stmt.nop{}
    case Con{r, rest}:
      Ir.Bir.Stmt.seq{Fl.Flat.emit_free_reuse_shell(r, slot_r), FBump.emit_free_reuse_list(rest, slot_r)}

# Extract `tag_r` (`ImmLab`) for Tag 6 nullary, Tag 4 `ImmNat` (`Succ`),
# Tag 2 `ImmInt` (`WCon`), or Tag 0 heap flat node. Halts 2 otherwise.
def FBump.emit_extract_tag(+sr: Nat, +tag_r: Nat) -> Ir.Bir.Stmt:
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}} : Ir.Bir.Expr}
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lw.Lower.w64(Fl.Flat.tag.nullary())}},
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lw.Lower.w64(FBump.tag.nat())}},
      Ir.Bir.Stmt.set{tag_r, Lw.Lower.imm_lab(FBump.lab.succ())},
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
  }

# Universal `Prj` setup handling all 6 value shapes:
#   - Tag 6 `ImmNullary`         : `ra = ImmLab(lid)`, `rb = ImmLab(())`, `reuse_r = 0`
#   - Tag 4 `ImmNat` (`Succ`)    : `ra = ImmLab(Succ)`, `rb = Tup(pred, ())`, `reuse_r = 0`
#   - Tag 2 `ImmInt` (Word 1..8) : `ra = ImmLab(WCon)`, `rb = Tag7 cursor`, `reuse_r = 0`
#   - Tag 7 cursor (bit 20 = 0/1): `ra = bit/tail`, `rb = next cursor/()`, `reuse_r = 0`
#   - Heap flat `flags == 18`    : `ra = ImmLab(tag)`, `rb = (f_0, ... ())`, frees/decs `sr`, `reuse_r = 0`
#   - Heap regular `Tup`         : `Rc.emit_prj_setup` with safe `rc == 1` reuse
def FBump.emit_prj_setup(
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat, +aux1_r: Nat, +aux2_r: Nat
) -> Ir.Bir.Stmt:
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}} : Ir.Bir.Expr}
  +is_ptr = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{lo3},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}
  } : Ir.Bir.Expr}
  +is_flat = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{sr}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(24)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{}))}},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{sr}, 0}, Ir.Bir.Expr.const64{Lw.Lower.w64(16)}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(255)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(Fl.Flat.flag.flat_ctor())}}
  } : Ir.Bir.Expr}
  +tup_hdr = Lw.Lower.tup_header(Bk.Quan.Q1{})
  +nat_unpack = Ir.Bir.do([
    Ir.Bir.Stmt.set{ra, Lw.Lower.imm_lab(FBump.lab.succ())},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{sr}, FBump.imm_nat(1)},
      Ir.Bir.Stmt.set{aux2_r, Fl.Flat.imm_nullary(FBump.lab.zero())},
      Ir.Bir.Stmt.set{aux2_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}}}
    },
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(2)}], rb},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{rb}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{rb}, 0, Ir.Bir.Expr.const64{tup_hdr}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{rb}, 8, Ir.Bir.Expr.get{aux2_r}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{rb}, 16, Lw.Lower.imm_lab(Lw.Lower.lab.unit())},
    Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])
  +flat_unpack = Ir.Bir.do([
    Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
    Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
    Ir.Bir.Stmt.set{aux1_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(65535)}},
      Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}},
    Ir.Bir.Stmt.set{rb, Lw.Lower.imm_lab(Lw.Lower.lab.unit())},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{aux1_r},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{aux2_r, Ir.Bir.Expr.load64{
          Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{sr},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{aux1_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(3)}}}, 8}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.ne{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(32)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
          Rc.Rc.emit_inc(aux2_r, tmp_r),
          Ir.Bir.Stmt.nop{}
        },
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(2)}], tmp_r},
        Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{tmp_r}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 0, Ir.Bir.Expr.const64{tup_hdr}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 8, Ir.Bir.Expr.get{aux2_r}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 16, Ir.Bir.Expr.get{rb}},
        Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.get{tmp_r}},
        Ir.Bir.Stmt.set{aux1_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{aux1_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}}
      ])
    },
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(32)}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
        Fl.Flat.emit_free_reuse_shell(reuse_r, tmp_r)
      ]),
      Ir.Bir.do([
        Rc.Rc.emit_dec(sr, tmp_r),
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
    }
  ])
  Ir.Bir.Stmt.if{
    is_ptr,
    Ir.Bir.Stmt.if{is_flat, flat_unpack, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lw.Lower.w64(FBump.tag.nat())}},
      nat_unpack,
      Fl.Flat.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
    }
  }

# 2. Extended Flat Pattern Recognition & Arm Unpacking
# ----------------------------------------------------

type FBump.ArmKind is Data:
  FBump.ArmKind.done{}
  FBump.ArmKind.tail1{}
  FBump.ArmKind.head_tail2{}

type FBump.ArmPat is Data:
  FBump.ArmPat{tag: List<&2, Word(8n)>, bound_k: Nat, kind: FBump.ArmKind, body: Bk.Term}

type FBump.DefaultArm is Data:
  FBump.DefaultArm{body: Bk.Term}

type FBump.ArmsPat is Data:
  FBump.ArmsPat{arms: List<&2, FBump.ArmPat>, def_arm: Maybe<&2, FBump.DefaultArm>}

def FBump.starts_with_unit_mat(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Mat{u, _, Bk.Term.Efq{}}:
      Sd.Name.is_eq(u, Pg.Program.name.unit())
    case Bk.Term.Ann{x, _}:
      FBump.starts_with_unit_mat(x)
    case _:
      False{}

def FBump.arm_ends_in_unit_1(m: Maybe<&2, Fl.Flat.ArmPat>) -> Bool:
  match m:
    case None{}: False{}
    case Some{Fl.Flat.ArmPat{_, _, bd}}: FBump.starts_with_unit_mat(bd)

def FBump.all_arms_end_in_unit_1(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Efq{}: True{}
    case Bk.Term.Mat{k, h, rest}:
      FBump.arm_ends_in_unit_1(Fl.Flat.peel_arm_body(h, k)) && FBump.all_arms_end_in_unit_1(rest)
    case _: False{}

# True iff `cont` consumes exactly 1 remaining field and then immediately `()`.
def FBump.is_one_field_cont(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lam{Bk.Quan.Q1{}, rest}:
      FBump.starts_with_unit_mat(rest)
    case Bk.Term.Lam{Bk.Quan.Q2{}, rest}:
      FBump.starts_with_unit_mat(rest)
    case Bk.Term.Prj{Bk.Term.Mat{k, h, rest}}:
      FBump.all_arms_end_in_unit_1(Bk.Term.Mat{k, h, rest})
    case _:
      False{}

def FBump.strip_after_unit_mat.if(ok: Bool, inner: Bk.Term) -> Maybe<&2, Bk.Term>:
  match ok:
    case True{}: Some{inner}
    case False{}: None{}

# Strip a single `Prj` immediately after a flat arm's terminating `Mat{(): ...}`
# iff the continuation consumes exactly 1 remaining field + `()`.
def FBump.strip_after_unit_mat(t: Bk.Term) -> Maybe<&2, Bk.Term>:
  match t:
    case Bk.Term.Prj{+inner}:
      FBump.strip_after_unit_mat.if(FBump.is_one_field_cont(inner), inner)
    case Bk.Term.Ann{x, _}:
      FBump.strip_after_unit_mat(x)
    case _:
      None{}

def FBump.strip_arm_prj.wrap(u: List<&2, Word(8n)>, m: Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>:
  match m:
    case None{}: None{}
    case Some{bd2}: Some{Bk.Term.Mat{u, bd2, Bk.Term.Efq{}}}

def FBump.strip_arm_prj.unit(ok: Bool, u: List<&2, Word(8n)>, body: Bk.Term) -> Maybe<&2, Bk.Term>:
  match ok:
    case False{}: None{}
    case True{}: FBump.strip_arm_prj.wrap(u, FBump.strip_after_unit_mat(body))

def FBump.strip_arm_prj.lam(q: Bk.Quan, m: Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>:
  match m:
    case None{}: None{}
    case Some{r2}: Some{Bk.Term.Prj{Bk.Term.Lam{q, r2}}}

def FBump.strip_arm_prj(t: Bk.Term) -> Maybe<&2, Bk.Term>:
  match t:
    case Bk.Term.Mat{+u, body, Bk.Term.Efq{}}:
      FBump.strip_arm_prj.unit(Sd.Name.is_eq(u, Pg.Program.name.unit()), u, body)
    case Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, rest}}:
      FBump.strip_arm_prj.lam(Bk.Quan.Q1{}, FBump.strip_arm_prj(rest))
    case Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q2{}, rest}}:
      FBump.strip_arm_prj.lam(Bk.Quan.Q2{}, FBump.strip_arm_prj(rest))
    case _:
      None{}

def FBump.strip_mat_prj.cons(k: List<&2, Word(8n)>, mh: Maybe<&2, Bk.Term>, mr: Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>:
  match mh mr:
    case Some{h2} Some{r2}: Some{Bk.Term.Mat{k, h2, r2}}
    case _ _: None{}

def FBump.strip_mat_prj(t: Bk.Term) -> Maybe<&2, Bk.Term>:
  match t:
    case Bk.Term.Efq{}:
      Some{Bk.Term.Efq{}}
    case Bk.Term.Mat{k, h, rest}:
      FBump.strip_mat_prj.cons(k, FBump.strip_arm_prj(h), FBump.strip_mat_prj(rest))
    case _:
      None{}

def FBump.rewrite_head_tail2.of(m: Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>:
  match m:
    case None{}: None{}
    case Some{m2}: Some{Bk.Term.Prj{m2}}

def FBump.rewrite_head_tail2(t: Bk.Term) -> Maybe<&2, Bk.Term>:
  match t:
    case Bk.Term.Prj{Bk.Term.Mat{k, h, rest}}:
      FBump.rewrite_head_tail2.of(FBump.strip_mat_prj(Bk.Term.Mat{k, h, rest}))
    case _:
      None{}

def FBump.check_unit_depth.need(
  need: Nat, body: Bk.Term,
  rec_mat: Bk.Term -> Nat -> Bool
) -> Bool:
  match need:
    case 0n: True{}
    case 1n+0n:
      match body:
        case Bk.Term.Prj{Bk.Term.Mat{k, h, rest}}:
          rec_mat(Bk.Term.Mat{k, h, rest}, 1n)
        case other:
          FBump.starts_with_unit_mat(other)
    case 1n+(1n+n2):
      match body:
        case Bk.Term.Prj{Bk.Term.Mat{k, h, rest}}:
          rec_mat(Bk.Term.Mat{k, h, rest}, 2n+n2)
        case Bk.Term.Mat{u2, bd2, Bk.Term.Efq{}}:
          Sd.Name.is_eq(u2, Pg.Program.name.unit()) && FBump.starts_with_unit_mat(bd2)
        case _: False{}

def FBump.check_unit_depth.uif(
  ok: Bool, need: Nat, body: Bk.Term,
  rec_mat: Bk.Term -> Nat -> Bool
) -> Bool:
  match ok:
    case False{}: False{}
    case True{}: FBump.check_unit_depth.need(need, body, rec_mat)

def FBump.check_unit_depth.strip(
  m: Maybe<&2, Bk.Term>, fallback: Bk.Term, need: Nat,
  rec_mat: Bk.Term -> Nat -> Bool
) -> Bool:
  match m:
    case Some{m2}: rec_mat(m2, 1n+need)
    case None{}: rec_mat(fallback, 1n+need)

def FBump.check_unit_depth.arm_body(
  fuel: Nat, t: Bk.Term, need: Nat,
  rec_mat: Bk.Term -> Nat -> Bool
) -> Bool:
  match fuel t:
    case 0n _:
      False{}
    case 1n+_ Bk.Term.Mat{u, body, Bk.Term.Efq{}}:
      FBump.check_unit_depth.uif(Sd.Name.is_eq(u, Pg.Program.name.unit()), need, body, rec_mat)
    case 1n+f Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, rest}}:
      FBump.check_unit_depth.arm_body(f, rest, need, rec_mat)
    case 1n+f Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q2{}, rest}}:
      FBump.check_unit_depth.arm_body(f, rest, need, rec_mat)
    case 1n+_ Bk.Term.Prj{Bk.Term.Prj{Bk.Term.Mat{+k, +h, +rest}}}:
      +mat = {Bk.Term.Mat{k, h, rest} : Bk.Term}
      FBump.check_unit_depth.strip(FBump.strip_mat_prj(mat), mat, need, rec_mat)
    case _ _:
      False{}

def FBump.starts_with_two_units(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Mat{u, bd2, Bk.Term.Efq{}}:
      Sd.Name.is_eq(u, Pg.Program.name.unit()) && FBump.starts_with_unit_mat(bd2)
    case _: False{}

def FBump.all_arms_end_in_unit.of(m: Maybe<&2, Fl.Flat.ArmPat>, +need: Nat) -> Bool:
  match m:
    case None{}: False{}
    case Some{Fl.Flat.ArmPat{_, _, bd}}:
      match need:
        case 0n: True{}
        case 1n+0n: FBump.starts_with_unit_mat(bd)
        case 1n+(1n+_): FBump.starts_with_two_units(bd)

def FBump.all_arms_end_in_unit.go(fuel: Nat, t: Bk.Term, +need: Nat) -> Bool:
  match fuel t:
    case 0n _:
      False{}
    case 1n+f Bk.Term.Efq{}:
      True{}
    case 1n+f Bk.Term.Mat{k, +h, rest}:
      +f1 = f
      (FBump.all_arms_end_in_unit.of(Fl.Flat.peel_arm_body(h, k), need) ||
        FBump.check_unit_depth.arm_body(f1, h, need, nm => nn => FBump.all_arms_end_in_unit.go(f1, nm, nn))) &&
      FBump.all_arms_end_in_unit.go(f1, rest, need)
    case _ _:
      False{}

def FBump.is_strict_last_field_pat(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Prj{Bk.Term.Mat{k, h, rest}}:
      FBump.all_arms_end_in_unit.go(8n, Bk.Term.Mat{k, h, rest}, 1n)
    case _:
      False{}

def FBump.peel_arm_body.cons(m: Maybe<&2, FBump.ArmPat>, tag: List<&2, Word(8n)>) -> Maybe<&2, FBump.ArmPat>:
  match m:
    case None{}:
      None{}
    case Some{FBump.ArmPat{_, bk, kd, bd}}:
      Some{FBump.ArmPat{tag, 1n+bk, kd, bd}}

def FBump.peel_arm_body.unit(ok: Bool, tag: List<&2, Word(8n)>, body: Bk.Term) -> Maybe<&2, FBump.ArmPat>:
  match ok:
    case True{}: Some{FBump.ArmPat{tag, 0n, FBump.ArmKind.done{}, body}}
    case False{}: None{}

def FBump.peel_arm_body.ht2(m: Maybe<&2, Bk.Term>, tag: List<&2, Word(8n)>) -> Maybe<&2, FBump.ArmPat>:
  match m:
    case Some{inner2}: Some{FBump.ArmPat{tag, 0n, FBump.ArmKind.head_tail2{}, inner2}}
    case None{}: None{}

def FBump.peel_arm_body.tail(ok: Bool, tag: List<&2, Word(8n)>, +inner: Bk.Term) -> Maybe<&2, FBump.ArmPat>:
  match ok:
    case True{}: Some{FBump.ArmPat{tag, 0n, FBump.ArmKind.tail1{}, inner}}
    case False{}: FBump.peel_arm_body.ht2(FBump.rewrite_head_tail2(inner), tag)

def FBump.peel_arm_body(t: Bk.Term, +tag: List<&2, Word(8n)>) -> Maybe<&2, FBump.ArmPat>:
  match t:
    case Bk.Term.Mat{u, body, Bk.Term.Efq{}}:
      FBump.peel_arm_body.unit(Sd.Name.is_eq(u, Pg.Program.name.unit()), tag, body)
    case Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, rest}}:
      FBump.peel_arm_body.cons(FBump.peel_arm_body(rest, tag), tag)
    case Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q2{}, rest}}:
      FBump.peel_arm_body.cons(FBump.peel_arm_body(rest, tag), tag)
    case Bk.Term.Prj{+inner}:
      FBump.peel_arm_body.tail(FBump.is_strict_last_field_pat(inner), tag, inner)
    case _:
      None{}

def FBump.peel_arms.cons(ma: Maybe<&2, FBump.ArmPat>, mr: Maybe<&2, FBump.ArmsPat>) -> Maybe<&2, FBump.ArmsPat>:
  match ma mr:
    case Some{a} Some{FBump.ArmsPat{rs, def_opt}}:
      Some{FBump.ArmsPat{Con{a, rs}, def_opt}}
    case _ _:
      None{}

def FBump.peel_arms.def(ok: Bool, body: Bk.Term) -> Maybe<&2, FBump.ArmsPat>:
  match ok:
    case True{}:
      Some{FBump.ArmsPat{[], Some{FBump.DefaultArm{body}}}}
    case False{}:
      None{}

def FBump.peel_arms(t: Bk.Term) -> Maybe<&2, FBump.ArmsPat>:
  match t:
    case Bk.Term.Efq{}:
      Some{FBump.ArmsPat{[], None{}}}
    case Bk.Term.Mat{+k, h, rest}:
      FBump.peel_arms.cons(FBump.peel_arm_body(h, k), FBump.peel_arms(rest))
    case Bk.Term.Lam{_, Bk.Term.Lam{_, +body}}:
      FBump.peel_arms.def(Nat.is_eq(An.Analysis.uses(body, 0n), 0n), body)
    case _:
      None{}

def FBump.total_k(bound_k: Nat, kd: FBump.ArmKind) -> Nat:
  match kd:
    case FBump.ArmKind.done{}: bound_k
    case FBump.ArmKind.tail1{}: 1n+bound_k
    case FBump.ArmKind.head_tail2{}: 2n+bound_k

def FBump.emit_arm_unpack.succ(
  is_succ: Bool,
  +sr: Nat,
  +base: Nat,
  +reuse_r: Nat,
  heap_unpack: Ir.Bir.Stmt,
  adj: Ir.Bir.Stmt
) -> Ir.Bir.Stmt:
  match is_succ:
    case False{}:
      Ir.Bir.Stmt.seq{heap_unpack, adj}
    case True{}:
      +is_nat = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}},
        Ir.Bir.Expr.const64{Lw.Lower.w64(FBump.tag.nat())}} : Ir.Bir.Expr}
      +unbox_succ = Ir.Bir.do([
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{sr}, FBump.imm_nat(1)},
          Ir.Bir.Stmt.set{base, Fl.Flat.imm_nullary(FBump.lab.zero())},
          Ir.Bir.Stmt.set{base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}}}
        },
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.if{is_nat, unbox_succ, heap_unpack}, adj}

def FBump.emit_arm_unpack.pick(
  is_succ: Bool,
  is_wcon: Bool,
  +sr: Nat,
  +base: Nat,
  +reuse_r: Nat,
  heap_unpack: Ir.Bir.Stmt,
  adj: Ir.Bir.Stmt
) -> Ir.Bir.Stmt:
  match is_succ:
    case True{}:
      FBump.emit_arm_unpack.succ(True{}, sr, base, reuse_r, heap_unpack, adj)
    case False{}:
      Fl.Flat.emit_arm_unpack.wcon(is_wcon, sr, base, reuse_r, heap_unpack, adj)

def FBump.emit_arm_unpack(
  +total_k: Nat,
  +bound_k: Nat,
  +lid: U32,
  +sr: Nat,
  +base: Nat,
  +reuse_r: Nat,
  +hdr_r: Nat,
  +tmp_r: Nat,
  +body: Bk.Term
) -> Ir.Bir.Stmt:
  match total_k:
    case 0n:
      Ir.Bir.Stmt.nop{}
    case 1n+km:
      +tk = {1n+km : Nat}
      +heap_unpack = Ir.Bir.do([
        Fl.Flat.load_flat_fields(tk, sr, base, 16),
        Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(32)}},
            Ir.Bir.Expr.const64{Lw.Lower.w64(1)}},
          Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
          Ir.Bir.do([
            Fl.Flat.inc_flat_fields(tk, base, tmp_r),
            Rc.Rc.emit_dec(sr, tmp_r),
            Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
          ])
        }
      ])
      +adj = Fl.Flat.adjust_flat_fields(bound_k, base, body, tmp_r)
      FBump.emit_arm_unpack.pick(
        U32.is_eq(lid, FBump.lab.succ()) && Nat.is_eq(tk, 1n),
        U32.is_eq(lid, Lw.Lower.lab.wcon()) && Nat.is_eq(tk, 2n),
        sr, base, reuse_r, heap_unpack, adj)

# 3. Flat TRMC & `Succ` TRMA Detection
# ------------------------------------

def FBump.is_flat_trmc_fields(+k: List<&2, Word(8n)>, +ar: Nat, fs: List<&2, Bk.Term>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{last, Nil{}}:
      Bm.Bump.is_self_call(k, ar, last)
    case Con{f, rest}:
      An.Analysis.no_ref(k, f) && FBump.is_flat_trmc_fields(k, ar, rest)

def FBump.is_trmc_ctor(+k: List<&2, Word(8n)>, +ar: Nat, m: Maybe<&2, Fl.Flat.CtorTerm>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Fl.Flat.CtorTerm{+tag, fs}}:
      Bool.not(Sd.Name.is_eq(tag, Pg.Program.name.wcon())) &&
      Bool.not(Sd.Name.is_eq(tag, FBump.name.succ())) &&
      FBump.is_flat_trmc_fields(k, ar, fs)

def FBump.is_trmc_expr(+k: List<&2, Word(8n)>, +ar: Nat, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ann{x, _}:
      FBump.is_trmc_expr(k, ar, x)
    case other:
      FBump.is_trmc_ctor(k, ar, Fl.Flat.match_ctor_term(other))

def FBump.is_trma_ctor(+k: List<&2, Word(8n)>, +ar: Nat, m: Maybe<&2, Fl.Flat.CtorTerm>) -> Bool:
  match m:
    case Some{Fl.Flat.CtorTerm{tag, Con{last, Nil{}}}}:
      Sd.Name.is_eq(tag, FBump.name.succ()) && Bm.Bump.is_self_call(k, ar, last)
    case _:
      False{}

# True iff `t` is `Succ{self(args)}` (compilable to an O(1)-frame unboxed `+8`
# accumulator loop with 0 heap allocations!).
def FBump.is_trma_expr(+k: List<&2, Word(8n)>, +ar: Nat, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ann{x, _}:
      FBump.is_trma_expr(k, ar, x)
    case other:
      FBump.is_trma_ctor(k, ar, Fl.Flat.match_ctor_term(other))

def FBump.is_trmc_only.go(fuel: Nat, t: Bk.Term, +k: List<&2, Word(8n)>, +ar: Nat) -> Bool:
  match fuel t:
    case 0n _:
      False{}
    case 1n+f Bk.Term.Lam{_, body}:
      FBump.is_trmc_only.go(f, body, k, ar)
    case 1n+f Bk.Term.Prj{h}:
      FBump.is_trmc_only.go(f, h, k, ar)
    case 1n+f Bk.Term.Mat{_, h, m}:
      +f1 = f
      FBump.is_trmc_only.go(f1, h, k, ar) && FBump.is_trmc_only.go(f1, m, k, ar)
    case 1n+_ Bk.Term.Efq{}:
      True{}
    case 1n+f Bk.Term.Ann{x, _}:
      FBump.is_trmc_only.go(f, x, k, ar)
    case 1n+f Bk.Term.Let{Bk.Quan.Q0{}, _, body}:
      FBump.is_trmc_only.go(f, body, k, ar)
    case 1n+f Bk.Term.Let{_, v, body}:
      An.Analysis.no_ref(k, v) && FBump.is_trmc_only.go(f, body, k, ar)
    case 1n+f Bk.Term.Rwt{e, _, body}:
      An.Analysis.no_ref(k, e) && FBump.is_trmc_only.go(f, body, k, ar)
    case 1n+f Bk.Term.App{q, fn_t, x}:
      +f1 = f
      Bm.Bump.is_trmc_only.app_hd(k, ar, Lw.Lower.spine(Bk.Term.App{q, fn_t, x}),
        hd => FBump.is_trmc_only.go(f1, hd, k, ar))
    case 1n+_ +other:
      An.Analysis.no_ref(k, other) || FBump.is_trmc_expr(k, ar, other)

def FBump.is_trmc_only(+t: Bk.Term, +k: List<&2, Word(8n)>, +ar: Nat) -> Bool:
  FBump.is_trmc_only.go(4n+Pg.Term.size(t), t, k, ar)

def FBump.is_trma_only.go(fuel: Nat, t: Bk.Term, +k: List<&2, Word(8n)>, +ar: Nat) -> Bool:
  match fuel t:
    case 0n _:
      False{}
    case 1n+f Bk.Term.Lam{_, body}:
      FBump.is_trma_only.go(f, body, k, ar)
    case 1n+f Bk.Term.Prj{h}:
      FBump.is_trma_only.go(f, h, k, ar)
    case 1n+f Bk.Term.Mat{_, h, m}:
      +f1 = f
      FBump.is_trma_only.go(f1, h, k, ar) && FBump.is_trma_only.go(f1, m, k, ar)
    case 1n+_ Bk.Term.Efq{}:
      True{}
    case 1n+f Bk.Term.Ann{x, _}:
      FBump.is_trma_only.go(f, x, k, ar)
    case 1n+f Bk.Term.Let{Bk.Quan.Q0{}, _, body}:
      FBump.is_trma_only.go(f, body, k, ar)
    case 1n+f Bk.Term.Let{_, v, body}:
      An.Analysis.no_ref(k, v) && FBump.is_trma_only.go(f, body, k, ar)
    case 1n+f Bk.Term.Rwt{e, _, body}:
      An.Analysis.no_ref(k, e) && FBump.is_trma_only.go(f, body, k, ar)
    case 1n+f Bk.Term.App{q, fn_t, x}:
      +f1 = f
      Bm.Bump.is_trmc_only.app_hd(k, ar, Lw.Lower.spine(Bk.Term.App{q, fn_t, x}),
        hd => FBump.is_trma_only.go(f1, hd, k, ar))
    case 1n+_ +other:
      An.Analysis.no_ref(k, other) || FBump.is_trma_expr(k, ar, other)

def FBump.is_trma_only(+t: Bk.Term, +k: List<&2, Word(8n)>, +ar: Nat) -> Bool:
  FBump.is_trma_only.go(4n+Pg.Term.size(t), t, k, ar)

# 4. Flat Direct / Self-Loop / Flat TRMC / `Succ` TRMA / Closure Lowerer
# ----------------------------------------------------------------------

# TRMA exit: `acc_r` holds `(steps << 3)`. Adds `steps` onto `res_r` in O(1)
# register ops whenever `res_r` is `Zero` or Tag 4 `ImmNat`!
def FBump.emit_trma_exit(+acc_r: Nat, +res_r: Nat, +tmp_r: Nat) -> Ir.Bir.Stmt:
  +hdr = Fl.Flat.ctor_header(2)
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{acc_r}},
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{res_r}, Fl.Flat.imm_nullary(FBump.lab.zero())},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{acc_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(FBump.tag.nat())}}},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
          Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{res_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(7)}},
          Ir.Bir.Expr.const64{Lw.Lower.w64(FBump.tag.nat())}},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{res_r}, Ir.Bir.Expr.get{acc_r}}},
        Ir.Bir.do([
          Ir.Bir.Stmt.while{
            Ir.Bir.Expr.get{acc_r},
            Ir.Bir.do([
              Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lw.Lower.w64(2)}], tmp_r},
              Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{tmp_r}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}},
              Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 0, Ir.Bir.Expr.const64{hdr}},
              Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 8, Lw.Lower.imm_lab(FBump.lab.succ())},
              Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{tmp_r}, 16, Ir.Bir.Expr.get{res_r}},
              Ir.Bir.Stmt.set{res_r, Ir.Bir.Expr.get{tmp_r}},
              Ir.Bir.Stmt.set{acc_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{acc_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}}}
            ])
          },
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{res_r}}
        ])
      }
    }
  }

def FBump.wrap_trma_body(
  +cont_r: Nat, +res_r: Nat, +acc_r: Nat, +tmp_r: Nat, body_s: Ir.Bir.Stmt, out_r: Nat
) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{acc_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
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
    FBump.emit_trma_exit(acc_r, res_r, tmp_r)
  ])

def FBump.dctx_push_regs(n: Nat, +reg: Nat, ctx: Bm.Bump.DirectCtx) -> Bm.Bump.DirectCtx:
  match n:
    case 0n:
      ctx
    case 1n+m:
      FBump.dctx_push_regs(m, 1n+reg, Bm.Bump.dctx_push(ctx, reg))

def FBump.dprj_wrap(reuse_r: Nat, slot_r: Nat, out: Bm.Bump.DirectOut) -> Bm.Bump.DirectOut:
  match out:
    case Bm.Bump.DirectOut{ok, s, r, nr, ul, ut}:
      Bm.Bump.DirectOut{ok, Ir.Bir.Stmt.seq{s, Fl.Flat.emit_free_reuse_shell(reuse_r, slot_r)}, r, nr, ul, ut}

def FBump.dprj_wrap_k(tk: Nat, reuse_r: Nat, slot_r: Nat, out: Bm.Bump.DirectOut) -> Bm.Bump.DirectOut:
  match tk:
    case 0n: out
    case 1n+_: FBump.dprj_wrap(reuse_r, slot_r, out)

def FBump.dctx_reuse_k(tk: Nat, rr: Nat, ctx: Bm.Bump.DirectCtx) -> Bm.Bump.DirectCtx:
  match tk:
    case 0n: ctx
    case 1n+_: Bm.Bump.dctx_reuse(ctx, Some{rr})

def FBump.emit_self_jump(
  +arg_regs: List<&2, Nat>,
  +ctx: Bm.Bump.DirectCtx,
  +next_reg: Nat,
  uses_trmc: Bool
) -> Bm.Bump.DirectOut:
  +n = List.length(&2, Nat, arg_regs)
  +slot_r = next_reg
  +tbase = {1n+next_reg : Nat}
  +step_s = Ir.Bir.do([
    Fl.Flat.emit_free_reuse_opt(Bm.Bump.dctx_get_reuse(ctx), slot_r),
    Lw.Lower.assign_params.go(arg_regs, tbase),
    Lw.Lower.copy_from_temps.go(n, tbase, 0n),
    Ir.Bir.Stmt.set{Bm.Bump.dctx_cont(ctx), Ir.Bir.Expr.const64{Lw.Lower.w64(1)}}
  ])
  Bm.Bump.DirectOut{True{}, step_s, Bm.Bump.dctx_res(ctx), Nat.add(tbase, n), True{}, uses_trmc}

def FBump.emit_direct_or_over.if(
  is_self: Bool,
  fn_idx: U32,
  +ar: Nat,
  +arg_regs: List<&2, Nat>,
  +ctx: Bm.Bump.DirectCtx,
  +next_reg: Nat
) -> Bm.Bump.DirectOut:
  match is_self:
    case True{}:
      FBump.emit_self_jump(arg_regs, ctx, next_reg, False{})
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
      Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, s, dst, 1n+next_reg, False{}, False{}}, +o1 =>
        Bm.Bump.apply_open_regs(extra, Bm.Bump.dout_reg(o1), Bm.Bump.dout_next(o1)))

def FBump.emit_direct_or_over.check(
  ge: Bool,
  fn_idx: U32,
  +ar: Nat,
  tail_pos: Bool,
  k: List<&2, Word(8n)>,
  +arg_regs: List<&2, Nat>,
  +ctx: Bm.Bump.DirectCtx,
  next_reg: Nat
) -> Bm.Bump.DirectOut:
  match ge:
    case False{}:
      Bm.Bump.dfail(next_reg)
    case True{}:
      +is_self = tail_pos &&
        Nat.is_eq(ar, List.length(&2, Nat, arg_regs)) &&
        Sd.Name.is_eq(k, Bm.Bump.dctx_self_k(ctx)) &&
        Nat.is_eq(ar, Bm.Bump.dctx_self_ar(ctx))
      FBump.emit_direct_or_over.if(is_self, fn_idx, ar, arg_regs, ctx, next_reg)

def FBump.emit_ref_call.sig(
  ms: Maybe<&2, Lw.DefSig>,
  tail_pos: Bool,
  +k: List<&2, Word(8n)>,
  +arg_regs: List<&2, Nat>,
  +ctx: Bm.Bump.DirectCtx,
  next_reg: Nat
) -> Bm.Bump.DirectOut:
  match ms:
    case Some{Lw.DefSig{_, fi, +ar, _}}:
      FBump.emit_direct_or_over.check(Nat.is_le(ar, List.length(&2, Nat, arg_regs)),
        fi, ar, tail_pos, k, arg_regs, ctx, next_reg)
    case None{}:
      Bm.Bump.emit_ref_call.clos(Lf.Lift.lookup_closure(Bm.Bump.dctx_closures(ctx), k), arg_regs, next_reg)

def FBump.finish_ctor.succ(
  is_succ: Bool, lid: U32, r0: Nat, ctx: Bm.Bump.DirectCtx, next_reg: Nat
) -> Bm.Bump.DirectOut:
  match is_succ:
    case True{}:
      Bm.Bump.from_lower(FBump.emit_succ(Bm.Bump.dctx_get_reuse(ctx), r0, next_reg))
    case False{}:
      Bm.Bump.from_lower(FBump.emit_flat_alloc(Bm.Bump.dctx_get_reuse(ctx), lid, [r0], next_reg))

def FBump.finish_ctor.wcon(
  is_wcon: Bool, lid: U32, r0: Nat, r1: Nat, ctx: Bm.Bump.DirectCtx, next_reg: Nat
) -> Bm.Bump.DirectOut:
  match is_wcon:
    case True{}:
      Bm.Bump.from_lower(FBump.emit_wcon(Bm.Bump.dctx_get_reuse(ctx), r0, r1, next_reg))
    case False{}:
      Bm.Bump.from_lower(FBump.emit_flat_alloc(Bm.Bump.dctx_get_reuse(ctx), lid, [r0, r1], next_reg))

def FBump.finish_ctor(
  lid_m: Maybe<&2, U32>,
  +field_regs: List<&2, Nat>,
  ctx: Bm.Bump.DirectCtx,
  +next_reg: Nat
) -> Bm.Bump.DirectOut:
  match lid_m:
    case None{}:
      Bm.Bump.dfail(next_reg)
    case Some{+lid}:
      match field_regs:
        case Nil{}:
          Bm.Bump.DirectOut{True{}, Ir.Bir.Stmt.set{next_reg, Fl.Flat.imm_nullary(lid)}, next_reg, 1n+next_reg, False{}, False{}}
        case Con{r0, Nil{}}:
          FBump.finish_ctor.succ(U32.is_eq(lid, FBump.lab.succ()), lid, r0, ctx, next_reg)
        case Con{r0, Con{r1, Nil{}}}:
          FBump.finish_ctor.wcon(U32.is_eq(lid, Lw.Lower.lab.wcon()), lid, r0, r1, ctx, next_reg)
        case other:
          Bm.Bump.from_lower(FBump.emit_flat_alloc(Bm.Bump.dctx_get_reuse(ctx), lid, other, next_reg))

# Flat TRMC hole byte offset for last field of a `k`-field flat constructor
# (`prefix_len = k - 1`): header `[0..8)`, tag `[8..16)`, field `i` `[16 + 8*i .. 24 + 8*i)`.
def FBump.flat_trmc_hole_off(prefix_len: Nat) -> U32:
  U32.add(16, U32.shln(U32.from_nat(prefix_len), 3n))

def FBump.emit_flat_trmc_node(
  lid_m: Maybe<&2, U32>,
  +prefix_regs: List<&2, Nat>,
  sargs: List<&2, Lw.SpineArg>,
  +ctx: Bm.Bump.DirectCtx,
  +next_reg: Nat,
  on_args: List<&2, Lw.SpineArg> -> Nat -> Bm.Bump.DirectOut
) -> Bm.Bump.DirectOut:
  match lid_m:
    case None{}:
      Bm.Bump.dfail(next_reg)
    case Some{lid}:
      +z_r = next_reg
      +s_z = {Ir.Bir.Stmt.set{z_r, Ir.Bir.Expr.const64{Word.zero(64n)}} : Ir.Bir.Stmt}
      +all_fields = List.append(&2, Nat, prefix_regs, [z_r])
      +hole_off = FBump.flat_trmc_hole_off(List.length(&2, Nat, prefix_regs))
      Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, s_z, z_r, 1n+z_r, True{}, True{}}, _ =>
        Bm.Bump.dseq(Bm.Bump.from_lower(FBump.emit_flat_alloc(Bm.Bump.dctx_get_reuse(ctx), lid, all_fields, 1n+z_r)), +onode =>
          +ptr_r = Bm.Bump.dout_reg(onode)
          +nh_r = Bm.Bump.dout_next(onode)
          +s_nh = {Ir.Bir.Stmt.set{nh_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.const64{Lw.Lower.w64(hole_off)}}} : Ir.Bir.Stmt}
          +s_link = Bm.Bump.emit_trmc_link(Bm.Bump.dctx_root(ctx), Bm.Bump.dctx_hole(ctx), ptr_r, nh_r)
          Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, Ir.Bir.Stmt.seq{s_nh, s_link}, ptr_r, 1n+nh_r, True{}, True{}}, _ =>
            on_args(sargs, 1n+nh_r))))

def FBump.darm_with_lid(
  lid_m: Maybe<&2, U32>,
  cont: U32 -> Bm.Bump.DirectOut,
  next_reg: Nat
) -> Bm.Bump.DirectOut:
  match lid_m:
    case None{}:
      Bm.Bump.dfail(next_reg)
    case Some{lid}:
      cont(lid)

def FBump.darm_branch(
  lid_m: Maybe<&2, U32>,
  tag_r: Nat,
  oh: Bm.Bump.DirectOut,
  om: Bm.Bump.DirectOut,
  +next_reg: Nat
) -> Bm.Bump.DirectOut:
  match lid_m oh om:
    case Some{lid} Bm.Bump.DirectOut{True{}, sh, rh, nrh, ulh, uth} Bm.Bump.DirectOut{True{}, sm, rm, nrm, ulm, utm}:
      +dst = Nat.max(nrh, nrm)
      +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lw.Lower.imm_lab(lid)} : Ir.Bir.Expr}
      +s = {Ir.Bir.Stmt.if{
        cond,
        Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}},
        Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}
      } : Ir.Bir.Stmt}
      Bm.Bump.DirectOut{True{}, s, dst, 1n+dst, ulh || ulm, uth || utm}
    case _ _ _:
      Bm.Bump.dfail(next_reg)

def FBump.ddispatch_ctor(
  mc: Maybe<&2, Fl.Flat.CtorTerm>,
  on_ctor: Fl.Flat.CtorTerm -> Bm.Bump.DirectOut,
  on_raw: Unit -> Bm.Bump.DirectOut
) -> Bm.Bump.DirectOut:
  match mc:
    case Some{ct}:
      on_ctor(ct)
    case None{}:
      on_raw(Unit{})

def FBump.ddispatch_arms(
  ma: Maybe<&2, FBump.ArmsPat>,
  on_arms: List<&2, FBump.ArmPat> -> Maybe<&2, FBump.DefaultArm> -> Bm.Bump.DirectOut,
  on_raw: Unit -> Bm.Bump.DirectOut
) -> Bm.Bump.DirectOut:
  match ma:
    case Some{FBump.ArmsPat{arms, def_arm}}:
      on_arms(arms, def_arm)
    case None{}:
      on_raw(Unit{})

def FBump.ddispatch_const(
  mc: Maybe<&2, Word(64n)>,
  +next_reg: Nat,
  on_other: Unit -> Bm.Bump.DirectOut
) -> Bm.Bump.DirectOut:
  match mc:
    case Some{w}:
      Bm.Bump.DirectOut{True{}, Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.const64{w}}, next_reg, 1n+next_reg, False{}, False{}}
    case None{}:
      on_other(Unit{})

def FBump.darm_tail_args(
  kd: FBump.ArmKind, +tail_r: Nat, +unit_r: Nat, rest_args: List<&2, Nat>
) -> List<&2, Nat>:
  match kd:
    case FBump.ArmKind.done{}: rest_args
    case FBump.ArmKind.tail1{}: Con{tail_r, Con{unit_r, rest_args}}
    case FBump.ArmKind.head_tail2{}: Con{tail_r, Con{1n+tail_r, Con{unit_r, rest_args}}}

def FBump.darm_unit_stmt(kd: FBump.ArmKind, +unit_r: Nat) -> Ir.Bir.Stmt:
  match kd:
    case FBump.ArmKind.done{}: Ir.Bir.Stmt.nop{}
    case FBump.ArmKind.tail1{}: Ir.Bir.Stmt.set{unit_r, Lw.Lower.imm_lab(Lw.Lower.lab.unit())}
    case FBump.ArmKind.head_tail2{}: Ir.Bir.Stmt.set{unit_r, Lw.Lower.imm_lab(Lw.Lower.lab.unit())}

type FBump.DMode is Data:
  FBump.DMode.apply{args: List<&2, Nat>, t: Bk.Term, tail: Bool}
  FBump.DMode.spine{hd: Bk.Term, args: List<&2, Lw.SpineArg>, acc_regs: List<&2, Nat>, tail: Bool, outer_args: List<&2, Nat>}
  FBump.DMode.ctor{tag: List<&2, Word(8n)>, fields: List<&2, Bk.Term>, acc_regs: List<&2, Nat>}
  FBump.DMode.flat_trmc{tag: List<&2, Word(8n)>, fields: List<&2, Bk.Term>, acc_regs: List<&2, Nat>}
  FBump.DMode.trmc_args{args: List<&2, Lw.SpineArg>, acc_regs: List<&2, Nat>}
  FBump.DMode.arms{arms: List<&2, FBump.ArmPat>, def_arm: Maybe<&2, FBump.DefaultArm>, sr: Nat, tag_r: Nat, rest_args: List<&2, Nat>, tail: Bool, full_mat: Bk.Term}

type FBump.InlineDef is Data:
  FBump.InlineDef{name: List<&2, Word(8n)>, arity: Nat, body: Bk.Term}

def FBump.lookup_inline.if(hit: Bool, d: FBump.InlineDef, rest: Maybe<&2, FBump.InlineDef>) -> Maybe<&2, FBump.InlineDef>:
  match hit:
    case True{}: Some{d}
    case False{}: rest

def FBump.lookup_inline(inls: List<&2, FBump.InlineDef>, +k: List<&2, Word(8n)>) -> Maybe<&2, FBump.InlineDef>:
  match inls:
    case Nil{}: None{}
    case Con{FBump.InlineDef{+nm, ar, bd}, rest}:
      FBump.lookup_inline.if(Sd.Name.is_eq(nm, k), FBump.InlineDef{nm, ar, bd}, FBump.lookup_inline(rest, k))

def FBump.dgo_spine_inline.if(
  ok: Bool, bd: Bk.Term, +ar: Nat, +all_args: List<&2, Nat>,
  on_inl: Bk.Term -> List<&2, Nat> -> List<&2, Nat> -> Bm.Bump.DirectOut,
  on_call: Unit -> Bm.Bump.DirectOut
) -> Bm.Bump.DirectOut:
  match ok:
    case False{}: on_call(Unit{})
    case True{}: on_inl(bd, List.take(&2, Nat, all_args, ar), List.drop(&2, Nat, all_args, ar))

def FBump.dgo_spine_inline(
  mi: Maybe<&2, FBump.InlineDef>,
  +all_args: List<&2, Nat>,
  on_inl: Bk.Term -> List<&2, Nat> -> List<&2, Nat> -> Bm.Bump.DirectOut,
  on_call: Unit -> Bm.Bump.DirectOut
) -> Bm.Bump.DirectOut:
  match mi:
    case None{}:
      on_call(Unit{})
    case Some{FBump.InlineDef{_, +ar, bd}}:
      FBump.dgo_spine_inline.if(Nat.is_le(ar, List.length(&2, Nat, all_args)), bd, ar, all_args, on_inl, on_call)

def FBump.dgo_spine_done(
  hd: Bk.Term,
  arg_regs: List<&2, Nat>,
  outer_args: List<&2, Nat>,
  tail: Bool,
  inls: List<&2, FBump.InlineDef>,
  +ctx: Bm.Bump.DirectCtx,
  next_reg: Nat,
  on_case: Bk.Term -> List<&2, Nat> -> Bm.Bump.DirectOut,
  on_inl: Bk.Term -> List<&2, Nat> -> List<&2, Nat> -> Bm.Bump.DirectOut,
  on_open: Bk.Term -> List<&2, Nat> -> Bm.Bump.DirectOut
) -> Bm.Bump.DirectOut:
  match hd:
    case Bk.Term.Ref{+k}:
      +all_args = List.append(&2, Nat, arg_regs, outer_args)
      FBump.dgo_spine_inline(FBump.lookup_inline(inls, k), all_args, on_inl, _ =>
        FBump.emit_ref_call.sig(Lw.Lower.lookup_sig(Bm.Bump.dctx_sigs(ctx), k), tail, k, all_args, ctx, next_reg))
    case +other:
      Bm.Bump.dgo_spine_done.other(Lf.Lift.is_case_head(other), other, arg_regs, outer_args, tail, ctx, next_reg, on_case, on_open)

def FBump.dgo_ctor_mode(do_trmc: Bool, ct: Fl.Flat.CtorTerm) -> FBump.DMode:
  match do_trmc ct:
    case True{} Fl.Flat.CtorTerm{tag, fs}:
      FBump.DMode.flat_trmc{tag, fs, []}
    case False{} Fl.Flat.CtorTerm{tag, fs}:
      FBump.DMode.ctor{tag, fs, []}

def FBump.dgo_trma_step.ctor(
  mc: Maybe<&2, Fl.Flat.CtorTerm>,
  +ctx: Bm.Bump.DirectCtx,
  +next_reg: Nat,
  on_args: List<&2, Lw.SpineArg> -> Bm.Bump.DirectOut,
  on_other: Unit -> Bm.Bump.DirectOut
) -> Bm.Bump.DirectOut:
  match mc:
    case Some{Fl.Flat.CtorTerm{_, Con{last_call, Nil{}}}}:
      +s_inc = {Ir.Bir.Stmt.set{Bm.Bump.dctx_hole(ctx),
        Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{Bm.Bump.dctx_hole(ctx)}, Ir.Bir.Expr.const64{Lw.Lower.w64(8)}}} : Ir.Bir.Stmt}
      Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, s_inc, next_reg, next_reg, True{}, True{}}, _ =>
        on_args(Bm.Bump.spine_args_of(last_call)))
    case _:
      on_other(Unit{})

def FBump.dgo_trma_step(
  do_trma: Bool,
  +tup: Bk.Term,
  +ctx: Bm.Bump.DirectCtx,
  +next_reg: Nat,
  on_args: List<&2, Lw.SpineArg> -> Bm.Bump.DirectOut,
  on_other: Unit -> Bm.Bump.DirectOut
) -> Bm.Bump.DirectOut:
  match do_trma:
    case False{}:
      on_other(Unit{})
    case True{}:
      FBump.dgo_trma_step.ctor(Fl.Flat.match_ctor_term(tup), ctx, next_reg, on_args, on_other)

def FBump.dctx_for_inline(ctx: Bm.Bump.DirectCtx) -> Bm.Bump.DirectCtx:
  match ctx:
    case Bm.Bump.DirectCtx{_, _, cr, rr, rt, hl, _, sg, lb, cl, _, _}:
      Bm.Bump.DirectCtx{[], 0n, cr, rr, rt, hl, False{}, sg, lb, cl, [], None{}}

def FBump.dgo(
  fuel: Nat,
  mode: FBump.DMode,
  +trma_on: Bool,
  +inls: List<&2, FBump.InlineDef>,
  +ctx: Bm.Bump.DirectCtx,
  +next_reg: Nat
) -> Bm.Bump.DirectOut:
  match fuel mode:
    case 0n _:
      Bm.Bump.dfail(next_reg)
    case 1n+f FBump.DMode.flat_trmc{+tag, fs, acc_regs}:
      match fs:
        case Nil{}:
          Bm.Bump.dfail(next_reg)
        case Con{last_call, Nil{}}:
          +f1 = f
          FBump.emit_flat_trmc_node(
            Lw.Lower.lookup_name(Bm.Bump.dctx_labs(ctx), tag),
            Lw.Lower.rev_regs.go(acc_regs, []),
            Bm.Bump.spine_args_of(last_call),
            ctx, next_reg,
            sargs => nr1 => FBump.dgo(f1, FBump.DMode.trmc_args{sargs, []}, trma_on, inls, ctx, nr1))
        case Con{f0, Con{f1_t, frest}}:
          +f1 = f
          Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], f0, False{}}, trma_on, inls, Bm.Bump.dctx_reuse(ctx, None{}), next_reg), +oa =>
            FBump.dgo(f1, FBump.DMode.flat_trmc{tag, Con{f1_t, frest}, Con{Bm.Bump.dout_reg(oa), acc_regs}}, trma_on, inls, ctx, Bm.Bump.dout_next(oa)))
    case 1n+f FBump.DMode.trmc_args{Nil{}, acc_regs}:
      FBump.emit_self_jump(Lw.Lower.rev_regs.go(acc_regs, []), ctx, next_reg, True{})
    case 1n+f FBump.DMode.trmc_args{Con{Lw.SpineArg{Bk.Quan.Q0{}, _}, rest}, acc_regs}:
      +s1 = {Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()} : Ir.Bir.Stmt}
      Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, s1, next_reg, 1n+next_reg, True{}, True{}}, _ =>
        FBump.dgo(f, FBump.DMode.trmc_args{rest, Con{next_reg, acc_regs}}, trma_on, inls, ctx, 1n+next_reg))
    case 1n+f FBump.DMode.trmc_args{Con{Lw.SpineArg{_, x}, rest}, acc_regs}:
      +f1 = f
      Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], x, False{}}, trma_on, inls, Bm.Bump.dctx_reuse(ctx, None{}), next_reg), +ox =>
        FBump.dgo(f1, FBump.DMode.trmc_args{rest, Con{Bm.Bump.dout_reg(ox), acc_regs}}, trma_on, inls, ctx, Bm.Bump.dout_next(ox)))
    case 1n+f FBump.DMode.ctor{+tag, fs, acc_regs}:
      match fs:
        case Nil{}:
          FBump.finish_ctor(Lw.Lower.lookup_name(Bm.Bump.dctx_labs(ctx), tag),
            Lw.Lower.rev_regs.go(acc_regs, []), ctx, next_reg)
        case Con{x, rest}:
          +f1 = f
          Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], x, False{}}, trma_on, inls, Bm.Bump.dctx_reuse(ctx, None{}), next_reg), +ox =>
            FBump.dgo(f1, FBump.DMode.ctor{tag, rest, Con{Bm.Bump.dout_reg(ox), acc_regs}}, trma_on, inls, ctx, Bm.Bump.dout_next(ox)))
    case 1n+f FBump.DMode.spine{hd, Nil{}, acc_regs, +tail, outer_args}:
      +f1 = f
      FBump.dgo_spine_done(hd, Lw.Lower.rev_regs.go(acc_regs, []), outer_args, tail, inls, ctx, next_reg,
        ch => all_args => FBump.dgo(f1, FBump.DMode.apply{all_args, ch, tail}, trma_on, inls, ctx, next_reg),
        bd => first => extra => Bm.Bump.dseq(
          FBump.dgo(f1, FBump.DMode.apply{first, bd, False{}}, False{}, inls, FBump.dctx_for_inline(ctx), next_reg),
          +oi => Bm.Bump.apply_open_regs(extra, Bm.Bump.dout_reg(oi), Bm.Bump.dout_next(oi))),
        fn_t => all_args => Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], fn_t, False{}}, trma_on, inls, Bm.Bump.dctx_reuse(ctx, None{}), next_reg), +of =>
          Bm.Bump.apply_open_regs(all_args, Bm.Bump.dout_reg(of), Bm.Bump.dout_next(of))))
    case 1n+f FBump.DMode.spine{hd, Con{Lw.SpineArg{Bk.Quan.Q0{}, _}, rest}, acc_regs, tail, outer_args}:
      +s1 = {Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()} : Ir.Bir.Stmt}
      Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, s1, next_reg, 1n+next_reg, False{}, False{}}, _ =>
        FBump.dgo(f, FBump.DMode.spine{hd, rest, Con{next_reg, acc_regs}, tail, outer_args}, trma_on, inls, ctx, 1n+next_reg))
    case 1n+f FBump.DMode.spine{hd, Con{Lw.SpineArg{_, x}, rest}, acc_regs, tail, outer_args}:
      +f1 = f
      Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], x, False{}}, trma_on, inls, Bm.Bump.dctx_reuse(ctx, None{}), next_reg), +ox =>
        FBump.dgo(f1, FBump.DMode.spine{hd, rest, Con{Bm.Bump.dout_reg(ox), acc_regs}, tail, outer_args}, trma_on, inls, ctx, Bm.Bump.dout_next(ox)))
    case 1n+f FBump.DMode.arms{arms, +def_arm, +sr, +tag_r, +rest_args, +tail_pos, +full_mat}:
      match arms:
        case Nil{}:
          match def_arm:
            case None{}:
              Bm.Bump.DirectOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}, False{}}
            case Some{FBump.DefaultArm{+def_body}}:
              +q0_r = next_reg
              +tmp_r = {1n+next_reg : Nat}
              +nr1 = {2n+next_reg : Nat}
              +drop_s = Fl.Flat.drop_arm_diff.go(Bm.Bump.dctx_env(ctx), 0n, 2n, def_body, full_mat, tmp_r)
              +pre = Ir.Bir.do([
                drop_s,
                Rc.Rc.emit_dec(sr, tmp_r),
                Ir.Bir.Stmt.set{q0_r, Lw.Lower.imm_q0()}
              ])
              +ctx_def = Bm.Bump.dctx_push(Bm.Bump.dctx_push(Bm.Bump.dctx_reuse(ctx, None{}), tag_r), q0_r)
              Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, pre, q0_r, nr1, False{}, False{}}, _ =>
                FBump.dgo(f, FBump.DMode.apply{rest_args, def_body, tail_pos}, trma_on, inls, ctx_def, nr1))
        case Con{FBump.ArmPat{+tag, +bk, +ht, +body}, rest_arms}:
          +f1 = f
          +lid_m = Lw.Lower.lookup_name(Bm.Bump.dctx_labs(ctx), tag)
          +arm_out = FBump.darm_with_lid(lid_m, +lid =>
            +tk = FBump.total_k(bk, ht)
            +base = next_reg
            +unit_r = Nat.add(base, tk)
            +rr = {1n+unit_r : Nat}
            +hdr_r = {2n+unit_r : Nat}
            +tmp_r = {3n+unit_r : Nat}
            +nr1 = {4n+unit_r : Nat}
            +drop_s = Fl.Flat.drop_arm_diff.go(Bm.Bump.dctx_env(ctx), 0n, bk, body, full_mat, tmp_r)
            +unpack_s = FBump.emit_arm_unpack(tk, bk, lid, sr, base, rr, hdr_r, tmp_r, body)
            +unit_s = FBump.darm_unit_stmt(ht, unit_r)
            +ctx_arm = FBump.dctx_push_regs(bk, base, FBump.dctx_reuse_k(tk, rr, ctx))
            +next_args = FBump.darm_tail_args(ht, Nat.add(base, bk), unit_r, rest_args)
            Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, Ir.Bir.do([drop_s, unpack_s, unit_s]), base, nr1, False{}, False{}}, _ =>
              FBump.dprj_wrap_k(tk, rr, tmp_r,
                FBump.dgo(f1, FBump.DMode.apply{next_args, body, tail_pos}, trma_on, inls, ctx_arm, nr1))),
            next_reg)
          +else_out = FBump.dgo(f1, FBump.DMode.arms{rest_arms, def_arm, sr, tag_r, rest_args, tail_pos, full_mat}, trma_on, inls, ctx, next_reg)
          FBump.darm_branch(lid_m, tag_r, arm_out, else_out, next_reg)
    case 1n+f FBump.DMode.apply{Nil{}, t, +tail_pos}:
      match t:
        case Bk.Term.Var{i}:
          Bm.Bump.from_lower(Lw.Lower.bind_var(Lw.Lower.env_get(Bm.Bump.dctx_env(ctx), i), next_reg))
        case Bk.Term.Ref{+k}:
          FBump.emit_ref_call.sig(Lw.Lower.lookup_sig(Bm.Bump.dctx_sigs(ctx), k), tail_pos, k, [], ctx, next_reg)
        case Bk.Term.Lab{k}:
          Bm.Bump.from_lower(Lw.Lower.bind_lab(Lw.Lower.lookup_name(Bm.Bump.dctx_labs(ctx), k), next_reg))
        case Bk.Term.Rfl{}:
          Bm.Bump.DirectOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_rfl()}, next_reg, 1n+next_reg, False{}, False{}}
        case Bk.Term.Ann{x, _}:
          FBump.dgo(f, FBump.DMode.apply{[], x, tail_pos}, trma_on, inls, ctx, next_reg)
        case Bk.Term.Min{a, b}:
          +f1 = f
          +ctx_nr = Bm.Bump.dctx_reuse(ctx, None{})
          Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], a, False{}}, trma_on, inls, ctx_nr, next_reg), +oa =>
            Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], b, False{}}, trma_on, inls, ctx_nr, Bm.Bump.dout_next(oa)), +ob =>
              Bm.Bump.from_lower(Lw.Lower.emit_min(Bm.Bump.dout_reg(oa), Bm.Bump.dout_reg(ob), Bm.Bump.dout_next(ob)))))
        case Bk.Term.Rwt{e, _, f_body}:
          +f1 = f
          +ctx_nr = Bm.Bump.dctx_reuse(ctx, None{})
          Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], e, False{}}, trma_on, inls, ctx_nr, next_reg), +oe =>
            Bm.Bump.drwt_wrap(Bm.Bump.dout_reg(oe), FBump.dgo(f1, FBump.DMode.apply{[], f_body, tail_pos}, trma_on, inls, ctx, Bm.Bump.dout_next(oe))))
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Bm.Bump.dseq(
            Bm.Bump.DirectOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}, False{}},
            _ => FBump.dgo(f, FBump.DMode.apply{[], f_body, tail_pos}, trma_on, inls, Bm.Bump.dctx_push(ctx, next_reg), 1n+next_reg))
        case Bk.Term.Let{_, v, +f_body}:
          +f1 = f
          +ctx_nr = Bm.Bump.dctx_reuse(ctx, None{})
          Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], v, False{}}, trma_on, inls, ctx_nr, next_reg), +ov =>
            +rv = Bm.Bump.dout_reg(ov)
            +tmp = Bm.Bump.dout_next(ov)
            +adj = Rc.Rc.adjust_ref(An.Analysis.uses(f_body, 0n), rv, tmp)
            Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, adj, rv, 1n+tmp, False{}, False{}}, _ =>
              FBump.dgo(f1, FBump.DMode.apply{[], f_body, tail_pos}, trma_on, inls, Bm.Bump.dctx_push(ctx, rv), 1n+tmp)))
        case Bk.Term.Tup{+q, +a, +b}:
          +f1 = f
          +tup = {Bk.Term.Tup{q, a, b} : Bk.Term}
          +do_trma = tail_pos && trma_on && FBump.is_trma_expr(Bm.Bump.dctx_self_k(ctx), Bm.Bump.dctx_self_ar(ctx), tup)
          +do_trmc = tail_pos && Bm.Bump.dctx_trmc(ctx) && FBump.is_trmc_expr(Bm.Bump.dctx_self_k(ctx), Bm.Bump.dctx_self_ar(ctx), tup)
          +ctx_nr = Bm.Bump.dctx_reuse(ctx, None{})
          FBump.ddispatch_const(FBump.const_imm_opt(tup), next_reg, _ =>
            FBump.dgo_trma_step(do_trma, tup, ctx, next_reg,
              sargs => FBump.dgo(f1, FBump.DMode.trmc_args{sargs, []}, trma_on, inls, ctx, next_reg),
              _ => FBump.ddispatch_ctor(
                Fl.Flat.match_ctor_term(tup),
                ct => FBump.dgo(f1, FBump.dgo_ctor_mode(do_trmc, ct), trma_on, inls, ctx, next_reg),
                _ => Bm.Bump.dby_live(Lw.Lower.is_live(q),
                  _ => Bm.Bump.dseq(
                    Bm.Bump.DirectOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}, False{}},
                    +oa => Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], b, False{}}, trma_on, inls, ctx_nr, Bm.Bump.dout_next(oa)), +ob =>
                      Bm.Bump.from_lower(FBump.emit_tup(Bm.Bump.dctx_get_reuse(ctx), Bk.Quan.Q0{}, Bm.Bump.dout_reg(oa), Bm.Bump.dout_reg(ob), Bm.Bump.dout_next(ob))))),
                  _ => Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], a, False{}}, trma_on, inls, ctx_nr, next_reg), +oa =>
                    Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], b, False{}}, trma_on, inls, ctx_nr, Bm.Bump.dout_next(oa)), +ob =>
                      Bm.Bump.from_lower(FBump.emit_tup(Bm.Bump.dctx_get_reuse(ctx), q, Bm.Bump.dout_reg(oa), Bm.Bump.dout_reg(ob), Bm.Bump.dout_next(ob)))))))))
        case Bk.Term.App{q, fn_t, x}:
          +f1 = f
          Bm.Bump.dgo_app_dispatch(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), [], tail_pos,
            hd => args => oa => tp => FBump.dgo(f1, FBump.DMode.spine{hd, args, [], tp, oa}, trma_on, inls, ctx, next_reg))
        case _:
          Bm.Bump.dfail(next_reg)
    case 1n+f FBump.DMode.apply{Con{+arg_r, +rest_args}, t, +tail_pos}:
      match t:
        case Bk.Term.Lam{Bk.Quan.Q0{}, body}:
          FBump.dgo(f, FBump.DMode.apply{rest_args, body, tail_pos}, trma_on, inls, Bm.Bump.dctx_push(ctx, arg_r), next_reg)
        case Bk.Term.Lam{_, +body}:
          +f1 = f
          +tmp = next_reg
          +adj = Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), arg_r, tmp)
          Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, adj, arg_r, 1n+tmp, False{}, False{}}, _ =>
            FBump.dgo(f1, FBump.DMode.apply{rest_args, body, tail_pos}, trma_on, inls, Bm.Bump.dctx_push(ctx, arg_r), 1n+tmp))
        case Bk.Term.Prj{+h}:
          +f1 = f
          FBump.ddispatch_arms(
            FBump.peel_arms(h),
            arms => def_arm =>
              +tag_r = next_reg
              +ext_s = FBump.emit_extract_tag(arg_r, tag_r)
              Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, ext_s, tag_r, 1n+next_reg, False{}, False{}}, _ =>
                FBump.dgo(f1, FBump.DMode.arms{arms, def_arm, arg_r, tag_r, rest_args, tail_pos, h}, trma_on, inls, ctx, 1n+next_reg)),
            _ =>
              +ra = next_reg
              +rb = {1n+next_reg : Nat}
              +rr = {2n+next_reg : Nat}
              +hdr_r = {3n+next_reg : Nat}
              +tmp_r = {4n+next_reg : Nat}
              +aux1_r = {5n+next_reg : Nat}
              +aux2_r = {6n+next_reg : Nat}
              +setup = FBump.emit_prj_setup(arg_r, ra, rb, rr, hdr_r, tmp_r, aux1_r, aux2_r)
              +ctx_r = Bm.Bump.dctx_reuse(ctx, Some{rr})
              Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, setup, ra, 7n+next_reg, False{}, False{}}, _ =>
                FBump.dprj_wrap(rr, tmp_r,
                  FBump.dgo(f1, FBump.DMode.apply{Con{ra, Con{rb, rest_args}}, h, tail_pos}, trma_on, inls, ctx_r, 7n+next_reg))))
        case Bk.Term.Mat{k, +h, +rest_m}:
          +f1 = f
          +tmp_r = next_reg
          +nr1 = {1n+next_reg : Nat}
          +drop_h = Rc.Rc.drop_branch_diff.go(Bm.Bump.dctx_env(ctx), 0n, h, rest_m, tmp_r)
          +drop_m = Rc.Rc.drop_branch_diff.go(Bm.Bump.dctx_env(ctx), 0n, rest_m, h, tmp_r)
          Bm.Bump.dmat_if(
            Lw.Lower.lookup_name(Bm.Bump.dctx_labs(ctx), k),
            arg_r,
            drop_h,
            FBump.dgo(f1, FBump.DMode.apply{rest_args, h, tail_pos}, trma_on, inls, ctx, nr1),
            drop_m,
            FBump.dgo(f1, FBump.DMode.apply{Con{arg_r, rest_args}, rest_m, tail_pos}, trma_on, inls, ctx, nr1),
            next_reg)
        case Bk.Term.Efq{}:
          Bm.Bump.DirectOut{True{}, Ir.Bir.Stmt.halt{2}, next_reg, 1n+next_reg, False{}, False{}}
        case Bk.Term.Ann{x, _}:
          FBump.dgo(f, FBump.DMode.apply{Con{arg_r, rest_args}, x, tail_pos}, trma_on, inls, ctx, next_reg)
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Bm.Bump.dseq(
            Bm.Bump.DirectOut{True{}, Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()}, next_reg, 1n+next_reg, False{}, False{}},
            _ => FBump.dgo(f, FBump.DMode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, trma_on, inls, Bm.Bump.dctx_push(ctx, next_reg), 1n+next_reg))
        case Bk.Term.Let{_, v, +f_body}:
          +f1 = f
          +ctx_nr = Bm.Bump.dctx_reuse(ctx, None{})
          Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], v, False{}}, trma_on, inls, ctx_nr, next_reg), +ov =>
            +rv = Bm.Bump.dout_reg(ov)
            +tmp = Bm.Bump.dout_next(ov)
            +adj = Rc.Rc.adjust_ref(An.Analysis.uses(f_body, 0n), rv, tmp)
            Bm.Bump.dseq(Bm.Bump.DirectOut{True{}, adj, rv, 1n+tmp, False{}, False{}}, _ =>
              FBump.dgo(f1, FBump.DMode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, trma_on, inls, Bm.Bump.dctx_push(ctx, rv), 1n+tmp)))
        case Bk.Term.Rwt{e, _, f_body}:
          +f1 = f
          +ctx_nr = Bm.Bump.dctx_reuse(ctx, None{})
          Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], e, False{}}, trma_on, inls, ctx_nr, next_reg), +oe =>
            Bm.Bump.drwt_wrap(Bm.Bump.dout_reg(oe), FBump.dgo(f1, FBump.DMode.apply{Con{arg_r, rest_args}, f_body, tail_pos}, trma_on, inls, ctx, Bm.Bump.dout_next(oe))))
        case Bk.Term.App{q, fn_t, x}:
          +f1 = f
          Bm.Bump.dgo_app_dispatch(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), Con{arg_r, rest_args}, tail_pos,
            hd => args => oa => tp => FBump.dgo(f1, FBump.DMode.spine{hd, args, [], tp, oa}, trma_on, inls, ctx, next_reg))
        case other:
          +f1 = f
          Bm.Bump.dseq(FBump.dgo(f1, FBump.DMode.apply{[], other, False{}}, trma_on, inls, Bm.Bump.dctx_reuse(ctx, None{}), next_reg), +of =>
            Bm.Bump.apply_open_regs(Con{arg_r, rest_args}, Bm.Bump.dout_reg(of), Bm.Bump.dout_next(of)))

def FBump.compile_trma_unit.fin(
  +ar: Nat, cont_r: Nat, res_r: Nat, acc_r: Nat, tmp_r: Nat,
  +id: U32, out: Bm.Bump.DirectOut
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match out:
    case Bm.Bump.DirectOut{False{}, _, _, _, _, _}:
      None{}
    case Bm.Bump.DirectOut{True{}, s, out_r, nr, _, _}:
      +full = FBump.wrap_trma_body(cont_r, res_r, acc_r, tmp_r, s, out_r)
      Some{Em.Emit.unit(id, Word.zero(64n), [], Ir.Bir.Func{ar, Nat.sub(nr, ar), full, id})}

def FBump.compile_direct_unit(
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  inls: List<&2, FBump.InlineDef>,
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
      +ctx = {Bm.Bump.DirectCtx{k, ar, cont_r, res_r, root_r, hole_r, trmc_on, sigs, labs, closures, [], None{}} : Bm.Bump.DirectCtx}
      +fuel = Nat.add(64n, Nat.mul(16n, Pg.Term.size(v)))
      Bm.Bump.compile_direct_unit.fin(ar, cont_r, res_r, root_r, hole_r, id, id,
        FBump.dgo(fuel, FBump.DMode.apply{Rc.Rc.param_regs.go(ar, 0n), v, True{}}, False{}, inls, ctx, 4n+ar))

def FBump.compile_trma_unit(
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  inls: List<&2, FBump.InlineDef>,
  d: Bk.Def,
  +id: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match d:
    case Bk.Def{k, _, +v, _}:
      +ar = Rc.Rc.sig_arity(Lf.Lift.peel_sig(v))
      +cont_r = ar
      +res_r = {1n+ar : Nat}
      +tmp_r = {2n+ar : Nat}
      +acc_r = {3n+ar : Nat}
      +ctx = {Bm.Bump.DirectCtx{k, ar, cont_r, res_r, tmp_r, acc_r, False{}, sigs, labs, closures, [], None{}} : Bm.Bump.DirectCtx}
      +fuel = Nat.add(64n, Nat.mul(16n, Pg.Term.size(v)))
      FBump.compile_trma_unit.fin(ar, cont_r, res_r, acc_r, tmp_r, id,
        FBump.dgo(fuel, FBump.DMode.apply{Rc.Rc.param_regs.go(ar, 0n), v, True{}}, True{}, inls, ctx, 4n+ar))

def FBump.compile_closure_unit(
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  inls: List<&2, FBump.InlineDef>,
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
      +ctx = {Bm.Bump.DirectCtx{[], 0n, cont_r, res_r, root_r, hole_r, False{}, sigs, labs, closures, env, None{}} : Bm.Bump.DirectCtx}
      +fuel = Nat.add(64n, Nat.mul(16n, Pg.Term.size(body)))
      Bm.Bump.compile_closure_unit.fin(Ir.Bir.Stmt.seq{unpack_s, rc_s}, id,
        FBump.dgo(fuel, FBump.DMode.apply{[], body, False{}}, False{}, inls, ctx, 8n+env_len))

# 5. Flat Option D `br_table_bump_stack` CPS Lowerer (`FBump.cps_go`)
# -------------------------------------------------------------------

type FBump.ContFrame is Data:
  FBump.ContFrame.let_body{args: List<&2, Nat>, body: Bk.Term, env: List<&2, Nat>}
  FBump.ContFrame.tup_fst{q: Bk.Quan, b: Bk.Term, env: List<&2, Nat>}
  FBump.ContFrame.tup_snd{q: Bk.Quan, ra: Nat}
  FBump.ContFrame.ctor{tag: List<&2, Word(8n)>, done_rev: List<&2, Nat>, rest: List<&2, Bk.Term>, env: List<&2, Nat>}
  FBump.ContFrame.rwt_body{args: List<&2, Nat>, body: Bk.Term, env: List<&2, Nat>}
  FBump.ContFrame.min_a{b: Bk.Term, env: List<&2, Nat>}
  FBump.ContFrame.min_b{ra: Nat}
  FBump.ContFrame.args{kind: Bm.Bump.CallKind, done_rev: List<&2, Nat>, rest: List<&2, Lw.SpineArg>, outer: List<&2, Nat>, env: List<&2, Nat>}
  FBump.ContFrame.open_fn{args: List<&2, Lw.SpineArg>, outer: List<&2, Nat>, env: List<&2, Nat>}

def FBump.add_env_if_terms(rest: List<&2, Bk.Term>, env: List<&2, Nat>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match rest:
    case Nil{}:
      acc
    case Con{_, _}:
      Bm.Bump.add_regs(env, acc)

def FBump.cont_live_regs(c: FBump.ContFrame, acc: List<&2, Nat>) -> List<&2, Nat>:
  match c:
    case FBump.ContFrame.let_body{args, _, env}:
      Bm.Bump.add_regs(args, Bm.Bump.add_regs(env, acc))
    case FBump.ContFrame.tup_fst{_, _, env}:
      Bm.Bump.add_regs(env, acc)
    case FBump.ContFrame.tup_snd{_, ra}:
      Lf.Lift.insert_nat(ra, acc)
    case FBump.ContFrame.ctor{_, done_rev, rest, env}:
      Bm.Bump.add_regs(done_rev, FBump.add_env_if_terms(rest, env, acc))
    case FBump.ContFrame.rwt_body{args, _, env}:
      Bm.Bump.add_regs(args, Bm.Bump.add_regs(env, acc))
    case FBump.ContFrame.min_a{_, env}:
      Bm.Bump.add_regs(env, acc)
    case FBump.ContFrame.min_b{ra}:
      Lf.Lift.insert_nat(ra, acc)
    case FBump.ContFrame.args{kind, done_rev, rest, outer, env}:
      Bm.Bump.kind_live_regs(kind,
        Bm.Bump.add_regs(done_rev,
          Bm.Bump.add_regs(outer,
            Bm.Bump.add_env_if_nonempty(rest, env, acc))))
    case FBump.ContFrame.open_fn{args, outer, env}:
      Bm.Bump.add_regs(outer, Bm.Bump.add_env_if_nonempty(args, env, acc))

def FBump.conts_live_regs(ks: List<&2, FBump.ContFrame>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match ks:
    case Nil{}:
      acc
    case Con{c, rest}:
      FBump.conts_live_regs(rest, FBump.cont_live_regs(c, acc))

def FBump.remap_cont(c: FBump.ContFrame, +live: List<&2, Nat>, +base: Nat) -> FBump.ContFrame:
  match c:
    case FBump.ContFrame.let_body{args, bd, env}:
      FBump.ContFrame.let_body{Bm.Bump.remap_regs(args, live, base), bd, Bm.Bump.remap_regs(env, live, base)}
    case FBump.ContFrame.tup_fst{q, b, env}:
      FBump.ContFrame.tup_fst{q, b, Bm.Bump.remap_regs(env, live, base)}
    case FBump.ContFrame.tup_snd{q, ra}:
      FBump.ContFrame.tup_snd{q, Bm.Bump.remap_reg(ra, live, base)}
    case FBump.ContFrame.ctor{tag, done_rev, rest, env}:
      FBump.ContFrame.ctor{tag, Bm.Bump.remap_regs(done_rev, live, base), rest, Bm.Bump.remap_regs(env, live, base)}
    case FBump.ContFrame.rwt_body{args, bd, env}:
      FBump.ContFrame.rwt_body{Bm.Bump.remap_regs(args, live, base), bd, Bm.Bump.remap_regs(env, live, base)}
    case FBump.ContFrame.min_a{b, env}:
      FBump.ContFrame.min_a{b, Bm.Bump.remap_regs(env, live, base)}
    case FBump.ContFrame.min_b{ra}:
      FBump.ContFrame.min_b{Bm.Bump.remap_reg(ra, live, base)}
    case FBump.ContFrame.args{kind, done_rev, rest, outer, env}:
      FBump.ContFrame.args{
        Bm.Bump.remap_kind(kind, live, base),
        Bm.Bump.remap_regs(done_rev, live, base),
        rest,
        Bm.Bump.remap_regs(outer, live, base),
        Bm.Bump.remap_regs(env, live, base)
      }
    case FBump.ContFrame.open_fn{args, outer, env}:
      FBump.ContFrame.open_fn{args, Bm.Bump.remap_regs(outer, live, base), Bm.Bump.remap_regs(env, live, base)}

def FBump.remap_conts(ks: List<&2, FBump.ContFrame>, +live: List<&2, Nat>, +base: Nat) -> List<&2, FBump.ContFrame>:
  match ks:
    case Nil{}:
      []
    case Con{c, rest}:
      Con{FBump.remap_cont(c, live, base), FBump.remap_conts(rest, live, base)}

def FBump.cctx_push_regs(n: Nat, +reg: Nat, ctx: Bm.Bump.CpsCtx) -> Bm.Bump.CpsCtx:
  match n:
    case 0n:
      ctx
    case 1n+m:
      FBump.cctx_push_regs(m, 1n+reg, Bm.Bump.cctx_push_env(ctx, reg))

def FBump.cctx_reuse_k(tk: Nat, rr: Nat, ctx: Bm.Bump.CpsCtx) -> Bm.Bump.CpsCtx:
  match tk:
    case 0n: ctx
    case 1n+_: Bm.Bump.cctx_push_reuse(ctx, rr)

def FBump.cfinish_ctor.succ(
  is_succ: Bool, lid: U32, r0: Nat, reuse: Maybe<&2, Nat>, next_reg: Nat
) -> Lw.LowerOut:
  match is_succ:
    case True{}:
      FBump.emit_succ(reuse, r0, next_reg)
    case False{}:
      FBump.emit_flat_alloc(reuse, lid, [r0], next_reg)

def FBump.cfinish_ctor.wcon(
  is_wcon: Bool, lid: U32, r0: Nat, r1: Nat, reuse: Maybe<&2, Nat>, next_reg: Nat
) -> Lw.LowerOut:
  match is_wcon:
    case True{}:
      FBump.emit_wcon(reuse, r0, r1, next_reg)
    case False{}:
      FBump.emit_flat_alloc(reuse, lid, [r0, r1], next_reg)

def FBump.cfinish_ctor(
  lid_m: Maybe<&2, U32>,
  +field_regs: List<&2, Nat>,
  reuse: Maybe<&2, Nat>,
  +next_reg: Nat
) -> Lw.LowerOut:
  match lid_m:
    case None{}:
      Lw.Lower.fail(next_reg)
    case Some{+lid}:
      match field_regs:
        case Nil{}:
          Lw.LowerOut{True{}, Ir.Bir.Stmt.set{next_reg, Fl.Flat.imm_nullary(lid)}, next_reg, 1n+next_reg, False{}}
        case Con{r0, Nil{}}:
          FBump.cfinish_ctor.succ(U32.is_eq(lid, FBump.lab.succ()), lid, r0, reuse, next_reg)
        case Con{r0, Con{r1, Nil{}}}:
          FBump.cfinish_ctor.wcon(U32.is_eq(lid, Lw.Lower.lab.wcon()), lid, r0, r1, reuse, next_reg)
        case other:
          FBump.emit_flat_alloc(reuse, lid, other, next_reg)

def FBump.cdispatch_ctor(
  mc: Maybe<&2, Fl.Flat.CtorTerm>,
  on_ctor: List<&2, Word(8n)> -> List<&2, Bk.Term> -> Bm.Bump.CpsOut,
  on_raw: Unit -> Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match mc:
    case Some{Fl.Flat.CtorTerm{tag, fs}}:
      on_ctor(tag, fs)
    case None{}:
      on_raw(Unit{})

def FBump.cdispatch_arms(
  ma: Maybe<&2, FBump.ArmsPat>,
  on_arms: List<&2, FBump.ArmPat> -> Maybe<&2, FBump.DefaultArm> -> Bm.Bump.CpsOut,
  on_raw: Unit -> Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match ma:
    case Some{FBump.ArmsPat{arms, def_arm}}:
      on_arms(arms, def_arm)
    case None{}:
      on_raw(Unit{})

def FBump.cdispatch_const(
  mc: Maybe<&2, Word(64n)>,
  +next_reg: Nat,
  st: Bm.Bump.CpsSt,
  on_const: Nat -> Nat -> Bm.Bump.CpsSt -> Bm.Bump.CpsOut,
  on_other: Unit -> Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match mc:
    case Some{w}:
      Bm.Bump.cprepend(Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.const64{w}},
        on_const(next_reg, 1n+next_reg, Bm.Bump.st_bump_reg(st, 1n+next_reg)))
    case None{}:
      on_other(Unit{})

def FBump.carm_branch.join2(
  cond: Ir.Bir.Expr,
  sh: Ir.Bir.Stmt,
  om: Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match om:
    case Bm.Bump.CpsOut{sm, st2}:
      Bm.Bump.CpsOut{Ir.Bir.Stmt.if{cond, sh, sm}, st2}

def FBump.carm_branch.join(
  cond: Ir.Bir.Expr,
  oh: Bm.Bump.CpsOut,
  run_m: Bm.Bump.CpsSt -> Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match oh:
    case Bm.Bump.CpsOut{sh, st1}:
      FBump.carm_branch.join2(cond, sh, run_m(st1))

def FBump.carm_branch(
  lid_m: Maybe<&2, U32>,
  tag_r: Nat,
  st: Bm.Bump.CpsSt,
  run_h: U32 -> Bm.Bump.CpsSt -> Bm.Bump.CpsOut,
  run_m: Bm.Bump.CpsSt -> Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match lid_m:
    case None{}:
      Bm.Bump.cps_fail(st)
    case Some{+lid}:
      +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tag_r}, Lw.Lower.imm_lab(lid)} : Ir.Bir.Expr}
      FBump.carm_branch.join(cond, run_h(lid, st), run_m)

def FBump.emit_scc_call.cont(
  +cont_id: U32,
  +live: List<&2, Nat>,
  target_state: U32,
  +arg_regs: List<&2, Nat>,
  +ctx: Bm.Bump.CpsCtx,
  +next_reg: Nat,
  st_after_cont: Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match st_after_cont:
    case Bm.Bump.CpsOut{cont_body, st2}:
      +m = Bm.Bump.cctx_mach(ctx)
      +wb = Bm.Bump.m_work(m)
      +k_live = List.length(&2, Nat, live)
      +val_r = Nat.add(wb, k_live)
      +full_cont = Ir.Bir.do([
        Bm.Bump.emit_pop_regs(k_live, wb, Bm.Bump.m_sp(m)),
        Ir.Bir.Stmt.set{val_r, Ir.Bir.Expr.get{Bm.Bump.m_ret(m)}},
        cont_body
      ])
      +st3 = Bm.Bump.st_add_arm(cont_id, full_cont, Bm.Bump.st_bump_reg(st2, Nat.add(next_reg, List.length(&2, Nat, arg_regs))))
      +jump_s = Ir.Bir.do([
        FBump.emit_free_reuse_list(Bm.Bump.cctx_reuse(ctx), Bm.Bump.m_tmp(m)),
        Bm.Bump.emit_push_frame(cont_id, live, m),
        Bm.Bump.emit_tail_jump(target_state, arg_regs, m, next_reg)
      ])
      Bm.Bump.CpsOut{jump_s, st3}

def FBump.emit_scc_call.alloc(
  target_state: U32,
  +arg_regs: List<&2, Nat>,
  +ks: List<&2, FBump.ContFrame>,
  +ctx: Bm.Bump.CpsCtx,
  +next_reg: Nat,
  st: Bm.Bump.CpsSt,
  compile_cont: List<&2, FBump.ContFrame> -> Nat -> Nat -> Bm.Bump.CpsSt -> Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match st:
    case Bm.Bump.CpsSt{+cid, mr, arms, ok}:
      +live = FBump.conts_live_regs(ks, [])
      +m = Bm.Bump.cctx_mach(ctx)
      +wb = Bm.Bump.m_work(m)
      +k_live = List.length(&2, Nat, live)
      +val_r = Nat.add(wb, k_live)
      +ks_r = FBump.remap_conts(ks, live, wb)
      +st1 = {Bm.Bump.CpsSt{U32.add(cid, 1), Nat.max(mr, 1n+val_r), arms, ok} : Bm.Bump.CpsSt}
      FBump.emit_scc_call.cont(cid, live, target_state, arg_regs, ctx, next_reg,
        compile_cont(ks_r, val_r, 1n+val_r, st1))

def FBump.emit_scc_call(
  target_state: U32,
  +arg_regs: List<&2, Nat>,
  ks: List<&2, FBump.ContFrame>,
  +ctx: Bm.Bump.CpsCtx,
  +next_reg: Nat,
  st: Bm.Bump.CpsSt,
  compile_cont: List<&2, FBump.ContFrame> -> Nat -> Nat -> Bm.Bump.CpsSt -> Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match ks:
    case Nil{}:
      +m = Bm.Bump.cctx_mach(ctx)
      +s = Ir.Bir.do([
        FBump.emit_free_reuse_list(Bm.Bump.cctx_reuse(ctx), Bm.Bump.m_tmp(m)),
        Bm.Bump.emit_tail_jump(target_state, arg_regs, m, next_reg)
      ])
      Bm.Bump.CpsOut{s, Bm.Bump.st_bump_reg(st, Nat.add(next_reg, List.length(&2, Nat, arg_regs)))}
    case Con{k0, krest}:
      FBump.emit_scc_call.alloc(target_state, arg_regs, Con{k0, krest}, ctx, next_reg, st, compile_cont)

def FBump.cps_over_ks(extra: List<&2, Nat>, ks: List<&2, FBump.ContFrame>) -> List<&2, FBump.ContFrame>:
  match extra:
    case Nil{}:
      ks
    case Con{e0, erest}:
      Con{FBump.ContFrame.open_fn{[], Con{e0, erest}, []}, ks}

def FBump.cps_call_done.scc(
  ge: Bool,
  target_state: U32,
  +ar: Nat,
  +all_regs: List<&2, Nat>,
  ks: List<&2, FBump.ContFrame>,
  +ctx: Bm.Bump.CpsCtx,
  next_reg: Nat,
  st: Bm.Bump.CpsSt,
  compile_cont: List<&2, FBump.ContFrame> -> Nat -> Nat -> Bm.Bump.CpsSt -> Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match ge:
    case False{}:
      Bm.Bump.cps_fail(st)
    case True{}:
      +first = List.take(&2, Nat, all_regs, ar)
      +extra = List.drop(&2, Nat, all_regs, ar)
      FBump.emit_scc_call(target_state, first, FBump.cps_over_ks(extra, ks), ctx, next_reg, st, compile_cont)

def FBump.cps_call_done(
  kind: Bm.Bump.CallKind,
  +all_regs: List<&2, Nat>,
  ks: List<&2, FBump.ContFrame>,
  +ctx: Bm.Bump.CpsCtx,
  +next_reg: Nat,
  st: Bm.Bump.CpsSt,
  resume_fn: Nat -> Nat -> Bm.Bump.CpsSt -> Bm.Bump.CpsOut,
  case_fn: Bk.Term -> List<&2, Nat> -> List<&2, Nat> -> Bm.Bump.CpsSt -> Bm.Bump.CpsOut,
  compile_cont: List<&2, FBump.ContFrame> -> Nat -> Nat -> Bm.Bump.CpsSt -> Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match kind:
    case Bm.Bump.CallKind.scc{ts, +ar}:
      FBump.cps_call_done.scc(Nat.is_le(ar, List.length(&2, Nat, all_regs)), ts, ar, all_regs, ks, ctx, next_reg, st, compile_cont)
    case Bm.Bump.CallKind.direct{fi, +ar}:
      Bm.Bump.cps_call_done.direct(Nat.is_le(ar, List.length(&2, Nat, all_regs)), fi, ar, all_regs, ctx, next_reg, st, resume_fn)
    case Bm.Bump.CallKind.clos{tidx, +el}:
      +m = Bm.Bump.cctx_mach(ctx)
      +captured = List.take(&2, Nat, all_regs, el)
      +extra = List.drop(&2, Nat, all_regs, el)
      Bm.Bump.cwith_lower(Lf.Lift.emit_closure_alloc(tidx, captured, next_reg), st,
        cr => nr1 => st1 => Bm.Bump.cwith_lower(Bm.Bump.emit_ext_open_regs(extra, cr, nr1, m), st1, resume_fn))
    case Bm.Bump.CallKind.case_hd{hd, henv}:
      case_fn(hd, all_regs, henv, st)
    case Bm.Bump.CallKind.open_hd{fn_r}:
      Bm.Bump.cwith_lower(Bm.Bump.emit_ext_open_regs(all_regs, fn_r, next_reg, Bm.Bump.cctx_mach(ctx)), st, resume_fn)

type FBump.CMode is Data:
  FBump.CMode.eval{args: List<&2, Nat>, t: Bk.Term, ks: List<&2, FBump.ContFrame>}
  FBump.CMode.resume{val_r: Nat, ks: List<&2, FBump.ContFrame>}
  FBump.CMode.args{kind: Bm.Bump.CallKind, done_rev: List<&2, Nat>, rest: List<&2, Lw.SpineArg>, outer: List<&2, Nat>, ks: List<&2, FBump.ContFrame>}
  FBump.CMode.ctor{tag: List<&2, Word(8n)>, done_rev: List<&2, Nat>, rest: List<&2, Bk.Term>, ks: List<&2, FBump.ContFrame>}
  FBump.CMode.arms{arms: List<&2, FBump.ArmPat>, def_arm: Maybe<&2, FBump.DefaultArm>, sr: Nat, tag_r: Nat, rest_args: List<&2, Nat>, ks: List<&2, FBump.ContFrame>, full_mat: Bk.Term}

def FBump.cps_app_dispatch.inl_if(
  ok: Bool, bd: Bk.Term, fallback: Maybe<&2, Bm.Bump.CallKind>
) -> Maybe<&2, Bm.Bump.CallKind>:
  match ok:
    case True{}: Some{Bm.Bump.CallKind.case_hd{bd, []}}
    case False{}: fallback

def FBump.cps_app_dispatch.inline(
  mi: Maybe<&2, FBump.InlineDef>,
  +n_args: Nat,
  fallback: Maybe<&2, Bm.Bump.CallKind>
) -> Maybe<&2, Bm.Bump.CallKind>:
  match mi:
    case Some{FBump.InlineDef{_, ar, bd}}:
      FBump.cps_app_dispatch.inl_if(Nat.is_eq(ar, n_args), bd, fallback)
    case None{}:
      fallback

def FBump.cps_app_dispatch(
  sp: Lw.Spine,
  +outer: List<&2, Nat>,
  inls: List<&2, FBump.InlineDef>,
  +ctx: Bm.Bump.CpsCtx,
  st: Bm.Bump.CpsSt,
  on_kind: Bm.Bump.CallKind -> List<&2, Lw.SpineArg> -> List<&2, Nat> -> Bm.Bump.CpsOut,
  on_open: Bk.Term -> List<&2, Lw.SpineArg> -> List<&2, Nat> -> Bm.Bump.CpsOut
) -> Bm.Bump.CpsOut:
  match sp:
    case Lw.Spine{Bk.Term.Ref{+k}, +args}:
      +n_all = Nat.add(List.length(&2, Lw.SpineArg, args), List.length(&2, Nat, outer))
      +mk = FBump.cps_app_dispatch.inline(FBump.lookup_inline(inls, k), n_all, Bm.Bump.cps_ref_kind(ctx, k))
      Bm.Bump.cps_with_kind(mk, st, kd => on_kind(kd, args, outer))
    case Lw.Spine{+hd, args}:
      Bm.Bump.cps_app_other(Lf.Lift.is_case_head(hd), hd, args, outer,
        h => ag => oa => on_kind(Bm.Bump.CallKind.case_hd{h, Bm.Bump.cctx_env(ctx)}, ag, oa),
        on_open)

def FBump.cps_go(
  fuel: Nat,
  mode: FBump.CMode,
  +inls: List<&2, FBump.InlineDef>,
  +ctx: Bm.Bump.CpsCtx,
  +next_reg: Nat,
  +st: Bm.Bump.CpsSt
) -> Bm.Bump.CpsOut:
  match fuel mode:
    case 0n _:
      Bm.Bump.cps_fail(st)
    case 1n+f FBump.CMode.resume{val_r, Nil{}}:
      +m = Bm.Bump.cctx_mach(ctx)
      +s = Ir.Bir.do([
        FBump.emit_free_reuse_list(Bm.Bump.cctx_reuse(ctx), Bm.Bump.m_tmp(m)),
        Bm.Bump.emit_pop_or_done(val_r, m)
      ])
      Bm.Bump.CpsOut{s, Bm.Bump.st_bump_reg(st, next_reg)}
    case 1n+f FBump.CMode.resume{+val_r, Con{frame, ks}}:
      match frame:
        case FBump.ContFrame.let_body{args, +body, env}:
          +adj = Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), val_r, next_reg)
          Bm.Bump.cprepend(adj,
            FBump.cps_go(f, FBump.CMode.eval{args, body, ks}, inls,
              Bm.Bump.cctx_with_env(ctx, Con{val_r, env}), 1n+next_reg, Bm.Bump.st_bump_reg(st, 1n+next_reg)))
        case FBump.ContFrame.tup_fst{q, b, env}:
          FBump.cps_go(f, FBump.CMode.eval{[], b, Con{FBump.ContFrame.tup_snd{q, val_r}, ks}}, inls,
            Bm.Bump.cctx_with_env(ctx, env), next_reg, st)
        case FBump.ContFrame.tup_snd{q, ra}:
          Bm.Bump.cwith_lower(FBump.emit_tup(Bm.Bump.cctx_top_reuse(ctx), q, ra, val_r, next_reg), st,
            tr => nr1 => st1 => FBump.cps_go(f, FBump.CMode.resume{tr, ks}, inls, ctx, nr1, st1))
        case FBump.ContFrame.ctor{tag, done_rev, rest, env}:
          FBump.cps_go(f, FBump.CMode.ctor{tag, Con{val_r, done_rev}, rest, ks}, inls,
            Bm.Bump.cctx_with_env(ctx, env), next_reg, st)
        case FBump.ContFrame.rwt_body{args, body, env}:
          Bm.Bump.cwith_rwt(val_r,
            FBump.cps_go(f, FBump.CMode.eval{args, body, ks}, inls, Bm.Bump.cctx_with_env(ctx, env), next_reg, st))
        case FBump.ContFrame.min_a{b, env}:
          FBump.cps_go(f, FBump.CMode.eval{[], b, Con{FBump.ContFrame.min_b{val_r}, ks}}, inls,
            Bm.Bump.cctx_with_env(ctx, env), next_reg, st)
        case FBump.ContFrame.min_b{ra}:
          Bm.Bump.cwith_lower(Lw.Lower.emit_min(ra, val_r, next_reg), st,
            mr => nr1 => st1 => FBump.cps_go(f, FBump.CMode.resume{mr, ks}, inls, ctx, nr1, st1))
        case FBump.ContFrame.args{kind, done_rev, rest, outer, env}:
          FBump.cps_go(f, FBump.CMode.args{kind, Con{val_r, done_rev}, rest, outer, ks}, inls,
            Bm.Bump.cctx_with_env(ctx, env), next_reg, st)
        case FBump.ContFrame.open_fn{args, outer, env}:
          FBump.cps_go(f, FBump.CMode.args{Bm.Bump.CallKind.open_hd{val_r}, [], args, outer, ks}, inls,
            Bm.Bump.cctx_with_env(ctx, env), next_reg, st)
    case 1n+f FBump.CMode.ctor{+tag, done_rev, Nil{}, +ks}:
      +f1 = f
      +field_regs = Lw.Lower.rev_regs.go(done_rev, [])
      Bm.Bump.cwith_lower(
        FBump.cfinish_ctor(Lw.Lower.lookup_name(Bm.Bump.cctx_labs(ctx), tag), field_regs, Bm.Bump.cctx_top_reuse(ctx), next_reg),
        st,
        cr => nr1 => st1 => FBump.cps_go(f1, FBump.CMode.resume{cr, ks}, inls, ctx, nr1, st1))
    case 1n+f FBump.CMode.ctor{tag, done_rev, Con{x, rest}, ks}:
      FBump.cps_go(f, FBump.CMode.eval{[], x, Con{FBump.ContFrame.ctor{tag, done_rev, rest, Bm.Bump.cctx_env(ctx)}, ks}}, inls,
        ctx, next_reg, st)
    case 1n+f FBump.CMode.args{kind, done_rev, Nil{}, outer, +ks}:
      +f1 = f
      +all_regs = List.append(&2, Nat, Lw.Lower.rev_regs.go(done_rev, []), outer)
      FBump.cps_call_done(kind, all_regs, ks, ctx, next_reg, st,
        vr => nr1 => st1 => FBump.cps_go(f1, FBump.CMode.resume{vr, ks}, inls, ctx, nr1, st1),
        hd => args => henv => st1 => FBump.cps_go(f1, FBump.CMode.eval{args, hd, ks}, inls, Bm.Bump.cctx_with_env(ctx, henv), next_reg, st1),
        ks_r => vr => nr1 => st1 => FBump.cps_go(f1, FBump.CMode.resume{vr, ks_r}, inls, Bm.Bump.cctx_clear_reuse(ctx), nr1, st1))
    case 1n+f FBump.CMode.args{kind, done_rev, Con{Lw.SpineArg{Bk.Quan.Q0{}, _}, rest}, outer, ks}:
      +s1 = {Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()} : Ir.Bir.Stmt}
      Bm.Bump.cprepend(s1,
        FBump.cps_go(f, FBump.CMode.args{kind, Con{next_reg, done_rev}, rest, outer, ks}, inls,
          ctx, 1n+next_reg, Bm.Bump.st_bump_reg(st, 1n+next_reg)))
    case 1n+f FBump.CMode.args{kind, done_rev, Con{Lw.SpineArg{_, x}, rest}, outer, ks}:
      FBump.cps_go(f, FBump.CMode.eval{[], x, Con{FBump.ContFrame.args{kind, done_rev, rest, outer, Bm.Bump.cctx_env(ctx)}, ks}}, inls,
        ctx, next_reg, st)
    case 1n+f FBump.CMode.arms{arms, +def_arm, +sr, +tag_r, +rest_args, +ks, +full_mat}:
      match arms:
        case Nil{}:
          match def_arm:
            case None{}:
              Bm.Bump.CpsOut{Ir.Bir.Stmt.halt{2}, st}
            case Some{FBump.DefaultArm{+def_body}}:
              +q0_r = next_reg
              +tmp_r = {1n+next_reg : Nat}
              +nr1 = {2n+next_reg : Nat}
              +drop_s = Fl.Flat.drop_arm_diff.go(Bm.Bump.cctx_env(ctx), 0n, 2n, def_body, full_mat, tmp_r)
              +pre = Ir.Bir.do([
                drop_s,
                Rc.Rc.emit_dec(sr, tmp_r),
                Ir.Bir.Stmt.set{q0_r, Lw.Lower.imm_q0()}
              ])
              +ctx_def = Bm.Bump.cctx_push_env(Bm.Bump.cctx_push_env(ctx, tag_r), q0_r)
              Bm.Bump.cprepend(pre,
                FBump.cps_go(f, FBump.CMode.eval{rest_args, def_body, ks}, inls, ctx_def, nr1, Bm.Bump.st_bump_reg(st, nr1)))
        case Con{FBump.ArmPat{+tag, +bk, +ht, +body}, rest_arms}:
          +f1 = f
          +ks1 = ks
          +lid_m = Lw.Lower.lookup_name(Bm.Bump.cctx_labs(ctx), tag)
          FBump.carm_branch(lid_m, tag_r, st,
            +lid => st1 =>
              +tk = FBump.total_k(bk, ht)
              +base = next_reg
              +unit_r = Nat.add(base, tk)
              +rr = {1n+unit_r : Nat}
              +hdr_r = {2n+unit_r : Nat}
              +tmp_r = {3n+unit_r : Nat}
              +nr1 = {4n+unit_r : Nat}
              +drop_s = Fl.Flat.drop_arm_diff.go(Bm.Bump.cctx_env(ctx), 0n, bk, body, full_mat, tmp_r)
              +unpack_s = FBump.emit_arm_unpack(tk, bk, lid, sr, base, rr, hdr_r, tmp_r, body)
              +unit_s = FBump.darm_unit_stmt(ht, unit_r)
              +ctx_arm = FBump.cctx_push_regs(bk, base, FBump.cctx_reuse_k(tk, rr, ctx))
              +next_args = FBump.darm_tail_args(ht, Nat.add(base, bk), unit_r, rest_args)
              Bm.Bump.cprepend(Ir.Bir.do([drop_s, unpack_s, unit_s]),
                FBump.cps_go(f1, FBump.CMode.eval{next_args, body, ks1}, inls, ctx_arm, nr1, Bm.Bump.st_bump_reg(st1, nr1))),
            st1 => FBump.cps_go(f1, FBump.CMode.arms{rest_arms, def_arm, sr, tag_r, rest_args, ks1, full_mat}, inls, ctx, next_reg, st1))
    case 1n+f FBump.CMode.eval{Nil{}, t, +ks}:
      match t:
        case Bk.Term.Var{i}:
          Bm.Bump.cwith_var(Lw.Lower.env_get(Bm.Bump.cctx_env(ctx), i), st,
            r => st1 => FBump.cps_go(f, FBump.CMode.resume{r, ks}, inls, ctx, next_reg, st1))
        case Bk.Term.Ref{k}:
          Bm.Bump.cps_with_kind(Bm.Bump.cps_ref_kind(ctx, k), st,
            kd => FBump.cps_go(f, FBump.CMode.args{kd, [], [], [], ks}, inls, ctx, next_reg, st))
        case Bk.Term.Lab{k}:
          Bm.Bump.cwith_lab(Lw.Lower.lookup_name(Bm.Bump.cctx_labs(ctx), k), next_reg, st,
            r => nr1 => st1 => FBump.cps_go(f, FBump.CMode.resume{r, ks}, inls, ctx, nr1, st1))
        case Bk.Term.Rfl{}:
          Bm.Bump.cprepend(Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_rfl()},
            FBump.cps_go(f, FBump.CMode.resume{next_reg, ks}, inls, ctx, 1n+next_reg, Bm.Bump.st_bump_reg(st, 1n+next_reg)))
        case Bk.Term.Ann{x, _}:
          FBump.cps_go(f, FBump.CMode.eval{[], x, ks}, inls, ctx, next_reg, st)
        case Bk.Term.Min{a, b}:
          FBump.cps_go(f, FBump.CMode.eval{[], a, Con{FBump.ContFrame.min_a{b, Bm.Bump.cctx_env(ctx)}, ks}}, inls,
            ctx, next_reg, st)
        case Bk.Term.Rwt{e, _, f_body}:
          FBump.cps_go(f, FBump.CMode.eval{[], e, Con{FBump.ContFrame.rwt_body{[], f_body, Bm.Bump.cctx_env(ctx)}, ks}}, inls,
            ctx, next_reg, st)
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Bm.Bump.cprepend(Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()},
            FBump.cps_go(f, FBump.CMode.eval{[], f_body, ks}, inls,
              Bm.Bump.cctx_push_env(ctx, next_reg), 1n+next_reg, Bm.Bump.st_bump_reg(st, 1n+next_reg)))
        case Bk.Term.Let{_, v, f_body}:
          FBump.cps_go(f, FBump.CMode.eval{[], v, Con{FBump.ContFrame.let_body{[], f_body, Bm.Bump.cctx_env(ctx)}, ks}}, inls,
            ctx, next_reg, st)
        case Bk.Term.Tup{Bk.Quan.Q0{}, _, b}:
          Bm.Bump.cprepend(Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()},
            FBump.cps_go(f, FBump.CMode.eval{[], b, Con{FBump.ContFrame.tup_snd{Bk.Quan.Q0{}, next_reg}, ks}}, inls,
              ctx, 1n+next_reg, Bm.Bump.st_bump_reg(st, 1n+next_reg)))
        case Bk.Term.Tup{+q, +a, +b}:
          +f1 = f
          +tup = {Bk.Term.Tup{q, a, b} : Bk.Term}
          FBump.cdispatch_const(FBump.const_imm_opt(tup), next_reg, st,
            cr => nr1 => st1 => FBump.cps_go(f1, FBump.CMode.resume{cr, ks}, inls, ctx, nr1, st1),
            _ => FBump.cdispatch_ctor(
              Fl.Flat.match_ctor_term(tup),
              tag => fs => FBump.cps_go(f1, FBump.CMode.ctor{tag, [], fs, ks}, inls, ctx, next_reg, st),
              _ => FBump.cps_go(f1, FBump.CMode.eval{[], a, Con{FBump.ContFrame.tup_fst{q, b, Bm.Bump.cctx_env(ctx)}, ks}}, inls,
                ctx, next_reg, st)))
        case Bk.Term.App{q, fn_t, x}:
          +f1 = f
          FBump.cps_app_dispatch(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), [], inls, ctx, st,
            kd => ag => oa => FBump.cps_go(f1, FBump.CMode.args{kd, [], ag, oa, ks}, inls, ctx, next_reg, st),
            hd => ag => oa => FBump.cps_go(f1, FBump.CMode.eval{[], hd, Con{FBump.ContFrame.open_fn{ag, oa, Bm.Bump.cctx_env(ctx)}, ks}}, inls, ctx, next_reg, st))
        case _:
          Bm.Bump.cps_fail(st)
    case 1n+f FBump.CMode.eval{Con{+arg_r, +rest_args}, t, +ks}:
      match t:
        case Bk.Term.Lam{Bk.Quan.Q0{}, body}:
          FBump.cps_go(f, FBump.CMode.eval{rest_args, body, ks}, inls, Bm.Bump.cctx_push_env(ctx, arg_r), next_reg, st)
        case Bk.Term.Lam{_, +body}:
          +adj = Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), arg_r, next_reg)
          Bm.Bump.cprepend(adj,
            FBump.cps_go(f, FBump.CMode.eval{rest_args, body, ks}, inls,
              Bm.Bump.cctx_push_env(ctx, arg_r), 1n+next_reg, Bm.Bump.st_bump_reg(st, 1n+next_reg)))
        case Bk.Term.Prj{+h}:
          +f1 = f
          FBump.cdispatch_arms(
            FBump.peel_arms(h),
            arms => def_arm =>
              +tag_r = next_reg
              +ext_s = FBump.emit_extract_tag(arg_r, tag_r)
              Bm.Bump.cprepend(ext_s,
                FBump.cps_go(f1, FBump.CMode.arms{arms, def_arm, arg_r, tag_r, rest_args, ks, h}, inls,
                  ctx, 1n+next_reg, Bm.Bump.st_bump_reg(st, 1n+next_reg))),
            _ =>
              +ra = next_reg
              +rb = {1n+next_reg : Nat}
              +rr = {2n+next_reg : Nat}
              +hdr_r = {3n+next_reg : Nat}
              +tmp_r = {4n+next_reg : Nat}
              +aux1_r = {5n+next_reg : Nat}
              +aux2_r = {6n+next_reg : Nat}
              +setup = FBump.emit_prj_setup(arg_r, ra, rb, rr, hdr_r, tmp_r, aux1_r, aux2_r)
              Bm.Bump.cprepend(setup,
                FBump.cps_go(f1, FBump.CMode.eval{Con{ra, Con{rb, rest_args}}, h, ks}, inls,
                  Bm.Bump.cctx_push_reuse(ctx, rr), 7n+next_reg, Bm.Bump.st_bump_reg(st, 7n+next_reg))))
        case Bk.Term.Mat{k, +h, +rest_m}:
          +f1 = f
          +ks1 = ks
          +tmp_r = next_reg
          +nr1 = {1n+next_reg : Nat}
          +drop_h = Rc.Rc.drop_branch_diff.go(Bm.Bump.cctx_env(ctx), 0n, h, rest_m, tmp_r)
          +drop_m = Rc.Rc.drop_branch_diff.go(Bm.Bump.cctx_env(ctx), 0n, rest_m, h, tmp_r)
          Bm.Bump.cmat_branch(
            Lw.Lower.lookup_name(Bm.Bump.cctx_labs(ctx), k),
            arg_r,
            drop_h,
            drop_m,
            Bm.Bump.st_bump_reg(st, nr1),
            st1 => FBump.cps_go(f1, FBump.CMode.eval{rest_args, h, ks1}, inls, ctx, nr1, st1),
            st1 => FBump.cps_go(f1, FBump.CMode.eval{Con{arg_r, rest_args}, rest_m, ks1}, inls, ctx, nr1, st1))
        case Bk.Term.Efq{}:
          Bm.Bump.CpsOut{Ir.Bir.Stmt.halt{2}, st}
        case Bk.Term.Ann{x, _}:
          FBump.cps_go(f, FBump.CMode.eval{Con{arg_r, rest_args}, x, ks}, inls, ctx, next_reg, st)
        case Bk.Term.Let{Bk.Quan.Q0{}, _, f_body}:
          Bm.Bump.cprepend(Ir.Bir.Stmt.set{next_reg, Lw.Lower.imm_q0()},
            FBump.cps_go(f, FBump.CMode.eval{Con{arg_r, rest_args}, f_body, ks}, inls,
              Bm.Bump.cctx_push_env(ctx, next_reg), 1n+next_reg, Bm.Bump.st_bump_reg(st, 1n+next_reg)))
        case Bk.Term.Let{_, v, f_body}:
          FBump.cps_go(f, FBump.CMode.eval{[], v, Con{FBump.ContFrame.let_body{Con{arg_r, rest_args}, f_body, Bm.Bump.cctx_env(ctx)}, ks}}, inls,
            ctx, next_reg, st)
        case Bk.Term.Rwt{e, _, f_body}:
          FBump.cps_go(f, FBump.CMode.eval{[], e, Con{FBump.ContFrame.rwt_body{Con{arg_r, rest_args}, f_body, Bm.Bump.cctx_env(ctx)}, ks}}, inls,
            ctx, next_reg, st)
        case Bk.Term.App{q, fn_t, x}:
          +f1 = f
          FBump.cps_app_dispatch(Lw.Lower.spine(Bk.Term.App{q, fn_t, x}), Con{arg_r, rest_args}, inls, ctx, st,
            kd => ag => oa => FBump.cps_go(f1, FBump.CMode.args{kd, [], ag, oa, ks}, inls, ctx, next_reg, st),
            hd => ag => oa => FBump.cps_go(f1, FBump.CMode.eval{[], hd, Con{FBump.ContFrame.open_fn{ag, oa, Bm.Bump.cctx_env(ctx)}, ks}}, inls, ctx, next_reg, st))
        case other:
          FBump.cps_go(f, FBump.CMode.eval{[], other, Con{FBump.ContFrame.open_fn{[], Con{arg_r, rest_args}, Bm.Bump.cctx_env(ctx)}, ks}}, inls,
            ctx, next_reg, st)

def FBump.compile_scc_entries.go(
  ds: List<&2, Bk.Def>,
  +st_id: U32,
  +m: Bm.Bump.MachRegs,
  +scc: List<&2, Bm.Bump.SccEntry>,
  +sigs: List<&2, Lw.DefSig>,
  +labs: List<&2, Lw.NameEntry>,
  +closures: List<&2, Lf.Lift.Closure>,
  +inls: List<&2, FBump.InlineDef>,
  st: Bm.Bump.CpsSt
) -> Bm.Bump.CpsSt:
  match ds:
    case Nil{}:
      st
    case Con{Bk.Def{_, _, +v, _}, rest}:
      +ar = Rc.Rc.sig_arity(Lf.Lift.peel_sig(v))
      +p_regs = Rc.Rc.param_regs.go(ar, Bm.Bump.m_pbase(m))
      +ctx = {Bm.Bump.CpsCtx{m, scc, sigs, labs, closures, [], []} : Bm.Bump.CpsCtx}
      +fuel = Nat.add(64n, Nat.mul(16n, Pg.Term.size(v)))
      Bm.Bump.compile_scc_entries.step(st_id,
        FBump.cps_go(fuel, FBump.CMode.eval{p_regs, v, []}, inls, ctx, Bm.Bump.m_work(m), st),
        st2 => FBump.compile_scc_entries.go(rest, U32.add(st_id, 1), m, scc, sigs, labs, closures, inls, st2))

def FBump.compile_machine_unit(
  +bump_ds: List<&2, Bk.Def>,
  +scc: List<&2, Bm.Bump.SccEntry>,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  inls: List<&2, FBump.InlineDef>,
  +single_def: Bool,
  id: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  +max_ar = Bm.Bump.max_arity_defs(bump_ds)
  +pbase = Bm.Bump.machine_pbase(single_def)
  +n_params = Nat.add(pbase, max_ar)
  +init_st = Bm.Bump.machine_init_st(single_def)
  +m = Bm.Bump.mach_regs(pbase, max_ar)
  +n_defs = U32.from_nat(List.length(&2, Bk.Def, bump_ds))
  +st0 = {Bm.Bump.CpsSt{n_defs, Bm.Bump.m_work(m), [], True{}} : Bm.Bump.CpsSt}
  +st_fin = FBump.compile_scc_entries.go(bump_ds, 0, m, scc, sigs, labs, closures, inls, st0)
  Bm.Bump.compile_machine_unit.fin(n_params, init_st, m, id, st_fin)

# 6. Flat Slice 2 Whole-Book Pipeline (`FBump.compile_slice2`)
# ------------------------------------------------------------

type FBump.DefKind is Data:
  FBump.DefKind.direct{}
  FBump.DefKind.trmc{}
  FBump.DefKind.trma{}
  FBump.DefKind.bump{}

def FBump.classify_def.pick(is_trmc: Bool, is_trma: Bool) -> FBump.DefKind:
  match is_trmc is_trma:
    case True{} _: FBump.DefKind.trmc{}
    case False{} True{}: FBump.DefKind.trma{}
    case False{} False{}: FBump.DefKind.bump{}

def FBump.classify_def.of(
  m: Maybe<&2, An.Analysis.DefPlan>,
  +k: List<&2, Word(8n)>,
  +v: Bk.Term
) -> FBump.DefKind:
  match m:
    case Some{An.Analysis.DefPlan{_, An.Analysis.CallMode.direct{}, _}}:
      FBump.DefKind.direct{}
    case Some{An.Analysis.DefPlan{_, An.Analysis.CallMode.self_loop{}, _}}:
      FBump.DefKind.direct{}
    case Some{An.Analysis.DefPlan{_, An.Analysis.CallMode.bump_stack{}, depth}}:
      +ar = Rc.Rc.sig_arity(Lf.Lift.peel_sig(v))
      +shallow = Nat.is_le(depth, An.Analysis.max_direct_depth())
      FBump.classify_def.pick(shallow && FBump.is_trmc_only(v, k, ar), shallow && FBump.is_trma_only(v, k, ar))
    case None{}:
      FBump.DefKind.bump{}

def FBump.classify_def(
  plans: List<&2, An.Analysis.DefPlan>,
  +k: List<&2, Word(8n)>,
  +v: Bk.Term
) -> FBump.DefKind:
  FBump.classify_def.of(An.Analysis.lookup_plan(plans, k), k, v)

def FBump.collect_bump_defs.if(kd: FBump.DefKind, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match kd:
    case FBump.DefKind.bump{}: Con{d, rest}
    case _: rest

def FBump.collect_bump_defs(ds: List<&2, Bk.Def>, +plans: List<&2, An.Analysis.DefPlan>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      []
    case Con{Bk.Def{+k, T, +v, o}, rest}:
      FBump.collect_bump_defs.if(
        FBump.classify_def(plans, k, v),
        Bk.Def{k, T, v, o},
        FBump.collect_bump_defs(rest, plans))

def FBump.is_inlineable.plan(m: Maybe<&2, An.Analysis.DefPlan>, +v: Bk.Term) -> Bool:
  match m:
    case Some{An.Analysis.DefPlan{_, An.Analysis.CallMode.direct{}, dp}}:
      Nat.is_le(dp, 3n) && Nat.is_le(Pg.Term.size(v), 36n)
    case _:
      False{}

def FBump.collect_inlines.if(ok: Bool, k: List<&2, Word(8n)>, ar: Nat, v: Bk.Term, rest: List<&2, FBump.InlineDef>) -> List<&2, FBump.InlineDef>:
  match ok:
    case True{}: Con{FBump.InlineDef{k, ar, v}, rest}
    case False{}: rest

def FBump.collect_inlines(ds: List<&2, Bk.Def>, +plans: List<&2, An.Analysis.DefPlan>) -> List<&2, FBump.InlineDef>:
  match ds:
    case Nil{}: []
    case Con{Bk.Def{+k, _, +v, _}, rest}:
      +ar = Rc.Rc.sig_arity(Lf.Lift.peel_sig(v))
      FBump.collect_inlines.if(
        Nat.is_lt(0n, ar) && FBump.is_inlineable.plan(An.Analysis.lookup_plan(plans, k), v),
        k, ar, v, FBump.collect_inlines(rest, plans))

def FBump.compile_one_def.bump(
  bump_ds: List<&2, Bk.Def>,
  +scc: List<&2, Bm.Bump.SccEntry>,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  inls: List<&2, FBump.InlineDef>,
  machine_fn_idx: U32,
  +k: List<&2, Word(8n)>,
  +ar: Nat,
  id: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match bump_ds:
    case Con{d0, Nil{}}:
      FBump.compile_machine_unit([d0], scc, sigs, labs, closures, inls, True{}, id)
    case other:
      Bm.Bump.compile_one_def.wrap(Bm.Bump.lookup_scc(scc, k), machine_fn_idx, ar, Bm.Bump.max_arity_defs(other), id)

def FBump.compile_one_def(
  kd: FBump.DefKind,
  +bump_ds: List<&2, Bk.Def>,
  +scc: List<&2, Bm.Bump.SccEntry>,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  inls: List<&2, FBump.InlineDef>,
  machine_fn_idx: U32,
  d: Bk.Def,
  id: U32
) -> Maybe<&2, BkEnd.CompiledUnit>:
  match kd d:
    case FBump.DefKind.direct{} d0:
      FBump.compile_direct_unit(sigs, labs, closures, inls, False{}, d0, id)
    case FBump.DefKind.trmc{} d0:
      FBump.compile_direct_unit(sigs, labs, closures, inls, True{}, d0, id)
    case FBump.DefKind.trma{} d0:
      FBump.compile_trma_unit(sigs, labs, closures, inls, d0, id)
    case FBump.DefKind.bump{} Bk.Def{k, _, v, _}:
      FBump.compile_one_def.bump(bump_ds, scc, sigs, labs, closures, inls, machine_fn_idx, k, Rc.Rc.sig_arity(Lf.Lift.peel_sig(v)), id)

def FBump.compile_defs.go(
  ds: List<&2, Bk.Def>,
  +plans: List<&2, An.Analysis.DefPlan>,
  +bump_ds: List<&2, Bk.Def>,
  +scc: List<&2, Bm.Bump.SccEntry>,
  +sigs: List<&2, Lw.DefSig>,
  +labs: List<&2, Lw.NameEntry>,
  +closures: List<&2, Lf.Lift.Closure>,
  +inls: List<&2, FBump.InlineDef>,
  +machine_fn_idx: U32,
  +next_id: U32
) -> Lw.LowerBookOut:
  match ds:
    case Nil{}:
      Lw.LowerBookOut{[], [], [], 0n, True{}}
    case Con{Bk.Def{+k, T, +v, o}, rest}:
      +ar = Rc.Rc.sig_arity(Lf.Lift.peel_sig(v))
      +kd = FBump.classify_def(plans, k, v)
      +mu = FBump.compile_one_def(kd, bump_ds, scc, sigs, labs, closures, inls, machine_fn_idx, Bk.Def{k, T, v, o}, next_id)
      Lw.Lower.book.cons(k, ar, mu,
        FBump.compile_defs.go(rest, plans, bump_ds, scc, sigs, labs, closures, inls, machine_fn_idx, U32.add(next_id, 1)))

def FBump.compile_closures.go(
  cs: List<&2, Lf.Lift.Closure>,
  +sigs: List<&2, Lw.DefSig>,
  +labs: List<&2, Lw.NameEntry>,
  +all_closures: List<&2, Lf.Lift.Closure>,
  +inls: List<&2, FBump.InlineDef>,
  +next_id: U32
) -> Lw.LowerBookOut:
  match cs:
    case Nil{}:
      Lw.LowerBookOut{[], [], [], 0n, True{}}
    case Con{Lf.Lift.Closure{+nm, tidx, fi, pq, el, bd}, rest}:
      +mu = FBump.compile_closure_unit(sigs, labs, all_closures, inls, Lf.Lift.Closure{nm, tidx, fi, pq, el, bd}, next_id)
      Bm.Bump.compile_closures.cons(nm, mu,
        FBump.compile_closures.go(rest, sigs, labs, all_closures, inls, U32.add(next_id, 1)))

def FBump.link_with_shared(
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
      +all_us = List.append(&2, BkEnd.CompiledUnit, us_pre, [Fl.Flat.entry_wrapper(sig)])
      +all_ts = List.append(&2, U32, Rt.Rt.type_indices(),
        List.append(&2, U32, ts1,
          List.append(&2, U32, ts2, [Lw.Lower.arity_type_idx(shared_ar), 4])))
      +all_nms = List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(),
        List.append(&2, List<&2, Word(8n)>, nms1,
          List.append(&2, List<&2, Word(8n)>, nms2, [Bm.Bump.machine_name(), Pg.Program.name.main()])))
      Some{ET.EmitTable.link_with_table(
        Nat.max(3n, Nat.max(ma1, Nat.max(ma2, shared_ar))),
        2, all_ts, closure_fns, Rt.Rt.bodies(entry_fn), all_us, all_nms
      )}
    case _ _ _ _:
      None{}

def FBump.link_no_shared(
  +defs_out: Lw.LowerBookOut,
  +clos_out: Lw.LowerBookOut,
  closure_fns: List<&2, U32>,
  msig: Maybe<&2, Lw.DefSig>
) -> Maybe<&2, List<&2, Word(8n)>>:
  match defs_out clos_out msig:
    case Lw.LowerBookOut{us1, ts1, nms1, ma1, True{}} Lw.LowerBookOut{us2, ts2, nms2, ma2, True{}} Some{sig}:
      +us12 = List.append(&2, BkEnd.CompiledUnit, us1, us2)
      +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us12)))
      +all_us = List.append(&2, BkEnd.CompiledUnit, us12, [Fl.Flat.entry_wrapper(sig)])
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

def FBump.compile_lifted.link(
  need_shared: Bool,
  +bump_ds: List<&2, Bk.Def>,
  +scc: List<&2, Bm.Bump.SccEntry>,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>,
  closures: List<&2, Lf.Lift.Closure>,
  inls: List<&2, FBump.InlineDef>,
  closure_fns: List<&2, U32>,
  defs_out: Lw.LowerBookOut,
  clos_out: Lw.LowerBookOut,
  shared_id: U32,
  msig: Maybe<&2, Lw.DefSig>
) -> Maybe<&2, List<&2, Word(8n)>>:
  match need_shared:
    case False{}:
      FBump.link_no_shared(defs_out, clos_out, closure_fns, msig)
    case True{}:
      +shared_ar = {1n+Bm.Bump.max_arity_defs(bump_ds) : Nat}
      +shared_mu = FBump.compile_machine_unit(bump_ds, scc, sigs, labs, closures, inls, False{}, shared_id)
      FBump.link_with_shared(defs_out, clos_out, shared_mu, shared_ar, closure_fns, msig)

def FBump.compile_lifted(+labs: List<&2, Lw.NameEntry>, res: Lf.Lift.Result) -> Maybe<&2, List<&2, Word(8n)>>:
  match res:
    case Lf.Lift.Result{+ds1, +sigs, +closures, +closure_fns}:
      +msig = Lw.Lower.lookup_sig(sigs, Pg.Program.name.main())
      +plans = An.Analysis.plan_book(ds1)
      +inls = FBump.collect_inlines(ds1, plans)
      +bump_ds = FBump.collect_bump_defs(ds1, plans)
      +scc = Bm.Bump.build_scc_entries.go(bump_ds, 0)
      +n_ds = List.length(&2, Bk.Def, ds1)
      +n_cl = List.length(&2, Lf.Lift.Closure, closures)
      +shared_id = U32.from_nat(Nat.add(n_ds, n_cl))
      +machine_fn_idx = U32.add(Em.Emit.fn.user_base(), shared_id)
      +defs_out = FBump.compile_defs.go(ds1, plans, bump_ds, scc, sigs, labs, closures, inls, machine_fn_idx, 0)
      +clos_out = FBump.compile_closures.go(closures, sigs, labs, closures, inls, U32.from_nat(n_ds))
      +need_shared = Nat.is_le(2n, List.length(&2, Bk.Def, bump_ds))
      FBump.compile_lifted.link(need_shared, bump_ds, scc, sigs, labs, closures, inls, closure_fns, defs_out, clos_out, shared_id, msig)

def FBump.compile_slice2.if(ok: Bool, +ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ok:
    case False{}:
      None{}
    case True{}:
      FBump.compile_lifted(FBump.build_labs(ds), Lf.Lift.book(ds))

# Compile any Slice 2 book with flat constructors, unboxed Bool/Word(1..8)/Nat,
# constant-folded literals, fixed O(1) Perceus reuse, flat TRMC, `Succ` TRMA,
# chunked closures, and 1-frame `br_table_bump_stack` SCCs in <= 16 frames.
def FBump.compile_slice2(ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Word(8n)>>:
  +live_ds = An.Analysis.prune_live(ds)
  +msig = Lw.Lower.lookup_sig(Lf.Lift.collect_sigs(live_ds, Em.Emit.fn.user_base()), Pg.Program.name.main())
  FBump.compile_slice2.if(Rc.Rc.sig_is_main_bytes(msig), live_ds)

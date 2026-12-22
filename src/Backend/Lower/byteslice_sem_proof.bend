import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Value/impl.bend as Vl
import ../Value/proof.bend as Vp
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../Ir/proof.bend as Bp
import ../WasmEmit/impl.bend as Em
import ./impl.bend as Lo
import ./proof.bend as Lp
import ./byteslice.bend as BS

# Backend.Lower.byteslice_sem_proof
# =================================
#
# Operational semantics proofs (against src/Backend/Ir/sem.bend) for the O(1)
# lazy packed `byte_slice` representation (src/Backend/Lower/byteslice.bend):
#   1. `BSS.SliceRel(mem, v64, ptr, len)`: 8-byte aligned non-null heap pointer
#      with `ByteSlice.header()` at `[p+0]`, `ptr` at `[p+8]`, `len` at `[p+16]`.
#   2. `BSS.is_slice_true`, `BSS.is_slice_false_tup`, `BSS.is_slice_false_imm`,
#      `BSS.is_slice_false_val_rel`: `ByteSlice.is_slice_expr` evaluates to `1`
#      on any `BSS.SliceRel` value and `0` on every `LP.ValRel` value
#      (`Lab`, `Rfl`, or `Tup`).
#   3. `BSS.wrap_exec_sound` & `BSS.wrap_exec_oom`: `ByteSlice.emit_wrap`
#      allocates a valid `BSS.SliceRel` node holding `(ptr, len)` or halts `1` on OOM.
#   4. `BSS.encode_fast_slice_exec` & `BSS.encode_fast_fallback_exec`:
#      `ByteSlice.emit_encode_fast` writes exact `(low32(ptr), low32(len))` to
#      `mem[0..8]` in O(1) without allocating on any `BSS.SliceRel`, and falls
#      back to `Lower.emit_encode_bytes` on any `LP.ValRel` value.
#   5. `BSS.force_head_nil_exec`: `ByteSlice.emit_force_head` on a `len == 0`
#      `BSS.SliceRel` produces a `Tup{Q1, Lab{Nil}, Lab{Unit}}` satisfying
#      `LP.ValRel(Lower.seed_labs(), mem', res, Program.bytes([]))`.

# ==============================================================================
# 1. Packed Byte-Slice Representation Relation `BSS.SliceRel`
# ==============================================================================

def BSS.SliceRel(
  +mem: List<&2, Word(8n)>,
  +v64: Word(64n),
  +ptr: Word(64n),
  +len: Word(64n)
) -> Data:
  Lp.LP.And2({Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
  Lp.LP.And2({Sd.Word.is_zero(64n, v64) == False{} : Bool},
  Lp.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == BS.ByteSlice.header() : Word(64n)},
  Lp.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)) == ptr : Word(64n)},
             {Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)) == len : Word(64n)}))))

def BSS.slice_mem(
  mem: List<&2, Word(8n)>,
  +p: Word(64n),
  ptr: Word(64n),
  len: Word(64n)
) -> List<&2, Word(8n)>:
  Sm.Sem.store64(
    Sm.Sem.store64(
      Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), BS.ByteSlice.header()),
      Sm.Sem.addr32(p, 8), ptr),
    Sm.Sem.addr32(p, 16), len)

# ==============================================================================
# 2. Tag & Kind Discrimination (`ByteSlice.is_slice_expr`)
# ==============================================================================

def BSS.tup_header_kind_zero(q: Bk.Quan, rc: U32) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{},
      Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, Lp.LP.tup_flags(q), 2))),
      Lo.Lower.w64(24))
    == Word.zero(64n) : Word(64n)}:
  match q rc:
    case Bk.Quan.Q0{} U32{rw}:
      +lo_u32 = U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.tup{}), 24n), U32.shln(Lp.LP.tup_flags(Bk.Quan.Q0{}), 16n)), 2)
      Equal.cong(Word(32n), Word(64n),
        w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, w), Lo.Lower.w64(24)),
        Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, Lp.LP.u32_word(lo_u32), rw)),
        Lp.LP.u32_word(lo_u32),
        Lp.LP.low_cat(32n, 32n, Lp.LP.u32_word(lo_u32), rw))
    case Bk.Quan.Q1{} U32{rw}:
      +lo_u32 = U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.tup{}), 24n), U32.shln(Lp.LP.tup_flags(Bk.Quan.Q1{}), 16n)), 2)
      Equal.cong(Word(32n), Word(64n),
        w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, w), Lo.Lower.w64(24)),
        Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, Lp.LP.u32_word(lo_u32), rw)),
        Lp.LP.u32_word(lo_u32),
        Lp.LP.low_cat(32n, 32n, Lp.LP.u32_word(lo_u32), rw))
    case Bk.Quan.Q2{} U32{rw}:
      +lo_u32 = U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.tup{}), 24n), U32.shln(Lp.LP.tup_flags(Bk.Quan.Q2{}), 16n)), 2)
      Equal.cong(Word(32n), Word(64n),
        w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, w), Lo.Lower.w64(24)),
        Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, Lp.LP.u32_word(lo_u32), rw)),
        Lp.LP.u32_word(lo_u32),
        Lp.LP.low_cat(32n, 32n, Lp.LP.u32_word(lo_u32), rw))

# `ByteSlice.is_slice_expr(v_r)` evaluates to 1 on ANY `BSS.SliceRel` value
def BSS.is_slice_true(
  +v_r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +ptr: Word(64n),
  +len: Word(64n),
  hrel: BSS.SliceRel(mem, Sm.Sem.reg_get(regs, v_r), ptr, len)
) ->
  {Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Ir.Bir.u64(1, 0) : Word(64n)}:
  (halign, (hnn, (hhdr, _))) = hrel
  +v = Sm.Sem.reg_get(regs, v_r)
  +ha7 = Lp.LP.word_and_7_zero(v, halign)
  +hnot0 = Lp.LP.word_cmp_ne_false(64n, v, Word.zero(64n),
    heq => Lp.LP.ft_empty(Equal.trans(Bool, False{}, Sd.Word.is_zero(64n, v), True{},
      Equal.sym(Bool, Sd.Word.is_zero(64n, v), False{}, hnn),
      (%Equal.sym(Word(64n), v, Word.zero(64n), heq) : {Sd.Word.is_zero(64n, _) == True{} : Bool}; {==}))))
  +hptr = Equal.trans(Word(64n),
    Word.and(64n,
      Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n)))))),
    Word.and(64n, Ir.Bir.u64(1, 0), Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n)))))),
    Ir.Bir.u64(1, 0),
    Equal.cong(Word(64n), Word(64n),
      w => Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w)),
        Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n)))))),
      Word.and(64n, v, Ir.Bir.u64(7, 0)), Word.zero(64n), ha7),
    Equal.cong(Bool, Word(64n),
      b => Word.and(64n, Ir.Bir.u64(1, 0), Sm.Sem.w64_bool(Bool.not(b))),
      Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))), False{}, hnot0))
  +hld32 = Equal.trans(Word(64n),
    Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)))),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, BS.ByteSlice.header())),
    Lp.LP.load32_from_load64(mem, Sm.Sem.addr32(v, 0)),
    Equal.cong(Word(64n), Word(64n), w => Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, w)),
      Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)), BS.ByteSlice.header(), hhdr))
  +hkind = Equal.cong(Word(64n), Word(64n),
    w => Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, w, Lo.Lower.w64(24)), Lo.Lower.w64(3)))),
    Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, BS.ByteSlice.header())),
    hld32)
  +lhs = Word.and(64n,
    Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))),
    Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))
  +rhs = Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lo.Lower.w64(24)), Lo.Lower.w64(3))))
  Equal.trans(Word(64n),
    Word.and(64n, lhs, rhs),
    Word.and(64n, Ir.Bir.u64(1, 0), rhs),
    Ir.Bir.u64(1, 0),
    Equal.cong(Word(64n), Word(64n), w => Word.and(64n, w, rhs), lhs, Ir.Bir.u64(1, 0), hptr),
    Equal.cong(Word(64n), Word(64n), w => Word.and(64n, Ir.Bir.u64(1, 0), w), rhs, Ir.Bir.u64(1, 0), hkind))

# `ByteSlice.is_slice_expr(v_r)` evaluates to 0 on ANY `Tup{q, a, b}` in `LP.ValRel`
def BSS.is_slice_false_tup(
  +labs: List<&2, Lo.NameEntry>,
  +v_r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +q: Bk.Quan,
  +a: Bk.Term,
  +b: Bk.Term,
  hrel: Lp.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, v_r), Bk.Term.Tup{q, a, b})
) ->
  {Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}:
  (+rc, (_, (_, (_, (hhdr, _))))) = hrel
  +v = Sm.Sem.reg_get(regs, v_r)
  +hld32 = Equal.trans(Word(64n),
    Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)))),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, Lp.LP.tup_flags(q), 2))),
    Lp.LP.load32_from_load64(mem, Sm.Sem.addr32(v, 0)),
    Equal.cong(Word(64n), Word(64n), w => Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, w)),
      Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)),
      Vl.Node.header(rc, Vl.NodeKind.tup{}, Lp.LP.tup_flags(q), 2), hhdr))
  +hshr = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lo.Lower.w64(24)),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, Lp.LP.tup_flags(q), 2))), Lo.Lower.w64(24)),
    Word.zero(64n),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, w, Lo.Lower.w64(24)),
      Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)),
      Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, Lp.LP.tup_flags(q), 2))),
      hld32),
    BSS.tup_header_kind_zero(q, rc))
  +hrhs = Equal.cong(Word(64n), Word(64n),
    w => Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Lo.Lower.w64(3)))),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lo.Lower.w64(24)),
    Word.zero(64n), hshr)
  +lhs = Word.and(64n,
    Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))),
    Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))
  +rhs = Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lo.Lower.w64(24)), Lo.Lower.w64(3))))
  Equal.trans(Word(64n),
    Word.and(64n, lhs, rhs),
    Word.and(64n, lhs, Word.zero(64n)),
    Word.zero(64n),
    Equal.cong(Word(64n), Word(64n), w => Word.and(64n, lhs, w), rhs, Word.zero(64n), hrhs),
    Bp.BirP.word_and_zero(64n, lhs))

# `ByteSlice.is_slice_expr(v_r)` evaluates to 0 on ANY non-pointer immediate value
def BSS.is_slice_false_imm(
  +v_r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  hne: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, v_r)) != Word.zero(3n) : Word(3n)}
) ->
  {Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}:
  +v = Sm.Sem.reg_get(regs, v_r)
  +h0 = Lp.LP.word_and_7_nonzero(v, hne)
  +ne0 = Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n)))))
  +rhs = Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lo.Lower.w64(24)), Lo.Lower.w64(3))))
  +hlhs = Equal.trans(Word(64n),
    Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))), ne0),
    Word.and(64n, Word.zero(64n), ne0),
    Word.zero(64n),
    Equal.cong(Bool, Word(64n), b => Word.and(64n, Sm.Sem.w64_bool(b), ne0),
      Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0))), False{}, h0),
    Lp.LP.word_and_zero_l(64n, ne0))
  Equal.trans(Word(64n),
    Word.and(64n, Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))), ne0), rhs),
    Word.and(64n, Word.zero(64n), rhs),
    Word.zero(64n),
    Equal.cong(Word(64n), Word(64n), w => Word.and(64n, w, rhs),
      Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))), ne0),
      Word.zero(64n), hlhs),
    Lp.LP.word_and_zero_l(64n, rhs))

def BSS.is_slice_false_lab(
  +labs: List<&2, Lo.NameEntry>,
  +v_r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +k: List<&2, Word(8n)>,
  hrel: Lp.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, v_r), Bk.Term.Lab{k})
) ->
  {Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}:
  (+id, (_, hv)) = hrel
  BSS.is_slice_false_imm(v_r, regs, mem,
    hlow => Vp.VP.imm_lab_ne_ptr(Lo.Lower.w64(id))(
      Equal.trans(Word(3n),
        Sd.Word.low(3n, 61n, Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab())),
        Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, v_r)),
        Word.zero(3n),
        Equal.cong(Word(64n), Word(3n), w => Sd.Word.low(3n, 61n, w),
          Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()), Sm.Sem.reg_get(regs, v_r),
          Equal.sym(Word(64n), Sm.Sem.reg_get(regs, v_r), Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()), hv)),
        hlow)))

def BSS.is_slice_false_rfl(
  +labs: List<&2, Lo.NameEntry>,
  +v_r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  hrel: Lp.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, v_r), Bk.Term.Rfl{})
) ->
  {Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}:
  BSS.is_slice_false_imm(v_r, regs, mem,
    hlow => Vp.VP.imm_spec_ne_ptr(Lo.Lower.w64(Vl.Val.spec.rfl()))(
      Equal.trans(Word(3n),
        Sd.Word.low(3n, 61n, Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec())),
        Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, v_r)),
        Word.zero(3n),
        Equal.cong(Word(64n), Word(3n), w => Sd.Word.low(3n, 61n, w),
          Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), Sm.Sem.reg_get(regs, v_r),
          Equal.sym(Word(64n), Sm.Sem.reg_get(regs, v_r), Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), hrel)),
        hlow)))

# Unified: `ByteSlice.is_slice_expr(v_r)` evaluates to 0 on EVERY `LP.ValRel` value!
def BSS.is_slice_false_val_rel(
  +labs: List<&2, Lo.NameEntry>,
  +v_r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  t: Bk.Term,
  hrel: Lp.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, v_r), t)
) ->
  {Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}:
  match t:
    case Bk.Term.Lab{k}: BSS.is_slice_false_lab(labs, v_r, regs, mem, k, hrel)
    case Bk.Term.Rfl{}: BSS.is_slice_false_rfl(labs, v_r, regs, mem, hrel)
    case Bk.Term.Tup{q, a, b}: BSS.is_slice_false_tup(labs, v_r, regs, mem, q, a, b, hrel)
    case Bk.Term.Var{_}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Ref{_}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Ann{_, _}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Let{_, _, _}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Typ{_}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Min{_, _}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.All{_, _, _}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Lam{_, _}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.App{_, _, _}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Sig{_, _, _}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Prj{_}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Enu{_}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Mat{_, _, _}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Efq{}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Eql{_, _, _}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)
    case Bk.Term.Rwt{_, _, _}: Empty.absurd({Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(v_r), regs, mem) == Word.zero(64n) : Word(64n)}, hrel)

# ==============================================================================
# 3. O(1) Slice Allocation (`ByteSlice.emit_wrap`)
# ==============================================================================

def BSS.wrap_exec_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +ptr_r: Nat,
  +len_r: Nat,
  +dst_r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +p: Word(64n),
  +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  +hnonnull: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  hne_ptr: {Nat.is_eq(dst_r, ptr_r) == False{} : Bool},
  hne_len: {Nat.is_eq(dst_r, len_r) == False{} : Bool}
) ->
  {Sm.Sem.exec(~on_call, 5n+efuel, BS.ByteSlice.emit_wrap(ptr_r, len_r, dst_r), regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst_r, p),
         BSS.slice_mem(mem1, p, Sm.Sem.reg_get(regs, ptr_r), Sm.Sem.reg_get(regs, len_r))} : Sm.Bir.Step} &
  BSS.SliceRel(BSS.slice_mem(mem1, p, Sm.Sem.reg_get(regs, ptr_r), Sm.Sem.reg_get(regs, len_r)),
    Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst_r, p), dst_r),
    Sm.Sem.reg_get(regs, ptr_r), Sm.Sem.reg_get(regs, len_r)):
  +vp = Sm.Sem.reg_get(regs, ptr_r)
  +vl = Sm.Sem.reg_get(regs, len_r)
  +hdr = BS.ByteSlice.header()
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +m2 = Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), vp)
  +m4 = Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), vl)
  +regs1 = Sm.Sem.reg_set(regs, dst_r, p)
  +hget_dst = Bp.BirP.reg_get_set_same(regs, dst_r, p)
  +hget_ptr = Bp.BirP.reg_get_set_other(regs, dst_r, ptr_r, p)(hne_ptr)
  +hget_len = Bp.BirP.reg_get_set_other(regs, dst_r, len_r, p)(hne_len)
  +hcall = Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.call_done(dst_r, regs, r),
    on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem), Sm.Bir.Step.ret{p, mem1}, halloc)
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs1, dst_r)))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))),
    False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
      Sm.Sem.reg_get(regs1, dst_r), p, hget_dst),
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)),
      Sd.Word.is_zero(64n, p), False{}, hnonnull))
  +s0 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 0, Ir.Bir.Expr.const64{hdr}} : Ir.Bir.Stmt}
  +s8 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 8, Ir.Bir.Expr.get{ptr_r}} : Ir.Bir.Stmt}
  +s16 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 16, Ir.Bir.Expr.get{len_r}} : Ir.Bir.Stmt}
  +hs0 = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(mem1, Sm.Sem.addr32(w, 0), hdr)},
    Sm.Sem.reg_get(regs1, dst_r), p, hget_dst)
  +hs8 = Equal.trans(Sm.Bir.Step,
    Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, dst_r), 8), Sm.Sem.reg_get(regs1, ptr_r))},
    Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), Sm.Sem.reg_get(regs1, ptr_r))},
    Sm.Bir.Step.cont{regs1, m3},
    Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(w, 8), Sm.Sem.reg_get(regs1, ptr_r))},
      Sm.Sem.reg_get(regs1, dst_r), p, hget_dst),
    Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), w)},
      Sm.Sem.reg_get(regs1, ptr_r), vp, hget_ptr))
  +hs16 = Equal.trans(Sm.Bir.Step,
    Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, dst_r), 16), Sm.Sem.reg_get(regs1, len_r))},
    Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), Sm.Sem.reg_get(regs1, len_r))},
    Sm.Bir.Step.cont{regs1, m4},
    Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(w, 16), Sm.Sem.reg_get(regs1, len_r))},
      Sm.Sem.reg_get(regs1, dst_r), p, hget_dst),
    Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), w)},
      Sm.Sem.reg_get(regs1, len_r), vl, hget_len))
  +hstores = Lp.LP.sem_exec_seq(~on_call, 2n+efuel, s0, Ir.Bir.Stmt.seq{s8, s16}, regs1, mem1, regs1, m2, Sm.Bir.Step.cont{regs1, m4},
    hs0, Lp.LP.sem_exec_seq(~on_call, 1n+efuel, s8, s16, regs1, m2, regs1, m3, Sm.Bir.Step.cont{regs1, m4}, hs8, hs16))
  +hif = Equal.trans(Sm.Bir.Step,
    Sm.Sem.exec(~on_call, 4n+efuel, Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst_r}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}}, regs1, mem1),
    Sm.Sem.exec(~on_call, 3n+efuel, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}, regs1, mem1),
    Sm.Bir.Step.cont{regs1, m4},
    Lp.LP.sem_exec_if_false(~on_call, 3n+efuel, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst_r}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}, regs1, mem1, hcond),
    hstores)
  +hfull = Lp.LP.sem_exec_seq(~on_call, 4n+efuel,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst_r},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst_r}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}},
    regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs1, m4}, hcall, hif)
  +ha0 = Lp.LP.addr32_zero(p)
  +hld0 = Equal.trans(Word(64n),
    Sm.Sem.load64(m4, Sm.Sem.addr32(p, 0)),
    Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)),
    hdr,
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
      {Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), vp), Nat.add(p0, 16n), vl), _)
        == Sm.Sem.load64(m2, _) : Word(64n)};
     Equal.trans(Word(64n),
      Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), vp), Nat.add(p0, 16n), vl), p0),
      Sm.Sem.load64(Sm.Sem.store64(m2, Nat.add(p0, 8n), vp), p0),
      Sm.Sem.load64(m2, p0),
      Lp.LP.load64_store64_plus16(Sm.Sem.store64(m2, Nat.add(p0, 8n), vp), p0, vl),
      Lp.LP.load64_store64_plus8(m2, p0, vp))),
    Bp.BirP.load64_store64_same(mem1, Sm.Sem.addr32(p, 0), hdr))
  +hld8 = Equal.trans(Word(64n),
    Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)),
    Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)),
    vp,
    Lp.LP.load64_store64_8_16(m3, p0, vl),
    Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 8), vp))
  +hld16 = Bp.BirP.load64_store64_same(m3, Sm.Sem.addr32(p, 16), vl)
  (hfull,
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, dst_r), p, hget_dst) : BSS.SliceRel(m4, _, vp, vl);
     (halign, (hnonnull, (hld0, (hld8, hld16))))))

def BSS.wrap_exec_oom(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +ptr_r: Nat,
  +len_r: Nat,
  +dst_r: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +mem1: List<&2, Word(8n)>,
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem) == Sm.Bir.Step.ret{Word.zero(64n), mem1} : Sm.Bir.Step}
) ->
  {Sm.Sem.exec(~on_call, 3n+efuel, BS.ByteSlice.emit_wrap(ptr_r, len_r, dst_r), regs, mem)
    == Sm.Bir.Step.halt{1, mem1} : Sm.Bir.Step}:
  +regs1 = Sm.Sem.reg_set(regs, dst_r, Word.zero(64n))
  +hcall = Equal.cong(Sm.Bir.Step, Sm.Bir.Step, r => Sm.Sem.exec.call_done(dst_r, regs, r),
    on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem), Sm.Bir.Step.ret{Word.zero(64n), mem1}, halloc)
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(regs1, dst_r), Word.zero(64n), Bp.BirP.reg_get_set_same(regs, dst_r, Word.zero(64n)))
  +body = Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 0, Ir.Bir.Expr.const64{BS.ByteSlice.header()}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 8, Ir.Bir.Expr.get{ptr_r}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst_r}, 16, Ir.Bir.Expr.get{len_r}}
  ])
  Lp.LP.sem_exec_seq(~on_call, 2n+efuel,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst_r},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst_r}}, Ir.Bir.Stmt.halt{1}, body},
    regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mem1},
    hcall,
    Lp.LP.sem_exec_if_true(~on_call, 1n+efuel, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst_r}}, Ir.Bir.Stmt.halt{1}, body, regs1, mem1, hcond))

# ==============================================================================
# 4. O(1) Zero-Copy Output (`ByteSlice.emit_encode_fast`)
# ==============================================================================

def BSS.encode_fast_mem(mem: List<&2, Word(8n)>, ptr: Word(64n), len: Word(64n)) -> List<&2, Word(8n)>:
  Sm.Sem.store32(Sm.Sem.store32(mem, 0n, ptr), 4n, len)

# On any `BSS.SliceRel(mem, v, ptr, len)`, `ByteSlice.emit_encode_fast` writes
# exact `(low32(ptr), low32(len))` to `mem[0..8]` in O(1) with ZERO allocations!
def BSS.encode_fast_slice_exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +val_r: Nat,
  +out_ptr_r: Nat,
  +out_len_r: Nat,
  +tmp_base: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +ptr: Word(64n),
  +len: Word(64n),
  +hrel: BSS.SliceRel(mem, Sm.Sem.reg_get(regs, val_r), ptr, len),
  hne_ptr_val: {Nat.is_eq(out_ptr_r, val_r) == False{} : Bool},
  hne_len_ptr: {Nat.is_eq(out_len_r, out_ptr_r) == False{} : Bool}
) ->
  {Sm.Sem.exec(~on_call, 5n+efuel, BS.ByteSlice.emit_encode_fast(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem)
    == Sm.Bir.Step.cont{Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_ptr_r, ptr), out_len_r, len),
         BSS.encode_fast_mem(mem, ptr, len)} : Sm.Bir.Step} &
  {Sm.Sem.load_le(4n, BSS.encode_fast_mem(mem, ptr, len), 0n) == Sd.Word.low(32n, 32n, ptr) : Word(32n)} &
  {Sm.Sem.load_le(4n, BSS.encode_fast_mem(mem, ptr, len), 4n) == Sd.Word.low(32n, 32n, len) : Word(32n)}:
  (_, (_, (_, (hptr_ld, hlen_ld)))) = hrel
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
    Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(val_r), regs, mem), Ir.Bir.u64(1, 0),
    BSS.is_slice_true(val_r, regs, mem, ptr, len, hrel))
  +regs1 = Sm.Sem.reg_set(regs, out_ptr_r, ptr)
  +regs2 = Sm.Sem.reg_set(regs1, out_len_r, len)
  +mem1 = Sm.Sem.store32(mem, 0n, ptr)
  +mem2 = Sm.Sem.store32(mem1, 4n, len)
  +s1 = {Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{val_r}, 8}} : Ir.Bir.Stmt}
  +s2 = {Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{val_r}, 16}} : Ir.Bir.Stmt}
  +s3 = {Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}} : Ir.Bir.Stmt}
  +s4 = {Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}} : Ir.Bir.Stmt}
  +hs1 = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, out_ptr_r, w), mem},
    Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, val_r), 8)), ptr, hptr_ld)
  +hval1 = Bp.BirP.reg_get_set_other(regs, out_ptr_r, val_r, ptr)(hne_ptr_val)
  +hs2 = Equal.trans(Sm.Bir.Step,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, out_len_r, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, val_r), 16))), mem},
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, out_len_r, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, val_r), 16))), mem},
    Sm.Bir.Step.cont{regs2, mem},
    Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, out_len_r, Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16))), mem},
      Sm.Sem.reg_get(regs1, val_r), Sm.Sem.reg_get(regs, val_r), hval1),
    Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, out_len_r, w), mem},
      Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, val_r), 16)), len, hlen_ld))
  +hget_ptr2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, out_ptr_r), Sm.Sem.reg_get(regs1, out_ptr_r), ptr,
    Bp.BirP.reg_get_set_other(regs1, out_len_r, out_ptr_r, len)(hne_len_ptr),
    Bp.BirP.reg_get_set_same(regs, out_ptr_r, ptr))
  +hget_len2 = Bp.BirP.reg_get_set_same(regs1, out_len_r, len)
  +hs3 = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs2, Sm.Sem.store32(mem, 0n, w)},
    Sm.Sem.reg_get(regs2, out_ptr_r), ptr, hget_ptr2)
  +hs4 = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{regs2, Sm.Sem.store32(mem1, 4n, w)},
    Sm.Sem.reg_get(regs2, out_len_r), len, hget_len2)
  +hfast = Lp.LP.sem_exec_seq(~on_call, 3n+efuel, s1, Ir.Bir.Stmt.seq{s2, Ir.Bir.Stmt.seq{s3, s4}},
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs2, mem2}, hs1,
    Lp.LP.sem_exec_seq(~on_call, 2n+efuel, s2, Ir.Bir.Stmt.seq{s3, s4},
      regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs2, mem2}, hs2,
      Lp.LP.sem_exec_seq(~on_call, 1n+efuel, s3, s4,
        regs2, mem, regs2, mem1, Sm.Bir.Step.cont{regs2, mem2}, hs3, hs4)))
  +hfull = Equal.trans(Sm.Bir.Step,
    Sm.Sem.exec(~on_call, 5n+efuel, BS.ByteSlice.emit_encode_fast(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem),
    Sm.Sem.exec(~on_call, 4n+efuel, Ir.Bir.Stmt.seq{s1, Ir.Bir.Stmt.seq{s2, Ir.Bir.Stmt.seq{s3, s4}}}, regs, mem),
    Sm.Bir.Step.cont{regs2, mem2},
    Lp.LP.sem_exec_if_true(~on_call, 4n+efuel, BS.ByteSlice.is_slice_expr(val_r),
      Ir.Bir.Stmt.seq{s1, Ir.Bir.Stmt.seq{s2, Ir.Bir.Stmt.seq{s3, s4}}},
      Lo.Lower.emit_encode_bytes(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, hcond),
    hfast)
  +hread0 = Equal.trans(Word(32n),
    Sm.Sem.load_le(4n, mem2, 0n),
    Sm.Sem.load_le(4n, mem1, 0n),
    Sd.Word.low(32n, 32n, ptr),
    Lp.LP.load_le_store_lt(4n, 4n, mem1, 0n, 4n, Sd.Word.low(32n, 32n, len))({==}),
    Bp.BirP.load_store_le(4n, mem, 0n, Sd.Word.low(32n, 32n, ptr)))
  +hread4 = Bp.BirP.load_store_le(4n, mem1, 4n, Sd.Word.low(32n, 32n, len))
  (hfull, (hread0, hread4))

# On ANY `LP.ValRel` value (`Lab`, `Rfl`, or `Tup`), `ByteSlice.emit_encode_fast`
# cleanly falls back to `Lower.emit_encode_bytes`.
def BSS.encode_fast_fallback_exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +labs: List<&2, Lo.NameEntry>,
  +val_r: Nat,
  +out_ptr_r: Nat,
  +out_len_r: Nat,
  +tmp_base: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +t: Bk.Term,
  hrel: Lp.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs, val_r), t)
) ->
  {Sm.Sem.exec(~on_call, 1n+efuel, BS.ByteSlice.emit_encode_fast(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem)
    == Sm.Sem.exec(~on_call, efuel, Lo.Lower.emit_encode_bytes(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem) : Sm.Bir.Step}:
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
    Sm.Sem.eval_expr(BS.ByteSlice.is_slice_expr(val_r), regs, mem), Word.zero(64n),
    BSS.is_slice_false_val_rel(labs, val_r, regs, mem, t, hrel))
  +fast_s = Ir.Bir.do([
    Ir.Bir.Stmt.set{out_ptr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{val_r}, 8}},
    Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{val_r}, 16}},
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}
  ])
  Lp.LP.sem_exec_if_false(~on_call, efuel, BS.ByteSlice.is_slice_expr(val_r),
    fast_s, Lo.Lower.emit_encode_bytes(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, hcond)

# ==============================================================================
# 5. Lazy Head Materialization on Empty Slice (`ByteSlice.emit_force_head`)
# ==============================================================================

def BSS.force_head_nil_regs(
  regs: List<&2, Word(64n)>,
  +tmp_base: Nat,
  dst_r: Nat,
  ptr: Word(64n),
  p: Word(64n)
) -> List<&2, Word(64n)>:
  Sm.Sem.reg_set(
    Sm.Sem.reg_set(Sm.Sem.reg_set(regs, tmp_base, ptr), 1n+tmp_base, Word.zero(64n)),
    dst_r, p)

def BSS.force_head_nil.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +dst_r: Nat,
  +regs: List<&2, Word(64n)>,
  +regs1: List<&2, Word(64n)>,
  +regs2: List<&2, Word(64n)>,
  +regs3: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +mem_nil: List<&2, Word(8n)>,
  +s_ptr: Ir.Bir.Stmt,
  +s_len: Ir.Bir.Stmt,
  +len_r: Nat,
  +nil_s: Ir.Bir.Stmt,
  +con_s: Ir.Bir.Stmt,
  hs_ptr: {Sm.Sem.exec(~on_call, 7n+efuel, s_ptr, regs, mem) == Sm.Bir.Step.cont{regs1, mem} : Sm.Bir.Step},
  hs_len: {Sm.Sem.exec(~on_call, 6n+efuel, s_len, regs1, mem) == Sm.Bir.Step.cont{regs2, mem} : Sm.Bir.Step},
  hcond: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{len_r}}, regs2, mem)) == True{} : Bool},
  hnil: {Sm.Sem.exec(~on_call, 5n+efuel, nil_s, regs2, mem) == Sm.Bir.Step.cont{regs3, mem_nil} : Sm.Bir.Step} &
        Lp.LP.ValRel(Lo.Lower.seed_labs(), mem_nil, Sm.Sem.reg_get(regs3, dst_r), Pg.Program.bytes([]))
) ->
  {Sm.Sem.exec(~on_call, 8n+efuel, Ir.Bir.Stmt.seq{s_ptr, Ir.Bir.Stmt.seq{s_len, Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{len_r}}, nil_s, con_s}}}, regs, mem)
    == Sm.Bir.Step.cont{regs3, mem_nil} : Sm.Bir.Step} &
  Lp.LP.ValRel(Lo.Lower.seed_labs(), mem_nil, Sm.Sem.reg_get(regs3, dst_r), Pg.Program.bytes([])):
  (hnil_ex, hnil_rel) = hnil
  +if_s = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{len_r}}, nil_s, con_s} : Ir.Bir.Stmt}
  +hif = Equal.trans(Sm.Bir.Step,
    Sm.Sem.exec(~on_call, 6n+efuel, if_s, regs2, mem),
    Sm.Sem.exec(~on_call, 5n+efuel, nil_s, regs2, mem),
    Sm.Bir.Step.cont{regs3, mem_nil},
    Lp.LP.sem_exec_if_true(~on_call, 5n+efuel, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{len_r}}, nil_s, con_s, regs2, mem, hcond),
    hnil_ex)
  +hfull = Lp.LP.sem_exec_seq(~on_call, 7n+efuel, s_ptr, Ir.Bir.Stmt.seq{s_len, if_s},
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem_nil}, hs_ptr,
    Lp.LP.sem_exec_seq(~on_call, 6n+efuel, s_len, if_s,
      regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs3, mem_nil}, hs_len, hif))
  (hfull, hnil_rel)

# `ByteSlice.emit_force_head` on an empty (`len == 0`) `BSS.SliceRel` produces
# a `Tup{Q1, Lab{Nil}, Lab{Unit}}` satisfying `LP.ValRel(Lower.seed_labs(), mem', res, Program.bytes([]))`!
def BSS.force_head_nil_exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +efuel: Nat,
  +val_r: Nat,
  +dst_r: Nat,
  +tmp_base: Nat,
  +regs: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>,
  +ptr: Word(64n),
  +p: Word(64n),
  +mem1: List<&2, Word(8n)>,
  hrel: BSS.SliceRel(mem, Sm.Sem.reg_get(regs, val_r), ptr, Word.zero(64n)),
  hne_tmp_val: {Nat.is_eq(tmp_base, val_r) == False{} : Bool},
  halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  hnonnull: {Sd.Word.is_zero(64n, p) == False{} : Bool}
) ->
  {Sm.Sem.exec(~on_call, 8n+efuel, BS.ByteSlice.emit_force_head(val_r, dst_r, tmp_base), regs, mem)
    == Sm.Bir.Step.cont{
         BSS.force_head_nil_regs(regs, tmp_base, dst_r, ptr, p),
         Lp.LP.tup_mem(mem1, p, Bk.Quan.Q1{}, Lp.LP.lab_word(Lo.Lower.lab.nil()), Lp.LP.lab_word(Lo.Lower.lab.unit()))} : Sm.Bir.Step} &
  Lp.LP.ValRel(Lo.Lower.seed_labs(),
    Lp.LP.tup_mem(mem1, p, Bk.Quan.Q1{}, Lp.LP.lab_word(Lo.Lower.lab.nil()), Lp.LP.lab_word(Lo.Lower.lab.unit())),
    Sm.Sem.reg_get(BSS.force_head_nil_regs(regs, tmp_base, dst_r, ptr, p), dst_r),
    Pg.Program.bytes([])):
  (_, (_, (_, (hptr_ld, hlen_ld)))) = hrel
  +ptr_r = tmp_base
  +len_r = {1n+tmp_base : Nat}
  +regs1 = Sm.Sem.reg_set(regs, ptr_r, ptr)
  +regs2 = Sm.Sem.reg_set(regs1, len_r, Word.zero(64n))
  +regs3 = Sm.Sem.reg_set(regs2, dst_r, p)
  +mem_nil = Lp.LP.tup_mem(mem1, p, Bk.Quan.Q1{}, Lp.LP.lab_word(Lo.Lower.lab.nil()), Lp.LP.lab_word(Lo.Lower.lab.unit()))
  +s_ptr = {Ir.Bir.Stmt.set{ptr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{val_r}, 8}} : Ir.Bir.Stmt}
  +s_len = {Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{val_r}, 16}} : Ir.Bir.Stmt}
  +nil_s = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), dst_r)
  +byte_r = {2n+tmp_base : Nat}
  +bit_k_r = {3n+tmp_base : Nat}
  +word_r = {4n+tmp_base : Nat}
  +bit_r = {5n+tmp_base : Nat}
  +t1_r = {6n+tmp_base : Nat}
  +t2_r = {7n+tmp_base : Nat}
  +read_head_byte = Ir.Bir.do([
    Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}},
    Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.load32{Ir.Bir.Expr.get{t1_r}, 0},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(255)}}}
  ])
  +build_word8 = Ir.Bir.do([
    Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), word_r),
    Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.get{bit_k_r},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{bit_k_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{bit_k_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.and{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{byte_r}, Ir.Bir.Expr.get{bit_k_r}},
            Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
          Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), bit_r),
          Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), bit_r)
        },
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{word_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), t1_r),
        Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{bit_r}, Ir.Bir.Expr.get{t1_r}, t2_r),
        Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), Ir.Bir.Expr.get{t2_r}, word_r)
      ])
    }
  ])
  +build_con = Ir.Bir.do([
    Ir.Bir.Stmt.set{ptr_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    BS.ByteSlice.emit_wrap(ptr_r, len_r, bit_r),
    Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{bit_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), t1_r),
    Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.get{t1_r}, t2_r),
    Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{t2_r}, dst_r)
  ])
  +con_s = Ir.Bir.do([read_head_byte, build_word8, build_con])
  +if_s = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{len_r}}, nil_s, con_s} : Ir.Bir.Stmt}
  +hs_ptr = Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, ptr_r, w), mem},
    Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, val_r), 8)), ptr, hptr_ld)
  +hval1 = Bp.BirP.reg_get_set_other(regs, ptr_r, val_r, ptr)(hne_tmp_val)
  +hs_len = Equal.trans(Sm.Bir.Step,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, len_r, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, val_r), 16))), mem},
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, len_r, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, val_r), 16))), mem},
    Sm.Bir.Step.cont{regs2, mem},
    Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, len_r, Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16))), mem},
      Sm.Sem.reg_get(regs1, val_r), Sm.Sem.reg_get(regs, val_r), hval1),
    Equal.cong(Word(64n), Sm.Bir.Step, w => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, len_r, w), mem},
      Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, val_r), 16)), Word.zero(64n), hlen_ld))
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(regs2, len_r), Word.zero(64n), Bp.BirP.reg_get_set_same(regs1, len_r, Word.zero(64n)))
  BSS.force_head_nil.fin(~on_call, efuel, dst_r, regs, regs1, regs2, regs3, mem, mem_nil,
    s_ptr, s_len, len_r, nil_s, con_s, hs_ptr, hs_len, hcond,
    Lp.LP.decode_nil_sound(~on_call, efuel, dst_r, regs2, mem, p, mem1, halloc, halign, hnonnull))

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Eval/impl.bend as El
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/decode.bend as Dc
import ../../Wasm/shared/valid.bend as Vd
import ../../Wasm/impl.bend as Wn
import ../impl.bend as BkEnd
import ../Value/impl.bend as Vl
import ../Value/proof.bend as Vp
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../Ir/proof.bend as Bp
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/proof.bend as WEP
import ../WasmEmit/valid_bir_proof.bend as VBP
import ../Runtime/impl.bend as Rt
import ../Runtime/proof.bend as RP
import ../Runtime/rt_dec_proof.bend as RtDP
import ./impl.bend as Lo
import ./analysis.bend as An
import ./rc.bend as Rc
import ./flat.bend as Fl
import ./proof.bend as LP
import ./book_sim_proof.bend as BSp

# Backend.Lower.FlatProof
# =======================
#
# Correctness, Perceus-RC heap safety, byte-codec round-trip, and universal
# Wasm 3.0 validity & `in_subset` proofs for `src/Backend/Lower/flat.bend`
# (`Flat.compile_slice1`):
#
#   0. Immediate encodings (`ImmNullary` tag 6, unboxed `Word(1..8)` tag 2,
#      `WCon` cursor tag 7), 256-byte `FP.pack_byte` / `FP.unpack_byte`
#      bijection, tag disjointness, `rt_dec` no-op compatibility, and
#      `flags = 18` flat constructor header bit-layout proofs.
#   1. Flat value representation relation `FP.ValRel` (extending `LP.ValRel` &
#      `RcP.ValRel` to tag 6 nullaries, tag 2 unboxed `Word(1..8)`, tag 7
#      `WCon` field-spine cursors, and `flags = 18` `k`-field flat heap nodes)
#      plus `FP.HeapRC` live-heap-bytes & multi-arity reuse-token invariant.
#   2. Flat lowering operational simulation against `Sem.exec`:
#        - `Flat.emit_free_reuse_shell` (arity 2..8 free-list push, no double-free)
#        - `Flat.emit_flat_alloc` (in-place reuse, fresh `rt_alloc`, arity mismatch, OOM)
#        - `Flat.emit_wcon` (unboxed `WNil` & `Word(1..7)` fast paths, `len == 8` fallback)
#        - `Flat.emit_extract_tag` (tag 6, tag 2, heap tag 0, invalid halt 2)
#        - `Flat.emit_prj_setup` (all 4 tag paths: tag 6, tag 2, tag 7 bit20=0/1, heap tag 0)
#        - `Flat.emit_arm_unpack` (k=0, unboxed `WCon` tag 2, heap unique/non-unique)
#        - `Flat.emit_decode_bytes`, `Flat.emit_encode_bytes`, `Flat.entry_wrapper`
#   3. Universal Wasm 3.0 decoding, validation (`FP.compile_slice1_valid`), and
#      `in_subset` (`FP.compile_slice1_in_subset`) connecting `Flat.compile_slice1`
#      directly to `VBP.valid_link` and `VBP.link_in_subset`.

# ==============================================================================
# 0. Bit/Word Helpers, Immediate Encodings, Byte Bijection, & Flat Headers
# ==============================================================================

def FP.tag3_nullary() -> Word(3n):
  WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}

def FP.tag3_int() -> Word(3n):
  WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}

def FP.tag3_cursor() -> Word(3n):
  WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}

def FP.pack_nullary(lid: U32) -> Word(64n):
  Vl.Val.pack_imm(Lo.Lower.w64(lid), Fl.Flat.tag.nullary())

def FP.pack_word_raw(len4: Word(4n), bits8: Word(8n), tag3: Word(3n), cursor_hi: Bool) -> Word(64n):
  Sd.Word.cat(3n, 61n, tag3,
    Sd.Word.cat(8n, 53n, bits8,
      Sd.Word.cat(4n, 49n, len4,
        Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{cursor_hi, Word.zero(43n)}))))

def FP.pack_word(+n: Nat, w: Word(n)) -> Word(64n):
  FP.pack_word_raw(Sd.Word.from_nat(4n, n), Sd.Word.resize(n, 8n, w), FP.tag3_int(), False{})

def FP.pack_cursor0(+n: Nat, w: Word(n)) -> Word(64n):
  FP.pack_word_raw(Sd.Word.from_nat(4n, n), Sd.Word.resize(n, 8n, w), FP.tag3_cursor(), False{})

def FP.pack_cursor1(+n: Nat, w: Word(n)) -> Word(64n):
  FP.pack_word_raw(Sd.Word.from_nat(4n, n), Sd.Word.resize(n, 8n, w), FP.tag3_cursor(), True{})

def FP.pack_byte(b: Word(8n)) -> Word(64n):
  FP.pack_word(8n, b)

def FP.unpack_byte(v: Word(64n)) -> Word(8n):
  Sd.Word.low(8n, 56n,
    Sm.Sem.eval_op(Ir.Bir.Op.and{},
      Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, v, Lo.Lower.w64(3)),
      Lo.Lower.w64(255)))

def FP.bool_and_t(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def FP.bool_and_f(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def FP.bool_or_f(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def FP.bool_or_t(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def FP.word_and_zero_r(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  Bp.BirP.word_and_zero(n, w)

def FP.low3_pack_raw(len4: Word(4n), bits8: Word(8n), tag3: Word(3n), cursor_hi: Bool) ->
  {Sd.Word.low(3n, 61n, FP.pack_word_raw(len4, bits8, tag3, cursor_hi)) == tag3 : Word(3n)}:
  LP.LP.low_cat(3n, 61n, tag3,
    Sd.Word.cat(8n, 53n, bits8,
      Sd.Word.cat(4n, 49n, len4,
        Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{cursor_hi, Word.zero(43n)}))))

def FP.nullary_lo3(+lid: U32) ->
  {Sd.Word.low(3n, 61n, FP.pack_nullary(lid)) == FP.tag3_nullary() : Word(3n)}:
  Vp.VP.pack_imm_tag(Lo.Lower.w64(lid), Fl.Flat.tag.nullary())

def FP.nullary_ne_ptr(+lid: U32) ->
  {Sd.Word.low(3n, 61n, FP.pack_nullary(lid)) != Word.zero(3n) : Word(3n)}:
  h =>
    %Equal.trans(Word(3n), Word.zero(3n), Sd.Word.low(3n, 61n, FP.pack_nullary(lid)), FP.tag3_nullary(),
      Equal.sym(Word(3n), Sd.Word.low(3n, 61n, FP.pack_nullary(lid)), Word.zero(3n), h),
      FP.nullary_lo3(lid)) : Vp.VP.is_zero3(_)
    Unit{}

def FP.word_ne_ptr(+n: Nat, +w: Word(n)) ->
  {Sd.Word.low(3n, 61n, FP.pack_word(n, w)) != Word.zero(3n) : Word(3n)}:
  h =>
    %Equal.trans(Word(3n), Word.zero(3n), Sd.Word.low(3n, 61n, FP.pack_word(n, w)), FP.tag3_int(),
      Equal.sym(Word(3n), Sd.Word.low(3n, 61n, FP.pack_word(n, w)), Word.zero(3n), h),
      FP.low3_pack_raw(Sd.Word.from_nat(4n, n), Sd.Word.resize(n, 8n, w), FP.tag3_int(), False{})) : Vp.VP.is_zero3(_)
    Unit{}

def FP.cursor0_ne_ptr(+n: Nat, +w: Word(n)) ->
  {Sd.Word.low(3n, 61n, FP.pack_cursor0(n, w)) != Word.zero(3n) : Word(3n)}:
  h =>
    %Equal.trans(Word(3n), Word.zero(3n), Sd.Word.low(3n, 61n, FP.pack_cursor0(n, w)), FP.tag3_cursor(),
      Equal.sym(Word(3n), Sd.Word.low(3n, 61n, FP.pack_cursor0(n, w)), Word.zero(3n), h),
      FP.low3_pack_raw(Sd.Word.from_nat(4n, n), Sd.Word.resize(n, 8n, w), FP.tag3_cursor(), False{})) : Vp.VP.is_zero3(_)
    Unit{}

def FP.cursor1_ne_ptr(+n: Nat, +w: Word(n)) ->
  {Sd.Word.low(3n, 61n, FP.pack_cursor1(n, w)) != Word.zero(3n) : Word(3n)}:
  h =>
    %Equal.trans(Word(3n), Word.zero(3n), Sd.Word.low(3n, 61n, FP.pack_cursor1(n, w)), FP.tag3_cursor(),
      Equal.sym(Word(3n), Sd.Word.low(3n, 61n, FP.pack_cursor1(n, w)), Word.zero(3n), h),
      FP.low3_pack_raw(Sd.Word.from_nat(4n, n), Sd.Word.resize(n, 8n, w), FP.tag3_cursor(), True{})) : Vp.VP.is_zero3(_)
    Unit{}

def FP.word_nonzero_of_lo3_ne(+v: Word(64n), hne: {Sd.Word.low(3n, 61n, v) != Word.zero(3n) : Word(3n)}) ->
  {Sd.Word.is_zero(64n, v) == False{} : Bool}:
  LP.LP.word_cmp_ne_false(64n, v, Word.zero(64n), heq =>
    hne(Equal.cong(Word(64n), Word(3n), w => Sd.Word.low(3n, 61n, w), v, Word.zero(64n), heq)))

def FP.nullary_nonzero(+lid: U32) -> {Sd.Word.is_zero(64n, FP.pack_nullary(lid)) == False{} : Bool}:
  FP.word_nonzero_of_lo3_ne(FP.pack_nullary(lid), FP.nullary_ne_ptr(lid))

def FP.word_nonzero(+n: Nat, +w: Word(n)) -> {Sd.Word.is_zero(64n, FP.pack_word(n, w)) == False{} : Bool}:
  FP.word_nonzero_of_lo3_ne(FP.pack_word(n, w), FP.word_ne_ptr(n, w))

def FP.cursor0_nonzero(+n: Nat, +w: Word(n)) -> {Sd.Word.is_zero(64n, FP.pack_cursor0(n, w)) == False{} : Bool}:
  FP.word_nonzero_of_lo3_ne(FP.pack_cursor0(n, w), FP.cursor0_ne_ptr(n, w))

def FP.cursor1_nonzero(+n: Nat, +w: Word(n)) -> {Sd.Word.is_zero(64n, FP.pack_cursor1(n, w)) == False{} : Bool}:
  FP.word_nonzero_of_lo3_ne(FP.pack_cursor1(n, w), FP.cursor1_ne_ptr(n, w))

# Runtime `rt_dec` compatibility: all 3 flat immediate tags (6, 2, 7) are 2-step no-ops!
def FP.rt_dec_nullary(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +lid: U32, +mem: List<&2, Word(8n)>
) -> {Sm.Sem.exec(~on_call, 2n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(FP.pack_nullary(lid)), mem)
      == Sm.Bir.Step.cont{RtDP.RtDP.init_regs(FP.pack_nullary(lid)), mem} : Sm.Bir.Step}:
  RtDP.RtDP.rt_dec_imm(~on_call, ef, FP.pack_nullary(lid), mem,
    LP.LP.word_and_7_nonzero(FP.pack_nullary(lid), FP.nullary_ne_ptr(lid)))

def FP.rt_dec_word(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +n: Nat, +w: Word(n), +mem: List<&2, Word(8n)>
) -> {Sm.Sem.exec(~on_call, 2n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(FP.pack_word(n, w)), mem)
      == Sm.Bir.Step.cont{RtDP.RtDP.init_regs(FP.pack_word(n, w)), mem} : Sm.Bir.Step}:
  RtDP.RtDP.rt_dec_imm(~on_call, ef, FP.pack_word(n, w), mem,
    LP.LP.word_and_7_nonzero(FP.pack_word(n, w), FP.word_ne_ptr(n, w)))

def FP.rt_dec_cursor0(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +n: Nat, +w: Word(n), +mem: List<&2, Word(8n)>
) -> {Sm.Sem.exec(~on_call, 2n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(FP.pack_cursor0(n, w)), mem)
      == Sm.Bir.Step.cont{RtDP.RtDP.init_regs(FP.pack_cursor0(n, w)), mem} : Sm.Bir.Step}:
  RtDP.RtDP.rt_dec_imm(~on_call, ef, FP.pack_cursor0(n, w), mem,
    LP.LP.word_and_7_nonzero(FP.pack_cursor0(n, w), FP.cursor0_ne_ptr(n, w)))

def FP.rt_dec_cursor1(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +n: Nat, +w: Word(n), +mem: List<&2, Word(8n)>
) -> {Sm.Sem.exec(~on_call, 2n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(FP.pack_cursor1(n, w)), mem)
      == Sm.Bir.Step.cont{RtDP.RtDP.init_regs(FP.pack_cursor1(n, w)), mem} : Sm.Bir.Step}:
  RtDP.RtDP.rt_dec_imm(~on_call, ef, FP.pack_cursor1(n, w), mem,
    LP.LP.word_and_7_nonzero(FP.pack_cursor1(n, w), FP.cursor1_ne_ptr(n, w)))

# --- Unboxed `Word(8)` Byte Bijection (`FP.pack_byte` <-> `FP.unpack_byte`) ---

# Exact correspondence with `Flat.emit_decode_bytes`:
#   `(((2048 | pad8(b)) << 3) | 2) == FP.pack_byte(b)` for ALL 256 bytes `b: Word(8n)`.
def FP.pack_byte_eq_bir(b: Word(8n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.or{},
     Sm.Sem.eval_op(Ir.Bir.Op.shl{},
       Sm.Sem.eval_op(Ir.Bir.Op.or{}, Lo.Lower.w64(2048), Sd.Word.pad(8n, 56n, b)),
       Lo.Lower.w64(3)),
     Lo.Lower.w64(2)) == FP.pack_byte(b) : Word(64n)}:
  match b:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      %Equal.sym(Bool, Bool.or(b0, False{}), b0, FP.bool_or_f(b0)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{Bool.or(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == FP.pack_byte(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(b1, False{}), b1, FP.bool_or_f(b1)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{Bool.or(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == FP.pack_byte(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(b2, False{}), b2, FP.bool_or_f(b2)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{Bool.or(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == FP.pack_byte(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(b3, False{}), b3, FP.bool_or_f(b3)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{Bool.or(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == FP.pack_byte(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(b4, False{}), b4, FP.bool_or_f(b4)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{Bool.or(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == FP.pack_byte(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(b5, False{}), b5, FP.bool_or_f(b5)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.or(b6, False{}), WCon{Bool.or(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == FP.pack_byte(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(b6, False{}), b6, FP.bool_or_f(b6)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{Bool.or(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == FP.pack_byte(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(b7, False{}), b7, FP.bool_or_f(b7)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{_, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == FP.pack_byte(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}) : Word(64n)}
      {==}

# `Flat.emit_encode_bytes` `is_u8` guard: `(FP.pack_byte(b) & 16775175) == 16386` for ALL 256 bytes!
def FP.pack_byte_is_u8(b: Word(8n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_byte(b), Lo.Lower.w64(16775175)) == Lo.Lower.w64(16386) : Word(64n)}:
  match b:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      %Equal.sym(Bool, Bool.and(b0, False{}), False{}, FP.bool_and_f(b0)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{_, WCon{Bool.and(b1, False{}), WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == Lo.Lower.w64(16386) : Word(64n)}
      %Equal.sym(Bool, Bool.and(b1, False{}), False{}, FP.bool_and_f(b1)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == Lo.Lower.w64(16386) : Word(64n)}
      %Equal.sym(Bool, Bool.and(b2, False{}), False{}, FP.bool_and_f(b2)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == Lo.Lower.w64(16386) : Word(64n)}
      %Equal.sym(Bool, Bool.and(b3, False{}), False{}, FP.bool_and_f(b3)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == Lo.Lower.w64(16386) : Word(64n)}
      %Equal.sym(Bool, Bool.and(b4, False{}), False{}, FP.bool_and_f(b4)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == Lo.Lower.w64(16386) : Word(64n)}
      %Equal.sym(Bool, Bool.and(b5, False{}), False{}, FP.bool_and_f(b5)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == Lo.Lower.w64(16386) : Word(64n)}
      %Equal.sym(Bool, Bool.and(b6, False{}), False{}, FP.bool_and_f(b6)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b7, False{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == Lo.Lower.w64(16386) : Word(64n)}
      %Equal.sym(Bool, Bool.and(b7, False{}), False{}, FP.bool_and_f(b7)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(49n)}}}}}}}}}}}}}}} == Lo.Lower.w64(16386) : Word(64n)}
      {==}

# Exact 64-bit byte extraction from `FP.pack_byte(b)`: `((FP.pack_byte(b) >> 3) & 255) == pad8(b)`!
def FP.unpack_pack_byte64(b: Word(8n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{},
     Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, FP.pack_byte(b), Lo.Lower.w64(3)),
     Lo.Lower.w64(255)) == Sd.Word.pad(8n, 56n, b) : Word(64n)}:
  match b:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      %Equal.sym(Bool, Bool.and(b0, True{}), b0, FP.bool_and_t(b0)) :
        {WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(56n)}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(b1, True{}), b1, FP.bool_and_t(b1)) :
        {WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(56n)}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(b2, True{}), b2, FP.bool_and_t(b2)) :
        {WCon{b0, WCon{b1, WCon{_, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(56n)}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(b3, True{}), b3, FP.bool_and_t(b3)) :
        {WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(56n)}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(b4, True{}), b4, FP.bool_and_t(b4)) :
        {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(56n)}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(b5, True{}), b5, FP.bool_and_t(b5)) :
        {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(56n)}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(b6, True{}), b6, FP.bool_and_t(b6)) :
        {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{Bool.and(b7, True{}), Word.zero(56n)}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(b7, True{}), b7, FP.bool_and_t(b7)) :
        {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{_, Word.zero(56n)}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(56n)}}}}}}}} : Word(64n)}
      {==}

# Left inverse of the 256-byte bijection: `FP.unpack_byte(FP.pack_byte(b)) == b` for ALL `b: Word(8n)`!
def FP.unpack_pack_byte(+b: Word(8n)) -> {FP.unpack_byte(FP.pack_byte(b)) == b : Word(8n)}:
  Equal.trans(Word(8n),
    FP.unpack_byte(FP.pack_byte(b)),
    Sd.Word.low(8n, 56n, Sd.Word.pad(8n, 56n, b)),
    b,
    Equal.cong(Word(64n), Word(8n), w => Sd.Word.low(8n, 56n, w),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, FP.pack_byte(b), Lo.Lower.w64(3)), Lo.Lower.w64(255)),
      Sd.Word.pad(8n, 56n, b), FP.unpack_pack_byte64(b)),
    Equal.trans(Word(8n), Sd.Word.low(8n, 56n, Sd.Word.pad(8n, 56n, b)),
      Sd.Word.low(8n, 56n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))), b,
      Equal.cong(Word(64n), Word(8n), w => Sd.Word.low(8n, 56n, w),
        Sd.Word.pad(8n, 56n, b), Sd.Word.cat(8n, 56n, b, Word.zero(56n)), LP.LP.pad_is_cat(8n, 56n, b)),
      LP.LP.low_cat(8n, 56n, b, Word.zero(56n))))

# Injectivity of `FP.pack_byte` on all 256 bytes!
def FP.pack_byte_inj(+b1: Word(8n), +b2: Word(8n), h: {FP.pack_byte(b1) == FP.pack_byte(b2) : Word(64n)}) ->
  {b1 == b2 : Word(8n)}:
  Equal.trans(Word(8n), b1, FP.unpack_byte(FP.pack_byte(b1)), b2,
    Equal.sym(Word(8n), FP.unpack_byte(FP.pack_byte(b1)), b1, FP.unpack_pack_byte(b1)),
    Equal.trans(Word(8n), FP.unpack_byte(FP.pack_byte(b1)), FP.unpack_byte(FP.pack_byte(b2)), b2,
      Equal.cong(Word(64n), Word(8n), w => FP.unpack_byte(w), FP.pack_byte(b1), FP.pack_byte(b2), h),
      FP.unpack_pack_byte(b2)))

def FP.word_head(n: Nat, w: Word(1n+n)) -> Bool:
  match w:
    case WCon{b, _}: b

def FP.word_tail(n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{_, t}: t

def FP.wcon_head_eq(+n: Nat, +a1: Bool, +t1: Word(n), +a2: Bool, +t2: Word(n),
  h: {WCon{a1, t1} == WCon{a2, t2} : Word(1n+n)}) -> {a1 == a2 : Bool}:
  Equal.cong(Word(1n+n), Bool, w => FP.word_head(n, w), WCon{a1, t1}, WCon{a2, t2}, h)

def FP.wcon_tail_eq(+n: Nat, +a1: Bool, +t1: Word(n), +a2: Bool, +t2: Word(n),
  h: {WCon{a1, t1} == WCon{a2, t2} : Word(1n+n)}) -> {t1 == t2 : Word(n)}:
  Equal.cong(Word(1n+n), Word(n), w => FP.word_tail(n, w), WCon{a1, t1}, WCon{a2, t2}, h)

# Right inverse of the 256-byte bijection: any 64-bit word passing `is_u8`
# with zero upper 40 bits equals `FP.pack_byte(FP.unpack_byte(v))`!
def FP.pack_unpack_byte(
  v: Word(64n),
  +hmask: {Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)) == Lo.Lower.w64(16386) : Word(64n)},
  +hhi: {Sd.Word.high(24n, 40n, v) == Word.zero(40n) : Word(40n)}
) -> {FP.pack_byte(FP.unpack_byte(v)) == v : Word(64n)}:
  match v:
    case WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7,
         WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15,
         WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, +hi}}}}}}}}}}}}}}}}}}}}}}}}:
      +b = {WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WNil{}}}}}}}}} : Word(8n)}
      +r0 = hmask
      +e0 = Equal.trans(Bool, v0, Bool.and(v0, True{}), False{}, Equal.sym(Bool, Bool.and(v0, True{}), v0, FP.bool_and_t(v0)),
              FP.wcon_head_eq(63n, Bool.and(v0, True{}), FP.word_tail(63n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175))), False{}, FP.word_tail(63n, Lo.Lower.w64(16386)), r0))
      +r1 = FP.wcon_tail_eq(63n, Bool.and(v0, True{}), FP.word_tail(63n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175))), False{}, FP.word_tail(63n, Lo.Lower.w64(16386)), r0)
      +e1 = Equal.trans(Bool, v1, Bool.and(v1, True{}), True{}, Equal.sym(Bool, Bool.and(v1, True{}), v1, FP.bool_and_t(v1)),
              FP.wcon_head_eq(62n, Bool.and(v1, True{}), FP.word_tail(62n, FP.word_tail(63n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)))), True{}, FP.word_tail(62n, FP.word_tail(63n, Lo.Lower.w64(16386))), r1))
      +r2 = FP.wcon_tail_eq(62n, Bool.and(v1, True{}), FP.word_tail(62n, FP.word_tail(63n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)))), True{}, FP.word_tail(62n, FP.word_tail(63n, Lo.Lower.w64(16386))), r1)
      +e2 = Equal.trans(Bool, v2, Bool.and(v2, True{}), False{}, Equal.sym(Bool, Bool.and(v2, True{}), v2, FP.bool_and_t(v2)),
              FP.wcon_head_eq(61n, Bool.and(v2, True{}), FP.word_tail(61n, FP.word_tail(62n, FP.word_tail(63n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175))))), False{}, FP.word_tail(61n, FP.word_tail(62n, FP.word_tail(63n, Lo.Lower.w64(16386)))), r2))
      +r11 = Equal.cong(Word(64n), Word(53n), w => Sd.Word.high(11n, 53n, w), Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)), Lo.Lower.w64(16386), hmask)
      +e11 = Equal.trans(Bool, v11, Bool.and(v11, True{}), False{}, Equal.sym(Bool, Bool.and(v11, True{}), v11, FP.bool_and_t(v11)),
               Equal.cong(Word(53n), Bool, w => FP.word_head(52n, w), Sd.Word.high(11n, 53n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175))), Sd.Word.high(11n, 53n, Lo.Lower.w64(16386)), r11))
      +r12 = Equal.cong(Word(53n), Word(52n), w => FP.word_tail(52n, w), Sd.Word.high(11n, 53n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175))), Sd.Word.high(11n, 53n, Lo.Lower.w64(16386)), r11)
      +e12 = Equal.trans(Bool, v12, Bool.and(v12, True{}), False{}, Equal.sym(Bool, Bool.and(v12, True{}), v12, FP.bool_and_t(v12)),
               Equal.cong(Word(52n), Bool, w => FP.word_head(51n, w), FP.word_tail(52n, Sd.Word.high(11n, 53n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)))), FP.word_tail(52n, Sd.Word.high(11n, 53n, Lo.Lower.w64(16386))), r12))
      +r13 = Equal.cong(Word(52n), Word(51n), w => FP.word_tail(51n, w), FP.word_tail(52n, Sd.Word.high(11n, 53n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)))), FP.word_tail(52n, Sd.Word.high(11n, 53n, Lo.Lower.w64(16386))), r12)
      +e13 = Equal.trans(Bool, v13, Bool.and(v13, True{}), False{}, Equal.sym(Bool, Bool.and(v13, True{}), v13, FP.bool_and_t(v13)),
               Equal.cong(Word(51n), Bool, w => FP.word_head(50n, w), FP.word_tail(51n, FP.word_tail(52n, Sd.Word.high(11n, 53n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175))))), FP.word_tail(51n, FP.word_tail(52n, Sd.Word.high(11n, 53n, Lo.Lower.w64(16386)))), r13))
      +r14 = Equal.cong(Word(51n), Word(50n), w => FP.word_tail(50n, w), FP.word_tail(51n, FP.word_tail(52n, Sd.Word.high(11n, 53n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175))))), FP.word_tail(51n, FP.word_tail(52n, Sd.Word.high(11n, 53n, Lo.Lower.w64(16386)))), r13)
      +e14 = Equal.trans(Bool, v14, Bool.and(v14, True{}), True{}, Equal.sym(Bool, Bool.and(v14, True{}), v14, FP.bool_and_t(v14)),
               Equal.cong(Word(50n), Bool, w => FP.word_head(49n, w), FP.word_tail(50n, FP.word_tail(51n, FP.word_tail(52n, Sd.Word.high(11n, 53n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)))))), FP.word_tail(50n, FP.word_tail(51n, FP.word_tail(52n, Sd.Word.high(11n, 53n, Lo.Lower.w64(16386))))), r14))
      +r15 = Equal.cong(Word(64n), Word(49n), w => Sd.Word.high(15n, 49n, w), Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)), Lo.Lower.w64(16386), hmask)
      +e15 = Equal.trans(Bool, v15, Bool.and(v15, True{}), False{}, Equal.sym(Bool, Bool.and(v15, True{}), v15, FP.bool_and_t(v15)),
               Equal.cong(Word(49n), Bool, w => FP.word_head(48n, w), Sd.Word.high(15n, 49n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175))), Sd.Word.high(15n, 49n, Lo.Lower.w64(16386)), r15))
      +e16 = Equal.trans(Bool, v16, Bool.and(v16, True{}), False{}, Equal.sym(Bool, Bool.and(v16, True{}), v16, FP.bool_and_t(v16)),
               Equal.cong(Word(64n), Bool, w => FP.word_head(47n, Sd.Word.high(16n, 48n, w)), Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)), Lo.Lower.w64(16386), hmask))
      +e17 = Equal.trans(Bool, v17, Bool.and(v17, True{}), False{}, Equal.sym(Bool, Bool.and(v17, True{}), v17, FP.bool_and_t(v17)),
               Equal.cong(Word(64n), Bool, w => FP.word_head(46n, Sd.Word.high(17n, 47n, w)), Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)), Lo.Lower.w64(16386), hmask))
      +e18 = Equal.trans(Bool, v18, Bool.and(v18, True{}), False{}, Equal.sym(Bool, Bool.and(v18, True{}), v18, FP.bool_and_t(v18)),
               Equal.cong(Word(64n), Bool, w => FP.word_head(45n, Sd.Word.high(18n, 46n, w)), Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)), Lo.Lower.w64(16386), hmask))
      +e19 = Equal.trans(Bool, v19, Bool.and(v19, True{}), False{}, Equal.sym(Bool, Bool.and(v19, True{}), v19, FP.bool_and_t(v19)),
               Equal.cong(Word(64n), Bool, w => FP.word_head(44n, Sd.Word.high(19n, 45n, w)), Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)), Lo.Lower.w64(16386), hmask))
      +e20 = Equal.trans(Bool, v20, Bool.and(v20, True{}), False{}, Equal.sym(Bool, Bool.and(v20, True{}), v20, FP.bool_and_t(v20)),
               Equal.cong(Word(64n), Bool, w => FP.word_head(43n, Sd.Word.high(20n, 44n, w)), Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)), Lo.Lower.w64(16386), hmask))
      +e21 = Equal.trans(Bool, v21, Bool.and(v21, True{}), False{}, Equal.sym(Bool, Bool.and(v21, True{}), v21, FP.bool_and_t(v21)),
               Equal.cong(Word(64n), Bool, w => FP.word_head(42n, Sd.Word.high(21n, 43n, w)), Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)), Lo.Lower.w64(16386), hmask))
      +e22 = Equal.trans(Bool, v22, Bool.and(v22, True{}), False{}, Equal.sym(Bool, Bool.and(v22, True{}), v22, FP.bool_and_t(v22)),
               Equal.cong(Word(64n), Bool, w => FP.word_head(41n, Sd.Word.high(22n, 42n, w)), Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)), Lo.Lower.w64(16386), hmask))
      +e23 = Equal.trans(Bool, v23, Bool.and(v23, True{}), False{}, Equal.sym(Bool, Bool.and(v23, True{}), v23, FP.bool_and_t(v23)),
               Equal.cong(Word(64n), Bool, w => FP.word_head(40n, Sd.Word.high(23n, 41n, w)), Sm.Sem.eval_op(Ir.Bir.Op.and{}, v, Lo.Lower.w64(16775175)), Lo.Lower.w64(16386), hmask))
      +ev : {v == FP.pack_byte(b) : Word(64n)} =
        (%Equal.sym(Bool, v0, False{}, e0) : {WCon{_, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v1, True{}, e1) : {WCon{False{}, WCon{_, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v2, False{}, e2) : {WCon{False{}, WCon{True{}, WCon{_, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v11, False{}, e11) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{_, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v12, False{}, e12) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{_, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v13, False{}, e13) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{_, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v14, True{}, e14) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v15, False{}, e15) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{_, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v16, False{}, e16) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{_, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v17, False{}, e17) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{_, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v18, False{}, e18) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v19, False{}, e19) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{v20, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v20, False{}, e20) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{v21, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v21, False{}, e21) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{v22, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v22, False{}, e22) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{v23, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Bool, v23, False{}, e23) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, hi}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         %Equal.sym(Word(40n), hi, Word.zero(40n), hhi) : {WCon{False{}, WCon{True{}, WCon{False{}, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}}}}}}}}}}}}}}}}}} == FP.pack_byte(b) : Word(64n)};
         {==})
      Equal.trans(Word(64n), FP.pack_byte(FP.unpack_byte(v)), FP.pack_byte(FP.unpack_byte(FP.pack_byte(b))), v,
        Equal.cong(Word(64n), Word(64n), w => FP.pack_byte(FP.unpack_byte(w)), v, FP.pack_byte(b), ev),
        Equal.trans(Word(64n), FP.pack_byte(FP.unpack_byte(FP.pack_byte(b))), FP.pack_byte(b), v,
          Equal.cong(Word(8n), Word(64n), x => FP.pack_byte(x), FP.unpack_byte(FP.pack_byte(b)), b, FP.unpack_pack_byte(b)),
          Equal.sym(Word(64n), v, FP.pack_byte(b), ev)))

# --- Flat Constructor Header (`flags = 18`, `arity = k + 1`, `1 <= k <= 7`) ---

def FP.pad_iter(k: Nat, rw: Word(32n)) -> Word(Nat.add(k, 32n)):
  match k:
    case 0n: rw
    case 1n+(+p): Word.shr.pad(Nat.add(p, 32n), FP.pad_iter(p, rw))

def FP.resize_self(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{b, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{b, r}, Sd.Word.resize(p, p, t), t, FP.resize_self(p, t))

def FP.shr_pad_resize_comm(+k: Nat, +rw: Word(32n)) ->
  {Word.shr.pad(Nat.add(k, 32n), Sd.Word.resize(32n, Nat.add(k, 32n), rw))
    == Sd.Word.resize(32n, Nat.add(1n+k, 32n), rw) : Word(Nat.add(1n+k, 32n))}:
  %BSp.BSp.nat_add_comm(32n, k) :
    {Word.shr.pad(_, Sd.Word.resize(32n, _, rw)) == Sd.Word.resize(32n, 1n+_, rw) : Word(1n+_)}
  WEP.WEP.shr_pad_resize_ge(32n, k, rw)

def FP.pad_iter_eq(k: Nat, +rw: Word(32n)) ->
  {FP.pad_iter(k, rw) == Sd.Word.resize(32n, Nat.add(k, 32n), rw) : Word(Nat.add(k, 32n))}:
  match k:
    case 0n:
      Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, rw), rw, FP.resize_self(32n, rw))
    case 1n+(+p):
      Equal.trans(Word(Nat.add(1n+p, 32n)),
        Word.shr.pad(Nat.add(p, 32n), FP.pad_iter(p, rw)),
        Word.shr.pad(Nat.add(p, 32n), Sd.Word.resize(32n, Nat.add(p, 32n), rw)),
        Sd.Word.resize(32n, Nat.add(1n+p, 32n), rw),
        Equal.cong(Word(Nat.add(p, 32n)), Word(Nat.add(1n+p, 32n)),
          x => Word.shr.pad(Nat.add(p, 32n), x),
          FP.pad_iter(p, rw), Sd.Word.resize(32n, Nat.add(p, 32n), rw), FP.pad_iter_eq(p, rw)),
        FP.shr_pad_resize_comm(p, rw))

def FP.shr32_cat(lw: Word(32n), +rw: Word(32n)) ->
  {Sm.Sem.shr_n(32n, Sd.Word.cat(32n, 32n, lw, rw)) == Sd.Word.cat(32n, 32n, rw, Word.zero(32n)) : Word(64n)}:
  match lw:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_,
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_,
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_,
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Equal.trans(Word(64n), FP.pad_iter(32n, rw), Sd.Word.resize(32n, 64n, rw), Sd.Word.cat(32n, 32n, rw, Word.zero(32n)),
        FP.pad_iter_eq(32n, rw),
        Equal.trans(Word(64n), Sd.Word.resize(32n, 64n, rw), Sd.Word.pad(32n, 32n, rw), Sd.Word.cat(32n, 32n, rw, Word.zero(32n)),
          WEP.WEP.resize_to_pad(32n, 32n, rw), LP.LP.pad_is_cat(32n, 32n, rw)))

def FP.shr32_node_header.of(lo: U32, rc: U32) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Vl.Node.header.of(lo, rc), Lo.Lower.w64(32))
    == Lo.Lower.w64(rc) : Word(64n)}:
  match lo rc:
    case U32{lw} U32{rw}:
      FP.shr32_cat(lw, rw)

def FP.shr32_node_header(rc: U32, kind: Vl.NodeKind, flags: U32, arity: U32) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Vl.Node.header(rc, kind, flags, arity), Lo.Lower.w64(32))
    == Lo.Lower.w64(rc) : Word(64n)}:
  FP.shr32_node_header.of(U32.or(U32.or(U32.shln(Vl.NodeKind.code(kind), 24n), U32.shln(flags, 16n)), arity), rc)

def FP.ctor_header_rc(arity: U32) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Fl.Flat.ctor_header(arity), Lo.Lower.w64(32)) == Lo.Lower.w64(1) : Word(64n)}:
  FP.shr32_node_header(1, Vl.NodeKind.tup{}, Fl.Flat.flag.flat_ctor(), arity)

def FP.ctor_header_lo_eq.of(lo: U32, rc: U32) ->
  {Sd.Word.low(32n, 32n, Vl.Node.header.of(lo, rc)) == LP.LP.u32_word(lo) : Word(32n)}:
  match lo rc:
    case U32{lw} U32{rw}:
      LP.LP.low_cat(32n, 32n, lw, rw)

def FP.ctor_header_lo_eq(rc: U32, arity: U32) ->
  {Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, Fl.Flat.flag.flat_ctor(), arity))
    == LP.LP.u32_word(Fl.Flat.ctor_lo(arity)) : Word(32n)}:
  FP.ctor_header_lo_eq.of(Fl.Flat.ctor_lo(arity), rc)

# `low16(ctor_lo(arity)) == arity` and `kind(ctor_lo(arity)) == 0 == NodeKind.tup`
# for every valid flat constructor arity `1..8` (compatible with `Runtime/impl.bend`
# `rt_alloc` size-classes 1..8 and iterative cascading `rt_dec`!).
def FP.is_flat_arity(+arity: U32) -> Bool:
  U32.is_le(2, arity) && U32.is_le(arity, 8)

def FP.u32_lo16_zero_hi(a: U32) -> Data:
  match a:
    case U32{w}:
      {Sd.Word.high(16n, 16n, w) == Word.zero(16n) : Word(16n)}

def FP.ctor_lo_and_65535.lo(lo: Word(16n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sd.Word.pad(32n, 32n, LP.LP.u32_word(Fl.Flat.ctor_lo(U32{Sd.Word.cat(16n, 16n, lo, Word.zero(16n))}))), Lo.Lower.w64(65535))
    == Lo.Lower.w64(U32{Sd.Word.cat(16n, 16n, lo, Word.zero(16n))}) : Word(64n)}:
  match lo:
    case WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7,
         WCon{+x8, WCon{+x9, WCon{+x10, WCon{+x11, WCon{+x12, WCon{+x13, WCon{+x14, WCon{+x15, WNil{}}}}}}}}}}}}}}}}}:
      %Equal.sym(Bool, Bool.and(x0, True{}), x0, FP.bool_and_t(x0)) :
        {WCon{_, WCon{Bool.and(x1, True{}), WCon{Bool.and(x2, True{}), WCon{Bool.and(x3, True{}), WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}), WCon{Bool.and(x8, True{}), WCon{Bool.and(x9, True{}), WCon{Bool.and(x10, True{}), WCon{Bool.and(x11, True{}), WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x1, True{}), x1, FP.bool_and_t(x1)) :
        {WCon{x0, WCon{_, WCon{Bool.and(x2, True{}), WCon{Bool.and(x3, True{}), WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}), WCon{Bool.and(x8, True{}), WCon{Bool.and(x9, True{}), WCon{Bool.and(x10, True{}), WCon{Bool.and(x11, True{}), WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x2, True{}), x2, FP.bool_and_t(x2)) :
        {WCon{x0, WCon{x1, WCon{_, WCon{Bool.and(x3, True{}), WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}), WCon{Bool.and(x8, True{}), WCon{Bool.and(x9, True{}), WCon{Bool.and(x10, True{}), WCon{Bool.and(x11, True{}), WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x3, True{}), x3, FP.bool_and_t(x3)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{_, WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}), WCon{Bool.and(x8, True{}), WCon{Bool.and(x9, True{}), WCon{Bool.and(x10, True{}), WCon{Bool.and(x11, True{}), WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x4, True{}), x4, FP.bool_and_t(x4)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{_, WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}), WCon{Bool.and(x8, True{}), WCon{Bool.and(x9, True{}), WCon{Bool.and(x10, True{}), WCon{Bool.and(x11, True{}), WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x5, True{}), x5, FP.bool_and_t(x5)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{_, WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}), WCon{Bool.and(x8, True{}), WCon{Bool.and(x9, True{}), WCon{Bool.and(x10, True{}), WCon{Bool.and(x11, True{}), WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x6, True{}), x6, FP.bool_and_t(x6)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{_, WCon{Bool.and(x7, True{}), WCon{Bool.and(x8, True{}), WCon{Bool.and(x9, True{}), WCon{Bool.and(x10, True{}), WCon{Bool.and(x11, True{}), WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x7, True{}), x7, FP.bool_and_t(x7)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{_, WCon{Bool.and(x8, True{}), WCon{Bool.and(x9, True{}), WCon{Bool.and(x10, True{}), WCon{Bool.and(x11, True{}), WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x8, True{}), x8, FP.bool_and_t(x8)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{_, WCon{Bool.and(x9, True{}), WCon{Bool.and(x10, True{}), WCon{Bool.and(x11, True{}), WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x9, True{}), x9, FP.bool_and_t(x9)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{_, WCon{Bool.and(x10, True{}), WCon{Bool.and(x11, True{}), WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x10, True{}), x10, FP.bool_and_t(x10)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{_, WCon{Bool.and(x11, True{}), WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x11, True{}), x11, FP.bool_and_t(x11)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{_, WCon{Bool.and(x12, True{}), WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x12, True{}), x12, FP.bool_and_t(x12)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{_, WCon{Bool.and(x13, True{}), WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x13, True{}), x13, FP.bool_and_t(x13)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{_, WCon{Bool.and(x14, True{}), WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x14, True{}), x14, FP.bool_and_t(x14)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{_, WCon{Bool.and(x15, True{}), Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x15, True{}), x15, FP.bool_and_t(x15)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{_, Word.zero(48n)}}}}}}}}}}}}}}}} == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, Word.zero(48n)}}}}}}}}}}}}}}}} : Word(64n)}
      {==}

def FP.ctor_lo_and_65535(a: U32, ha: FP.u32_lo16_zero_hi(a)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sd.Word.pad(32n, 32n, LP.LP.u32_word(Fl.Flat.ctor_lo(a))), Lo.Lower.w64(65535))
    == Lo.Lower.w64(a) : Word(64n)}:
  match a:
    case U32{+w}:
      +lo = Sd.Word.low(16n, 16n, w)
      +ew = Equal.trans(Word(32n), w, Sd.Word.cat(16n, 16n, lo, Sd.Word.high(16n, 16n, w)), Sd.Word.cat(16n, 16n, lo, Word.zero(16n)),
              Equal.sym(Word(32n), Sd.Word.cat(16n, 16n, lo, Sd.Word.high(16n, 16n, w)), w, WEP.WEP.word_split_cat(16n, 16n, w)),
              Equal.cong(Word(16n), Word(32n), h => Sd.Word.cat(16n, 16n, lo, h), Sd.Word.high(16n, 16n, w), Word.zero(16n), ha))
      %Equal.sym(Word(32n), w, Sd.Word.cat(16n, 16n, lo, Word.zero(16n)), ew) :
        {Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sd.Word.pad(32n, 32n, LP.LP.u32_word(Fl.Flat.ctor_lo(U32{_}))), Lo.Lower.w64(65535))
          == Lo.Lower.w64(U32{_}) : Word(64n)}
      FP.ctor_lo_and_65535.lo(lo)

def FP.ctor_lo_kind.lo(lo: Word(16n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, LP.LP.u32_word(Fl.Flat.ctor_lo(U32{Sd.Word.cat(16n, 16n, lo, Word.zero(16n))}))), Lo.Lower.w64(24))
    == Word.zero(64n) : Word(64n)}:
  match lo:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_,
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}:
      {==}

def FP.ctor_lo_kind(a: U32, ha: FP.u32_lo16_zero_hi(a)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, LP.LP.u32_word(Fl.Flat.ctor_lo(a))), Lo.Lower.w64(24))
    == Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{})) : Word(64n)}:
  match a:
    case U32{+w}:
      +lo = Sd.Word.low(16n, 16n, w)
      +ew = Equal.trans(Word(32n), w, Sd.Word.cat(16n, 16n, lo, Sd.Word.high(16n, 16n, w)), Sd.Word.cat(16n, 16n, lo, Word.zero(16n)),
              Equal.sym(Word(32n), Sd.Word.cat(16n, 16n, lo, Sd.Word.high(16n, 16n, w)), w, WEP.WEP.word_split_cat(16n, 16n, w)),
              Equal.cong(Word(16n), Word(32n), h => Sd.Word.cat(16n, 16n, lo, h), Sd.Word.high(16n, 16n, w), Word.zero(16n), ha))
      %Equal.sym(Word(32n), w, Sd.Word.cat(16n, 16n, lo, Word.zero(16n)), ew) :
        {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, LP.LP.u32_word(Fl.Flat.ctor_lo(U32{_}))), Lo.Lower.w64(24))
          == Word.zero(64n) : Word(64n)}
      FP.ctor_lo_kind.lo(lo)

# Flat constructor compatibility with untouched `Runtime/impl.bend` `rt_dec`:
#   - `kind == 0 == NodeKind.tup`, so `rt_dec` scans fields `0..arity-1`
#   - `low16 == arity`, so `rt_dec` pushes dead shell to free-list `64 + ((arity - 1) << 3)`
#   - `rc == 1`, so unique flat nodes are reclaimed directly
#   - field 0 (`ImmLab(lid)`) has `(v & 7) == 1 != 0`, so `rt_dec` skips it as immediate!
def FP.flat_ctor_rt_dec_compat(+arity: U32, +lid: U32, +ha: FP.u32_lo16_zero_hi(arity)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Fl.Flat.ctor_header(arity), Lo.Lower.w64(32)) == Lo.Lower.w64(1) : Word(64n)}
  & {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Fl.Flat.ctor_header(arity))), Lo.Lower.w64(24))
      == Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{})) : Word(64n)}
  & {Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Fl.Flat.ctor_header(arity))), Lo.Lower.w64(65535))
      == Lo.Lower.w64(arity) : Word(64n)}
  & {Sd.Word.low(3n, 61n, Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())) != Word.zero(3n) : Word(3n)}:
  +elo = FP.ctor_header_lo_eq(1, arity)
  (FP.ctor_header_rc(arity),
   (Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Fl.Flat.ctor_header(arity))), Lo.Lower.w64(24)),
      Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, LP.LP.u32_word(Fl.Flat.ctor_lo(arity))), Lo.Lower.w64(24)),
      Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{})),
      Equal.cong(Word(32n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, w), Lo.Lower.w64(24)),
        Sd.Word.low(32n, 32n, Fl.Flat.ctor_header(arity)), LP.LP.u32_word(Fl.Flat.ctor_lo(arity)), elo),
      FP.ctor_lo_kind(arity, ha)),
    (Equal.trans(Word(64n),
       Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Fl.Flat.ctor_header(arity))), Lo.Lower.w64(65535)),
       Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sd.Word.pad(32n, 32n, LP.LP.u32_word(Fl.Flat.ctor_lo(arity))), Lo.Lower.w64(65535)),
       Lo.Lower.w64(arity),
       Equal.cong(Word(32n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sd.Word.pad(32n, 32n, w), Lo.Lower.w64(65535)),
         Sd.Word.low(32n, 32n, Fl.Flat.ctor_header(arity)), LP.LP.u32_word(Fl.Flat.ctor_lo(arity)), elo),
       FP.ctor_lo_and_65535(arity, ha)),
     Vp.VP.imm_lab_ne_ptr(Lo.Lower.w64(lid)))))

# ==============================================================================
# 1. Flat Value Relation `FP.ValRel` & Multi-Arity `FP.HeapRC` Invariant
# ==============================================================================

type FP.RelMode is Data:
  FP.RelMode.val{v64: Word(64n)}
  FP.RelMode.fields{ptr: Word(64n), off: U32, count: Nat}

type FP.Or5<A: Data, B: Data, C: Data, D: Data, E: Data> is Data:
  FP.Or5.tup{x: A}
  FP.Or5.nul{x: B}
  FP.Or5.word{x: C}
  FP.Or5.cur{x: D}
  FP.Or5.flat{x: E}

def FP.Or2(A: Data, B: Data) -> Data:
  BSp.BSp.Or2<A, B>

# Unified flat value representation relation (structurally recursive on `t`):
# Covers:
#   - `Lab{k}`: tag 1 `ImmLab(id)`
#   - `Rfl{}`:  tag 3 `ImmSpec(rfl)`
#   - `Tup{q, a, b}` in ANY of 5 flat/legacy forms:
#       1. Legacy heap `Tup` (tag 0, arity 2, `flags = tup_flags(q)`, any `rc: U32`)
#       2. Zero-alloc nullary ctor (tag 6 `ImmNullary(id)` -> `Program.ctor(k, [])`)
#       3. Zero-alloc unboxed `Word(1..8)` (tag 2 `ImmInt` -> `Program.word(1+p, w)`)
#       4. Zero-alloc `WCon` cursor (tag 7, bit 20 = 0/1 -> nested `WCon` field spine)
#       5. Flat `k`-field heap ctor (`1 <= k <= 7`, `flags = 18`, `arity = 1+k`,
#          `[p+0] = hdr`, `[p+8] = ImmLab(id)`, `[p+16..16+8*(k-1)] = fields`)
def FP.ValRel.go(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, m: FP.RelMode) -> Data:
  match t m:
    case Bk.Term.Lab{k} FP.RelMode.val{+v64}:
      LP.LP.Exists2(U32, id =>
        LP.LP.And2({Lo.Lower.lookup_name(labs, k) == Some{id} : Maybe<&2, U32>},
                   {v64 == Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) : Word(64n)}))
    case Bk.Term.Rfl{} FP.RelMode.val{+v64}:
      {v64 == Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()) : Word(64n)}
    case Bk.Term.Tup{q, a, b} FP.RelMode.val{+v64}:
      FP.Or5<
        # Form 1: Legacy heap Tup (arity 2, any rc: U32)
        LP.LP.Exists2(U32, rc =>
          LP.LP.And2({Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
          LP.LP.And2({Sd.Word.is_zero(64n, v64) == False{} : Bool},
          LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
          LP.LP.And2(FP.ValRel.go(labs, mem, a, FP.RelMode.val{Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8))}),
                     FP.ValRel.go(labs, mem, b, FP.RelMode.val{Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16))}))))))
        ,
        # Form 2: Zero-alloc nullary constructor (tag 6 `ImmNullary`)
        LP.LP.And2({q == Bk.Quan.Q1{} : Bk.Quan},
        LP.LP.Exists2(List<&2, Word(8n)>, k =>
        LP.LP.Exists2(U32, id =>
          LP.LP.And2({a == Bk.Term.Lab{k} : Bk.Term},
          LP.LP.And2({b == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
          LP.LP.And2({Lo.Lower.lookup_name(labs, k) == Some{id} : Maybe<&2, U32>},
                     {v64 == FP.pack_nullary(id) : Word(64n)}))))))
        ,
        # Form 3: Zero-alloc unboxed `Word(1..8)` (tag 2 `ImmInt`)
        LP.LP.And2({q == Bk.Quan.Q1{} : Bk.Quan},
        LP.LP.Exists2(Nat, p =>
        LP.LP.And2({Nat.is_lt(p, 8n) == True{} : Bool},
        LP.LP.Exists2(Word(1n+p), w =>
          LP.LP.And2({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Pg.Program.word(1n+p, w) : Bk.Term},
                     {v64 == FP.pack_word(1n+p, w) : Word(64n)})))))
        ,
        # Form 4: Zero-alloc `WCon` field-spine cursor (tag 7, bit 20 = 0 or 1)
        LP.LP.And2({q == Bk.Quan.Q1{} : Bk.Quan},
        LP.LP.Exists2(Nat, p =>
        LP.LP.And2({Nat.is_lt(p, 8n) == True{} : Bool},
        LP.LP.Exists2(Bool, bit =>
        LP.LP.Exists2(Word(p), tail =>
          FP.Or2(
            LP.LP.And2({a == Pg.Program.bit(bit) : Bk.Term},
            LP.LP.And2({b == Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, tail), Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term},
                       {v64 == FP.pack_cursor0(1n+p, WCon{bit, tail}) : Word(64n)})),
            LP.LP.And2({a == Pg.Program.word(p, tail) : Bk.Term},
            LP.LP.And2({b == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
                       {v64 == FP.pack_cursor1(1n+p, WCon{bit, tail}) : Word(64n)}))))))))
        ,
        # Form 5: Flat multi-field heap constructor (`1 <= k <= 7`, `flags = 18`, `arity = 1+k`)
        LP.LP.And2({q == Bk.Quan.Q1{} : Bk.Quan},
        LP.LP.Exists2(List<&2, Word(8n)>, k =>
        LP.LP.Exists2(U32, id =>
        LP.LP.Exists2(Nat, fcnt =>
        LP.LP.Exists2(U32, rc =>
          LP.LP.And2({Nat.is_lt(0n, fcnt) == True{} : Bool},
          LP.LP.And2({Nat.is_le(fcnt, 7n) == True{} : Bool},
          LP.LP.And2({a == Bk.Term.Lab{k} : Bk.Term},
          LP.LP.And2({Lo.Lower.lookup_name(labs, k) == Some{id} : Maybe<&2, U32>},
          LP.LP.And2({Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
          LP.LP.And2({Sd.Word.is_zero(64n, v64) == False{} : Bool},
          LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, Fl.Flat.flag.flat_ctor(), U32.add(1, U32.from_nat(fcnt))) : Word(64n)},
          LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) : Word(64n)},
                     FP.ValRel.go(labs, mem, b, FP.RelMode.fields{v64, 16, fcnt}))))))))))))))>
    case Bk.Term.Lab{u} FP.RelMode.fields{_, _, 0n}:
      {u == Pg.Program.name.unit() : List<&2, Word(8n)>}
    case Bk.Term.Tup{q, f, rest} FP.RelMode.fields{+ptr, +off, 1n+rest_n}:
      LP.LP.And2({q == Bk.Quan.Q1{} : Bk.Quan},
      LP.LP.And2(
        FP.ValRel.go(labs, mem, f, FP.RelMode.val{Sm.Sem.load64(mem, Sm.Sem.addr32(ptr, off))}),
        FP.ValRel.go(labs, mem, rest, FP.RelMode.fields{ptr, U32.add(off, 8), rest_n})))
    case _ _:
      Empty

def FP.ValRel(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v64: Word(64n), t: Bk.Term) -> Data:
  FP.ValRel.go(labs, mem, t, FP.RelMode.val{v64})

def FP.FieldsRel(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +ptr: Word(64n), +off: U32, count: Nat, t: Bk.Term) -> Data:
  FP.ValRel.go(labs, mem, t, FP.RelMode.fields{ptr, off, count})

# Smart constructors for all 6 flat value forms
def FP.val_rel_nullary(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +k: List<&2, Word(8n)>, +id: U32,
  hl: {Lo.Lower.lookup_name(labs, k) == Some{id} : Maybe<&2, U32>}
) -> FP.ValRel(labs, mem, FP.pack_nullary(id), Pg.Program.ctor(k, [])):
  FP.Or5.nul{({==}, (k, (id, ({==}, ({==}, (hl, {==}))))))}

def FP.val_rel_word(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +p: Nat, +hp: {Nat.is_lt(p, 8n) == True{} : Bool}, w: Word(1n+p)
) -> FP.ValRel(labs, mem, FP.pack_word(1n+p, w), Pg.Program.word(1n+p, w)):
  match w:
    case WCon{b, t}:
      FP.Or5.word{({==}, (p, (hp, (WCon{b, t}, ({==}, {==})))))}

def FP.val_rel_byte(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, b: Word(8n)
) -> FP.ValRel(labs, mem, FP.pack_byte(b), Pg.Program.word(8n, b)):
  FP.val_rel_word(labs, mem, 7n, {==}, b)

def FP.val_rel_cursor0(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +p: Nat, +hp: {Nat.is_lt(p, 8n) == True{} : Bool}, +bit: Bool, +tail: Word(p)
) -> FP.ValRel(labs, mem, FP.pack_cursor0(1n+p, WCon{bit, tail}),
       Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, tail), Bk.Term.Lab{Pg.Program.name.unit()}}}):
  FP.Or5.cur{({==}, (p, (hp, (bit, (tail, BSp.BSp.Or2.inl{({==}, ({==}, {==}))})))))}

def FP.val_rel_cursor1(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +p: Nat, +hp: {Nat.is_lt(p, 8n) == True{} : Bool}, +bit: Bool, +tail: Word(p)
) -> FP.ValRel(labs, mem, FP.pack_cursor1(1n+p, WCon{bit, tail}),
       Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, tail), Bk.Term.Lab{Pg.Program.name.unit()}}):
  FP.Or5.cur{({==}, (p, (hp, (bit, (tail, BSp.BSp.Or2.inr{({==}, ({==}, {==}))})))))}

def FP.val_rel_flat_ctor(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +v64: Word(64n), +k: List<&2, Word(8n)>, +id: U32, +fcnt: Nat, +rc: U32, +fields_t: Bk.Term,
  hgt0: {Nat.is_lt(0n, fcnt) == True{} : Bool},
  hle7: {Nat.is_le(fcnt, 7n) == True{} : Bool},
  hl: {Lo.Lower.lookup_name(labs, k) == Some{id} : Maybe<&2, U32>},
  halign: {Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
  hnn: {Sd.Word.is_zero(64n, v64) == False{} : Bool},
  hhdr: {Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, Fl.Flat.flag.flat_ctor(), U32.add(1, U32.from_nat(fcnt))) : Word(64n)},
  htag: {Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) : Word(64n)},
  hfs: FP.FieldsRel(labs, mem, v64, 16, fcnt, fields_t)
) -> FP.ValRel(labs, mem, v64, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, fields_t}):
  FP.Or5.flat{({==}, (k, (id, (fcnt, (rc, (hgt0, (hle7, ({==}, (hl, (halign, (hnn, (hhdr, (htag, hfs)))))))))))))}

# Embedding: every `LP.ValRel` satisfies `FP.ValRel`!
def FP.lp_to_flat_val_rel(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  rel: LP.LP.ValRel(labs, mem, v64, t)
) -> FP.ValRel(labs, mem, v64, t):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{q, a, b}:
      (+rc, (_, (hal, (hnn, (hhdr, (ra, rb)))))) = rel
      FP.Or5.tup{(rc, (hal, (hnn, (hhdr,
        (FP.lp_to_flat_val_rel(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), ra),
         FP.lp_to_flat_val_rel(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), rb))))))}
    case Bk.Term.Var{_}: rel
    case Bk.Term.Ref{_}: rel
    case Bk.Term.Ann{_, _}: rel
    case Bk.Term.Let{_, _, _}: rel
    case Bk.Term.Typ{_}: rel
    case Bk.Term.Min{_, _}: rel
    case Bk.Term.All{_, _, _}: rel
    case Bk.Term.Lam{_, _}: rel
    case Bk.Term.App{_, _, _}: rel
    case Bk.Term.Sig{_, _, _}: rel
    case Bk.Term.Prj{_}: rel
    case Bk.Term.Enu{_}: rel
    case Bk.Term.Mat{_, _, _}: rel
    case Bk.Term.Efq{}: rel
    case Bk.Term.Eql{_, _, _}: rel
    case Bk.Term.Rwt{_, _, _}: rel

# `Program.bit(b)` and `Program.word(n, w)` are always `El.Term.is_data == True`!
def FP.program_bit_is_data(b: Bool) -> {El.Term.is_data(Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def FP.program_word_is_data(n: Nat, w: Word(n)) -> {El.Term.is_data(Pg.Program.word(n, w)) == True{} : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{+b, +t}:
      +hb = FP.program_bit_is_data(b)
      +ht = FP.program_word_is_data(p, t)
      %Equal.sym(Bool, El.Term.is_data(Pg.Program.bit(b)), True{}, hb) :
        {Bool.and(_, Bool.and(El.Term.is_data(Pg.Program.word(p, t)), True{})) == True{} : Bool}
      %Equal.sym(Bool, El.Term.is_data(Pg.Program.word(p, t)), True{}, ht) :
        {Bool.and(True{}, Bool.and(_, True{})) == True{} : Bool}
      {==}

def FP.val_rel_go_is_data.cur(
  +a: Bk.Term, +b: Bk.Term, +p: Nat, +bit: Bool, +tail: Word(p), +v64: Word(64n),
  cur: FP.Or2(
    LP.LP.And2({a == Pg.Program.bit(bit) : Bk.Term},
    LP.LP.And2({b == Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, tail), Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term},
               {v64 == FP.pack_cursor0(1n+p, WCon{bit, tail}) : Word(64n)})),
    LP.LP.And2({a == Pg.Program.word(p, tail) : Bk.Term},
    LP.LP.And2({b == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
               {v64 == FP.pack_cursor1(1n+p, WCon{bit, tail}) : Word(64n)})))
) -> {El.Term.is_data(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == True{} : Bool}:
  match cur:
    case BSp.BSp.Or2.inl{c0}:
      (ha, (hb, _)) = c0
      %Equal.sym(Bk.Term, a, Pg.Program.bit(bit), ha) : {El.Term.is_data(Bk.Term.Tup{Bk.Quan.Q1{}, _, b}) == True{} : Bool}
      %Equal.sym(Bk.Term, b, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, tail), Bk.Term.Lab{Pg.Program.name.unit()}}, hb) :
        {El.Term.is_data(Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), _}) == True{} : Bool}
      VBP.VBP.and_intro(El.Term.is_data(Pg.Program.bit(bit)),
        El.Term.is_data(Pg.Program.word(p, tail)) && True{},
        FP.program_bit_is_data(bit),
        VBP.VBP.and_intro(El.Term.is_data(Pg.Program.word(p, tail)), True{},
          FP.program_word_is_data(p, tail), {==}))
    case BSp.BSp.Or2.inr{c1}:
      (ha, (hb, _)) = c1
      %Equal.sym(Bk.Term, a, Pg.Program.word(p, tail), ha) : {El.Term.is_data(Bk.Term.Tup{Bk.Quan.Q1{}, _, b}) == True{} : Bool}
      %Equal.sym(Bk.Term, b, Bk.Term.Lab{Pg.Program.name.unit()}, hb) :
        {El.Term.is_data(Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, tail), _}) == True{} : Bool}
      VBP.VBP.and_intro(El.Term.is_data(Pg.Program.word(p, tail)), True{},
        FP.program_word_is_data(p, tail), {==})

# Every term represented by `FP.ValRel` (or `FP.FieldsRel`) is Data (`El.Term.is_data(t) == True`)!
def FP.val_rel_go_is_data(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, m: FP.RelMode,
  rel: FP.ValRel.go(labs, mem, t, m)
) -> {El.Term.is_data(t) == True{} : Bool}:
  match t m:
    case Bk.Term.Lab{_} FP.RelMode.val{_}: {==}
    case Bk.Term.Rfl{} FP.RelMode.val{_}: {==}
    case Bk.Term.Lab{_} FP.RelMode.fields{_, _, 0n}: {==}
    case Bk.Term.Tup{q, f, rest} FP.RelMode.fields{+ptr, +off, 1n+rn}:
      (hq, (rf, rr)) = rel
      %Equal.sym(Bk.Quan, q, Bk.Quan.Q1{}, hq) : {El.Term.is_data(Bk.Term.Tup{_, f, rest}) == True{} : Bool}
      +hf = FP.val_rel_go_is_data(labs, mem, f, FP.RelMode.val{Sm.Sem.load64(mem, Sm.Sem.addr32(ptr, off))}, rf)
      +hr = FP.val_rel_go_is_data(labs, mem, rest, FP.RelMode.fields{ptr, U32.add(off, 8), rn}, rr)
      VBP.VBP.and_intro(El.Term.is_data(f), El.Term.is_data(rest), hf, hr)
    case Bk.Term.Tup{q, +a, +b} FP.RelMode.val{+v64}:
      match rel:
        case FP.Or5.tup{r1}:
          (_, (_, (_, (_, (ra, rb))))) = r1
          +ha = FP.val_rel_go_is_data(labs, mem, a, FP.RelMode.val{Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8))}, ra)
          +hb = FP.val_rel_go_is_data(labs, mem, b, FP.RelMode.val{Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16))}, rb)
          %Equal.sym(Bool, El.Term.is_data(a), True{}, ha) :
            {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Term.is_data(b)) == True{} : Bool}
          %Equal.sym(Bool, El.Term.is_data(b), True{}, hb) :
            {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), True{}), _) == True{} : Bool}
          %Equal.sym(Bool, Bool.or(Bool.not(El.Quan.live(q)), True{}), True{}, LP.LP.bool_or_t(Bool.not(El.Quan.live(q)))) :
            {Bool.and(_, True{}) == True{} : Bool}
          {==}
        case FP.Or5.nul{r2}:
          (hq, (+k, (_, (ha, (hb, _))))) = r2
          %Equal.sym(Bk.Quan, q, Bk.Quan.Q1{}, hq) : {El.Term.is_data(Bk.Term.Tup{_, a, b}) == True{} : Bool}
          %Equal.sym(Bk.Term, a, Bk.Term.Lab{k}, ha) : {El.Term.is_data(Bk.Term.Tup{Bk.Quan.Q1{}, _, b}) == True{} : Bool}
          %Equal.sym(Bk.Term, b, Bk.Term.Lab{Pg.Program.name.unit()}, hb) : {El.Term.is_data(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, _}) == True{} : Bool}
          {==}
        case FP.Or5.word{r3}:
          (hq, (+p, (_, (+w, (ht, _))))) = r3
          %Equal.sym(Bk.Quan, q, Bk.Quan.Q1{}, hq) : {El.Term.is_data(Bk.Term.Tup{_, a, b}) == True{} : Bool}
          %Equal.sym(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Pg.Program.word(1n+p, w), ht) : {El.Term.is_data(_) == True{} : Bool}
          FP.program_word_is_data(1n+p, w)
        case FP.Or5.cur{r4}:
          (hq, (+p, (_, (+bit, (+tail, cur))))) = r4
          %Equal.sym(Bk.Quan, q, Bk.Quan.Q1{}, hq) : {El.Term.is_data(Bk.Term.Tup{_, a, b}) == True{} : Bool}
          FP.val_rel_go_is_data.cur(a, b, p, bit, tail, v64, cur)
        case FP.Or5.flat{r5}:
          (hq, (+k, (_, (+fcnt, (_, (_, (_, (ha, (_, (_, (_, (_, (_, rfs))))))))))))) = r5
          %Equal.sym(Bk.Quan, q, Bk.Quan.Q1{}, hq) : {El.Term.is_data(Bk.Term.Tup{_, a, b}) == True{} : Bool}
          %Equal.sym(Bk.Term, a, Bk.Term.Lab{k}, ha) : {El.Term.is_data(Bk.Term.Tup{Bk.Quan.Q1{}, _, b}) == True{} : Bool}
          FP.val_rel_go_is_data(labs, mem, b, FP.RelMode.fields{v64, 16, fcnt}, rfs)
    case Bk.Term.Tup{_, _, _} FP.RelMode.fields{_, _, 0n}: Empty.absurd({El.Term.is_data(t) == True{} : Bool}, rel)
    case Bk.Term.Lab{_} FP.RelMode.fields{_, _, 1n+_}: Empty.absurd({El.Term.is_data(t) == True{} : Bool}, rel)
    case Bk.Term.Rfl{} FP.RelMode.fields{_, _, _}: Empty.absurd({El.Term.is_data(t) == True{} : Bool}, rel)
    case Bk.Term.Var{_} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Ref{_} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Ann{_, _} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Let{_, _, _} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Typ{_} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Min{_, _} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.All{_, _, _} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Lam{_, _} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.App{_, _, _} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Sig{_, _, _} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Prj{_} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Enu{_} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Mat{_, _, _} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Efq{} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Eql{_, _, _} _: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Rwt{_, _, _} _: Empty.absurd({False{} == True{} : Bool}, rel)

def FP.val_rel_is_data(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +t: Bk.Term, +v64: Word(64n),
  rel: FP.ValRel(labs, mem, v64, t)) -> {El.Term.is_data(t) == True{} : Bool}:
  FP.val_rel_go_is_data(labs, mem, t, FP.RelMode.val{v64}, rel)

def FP.val_rel_nonzero.cur(
  +a: Bk.Term, +b: Bk.Term, +p: Nat, +bit: Bool, +tail: Word(p), +v64: Word(64n),
  cur: FP.Or2(
    LP.LP.And2({a == Pg.Program.bit(bit) : Bk.Term},
    LP.LP.And2({b == Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, tail), Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term},
               {v64 == FP.pack_cursor0(1n+p, WCon{bit, tail}) : Word(64n)})),
    LP.LP.And2({a == Pg.Program.word(p, tail) : Bk.Term},
    LP.LP.And2({b == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
               {v64 == FP.pack_cursor1(1n+p, WCon{bit, tail}) : Word(64n)})))
) -> {Sd.Word.is_zero(64n, v64) == False{} : Bool}:
  match cur:
    case BSp.BSp.Or2.inl{c0}:
      (_, (_, hv)) = c0
      %Equal.sym(Word(64n), v64, FP.pack_cursor0(1n+p, WCon{bit, tail}), hv) : {Sd.Word.is_zero(64n, _) == False{} : Bool}
      FP.cursor0_nonzero(1n+p, WCon{bit, tail})
    case BSp.BSp.Or2.inr{c1}:
      (_, (_, hv)) = c1
      %Equal.sym(Word(64n), v64, FP.pack_cursor1(1n+p, WCon{bit, tail}), hv) : {Sd.Word.is_zero(64n, _) == False{} : Bool}
      FP.cursor1_nonzero(1n+p, WCon{bit, tail})

# Every 64-bit word satisfying `FP.ValRel` is NON-ZERO (so callee return `0`
# unambiguously signals a halted Wasm callee in `Flat.emit_call.self` & `entry_wrapper`!).
def FP.val_rel_nonzero(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  rel: FP.ValRel(labs, mem, v64, t)) -> {Sd.Word.is_zero(64n, v64) == False{} : Bool}:
  match t:
    case Bk.Term.Lab{name}:
      BSp.BSp.val_rel_nonzero(labs, mem, Bk.Term.Lab{name}, v64, rel)
    case Bk.Term.Rfl{}:
      %Equal.sym(Word(64n), v64, Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), rel) :
        {Sd.Word.is_zero(64n, _) == False{} : Bool}
      {==}
    case Bk.Term.Tup{q, +a, +b}:
      match rel:
        case FP.Or5.tup{r1}:
          (_, (_, (hnn, _))) = r1
          hnn
        case FP.Or5.nul{r2}:
          (_, (_, (+id, (_, (_, (_, hv)))))) = r2
          %Equal.sym(Word(64n), v64, FP.pack_nullary(id), hv) : {Sd.Word.is_zero(64n, _) == False{} : Bool}
          FP.nullary_nonzero(id)
        case FP.Or5.word{r3}:
          (_, (+p, (_, (+w, (_, hv))))) = r3
          %Equal.sym(Word(64n), v64, FP.pack_word(1n+p, w), hv) : {Sd.Word.is_zero(64n, _) == False{} : Bool}
          FP.word_nonzero(1n+p, w)
        case FP.Or5.cur{r4}:
          (_, (+p, (_, (+bit, (+tail, cur))))) = r4
          FP.val_rel_nonzero.cur(a, b, p, bit, tail, v64, cur)
        case FP.Or5.flat{r5}:
          (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (hnn, _))))))))))) = r5
          hnn
    case Bk.Term.Var{_}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Ref{_}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Ann{_, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Let{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Typ{_}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Min{_, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.All{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Lam{_, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.App{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Sig{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Prj{_}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Enu{_}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Mat{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Efq{}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Eql{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)
    case Bk.Term.Rwt{_, _, _}: Empty.absurd({Sd.Word.is_zero(64n, v64) == False{} : Bool}, rel)

# Multi-arity Perceus reuse token invariant (arities 2..8):
# Either `reuse_v == 0` (no pending shell), or an 8-byte aligned non-null unique
# (`rc == 1`, `kind == tup`) heap shell of arity `a` in `2..8` with header low16 = `a`.
def FP.ReuseToken(+mem: List<&2, Word(8n)>, +reuse_v: Word(64n)) -> Data:
  BSp.BSp.Or2<
    {reuse_v == Word.zero(64n) : Word(64n)},
    LP.LP.Exists2(U32, arity =>
      LP.LP.And2({FP.is_flat_arity(arity) == True{} : Bool},
      LP.LP.And2({Sd.Word.low(3n, 61n, reuse_v) == Word.zero(3n) : Word(3n)},
      LP.LP.And2({Sd.Word.is_zero(64n, reuse_v) == False{} : Bool},
      LP.LP.And2({Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load64(mem, Sm.Sem.addr32(reuse_v, 0)), Lo.Lower.w64(32)) == Lo.Lower.w64(1) : Word(64n)},
                 {Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(reuse_v, 0)), Lo.Lower.w64(65535)) == Lo.Lower.w64(arity) : Word(64n)})))))>

# Byte size of a heap node of arity `a` (header 8 B + `8 * a` field bytes)
def FP.node_bytes(arity: Nat) -> Nat:
  Nat.add(8n, Nat.mul(8n, arity))

# Free-list head slot address in page 0 for arity `a` (`1 <= a <= 8`): `64 + ((a - 1) << 3)`
def FP.fl_slot_addr(arity: U32) -> Word(64n):
  Sm.Sem.eval_op(Ir.Bir.Op.add{},
    Lo.Lower.w64(64),
    Sm.Sem.eval_op(Ir.Bir.Op.shl{},
      Sm.Sem.eval_op(Ir.Bir.Op.sub{}, Lo.Lower.w64(arity), Lo.Lower.w64(1)),
      Lo.Lower.w64(3)))

# Flat live-heap-bytes / Perceus RC invariant next to `FP.ValRel`:
#   - `reuse_v` satisfies `FP.ReuseToken(mem, reuse_v)`
#   - When `reuse_v != 0` with arity `a`, `FP.node_bytes(U32.to_nat(a)) <= live_bytes`
def FP.HeapRC(+mem: List<&2, Word(8n)>, +live_bytes: Nat, +reuse_v: Word(64n)) -> Data:
  BSp.BSp.Or2<
    {reuse_v == Word.zero(64n) : Word(64n)},
    LP.LP.Exists2(U32, arity =>
      LP.LP.And2({FP.is_flat_arity(arity) == True{} : Bool},
      LP.LP.And2({Sd.Word.low(3n, 61n, reuse_v) == Word.zero(3n) : Word(3n)},
      LP.LP.And2({Sd.Word.is_zero(64n, reuse_v) == False{} : Bool},
      LP.LP.And2({Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load64(mem, Sm.Sem.addr32(reuse_v, 0)), Lo.Lower.w64(32)) == Lo.Lower.w64(1) : Word(64n)},
      LP.LP.And2({Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(reuse_v, 0)), Lo.Lower.w64(65535)) == Lo.Lower.w64(arity) : Word(64n)},
                 {Nat.is_le(FP.node_bytes(U32.to_nat(arity)), live_bytes) == True{} : Bool}))))))>

def FP.heap_rc_empty(+mem: List<&2, Word(8n)>, +live_bytes: Nat) -> FP.HeapRC(mem, live_bytes, Word.zero(64n)):
  BSp.BSp.Or2.inl{{==}}


# ==============================================================================
# 2. Flat Lowering Simulation (`FP.*`)
# ==============================================================================

# --- 2.0 Execution, Bitwise, Register, & Memory Helpers ---

def FP.out_stmt(o: Lo.LowerOut) -> Ir.Bir.Stmt:
  match o:
    case Lo.LowerOut{_, s, _, _, _}: s

def FP.exec_to_cast(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +s: Ir.Bir.Stmt, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r1: Sm.Bir.Step, +r2: Sm.Bir.Step,
  h: BSp.BSp.ExecTo(~on_call, s, regs, mem, r1),
  heq: {r1 == r2 : Sm.Bir.Step}
) -> BSp.BSp.ExecTo(~on_call, s, regs, mem, r2):
  (+f, hf) = h
  (f, Equal.trans(Sm.Bir.Step, Sm.Sem.exec(~on_call, f, s, regs, mem), r1, r2, hf, heq))

def FP.exec_to_cont_seq(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  +regs2: List<&2, Word(64n)>, +mem2: List<&2, Word(8n)>,
  ea: BSp.BSp.ExecTo(~on_call, a, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  eb: BSp.BSp.ExecTo(~on_call, b, regs1, mem1, Sm.Bir.Step.cont{regs2, mem2})
) -> BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{a, b}, regs, mem, Sm.Bir.Step.cont{regs2, mem2}):
  BSp.BSp.exec_to_seq(~on_call, a, b, regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs2, mem2}, {==}, ea, eb)

def FP.is_nonzero_of_zero_false(+w: Word(64n), h: {Sd.Word.is_zero(64n, w) == False{} : Bool}) ->
  {Sm.Sem.is_nonzero(w) == True{} : Bool}:
  %Equal.sym(Bool, Sd.Word.is_zero(64n, w), False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def FP.eval_eq_refl(+w: Word(64n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.eq{}, w, w) == Lo.Lower.w64(1) : Word(64n)}:
  %Equal.sym(Cmp, Word.cmp(64n, w, w), EQ{}, VBP.VBP.word_cmp_refl(64n, w)) :
    {Sm.Sem.w64_bool(Cmp.is_eq(_)) == Lo.Lower.w64(1) : Word(64n)}
  {==}

def FP.eval_eq_ne(+w1: Word(64n), +w2: Word(64n), hne: {w1 != w2 : Word(64n)}) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.eq{}, w1, w2) == Word.zero(64n) : Word(64n)}:
  %Equal.sym(Bool, Cmp.is_eq(Word.cmp(64n, w1, w2)), False{}, LP.LP.word_cmp_ne_false(64n, w1, w2, hne)) :
    {Sm.Sem.w64_bool(_) == Word.zero(64n) : Word(64n)}
  {==}

def FP.eval_ne_nonzero(+w: Word(64n), h: {Sd.Word.is_zero(64n, w) == False{} : Bool}) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.ne{}, w, Word.zero(64n)) == Lo.Lower.w64(1) : Word(64n)}:
  %Equal.sym(Bool, Sd.Word.is_zero(64n, w), False{}, h) :
    {Sm.Sem.w64_bool(Bool.not(_)) == Lo.Lower.w64(1) : Word(64n)}
  {==}

def FP.eval_and_7_eq_lo3(w: Word(64n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{}, w, Lo.Lower.w64(7))
    == Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, w), Word.zero(61n)) : Word(64n)}:
  match w:
    case WCon{+b0, WCon{+b1, WCon{+b2, +r}}}:
      %Equal.sym(Bool, Bool.and(b0, True{}), b0, FP.bool_and_t(b0)) :
        {WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), Word.and(61n, r, Word.zero(61n))}}}
          == WCon{b0, WCon{b1, WCon{b2, Word.zero(61n)}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(b1, True{}), b1, FP.bool_and_t(b1)) :
        {WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), Word.and(61n, r, Word.zero(61n))}}}
          == WCon{b0, WCon{b1, WCon{b2, Word.zero(61n)}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(b2, True{}), b2, FP.bool_and_t(b2)) :
        {WCon{b0, WCon{b1, WCon{_, Word.and(61n, r, Word.zero(61n))}}}
          == WCon{b0, WCon{b1, WCon{b2, Word.zero(61n)}}} : Word(64n)}
      %Equal.sym(Word(61n), Word.and(61n, r, Word.zero(61n)), Word.zero(61n), FP.word_and_zero_r(61n, r)) :
        {WCon{b0, WCon{b1, WCon{b2, _}}} == WCon{b0, WCon{b1, WCon{b2, Word.zero(61n)}}} : Word(64n)}
      {==}

def FP.word_or_zero_r(n: Nat, w: Word(n)) -> {Word.or(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{+b, +t}:
      %Equal.sym(Bool, Bool.or(b, False{}), b, FP.bool_or_f(b)) :
        {WCon{_, Word.or(p, t, Word.zero(p))} == WCon{b, t} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), r => WCon{b, r}, Word.or(p, t, Word.zero(p)), t, FP.word_or_zero_r(p, t))

def FP.mask_tag_or_hi(+hi: Word(61n)) ->
  {Word.or(61n, Word.and(61n, hi, Bp.BirP.word_ones(61n)), Word.zero(61n)) == hi : Word(61n)}:
  Equal.trans(Word(61n),
    Word.or(61n, Word.and(61n, hi, Bp.BirP.word_ones(61n)), Word.zero(61n)),
    Word.and(61n, hi, Bp.BirP.word_ones(61n)),
    hi,
    FP.word_or_zero_r(61n, Word.and(61n, hi, Bp.BirP.word_ones(61n))),
    Bp.BirP.word_and_ones(61n, hi))

def FP.eval_mask_tag_or(t1: Word(3n), t2: Word(3n), +hi: Word(61n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.or{},
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sd.Word.cat(3n, 61n, t1, hi), Ir.Bir.u64(4294967288, 4294967295)),
    Sd.Word.cat(3n, 61n, t2, Word.zero(61n)))
    == Sd.Word.cat(3n, 61n, t2, hi) : Word(64n)}:
  match t1 t2:
    case WCon{+a0, WCon{+a1, WCon{+a2, WNil{}}}} WCon{+c0, WCon{+c1, WCon{+c2, WNil{}}}}:
      %Equal.sym(Bool, Bool.and(a0, False{}), False{}, FP.bool_and_f(a0)) :
        {WCon{Bool.or(_, c0), WCon{Bool.or(Bool.and(a1, False{}), c1), WCon{Bool.or(Bool.and(a2, False{}), c2),
          Word.or(61n, Word.and(61n, hi, Bp.BirP.word_ones(61n)), Word.zero(61n))}}}
          == WCon{c0, WCon{c1, WCon{c2, hi}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(a1, False{}), False{}, FP.bool_and_f(a1)) :
        {WCon{c0, WCon{Bool.or(_, c1), WCon{Bool.or(Bool.and(a2, False{}), c2),
          Word.or(61n, Word.and(61n, hi, Bp.BirP.word_ones(61n)), Word.zero(61n))}}}
          == WCon{c0, WCon{c1, WCon{c2, hi}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(a2, False{}), False{}, FP.bool_and_f(a2)) :
        {WCon{c0, WCon{c1, WCon{Bool.or(_, c2),
          Word.or(61n, Word.and(61n, hi, Bp.BirP.word_ones(61n)), Word.zero(61n))}}}
          == WCon{c0, WCon{c1, WCon{c2, hi}}} : Word(64n)}
      Equal.cong(Word(61n), Word(64n), r => WCon{c0, WCon{c1, WCon{c2, r}}},
        Word.or(61n, Word.and(61n, hi, Bp.BirP.word_ones(61n)), Word.zero(61n)), hi, FP.mask_tag_or_hi(hi))

def FP.pack_imm_shl3(+t0: Bool, +t1: Bool, +t2: Bool, +pay: Word(64n)) ->
  {Word.or(64n, Word.shl(64n, Word.shl(64n, Word.shl(64n, pay))), WCon{t0, WCon{t1, WCon{t2, Word.zero(61n)}}})
    == WCon{t0, WCon{t1, WCon{t2, Sd.Word.high(3n, 61n, Word.shl(64n, Word.shl(64n, Word.shl(64n, pay))))}}} : Word(64n)}:
  +sh = Word.shl(64n, Word.shl(64n, Word.shl(64n, pay)))
  +hi = Sd.Word.high(3n, 61n, sh)
  +esh = Equal.trans(Word(64n), sh, Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, sh), hi), Sd.Word.cat(3n, 61n, Word.zero(3n), hi),
           Equal.sym(Word(64n), Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, sh), hi), sh, WEP.WEP.word_split_cat(3n, 61n, sh)),
           Equal.cong(Word(3n), Word(64n), lo => Sd.Word.cat(3n, 61n, lo, hi),
             Sd.Word.low(3n, 61n, sh), Word.zero(3n), Vp.VP.shl3_lo3(61n, pay)))
  Equal.trans(Word(64n),
    Word.or(64n, sh, WCon{t0, WCon{t1, WCon{t2, Word.zero(61n)}}}),
    Word.or(64n, WCon{False{}, WCon{False{}, WCon{False{}, hi}}}, WCon{t0, WCon{t1, WCon{t2, Word.zero(61n)}}}),
    WCon{t0, WCon{t1, WCon{t2, hi}}},
    Equal.cong(Word(64n), Word(64n), x => Word.or(64n, x, WCon{t0, WCon{t1, WCon{t2, Word.zero(61n)}}}),
      sh, WCon{False{}, WCon{False{}, WCon{False{}, hi}}}, esh),
    Equal.cong(Word(61n), Word(64n), r => WCon{t0, WCon{t1, WCon{t2, r}}},
      Word.or(61n, hi, Word.zero(61n)), hi, FP.word_or_zero_r(61n, hi)))

# `(ImmNullary(lid) & ~7) | 1 == ImmLab(lid)`!
def FP.nullary_to_imm_lab(+lid: U32) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.or{},
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_nullary(lid), Ir.Bir.u64(4294967288, 4294967295)),
    Lo.Lower.w64(1))
    == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)}:
  +pay = Lo.Lower.w64(lid)
  +hi = Sd.Word.high(3n, 61n, Word.shl(64n, Word.shl(64n, Word.shl(64n, pay))))
  +en = FP.pack_imm_shl3(False{}, True{}, True{}, pay)
  +el = FP.pack_imm_shl3(True{}, False{}, False{}, pay)
  Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.or{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_nullary(lid), Ir.Bir.u64(4294967288, 4294967295)), Lo.Lower.w64(1)),
    Sm.Sem.eval_op(Ir.Bir.Op.or{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sd.Word.cat(3n, 61n, FP.tag3_nullary(), hi), Ir.Bir.u64(4294967288, 4294967295)), Lo.Lower.w64(1)),
    Vl.Val.pack_imm(pay, Vl.Val.tag.lab()),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.or{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Ir.Bir.u64(4294967288, 4294967295)), Lo.Lower.w64(1)),
      FP.pack_nullary(lid), Sd.Word.cat(3n, 61n, FP.tag3_nullary(), hi), en),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.or{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sd.Word.cat(3n, 61n, FP.tag3_nullary(), hi), Ir.Bir.u64(4294967288, 4294967295)), Lo.Lower.w64(1)),
      Sd.Word.cat(3n, 61n, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}, hi),
      Vl.Val.pack_imm(pay, Vl.Val.tag.lab()),
      FP.eval_mask_tag_or(FP.tag3_nullary(), WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}, hi),
      Equal.sym(Word(64n), Vl.Val.pack_imm(pay, Vl.Val.tag.lab()),
        Sd.Word.cat(3n, 61n, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}, hi), el)))

# `(pack_word(n, w) & ~7) | 7 == pack_cursor0(n, w)`!
def FP.word_to_cursor0(+n: Nat, +w: Word(n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.or{},
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_word(n, w), Ir.Bir.u64(4294967288, 4294967295)),
    Lo.Lower.w64(7))
    == FP.pack_cursor0(n, w) : Word(64n)}:
  FP.eval_mask_tag_or(FP.tag3_int(), FP.tag3_cursor(),
    Sd.Word.cat(8n, 53n, Sd.Word.resize(n, 8n, w),
      Sd.Word.cat(4n, 49n, Sd.Word.from_nat(4n, n),
        Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{False{}, Word.zero(43n)}))))

# --- 2.1 `Flat.emit_free_reuse_shell` ---

# When `reuse_r == 0`, `Flat.emit_free_reuse_shell` is an exact no-op.
def FP.free_reuse_shell_zero(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +reuse_r: Nat, +slot_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hz: {Sm.Sem.reg_get(regs, reuse_r) == Word.zero(64n) : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_free_reuse_shell(reuse_r, slot_r), regs, mem,
       Sm.Bir.Step.cont{regs, mem}):
  +hc = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
          Sm.Sem.reg_get(regs, reuse_r), Word.zero(64n), hz)
  BSp.BSp.exec_to_if_false(~on_call,
    Ir.Bir.Expr.get{reuse_r},
    Ir.Bir.do([
      Ir.Bir.Stmt.set{slot_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.const64{Lo.Lower.w64(64)},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.sub{},
            Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{reuse_r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(65535)}},
            Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{reuse_r}, 8, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{slot_r}, 0}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{slot_r}, 0, Ir.Bir.Expr.get{reuse_r}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
    ]),
    Ir.Bir.Stmt.nop{},
    regs, mem, Sm.Bir.Step.cont{regs, mem}, hc,
    BSp.BSp.exec_to_nop(~on_call, regs, mem))

# When `reuse_r == ptr != 0` with header arity `arity` in `2..8`,
# `Flat.emit_free_reuse_shell` pushes `ptr` onto `mem[64 + ((arity - 1) << 3)]`,
# clears `reuse_r = 0`, and reclaims `FP.node_bytes(arity)` under `FP.HeapRC`!
def FP.free_reuse_shell_nonzero(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +reuse_r: Nat, +slot_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr: Word(64n), +arity: U32, +live_bytes: Nat,
  +hne_reg: {Nat.is_eq(slot_r, reuse_r) == False{} : Bool},
  +hr: {Sm.Sem.reg_get(regs, reuse_r) == ptr : Word(64n)},
  hnn: {Sd.Word.is_zero(64n, ptr) == False{} : Bool},
  har: {Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(ptr, 0)), Lo.Lower.w64(65535)) == Lo.Lower.w64(arity) : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_free_reuse_shell(reuse_r, slot_r), regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
    LP.LP.And2({Sm.Sem.reg_get(regs2, reuse_r) == Word.zero(64n) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, slot_r) == FP.fl_slot_addr(arity) : Word(64n)},
    LP.LP.And2({mem2 == Sm.Sem.store64(
                          Sm.Sem.store64(mem, Sm.Sem.addr32(ptr, 8), Sm.Sem.load64(mem, Sm.Sem.addr32(FP.fl_slot_addr(arity), 0))),
                          Sm.Sem.addr32(FP.fl_slot_addr(arity), 0), ptr) : List<&2, Word(8n)>},
               FP.HeapRC(mem2, Nat.sub(live_bytes, FP.node_bytes(U32.to_nat(arity))), Sm.Sem.reg_get(regs2, reuse_r)))))))):
  +slot = FP.fl_slot_addr(arity)
  +slot_e = {Ir.Bir.Expr.op{Ir.Bir.Op.add{},
    Ir.Bir.Expr.const64{Lo.Lower.w64(64)},
    Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.sub{},
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{reuse_r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(65535)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}} : Ir.Bir.Expr}
  +eslot = Equal.trans(Word(64n),
    Sm.Sem.eval_expr(slot_e, regs, mem),
    Sm.Sem.eval_op(Ir.Bir.Op.add{}, Lo.Lower.w64(64),
      Sm.Sem.eval_op(Ir.Bir.Op.shl{},
        Sm.Sem.eval_op(Ir.Bir.Op.sub{},
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(ptr, 0)), Lo.Lower.w64(65535)),
          Lo.Lower.w64(1)), Lo.Lower.w64(3))),
    slot,
    Equal.cong(Word(64n), Word(64n), p =>
      Sm.Sem.eval_op(Ir.Bir.Op.add{}, Lo.Lower.w64(64),
        Sm.Sem.eval_op(Ir.Bir.Op.shl{},
          Sm.Sem.eval_op(Ir.Bir.Op.sub{},
            Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)),
            Lo.Lower.w64(1)), Lo.Lower.w64(3))),
      Sm.Sem.reg_get(regs, reuse_r), ptr, hr),
    Equal.cong(Word(64n), Word(64n), a =>
      Sm.Sem.eval_op(Ir.Bir.Op.add{}, Lo.Lower.w64(64),
        Sm.Sem.eval_op(Ir.Bir.Op.shl{},
          Sm.Sem.eval_op(Ir.Bir.Op.sub{}, a, Lo.Lower.w64(1)), Lo.Lower.w64(3))),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(ptr, 0)), Lo.Lower.w64(65535)),
      Lo.Lower.w64(arity), har))
  +regs1 = Sm.Sem.reg_set(regs, slot_r, slot)
  +regs2 = Sm.Sem.reg_set(regs1, reuse_r, Word.zero(64n))
  +mem1 = Sm.Sem.store64(mem, Sm.Sem.addr32(ptr, 8), Sm.Sem.load64(mem, Sm.Sem.addr32(slot, 0)))
  +mem2 = Sm.Sem.store64(mem1, Sm.Sem.addr32(slot, 0), ptr)
  +hr1_reuse = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, reuse_r), Sm.Sem.reg_get(regs, reuse_r), ptr,
    Bp.BirP.reg_get_set_other(regs, slot_r, reuse_r, slot)(hne_reg), hr)
  +hr1_slot = Bp.BirP.reg_get_set_same(regs, slot_r, slot)
  +hr2_reuse = Bp.BirP.reg_get_set_same(regs1, reuse_r, Word.zero(64n))
  +hr2_slot = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, slot_r), Sm.Sem.reg_get(regs1, slot_r), slot,
    Bp.BirP.reg_get_set_other(regs1, reuse_r, slot_r, Word.zero(64n))(BSp.BSp.nat_ne_sym(slot_r, reuse_r, hne_reg)),
    hr1_slot)
  +s1 = {Ir.Bir.Stmt.set{slot_r, slot_e} : Ir.Bir.Stmt}
  +s2 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{reuse_r}, 8, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{slot_r}, 0}} : Ir.Bir.Stmt}
  +s3 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{slot_r}, 0, Ir.Bir.Expr.get{reuse_r}} : Ir.Bir.Stmt}
  +s4 = {Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}} : Ir.Bir.Stmt}
  +e1 = FP.exec_to_cast(~on_call, s1, regs, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, slot_r, Sm.Sem.eval_expr(slot_e, regs, mem)), mem},
          Sm.Bir.Step.cont{regs1, mem},
          BSp.BSp.exec_to_set(~on_call, slot_r, slot_e, regs, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, slot_r, v), mem},
            Sm.Sem.eval_expr(slot_e, regs, mem), slot, eslot))
  +em1 = Equal.trans(List<&2, Word(8n)>,
    Sm.Sem.store64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, reuse_r), 8),
      Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, slot_r), 0))),
    Sm.Sem.store64(mem, Sm.Sem.addr32(ptr, 8), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, slot_r), 0))),
    mem1,
    Equal.cong(Word(64n), List<&2, Word(8n)>, p =>
      Sm.Sem.store64(mem, Sm.Sem.addr32(p, 8), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, slot_r), 0))),
      Sm.Sem.reg_get(regs1, reuse_r), ptr, hr1_reuse),
    Equal.cong(Word(64n), List<&2, Word(8n)>, sl =>
      Sm.Sem.store64(mem, Sm.Sem.addr32(ptr, 8), Sm.Sem.load64(mem, Sm.Sem.addr32(sl, 0))),
      Sm.Sem.reg_get(regs1, slot_r), slot, hr1_slot))
  +e2 = FP.exec_to_cast(~on_call, s2, regs1, mem,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, reuse_r), 8),
            Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, slot_r), 0)))},
          Sm.Bir.Step.cont{regs1, mem1},
          BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{reuse_r}, 8, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{slot_r}, 0}, regs1, mem),
          Equal.cong(List<&2, Word(8n)>, Sm.Bir.Step, m => Sm.Bir.Step.cont{regs1, m},
            Sm.Sem.store64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, reuse_r), 8),
              Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, slot_r), 0))),
            mem1, em1))
  +em2 = Equal.trans(List<&2, Word(8n)>,
    Sm.Sem.store64(mem1, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, slot_r), 0), Sm.Sem.reg_get(regs1, reuse_r)),
    Sm.Sem.store64(mem1, Sm.Sem.addr32(slot, 0), Sm.Sem.reg_get(regs1, reuse_r)),
    mem2,
    Equal.cong(Word(64n), List<&2, Word(8n)>, sl =>
      Sm.Sem.store64(mem1, Sm.Sem.addr32(sl, 0), Sm.Sem.reg_get(regs1, reuse_r)),
      Sm.Sem.reg_get(regs1, slot_r), slot, hr1_slot),
    Equal.cong(Word(64n), List<&2, Word(8n)>, p => Sm.Sem.store64(mem1, Sm.Sem.addr32(slot, 0), p),
      Sm.Sem.reg_get(regs1, reuse_r), ptr, hr1_reuse))
  +e3 = FP.exec_to_cast(~on_call, s3, regs1, mem1,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(mem1, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, slot_r), 0), Sm.Sem.reg_get(regs1, reuse_r))},
          Sm.Bir.Step.cont{regs1, mem2},
          BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{slot_r}, 0, Ir.Bir.Expr.get{reuse_r}, regs1, mem1),
          Equal.cong(List<&2, Word(8n)>, Sm.Bir.Step, m => Sm.Bir.Step.cont{regs1, m},
            Sm.Sem.store64(mem1, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, slot_r), 0), Sm.Sem.reg_get(regs1, reuse_r)),
            mem2, em2))
  +e4 = BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}, regs1, mem2)
  +ebody = FP.exec_to_cont_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, Ir.Bir.Stmt.seq{s3, s4}},
             regs, mem, regs1, mem, regs2, mem2, e1,
             FP.exec_to_cont_seq(~on_call, s2, Ir.Bir.Stmt.seq{s3, s4},
               regs1, mem, regs1, mem1, regs2, mem2, e2,
               FP.exec_to_cont_seq(~on_call, s3, s4, regs1, mem1, regs1, mem2, regs2, mem2, e3, e4)))
  +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, reuse_r)), Sm.Sem.is_nonzero(ptr), True{},
             Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, reuse_r), ptr, hr),
             FP.is_nonzero_of_zero_false(ptr, hnn))
  +efull = BSp.BSp.exec_to_if_true(~on_call,
             Ir.Bir.Expr.get{reuse_r}, Ir.Bir.do([s1, s2, s3, s4]), Ir.Bir.Stmt.nop{},
             regs, mem, Sm.Bir.Step.cont{regs2, mem2}, hcond, ebody)
  (regs2, (mem2, (efull, (hr2_reuse, (hr2_slot, ({==}, BSp.BSp.Or2.inl{hr2_reuse}))))))

# No double-free: executing `Flat.emit_free_reuse_shell` twice consecutively is
# identical to executing it once!
def FP.free_reuse_shell_no_double_free.of(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +reuse_r: Nat, +slot_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr: Word(64n), +arity: U32, +live_bytes: Nat,
  w: LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
     LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
       LP.LP.And2(BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_free_reuse_shell(reuse_r, slot_r), regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
       LP.LP.And2({Sm.Sem.reg_get(regs2, reuse_r) == Word.zero(64n) : Word(64n)},
       LP.LP.And2({Sm.Sem.reg_get(regs2, slot_r) == FP.fl_slot_addr(arity) : Word(64n)},
       LP.LP.And2({mem2 == Sm.Sem.store64(
                             Sm.Sem.store64(mem, Sm.Sem.addr32(ptr, 8), Sm.Sem.load64(mem, Sm.Sem.addr32(FP.fl_slot_addr(arity), 0))),
                             Sm.Sem.addr32(FP.fl_slot_addr(arity), 0), ptr) : List<&2, Word(8n)>},
                  FP.HeapRC(mem2, Nat.sub(live_bytes, FP.node_bytes(U32.to_nat(arity))), Sm.Sem.reg_get(regs2, reuse_r))))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(
      BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.seq{Fl.Flat.emit_free_reuse_shell(reuse_r, slot_r), Fl.Flat.emit_free_reuse_shell(reuse_r, slot_r)},
        regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      {Sm.Sem.reg_get(regs2, reuse_r) == Word.zero(64n) : Word(64n)}))):
  (+regs2, (+mem2, (e1, (+hz, _)))) = w
  +e2 = FP.free_reuse_shell_zero(~on_call, reuse_r, slot_r, regs2, mem2, hz)
  (regs2, (mem2, (FP.exec_to_cont_seq(~on_call,
    Fl.Flat.emit_free_reuse_shell(reuse_r, slot_r), Fl.Flat.emit_free_reuse_shell(reuse_r, slot_r),
    regs, mem, regs2, mem2, regs2, mem2, e1, e2), hz)))

def FP.free_reuse_shell_no_double_free(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +reuse_r: Nat, +slot_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr: Word(64n), +arity: U32, +live_bytes: Nat,
  +hne_reg: {Nat.is_eq(slot_r, reuse_r) == False{} : Bool},
  +hr: {Sm.Sem.reg_get(regs, reuse_r) == ptr : Word(64n)},
  hnn: {Sd.Word.is_zero(64n, ptr) == False{} : Bool},
  har: {Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(ptr, 0)), Lo.Lower.w64(65535)) == Lo.Lower.w64(arity) : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(
      BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.seq{Fl.Flat.emit_free_reuse_shell(reuse_r, slot_r), Fl.Flat.emit_free_reuse_shell(reuse_r, slot_r)},
        regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
      {Sm.Sem.reg_get(regs2, reuse_r) == Word.zero(64n) : Word(64n)}))):
  FP.free_reuse_shell_no_double_free.of(~on_call, reuse_r, slot_r, regs, mem, ptr, arity, live_bytes,
    FP.free_reuse_shell_nonzero(~on_call, reuse_r, slot_r, regs, mem, ptr, arity, live_bytes, hne_reg, hr, hnn, har))

# --- 2.2 `Flat.store_fields` & `Flat.emit_flat_alloc` ---

# Pure spec of `Flat.store_fields` memory updates
def FP.apply_store_fields(+regs: List<&2, Word(64n)>, +p: Word(64n), rs: List<&2, Nat>, +off: U32, mem: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match rs:
    case Nil{}: mem
    case Con{r, rest}:
      FP.apply_store_fields(regs, p, rest, U32.add(off, 8),
        Sm.Sem.store64(mem, Sm.Sem.addr32(p, off), Sm.Sem.reg_get(regs, r)))

def FP.store_fields_exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +dst: Nat, rs: List<&2, Nat>, +off: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hdst: {Sm.Sem.reg_get(regs, dst) == p : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.store_fields(dst, rs, off), regs, mem,
       Sm.Bir.Step.cont{regs, FP.apply_store_fields(regs, p, rs, off, mem)}):
  match rs:
    case Nil{}:
      BSp.BSp.exec_to_nop(~on_call, regs, mem)
    case Con{+r, +rest}:
      +m1 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, off), Sm.Sem.reg_get(regs, r))
      +e1 = FP.exec_to_cast(~on_call,
              Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, off, Ir.Bir.Expr.get{r}}, regs, mem,
              Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, dst), off), Sm.Sem.reg_get(regs, r))},
              Sm.Bir.Step.cont{regs, m1},
              BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, off, Ir.Bir.Expr.get{r}, regs, mem),
              Equal.cong(Word(64n), Sm.Bir.Step, q => Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(q, off), Sm.Sem.reg_get(regs, r))},
                Sm.Sem.reg_get(regs, dst), p, hdst))
      +e2 = FP.store_fields_exec(~on_call, dst, rest, U32.add(off, 8), regs, m1, p, hdst)
      FP.exec_to_cont_seq(~on_call,
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, off, Ir.Bir.Expr.get{r}},
        Fl.Flat.store_fields(dst, rest, U32.add(off, 8)),
        regs, mem, regs, m1, regs, FP.apply_store_fields(regs, p, rest, U32.add(off, 8), m1),
        e1, e2)

# Helper: after `alloc_s` produces `dst = p`, writing header + tag + fields
# produces exact memory `FP.apply_store_fields(..., store64(store64(mem, p+0, hdr), p+8, ImmLab(lid)))`.
def FP.flat_alloc_tail_exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +dst: Nat, +arity: U32, +lid: U32, +field_regs: List<&2, Nat>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hdst: {Sm.Sem.reg_get(regs, dst) == p : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call,
       Ir.Bir.Stmt.seq{
         Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(arity)}},
         Ir.Bir.Stmt.seq{
           Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)},
           Fl.Flat.store_fields(dst, field_regs, 16)
         }
       },
       regs, mem,
       Sm.Bir.Step.cont{regs,
         FP.apply_store_fields(regs, p, field_regs, 16,
           Sm.Sem.store64(
             Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Fl.Flat.ctor_header(arity)),
             Sm.Sem.addr32(p, 8), Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())))}):
  +hdr = Fl.Flat.ctor_header(arity)
  +tag_v = Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())
  +m1 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), hdr)
  +m2 = Sm.Sem.store64(m1, Sm.Sem.addr32(p, 8), tag_v)
  +m3 = FP.apply_store_fields(regs, p, field_regs, 16, m2)
  +s1 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}} : Ir.Bir.Stmt}
  +s2 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid)} : Ir.Bir.Stmt}
  +s3 = Fl.Flat.store_fields(dst, field_regs, 16)
  +e1 = FP.exec_to_cast(~on_call, s1, regs, mem,
          Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, dst), 0), hdr)},
          Sm.Bir.Step.cont{regs, m1},
          BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}, regs, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, q => Sm.Bir.Step.cont{regs, Sm.Sem.store64(mem, Sm.Sem.addr32(q, 0), hdr)},
            Sm.Sem.reg_get(regs, dst), p, hdst))
  +e2 = FP.exec_to_cast(~on_call, s2, regs, m1,
          Sm.Bir.Step.cont{regs, Sm.Sem.store64(m1, Sm.Sem.addr32(Sm.Sem.reg_get(regs, dst), 8), tag_v)},
          Sm.Bir.Step.cont{regs, m2},
          BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 8, Lo.Lower.imm_lab(lid), regs, m1),
          Equal.cong(Word(64n), Sm.Bir.Step, q => Sm.Bir.Step.cont{regs, Sm.Sem.store64(m1, Sm.Sem.addr32(q, 8), tag_v)},
            Sm.Sem.reg_get(regs, dst), p, hdst))
  +e3 = FP.store_fields_exec(~on_call, dst, field_regs, 16, regs, m2, p, hdst)
  FP.exec_to_cont_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, regs, m1, regs, m3,
    e1, FP.exec_to_cont_seq(~on_call, s2, s3, regs, m1, regs, m2, regs, m3, e2, e3))

# Path 1: `Flat.emit_flat_alloc` IN-PLACE PERCEUS REUSE (`reuse = Some{rr}`,
# `rr != 0`, matching arity) — ZERO `rt_alloc` calls, clears `rr = 0`, zero net heap growth!
def FP.flat_alloc_reuse_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +rr: Nat, +lid: U32, +field_regs: List<&2, Nat>, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +live_bytes: Nat,
  hne_reg: {Nat.is_eq(next_reg, rr) == False{} : Bool},
  +hr: {Sm.Sem.reg_get(regs, rr) == p : Word(64n)},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  hbit0: {Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, Lo.Lower.w64(1))) == True{} : Bool},
  har: {Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535))
         == Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))) : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, FP.out_stmt(Fl.Flat.emit_flat_alloc(Some{rr}, lid, field_regs, next_reg)), regs, mem, Sm.Bir.Step.cont{regs2, mem2}),
    LP.LP.And2({Sm.Sem.reg_get(regs2, next_reg) == p : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, rr) == Word.zero(64n) : Word(64n)},
    LP.LP.And2({mem2 == FP.apply_store_fields(regs2, p, field_regs, 16,
                          Sm.Sem.store64(
                            Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))),
                            Sm.Sem.addr32(p, 8), Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()))) : List<&2, Word(8n)>},
               FP.HeapRC(mem2, live_bytes, Sm.Sem.reg_get(regs2, rr)))))))):
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))
  +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.get{rr},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{rr}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(65535)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}}} : Ir.Bir.Expr}
  +econd = Equal.trans(Word(64n),
    Sm.Sem.eval_expr(cond, regs, mem),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, p,
      Sm.Sem.eval_op(Ir.Bir.Op.eq{},
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)),
        Lo.Lower.w64(arity))),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, Lo.Lower.w64(1)),
    Equal.cong(Word(64n), Word(64n), q =>
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, q,
        Sm.Sem.eval_op(Ir.Bir.Op.eq{},
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(q, 0)), Lo.Lower.w64(65535)),
          Lo.Lower.w64(arity))),
      Sm.Sem.reg_get(regs, rr), p, hr),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, p,
        Sm.Sem.eval_op(Ir.Bir.Op.eq{},
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)),
          Lo.Lower.w64(arity))),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Lo.Lower.w64(arity), Lo.Lower.w64(arity))),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, Lo.Lower.w64(1)),
      Equal.cong(Word(64n), Word(64n), a =>
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, Sm.Sem.eval_op(Ir.Bir.Op.eq{}, a, Lo.Lower.w64(arity))),
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(65535)),
        Lo.Lower.w64(arity), har),
      Equal.cong(Word(64n), Word(64n), b => Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, b),
        Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Lo.Lower.w64(arity), Lo.Lower.w64(arity)), Lo.Lower.w64(1),
        FP.eval_eq_refl(Lo.Lower.w64(arity)))))
  +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)),
             Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, Lo.Lower.w64(1))), True{},
             Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
               Sm.Sem.eval_expr(cond, regs, mem), Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, Lo.Lower.w64(1)), econd),
             hbit0)
  +regs1 = Sm.Sem.reg_set(regs, next_reg, p)
  +regs2 = Sm.Sem.reg_set(regs1, rr, Word.zero(64n))
  +hdst2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, next_reg), Sm.Sem.reg_get(regs1, next_reg), p,
             Bp.BirP.reg_get_set_other(regs1, rr, next_reg, Word.zero(64n))(BSp.BSp.nat_ne_sym(next_reg, rr, hne_reg)),
             Bp.BirP.reg_get_set_same(regs, next_reg, p))
  +hrr2 = Bp.BirP.reg_get_set_same(regs1, rr, Word.zero(64n))
  +alloc_fresh = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], next_reg},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +e_set_dst = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.get{rr}}, regs, mem,
                 Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, next_reg, Sm.Sem.reg_get(regs, rr)), mem},
                 Sm.Bir.Step.cont{regs1, mem},
                 BSp.BSp.exec_to_set(~on_call, next_reg, Ir.Bir.Expr.get{rr}, regs, mem),
                 Equal.cong(Word(64n), Sm.Bir.Step, q => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, next_reg, q), mem},
                   Sm.Sem.reg_get(regs, rr), p, hr))
  +e_clr_rr = BSp.BSp.exec_to_set(~on_call, rr, Ir.Bir.Expr.const64{Word.zero(64n)}, regs1, mem)
  +e_alloc = BSp.BSp.exec_to_if_true(~on_call, cond,
               Ir.Bir.do([Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.get{rr}}, Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
               alloc_fresh, regs, mem, Sm.Bir.Step.cont{regs2, mem}, hcond,
               FP.exec_to_cont_seq(~on_call,
                 Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.get{rr}},
                 Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}},
                 regs, mem, regs1, mem, regs2, mem, e_set_dst, e_clr_rr))
  +mem2 = FP.apply_store_fields(regs2, p, field_regs, 16,
            Sm.Sem.store64(Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Fl.Flat.ctor_header(arity)),
              Sm.Sem.addr32(p, 8), Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())))
  +e_tail = FP.flat_alloc_tail_exec(~on_call, next_reg, arity, lid, field_regs, regs2, mem, p, hdst2)
  +efull = FP.exec_to_cont_seq(~on_call,
             Fl.Flat.alloc_or_reuse(Some{rr}, arity, next_reg, alloc_fresh),
             Ir.Bir.Stmt.seq{
               Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{next_reg}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(arity)}},
               Ir.Bir.Stmt.seq{
                 Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{next_reg}, 8, Lo.Lower.imm_lab(lid)},
                 Fl.Flat.store_fields(next_reg, field_regs, 16)}},
             regs, mem, regs2, mem, regs2, mem2, e_alloc, e_tail)
  (regs2, (mem2, (efull, (hdst2, (hrr2, ({==}, BSp.BSp.Or2.inl{hrr2}))))))

# NOTE on `Flat.alloc_or_reuse` condition:
# In `flat.bend`, `Flat.alloc_or_reuse` uses bitwise `Op.and{get{rr}, Op.eq{...}}`
# where `Op.eq` yields `0` or `1` and `rr` is an 8-byte aligned heap pointer
# (`(rr & 7) == 0`, so bit 0 of `rr` is `0`!). We ALSO prove the fresh `rt_alloc`
# path directly for `reuse = None{}`, `reuse = Some{rr}` with `rr == 0`, and
# `reuse = Some{rr}` whenever `Op.and{rr, eq_res} == 0` (arity mismatch OR aligned
# ptr where bitwise `& 1 == 0`) — preserving `rr` for `Flat.prj_wrap_exit`!
def FP.flat_alloc_fresh_exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +arity: U32, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +mem1: List<&2, Word(8n)>,
  hcall: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(arity)], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool}
) -> BSp.BSp.ExecTo(~on_call,
       Ir.Bir.do([
         Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst},
         Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
       ]),
       regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem1}):
  +regs1 = Sm.Sem.reg_set(regs, dst, p)
  +ec = BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst,
          regs, mem, p, mem1, hcall)
  +heqz = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs1, dst)))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))),
    False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
      Sm.Sem.reg_get(regs1, dst), p, Bp.BirP.reg_get_set_same(regs, dst, p)),
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, p), False{}, hnn))
  +eif = BSp.BSp.exec_to_if_false(~on_call,
           Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{},
           regs1, mem1, Sm.Bir.Step.cont{regs1, mem1}, heqz,
           BSp.BSp.exec_to_nop(~on_call, regs1, mem1))
  FP.exec_to_cont_seq(~on_call,
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}},
    regs, mem, regs1, mem1, regs1, mem1, ec, eif)

# Path 2: `Flat.emit_flat_alloc` fresh `rt_alloc` (`reuse = None{}`).
def FP.flat_alloc_fresh_none_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +lid: U32, +field_regs: List<&2, Nat>, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +mem1: List<&2, Word(8n)>,
  hcall: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool}
) ->
  BSp.BSp.ExecTo(~on_call, FP.out_stmt(Fl.Flat.emit_flat_alloc(None{}, lid, field_regs, next_reg)), regs, mem,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, next_reg, p),
      FP.apply_store_fields(Sm.Sem.reg_set(regs, next_reg, p), p, field_regs, 16,
        Sm.Sem.store64(
          Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))),
          Sm.Sem.addr32(p, 8), Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())))}):
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))
  +regs1 = Sm.Sem.reg_set(regs, next_reg, p)
  +alloc_fresh = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], next_reg},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +e1 = FP.flat_alloc_fresh_exec(~on_call, arity, next_reg, regs, mem, p, mem1, hcall, hnn)
  +e2 = FP.flat_alloc_tail_exec(~on_call, next_reg, arity, lid, field_regs, regs1, mem1, p, Bp.BirP.reg_get_set_same(regs, next_reg, p))
  FP.exec_to_cont_seq(~on_call, alloc_fresh,
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{next_reg}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(arity)}},
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{next_reg}, 8, Lo.Lower.imm_lab(lid)},
        Fl.Flat.store_fields(next_reg, field_regs, 16)}},
    regs, mem, regs1, mem1, regs1,
    FP.apply_store_fields(regs1, p, field_regs, 16,
      Sm.Sem.store64(Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), Fl.Flat.ctor_header(arity)),
        Sm.Sem.addr32(p, 8), Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()))),
    e1, e2)

# Path 3: `Flat.emit_flat_alloc` fresh `rt_alloc` when `reuse = Some{rr}` does NOT match
# (`rr == 0` OR arity mismatch OR `and == 0`) — preserves `rr` unchanged for `prj_wrap_exit`!
def FP.flat_alloc_fresh_some_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +rr: Nat, +lid: U32, +field_regs: List<&2, Nat>, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +mem1: List<&2, Word(8n)>,
  hne_reg: {Nat.is_eq(next_reg, rr) == False{} : Bool},
  hno_reuse: {Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, rr),
    Sm.Sem.eval_op(Ir.Bir.Op.eq{},
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, rr), 0)), Lo.Lower.w64(65535)),
      Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))))) == False{} : Bool},
  hcall: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool}
) ->
  LP.LP.And2(
    BSp.BSp.ExecTo(~on_call, FP.out_stmt(Fl.Flat.emit_flat_alloc(Some{rr}, lid, field_regs, next_reg)), regs, mem,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, next_reg, p),
        FP.apply_store_fields(Sm.Sem.reg_set(regs, next_reg, p), p, field_regs, 16,
          Sm.Sem.store64(
            Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), Fl.Flat.ctor_header(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))),
            Sm.Sem.addr32(p, 8), Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())))}),
    {Sm.Sem.reg_get(Sm.Sem.reg_set(regs, next_reg, p), rr) == Sm.Sem.reg_get(regs, rr) : Word(64n)}):
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))
  +regs1 = Sm.Sem.reg_set(regs, next_reg, p)
  +alloc_fresh = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], next_reg},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.get{rr},
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{rr}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(65535)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}}} : Ir.Bir.Expr}
  +e1 = BSp.BSp.exec_to_if_false(~on_call, cond,
          Ir.Bir.do([Ir.Bir.Stmt.set{next_reg, Ir.Bir.Expr.get{rr}}, Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
          alloc_fresh, regs, mem, Sm.Bir.Step.cont{regs1, mem1}, hno_reuse,
          FP.flat_alloc_fresh_exec(~on_call, arity, next_reg, regs, mem, p, mem1, hcall, hnn))
  +e2 = FP.flat_alloc_tail_exec(~on_call, next_reg, arity, lid, field_regs, regs1, mem1, p, Bp.BirP.reg_get_set_same(regs, next_reg, p))
  (FP.exec_to_cont_seq(~on_call,
     Fl.Flat.alloc_or_reuse(Some{rr}, arity, next_reg, alloc_fresh),
     Ir.Bir.Stmt.seq{
       Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{next_reg}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(arity)}},
       Ir.Bir.Stmt.seq{
         Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{next_reg}, 8, Lo.Lower.imm_lab(lid)},
         Fl.Flat.store_fields(next_reg, field_regs, 16)}},
     regs, mem, regs1, mem1, regs1,
     FP.apply_store_fields(regs1, p, field_regs, 16,
       Sm.Sem.store64(Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), Fl.Flat.ctor_header(arity)),
         Sm.Sem.addr32(p, 8), Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()))),
     e1, e2),
   Bp.BirP.reg_get_set_other(regs, next_reg, rr, p)(hne_reg))

# Path 4: `Flat.emit_flat_alloc` OOM (`rt_alloc` returns `0` -> `halt{1}`).
def FP.flat_alloc_oom(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +lid: U32, +field_regs: List<&2, Nat>, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>,
  hcall: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs))))], mem)
           == Sm.Bir.Step.ret{Word.zero(64n), mem1} : Sm.Bir.Step}
) -> BSp.BSp.ExecTo(~on_call, FP.out_stmt(Fl.Flat.emit_flat_alloc(None{}, lid, field_regs, next_reg)), regs, mem,
       Sm.Bir.Step.halt{1, mem1}):
  +arity = U32.add(1, U32.from_nat(List.length(&2, Nat, field_regs)))
  +regs1 = Sm.Sem.reg_set(regs, next_reg, Word.zero(64n))
  +ec = BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], next_reg,
          regs, mem, Word.zero(64n), mem1, hcall)
  +heqz = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
            Sm.Sem.reg_get(regs1, next_reg), Word.zero(64n), Bp.BirP.reg_get_set_same(regs, next_reg, Word.zero(64n)))
  +eif = BSp.BSp.exec_to_if_true(~on_call,
           Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{},
           regs1, mem1, Sm.Bir.Step.halt{1, mem1}, heqz,
           BSp.BSp.exec_to_halt(~on_call, 1, regs1, mem1))
  +ealloc = BSp.BSp.exec_to_seq(~on_call,
              Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], next_reg},
              Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}},
              regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mem1}, {==}, ec, eif)
  BSp.BSp.exec_to_seq_halt(~on_call,
    Ir.Bir.do([
      Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(arity)}], next_reg},
      Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
    ]),
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{next_reg}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(arity)}},
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{next_reg}, 8, Lo.Lower.imm_lab(lid)},
        Fl.Flat.store_fields(next_reg, field_regs, 16)}},
    regs, mem, 1, mem1, ealloc)

# --- 2.3 `Flat.emit_wcon` (Unboxed `Word(1..8)` Packing) ---

def FP.bit_nullary(b: Bool) -> Word(64n):
  match b:
    case True{}: FP.pack_nullary(Lo.Lower.lab.true())
    case False{}: FP.pack_nullary(Lo.Lower.lab.false())

def FP.bit_w64(b: Bool) -> Word(64n):
  match b:
    case True{}: Lo.Lower.w64(1)
    case False{}: Word.zero(64n)

def FP.wcon_bit_val(b: Bool) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.eq{}, FP.bit_nullary(b), FP.pack_nullary(Lo.Lower.lab.true())) == FP.bit_w64(b) : Word(64n)}:
  match b:
    case True{}: {==}
    case False{}: {==}

def FP.wcon_bit_ok(b: Bool) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.or{},
    Sm.Sem.eval_op(Ir.Bir.Op.eq{}, FP.bit_nullary(b), FP.pack_nullary(Lo.Lower.lab.true())),
    Sm.Sem.eval_op(Ir.Bir.Op.eq{}, FP.bit_nullary(b), FP.pack_nullary(Lo.Lower.lab.false()))) == Lo.Lower.w64(1) : Word(64n)}:
  match b:
    case True{}: {==}
    case False{}: {==}

def FP.wcon_pack_wnil_eq(b: Bool) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.or{},
    Sm.Sem.eval_op(Ir.Bir.Op.shl{},
      Sm.Sem.eval_op(Ir.Bir.Op.or{},
        Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Lo.Lower.w64(1), Lo.Lower.w64(8)),
        FP.bit_w64(b)),
      Lo.Lower.w64(3)),
    Lo.Lower.w64(2)) == FP.pack_word(1n, WCon{b, WNil{}}) : Word(64n)}:
  match b:
    case True{}: {==}
    case False{}: {==}

# Helper: bit-exact ALU packing for `len4` in `1..7` and any `bits8` with top bit 0
def FP.pack_word_shr11(len4: Word(4n), bits8: Word(8n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, FP.pack_word_raw(len4, bits8, FP.tag3_int(), False{}), Lo.Lower.w64(11))
    == Sd.Word.cat(4n, 60n, len4, Word.zero(60n)) : Word(64n)}:
  match len4 bits8:
    case WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def FP.pack_word_bits_shr3(len4: Word(4n), bits8: Word(8n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{},
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, FP.pack_word_raw(len4, bits8, FP.tag3_int(), False{}), Lo.Lower.w64(3)),
    Lo.Lower.w64(255))
    == Sd.Word.cat(8n, 56n, bits8, Word.zero(56n)) : Word(64n)}:
  match len4 bits8:
    case WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WNil{}}}}}
         WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      %Equal.sym(Bool, Bool.and(x0, True{}), x0, FP.bool_and_t(x0)) :
        {WCon{_, WCon{Bool.and(x1, True{}), WCon{Bool.and(x2, True{}), WCon{Bool.and(x3, True{}), WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}), Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x1, True{}), x1, FP.bool_and_t(x1)) :
        {WCon{x0, WCon{_, WCon{Bool.and(x2, True{}), WCon{Bool.and(x3, True{}), WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}), Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x2, True{}), x2, FP.bool_and_t(x2)) :
        {WCon{x0, WCon{x1, WCon{_, WCon{Bool.and(x3, True{}), WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}), Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x3, True{}), x3, FP.bool_and_t(x3)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{_, WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}), Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x4, True{}), x4, FP.bool_and_t(x4)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{_, WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}), Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x5, True{}), x5, FP.bool_and_t(x5)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{_, WCon{Bool.and(x6, True{}), WCon{Bool.and(x7, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}), Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x6, True{}), x6, FP.bool_and_t(x6)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{_, WCon{Bool.and(x7, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}), Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x7, True{}), x7, FP.bool_and_t(x7)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{_,
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}), Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(l0, False{}), False{}, FP.bool_and_f(l0)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{_, WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}), Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(l1, False{}), False{}, FP.bool_and_f(l1)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{False{}, WCon{_, WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}), Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(l2, False{}), False{}, FP.bool_and_f(l2)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(l3, False{}), Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(l3, False{}), False{}, FP.bool_and_f(l3)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, Word.zero(52n)}}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, Word.zero(56n)}}}}}}}} : Word(64n)}
      {==}

def FP.pack_word_alu(len4: Word(4n), bits8: Word(8n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.or{},
    Sm.Sem.eval_op(Ir.Bir.Op.shl{},
      Sm.Sem.eval_op(Ir.Bir.Op.or{},
        Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(4n, 60n, len4, Word.zero(60n)), Lo.Lower.w64(8)),
        Sd.Word.cat(8n, 56n, bits8, Word.zero(56n))),
      Lo.Lower.w64(3)),
    Lo.Lower.w64(2)) == FP.pack_word_raw(len4, bits8, FP.tag3_int(), False{}) : Word(64n)}:
  match len4 bits8:
    case WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WNil{}}}}}
         WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      %Equal.sym(Bool, Bool.or(x0, False{}), x0, FP.bool_or_f(x0)) :
        {WCon{False{}, WCon{True{}, WCon{False{},
          WCon{_, WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}),
          WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(Bool.or(l0, False{}), False{}), WCon{Bool.or(Bool.or(l1, False{}), False{}), WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x1, False{}), x1, FP.bool_or_f(x1)) :
        {WCon{False{}, WCon{True{}, WCon{False{},
          WCon{x0, WCon{_, WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}),
          WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(Bool.or(l0, False{}), False{}), WCon{Bool.or(Bool.or(l1, False{}), False{}), WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x2, False{}), x2, FP.bool_or_f(x2)) :
        {WCon{False{}, WCon{True{}, WCon{False{},
          WCon{x0, WCon{x1, WCon{_, WCon{Bool.or(x3, False{}),
          WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(Bool.or(l0, False{}), False{}), WCon{Bool.or(Bool.or(l1, False{}), False{}), WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x3, False{}), x3, FP.bool_or_f(x3)) :
        {WCon{False{}, WCon{True{}, WCon{False{},
          WCon{x0, WCon{x1, WCon{x2, WCon{_,
          WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(Bool.or(l0, False{}), False{}), WCon{Bool.or(Bool.or(l1, False{}), False{}), WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x4, False{}), x4, FP.bool_or_f(x4)) :
        {WCon{False{}, WCon{True{}, WCon{False{},
          WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{_, WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(Bool.or(l0, False{}), False{}), WCon{Bool.or(Bool.or(l1, False{}), False{}), WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x5, False{}), x5, FP.bool_or_f(x5)) :
        {WCon{False{}, WCon{True{}, WCon{False{},
          WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{_, WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(Bool.or(l0, False{}), False{}), WCon{Bool.or(Bool.or(l1, False{}), False{}), WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x6, False{}), x6, FP.bool_or_f(x6)) :
        {WCon{False{}, WCon{True{}, WCon{False{},
          WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{_, WCon{Bool.or(x7, False{}),
          WCon{Bool.or(Bool.or(l0, False{}), False{}), WCon{Bool.or(Bool.or(l1, False{}), False{}), WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x7, False{}), x7, FP.bool_or_f(x7)) :
        {WCon{False{}, WCon{True{}, WCon{False{},
          WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{x6, WCon{_,
          WCon{Bool.or(Bool.or(l0, False{}), False{}), WCon{Bool.or(Bool.or(l1, False{}), False{}), WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l0, False{}), l0, FP.bool_or_f(l0)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.or(l1, False{}), False{}), WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l0, False{}), l0, FP.bool_or_f(l0)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{_, WCon{Bool.or(Bool.or(l1, False{}), False{}), WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l1, False{}), l1, FP.bool_or_f(l1)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{l0, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l1, False{}), l1, FP.bool_or_f(l1)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{l0, WCon{_, WCon{Bool.or(Bool.or(l2, False{}), False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l2, False{}), l2, FP.bool_or_f(l2)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{l0, WCon{l1, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l2, False{}), l2, FP.bool_or_f(l2)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{l0, WCon{l1, WCon{_, WCon{Bool.or(Bool.or(l3, False{}), False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l3, False{}), l3, FP.bool_or_f(l3)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{l0, WCon{l1, WCon{l2, WCon{Bool.or(_, False{}), Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l3, False{}), l3, FP.bool_or_f(l3)) :
        {WCon{False{}, WCon{True{}, WCon{False{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{l0, WCon{l1, WCon{l2, WCon{_, Word.zero(49n)}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_int(), False{}) : Word(64n)}
      {==}

def FP.wcon_shift_bits(b: Bool, t7: Word(7n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.or{},
    FP.bit_w64(b),
    Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(8n, 56n, Sd.Word.cat(7n, 1n, t7, WCon{False{}, WNil{}}), Word.zero(56n)), Lo.Lower.w64(1)))
    == Sd.Word.cat(8n, 56n, WCon{b, t7}, Word.zero(56n)) : Word(64n)}:
  match b t7:
    case True{} WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WNil{}}}}}}}}: {==}
    case False{} WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WNil{}}}}}}}}: {==}

def FP.resize_lt8_hi0(p: Nat, hp: {Nat.is_lt(p, 7n) == True{} : Bool}, w: Word(1n+p)) ->
  {Sd.Word.resize(1n+p, 8n, w) == Sd.Word.cat(7n, 1n, Sd.Word.resize(1n+p, 7n, w), WCon{False{}, WNil{}}) : Word(8n)}:
  match p w:
    case 0n WCon{_, WNil{}}: {==}
    case 1n WCon{_, WCon{_, WNil{}}}: {==}
    case 2n WCon{_, WCon{_, WCon{_, WNil{}}}}: {==}
    case 3n WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case 4n WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}: {==}
    case 5n WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}: {==}
    case 6n WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}: {==}
    case 7n+q _: Empty.absurd({Sd.Word.resize(1n+p, 8n, w) == Sd.Word.cat(7n, 1n, Sd.Word.resize(1n+p, 7n, w), WCon{False{}, WNil{}}) : Word(8n)}, LP.LP.nat_not_lt_zero(q, hp))

def FP.wcon_len_lt8(p: Nat, hp: {Nat.is_lt(p, 7n) == True{} : Bool}) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 1n+p), Word.zero(60n)), Lo.Lower.w64(8)) == Lo.Lower.w64(1) : Word(64n)}:
  match p:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n+q: Empty.absurd(
      {Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 1n+p), Word.zero(60n)), Lo.Lower.w64(8)) == Lo.Lower.w64(1) : Word(64n)},
      LP.LP.nat_not_lt_zero(q, hp))

def FP.wcon_len_add1(p: Nat, hp: {Nat.is_lt(p, 7n) == True{} : Bool}) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.add{}, Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 1n+p), Word.zero(60n)), Lo.Lower.w64(1))
    == Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 2n+p), Word.zero(60n)) : Word(64n)}:
  match p:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n+q: Empty.absurd(
      {Sm.Sem.eval_op(Ir.Bir.Op.add{}, Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 1n+p), Word.zero(60n)), Lo.Lower.w64(1))
        == Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 2n+p), Word.zero(60n)) : Word(64n)},
      LP.LP.nat_not_lt_zero(q, hp))

# Zero-alloc `Flat.emit_wcon` on `(bit, WNil)`: packs `FP.pack_word(1n, WCon{b, WNil{}})`
# with ZERO heap allocations and preserves `FP.ValRel`!
def FP.emit_wcon_wnil_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +reuse: Maybe<&2, Nat>, +bit_r: Nat, +tail_r: Nat, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +b: Bool,
  hlt_bit: {Nat.is_lt(bit_r, next_reg) == True{} : Bool},
  hlt_tail: {Nat.is_lt(tail_r, next_reg) == True{} : Bool},
  +hb: {Sm.Sem.reg_get(regs, bit_r) == FP.bit_nullary(b) : Word(64n)},
  +ht: {Sm.Sem.reg_get(regs, tail_r) == FP.pack_nullary(Lo.Lower.lab.wnil()) : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, FP.out_stmt(Fl.Flat.emit_wcon(reuse, bit_r, tail_r, next_reg)), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs2, next_reg) == FP.pack_word(1n, WCon{b, WNil{}}) : Word(64n)},
               FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, next_reg), Pg.Program.word(1n, WCon{b, WNil{}}))))):
  +dst = next_reg
  +len_r = {1n+next_reg : Nat}
  +bits_r = {2n+next_reg : Nat}
  +b_val_r = {3n+next_reg : Nat}
  +is_true = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{bit_r}, Fl.Flat.imm_nullary(Lo.Lower.lab.true())} : Ir.Bir.Expr}
  +is_false = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{bit_r}, Fl.Flat.imm_nullary(Lo.Lower.lab.false())} : Ir.Bir.Expr}
  +bit_ok = {Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_true, is_false} : Ir.Bir.Expr}
  +is_wnil = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tail_r}, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())} : Ir.Bir.Expr}
  +is_int = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{tail_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(2)}} : Ir.Bir.Expr}
  +tail_len = {Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{tail_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(11)}} : Ir.Bir.Expr}
  +tail_int_ok = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, is_int,
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, tail_len, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}} : Ir.Bir.Expr}
  +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, bit_ok, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}} : Ir.Bir.Expr}
  +ebit_ok = Equal.trans(Word(64n), Sm.Sem.eval_expr(bit_ok, regs, mem),
    Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, FP.bit_nullary(b), FP.pack_nullary(Lo.Lower.lab.true())),
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, FP.bit_nullary(b), FP.pack_nullary(Lo.Lower.lab.false()))),
    Lo.Lower.w64(1),
    Equal.cong(Word(64n), Word(64n), v => Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, v, FP.pack_nullary(Lo.Lower.lab.true())),
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, v, FP.pack_nullary(Lo.Lower.lab.false()))),
      Sm.Sem.reg_get(regs, bit_r), FP.bit_nullary(b), hb),
    FP.wcon_bit_ok(b))
  +etail_or = Equal.cong(Word(64n), Word(64n), t =>
    Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, t, FP.pack_nullary(Lo.Lower.lab.wnil())),
      Sm.Sem.eval_op(Ir.Bir.Op.and{},
        Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, t, Lo.Lower.w64(7)), Lo.Lower.w64(2)),
        Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, t, Lo.Lower.w64(11)), Lo.Lower.w64(8)))),
    Sm.Sem.reg_get(regs, tail_r), FP.pack_nullary(Lo.Lower.lab.wnil()), ht)
  +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)),
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Lo.Lower.w64(1))), True{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
      Sm.Sem.eval_expr(cond, regs, mem), Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Lo.Lower.w64(1)),
      Equal.trans(Word(64n),
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_expr(bit_ok, regs, mem),
          Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}, regs, mem)),
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1),
          Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}, regs, mem)),
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Lo.Lower.w64(1)),
        Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x,
          Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}, regs, mem)),
          Sm.Sem.eval_expr(bit_ok, regs, mem), Lo.Lower.w64(1), ebit_ok),
        Equal.cong(Word(64n), Word(64n), y => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), y),
          Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}, regs, mem), Lo.Lower.w64(1), etail_or))),
    {==})
  +regs1 = Sm.Sem.reg_set(regs, b_val_r, FP.bit_w64(b))
  +regs2 = Sm.Sem.reg_set(regs1, len_r, Lo.Lower.w64(1))
  +regs3 = Sm.Sem.reg_set(regs2, bits_r, FP.bit_w64(b))
  +regs4 = Sm.Sem.reg_set(regs3, dst, FP.pack_word(1n, WCon{b, WNil{}}))
  +ebv = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.reg_get(regs, bit_r), FP.pack_nullary(Lo.Lower.lab.true())),
    Sm.Sem.eval_op(Ir.Bir.Op.eq{}, FP.bit_nullary(b), FP.pack_nullary(Lo.Lower.lab.true())),
    FP.bit_w64(b),
    Equal.cong(Word(64n), Word(64n), v => Sm.Sem.eval_op(Ir.Bir.Op.eq{}, v, FP.pack_nullary(Lo.Lower.lab.true())),
      Sm.Sem.reg_get(regs, bit_r), FP.bit_nullary(b), hb),
    FP.wcon_bit_val(b))
  +e1 = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{b_val_r, is_true}, regs, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, b_val_r, Sm.Sem.eval_expr(is_true, regs, mem)), mem},
          Sm.Bir.Step.cont{regs1, mem},
          BSp.BSp.exec_to_set(~on_call, b_val_r, is_true, regs, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, b_val_r, v), mem},
            Sm.Sem.eval_expr(is_true, regs, mem), FP.bit_w64(b), ebv))
  +hne_bv_tail = Bp.BirP.lt_ne(tail_r, b_val_r, Bp.BirP.lt_step(tail_r, 2n+next_reg, Bp.BirP.lt_step(tail_r, 1n+next_reg, Bp.BirP.lt_step(tail_r, next_reg, hlt_tail))))
  +ht1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, tail_r), Sm.Sem.reg_get(regs, tail_r), FP.pack_nullary(Lo.Lower.lab.wnil()),
           Bp.BirP.reg_get_set_other(regs, b_val_r, tail_r, FP.bit_w64(b))(hne_bv_tail), ht)
  +hwnil = Equal.cong(Word(64n), Bool, t => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, t, FP.pack_nullary(Lo.Lower.lab.wnil()))),
             Sm.Sem.reg_get(regs1, tail_r), FP.pack_nullary(Lo.Lower.lab.wnil()), ht1)
  +hne_len_bv = Bp.BirP.lt_ne(len_r, b_val_r, Bp.BirP.lt_step(len_r, 2n+next_reg, Bp.BirP.lt_succ_self(len_r)))
  +hbv2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, b_val_r), Sm.Sem.reg_get(regs1, b_val_r), FP.bit_w64(b),
            Bp.BirP.reg_get_set_other(regs1, len_r, b_val_r, Lo.Lower.w64(1))(BSp.BSp.nat_ne_sym(b_val_r, len_r, hne_len_bv)),
            Bp.BirP.reg_get_set_same(regs, b_val_r, FP.bit_w64(b)))
  +e2a = BSp.BSp.exec_to_set(~on_call, len_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, regs1, mem)
  +e2b = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}}, regs2, mem,
           Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, bits_r, Sm.Sem.reg_get(regs2, b_val_r)), mem},
           Sm.Bir.Step.cont{regs3, mem},
           BSp.BSp.exec_to_set(~on_call, bits_r, Ir.Bir.Expr.get{b_val_r}, regs2, mem),
           Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, bits_r, v), mem},
             Sm.Sem.reg_get(regs2, b_val_r), FP.bit_w64(b), hbv2))
  +else_s = Ir.Bir.do([
    Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, tail_len, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.get{b_val_r},
      Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
        Ir.Bir.Expr.op{Ir.Bir.Op.and{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{tail_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(255)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}}
  ])
  +e2 = BSp.BSp.exec_to_if_true(~on_call, is_wnil,
          Ir.Bir.do([Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}}]),
          else_s, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, hwnil,
          FP.exec_to_cont_seq(~on_call,
            Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
            Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}},
            regs1, mem, regs2, mem, regs3, mem, e2a, e2b))
  +hlen3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, len_r), Sm.Sem.reg_get(regs2, len_r), Lo.Lower.w64(1),
             Bp.BirP.reg_get_set_other(regs2, bits_r, len_r, FP.bit_w64(b))(Bp.BirP.lt_ne(len_r, bits_r, Bp.BirP.lt_succ_self(len_r))),
             Bp.BirP.reg_get_set_same(regs1, len_r, Lo.Lower.w64(1)))
  +hbits3 = Bp.BirP.reg_get_set_same(regs2, bits_r, FP.bit_w64(b))
  +pack_e = {Ir.Bir.Expr.op{Ir.Bir.Op.or{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.or{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        Ir.Bir.Expr.get{bits_r}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(2)}} : Ir.Bir.Expr}
  +epack = Equal.trans(Word(64n),
    Sm.Sem.eval_expr(pack_e, regs3, mem),
    Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.shl{},
        Sm.Sem.eval_op(Ir.Bir.Op.or{},
          Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Lo.Lower.w64(1), Lo.Lower.w64(8)),
          FP.bit_w64(b)),
        Lo.Lower.w64(3)),
      Lo.Lower.w64(2)),
    FP.pack_word(1n, WCon{b, WNil{}}),
    Equal.trans(Word(64n),
      Sm.Sem.eval_expr(pack_e, regs3, mem),
      Sm.Sem.eval_op(Ir.Bir.Op.or{},
        Sm.Sem.eval_op(Ir.Bir.Op.shl{},
          Sm.Sem.eval_op(Ir.Bir.Op.or{},
            Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Lo.Lower.w64(1), Lo.Lower.w64(8)),
            Sm.Sem.reg_get(regs3, bits_r)),
          Lo.Lower.w64(3)),
        Lo.Lower.w64(2)),
      Sm.Sem.eval_op(Ir.Bir.Op.or{},
        Sm.Sem.eval_op(Ir.Bir.Op.shl{},
          Sm.Sem.eval_op(Ir.Bir.Op.or{},
            Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Lo.Lower.w64(1), Lo.Lower.w64(8)),
            FP.bit_w64(b)),
          Lo.Lower.w64(3)),
        Lo.Lower.w64(2)),
      Equal.cong(Word(64n), Word(64n), lv =>
        Sm.Sem.eval_op(Ir.Bir.Op.or{},
          Sm.Sem.eval_op(Ir.Bir.Op.shl{},
            Sm.Sem.eval_op(Ir.Bir.Op.or{},
              Sm.Sem.eval_op(Ir.Bir.Op.shl{}, lv, Lo.Lower.w64(8)),
              Sm.Sem.reg_get(regs3, bits_r)),
            Lo.Lower.w64(3)),
          Lo.Lower.w64(2)),
        Sm.Sem.reg_get(regs3, len_r), Lo.Lower.w64(1), hlen3),
      Equal.cong(Word(64n), Word(64n), bv =>
        Sm.Sem.eval_op(Ir.Bir.Op.or{},
          Sm.Sem.eval_op(Ir.Bir.Op.shl{},
            Sm.Sem.eval_op(Ir.Bir.Op.or{},
              Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Lo.Lower.w64(1), Lo.Lower.w64(8)), bv),
            Lo.Lower.w64(3)),
          Lo.Lower.w64(2)),
        Sm.Sem.reg_get(regs3, bits_r), FP.bit_w64(b), hbits3)),
    FP.wcon_pack_wnil_eq(b))
  +e3 = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{dst, pack_e}, regs3, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs3, dst, Sm.Sem.eval_expr(pack_e, regs3, mem)), mem},
          Sm.Bir.Step.cont{regs4, mem},
          BSp.BSp.exec_to_set(~on_call, dst, pack_e, regs3, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs3, dst, v), mem},
            Sm.Sem.eval_expr(pack_e, regs3, mem), FP.pack_word(1n, WCon{b, WNil{}}), epack))
  +epack_s = FP.exec_to_cont_seq(~on_call, Ir.Bir.Stmt.set{b_val_r, is_true},
               Ir.Bir.Stmt.seq{Ir.Bir.Stmt.if{is_wnil,
                 Ir.Bir.do([Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}}]),
                 else_s}, Ir.Bir.Stmt.set{dst, pack_e}},
               regs, mem, regs1, mem, regs4, mem, e1,
               FP.exec_to_cont_seq(~on_call,
                 Ir.Bir.Stmt.if{is_wnil,
                   Ir.Bir.do([Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}}]),
                   else_s},
                 Ir.Bir.Stmt.set{dst, pack_e}, regs1, mem, regs3, mem, regs4, mem, e2, e3))
  +fb = Fl.Flat.emit_flat_alloc(reuse, Lo.Lower.lab.wcon(), [bit_r, tail_r], 4n+next_reg)
  +efull = BSp.BSp.exec_to_if_true(~on_call, cond,
             Ir.Bir.do([
               Ir.Bir.Stmt.set{b_val_r, is_true},
               Ir.Bir.Stmt.if{is_wnil,
                 Ir.Bir.do([Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}}]),
                 else_s},
               Ir.Bir.Stmt.set{dst, pack_e}
             ]),
             Ir.Bir.Stmt.seq{FP.out_stmt(fb), Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{Lo.Lower.out_reg(fb)}}},
             regs, mem, Sm.Bir.Step.cont{regs4, mem}, hcond, epack_s)
  +hdst4 = Bp.BirP.reg_get_set_same(regs3, dst, FP.pack_word(1n, WCon{b, WNil{}}))
  (regs4, (efull, (hdst4,
    %Equal.sym(Word(64n), Sm.Sem.reg_get(regs4, dst), FP.pack_word(1n, WCon{b, WNil{}}), hdst4) :
      FP.ValRel(labs, mem, _, Pg.Program.word(1n, WCon{b, WNil{}}));
    FP.val_rel_word(labs, mem, 0n, {==}, WCon{b, WNil{}}))))

def FP.is_tag3_int(w3: Word(3n)) -> Type:
  match w3:
    case WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}: Unit
    case _: Empty

# Zero-alloc `Flat.emit_wcon` on `(bit, Word(1+p))` for `p < 7` (`len` in `1..7`):
# packs `FP.pack_word(2+p, WCon{b, w})` with ZERO heap allocations and preserves `FP.ValRel`!
def FP.emit_wcon_int_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +reuse: Maybe<&2, Nat>, +bit_r: Nat, +tail_r: Nat, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b: Bool, +p: Nat, +hp: {Nat.is_lt(p, 7n) == True{} : Bool}, +w: Word(1n+p),
  hlt_bit: {Nat.is_lt(bit_r, next_reg) == True{} : Bool},
  +hlt_tail: {Nat.is_lt(tail_r, next_reg) == True{} : Bool},
  +hb: {Sm.Sem.reg_get(regs, bit_r) == FP.bit_nullary(b) : Word(64n)},
  +ht: {Sm.Sem.reg_get(regs, tail_r) == FP.pack_word(1n+p, w) : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, FP.out_stmt(Fl.Flat.emit_wcon(reuse, bit_r, tail_r, next_reg)), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs2, next_reg) == FP.pack_word(2n+p, WCon{b, w}) : Word(64n)},
               FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, next_reg), Pg.Program.word(2n+p, WCon{b, w}))))):
  +dst = next_reg
  +len_r = {1n+next_reg : Nat}
  +bits_r = {2n+next_reg : Nat}
  +b_val_r = {3n+next_reg : Nat}
  +tw = FP.pack_word(1n+p, w)
  +len4 = Sd.Word.from_nat(4n, 1n+p)
  +bits8 = Sd.Word.resize(1n+p, 8n, w)
  +is_true = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{bit_r}, Fl.Flat.imm_nullary(Lo.Lower.lab.true())} : Ir.Bir.Expr}
  +is_false = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{bit_r}, Fl.Flat.imm_nullary(Lo.Lower.lab.false())} : Ir.Bir.Expr}
  +bit_ok = {Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_true, is_false} : Ir.Bir.Expr}
  +is_wnil = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tail_r}, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())} : Ir.Bir.Expr}
  +is_int = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{tail_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(2)}} : Ir.Bir.Expr}
  +tail_len = {Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{tail_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(11)}} : Ir.Bir.Expr}
  +tail_int_ok = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, is_int,
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, tail_len, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}} : Ir.Bir.Expr}
  +cond = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, bit_ok, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}} : Ir.Bir.Expr}
  # Show `tw != pack_nullary(wnil)` (tag 2 != tag 6!)
  +htw_ne_wnil = FP.eval_eq_ne(tw, FP.pack_nullary(Lo.Lower.lab.wnil()), heq =>
    (%Equal.trans(Word(3n), FP.tag3_int(), Sd.Word.low(3n, 61n, tw), FP.tag3_nullary(),
       Equal.sym(Word(3n), Sd.Word.low(3n, 61n, tw), FP.tag3_int(), FP.low3_pack_raw(len4, bits8, FP.tag3_int(), False{})),
       Equal.trans(Word(3n), Sd.Word.low(3n, 61n, tw), Sd.Word.low(3n, 61n, FP.pack_nullary(Lo.Lower.lab.wnil())), FP.tag3_nullary(),
         Equal.cong(Word(64n), Word(3n), x => Sd.Word.low(3n, 61n, x), tw, FP.pack_nullary(Lo.Lower.lab.wnil()), heq),
         FP.nullary_lo3(Lo.Lower.lab.wnil()))) : FP.is_tag3_int(_);
     Unit{}))
  # Show `(tw & 7) == 2` and `(tw >> 11) < 8`
  +htw_and7 = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, tw, Lo.Lower.w64(7)),
    Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, tw), Word.zero(61n)),
    Lo.Lower.w64(2),
    FP.eval_and_7_eq_lo3(tw),
    Equal.cong(Word(3n), Word(64n), t3 => Sd.Word.cat(3n, 61n, t3, Word.zero(61n)),
      Sd.Word.low(3n, 61n, tw), FP.tag3_int(), FP.low3_pack_raw(len4, bits8, FP.tag3_int(), False{})))
  +htw_is_int = Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(2)),
                  Sm.Sem.eval_op(Ir.Bir.Op.and{}, tw, Lo.Lower.w64(7)), Lo.Lower.w64(2), htw_and7)
  +htw_shr11 = FP.pack_word_shr11(len4, bits8)
  +hlt8 = FP.wcon_len_lt8(p, hp)
  +hadd1 = FP.wcon_len_add1(p, hp)
  +htw_lt8 = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8)),
    Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sd.Word.cat(4n, 60n, len4, Word.zero(60n)), Lo.Lower.w64(8)),
    Lo.Lower.w64(1),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, x, Lo.Lower.w64(8)),
      Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Sd.Word.cat(4n, 60n, len4, Word.zero(60n)), htw_shr11),
    hlt8)
  +htw_int_ok = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{},
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, tw, Lo.Lower.w64(7)), Lo.Lower.w64(2)),
      Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8))),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Lo.Lower.w64(1)),
    Lo.Lower.w64(1),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.and{},
        Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, tw, Lo.Lower.w64(7)), Lo.Lower.w64(2)),
        Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8))),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1),
        Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8))),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Lo.Lower.w64(1)),
      Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x,
        Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8))),
        Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, tw, Lo.Lower.w64(7)), Lo.Lower.w64(2)), Lo.Lower.w64(1), htw_is_int),
      Equal.cong(Word(64n), Word(64n), y => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), y),
        Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8)), Lo.Lower.w64(1), htw_lt8)),
    {==})
  +ebit_ok = Equal.trans(Word(64n), Sm.Sem.eval_expr(bit_ok, regs, mem),
    Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, FP.bit_nullary(b), FP.pack_nullary(Lo.Lower.lab.true())),
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, FP.bit_nullary(b), FP.pack_nullary(Lo.Lower.lab.false()))),
    Lo.Lower.w64(1),
    Equal.cong(Word(64n), Word(64n), v => Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, v, FP.pack_nullary(Lo.Lower.lab.true())),
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, v, FP.pack_nullary(Lo.Lower.lab.false()))),
      Sm.Sem.reg_get(regs, bit_r), FP.bit_nullary(b), hb),
    FP.wcon_bit_ok(b))
  +etail_or = Equal.trans(Word(64n),
    Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}, regs, mem),
    Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, tw, FP.pack_nullary(Lo.Lower.lab.wnil())),
      Sm.Sem.eval_op(Ir.Bir.Op.and{},
        Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, tw, Lo.Lower.w64(7)), Lo.Lower.w64(2)),
        Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8)))),
    Lo.Lower.w64(1),
    Equal.cong(Word(64n), Word(64n), t => Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, t, FP.pack_nullary(Lo.Lower.lab.wnil())),
      Sm.Sem.eval_op(Ir.Bir.Op.and{},
        Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, t, Lo.Lower.w64(7)), Lo.Lower.w64(2)),
        Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, t, Lo.Lower.w64(11)), Lo.Lower.w64(8)))),
      Sm.Sem.reg_get(regs, tail_r), tw, ht),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.or{},
        Sm.Sem.eval_op(Ir.Bir.Op.eq{}, tw, FP.pack_nullary(Lo.Lower.lab.wnil())),
        Sm.Sem.eval_op(Ir.Bir.Op.and{},
          Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, tw, Lo.Lower.w64(7)), Lo.Lower.w64(2)),
          Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8)))),
      Sm.Sem.eval_op(Ir.Bir.Op.or{}, Word.zero(64n), Lo.Lower.w64(1)),
      Lo.Lower.w64(1),
      Equal.trans(Word(64n),
        Sm.Sem.eval_op(Ir.Bir.Op.or{},
          Sm.Sem.eval_op(Ir.Bir.Op.eq{}, tw, FP.pack_nullary(Lo.Lower.lab.wnil())),
          Sm.Sem.eval_op(Ir.Bir.Op.and{},
            Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, tw, Lo.Lower.w64(7)), Lo.Lower.w64(2)),
            Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8)))),
        Sm.Sem.eval_op(Ir.Bir.Op.or{}, Word.zero(64n),
          Sm.Sem.eval_op(Ir.Bir.Op.and{},
            Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, tw, Lo.Lower.w64(7)), Lo.Lower.w64(2)),
            Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8)))),
        Sm.Sem.eval_op(Ir.Bir.Op.or{}, Word.zero(64n), Lo.Lower.w64(1)),
        Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.or{}, x,
          Sm.Sem.eval_op(Ir.Bir.Op.and{},
            Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, tw, Lo.Lower.w64(7)), Lo.Lower.w64(2)),
            Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8)))),
          Sm.Sem.eval_op(Ir.Bir.Op.eq{}, tw, FP.pack_nullary(Lo.Lower.lab.wnil())), Word.zero(64n), htw_ne_wnil),
        Equal.cong(Word(64n), Word(64n), y => Sm.Sem.eval_op(Ir.Bir.Op.or{}, Word.zero(64n), y),
          Sm.Sem.eval_op(Ir.Bir.Op.and{},
            Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, tw, Lo.Lower.w64(7)), Lo.Lower.w64(2)),
            Sm.Sem.eval_op(Ir.Bir.Op.lt_u{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(8))),
          Lo.Lower.w64(1), htw_int_ok)),
      {==}))
  +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(cond, regs, mem)),
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Lo.Lower.w64(1))), True{},
    Equal.cong(Word(64n), Bool, v => Sm.Sem.is_nonzero(v),
      Sm.Sem.eval_expr(cond, regs, mem), Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Lo.Lower.w64(1)),
      Equal.trans(Word(64n),
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_expr(bit_ok, regs, mem),
          Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}, regs, mem)),
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1),
          Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}, regs, mem)),
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Lo.Lower.w64(1)),
        Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x,
          Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}, regs, mem)),
          Sm.Sem.eval_expr(bit_ok, regs, mem), Lo.Lower.w64(1), ebit_ok),
        Equal.cong(Word(64n), Word(64n), y => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), y),
          Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}, regs, mem), Lo.Lower.w64(1), etail_or))),
    {==})
  +new_len4 = Sd.Word.from_nat(4n, 2n+p)
  +new_bits8 = {WCon{b, Sd.Word.resize(1n+p, 7n, w)} : Word(8n)}
  +regs1 = Sm.Sem.reg_set(regs, b_val_r, FP.bit_w64(b))
  +regs2 = Sm.Sem.reg_set(regs1, len_r, Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n)))
  +regs3 = Sm.Sem.reg_set(regs2, bits_r, Sd.Word.cat(8n, 56n, new_bits8, Word.zero(56n)))
  +regs4 = Sm.Sem.reg_set(regs3, dst, FP.pack_word(2n+p, WCon{b, w}))
  +ebv = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.reg_get(regs, bit_r), FP.pack_nullary(Lo.Lower.lab.true())),
    Sm.Sem.eval_op(Ir.Bir.Op.eq{}, FP.bit_nullary(b), FP.pack_nullary(Lo.Lower.lab.true())),
    FP.bit_w64(b),
    Equal.cong(Word(64n), Word(64n), v => Sm.Sem.eval_op(Ir.Bir.Op.eq{}, v, FP.pack_nullary(Lo.Lower.lab.true())),
      Sm.Sem.reg_get(regs, bit_r), FP.bit_nullary(b), hb),
    FP.wcon_bit_val(b))
  +e1 = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{b_val_r, is_true}, regs, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, b_val_r, Sm.Sem.eval_expr(is_true, regs, mem)), mem},
          Sm.Bir.Step.cont{regs1, mem},
          BSp.BSp.exec_to_set(~on_call, b_val_r, is_true, regs, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, b_val_r, v), mem},
            Sm.Sem.eval_expr(is_true, regs, mem), FP.bit_w64(b), ebv))
  +hne_bv_tail = Bp.BirP.lt_ne(tail_r, b_val_r, Bp.BirP.lt_step(tail_r, 2n+next_reg, Bp.BirP.lt_step(tail_r, 1n+next_reg, Bp.BirP.lt_step(tail_r, next_reg, hlt_tail))))
  +ht1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, tail_r), Sm.Sem.reg_get(regs, tail_r), tw,
           Bp.BirP.reg_get_set_other(regs, b_val_r, tail_r, FP.bit_w64(b))(hne_bv_tail), ht)
  +hnot_wnil = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.reg_get(regs1, tail_r), FP.pack_nullary(Lo.Lower.lab.wnil()))),
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, tw, FP.pack_nullary(Lo.Lower.lab.wnil()))),
    False{},
    Equal.cong(Word(64n), Bool, t => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, t, FP.pack_nullary(Lo.Lower.lab.wnil()))),
      Sm.Sem.reg_get(regs1, tail_r), tw, ht1),
    Equal.cong(Word(64n), Bool, v => Sm.Sem.is_nonzero(v),
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, tw, FP.pack_nullary(Lo.Lower.lab.wnil())), Word.zero(64n), htw_ne_wnil))
  +elen_e = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.add{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs1, tail_r), Lo.Lower.w64(11)), Lo.Lower.w64(1)),
    Sm.Sem.eval_op(Ir.Bir.Op.add{}, Sd.Word.cat(4n, 60n, len4, Word.zero(60n)), Lo.Lower.w64(1)),
    Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n)),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.add{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs1, tail_r), Lo.Lower.w64(11)), Lo.Lower.w64(1)),
      Sm.Sem.eval_op(Ir.Bir.Op.add{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Lo.Lower.w64(1)),
      Sm.Sem.eval_op(Ir.Bir.Op.add{}, Sd.Word.cat(4n, 60n, len4, Word.zero(60n)), Lo.Lower.w64(1)),
      Equal.cong(Word(64n), Word(64n), t => Sm.Sem.eval_op(Ir.Bir.Op.add{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, t, Lo.Lower.w64(11)), Lo.Lower.w64(1)),
        Sm.Sem.reg_get(regs1, tail_r), tw, ht1),
      Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.add{}, x, Lo.Lower.w64(1)),
        Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(11)), Sd.Word.cat(4n, 60n, len4, Word.zero(60n)), htw_shr11)),
    hadd1)
  +e2a = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, tail_len, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
           regs1, mem,
           Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, len_r, Sm.Sem.eval_op(Ir.Bir.Op.add{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs1, tail_r), Lo.Lower.w64(11)), Lo.Lower.w64(1))), mem},
           Sm.Bir.Step.cont{regs2, mem},
           BSp.BSp.exec_to_set(~on_call, len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, tail_len, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, regs1, mem),
           Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, len_r, v), mem},
             Sm.Sem.eval_op(Ir.Bir.Op.add{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs1, tail_r), Lo.Lower.w64(11)), Lo.Lower.w64(1)),
             Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n)), elen_e))
  +hne_len_tail = Bp.BirP.lt_ne(tail_r, len_r, Bp.BirP.lt_step(tail_r, next_reg, hlt_tail))
  +ht2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, tail_r), Sm.Sem.reg_get(regs1, tail_r), tw,
           Bp.BirP.reg_get_set_other(regs1, len_r, tail_r, Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n)))(hne_len_tail), ht1)
  +hne_len_bv = Bp.BirP.lt_ne(len_r, b_val_r, Bp.BirP.lt_step(len_r, 2n+next_reg, Bp.BirP.lt_succ_self(len_r)))
  +hbv2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, b_val_r), Sm.Sem.reg_get(regs1, b_val_r), FP.bit_w64(b),
            Bp.BirP.reg_get_set_other(regs1, len_r, b_val_r, Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n)))(BSp.BSp.nat_ne_sym(b_val_r, len_r, hne_len_bv)),
            Bp.BirP.reg_get_set_same(regs, b_val_r, FP.bit_w64(b)))
  +bits_e = {Ir.Bir.Expr.op{Ir.Bir.Op.or{},
    Ir.Bir.Expr.get{b_val_r},
    Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{tail_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(255)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Expr}
  +ebits = Equal.trans(Word(64n),
    Sm.Sem.eval_expr(bits_e, regs2, mem),
    Sm.Sem.eval_op(Ir.Bir.Op.or{}, FP.bit_w64(b),
      Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(8n, 56n, Sd.Word.cat(7n, 1n, Sd.Word.resize(1n+p, 7n, w), WCon{False{}, WNil{}}), Word.zero(56n)), Lo.Lower.w64(1))),
    Sd.Word.cat(8n, 56n, new_bits8, Word.zero(56n)),
    Equal.trans(Word(64n),
      Sm.Sem.eval_expr(bits_e, regs2, mem),
      Sm.Sem.eval_op(Ir.Bir.Op.or{}, FP.bit_w64(b),
        Sm.Sem.eval_op(Ir.Bir.Op.shl{},
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(3)), Lo.Lower.w64(255)),
          Lo.Lower.w64(1))),
      Sm.Sem.eval_op(Ir.Bir.Op.or{}, FP.bit_w64(b),
        Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(8n, 56n, Sd.Word.cat(7n, 1n, Sd.Word.resize(1n+p, 7n, w), WCon{False{}, WNil{}}), Word.zero(56n)), Lo.Lower.w64(1))),
      Equal.trans(Word(64n),
        Sm.Sem.eval_expr(bits_e, regs2, mem),
        Sm.Sem.eval_op(Ir.Bir.Op.or{}, FP.bit_w64(b),
          Sm.Sem.eval_op(Ir.Bir.Op.shl{},
            Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs2, tail_r), Lo.Lower.w64(3)), Lo.Lower.w64(255)),
            Lo.Lower.w64(1))),
        Sm.Sem.eval_op(Ir.Bir.Op.or{}, FP.bit_w64(b),
          Sm.Sem.eval_op(Ir.Bir.Op.shl{},
            Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(3)), Lo.Lower.w64(255)),
            Lo.Lower.w64(1))),
        Equal.cong(Word(64n), Word(64n), bv => Sm.Sem.eval_op(Ir.Bir.Op.or{}, bv,
          Sm.Sem.eval_op(Ir.Bir.Op.shl{},
            Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs2, tail_r), Lo.Lower.w64(3)), Lo.Lower.w64(255)),
            Lo.Lower.w64(1))),
          Sm.Sem.reg_get(regs2, b_val_r), FP.bit_w64(b), hbv2),
        Equal.cong(Word(64n), Word(64n), t => Sm.Sem.eval_op(Ir.Bir.Op.or{}, FP.bit_w64(b),
          Sm.Sem.eval_op(Ir.Bir.Op.shl{},
            Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, t, Lo.Lower.w64(3)), Lo.Lower.w64(255)),
            Lo.Lower.w64(1))),
          Sm.Sem.reg_get(regs2, tail_r), tw, ht2)),
      Equal.cong(Word(64n), Word(64n), b8 => Sm.Sem.eval_op(Ir.Bir.Op.or{}, FP.bit_w64(b), Sm.Sem.eval_op(Ir.Bir.Op.shl{}, b8, Lo.Lower.w64(1))),
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(3)), Lo.Lower.w64(255)),
        Sd.Word.cat(8n, 56n, Sd.Word.cat(7n, 1n, Sd.Word.resize(1n+p, 7n, w), WCon{False{}, WNil{}}), Word.zero(56n)),
        Equal.trans(Word(64n),
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, tw, Lo.Lower.w64(3)), Lo.Lower.w64(255)),
          Sd.Word.cat(8n, 56n, bits8, Word.zero(56n)),
          Sd.Word.cat(8n, 56n, Sd.Word.cat(7n, 1n, Sd.Word.resize(1n+p, 7n, w), WCon{False{}, WNil{}}), Word.zero(56n)),
          FP.pack_word_bits_shr3(len4, bits8),
          Equal.cong(Word(8n), Word(64n), x => Sd.Word.cat(8n, 56n, x, Word.zero(56n)),
            bits8, Sd.Word.cat(7n, 1n, Sd.Word.resize(1n+p, 7n, w), WCon{False{}, WNil{}}), FP.resize_lt8_hi0(p, hp, w))))),
    FP.wcon_shift_bits(b, Sd.Word.resize(1n+p, 7n, w)))
  +e2b = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{bits_r, bits_e}, regs2, mem,
           Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, bits_r, Sm.Sem.eval_expr(bits_e, regs2, mem)), mem},
           Sm.Bir.Step.cont{regs3, mem},
           BSp.BSp.exec_to_set(~on_call, bits_r, bits_e, regs2, mem),
           Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, bits_r, v), mem},
             Sm.Sem.eval_expr(bits_e, regs2, mem), Sd.Word.cat(8n, 56n, new_bits8, Word.zero(56n)), ebits))
  +else_s = Ir.Bir.do([
    Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, tail_len, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    Ir.Bir.Stmt.set{bits_r, bits_e}
  ])
  +e2 = BSp.BSp.exec_to_if_false(~on_call, is_wnil,
          Ir.Bir.do([Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}}]),
          else_s, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, hnot_wnil,
          FP.exec_to_cont_seq(~on_call,
            Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, tail_len, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
            Ir.Bir.Stmt.set{bits_r, bits_e}, regs1, mem, regs2, mem, regs3, mem, e2a, e2b))
  +hlen3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, len_r), Sm.Sem.reg_get(regs2, len_r),
             Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n)),
             Bp.BirP.reg_get_set_other(regs2, bits_r, len_r, Sd.Word.cat(8n, 56n, new_bits8, Word.zero(56n)))(Bp.BirP.lt_ne(len_r, bits_r, Bp.BirP.lt_succ_self(len_r))),
             Bp.BirP.reg_get_set_same(regs1, len_r, Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n))))
  +hbits3 = Bp.BirP.reg_get_set_same(regs2, bits_r, Sd.Word.cat(8n, 56n, new_bits8, Word.zero(56n)))
  +pack_e = {Ir.Bir.Expr.op{Ir.Bir.Op.or{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.or{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        Ir.Bir.Expr.get{bits_r}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(2)}} : Ir.Bir.Expr}
  +epack = Equal.trans(Word(64n),
    Sm.Sem.eval_expr(pack_e, regs3, mem),
    Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.shl{},
        Sm.Sem.eval_op(Ir.Bir.Op.or{},
          Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n)), Lo.Lower.w64(8)),
          Sd.Word.cat(8n, 56n, new_bits8, Word.zero(56n))),
        Lo.Lower.w64(3)),
      Lo.Lower.w64(2)),
    FP.pack_word(2n+p, WCon{b, w}),
    Equal.trans(Word(64n),
      Sm.Sem.eval_expr(pack_e, regs3, mem),
      Sm.Sem.eval_op(Ir.Bir.Op.or{},
        Sm.Sem.eval_op(Ir.Bir.Op.shl{},
          Sm.Sem.eval_op(Ir.Bir.Op.or{},
            Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n)), Lo.Lower.w64(8)),
            Sm.Sem.reg_get(regs3, bits_r)),
          Lo.Lower.w64(3)),
        Lo.Lower.w64(2)),
      Sm.Sem.eval_op(Ir.Bir.Op.or{},
        Sm.Sem.eval_op(Ir.Bir.Op.shl{},
          Sm.Sem.eval_op(Ir.Bir.Op.or{},
            Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n)), Lo.Lower.w64(8)),
            Sd.Word.cat(8n, 56n, new_bits8, Word.zero(56n))),
          Lo.Lower.w64(3)),
        Lo.Lower.w64(2)),
      Equal.cong(Word(64n), Word(64n), lv =>
        Sm.Sem.eval_op(Ir.Bir.Op.or{},
          Sm.Sem.eval_op(Ir.Bir.Op.shl{},
            Sm.Sem.eval_op(Ir.Bir.Op.or{},
              Sm.Sem.eval_op(Ir.Bir.Op.shl{}, lv, Lo.Lower.w64(8)), Sm.Sem.reg_get(regs3, bits_r)),
            Lo.Lower.w64(3)),
          Lo.Lower.w64(2)),
        Sm.Sem.reg_get(regs3, len_r), Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n)), hlen3),
      Equal.cong(Word(64n), Word(64n), bv =>
        Sm.Sem.eval_op(Ir.Bir.Op.or{},
          Sm.Sem.eval_op(Ir.Bir.Op.shl{},
            Sm.Sem.eval_op(Ir.Bir.Op.or{},
              Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(4n, 60n, new_len4, Word.zero(60n)), Lo.Lower.w64(8)), bv),
            Lo.Lower.w64(3)),
          Lo.Lower.w64(2)),
        Sm.Sem.reg_get(regs3, bits_r), Sd.Word.cat(8n, 56n, new_bits8, Word.zero(56n)), hbits3)),
    FP.pack_word_alu(new_len4, new_bits8))
  +e3 = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{dst, pack_e}, regs3, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs3, dst, Sm.Sem.eval_expr(pack_e, regs3, mem)), mem},
          Sm.Bir.Step.cont{regs4, mem},
          BSp.BSp.exec_to_set(~on_call, dst, pack_e, regs3, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs3, dst, v), mem},
            Sm.Sem.eval_expr(pack_e, regs3, mem), FP.pack_word(2n+p, WCon{b, w}), epack))
  +epack_s = FP.exec_to_cont_seq(~on_call, Ir.Bir.Stmt.set{b_val_r, is_true},
               Ir.Bir.Stmt.seq{Ir.Bir.Stmt.if{is_wnil,
                 Ir.Bir.do([Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}}]),
                 else_s}, Ir.Bir.Stmt.set{dst, pack_e}},
               regs, mem, regs1, mem, regs4, mem, e1,
               FP.exec_to_cont_seq(~on_call,
                 Ir.Bir.Stmt.if{is_wnil,
                   Ir.Bir.do([Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}}]),
                   else_s},
                 Ir.Bir.Stmt.set{dst, pack_e}, regs1, mem, regs3, mem, regs4, mem, e2, e3))
  +fb = Fl.Flat.emit_flat_alloc(reuse, Lo.Lower.lab.wcon(), [bit_r, tail_r], 4n+next_reg)
  +efull = BSp.BSp.exec_to_if_true(~on_call, cond,
             Ir.Bir.do([
               Ir.Bir.Stmt.set{b_val_r, is_true},
               Ir.Bir.Stmt.if{is_wnil,
                 Ir.Bir.do([Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}}]),
                 else_s},
               Ir.Bir.Stmt.set{dst, pack_e}
             ]),
             Ir.Bir.Stmt.seq{FP.out_stmt(fb), Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{Lo.Lower.out_reg(fb)}}},
             regs, mem, Sm.Bir.Step.cont{regs4, mem}, hcond, epack_s)
  +hdst4 = Bp.BirP.reg_get_set_same(regs3, dst, FP.pack_word(2n+p, WCon{b, w}))
  (regs4, (efull, (hdst4,
    %Equal.sym(Word(64n), Sm.Sem.reg_get(regs4, dst), FP.pack_word(2n+p, WCon{b, w}), hdst4) :
      FP.ValRel(labs, mem, _, Pg.Program.word(2n+p, WCon{b, w}));
    FP.val_rel_word(labs, mem, 1n+p, hp, WCon{b, w}))))

# --- 2.4 `Flat.emit_extract_tag` ---

# Tag 6 (`ImmNullary(lid)`) -> `tag_r = ImmLab(lid)`.
def FP.extract_tag_nullary(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +sr: Nat, +tag_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +lid: U32,
  +hsr: {Sm.Sem.reg_get(regs, sr) == FP.pack_nullary(lid) : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_extract_tag(sr, tag_r), regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())), mem}):
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}} : Ir.Bir.Expr}
  +eand = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_nullary(lid), Lo.Lower.w64(7)),
    Lo.Lower.w64(Fl.Flat.tag.nullary()),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.and{}, w, Lo.Lower.w64(7)),
      Sm.Sem.reg_get(regs, sr), FP.pack_nullary(lid), hsr),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_nullary(lid), Lo.Lower.w64(7)),
      Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, FP.pack_nullary(lid)), Word.zero(61n)),
      Lo.Lower.w64(Fl.Flat.tag.nullary()),
      FP.eval_and_7_eq_lo3(FP.pack_nullary(lid)),
      Equal.cong(Word(3n), Word(64n), t3 => Sd.Word.cat(3n, 61n, t3, Word.zero(61n)),
        Sd.Word.low(3n, 61n, FP.pack_nullary(lid)), FP.tag3_nullary(), FP.nullary_lo3(lid))))
  +hc = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(Fl.Flat.tag.nullary()))),
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
          Lo.Lower.w64(Fl.Flat.tag.nullary()), eand)
  +etag = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Ir.Bir.u64(4294967288, 4294967295)),
      Lo.Lower.w64(1)),
    Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_nullary(lid), Ir.Bir.u64(4294967288, 4294967295)),
      Lo.Lower.w64(1)),
    Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, w, Ir.Bir.u64(4294967288, 4294967295)), Lo.Lower.w64(1)),
      Sm.Sem.reg_get(regs, sr), FP.pack_nullary(lid), hsr),
    FP.nullary_to_imm_lab(lid))
  +eset = FP.exec_to_cast(~on_call,
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    regs, mem,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Ir.Bir.u64(4294967288, 4294967295)), Lo.Lower.w64(1))), mem},
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())), mem},
    BSp.BSp.exec_to_set(~on_call, tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, regs, mem),
    Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, v), mem},
      Sm.Sem.eval_op(Ir.Bir.Op.or{},
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Ir.Bir.u64(4294967288, 4294967295)), Lo.Lower.w64(1)),
      Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()), etag))
  BSp.BSp.exec_to_if_true(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(Fl.Flat.tag.nullary())}},
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Stmt.set{tag_r, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.eqz{lo3}, Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
        Ir.Bir.Stmt.halt{2}
      }
    },
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())), mem},
    hc, eset)

# Tag 2 (unboxed `Word(1..8)`) -> `tag_r = ImmLab(WCon)`.
def FP.extract_tag_word(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +sr: Nat, +tag_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +n: Nat, +w: Word(n),
  hsr: {Sm.Sem.reg_get(regs, sr) == FP.pack_word(n, w) : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_extract_tag(sr, tag_r), regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wcon()), Vl.Val.tag.lab())), mem}):
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}} : Ir.Bir.Expr}
  +eand = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_word(n, w), Lo.Lower.w64(7)),
    Lo.Lower.w64(2),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Lo.Lower.w64(7)),
      Sm.Sem.reg_get(regs, sr), FP.pack_word(n, w), hsr),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_word(n, w), Lo.Lower.w64(7)),
      Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, FP.pack_word(n, w)), Word.zero(61n)),
      Lo.Lower.w64(2),
      FP.eval_and_7_eq_lo3(FP.pack_word(n, w)),
      Equal.cong(Word(3n), Word(64n), t3 => Sd.Word.cat(3n, 61n, t3, Word.zero(61n)),
        Sd.Word.low(3n, 61n, FP.pack_word(n, w)), FP.tag3_int(),
        FP.low3_pack_raw(Sd.Word.from_nat(4n, n), Sd.Word.resize(n, 8n, w), FP.tag3_int(), False{}))))
  +hc1 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(Fl.Flat.tag.nullary()))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(2), eand)
  +hc2 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(2))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(2), eand)
  BSp.BSp.exec_to_if_false(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(Fl.Flat.tag.nullary())}},
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Stmt.set{tag_r, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.eqz{lo3}, Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
        Ir.Bir.Stmt.halt{2}
      }
    },
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wcon()), Vl.Val.tag.lab())), mem},
    hc1,
    BSp.BSp.exec_to_if_true(~on_call,
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Stmt.set{tag_r, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.eqz{lo3}, Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
        Ir.Bir.Stmt.halt{2}
      },
      regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wcon()), Vl.Val.tag.lab())), mem},
      hc2,
      BSp.BSp.exec_to_set(~on_call, tag_r, Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), regs, mem)))

# Tag 0 non-null heap node (flat `flags = 18` ctor OR legacy `Tup`) -> `tag_r = load64(mem, sr+8)`.
def FP.extract_tag_heap(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +sr: Nat, +tag_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hsr: {Sm.Sem.reg_get(regs, sr) == p : Word(64n)},
  hal: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool}
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_extract_tag(sr, tag_r), regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8))), mem}):
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}} : Ir.Bir.Expr}
  +eand = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, Lo.Lower.w64(7)),
    Word.zero(64n),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Lo.Lower.w64(7)),
      Sm.Sem.reg_get(regs, sr), p, hsr),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, Lo.Lower.w64(7)),
      Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, p), Word.zero(61n)),
      Word.zero(64n),
      FP.eval_and_7_eq_lo3(p),
      Equal.cong(Word(3n), Word(64n), t3 => Sd.Word.cat(3n, 61n, t3, Word.zero(61n)),
        Sd.Word.low(3n, 61n, p), Word.zero(3n), hal)))
  +hc1 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(Fl.Flat.tag.nullary()))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Word.zero(64n), eand)
  +hc2 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(2))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Word.zero(64n), eand)
  +ene = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.ne{}, Sm.Sem.reg_get(regs, sr), Word.zero(64n)),
    Sm.Sem.eval_op(Ir.Bir.Op.ne{}, p, Word.zero(64n)),
    Lo.Lower.w64(1),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.ne{}, x, Word.zero(64n)),
      Sm.Sem.reg_get(regs, sr), p, hsr),
    FP.eval_ne_nonzero(p, hnn))
  +hc3 = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.and{},
      Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)))),
      Sm.Sem.eval_op(Ir.Bir.Op.ne{}, Sm.Sem.reg_get(regs, sr), Word.zero(64n)))),
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Lo.Lower.w64(1))),
    True{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
      Sm.Sem.eval_op(Ir.Bir.Op.and{},
        Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)))),
        Sm.Sem.eval_op(Ir.Bir.Op.ne{}, Sm.Sem.reg_get(regs, sr), Word.zero(64n))),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Lo.Lower.w64(1)),
      Equal.trans(Word(64n),
        Sm.Sem.eval_op(Ir.Bir.Op.and{},
          Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)))),
          Sm.Sem.eval_op(Ir.Bir.Op.ne{}, Sm.Sem.reg_get(regs, sr), Word.zero(64n))),
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Sm.Sem.eval_op(Ir.Bir.Op.ne{}, Sm.Sem.reg_get(regs, sr), Word.zero(64n))),
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), Lo.Lower.w64(1)),
        Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, x)),
          Sm.Sem.eval_op(Ir.Bir.Op.ne{}, Sm.Sem.reg_get(regs, sr), Word.zero(64n))),
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Word.zero(64n), eand),
        Equal.cong(Word(64n), Word(64n), y => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Lo.Lower.w64(1), y),
          Sm.Sem.eval_op(Ir.Bir.Op.ne{}, Sm.Sem.reg_get(regs, sr), Word.zero(64n)), Lo.Lower.w64(1), ene))),
    {==})
  +eset = FP.exec_to_cast(~on_call,
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}}, regs, mem,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 8))), mem},
    Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8))), mem},
    BSp.BSp.exec_to_set(~on_call, tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}, regs, mem),
    Equal.cong(Word(64n), Sm.Bir.Step, q => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Sm.Sem.load64(mem, Sm.Sem.addr32(q, 8))), mem},
      Sm.Sem.reg_get(regs, sr), p, hsr))
  BSp.BSp.exec_to_if_false(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(Fl.Flat.tag.nullary())}},
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Stmt.set{tag_r, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.eqz{lo3}, Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
        Ir.Bir.Stmt.halt{2}
      }
    },
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8))), mem},
    hc1,
    BSp.BSp.exec_to_if_false(~on_call,
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Stmt.set{tag_r, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.eqz{lo3}, Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
        Ir.Bir.Stmt.halt{2}
      },
      regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8))), mem},
      hc2,
      BSp.BSp.exec_to_if_true(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.eqz{lo3}, Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
        Ir.Bir.Stmt.halt{2},
        regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tag_r, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8))), mem},
        hc3, eset)))

# Null pointer -> `halt{2}`.
def FP.extract_tag_halt_null(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +sr: Nat, +tag_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hz: {Sm.Sem.reg_get(regs, sr) == Word.zero(64n) : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_extract_tag(sr, tag_r), regs, mem, Sm.Bir.Step.halt{2, mem}):
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}} : Ir.Bir.Expr}
  +hc1 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, w, Lo.Lower.w64(7)), Lo.Lower.w64(Fl.Flat.tag.nullary()))),
           Sm.Sem.reg_get(regs, sr), Word.zero(64n), hz)
  +hc2 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, w, Lo.Lower.w64(7)), Lo.Lower.w64(2))),
           Sm.Sem.reg_get(regs, sr), Word.zero(64n), hz)
  +hc3 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.and{},
           Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.eval_op(Ir.Bir.Op.and{}, w, Lo.Lower.w64(7)))),
           Sm.Sem.eval_op(Ir.Bir.Op.ne{}, w, Word.zero(64n)))),
           Sm.Sem.reg_get(regs, sr), Word.zero(64n), hz)
  BSp.BSp.exec_to_if_false(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(Fl.Flat.tag.nullary())}},
    Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Stmt.set{tag_r, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.eqz{lo3}, Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
        Ir.Bir.Stmt.halt{2}
      }
    },
    regs, mem, Sm.Bir.Step.halt{2, mem}, hc1,
    BSp.BSp.exec_to_if_false(~on_call,
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Stmt.set{tag_r, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.eqz{lo3}, Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
        Ir.Bir.Stmt.halt{2}
      },
      regs, mem, Sm.Bir.Step.halt{2, mem}, hc2,
      BSp.BSp.exec_to_if_false(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.eqz{lo3}, Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
        Ir.Bir.Stmt.set{tag_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
        Ir.Bir.Stmt.halt{2},
        regs, mem, Sm.Bir.Step.halt{2, mem}, hc3,
        BSp.BSp.exec_to_halt(~on_call, 2, regs, mem))))

# --- 2.5 `Flat.emit_prj_setup` (All 4 Tag Paths: 6, 2, 7 lo/hi, 0 Heap) ---

def FP.cursor_bit20(len4: Word(4n), bits8: Word(8n), chi: Bool) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_word_raw(len4, bits8, FP.tag3_cursor(), chi), Lo.Lower.w64(1048576))
    == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{chi, Word.zero(43n)}) : Word(64n)}:
  match len4 bits8 chi:
    case WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WNil{}}}}}
         WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} True{}:
      %Equal.sym(Bool, Bool.and(x0, False{}), False{}, FP.bool_and_f(x0)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(x1, False{}), WCon{Bool.and(x2, False{}), WCon{Bool.and(x3, False{}),
          WCon{Bool.and(x4, False{}), WCon{Bool.and(x5, False{}), WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x1, False{}), False{}, FP.bool_and_f(x1)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(x2, False{}), WCon{Bool.and(x3, False{}),
          WCon{Bool.and(x4, False{}), WCon{Bool.and(x5, False{}), WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x2, False{}), False{}, FP.bool_and_f(x2)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(x3, False{}),
          WCon{Bool.and(x4, False{}), WCon{Bool.and(x5, False{}), WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x3, False{}), False{}, FP.bool_and_f(x3)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_,
          WCon{Bool.and(x4, False{}), WCon{Bool.and(x5, False{}), WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x4, False{}), False{}, FP.bool_and_f(x4)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{_, WCon{Bool.and(x5, False{}), WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x5, False{}), False{}, FP.bool_and_f(x5)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{_, WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x6, False{}), False{}, FP.bool_and_f(x6)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x7, False{}), False{}, FP.bool_and_f(x7)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{_,
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(l0, False{}), False{}, FP.bool_and_f(l0)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{_, WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(l1, False{}), False{}, FP.bool_and_f(l1)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{_, WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(l2, False{}), False{}, FP.bool_and_f(l2)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      %Equal.sym(Bool, Bool.and(l3, False{}), False{}, FP.bool_and_f(l3)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{_,
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}) : Word(64n)}
      {==}
    case WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WNil{}}}}}
         WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} False{}:
      %Equal.sym(Bool, Bool.and(x0, False{}), False{}, FP.bool_and_f(x0)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(x1, False{}), WCon{Bool.and(x2, False{}), WCon{Bool.and(x3, False{}),
          WCon{Bool.and(x4, False{}), WCon{Bool.and(x5, False{}), WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x1, False{}), False{}, FP.bool_and_f(x1)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(x2, False{}), WCon{Bool.and(x3, False{}),
          WCon{Bool.and(x4, False{}), WCon{Bool.and(x5, False{}), WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x2, False{}), False{}, FP.bool_and_f(x2)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(x3, False{}),
          WCon{Bool.and(x4, False{}), WCon{Bool.and(x5, False{}), WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x3, False{}), False{}, FP.bool_and_f(x3)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_,
          WCon{Bool.and(x4, False{}), WCon{Bool.and(x5, False{}), WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x4, False{}), False{}, FP.bool_and_f(x4)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{_, WCon{Bool.and(x5, False{}), WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x5, False{}), False{}, FP.bool_and_f(x5)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{_, WCon{Bool.and(x6, False{}), WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x6, False{}), False{}, FP.bool_and_f(x6)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(x7, False{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      %Equal.sym(Bool, Bool.and(x7, False{}), False{}, FP.bool_and_f(x7)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{_,
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      %Equal.sym(Bool, Bool.and(l0, False{}), False{}, FP.bool_and_f(l0)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{_, WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      %Equal.sym(Bool, Bool.and(l1, False{}), False{}, FP.bool_and_f(l1)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{_, WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      %Equal.sym(Bool, Bool.and(l2, False{}), False{}, FP.bool_and_f(l2)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(l3, False{}),
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      %Equal.sym(Bool, Bool.and(l3, False{}), False{}, FP.bool_and_f(l3)) :
        {WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{_,
          Word.zero(49n)}}}}}}}}}}}}}}}
          == Word.zero(64n) : Word(64n)}
      {==}

def FP.cursor0_or_bit20(len4: Word(4n), bits8: Word(8n)) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.or{}, FP.pack_word_raw(len4, bits8, FP.tag3_cursor(), False{}), Lo.Lower.w64(1048576))
    == FP.pack_word_raw(len4, bits8, FP.tag3_cursor(), True{}) : Word(64n)}:
  match len4 bits8:
    case WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WNil{}}}}}
         WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}}:
      %Equal.sym(Bool, Bool.or(x0, False{}), x0, FP.bool_or_f(x0)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{_, WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}),
          WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(l0, False{}), WCon{Bool.or(l1, False{}), WCon{Bool.or(l2, False{}), WCon{Bool.or(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x1, False{}), x1, FP.bool_or_f(x1)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{x0, WCon{_, WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}),
          WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(l0, False{}), WCon{Bool.or(l1, False{}), WCon{Bool.or(l2, False{}), WCon{Bool.or(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x2, False{}), x2, FP.bool_or_f(x2)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{x0, WCon{x1, WCon{_, WCon{Bool.or(x3, False{}),
          WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(l0, False{}), WCon{Bool.or(l1, False{}), WCon{Bool.or(l2, False{}), WCon{Bool.or(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x3, False{}), x3, FP.bool_or_f(x3)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{x0, WCon{x1, WCon{x2, WCon{_,
          WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(l0, False{}), WCon{Bool.or(l1, False{}), WCon{Bool.or(l2, False{}), WCon{Bool.or(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x4, False{}), x4, FP.bool_or_f(x4)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{_, WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(l0, False{}), WCon{Bool.or(l1, False{}), WCon{Bool.or(l2, False{}), WCon{Bool.or(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x5, False{}), x5, FP.bool_or_f(x5)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{_, WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}),
          WCon{Bool.or(l0, False{}), WCon{Bool.or(l1, False{}), WCon{Bool.or(l2, False{}), WCon{Bool.or(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x6, False{}), x6, FP.bool_or_f(x6)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{_, WCon{Bool.or(x7, False{}),
          WCon{Bool.or(l0, False{}), WCon{Bool.or(l1, False{}), WCon{Bool.or(l2, False{}), WCon{Bool.or(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(x7, False{}), x7, FP.bool_or_f(x7)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{x6, WCon{_,
          WCon{Bool.or(l0, False{}), WCon{Bool.or(l1, False{}), WCon{Bool.or(l2, False{}), WCon{Bool.or(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l0, False{}), l0, FP.bool_or_f(l0)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{_, WCon{Bool.or(l1, False{}), WCon{Bool.or(l2, False{}), WCon{Bool.or(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l1, False{}), l1, FP.bool_or_f(l1)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{l0, WCon{_, WCon{Bool.or(l2, False{}), WCon{Bool.or(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l2, False{}), l2, FP.bool_or_f(l2)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{l0, WCon{l1, WCon{_, WCon{Bool.or(l3, False{}),
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      %Equal.sym(Bool, Bool.or(l3, False{}), l3, FP.bool_or_f(l3)) :
        {WCon{True{}, WCon{True{}, WCon{True{}, WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{x6, WCon{x7,
          WCon{l0, WCon{l1, WCon{l2, WCon{_,
          Sd.Word.cat(5n, 44n, Word.zero(5n), WCon{True{}, Word.zero(43n)})}}}}}}}}}}}}}}}
          == FP.pack_word_raw(WCon{l0, WCon{l1, WCon{l2, WCon{l3, WNil{}}}}},
               WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}, FP.tag3_cursor(), True{}) : Word(64n)}
      {==}

def FP.pack_raw_bit0(len4: Word(4n), b0: Bool, r7: Word(7n), tag3: Word(3n), chi: Bool) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{},
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, FP.pack_word_raw(len4, WCon{b0, r7}, tag3, chi), Lo.Lower.w64(3)),
    Lo.Lower.w64(1)) == FP.bit_w64(b0) : Word(64n)}:
  match len4 b0 r7 tag3 chi:
    case WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}} True{}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}
         WCon{_, WCon{_, WCon{_, WNil{}}}} _:
      %Equal.sym(Word(63n), Word.and(63n, Sd.Word.cat(7n, 56n, r7, Sd.Word.cat(4n, 52n, len4, Sd.Word.cat(5n, 47n, Word.zero(5n), WCon{chi, Word.zero(46n)}))), Word.zero(63n)), Word.zero(63n),
        FP.word_and_zero_r(63n, Sd.Word.cat(7n, 56n, r7, Sd.Word.cat(4n, 52n, len4, Sd.Word.cat(5n, 47n, Word.zero(5n), WCon{chi, Word.zero(46n)}))))) :
        {WCon{True{}, _} == Lo.Lower.w64(1) : Word(64n)}
      {==}
    case WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}} False{}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}
         WCon{_, WCon{_, WCon{_, WNil{}}}} _:
      %Equal.sym(Word(63n), Word.and(63n, Sd.Word.cat(7n, 56n, r7, Sd.Word.cat(4n, 52n, len4, Sd.Word.cat(5n, 47n, Word.zero(5n), WCon{chi, Word.zero(46n)}))), Word.zero(63n)), Word.zero(63n),
        FP.word_and_zero_r(63n, Sd.Word.cat(7n, 56n, r7, Sd.Word.cat(4n, 52n, len4, Sd.Word.cat(5n, 47n, Word.zero(5n), WCon{chi, Word.zero(46n)}))))) :
        {WCon{False{}, _} == Word.zero(64n) : Word(64n)}
      {==}

def FP.pack_raw_len_and15(len4: Word(4n), bits8: Word(8n), tag3: Word(3n), chi: Bool) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{},
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, FP.pack_word_raw(len4, bits8, tag3, chi), Lo.Lower.w64(11)),
    Lo.Lower.w64(15)) == Sd.Word.cat(4n, 60n, len4, Word.zero(60n)) : Word(64n)}:
  match len4 bits8 tag3 chi:
    case WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WNil{}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WNil{}}}} +c:
      %Equal.sym(Bool, Bool.and(l0, True{}), l0, FP.bool_and_t(l0)) :
        {WCon{_, WCon{Bool.and(l1, True{}), WCon{Bool.and(l2, True{}), WCon{Bool.and(l3, True{}),
          Sd.Word.cat(5n, 55n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(54n)})}}}}
          == WCon{l0, WCon{l1, WCon{l2, WCon{l3, Word.zero(60n)}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(l1, True{}), l1, FP.bool_and_t(l1)) :
        {WCon{l0, WCon{_, WCon{Bool.and(l2, True{}), WCon{Bool.and(l3, True{}),
          Sd.Word.cat(5n, 55n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(54n)})}}}}
          == WCon{l0, WCon{l1, WCon{l2, WCon{l3, Word.zero(60n)}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(l2, True{}), l2, FP.bool_and_t(l2)) :
        {WCon{l0, WCon{l1, WCon{_, WCon{Bool.and(l3, True{}),
          Sd.Word.cat(5n, 55n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(54n)})}}}}
          == WCon{l0, WCon{l1, WCon{l2, WCon{l3, Word.zero(60n)}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(l3, True{}), l3, FP.bool_and_t(l3)) :
        {WCon{l0, WCon{l1, WCon{l2, WCon{_,
          Sd.Word.cat(5n, 55n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(54n)})}}}}
          == WCon{l0, WCon{l1, WCon{l2, WCon{l3, Word.zero(60n)}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(c, False{}), False{}, FP.bool_and_f(c)) :
        {WCon{l0, WCon{l1, WCon{l2, WCon{l3,
          Sd.Word.cat(5n, 55n, Word.zero(5n), WCon{_, Word.zero(54n)})}}}}
          == WCon{l0, WCon{l1, WCon{l2, WCon{l3, Word.zero(60n)}}}} : Word(64n)}
      {==}

def FP.pack_raw_tail7(len4: Word(4n), b0: Bool, r7: Word(7n), tag3: Word(3n), chi: Bool) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{},
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, FP.pack_word_raw(len4, WCon{b0, r7}, tag3, chi), Lo.Lower.w64(4)),
    Lo.Lower.w64(127))
    == Sd.Word.cat(8n, 56n, Sd.Word.cat(7n, 1n, r7, WCon{False{}, WNil{}}), Word.zero(56n)) : Word(64n)}:
  match len4 r7 tag3 chi:
    case WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WNil{}}}}}
         WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WNil{}}}}}}}}
         WCon{_, WCon{_, WCon{_, WNil{}}}} +c:
      %Equal.sym(Bool, Bool.and(x0, True{}), x0, FP.bool_and_t(x0)) :
        {WCon{_, WCon{Bool.and(x1, True{}), WCon{Bool.and(x2, True{}), WCon{Bool.and(x3, True{}),
          WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x1, True{}), x1, FP.bool_and_t(x1)) :
        {WCon{x0, WCon{_, WCon{Bool.and(x2, True{}), WCon{Bool.and(x3, True{}),
          WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x2, True{}), x2, FP.bool_and_t(x2)) :
        {WCon{x0, WCon{x1, WCon{_, WCon{Bool.and(x3, True{}),
          WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x3, True{}), x3, FP.bool_and_t(x3)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{_,
          WCon{Bool.and(x4, True{}), WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x4, True{}), x4, FP.bool_and_t(x4)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{_, WCon{Bool.and(x5, True{}), WCon{Bool.and(x6, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x5, True{}), x5, FP.bool_and_t(x5)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{_, WCon{Bool.and(x6, True{}),
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(x6, True{}), x6, FP.bool_and_t(x6)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{_,
          WCon{Bool.and(l0, False{}), WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(l0, False{}), False{}, FP.bool_and_f(l0)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{x6,
          WCon{_, WCon{Bool.and(l1, False{}), WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(l1, False{}), False{}, FP.bool_and_f(l1)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{x6,
          WCon{False{}, WCon{_, WCon{Bool.and(l2, False{}), WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(l2, False{}), False{}, FP.bool_and_f(l2)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{x6,
          WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(l3, False{}),
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(l3, False{}), False{}, FP.bool_and_f(l3)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{x6,
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{_,
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{Bool.and(c, False{}), Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      %Equal.sym(Bool, Bool.and(c, False{}), False{}, FP.bool_and_f(c)) :
        {WCon{x0, WCon{x1, WCon{x2, WCon{x3,
          WCon{x4, WCon{x5, WCon{x6,
          WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{},
          Sd.Word.cat(5n, 48n, Word.zero(5n), WCon{_, Word.zero(47n)})}}}}}}}}}}}
          == WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, Word.zero(57n)}}}}}}} : Word(64n)}
      {==}

def FP.wcon_len_gt1(q: Nat, hq: {Nat.is_lt(q, 7n) == True{} : Bool}) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 2n+q), Word.zero(60n)), Lo.Lower.w64(1)) == Word.zero(64n) : Word(64n)}:
  match q:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n+r: Empty.absurd(
      {Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 2n+q), Word.zero(60n)), Lo.Lower.w64(1)) == Word.zero(64n) : Word(64n)},
      LP.LP.nat_not_lt_zero(r, hq))

def FP.wcon_len_sub1(q: Nat, hq: {Nat.is_lt(q, 7n) == True{} : Bool}) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.sub{}, Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 2n+q), Word.zero(60n)), Lo.Lower.w64(1))
    == Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 1n+q), Word.zero(60n)) : Word(64n)}:
  match q:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n+r: Empty.absurd(
      {Sm.Sem.eval_op(Ir.Bir.Op.sub{}, Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 2n+q), Word.zero(60n)), Lo.Lower.w64(1))
        == Sd.Word.cat(4n, 60n, Sd.Word.from_nat(4n, 1n+q), Word.zero(60n)) : Word(64n)},
      LP.LP.nat_not_lt_zero(r, hq))

# Prj setup Path 1: tag 6 (`ImmNullary(lid)`) -> `ra = ImmLab(lid), rb = ImmLab(()), reuse_r = 0`.
def FP.prj_setup_tag6(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +k: List<&2, Word(8n)>, +lid: U32,
  hne_ab: {Nat.is_eq(rb, ra) == False{} : Bool},
  hne_ar: {Nat.is_eq(reuse_r, ra) == False{} : Bool},
  hne_br: {Nat.is_eq(reuse_r, rb) == False{} : Bool},
  +hsr: {Sm.Sem.reg_get(regs, sr) == FP.pack_nullary(lid) : Word(64n)},
  hlk: {Lo.Lower.lookup_name(labs, k) == Some{lid} : Maybe<&2, U32>},
  hlu: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs2, ra) == Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab()) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, rb) == Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, reuse_r) == Word.zero(64n) : Word(64n)},
    LP.LP.And2(FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, ra), Bk.Term.Lab{k}),
               FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, rb), Bk.Term.Lab{Pg.Program.name.unit()}))))))):
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}} : Ir.Bir.Expr}
  +eand = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_nullary(lid), Lo.Lower.w64(7)),
    Lo.Lower.w64(Fl.Flat.tag.nullary()),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.and{}, w, Lo.Lower.w64(7)),
      Sm.Sem.reg_get(regs, sr), FP.pack_nullary(lid), hsr),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_nullary(lid), Lo.Lower.w64(7)),
      Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, FP.pack_nullary(lid)), Word.zero(61n)),
      Lo.Lower.w64(Fl.Flat.tag.nullary()),
      FP.eval_and_7_eq_lo3(FP.pack_nullary(lid)),
      Equal.cong(Word(3n), Word(64n), t3 => Sd.Word.cat(3n, 61n, t3, Word.zero(61n)),
        Sd.Word.low(3n, 61n, FP.pack_nullary(lid)), FP.tag3_nullary(), FP.nullary_lo3(lid))))
  +hc = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(Fl.Flat.tag.nullary()))),
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
          Lo.Lower.w64(Fl.Flat.tag.nullary()), eand)
  +va = Vl.Val.pack_imm(Lo.Lower.w64(lid), Vl.Val.tag.lab())
  +vb = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab())
  +ra_e = {Ir.Bir.Expr.op{Ir.Bir.Op.or{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(1)}} : Ir.Bir.Expr}
  +era = Equal.trans(Word(64n), Sm.Sem.eval_expr(ra_e, regs, mem),
           Sm.Sem.eval_op(Ir.Bir.Op.or{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_nullary(lid), Ir.Bir.u64(4294967288, 4294967295)), Lo.Lower.w64(1)),
           va,
           Equal.cong(Word(64n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.or{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, w, Ir.Bir.u64(4294967288, 4294967295)), Lo.Lower.w64(1)),
             Sm.Sem.reg_get(regs, sr), FP.pack_nullary(lid), hsr),
           FP.nullary_to_imm_lab(lid))
  +r1 = Sm.Sem.reg_set(regs, ra, va)
  +r2 = Sm.Sem.reg_set(r1, rb, vb)
  +r3 = Sm.Sem.reg_set(r2, reuse_r, Word.zero(64n))
  +e1 = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{ra, ra_e}, regs, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, ra, Sm.Sem.eval_expr(ra_e, regs, mem)), mem},
          Sm.Bir.Step.cont{r1, mem},
          BSp.BSp.exec_to_set(~on_call, ra, ra_e, regs, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, ra, v), mem},
            Sm.Sem.eval_expr(ra_e, regs, mem), va, era))
  +e2 = BSp.BSp.exec_to_set(~on_call, rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), r1, mem)
  +e3 = BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}, r2, mem)
  +ebody = FP.exec_to_cont_seq(~on_call, Ir.Bir.Stmt.set{ra, ra_e},
             Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())}, Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}},
             regs, mem, r1, mem, r3, mem, e1,
             FP.exec_to_cont_seq(~on_call, Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
               Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}, r1, mem, r2, mem, r3, mem, e2, e3))
  +efull = BSp.BSp.exec_to_if_true(~on_call,
             Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(Fl.Flat.tag.nullary())}},
             Ir.Bir.do([Ir.Bir.Stmt.set{ra, ra_e}, Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())}, Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
               Ir.Bir.do([
                 Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
                 Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                   Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
                   Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
                 Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
               ]),
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 Ir.Bir.Stmt.if{
                   Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}},
                   Ir.Bir.do([
                     Ir.Bir.Stmt.if{
                       Ir.Bir.Expr.op{Ir.Bir.Op.le_u{},
                         Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(11)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(15)}},
                         Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                       Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
                       Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                         Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                           Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                             Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                               Ir.Bir.Expr.op{Ir.Bir.Op.sub{},
                                 Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(11)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(15)}},
                                 Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                               Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
                             Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                               Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(4)}},
                               Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}},
                           Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
                         Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}
                     },
                     Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
                     Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
                   ]),
                   Ir.Bir.do([
                     Ir.Bir.Stmt.if{
                       Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                         Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
                         Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                       Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.true())},
                       Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.false())}
                     },
                     Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}}},
                     Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
                   ])
                 },
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
               }
             },
             regs, mem, Sm.Bir.Step.cont{r3, mem}, hc, ebody)
  +hra3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, ra), Sm.Sem.reg_get(r2, ra), va,
            Bp.BirP.reg_get_set_other(r2, reuse_r, ra, Word.zero(64n))(hne_ar),
            Equal.trans(Word(64n), Sm.Sem.reg_get(r2, ra), Sm.Sem.reg_get(r1, ra), va,
              Bp.BirP.reg_get_set_other(r1, rb, ra, vb)(hne_ab),
              Bp.BirP.reg_get_set_same(regs, ra, va)))
  +hrb3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, rb), Sm.Sem.reg_get(r2, rb), vb,
            Bp.BirP.reg_get_set_other(r2, reuse_r, rb, Word.zero(64n))(hne_br),
            Bp.BirP.reg_get_set_same(r1, rb, vb))
  +hrr3 = Bp.BirP.reg_get_set_same(r2, reuse_r, Word.zero(64n))
  (r3, (efull, (hra3, (hrb3, (hrr3, ((lid, (hlk, hra3)), (Lo.Lower.lab.unit(), (hlu, hrb3))))))))

# Helper for the 3-way `Flat.emit_prj_setup` outer `if` structure (keeps proofs concise & fast!)
def FP.prj_setup_on_tag7(+sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat) -> Ir.Bir.Stmt:
  +len_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(11)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(15)}} : Ir.Bir.Expr}
  Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}},
    Ir.Bir.do([
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
        Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
            Ir.Bir.Expr.op{Ir.Bir.Op.or{},
              Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
              Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(4)}},
                Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}},
            Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}
      },
      Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
    ]),
    Ir.Bir.do([
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.and{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.true())},
        Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.false())}
      },
      Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
    ])
  }

# Prj setup Path 2: tag 2 (`ImmInt` unboxed `Word(1..8)`) -> `ra = ImmLab(WCon), rb = cursor0`, `FP.ValRel`!
def FP.prj_setup_tag2(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Nat, +hp: {Nat.is_lt(p, 8n) == True{} : Bool}, +bit: Bool, +tail: Word(p),
  hne_sa: {Nat.is_eq(ra, sr) == False{} : Bool},
  hne_ab: {Nat.is_eq(rb, ra) == False{} : Bool},
  hne_ar: {Nat.is_eq(reuse_r, ra) == False{} : Bool},
  hne_br: {Nat.is_eq(reuse_r, rb) == False{} : Bool},
  +hsr: {Sm.Sem.reg_get(regs, sr) == FP.pack_word(1n+p, WCon{bit, tail}) : Word(64n)},
  hlw: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs2, ra) == Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wcon()), Vl.Val.tag.lab()) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, rb) == FP.pack_cursor0(1n+p, WCon{bit, tail}) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, reuse_r) == Word.zero(64n) : Word(64n)},
    LP.LP.And2(FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, ra), Bk.Term.Lab{Pg.Program.name.wcon()}),
               FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, rb),
                 Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, tail), Bk.Term.Lab{Pg.Program.name.unit()}}}))))))):
  +w = {WCon{bit, tail} : Word(1n+p)}
  +wv = FP.pack_word(1n+p, w)
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}} : Ir.Bir.Expr}
  +eand = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, wv, Lo.Lower.w64(7)),
    Lo.Lower.w64(2),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Lo.Lower.w64(7)),
      Sm.Sem.reg_get(regs, sr), wv, hsr),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, wv, Lo.Lower.w64(7)),
      Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, wv), Word.zero(61n)),
      Lo.Lower.w64(2),
      FP.eval_and_7_eq_lo3(wv),
      Equal.cong(Word(3n), Word(64n), t3 => Sd.Word.cat(3n, 61n, t3, Word.zero(61n)),
        Sd.Word.low(3n, 61n, wv), FP.tag3_int(),
        FP.low3_pack_raw(Sd.Word.from_nat(4n, 1n+p), Sd.Word.resize(1n+p, 8n, w), FP.tag3_int(), False{}))))
  +hc1 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(Fl.Flat.tag.nullary()))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(2), eand)
  +hc2 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(2))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(2), eand)
  +va = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wcon()), Vl.Val.tag.lab())
  +vb = FP.pack_cursor0(1n+p, w)
  +r1 = Sm.Sem.reg_set(regs, ra, va)
  +r2 = Sm.Sem.reg_set(r1, rb, vb)
  +r3 = Sm.Sem.reg_set(r2, reuse_r, Word.zero(64n))
  +hsr1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, sr), Sm.Sem.reg_get(regs, sr), wv,
            Bp.BirP.reg_get_set_other(regs, ra, sr, va)(hne_sa), hsr)
  +rb_e = {Ir.Bir.Expr.op{Ir.Bir.Op.or{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(7)}} : Ir.Bir.Expr}
  +erb = Equal.trans(Word(64n), Sm.Sem.eval_expr(rb_e, r1, mem),
           Sm.Sem.eval_op(Ir.Bir.Op.or{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, wv, Ir.Bir.u64(4294967288, 4294967295)), Lo.Lower.w64(7)),
           vb,
           Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.or{}, Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Ir.Bir.u64(4294967288, 4294967295)), Lo.Lower.w64(7)),
             Sm.Sem.reg_get(r1, sr), wv, hsr1),
           FP.word_to_cursor0(1n+p, w))
  +e1 = BSp.BSp.exec_to_set(~on_call, ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), regs, mem)
  +e2 = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{rb, rb_e}, r1, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, rb, Sm.Sem.eval_expr(rb_e, r1, mem)), mem},
          Sm.Bir.Step.cont{r2, mem},
          BSp.BSp.exec_to_set(~on_call, rb, rb_e, r1, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, rb, v), mem},
            Sm.Sem.eval_expr(rb_e, r1, mem), vb, erb))
  +e3 = BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}, r2, mem)
  +ebody = FP.exec_to_cont_seq(~on_call, Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
             Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{rb, rb_e}, Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}},
             regs, mem, r1, mem, r3, mem, e1,
             FP.exec_to_cont_seq(~on_call, Ir.Bir.Stmt.set{rb, rb_e},
               Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}, r1, mem, r2, mem, r3, mem, e2, e3))
  +efull = BSp.BSp.exec_to_if_false(~on_call,
             Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(Fl.Flat.tag.nullary())}},
             Ir.Bir.do([
               Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                 Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
                 Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
               Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
               Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
             ]),
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
               Ir.Bir.do([Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())}, Ir.Bir.Stmt.set{rb, rb_e}, Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
               }
             },
             regs, mem, Sm.Bir.Step.cont{r3, mem}, hc1,
             BSp.BSp.exec_to_if_true(~on_call,
               Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
               Ir.Bir.do([Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())}, Ir.Bir.Stmt.set{rb, rb_e}, Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
               },
               regs, mem, Sm.Bir.Step.cont{r3, mem}, hc2, ebody))
  +hra3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, ra), Sm.Sem.reg_get(r2, ra), va,
            Bp.BirP.reg_get_set_other(r2, reuse_r, ra, Word.zero(64n))(hne_ar),
            Equal.trans(Word(64n), Sm.Sem.reg_get(r2, ra), Sm.Sem.reg_get(r1, ra), va,
              Bp.BirP.reg_get_set_other(r1, rb, ra, vb)(hne_ab),
              Bp.BirP.reg_get_set_same(regs, ra, va)))
  +hrb3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, rb), Sm.Sem.reg_get(r2, rb), vb,
            Bp.BirP.reg_get_set_other(r2, reuse_r, rb, Word.zero(64n))(hne_br),
            Bp.BirP.reg_get_set_same(r1, rb, vb))
  +hrr3 = Bp.BirP.reg_get_set_same(r2, reuse_r, Word.zero(64n))
  (r3, (efull, (hra3, (hrb3, (hrr3, ((Lo.Lower.lab.wcon(), (hlw, hra3)),
    %Equal.sym(Word(64n), Sm.Sem.reg_get(r3, rb), vb, hrb3) :
      FP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, tail), Bk.Term.Lab{Pg.Program.name.unit()}}});
    FP.val_rel_cursor0(labs, mem, p, hp, bit, tail)))))))

# Prj setup Path 3a: tag 7 bit 20 == 0 (`pack_cursor0`) -> `ra = bit_nullary(bit), rb = pack_cursor1`, `FP.ValRel`!
def FP.prj_setup_tag7_lo.bit_if(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +sr: Nat, +ra: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  b: Bool,
  heval: {Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(3)), Lo.Lower.w64(1)) == FP.bit_w64(b) : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call,
       Ir.Bir.Stmt.if{
         Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
         Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.true())},
         Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.false())}
       },
       regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, ra, FP.bit_nullary(b)), mem}):
  match b:
    case True{}:
      BSp.BSp.exec_to_if_true(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.true())},
        Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.false())},
        regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, ra, FP.bit_nullary(True{})), mem},
        Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(3)), Lo.Lower.w64(1)),
          Lo.Lower.w64(1), heval),
        BSp.BSp.exec_to_set(~on_call, ra, Fl.Flat.imm_nullary(Lo.Lower.lab.true()), regs, mem))
    case False{}:
      BSp.BSp.exec_to_if_false(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.true())},
        Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.false())},
        regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, ra, FP.bit_nullary(False{})), mem},
        Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(3)), Lo.Lower.w64(1)),
          Word.zero(64n), heval),
        BSp.BSp.exec_to_set(~on_call, ra, Fl.Flat.imm_nullary(Lo.Lower.lab.false()), regs, mem))

def FP.val_rel_bit(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, b: Bool,
  hlt: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  hlf: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>}
) -> FP.ValRel(labs, mem, FP.bit_nullary(b), Pg.Program.bit(b)):
  match b:
    case True{}: FP.val_rel_nullary(labs, mem, Pg.Program.name.true(), Lo.Lower.lab.true(), hlt)
    case False{}: FP.val_rel_nullary(labs, mem, Pg.Program.name.false(), Lo.Lower.lab.false(), hlf)

def FP.prj_setup_tag7_lo(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Nat, +hp: {Nat.is_lt(p, 8n) == True{} : Bool}, +bit: Bool, +tail: Word(p),
  hne_sa: {Nat.is_eq(ra, sr) == False{} : Bool},
  hne_ab: {Nat.is_eq(rb, ra) == False{} : Bool},
  hne_ar: {Nat.is_eq(reuse_r, ra) == False{} : Bool},
  hne_br: {Nat.is_eq(reuse_r, rb) == False{} : Bool},
  +hsr: {Sm.Sem.reg_get(regs, sr) == FP.pack_cursor0(1n+p, WCon{bit, tail}) : Word(64n)},
  hlt: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  hlf: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs2, ra) == FP.bit_nullary(bit) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, rb) == FP.pack_cursor1(1n+p, WCon{bit, tail}) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, reuse_r) == Word.zero(64n) : Word(64n)},
    LP.LP.And2(FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, ra), Pg.Program.bit(bit)),
               FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, rb),
                 Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, tail), Bk.Term.Lab{Pg.Program.name.unit()}}))))))):
  +w = {WCon{bit, tail} : Word(1n+p)}
  +len4 = Sd.Word.from_nat(4n, 1n+p)
  +r7 = Sd.Word.resize(p, 7n, tail)
  +c0 = FP.pack_cursor0(1n+p, w)
  +c1 = FP.pack_cursor1(1n+p, w)
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}} : Ir.Bir.Expr}
  +eand = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, c0, Lo.Lower.w64(7)),
    Lo.Lower.w64(7),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Lo.Lower.w64(7)),
      Sm.Sem.reg_get(regs, sr), c0, hsr),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, c0, Lo.Lower.w64(7)),
      Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, c0), Word.zero(61n)),
      Lo.Lower.w64(7),
      FP.eval_and_7_eq_lo3(c0),
      Equal.cong(Word(3n), Word(64n), t3 => Sd.Word.cat(3n, 61n, t3, Word.zero(61n)),
        Sd.Word.low(3n, 61n, c0), FP.tag3_cursor(), FP.low3_pack_raw(len4, WCon{bit, r7}, FP.tag3_cursor(), False{}))))
  +hc1 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(Fl.Flat.tag.nullary()))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(7), eand)
  +hc2 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(2))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(7), eand)
  +hc3 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(7))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(7), eand)
  +ebit20 = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(1048576)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, c0, Lo.Lower.w64(1048576)),
    Word.zero(64n),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Lo.Lower.w64(1048576)),
      Sm.Sem.reg_get(regs, sr), c0, hsr),
    FP.cursor_bit20(len4, WCon{bit, r7}, False{}))
  +hbit20 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(x),
              Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(1048576)), Word.zero(64n), ebit20)
  +eb0 = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(3)), Lo.Lower.w64(1)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, c0, Lo.Lower.w64(3)), Lo.Lower.w64(1)),
    FP.bit_w64(bit),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, x, Lo.Lower.w64(3)), Lo.Lower.w64(1)),
      Sm.Sem.reg_get(regs, sr), c0, hsr),
    FP.pack_raw_bit0(len4, bit, r7, FP.tag3_cursor(), False{}))
  +va = FP.bit_nullary(bit)
  +r1 = Sm.Sem.reg_set(regs, ra, va)
  +r2 = Sm.Sem.reg_set(r1, rb, c1)
  +r3 = Sm.Sem.reg_set(r2, reuse_r, Word.zero(64n))
  +hsr1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, sr), Sm.Sem.reg_get(regs, sr), c0,
            Bp.BirP.reg_get_set_other(regs, ra, sr, va)(hne_sa), hsr)
  +e1 = FP.prj_setup_tag7_lo.bit_if(~on_call, sr, ra, regs, mem, bit, eb0)
  +erb = Equal.trans(Word(64n),
           Sm.Sem.eval_op(Ir.Bir.Op.or{}, Sm.Sem.reg_get(r1, sr), Lo.Lower.w64(1048576)),
           Sm.Sem.eval_op(Ir.Bir.Op.or{}, c0, Lo.Lower.w64(1048576)), c1,
           Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.or{}, x, Lo.Lower.w64(1048576)),
             Sm.Sem.reg_get(r1, sr), c0, hsr1),
           FP.cursor0_or_bit20(len4, WCon{bit, r7}))
  +e2 = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}}},
          r1, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, rb, Sm.Sem.eval_op(Ir.Bir.Op.or{}, Sm.Sem.reg_get(r1, sr), Lo.Lower.w64(1048576))), mem},
          Sm.Bir.Step.cont{r2, mem},
          BSp.BSp.exec_to_set(~on_call, rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}}, r1, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, rb, v), mem},
            Sm.Sem.eval_op(Ir.Bir.Op.or{}, Sm.Sem.reg_get(r1, sr), Lo.Lower.w64(1048576)), c1, erb))
  +e3 = BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}, r2, mem)
  +e_lo = FP.exec_to_cont_seq(~on_call,
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
              Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.true())},
              Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.false())}},
            Ir.Bir.Stmt.seq{
              Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}}},
              Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}},
            regs, mem, r1, mem, r3, mem, e1,
            FP.exec_to_cont_seq(~on_call,
              Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}}},
              Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}, r1, mem, r2, mem, r3, mem, e2, e3))
  +et7 = BSp.BSp.exec_to_if_false(~on_call,
           Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}},
           Ir.Bir.do([
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.op{Ir.Bir.Op.le_u{},
                 Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(11)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(15)}},
                 Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
               Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
               Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                 Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                   Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                     Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                       Ir.Bir.Expr.op{Ir.Bir.Op.sub{},
                         Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(11)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(15)}},
                         Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                       Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
                     Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                       Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(4)}},
                       Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}},
                   Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
                 Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}
             },
             Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
             Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
           ]),
           Ir.Bir.do([
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
               Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.true())},
               Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.false())}},
             Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}}},
             Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
           ]),
           regs, mem, Sm.Bir.Step.cont{r3, mem}, hbit20, e_lo)
  +efull = BSp.BSp.exec_to_if_false(~on_call,
             Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(Fl.Flat.tag.nullary())}},
             Ir.Bir.do([
               Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                 Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
                 Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
               Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
               Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
             ]),
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
               Ir.Bir.do([
                 Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
                 Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                   Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
                   Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
                 Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
               ]),
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
               }
             },
             regs, mem, Sm.Bir.Step.cont{r3, mem}, hc1,
             BSp.BSp.exec_to_if_false(~on_call,
               Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
               Ir.Bir.do([
                 Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
                 Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                   Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
                   Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
                 Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
               ]),
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
               },
               regs, mem, Sm.Bir.Step.cont{r3, mem}, hc2,
               BSp.BSp.exec_to_if_true(~on_call,
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r),
                 regs, mem, Sm.Bir.Step.cont{r3, mem}, hc3, et7)))
  +hra3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, ra), Sm.Sem.reg_get(r2, ra), va,
            Bp.BirP.reg_get_set_other(r2, reuse_r, ra, Word.zero(64n))(hne_ar),
            Equal.trans(Word(64n), Sm.Sem.reg_get(r2, ra), Sm.Sem.reg_get(r1, ra), va,
              Bp.BirP.reg_get_set_other(r1, rb, ra, c1)(hne_ab),
              Bp.BirP.reg_get_set_same(regs, ra, va)))
  +hrb3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, rb), Sm.Sem.reg_get(r2, rb), c1,
            Bp.BirP.reg_get_set_other(r2, reuse_r, rb, Word.zero(64n))(hne_br),
            Bp.BirP.reg_get_set_same(r1, rb, c1))
  +hrr3 = Bp.BirP.reg_get_set_same(r2, reuse_r, Word.zero(64n))
  (r3, (efull, (hra3, (hrb3, (hrr3,
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r3, ra), va, hra3) : FP.ValRel(labs, mem, _, Pg.Program.bit(bit));
     FP.val_rel_bit(labs, mem, bit, hlt, hlf),
     %Equal.sym(Word(64n), Sm.Sem.reg_get(r3, rb), c1, hrb3) :
       FP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, tail), Bk.Term.Lab{Pg.Program.name.unit()}});
     FP.val_rel_cursor1(labs, mem, p, hp, bit, tail)))))))

# Prj setup Path 3b (len == 1): tag 7 bit 20 == 1 -> `ra = ImmNullary(WNil), rb = ImmLab(()), reuse_r = 0`, `FP.ValRel`!
def FP.prj_setup_tag7_hi_one(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +bit: Bool,
  hne_ab: {Nat.is_eq(rb, ra) == False{} : Bool},
  hne_ar: {Nat.is_eq(reuse_r, ra) == False{} : Bool},
  hne_br: {Nat.is_eq(reuse_r, rb) == False{} : Bool},
  +hsr: {Sm.Sem.reg_get(regs, sr) == FP.pack_cursor1(1n, WCon{bit, WNil{}}) : Word(64n)},
  hlwn: {Lo.Lower.lookup_name(labs, Pg.Program.name.wnil()) == Some{Lo.Lower.lab.wnil()} : Maybe<&2, U32>},
  hlu: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs2, ra) == FP.pack_nullary(Lo.Lower.lab.wnil()) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, rb) == Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, reuse_r) == Word.zero(64n) : Word(64n)},
    LP.LP.And2(FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, ra), Pg.Program.word(0n, WNil{})),
               FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, rb), Bk.Term.Lab{Pg.Program.name.unit()}))))))):
  +c1 = FP.pack_cursor1(1n, WCon{bit, WNil{}})
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}} : Ir.Bir.Expr}
  +len_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(11)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(15)}} : Ir.Bir.Expr}
  +eand = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, c1, Lo.Lower.w64(7)),
    Lo.Lower.w64(7),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Lo.Lower.w64(7)),
      Sm.Sem.reg_get(regs, sr), c1, hsr),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, c1, Lo.Lower.w64(7)),
      Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, c1), Word.zero(61n)),
      Lo.Lower.w64(7),
      FP.eval_and_7_eq_lo3(c1),
      Equal.cong(Word(3n), Word(64n), t3 => Sd.Word.cat(3n, 61n, t3, Word.zero(61n)),
        Sd.Word.low(3n, 61n, c1), FP.tag3_cursor(),
        FP.low3_pack_raw(Sd.Word.from_nat(4n, 1n), Sd.Word.resize(1n, 8n, WCon{bit, WNil{}}), FP.tag3_cursor(), True{}))))
  +hc1 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(Fl.Flat.tag.nullary()))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(7), eand)
  +hc2 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(2))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(7), eand)
  +hc3 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(7))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(7), eand)
  +ebit20 = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(1048576)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, c1, Lo.Lower.w64(1048576)),
    Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Lo.Lower.w64(1048576)),
      Sm.Sem.reg_get(regs, sr), c1, hsr),
    FP.cursor_bit20(Sd.Word.from_nat(4n, 1n), Sd.Word.resize(1n, 8n, WCon{bit, WNil{}}), True{}))
  +hbit20 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(x),
              Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(1048576)),
              Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}), ebit20)
  +elen = Equal.trans(Word(64n), Sm.Sem.eval_expr(len_e, regs, mem),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, c1, Lo.Lower.w64(11)), Lo.Lower.w64(15)),
    Lo.Lower.w64(1),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, x, Lo.Lower.w64(11)), Lo.Lower.w64(15)),
      Sm.Sem.reg_get(regs, sr), c1, hsr),
    FP.pack_raw_len_and15(Sd.Word.from_nat(4n, 1n), Sd.Word.resize(1n, 8n, WCon{bit, WNil{}}), FP.tag3_cursor(), True{}))
  +hle1 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, x, Lo.Lower.w64(1))),
            Sm.Sem.eval_expr(len_e, regs, mem), Lo.Lower.w64(1), elen)
  +va = FP.pack_nullary(Lo.Lower.lab.wnil())
  +vb = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab())
  +r1 = Sm.Sem.reg_set(regs, ra, va)
  +r2 = Sm.Sem.reg_set(r1, rb, vb)
  +r3 = Sm.Sem.reg_set(r2, reuse_r, Word.zero(64n))
  +e1 = BSp.BSp.exec_to_if_true(~on_call,
          Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
          Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
          Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
              Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                  Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                  Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
                Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                  Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(4)}},
                  Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}},
              Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
            Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}},
          regs, mem, Sm.Bir.Step.cont{r1, mem}, hle1,
          BSp.BSp.exec_to_set(~on_call, ra, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil()), regs, mem))
  +e2 = BSp.BSp.exec_to_set(~on_call, rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), r1, mem)
  +e3 = BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}, r2, mem)
  +e_hi = FP.exec_to_cont_seq(~on_call,
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
              Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
              Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                  Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                    Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                      Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                      Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
                    Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(4)}},
                      Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}},
                  Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
                Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}},
            Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())}, Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}},
            regs, mem, r1, mem, r3, mem, e1,
            FP.exec_to_cont_seq(~on_call, Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
              Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}, r1, mem, r2, mem, r3, mem, e2, e3))
  +et7 = BSp.BSp.exec_to_if_true(~on_call,
           Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}},
           Ir.Bir.do([
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
               Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
               Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                 Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                   Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                     Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                       Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                       Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
                     Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                       Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(4)}},
                       Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}},
                   Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
                 Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}},
             Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
             Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
           ]),
           Ir.Bir.do([
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
               Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.true())},
               Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.false())}},
             Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}}},
             Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
           ]),
           regs, mem, Sm.Bir.Step.cont{r3, mem}, hbit20, e_hi)
  +efull = BSp.BSp.exec_to_if_false(~on_call,
             Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(Fl.Flat.tag.nullary())}},
             Ir.Bir.do([
               Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                 Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
                 Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
               Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
               Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
             ]),
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
               Ir.Bir.do([
                 Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
                 Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                   Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
                   Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
                 Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
               ]),
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
               }
             },
             regs, mem, Sm.Bir.Step.cont{r3, mem}, hc1,
             BSp.BSp.exec_to_if_false(~on_call,
               Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
               Ir.Bir.do([
                 Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
                 Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                   Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
                   Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
                 Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
               ]),
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
               },
               regs, mem, Sm.Bir.Step.cont{r3, mem}, hc2,
               BSp.BSp.exec_to_if_true(~on_call,
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r),
                 regs, mem, Sm.Bir.Step.cont{r3, mem}, hc3, et7)))
  +hra3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, ra), Sm.Sem.reg_get(r2, ra), va,
            Bp.BirP.reg_get_set_other(r2, reuse_r, ra, Word.zero(64n))(hne_ar),
            Equal.trans(Word(64n), Sm.Sem.reg_get(r2, ra), Sm.Sem.reg_get(r1, ra), va,
              Bp.BirP.reg_get_set_other(r1, rb, ra, vb)(hne_ab),
              Bp.BirP.reg_get_set_same(regs, ra, va)))
  +hrb3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, rb), Sm.Sem.reg_get(r2, rb), vb,
            Bp.BirP.reg_get_set_other(r2, reuse_r, rb, Word.zero(64n))(hne_br),
            Bp.BirP.reg_get_set_same(r1, rb, vb))
  +hrr3 = Bp.BirP.reg_get_set_same(r2, reuse_r, Word.zero(64n))
  (r3, (efull, (hra3, (hrb3, (hrr3,
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r3, ra), va, hra3) : FP.ValRel(labs, mem, _, Pg.Program.word(0n, WNil{}));
     FP.val_rel_nullary(labs, mem, Pg.Program.name.wnil(), Lo.Lower.lab.wnil(), hlwn),
     (Lo.Lower.lab.unit(), (hlu, hrb3))))))))

# Prj setup Path 3c (len = 2+q, q < 7): tag 7 bit 20 == 1 -> `ra = FP.pack_word(1+q, tail), rb = ImmLab(()), reuse_r = 0`, `FP.ValRel`!
def FP.prj_setup_tag7_hi_more(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +q: Nat, +hq: {Nat.is_lt(q, 7n) == True{} : Bool}, +bit: Bool, +tail: Word(1n+q),
  hne_ab: {Nat.is_eq(rb, ra) == False{} : Bool},
  hne_ar: {Nat.is_eq(reuse_r, ra) == False{} : Bool},
  hne_br: {Nat.is_eq(reuse_r, rb) == False{} : Bool},
  +hsr: {Sm.Sem.reg_get(regs, sr) == FP.pack_cursor1(2n+q, WCon{bit, tail}) : Word(64n)},
  hlu: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs2, ra) == FP.pack_word(1n+q, tail) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, rb) == Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs2, reuse_r) == Word.zero(64n) : Word(64n)},
    LP.LP.And2(FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, ra), Pg.Program.word(1n+q, tail)),
               FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, rb), Bk.Term.Lab{Pg.Program.name.unit()}))))))):
  +len4 = Sd.Word.from_nat(4n, 2n+q)
  +len4_sub = Sd.Word.from_nat(4n, 1n+q)
  +r7 = Sd.Word.resize(1n+q, 7n, tail)
  +c1 = FP.pack_cursor1(2n+q, WCon{bit, tail})
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}} : Ir.Bir.Expr}
  +len_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(11)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(15)}} : Ir.Bir.Expr}
  +eand = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, c1, Lo.Lower.w64(7)),
    Lo.Lower.w64(7),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Lo.Lower.w64(7)),
      Sm.Sem.reg_get(regs, sr), c1, hsr),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, c1, Lo.Lower.w64(7)),
      Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, c1), Word.zero(61n)),
      Lo.Lower.w64(7),
      FP.eval_and_7_eq_lo3(c1),
      Equal.cong(Word(3n), Word(64n), t3 => Sd.Word.cat(3n, 61n, t3, Word.zero(61n)),
        Sd.Word.low(3n, 61n, c1), FP.tag3_cursor(), FP.low3_pack_raw(len4, WCon{bit, r7}, FP.tag3_cursor(), True{}))))
  +hc1 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(Fl.Flat.tag.nullary()))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(7), eand)
  +hc2 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(2))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(7), eand)
  +hc3 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(7))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(7), eand)
  +ebit20 = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(1048576)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, c1, Lo.Lower.w64(1048576)),
    Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Lo.Lower.w64(1048576)),
      Sm.Sem.reg_get(regs, sr), c1, hsr),
    FP.cursor_bit20(len4, WCon{bit, r7}, True{}))
  +hbit20 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(x),
              Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(1048576)),
              Sd.Word.cat(20n, 44n, Word.zero(20n), WCon{True{}, Word.zero(43n)}), ebit20)
  +elen = Equal.trans(Word(64n), Sm.Sem.eval_expr(len_e, regs, mem),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, c1, Lo.Lower.w64(11)), Lo.Lower.w64(15)),
    Sd.Word.cat(4n, 60n, len4, Word.zero(60n)),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, x, Lo.Lower.w64(11)), Lo.Lower.w64(15)),
      Sm.Sem.reg_get(regs, sr), c1, hsr),
    FP.pack_raw_len_and15(len4, WCon{bit, r7}, FP.tag3_cursor(), True{}))
  +hle1 = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, Sm.Sem.eval_expr(len_e, regs, mem), Lo.Lower.w64(1))),
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, Sd.Word.cat(4n, 60n, len4, Word.zero(60n)), Lo.Lower.w64(1))),
    False{},
    Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, x, Lo.Lower.w64(1))),
      Sm.Sem.eval_expr(len_e, regs, mem), Sd.Word.cat(4n, 60n, len4, Word.zero(60n)), elen),
    Equal.cong(Word(64n), Bool, v => Sm.Sem.is_nonzero(v),
      Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, Sd.Word.cat(4n, 60n, len4, Word.zero(60n)), Lo.Lower.w64(1)), Word.zero(64n),
      FP.wcon_len_gt1(q, hq)))
  +tail_e = {Ir.Bir.Expr.op{Ir.Bir.Op.or{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.or{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        Ir.Bir.Expr.op{Ir.Bir.Op.and{},
          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(4)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(2)}} : Ir.Bir.Expr}
  +et7_bits = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(4)), Lo.Lower.w64(127)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, c1, Lo.Lower.w64(4)), Lo.Lower.w64(127)),
    Sd.Word.cat(8n, 56n, Sd.Word.resize(1n+q, 8n, tail), Word.zero(56n)),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, x, Lo.Lower.w64(4)), Lo.Lower.w64(127)),
      Sm.Sem.reg_get(regs, sr), c1, hsr),
    Equal.trans(Word(64n),
      Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, c1, Lo.Lower.w64(4)), Lo.Lower.w64(127)),
      Sd.Word.cat(8n, 56n, Sd.Word.cat(7n, 1n, r7, WCon{False{}, WNil{}}), Word.zero(56n)),
      Sd.Word.cat(8n, 56n, Sd.Word.resize(1n+q, 8n, tail), Word.zero(56n)),
      FP.pack_raw_tail7(len4, bit, r7, FP.tag3_cursor(), True{}),
      Equal.cong(Word(8n), Word(64n), b8 => Sd.Word.cat(8n, 56n, b8, Word.zero(56n)),
        Sd.Word.cat(7n, 1n, r7, WCon{False{}, WNil{}}), Sd.Word.resize(1n+q, 8n, tail),
        Equal.sym(Word(8n), Sd.Word.resize(1n+q, 8n, tail), Sd.Word.cat(7n, 1n, r7, WCon{False{}, WNil{}}),
          FP.resize_lt8_hi0(q, hq, tail)))))
  +elensub = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.sub{}, Sm.Sem.eval_expr(len_e, regs, mem), Lo.Lower.w64(1)),
    Sm.Sem.eval_op(Ir.Bir.Op.sub{}, Sd.Word.cat(4n, 60n, len4, Word.zero(60n)), Lo.Lower.w64(1)),
    Sd.Word.cat(4n, 60n, len4_sub, Word.zero(60n)),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.sub{}, x, Lo.Lower.w64(1)),
      Sm.Sem.eval_expr(len_e, regs, mem), Sd.Word.cat(4n, 60n, len4, Word.zero(60n)), elen),
    FP.wcon_len_sub1(q, hq))
  +va = FP.pack_word(1n+q, tail)
  +vb = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab())
  +etail = Equal.trans(Word(64n), Sm.Sem.eval_expr(tail_e, regs, mem),
    Sm.Sem.eval_op(Ir.Bir.Op.or{},
      Sm.Sem.eval_op(Ir.Bir.Op.shl{},
        Sm.Sem.eval_op(Ir.Bir.Op.or{},
          Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(4n, 60n, len4_sub, Word.zero(60n)), Lo.Lower.w64(8)),
          Sd.Word.cat(8n, 56n, Sd.Word.resize(1n+q, 8n, tail), Word.zero(56n))),
        Lo.Lower.w64(3)),
      Lo.Lower.w64(2)),
    va,
    Equal.trans(Word(64n), Sm.Sem.eval_expr(tail_e, regs, mem),
      Sm.Sem.eval_op(Ir.Bir.Op.or{},
        Sm.Sem.eval_op(Ir.Bir.Op.shl{},
          Sm.Sem.eval_op(Ir.Bir.Op.or{},
            Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(4n, 60n, len4_sub, Word.zero(60n)), Lo.Lower.w64(8)),
            Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(4)), Lo.Lower.w64(127))),
          Lo.Lower.w64(3)),
        Lo.Lower.w64(2)),
      Sm.Sem.eval_op(Ir.Bir.Op.or{},
        Sm.Sem.eval_op(Ir.Bir.Op.shl{},
          Sm.Sem.eval_op(Ir.Bir.Op.or{},
            Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(4n, 60n, len4_sub, Word.zero(60n)), Lo.Lower.w64(8)),
            Sd.Word.cat(8n, 56n, Sd.Word.resize(1n+q, 8n, tail), Word.zero(56n))),
          Lo.Lower.w64(3)),
        Lo.Lower.w64(2)),
      Equal.cong(Word(64n), Word(64n), lv =>
        Sm.Sem.eval_op(Ir.Bir.Op.or{},
          Sm.Sem.eval_op(Ir.Bir.Op.shl{},
            Sm.Sem.eval_op(Ir.Bir.Op.or{},
              Sm.Sem.eval_op(Ir.Bir.Op.shl{}, lv, Lo.Lower.w64(8)),
              Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(4)), Lo.Lower.w64(127))),
            Lo.Lower.w64(3)),
          Lo.Lower.w64(2)),
        Sm.Sem.eval_op(Ir.Bir.Op.sub{}, Sm.Sem.eval_expr(len_e, regs, mem), Lo.Lower.w64(1)),
        Sd.Word.cat(4n, 60n, len4_sub, Word.zero(60n)), elensub),
      Equal.cong(Word(64n), Word(64n), bv =>
        Sm.Sem.eval_op(Ir.Bir.Op.or{},
          Sm.Sem.eval_op(Ir.Bir.Op.shl{},
            Sm.Sem.eval_op(Ir.Bir.Op.or{},
              Sm.Sem.eval_op(Ir.Bir.Op.shl{}, Sd.Word.cat(4n, 60n, len4_sub, Word.zero(60n)), Lo.Lower.w64(8)), bv),
            Lo.Lower.w64(3)),
          Lo.Lower.w64(2)),
        Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(4)), Lo.Lower.w64(127)),
        Sd.Word.cat(8n, 56n, Sd.Word.resize(1n+q, 8n, tail), Word.zero(56n)), et7_bits)),
    FP.pack_word_alu(len4_sub, Sd.Word.resize(1n+q, 8n, tail)))
  +r1 = Sm.Sem.reg_set(regs, ra, va)
  +r2 = Sm.Sem.reg_set(r1, rb, vb)
  +r3 = Sm.Sem.reg_set(r2, reuse_r, Word.zero(64n))
  +e1 = BSp.BSp.exec_to_if_false(~on_call,
          Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
          Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
          Ir.Bir.Stmt.set{ra, tail_e}, regs, mem, Sm.Bir.Step.cont{r1, mem}, hle1,
          FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{ra, tail_e}, regs, mem,
            Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, ra, Sm.Sem.eval_expr(tail_e, regs, mem)), mem},
            Sm.Bir.Step.cont{r1, mem},
            BSp.BSp.exec_to_set(~on_call, ra, tail_e, regs, mem),
            Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, ra, v), mem},
              Sm.Sem.eval_expr(tail_e, regs, mem), va, etail)))
  +e2 = BSp.BSp.exec_to_set(~on_call, rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), r1, mem)
  +e3 = BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}, r2, mem)
  +e_hi = FP.exec_to_cont_seq(~on_call,
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
              Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
              Ir.Bir.Stmt.set{ra, tail_e}},
            Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())}, Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}},
            regs, mem, r1, mem, r3, mem, e1,
            FP.exec_to_cont_seq(~on_call, Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
              Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}, r1, mem, r2, mem, r3, mem, e2, e3))
  +et7 = BSp.BSp.exec_to_if_true(~on_call,
           Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}},
           Ir.Bir.do([
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
               Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
               Ir.Bir.Stmt.set{ra, tail_e}},
             Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
             Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
           ]),
           Ir.Bir.do([
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
               Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.true())},
               Ir.Bir.Stmt.set{ra, Fl.Flat.imm_nullary(Lo.Lower.lab.false())}},
             Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(1048576)}}},
             Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
           ]),
           regs, mem, Sm.Bir.Step.cont{r3, mem}, hbit20, e_hi)
  +efull = BSp.BSp.exec_to_if_false(~on_call,
             Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(Fl.Flat.tag.nullary())}},
             Ir.Bir.do([
               Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                 Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
                 Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
               Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
               Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
             ]),
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
               Ir.Bir.do([
                 Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
                 Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                   Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
                   Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
                 Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
               ]),
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
               }
             },
             regs, mem, Sm.Bir.Step.cont{r3, mem}, hc1,
             BSp.BSp.exec_to_if_false(~on_call,
               Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
               Ir.Bir.do([
                 Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
                 Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                   Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
                   Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
                 Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
               ]),
               Ir.Bir.Stmt.if{
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
               },
               regs, mem, Sm.Bir.Step.cont{r3, mem}, hc2,
               BSp.BSp.exec_to_if_true(~on_call,
                 Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                 FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
                 Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r),
                 regs, mem, Sm.Bir.Step.cont{r3, mem}, hc3, et7)))
  +hra3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, ra), Sm.Sem.reg_get(r2, ra), va,
            Bp.BirP.reg_get_set_other(r2, reuse_r, ra, Word.zero(64n))(hne_ar),
            Equal.trans(Word(64n), Sm.Sem.reg_get(r2, ra), Sm.Sem.reg_get(r1, ra), va,
              Bp.BirP.reg_get_set_other(r1, rb, ra, vb)(hne_ab),
              Bp.BirP.reg_get_set_same(regs, ra, va)))
  +hrb3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, rb), Sm.Sem.reg_get(r2, rb), vb,
            Bp.BirP.reg_get_set_other(r2, reuse_r, rb, Word.zero(64n))(hne_br),
            Bp.BirP.reg_get_set_same(r1, rb, vb))
  +hrr3 = Bp.BirP.reg_get_set_same(r2, reuse_r, Word.zero(64n))
  (r3, (efull, (hra3, (hrb3, (hrr3,
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r3, ra), va, hra3) : FP.ValRel(labs, mem, _, Pg.Program.word(1n+q, tail));
     FP.val_rel_word(labs, mem, q, Bp.BirP.lt_step(q, 7n, hq), tail),
     (Lo.Lower.lab.unit(), (hlu, hrb3))))))))

# Prj setup Path 4: heap pointer (tag 0) -> delegates identically to `Rc.emit_prj_setup`!
def FP.prj_setup_heap(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +res: Sm.Bir.Step,
  hal: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, sr)) == Word.zero(3n) : Word(3n)},
  erc: BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, res)
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, res):
  +lo3 = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}} : Ir.Bir.Expr}
  +eand = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
    Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, sr)), Word.zero(61n)),
    Word.zero(64n),
    FP.eval_and_7_eq_lo3(Sm.Sem.reg_get(regs, sr)),
    Equal.cong(Word(3n), Word(64n), t3 => Sd.Word.cat(3n, 61n, t3, Word.zero(61n)),
      Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, sr)), Word.zero(3n), hal))
  +hc1 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(Fl.Flat.tag.nullary()))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Word.zero(64n), eand)
  +hc2 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(2))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Word.zero(64n), eand)
  +hc3 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(7))),
           Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Word.zero(64n), eand)
  BSp.BSp.exec_to_if_false(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(Fl.Flat.tag.nullary())}},
    Ir.Bir.do([
      Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
      Ir.Bir.Stmt.set{rb, Lo.Lower.imm_lab(Lo.Lower.lab.unit())},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
    ]),
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
        Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
      ]),
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
        FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
        Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
      }
    },
    regs, mem, res, hc1,
    BSp.BSp.exec_to_if_false(~on_call,
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.do([
        Ir.Bir.Stmt.set{ra, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())},
        Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
          Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Ir.Bir.u64(4294967288, 4294967295)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
      ]),
      Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
        FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
        Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)
      },
      regs, mem, res, hc2,
      BSp.BSp.exec_to_if_false(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, lo3, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
        FP.prj_setup_on_tag7(sr, ra, rb, reuse_r),
        Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r),
        regs, mem, res, hc3, erc)))

# --- 2.6 `Flat.emit_arm_unpack` ---

def FP.apply_load_fields(n: Nat, +mem: List<&2, Word(8n)>, +p: Word(64n), +reg: Nat, +off: U32, regs: List<&2, Word(64n)>) -> List<&2, Word(64n)>:
  match n:
    case 0n: regs
    case 1n+m:
      FP.apply_load_fields(m, mem, p, 1n+reg, U32.add(off, 8),
        Sm.Sem.reg_set(regs, reg, Sm.Sem.load64(mem, Sm.Sem.addr32(p, off))))

def FP.load_flat_fields_exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  n: Nat, +sr: Nat, +reg: Nat, +off: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +hlt: {Nat.is_lt(sr, reg) == True{} : Bool},
  +hsr: {Sm.Sem.reg_get(regs, sr) == p : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.load_flat_fields(n, sr, reg, off), regs, mem,
       Sm.Bir.Step.cont{FP.apply_load_fields(n, mem, p, reg, off, regs), mem}):
  match n:
    case 0n:
      BSp.BSp.exec_to_nop(~on_call, regs, mem)
    case 1n+(+m):
      +v = Sm.Sem.load64(mem, Sm.Sem.addr32(p, off))
      +r1 = Sm.Sem.reg_set(regs, reg, v)
      +e1 = FP.exec_to_cast(~on_call,
              Ir.Bir.Stmt.set{reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, off}}, regs, mem,
              Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, reg, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), off))), mem},
              Sm.Bir.Step.cont{r1, mem},
              BSp.BSp.exec_to_set(~on_call, reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, off}, regs, mem),
              Equal.cong(Word(64n), Sm.Bir.Step, q => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, reg, Sm.Sem.load64(mem, Sm.Sem.addr32(q, off))), mem},
                Sm.Sem.reg_get(regs, sr), p, hsr))
      +hsr1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, sr), Sm.Sem.reg_get(regs, sr), p,
                Bp.BirP.reg_get_set_other(regs, reg, sr, v)(Bp.BirP.lt_ne(sr, reg, hlt)), hsr)
      +e2 = FP.load_flat_fields_exec(~on_call, m, sr, 1n+reg, U32.add(off, 8), r1, mem, p, Bp.BirP.lt_step(sr, reg, hlt), hsr1)
      FP.exec_to_cont_seq(~on_call,
        Ir.Bir.Stmt.set{reg, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, off}},
        Fl.Flat.load_flat_fields(m, sr, 1n+reg, U32.add(off, 8)),
        regs, mem, r1, mem, FP.apply_load_fields(m, mem, p, 1n+reg, U32.add(off, 8), r1), mem, e1, e2)

def FP.apply_load_fields_preserves_lt(
  n: Nat, +mem: List<&2, Word(8n)>, +p: Word(64n), +reg: Nat, +off: U32,
  +regs: List<&2, Word(64n)>, +k: Nat, +hlt: {Nat.is_lt(k, reg) == True{} : Bool}
) -> {Sm.Sem.reg_get(FP.apply_load_fields(n, mem, p, reg, off, regs), k) == Sm.Sem.reg_get(regs, k) : Word(64n)}:
  match n:
    case 0n: {==}
    case 1n+(+m):
      +v = Sm.Sem.load64(mem, Sm.Sem.addr32(p, off))
      +r1 = Sm.Sem.reg_set(regs, reg, v)
      Equal.trans(Word(64n),
        Sm.Sem.reg_get(FP.apply_load_fields(m, mem, p, 1n+reg, U32.add(off, 8), r1), k),
        Sm.Sem.reg_get(r1, k), Sm.Sem.reg_get(regs, k),
        FP.apply_load_fields_preserves_lt(m, mem, p, 1n+reg, U32.add(off, 8), r1, k, Bp.BirP.lt_step(k, reg, hlt)),
        Bp.BirP.reg_get_set_other(regs, reg, k, v)(Bp.BirP.lt_ne(k, reg, hlt)))

# Arm unpack Path 1: `k == 0` -> `reuse_r = 0`, memory unchanged.
def FP.arm_unpack_zero(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +lid: U32, +sr: Nat, +base: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat, +body: Bk.Term,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_arm_unpack(0n, lid, sr, base, reuse_r, hdr_r, tmp_r, body), regs, mem,
       Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, reuse_r, Word.zero(64n)), mem}):
  BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}, regs, mem)

# Arm unpack Path 2a: `k == 2, lid == WCon`, tag 2 `Word(1)` -> unboxes `(bit, ImmNullary(WNil))`,
# `reuse_r = 0`, 0 heap loads, 0 RC ops, before `adjust_flat_fields`!
def FP.arm_unpack_wcon_int_one(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +sr: Nat, +base: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat, +body: Bk.Term,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +bit: Bool,
  +res: Sm.Bir.Step, hnd: {LP.LP.step_not_done(res) == True{} : Bool},
  hlt_sr: {Nat.is_lt(sr, base) == True{} : Bool},
  +hlt_rr: {Nat.is_lt(1n+base, reuse_r) == True{} : Bool},
  +hsr: {Sm.Sem.reg_get(regs, sr) == FP.pack_word(1n, WCon{bit, WNil{}}) : Word(64n)},
  hlt: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  hlf: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  hlwn: {Lo.Lower.lookup_name(labs, Pg.Program.name.wnil()) == Some{Lo.Lower.lab.wnil()} : Maybe<&2, U32>},
  eadj: @+r3: List<&2, Word(64n)> ->
        {Sm.Sem.reg_get(r3, base) == FP.bit_nullary(bit) : Word(64n)} ->
        {Sm.Sem.reg_get(r3, 1n+base) == FP.pack_nullary(Lo.Lower.lab.wnil()) : Word(64n)} ->
        {Sm.Sem.reg_get(r3, reuse_r) == Word.zero(64n) : Word(64n)} ->
        FP.ValRel(labs, mem, Sm.Sem.reg_get(r3, base), Pg.Program.bit(bit)) ->
        FP.ValRel(labs, mem, Sm.Sem.reg_get(r3, 1n+base), Pg.Program.word(0n, WNil{})) ->
        BSp.BSp.ExecTo(~on_call, Fl.Flat.adjust_flat_fields(2n, base, body, tmp_r), r3, mem, res)
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_arm_unpack(2n, Lo.Lower.lab.wcon(), sr, base, reuse_r, hdr_r, tmp_r, body), regs, mem, res):
  +wv = FP.pack_word(1n, WCon{bit, WNil{}})
  +len4 = Sd.Word.from_nat(4n, 1n)
  +bits8 = Sd.Word.resize(1n, 8n, WCon{bit, WNil{}})
  +is_int = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(2)}} : Ir.Bir.Expr}
  +len_e = {Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(11)}} : Ir.Bir.Expr}
  +eand = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, wv, Lo.Lower.w64(7)),
    Lo.Lower.w64(2),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, x, Lo.Lower.w64(7)), Sm.Sem.reg_get(regs, sr), wv, hsr),
    Equal.trans(Word(64n), Sm.Sem.eval_op(Ir.Bir.Op.and{}, wv, Lo.Lower.w64(7)),
      Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, wv), Word.zero(61n)), Lo.Lower.w64(2),
      FP.eval_and_7_eq_lo3(wv),
      Equal.cong(Word(3n), Word(64n), t3 => Sd.Word.cat(3n, 61n, t3, Word.zero(61n)),
        Sd.Word.low(3n, 61n, wv), FP.tag3_int(), FP.low3_pack_raw(len4, bits8, FP.tag3_int(), False{}))))
  +his_int = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(2))),
               Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(7)), Lo.Lower.w64(2), eand)
  +eb0 = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(regs, sr), Lo.Lower.w64(3)), Lo.Lower.w64(1)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, wv, Lo.Lower.w64(3)), Lo.Lower.w64(1)),
    FP.bit_w64(bit),
    Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, x, Lo.Lower.w64(3)), Lo.Lower.w64(1)),
      Sm.Sem.reg_get(regs, sr), wv, hsr),
    FP.pack_raw_bit0(len4, bit, Word.zero(7n), FP.tag3_int(), False{}))
  +va = FP.bit_nullary(bit)
  +vb = FP.pack_nullary(Lo.Lower.lab.wnil())
  +r1 = Sm.Sem.reg_set(regs, base, va)
  +r2 = Sm.Sem.reg_set(r1, 1n+base, vb)
  +r3 = Sm.Sem.reg_set(r2, reuse_r, Word.zero(64n))
  +e1 = FP.prj_setup_tag7_lo.bit_if(~on_call, sr, base, regs, mem, bit, eb0)
  +hsr1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, sr), Sm.Sem.reg_get(regs, sr), wv,
            Bp.BirP.reg_get_set_other(regs, base, sr, va)(Bp.BirP.lt_ne(sr, base, hlt_sr)), hsr)
  +elen = Equal.trans(Word(64n), Sm.Sem.eval_expr(len_e, r1, mem),
            Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, wv, Lo.Lower.w64(11)), Lo.Lower.w64(1),
            Equal.cong(Word(64n), Word(64n), x => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, x, Lo.Lower.w64(11)),
              Sm.Sem.reg_get(r1, sr), wv, hsr1),
            FP.pack_word_shr11(len4, bits8))
  +hle1 = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, x, Lo.Lower.w64(1))),
            Sm.Sem.eval_expr(len_e, r1, mem), Lo.Lower.w64(1), elen)
  +e2 = BSp.BSp.exec_to_if_true(~on_call,
          Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
          Ir.Bir.Stmt.set{1n+base, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
          Ir.Bir.Stmt.set{1n+base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
              Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                  Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                  Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
                Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                  Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(4)}},
                  Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}},
              Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
            Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}},
          r1, mem, Sm.Bir.Step.cont{r2, mem}, hle1,
          BSp.BSp.exec_to_set(~on_call, 1n+base, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil()), r1, mem))
  +e3 = BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}, r2, mem)
  +s_unbox = Ir.Bir.do([
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Stmt.set{base, Fl.Flat.imm_nullary(Lo.Lower.lab.true())},
      Ir.Bir.Stmt.set{base, Fl.Flat.imm_nullary(Lo.Lower.lab.false())}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Stmt.set{1n+base, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
      Ir.Bir.Stmt.set{1n+base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.or{},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
              Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
              Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
            Ir.Bir.Expr.op{Ir.Bir.Op.and{},
              Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(4)}},
              Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}},
    Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])
  +heap_unpack = Ir.Bir.do([
    Fl.Flat.load_flat_fields(2n, sr, base, 16),
    Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
      Ir.Bir.do([Fl.Flat.inc_flat_fields(2n, base, tmp_r), Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}])
    }
  ])
  +eunbox = FP.exec_to_cont_seq(~on_call,
              Ir.Bir.Stmt.if{
                Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                Ir.Bir.Stmt.set{base, Fl.Flat.imm_nullary(Lo.Lower.lab.true())},
                Ir.Bir.Stmt.set{base, Fl.Flat.imm_nullary(Lo.Lower.lab.false())}},
              Ir.Bir.Stmt.seq{
                Ir.Bir.Stmt.if{
                  Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                  Ir.Bir.Stmt.set{1n+base, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
                  Ir.Bir.Stmt.set{1n+base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                    Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                      Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                          Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                          Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
                        Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(4)}},
                          Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}},
                      Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
                    Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}},
                Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}},
              regs, mem, r1, mem, r3, mem, e1,
              FP.exec_to_cont_seq(~on_call,
                Ir.Bir.Stmt.if{
                  Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                  Ir.Bir.Stmt.set{1n+base, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())},
                  Ir.Bir.Stmt.set{1n+base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                    Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                      Ir.Bir.Expr.op{Ir.Bir.Op.or{},
                        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
                          Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, len_e, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                          Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
                        Ir.Bir.Expr.op{Ir.Bir.Op.and{},
                          Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(4)}},
                          Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}},
                      Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
                    Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}},
                Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
                r1, mem, r2, mem, r3, mem, e2, e3))
  +hra3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, base), Sm.Sem.reg_get(r2, base), va,
            Bp.BirP.reg_get_set_other(r2, reuse_r, base, Word.zero(64n))(Bp.BirP.lt_ne(base, reuse_r, BSp.BSp.nat_lt_of_lt_le(base, 1n+base, reuse_r, Bp.BirP.lt_succ_self(base), Bp.BirP.lt_step(1n+base, reuse_r, hlt_rr)))),
            Equal.trans(Word(64n), Sm.Sem.reg_get(r2, base), Sm.Sem.reg_get(r1, base), va,
              Bp.BirP.reg_get_set_other(r1, 1n+base, base, vb)(Bp.BirP.lt_ne(base, 1n+base, Bp.BirP.lt_succ_self(base))),
              Bp.BirP.reg_get_set_same(regs, base, va)))
  +hrb3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, 1n+base), Sm.Sem.reg_get(r2, 1n+base), vb,
            Bp.BirP.reg_get_set_other(r2, reuse_r, 1n+base, Word.zero(64n))(Bp.BirP.lt_ne(1n+base, reuse_r, hlt_rr)),
            Bp.BirP.reg_get_set_same(r1, 1n+base, vb))
  +hrr3 = Bp.BirP.reg_get_set_same(r2, reuse_r, Word.zero(64n))
  +vra: FP.ValRel(labs, mem, Sm.Sem.reg_get(r3, base), Pg.Program.bit(bit)) =
    %Equal.sym(Word(64n), Sm.Sem.reg_get(r3, base), va, hra3) : FP.ValRel(labs, mem, _, Pg.Program.bit(bit));
    FP.val_rel_bit(labs, mem, bit, hlt, hlf)
  +vrb: FP.ValRel(labs, mem, Sm.Sem.reg_get(r3, 1n+base), Pg.Program.word(0n, WNil{})) =
    %Equal.sym(Word(64n), Sm.Sem.reg_get(r3, 1n+base), vb, hrb3) : FP.ValRel(labs, mem, _, Pg.Program.word(0n, WNil{}));
    FP.val_rel_nullary(labs, mem, Pg.Program.name.wnil(), Lo.Lower.lab.wnil(), hlwn)
  BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.if{is_int, s_unbox, heap_unpack},
    Fl.Flat.adjust_flat_fields(2n, base, body, tmp_r),
    regs, mem, r3, mem, res, hnd,
    BSp.BSp.exec_to_if_true(~on_call, is_int, s_unbox, heap_unpack, regs, mem, Sm.Bir.Step.cont{r3, mem}, his_int, eunbox),
    eadj(r3, hra3, hrb3, hrr3, vra, vrb))

# Arm unpack Path 3: heap flat ctor (`k = 1+km`, `rc == 1`, non-WCon or heap ptr) ->
# loads `k` fields, sets `reuse_r = sr` (0 `rt_inc`, 0 `rt_dec`!), then runs `adjust_flat_fields`!
def FP.arm_unpack_heap_unique(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +km: Nat, +lid: U32, +sr: Nat, +base: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat, +body: Bk.Term,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +res: Sm.Bir.Step, hnd: {LP.LP.step_not_done(res) == True{} : Bool},
  hnw: {Bool.and(U32.is_eq(lid, Lo.Lower.lab.wcon()), Nat.is_eq(1n+km, 2n)) == False{} : Bool},
  +hlt_sr: {Nat.is_lt(sr, base) == True{} : Bool},
  hne_hdr_sr: {Nat.is_eq(hdr_r, sr) == False{} : Bool},
  +hsr: {Sm.Sem.reg_get(regs, sr) == p : Word(64n)},
  hrc1: {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(32)) == Lo.Lower.w64(1) : Word(64n)},
  eadj: BSp.BSp.ExecTo(~on_call, Fl.Flat.adjust_flat_fields(1n+km, base, body, tmp_r),
          Sm.Sem.reg_set(
            Sm.Sem.reg_set(FP.apply_load_fields(1n+km, mem, p, base, 16, regs), hdr_r, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0))),
            reuse_r, p),
          mem, res)
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_arm_unpack(1n+km, lid, sr, base, reuse_r, hdr_r, tmp_r, body), regs, mem, res):
  +k = {1n+km : Nat}
  +r1 = FP.apply_load_fields(k, mem, p, base, 16, regs)
  +hdr = Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0))
  +r2 = Sm.Sem.reg_set(r1, hdr_r, hdr)
  +r3 = Sm.Sem.reg_set(r2, reuse_r, p)
  +e1 = FP.load_flat_fields_exec(~on_call, k, sr, base, 16, regs, mem, p, hlt_sr, hsr)
  +hsr1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, sr), Sm.Sem.reg_get(regs, sr), p,
            FP.apply_load_fields_preserves_lt(k, mem, p, base, 16, regs, sr, hlt_sr), hsr)
  +e2 = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, r1, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, hdr_r, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(r1, sr), 0))), mem},
          Sm.Bir.Step.cont{r2, mem},
          BSp.BSp.exec_to_set(~on_call, hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}, r1, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, q => Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, hdr_r, Sm.Sem.load64(mem, Sm.Sem.addr32(q, 0))), mem},
            Sm.Sem.reg_get(r1, sr), p, hsr1))
  +hc = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(r2, hdr_r), Lo.Lower.w64(32)), Lo.Lower.w64(1))),
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Lo.Lower.w64(32)), Lo.Lower.w64(1))),
    True{},
    Equal.cong(Word(64n), Bool, h => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, h, Lo.Lower.w64(32)), Lo.Lower.w64(1))),
      Sm.Sem.reg_get(r2, hdr_r), hdr, Bp.BirP.reg_get_set_same(r1, hdr_r, hdr)),
    Equal.cong(Word(64n), Bool, v => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, v, Lo.Lower.w64(1))),
      Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Lo.Lower.w64(32)), Lo.Lower.w64(1), hrc1))
  +hsr2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, sr), Sm.Sem.reg_get(r1, sr), p,
            Bp.BirP.reg_get_set_other(r1, hdr_r, sr, hdr)(hne_hdr_sr), hsr1)
  +e3 = BSp.BSp.exec_to_if_true(~on_call,
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
          Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
          Ir.Bir.do([Fl.Flat.inc_flat_fields(k, base, tmp_r), Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
          r2, mem, Sm.Bir.Step.cont{r3, mem}, hc,
          FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}}, r2, mem,
            Sm.Bir.Step.cont{Sm.Sem.reg_set(r2, reuse_r, Sm.Sem.reg_get(r2, sr)), mem},
            Sm.Bir.Step.cont{r3, mem},
            BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.get{sr}, r2, mem),
            Equal.cong(Word(64n), Sm.Bir.Step, q => Sm.Bir.Step.cont{Sm.Sem.reg_set(r2, reuse_r, q), mem},
              Sm.Sem.reg_get(r2, sr), p, hsr2)))
  +heap_unpack = Ir.Bir.do([
    Fl.Flat.load_flat_fields(k, sr, base, 16),
    Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
      Ir.Bir.do([Fl.Flat.inc_flat_fields(k, base, tmp_r), Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}])
    }
  ])
  +eh = FP.exec_to_cont_seq(~on_call, Fl.Flat.load_flat_fields(k, sr, base, 16),
          Ir.Bir.Stmt.seq{
            Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
              Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
              Ir.Bir.do([Fl.Flat.inc_flat_fields(k, base, tmp_r), Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}])}},
          regs, mem, r1, mem, r3, mem, e1,
          FP.exec_to_cont_seq(~on_call,
            Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
              Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
              Ir.Bir.do([Fl.Flat.inc_flat_fields(k, base, tmp_r), Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}])},
            r1, mem, r2, mem, r3, mem, e2, e3))
  %Equal.sym(Bool, U32.is_eq(lid, Lo.Lower.lab.wcon()) && Nat.is_eq(k, 2n), False{}, hnw) :
    BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_arm_unpack.wcon(_, sr, base, reuse_r, heap_unpack, Fl.Flat.adjust_flat_fields(k, base, body, tmp_r)), regs, mem, res)
  BSp.BSp.exec_to_seq(~on_call, heap_unpack, Fl.Flat.adjust_flat_fields(k, base, body, tmp_r),
    regs, mem, r3, mem, res, hnd, eh, eadj)

# --- 2.7 Host Byte Codec & Entry Wrapper (`emit_decode_bytes`, `emit_encode_bytes`, `entry_wrapper`) ---

# Inductive representation invariant for a flat `List (Word 8)` in linear memory:
#   - `Nil{}` = `ImmNullary(nil)` (tag 6, 0 heap bytes!)
#   - `Con{b, rest}` = flat 32-byte node `[hdr(flags=18, arity=3), ImmLab(con), pack_byte(b), rest_v]`
def FP.FlatByteList(+mem: List<&2, Word(8n)>, +v: Word(64n), bs: List<&2, Word(8n)>) -> Data:
  match bs:
    case Nil{}:
      {v == FP.pack_nullary(Lo.Lower.lab.nil()) : Word(64n)}
    case Con{b, rest}:
      LP.LP.And2({Sd.Word.low(3n, 61n, v) == Word.zero(3n) : Word(3n)},
      LP.LP.And2({Sd.Word.is_zero(64n, v) == False{} : Bool},
      LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)) == Fl.Flat.ctor_header(3) : Word(64n)},
      LP.LP.And2({Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)) == Lo.Lower.w64(Fl.Flat.ctor_lo(3)) : Word(64n)},
      LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v, 8)) == Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.con()), Vl.Val.tag.lab()) : Word(64n)},
      LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v, 16)) == FP.pack_byte(b) : Word(64n)},
                 FP.FlatByteList(mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 24)), rest)))))))

# Every `FP.FlatByteList(mem, v, bs)` satisfies `FP.ValRel(labs, mem, v, Program.bytes(bs))`!
def FP.flat_byte_list_to_val_rel(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, bs: List<&2, Word(8n)>, +v: Word(64n),
  +hlnil: {Lo.Lower.lookup_name(labs, Pg.Program.name.nil()) == Some{Lo.Lower.lab.nil()} : Maybe<&2, U32>},
  +hlcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.con()) == Some{Lo.Lower.lab.con()} : Maybe<&2, U32>},
  hbl: FP.FlatByteList(mem, v, bs)
) -> FP.ValRel(labs, mem, v, Pg.Program.bytes(bs)):
  match bs:
    case Nil{}:
      %Equal.sym(Word(64n), v, FP.pack_nullary(Lo.Lower.lab.nil()), hbl) : FP.ValRel(labs, mem, _, Pg.Program.bytes(Nil{}))
      FP.val_rel_nullary(labs, mem, Pg.Program.name.nil(), Lo.Lower.lab.nil(), hlnil)
    case Con{+b, +rest}:
      (hal, (hnn, (hhdr, (_, (htag, (hb, hrest)))))) = hbl
      +vb: FP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 16)), Pg.Program.word(8n, b)) =
        %Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(v, 16)), FP.pack_byte(b), hb) :
          FP.ValRel(labs, mem, _, Pg.Program.word(8n, b));
        FP.val_rel_byte(labs, mem, b)
      +vr = FP.flat_byte_list_to_val_rel(labs, mem, rest, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 24)), hlnil, hlcon, hrest)
      FP.val_rel_flat_ctor(labs, mem, v, Pg.Program.name.con(), Lo.Lower.lab.con(), 2n, 1,
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}},
        {==}, {==}, hlcon, hal, hnn, hhdr, htag,
        ({==}, (vb, ({==}, (vr, {==})))))

# `Flat.emit_decode_bytes` on empty input (`len_r == 0`):
# produces `dst_r = ImmNullary(nil)` with ZERO allocations, satisfying `FP.FlatByteList` & `FP.ValRel`!
def FP.decode_bytes_nil(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +ptr_r: Nat, +len_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hne_dl: {Nat.is_eq(dst_r, len_r) == False{} : Bool},
  hne_td: {Nat.is_eq(tmp_base, dst_r) == False{} : Bool},
  hlen0: {Sm.Sem.reg_get(regs, len_r) == Word.zero(64n) : Word(64n)},
  hlnil: {Lo.Lower.lookup_name(labs, Pg.Program.name.nil()) == Some{Lo.Lower.lab.nil()} : Maybe<&2, U32>}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_decode_bytes(ptr_r, len_r, dst_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(FP.FlatByteList(mem, Sm.Sem.reg_get(regs2, dst_r), Nil{}),
               FP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, dst_r), Pg.Program.bytes(Nil{}))))):
  +vnil = FP.pack_nullary(Lo.Lower.lab.nil())
  +r1 = Sm.Sem.reg_set(regs, dst_r, vnil)
  +r2 = Sm.Sem.reg_set(r1, tmp_base, Word.zero(64n))
  +hlen1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, len_r), Sm.Sem.reg_get(regs, len_r), Word.zero(64n),
             Bp.BirP.reg_get_set_other(regs, dst_r, len_r, vnil)(hne_dl), hlen0)
  +e1 = BSp.BSp.exec_to_set(~on_call, dst_r, Fl.Flat.imm_nullary(Lo.Lower.lab.nil()), regs, mem)
  +e2 = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}}, r1, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, tmp_base, Sm.Sem.reg_get(r1, len_r)), mem},
          Sm.Bir.Step.cont{r2, mem},
          BSp.BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.get{len_r}, r1, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, tmp_base, v), mem},
            Sm.Sem.reg_get(r1, len_r), Word.zero(64n), hlen1))
  +hi0 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
           Sm.Sem.reg_get(r2, tmp_base), Word.zero(64n), Bp.BirP.reg_get_set_same(r1, tmp_base, Word.zero(64n)))
  +loop_body = Ir.Bir.do([
    Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    Ir.Bir.do([
      Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{tmp_base}}},
      Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}},
      Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.and{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
          Ir.Bir.Expr.load32{Ir.Bir.Expr.get{4n+tmp_base}, 0},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
            Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
            Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(255)}}}
    ]),
    Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
        Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.const64{Lo.Lower.w64(2048)}, Ir.Bir.Expr.get{1n+tmp_base}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}},
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(3)}], 5n+tmp_base},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{5n+tmp_base}},
      Ir.Bir.Stmt.halt{1},
      Ir.Bir.do([
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{5n+tmp_base}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(3)}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{5n+tmp_base}, 8, Lo.Lower.imm_lab(Lo.Lower.lab.con())},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{5n+tmp_base}, 16, Ir.Bir.Expr.get{2n+tmp_base}},
        Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{5n+tmp_base}, 24, Ir.Bir.Expr.get{dst_r}},
        Ir.Bir.Stmt.set{dst_r, Ir.Bir.Expr.get{5n+tmp_base}}
      ])
    }
  ])
  +e3 = BSp.BSp.exec_to_while_done(~on_call, Ir.Bir.Expr.get{tmp_base}, loop_body, r2, mem, hi0)
  +efull = FP.exec_to_cont_seq(~on_call,
             Ir.Bir.Stmt.set{dst_r, Fl.Flat.imm_nullary(Lo.Lower.lab.nil())},
             Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}}, Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, loop_body}},
             regs, mem, r1, mem, r2, mem, e1,
             FP.exec_to_cont_seq(~on_call,
               Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}},
               Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, loop_body}, r1, mem, r2, mem, r2, mem, e2, e3))
  +hdst = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, dst_r), Sm.Sem.reg_get(r1, dst_r), vnil,
            Bp.BirP.reg_get_set_other(r1, tmp_base, dst_r, Word.zero(64n))(hne_td),
            Bp.BirP.reg_get_set_same(regs, dst_r, vnil))
  (r2, (efull, (hdst,
    %Equal.sym(Word(64n), Sm.Sem.reg_get(r2, dst_r), vnil, hdst) : FP.ValRel(labs, mem, _, Pg.Program.bytes(Nil{}));
    FP.val_rel_nullary(labs, mem, Pg.Program.name.nil(), Lo.Lower.lab.nil(), hlnil))))

# `Flat.emit_encode_bytes` sub-piece: `decode_word` succeeds on `FP.pack_byte(b)`
# recovering exact byte `Sd.Word.pad(8n, 56n, b)` (with 0 heap loads!).
def FP.encode_decode_word_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +word_r: Nat, +byte_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +b: Word(8n),
  +hw: {Sm.Sem.reg_get(regs, word_r) == FP.pack_byte(b) : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call,
       Ir.Bir.Stmt.if{
         Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
           Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(16775175)}},
           Ir.Bir.Expr.const64{Lo.Lower.w64(16386)}},
         Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{},
           Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
           Ir.Bir.Expr.const64{Lo.Lower.w64(255)}}},
         Ir.Bir.Stmt.halt{2}
       },
       regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, byte_r, Sd.Word.pad(8n, 56n, b)), mem}):
  +is_u8 = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(16775175)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(16386)}} : Ir.Bir.Expr}
  +dec_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{word_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(255)}} : Ir.Bir.Expr}
  +hu8 = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, word_r), Lo.Lower.w64(16775175)),
    Sm.Sem.eval_op(Ir.Bir.Op.and{}, FP.pack_byte(b), Lo.Lower.w64(16775175)),
    Lo.Lower.w64(16386),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.and{}, w, Lo.Lower.w64(16775175)),
      Sm.Sem.reg_get(regs, word_r), FP.pack_byte(b), hw),
    FP.pack_byte_is_u8(b))
  +hc = Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, x, Lo.Lower.w64(16386))),
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.reg_get(regs, word_r), Lo.Lower.w64(16775175)),
          Lo.Lower.w64(16386), hu8)
  +eb = Equal.trans(Word(64n), Sm.Sem.eval_expr(dec_e, regs, mem),
          Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, FP.pack_byte(b), Lo.Lower.w64(3)), Lo.Lower.w64(255)),
          Sd.Word.pad(8n, 56n, b),
          Equal.cong(Word(64n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.and{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, w, Lo.Lower.w64(3)), Lo.Lower.w64(255)),
            Sm.Sem.reg_get(regs, word_r), FP.pack_byte(b), hw),
          FP.unpack_pack_byte64(b))
  BSp.BSp.exec_to_if_true(~on_call, is_u8, Ir.Bir.Stmt.set{byte_r, dec_e}, Ir.Bir.Stmt.halt{2},
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, byte_r, Sd.Word.pad(8n, 56n, b)), mem}, hc,
    FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{byte_r, dec_e}, regs, mem,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, byte_r, Sm.Sem.eval_expr(dec_e, regs, mem)), mem},
      Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, byte_r, Sd.Word.pad(8n, 56n, b)), mem},
      BSp.BSp.exec_to_set(~on_call, byte_r, dec_e, regs, mem),
      Equal.cong(Word(64n), Sm.Bir.Step, v => Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, byte_r, v), mem},
        Sm.Sem.eval_expr(dec_e, regs, mem), Sd.Word.pad(8n, 56n, b), eb)))

# Pure byte-list codec round-trip over arbitrary `bs: List<&2, Word(8n)>`:
# encoding each decoded unboxed `FP.pack_byte(b)` recovers the exact input byte list!
def FP.encode_packed_bytes(vs: List<&2, Word(64n)>) -> List<&2, Word(8n)>:
  match vs:
    case Nil{}: []
    case Con{v, rest}: Con{FP.unpack_byte(v), FP.encode_packed_bytes(rest)}

def FP.decode_packed_bytes(bs: List<&2, Word(8n)>) -> List<&2, Word(64n)>:
  match bs:
    case Nil{}: []
    case Con{b, rest}: Con{FP.pack_byte(b), FP.decode_packed_bytes(rest)}

def FP.codec_roundtrip(bs: List<&2, Word(8n)>) ->
  {FP.encode_packed_bytes(FP.decode_packed_bytes(bs)) == bs : List<&2, Word(8n)>}:
  match bs:
    case Nil{}: {==}
    case Con{+b, +rest}:
      %Equal.sym(Word(8n), FP.unpack_byte(FP.pack_byte(b)), b, FP.unpack_pack_byte(b)) :
        {Con{_, FP.encode_packed_bytes(FP.decode_packed_bytes(rest))} == Con{b, rest} : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, rs => Con{b, rs},
        FP.encode_packed_bytes(FP.decode_packed_bytes(rest)), rest, FP.codec_roundtrip(rest))

# Extract the BIR function of `Flat.entry_wrapper.body` (shared by Simulation & Section 3!)
def FP.entry_wrapper_body_stmt(+fn_idx: U32) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Fl.Flat.emit_decode_bytes(0n, 1n, 2n, 6n),
    Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
      Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
      Ir.Bir.do([
        Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n),
        Rc.Rc.emit_dec(3n, 6n)
      ])
    },
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])

# `Flat.entry_wrapper` when `ok == False` halts cleanly with status `2`.
def FP.entry_wrapper_false_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.halt{2, mem}):
  BSp.BSp.exec_to_halt(~on_call, 2, regs, mem)

# `Flat.entry_wrapper` when `main` returns `0` (callee halted): immediately returns `0`
# preserving callee memory and halt status!
def FP.entry_wrapper_callee_zero(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>, +mem2: List<&2, Word(8n)>,
  edec: BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_decode_bytes(0n, 1n, 2n, 6n), regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  hcall: {on_call(fn_idx, [Sm.Sem.reg_get(regs1, 2n)], mem1) == Sm.Bir.Step.ret{Word.zero(64n), mem2} : Sm.Bir.Step}
) -> BSp.BSp.ExecTo(~on_call, FP.entry_wrapper_body_stmt(fn_idx), regs, mem, Sm.Bir.Step.ret{Word.zero(64n), mem2}):
  +regs2 = Sm.Sem.reg_set(regs1, 3n, Word.zero(64n))
  +ecall = BSp.BSp.exec_to_call_ret(~on_call, fn_idx, [Ir.Bir.Expr.get{2n}], 3n, regs1, mem1, Word.zero(64n), mem2, hcall)
  +heqz = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
            Sm.Sem.reg_get(regs2, 3n), Word.zero(64n), Bp.BirP.reg_get_set_same(regs1, 3n, Word.zero(64n)))
  +eif = BSp.BSp.exec_to_if_true(~on_call,
           Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
           Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
           Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)]),
           regs2, mem2, Sm.Bir.Step.ret{Word.zero(64n), mem2}, heqz,
           BSp.BSp.exec_to_ret(~on_call, Ir.Bir.Expr.const64{Word.zero(64n)}, regs2, mem2))
  +erest = BSp.BSp.exec_to_seq_ret(~on_call,
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
               Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
               Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)])},
             Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
             regs2, mem2, Word.zero(64n), mem2, eif)
  BSp.BSp.exec_to_seq(~on_call,
    Fl.Flat.emit_decode_bytes(0n, 1n, 2n, 6n),
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)])},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}}},
    regs, mem, regs1, mem1, Sm.Bir.Step.ret{Word.zero(64n), mem2}, {==}, edec,
    BSp.BSp.exec_to_seq(~on_call,
      Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)])},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}},
      regs1, mem1, regs2, mem2, Sm.Bir.Step.ret{Word.zero(64n), mem2}, {==}, ecall, erest))

# `Flat.entry_wrapper` full success path: decode -> call `main` (returns non-zero `res_v`) ->
# encode `(out_ptr, out_len)` to `mem[0..8]` -> `rt_dec(res_v)` -> returns `0` (status OK)!
def FP.entry_wrapper_ok(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>,
  +res_v: Word(64n), +mem2: List<&2, Word(8n)>,
  +regs3: List<&2, Word(64n)>, +mem3: List<&2, Word(8n)>,
  +regs4: List<&2, Word(64n)>, +mem4: List<&2, Word(8n)>,
  edec: BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_decode_bytes(0n, 1n, 2n, 6n), regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  hcall: {on_call(fn_idx, [Sm.Sem.reg_get(regs1, 2n)], mem1) == Sm.Bir.Step.ret{res_v, mem2} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, res_v) == False{} : Bool},
  eenc: BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Sm.Sem.reg_set(regs1, 3n, res_v), mem2, Sm.Bir.Step.cont{regs3, mem3}),
  edrop: BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_dec(3n, 6n), regs3, mem3, Sm.Bir.Step.cont{regs4, mem4})
) -> BSp.BSp.ExecTo(~on_call, FP.entry_wrapper_body_stmt(fn_idx), regs, mem, Sm.Bir.Step.ret{Word.zero(64n), mem4}):
  +regs2 = Sm.Sem.reg_set(regs1, 3n, res_v)
  +ecall = BSp.BSp.exec_to_call_ret(~on_call, fn_idx, [Ir.Bir.Expr.get{2n}], 3n, regs1, mem1, res_v, mem2, hcall)
  +heqz = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs2, 3n)))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, res_v))),
    False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
      Sm.Sem.reg_get(regs2, 3n), res_v, Bp.BirP.reg_get_set_same(regs1, 3n, res_v)),
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, res_v), False{}, hnn))
  +eenc_drop = FP.exec_to_cont_seq(~on_call,
                 Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n),
                 regs2, mem2, regs3, mem3, regs4, mem4, eenc, edrop)
  +eif = BSp.BSp.exec_to_if_false(~on_call,
           Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
           Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
           Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)]),
           regs2, mem2, Sm.Bir.Step.cont{regs4, mem4}, heqz, eenc_drop)
  +erest = BSp.BSp.exec_to_seq(~on_call,
             Ir.Bir.Stmt.if{
               Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
               Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
               Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)])},
             Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
             regs2, mem2, regs4, mem4, Sm.Bir.Step.ret{Word.zero(64n), mem4}, {==}, eif,
             BSp.BSp.exec_to_ret(~on_call, Ir.Bir.Expr.const64{Word.zero(64n)}, regs4, mem4))
  BSp.BSp.exec_to_seq(~on_call,
    Fl.Flat.emit_decode_bytes(0n, 1n, 2n, 6n),
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)])},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}}},
    regs, mem, regs1, mem1, Sm.Bir.Step.ret{Word.zero(64n), mem4}, {==}, edec,
    BSp.BSp.exec_to_seq(~on_call,
      Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)])},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}},
      regs1, mem1, regs2, mem2, Sm.Bir.Step.ret{Word.zero(64n), mem4}, {==}, ecall, erest))

# Note on `Flat.alloc_or_reuse`: for any 8-byte aligned pointer `p` (`low3(p) == 0`),
# bit 0 of `p` is `0`, so `p & w64_bool(b) == 0`, meaning `Flat.alloc_or_reuse`
# always safely falls through to `alloc_fresh` while preserving `rr` for `prj_wrap_exit`!
def FP.aligned_and_bool64_zero(p: Word(64n), b: Bool, hal: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)}) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, Sm.Sem.w64_bool(b)) == Word.zero(64n) : Word(64n)}:
  match p b:
    case WCon{False{}, +r} True{}:
      Equal.cong(Word(63n), Word(64n), t => WCon{False{}, t}, Word.and(63n, r, Word.zero(63n)), Word.zero(63n), FP.word_and_zero_r(63n, r))
    case WCon{False{}, +r} False{}:
      Equal.cong(Word(63n), Word(64n), t => WCon{False{}, t}, Word.and(63n, r, Word.zero(63n)), Word.zero(63n), FP.word_and_zero_r(63n, r))
    case WCon{True{}, _} _:
      Empty.absurd({Sm.Sem.eval_op(Ir.Bir.Op.and{}, p, Sm.Sem.w64_bool(b)) == Word.zero(64n) : Word(64n)},
        (%Equal.sym(Word(3n), Sd.Word.low(3n, 61n, p), Word.zero(3n), hal) : Vp.VP.is_zero3(_); Unit{}))

# Arm unpack Path 4: heap flat ctor (`k = 1+km`, `rc != 1`, non-WCon) ->
# loads `k` fields, increments each field via `inc_flat_fields`, calls `Rc.emit_dec(sr)`,
# clears `reuse_r = 0`, then runs `adjust_flat_fields`!
def FP.arm_unpack_heap_non_unique(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +km: Nat, +lid: U32, +sr: Nat, +base: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat, +body: Bk.Term,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +p: Word(64n),
  +regs_i: List<&2, Word(64n)>, +mem_i: List<&2, Word(8n)>,
  +regs_d: List<&2, Word(64n)>, +mem_d: List<&2, Word(8n)>,
  +res: Sm.Bir.Step, hnd: {LP.LP.step_not_done(res) == True{} : Bool},
  hnw: {Bool.and(U32.is_eq(lid, Lo.Lower.lab.wcon()), Nat.is_eq(1n+km, 2n)) == False{} : Bool},
  +hlt_sr: {Nat.is_lt(sr, base) == True{} : Bool},
  +hsr: {Sm.Sem.reg_get(regs, sr) == p : Word(64n)},
  hrc_ne1: {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)), Lo.Lower.w64(32)) != Lo.Lower.w64(1) : Word(64n)},
  einc: BSp.BSp.ExecTo(~on_call, Fl.Flat.inc_flat_fields(1n+km, base, tmp_r),
          Sm.Sem.reg_set(FP.apply_load_fields(1n+km, mem, p, base, 16, regs), hdr_r, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0))),
          mem, Sm.Bir.Step.cont{regs_i, mem_i}),
  edec: BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_dec(sr, tmp_r), regs_i, mem_i, Sm.Bir.Step.cont{regs_d, mem_d}),
  eadj: BSp.BSp.ExecTo(~on_call, Fl.Flat.adjust_flat_fields(1n+km, base, body, tmp_r),
          Sm.Sem.reg_set(regs_d, reuse_r, Word.zero(64n)), mem_d, res)
) -> BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_arm_unpack(1n+km, lid, sr, base, reuse_r, hdr_r, tmp_r, body), regs, mem, res):
  +k = {1n+km : Nat}
  +r1 = FP.apply_load_fields(k, mem, p, base, 16, regs)
  +hdr = Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0))
  +r2 = Sm.Sem.reg_set(r1, hdr_r, hdr)
  +r3 = Sm.Sem.reg_set(regs_d, reuse_r, Word.zero(64n))
  +e1 = FP.load_flat_fields_exec(~on_call, k, sr, base, 16, regs, mem, p, hlt_sr, hsr)
  +hsr1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, sr), Sm.Sem.reg_get(regs, sr), p,
            FP.apply_load_fields_preserves_lt(k, mem, p, base, 16, regs, sr, hlt_sr), hsr)
  +e2 = FP.exec_to_cast(~on_call, Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, r1, mem,
          Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, hdr_r, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(r1, sr), 0))), mem},
          Sm.Bir.Step.cont{r2, mem},
          BSp.BSp.exec_to_set(~on_call, hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}, r1, mem),
          Equal.cong(Word(64n), Sm.Bir.Step, q => Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, hdr_r, Sm.Sem.load64(mem, Sm.Sem.addr32(q, 0))), mem},
            Sm.Sem.reg_get(r1, sr), p, hsr1))
  +hc = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.reg_get(r2, hdr_r), Lo.Lower.w64(32)), Lo.Lower.w64(1))),
    Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Lo.Lower.w64(32)), Lo.Lower.w64(1))),
    False{},
    Equal.cong(Word(64n), Bool, h => Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, h, Lo.Lower.w64(32)), Lo.Lower.w64(1))),
      Sm.Sem.reg_get(r2, hdr_r), hdr, Bp.BirP.reg_get_set_same(r1, hdr_r, hdr)),
    Equal.cong(Word(64n), Bool, v => Sm.Sem.is_nonzero(v),
      Sm.Sem.eval_op(Ir.Bir.Op.eq{}, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Lo.Lower.w64(32)), Lo.Lower.w64(1)),
      Word.zero(64n), FP.eval_eq_ne(Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Lo.Lower.w64(32)), Lo.Lower.w64(1), hrc_ne1)))
  +e_else = FP.exec_to_cont_seq(~on_call, Fl.Flat.inc_flat_fields(k, base, tmp_r),
              Ir.Bir.Stmt.seq{Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}},
              r2, mem, regs_i, mem_i, r3, mem_d, einc,
              FP.exec_to_cont_seq(~on_call, Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
                regs_i, mem_i, regs_d, mem_d, r3, mem_d, edec,
                BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}, regs_d, mem_d)))
  +e3 = BSp.BSp.exec_to_if_false(~on_call,
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
          Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
          Ir.Bir.do([Fl.Flat.inc_flat_fields(k, base, tmp_r), Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
          r2, mem, Sm.Bir.Step.cont{r3, mem_d}, hc, e_else)
  +heap_unpack = Ir.Bir.do([
    Fl.Flat.load_flat_fields(k, sr, base, 16),
    Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
      Ir.Bir.do([Fl.Flat.inc_flat_fields(k, base, tmp_r), Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}])
    }
  ])
  +eh = FP.exec_to_cont_seq(~on_call, Fl.Flat.load_flat_fields(k, sr, base, 16),
          Ir.Bir.Stmt.seq{
            Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
              Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
              Ir.Bir.do([Fl.Flat.inc_flat_fields(k, base, tmp_r), Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}])}},
          regs, mem, r1, mem, r3, mem_d, e1,
          FP.exec_to_cont_seq(~on_call,
            Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
              Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
              Ir.Bir.do([Fl.Flat.inc_flat_fields(k, base, tmp_r), Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}])},
            r1, mem, r2, mem, r3, mem_d, e2, e3))
  %Equal.sym(Bool, U32.is_eq(lid, Lo.Lower.lab.wcon()) && Nat.is_eq(k, 2n), False{}, hnw) :
    BSp.BSp.ExecTo(~on_call, Fl.Flat.emit_arm_unpack.wcon(_, sr, base, reuse_r, heap_unpack, Fl.Flat.adjust_flat_fields(k, base, body, tmp_r)), regs, mem, res)
  BSp.BSp.exec_to_seq(~on_call, heap_unpack, Fl.Flat.adjust_flat_fields(k, base, body, tmp_r),
    regs, mem, r3, mem_d, res, hnd, eh, eadj)

# ==============================================================================
# 3. Universal Wasm 3.0 Validation & `in_subset` (`Flat.compile_slice1`)
# ==============================================================================

# --- 3.1 Unconditional `WEP.stmt_ok` for ALL `Flat.*` Emitters & `Flat.go` ---

def FP.stmt_ok_bir_do(ss: List<&2, Ir.Bir.Stmt>, h: {WEP.WEP.stmt_ok(Ir.Bir.do(ss)) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(Ir.Bir.do(ss)) == True{} : Bool}:
  h

def FP.stmt_ok_seq(+a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt,
  ha: {WEP.WEP.stmt_ok(a) == True{} : Bool}, hb: {WEP.WEP.stmt_ok(b) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{a, b}) == True{} : Bool}:
  VBP.VBP.and_intro(WEP.WEP.stmt_ok(a), WEP.WEP.stmt_ok(b), ha, hb)

def FP.stmt_ok_if(+c: Ir.Bir.Expr, +y: Ir.Bir.Stmt, +n: Ir.Bir.Stmt,
  hy: {WEP.WEP.stmt_ok(y) == True{} : Bool}, hn: {WEP.WEP.stmt_ok(n) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(Ir.Bir.Stmt.if{c, y, n}) == True{} : Bool}:
  VBP.VBP.and_intro(WEP.WEP.stmt_ok(y), WEP.WEP.stmt_ok(n), hy, hn)

def FP.rc_emit_inc_ok(+r: Nat, +t: Nat) -> {WEP.WEP.stmt_ok(Rc.Rc.emit_inc(r, t)) == True{} : Bool}:
  {==}

def FP.rc_emit_dec_ok(+r: Nat, +t: Nat) -> {WEP.WEP.stmt_ok(Rc.Rc.emit_dec(r, t)) == True{} : Bool}:
  {==}

def FP.rc_emit_inc_n_ok(n: Nat, +r: Nat, +t: Nat) -> {WEP.WEP.stmt_ok(Rc.Rc.emit_inc_n(n, r, t)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+(+m): FP.stmt_ok_seq(Rc.Rc.emit_inc(r, t), Rc.Rc.emit_inc_n(m, r, t), {==}, FP.rc_emit_inc_n_ok(m, r, t))

def FP.rc_emit_dec_n_ok(n: Nat, +r: Nat, +t: Nat) -> {WEP.WEP.stmt_ok(Rc.Rc.emit_dec_n(n, r, t)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+(+m): FP.stmt_ok_seq(Rc.Rc.emit_dec(r, t), Rc.Rc.emit_dec_n(m, r, t), {==}, FP.rc_emit_dec_n_ok(m, r, t))

def FP.rc_adjust_ref_ok(n: Nat, +r: Nat, +t: Nat) -> {WEP.WEP.stmt_ok(Rc.Rc.adjust_ref(n, r, t)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n+m: FP.rc_emit_inc_n_ok(1n+m, r, t)

def FP.rc_emit_tup_ok(reuse: Maybe<&2, Nat>, q: Bk.Quan, +ra: Nat, +rb: Nat, +nr: Nat) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Rc.Rc.emit_tup(reuse, q, ra, rb, nr))) == True{} : Bool}:
  match reuse q:
    case None{} Bk.Quan.Q0{}: {==}
    case None{} Bk.Quan.Q1{}: {==}
    case None{} Bk.Quan.Q2{}: {==}
    case Some{_} Bk.Quan.Q0{}: {==}
    case Some{_} Bk.Quan.Q1{}: {==}
    case Some{_} Bk.Quan.Q2{}: {==}

def FP.rc_drop_branch_diff_ok(env: List<&2, Nat>, +idx: Nat, +h: Bk.Term, +m: Bk.Term, +t: Nat) ->
  {WEP.WEP.stmt_ok(Rc.Rc.drop_branch_diff.go(env, idx, h, m, t)) == True{} : Bool}:
  match env:
    case Nil{}: {==}
    case Con{+r, +rest}:
      +u_this = An.Analysis.uses(h, idx)
      +u_other = An.Analysis.uses(m, idx)
      +diff = Nat.sub(Nat.max(u_this, u_other), u_this)
      FP.stmt_ok_seq(
        Rc.Rc.emit_dec_n(diff, r, t),
        Rc.Rc.drop_branch_diff.go(rest, 1n+idx, h, m, t),
        FP.rc_emit_dec_n_ok(diff, r, t),
        FP.rc_drop_branch_diff_ok(rest, 1n+idx, h, m, t))

def FP.rc_mat_if_ok(
  lid_m: Maybe<&2, U32>, +arg_r: Nat, +dh: Ir.Bir.Stmt, oh: Lo.LowerOut, +dm: Ir.Bir.Stmt, om: Lo.LowerOut, +nr: Nat,
  hdh: {WEP.WEP.stmt_ok(dh) == True{} : Bool},
  hoh: {WEP.WEP.stmt_ok(FP.out_stmt(oh)) == True{} : Bool},
  hdm: {WEP.WEP.stmt_ok(dm) == True{} : Bool},
  hom: {WEP.WEP.stmt_ok(FP.out_stmt(om)) == True{} : Bool}
) -> {WEP.WEP.stmt_ok(FP.out_stmt(Rc.Rc.mat_if(lid_m, arg_r, dh, oh, dm, om, nr))) == True{} : Bool}:
  match lid_m oh om:
    case Some{_} Lo.LowerOut{True{}, +sh, +rh, +nrh, _} Lo.LowerOut{True{}, +sm, +rm, +nrm, _}:
      +dst = Nat.max(nrh, nrm)
      VBP.VBP.and_intro(
        WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{dh, Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}}}),
        WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{dm, Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}}}),
        FP.stmt_ok_seq(dh, Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}},
          hdh, FP.stmt_ok_seq(sh, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rh}}, hoh, {==})),
        FP.stmt_ok_seq(dm, Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}},
          hdm, FP.stmt_ok_seq(sm, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rm}}, hom, {==})))
    case Some{_} Lo.LowerOut{True{}, _, _, _, _} Lo.LowerOut{False{}, _, _, _, _}: {==}
    case Some{_} Lo.LowerOut{False{}, _, _, _, _} _: {==}
    case None{} _ _: {==}

def FP.emit_free_reuse_opt_ok(reuse: Maybe<&2, Nat>, +slot_r: Nat) ->
  {WEP.WEP.stmt_ok(Fl.Flat.emit_free_reuse_opt(reuse, slot_r)) == True{} : Bool}:
  match reuse:
    case None{}: {==}
    case Some{_}: {==}

def FP.store_fields_ok(+dst: Nat, rs: List<&2, Nat>, +off: U32) ->
  {WEP.WEP.stmt_ok(Fl.Flat.store_fields(dst, rs, off)) == True{} : Bool}:
  match rs:
    case Nil{}: {==}
    case Con{_, rest}: FP.store_fields_ok(dst, rest, U32.add(off, 8))

def FP.alloc_or_reuse_ok(reuse: Maybe<&2, Nat>, +ar: U32, +dst: Nat, +af: Ir.Bir.Stmt,
  haf: {WEP.WEP.stmt_ok(af) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(Fl.Flat.alloc_or_reuse(reuse, ar, dst, af)) == True{} : Bool}:
  match reuse:
    case None{}: haf
    case Some{_}: haf

def FP.emit_flat_alloc_ok(+reuse: Maybe<&2, Nat>, +lid: U32, +rs: List<&2, Nat>, +nr: Nat) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.emit_flat_alloc(reuse, lid, rs, nr))) == True{} : Bool}:
  +ar = U32.add(1, U32.from_nat(List.length(&2, Nat, rs)))
  +af = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(ar)}], nr},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{nr}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  VBP.VBP.and_intro(
    WEP.WEP.stmt_ok(Fl.Flat.alloc_or_reuse(reuse, ar, nr, af)),
    WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{nr}, 0, Ir.Bir.Expr.const64{Fl.Flat.ctor_header(ar)}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{nr}, 8, Lo.Lower.imm_lab(lid)}, Fl.Flat.store_fields(nr, rs, 16)}}),
    FP.alloc_or_reuse_ok(reuse, ar, nr, af, {==}),
    FP.store_fields_ok(nr, rs, 16))

def FP.emit_wcon_fin_ok(+dst: Nat, +cond: Ir.Bir.Expr, +ps: Ir.Bir.Stmt, fb: Lo.LowerOut,
  hps: {WEP.WEP.stmt_ok(ps) == True{} : Bool}, hfb: {WEP.WEP.stmt_ok(FP.out_stmt(fb)) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.emit_wcon.fin(dst, cond, ps, fb))) == True{} : Bool}:
  match fb:
    case Lo.LowerOut{_, +fbs, +fbr, _, _}:
      VBP.VBP.and_intro(WEP.WEP.stmt_ok(ps), WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{fbs, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{fbr}}}),
        hps, FP.stmt_ok_seq(fbs, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{fbr}}, hfb, {==}))

def FP.emit_wcon_ok(+reuse: Maybe<&2, Nat>, +br: Nat, +tr: Nat, +nr: Nat) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.emit_wcon(reuse, br, tr, nr))) == True{} : Bool}:
  +fb = Fl.Flat.emit_flat_alloc(reuse, Lo.Lower.lab.wcon(), [br, tr], 4n+nr)
  +len_r = {1n+nr : Nat}
  +bits_r = {2n+nr : Nat}
  +b_val_r = {3n+nr : Nat}
  +is_true = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{br}, Fl.Flat.imm_nullary(Lo.Lower.lab.true())} : Ir.Bir.Expr}
  +is_false = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{br}, Fl.Flat.imm_nullary(Lo.Lower.lab.false())} : Ir.Bir.Expr}
  +bit_ok = {Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_true, is_false} : Ir.Bir.Expr}
  +is_wnil = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{tr}, Fl.Flat.imm_nullary(Lo.Lower.lab.wnil())} : Ir.Bir.Expr}
  +is_int = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{tr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}} : Ir.Bir.Expr}
  +tail_len = {Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{tr}, Ir.Bir.Expr.const64{Lo.Lower.w64(11)}} : Ir.Bir.Expr}
  +tail_int_ok = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, is_int, Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, tail_len, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}} : Ir.Bir.Expr}
  +pack_s = Ir.Bir.do([
    Ir.Bir.Stmt.set{b_val_r, Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{br}, Fl.Flat.imm_nullary(Lo.Lower.lab.true())}},
    Ir.Bir.Stmt.if{
      is_wnil,
      Ir.Bir.do([Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.get{b_val_r}}]),
      Ir.Bir.do([
        Ir.Bir.Stmt.set{len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, tail_len, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
        Ir.Bir.Stmt.set{bits_r, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{b_val_r},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{tr}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(255)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}}
      ])
    },
    Ir.Bir.Stmt.set{nr, Ir.Bir.Expr.op{Ir.Bir.Op.or{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
        Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}, Ir.Bir.Expr.get{bits_r}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}}
  ])
  FP.emit_wcon_fin_ok(nr,
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, bit_ok, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, is_wnil, tail_int_ok}},
    pack_s, fb, {==}, FP.emit_flat_alloc_ok(reuse, Lo.Lower.lab.wcon(), [br, tr], 4n+nr))

def FP.load_flat_fields_ok(n: Nat, +sr: Nat, +reg: Nat, +off: U32) ->
  {WEP.WEP.stmt_ok(Fl.Flat.load_flat_fields(n, sr, reg, off)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+m: FP.load_flat_fields_ok(m, sr, 1n+reg, U32.add(off, 8))

def FP.inc_flat_fields_ok(n: Nat, +reg: Nat, +tmp: Nat) ->
  {WEP.WEP.stmt_ok(Fl.Flat.inc_flat_fields(n, reg, tmp)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+(+m): FP.stmt_ok_seq(Rc.Rc.emit_inc(reg, tmp), Fl.Flat.inc_flat_fields(m, 1n+reg, tmp), {==}, FP.inc_flat_fields_ok(m, 1n+reg, tmp))

def FP.adjust_flat_fields_ok(n: Nat, +reg: Nat, +body: Bk.Term, +tmp: Nat) ->
  {WEP.WEP.stmt_ok(Fl.Flat.adjust_flat_fields(n, reg, body, tmp)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+(+m):
      FP.stmt_ok_seq(Rc.Rc.adjust_ref(An.Analysis.uses(body, m), reg, tmp),
        Fl.Flat.adjust_flat_fields(m, 1n+reg, body, tmp),
        FP.rc_adjust_ref_ok(An.Analysis.uses(body, m), reg, tmp),
        FP.adjust_flat_fields_ok(m, 1n+reg, body, tmp))

def FP.emit_arm_unpack_wcon_ok(is_wcon: Bool, +sr: Nat, +base: Nat, +rr: Nat, +hu: Ir.Bir.Stmt, +adj: Ir.Bir.Stmt,
  hhu: {WEP.WEP.stmt_ok(hu) == True{} : Bool}, hadj: {WEP.WEP.stmt_ok(adj) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(Fl.Flat.emit_arm_unpack.wcon(is_wcon, sr, base, rr, hu, adj)) == True{} : Bool}:
  match is_wcon:
    case False{}: FP.stmt_ok_seq(hu, adj, hhu, hadj)
    case True{}: VBP.VBP.and_intro(WEP.WEP.stmt_ok(hu), WEP.WEP.stmt_ok(adj), hhu, hadj)

def FP.emit_arm_unpack_ok(k: Nat, +lid: U32, +sr: Nat, +base: Nat, +rr: Nat, +hdr: Nat, +tmp: Nat, +body: Bk.Term) ->
  {WEP.WEP.stmt_ok(Fl.Flat.emit_arm_unpack(k, lid, sr, base, rr, hdr, tmp, body)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+(+km):
      +hu = Ir.Bir.do([
        Fl.Flat.load_flat_fields(1n+km, sr, base, 16),
        Ir.Bir.Stmt.set{hdr, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
          Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.get{sr}},
          Ir.Bir.do([Fl.Flat.inc_flat_fields(1n+km, base, tmp), Rc.Rc.emit_dec(sr, tmp), Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}])
        }
      ])
      +hhu = VBP.VBP.and_intro(
               WEP.WEP.stmt_ok(Fl.Flat.load_flat_fields(1n+km, sr, base, 16)),
               WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{
                 Ir.Bir.Stmt.set{hdr, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
                 Ir.Bir.Stmt.if{
                   Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                   Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.get{sr}},
                   Ir.Bir.do([Fl.Flat.inc_flat_fields(1n+km, base, tmp), Rc.Rc.emit_dec(sr, tmp), Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}])}}),
               FP.load_flat_fields_ok(1n+km, sr, base, 16),
               VBP.VBP.and_intro(WEP.WEP.stmt_ok(Fl.Flat.inc_flat_fields(1n+km, base, tmp)), True{},
                 FP.inc_flat_fields_ok(1n+km, base, tmp), {==}))
      FP.emit_arm_unpack_wcon_ok(U32.is_eq(lid, Lo.Lower.lab.wcon()) && Nat.is_eq(1n+km, 2n),
        sr, base, rr, hu, Fl.Flat.adjust_flat_fields(1n+km, base, body, tmp),
        hhu, FP.adjust_flat_fields_ok(1n+km, base, body, tmp))

def FP.drop_arm_diff_ok(env: List<&2, Nat>, +idx: Nat, +k: Nat, +body: Bk.Term, +fm: Bk.Term, +tmp: Nat) ->
  {WEP.WEP.stmt_ok(Fl.Flat.drop_arm_diff.go(env, idx, k, body, fm, tmp)) == True{} : Bool}:
  match env:
    case Nil{}: {==}
    case Con{+r, +rest}:
      FP.stmt_ok_seq(
        Rc.Rc.emit_dec_n(Nat.sub(An.Analysis.uses(fm, idx), An.Analysis.uses(body, Nat.add(k, idx))), r, tmp),
        Fl.Flat.drop_arm_diff.go(rest, 1n+idx, k, body, fm, tmp),
        FP.rc_emit_dec_n_ok(Nat.sub(An.Analysis.uses(fm, idx), An.Analysis.uses(body, Nat.add(k, idx))), r, tmp),
        FP.drop_arm_diff_ok(rest, 1n+idx, k, body, fm, tmp))

def FP.assign_params_ok(rs: List<&2, Nat>, +tbase: Nat) ->
  {WEP.WEP.stmt_ok(Lo.Lower.assign_params.go(rs, tbase)) == True{} : Bool}:
  match rs:
    case Nil{}: {==}
    case Con{_, rest}: FP.assign_params_ok(rest, 1n+tbase)

def FP.copy_from_temps_ok(n: Nat, +tbase: Nat, +p: Nat) ->
  {WEP.WEP.stmt_ok(Lo.Lower.copy_from_temps.go(n, tbase, p)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+m: FP.copy_from_temps_ok(m, 1n+tbase, 1n+p)

def FP.wrap_body_ok(ul: Bool, +cr: Nat, +rr: Nat, +s: Ir.Bir.Stmt, +or_: Nat,
  hs: {WEP.WEP.stmt_ok(s) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(Lo.Lower.wrap_body(ul, cr, rr, s, or_)) == True{} : Bool}:
  match ul:
    case False{}:
      FP.stmt_ok_seq(s, Ir.Bir.Stmt.ret{Ir.Bir.Expr.get{or_}}, hs, {==})
    case True{}:
      VBP.VBP.and_intro(Bool.and(WEP.WEP.stmt_ok(s), True{}), True{},
        VBP.VBP.and_intro(WEP.WEP.stmt_ok(s), True{}, hs, {==}), {==})

def FP.seq2_ok.join(+sa: Ir.Bir.Stmt, +ula: Bool, b: Lo.LowerOut,
  ha: {WEP.WEP.stmt_ok(sa) == True{} : Bool}, hb: {WEP.WEP.stmt_ok(FP.out_stmt(b)) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Lo.Lower.seq2.join(sa, ula, b))) == True{} : Bool}:
  match b:
    case Lo.LowerOut{_, +sb, _, _, _}: FP.stmt_ok_seq(sa, sb, ha, hb)

def FP.seq2_ok(a: Lo.LowerOut, f: Lo.LowerOut -> Lo.LowerOut,
  ha: {WEP.WEP.stmt_ok(FP.out_stmt(a)) == True{} : Bool},
  hf: @+o: Lo.LowerOut -> {WEP.WEP.stmt_ok(FP.out_stmt(f(o))) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Lo.Lower.seq2(a, f))) == True{} : Bool}:
  match a:
    case Lo.LowerOut{False{}, _, _, _, _}: {==}
    case Lo.LowerOut{True{}, +sa, +ra, +nra, +ula}:
      FP.seq2_ok.join(sa, ula, f(Lo.LowerOut{True{}, Ir.Bir.Stmt.nop{}, ra, nra, False{}}), ha,
        hf(Lo.LowerOut{True{}, Ir.Bir.Stmt.nop{}, ra, nra, False{}}))

def FP.rwt_wrap_ok(+re: Nat, ob: Lo.LowerOut, hob: {WEP.WEP.stmt_ok(FP.out_stmt(ob)) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Lo.Lower.rwt.wrap(re, ob))) == True{} : Bool}:
  match ob:
    case Lo.LowerOut{_, +sf, _, _, _}: VBP.VBP.and_intro(WEP.WEP.stmt_ok(sf), True{}, hob, {==})

def FP.live_guard_ok(ok: Bool, +nr: Nat, f: Unit -> Lo.LowerOut,
  hf: {WEP.WEP.stmt_ok(FP.out_stmt(f(Unit{}))) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Lo.Lower.live_guard(ok, nr, f))) == True{} : Bool}:
  match ok:
    case False{}: {==}
    case True{}: hf

def FP.by_live_ok(lv: Bool, on_er: Unit -> Lo.LowerOut, on_lv: Unit -> Lo.LowerOut,
  her: {WEP.WEP.stmt_ok(FP.out_stmt(on_er(Unit{}))) == True{} : Bool},
  hlv: {WEP.WEP.stmt_ok(FP.out_stmt(on_lv(Unit{}))) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Lo.Lower.by_live(lv, on_er, on_lv))) == True{} : Bool}:
  match lv:
    case False{}: her
    case True{}: hlv

def FP.bind_var_ok(m: Maybe<&2, Nat>, +nr: Nat) -> {WEP.WEP.stmt_ok(FP.out_stmt(Lo.Lower.bind_var(m, nr))) == True{} : Bool}:
  match m:
    case None{}: {==}
    case Some{_}: {==}

def FP.bind_lab_ok(m: Maybe<&2, U32>, +nr: Nat) -> {WEP.WEP.stmt_ok(FP.out_stmt(Lo.Lower.bind_lab(m, nr))) == True{} : Bool}:
  match m:
    case None{}: {==}
    case Some{_}: {==}

def FP.emit_call_self_ok(is_self: Bool, +fi: U32, +args_s: Ir.Bir.Stmt, +ars: List<&2, Nat>, +ctx: Lo.LowerCtx, +nr: Nat,
  has: {WEP.WEP.stmt_ok(args_s) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.emit_call.self(is_self, fi, args_s, ars, ctx, nr))) == True{} : Bool}:
  match is_self:
    case False{}:
      FP.stmt_ok_seq(args_s,
        Ir.Bir.Stmt.seq{
          Ir.Bir.Stmt.call{fi, Lo.Lower.regs_to_exprs(ars), nr},
          Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{nr}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}, Ir.Bir.Stmt.nop{}}},
        has, {==})
    case True{}:
      +n = List.length(&2, Nat, ars)
      +tbase = {1n+nr : Nat}
      FP.stmt_ok_seq(args_s,
        Ir.Bir.Stmt.seq{Fl.Flat.emit_free_reuse_opt(Lo.Lower.ctx_reuse(ctx), nr),
          Ir.Bir.Stmt.seq{Lo.Lower.assign_params.go(ars, tbase),
            Ir.Bir.Stmt.seq{Lo.Lower.copy_from_temps.go(n, tbase, 0n),
              Ir.Bir.Stmt.set{Lo.Lower.ctx_cont(ctx), Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}}},
        has,
        FP.stmt_ok_seq(Fl.Flat.emit_free_reuse_opt(Lo.Lower.ctx_reuse(ctx), nr),
          Ir.Bir.Stmt.seq{Lo.Lower.assign_params.go(ars, tbase),
            Ir.Bir.Stmt.seq{Lo.Lower.copy_from_temps.go(n, tbase, 0n),
              Ir.Bir.Stmt.set{Lo.Lower.ctx_cont(ctx), Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}},
          FP.emit_free_reuse_opt_ok(Lo.Lower.ctx_reuse(ctx), nr),
          FP.stmt_ok_seq(Lo.Lower.assign_params.go(ars, tbase),
            Ir.Bir.Stmt.seq{Lo.Lower.copy_from_temps.go(n, tbase, 0n),
              Ir.Bir.Stmt.set{Lo.Lower.ctx_cont(ctx), Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
            FP.assign_params_ok(ars, tbase),
            FP.stmt_ok_seq(Lo.Lower.copy_from_temps.go(n, tbase, 0n),
              Ir.Bir.Stmt.set{Lo.Lower.ctx_cont(ctx), Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
              FP.copy_from_temps_ok(n, tbase, 0n), {==}))))

def FP.emit_call_ar_ok(ok: Bool, +fi: U32, +ar: Nat, +tp: Bool, +k: List<&2, Word(8n)>,
  +args_s: Ir.Bir.Stmt, +ars: List<&2, Nat>, +ctx: Lo.LowerCtx, +nr: Nat,
  has: {WEP.WEP.stmt_ok(args_s) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.emit_call.ar(ok, fi, ar, tp, k, args_s, ars, ctx, nr))) == True{} : Bool}:
  match ok:
    case False{}: {==}
    case True{}:
      FP.emit_call_self_ok(tp && Sd.Name.is_eq(k, Lo.Lower.ctx_self_k(ctx)) && Nat.is_eq(ar, Lo.Lower.ctx_self_ar(ctx)),
        fi, args_s, ars, ctx, nr, has)

def FP.emit_call_sig_ok(m: Maybe<&2, Lo.DefSig>, +tp: Bool, +k: List<&2, Word(8n)>,
  +args_s: Ir.Bir.Stmt, +ars: List<&2, Nat>, +ctx: Lo.LowerCtx, +nr: Nat,
  has: {WEP.WEP.stmt_ok(args_s) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.emit_call.sig(m, tp, k, args_s, ars, ctx, nr))) == True{} : Bool}:
  match m:
    case None{}: {==}
    case Some{Lo.DefSig{_, +fi, +ar, _}}:
      FP.emit_call_ar_ok(Nat.is_eq(ar, List.length(&2, Nat, ars)), fi, ar, tp, k, args_s, ars, ctx, nr, has)

def FP.finish_ctor_wcon_ok(is_wcon: Bool, +lid: U32, +acc_s: Ir.Bir.Stmt, +r0: Nat, +r1: Nat, +ctx: Lo.LowerCtx, +nr: Nat,
  hac: {WEP.WEP.stmt_ok(acc_s) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.finish_ctor.wcon(is_wcon, lid, acc_s, r0, r1, ctx, nr))) == True{} : Bool}:
  match is_wcon:
    case True{}:
      FP.seq2_ok(Lo.LowerOut{True{}, acc_s, 0n, nr, False{}}, _ => Fl.Flat.emit_wcon(Lo.Lower.ctx_reuse(ctx), r0, r1, nr),
        hac, _ => FP.emit_wcon_ok(Lo.Lower.ctx_reuse(ctx), r0, r1, nr))
    case False{}:
      FP.seq2_ok(Lo.LowerOut{True{}, acc_s, 0n, nr, False{}}, _ => Fl.Flat.emit_flat_alloc(Lo.Lower.ctx_reuse(ctx), lid, [r0, r1], nr),
        hac, _ => FP.emit_flat_alloc_ok(Lo.Lower.ctx_reuse(ctx), lid, [r0, r1], nr))

def FP.finish_ctor_ok(lid_m: Maybe<&2, U32>, +acc_s: Ir.Bir.Stmt, frs: List<&2, Nat>, +ctx: Lo.LowerCtx, +nr: Nat,
  hac: {WEP.WEP.stmt_ok(acc_s) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.finish_ctor(lid_m, acc_s, frs, ctx, nr))) == True{} : Bool}:
  match lid_m frs:
    case None{} _: {==}
    case Some{+lid} Nil{}: FP.stmt_ok_seq(acc_s, Ir.Bir.Stmt.set{nr, Fl.Flat.imm_nullary(lid)}, hac, {==})
    case Some{+lid} Con{+r0, Nil{}}:
      FP.seq2_ok(Lo.LowerOut{True{}, acc_s, 0n, nr, False{}}, _ => Fl.Flat.emit_flat_alloc(Lo.Lower.ctx_reuse(ctx), lid, [r0], nr),
        hac, _ => FP.emit_flat_alloc_ok(Lo.Lower.ctx_reuse(ctx), lid, [r0], nr))
    case Some{+lid} Con{+r0, Con{+r1, Nil{}}}:
      FP.finish_ctor_wcon_ok(U32.is_eq(lid, Lo.Lower.lab.wcon()), lid, acc_s, r0, r1, ctx, nr, hac)
    case Some{+lid} Con{+r0, Con{+r1, Con{+r2, +rest}}}:
      FP.seq2_ok(Lo.LowerOut{True{}, acc_s, 0n, nr, False{}}, _ => Fl.Flat.emit_flat_alloc(Lo.Lower.ctx_reuse(ctx), lid, Con{r0, Con{r1, Con{r2, rest}}}, nr),
        hac, _ => FP.emit_flat_alloc_ok(Lo.Lower.ctx_reuse(ctx), lid, Con{r0, Con{r1, Con{r2, rest}}}, nr))

def FP.prj_wrap_exit_ok(+rr: Nat, +sr: Nat, out: Lo.LowerOut,
  ho: {WEP.WEP.stmt_ok(FP.out_stmt(out)) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.prj_wrap_exit(rr, sr, out))) == True{} : Bool}:
  match out:
    case Lo.LowerOut{_, +s, _, _, _}:
      FP.stmt_ok_seq(s, Fl.Flat.emit_free_reuse_shell(rr, sr), ho, {==})

def FP.arm_branch_ok(lid_m: Maybe<&2, U32>, +tag_r: Nat, oh: Lo.LowerOut, om: Lo.LowerOut, +nr: Nat,
  hoh: {WEP.WEP.stmt_ok(FP.out_stmt(oh)) == True{} : Bool},
  hom: {WEP.WEP.stmt_ok(FP.out_stmt(om)) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.arm_branch(lid_m, tag_r, oh, om, nr))) == True{} : Bool}:
  match lid_m oh om:
    case Some{_} Lo.LowerOut{True{}, +sh, +rh, +nrh, _} Lo.LowerOut{True{}, +sm, +rm, +nrm, _}:
      VBP.VBP.and_intro(
        WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{sh, Ir.Bir.Stmt.set{Nat.max(nrh, nrm), Ir.Bir.Expr.get{rh}}}),
        WEP.WEP.stmt_ok(Ir.Bir.Stmt.seq{sm, Ir.Bir.Stmt.set{Nat.max(nrh, nrm), Ir.Bir.Expr.get{rm}}}),
        FP.stmt_ok_seq(sh, Ir.Bir.Stmt.set{Nat.max(nrh, nrm), Ir.Bir.Expr.get{rh}}, hoh, {==}),
        FP.stmt_ok_seq(sm, Ir.Bir.Stmt.set{Nat.max(nrh, nrm), Ir.Bir.Expr.get{rm}}, hom, {==}))
    case Some{_} Lo.LowerOut{True{}, _, _, _, _} Lo.LowerOut{False{}, _, _, _, _}: {==}
    case Some{_} Lo.LowerOut{False{}, _, _, _, _} _: {==}
    case None{} _ _: {==}

def FP.arm_with_lid_ok(lid_m: Maybe<&2, U32>, cont: U32 -> Lo.LowerOut, +nr: Nat,
  hc: @+lid: U32 -> {WEP.WEP.stmt_ok(FP.out_stmt(cont(lid))) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.arm_with_lid(lid_m, cont, nr))) == True{} : Bool}:
  match lid_m:
    case None{}: {==}
    case Some{lid}: hc(lid)

def FP.dispatch_ctor_ok(mc: Maybe<&2, Fl.Flat.CtorTerm>,
  on_c: Fl.Flat.CtorTerm -> Lo.LowerOut, on_r: Unit -> Lo.LowerOut,
  hc: @+ct: Fl.Flat.CtorTerm -> {WEP.WEP.stmt_ok(FP.out_stmt(on_c(ct))) == True{} : Bool},
  hr: {WEP.WEP.stmt_ok(FP.out_stmt(on_r(Unit{}))) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.dispatch_ctor(mc, on_c, on_r))) == True{} : Bool}:
  match mc:
    case Some{ct}: hc(ct)
    case None{}: hr

def FP.dispatch_arms_ok(ma: Maybe<&2, List<&2, Fl.Flat.ArmPat>>,
  on_a: List<&2, Fl.Flat.ArmPat> -> Lo.LowerOut, on_r: Unit -> Lo.LowerOut,
  ha: @+as: List<&2, Fl.Flat.ArmPat> -> {WEP.WEP.stmt_ok(FP.out_stmt(on_a(as))) == True{} : Bool},
  hr: {WEP.WEP.stmt_ok(FP.out_stmt(on_r(Unit{}))) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.dispatch_arms(ma, on_a, on_r))) == True{} : Bool}:
  match ma:
    case Some{as}: ha(as)
    case None{}: hr

def FP.mode_acc_ok(m: Fl.Flat.Mode) -> Bool:
  match m:
    case Fl.Flat.Mode.apply{_, _, _}: True{}
    case Fl.Flat.Mode.args{_, _, acc_s, _, _}: WEP.WEP.stmt_ok(acc_s)
    case Fl.Flat.Mode.ctor{_, _, acc_s, _}: WEP.WEP.stmt_ok(acc_s)
    case Fl.Flat.Mode.arms{_, _, _, _, _, _}: True{}

def FP.ctor_mode_acc_ok(ct: Fl.Flat.CtorTerm) -> {FP.mode_acc_ok(Fl.Flat.ctor_mode(ct)) == True{} : Bool}:
  match ct:
    case Fl.Flat.CtorTerm{_, _}: {==}

def FP.opt_mode_acc_ok(m: Maybe<&2, Fl.Flat.Mode>) -> Bool:
  match m:
    case None{}: True{}
    case Some{md}: FP.mode_acc_ok(md)

def FP.saturated_mode_if_acc_ok(hit: Bool, +k: List<&2, Word(8n)>, +args: List<&2, Lo.SpineArg>, +tp: Bool) ->
  {FP.opt_mode_acc_ok(Fl.Flat.saturated_mode.if(hit, k, args, tp)) == True{} : Bool}:
  match hit:
    case True{}: {==}
    case False{}: {==}

def FP.saturated_mode_acc_ok(sp: Lo.Spine, +sigs: List<&2, Lo.DefSig>, +tp: Bool) ->
  {FP.opt_mode_acc_ok(Fl.Flat.saturated_mode(sp, sigs, tp)) == True{} : Bool}:
  match sp:
    case Lo.Spine{Bk.Term.Ref{+k}, +args}:
      FP.saturated_mode_if_acc_ok(Lo.Lower.sig_arity_matches(Lo.Lower.lookup_sig(sigs, k), List.length(&2, Lo.SpineArg, args)), k, args, tp)
    case Lo.Spine{Bk.Term.Var{_}, _}: {==}
    case Lo.Spine{Bk.Term.Ann{_, _}, _}: {==}
    case Lo.Spine{Bk.Term.Let{_, _, _}, _}: {==}
    case Lo.Spine{Bk.Term.Typ{_}, _}: {==}
    case Lo.Spine{Bk.Term.Min{_, _}, _}: {==}
    case Lo.Spine{Bk.Term.All{_, _, _}, _}: {==}
    case Lo.Spine{Bk.Term.Lam{_, _}, _}: {==}
    case Lo.Spine{Bk.Term.App{_, _, _}, _}: {==}
    case Lo.Spine{Bk.Term.Sig{_, _, _}, _}: {==}
    case Lo.Spine{Bk.Term.Tup{_, _, _}, _}: {==}
    case Lo.Spine{Bk.Term.Prj{_}, _}: {==}
    case Lo.Spine{Bk.Term.Enu{_}, _}: {==}
    case Lo.Spine{Bk.Term.Lab{_}, _}: {==}
    case Lo.Spine{Bk.Term.Mat{_, _, _}, _}: {==}
    case Lo.Spine{Bk.Term.Efq{}, _}: {==}
    case Lo.Spine{Bk.Term.Eql{_, _, _}, _}: {==}
    case Lo.Spine{Bk.Term.Rfl{}, _}: {==}
    case Lo.Spine{Bk.Term.Rwt{_, _, _}, _}: {==}

def FP.run_mode_opt_ok2(m: Maybe<&2, Fl.Flat.Mode>, cont: Fl.Flat.Mode -> Lo.LowerOut, +nr: Nat,
  hm: {FP.opt_mode_acc_ok(m) == True{} : Bool},
  hc: @+md: Fl.Flat.Mode -> {FP.mode_acc_ok(md) == True{} : Bool} -> {WEP.WEP.stmt_ok(FP.out_stmt(cont(md))) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.run_mode_opt(m, cont, nr))) == True{} : Bool}:
  match m:
    case None{}: {==}
    case Some{md}: hc(md, hm)

# UNCONDITIONAL THEOREM: EVERY `Bir.Stmt` produced by `Flat.go` satisfies `WEP.stmt_ok == True`!
def FP.flat_go_stmt_ok(fuel: Nat, mode: Fl.Flat.Mode, +ctx: Lo.LowerCtx, +nr: Nat,
  +hacc: {FP.mode_acc_ok(mode) == True{} : Bool}) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.go(fuel, mode, ctx, nr))) == True{} : Bool}:
  match fuel mode:
    case 0n _: {==}
    case 1n+(+f) Fl.Flat.Mode.apply{Nil{}, t, +tp}:
      match t:
        case Bk.Term.Var{i}: FP.bind_var_ok(Lo.Lower.env_get(Lo.Lower.ctx_env(ctx), i), nr)
        case Bk.Term.Ref{+k}: FP.emit_call_sig_ok(Lo.Lower.lookup_sig(Lo.Lower.ctx_sigs(ctx), k), tp, k, Ir.Bir.Stmt.nop{}, [], ctx, nr, {==})
        case Bk.Term.Lab{k}: FP.bind_lab_ok(Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k), nr)
        case Bk.Term.Rfl{}: {==}
        case Bk.Term.Ann{x, _}: FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], x, tp}, ctx, nr, {==})
        case Bk.Term.Min{+a, +b}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], a, False{}}, ctx_nr, nr),
            +oa => Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa)),
              +ob => Lo.Lower.emit_min(Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob))),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], a, False{}}, ctx_nr, nr, {==}),
            +oa => FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa)),
              +ob => Lo.Lower.emit_min(Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)),
              FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa), {==}),
              _ => {==}))
        case Bk.Term.Rwt{+e, _, +fb}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], e, False{}}, ctx_nr, nr),
            +oe => Lo.Lower.rwt.wrap(Lo.Lower.out_reg(oe), Fl.Flat.go(f, Fl.Flat.Mode.apply{[], fb, tp}, ctx, Lo.Lower.out_next(oe))),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], e, False{}}, ctx_nr, nr, {==}),
            +oe => FP.rwt_wrap_ok(Lo.Lower.out_reg(oe), Fl.Flat.go(f, Fl.Flat.Mode.apply{[], fb, tp}, ctx, Lo.Lower.out_next(oe)),
              FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], fb, tp}, ctx, Lo.Lower.out_next(oe), {==})))
        case Bk.Term.Let{Bk.Quan.Q0{}, _, +fb}:
          FP.seq2_ok(Lo.LowerOut{True{}, Ir.Bir.Stmt.set{nr, Lo.Lower.imm_q0()}, nr, 1n+nr, False{}},
            _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], fb, tp}, Lo.Lower.ctx_push(ctx, nr), 1n+nr),
            {==}, _ => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], fb, tp}, Lo.Lower.ctx_push(ctx, nr), 1n+nr, {==}))
        case Bk.Term.Let{Bk.Quan.Q1{}, +v, +fb}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], v, False{}}, ctx_nr, nr),
            +ov =>
              +rv = Lo.Lower.out_reg(ov)
              +tmp = Lo.Lower.out_next(ov)
              Lo.Lower.seq2(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(fb, 0n), rv, tmp), rv, 1n+tmp, False{}},
                _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp)),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], v, False{}}, ctx_nr, nr, {==}),
            +ov =>
              +rv = Lo.Lower.out_reg(ov)
              +tmp = Lo.Lower.out_next(ov)
              FP.seq2_ok(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(fb, 0n), rv, tmp), rv, 1n+tmp, False{}},
                _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp),
                FP.rc_adjust_ref_ok(An.Analysis.uses(fb, 0n), rv, tmp),
                _ => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp, {==})))
        case Bk.Term.Let{Bk.Quan.Q2{}, +v, +fb}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], v, False{}}, ctx_nr, nr),
            +ov =>
              +rv = Lo.Lower.out_reg(ov)
              +tmp = Lo.Lower.out_next(ov)
              Lo.Lower.seq2(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(fb, 0n), rv, tmp), rv, 1n+tmp, False{}},
                _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp)),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], v, False{}}, ctx_nr, nr, {==}),
            +ov =>
              +rv = Lo.Lower.out_reg(ov)
              +tmp = Lo.Lower.out_next(ov)
              FP.seq2_ok(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(fb, 0n), rv, tmp), rv, 1n+tmp, False{}},
                _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp),
                FP.rc_adjust_ref_ok(An.Analysis.uses(fb, 0n), rv, tmp),
                _ => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp, {==})))
        case Bk.Term.Tup{Bk.Quan.Q0{}, _, +b}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.seq2_ok(Lo.LowerOut{True{}, Ir.Bir.Stmt.set{nr, Lo.Lower.imm_q0()}, nr, 1n+nr, False{}},
            +oa => Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa)),
              +ob => Rc.Rc.emit_tup(Lo.Lower.ctx_reuse(ctx), Bk.Quan.Q0{}, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob))),
            {==},
            +oa => FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa)),
              +ob => Rc.Rc.emit_tup(Lo.Lower.ctx_reuse(ctx), Bk.Quan.Q0{}, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)),
              FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa), {==}),
              +ob => FP.rc_emit_tup_ok(Lo.Lower.ctx_reuse(ctx), Bk.Quan.Q0{}, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob))))
        case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.dispatch_ctor_ok(Fl.Flat.match_ctor_term(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}),
            ct => Fl.Flat.go(f, Fl.Flat.ctor_mode(ct), ctx, nr),
            _ => Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], a, False{}}, ctx_nr, nr), +oa =>
              Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa)), +ob =>
                Rc.Rc.emit_tup(Lo.Lower.ctx_reuse(ctx), Bk.Quan.Q1{}, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)))),
            +ct => FP.flat_go_stmt_ok(f, Fl.Flat.ctor_mode(ct), ctx, nr, FP.ctor_mode_acc_ok(ct)),
            FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], a, False{}}, ctx_nr, nr),
              +oa => Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa)),
                +ob => Rc.Rc.emit_tup(Lo.Lower.ctx_reuse(ctx), Bk.Quan.Q1{}, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob))),
              FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], a, False{}}, ctx_nr, nr, {==}),
              +oa => FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa)),
                +ob => Rc.Rc.emit_tup(Lo.Lower.ctx_reuse(ctx), Bk.Quan.Q1{}, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)),
                FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa), {==}),
                +ob => FP.rc_emit_tup_ok(Lo.Lower.ctx_reuse(ctx), Bk.Quan.Q1{}, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)))))
        case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.dispatch_ctor_ok(Fl.Flat.match_ctor_term(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}),
            ct => Fl.Flat.go(f, Fl.Flat.ctor_mode(ct), ctx, nr),
            _ => Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], a, False{}}, ctx_nr, nr), +oa =>
              Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa)), +ob =>
                Rc.Rc.emit_tup(Lo.Lower.ctx_reuse(ctx), Bk.Quan.Q2{}, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)))),
            +ct => FP.flat_go_stmt_ok(f, Fl.Flat.ctor_mode(ct), ctx, nr, FP.ctor_mode_acc_ok(ct)),
            FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], a, False{}}, ctx_nr, nr),
              +oa => Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa)),
                +ob => Rc.Rc.emit_tup(Lo.Lower.ctx_reuse(ctx), Bk.Quan.Q2{}, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob))),
              FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], a, False{}}, ctx_nr, nr, {==}),
              +oa => FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa)),
                +ob => Rc.Rc.emit_tup(Lo.Lower.ctx_reuse(ctx), Bk.Quan.Q2{}, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)),
                FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], b, False{}}, ctx_nr, Lo.Lower.out_next(oa), {==}),
                +ob => FP.rc_emit_tup_ok(Lo.Lower.ctx_reuse(ctx), Bk.Quan.Q2{}, Lo.Lower.out_reg(oa), Lo.Lower.out_reg(ob), Lo.Lower.out_next(ob)))))
        case Bk.Term.App{+q, Bk.Term.Lam{+p, +body}, +x}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.live_guard_ok(Lo.Lower.lives_as(p, q), nr,
            _ => Lo.Lower.by_live(Lo.Lower.is_live(q),
              _ => Lo.Lower.seq2(Lo.LowerOut{True{}, Ir.Bir.Stmt.set{nr, Lo.Lower.imm_q0()}, nr, 1n+nr, False{}},
                _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], body, tp}, Lo.Lower.ctx_push(ctx, nr), 1n+nr)),
              _ => Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], x, False{}}, ctx_nr, nr), +ox =>
                +rx = Lo.Lower.out_reg(ox)
                +tmp = Lo.Lower.out_next(ox)
                Lo.Lower.seq2(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), rx, tmp), rx, 1n+tmp, False{}},
                  _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], body, tp}, Lo.Lower.ctx_push(ctx, rx), 1n+tmp)))),
            FP.by_live_ok(Lo.Lower.is_live(q),
              _ => Lo.Lower.seq2(Lo.LowerOut{True{}, Ir.Bir.Stmt.set{nr, Lo.Lower.imm_q0()}, nr, 1n+nr, False{}},
                _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], body, tp}, Lo.Lower.ctx_push(ctx, nr), 1n+nr)),
              _ => Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], x, False{}}, ctx_nr, nr), +ox =>
                +rx = Lo.Lower.out_reg(ox)
                +tmp = Lo.Lower.out_next(ox)
                Lo.Lower.seq2(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), rx, tmp), rx, 1n+tmp, False{}},
                  _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], body, tp}, Lo.Lower.ctx_push(ctx, rx), 1n+tmp))),
              FP.seq2_ok(Lo.LowerOut{True{}, Ir.Bir.Stmt.set{nr, Lo.Lower.imm_q0()}, nr, 1n+nr, False{}},
                _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], body, tp}, Lo.Lower.ctx_push(ctx, nr), 1n+nr),
                {==}, _ => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], body, tp}, Lo.Lower.ctx_push(ctx, nr), 1n+nr, {==})),
              FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], x, False{}}, ctx_nr, nr),
                +ox =>
                  +rx = Lo.Lower.out_reg(ox)
                  +tmp = Lo.Lower.out_next(ox)
                  Lo.Lower.seq2(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), rx, tmp), rx, 1n+tmp, False{}},
                    _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], body, tp}, Lo.Lower.ctx_push(ctx, rx), 1n+tmp)),
                FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], x, False{}}, ctx_nr, nr, {==}),
                +ox =>
                  +rx = Lo.Lower.out_reg(ox)
                  +tmp = Lo.Lower.out_next(ox)
                  FP.seq2_ok(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), rx, tmp), rx, 1n+tmp, False{}},
                    _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{[], body, tp}, Lo.Lower.ctx_push(ctx, rx), 1n+tmp),
                    FP.rc_adjust_ref_ok(An.Analysis.uses(body, 0n), rx, tmp),
                    _ => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], body, tp}, Lo.Lower.ctx_push(ctx, rx), 1n+tmp, {==})))))
        case Bk.Term.App{q, Bk.Term.Mat{+k, +h, +m}, +scrut}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.live_guard_ok(Lo.Lower.is_live(q), nr,
            _ => Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], scrut, False{}}, ctx_nr, nr), +os =>
              Fl.Flat.go(f, Fl.Flat.Mode.apply{[Lo.Lower.out_reg(os)], Bk.Term.Mat{k, h, m}, tp}, ctx, Lo.Lower.out_next(os))),
            FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], scrut, False{}}, ctx_nr, nr),
              +os => Fl.Flat.go(f, Fl.Flat.Mode.apply{[Lo.Lower.out_reg(os)], Bk.Term.Mat{k, h, m}, tp}, ctx, Lo.Lower.out_next(os)),
              FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], scrut, False{}}, ctx_nr, nr, {==}),
              +os => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[Lo.Lower.out_reg(os)], Bk.Term.Mat{k, h, m}, tp}, ctx, Lo.Lower.out_next(os), {==})))
        case Bk.Term.App{q, Bk.Term.Prj{+h}, +scrut}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.live_guard_ok(Lo.Lower.is_live(q), nr,
            _ => Lo.Lower.seq2(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], scrut, False{}}, ctx_nr, nr), +os =>
              Fl.Flat.go(f, Fl.Flat.Mode.apply{[Lo.Lower.out_reg(os)], Bk.Term.Prj{h}, tp}, ctx, Lo.Lower.out_next(os))),
            FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], scrut, False{}}, ctx_nr, nr),
              +os => Fl.Flat.go(f, Fl.Flat.Mode.apply{[Lo.Lower.out_reg(os)], Bk.Term.Prj{h}, tp}, ctx, Lo.Lower.out_next(os)),
              FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], scrut, False{}}, ctx_nr, nr, {==}),
              +os => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[Lo.Lower.out_reg(os)], Bk.Term.Prj{h}, tp}, ctx, Lo.Lower.out_next(os), {==})))
        case Bk.Term.App{+q, Bk.Term.Var{+i}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Var{i}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Var{i}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Ref{+k}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Ref{k}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Ref{k}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Ann{+a, +b}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Ann{a, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Ann{a, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Let{+ql, +v, +b}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Let{ql, v, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Let{ql, v, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Typ{+qt}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Typ{qt}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Typ{qt}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Min{+a, +b}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Min{a, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Min{a, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.All{+qa, +a, +b}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.All{qa, a, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.All{qa, a, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.App{+qa, +fa, +xa}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.App{qa, fa, xa}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.App{qa, fa, xa}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Sig{+qs, +a, +b}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Sig{qs, a, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Sig{qs, a, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Tup{+qt, +a, +b}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Tup{qt, a, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Tup{qt, a, b}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Enu{+ks}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Enu{ks}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Enu{ks}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Lab{+k}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Lab{k}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Lab{k}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Efq{}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Efq{}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Efq{}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Eql{+a, +b, +tt}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Eql{a, b, tt}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Eql{a, b, tt}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Rfl{}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Rfl{}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Rfl{}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.App{+q, Bk.Term.Rwt{+e, +p, +ft}, +x}:
          FP.run_mode_opt_ok2(Fl.Flat.saturated_mode(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Rwt{e, p, ft}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            m => Fl.Flat.go(f, m, ctx, nr), nr,
            FP.saturated_mode_acc_ok(Lo.Lower.spine(Bk.Term.App{q, Bk.Term.Rwt{e, p, ft}, x}), Lo.Lower.ctx_sigs(ctx), tp),
            +md => hmd => FP.flat_go_stmt_ok(f, md, ctx, nr, hmd))
        case Bk.Term.Typ{_}: {==}
        case Bk.Term.All{_, _, _}: {==}
        case Bk.Term.Lam{_, _}: {==}
        case Bk.Term.Sig{_, _, _}: {==}
        case Bk.Term.Prj{_}: {==}
        case Bk.Term.Enu{_}: {==}
        case Bk.Term.Mat{_, _, _}: {==}
        case Bk.Term.Efq{}: {==}
        case Bk.Term.Eql{_, _, _}: {==}
    case 1n+(+f) Fl.Flat.Mode.apply{Con{+ar, +ra}, t, +tp}:
      match t:
        case Bk.Term.Lam{Bk.Quan.Q0{}, body}:
          FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{ra, body, tp}, Lo.Lower.ctx_push(ctx, ar), nr, {==})
        case Bk.Term.Lam{Bk.Quan.Q1{}, +body}:
          FP.seq2_ok(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), ar, nr), ar, 1n+nr, False{}},
            _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{ra, body, tp}, Lo.Lower.ctx_push(ctx, ar), 1n+nr),
            FP.rc_adjust_ref_ok(An.Analysis.uses(body, 0n), ar, nr),
            _ => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{ra, body, tp}, Lo.Lower.ctx_push(ctx, ar), 1n+nr, {==}))
        case Bk.Term.Lam{Bk.Quan.Q2{}, +body}:
          FP.seq2_ok(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(body, 0n), ar, nr), ar, 1n+nr, False{}},
            _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{ra, body, tp}, Lo.Lower.ctx_push(ctx, ar), 1n+nr),
            FP.rc_adjust_ref_ok(An.Analysis.uses(body, 0n), ar, nr),
            _ => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{ra, body, tp}, Lo.Lower.ctx_push(ctx, ar), 1n+nr, {==}))
        case Bk.Term.Prj{+h}:
          FP.dispatch_arms_ok(Fl.Flat.peel_arms(h),
            arms => Lo.Lower.seq2(Lo.LowerOut{True{}, Fl.Flat.emit_extract_tag(ar, nr), nr, 1n+nr, False{}},
              _ => Fl.Flat.go(f, Fl.Flat.Mode.arms{arms, ar, nr, ra, tp, h}, ctx, 1n+nr)),
            _ => Lo.Lower.seq2(Lo.LowerOut{True{}, Fl.Flat.emit_prj_setup(ar, nr, 1n+nr, 2n+nr, 3n+nr, 4n+nr), nr, 5n+nr, False{}},
              _ => Fl.Flat.prj_wrap_exit(2n+nr, 4n+nr,
                Fl.Flat.go(f, Fl.Flat.Mode.apply{Con{nr, Con{1n+nr, ra}}, h, tp}, Lo.Lower.ctx_with_reuse(ctx, Some{2n+nr}), 5n+nr))),
            +arms => FP.seq2_ok(Lo.LowerOut{True{}, Fl.Flat.emit_extract_tag(ar, nr), nr, 1n+nr, False{}},
              _ => Fl.Flat.go(f, Fl.Flat.Mode.arms{arms, ar, nr, ra, tp, h}, ctx, 1n+nr),
              {==}, _ => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.arms{arms, ar, nr, ra, tp, h}, ctx, 1n+nr, {==})),
            FP.seq2_ok(Lo.LowerOut{True{}, Fl.Flat.emit_prj_setup(ar, nr, 1n+nr, 2n+nr, 3n+nr, 4n+nr), nr, 5n+nr, False{}},
              _ => Fl.Flat.prj_wrap_exit(2n+nr, 4n+nr,
                Fl.Flat.go(f, Fl.Flat.Mode.apply{Con{nr, Con{1n+nr, ra}}, h, tp}, Lo.Lower.ctx_with_reuse(ctx, Some{2n+nr}), 5n+nr)),
              {==},
              _ => FP.prj_wrap_exit_ok(2n+nr, 4n+nr,
                Fl.Flat.go(f, Fl.Flat.Mode.apply{Con{nr, Con{1n+nr, ra}}, h, tp}, Lo.Lower.ctx_with_reuse(ctx, Some{2n+nr}), 5n+nr),
                FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{Con{nr, Con{1n+nr, ra}}, h, tp}, Lo.Lower.ctx_with_reuse(ctx, Some{2n+nr}), 5n+nr, {==}))))
        case Bk.Term.Mat{k, +h, +rm}:
          +dh = Rc.Rc.drop_branch_diff.go(Lo.Lower.ctx_env(ctx), 0n, h, rm, nr)
          +dm = Rc.Rc.drop_branch_diff.go(Lo.Lower.ctx_env(ctx), 0n, rm, h, nr)
          FP.rc_mat_if_ok(Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), k), ar,
            dh, Fl.Flat.go(f, Fl.Flat.Mode.apply{ra, h, tp}, ctx, 1n+nr),
            dm, Fl.Flat.go(f, Fl.Flat.Mode.apply{Con{ar, ra}, rm, tp}, ctx, 1n+nr), nr,
            FP.rc_drop_branch_diff_ok(Lo.Lower.ctx_env(ctx), 0n, h, rm, nr),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{ra, h, tp}, ctx, 1n+nr, {==}),
            FP.rc_drop_branch_diff_ok(Lo.Lower.ctx_env(ctx), 0n, rm, h, nr),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{Con{ar, ra}, rm, tp}, ctx, 1n+nr, {==}))
        case Bk.Term.Efq{}: {==}
        case Bk.Term.Ann{x, _}: FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{Con{ar, ra}, x, tp}, ctx, nr, {==})
        case Bk.Term.Let{Bk.Quan.Q0{}, _, +fb}:
          FP.seq2_ok(Lo.LowerOut{True{}, Ir.Bir.Stmt.set{nr, Lo.Lower.imm_q0()}, nr, 1n+nr, False{}},
            _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{Con{ar, ra}, fb, tp}, Lo.Lower.ctx_push(ctx, nr), 1n+nr),
            {==}, _ => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{Con{ar, ra}, fb, tp}, Lo.Lower.ctx_push(ctx, nr), 1n+nr, {==}))
        case Bk.Term.Let{Bk.Quan.Q1{}, +v, +fb}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], v, False{}}, ctx_nr, nr),
            +ov =>
              +rv = Lo.Lower.out_reg(ov)
              +tmp = Lo.Lower.out_next(ov)
              Lo.Lower.seq2(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(fb, 0n), rv, tmp), rv, 1n+tmp, False{}},
                _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{Con{ar, ra}, fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp)),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], v, False{}}, ctx_nr, nr, {==}),
            +ov =>
              +rv = Lo.Lower.out_reg(ov)
              +tmp = Lo.Lower.out_next(ov)
              FP.seq2_ok(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(fb, 0n), rv, tmp), rv, 1n+tmp, False{}},
                _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{Con{ar, ra}, fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp),
                FP.rc_adjust_ref_ok(An.Analysis.uses(fb, 0n), rv, tmp),
                _ => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{Con{ar, ra}, fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp, {==})))
        case Bk.Term.Let{Bk.Quan.Q2{}, +v, +fb}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], v, False{}}, ctx_nr, nr),
            +ov =>
              +rv = Lo.Lower.out_reg(ov)
              +tmp = Lo.Lower.out_next(ov)
              Lo.Lower.seq2(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(fb, 0n), rv, tmp), rv, 1n+tmp, False{}},
                _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{Con{ar, ra}, fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp)),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], v, False{}}, ctx_nr, nr, {==}),
            +ov =>
              +rv = Lo.Lower.out_reg(ov)
              +tmp = Lo.Lower.out_next(ov)
              FP.seq2_ok(Lo.LowerOut{True{}, Rc.Rc.adjust_ref(An.Analysis.uses(fb, 0n), rv, tmp), rv, 1n+tmp, False{}},
                _ => Fl.Flat.go(f, Fl.Flat.Mode.apply{Con{ar, ra}, fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp),
                FP.rc_adjust_ref_ok(An.Analysis.uses(fb, 0n), rv, tmp),
                _ => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{Con{ar, ra}, fb, tp}, Lo.Lower.ctx_push(ctx, rv), 1n+tmp, {==})))
        case Bk.Term.Rwt{+e, _, +fb}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], e, False{}}, ctx_nr, nr),
            +oe => Lo.Lower.rwt.wrap(Lo.Lower.out_reg(oe), Fl.Flat.go(f, Fl.Flat.Mode.apply{Con{ar, ra}, fb, tp}, ctx, Lo.Lower.out_next(oe))),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], e, False{}}, ctx_nr, nr, {==}),
            +oe => FP.rwt_wrap_ok(Lo.Lower.out_reg(oe), Fl.Flat.go(f, Fl.Flat.Mode.apply{Con{ar, ra}, fb, tp}, ctx, Lo.Lower.out_next(oe)),
              FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{Con{ar, ra}, fb, tp}, ctx, Lo.Lower.out_next(oe), {==})))
        case Bk.Term.Var{_}: {==}
        case Bk.Term.Ref{_}: {==}
        case Bk.Term.Typ{_}: {==}
        case Bk.Term.Min{_, _}: {==}
        case Bk.Term.All{_, _, _}: {==}
        case Bk.Term.App{_, _, _}: {==}
        case Bk.Term.Sig{_, _, _}: {==}
        case Bk.Term.Tup{_, _, _}: {==}
        case Bk.Term.Enu{_}: {==}
        case Bk.Term.Lab{_}: {==}
        case Bk.Term.Eql{_, _, _}: {==}
        case Bk.Term.Rfl{}: {==}
    case 1n+(+f) Fl.Flat.Mode.args{+k, args, +acc_s, +acc_regs, +tp}:
      match args:
        case Nil{}:
          FP.emit_call_sig_ok(Lo.Lower.lookup_sig(Lo.Lower.ctx_sigs(ctx), k), tp, k, acc_s,
            Lo.Lower.rev_regs.go(acc_regs, []), ctx, nr, hacc)
        case Con{Lo.SpineArg{Bk.Quan.Q0{}, _}, rest}:
          +s1 = {Ir.Bir.Stmt.seq{acc_s, Ir.Bir.Stmt.set{nr, Lo.Lower.imm_q0()}} : Ir.Bir.Stmt}
          FP.flat_go_stmt_ok(f, Fl.Flat.Mode.args{k, rest, s1, Con{nr, acc_regs}, tp}, ctx, 1n+nr,
            FP.stmt_ok_seq(acc_s, Ir.Bir.Stmt.set{nr, Lo.Lower.imm_q0()}, hacc, {==}))
        case Con{Lo.SpineArg{Bk.Quan.Q1{}, +x}, +rest}:
          FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], x, False{}}, Lo.Lower.arg_ctx_reuse(rest, ctx), nr),
            +ox => Fl.Flat.go(f, Fl.Flat.Mode.args{k, rest, acc_s, Con{Lo.Lower.out_reg(ox), acc_regs}, tp},
              Lo.Lower.ctx_with_reuse(ctx, None{}), Lo.Lower.out_next(ox)),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], x, False{}}, Lo.Lower.arg_ctx_reuse(rest, ctx), nr, {==}),
            +ox => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.args{k, rest, acc_s, Con{Lo.Lower.out_reg(ox), acc_regs}, tp},
              Lo.Lower.ctx_with_reuse(ctx, None{}), Lo.Lower.out_next(ox), hacc))
        case Con{Lo.SpineArg{Bk.Quan.Q2{}, +x}, +rest}:
          FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], x, False{}}, Lo.Lower.arg_ctx_reuse(rest, ctx), nr),
            +ox => Fl.Flat.go(f, Fl.Flat.Mode.args{k, rest, acc_s, Con{Lo.Lower.out_reg(ox), acc_regs}, tp},
              Lo.Lower.ctx_with_reuse(ctx, None{}), Lo.Lower.out_next(ox)),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], x, False{}}, Lo.Lower.arg_ctx_reuse(rest, ctx), nr, {==}),
            +ox => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.args{k, rest, acc_s, Con{Lo.Lower.out_reg(ox), acc_regs}, tp},
              Lo.Lower.ctx_with_reuse(ctx, None{}), Lo.Lower.out_next(ox), hacc))
    case 1n+(+f) Fl.Flat.Mode.ctor{+tag, fs, +acc_s, +acc_regs}:
      match fs:
        case Nil{}:
          FP.finish_ctor_ok(Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), tag), acc_s,
            Lo.Lower.rev_regs.go(acc_regs, []), ctx, nr, hacc)
        case Con{+x, +rest}:
          +ctx_nr = Lo.Lower.ctx_with_reuse(ctx, None{})
          FP.seq2_ok(Fl.Flat.go(f, Fl.Flat.Mode.apply{[], x, False{}}, ctx_nr, nr),
            +ox => Fl.Flat.go(f, Fl.Flat.Mode.ctor{tag, rest, acc_s, Con{Lo.Lower.out_reg(ox), acc_regs}}, ctx, Lo.Lower.out_next(ox)),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{[], x, False{}}, ctx_nr, nr, {==}),
            +ox => FP.flat_go_stmt_ok(f, Fl.Flat.Mode.ctor{tag, rest, acc_s, Con{Lo.Lower.out_reg(ox), acc_regs}}, ctx, Lo.Lower.out_next(ox), hacc))
    case 1n+(+f) Fl.Flat.Mode.arms{arms, +sr, +tag_r, +ra, +tp, +fm}:
      match arms:
        case Nil{}: {==}
        case Con{Fl.Flat.ArmPat{+tag, +k, +body}, +rest_arms}:
          +lid_m = Lo.Lower.lookup_name(Lo.Lower.ctx_labs(ctx), tag)
          +arm_out = Fl.Flat.arm_with_lid(lid_m, +lid =>
            +rr = Nat.add(nr, k)
            +hdr_r = {1n+rr : Nat}
            +tmp_r = {2n+rr : Nat}
            +nr1 = {3n+rr : Nat}
            +drop_s = Fl.Flat.drop_arm_diff.go(Lo.Lower.ctx_env(ctx), 0n, k, body, fm, tmp_r)
            +unpack_s = Fl.Flat.emit_arm_unpack(k, lid, sr, nr, rr, hdr_r, tmp_r, body)
            +ctx_arm = Fl.Flat.push_regs(k, nr, Lo.Lower.ctx_with_reuse(ctx, Some{rr}))
            Lo.Lower.seq2(Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{drop_s, unpack_s}, nr, nr1, False{}}, _ =>
              Fl.Flat.prj_wrap_exit(rr, tmp_r, Fl.Flat.go(f, Fl.Flat.Mode.apply{ra, body, tp}, ctx_arm, nr1))),
            nr)
          +else_out = Fl.Flat.go(f, Fl.Flat.Mode.arms{rest_arms, sr, tag_r, ra, tp, fm}, ctx, nr)
          FP.arm_branch_ok(lid_m, tag_r, arm_out, else_out, nr,
            FP.arm_with_lid_ok(lid_m, +lid =>
              +rr = Nat.add(nr, k)
              +hdr_r = {1n+rr : Nat}
              +tmp_r = {2n+rr : Nat}
              +nr1 = {3n+rr : Nat}
              +drop_s = Fl.Flat.drop_arm_diff.go(Lo.Lower.ctx_env(ctx), 0n, k, body, fm, tmp_r)
              +unpack_s = Fl.Flat.emit_arm_unpack(k, lid, sr, nr, rr, hdr_r, tmp_r, body)
              +ctx_arm = Fl.Flat.push_regs(k, nr, Lo.Lower.ctx_with_reuse(ctx, Some{rr}))
              Lo.Lower.seq2(Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{drop_s, unpack_s}, nr, nr1, False{}}, _ =>
                Fl.Flat.prj_wrap_exit(rr, tmp_r, Fl.Flat.go(f, Fl.Flat.Mode.apply{ra, body, tp}, ctx_arm, nr1))),
              nr,
              +lid =>
                +rr = Nat.add(nr, k)
                +hdr_r = {1n+rr : Nat}
                +tmp_r = {2n+rr : Nat}
                +nr1 = {3n+rr : Nat}
                +drop_s = Fl.Flat.drop_arm_diff.go(Lo.Lower.ctx_env(ctx), 0n, k, body, fm, tmp_r)
                +unpack_s = Fl.Flat.emit_arm_unpack(k, lid, sr, nr, rr, hdr_r, tmp_r, body)
                +ctx_arm = Fl.Flat.push_regs(k, nr, Lo.Lower.ctx_with_reuse(ctx, Some{rr}))
                FP.seq2_ok(Lo.LowerOut{True{}, Ir.Bir.Stmt.seq{drop_s, unpack_s}, nr, nr1, False{}},
                  _ => Fl.Flat.prj_wrap_exit(rr, tmp_r, Fl.Flat.go(f, Fl.Flat.Mode.apply{ra, body, tp}, ctx_arm, nr1)),
                  FP.stmt_ok_seq(drop_s, unpack_s,
                    FP.drop_arm_diff_ok(Lo.Lower.ctx_env(ctx), 0n, k, body, fm, tmp_r),
                    FP.emit_arm_unpack_ok(k, lid, sr, nr, rr, hdr_r, tmp_r, body)),
                  _ => FP.prj_wrap_exit_ok(rr, tmp_r, Fl.Flat.go(f, Fl.Flat.Mode.apply{ra, body, tp}, ctx_arm, nr1),
                    FP.flat_go_stmt_ok(f, Fl.Flat.Mode.apply{ra, body, tp}, ctx_arm, nr1, {==})))),
            FP.flat_go_stmt_ok(f, Fl.Flat.Mode.arms{rest_arms, sr, tag_r, ra, tp, fm}, ctx, nr, {==}))

# Helper for `saturated_mode` always having `acc_s = nop` (so `FP.mode_acc_ok == True`):
# (we define it above `FP.flat_go_stmt_ok` via quick reorder below!)

def FP.term_apply_stmt_ok(+t: Bk.Term, +args: List<&2, Nat>, +ctx: Lo.LowerCtx, +nr: Nat, +tp: Bool) ->
  {WEP.WEP.stmt_ok(FP.out_stmt(Fl.Flat.term_apply(t, args, ctx, nr, tp))) == True{} : Bool}:
  FP.flat_go_stmt_ok(Nat.add(8n, Nat.mul(8n, Pg.Term.size(t))), Fl.Flat.Mode.apply{args, t, tp}, ctx, nr, {==})

# `Flat.emit_decode_bytes`, `Flat.emit_encode_bytes`, and `Flat.entry_wrapper` all satisfy `WEP.stmt_ok == True`!
def FP.emit_decode_bytes_ok(+p: Nat, +l: Nat, +d: Nat, +tb: Nat) ->
  {WEP.WEP.stmt_ok(Fl.Flat.emit_decode_bytes(p, l, d, tb)) == True{} : Bool}:
  {==}

def FP.emit_encode_bytes_ok(+v: Nat, +op: Nat, +ol: Nat, +tb: Nat) ->
  {WEP.WEP.stmt_ok(Fl.Flat.emit_encode_bytes(v, op, ol, tb)) == True{} : Bool}:
  {==}

def FP.entry_wrapper_body_stmt_ok(+fn_idx: U32) ->
  {WEP.WEP.stmt_ok(FP.entry_wrapper_body_stmt(fn_idx)) == True{} : Bool}:
  {==}

# --- 3.2 Mirror `FP.book_funcs` & Unconditional `hcodes`, `hlen`, `hok` ---

def FP.def_to_func.fin(+ar: Nat, cont_r: Nat, res_r: Nat, origin: U32, out: Lo.LowerOut) -> Maybe<&2, Ir.Bir.Func>:
  match out:
    case Lo.LowerOut{False{}, _, _, _, _}: None{}
    case Lo.LowerOut{True{}, s, out_r, nr, ul}:
      Some{Ir.Bir.Func{ar, Nat.sub(nr, ar), Lo.Lower.wrap_body(ul, cont_r, res_r, s, out_r), origin}}

def FP.def_to_func.sig(k: List<&2, Word(8n)>, v: Bk.Term, sigs: List<&2, Lo.DefSig>, labs: List<&2, Lo.NameEntry>,
  origin: U32, si: An.Analysis.SigInfo) -> Maybe<&2, Ir.Bir.Func>:
  match si:
    case An.Analysis.SigInfo{+ar, _}:
      +ctx = {Lo.LowerCtx{k, ar, ar, 1n+ar, sigs, labs, [], None{}, None{}} : Lo.LowerCtx}
      FP.def_to_func.fin(ar, ar, 1n+ar, origin, Fl.Flat.term_apply(v, Rc.Rc.param_regs.go(ar, 0n), ctx, 2n+ar, True{}))

def FP.def_to_func(sigs: List<&2, Lo.DefSig>, labs: List<&2, Lo.NameEntry>, d: Bk.Def, origin: U32) -> Maybe<&2, Ir.Bir.Func>:
  match d:
    case Bk.Def{k, _, +v, _}:
      FP.def_to_func.sig(k, v, sigs, labs, origin, An.Analysis.peel_sig(v))

def FP.cons_func_opt(mf: Maybe<&2, Ir.Bir.Func>, rest: List<&2, Ir.Bir.Func>) -> List<&2, Ir.Bir.Func>:
  match mf:
    case None{}: Nil{}
    case Some{fn}: Con{fn, rest}

def FP.book_funcs.go(ds: List<&2, Bk.Def>, +sigs: List<&2, Lo.DefSig>, +labs: List<&2, Lo.NameEntry>, +nid: U32) -> List<&2, Ir.Bir.Func>:
  match ds:
    case Nil{}: []
    case Con{d, rest}:
      FP.cons_func_opt(FP.def_to_func(sigs, labs, d, nid), FP.book_funcs.go(rest, sigs, labs, U32.add(nid, 1)))

def FP.book_funcs(+ds: List<&2, Bk.Def>) -> List<&2, Ir.Bir.Func>:
  FP.book_funcs.go(ds, An.Analysis.collect_sigs(ds, Em.Emit.fn.user_base()), Lo.Lower.build_labs(ds), 0)

def FP.entry_wrapper_func.body(ok: Bool, +fn_idx: U32) -> Ir.Bir.Func:
  match ok:
    case False{}: Ir.Bir.Func{2n, 0n, Ir.Bir.Stmt.halt{2}, 0}
    case True{}: Ir.Bir.Func{2n, 12n, FP.entry_wrapper_body_stmt(fn_idx), 0}

def FP.entry_wrapper_func(sig: Lo.DefSig) -> Ir.Bir.Func:
  match sig:
    case Lo.DefSig{_, fn_idx, ar, qm}:
      FP.entry_wrapper_func.body(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx)

def FP.sig_fn_idx(sig: Lo.DefSig) -> U32:
  match sig:
    case Lo.DefSig{_, fi, _, _}: fi

def FP.entry_wrapper_code_eq.body(ok: Bool, +fn_idx: U32) ->
  {Em.Emit.unit_codes([Fl.Flat.entry_wrapper.body(ok, fn_idx)]) == VBP.VBP.emit_funcs([FP.entry_wrapper_func.body(ok, fn_idx)]) : List<&2, List<&2, Word(8n)>>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +body = Ir.Bir.do([
        Fl.Flat.emit_decode_bytes(0n, 1n, 2n, 6n),
        Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([
            Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n),
            Rc.Rc.emit_dec(3n, 6n)
          ])
        },
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
      Equal.cong(Ir.Bir.Stmt, List<&2, List<&2, Word(8n)>>,
        s => [Em.Emit.func_body(Ir.Bir.Func{2n, 12n, s, 0})],
        body, FP.entry_wrapper_body_stmt(fn_idx), {==})

def FP.entry_wrapper_code_eq(sig: Lo.DefSig) ->
  {Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)]) == VBP.VBP.emit_funcs([FP.entry_wrapper_func(sig)]) : List<&2, List<&2, Word(8n)>>}:
  match sig:
    case Lo.DefSig{_, +fn_idx, ar, qm}:
      FP.entry_wrapper_code_eq.body(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx)

def FP.entry_wrapper_func_ok.body(ok: Bool, +fn_idx: U32) ->
  {VBP.VBP.funcs_stmt_ok([FP.entry_wrapper_func.body(ok, fn_idx)]) == True{} : Bool}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def FP.entry_wrapper_func_ok(sig: Lo.DefSig) ->
  {VBP.VBP.funcs_stmt_ok([FP.entry_wrapper_func(sig)]) == True{} : Bool}:
  match sig:
    case Lo.DefSig{_, +fn_idx, ar, qm}:
      FP.entry_wrapper_func_ok.body(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx)

def FP.unit_func_rel_ty(mu: Maybe<&2, BkEnd.CompiledUnit>, mf: Maybe<&2, Ir.Bir.Func>) -> Data:
  match mu mf:
    case None{} None{}: Unit
    case Some{u} Some{fn}:
      LP.LP.And2({Em.Emit.unit_codes([u]) == [Em.Emit.func_body(fn)] : List<&2, List<&2, Word(8n)>>},
                 {WEP.WEP.stmt_ok(VBP.VBP.func_body(fn)) == True{} : Bool})
    case _ _: Empty

def FP.book_props_ty(lo: Lo.LowerBookOut, +fs: List<&2, Ir.Bir.Func>) -> Data:
  match lo:
    case Lo.LowerBookOut{_, _, _, _, False{}}: Unit
    case Lo.LowerBookOut{us, ts, _, _, True{}}:
      LP.LP.And2({Em.Emit.unit_codes(us) == VBP.VBP.emit_funcs(fs) : List<&2, List<&2, Word(8n)>>},
      LP.LP.And2({List.length(&2, U32, ts) == List.length(&2, Ir.Bir.Func, fs) : Nat},
      LP.LP.And2({List.length(&2, BkEnd.CompiledUnit, us) == List.length(&2, Ir.Bir.Func, fs) : Nat},
                 {VBP.VBP.funcs_stmt_ok(fs) == True{} : Bool})))

def FP.list_head_bytes(xs: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}: []
    case Con{h, _}: h

# Pairwise correspondence between `Flat.def_to_unit` and `FP.def_to_func` (plus `WEP.stmt_ok`)!
def FP.def_to_unit_func_rel.fin(
  +ar: Nat, +cr: Nat, +rr: Nat, +id: U32, +bh: Word(64n), +orig: U32, out: Lo.LowerOut,
  hok: {WEP.WEP.stmt_ok(FP.out_stmt(out)) == True{} : Bool}
) -> FP.unit_func_rel_ty(Fl.Flat.def_to_unit.fin(ar, cr, rr, id, bh, orig, out), FP.def_to_func.fin(ar, cr, rr, orig, out)):
  match out:
    case Lo.LowerOut{False{}, _, _, _, _}: Unit{}
    case Lo.LowerOut{True{}, +s, +or_, _, +ul}:
      ({==}, FP.wrap_body_ok(ul, cr, rr, s, or_, hok))

def FP.def_to_unit_func_rel.sig(
  +k: List<&2, Word(8n)>, +v: Bk.Term, +sigs: List<&2, Lo.DefSig>, +labs: List<&2, Lo.NameEntry>,
  +id: U32, +bh: Word(64n), +orig: U32, si: An.Analysis.SigInfo
) -> FP.unit_func_rel_ty(Fl.Flat.def_to_unit.sig(k, v, sigs, labs, id, bh, orig, si), FP.def_to_func.sig(k, v, sigs, labs, orig, si)):
  match si:
    case An.Analysis.SigInfo{+ar, _}:
      +ctx = {Lo.LowerCtx{k, ar, ar, 1n+ar, sigs, labs, [], None{}, None{}} : Lo.LowerCtx}
      FP.def_to_unit_func_rel.fin(ar, ar, 1n+ar, id, bh, orig,
        Fl.Flat.term_apply(v, Rc.Rc.param_regs.go(ar, 0n), ctx, 2n+ar, True{}),
        FP.term_apply_stmt_ok(v, Rc.Rc.param_regs.go(ar, 0n), ctx, 2n+ar, True{}))

def FP.def_to_unit_func_rel(
  +sigs: List<&2, Lo.DefSig>, +labs: List<&2, Lo.NameEntry>, d: Bk.Def, +id: U32, +bh: Word(64n), +orig: U32
) -> FP.unit_func_rel_ty(Fl.Flat.def_to_unit(sigs, labs, d, id, bh, orig), FP.def_to_func(sigs, labs, d, orig)):
  match d:
    case Bk.Def{+k, _, +v, _}:
      FP.def_to_unit_func_rel.sig(k, v, sigs, labs, id, bh, orig, An.Analysis.peel_sig(v))

# Helper: `Emit.unit_codes(a ++ b) == Emit.unit_codes(a) ++ Emit.unit_codes(b)` & same for `VBP.emit_funcs`, `VBP.funcs_stmt_ok`
def FP.unit_codes_append(a: List<&2, BkEnd.CompiledUnit>, +b: List<&2, BkEnd.CompiledUnit>) ->
  {Em.Emit.unit_codes(List.append(&2, BkEnd.CompiledUnit, a, b))
    == List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(a), Em.Emit.unit_codes(b)) : List<&2, List<&2, Word(8n)>>}:
  match a:
    case Nil{}: {==}
    case Con{BkEnd.CompiledUnit{_, _, _, +cd, _}, +rest}:
      Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, xs => Con{cd, xs},
        Em.Emit.unit_codes(List.append(&2, BkEnd.CompiledUnit, rest, b)),
        List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(rest), Em.Emit.unit_codes(b)),
        FP.unit_codes_append(rest, b))

def FP.emit_funcs_append(a: List<&2, Ir.Bir.Func>, +b: List<&2, Ir.Bir.Func>) ->
  {VBP.VBP.emit_funcs(List.append(&2, Ir.Bir.Func, a, b))
    == List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(a), VBP.VBP.emit_funcs(b)) : List<&2, List<&2, Word(8n)>>}:
  match a:
    case Nil{}: {==}
    case Con{+f, +rest}:
      Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, xs => Con{Em.Emit.func_body(f), xs},
        VBP.VBP.emit_funcs(List.append(&2, Ir.Bir.Func, rest, b)),
        List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(rest), VBP.VBP.emit_funcs(b)),
        FP.emit_funcs_append(rest, b))

def FP.funcs_stmt_ok_append(a: List<&2, Ir.Bir.Func>, +b: List<&2, Ir.Bir.Func>,
  +ha: {VBP.VBP.funcs_stmt_ok(a) == True{} : Bool}, hb: {VBP.VBP.funcs_stmt_ok(b) == True{} : Bool}) ->
  {VBP.VBP.funcs_stmt_ok(List.append(&2, Ir.Bir.Func, a, b)) == True{} : Bool}:
  match a:
    case Nil{}: hb
    case Con{Ir.Bir.Func{_, _, +bd, _}, +rest}:
      VBP.VBP.and_intro(WEP.WEP.stmt_ok(bd), VBP.VBP.funcs_stmt_ok(List.append(&2, Ir.Bir.Func, rest, b)),
        VBP.VBP.and_l(WEP.WEP.stmt_ok(bd), VBP.VBP.funcs_stmt_ok(rest), ha),
        FP.funcs_stmt_ok_append(rest, b, VBP.VBP.and_r(WEP.WEP.stmt_ok(bd), VBP.VBP.funcs_stmt_ok(rest), ha), hb))

def FP.list_len_append(-A: Data, a: List<&2, A>, +b: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, a, b)) == Nat.add(List.length(&2, A, a), List.length(&2, A, b)) : Nat}:
  match a:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, A, List.append(&2, A, rest, b)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, b)),
        FP.list_len_append(A, rest, b))

def FP.book_go_props.step(
  +k: List<&2, Word(8n)>, +ar: Nat,
  mu: Maybe<&2, BkEnd.CompiledUnit>, mf: Maybe<&2, Ir.Bir.Func>,
  rest_out: Lo.LowerBookOut, +rest_fs: List<&2, Ir.Bir.Func>,
  hrel: FP.unit_func_rel_ty(mu, mf),
  ih: FP.book_props_ty(rest_out, rest_fs)
) -> FP.book_props_ty(Lo.Lower.book.cons(k, ar, mu, rest_out), FP.cons_func_opt(mf, rest_fs)):
  match mu mf rest_out:
    case None{} None{} Lo.LowerBookOut{_, _, _, _, _}: Unit{}
    case None{} Some{_} Lo.LowerBookOut{_, _, _, _, _}: Empty.absurd(Unit, hrel)
    case Some{+u} None{} Lo.LowerBookOut{+us, +ts, +nms, +ma, +ok}:
      Empty.absurd(FP.book_props_ty(Lo.Lower.book.cons(k, ar, Some{u}, Lo.LowerBookOut{us, ts, nms, ma, ok}), []), hrel)
    case Some{BkEnd.CompiledUnit{_, _, _, +cd, _}} Some{Ir.Bir.Func{+pa, +lo, +bd, +og}} Lo.LowerBookOut{_, _, _, _, False{}}: Unit{}
    case Some{BkEnd.CompiledUnit{_, _, _, +cd, _}} Some{Ir.Bir.Func{+pa, +lo, +bd, +og}} Lo.LowerBookOut{+us, +ts, _, _, True{}}:
      (hcd, hbd) = hrel
      (huc, (hts, (hus, hok))) = ih
      +ecd = Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>,
               xs => FP.list_head_bytes(xs),
               [cd], [Em.Emit.func_body(Ir.Bir.Func{pa, lo, bd, og})], hcd)
      (Equal.trans(List<&2, List<&2, Word(8n)>>,
         Con{cd, Em.Emit.unit_codes(us)},
         Con{Em.Emit.func_body(Ir.Bir.Func{pa, lo, bd, og}), Em.Emit.unit_codes(us)},
         Con{Em.Emit.func_body(Ir.Bir.Func{pa, lo, bd, og}), VBP.VBP.emit_funcs(rest_fs)},
         Equal.cong(List<&2, Word(8n)>, List<&2, List<&2, Word(8n)>>, c => Con{c, Em.Emit.unit_codes(us)},
           cd, Em.Emit.func_body(Ir.Bir.Func{pa, lo, bd, og}), ecd),
         Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, xs => Con{Em.Emit.func_body(Ir.Bir.Func{pa, lo, bd, og}), xs},
           Em.Emit.unit_codes(us), VBP.VBP.emit_funcs(rest_fs), huc)),
       (Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, rest_fs), hts),
        (Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, BkEnd.CompiledUnit, us), List.length(&2, Ir.Bir.Func, rest_fs), hus),
         VBP.VBP.and_intro(WEP.WEP.stmt_ok(bd), VBP.VBP.funcs_stmt_ok(rest_fs), hbd, hok))))

def FP.book_go_props(
  ds: List<&2, Bk.Def>, +sigs: List<&2, Lo.DefSig>, +labs: List<&2, Lo.NameEntry>, +nid: U32
) -> FP.book_props_ty(Fl.Flat.book.go(ds, sigs, labs, nid), FP.book_funcs.go(ds, sigs, labs, nid)):
  match ds:
    case Nil{}: ({==}, ({==}, ({==}, {==})))
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +d = {Bk.Def{k, T, v, o} : Bk.Def}
      FP.book_go_props.step(k, Rc.Rc.sig_arity(An.Analysis.peel_sig(v)),
        Fl.Flat.def_to_unit(sigs, labs, d, nid, Word.zero(64n), nid),
        FP.def_to_func(sigs, labs, d, nid),
        Fl.Flat.book.go(rest, sigs, labs, U32.add(nid, 1)),
        FP.book_funcs.go(rest, sigs, labs, U32.add(nid, 1)),
        FP.def_to_unit_func_rel(sigs, labs, d, nid, Word.zero(64n), nid),
        FP.book_go_props(rest, sigs, labs, U32.add(nid, 1)))

# --- 3.3 `FP.entry_fn_valid`, `FP.entry_wrapper_wf` (Lean-4-safe!), & `FP.slice1_frames_le_16` ---

def FP.extra_arity(ma: Nat) -> Nat:
  match ma:
    case 0n: 0n
    case 1n: 0n
    case 2n: 0n
    case 3n+k: k

def FP.max_3_eq(ma: Nat) -> {Nat.max(3n, ma) == Nat.add(3n, FP.extra_arity(ma)) : Nat}:
  match ma:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n+_: {==}

def FP.wasm_at_append_r(-A: Data, a: List<&2, A>, +b: List<&2, A>, +i: U32,
  +h: {U32.to_nat(i) == List.length(&2, A, a) : Nat}
) -> {Vd.Wasm.at(A, List.append(&2, A, a, b), i) == Vd.Wasm.at(A, b, 0) : Maybe<&2, A>}:
  match a:
    case Nil{}:
      match i:
        case U32{+w}:
          +ez = WEP.WEP.word_to_nat_zero(32n, w, h)
          +eu = Equal.cong(Word(32n), U32, x => U32{x}, w, Word.zero(32n), WEP.WEP.word_eq_zero(32n, w, ez))
          Equal.cong(U32, Maybe<&2, A>, u => Vd.Wasm.at(A, b, u), U32{w}, 0, eu)
    case Con{+x, +rest}:
      +hz = WEP.WEP.u32_not_zero_of_succ(i, List.length(&2, A, rest), U32.is_zero(i), {==}, h)
      +hsub = WEP.WEP.nat_pred_eq(U32.to_nat(U32.sub(i, 1)), List.length(&2, A, rest),
                Equal.trans(Nat, 1n+U32.to_nat(U32.sub(i, 1)), U32.to_nat(i), 1n+List.length(&2, A, rest),
                  Equal.sym(Nat, U32.to_nat(i), 1n+U32.to_nat(U32.sub(i, 1)), WEP.WEP.u32_sub1_nat(i, hz)), h))
      %Equal.sym(Bool, U32.is_zero(i), False{}, hz) :
        {Vd.Wasm.at.if(A, _, x, u => Vd.Wasm.at(A, List.append(&2, A, rest, b), U32.sub(i, 1))) == Vd.Wasm.at(A, b, 0) : Maybe<&2, A>}
      FP.wasm_at_append_r(A, rest, b, U32.sub(i, 1), hsub)

def FP.valid_func_ctx_func.of(c: Vd.Wasm.Ctx, ts: List<&2, Sx.Wasm.Valtype>, m: Maybe<&2, U32>) ->
  {Vd.Wasm.valid.func.of(Vd.Wasm.Ctx.func(c, ts), m) == Vd.Wasm.valid.func.of(c, m) : Maybe<&2, Sx.Wasm.Functype>}:
  match c m:
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _} None{}: {==}
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _} Some{_}: {==}

def FP.valid_func_ctx_func(c: Vd.Wasm.Ctx, +ts: List<&2, Sx.Wasm.Valtype>, +x: U32) ->
  {Vd.Wasm.valid.func(Vd.Wasm.Ctx.func(c, ts), x) == Vd.Wasm.valid.func(c, x) : Maybe<&2, Sx.Wasm.Functype>}:
  match c:
    case Vd.Wasm.Ctx{+t, +cn, +fs, +tb, +ms, +gs, +tg, +el, +dt, +rf, +lb, +rt}:
      FP.valid_func_ctx_func.of(Vd.Wasm.Ctx{t, cn, fs, tb, ms, gs, tg, el, dt, rf, lb, rt}, ts, Vd.Wasm.at(U32, fs, x))

# Runtime functions 2 (`rt_alloc`) and 4 (`rt_dec`) ALWAYS have type `Some{RP.ft_i64_1()}`
# in `VBP.linked_ctx(extra_arity, 2, [], [], user_types)`!
def FP.valid_func_rt_alloc(+extra_arity: Nat, +user_types: List<&2, U32>) ->
  {Vd.Wasm.valid.func(VBP.VBP.linked_ctx(extra_arity, 2, [], [], user_types), Em.Emit.fn.rt_alloc())
    == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>}:
  {==}

def FP.valid_func_rt_dec(+extra_arity: Nat, +user_types: List<&2, U32>) ->
  {Vd.Wasm.valid.func(VBP.VBP.linked_ctx(extra_arity, 2, [], [], user_types), Em.Emit.fn.rt_dec())
    == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>}:
  {==}

# `entry_fn = 8 + |us|` ALWAYS has type `Some{RP.ft_i64_2()}` in `VBP.linked_ctx`!
def FP.entry_fn_valid(
  +extra_arity: Nat, +ts: List<&2, U32>, +n: Nat,
  hlen: {List.length(&2, U32, ts) == n : Nat},
  hfit: {U32.to_nat(U32.add(Em.Emit.fn.user_base(), U32.from_nat(n))) == Nat.add(8n, n) : Nat}
) ->
  {Vd.Wasm.valid.func(
     VBP.VBP.linked_ctx(extra_arity, 2, [], [], List.append(&2, U32, ts, [4])),
     U32.add(Em.Emit.fn.user_base(), U32.from_nat(n))) == Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>}:
  +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(n))
  +ts2 = List.append(&2, U32, ts, [4])
  +all_ft = List.append(&2, U32, Rt.Rt.type_indices(), ts2)
  +pfx = List.append(&2, U32, Rt.Rt.type_indices(), ts)
  +eassoc = Equal.sym(List<&2, U32>, List.append(&2, U32, pfx, [4]), all_ft,
              WEP.WEP.app_assoc(U32, Rt.Rt.type_indices(), ts, [4]))
  +hlen_pfx = Equal.trans(Nat, U32.to_nat(entry_fn), Nat.add(8n, n), List.length(&2, U32, pfx),
                hfit,
                Equal.trans(Nat, Nat.add(8n, n), Nat.add(8n, List.length(&2, U32, ts)), List.length(&2, U32, pfx),
                  Equal.cong(Nat, Nat, x => Nat.add(8n, x), n, List.length(&2, U32, ts),
                    Equal.sym(Nat, List.length(&2, U32, ts), n, hlen)),
                  Equal.sym(Nat, List.length(&2, U32, pfx), Nat.add(8n, List.length(&2, U32, ts)),
                    FP.list_len_append(U32, Rt.Rt.type_indices(), ts))))
  +eat: {Vd.Wasm.at(U32, all_ft, entry_fn) == Some{4} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>,
      Vd.Wasm.at(U32, all_ft, entry_fn),
      Vd.Wasm.at(U32, List.append(&2, U32, pfx, [4]), entry_fn),
      Some{4},
      Equal.cong(List<&2, U32>, Maybe<&2, U32>, xs => Vd.Wasm.at(U32, xs, entry_fn), all_ft, List.append(&2, U32, pfx, [4]), eassoc),
      FP.wasm_at_append_r(U32, pfx, [4], entry_fn, hlen_pfx))
  Equal.cong(Maybe<&2, U32>, Maybe<&2, Sx.Wasm.Functype>,
    m => Vd.Wasm.valid.func.of(VBP.VBP.linked_ctx(extra_arity, 2, [], [], ts2), m),
    Vd.Wasm.at(U32, all_ft, entry_fn), Some{4}, eat)

# Lean-4-fuel-safe `VBP.stmt_wf` proofs for `Flat.entry_wrapper`!
# Concrete 14-local list for `Ir.Bir.Func{2n, 12n, ..., 0}` (`regs 0..13`):
def FP.entry_locs() -> List<&2, Vd.Wasm.Local>:
  VBP.VBP.func_locs(Ir.Bir.Func{2n, 12n, Ir.Bir.Stmt.nop{}, 0})

def FP.decode_bytes_wf(
  +c: Vd.Wasm.Ctx,
  hrt2: {Vd.Wasm.valid.func(c, Em.Emit.fn.rt_alloc()) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>}
) -> {VBP.VBP.stmt_wf(c, FP.entry_locs(), Fl.Flat.emit_decode_bytes(0n, 1n, 2n, 6n)) == True{} : Bool}:
  +d1 = Vd.Wasm.Ctx.label(c, [])
  +d2 = Vd.Wasm.Ctx.label(d1, [])
  +h2: {Vd.Wasm.valid.func(d2, Em.Emit.fn.rt_alloc()) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>} =
    Equal.trans(Maybe<&2, Sx.Wasm.Functype>,
      Vd.Wasm.valid.func(d2, Em.Emit.fn.rt_alloc()),
      Vd.Wasm.valid.func(d1, Em.Emit.fn.rt_alloc()),
      Some{RP.RP.ft_i64_1()},
      VBP.VBP.valid_func_ctx_label(d1, [], Em.Emit.fn.rt_alloc()),
      Equal.trans(Maybe<&2, Sx.Wasm.Functype>,
        Vd.Wasm.valid.func(d1, Em.Emit.fn.rt_alloc()),
        Vd.Wasm.valid.func(c, Em.Emit.fn.rt_alloc()),
        Some{RP.RP.ft_i64_1()},
        VBP.VBP.valid_func_ctx_label(c, [], Em.Emit.fn.rt_alloc()), hrt2))
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(d2, Em.Emit.fn.rt_alloc()), Some{RP.RP.ft_i64_1()}, h2) :
    {Bool.and(Bool.and(VBP.VBP.is_ft_i64(_, 1n), True{}), True{}) == True{} : Bool}
  {==}

def FP.encode_bytes_wf(
  +c: Vd.Wasm.Ctx,
  hrt2: {Vd.Wasm.valid.func(c, Em.Emit.fn.rt_alloc()) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>}
) -> {VBP.VBP.stmt_wf(c, FP.entry_locs(), Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n)) == True{} : Bool}:
  +d1 = Vd.Wasm.Ctx.label(c, [])
  +h1: {Vd.Wasm.valid.func(d1, Em.Emit.fn.rt_alloc()) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>} =
    Equal.trans(Maybe<&2, Sx.Wasm.Functype>,
      Vd.Wasm.valid.func(d1, Em.Emit.fn.rt_alloc()),
      Vd.Wasm.valid.func(c, Em.Emit.fn.rt_alloc()),
      Some{RP.RP.ft_i64_1()},
      VBP.VBP.valid_func_ctx_label(c, [], Em.Emit.fn.rt_alloc()), hrt2)
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(d1, Em.Emit.fn.rt_alloc()), Some{RP.RP.ft_i64_1()}, h1) :
    {Bool.and(Bool.and(Bool.and(VBP.VBP.is_ft_i64(_, 1n), True{}), True{}), True{}) == True{} : Bool}
  {==}

def FP.rc_dec_wf(
  +c: Vd.Wasm.Ctx,
  hrt4: {Vd.Wasm.valid.func(c, Em.Emit.fn.rt_dec()) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>}
) -> {VBP.VBP.stmt_wf(c, FP.entry_locs(), Rc.Rc.emit_dec(3n, 6n)) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(c, Em.Emit.fn.rt_dec()), Some{RP.RP.ft_i64_1()}, hrt4) :
    {Bool.and(VBP.VBP.is_ft_i64(_, 1n), True{}) == True{} : Bool}
  {==}

def FP.stmt_wf_seq(+c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>, +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt,
  ha: {VBP.VBP.stmt_wf(c, locs, a) == True{} : Bool}, hb: {VBP.VBP.stmt_wf(c, locs, b) == True{} : Bool}) ->
  {VBP.VBP.stmt_wf(c, locs, Ir.Bir.Stmt.seq{a, b}) == True{} : Bool}:
  VBP.VBP.and_intro(VBP.VBP.stmt_wf(c, locs, a), VBP.VBP.stmt_wf(c, locs, b), ha, hb)

def FP.entry_wrapper_body_wf(
  +c: Vd.Wasm.Ctx, +fn_idx: U32,
  +hrt2: {Vd.Wasm.valid.func(c, Em.Emit.fn.rt_alloc()) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>},
  +hrt4: {Vd.Wasm.valid.func(c, Em.Emit.fn.rt_dec()) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>},
  hmain: {Vd.Wasm.valid.func(c, fn_idx) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>}
) -> {VBP.VBP.stmt_wf(c, FP.entry_locs(), FP.entry_wrapper_body_stmt(fn_idx)) == True{} : Bool}:
  +d1 = Vd.Wasm.Ctx.label(c, [])
  +h2_d1: {Vd.Wasm.valid.func(d1, Em.Emit.fn.rt_alloc()) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>} =
    Equal.trans(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(d1, Em.Emit.fn.rt_alloc()),
      Vd.Wasm.valid.func(c, Em.Emit.fn.rt_alloc()), Some{RP.RP.ft_i64_1()},
      VBP.VBP.valid_func_ctx_label(c, [], Em.Emit.fn.rt_alloc()), hrt2)
  +h4_d1: {Vd.Wasm.valid.func(d1, Em.Emit.fn.rt_dec()) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>} =
    Equal.trans(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(d1, Em.Emit.fn.rt_dec()),
      Vd.Wasm.valid.func(c, Em.Emit.fn.rt_dec()), Some{RP.RP.ft_i64_1()},
      VBP.VBP.valid_func_ctx_label(c, [], Em.Emit.fn.rt_dec()), hrt4)
  +hcall: {VBP.VBP.stmt_wf(c, FP.entry_locs(), Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}) == True{} : Bool} =
    %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(c, fn_idx), Some{RP.RP.ft_i64_1()}, hmain) :
      {Bool.and(VBP.VBP.is_ft_i64(_, 1n), True{}) == True{} : Bool};
    {==}
  +hbranch: {VBP.VBP.stmt_wf(d1, FP.entry_locs(), Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)])) == True{} : Bool} =
    FP.stmt_wf_seq(d1, FP.entry_locs(), Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n),
      FP.encode_bytes_wf(d1, h2_d1), FP.rc_dec_wf(d1, h4_d1))
  FP.stmt_wf_seq(c, FP.entry_locs(), Fl.Flat.emit_decode_bytes(0n, 1n, 2n, 6n),
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)])},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}}},
    FP.decode_bytes_wf(c, hrt2),
    FP.stmt_wf_seq(c, FP.entry_locs(), Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)])},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}},
      hcall,
      FP.stmt_wf_seq(c, FP.entry_locs(),
        Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([Fl.Flat.emit_encode_bytes(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)])},
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
        hbranch, {==})))

def FP.user_funcs_wf_append(
  +c: Vd.Wasm.Ctx, ts1: List<&2, U32>, fs1: List<&2, Ir.Bir.Func>,
  +ts2: List<&2, U32>, +fs2: List<&2, Ir.Bir.Func>,
  +h1: {VBP.VBP.user_funcs_wf(c, ts1, fs1) == True{} : Bool},
  h2: {VBP.VBP.user_funcs_wf(c, ts2, fs2) == True{} : Bool}
) -> {VBP.VBP.user_funcs_wf(c, List.append(&2, U32, ts1, ts2), List.append(&2, Ir.Bir.Func, fs1, fs2)) == True{} : Bool}:
  match ts1 fs1:
    case Nil{} Nil{}: h2
    case Con{+ty, +tr} Con{+f, +fr}:
      +p1 = VBP.VBP.and_l(VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.VBP.func_params(f)),
              VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)) && VBP.VBP.user_funcs_wf(c, tr, fr), h1)
      +rest_h = VBP.VBP.and_r(VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.VBP.func_params(f)),
                  VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)) && VBP.VBP.user_funcs_wf(c, tr, fr), h1)
      +p2 = VBP.VBP.and_l(VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)),
              VBP.VBP.user_funcs_wf(c, tr, fr), rest_h)
      +p3 = VBP.VBP.and_r(VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)),
              VBP.VBP.user_funcs_wf(c, tr, fr), rest_h)
      VBP.VBP.and_intro(
        VBP.VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.VBP.func_params(f)),
        VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)) &&
          VBP.VBP.user_funcs_wf(c, List.append(&2, U32, tr, ts2), List.append(&2, Ir.Bir.Func, fr, fs2)),
        p1,
        VBP.VBP.and_intro(
          VBP.VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()]), VBP.VBP.func_locs(f), VBP.VBP.func_body(f)),
          VBP.VBP.user_funcs_wf(c, List.append(&2, U32, tr, ts2), List.append(&2, Ir.Bir.Func, fr, fs2)),
          p2, FP.user_funcs_wf_append(c, tr, fr, ts2, fs2, p3, h2)))
    case Nil{} Con{_, _}: Empty.absurd({VBP.VBP.user_funcs_wf(c, ts2, List.append(&2, Ir.Bir.Func, fs1, fs2)) == True{} : Bool}, LP.LP.tf(Empty, Equal.sym(Bool, False{}, True{}, h1)))
    case Con{_, _} Nil{}: Empty.absurd({VBP.VBP.user_funcs_wf(c, List.append(&2, U32, ts1, ts2), fs2) == True{} : Bool}, LP.LP.tf(Empty, Equal.sym(Bool, False{}, True{}, h1)))

def FP.entry_wrapper_wf.body(
  +extra_arity: Nat, +ts: List<&2, U32>, ok: Bool, +fn_idx: U32,
  hmain: {Vd.Wasm.valid.func(VBP.VBP.linked_ctx(extra_arity, 2, [], [], List.append(&2, U32, ts, [4])), fn_idx)
            == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>}
) ->
  {VBP.VBP.user_funcs_wf(
     VBP.VBP.linked_ctx(extra_arity, 2, [], [], List.append(&2, U32, ts, [4])),
     [4], [FP.entry_wrapper_func.body(ok, fn_idx)]) == True{} : Bool}:
  match ok:
    case False{}: {==}
    case True{}:
      +ts2 = List.append(&2, U32, ts, [4])
      +c = VBP.VBP.linked_ctx(extra_arity, 2, [], [], ts2)
      +cf = Vd.Wasm.Ctx.func(c, [VBP.VBP.i64()])
      +h2 = Equal.trans(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(cf, Em.Emit.fn.rt_alloc()),
              Vd.Wasm.valid.func(c, Em.Emit.fn.rt_alloc()), Some{RP.RP.ft_i64_1()},
              FP.valid_func_ctx_func(c, [VBP.VBP.i64()], Em.Emit.fn.rt_alloc()),
              FP.valid_func_rt_alloc(extra_arity, ts2))
      +h4 = Equal.trans(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(cf, Em.Emit.fn.rt_dec()),
              Vd.Wasm.valid.func(c, Em.Emit.fn.rt_dec()), Some{RP.RP.ft_i64_1()},
              FP.valid_func_ctx_func(c, [VBP.VBP.i64()], Em.Emit.fn.rt_dec()),
              FP.valid_func_rt_dec(extra_arity, ts2))
      +hm = Equal.trans(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(cf, fn_idx),
              Vd.Wasm.valid.func(c, fn_idx), Some{RP.RP.ft_i64_1()},
              FP.valid_func_ctx_func(c, [VBP.VBP.i64()], fn_idx), hmain)
      VBP.VBP.and_intro(
        VBP.VBP.stmt_wf(cf, FP.entry_locs(), FP.entry_wrapper_body_stmt(fn_idx)), True{},
        FP.entry_wrapper_body_wf(cf, fn_idx, h2, h4, hm), {==})

# Complete `VBP.user_funcs_wf` for the singleton `[4]` / `[Flat.entry_wrapper_func(sig)]`!
def FP.entry_wrapper_wf(
  +extra_arity: Nat, +ts: List<&2, U32>, sig: Lo.DefSig,
  hmain: {Vd.Wasm.valid.func(VBP.VBP.linked_ctx(extra_arity, 2, [], [], List.append(&2, U32, ts, [4])),
            FP.sig_fn_idx(sig)) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>}
) ->
  {VBP.VBP.user_funcs_wf(
     VBP.VBP.linked_ctx(extra_arity, 2, [], [], List.append(&2, U32, ts, [4])),
     [4], [FP.entry_wrapper_func(sig)]) == True{} : Bool}:
  match sig:
    case Lo.DefSig{_, +fn_idx, ar, qm}:
      FP.entry_wrapper_wf.body(extra_arity, ts, Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx, hmain)

# Frame-depth budget for Slice 1 (`Analysis.is_slice1_book` enforces direct call depth <= 10):
#   host_run (1) + entry_wrapper (1) + user direct chain (<= 10) + runtime leaf (1) = 13 <= 16!
def FP.slice1_frames_le_16(user_depth: Nat, h: {Nat.is_le(user_depth, An.Analysis.max_direct_depth()) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(3n, user_depth), 16n) == True{} : Bool}:
  VBP.VBP.nat_le_trans(user_depth, 10n, 13n, h, {==})

# --- 3.4 Public Theorems: `Flat.compile_slice1` -> `VBP.decode_link` / `VBP.valid_link` / `VBP.link_in_subset` ---

def FP.compile_slice1_unfold.of(
  lo: Lo.LowerBookOut, msig: Maybe<&2, Lo.DefSig>, +bs: List<&2, Word(8n)>,
  h: {Fl.Flat.link_slice1.of(lo, msig) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}
) ->
  LP.LP.Exists2(List<&2, BkEnd.CompiledUnit>, us =>
  LP.LP.Exists2(List<&2, U32>, ts =>
  LP.LP.Exists2(List<&2, List<&2, Word(8n)>>, nms =>
  LP.LP.Exists2(Nat, ma =>
  LP.LP.Exists2(Lo.DefSig, sig =>
    LP.LP.And2({lo == Lo.LowerBookOut{us, ts, nms, ma, True{}} : Lo.LowerBookOut},
    LP.LP.And2({msig == Some{sig} : Maybe<&2, Lo.DefSig>},
      {bs == Em.Emit.link(
               Nat.add(3n, FP.extra_arity(ma)),
               2,
               List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
               Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
               List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)]),
               List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])))
        : List<&2, Word(8n)>}))))))):
  match lo msig:
    case Lo.LowerBookOut{+us, +ts, +nms, +ma, True{}} Some{+sig}:
      +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
      +us2 = List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)])
      +ts2 = List.append(&2, U32, ts, [4])
      +nms2 = List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])
      +ebs_raw = Equal.sym(List<&2, Word(8n)>,
                   Em.Emit.link(Nat.max(3n, ma), 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), nms2)),
                   bs, LP.LP.some_inj(List<&2, Word(8n)>,
                     Em.Emit.link(Nat.max(3n, ma), 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), nms2)),
                     bs, h))
      +ebs = Equal.trans(List<&2, Word(8n)>, bs,
               Em.Emit.link(Nat.max(3n, ma), 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), nms2)),
               Em.Emit.link(Nat.add(3n, FP.extra_arity(ma)), 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), nms2)),
               ebs_raw,
               Equal.cong(Nat, List<&2, Word(8n)>, m => Em.Emit.link(m, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), nms2)),
                 Nat.max(3n, ma), Nat.add(3n, FP.extra_arity(ma)), FP.max_3_eq(ma)))
      (us, (ts, (nms, (ma, (sig, ({==}, ({==}, ebs)))))))
    case Lo.LowerBookOut{_, _, _, _, True{}} None{}:
      VBP.VBP.none_eq_some(List<&2, Word(8n)>, bs,
        LP.LP.Exists2(List<&2, BkEnd.CompiledUnit>, us => LP.LP.Exists2(List<&2, U32>, ts => LP.LP.Exists2(List<&2, List<&2, Word(8n)>>, nms => LP.LP.Exists2(Nat, ma => LP.LP.Exists2(Lo.DefSig, sig =>
          LP.LP.And2({lo == Lo.LowerBookOut{us, ts, nms, ma, True{}} : Lo.LowerBookOut},
          LP.LP.And2({msig == Some{sig} : Maybe<&2, Lo.DefSig>},
            {bs == Em.Emit.link(Nat.add(3n, FP.extra_arity(ma)), 2, List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
                     Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
                     List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)]),
                     List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))) : List<&2, Word(8n)>}))))))),
        h)
    case Lo.LowerBookOut{_, _, _, _, False{}} _:
      VBP.VBP.none_eq_some(List<&2, Word(8n)>, bs,
        LP.LP.Exists2(List<&2, BkEnd.CompiledUnit>, us => LP.LP.Exists2(List<&2, U32>, ts => LP.LP.Exists2(List<&2, List<&2, Word(8n)>>, nms => LP.LP.Exists2(Nat, ma => LP.LP.Exists2(Lo.DefSig, sig =>
          LP.LP.And2({lo == Lo.LowerBookOut{us, ts, nms, ma, True{}} : Lo.LowerBookOut},
          LP.LP.And2({msig == Some{sig} : Maybe<&2, Lo.DefSig>},
            {bs == Em.Emit.link(Nat.add(3n, FP.extra_arity(ma)), 2, List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
                     Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
                     List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)]),
                     List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))) : List<&2, Word(8n)>}))))))),
        h)

def FP.compile_slice1_unfold.if(
  ok: Bool, +live_ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>,
  h: {Fl.Flat.compile_slice1.if(ok, live_ds) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}
) ->
  LP.LP.And2({ok == True{} : Bool},
    LP.LP.Exists2(List<&2, BkEnd.CompiledUnit>, us =>
    LP.LP.Exists2(List<&2, U32>, ts =>
    LP.LP.Exists2(List<&2, List<&2, Word(8n)>>, nms =>
    LP.LP.Exists2(Nat, ma =>
    LP.LP.Exists2(Lo.DefSig, sig =>
      LP.LP.And2({Fl.Flat.book(live_ds) == Lo.LowerBookOut{us, ts, nms, ma, True{}} : Lo.LowerBookOut},
      LP.LP.And2({Lo.Lower.lookup_sig(An.Analysis.collect_sigs(live_ds, Em.Emit.fn.user_base()), Pg.Program.name.main()) == Some{sig} : Maybe<&2, Lo.DefSig>},
        {bs == Em.Emit.link(
                 Nat.add(3n, FP.extra_arity(ma)),
                 2,
                 List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
                 Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
                 List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)]),
                 List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])))
          : List<&2, Word(8n)>})))))))):
  match ok:
    case False{}:
      VBP.VBP.none_eq_some(List<&2, Word(8n)>, bs,
        LP.LP.And2({False{} == True{} : Bool},
          LP.LP.Exists2(List<&2, BkEnd.CompiledUnit>, us => LP.LP.Exists2(List<&2, U32>, ts => LP.LP.Exists2(List<&2, List<&2, Word(8n)>>, nms => LP.LP.Exists2(Nat, ma => LP.LP.Exists2(Lo.DefSig, sig =>
            LP.LP.And2({Fl.Flat.book(live_ds) == Lo.LowerBookOut{us, ts, nms, ma, True{}} : Lo.LowerBookOut},
            LP.LP.And2({Lo.Lower.lookup_sig(An.Analysis.collect_sigs(live_ds, Em.Emit.fn.user_base()), Pg.Program.name.main()) == Some{sig} : Maybe<&2, Lo.DefSig>},
              {bs == Em.Emit.link(Nat.add(3n, FP.extra_arity(ma)), 2, List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
                       Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
                       List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)]),
                       List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))) : List<&2, Word(8n)>})))))))),
        h)
    case True{}:
      ({==}, FP.compile_slice1_unfold.of(Fl.Flat.book(live_ds),
        Lo.Lower.lookup_sig(An.Analysis.collect_sigs(live_ds, Em.Emit.fn.user_base()), Pg.Program.name.main()), bs, h))

# Helper extracting the 4 unconditional book properties once `Flat.book(live_ds) == LowerBookOut{us, ts, nms, ma, True}`:
def FP.book_props_of(
  +live_ds: List<&2, Bk.Def>, +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>,
  +nms: List<&2, List<&2, Word(8n)>>, +ma: Nat,
  hb: {Fl.Flat.book(live_ds) == Lo.LowerBookOut{us, ts, nms, ma, True{}} : Lo.LowerBookOut}
) ->
  LP.LP.And2({Em.Emit.unit_codes(us) == VBP.VBP.emit_funcs(FP.book_funcs(live_ds)) : List<&2, List<&2, Word(8n)>>},
  LP.LP.And2({List.length(&2, U32, ts) == List.length(&2, Ir.Bir.Func, FP.book_funcs(live_ds)) : Nat},
  LP.LP.And2({List.length(&2, BkEnd.CompiledUnit, us) == List.length(&2, Ir.Bir.Func, FP.book_funcs(live_ds)) : Nat},
             {VBP.VBP.funcs_stmt_ok(FP.book_funcs(live_ds)) == True{} : Bool}))):
  +raw = FP.book_go_props(live_ds, An.Analysis.collect_sigs(live_ds, Em.Emit.fn.user_base()), Lo.Lower.build_labs(live_ds), 0)
  %hb : FP.book_props_ty(_, FP.book_funcs(live_ds))
  raw

def FP.compile_slice1_valid.of(
  +live_ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>,
  +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>, +nms: List<&2, List<&2, Word(8n)>>, +ma: Nat, +sig: Lo.DefSig,
  +hb: {Fl.Flat.book(live_ds) == Lo.LowerBookOut{us, ts, nms, ma, True{}} : Lo.LowerBookOut},
  +hbs: {bs == Em.Emit.link(
                 Nat.add(3n, FP.extra_arity(ma)),
                 2,
                 List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
                 Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
                 List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)]),
                 List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])))
          : List<&2, Word(8n)>},
  +hfit_entry: {U32.to_nat(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))))
                 == Nat.add(8n, List.length(&2, BkEnd.CompiledUnit, us)) : Nat},
  +hfit_bs: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), bs))) == List.length(&2, Word(8n), bs) : Nat},
  +hmain: {Vd.Wasm.valid.func(
             VBP.VBP.linked_ctx(FP.extra_arity(ma), 2, [], [], List.append(&2, U32, ts, [4])),
             FP.sig_fn_idx(sig)) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf_user: {VBP.VBP.user_funcs_wf(
                VBP.VBP.linked_ctx(FP.extra_arity(ma), 2, [], [], List.append(&2, U32, ts, [4])),
                ts, FP.book_funcs(live_ds)) == True{} : Bool},
  props: LP.LP.And2({Em.Emit.unit_codes(us) == VBP.VBP.emit_funcs(FP.book_funcs(live_ds)) : List<&2, List<&2, Word(8n)>>},
         LP.LP.And2({List.length(&2, U32, ts) == List.length(&2, Ir.Bir.Func, FP.book_funcs(live_ds)) : Nat},
         LP.LP.And2({List.length(&2, BkEnd.CompiledUnit, us) == List.length(&2, Ir.Bir.Func, FP.book_funcs(live_ds)) : Nat},
                    {VBP.VBP.funcs_stmt_ok(FP.book_funcs(live_ds)) == True{} : Bool})))
) ->
  LP.LP.And2(
    {Dc.Wasm.decode.module(bs) ==
       Some{VBP.VBP.linked_module(FP.extra_arity(ma), 2,
              U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))),
              [], [], List.append(&2, U32, ts, [4]),
              List.append(&2, Ir.Bir.Func, FP.book_funcs(live_ds), [FP.entry_wrapper_func(sig)]))}
       : Maybe<&2, Sx.Wasm.Module>},
    {Vd.Wasm.valid.module(
       VBP.VBP.linked_module(FP.extra_arity(ma), 2,
         U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))),
         [], [], List.append(&2, U32, ts, [4]),
         List.append(&2, Ir.Bir.Func, FP.book_funcs(live_ds), [FP.entry_wrapper_func(sig)])))
       == True{} : Bool}):
  (huc, (+hts, (+hus, hok))) = props
  +fs = FP.book_funcs(live_ds)
  +us2 = List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)])
  +ts2 = List.append(&2, U32, ts, [4])
  +fs2 = List.append(&2, Ir.Bir.Func, fs, [FP.entry_wrapper_func(sig)])
  +nms2 = List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))
  +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
  +ea = FP.extra_arity(ma)
  +hcodes2 = Equal.trans(List<&2, List<&2, Word(8n)>>,
    Em.Emit.unit_codes(us2),
    List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)])),
    VBP.VBP.emit_funcs(fs2),
    FP.unit_codes_append(us, [Fl.Flat.entry_wrapper(sig)]),
    Equal.trans(List<&2, List<&2, Word(8n)>>,
      List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)])),
      List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([FP.entry_wrapper_func(sig)])),
      VBP.VBP.emit_funcs(fs2),
      Equal.trans(List<&2, List<&2, Word(8n)>>,
        List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)])),
        List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)])),
        List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([FP.entry_wrapper_func(sig)])),
        Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, a => List.append(&2, List<&2, Word(8n)>, a, Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)])),
          Em.Emit.unit_codes(us), VBP.VBP.emit_funcs(fs), huc),
        Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, b => List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), b),
          Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)]), VBP.VBP.emit_funcs([FP.entry_wrapper_func(sig)]), FP.entry_wrapper_code_eq(sig))),
      Equal.sym(List<&2, List<&2, Word(8n)>>, VBP.VBP.emit_funcs(fs2),
        List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([FP.entry_wrapper_func(sig)])),
        FP.emit_funcs_append(fs, [FP.entry_wrapper_func(sig)]))))
  +hlen2_eq = Equal.trans(Nat, List.length(&2, U32, ts2), Nat.add(List.length(&2, U32, ts), 1n), List.length(&2, Ir.Bir.Func, fs2),
                FP.list_len_append(U32, ts, [4]),
                Equal.trans(Nat, Nat.add(List.length(&2, U32, ts), 1n), Nat.add(List.length(&2, Ir.Bir.Func, fs), 1n), List.length(&2, Ir.Bir.Func, fs2),
                  Equal.cong(Nat, Nat, x => Nat.add(x, 1n), List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs), hts),
                  Equal.sym(Nat, List.length(&2, Ir.Bir.Func, fs2), Nat.add(List.length(&2, Ir.Bir.Func, fs), 1n),
                    FP.list_len_append(Ir.Bir.Func, fs, [FP.entry_wrapper_func(sig)]))))
  +hlen2 = Equal.trans(Bool, Nat.is_eq(List.length(&2, U32, ts2), List.length(&2, Ir.Bir.Func, fs2)),
             Nat.is_eq(List.length(&2, Ir.Bir.Func, fs2), List.length(&2, Ir.Bir.Func, fs2)), True{},
             Equal.cong(Nat, Bool, x => Nat.is_eq(x, List.length(&2, Ir.Bir.Func, fs2)),
               List.length(&2, U32, ts2), List.length(&2, Ir.Bir.Func, fs2), hlen2_eq),
             BSp.BSp.nat_eq_refl(List.length(&2, Ir.Bir.Func, fs2)))
  +hok2 = FP.funcs_stmt_ok_append(fs, [FP.entry_wrapper_func(sig)], hok, FP.entry_wrapper_func_ok(sig))
  +hts_us = Equal.trans(Nat, List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs), List.length(&2, BkEnd.CompiledUnit, us),
              hts, Equal.sym(Nat, List.length(&2, BkEnd.CompiledUnit, us), List.length(&2, Ir.Bir.Func, fs), hus))
  +hentry = FP.entry_fn_valid(ea, ts, List.length(&2, BkEnd.CompiledUnit, us), hts_us, hfit_entry)
  +hwf2 = FP.user_funcs_wf_append(VBP.VBP.linked_ctx(ea, 2, [], [], ts2), ts, fs, [4], [FP.entry_wrapper_func(sig)],
            hwf_user, FP.entry_wrapper_wf(ea, ts, sig, hmain))
  +hfit_link: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
                Em.Emit.link(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2)))) ==
               List.length(&2, Word(8n),
                Em.Emit.link(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2)) : Nat} =
    %hbs : {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), _))) == List.length(&2, Word(8n), _) : Nat};
    hfit_bs
  +hdec_link = VBP.VBP.decode_link(ea, 2, entry_fn, ts2, fs2, us2, nms2, hcodes2, hlen2, hok2, hfit_link)
  +hdec = Equal.trans(Maybe<&2, Sx.Wasm.Module>,
            Dc.Wasm.decode.module(bs),
            Dc.Wasm.decode.module(Em.Emit.link(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2)),
            Some{VBP.VBP.linked_module(ea, 2, entry_fn, [], [], ts2, fs2)},
            Equal.cong(List<&2, Word(8n)>, Maybe<&2, Sx.Wasm.Module>, b => Dc.Wasm.decode.module(b),
              bs, Em.Emit.link(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2), hbs),
            hdec_link)
  +hval = VBP.VBP.valid_link(ea, 2, entry_fn, ts2, fs2, {==}, hlen2, hentry, hwf2)
  (hdec, hval)

# PUBLIC THEOREM 1 (`FP.compile_slice1_valid`):
# For EVERY Bend book `ds` compiled by `Flat.compile_slice1(ds) == Some{bs}`,
# the emitted Wasm 3.0 module decodes cleanly to `VBP.linked_module(...)` and
# validates under the full Wasm 3.0 validator `Wasm.valid.module == True`!
def FP.compile_slice1_valid(
  +ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>,
  +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>, +nms: List<&2, List<&2, Word(8n)>>, +ma: Nat, +sig: Lo.DefSig,
  +hb: {Fl.Flat.book(An.Analysis.prune_live(ds)) == Lo.LowerBookOut{us, ts, nms, ma, True{}} : Lo.LowerBookOut},
  +hbs: {bs == Em.Emit.link(
                 Nat.add(3n, FP.extra_arity(ma)),
                 2,
                 List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
                 Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
                 List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)]),
                 List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])))
          : List<&2, Word(8n)>},
  +hfit_entry: {U32.to_nat(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))))
                 == Nat.add(8n, List.length(&2, BkEnd.CompiledUnit, us)) : Nat},
  +hfit_bs: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), bs))) == List.length(&2, Word(8n), bs) : Nat},
  +hmain: {Vd.Wasm.valid.func(
             VBP.VBP.linked_ctx(FP.extra_arity(ma), 2, [], [], List.append(&2, U32, ts, [4])),
             FP.sig_fn_idx(sig)) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf_user: {VBP.VBP.user_funcs_wf(
                VBP.VBP.linked_ctx(FP.extra_arity(ma), 2, [], [], List.append(&2, U32, ts, [4])),
                ts, FP.book_funcs(An.Analysis.prune_live(ds))) == True{} : Bool}
) ->
  LP.LP.And2(
    {Dc.Wasm.decode.module(bs) ==
       Some{VBP.VBP.linked_module(FP.extra_arity(ma), 2,
              U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))),
              [], [], List.append(&2, U32, ts, [4]),
              List.append(&2, Ir.Bir.Func, FP.book_funcs(An.Analysis.prune_live(ds)), [FP.entry_wrapper_func(sig)]))}
       : Maybe<&2, Sx.Wasm.Module>},
    {Vd.Wasm.valid.module(
       VBP.VBP.linked_module(FP.extra_arity(ma), 2,
         U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))),
         [], [], List.append(&2, U32, ts, [4]),
         List.append(&2, Ir.Bir.Func, FP.book_funcs(An.Analysis.prune_live(ds)), [FP.entry_wrapper_func(sig)])))
       == True{} : Bool}):
  +live_ds = An.Analysis.prune_live(ds)
  FP.compile_slice1_valid.of(live_ds, bs, us, ts, nms, ma, sig, hb, hbs, hfit_entry, hfit_bs, hmain, hwf_user,
    FP.book_props_of(live_ds, us, ts, nms, ma, hb))

# PUBLIC THEOREM 2 (`FP.compile_slice1_in_subset`):
# Every `Flat.compile_slice1` Wasm module satisfies `Wasm.in_subset` (`Wasm.run != unsupported`),
# including `host_run` ABI compliance and Wasm 3.0 validation, directly via `VBP.link_in_subset`!
def FP.compile_slice1_in_subset.of(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  +live_ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>,
  +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>, +nms: List<&2, List<&2, Word(8n)>>, +ma: Nat, +sig: Lo.DefSig,
  +hb: {Fl.Flat.book(live_ds) == Lo.LowerBookOut{us, ts, nms, ma, True{}} : Lo.LowerBookOut},
  +hbs: {bs == Em.Emit.link(
                 Nat.add(3n, FP.extra_arity(ma)),
                 2,
                 List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
                 Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
                 List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)]),
                 List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])))
          : List<&2, Word(8n)>},
  +hfit_entry: {U32.to_nat(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))))
                 == Nat.add(8n, List.length(&2, BkEnd.CompiledUnit, us)) : Nat},
  +hfit_bs: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), bs))) == List.length(&2, Word(8n), bs) : Nat},
  +hmain: {Vd.Wasm.valid.func(
             VBP.VBP.linked_ctx(FP.extra_arity(ma), 2, [], [], List.append(&2, U32, ts, [4])),
             FP.sig_fn_idx(sig)) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf_user: {VBP.VBP.user_funcs_wf(
                VBP.VBP.linked_ctx(FP.extra_arity(ma), 2, [], [], List.append(&2, U32, ts, [4])),
                ts, FP.book_funcs(live_ds)) == True{} : Bool},
  props: LP.LP.And2({Em.Emit.unit_codes(us) == VBP.VBP.emit_funcs(FP.book_funcs(live_ds)) : List<&2, List<&2, Word(8n)>>},
         LP.LP.And2({List.length(&2, U32, ts) == List.length(&2, Ir.Bir.Func, FP.book_funcs(live_ds)) : Nat},
         LP.LP.And2({List.length(&2, BkEnd.CompiledUnit, us) == List.length(&2, Ir.Bir.Func, FP.book_funcs(live_ds)) : Nat},
                    {VBP.VBP.funcs_stmt_ok(FP.book_funcs(live_ds)) == True{} : Bool})))
) -> {Wn.Wasm.run(f, bs, i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  (huc, (+hts, (+hus, hok))) = props
  +fs = FP.book_funcs(live_ds)
  +us2 = List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)])
  +ts2 = List.append(&2, U32, ts, [4])
  +fs2 = List.append(&2, Ir.Bir.Func, fs, [FP.entry_wrapper_func(sig)])
  +nms2 = List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()]))
  +entry_fn = U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))
  +ea = FP.extra_arity(ma)
  +hcodes2 = Equal.trans(List<&2, List<&2, Word(8n)>>,
    Em.Emit.unit_codes(us2),
    List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)])),
    VBP.VBP.emit_funcs(fs2),
    FP.unit_codes_append(us, [Fl.Flat.entry_wrapper(sig)]),
    Equal.trans(List<&2, List<&2, Word(8n)>>,
      List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)])),
      List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([FP.entry_wrapper_func(sig)])),
      VBP.VBP.emit_funcs(fs2),
      Equal.trans(List<&2, List<&2, Word(8n)>>,
        List.append(&2, List<&2, Word(8n)>, Em.Emit.unit_codes(us), Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)])),
        List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)])),
        List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([FP.entry_wrapper_func(sig)])),
        Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, a => List.append(&2, List<&2, Word(8n)>, a, Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)])),
          Em.Emit.unit_codes(us), VBP.VBP.emit_funcs(fs), huc),
        Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, b => List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), b),
          Em.Emit.unit_codes([Fl.Flat.entry_wrapper(sig)]), VBP.VBP.emit_funcs([FP.entry_wrapper_func(sig)]), FP.entry_wrapper_code_eq(sig))),
      Equal.sym(List<&2, List<&2, Word(8n)>>, VBP.VBP.emit_funcs(fs2),
        List.append(&2, List<&2, Word(8n)>, VBP.VBP.emit_funcs(fs), VBP.VBP.emit_funcs([FP.entry_wrapper_func(sig)])),
        FP.emit_funcs_append(fs, [FP.entry_wrapper_func(sig)]))))
  +hlen2_eq = Equal.trans(Nat, List.length(&2, U32, ts2), Nat.add(List.length(&2, U32, ts), 1n), List.length(&2, Ir.Bir.Func, fs2),
                FP.list_len_append(U32, ts, [4]),
                Equal.trans(Nat, Nat.add(List.length(&2, U32, ts), 1n), Nat.add(List.length(&2, Ir.Bir.Func, fs), 1n), List.length(&2, Ir.Bir.Func, fs2),
                  Equal.cong(Nat, Nat, x => Nat.add(x, 1n), List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs), hts),
                  Equal.sym(Nat, List.length(&2, Ir.Bir.Func, fs2), Nat.add(List.length(&2, Ir.Bir.Func, fs), 1n),
                    FP.list_len_append(Ir.Bir.Func, fs, [FP.entry_wrapper_func(sig)]))))
  +hlen2 = Equal.trans(Bool, Nat.is_eq(List.length(&2, U32, ts2), List.length(&2, Ir.Bir.Func, fs2)),
             Nat.is_eq(List.length(&2, Ir.Bir.Func, fs2), List.length(&2, Ir.Bir.Func, fs2)), True{},
             Equal.cong(Nat, Bool, x => Nat.is_eq(x, List.length(&2, Ir.Bir.Func, fs2)),
               List.length(&2, U32, ts2), List.length(&2, Ir.Bir.Func, fs2), hlen2_eq),
             BSp.BSp.nat_eq_refl(List.length(&2, Ir.Bir.Func, fs2)))
  +hok2 = FP.funcs_stmt_ok_append(fs, [FP.entry_wrapper_func(sig)], hok, FP.entry_wrapper_func_ok(sig))
  +hts_us = Equal.trans(Nat, List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs), List.length(&2, BkEnd.CompiledUnit, us),
              hts, Equal.sym(Nat, List.length(&2, BkEnd.CompiledUnit, us), List.length(&2, Ir.Bir.Func, fs), hus))
  +hentry = FP.entry_fn_valid(ea, ts, List.length(&2, BkEnd.CompiledUnit, us), hts_us, hfit_entry)
  +hwf2 = FP.user_funcs_wf_append(VBP.VBP.linked_ctx(ea, 2, [], [], ts2), ts, fs, [4], [FP.entry_wrapper_func(sig)],
            hwf_user, FP.entry_wrapper_wf(ea, ts, sig, hmain))
  +hfit_link: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
                Em.Emit.link(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2)))) ==
               List.length(&2, Word(8n),
                Em.Emit.link(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2)) : Nat} =
    %hbs : {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), _))) == List.length(&2, Word(8n), _) : Nat};
    hfit_bs
  %Equal.sym(List<&2, Word(8n)>, bs,
    Em.Emit.link(3n+ea, 2, List.append(&2, U32, Rt.Rt.type_indices(), ts2), Rt.Rt.bodies(entry_fn), us2, nms2), hbs) :
    {Wn.Wasm.run(f, _, i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
  VBP.VBP.link_in_subset(f, i, eng, ea, 2, entry_fn, ts2, fs2, us2, nms2, hcodes2, hlen2, hok2, hfit_link, {==}, hentry, hwf2)

def FP.compile_slice1_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  +ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>,
  +us: List<&2, BkEnd.CompiledUnit>, +ts: List<&2, U32>, +nms: List<&2, List<&2, Word(8n)>>, +ma: Nat, +sig: Lo.DefSig,
  +hb: {Fl.Flat.book(An.Analysis.prune_live(ds)) == Lo.LowerBookOut{us, ts, nms, ma, True{}} : Lo.LowerBookOut},
  +hbs: {bs == Em.Emit.link(
                 Nat.add(3n, FP.extra_arity(ma)),
                 2,
                 List.append(&2, U32, Rt.Rt.type_indices(), List.append(&2, U32, ts, [4])),
                 Rt.Rt.bodies(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us)))),
                 List.append(&2, BkEnd.CompiledUnit, us, [Fl.Flat.entry_wrapper(sig)]),
                 List.append(&2, List<&2, Word(8n)>, Rc.Rc.rt_names(), List.append(&2, List<&2, Word(8n)>, nms, [Pg.Program.name.main()])))
          : List<&2, Word(8n)>},
  +hfit_entry: {U32.to_nat(U32.add(Em.Emit.fn.user_base(), U32.from_nat(List.length(&2, BkEnd.CompiledUnit, us))))
                 == Nat.add(8n, List.length(&2, BkEnd.CompiledUnit, us)) : Nat},
  +hfit_bs: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), bs))) == List.length(&2, Word(8n), bs) : Nat},
  +hmain: {Vd.Wasm.valid.func(
             VBP.VBP.linked_ctx(FP.extra_arity(ma), 2, [], [], List.append(&2, U32, ts, [4])),
             FP.sig_fn_idx(sig)) == Some{RP.RP.ft_i64_1()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf_user: {VBP.VBP.user_funcs_wf(
                VBP.VBP.linked_ctx(FP.extra_arity(ma), 2, [], [], List.append(&2, U32, ts, [4])),
                ts, FP.book_funcs(An.Analysis.prune_live(ds))) == True{} : Bool}
) -> {Wn.Wasm.run(f, bs, i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  +live_ds = An.Analysis.prune_live(ds)
  FP.compile_slice1_in_subset.of(f, i, eng, live_ds, bs, us, ts, nms, ma, sig, hb, hbs, hfit_entry, hfit_bs, hmain, hwf_user,
    FP.book_props_of(live_ds, us, ts, nms, ma, hb))

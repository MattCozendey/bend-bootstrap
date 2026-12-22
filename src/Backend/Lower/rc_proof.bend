import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Eval/impl.bend as El
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/exec.bend as Ex
import ../../Wasm/proofs/arith.bend as Ar
import ../impl.bend as BkEnd
import ../Value/impl.bend as Vl
import ../Ir/impl.bend as Ir
import ../Ir/sem.bend as Sm
import ../Ir/proof.bend as Bp
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/proof.bend as WEP
import ../WasmEmit/sim_proof.bend as Sim
import ../WasmEmit/call_sim_proof.bend as CSim
import ../Runtime/impl.bend as Rt
import ../Runtime/rt_dec_proof.bend as RtDP
import ./impl.bend as Lo
import ./proof.bend as LP
import ./book_sim_proof.bend as BSp
import ./analysis.bend as An
import ./rc.bend as Rc

# Backend.Lower.RcProof
# =====================
#
# Perceus RC, safe `drop_reuse`, live-heap-bytes (`HeapRC`), immortal Word(0..8)
# DAG, and fast host codec soundness proofs for `src/Backend/Lower/rc.bend`:
#
#   0. Core bit/word helpers & `RcP.ValRel` (extending `LP.ValRel` to support
#      both dynamic `rc >= 1` and immortal `rc == 0` heap cells).
#   1. Live-heap-bytes / `RcP.HeapRC` invariant next to `LP.ValRel` connecting
#      `Rc.emit_prj_setup`, `Rc.emit_tup`, `Rc.emit_free_reuse_shell`, and
#      `RtDP.rt_dec_*` / `RtDP.rt_dec_wasm_callee`.
#   2. `Rc.emit_prj_setup` soundness on ALL paths:
#        - Unique (`rc == 1`): zero RC calls, `reuse_r = sr`, `ValRel` on `(ra, rb)`
#        - Shared (`rc > 1`): `rt_inc(ra)`, `rt_inc(rb)`, `rt_dec(sr)`, `reuse_r = 0`
#        - Immortal (`rc == 0`): `rt_inc(ra)`, `rt_inc(rb)`, `rt_dec(sr)`, `reuse_r = 0`
#        - Invalid scrutinee (immediate / null / non-Tup): `halt{2}`
#   3. `Rc.emit_tup` (in-place reuse clearing `reuse_r = 0`, fresh `rt_alloc(2)`,
#      OOM `halt{1}`, and double-reuse impossibility) & `Rc.emit_free_reuse_shell`.
#   4. `Rc.adjust_ref` (`0n -> rt_dec`, `1n -> nop`, `2n+k -> (1+k)*rt_inc`) &
#      `Rc.emit_call.self` halt propagation (`dst == 0 -> ret 0`).
#   5. `Rc.emit_init_word_dag` & immortal Word(0..8) DAG (`RcP.WordDagOk`).
#   6. `Rc.emit_decode_bytes_fast`, `Rc.emit_encode_bytes_fast` (both O(1)
#      immortal-table fast path AND dynamic-word fallback), and `Rc.entry_wrapper`.

# ==============================================================================
# 0. Core Word/Shift Helpers & `RcP.ValRel` (Dynamic + Immortal)
# ==============================================================================

def RcP.shr_n_add(a: Nat, +b: Nat, +w: Word(64n)) ->
  {Sm.Sem.shr_n(Nat.add(a, b), w) == Sm.Sem.shr_n(b, Sm.Sem.shr_n(a, w)) : Word(64n)}:
  match a:
    case 0n: {==}
    case 1n+p: RcP.shr_n_add(p, b, Word.shr(64n, w))

def RcP.shr_n_gen(+w: Nat, k: Nat, x: Word(w)) -> Word(w):
  match k:
    case 0n: x
    case 1n+p: RcP.shr_n_gen(w, p, Word.shr(w, x))

def RcP.shr_n_gen_eq64(k: Nat, +x: Word(64n)) -> {RcP.shr_n_gen(64n, k, x) == Sm.Sem.shr_n(k, x) : Word(64n)}:
  match k:
    case 0n: {==}
    case 1n+p: RcP.shr_n_gen_eq64(p, Word.shr(64n, x))

def RcP.shr_pad_n(k: Nat, +n: Nat, +w: Word(n)) -> Word(Nat.add(k, n)):
  match k:
    case 0n: w
    case 1n+(+p): Word.shr.pad(Nat.add(p, n), RcP.shr_pad_n(p, n, w))

def RcP.shr_pad_comm(m: Nat, x: Word(1n+m)) ->
  {Word.shr(2n+m, Word.shr.pad(1n+m, x)) == Word.shr.pad(1n+m, Word.shr(1n+m, x)) : Word(2n+m)}:
  match x:
    case WCon{_, _}: {==}

def RcP.shr_gen_pad_comm(k: Nat, +m: Nat, +x: Word(1n+m)) ->
  {RcP.shr_n_gen(2n+m, k, Word.shr.pad(1n+m, x)) == Word.shr.pad(1n+m, RcP.shr_n_gen(1n+m, k, x)) : Word(2n+m)}:
  match k:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Word(2n+m),
        RcP.shr_n_gen(2n+m, p, Word.shr(2n+m, Word.shr.pad(1n+m, x))),
        RcP.shr_n_gen(2n+m, p, Word.shr.pad(1n+m, Word.shr(1n+m, x))),
        Word.shr.pad(1n+m, RcP.shr_n_gen(1n+m, p, Word.shr(1n+m, x))),
        Equal.cong(Word(2n+m), Word(2n+m), y => RcP.shr_n_gen(2n+m, p, y),
          Word.shr(2n+m, Word.shr.pad(1n+m, x)), Word.shr.pad(1n+m, Word.shr(1n+m, x)), RcP.shr_pad_comm(m, x)),
        RcP.shr_gen_pad_comm(p, m, Word.shr(1n+m, x)))

def RcP.shr_gen_pad_comm_ne(
  +k: Nat, +m: Nat, +s: Nat, e: {1n+m == s : Nat}, +x: Word(s)
) ->
  {RcP.shr_n_gen(1n+s, k, Word.shr.pad(s, x)) == Word.shr.pad(s, RcP.shr_n_gen(s, k, x)) : Word(1n+s)}:
  f : @+y: Word(s) -> {RcP.shr_n_gen(1n+s, k, Word.shr.pad(s, y)) == Word.shr.pad(s, RcP.shr_n_gen(s, k, y)) : Word(1n+s)} =
    (%e : @+y: Word(_) -> {RcP.shr_n_gen(1n+_, k, Word.shr.pad(_, y)) == Word.shr.pad(_, RcP.shr_n_gen(_, k, y)) : Word(1n+_)};
     RcP.shr_gen_pad_comm(k, m))
  f(x)

def RcP.shr_n_wcon(k: Nat, +n: Nat, a: Word(k), +b: Word(1n+n)) ->
  {RcP.shr_n_gen(Nat.add(k, 1n+n), k, Sd.Word.cat(k, 1n+n, a, b)) == RcP.shr_pad_n(k, 1n+n, b) : Word(Nat.add(k, 1n+n))}:
  match k a:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{_, +t}:
      +s = Nat.add(p, 1n+n)
      +e1 : {1n+Nat.add(p, n) == s : Nat} = Equal.sym(Nat, s, 1n+Nat.add(p, n), LP.LP.nat_add_succ_r(p, n))
      Equal.trans(Word(1n+s),
        RcP.shr_n_gen(1n+s, p, Word.shr.pad(s, Sd.Word.cat(p, 1n+n, t, b))),
        Word.shr.pad(s, RcP.shr_n_gen(s, p, Sd.Word.cat(p, 1n+n, t, b))),
        Word.shr.pad(s, RcP.shr_pad_n(p, 1n+n, b)),
        RcP.shr_gen_pad_comm_ne(p, Nat.add(p, n), s, e1, Sd.Word.cat(p, 1n+n, t, b)),
        Equal.cong(Word(s), Word(1n+s), r => Word.shr.pad(s, r),
          RcP.shr_n_gen(s, p, Sd.Word.cat(p, 1n+n, t, b)), RcP.shr_pad_n(p, 1n+n, b),
          RcP.shr_n_wcon(p, n, t, b)))

def RcP.w_to_bits(n: Nat, w: Word(n)) -> List<&2, Bool>:
  match n w:
    case 0n WNil{}: []
    case 1n+p WCon{x, t}: x <> RcP.w_to_bits(p, t)

def RcP.list_head_bool(+d: Bool, xs: List<&2, Bool>) -> Bool:
  match xs:
    case []: d
    case x <> _: x

def RcP.list_tail_bool(xs: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case []: []
    case _ <> t: t

def RcP.w_to_bits_inj(n: Nat, a: Word(n), b: Word(n), +h: {RcP.w_to_bits(n, a) == RcP.w_to_bits(n, b) : List<&2, Bool>}) ->
  {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n+p WCon{+x, +ta} WCon{+y, +tb}:
      +hx = Equal.cong(List<&2, Bool>, Bool, l => RcP.list_head_bool(False{}, l),
        x <> RcP.w_to_bits(p, ta), y <> RcP.w_to_bits(p, tb), h)
      +ht = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => RcP.list_tail_bool(l),
        x <> RcP.w_to_bits(p, ta), y <> RcP.w_to_bits(p, tb), h)
      Equal.trans(Word(1n+p), WCon{x, ta}, WCon{y, ta}, WCon{y, tb},
        Equal.cong(Bool, Word(1n+p), b0 => WCon{b0, ta}, x, y, hx),
        Equal.cong(Word(p), Word(1n+p), r => WCon{y, r}, ta, tb, RcP.w_to_bits_inj(p, ta, tb, ht)))

def RcP.w_to_bits_cat(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) ->
  {RcP.w_to_bits(Nat.add(n, m), Sd.Word.cat(n, m, a, b)) == List.append(&2, Bool, RcP.w_to_bits(n, a), RcP.w_to_bits(m, b)) : List<&2, Bool>}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+p WCon{x, t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => x <> l,
        RcP.w_to_bits(Nat.add(p, m), Sd.Word.cat(p, m, t, b)),
        List.append(&2, Bool, RcP.w_to_bits(p, t), RcP.w_to_bits(m, b)),
        RcP.w_to_bits_cat(p, m, t, b))

def RcP.w_to_bits_pad(n: Nat, w: Word(n)) ->
  {RcP.w_to_bits(1n+n, Word.shr.pad(n, w)) == List.append(&2, Bool, RcP.w_to_bits(n, w), [False{}]) : List<&2, Bool>}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{x, t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => x <> l,
        RcP.w_to_bits(1n+p, Word.shr.pad(p, t)),
        List.append(&2, Bool, RcP.w_to_bits(p, t), [False{}]),
        RcP.w_to_bits_pad(p, t))

def RcP.rep_false(k: Nat) -> List<&2, Bool>:
  match k:
    case 0n: []
    case 1n+p: False{} <> RcP.rep_false(p)

def RcP.rep_false_snoc(k: Nat) ->
  {List.append(&2, Bool, RcP.rep_false(k), [False{}]) == False{} <> RcP.rep_false(k) : List<&2, Bool>}:
  match k:
    case 0n: {==}
    case 1n+p:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => False{} <> l,
        List.append(&2, Bool, RcP.rep_false(p), [False{}]), False{} <> RcP.rep_false(p), RcP.rep_false_snoc(p))

def RcP.w_to_bits_zero(k: Nat) -> {RcP.w_to_bits(k, Word.zero(k)) == RcP.rep_false(k) : List<&2, Bool>}:
  match k:
    case 0n: {==}
    case 1n+p:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => False{} <> l,
        RcP.w_to_bits(p, Word.zero(p)), RcP.rep_false(p), RcP.w_to_bits_zero(p))

def RcP.list_app_assoc_bool(a: List<&2, Bool>, +b: List<&2, Bool>, +c: List<&2, Bool>) ->
  {List.append(&2, Bool, List.append(&2, Bool, a, b), c) == List.append(&2, Bool, a, List.append(&2, Bool, b, c)) : List<&2, Bool>}:
  match a:
    case []: {==}
    case x <> t:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => x <> l,
        List.append(&2, Bool, List.append(&2, Bool, t, b), c),
        List.append(&2, Bool, t, List.append(&2, Bool, b, c)),
        RcP.list_app_assoc_bool(t, b, c))

def RcP.list_app_nil_r_bool(a: List<&2, Bool>) -> {List.append(&2, Bool, a, []) == a : List<&2, Bool>}:
  match a:
    case []: {==}
    case x <> t:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => x <> l,
        List.append(&2, Bool, t, []), t, RcP.list_app_nil_r_bool(t))

def RcP.w_to_bits_shr_pad_n(k: Nat, +n: Nat, +w: Word(n)) ->
  {RcP.w_to_bits(Nat.add(k, n), RcP.shr_pad_n(k, n, w)) == List.append(&2, Bool, RcP.w_to_bits(n, w), RcP.rep_false(k)) : List<&2, Bool>}:
  match k:
    case 0n:
      Equal.sym(List<&2, Bool>, List.append(&2, Bool, RcP.w_to_bits(n, w), []), RcP.w_to_bits(n, w),
        RcP.list_app_nil_r_bool(RcP.w_to_bits(n, w)))
    case 1n+(+p):
      Equal.trans(List<&2, Bool>,
        RcP.w_to_bits(1n+Nat.add(p, n), Word.shr.pad(Nat.add(p, n), RcP.shr_pad_n(p, n, w))),
        List.append(&2, Bool, RcP.w_to_bits(Nat.add(p, n), RcP.shr_pad_n(p, n, w)), [False{}]),
        List.append(&2, Bool, RcP.w_to_bits(n, w), False{} <> RcP.rep_false(p)),
        RcP.w_to_bits_pad(Nat.add(p, n), RcP.shr_pad_n(p, n, w)),
        Equal.trans(List<&2, Bool>,
          List.append(&2, Bool, RcP.w_to_bits(Nat.add(p, n), RcP.shr_pad_n(p, n, w)), [False{}]),
          List.append(&2, Bool, List.append(&2, Bool, RcP.w_to_bits(n, w), RcP.rep_false(p)), [False{}]),
          List.append(&2, Bool, RcP.w_to_bits(n, w), False{} <> RcP.rep_false(p)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => List.append(&2, Bool, l, [False{}]),
            RcP.w_to_bits(Nat.add(p, n), RcP.shr_pad_n(p, n, w)),
            List.append(&2, Bool, RcP.w_to_bits(n, w), RcP.rep_false(p)),
            RcP.w_to_bits_shr_pad_n(p, n, w)),
          Equal.trans(List<&2, Bool>,
            List.append(&2, Bool, List.append(&2, Bool, RcP.w_to_bits(n, w), RcP.rep_false(p)), [False{}]),
            List.append(&2, Bool, RcP.w_to_bits(n, w), List.append(&2, Bool, RcP.rep_false(p), [False{}])),
            List.append(&2, Bool, RcP.w_to_bits(n, w), False{} <> RcP.rep_false(p)),
            RcP.list_app_assoc_bool(RcP.w_to_bits(n, w), RcP.rep_false(p), [False{}]),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, l => List.append(&2, Bool, RcP.w_to_bits(n, w), l),
              List.append(&2, Bool, RcP.rep_false(p), [False{}]), False{} <> RcP.rep_false(p), RcP.rep_false_snoc(p)))))

def RcP.shr32_cat(+lw: Word(32n), +rw: Word(32n)) ->
  {Sm.Sem.shr_n(32n, Sd.Word.cat(32n, 32n, lw, rw)) == Sd.Word.cat(32n, 32n, rw, Word.zero(32n)) : Word(64n)}:
  Equal.trans(Word(64n),
    Sm.Sem.shr_n(32n, Sd.Word.cat(32n, 32n, lw, rw)),
    RcP.shr_n_gen(64n, 32n, Sd.Word.cat(32n, 32n, lw, rw)),
    Sd.Word.cat(32n, 32n, rw, Word.zero(32n)),
    Equal.sym(Word(64n), RcP.shr_n_gen(64n, 32n, Sd.Word.cat(32n, 32n, lw, rw)),
      Sm.Sem.shr_n(32n, Sd.Word.cat(32n, 32n, lw, rw)), RcP.shr_n_gen_eq64(32n, Sd.Word.cat(32n, 32n, lw, rw))),
    Equal.trans(Word(64n),
      RcP.shr_n_gen(64n, 32n, Sd.Word.cat(32n, 32n, lw, rw)),
      RcP.shr_pad_n(32n, 32n, rw),
      Sd.Word.cat(32n, 32n, rw, Word.zero(32n)),
      RcP.shr_n_wcon(32n, 31n, lw, rw),
      RcP.w_to_bits_inj(64n, RcP.shr_pad_n(32n, 32n, rw), Sd.Word.cat(32n, 32n, rw, Word.zero(32n)),
        Equal.trans(List<&2, Bool>,
          RcP.w_to_bits(64n, RcP.shr_pad_n(32n, 32n, rw)),
          List.append(&2, Bool, RcP.w_to_bits(32n, rw), RcP.rep_false(32n)),
          RcP.w_to_bits(64n, Sd.Word.cat(32n, 32n, rw, Word.zero(32n))),
          RcP.w_to_bits_shr_pad_n(32n, 32n, rw),
          Equal.sym(List<&2, Bool>,
            RcP.w_to_bits(64n, Sd.Word.cat(32n, 32n, rw, Word.zero(32n))),
            List.append(&2, Bool, RcP.w_to_bits(32n, rw), RcP.rep_false(32n)),
            Equal.trans(List<&2, Bool>,
              RcP.w_to_bits(64n, Sd.Word.cat(32n, 32n, rw, Word.zero(32n))),
              List.append(&2, Bool, RcP.w_to_bits(32n, rw), RcP.w_to_bits(32n, Word.zero(32n))),
              List.append(&2, Bool, RcP.w_to_bits(32n, rw), RcP.rep_false(32n)),
              RcP.w_to_bits_cat(32n, 32n, rw, Word.zero(32n)),
              Equal.cong(List<&2, Bool>, List<&2, Bool>, l => List.append(&2, Bool, RcP.w_to_bits(32n, rw), l),
                RcP.w_to_bits(32n, Word.zero(32n)), RcP.rep_false(32n), RcP.w_to_bits_zero(32n))))))))

def RcP.shr32_node_header.of(lo: U32, rc: U32) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Vl.Node.header.of(lo, rc), Lo.Lower.w64(32))
    == Lo.Lower.w64(rc) : Word(64n)}:
  match lo rc:
    case U32{lw} U32{rw}:
      RcP.shr32_cat(lw, rw)

# `hdr >> 32 == w64(rc)` for EVERY `Node.header(rc, kind, flags, arity)`!
def RcP.shr32_node_header(rc: U32, kind: Vl.NodeKind, flags: U32, arity: U32) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Vl.Node.header(rc, kind, flags, arity), Lo.Lower.w64(32))
    == Lo.Lower.w64(rc) : Word(64n)}:
  RcP.shr32_node_header.of(U32.or(U32.or(U32.shln(Vl.NodeKind.code(kind), 24n), U32.shln(flags, 16n)), arity), rc)

# `load32(tup_hdr) >> 24 == 0 == NodeKind.code(tup)` for EVERY `rc: U32` and `q: Bk.Quan`!
def RcP.shr24_tup_lo(rc: U32, q: Bk.Quan) ->
  {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{},
     Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2))),
     Lo.Lower.w64(24))
    == Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{})) : Word(64n)}:
  match rc q:
    case U32{rw} Bk.Quan.Q0{}:
      +lo = {U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.tup{}), 24n), U32.shln(LP.LP.tup_flags(Bk.Quan.Q0{}), 16n)), 2) : U32}
      %Equal.sym(Word(32n), Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, LP.LP.u32_word(lo), rw)), LP.LP.u32_word(lo),
        LP.LP.low_cat(32n, 32n, LP.LP.u32_word(lo), rw)) :
        {Sm.Sem.shr_n(24n, Sd.Word.pad(32n, 32n, _)) == Word.zero(64n) : Word(64n)}
      {==}
    case U32{rw} Bk.Quan.Q1{}:
      +lo = {U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.tup{}), 24n), U32.shln(LP.LP.tup_flags(Bk.Quan.Q1{}), 16n)), 2) : U32}
      %Equal.sym(Word(32n), Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, LP.LP.u32_word(lo), rw)), LP.LP.u32_word(lo),
        LP.LP.low_cat(32n, 32n, LP.LP.u32_word(lo), rw)) :
        {Sm.Sem.shr_n(24n, Sd.Word.pad(32n, 32n, _)) == Word.zero(64n) : Word(64n)}
      {==}
    case U32{rw} Bk.Quan.Q2{}:
      +lo = {U32.or(U32.or(U32.shln(Vl.NodeKind.code(Vl.NodeKind.tup{}), 24n), U32.shln(LP.LP.tup_flags(Bk.Quan.Q2{}), 16n)), 2) : U32}
      %Equal.sym(Word(32n), Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, LP.LP.u32_word(lo), rw)), LP.LP.u32_word(lo),
        LP.LP.low_cat(32n, 32n, LP.LP.u32_word(lo), rw)) :
        {Sm.Sem.shr_n(24n, Sd.Word.pad(32n, 32n, _)) == Word.zero(64n) : Word(64n)}
      {==}

def RcP.sub_cat_zero(n: Nat, +m: Nat, a: Word(n), b: Word(m), d: Word(m)) ->
  {Word.adc(Nat.add(n, m), Sd.Word.cat(n, m, a, b), Sd.Word.cat(n, m, Word.zero(n), d), True{}, True{})
    == Sd.Word.cat(n, m, a, Word.adc(m, b, d, True{}, True{})) : Word(Nat.add(n, m))}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{False{}, r},
        Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, t, b), Sd.Word.cat(p, m, Word.zero(p), d), True{}, True{}),
        Sd.Word.cat(p, m, t, Word.adc(m, b, d, True{}, True{})),
        RcP.sub_cat_zero(p, m, t, b, d))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{True{}, r},
        Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, t, b), Sd.Word.cat(p, m, Word.zero(p), d), True{}, True{}),
        Sd.Word.cat(p, m, t, Word.adc(m, b, d, True{}, True{})),
        RcP.sub_cat_zero(p, m, t, b, d))

def RcP.sub_one_hi_cat(lw: Word(32n), rw: Word(32n)) ->
  {Word.sub(64n, Sd.Word.cat(32n, 32n, lw, rw), Rt.Rt.u64(0, 1))
    == Sd.Word.cat(32n, 32n, lw, Word.sub(32n, rw, Word.inc(32n, Word.zero(32n)))) : Word(64n)}:
  RcP.sub_cat_zero(32n, 32n, lw, rw, Word.inc(32n, Word.zero(32n)))

# Extended value representation relation: identical to `LP.ValRel`, except
# `Tup` cells may have ANY `rc: U32` (0 = static/immortal, 1 = unique, >= 2 = shared).
def RcP.ValRel(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v64: Word(64n), t: Bk.Term) -> Data:
  match t:
    case Bk.Term.Lab{k}:
      LP.LP.Exists2(U32, id =>
        LP.LP.And2({Lo.Lower.lookup_name(labs, k) == Some{id} : Maybe<&2, U32>},
                   {v64 == Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) : Word(64n)}))
    case Bk.Term.Rfl{}:
      {v64 == Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()) : Word(64n)}
    case Bk.Term.Tup{q, +a, +b}:
      LP.LP.Exists2(U32, rc =>
        LP.LP.And2({Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, v64) == False{} : Bool},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
        LP.LP.And2(RcP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), a),
                   RcP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), b))))))
    case _:
      Empty

# Embedding: every `LP.ValRel` (dynamic `rc >= 1`) satisfies `RcP.ValRel`.
def RcP.lp_to_rc_val_rel(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  rel: LP.LP.ValRel(labs, mem, v64, t)
) -> RcP.ValRel(labs, mem, v64, t):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{_, a, b}:
      (+rc, (_, (hal, (hnn, (hhdr, (ra, rb)))))) = rel
      (rc, (hal, (hnn, (hhdr,
        (RcP.lp_to_rc_val_rel(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), ra),
         RcP.lp_to_rc_val_rel(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), rb))))))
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

def RcP.rc_val_rel_is_data(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  rel: RcP.ValRel(labs, mem, v64, t)
) -> {El.Term.is_data(t) == True{} : Bool}:
  match t:
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Tup{q, +a, +b}:
      (_, (_, (_, (_, (ra, rb))))) = rel
      +ha = RcP.rc_val_rel_is_data(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), ra)
      +hb = RcP.rc_val_rel_is_data(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), rb)
      %Equal.sym(Bool, El.Term.is_data(a), True{}, ha) :
        {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Term.is_data(b)) == True{} : Bool}
      %Equal.sym(Bool, El.Term.is_data(b), True{}, hb) :
        {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), True{}), _) == True{} : Bool}
      %Equal.sym(Bool, Bool.or(Bool.not(El.Quan.live(q)), True{}), True{}, LP.LP.bool_or_t(Bool.not(El.Quan.live(q)))) :
        {Bool.and(_, True{}) == True{} : Bool}
      {==}
    case Bk.Term.Var{_}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Ref{_}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Ann{_, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Let{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Typ{_}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Min{_, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.All{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Lam{_, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.App{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Sig{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Prj{_}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Enu{_}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Mat{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Efq{}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Eql{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)
    case Bk.Term.Rwt{_, _, _}: Empty.absurd({False{} == True{} : Bool}, rel)

def RcP.rc_val_rel_nonzero(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  rel: RcP.ValRel(labs, mem, v64, t)
) -> {Sd.Word.is_zero(64n, v64) == False{} : Bool}:
  match t:
    case Bk.Term.Lab{name}:
      BSp.BSp.val_rel_nonzero(labs, mem, Bk.Term.Lab{name}, v64, rel)
    case Bk.Term.Rfl{}:
      %Equal.sym(Word(64n), v64, Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()), rel) :
        {Sd.Word.is_zero(64n, _) == False{} : Bool}
      {==}
    case Bk.Term.Tup{_, _, _}:
      (_, (_, (hnn, _))) = rel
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

# Bounded `RcP.ValRelBound`: every heap Tup cell has `addr + 24 <= bound` (so
# both immortal page-0 nodes `< 65536` and dynamic heap nodes `< hp` satisfy
# memory frame invariance under `BSp.MemAgreeBelow(m2, m1, bound)`!).
def RcP.ValRelBound(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v64: Word(64n), t: Bk.Term, +bound: Nat
) -> Data:
  match t:
    case Bk.Term.Lab{k}:
      LP.LP.Exists2(U32, id =>
        LP.LP.And2({Lo.Lower.lookup_name(labs, k) == Some{id} : Maybe<&2, U32>},
                   {v64 == Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) : Word(64n)}))
    case Bk.Term.Rfl{}:
      {v64 == Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()) : Word(64n)}
    case Bk.Term.Tup{q, +a, +b}:
      LP.LP.Exists2(U32, rc =>
        LP.LP.And2({Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, v64) == False{} : Bool},
        LP.LP.And2({Nat.is_lt(Nat.add(Sm.Sem.addr32(v64, 0), 24n), 1n+bound) == True{} : Bool},
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
        LP.LP.And2(RcP.ValRelBound(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), a, bound),
                   RcP.ValRelBound(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), b, bound)))))))
    case _:
      Empty

def RcP.val_rel_bound_to_rc(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n), +bound: Nat,
  rel: RcP.ValRelBound(labs, mem, v64, t, bound)
) -> RcP.ValRel(labs, mem, v64, t):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{_, a, b}:
      (+rc, (hal, (hnn, (_, (hhdr, (ra, rb)))))) = rel
      (rc, (hal, (hnn, (hhdr,
        (RcP.val_rel_bound_to_rc(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), bound, ra),
         RcP.val_rel_bound_to_rc(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), bound, rb))))))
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

def RcP.val_rel_bound_weaken(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  +b1: Nat, +b2: Nat, +hle: {Nat.is_lt(b1, 1n+b2) == True{} : Bool},
  rel: RcP.ValRelBound(labs, mem, v64, t, b1)
) -> RcP.ValRelBound(labs, mem, v64, t, b2):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{_, a, b}:
      (+rc, (hal, (hnn, (hfit, (hhdr, (ra, rb)))))) = rel
      (rc, (hal, (hnn, (BSp.BSp.nat_le_trans(Nat.add(Sm.Sem.addr32(v64, 0), 24n), b1, b2, hfit, hle), (hhdr,
        (RcP.val_rel_bound_weaken(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), b1, b2, hle, ra),
         RcP.val_rel_bound_weaken(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), b1, b2, hle, rb)))))))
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

def RcP.add_8_le_24(+p: Nat, +b: Nat, h: {Nat.is_lt(Nat.add(p, 24n), 1n+b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(p, 8n), 1n+b) == True{} : Bool}:
  BSp.BSp.nat_le_trans(Nat.add(p, 8n), Nat.add(p, 24n), b,
    (%LP.LP.nat_add_succ_r(p, 24n) : {Nat.is_lt(Nat.add(p, 8n), _) == True{} : Bool};
     BSp.BSp.nat_lt_add_l(p, 8n, 25n, {==})), h)

def RcP.add_16_le_24(+p: Nat, +b: Nat, h: {Nat.is_lt(Nat.add(p, 24n), 1n+b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(Nat.add(p, 8n), 8n), 1n+b) == True{} : Bool}:
  +e16 = BSp.BSp.nat_add_assoc(p, 8n, 8n)
  %Equal.sym(Nat, Nat.add(Nat.add(p, 8n), 8n), Nat.add(p, 16n), e16) : {Nat.is_lt(_, 1n+b) == True{} : Bool}
  BSp.BSp.nat_le_trans(Nat.add(p, 16n), Nat.add(p, 24n), b,
    (%LP.LP.nat_add_succ_r(p, 24n) : {Nat.is_lt(Nat.add(p, 16n), _) == True{} : Bool};
     BSp.BSp.nat_lt_add_l(p, 16n, 25n, {==})), h)

def RcP.add_24_eq(p: Nat) -> {Nat.add(Nat.add(p, 16n), 8n) == Nat.add(p, 24n) : Nat}:
  BSp.BSp.nat_add_assoc(p, 16n, 8n)

def RcP.val_rel_bound_frame_below(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  t: Bk.Term, +v64: Word(64n), +bound: Nat,
  +hag: BSp.BSp.MemAgreeBelow(m2, m1, bound),
  rel: RcP.ValRelBound(labs, m1, v64, t, bound)
) -> RcP.ValRelBound(labs, m2, v64, t, bound):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{q, +a, +b}:
      (+rc, (hal, (hnn, (+hfit, (hhdr, (ra, rb)))))) = rel
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, v64))
      +ha0 = LP.LP.addr32_zero(v64)
      +hfit0 : {Nat.is_lt(Nat.add(p0, 24n), 1n+bound) == True{} : Bool} =
        (%ha0 : {Nat.is_lt(Nat.add(_, 24n), 1n+bound) == True{} : Bool}; hfit)
      +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 0)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 0)),
        Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2),
        BSp.BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 0), bound, hag,
          (%Equal.sym(Nat, Sm.Sem.addr32(v64, 0), p0, ha0) : {Nat.is_lt(Nat.add(_, 8n), 1n+bound) == True{} : Bool};
           RcP.add_8_le_24(p0, bound, hfit0))),
        hhdr)
      +hld8 = BSp.BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 8), bound, hag,
        RcP.add_16_le_24(p0, bound, hfit0))
      +hld16 = BSp.BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 16), bound, hag,
        (%Equal.sym(Nat, Nat.add(Nat.add(p0, 16n), 8n), Nat.add(p0, 24n), RcP.add_24_eq(p0)) :
          {Nat.is_lt(_, 1n+bound) == True{} : Bool}; hfit0))
      +ra2 = RcP.val_rel_bound_frame_below(labs, m1, m2, a, Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 8)), bound, hag, ra)
      +rb2 = RcP.val_rel_bound_frame_below(labs, m1, m2, b, Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 16)), bound, hag, rb)
      (rc, (hal, (hnn, (hfit, (hld0,
        ((%Equal.sym(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 8)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 8)), hld8) :
           RcP.ValRelBound(labs, m2, _, a, bound); ra2),
         (%Equal.sym(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 16)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 16)), hld16) :
           RcP.ValRelBound(labs, m2, _, b, bound); rb2)))))))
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

# Functionality of `RcP.ValRel` on `Program.bit` and `Program.word(n, _)`:
# if the same heap pointer represents two words `w1` and `w2`, then `w1 == w2`!
def RcP.val_rel_lab_eq(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v: Word(64n),
  +nm: List<&2, Word(8n)>, +id: U32,
  hl: {Lo.Lower.lookup_name(labs, nm) == Some{id} : Maybe<&2, U32>},
  hrel: RcP.ValRel(labs, mem, v, Bk.Term.Lab{nm})
) -> {v == Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) : Word(64n)}:
  BSp.BSp.val_rel_lab_eq(labs, mem, v, nm, id, hl, hrel)

def RcP.val_rel_bit_det(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v: Word(64n),
  +hl_f: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  +hl_t: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  b1: Bool, b2: Bool,
  r1: RcP.ValRel(labs, mem, v, Pg.Program.bit(b1)),
  r2: RcP.ValRel(labs, mem, v, Pg.Program.bit(b2))
) -> {b1 == b2 : Bool}:
  match b1 b2:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}:
      (_, (_, (_, (_, (rf, _))))) = r1
      (_, (_, (_, (_, (rt, _))))) = r2
      +ef = RcP.val_rel_lab_eq(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 8)), Pg.Program.name.false(), Lo.Lower.lab.false(), hl_f, rf)
      +et = RcP.val_rel_lab_eq(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 8)), Pg.Program.name.true(), Lo.Lower.lab.true(), hl_t, rt)
      +ebad = Equal.trans(Word(64n), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()),
        Sm.Sem.load64(mem, Sm.Sem.addr32(v, 8)), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.true()), Vl.Val.tag.lab()),
        Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(v, 8)), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()), ef), et)
      LP.LP.tf({False{} == True{} : Bool},
        Equal.cong(Word(64n), Bool, w => Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()))),
          Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()),
          Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.true()), Vl.Val.tag.lab()), ebad))
    case True{} False{}:
      (_, (_, (_, (_, (rt, _))))) = r1
      (_, (_, (_, (_, (rf, _))))) = r2
      +ef = RcP.val_rel_lab_eq(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 8)), Pg.Program.name.false(), Lo.Lower.lab.false(), hl_f, rf)
      +et = RcP.val_rel_lab_eq(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 8)), Pg.Program.name.true(), Lo.Lower.lab.true(), hl_t, rt)
      +ebad = Equal.trans(Word(64n), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()),
        Sm.Sem.load64(mem, Sm.Sem.addr32(v, 8)), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.true()), Vl.Val.tag.lab()),
        Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(v, 8)), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()), ef), et)
      LP.LP.tf({True{} == False{} : Bool},
        Equal.cong(Word(64n), Bool, w => Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()))),
          Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()),
          Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.true()), Vl.Val.tag.lab()), ebad))

def RcP.val_rel_word_det(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +hl_f: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  +hl_t: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  n: Nat, +v: Word(64n), w1: Word(n), w2: Word(n),
  r1: RcP.ValRel(labs, mem, v, Pg.Program.word(n, w1)),
  r2: RcP.ValRel(labs, mem, v, Pg.Program.word(n, w2))
) -> {w1 == w2 : Word(n)}:
  match n w1 w2:
    case 0n WNil{} WNil{}: {==}
    case 1n+p WCon{+b1, +t1} WCon{+b2, +t2}:
      (_, (_, (_, (_, (_, (_, (_, (_, (_, (rbit1, (_, (_, (_, (_, (rt1, _))))))))))))))) = r1
      (_, (_, (_, (_, (_, (_, (_, (_, (_, (rbit2, (_, (_, (_, (_, (rt2, _))))))))))))))) = r2
      +fs1 = Sm.Sem.load64(mem, Sm.Sem.addr32(v, 16))
      +fs2 = Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16))
      +hb = RcP.val_rel_bit_det(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 8)), hl_f, hl_t, b1, b2, rbit1, rbit2)
      +ht = RcP.val_rel_word_det(labs, mem, hl_f, hl_t, p, Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 8)), t1, t2, rt1, rt2)
      %Equal.sym(Bool, b1, b2, hb) : {WCon{_, t1} == WCon{b2, t2} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), t => WCon{b2, t}, t1, t2, ht)

# ==============================================================================
# 1. Live-Heap-Bytes & `RcP.HeapRC` Invariant (Next to `LP.ValRel`)
# ==============================================================================

# Unconsumed reuse-token invariant: either 0 (no pending shell), or an 8-byte
# aligned non-null unique (`rc == 1`) arity-2 Tup shell pointer.
def RcP.ReuseToken(+mem: List<&2, Word(8n)>, +reuse_v: Word(64n)) -> Data:
  BSp.BSp.Or2<
    {reuse_v == Word.zero(64n) : Word(64n)},
    LP.LP.Exists2(Bk.Quan, q =>
      LP.LP.And2({Sd.Word.low(3n, 61n, reuse_v) == Word.zero(3n) : Word(3n)},
      LP.LP.And2({Sd.Word.is_zero(64n, reuse_v) == False{} : Bool},
                 {Sm.Sem.load64(mem, Sm.Sem.addr32(reuse_v, 0)) == Vl.Node.header(1, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)})))>

# Live-heap-bytes / RC invariant next to `LP.ValRel`:
#   - `mem[72..80]` holds the `free_list[2]` head pointer `fl2_head`
#   - `reuse_v` satisfies `RcP.ReuseToken(mem, reuse_v)`
#   - `live_bytes` accounts for all live heap bytes (at least 24 B whenever a
#     unique reuse shell is currently held in `reuse_v != 0`).
def RcP.HeapRC(+mem: List<&2, Word(8n)>, +live_bytes: Nat, +fl2_head: Word(64n), +reuse_v: Word(64n)) -> Data:
  LP.LP.And2({Sm.Sem.load64(mem, 72n) == fl2_head : Word(64n)},
  LP.LP.And2(RcP.ReuseToken(mem, reuse_v),
             LP.LP.When(Sm.Sem.is_nonzero(reuse_v), {Nat.is_le(24n, live_bytes) == True{} : Bool})))

def RcP.heap_rc_empty(+mem: List<&2, Word(8n)>, +live_bytes: Nat, +fl2_head: Word(64n),
  hfl: {Sm.Sem.load64(mem, 72n) == fl2_head : Word(64n)}
) -> RcP.HeapRC(mem, live_bytes, fl2_head, Word.zero(64n)):
  (hfl, (BSp.BSp.Or2.inl{{==}}, Unit{}))

# Oracle witness linking `on_call(Em.Emit.fn.rt_dec(), [v], mem)` directly to
# `Sm.Sem.exec(~sub, fuel, Rt.bir.rt_dec_body(), RtDP.init_regs(v), mem)`.
def RcP.rt_dec_step_to_call(st: Sm.Bir.Step) -> Sm.Bir.Step:
  match st:
    case Sm.Bir.Step.cont{_, m}: Sm.Bir.Step.ret{Word.zero(64n), m}
    case Sm.Bir.Step.ret{_, m}: Sm.Bir.Step.ret{Word.zero(64n), m}
    case Sm.Bir.Step.halt{c, m}: Sm.Bir.Step.halt{c, m}
    case Sm.Bir.Step.trap{}: Sm.Bir.Step.trap{}
    case Sm.Bir.Step.not_done{}: Sm.Bir.Step.not_done{}

def RcP.rt_dec_call_immortal(
  ~sub_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +v: Word(64n), +mem: List<&2, Word(8n)>, +hdr: Word(64n),
  hptr: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Rt.Rt.bir.is_ptr(0n), RtDP.RtDP.init_regs(v), mem)) == True{} : Bool},
  hhdr: {Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)) == hdr : Word(64n)},
  hrc0: {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Rt.Rt.u64(32, 0)) == Word.zero(64n) : Word(64n)}
) -> {RcP.rt_dec_step_to_call(Sm.Sem.exec(~sub_call, 7n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(v), mem))
      == Sm.Bir.Step.ret{Word.zero(64n), mem} : Sm.Bir.Step}:
  Equal.cong(Sm.Bir.Step, Sm.Bir.Step, s => RcP.rt_dec_step_to_call(s),
    Sm.Sem.exec(~sub_call, 7n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(v), mem),
    Sm.Bir.Step.cont{RtDP.RtDP.after_hdr_regs(v, hdr, Word.zero(64n)), mem},
    RtDP.RtDP.rt_dec_immortal(~sub_call, ef, v, mem, hdr, hptr, hhdr, hrc0))

def RcP.rt_dec_call_shared(
  ~sub_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +v: Word(64n), +mem: List<&2, Word(8n)>, +hdr: Word(64n), +rc: Word(64n),
  hptr: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Rt.Rt.bir.is_ptr(0n), RtDP.RtDP.init_regs(v), mem)) == True{} : Bool},
  hhdr: {Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)) == hdr : Word(64n)},
  hrc: {Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Rt.Rt.u64(32, 0)) == rc : Word(64n)},
  hne1: {Cmp.is_eq(Word.cmp(64n, rc, Rt.Rt.u64(1, 0))) == False{} : Bool},
  hne0: {Cmp.is_eq(Word.cmp(64n, rc, Word.zero(64n))) == False{} : Bool}
) -> {RcP.rt_dec_step_to_call(Sm.Sem.exec(~sub_call, 7n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(v), mem))
      == Sm.Bir.Step.ret{Word.zero(64n), Sm.Sem.store64(mem, Sm.Sem.addr32(v, 0), Word.sub(64n, hdr, Rt.Rt.u64(0, 1)))} : Sm.Bir.Step}:
  Equal.cong(Sm.Bir.Step, Sm.Bir.Step, s => RcP.rt_dec_step_to_call(s),
    Sm.Sem.exec(~sub_call, 7n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(v), mem),
    Sm.Bir.Step.cont{RtDP.RtDP.after_hdr_regs(v, hdr, rc), Sm.Sem.store64(mem, Sm.Sem.addr32(v, 0), Word.sub(64n, hdr, Rt.Rt.u64(0, 1)))},
    RtDP.RtDP.rt_dec_shared(~sub_call, ef, v, mem, hdr, rc, hptr, hhdr, hrc, hne1, hne0))

# Direct Wasm 3.0 `FuncCallOk` lifting for `rt_dec` preserving `RcP.HeapRC`!
def RcP.heap_rc_rt_dec_wasm(
  +fuel: Nat, +fx: Ex.Wasm.Fixed, +tables: List<&2, Ex.Wasm.Tab>,
  +min_pages: Word(64n), +max: Maybe<&2, Word(64n)>,
  +v: Word(64n), +mem: List<&2, Word(8n)>, +s0: Ex.Wasm.Store,
  +live_bytes: Nat, +fl2_head: Word(64n), +reuse_v: Word(64n),
  +hrc: RcP.HeapRC(mem, live_bytes, fl2_head, reuse_v),
  +hs0: CSim.CSim.StoreOk<s0, mem, min_pages, max, tables>,
  +hfn: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), 4) ==
         Some{Sx.Wasm.Func{3, WEP.WEP.spec_locals(8n),
           Sim.Sim.cat(Sx.Wasm.Instr, WEP.WEP.spec_stmt(Rt.Rt.bir.rt_dec_body()),
             [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])}} : Maybe<&2, Sx.Wasm.Func>},
  +hty: {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), 3) ==
         Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}]}}
           : Maybe<&2, Sx.Wasm.Functype>},
  +hok: {CSim.CSim.stmt_ok(~CSim.CSim.no_call_oracle, ~CSim.CSim.no_ref_oracle, fuel,
           Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(v), mem, min_pages) == True{} : Bool}
) ->
  CSim.CSim.FuncCallOk<fx, tables, min_pages, max, 4, [v], s0,
    Sm.Sem.exec(~CSim.CSim.no_call_oracle, fuel, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(v), mem)> &
  RcP.HeapRC(mem, live_bytes, fl2_head, reuse_v):
  (RtDP.RtDP.rt_dec_wasm_callee(fuel, fx, tables, min_pages, max, v, mem, s0, hs0, hfn, hty, hok), hrc)

# ==============================================================================
# 2. `Rc.emit_prj_setup` Soundness on ALL Paths (Unique / Shared / Immortal / Invalid)
# ==============================================================================

def RcP.prj_is_ptr_true(
  +sr: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  halign: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, sr)) == Word.zero(3n) : Word(3n)},
  hnn: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, sr)) == False{} : Bool}
) ->
  {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(
     Ir.Bir.Expr.op{Ir.Bir.Op.and{},
       Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
       Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}},
     regs, mem)) == True{} : Bool}:
  +v = Sm.Sem.reg_get(regs, sr)
  +ha7 = LP.LP.word_and_7_zero(v, halign)
  +hnot0 = LP.LP.word_cmp_ne_false(64n, v, Word.zero(64n),
    heq => LP.LP.ft_empty(Equal.trans(Bool, False{}, Sd.Word.is_zero(64n, v), True{},
      Equal.sym(Bool, Sd.Word.is_zero(64n, v), False{}, hnn),
      (%Equal.sym(Word(64n), v, Word.zero(64n), heq) : {Sd.Word.is_zero(64n, _) == True{} : Bool}; {==}))))
  Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))),
    Sm.Sem.is_nonzero(Word.and(64n, Ir.Bir.u64(1, 0), Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))),
    True{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w)),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))))))),
      Word.and(64n, v, Ir.Bir.u64(7, 0)), Word.zero(64n), ha7),
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Word.and(64n, Ir.Bir.u64(1, 0), Sm.Sem.w64_bool(Bool.not(b)))),
      Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n))), False{}, hnot0))

def RcP.prj_is_tup_true(
  +sr: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +rc: U32, +q: Bk.Quan,
  hhdr: {Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)}
) ->
  {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(
     Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
       Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{sr}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(24)}},
       Ir.Bir.Expr.const64{Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{}))}},
     regs, mem)) == True{} : Bool}:
  +v = Sm.Sem.reg_get(regs, sr)
  +hld32 = Equal.trans(Word(64n),
    Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)))),
    Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2))),
    LP.LP.load32_from_load64(mem, Sm.Sem.addr32(v, 0)),
    Equal.cong(Word(64n), Word(64n), w => Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, w)),
      Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)),
      Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2), hhdr))
  +hshr = Equal.trans(Word(64n),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lo.Lower.w64(24)),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2))), Lo.Lower.w64(24)),
    Word.zero(64n),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, w, Lo.Lower.w64(24)),
      Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)),
      Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2))), hld32),
    RcP.shr24_tup_lo(rc, q))
  Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Word.zero(64n))))),
    Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lo.Lower.w64(24)),
    Word.zero(64n), hshr)

# Disjoint register layout for `Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r)`
def RcP.PrjRegsOk(+sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat) -> Data:
  LP.LP.And2({Nat.is_eq(ra, sr) == False{} : Bool},
  LP.LP.And2({Nat.is_eq(rb, sr) == False{} : Bool},
  LP.LP.And2({Nat.is_eq(rb, ra) == False{} : Bool},
  LP.LP.And2({Nat.is_eq(hdr_r, sr) == False{} : Bool},
  LP.LP.And2({Nat.is_eq(hdr_r, ra) == False{} : Bool},
  LP.LP.And2({Nat.is_eq(hdr_r, rb) == False{} : Bool},
  LP.LP.And2({Nat.is_eq(reuse_r, ra) == False{} : Bool},
  LP.LP.And2({Nat.is_eq(reuse_r, rb) == False{} : Bool},
  LP.LP.And2({Nat.is_eq(tmp_r, sr) == False{} : Bool},
  LP.LP.And2({Nat.is_eq(tmp_r, ra) == False{} : Bool},
  LP.LP.And2({Nat.is_eq(tmp_r, rb) == False{} : Bool},
             {Nat.is_eq(reuse_r, sr) == False{} : Bool})))))))))))

# Theorem 2.1: `Rc.emit_prj_setup` — UNIQUE path (`rc == 1`):
# Extracts `(ra, rb)`, sets `reuse_r = sr`, makes ZERO `rt_inc`/`rt_dec` calls
# (for ANY `on_call`), leaves `mem` completely unchanged, preserves `LP.ValRel`
# AND `RcP.ValRel` on `(ra, rb)`, and updates `RcP.HeapRC` with `reuse_v = sr`!
def RcP.emit_prj_setup_unique(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +live_bytes: Nat, +fl2_head: Word(64n),
  +hdj: RcP.PrjRegsOk(sr, ra, rb, reuse_r, hdr_r, tmp_r),
  +halign: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, sr)) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, sr)) == False{} : Bool},
  +hhdr: {Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0)) == Vl.Node.header(1, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
  +hrela: LP.LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 8)), a),
  +hrelb: LP.LP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 16)), b),
  +hfl: {Sm.Sem.load64(mem, 72n) == fl2_head : Word(64n)},
  +hlive24: {Nat.is_le(24n, live_bytes) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, ra) == Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 8)) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, rb) == Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 16)) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, reuse_r) == Sm.Sem.reg_get(regs, sr) : Word(64n)},
    LP.LP.And2(LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, ra), a),
    LP.LP.And2(LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, rb), b),
               RcP.HeapRC(mem, live_bytes, fl2_head, Sm.Sem.reg_get(regs_f, reuse_r))))))))):
  (hne_ra_sr, (hne_rb_sr, (hne_rb_ra, (hne_h_sr, (hne_h_ra, (hne_h_rb, (hne_rr_ra, (hne_rr_rb, (_, (_, (_, _))))))))))) = hdj
  +p = Sm.Sem.reg_get(regs, sr)
  +va = Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8))
  +vb = Sm.Sem.load64(mem, Sm.Sem.addr32(p, 16))
  +hdr = Vl.Node.header(1, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2)
  +r1 = Sm.Sem.reg_set(regs, ra, va)
  +r2 = Sm.Sem.reg_set(r1, rb, vb)
  +r3 = Sm.Sem.reg_set(r2, hdr_r, hdr)
  +r4 = Sm.Sem.reg_set(r3, reuse_r, p)
  +hsr1 = Bp.BirP.reg_get_set_other(regs, ra, sr, va)(hne_ra_sr)
  +hsr2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, sr), Sm.Sem.reg_get(r1, sr), p,
    Bp.BirP.reg_get_set_other(r1, rb, sr, vb)(hne_rb_sr), hsr1)
  +hsr3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, sr), Sm.Sem.reg_get(r2, sr), p,
    Bp.BirP.reg_get_set_other(r2, hdr_r, sr, hdr)(hne_h_sr), hsr2)
  +hhdr3 = Bp.BirP.reg_get_set_same(r2, hdr_r, hdr)
  +hcond_rc1 : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, r3, mem)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r3, hdr_r), hdr, hhdr3) :
      {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, _, Lo.Lower.w64(32)), Lo.Lower.w64(1))))) == True{} : Bool};
     %Equal.sym(Word(64n), Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Lo.Lower.w64(32)), Lo.Lower.w64(1),
       RcP.shr32_node_header(1, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2)) :
      {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, _, Lo.Lower.w64(1))))) == True{} : Bool};
     {==})
  +e1 = BSp.BSp.exec_to_set(~on_call, ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}, regs, mem)
  +e2 = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(r1, sr), p, hsr1) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}}, r1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, rb, _), mem});
    BSp.BSp.exec_to_set(~on_call, rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}, r1, mem)) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}}, r1, mem, Sm.Bir.Step.cont{r2, mem})}
  +hld_hdr2 = Equal.trans(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(r2, sr), 0)),
    Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)), hdr,
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 0)), Sm.Sem.reg_get(r2, sr), p, hsr2), hhdr)
  +e3 = {(%hld_hdr2 :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, r2, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(r2, hdr_r, _), mem});
    BSp.BSp.exec_to_set(~on_call, hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}, r2, mem)) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, r2, mem, Sm.Bir.Step.cont{r3, mem})}
  +e4_set = {(%hsr3 :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}}, r3, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(r3, reuse_r, _), mem});
    BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.get{sr}, r3, mem)) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}}, r3, mem, Sm.Bir.Step.cont{r4, mem})}
  +s_else = Ir.Bir.do([
    Rc.Rc.emit_inc(ra, tmp_r),
    Rc.Rc.emit_inc(rb, tmp_r),
    Rc.Rc.emit_dec(sr, tmp_r),
    Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])
  +s_if_rc = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
    Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}}, s_else} : Ir.Bir.Stmt}
  +e4 = BSp.BSp.exec_to_if_true(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
    Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}}, s_else, r3, mem, Sm.Bir.Step.cont{r4, mem}, hcond_rc1, e4_set)
  +e_body = BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, s_if_rc}},
    regs, mem, r1, mem, Sm.Bir.Step.cont{r4, mem}, {==}, e1,
    BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, s_if_rc},
      r1, mem, r2, mem, Sm.Bir.Step.cont{r4, mem}, {==}, e2,
      BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, s_if_rc,
        r2, mem, r3, mem, Sm.Bir.Step.cont{r4, mem}, {==}, e3, e4)))
  +is_ptr_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}} : Ir.Bir.Expr}
  +is_tup_e = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{sr}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(24)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{}))}} : Ir.Bir.Expr}
  +s_body = Ir.Bir.do([
    Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
    Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}},
    Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
    s_if_rc
  ])
  +e_all = BSp.BSp.exec_to_if_true(~on_call, is_ptr_e,
    Ir.Bir.Stmt.if{is_tup_e, s_body, Ir.Bir.Stmt.halt{2}}, Ir.Bir.Stmt.halt{2},
    regs, mem, Sm.Bir.Step.cont{r4, mem}, RcP.prj_is_ptr_true(sr, regs, mem, halign, hnn),
    BSp.BSp.exec_to_if_true(~on_call, is_tup_e, s_body, Ir.Bir.Stmt.halt{2},
      regs, mem, Sm.Bir.Step.cont{r4, mem}, RcP.prj_is_tup_true(sr, regs, mem, 1, q, hhdr), e_body))
  +hra4 = Equal.trans(Word(64n), Sm.Sem.reg_get(r4, ra), Sm.Sem.reg_get(r3, ra), va,
    Bp.BirP.reg_get_set_other(r3, reuse_r, ra, p)(hne_rr_ra),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r3, ra), Sm.Sem.reg_get(r2, ra), va,
      Bp.BirP.reg_get_set_other(r2, hdr_r, ra, hdr)(hne_h_ra),
      Equal.trans(Word(64n), Sm.Sem.reg_get(r2, ra), Sm.Sem.reg_get(r1, ra), va,
        Bp.BirP.reg_get_set_other(r1, rb, ra, vb)(hne_rb_ra),
        Bp.BirP.reg_get_set_same(regs, ra, va))))
  +hrb4 = Equal.trans(Word(64n), Sm.Sem.reg_get(r4, rb), Sm.Sem.reg_get(r3, rb), vb,
    Bp.BirP.reg_get_set_other(r3, reuse_r, rb, p)(hne_rr_rb),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r3, rb), Sm.Sem.reg_get(r2, rb), vb,
      Bp.BirP.reg_get_set_other(r2, hdr_r, rb, hdr)(hne_h_rb),
      Bp.BirP.reg_get_set_same(r1, rb, vb)))
  +hrr4 = Bp.BirP.reg_get_set_same(r3, reuse_r, p)
  +hrela4 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(r4, ra), va, hra4) : LP.LP.ValRel(labs, mem, _, a); hrela) :
    LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(r4, ra), a)}
  +hrelb4 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(r4, rb), vb, hrb4) : LP.LP.ValRel(labs, mem, _, b); hrelb) :
    LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(r4, rb), b)}
  +hrc_out : RcP.HeapRC(mem, live_bytes, fl2_head, p) =
    (hfl, (BSp.BSp.Or2.inr{(q, (halign, (hnn, hhdr)))},
      (%Equal.sym(Bool, Sm.Sem.is_nonzero(p), True{},
         Equal.cong(Bool, Bool, x => Bool.not(x), Sd.Word.is_zero(64n, p), False{}, hnn)) :
        LP.LP.When(_, {Nat.is_le(24n, live_bytes) == True{} : Bool}); hlive24)))
  (r4, (e_all, (hra4, (hrb4, (hrr4, (hrela4, (hrelb4,
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r4, reuse_r), p, hrr4) : RcP.HeapRC(mem, live_bytes, fl2_head, _); hrc_out))))))))

# Theorem 2.2: `Rc.emit_prj_setup` — NON-UNIQUE path (BOTH Shared `rc > 1` AND Immortal `rc == 0`!):
# Whenever `rc != 1` (covering both shared `rc >= 2` and immortal `rc == 0`),
# `Rc.emit_prj_setup` calls `rt_inc(ra)`, `rt_inc(rb)`, `rt_dec(sr)`, and sets
# `reuse_r = 0` — mathematically proving a shared or immortal cell can NEVER be
# returned as a reuse token or overwritten in place!
def RcP.emit_prj_setup_non_unique(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +rc: U32, +q: Bk.Quan,
  +v_i1: Word(64n), +m1: List<&2, Word(8n)>,
  +v_i2: Word(64n), +m2: List<&2, Word(8n)>,
  +v_d: Word(64n), +m3: List<&2, Word(8n)>,
  +hdj: RcP.PrjRegsOk(sr, ra, rb, reuse_r, hdr_r, tmp_r),
  +halign: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, sr)) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, sr)) == False{} : Bool},
  +hhdr: {Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
  +hne1: {Cmp.is_eq(Word.cmp(64n, Lo.Lower.w64(rc), Lo.Lower.w64(1))) == False{} : Bool},
  hinc_a: {on_call(Em.Emit.fn.rt_inc(), [Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 8))], mem) == Sm.Bir.Step.ret{v_i1, m1} : Sm.Bir.Step},
  hinc_b: {on_call(Em.Emit.fn.rt_inc(), [Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 16))], m1) == Sm.Bir.Step.ret{v_i2, m2} : Sm.Bir.Step},
  hdec_s: {on_call(Em.Emit.fn.rt_dec(), [Sm.Sem.reg_get(regs, sr)], m2) == Sm.Bir.Step.ret{v_d, m3} : Sm.Bir.Step}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs_f, m3}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, ra) == Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 8)) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, rb) == Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 16)) : Word(64n)},
               {Sm.Sem.reg_get(regs_f, reuse_r) == Word.zero(64n) : Word(64n)})))):
  (hne_ra_sr, (hne_rb_sr, (hne_rb_ra, (hne_h_sr, (hne_h_ra, (hne_h_rb, (hne_rr_ra, (hne_rr_rb, (hne_t_sr, (hne_t_ra, (hne_t_rb, _))))))))))) = hdj
  +p = Sm.Sem.reg_get(regs, sr)
  +va = Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8))
  +vb = Sm.Sem.load64(mem, Sm.Sem.addr32(p, 16))
  +hdr = Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2)
  +r1 = Sm.Sem.reg_set(regs, ra, va)
  +r2 = Sm.Sem.reg_set(r1, rb, vb)
  +r3 = Sm.Sem.reg_set(r2, hdr_r, hdr)
  +r4 = Sm.Sem.reg_set(r3, tmp_r, v_i1)
  +r5 = Sm.Sem.reg_set(r4, tmp_r, v_i2)
  +r6 = Sm.Sem.reg_set(r5, tmp_r, v_d)
  +r7 = Sm.Sem.reg_set(r6, reuse_r, Word.zero(64n))
  +hsr1 = Bp.BirP.reg_get_set_other(regs, ra, sr, va)(hne_ra_sr)
  +hsr2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, sr), Sm.Sem.reg_get(r1, sr), p,
    Bp.BirP.reg_get_set_other(r1, rb, sr, vb)(hne_rb_sr), hsr1)
  +hsr3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, sr), Sm.Sem.reg_get(r2, sr), p,
    Bp.BirP.reg_get_set_other(r2, hdr_r, sr, hdr)(hne_h_sr), hsr2)
  +hra3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, ra), Sm.Sem.reg_get(r2, ra), va,
    Bp.BirP.reg_get_set_other(r2, hdr_r, ra, hdr)(hne_h_ra),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r2, ra), Sm.Sem.reg_get(r1, ra), va,
      Bp.BirP.reg_get_set_other(r1, rb, ra, vb)(hne_rb_ra),
      Bp.BirP.reg_get_set_same(regs, ra, va)))
  +hrb3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, rb), Sm.Sem.reg_get(r2, rb), vb,
    Bp.BirP.reg_get_set_other(r2, hdr_r, rb, hdr)(hne_h_rb),
    Bp.BirP.reg_get_set_same(r1, rb, vb))
  +hrb4 = Equal.trans(Word(64n), Sm.Sem.reg_get(r4, rb), Sm.Sem.reg_get(r3, rb), vb,
    Bp.BirP.reg_get_set_other(r3, tmp_r, rb, v_i1)(hne_t_rb), hrb3)
  +hsr5 = Equal.trans(Word(64n), Sm.Sem.reg_get(r5, sr), Sm.Sem.reg_get(r4, sr), p,
    Bp.BirP.reg_get_set_other(r4, tmp_r, sr, v_i2)(hne_t_sr),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r4, sr), Sm.Sem.reg_get(r3, sr), p,
      Bp.BirP.reg_get_set_other(r3, tmp_r, sr, v_i1)(hne_t_sr), hsr3))
  +hhdr3 = Bp.BirP.reg_get_set_same(r2, hdr_r, hdr)
  +hcond_ne1 : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, r3, mem)) == False{} : Bool} =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r3, hdr_r), hdr, hhdr3) :
      {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, _, Lo.Lower.w64(32)), Lo.Lower.w64(1))))) == False{} : Bool};
     %Equal.sym(Word(64n), Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, hdr, Lo.Lower.w64(32)), Lo.Lower.w64(rc),
       RcP.shr32_node_header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2)) :
      {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, _, Lo.Lower.w64(1))))) == False{} : Bool};
     Equal.cong(Bool, Bool, x => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(x)),
       Cmp.is_eq(Word.cmp(64n, Lo.Lower.w64(rc), Lo.Lower.w64(1))), False{}, hne1))
  +e1 = BSp.BSp.exec_to_set(~on_call, ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}, regs, mem)
  +e2 = {(%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(r1, sr), p, hsr1) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}}, r1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, rb, _), mem});
    BSp.BSp.exec_to_set(~on_call, rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}, r1, mem)) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}}, r1, mem, Sm.Bir.Step.cont{r2, mem})}
  +hld_hdr2 = Equal.trans(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(r2, sr), 0)),
    Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)), hdr,
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 0)), Sm.Sem.reg_get(r2, sr), p, hsr2), hhdr)
  +e3 = {(%hld_hdr2 :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, r2, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(r2, hdr_r, _), mem});
    BSp.BSp.exec_to_set(~on_call, hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}, r2, mem)) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, r2, mem, Sm.Bir.Step.cont{r3, mem})}
  +e_i1 = BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_inc(), [Ir.Bir.Expr.get{ra}], tmp_r, r3, mem, v_i1, m1,
    Equal.trans(Sm.Bir.Step, on_call(Em.Emit.fn.rt_inc(), [Sm.Sem.reg_get(r3, ra)], mem),
      on_call(Em.Emit.fn.rt_inc(), [va], mem), Sm.Bir.Step.ret{v_i1, m1},
      Equal.cong(Word(64n), Sm.Bir.Step, w => on_call(Em.Emit.fn.rt_inc(), [w], mem), Sm.Sem.reg_get(r3, ra), va, hra3), hinc_a))
  +e_i2 = BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_inc(), [Ir.Bir.Expr.get{rb}], tmp_r, r4, m1, v_i2, m2,
    Equal.trans(Sm.Bir.Step, on_call(Em.Emit.fn.rt_inc(), [Sm.Sem.reg_get(r4, rb)], m1),
      on_call(Em.Emit.fn.rt_inc(), [vb], m1), Sm.Bir.Step.ret{v_i2, m2},
      Equal.cong(Word(64n), Sm.Bir.Step, w => on_call(Em.Emit.fn.rt_inc(), [w], m1), Sm.Sem.reg_get(r4, rb), vb, hrb4), hinc_b))
  +e_d = BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_dec(), [Ir.Bir.Expr.get{sr}], tmp_r, r5, m2, v_d, m3,
    Equal.trans(Sm.Bir.Step, on_call(Em.Emit.fn.rt_dec(), [Sm.Sem.reg_get(r5, sr)], m2),
      on_call(Em.Emit.fn.rt_dec(), [p], m2), Sm.Bir.Step.ret{v_d, m3},
      Equal.cong(Word(64n), Sm.Bir.Step, w => on_call(Em.Emit.fn.rt_dec(), [w], m2), Sm.Sem.reg_get(r5, sr), p, hsr5), hdec_s))
  +e_clr = BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}, r6, m3)
  +s_else = Ir.Bir.do([
    Rc.Rc.emit_inc(ra, tmp_r),
    Rc.Rc.emit_inc(rb, tmp_r),
    Rc.Rc.emit_dec(sr, tmp_r),
    Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])
  +e_else = BSp.BSp.exec_to_seq(~on_call, Rc.Rc.emit_inc(ra, tmp_r),
    Ir.Bir.Stmt.seq{Rc.Rc.emit_inc(rb, tmp_r), Ir.Bir.Stmt.seq{Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}}},
    r3, mem, r4, m1, Sm.Bir.Step.cont{r7, m3}, {==}, e_i1,
    BSp.BSp.exec_to_seq(~on_call, Rc.Rc.emit_inc(rb, tmp_r),
      Ir.Bir.Stmt.seq{Rc.Rc.emit_dec(sr, tmp_r), Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}},
      r4, m1, r5, m2, Sm.Bir.Step.cont{r7, m3}, {==}, e_i2,
      BSp.BSp.exec_to_seq(~on_call, Rc.Rc.emit_dec(sr, tmp_r),
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}},
        r5, m2, r6, m3, Sm.Bir.Step.cont{r7, m3}, {==}, e_d, e_clr)))
  +s_if_rc = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
    Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}}, s_else} : Ir.Bir.Stmt}
  +e4 = BSp.BSp.exec_to_if_false(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
    Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}}, s_else, r3, mem, Sm.Bir.Step.cont{r7, m3}, hcond_ne1, e_else)
  +e_body = BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, s_if_rc}},
    regs, mem, r1, mem, Sm.Bir.Step.cont{r7, m3}, {==}, e1,
    BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, s_if_rc},
      r1, mem, r2, mem, Sm.Bir.Step.cont{r7, m3}, {==}, e2,
      BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}}, s_if_rc,
        r2, mem, r3, mem, Sm.Bir.Step.cont{r7, m3}, {==}, e3, e4)))
  +is_ptr_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}} : Ir.Bir.Expr}
  +is_tup_e = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{sr}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(24)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{}))}} : Ir.Bir.Expr}
  +s_body = Ir.Bir.do([
    Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
    Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}},
    Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
    s_if_rc
  ])
  +e_all = BSp.BSp.exec_to_if_true(~on_call, is_ptr_e,
    Ir.Bir.Stmt.if{is_tup_e, s_body, Ir.Bir.Stmt.halt{2}}, Ir.Bir.Stmt.halt{2},
    regs, mem, Sm.Bir.Step.cont{r7, m3}, RcP.prj_is_ptr_true(sr, regs, mem, halign, hnn),
    BSp.BSp.exec_to_if_true(~on_call, is_tup_e, s_body, Ir.Bir.Stmt.halt{2},
      regs, mem, Sm.Bir.Step.cont{r7, m3}, RcP.prj_is_tup_true(sr, regs, mem, rc, q, hhdr), e_body))
  +hra7 = Equal.trans(Word(64n), Sm.Sem.reg_get(r7, ra), Sm.Sem.reg_get(r6, ra), va,
    Bp.BirP.reg_get_set_other(r6, reuse_r, ra, Word.zero(64n))(hne_rr_ra),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r6, ra), Sm.Sem.reg_get(r5, ra), va,
      Bp.BirP.reg_get_set_other(r5, tmp_r, ra, v_d)(hne_t_ra),
      Equal.trans(Word(64n), Sm.Sem.reg_get(r5, ra), Sm.Sem.reg_get(r4, ra), va,
        Bp.BirP.reg_get_set_other(r4, tmp_r, ra, v_i2)(hne_t_ra),
        Equal.trans(Word(64n), Sm.Sem.reg_get(r4, ra), Sm.Sem.reg_get(r3, ra), va,
          Bp.BirP.reg_get_set_other(r3, tmp_r, ra, v_i1)(hne_t_ra), hra3))))
  +hrb7 = Equal.trans(Word(64n), Sm.Sem.reg_get(r7, rb), Sm.Sem.reg_get(r6, rb), vb,
    Bp.BirP.reg_get_set_other(r6, reuse_r, rb, Word.zero(64n))(hne_rr_rb),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r6, rb), Sm.Sem.reg_get(r5, rb), vb,
      Bp.BirP.reg_get_set_other(r5, tmp_r, rb, v_d)(hne_t_rb),
      Equal.trans(Word(64n), Sm.Sem.reg_get(r5, rb), Sm.Sem.reg_get(r4, rb), vb,
        Bp.BirP.reg_get_set_other(r4, tmp_r, rb, v_i2)(hne_t_rb), hrb4)))
  (r7, (e_all, (hra7, (hrb7, Bp.BirP.reg_get_set_same(r6, reuse_r, Word.zero(64n))))))

def RcP.dup_eq_w64(+a: Word(64n), +b: Word(64n), h: {a == b : Word(64n)}) ->
  {a == b : Word(64n)} & {a == b : Word(64n)}:
  %h : {a == _ : Word(64n)} & {a == _ : Word(64n)}
  ({==}, {==})

def RcP.emit_prj_setup_non_unique_to_heap.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +m3: List<&2, Word(8n)>,
  +live_bytes: Nat, +fl2_head: Word(64n),
  +hfl2: {Sm.Sem.load64(m3, 72n) == fl2_head : Word(64n)},
  +regs_f: List<&2, Word(64n)>,
  e_all: BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs_f, m3}),
  hrr_pair: {Sm.Sem.reg_get(regs_f, reuse_r) == Word.zero(64n) : Word(64n)} & {Sm.Sem.reg_get(regs_f, reuse_r) == Word.zero(64n) : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs_f2, m3}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f2, reuse_r) == Word.zero(64n) : Word(64n)},
               RcP.HeapRC(m3, live_bytes, fl2_head, Sm.Sem.reg_get(regs_f2, reuse_r))))):
  (hrr0a, hrr0b) = hrr_pair
  (regs_f, (e_all, (hrr0a,
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs_f, reuse_r), Word.zero(64n), hrr0b) :
      RcP.HeapRC(m3, live_bytes, fl2_head, _);
     RcP.heap_rc_empty(m3, live_bytes, fl2_head, hfl2)))))

def RcP.emit_prj_setup_non_unique_to_heap(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +m3: List<&2, Word(8n)>,
  +live_bytes: Nat, +fl2_head: Word(64n),
  +hfl2: {Sm.Sem.load64(m3, 72n) == fl2_head : Word(64n)},
  res: LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs_f, m3}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, ra) == Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 8)) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, rb) == Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 16)) : Word(64n)},
               {Sm.Sem.reg_get(regs_f, reuse_r) == Word.zero(64n) : Word(64n)}))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs_f, m3}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, reuse_r) == Word.zero(64n) : Word(64n)},
               RcP.HeapRC(m3, live_bytes, fl2_head, Sm.Sem.reg_get(regs_f, reuse_r))))):
  (+regs_f, (e_all, (_, (_, hrr0)))) = res
  RcP.emit_prj_setup_non_unique_to_heap.fin(~on_call, sr, ra, rb, reuse_r, hdr_r, tmp_r, regs, mem, m3, live_bytes, fl2_head, hfl2,
    regs_f, e_all, RcP.dup_eq_w64(Sm.Sem.reg_get(regs_f, reuse_r), Word.zero(64n), hrr0))

# Corollary 2.2a: Shared (`rc > 1`) path connected directly to `RtDP.rt_dec_shared`!
# Proves `reuse_r = 0`, `mem[sr+0]` decremented by `1 << 32`, and `HeapRC` preserved!
def RcP.emit_prj_setup_shared(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~sub_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +rc: U32, +q: Bk.Quan,
  +v_i1: Word(64n), +m1: List<&2, Word(8n)>,
  +v_i2: Word(64n), +m2: List<&2, Word(8n)>,
  +live_bytes: Nat, +fl2_head: Word(64n),
  +hdj: RcP.PrjRegsOk(sr, ra, rb, reuse_r, hdr_r, tmp_r),
  +halign: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, sr)) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, sr)) == False{} : Bool},
  +hhdr: {Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
  +hhdr2: {Sm.Sem.load64(m2, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
  +hne1: {Cmp.is_eq(Word.cmp(64n, Lo.Lower.w64(rc), Lo.Lower.w64(1))) == False{} : Bool},
  +hne0: {Cmp.is_eq(Word.cmp(64n, Lo.Lower.w64(rc), Word.zero(64n))) == False{} : Bool},
  +hinc_a: {on_call(Em.Emit.fn.rt_inc(), [Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 8))], mem) == Sm.Bir.Step.ret{v_i1, m1} : Sm.Bir.Step},
  +hinc_b: {on_call(Em.Emit.fn.rt_inc(), [Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 16))], m1) == Sm.Bir.Step.ret{v_i2, m2} : Sm.Bir.Step},
  +hdec_is_rt: {on_call(Em.Emit.fn.rt_dec(), [Sm.Sem.reg_get(regs, sr)], m2) ==
                RcP.rt_dec_step_to_call(Sm.Sem.exec(~sub_call, 7n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(Sm.Sem.reg_get(regs, sr)), m2)) : Sm.Bir.Step},
  +hfl2: {Sm.Sem.load64(Sm.Sem.store64(m2, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0),
           Word.sub(64n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2), Rt.Rt.u64(0, 1))), 72n) == fl2_head : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem,
      Sm.Bir.Step.cont{regs_f,
        Sm.Sem.store64(m2, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0),
          Word.sub(64n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2), Rt.Rt.u64(0, 1)))}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, reuse_r) == Word.zero(64n) : Word(64n)},
               RcP.HeapRC(
                 Sm.Sem.store64(m2, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0),
                   Word.sub(64n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2), Rt.Rt.u64(0, 1))),
                 live_bytes, fl2_head, Sm.Sem.reg_get(regs_f, reuse_r))))):
  +p = Sm.Sem.reg_get(regs, sr)
  +hdr = Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 0), Word.sub(64n, hdr, Rt.Rt.u64(0, 1)))
  +hptr_dec = RcP.prj_is_ptr_true(0n, RtDP.RtDP.init_regs(p), m2, halign, hnn)
  +hdec_s = Equal.trans(Sm.Bir.Step, on_call(Em.Emit.fn.rt_dec(), [p], m2),
    RcP.rt_dec_step_to_call(Sm.Sem.exec(~sub_call, 7n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(p), m2)),
    Sm.Bir.Step.ret{Word.zero(64n), m3},
    hdec_is_rt,
    RcP.rt_dec_call_shared(~sub_call, ef, p, m2, hdr, Lo.Lower.w64(rc), hptr_dec, hhdr2,
      RcP.shr32_node_header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2), hne1, hne0))
  RcP.emit_prj_setup_non_unique_to_heap(~on_call, sr, ra, rb, reuse_r, hdr_r, tmp_r, regs, mem, m3, live_bytes, fl2_head, hfl2,
    RcP.emit_prj_setup_non_unique(~on_call, sr, ra, rb, reuse_r, hdr_r, tmp_r, regs, mem,
      rc, q, v_i1, m1, v_i2, m2, Word.zero(64n), m3, hdj, halign, hnn, hhdr, hne1, hinc_a, hinc_b, hdec_s))

# Corollary 2.2b: Immortal (`rc == 0`) path connected directly to `RtDP.rt_dec_immortal`!
# Proves `reuse_r = 0`, `rt_dec(sr)` leaves memory completely untouched (`m3 == m2`),
# and `HeapRC` is preserved!
def RcP.emit_prj_setup_immortal(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~sub_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat,
  +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +q: Bk.Quan,
  +v_i1: Word(64n), +m1: List<&2, Word(8n)>,
  +v_i2: Word(64n), +m2: List<&2, Word(8n)>,
  +live_bytes: Nat, +fl2_head: Word(64n),
  +hdj: RcP.PrjRegsOk(sr, ra, rb, reuse_r, hdr_r, tmp_r),
  +halign: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, sr)) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, sr)) == False{} : Bool},
  +hhdr: {Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0)) == Vl.Node.header(0, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
  +hhdr2: {Sm.Sem.load64(m2, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0)) == Vl.Node.header(0, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
  +hinc_a: {on_call(Em.Emit.fn.rt_inc(), [Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 8))], mem) == Sm.Bir.Step.ret{v_i1, m1} : Sm.Bir.Step},
  +hinc_b: {on_call(Em.Emit.fn.rt_inc(), [Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 16))], m1) == Sm.Bir.Step.ret{v_i2, m2} : Sm.Bir.Step},
  +hdec_is_rt: {on_call(Em.Emit.fn.rt_dec(), [Sm.Sem.reg_get(regs, sr)], m2) ==
                RcP.rt_dec_step_to_call(Sm.Sem.exec(~sub_call, 7n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(Sm.Sem.reg_get(regs, sr)), m2)) : Sm.Bir.Step},
  +hfl2: {Sm.Sem.load64(m2, 72n) == fl2_head : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem, Sm.Bir.Step.cont{regs_f, m2}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, reuse_r) == Word.zero(64n) : Word(64n)},
               RcP.HeapRC(m2, live_bytes, fl2_head, Sm.Sem.reg_get(regs_f, reuse_r))))):
  +p = Sm.Sem.reg_get(regs, sr)
  +hdr = Vl.Node.header(0, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2)
  +hptr_dec = RcP.prj_is_ptr_true(0n, RtDP.RtDP.init_regs(p), m2, halign, hnn)
  +hdec_s = Equal.trans(Sm.Bir.Step, on_call(Em.Emit.fn.rt_dec(), [p], m2),
    RcP.rt_dec_step_to_call(Sm.Sem.exec(~sub_call, 7n+ef, Rt.Rt.bir.rt_dec_body(), RtDP.RtDP.init_regs(p), m2)),
    Sm.Bir.Step.ret{Word.zero(64n), m2},
    hdec_is_rt,
    RcP.rt_dec_call_immortal(~sub_call, ef, p, m2, hdr, hptr_dec, hhdr2,
      RcP.shr32_node_header(0, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2)))
  RcP.emit_prj_setup_non_unique_to_heap(~on_call, sr, ra, rb, reuse_r, hdr_r, tmp_r, regs, mem, m2, live_bytes, fl2_head, hfl2,
    RcP.emit_prj_setup_non_unique(~on_call, sr, ra, rb, reuse_r, hdr_r, tmp_r, regs, mem,
      0, q, v_i1, m1, v_i2, m2, Word.zero(64n), m2, hdj, halign, hnn, hhdr, {==}, hinc_a, hinc_b, hdec_s))

# Theorem 2.3a: `Rc.emit_prj_setup` — invalid immediate scrutinee (`(sr & 7) != 0`) halts 2!
def RcP.emit_prj_setup_halt_imm(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hne: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, sr)) != Word.zero(3n) : Word(3n)}
) ->
  {Sm.Sem.exec(~on_call, 2n+ef, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem)
    == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}:
  +v = Sm.Sem.reg_get(regs, sr)
  +h0 = LP.LP.word_and_7_nonzero(v, hne)
  +rhs = Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, v, Word.zero(64n)))))
  +hcond = Equal.trans(Bool,
    Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0)))), rhs)),
    Sm.Sem.is_nonzero(Word.and(64n, Word.zero(64n), rhs)),
    False{},
    Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.w64_bool(b), rhs)),
      Sd.Word.is_zero(64n, Word.and(64n, v, Ir.Bir.u64(7, 0))), False{}, h0),
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w),
      Word.and(64n, Word.zero(64n), rhs), Word.zero(64n), LP.LP.word_and_zero_l(64n, rhs)))
  +is_ptr_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}} : Ir.Bir.Expr}
  +is_tup_e = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{sr}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(24)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{}))}} : Ir.Bir.Expr}
  +s_body = Ir.Bir.do([
    Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
    Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}},
    Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
      Ir.Bir.do([
        Rc.Rc.emit_inc(ra, tmp_r), Rc.Rc.emit_inc(rb, tmp_r), Rc.Rc.emit_dec(sr, tmp_r),
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
    }
  ])
  LP.LP.sem_exec_if_false(~on_call, 1n+ef, is_ptr_e, Ir.Bir.Stmt.if{is_tup_e, s_body, Ir.Bir.Stmt.halt{2}},
    Ir.Bir.Stmt.halt{2}, regs, mem, hcond)

# Theorem 2.3b: `Rc.emit_prj_setup` — null scrutinee (`sr == 0`) halts 2!
def RcP.emit_prj_setup_halt_null(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hzero: {Sm.Sem.reg_get(regs, sr) == Word.zero(64n) : Word(64n)}
) ->
  {Sm.Sem.exec(~on_call, 2n+ef, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem)
    == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}:
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Word.and(64n,
      Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, w, Ir.Bir.u64(7, 0)))),
      Sm.Sem.w64_bool(Bool.not(Cmp.is_eq(Word.cmp(64n, w, Word.zero(64n))))))),
    Sm.Sem.reg_get(regs, sr), Word.zero(64n), hzero)
  +is_ptr_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}} : Ir.Bir.Expr}
  +is_tup_e = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{sr}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(24)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{}))}} : Ir.Bir.Expr}
  +s_body = Ir.Bir.do([
    Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
    Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}},
    Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
      Ir.Bir.do([
        Rc.Rc.emit_inc(ra, tmp_r), Rc.Rc.emit_inc(rb, tmp_r), Rc.Rc.emit_dec(sr, tmp_r),
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
    }
  ])
  LP.LP.sem_exec_if_false(~on_call, 1n+ef, is_ptr_e, Ir.Bir.Stmt.if{is_tup_e, s_body, Ir.Bir.Stmt.halt{2}},
    Ir.Bir.Stmt.halt{2}, regs, mem, hcond)

# Theorem 2.3c: `Rc.emit_prj_setup` — non-Tup heap pointer halts 2!
def RcP.emit_prj_setup_halt_non_tup(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +sr: Nat, +ra: Nat, +rb: Nat, +reuse_r: Nat, +hdr_r: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  halign: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, sr)) == Word.zero(3n) : Word(3n)},
  hnn: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, sr)) == False{} : Bool},
  hntup: {Cmp.is_eq(Word.cmp(64n,
            Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0)), Lo.Lower.w64(24)),
            Word.zero(64n))) == False{} : Bool}
) ->
  {Sm.Sem.exec(~on_call, 3n+ef, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem)
    == Sm.Bir.Step.halt{2, mem} : Sm.Bir.Step}:
  +is_ptr_e = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{sr}, Ir.Bir.Expr.const64{Word.zero(64n)}}} : Ir.Bir.Expr}
  +is_tup_e = {Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{sr}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(24)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(Vl.NodeKind.code(Vl.NodeKind.tup{}))}} : Ir.Bir.Expr}
  +s_body = Ir.Bir.do([
    Ir.Bir.Stmt.set{ra, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 8}},
    Ir.Bir.Stmt.set{rb, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 16}},
    Ir.Bir.Stmt.set{hdr_r, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{sr}, 0}},
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{hdr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(32)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.get{sr}},
      Ir.Bir.do([
        Rc.Rc.emit_inc(ra, tmp_r), Rc.Rc.emit_inc(rb, tmp_r), Rc.Rc.emit_dec(sr, tmp_r),
        Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
    }
  ])
  +hnt_cond = Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)),
    Cmp.is_eq(Word.cmp(64n, Sm.Sem.eval_op(Ir.Bir.Op.shr_u{}, Sm.Sem.load32(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, sr), 0)), Lo.Lower.w64(24)), Word.zero(64n))),
    False{}, hntup)
  Equal.trans(Sm.Bir.Step,
    Sm.Sem.exec(~on_call, 3n+ef, Rc.Rc.emit_prj_setup(sr, ra, rb, reuse_r, hdr_r, tmp_r), regs, mem),
    Sm.Sem.exec(~on_call, 2n+ef, Ir.Bir.Stmt.if{is_tup_e, s_body, Ir.Bir.Stmt.halt{2}}, regs, mem),
    Sm.Bir.Step.halt{2, mem},
    LP.LP.sem_exec_if_true(~on_call, 2n+ef, is_ptr_e, Ir.Bir.Stmt.if{is_tup_e, s_body, Ir.Bir.Stmt.halt{2}},
      Ir.Bir.Stmt.halt{2}, regs, mem, RcP.prj_is_ptr_true(sr, regs, mem, halign, hnn)),
    LP.LP.sem_exec_if_false(~on_call, 1n+ef, is_tup_e, s_body, Ir.Bir.Stmt.halt{2}, regs, mem, hnt_cond))

# ==============================================================================
# 3. `Rc.emit_tup` (Reuse / Fresh / OOM / No Double-Reuse) & `emit_free_reuse_shell`
# ==============================================================================

def RcP.tup_stores_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +dst: Nat, +reg_a: Nat, +reg_b: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +va: Word(64n), +vb: Word(64n),
  +hdst: {Sm.Sem.reg_get(regs, dst) == p : Word(64n)},
  +ha: {Sm.Sem.reg_get(regs, reg_a) == va : Word(64n)},
  +hb: {Sm.Sem.reg_get(regs, reg_b) == vb : Word(64n)},
  +halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  hrela: LP.LP.ValRel(labs, LP.LP.tup_mem(mem, p, q, va, vb), va, a),
  hrelb: LP.LP.ValRel(labs, LP.LP.tup_mem(mem, p, q, va, vb), vb, b)
) ->
  LP.LP.And2(
    BSp.BSp.ExecTo(~on_call, Ir.Bir.do([
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Lo.Lower.tup_header(q)}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}}
    ]), regs, mem, Sm.Bir.Step.cont{regs, LP.LP.tup_mem(mem, p, q, va, vb)}),
    LP.LP.ValRel(labs, LP.LP.tup_mem(mem, p, q, va, vb), p, Bk.Term.Tup{q, a, b})):
  +hdr = Lo.Lower.tup_header(q)
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +m2 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), hdr)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), va)
  +m4 = Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), vb)
  +s0 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}} : Ir.Bir.Stmt}
  +s8 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}} : Ir.Bir.Stmt}
  +s16 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}} : Ir.Bir.Stmt}
  +e0 = {(%Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(mem, Sm.Sem.addr32(w, 0), hdr), Sm.Sem.reg_get(regs, dst), p, hdst) :
    BSp.BSp.ExecTo(~on_call, s0, regs, mem, Sm.Bir.Step.cont{regs, _});
    BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}, regs, mem)) :
    BSp.BSp.ExecTo(~on_call, s0, regs, mem, Sm.Bir.Step.cont{regs, m2})}
  +em3 = Equal.trans(List<&2, Word(8n)>, Sm.Sem.store64(m2, Sm.Sem.addr32(Sm.Sem.reg_get(regs, dst), 8), Sm.Sem.reg_get(regs, reg_a)),
    Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), Sm.Sem.reg_get(regs, reg_a)), m3,
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m2, Sm.Sem.addr32(w, 8), Sm.Sem.reg_get(regs, reg_a)), Sm.Sem.reg_get(regs, dst), p, hdst),
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), w), Sm.Sem.reg_get(regs, reg_a), va, ha))
  +e8 = {(%em3 : BSp.BSp.ExecTo(~on_call, s8, regs, m2, Sm.Bir.Step.cont{regs, _});
    BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}, regs, m2)) :
    BSp.BSp.ExecTo(~on_call, s8, regs, m2, Sm.Bir.Step.cont{regs, m3})}
  +em4 = Equal.trans(List<&2, Word(8n)>, Sm.Sem.store64(m3, Sm.Sem.addr32(Sm.Sem.reg_get(regs, dst), 16), Sm.Sem.reg_get(regs, reg_b)),
    Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), Sm.Sem.reg_get(regs, reg_b)), m4,
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m3, Sm.Sem.addr32(w, 16), Sm.Sem.reg_get(regs, reg_b)), Sm.Sem.reg_get(regs, dst), p, hdst),
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), w), Sm.Sem.reg_get(regs, reg_b), vb, hb))
  +e16 = {(%em4 : BSp.BSp.ExecTo(~on_call, s16, regs, m3, Sm.Bir.Step.cont{regs, _});
    BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}, regs, m3)) :
    BSp.BSp.ExecTo(~on_call, s16, regs, m3, Sm.Bir.Step.cont{regs, m4})}
  +e_all = BSp.BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s8, s16}, regs, mem, regs, m2, Sm.Bir.Step.cont{regs, m4}, {==}, e0,
    BSp.BSp.exec_to_seq(~on_call, s8, s16, regs, m2, regs, m3, Sm.Bir.Step.cont{regs, m4}, {==}, e8, e16))
  +ha0 = LP.LP.addr32_zero(p)
  +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)),
    Vl.Node.header(1, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2),
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
      {Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), _) == Sm.Sem.load64(m2, _) : Word(64n)};
     Equal.trans(Word(64n),
       Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), p0),
       Sm.Sem.load64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0), Sm.Sem.load64(m2, p0),
       LP.LP.load64_store64_plus16(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0, vb),
       LP.LP.load64_store64_plus8(m2, p0, va))),
    Equal.trans(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)), hdr,
      Vl.Node.header(1, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2),
      Bp.BirP.load64_store64_same(mem, Sm.Sem.addr32(p, 0), hdr), LP.LP.tup_header_eq(q)))
  +hld8 = Equal.trans(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), va,
    LP.LP.load64_store64_8_16(m3, p0, vb), Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 8), va))
  +hld16 = Bp.BirP.load64_store64_same(m3, Sm.Sem.addr32(p, 16), vb)
  +hrel_tup : LP.LP.ValRel(labs, m4, p, Bk.Term.Tup{q, a, b}) =
    (1, ({==}, (halign, (hnn, (hld0,
      ((%Equal.sym(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)), va, hld8) : LP.LP.ValRel(labs, m4, _, a); hrela),
       (%Equal.sym(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 16)), vb, hld16) : LP.LP.ValRel(labs, m4, _, b); hrelb)))))))
  (e_all, hrel_tup)

def RcP.emit_tup_fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +rr: Nat, +q: Bk.Quan, +reg_a: Nat, +reg_b: Nat, +dst: Nat,
  +a: Bk.Term, +b: Bk.Term,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r_mid: List<&2, Word(64n)>, +m_mid: List<&2, Word(8n)>,
  +p: Word(64n), +va: Word(64n), +vb: Word(64n),
  +live_out: Nat, +fl2_head: Word(64n),
  +e_if: BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.get{rr},
      Ir.Bir.do([Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}}, Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
      Ir.Bir.do([
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
        Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
      ])
    }, regs, mem, Sm.Bir.Step.cont{r_mid, m_mid}),
  +hdst: {Sm.Sem.reg_get(r_mid, dst) == p : Word(64n)},
  +hrr: {Sm.Sem.reg_get(r_mid, rr) == Word.zero(64n) : Word(64n)},
  +hfl: {Sm.Sem.load64(LP.LP.tup_mem(m_mid, p, q, va, vb), 72n) == fl2_head : Word(64n)},
  st_res: LP.LP.And2(
    BSp.BSp.ExecTo(~on_call, Ir.Bir.do([
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Lo.Lower.tup_header(q)}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}},
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}}
    ]), r_mid, m_mid, Sm.Bir.Step.cont{r_mid, LP.LP.tup_mem(m_mid, p, q, va, vb)}),
    LP.LP.ValRel(labs, LP.LP.tup_mem(m_mid, p, q, va, vb), p, Bk.Term.Tup{q, a, b}))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q, reg_a, reg_b, dst)), regs, mem,
      Sm.Bir.Step.cont{regs_f, LP.LP.tup_mem(m_mid, p, q, va, vb)}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, dst) == p : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, rr) == Word.zero(64n) : Word(64n)},
    LP.LP.And2(LP.LP.ValRel(labs, LP.LP.tup_mem(m_mid, p, q, va, vb), Sm.Sem.reg_get(regs_f, dst), Bk.Term.Tup{q, a, b}),
               RcP.HeapRC(LP.LP.tup_mem(m_mid, p, q, va, vb), live_out, fl2_head, Sm.Sem.reg_get(regs_f, rr))))))):
  (e_st, hrel_tup) = st_res
  +m4 = LP.LP.tup_mem(m_mid, p, q, va, vb)
  +s_if = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.get{rr},
    Ir.Bir.do([Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}}, Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}]),
    Ir.Bir.do([
      Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
      Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
    ])
  } : Ir.Bir.Stmt}
  +s_stores = Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Lo.Lower.tup_header(q)}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}}
  ])
  +e_all = BSp.BSp.exec_to_seq(~on_call, s_if, s_stores, regs, mem, r_mid, m_mid, Sm.Bir.Step.cont{r_mid, m4}, {==}, e_if, e_st)
  (r_mid, (e_all, (hdst, (hrr,
    ((%Equal.sym(Word(64n), Sm.Sem.reg_get(r_mid, dst), p, hdst) : LP.LP.ValRel(labs, m4, _, Bk.Term.Tup{q, a, b}); hrel_tup),
     (%Equal.sym(Word(64n), Sm.Sem.reg_get(r_mid, rr), Word.zero(64n), hrr) : RcP.HeapRC(m4, live_out, fl2_head, _);
      RcP.heap_rc_empty(m4, live_out, fl2_head, hfl)))))))

# Theorem 3.1: `Rc.emit_tup(Some{rr}, ...)` — IN-PLACE REUSE (`reg[rr] != 0`):
# Reuses `p = reg[rr]` with ZERO `rt_alloc` calls (+0 live heap bytes!),
# CLEARS `reg[rr] = 0` so no cell can EVER be double-reused, establishes
# `LP.ValRel`, and updates `RcP.HeapRC` (`reuse_v -> 0`, `live_bytes` unchanged)!
def RcP.emit_tup_reuse_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +rr: Nat, +q: Bk.Quan, +reg_a: Nat, +reg_b: Nat, +dst: Nat,
  +a: Bk.Term, +b: Bk.Term,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +live_bytes: Nat, +fl2_head: Word(64n),
  +hne_dst_rr: {Nat.is_eq(dst, rr) == False{} : Bool},
  +hne_dst_a: {Nat.is_eq(dst, reg_a) == False{} : Bool},
  +hne_dst_b: {Nat.is_eq(dst, reg_b) == False{} : Bool},
  +hne_rr_a: {Nat.is_eq(rr, reg_a) == False{} : Bool},
  +hne_rr_b: {Nat.is_eq(rr, reg_b) == False{} : Bool},
  +halign: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, rr)) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, rr)) == False{} : Bool},
  +hrela: LP.LP.ValRel(labs, LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
            Sm.Sem.reg_get(regs, reg_a), a),
  +hrelb: LP.LP.ValRel(labs, LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
            Sm.Sem.reg_get(regs, reg_b), b),
  +hfl: {Sm.Sem.load64(LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)), 72n) == fl2_head : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q, reg_a, reg_b, dst)), regs, mem,
      Sm.Bir.Step.cont{regs_f, LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b))}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, dst) == Sm.Sem.reg_get(regs, rr) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, rr) == Word.zero(64n) : Word(64n)},
    LP.LP.And2(LP.LP.ValRel(labs, LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
                 Sm.Sem.reg_get(regs_f, dst), Bk.Term.Tup{q, a, b}),
               RcP.HeapRC(LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
                 live_bytes, fl2_head, Sm.Sem.reg_get(regs_f, rr))))))):
  +p = Sm.Sem.reg_get(regs, rr)
  +va = Sm.Sem.reg_get(regs, reg_a)
  +vb = Sm.Sem.reg_get(regs, reg_b)
  +m4 = LP.LP.tup_mem(mem, p, q, va, vb)
  +r1 = Sm.Sem.reg_set(regs, dst, p)
  +r2 = Sm.Sem.reg_set(r1, rr, Word.zero(64n))
  +hcond = Equal.cong(Bool, Bool, x => Bool.not(x), Sd.Word.is_zero(64n, p), False{}, hnn)
  +hdst2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, dst), Sm.Sem.reg_get(r1, dst), p,
    Bp.BirP.reg_get_set_other(r1, rr, dst, Word.zero(64n))(BSp.BSp.nat_ne_sym(dst, rr, hne_dst_rr)),
    Bp.BirP.reg_get_set_same(regs, dst, p))
  +ha2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, reg_a), Sm.Sem.reg_get(r1, reg_a), va,
    Bp.BirP.reg_get_set_other(r1, rr, reg_a, Word.zero(64n))(hne_rr_a),
    Bp.BirP.reg_get_set_other(regs, dst, reg_a, p)(hne_dst_a))
  +hb2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, reg_b), Sm.Sem.reg_get(r1, reg_b), vb,
    Bp.BirP.reg_get_set_other(r1, rr, reg_b, Word.zero(64n))(hne_rr_b),
    Bp.BirP.reg_get_set_other(regs, dst, reg_b, p)(hne_dst_b))
  +hrr2 = Bp.BirP.reg_get_set_same(r1, rr, Word.zero(64n))
  +s_then = Ir.Bir.do([Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}}, Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}])
  +s_else = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +s_stores = Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Lo.Lower.tup_header(q)}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}}
  ])
  +e_then = BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}},
    Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}, regs, mem, r1, mem, Sm.Bir.Step.cont{r2, mem}, {==},
    BSp.BSp.exec_to_set(~on_call, dst, Ir.Bir.Expr.get{rr}, regs, mem),
    BSp.BSp.exec_to_set(~on_call, rr, Ir.Bir.Expr.const64{Word.zero(64n)}, r1, mem))
  +e_if = BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.get{rr}, s_then, s_else, regs, mem, Sm.Bir.Step.cont{r2, mem}, hcond, e_then)
  RcP.emit_tup_fin(~on_call, labs, rr, q, reg_a, reg_b, dst, a, b, regs, mem, r2, mem, p, va, vb, live_bytes, fl2_head,
    e_if, hdst2, hrr2, hfl,
    RcP.tup_stores_sound(~on_call, labs, q, a, b, dst, reg_a, reg_b, r2, mem, p, va, vb, hdst2, ha2, hb2, halign, hnn, hrela, hrelb))

# Theorem 3.2: `Rc.emit_tup(Some{rr}, ...)` — FRESH ALLOCATION (`reg[rr] == 0`):
# Calls `rt_alloc(2)`, writes header & fields on non-null `p`, establishes
# `LP.ValRel`, and updates `RcP.HeapRC` (`live_bytes -> live_bytes + 24`, `reuse_v == 0`)!
def RcP.emit_tup_fresh_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +rr: Nat, +q: Bk.Quan, +reg_a: Nat, +reg_b: Nat, +dst: Nat,
  +a: Bk.Term, +b: Bk.Term,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +mem1: List<&2, Word(8n)>,
  +live_bytes: Nat, +fl2_head: Word(64n),
  +hrr0: {Sm.Sem.reg_get(regs, rr) == Word.zero(64n) : Word(64n)},
  +hne_dst_rr: {Nat.is_eq(dst, rr) == False{} : Bool},
  +hne_dst_a: {Nat.is_eq(dst, reg_a) == False{} : Bool},
  +hne_dst_b: {Nat.is_eq(dst, reg_b) == False{} : Bool},
  +halloc: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem) == Sm.Bir.Step.ret{p, mem1} : Sm.Bir.Step},
  +halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +hrela: LP.LP.ValRel(labs, LP.LP.tup_mem(mem1, p, q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
            Sm.Sem.reg_get(regs, reg_a), a),
  +hrelb: LP.LP.ValRel(labs, LP.LP.tup_mem(mem1, p, q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
            Sm.Sem.reg_get(regs, reg_b), b),
  +hfl: {Sm.Sem.load64(LP.LP.tup_mem(mem1, p, q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)), 72n) == fl2_head : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q, reg_a, reg_b, dst)), regs, mem,
      Sm.Bir.Step.cont{regs_f, LP.LP.tup_mem(mem1, p, q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b))}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, dst) == p : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, rr) == Word.zero(64n) : Word(64n)},
    LP.LP.And2(LP.LP.ValRel(labs, LP.LP.tup_mem(mem1, p, q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
                 Sm.Sem.reg_get(regs_f, dst), Bk.Term.Tup{q, a, b}),
               RcP.HeapRC(LP.LP.tup_mem(mem1, p, q, Sm.Sem.reg_get(regs, reg_a), Sm.Sem.reg_get(regs, reg_b)),
                 Nat.add(live_bytes, 24n), fl2_head, Sm.Sem.reg_get(regs_f, rr))))))):
  +va = Sm.Sem.reg_get(regs, reg_a)
  +vb = Sm.Sem.reg_get(regs, reg_b)
  +m4 = LP.LP.tup_mem(mem1, p, q, va, vb)
  +r1 = Sm.Sem.reg_set(regs, dst, p)
  +hdst1 = Bp.BirP.reg_get_set_same(regs, dst, p)
  +hrr1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, rr), Sm.Sem.reg_get(regs, rr), Word.zero(64n),
    Bp.BirP.reg_get_set_other(regs, dst, rr, p)(hne_dst_rr), hrr0)
  +ha1 = Bp.BirP.reg_get_set_other(regs, dst, reg_a, p)(hne_dst_a)
  +hb1 = Bp.BirP.reg_get_set_other(regs, dst, reg_b, p)(hne_dst_b)
  +hcond0 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, rr), Word.zero(64n), hrr0)
  +hcond_oom = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r1, dst)))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))), False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(r1, dst), p, hdst1),
    Equal.cong(Bool, Bool, x => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(x)), Sd.Word.is_zero(64n, p), False{}, hnn))
  +s_then = Ir.Bir.do([Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}}, Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}])
  +s_else = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +s_stores = Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Lo.Lower.tup_header(q)}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}}
  ])
  +e_else = BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}},
    regs, mem, r1, mem1, Sm.Bir.Step.cont{r1, mem1}, {==},
    BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst, regs, mem, p, mem1, halloc),
    BSp.BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{},
      r1, mem1, Sm.Bir.Step.cont{r1, mem1}, hcond_oom, BSp.BSp.exec_to_nop(~on_call, r1, mem1)))
  +e_if = BSp.BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.get{rr}, s_then, s_else, regs, mem, Sm.Bir.Step.cont{r1, mem1}, hcond0, e_else)
  RcP.emit_tup_fin(~on_call, labs, rr, q, reg_a, reg_b, dst, a, b, regs, mem, r1, mem1, p, va, vb, Nat.add(live_bytes, 24n), fl2_head,
    e_if, hdst1, hrr1, hfl,
    RcP.tup_stores_sound(~on_call, labs, q, a, b, dst, reg_a, reg_b, r1, mem1, p, va, vb, hdst1, ha1, hb1, halign, hnn, hrela, hrelb))

# Theorem 3.3: `Rc.emit_tup(Some{rr}, ...)` — OOM (`reg[rr] == 0` and `rt_alloc(2) == 0`):
# Halts cleanly with status 1!
def RcP.emit_tup_fresh_oom(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +rr: Nat, +q: Bk.Quan, +reg_a: Nat, +reg_b: Nat, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem1: List<&2, Word(8n)>,
  +hrr0: {Sm.Sem.reg_get(regs, rr) == Word.zero(64n) : Word(64n)},
  +hoom: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem) == Sm.Bir.Step.ret{Word.zero(64n), mem1} : Sm.Bir.Step}
) -> BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q, reg_a, reg_b, dst)), regs, mem, Sm.Bir.Step.halt{1, mem1}):
  +r1 = Sm.Sem.reg_set(regs, dst, Word.zero(64n))
  +hcond0 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, rr), Word.zero(64n), hrr0)
  +hcond_oom = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(r1, dst), Word.zero(64n), Bp.BirP.reg_get_set_same(regs, dst, Word.zero(64n)))
  +s_then = Ir.Bir.do([Ir.Bir.Stmt.set{dst, Ir.Bir.Expr.get{rr}}, Ir.Bir.Stmt.set{rr, Ir.Bir.Expr.const64{Word.zero(64n)}}])
  +s_else = Ir.Bir.do([
    Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}}
  ])
  +s_stores = Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{Lo.Lower.tup_header(q)}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, Ir.Bir.Expr.get{reg_a}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, Ir.Bir.Expr.get{reg_b}}
  ])
  +e_else = BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{}},
    regs, mem, r1, mem1, Sm.Bir.Step.halt{1, mem1}, {==},
    BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst, regs, mem, Word.zero(64n), mem1, hoom),
    BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.nop{},
      r1, mem1, Sm.Bir.Step.halt{1, mem1}, hcond_oom, BSp.BSp.exec_to_halt(~on_call, 1, r1, mem1)))
  BSp.BSp.exec_to_seq_halt(~on_call, Ir.Bir.Stmt.if{Ir.Bir.Expr.get{rr}, s_then, s_else}, s_stores, regs, mem, 1, mem1,
    BSp.BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.get{rr}, s_then, s_else, regs, mem, Sm.Bir.Step.halt{1, mem1}, hcond0, e_else))

def RcP.no_double_reuse.step2(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +rr: Nat, +q1: Bk.Quan, +q2: Bk.Quan,
  +ra1: Nat, +rb1: Nat, +dst1: Nat, +ra2: Nat, +rb2: Nat, +dst2: Nat,
  +a2: Bk.Term, +b2: Bk.Term,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r_mid: List<&2, Word(64n)>, +m1: List<&2, Word(8n)>,
  +p2: Word(64n), +mem_a2: List<&2, Word(8n)>,
  +live_bytes: Nat, +fl2_head: Word(64n),
  +e1: BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q1, ra1, rb1, dst1)), regs, mem, Sm.Bir.Step.cont{r_mid, m1}),
  res2: LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q2, ra2, rb2, dst2)), r_mid, m1,
      Sm.Bir.Step.cont{regs_f, LP.LP.tup_mem(mem_a2, p2, q2, Sm.Sem.reg_get(r_mid, ra2), Sm.Sem.reg_get(r_mid, rb2))}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, dst2) == p2 : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, rr) == Word.zero(64n) : Word(64n)},
    LP.LP.And2(LP.LP.ValRel(labs, LP.LP.tup_mem(mem_a2, p2, q2, Sm.Sem.reg_get(r_mid, ra2), Sm.Sem.reg_get(r_mid, rb2)),
                 Sm.Sem.reg_get(regs_f, dst2), Bk.Term.Tup{q2, a2, b2}),
               RcP.HeapRC(LP.LP.tup_mem(mem_a2, p2, q2, Sm.Sem.reg_get(r_mid, ra2), Sm.Sem.reg_get(r_mid, rb2)),
                 Nat.add(live_bytes, 24n), fl2_head, Sm.Sem.reg_get(regs_f, rr)))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.seq{
        LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q1, ra1, rb1, dst1)),
        LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q2, ra2, rb2, dst2))
      }, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, dst2) == p2 : Word(64n)},
               {Sm.Sem.reg_get(regs_f, rr) == Word.zero(64n) : Word(64n)})))):
  (+r_fin, (e2, (hdst2, (hrr2, _)))) = res2
  +m2 = LP.LP.tup_mem(mem_a2, p2, q2, Sm.Sem.reg_get(r_mid, ra2), Sm.Sem.reg_get(r_mid, rb2))
  (r_fin, (m2, (BSp.BSp.exec_to_seq(~on_call,
    LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q1, ra1, rb1, dst1)),
    LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q2, ra2, rb2, dst2)),
    regs, mem, r_mid, m1, Sm.Bir.Step.cont{r_fin, m2}, {==}, e1, e2), (hdst2, hrr2))))

def RcP.no_double_reuse.step1(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +rr: Nat, +q1: Bk.Quan, +q2: Bk.Quan,
  +ra1: Nat, +rb1: Nat, +dst1: Nat, +ra2: Nat, +rb2: Nat, +dst2: Nat,
  +a1: Bk.Term, +b1: Bk.Term, +a2: Bk.Term, +b2: Bk.Term,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p2: Word(64n), +mem_a2: List<&2, Word(8n)>,
  +live_bytes: Nat, +fl2_head: Word(64n),
  +hne_d2_rr: {Nat.is_eq(dst2, rr) == False{} : Bool},
  +hne_d2_a2: {Nat.is_eq(dst2, ra2) == False{} : Bool},
  +hne_d2_b2: {Nat.is_eq(dst2, rb2) == False{} : Bool},
  +halloc2: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)],
               LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q1, Sm.Sem.reg_get(regs, ra1), Sm.Sem.reg_get(regs, rb1)))
             == Sm.Bir.Step.ret{p2, mem_a2} : Sm.Bir.Step},
  +halign2: {Sd.Word.low(3n, 61n, p2) == Word.zero(3n) : Word(3n)},
  +hnn2: {Sd.Word.is_zero(64n, p2) == False{} : Bool},
  hrela2: @+r_mid: List<&2, Word(64n)> ->
    LP.LP.ValRel(labs, LP.LP.tup_mem(mem_a2, p2, q2, Sm.Sem.reg_get(r_mid, ra2), Sm.Sem.reg_get(r_mid, rb2)),
      Sm.Sem.reg_get(r_mid, ra2), a2),
  hrelb2: @+r_mid: List<&2, Word(64n)> ->
    LP.LP.ValRel(labs, LP.LP.tup_mem(mem_a2, p2, q2, Sm.Sem.reg_get(r_mid, ra2), Sm.Sem.reg_get(r_mid, rb2)),
      Sm.Sem.reg_get(r_mid, rb2), b2),
  hfl2: @+r_mid: List<&2, Word(64n)> ->
    {Sm.Sem.load64(LP.LP.tup_mem(mem_a2, p2, q2, Sm.Sem.reg_get(r_mid, ra2), Sm.Sem.reg_get(r_mid, rb2)), 72n) == fl2_head : Word(64n)},
  res1: LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q1, ra1, rb1, dst1)), regs, mem,
      Sm.Bir.Step.cont{regs_f, LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q1, Sm.Sem.reg_get(regs, ra1), Sm.Sem.reg_get(regs, rb1))}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, dst1) == Sm.Sem.reg_get(regs, rr) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, rr) == Word.zero(64n) : Word(64n)},
    LP.LP.And2(LP.LP.ValRel(labs, LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q1, Sm.Sem.reg_get(regs, ra1), Sm.Sem.reg_get(regs, rb1)),
                 Sm.Sem.reg_get(regs_f, dst1), Bk.Term.Tup{q1, a1, b1}),
               RcP.HeapRC(LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q1, Sm.Sem.reg_get(regs, ra1), Sm.Sem.reg_get(regs, rb1)),
                 live_bytes, fl2_head, Sm.Sem.reg_get(regs_f, rr)))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.seq{
        LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q1, ra1, rb1, dst1)),
        LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q2, ra2, rb2, dst2))
      }, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, dst2) == p2 : Word(64n)},
               {Sm.Sem.reg_get(regs_f, rr) == Word.zero(64n) : Word(64n)})))):
  (+r_mid, (e1, (_, (hrr_zero, _)))) = res1
  +m1 = LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q1, Sm.Sem.reg_get(regs, ra1), Sm.Sem.reg_get(regs, rb1))
  RcP.no_double_reuse.step2(~on_call, labs, rr, q1, q2, ra1, rb1, dst1, ra2, rb2, dst2, a2, b2,
    regs, mem, r_mid, m1, p2, mem_a2, live_bytes, fl2_head, e1,
    RcP.emit_tup_fresh_sound(~on_call, labs, rr, q2, ra2, rb2, dst2, a2, b2,
      r_mid, m1, p2, mem_a2, live_bytes, fl2_head, hrr_zero, hne_d2_rr, hne_d2_a2, hne_d2_b2,
      halloc2, halign2, hnn2, hrela2(r_mid), hrelb2(r_mid), hfl2(r_mid)))

# Theorem 3.4: No double-reuse! Executing `Rc.emit_tup(Some{rr}, ...)` on `rr != 0`
# leaves `rr == 0`, so any immediately following `Rc.emit_tup(Some{rr}, ...)` MUST
# allocate fresh via `rt_alloc(2)` (or halt 1 on OOM) and can NEVER overwrite `p`!
def RcP.no_double_reuse(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +rr: Nat, +q1: Bk.Quan, +q2: Bk.Quan,
  +ra1: Nat, +rb1: Nat, +dst1: Nat, +ra2: Nat, +rb2: Nat, +dst2: Nat,
  +a1: Bk.Term, +b1: Bk.Term, +a2: Bk.Term, +b2: Bk.Term,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p2: Word(64n), +mem_a2: List<&2, Word(8n)>,
  +live_bytes: Nat, +fl2_head: Word(64n),
  +hne_d1_rr: {Nat.is_eq(dst1, rr) == False{} : Bool},
  +hne_d1_a1: {Nat.is_eq(dst1, ra1) == False{} : Bool},
  +hne_d1_b1: {Nat.is_eq(dst1, rb1) == False{} : Bool},
  +hne_rr_a1: {Nat.is_eq(rr, ra1) == False{} : Bool},
  +hne_rr_b1: {Nat.is_eq(rr, rb1) == False{} : Bool},
  +hne_d2_rr: {Nat.is_eq(dst2, rr) == False{} : Bool},
  +hne_d2_a2: {Nat.is_eq(dst2, ra2) == False{} : Bool},
  +hne_d2_b2: {Nat.is_eq(dst2, rb2) == False{} : Bool},
  +halign1: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, rr)) == Word.zero(3n) : Word(3n)},
  +hnn1: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, rr)) == False{} : Bool},
  +hrela1: LP.LP.ValRel(labs, LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q1, Sm.Sem.reg_get(regs, ra1), Sm.Sem.reg_get(regs, rb1)),
             Sm.Sem.reg_get(regs, ra1), a1),
  +hrelb1: LP.LP.ValRel(labs, LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q1, Sm.Sem.reg_get(regs, ra1), Sm.Sem.reg_get(regs, rb1)),
             Sm.Sem.reg_get(regs, rb1), b1),
  +hfl1: {Sm.Sem.load64(LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q1, Sm.Sem.reg_get(regs, ra1), Sm.Sem.reg_get(regs, rb1)), 72n) == fl2_head : Word(64n)},
  +halloc2: {on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)],
               LP.LP.tup_mem(mem, Sm.Sem.reg_get(regs, rr), q1, Sm.Sem.reg_get(regs, ra1), Sm.Sem.reg_get(regs, rb1)))
             == Sm.Bir.Step.ret{p2, mem_a2} : Sm.Bir.Step},
  +halign2: {Sd.Word.low(3n, 61n, p2) == Word.zero(3n) : Word(3n)},
  +hnn2: {Sd.Word.is_zero(64n, p2) == False{} : Bool},
  hrela2: @+r_mid: List<&2, Word(64n)> ->
    LP.LP.ValRel(labs, LP.LP.tup_mem(mem_a2, p2, q2, Sm.Sem.reg_get(r_mid, ra2), Sm.Sem.reg_get(r_mid, rb2)),
      Sm.Sem.reg_get(r_mid, ra2), a2),
  hrelb2: @+r_mid: List<&2, Word(64n)> ->
    LP.LP.ValRel(labs, LP.LP.tup_mem(mem_a2, p2, q2, Sm.Sem.reg_get(r_mid, ra2), Sm.Sem.reg_get(r_mid, rb2)),
      Sm.Sem.reg_get(r_mid, rb2), b2),
  hfl2: @+r_mid: List<&2, Word(64n)> ->
    {Sm.Sem.load64(LP.LP.tup_mem(mem_a2, p2, q2, Sm.Sem.reg_get(r_mid, ra2), Sm.Sem.reg_get(r_mid, rb2)), 72n) == fl2_head : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.seq{
        LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q1, ra1, rb1, dst1)),
        LP.LP.lower_out_stmt(Rc.Rc.emit_tup(Some{rr}, q2, ra2, rb2, dst2))
      }, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, dst2) == p2 : Word(64n)},
               {Sm.Sem.reg_get(regs_f, rr) == Word.zero(64n) : Word(64n)})))):
  RcP.no_double_reuse.step1(~on_call, labs, rr, q1, q2, ra1, rb1, dst1, ra2, rb2, dst2, a1, b1, a2, b2,
    regs, mem, p2, mem_a2, live_bytes, fl2_head, hne_d2_rr, hne_d2_a2, hne_d2_b2, halloc2, halign2, hnn2, hrela2, hrelb2, hfl2,
    RcP.emit_tup_reuse_sound(~on_call, labs, rr, q1, ra1, rb1, dst1, a1, b1,
      regs, mem, live_bytes, fl2_head, hne_d1_rr, hne_d1_a1, hne_d1_b1, hne_rr_a1, hne_rr_b1, halign1, hnn1, hrela1, hrelb1, hfl1))

# Theorem 3.5: `Rc.emit_free_reuse_shell` — `reuse_r == 0` is an exact no-op!
def RcP.emit_free_reuse_shell_zero(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +reuse_r: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hzero: {Sm.Sem.reg_get(regs, reuse_r) == Word.zero(64n) : Word(64n)}
) ->
  {Sm.Sem.exec(~on_call, 2n+ef, Rc.Rc.emit_free_reuse_shell(reuse_r), regs, mem)
    == Sm.Bir.Step.cont{regs, mem} : Sm.Bir.Step}:
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, reuse_r), Word.zero(64n), hzero)
  +s_push = Ir.Bir.do([
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{reuse_r}, 8, Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lo.Lower.w64(72)}, 0}},
    Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lo.Lower.w64(72)}, 0, Ir.Bir.Expr.get{reuse_r}},
    Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])
  LP.LP.sem_exec_if_false(~on_call, 1n+ef, Ir.Bir.Expr.get{reuse_r}, s_push, Ir.Bir.Stmt.nop{}, regs, mem, hcond)

# Theorem 3.6: `Rc.emit_free_reuse_shell` — `reuse_r != 0`:
# Pushes `p = reg[reuse_r]` onto `free_list[2]` at `mem[72]` (storing old head at
# `[p+8]` and `p` at `[72]`), clears `reg[reuse_r] = 0`, and reclaims 24 live bytes
# in `RcP.HeapRC` (`live_bytes -> Nat.sub(live_bytes, 24n)`, `fl2_head -> p`, `reuse_v -> 0`)!
def RcP.emit_free_reuse_shell_nonzero(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +reuse_r: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +live_bytes: Nat, +old_fl2: Word(64n),
  +hnn: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, reuse_r)) == False{} : Bool},
  +hfl: {Sm.Sem.load64(mem, 72n) == old_fl2 : Word(64n)},
  +hge80: {Nat.is_lt(79n, Sm.Sem.addr32(Sm.Sem.reg_get(regs, reuse_r), 0)) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_free_reuse_shell(reuse_r), regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, reuse_r) == Word.zero(64n) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, 72n) == Sm.Sem.reg_get(regs, reuse_r) : Word(64n)},
    LP.LP.And2({Sm.Sem.load64(mem_f, Sm.Sem.addr32(Sm.Sem.reg_get(regs, reuse_r), 8)) == old_fl2 : Word(64n)},
               RcP.HeapRC(mem_f, Nat.sub(live_bytes, 24n), Sm.Sem.reg_get(regs, reuse_r), Sm.Sem.reg_get(regs_f, reuse_r)))))))):
  +p = Sm.Sem.reg_get(regs, reuse_r)
  +m1 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, 8), old_fl2)
  +m2 = Sm.Sem.store64(m1, 72n, p)
  +r1 = Sm.Sem.reg_set(regs, reuse_r, Word.zero(64n))
  +hcond = Equal.cong(Bool, Bool, x => Bool.not(x), Sd.Word.is_zero(64n, p), False{}, hnn)
  +s1 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{reuse_r}, 8, Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lo.Lower.w64(72)}, 0}} : Ir.Bir.Stmt}
  +s2 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lo.Lower.w64(72)}, 0, Ir.Bir.Expr.get{reuse_r}} : Ir.Bir.Stmt}
  +s3 = {Ir.Bir.Stmt.set{reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}} : Ir.Bir.Stmt}
  +e1 = {(%Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(mem, Sm.Sem.addr32(p, 8), w), Sm.Sem.load64(mem, 72n), old_fl2, hfl) :
    BSp.BSp.ExecTo(~on_call, s1, regs, mem, Sm.Bir.Step.cont{regs, _});
    BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{reuse_r}, 8, Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lo.Lower.w64(72)}, 0}, regs, mem)) :
    BSp.BSp.ExecTo(~on_call, s1, regs, mem, Sm.Bir.Step.cont{regs, m1})}
  +e2 = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}, 0, Ir.Bir.Expr.get{reuse_r}, regs, m1)
  +e3 = BSp.BSp.exec_to_set(~on_call, reuse_r, Ir.Bir.Expr.const64{Word.zero(64n)}, regs, m2)
  +e_push = BSp.BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, regs, m1, Sm.Bir.Step.cont{r1, m2}, {==}, e1,
    BSp.BSp.exec_to_seq(~on_call, s2, s3, regs, m1, regs, m2, Sm.Bir.Step.cont{r1, m2}, {==}, e2, e3))
  +e_all = BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.get{reuse_r}, Ir.Bir.Stmt.seq{s1, Ir.Bir.Stmt.seq{s2, s3}},
    Ir.Bir.Stmt.nop{}, regs, mem, Sm.Bir.Step.cont{r1, m2}, hcond, e_push)
  +hld72 = Bp.BirP.load64_store64_same(m1, 72n, p)
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +ha0 = LP.LP.addr32_zero(p)
  +hge80_0 : {Nat.is_lt(80n, 1n+Nat.add(p0, 8n)) == True{} : Bool} =
    BSp.BSp.nat_lt_trans(80n, 1n+p0, 1n+Nat.add(p0, 8n),
      (%ha0 : {Nat.is_lt(79n, _) == True{} : Bool}; hge80),
      (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, Nat.add(p0, 8n)) == True{} : Bool};
       BSp.BSp.nat_lt_add_l(p0, 0n, 8n, {==})))
  +hld_next = Equal.trans(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 8)), Sm.Sem.load64(m1, Sm.Sem.addr32(p, 8)), old_fl2,
    BSp.BSp.load_le_agree_range(8n, m2, m1, Sm.Sem.addr32(p, 8),
      BSp.BSp.store_le_agree_above_range(8n, 8n, m1, 72n, p, Sm.Sem.addr32(p, 8), hge80_0)),
    Bp.BirP.load64_store64_same(mem, Sm.Sem.addr32(p, 8), old_fl2))
  +hrr1 = Bp.BirP.reg_get_set_same(regs, reuse_r, Word.zero(64n))
  (r1, (m2, (e_all, (hrr1, (hld72, (hld_next,
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, reuse_r), Word.zero(64n), hrr1) :
      RcP.HeapRC(m2, Nat.sub(live_bytes, 24n), p, _);
     RcP.heap_rc_empty(m2, Nat.sub(live_bytes, 24n), p, hld72))))))))

# ==============================================================================
# 4. `Rc.adjust_ref` & `Rc.emit_call.self` Halt Propagation
# ==============================================================================

# Theorem 4.1: `Rc.adjust_ref(0n, reg, tmp_r)` emits `rt_dec(reg)`.
def RcP.adjust_ref_zero(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +reg: Nat, +tmp_r: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +rv: Word(64n), +mem2: List<&2, Word(8n)>,
  hdec: {on_call(Em.Emit.fn.rt_dec(), [Sm.Sem.reg_get(regs, reg)], mem) == Sm.Bir.Step.ret{rv, mem2} : Sm.Bir.Step}
) -> BSp.BSp.ExecTo(~on_call, Rc.Rc.adjust_ref(0n, reg, tmp_r), regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tmp_r, rv), mem2}):
  BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_dec(), [Ir.Bir.Expr.get{reg}], tmp_r, regs, mem, rv, mem2, hdec)

# Theorem 4.2: `Rc.adjust_ref(1n, reg, tmp_r)` is `Bir.Stmt.nop{}` — ZERO RC
# overhead on linear Q1 paths (leaves `regs` and `mem` untouched in 1 step)!
def RcP.adjust_ref_one(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ef: Nat, +reg: Nat, +tmp_r: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) ->
  {Rc.Rc.adjust_ref(1n, reg, tmp_r) == Ir.Bir.Stmt.nop{} : Ir.Bir.Stmt} &
  {Sm.Sem.exec(~on_call, 1n+ef, Rc.Rc.adjust_ref(1n, reg, tmp_r), regs, mem) == Sm.Bir.Step.cont{regs, mem} : Sm.Bir.Step}:
  ({==}, {==})

# Iterate `n` calls to `rt_inc(v)` on memory (abstracting `rt_inc` state transition).
def RcP.IterInc(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  n: Nat, +v: Word(64n), +m0: List<&2, Word(8n)>, +mf: List<&2, Word(8n)>
) -> Data:
  match n:
    case 0n:
      {m0 == mf : List<&2, Word(8n)>}
    case 1n+(+k):
      LP.LP.Exists2(Word(64n), rv =>
      LP.LP.Exists2(List<&2, Word(8n)>, m1 =>
        LP.LP.And2({on_call(Em.Emit.fn.rt_inc(), [v], m0) == Sm.Bir.Step.ret{rv, m1} : Sm.Bir.Step},
                   RcP.IterInc(~on_call, k, v, m1, mf))))

def RcP.emit_inc_n_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +k: Nat, +reg: Nat, +tmp_r: Nat,
  +regs: List<&2, Word(64n)>, +r1: List<&2, Word(64n)>, +m0: List<&2, Word(8n)>, +m1: List<&2, Word(8n)>, +mf: List<&2, Word(8n)>,
  +e1: BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_inc(reg, tmp_r), regs, m0, Sm.Bir.Step.cont{r1, m1}),
  rec: LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
         LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_inc_n(k, reg, tmp_r), r1, m1, Sm.Bir.Step.cont{regs_f, mf}),
                    {Sm.Sem.reg_get(regs_f, reg) == Sm.Sem.reg_get(r1, reg) : Word(64n)})),
  +hreg1: {Sm.Sem.reg_get(r1, reg) == Sm.Sem.reg_get(regs, reg) : Word(64n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_inc_n(1n+k, reg, tmp_r), regs, m0, Sm.Bir.Step.cont{regs_f, mf}),
               {Sm.Sem.reg_get(regs_f, reg) == Sm.Sem.reg_get(regs, reg) : Word(64n)})):
  (+regs_f, (e_rec, hreg_f)) = rec
  (regs_f, (BSp.BSp.exec_to_seq(~on_call, Rc.Rc.emit_inc(reg, tmp_r), Rc.Rc.emit_inc_n(k, reg, tmp_r),
    regs, m0, r1, m1, Sm.Bir.Step.cont{regs_f, mf}, {==}, e1, e_rec),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs_f, reg), Sm.Sem.reg_get(r1, reg), Sm.Sem.reg_get(regs, reg), hreg_f, hreg1)))

def RcP.emit_inc_n_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  n: Nat, +reg: Nat, +tmp_r: Nat, +regs: List<&2, Word(64n)>, +m0: List<&2, Word(8n)>, +mf: List<&2, Word(8n)>,
  +hne: {Nat.is_eq(tmp_r, reg) == False{} : Bool},
  hinc: RcP.IterInc(~on_call, n, Sm.Sem.reg_get(regs, reg), m0, mf)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_inc_n(n, reg, tmp_r), regs, m0, Sm.Bir.Step.cont{regs_f, mf}),
               {Sm.Sem.reg_get(regs_f, reg) == Sm.Sem.reg_get(regs, reg) : Word(64n)})):
  match n:
    case 0n:
      (regs, ((%hinc : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.nop{}, regs, m0, Sm.Bir.Step.cont{regs, _});
               BSp.BSp.exec_to_nop(~on_call, regs, m0)), {==}))
    case 1n+(+k):
      (+rv, (+m1, (hcall, hrest))) = hinc
      +r1 = Sm.Sem.reg_set(regs, tmp_r, rv)
      +hreg1 = Bp.BirP.reg_get_set_other(regs, tmp_r, reg, rv)(hne)
      +e1 = BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_inc(), [Ir.Bir.Expr.get{reg}], tmp_r, regs, m0, rv, m1, hcall)
      +hrest1 = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, reg), Sm.Sem.reg_get(regs, reg), hreg1) :
        RcP.IterInc(~on_call, k, _, m1, mf); hrest) : RcP.IterInc(~on_call, k, Sm.Sem.reg_get(r1, reg), m1, mf)}
      RcP.emit_inc_n_sound.join(~on_call, k, reg, tmp_r, regs, r1, m0, m1, mf, e1,
        RcP.emit_inc_n_sound(~on_call, k, reg, tmp_r, r1, m1, mf, hne, hrest1), hreg1)

# Theorem 4.3: `Rc.adjust_ref(2n+k, reg, tmp_r)` executes `(1n+k)` calls to `rt_inc(reg)`!
def RcP.adjust_ref_shared(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +k: Nat, +reg: Nat, +tmp_r: Nat, +regs: List<&2, Word(64n)>, +m0: List<&2, Word(8n)>, +mf: List<&2, Word(8n)>,
  +hne: {Nat.is_eq(tmp_r, reg) == False{} : Bool},
  hinc: RcP.IterInc(~on_call, 1n+k, Sm.Sem.reg_get(regs, reg), m0, mf)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.adjust_ref(2n+k, reg, tmp_r), regs, m0, Sm.Bir.Step.cont{regs_f, mf}),
               {Sm.Sem.reg_get(regs_f, reg) == Sm.Sem.reg_get(regs, reg) : Word(64n)})):
  RcP.emit_inc_n_sound(~on_call, 1n+k, reg, tmp_r, regs, m0, mf, hne, hinc)

# Theorem 4.4a: `Rc.emit_call.self(False{}, ...)` — Wasm callee halt propagation (`dst == 0 -> ret 0`)!
def RcP.emit_call_self_false_halt_zero(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +args_s: Ir.Bir.Stmt, +arg_regs: List<&2, Nat>, +ctx: Lo.LowerCtx, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>, +mem2: List<&2, Word(8n)>,
  e_args: BSp.BSp.ExecTo(~on_call, args_s, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  hcall0: {on_call(fn_idx, Sm.Sem.eval_exprs(Lo.Lower.regs_to_exprs(arg_regs), regs1, mem1), mem1)
           == Sm.Bir.Step.ret{Word.zero(64n), mem2} : Sm.Bir.Step}
) ->
  BSp.BSp.ExecTo(~on_call,
    LP.LP.lower_out_stmt(Rc.Rc.emit_call.self(False{}, fn_idx, args_s, arg_regs, ctx, next_reg)),
    regs, mem, Sm.Bir.Step.ret{Word.zero(64n), mem2}):
  +r2 = Sm.Sem.reg_set(regs1, next_reg, Word.zero(64n))
  +s_call = {Ir.Bir.Stmt.call{fn_idx, Lo.Lower.regs_to_exprs(arg_regs), next_reg} : Ir.Bir.Stmt}
  +s_chk = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}, Ir.Bir.Stmt.nop{}} : Ir.Bir.Stmt}
  +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
    Sm.Sem.reg_get(r2, next_reg), Word.zero(64n), Bp.BirP.reg_get_set_same(regs1, next_reg, Word.zero(64n)))
  +e_call = BSp.BSp.exec_to_call_ret(~on_call, fn_idx, Lo.Lower.regs_to_exprs(arg_regs), next_reg, regs1, mem1, Word.zero(64n), mem2, hcall0)
  +e_chk = BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}},
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}, Ir.Bir.Stmt.nop{}, r2, mem2,
    Sm.Bir.Step.ret{Word.zero(64n), mem2}, hcond, BSp.BSp.exec_to_ret(~on_call, Ir.Bir.Expr.const64{Word.zero(64n)}, r2, mem2))
  BSp.BSp.exec_to_seq(~on_call, args_s, Ir.Bir.Stmt.seq{s_call, s_chk}, regs, mem, regs1, mem1, Sm.Bir.Step.ret{Word.zero(64n), mem2}, {==}, e_args,
    BSp.BSp.exec_to_seq(~on_call, s_call, s_chk, regs1, mem1, r2, mem2, Sm.Bir.Step.ret{Word.zero(64n), mem2}, {==}, e_call, e_chk))

# Theorem 4.4b: `Rc.emit_call.self(False{}, ...)` — non-zero return continues with `reg[dst] = v`!
def RcP.emit_call_self_false_ret_nz(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +args_s: Ir.Bir.Stmt, +arg_regs: List<&2, Nat>, +ctx: Lo.LowerCtx, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>, +v: Word(64n), +mem2: List<&2, Word(8n)>,
  e_args: BSp.BSp.ExecTo(~on_call, args_s, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  hcall: {on_call(fn_idx, Sm.Sem.eval_exprs(Lo.Lower.regs_to_exprs(arg_regs), regs1, mem1), mem1)
          == Sm.Bir.Step.ret{v, mem2} : Sm.Bir.Step},
  hnn: {Sd.Word.is_zero(64n, v) == False{} : Bool}
) ->
  BSp.BSp.ExecTo(~on_call,
    LP.LP.lower_out_stmt(Rc.Rc.emit_call.self(False{}, fn_idx, args_s, arg_regs, ctx, next_reg)),
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, next_reg, v), mem2}):
  +r2 = Sm.Sem.reg_set(regs1, next_reg, v)
  +s_call = {Ir.Bir.Stmt.call{fn_idx, Lo.Lower.regs_to_exprs(arg_regs), next_reg} : Ir.Bir.Stmt}
  +s_chk = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}, Ir.Bir.Stmt.nop{}} : Ir.Bir.Stmt}
  +hcond = Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r2, next_reg)))),
    Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, v))), False{},
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
      Sm.Sem.reg_get(r2, next_reg), v, Bp.BirP.reg_get_set_same(regs1, next_reg, v)),
    Equal.cong(Bool, Bool, x => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(x)), Sd.Word.is_zero(64n, v), False{}, hnn))
  +e_call = BSp.BSp.exec_to_call_ret(~on_call, fn_idx, Lo.Lower.regs_to_exprs(arg_regs), next_reg, regs1, mem1, v, mem2, hcall)
  +e_chk = BSp.BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}},
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}, Ir.Bir.Stmt.nop{}, r2, mem2,
    Sm.Bir.Step.cont{r2, mem2}, hcond, BSp.BSp.exec_to_nop(~on_call, r2, mem2))
  BSp.BSp.exec_to_seq(~on_call, args_s, Ir.Bir.Stmt.seq{s_call, s_chk}, regs, mem, regs1, mem1, Sm.Bir.Step.cont{r2, mem2}, {==}, e_args,
    BSp.BSp.exec_to_seq(~on_call, s_call, s_chk, regs1, mem1, r2, mem2, Sm.Bir.Step.cont{r2, mem2}, {==}, e_call, e_chk))

# Theorem 4.4c: `Rc.emit_call.self(False{}, ...)` — Bir callee halt propagation!
def RcP.emit_call_self_false_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +args_s: Ir.Bir.Stmt, +arg_regs: List<&2, Nat>, +ctx: Lo.LowerCtx, +next_reg: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +mem1: List<&2, Word(8n)>, +st: U32, +mem2: List<&2, Word(8n)>,
  e_args: BSp.BSp.ExecTo(~on_call, args_s, regs, mem, Sm.Bir.Step.cont{regs1, mem1}),
  hhalt: {on_call(fn_idx, Sm.Sem.eval_exprs(Lo.Lower.regs_to_exprs(arg_regs), regs1, mem1), mem1)
          == Sm.Bir.Step.halt{st, mem2} : Sm.Bir.Step}
) ->
  BSp.BSp.ExecTo(~on_call,
    LP.LP.lower_out_stmt(Rc.Rc.emit_call.self(False{}, fn_idx, args_s, arg_regs, ctx, next_reg)),
    regs, mem, Sm.Bir.Step.halt{st, mem2}):
  +s_call = {Ir.Bir.Stmt.call{fn_idx, Lo.Lower.regs_to_exprs(arg_regs), next_reg} : Ir.Bir.Stmt}
  +s_chk = {Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{next_reg}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}, Ir.Bir.Stmt.nop{}} : Ir.Bir.Stmt}
  BSp.BSp.exec_to_seq(~on_call, args_s, Ir.Bir.Stmt.seq{s_call, s_chk}, regs, mem, regs1, mem1, Sm.Bir.Step.halt{st, mem2}, {==}, e_args,
    BSp.BSp.exec_to_seq_halt(~on_call, s_call, s_chk, regs1, mem1, st, mem2,
      BSp.BSp.exec_to_call_halt(~on_call, fn_idx, Lo.Lower.regs_to_exprs(arg_regs), next_reg, regs1, mem1, st, mem2, hhalt)))

# ==============================================================================
# 5. Immortal Word(0..8) Table Arithmetic & `Rc.emit_init_word_dag`
# ==============================================================================

# Address of byte `b: Word(8n)` in the page-0 immortal Word(8) table:
#   `32768 + (pad(8, 56, b) << 7)`
def RcP.tbl_word_addr(+b: Word(8n)) -> Word(64n):
  Word.add(64n, Lo.Lower.w64(32768),
    Sm.Sem.shl_n(7n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))))

# Canonical bit pattern of `RcP.tbl_word_addr(b)`:
#   bits 0..6 = 0, bits 7..14 = b, bit 15 = 1, bits 16..63 = 0.
def RcP.tbl_word_bits(+b: Word(8n)) -> Word(64n):
  Sd.Word.cat(7n, 57n, Word.zero(7n),
    Sd.Word.cat(8n, 49n, b, WCon{True{}, Word.zero(48n)}))

def RcP.w_to_bits_shl_put_zero(m: Nat, +c: Bool) ->
  {RcP.w_to_bits(1n+m, Word.shl.put(1n+m, c, Word.zero(1n+m))) == c <> RcP.rep_false(m) : List<&2, Bool>}:
  match m:
    case 0n: {==}
    case 1n+p:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => c <> l,
        RcP.w_to_bits(1n+p, Word.shl.put(1n+p, False{}, Word.zero(1n+p))), False{} <> RcP.rep_false(p),
        RcP.w_to_bits_shl_put_zero(p, False{}))

def RcP.w_to_bits_shl_put_cat(n: Nat, +m: Nat, +c: Bool, a: Word(n)) ->
  {RcP.w_to_bits(Nat.add(n, 1n+m), Word.shl.put(Nat.add(n, 1n+m), c, Sd.Word.cat(n, 1n+m, a, Word.zero(1n+m))))
    == c <> List.append(&2, Bool, RcP.w_to_bits(n, a), RcP.rep_false(m)) : List<&2, Bool>}:
  match n a:
    case 0n WNil{}:
      RcP.w_to_bits_shl_put_zero(m, c)
    case 1n+p WCon{x, t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => c <> l,
        RcP.w_to_bits(Nat.add(p, 1n+m), Word.shl.put(Nat.add(p, 1n+m), x, Sd.Word.cat(p, 1n+m, t, Word.zero(1n+m)))),
        x <> List.append(&2, Bool, RcP.w_to_bits(p, t), RcP.rep_false(m)),
        RcP.w_to_bits_shl_put_cat(p, m, x, t))

def RcP.shl1_cat_64(n: Nat, +m: Nat, +e: {Nat.add(1n+n, 1n+m) == 64n : Nat}, a: Word(1n+n)) ->
  {RcP.w_to_bits(Nat.add(1n+n, 1n+m), Word.shl(Nat.add(1n+n, 1n+m), Sd.Word.cat(1n+n, 1n+m, a, Word.zero(1n+m))))
    == False{} <> List.append(&2, Bool, RcP.w_to_bits(1n+n, a), RcP.rep_false(m)) : List<&2, Bool>}:
  match a:
    case WCon{x, t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => False{} <> l,
        RcP.w_to_bits(Nat.add(n, 1n+m), Word.shl.put(Nat.add(n, 1n+m), x, Sd.Word.cat(n, 1n+m, t, Word.zero(1n+m)))),
        x <> List.append(&2, Bool, RcP.w_to_bits(n, t), RcP.rep_false(m)),
        RcP.w_to_bits_shl_put_cat(n, m, x, t))

def RcP.shl1_step_64(+k: Nat, +m: Nat, +a: Word(1n+k),
  +he: {RcP.w_to_bits(Nat.add(1n+k, 1n+m), Word.shl(Nat.add(1n+k, 1n+m), Sd.Word.cat(1n+k, 1n+m, a, Word.zero(1n+m))))
        == False{} <> List.append(&2, Bool, RcP.w_to_bits(1n+k, a), RcP.rep_false(m)) : List<&2, Bool>}
) ->
  {RcP.w_to_bits(Nat.add(1n+k, 1n+m), Word.shl(Nat.add(1n+k, 1n+m), Sd.Word.cat(1n+k, 1n+m, a, Word.zero(1n+m))))
    == RcP.w_to_bits(Nat.add(2n+k, m), WCon{False{}, Sd.Word.cat(1n+k, m, a, Word.zero(m))}) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>,
    RcP.w_to_bits(Nat.add(1n+k, 1n+m), Word.shl(Nat.add(1n+k, 1n+m), Sd.Word.cat(1n+k, 1n+m, a, Word.zero(1n+m)))),
    False{} <> List.append(&2, Bool, RcP.w_to_bits(1n+k, a), RcP.rep_false(m)),
    False{} <> RcP.w_to_bits(Nat.add(1n+k, m), Sd.Word.cat(1n+k, m, a, Word.zero(m))),
    he,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => False{} <> l,
      List.append(&2, Bool, RcP.w_to_bits(1n+k, a), RcP.rep_false(m)),
      RcP.w_to_bits(Nat.add(1n+k, m), Sd.Word.cat(1n+k, m, a, Word.zero(m))),
      Equal.sym(List<&2, Bool>,
        RcP.w_to_bits(Nat.add(1n+k, m), Sd.Word.cat(1n+k, m, a, Word.zero(m))),
        List.append(&2, Bool, RcP.w_to_bits(1n+k, a), RcP.rep_false(m)),
        Equal.trans(List<&2, Bool>,
          RcP.w_to_bits(Nat.add(1n+k, m), Sd.Word.cat(1n+k, m, a, Word.zero(m))),
          List.append(&2, Bool, RcP.w_to_bits(1n+k, a), RcP.w_to_bits(m, Word.zero(m))),
          List.append(&2, Bool, RcP.w_to_bits(1n+k, a), RcP.rep_false(m)),
          RcP.w_to_bits_cat(1n+k, m, a, Word.zero(m)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => List.append(&2, Bool, RcP.w_to_bits(1n+k, a), l),
            RcP.w_to_bits(m, Word.zero(m)), RcP.rep_false(m), RcP.w_to_bits_zero(m))))))

def RcP.shl7_byte(+b: Word(8n)) ->
  {Sm.Sem.shl_n(7n, Sd.Word.cat(8n, 56n, b, Word.zero(56n)))
    == Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))) : Word(64n)}:
  +s1 = RcP.w_to_bits_inj(64n, Word.shl(64n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))), WCon{False{}, Sd.Word.cat(8n, 55n, b, Word.zero(55n))},
    RcP.shl1_step_64(7n, 55n, b, RcP.shl1_cat_64(7n, 55n, {==}, b)))
  +s2 = RcP.w_to_bits_inj(64n, Word.shl(64n, WCon{False{}, Sd.Word.cat(8n, 55n, b, Word.zero(55n))}),
    WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 54n, b, Word.zero(54n))}},
    RcP.shl1_step_64(8n, 54n, WCon{False{}, b}, RcP.shl1_cat_64(8n, 54n, {==}, WCon{False{}, b})))
  +s3 = RcP.w_to_bits_inj(64n, Word.shl(64n, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 54n, b, Word.zero(54n))}}),
    WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 53n, b, Word.zero(53n))}}},
    RcP.shl1_step_64(9n, 53n, WCon{False{}, WCon{False{}, b}}, RcP.shl1_cat_64(9n, 53n, {==}, WCon{False{}, WCon{False{}, b}})))
  +s4 = RcP.w_to_bits_inj(64n, Word.shl(64n, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 53n, b, Word.zero(53n))}}}),
    WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 52n, b, Word.zero(52n))}}}},
    RcP.shl1_step_64(10n, 52n, WCon{False{}, WCon{False{}, WCon{False{}, b}}}, RcP.shl1_cat_64(10n, 52n, {==}, WCon{False{}, WCon{False{}, WCon{False{}, b}}})))
  +s5 = RcP.w_to_bits_inj(64n, Word.shl(64n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 52n, b, Word.zero(52n))}}}}),
    WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 51n, b, Word.zero(51n))}}}}},
    RcP.shl1_step_64(11n, 51n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, b}}}}, RcP.shl1_cat_64(11n, 51n, {==}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, b}}}})))
  +s6 = RcP.w_to_bits_inj(64n, Word.shl(64n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 51n, b, Word.zero(51n))}}}}}),
    WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 50n, b, Word.zero(50n))}}}}}},
    RcP.shl1_step_64(12n, 50n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, b}}}}}, RcP.shl1_cat_64(12n, 50n, {==}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, b}}}}})))
  +s7 = RcP.w_to_bits_inj(64n, Word.shl(64n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 50n, b, Word.zero(50n))}}}}}}),
    WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 49n, b, Word.zero(49n))}}}}}}},
    RcP.shl1_step_64(13n, 49n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, b}}}}}}, RcP.shl1_cat_64(13n, 49n, {==}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, b}}}}}})))
  Equal.trans(Word(64n), Sm.Sem.shl_n(7n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
    Sm.Sem.shl_n(6n, WCon{False{}, Sd.Word.cat(8n, 55n, b, Word.zero(55n))}),
    Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shl_n(6n, w),
      Word.shl(64n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))), WCon{False{}, Sd.Word.cat(8n, 55n, b, Word.zero(55n))}, s1),
  Equal.trans(Word(64n), Sm.Sem.shl_n(6n, WCon{False{}, Sd.Word.cat(8n, 55n, b, Word.zero(55n))}),
    Sm.Sem.shl_n(5n, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 54n, b, Word.zero(54n))}}),
    Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shl_n(5n, w),
      Word.shl(64n, WCon{False{}, Sd.Word.cat(8n, 55n, b, Word.zero(55n))}), WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 54n, b, Word.zero(54n))}}, s2),
  Equal.trans(Word(64n), Sm.Sem.shl_n(5n, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 54n, b, Word.zero(54n))}}),
    Sm.Sem.shl_n(4n, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 53n, b, Word.zero(53n))}}}),
    Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shl_n(4n, w),
      Word.shl(64n, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 54n, b, Word.zero(54n))}}),
      WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 53n, b, Word.zero(53n))}}}, s3),
  Equal.trans(Word(64n), Sm.Sem.shl_n(4n, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 53n, b, Word.zero(53n))}}}),
    Sm.Sem.shl_n(3n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 52n, b, Word.zero(52n))}}}}),
    Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shl_n(3n, w),
      Word.shl(64n, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 53n, b, Word.zero(53n))}}}),
      WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 52n, b, Word.zero(52n))}}}}, s4),
  Equal.trans(Word(64n), Sm.Sem.shl_n(3n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 52n, b, Word.zero(52n))}}}}),
    Sm.Sem.shl_n(2n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 51n, b, Word.zero(51n))}}}}}),
    Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shl_n(2n, w),
      Word.shl(64n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 52n, b, Word.zero(52n))}}}}),
      WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 51n, b, Word.zero(51n))}}}}}, s5),
  Equal.trans(Word(64n), Sm.Sem.shl_n(2n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 51n, b, Word.zero(51n))}}}}}),
    Sm.Sem.shl_n(1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 50n, b, Word.zero(50n))}}}}}}),
    Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shl_n(1n, w),
      Word.shl(64n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 51n, b, Word.zero(51n))}}}}}),
      WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Sd.Word.cat(8n, 50n, b, Word.zero(50n))}}}}}}, s6),
    s7))))))

def RcP.adc_cat_zero_l(n: Nat, +m: Nat, b1: Word(n), +a2: Word(m), +b2: Word(m)) ->
  {Word.adc(Nat.add(n, m), Sd.Word.cat(n, m, Word.zero(n), a2), Sd.Word.cat(n, m, b1, b2), False{}, False{})
    == Sd.Word.cat(n, m, b1, Word.adc(m, a2, b2, False{}, False{})) : Word(Nat.add(n, m))}:
  match n b1:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{False{}, r},
        Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, Word.zero(p), a2), Sd.Word.cat(p, m, t, b2), False{}, False{}),
        Sd.Word.cat(p, m, t, Word.adc(m, a2, b2, False{}, False{})),
        RcP.adc_cat_zero_l(p, m, t, a2, b2))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{True{}, r},
        Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, Word.zero(p), a2), Sd.Word.cat(p, m, t, b2), False{}, False{}),
        Sd.Word.cat(p, m, t, Word.adc(m, a2, b2, False{}, False{})),
        RcP.adc_cat_zero_l(p, m, t, a2, b2))

def RcP.sub_cat_zero_r(n: Nat, +m: Nat, a1: Word(n), +a2: Word(m), +b2: Word(m)) ->
  {Word.adc(Nat.add(n, m), Sd.Word.cat(n, m, a1, a2), Sd.Word.cat(n, m, Word.zero(n), b2), True{}, True{})
    == Sd.Word.cat(n, m, a1, Word.adc(m, a2, b2, True{}, True{})) : Word(Nat.add(n, m))}:
  match n a1:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{False{}, r},
        Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, t, a2), Sd.Word.cat(p, m, Word.zero(p), b2), True{}, True{}),
        Sd.Word.cat(p, m, t, Word.adc(m, a2, b2, True{}, True{})),
        RcP.sub_cat_zero_r(p, m, t, a2, b2))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{True{}, r},
        Word.adc(Nat.add(p, m), Sd.Word.cat(p, m, t, a2), Sd.Word.cat(p, m, Word.zero(p), b2), True{}, True{}),
        Sd.Word.cat(p, m, t, Word.adc(m, a2, b2, True{}, True{})),
        RcP.sub_cat_zero_r(p, m, t, a2, b2))

def RcP.cat_assoc_7_8(+b: Word(8n), +hi: Word(49n)) ->
  {Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, hi))
    == Sd.Word.cat(15n, 49n, Sd.Word.cat(7n, 8n, Word.zero(7n), b), hi) : Word(64n)}:
  {==}

# Theorem 5.1: `RcP.tbl_word_addr(b) == RcP.tbl_word_bits(b)` for all `b: Word(8n)`!
def RcP.tbl_word_addr_eq_bits(+b: Word(8n)) ->
  {RcP.tbl_word_addr(b) == RcP.tbl_word_bits(b) : Word(64n)}:
  Equal.trans(Word(64n),
    RcP.tbl_word_addr(b),
    Word.add(64n, Lo.Lower.w64(32768), Sd.Word.cat(15n, 49n, Sd.Word.cat(7n, 8n, Word.zero(7n), b), Word.zero(49n))),
    RcP.tbl_word_bits(b),
    Equal.cong(Word(64n), Word(64n), w => Word.add(64n, Lo.Lower.w64(32768), w),
      Sm.Sem.shl_n(7n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
      Sd.Word.cat(15n, 49n, Sd.Word.cat(7n, 8n, Word.zero(7n), b), Word.zero(49n)),
      RcP.shl7_byte(b)),
    RcP.adc_cat_zero_l(15n, 49n, Sd.Word.cat(7n, 8n, Word.zero(7n), b), WCon{True{}, Word.zero(48n)}, Word.zero(49n)))

# Theorem 5.2: O(1) reverse lookup `(tbl_word_addr(b) - 32768) >> 7 == pad(8, 56, b)`!
def RcP.tbl_word_roundtrip(+b: Word(8n)) ->
  {Sm.Sem.shr_n(7n, Word.sub(64n, RcP.tbl_word_addr(b), Lo.Lower.w64(32768)))
    == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)}:
  +hsub : {Word.sub(64n, RcP.tbl_word_bits(b), Lo.Lower.w64(32768))
           == Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))) : Word(64n)} =
    RcP.sub_cat_zero_r(15n, 49n, Sd.Word.cat(7n, 8n, Word.zero(7n), b), WCon{True{}, Word.zero(48n)}, WCon{True{}, Word.zero(48n)})
  +hshr_eq : {Sm.Sem.shr_n(7n, Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))))
              == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)} =
    Equal.trans(Word(64n),
      Sm.Sem.shr_n(7n, Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n)))),
      RcP.shr_n_gen(64n, 7n, Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n)))),
      Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
      Equal.sym(Word(64n), RcP.shr_n_gen(64n, 7n, Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n)))),
        Sm.Sem.shr_n(7n, Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n)))),
        RcP.shr_n_gen_eq64(7n, Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))))),
      Equal.trans(Word(64n),
        RcP.shr_n_gen(64n, 7n, Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n)))),
        RcP.shr_pad_n(7n, 57n, Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
        Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
        RcP.shr_n_wcon(7n, 56n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
        RcP.w_to_bits_inj(64n,
          RcP.shr_pad_n(7n, 57n, Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
          Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
          Equal.trans(List<&2, Bool>,
            RcP.w_to_bits(64n, RcP.shr_pad_n(7n, 57n, Sd.Word.cat(8n, 49n, b, Word.zero(49n)))),
            List.append(&2, Bool, RcP.w_to_bits(57n, Sd.Word.cat(8n, 49n, b, Word.zero(49n))), RcP.rep_false(7n)),
            RcP.w_to_bits(64n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
            RcP.w_to_bits_shr_pad_n(7n, 57n, Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
            Equal.trans(List<&2, Bool>,
              List.append(&2, Bool, RcP.w_to_bits(57n, Sd.Word.cat(8n, 49n, b, Word.zero(49n))), RcP.rep_false(7n)),
              List.append(&2, Bool, List.append(&2, Bool, RcP.w_to_bits(8n, b), RcP.rep_false(49n)), RcP.rep_false(7n)),
              RcP.w_to_bits(64n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
              Equal.cong(List<&2, Bool>, List<&2, Bool>, l => List.append(&2, Bool, l, RcP.rep_false(7n)),
                RcP.w_to_bits(57n, Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
                List.append(&2, Bool, RcP.w_to_bits(8n, b), RcP.rep_false(49n)),
                Equal.trans(List<&2, Bool>,
                  RcP.w_to_bits(57n, Sd.Word.cat(8n, 49n, b, Word.zero(49n))),
                  List.append(&2, Bool, RcP.w_to_bits(8n, b), RcP.w_to_bits(49n, Word.zero(49n))),
                  List.append(&2, Bool, RcP.w_to_bits(8n, b), RcP.rep_false(49n)),
                  RcP.w_to_bits_cat(8n, 49n, b, Word.zero(49n)),
                  Equal.cong(List<&2, Bool>, List<&2, Bool>, l => List.append(&2, Bool, RcP.w_to_bits(8n, b), l),
                    RcP.w_to_bits(49n, Word.zero(49n)), RcP.rep_false(49n), RcP.w_to_bits_zero(49n)))),
              Equal.trans(List<&2, Bool>,
                List.append(&2, Bool, List.append(&2, Bool, RcP.w_to_bits(8n, b), RcP.rep_false(49n)), RcP.rep_false(7n)),
                List.append(&2, Bool, RcP.w_to_bits(8n, b), RcP.rep_false(56n)),
                RcP.w_to_bits(64n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
                RcP.list_app_assoc_bool(RcP.w_to_bits(8n, b), RcP.rep_false(49n), RcP.rep_false(7n)),
                Equal.sym(List<&2, Bool>,
                  RcP.w_to_bits(64n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
                  List.append(&2, Bool, RcP.w_to_bits(8n, b), RcP.rep_false(56n)),
                  Equal.trans(List<&2, Bool>,
                    RcP.w_to_bits(64n, Sd.Word.cat(8n, 56n, b, Word.zero(56n))),
                    List.append(&2, Bool, RcP.w_to_bits(8n, b), RcP.w_to_bits(56n, Word.zero(56n))),
                    List.append(&2, Bool, RcP.w_to_bits(8n, b), RcP.rep_false(56n)),
                    RcP.w_to_bits_cat(8n, 56n, b, Word.zero(56n)),
                    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => List.append(&2, Bool, RcP.w_to_bits(8n, b), l),
                      RcP.w_to_bits(56n, Word.zero(56n)), RcP.rep_false(56n), RcP.w_to_bits_zero(56n))))))))))
  Equal.trans(Word(64n),
    Sm.Sem.shr_n(7n, Word.sub(64n, RcP.tbl_word_addr(b), Lo.Lower.w64(32768))),
    Sm.Sem.shr_n(7n, Word.sub(64n, RcP.tbl_word_bits(b), Lo.Lower.w64(32768))),
    Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shr_n(7n, Word.sub(64n, w, Lo.Lower.w64(32768))),
      RcP.tbl_word_addr(b), RcP.tbl_word_bits(b), RcP.tbl_word_addr_eq_bits(b)),
    Equal.trans(Word(64n),
      Sm.Sem.shr_n(7n, Word.sub(64n, RcP.tbl_word_bits(b), Lo.Lower.w64(32768))),
      Sm.Sem.shr_n(7n, Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n)))),
      Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
      Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shr_n(7n, w),
        Word.sub(64n, RcP.tbl_word_bits(b), Lo.Lower.w64(32768)),
        Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b, Word.zero(49n))), hsub),
      hshr_eq))

# Predicate matching `Rc.emit_encode_bytes_fast`'s `is_tbl_word` guard:
def RcP.is_tbl_word_cond(+w: Word(64n)) -> Bool:
  Sm.Sem.is_nonzero(Word.and(64n,
    Word.and(64n,
      Sm.Sem.w64_bool(Cmp.is_ge(Word.cmp(64n, w, Lo.Lower.w64(32768)))),
      Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, w, Lo.Lower.w64(65536))))),
    Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, w, Lo.Lower.w64(127))))))

def RcP.cmp_cat_hi_lt(n: Nat, +m: Nat, a: Word(n), b: Word(n), +ha: Word(m), +hb: Word(m),
  hlt: {Word.cmp(m, ha, hb) == LT{} : Cmp}
) -> {Word.cmp(Nat.add(n, m), Sd.Word.cat(n, m, a, ha), Sd.Word.cat(n, m, b, hb)) == LT{} : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      hlt
    case 1n+p WCon{x, ta} WCon{y, tb}:
      +ih = RcP.cmp_cat_hi_lt(p, m, ta, tb, ha, hb, hlt)
      %Equal.sym(Cmp, Word.cmp(Nat.add(p, m), Sd.Word.cat(p, m, ta, ha), Sd.Word.cat(p, m, tb, hb)), LT{}, ih) :
        {Word.cmp.fin(x, y, _) == LT{} : Cmp}
      {==}

def RcP.cmp_cat_hi_gt(n: Nat, +m: Nat, a: Word(n), b: Word(n), +ha: Word(m), +hb: Word(m),
  hgt: {Word.cmp(m, ha, hb) == GT{} : Cmp}
) -> {Word.cmp(Nat.add(n, m), Sd.Word.cat(n, m, a, ha), Sd.Word.cat(n, m, b, hb)) == GT{} : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      hgt
    case 1n+p WCon{x, ta} WCon{y, tb}:
      +ih = RcP.cmp_cat_hi_gt(p, m, ta, tb, ha, hb, hgt)
      %Equal.sym(Cmp, Word.cmp(Nat.add(p, m), Sd.Word.cat(p, m, ta, ha), Sd.Word.cat(p, m, tb, hb)), GT{}, ih) :
        {Word.cmp.fin(x, y, _) == GT{} : Cmp}
      {==}

def RcP.cmp_zero_ge.step(x: Bool, c: Cmp, h: {Cmp.is_ge(c) == True{} : Bool}) ->
  {Cmp.is_ge(Word.cmp.fin(x, False{}, c)) == True{} : Bool}:
  match x c:
    case False{} EQ{}: {==}
    case True{} EQ{}: {==}
    case False{} GT{}: {==}
    case True{} GT{}: {==}
    case _ LT{}: Empty.absurd({Cmp.is_ge(Word.cmp.fin(x, False{}, LT{})) == True{} : Bool}, LP.LP.ft_empty(h))

def RcP.cmp_zero_ge(n: Nat, a: Word(n)) -> {Cmp.is_ge(Word.cmp(n, a, Word.zero(n))) == True{} : Bool}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+(+p) WCon{x, +t}:
      RcP.cmp_zero_ge.step(x, Word.cmp(p, t, Word.zero(p)), RcP.cmp_zero_ge(p, t))

def RcP.cmp_cat_hi_eq(n: Nat, +m: Nat, a: Word(n), b: Word(n), +ha: Word(m), +hb: Word(m),
  heq: {Word.cmp(m, ha, hb) == EQ{} : Cmp}
) -> {Word.cmp(Nat.add(n, m), Sd.Word.cat(n, m, a, ha), Sd.Word.cat(n, m, b, hb)) == Word.cmp(n, a, b) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      heq
    case 1n+p WCon{x, ta} WCon{y, tb}:
      Equal.cong(Cmp, Cmp, c => Word.cmp.fin(x, y, c),
        Word.cmp(Nat.add(p, m), Sd.Word.cat(p, m, ta, ha), Sd.Word.cat(p, m, tb, hb)),
        Word.cmp(p, ta, tb), RcP.cmp_cat_hi_eq(p, m, ta, tb, ha, hb, heq))

def RcP.and_w64_true_parts(a: Bool, b: Bool, c: Bool,
  h: {Sm.Sem.is_nonzero(Word.and(64n, Word.and(64n, Sm.Sem.w64_bool(a), Sm.Sem.w64_bool(b)), Sm.Sem.w64_bool(c))) == True{} : Bool}
) -> {a == True{} : Bool} & {b == True{} : Bool} & {c == True{} : Bool}:
  match a b c:
    case True{} True{} True{}: ({==}, ({==}, {==}))
    case True{} True{} False{}: Empty.absurd({True{} == True{} : Bool} & {True{} == True{} : Bool} & {False{} == True{} : Bool}, LP.LP.ft_empty(h))
    case True{} False{} True{}: Empty.absurd({True{} == True{} : Bool} & {False{} == True{} : Bool} & {True{} == True{} : Bool}, LP.LP.ft_empty(h))
    case True{} False{} False{}: Empty.absurd({True{} == True{} : Bool} & {False{} == True{} : Bool} & {False{} == True{} : Bool}, LP.LP.ft_empty(h))
    case False{} True{} True{}: Empty.absurd({False{} == True{} : Bool} & {True{} == True{} : Bool} & {True{} == True{} : Bool}, LP.LP.ft_empty(h))
    case False{} True{} False{}: Empty.absurd({False{} == True{} : Bool} & {True{} == True{} : Bool} & {False{} == True{} : Bool}, LP.LP.ft_empty(h))
    case False{} False{} True{}: Empty.absurd({False{} == True{} : Bool} & {False{} == True{} : Bool} & {True{} == True{} : Bool}, LP.LP.ft_empty(h))
    case False{} False{} False{}: Empty.absurd({False{} == True{} : Bool} & {False{} == True{} : Bool} & {False{} == True{} : Bool}, LP.LP.ft_empty(h))

def RcP.cmp_zero_eq_zero(n: Nat, w: Word(n), h: {Word.cmp(n, w, Word.zero(n)) == EQ{} : Cmp}) ->
  {w == Word.zero(n) : Word(n)}:
  Ar.le.zero.w(n, w, Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(n, w, Word.zero(n)), EQ{}, h))

def RcP.cmp_lt_one_zero.go(+n: Nat, x: Bool, +t: Word(n), c: Cmp,
  hc: {Word.cmp(n, t, Word.zero(n)) == c : Cmp},
  hlt: {Cmp.is_lt(Word.cmp.fin(x, True{}, Word.cmp(n, t, Word.zero(n)))) == True{} : Bool}
) -> {WCon{x, t} == Word.zero(1n+n) : Word(1n+n)}:
  match x c:
    case False{} EQ{}:
      Equal.cong(Word(n), Word(1n+n), r => WCon{False{}, r}, t, Word.zero(n), RcP.cmp_zero_eq_zero(n, t, hc))
    case True{} EQ{}:
      +hlt2 : {Cmp.is_lt(Word.cmp.fin(True{}, True{}, EQ{})) == True{} : Bool} =
        (%hc : {Cmp.is_lt(Word.cmp.fin(True{}, True{}, _)) == True{} : Bool}; hlt)
      Empty.absurd({WCon{True{}, t} == Word.zero(1n+n) : Word(1n+n)}, LP.LP.ft_empty(hlt2))
    case _ GT{}:
      +hlt2 : {Cmp.is_lt(Word.cmp.fin(x, True{}, GT{})) == True{} : Bool} =
        (%hc : {Cmp.is_lt(Word.cmp.fin(x, True{}, _)) == True{} : Bool}; hlt)
      Empty.absurd({WCon{x, t} == Word.zero(1n+n) : Word(1n+n)}, LP.LP.ft_empty(hlt2))
    case _ LT{}:
      Empty.absurd({WCon{x, t} == Word.zero(1n+n) : Word(1n+n)},
        LP.LP.ft_empty(Equal.trans(Bool, False{}, Cmp.is_ge(Word.cmp(n, t, Word.zero(n))), True{},
          Equal.sym(Bool, Cmp.is_ge(Word.cmp(n, t, Word.zero(n))), False{},
            Equal.cong(Cmp, Bool, q => Cmp.is_ge(q), Word.cmp(n, t, Word.zero(n)), LT{}, hc)),
          RcP.cmp_zero_ge(n, t))))

def RcP.cmp_lt_one_zero(+n: Nat, w: Word(1n+n),
  hlt: {Cmp.is_lt(Word.cmp(1n+n, w, WCon{True{}, Word.zero(n)})) == True{} : Bool}
) -> {w == Word.zero(1n+n) : Word(1n+n)}:
  match w:
    case WCon{x, +t}:
      RcP.cmp_lt_one_zero.go(n, x, t, Word.cmp(n, t, Word.zero(n)), {==}, hlt)

def RcP.cmp_lt_hi_zero.go(+k: Nat, +m: Nat, +lo: Word(k), +hi: Word(1n+m), c: Cmp,
  hc: {Word.cmp(1n+m, hi, WCon{True{}, Word.zero(m)}) == c : Cmp},
  hlt: {Cmp.is_lt(Word.cmp(Nat.add(k, 1n+m), Sd.Word.cat(k, 1n+m, lo, hi),
          Sd.Word.cat(k, 1n+m, Word.zero(k), WCon{True{}, Word.zero(m)}))) == True{} : Bool}
) -> {hi == Word.zero(1n+m) : Word(1n+m)}:
  match c:
    case LT{}:
      RcP.cmp_lt_one_zero(m, hi, Equal.cong(Cmp, Bool, q => Cmp.is_lt(q),
        Word.cmp(1n+m, hi, WCon{True{}, Word.zero(m)}), LT{}, hc))
    case GT{}:
      +hgt = RcP.cmp_cat_hi_gt(k, 1n+m, lo, Word.zero(k), hi, WCon{True{}, Word.zero(m)}, hc)
      Empty.absurd({hi == Word.zero(1n+m) : Word(1n+m)},
        LP.LP.ft_empty(Equal.trans(Bool, False{},
          Cmp.is_lt(Word.cmp(Nat.add(k, 1n+m), Sd.Word.cat(k, 1n+m, lo, hi), Sd.Word.cat(k, 1n+m, Word.zero(k), WCon{True{}, Word.zero(m)}))),
          True{},
          Equal.sym(Bool, Cmp.is_lt(Word.cmp(Nat.add(k, 1n+m), Sd.Word.cat(k, 1n+m, lo, hi), Sd.Word.cat(k, 1n+m, Word.zero(k), WCon{True{}, Word.zero(m)}))),
            False{}, Equal.cong(Cmp, Bool, q => Cmp.is_lt(q),
              Word.cmp(Nat.add(k, 1n+m), Sd.Word.cat(k, 1n+m, lo, hi), Sd.Word.cat(k, 1n+m, Word.zero(k), WCon{True{}, Word.zero(m)})),
              GT{}, hgt)), hlt)))
    case EQ{}:
      +heq = RcP.cmp_cat_hi_eq(k, 1n+m, lo, Word.zero(k), hi, WCon{True{}, Word.zero(m)}, hc)
      +hlt_lo : {Cmp.is_lt(Word.cmp(k, lo, Word.zero(k))) == True{} : Bool} =
        (%heq : {Cmp.is_lt(_) == True{} : Bool}; hlt)
      Empty.absurd({hi == Word.zero(1n+m) : Word(1n+m)},
        LP.LP.ft_empty(Equal.trans(Bool, False{}, Cmp.is_lt(Word.cmp(k, lo, Word.zero(k))), True{},
          Equal.sym(Bool, Cmp.is_lt(Word.cmp(k, lo, Word.zero(k))), False{}, Ar.nlt.zero(k, lo)), hlt_lo)))

def RcP.cmp_lt_hi_zero(k: Nat, +m: Nat, lo: Word(k), +hi: Word(1n+m),
  hlt: {Cmp.is_lt(Word.cmp(Nat.add(k, 1n+m), Sd.Word.cat(k, 1n+m, lo, hi),
          Sd.Word.cat(k, 1n+m, Word.zero(k), WCon{True{}, Word.zero(m)}))) == True{} : Bool}
) -> {hi == Word.zero(1n+m) : Word(1n+m)}:
  RcP.cmp_lt_hi_zero.go(k, m, lo, hi, Word.cmp(1n+m, hi, WCon{True{}, Word.zero(m)}), {==}, hlt)

def RcP.cmp_zero_zero(n: Nat) -> {Word.cmp(n, Word.zero(n), Word.zero(n)) == EQ{} : Cmp}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Cmp, Cmp, c => Word.cmp.fin(False{}, False{}, c),
        Word.cmp(p, Word.zero(p), Word.zero(p)), EQ{}, RcP.cmp_zero_zero(p))

def RcP.w_head(+n: Nat, w: Word(1n+n)) -> Bool:
  match w:
    case WCon{x, _}: x

def RcP.w_tail(+n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{_, t}: t

def RcP.word_and_ones_zero(n: Nat, +m: Nat, a: Word(n), +hi: Word(m),
  hz: {Word.cmp(Nat.add(n, m), Word.and(Nat.add(n, m), Sd.Word.cat(n, m, a, hi), Sd.Word.cat(n, m, Word.not(n, Word.zero(n)), Word.zero(m))), Word.zero(Nat.add(n, m))) == EQ{} : Cmp}
) -> {a == Word.zero(n) : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      +he = RcP.cmp_zero_eq_zero(1n+Nat.add(p, m),
        WCon{False{}, Word.and(Nat.add(p, m), Sd.Word.cat(p, m, t, hi), Sd.Word.cat(p, m, Word.not(p, Word.zero(p)), Word.zero(m)))}, hz)
      +ht = Equal.cong(Word(1n+Nat.add(p, m)), Word(Nat.add(p, m)), w => RcP.w_tail(Nat.add(p, m), w),
        WCon{False{}, Word.and(Nat.add(p, m), Sd.Word.cat(p, m, t, hi), Sd.Word.cat(p, m, Word.not(p, Word.zero(p)), Word.zero(m)))},
        Word.zero(1n+Nat.add(p, m)), he)
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, t, Word.zero(p),
        RcP.word_and_ones_zero(p, m, t, hi,
          Equal.trans(Cmp,
            Word.cmp(Nat.add(p, m), Word.and(Nat.add(p, m), Sd.Word.cat(p, m, t, hi), Sd.Word.cat(p, m, Word.not(p, Word.zero(p)), Word.zero(m))), Word.zero(Nat.add(p, m))),
            Word.cmp(Nat.add(p, m), Word.zero(Nat.add(p, m)), Word.zero(Nat.add(p, m))), EQ{},
            Equal.cong(Word(Nat.add(p, m)), Cmp,
              w => Word.cmp(Nat.add(p, m), w, Word.zero(Nat.add(p, m))),
              Word.and(Nat.add(p, m), Sd.Word.cat(p, m, t, hi), Sd.Word.cat(p, m, Word.not(p, Word.zero(p)), Word.zero(m))),
              Word.zero(Nat.add(p, m)), ht),
            RcP.cmp_zero_zero(Nat.add(p, m)))))
    case 1n+(+p) WCon{True{}, +t}:
      +he = RcP.cmp_zero_eq_zero(1n+Nat.add(p, m),
        WCon{True{}, Word.and(Nat.add(p, m), Sd.Word.cat(p, m, t, hi), Sd.Word.cat(p, m, Word.not(p, Word.zero(p)), Word.zero(m)))}, hz)
      Empty.absurd({WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)},
        LP.LP.tf(Empty, Equal.cong(Word(1n+Nat.add(p, m)), Bool, w => RcP.w_head(Nat.add(p, m), w),
          WCon{True{}, Word.and(Nat.add(p, m), Sd.Word.cat(p, m, t, hi), Sd.Word.cat(p, m, Word.not(p, Word.zero(p)), Word.zero(m)))},
          Word.zero(1n+Nat.add(p, m)), he)))

def RcP.cmp_is_eq_true(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case EQ{}: {==}
    case LT{}: Empty.absurd({LT{} == EQ{} : Cmp}, LP.LP.ft_empty(h))
    case GT{}: Empty.absurd({GT{} == EQ{} : Cmp}, LP.LP.ft_empty(h))

def RcP.bit15_must_be_true(+lo15: Word(15n), b15: Bool,
  hge: {Cmp.is_ge(Word.cmp(64n, Sd.Word.cat(15n, 49n, lo15, WCon{b15, Word.zero(48n)}), Lo.Lower.w64(32768))) == True{} : Bool}
) -> {b15 == True{} : Bool}:
  match b15:
    case True{}: {==}
    case False{}:
      +hlt = RcP.cmp_cat_hi_lt(15n, 49n, lo15, Word.zero(15n), WCon{False{}, Word.zero(48n)}, WCon{True{}, Word.zero(48n)}, {==})
      Empty.absurd({False{} == True{} : Bool},
        LP.LP.ft_empty(Equal.trans(Bool, False{},
          Cmp.is_ge(Word.cmp(64n, Sd.Word.cat(15n, 49n, lo15, WCon{False{}, Word.zero(48n)}), Lo.Lower.w64(32768))),
          True{},
          Equal.sym(Bool, Cmp.is_ge(Word.cmp(64n, Sd.Word.cat(15n, 49n, lo15, WCon{False{}, Word.zero(48n)}), Lo.Lower.w64(32768))),
            False{}, Equal.cong(Cmp, Bool, q => Cmp.is_ge(q),
              Word.cmp(64n, Sd.Word.cat(15n, 49n, lo15, WCon{False{}, Word.zero(48n)}), Lo.Lower.w64(32768)),
              LT{}, hlt)), hge)))

def RcP.cat_7_8_1_48(+lo7: Word(7n), +b8: Word(8n), +b15: Bool, +hi48: Word(48n)) ->
  {Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48}))
    == Sd.Word.cat(16n, 48n, Sd.Word.cat(7n, 9n, lo7, Sd.Word.cat(8n, 1n, b8, WCon{b15, WNil{}})), hi48) : Word(64n)}:
  +lo16 = Sd.Word.cat(7n, 9n, lo7, Sd.Word.cat(8n, 1n, b8, WCon{b15, WNil{}}))
  +mid = List.append(&2, Bool, RcP.w_to_bits(7n, lo7), List.append(&2, Bool, RcP.w_to_bits(8n, b8), b15 <> RcP.w_to_bits(48n, hi48)))
  +el : {RcP.w_to_bits(64n, Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48}))) == mid : List<&2, Bool>} =
    Equal.trans(List<&2, Bool>,
      RcP.w_to_bits(64n, Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48}))),
      List.append(&2, Bool, RcP.w_to_bits(7n, lo7), RcP.w_to_bits(57n, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48}))), mid,
      RcP.w_to_bits_cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => List.append(&2, Bool, RcP.w_to_bits(7n, lo7), l),
        RcP.w_to_bits(57n, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})),
        List.append(&2, Bool, RcP.w_to_bits(8n, b8), b15 <> RcP.w_to_bits(48n, hi48)),
        RcP.w_to_bits_cat(8n, 49n, b8, WCon{b15, hi48})))
  +elo16 : {RcP.w_to_bits(16n, lo16) == List.append(&2, Bool, RcP.w_to_bits(7n, lo7), List.append(&2, Bool, RcP.w_to_bits(8n, b8), [b15])) : List<&2, Bool>} =
    Equal.trans(List<&2, Bool>,
      RcP.w_to_bits(16n, lo16),
      List.append(&2, Bool, RcP.w_to_bits(7n, lo7), RcP.w_to_bits(9n, Sd.Word.cat(8n, 1n, b8, WCon{b15, WNil{}}))),
      List.append(&2, Bool, RcP.w_to_bits(7n, lo7), List.append(&2, Bool, RcP.w_to_bits(8n, b8), [b15])),
      RcP.w_to_bits_cat(7n, 9n, lo7, Sd.Word.cat(8n, 1n, b8, WCon{b15, WNil{}})),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => List.append(&2, Bool, RcP.w_to_bits(7n, lo7), l),
        RcP.w_to_bits(9n, Sd.Word.cat(8n, 1n, b8, WCon{b15, WNil{}})),
        List.append(&2, Bool, RcP.w_to_bits(8n, b8), [b15]),
        RcP.w_to_bits_cat(8n, 1n, b8, WCon{b15, WNil{}})))
  +er : {RcP.w_to_bits(64n, Sd.Word.cat(16n, 48n, lo16, hi48)) == mid : List<&2, Bool>} =
    Equal.trans(List<&2, Bool>,
      RcP.w_to_bits(64n, Sd.Word.cat(16n, 48n, lo16, hi48)),
      List.append(&2, Bool, RcP.w_to_bits(16n, lo16), RcP.w_to_bits(48n, hi48)), mid,
      RcP.w_to_bits_cat(16n, 48n, lo16, hi48),
      Equal.trans(List<&2, Bool>,
        List.append(&2, Bool, RcP.w_to_bits(16n, lo16), RcP.w_to_bits(48n, hi48)),
        List.append(&2, Bool, List.append(&2, Bool, RcP.w_to_bits(7n, lo7), List.append(&2, Bool, RcP.w_to_bits(8n, b8), [b15])), RcP.w_to_bits(48n, hi48)),
        mid,
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => List.append(&2, Bool, l, RcP.w_to_bits(48n, hi48)),
          RcP.w_to_bits(16n, lo16), List.append(&2, Bool, RcP.w_to_bits(7n, lo7), List.append(&2, Bool, RcP.w_to_bits(8n, b8), [b15])), elo16),
        Equal.trans(List<&2, Bool>,
          List.append(&2, Bool, List.append(&2, Bool, RcP.w_to_bits(7n, lo7), List.append(&2, Bool, RcP.w_to_bits(8n, b8), [b15])), RcP.w_to_bits(48n, hi48)),
          List.append(&2, Bool, RcP.w_to_bits(7n, lo7), List.append(&2, Bool, List.append(&2, Bool, RcP.w_to_bits(8n, b8), [b15]), RcP.w_to_bits(48n, hi48))),
          mid,
          RcP.list_app_assoc_bool(RcP.w_to_bits(7n, lo7), List.append(&2, Bool, RcP.w_to_bits(8n, b8), [b15]), RcP.w_to_bits(48n, hi48)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => List.append(&2, Bool, RcP.w_to_bits(7n, lo7), l),
            List.append(&2, Bool, List.append(&2, Bool, RcP.w_to_bits(8n, b8), [b15]), RcP.w_to_bits(48n, hi48)),
            List.append(&2, Bool, RcP.w_to_bits(8n, b8), b15 <> RcP.w_to_bits(48n, hi48)),
            RcP.list_app_assoc_bool(RcP.w_to_bits(8n, b8), [b15], RcP.w_to_bits(48n, hi48))))))
  RcP.w_to_bits_inj(64n,
    Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})),
    Sd.Word.cat(16n, 48n, lo16, hi48),
    Equal.trans(List<&2, Bool>,
      RcP.w_to_bits(64n, Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48}))), mid,
      RcP.w_to_bits(64n, Sd.Word.cat(16n, 48n, lo16, hi48)), el,
      Equal.sym(List<&2, Bool>, RcP.w_to_bits(64n, Sd.Word.cat(16n, 48n, lo16, hi48)), mid, er)))

def RcP.is_tbl_word_extract.of(
  +lo7: Word(7n), +b8: Word(8n), +b15: Bool, +hi48: Word(48n),
  hge: {Cmp.is_ge(Word.cmp(64n, Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})), Lo.Lower.w64(32768))) == True{} : Bool},
  hlt: {Cmp.is_lt(Word.cmp(64n, Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})), Lo.Lower.w64(65536))) == True{} : Bool},
  hand: {Sd.Word.is_zero(64n, Word.and(64n, Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})), Lo.Lower.w64(127))) == True{} : Bool}
) ->
  {Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})) == RcP.tbl_word_addr(b8) : Word(64n)}:
  +hlo7 : {lo7 == Word.zero(7n) : Word(7n)} =
    RcP.word_and_ones_zero(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48}),
      RcP.cmp_is_eq_true(Word.cmp(64n, Word.and(64n, Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})), Lo.Lower.w64(127)), Word.zero(64n)), hand))
  +lo16 = Sd.Word.cat(7n, 9n, lo7, Sd.Word.cat(8n, 1n, b8, WCon{b15, WNil{}}))
  +hhi48 : {hi48 == Word.zero(48n) : Word(48n)} =
    RcP.cmp_lt_hi_zero(16n, 47n, lo16, hi48,
      (%RcP.cat_7_8_1_48(lo7, b8, b15, hi48) :
        {Cmp.is_lt(Word.cmp(64n, _, Lo.Lower.w64(65536))) == True{} : Bool}; hlt))
  +hge2 : {Cmp.is_ge(Word.cmp(64n, Sd.Word.cat(15n, 49n, Sd.Word.cat(7n, 8n, Word.zero(7n), b8), WCon{b15, Word.zero(48n)}), Lo.Lower.w64(32768))) == True{} : Bool} =
    (%hlo7 : {Cmp.is_ge(Word.cmp(64n, Sd.Word.cat(7n, 57n, _, Sd.Word.cat(8n, 49n, b8, WCon{b15, Word.zero(48n)})), Lo.Lower.w64(32768))) == True{} : Bool};
     %hhi48 : {Cmp.is_ge(Word.cmp(64n, Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, _})), Lo.Lower.w64(32768))) == True{} : Bool}; hge)
  +hb15 : {b15 == True{} : Bool} =
    RcP.bit15_must_be_true(Sd.Word.cat(7n, 8n, Word.zero(7n), b8), b15, hge2)
  Equal.trans(Word(64n),
    Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})),
    RcP.tbl_word_bits(b8),
    RcP.tbl_word_addr(b8),
    (%Equal.sym(Word(7n), lo7, Word.zero(7n), hlo7) : {Sd.Word.cat(7n, 57n, _, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})) == RcP.tbl_word_bits(b8) : Word(64n)};
     %Equal.sym(Bool, b15, True{}, hb15) : {Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b8, WCon{_, hi48})) == RcP.tbl_word_bits(b8) : Word(64n)};
     %Equal.sym(Word(48n), hi48, Word.zero(48n), hhi48) : {Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(8n, 49n, b8, WCon{True{}, _})) == RcP.tbl_word_bits(b8) : Word(64n)};
     {==}),
    Equal.sym(Word(64n), RcP.tbl_word_addr(b8), RcP.tbl_word_bits(b8), RcP.tbl_word_addr_eq_bits(b8)))

# Theorem 5.3: ANY 64-bit word `w` satisfying `is_tbl_word` is EXACTLY
# `RcP.tbl_word_addr(b)` for some `b: Word(8n)`, AND `(w - 32768) >> 7 == pad(8, 56, b)`!
def RcP.is_tbl_word_extract.fin(
  +lo7: Word(7n), +b8: Word(8n), +b15: Bool, +hi48: Word(48n), +w: Word(64n),
  +heq: {w == Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})) : Word(64n)},
  parts: {Cmp.is_ge(Word.cmp(64n, Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})), Lo.Lower.w64(32768))) == True{} : Bool} &
         {Cmp.is_lt(Word.cmp(64n, Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})), Lo.Lower.w64(65536))) == True{} : Bool} &
         {Sd.Word.is_zero(64n, Word.and(64n, Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48})), Lo.Lower.w64(127))) == True{} : Bool}
) ->
  LP.LP.Exists2(Word(8n), b =>
    LP.LP.And2({w == RcP.tbl_word_addr(b) : Word(64n)},
               {Sm.Sem.shr_n(7n, Word.sub(64n, w, Lo.Lower.w64(32768))) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})):
  (hge, (hlt, hand)) = parts
  +w_c = Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48}))
  +hw_tbl : {w == RcP.tbl_word_addr(b8) : Word(64n)} =
    Equal.trans(Word(64n), w, w_c, RcP.tbl_word_addr(b8), heq,
      RcP.is_tbl_word_extract.of(lo7, b8, b15, hi48, hge, hlt, hand))
  (b8, (hw_tbl,
    Equal.trans(Word(64n),
      Sm.Sem.shr_n(7n, Word.sub(64n, w, Lo.Lower.w64(32768))),
      Sm.Sem.shr_n(7n, Word.sub(64n, RcP.tbl_word_addr(b8), Lo.Lower.w64(32768))),
      Sd.Word.cat(8n, 56n, b8, Word.zero(56n)),
      Equal.cong(Word(64n), Word(64n), u => Sm.Sem.shr_n(7n, Word.sub(64n, u, Lo.Lower.w64(32768))),
        w, RcP.tbl_word_addr(b8), hw_tbl),
      RcP.tbl_word_roundtrip(b8))))

def RcP.is_tbl_word_extract.split(
  +lo7: Word(7n), +b8: Word(8n), hi49: Word(49n),
  +w: Word(64n),
  +heq: {w == Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, hi49)) : Word(64n)},
  h: {RcP.is_tbl_word_cond(w) == True{} : Bool}
) ->
  LP.LP.Exists2(Word(8n), b =>
    LP.LP.And2({w == RcP.tbl_word_addr(b) : Word(64n)},
               {Sm.Sem.shr_n(7n, Word.sub(64n, w, Lo.Lower.w64(32768))) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})):
  match hi49:
    case WCon{+b15, +hi48}:
      +w_c = Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, WCon{b15, hi48}))
      +h2 : {RcP.is_tbl_word_cond(w_c) == True{} : Bool} =
        (%heq : {RcP.is_tbl_word_cond(_) == True{} : Bool}; h)
      RcP.is_tbl_word_extract.fin(lo7, b8, b15, hi48, w, heq,
        RcP.and_w64_true_parts(
          Cmp.is_ge(Word.cmp(64n, w_c, Lo.Lower.w64(32768))),
          Cmp.is_lt(Word.cmp(64n, w_c, Lo.Lower.w64(65536))),
          Sd.Word.is_zero(64n, Word.and(64n, w_c, Lo.Lower.w64(127))), h2))

def RcP.is_tbl_word_extract(
  +w: Word(64n),
  h: {RcP.is_tbl_word_cond(w) == True{} : Bool}
) ->
  LP.LP.Exists2(Word(8n), b =>
    LP.LP.And2({w == RcP.tbl_word_addr(b) : Word(64n)},
               {Sm.Sem.shr_n(7n, Word.sub(64n, w, Lo.Lower.w64(32768))) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})):
  +lo7 = Sd.Word.low(7n, 57n, w)
  +hi57 = Sd.Word.high(7n, 57n, w)
  +b8 = Sd.Word.low(8n, 49n, hi57)
  +hi49 = Sd.Word.high(8n, 49n, hi57)
  +heq : {w == Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, hi49)) : Word(64n)} =
    Equal.trans(Word(64n), w, Sd.Word.cat(7n, 57n, lo7, hi57),
      Sd.Word.cat(7n, 57n, lo7, Sd.Word.cat(8n, 49n, b8, hi49)),
      Equal.sym(Word(64n), Sd.Word.cat(7n, 57n, lo7, hi57), w, Bp.BirP.word_cat_low_high(7n, 57n, w)),
      Equal.cong(Word(57n), Word(64n), r => Sd.Word.cat(7n, 57n, lo7, r),
        hi57, Sd.Word.cat(8n, 49n, b8, hi49),
        Equal.sym(Word(57n), Sd.Word.cat(8n, 49n, b8, hi49), hi57, Bp.BirP.word_cat_low_high(8n, 49n, hi57))))
  RcP.is_tbl_word_extract.split(lo7, b8, hi49, w, heq, h)

def RcP.PAGE0_END() -> Nat:
  U32.to_nat(65536)

# Theorem 5.4: `Rc.emit_init_word_dag` fast path — when `mem[512] != 0`, it is a 2-step no-op!
def RcP.init_word_dag_already_init(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hflg: {Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)) == False{} : Bool}
) -> BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_init_word_dag(tmp_base), regs, mem, Sm.Bir.Step.cont{regs, mem}):
  +hcond = Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)),
    Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)), False{}, hflg)
  BSp.BSp.exec_to_if_false(~on_call,
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lo.Lower.w64(512)}, 0}},
    Ir.Bir.do([
      Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(256)}, Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
      Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(280)}, Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
      Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(304)}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
      Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(328)}, Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
      Ir.Bir.do([
        Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
        Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(304)}},
        Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(4096)}},
        Ir.Bir.Stmt.while{
          Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
          Ir.Bir.do([
            Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
            Ir.Bir.Stmt.while{
              Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{1n+tmp_base}},
              Ir.Bir.do([
                Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
                  Ir.Bir.Expr.get{3n+tmp_base},
                  Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
                Ir.Bir.Stmt.if{
                  Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                  Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(280)}},
                  Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}}
                },
                Rc.Rc.emit_write_imm_wcon(5n+tmp_base, Ir.Bir.Expr.get{6n+tmp_base},
                  Ir.Bir.Expr.op{Ir.Bir.Op.add{},
                    Ir.Bir.Expr.get{2n+tmp_base},
                    Ir.Bir.Expr.op{Ir.Bir.Op.mul{},
                      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                      Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}),
                Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
              ])
            },
            Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.get{3n+tmp_base}},
            Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
              Ir.Bir.Expr.get{3n+tmp_base},
              Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
            Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
            Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
          ])
        }
      ]),
      Ir.Bir.do([
        Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
        Ir.Bir.Stmt.while{
          Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}},
          Ir.Bir.do([
            Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
              Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
              Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
            Ir.Bir.Stmt.if{
              Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
              Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(280)}},
              Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}}
            },
            Rc.Rc.emit_write_imm_wcon(5n+tmp_base, Ir.Bir.Expr.get{6n+tmp_base},
              Ir.Bir.Expr.op{Ir.Bir.Op.add{},
                Ir.Bir.Expr.get{2n+tmp_base},
                Ir.Bir.Expr.op{Ir.Bir.Op.mul{},
                  Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                  Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}),
            Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
          ])
        }
      ]),
      Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lo.Lower.w64(512)}, 0, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}
    ]),
    Ir.Bir.Stmt.nop{}, regs, mem, Sm.Bir.Step.cont{regs, mem}, hcond, BSp.BSp.exec_to_nop(~on_call, regs, mem))

# --- 5B. Immortal Tup/WCon Writes & First-Run `Rc.emit_init_word_dag` Soundness ---

# Drop the first `n` bytes of memory so `MemAgreeAbove` is a first-class `Data` equality!
def RcP.mem_drop(n: Nat, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n xs:
    case 0n ys: ys
    case 1n+_ Nil{}: Nil{}
    case 1n+p Con{_, t}: RcP.mem_drop(p, t)

def RcP.MemAgreeAbove(+m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +lo: Nat) -> Data:
  {RcP.mem_drop(lo, m1) == RcP.mem_drop(lo, m2) : List<&2, Word(8n)>}

def RcP.mem_drop_add(a: Nat, xs: List<&2, Word(8n)>, +b: Nat) ->
  {RcP.mem_drop(Nat.add(a, b), xs) == RcP.mem_drop(b, RcP.mem_drop(a, xs)) : List<&2, Word(8n)>}:
  match a xs:
    case 0n _: {==}
    case 1n+p Nil{}:
      match b:
        case 0n: {==}
        case 1n+_: {==}
    case 1n+p Con{_, t}:
      RcP.mem_drop_add(p, t, b)

def RcP.mem_drop_byte_get(lo: Nat, m: List<&2, Word(8n)>, a: Nat) ->
  {Sm.Sem.byte_get(m, Nat.add(lo, a)) == Sm.Sem.byte_get(RcP.mem_drop(lo, m), a) : Word(8n)}:
  match lo m:
    case 0n _: {==}
    case 1n+p Nil{}:
      match a:
        case 0n: {==}
        case 1n+_: {==}
    case 1n+p Con{_, t}:
      RcP.mem_drop_byte_get(p, t, a)

def RcP.nat_add_sub_le(lo: Nat, a: Nat, h: {Nat.is_lt(lo, 1n+a) == True{} : Bool}) ->
  {Nat.add(lo, Nat.sub(a, lo)) == a : Nat}:
  match lo a:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n 0n: Empty.absurd({1n == 0n : Nat}, LP.LP.ft_empty(h))
    case 2n+p 0n: Empty.absurd({2n+Nat.add(p, 0n) == 0n : Nat}, LP.LP.ft_empty(h))
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, Nat.sub(q, p)), q, RcP.nat_add_sub_le(p, q, h))

def RcP.mem_agree_above_get(
  +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +lo: Nat, +a: Nat,
  +hag: RcP.MemAgreeAbove(m1, m2, lo),
  +hle: {Nat.is_lt(lo, 1n+a) == True{} : Bool}
) -> {Sm.Sem.byte_get(m1, a) == Sm.Sem.byte_get(m2, a) : Word(8n)}:
  +es = RcP.nat_add_sub_le(lo, a, hle)
  %es : {Sm.Sem.byte_get(m1, _) == Sm.Sem.byte_get(m2, _) : Word(8n)}
  Equal.trans(Word(8n), Sm.Sem.byte_get(m1, Nat.add(lo, Nat.sub(a, lo))),
    Sm.Sem.byte_get(RcP.mem_drop(lo, m1), Nat.sub(a, lo)), Sm.Sem.byte_get(m2, Nat.add(lo, Nat.sub(a, lo))),
    RcP.mem_drop_byte_get(lo, m1, Nat.sub(a, lo)),
    Equal.trans(Word(8n), Sm.Sem.byte_get(RcP.mem_drop(lo, m1), Nat.sub(a, lo)),
      Sm.Sem.byte_get(RcP.mem_drop(lo, m2), Nat.sub(a, lo)), Sm.Sem.byte_get(m2, Nat.add(lo, Nat.sub(a, lo))),
      Equal.cong(List<&2, Word(8n)>, Word(8n), xs => Sm.Sem.byte_get(xs, Nat.sub(a, lo)),
        RcP.mem_drop(lo, m1), RcP.mem_drop(lo, m2), hag),
      Equal.sym(Word(8n), Sm.Sem.byte_get(m2, Nat.add(lo, Nat.sub(a, lo))),
        Sm.Sem.byte_get(RcP.mem_drop(lo, m2), Nat.sub(a, lo)), RcP.mem_drop_byte_get(lo, m2, Nat.sub(a, lo)))))

def RcP.mem_agree_above_refl(+m: List<&2, Word(8n)>, +lo: Nat) -> RcP.MemAgreeAbove(m, m, lo):
  {==}

def RcP.mem_agree_above_trans(
  +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +m3: List<&2, Word(8n)>, +lo: Nat,
  h12: RcP.MemAgreeAbove(m1, m2, lo), h23: RcP.MemAgreeAbove(m2, m3, lo)
) -> RcP.MemAgreeAbove(m1, m3, lo):
  Equal.trans(List<&2, Word(8n)>, RcP.mem_drop(lo, m1), RcP.mem_drop(lo, m2), RcP.mem_drop(lo, m3), h12, h23)

def RcP.mem_agree_above_weaken(
  +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +lo1: Nat, +lo2: Nat,
  +hle: {Nat.is_lt(lo1, 1n+lo2) == True{} : Bool},
  h: RcP.MemAgreeAbove(m1, m2, lo1)
) -> RcP.MemAgreeAbove(m1, m2, lo2):
  +es = RcP.nat_add_sub_le(lo1, lo2, hle)
  %es : {RcP.mem_drop(_, m1) == RcP.mem_drop(_, m2) : List<&2, Word(8n)>}
  Equal.trans(List<&2, Word(8n)>, RcP.mem_drop(Nat.add(lo1, Nat.sub(lo2, lo1)), m1),
    RcP.mem_drop(Nat.sub(lo2, lo1), RcP.mem_drop(lo1, m1)), RcP.mem_drop(Nat.add(lo1, Nat.sub(lo2, lo1)), m2),
    RcP.mem_drop_add(lo1, m1, Nat.sub(lo2, lo1)),
    Equal.trans(List<&2, Word(8n)>, RcP.mem_drop(Nat.sub(lo2, lo1), RcP.mem_drop(lo1, m1)),
      RcP.mem_drop(Nat.sub(lo2, lo1), RcP.mem_drop(lo1, m2)), RcP.mem_drop(Nat.add(lo1, Nat.sub(lo2, lo1)), m2),
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => RcP.mem_drop(Nat.sub(lo2, lo1), xs),
        RcP.mem_drop(lo1, m1), RcP.mem_drop(lo1, m2), h),
      Equal.sym(List<&2, Word(8n)>, RcP.mem_drop(Nat.add(lo1, Nat.sub(lo2, lo1)), m2),
        RcP.mem_drop(Nat.sub(lo2, lo1), RcP.mem_drop(lo1, m2)), RcP.mem_drop_add(lo1, m2, Nat.sub(lo2, lo1)))))

def RcP.mem_drop_byte_set_below(lo: Nat, addr: Nat, mem: List<&2, Word(8n)>, +b: Word(8n),
  hlt: {Nat.is_lt(addr, lo) == True{} : Bool}
) -> {RcP.mem_drop(lo, Sm.Sem.byte_set(mem, addr, b)) == RcP.mem_drop(lo, mem) : List<&2, Word(8n)>}:
  match lo addr mem:
    case 0n 0n _: Empty.absurd({Sm.Sem.byte_set(mem, 0n, b) == mem : List<&2, Word(8n)>}, LP.LP.ft_empty(hlt))
    case 0n 1n+q _: Empty.absurd({Sm.Sem.byte_set(mem, 1n+q, b) == mem : List<&2, Word(8n)>}, LP.LP.ft_empty(hlt))
    case 1n 0n Nil{}: {==}
    case 2n+_ 0n Nil{}: {==}
    case 1n+p 0n Con{_, _}: {==}
    case 1n+p 1n+q Nil{}:
      RcP.mem_drop_byte_set_below(p, q, Nil{}, b, hlt)
    case 1n+p 1n+q Con{_, t}:
      RcP.mem_drop_byte_set_below(p, q, t, b, hlt)

def RcP.store_le_agree_above(
  k: Nat, +mem: List<&2, Word(8n)>, +addr: Nat, +v: Word(Nat.mul(k, 8n)), +lo: Nat,
  +hfit: {Nat.is_lt(Nat.add(addr, k), 1n+lo) == True{} : Bool}
) -> RcP.MemAgreeAbove(Sm.Sem.store_le(k, mem, addr, v), mem, lo):
  match k v:
    case 0n WNil{}:
      {==}
    case 1n+(+p) +vv:
      +b = Sd.Word.low(8n, Nat.mul(p, 8n), vv)
      +rest = Sd.Word.high(8n, Nat.mul(p, 8n), vv)
      +m1 = Sm.Sem.byte_set(mem, addr, b)
      Equal.trans(List<&2, Word(8n)>,
        RcP.mem_drop(lo, Sm.Sem.store_le(p, m1, 1n+addr, rest)),
        RcP.mem_drop(lo, m1), RcP.mem_drop(lo, mem),
        RcP.store_le_agree_above(p, m1, 1n+addr, rest, lo, LP.LP.lt_succ_shift(addr, p, lo, hfit)),
        RcP.mem_drop_byte_set_below(lo, addr, mem, b, LP.LP.lt_base_from_add(addr, p, lo, hfit)))

def RcP.store64_agree_below(
  +mem: List<&2, Word(8n)>, +addr: Nat, +v: Word(64n), +bound: Nat,
  +hle: {Nat.is_lt(bound, 1n+addr) == True{} : Bool}
) -> BSp.BSp.MemAgreeBelow(Sm.Sem.store64(mem, addr, v), mem, bound):
  BSp.BSp.store_le_agree_below.go(8n, mem, addr, v, bound, hle)

def RcP.store64_agree_above(
  +mem: List<&2, Word(8n)>, +addr: Nat, +v: Word(64n), +lo: Nat,
  +hfit: {Nat.is_lt(Nat.add(addr, 8n), 1n+lo) == True{} : Bool}
) -> RcP.MemAgreeAbove(Sm.Sem.store64(mem, addr, v), mem, lo):
  RcP.store_le_agree_above(8n, mem, addr, v, lo, hfit)

def RcP.load_le_agree_above(
  k: Nat, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +addr: Nat, +lo: Nat,
  +hag: RcP.MemAgreeAbove(m1, m2, lo),
  +hle: {Nat.is_lt(lo, 1n+addr) == True{} : Bool}
) -> {Sm.Sem.load_le(k, m1, addr) == Sm.Sem.load_le(k, m2, addr) : Word(Nat.mul(k, 8n))}:
  match k:
    case 0n: {==}
    case 1n+(+p):
      +hb = RcP.mem_agree_above_get(m1, m2, lo, addr, hag, hle)
      +hr = RcP.load_le_agree_above(p, m1, m2, 1n+addr, lo, hag, BSp.BSp.nat_le_trans(lo, addr, 1n+addr, hle, BSp.BSp.nat_lt_plus(1n, addr)))
      Equal.trans(Word(Nat.add(8n, Nat.mul(p, 8n))),
        Sd.Word.cat(8n, Nat.mul(p, 8n), Sm.Sem.byte_get(m1, addr), Sm.Sem.load_le(p, m1, 1n+addr)),
        Sd.Word.cat(8n, Nat.mul(p, 8n), Sm.Sem.byte_get(m2, addr), Sm.Sem.load_le(p, m1, 1n+addr)),
        Sd.Word.cat(8n, Nat.mul(p, 8n), Sm.Sem.byte_get(m2, addr), Sm.Sem.load_le(p, m2, 1n+addr)),
        Equal.cong(Word(8n), Word(Nat.add(8n, Nat.mul(p, 8n))), b => Sd.Word.cat(8n, Nat.mul(p, 8n), b, Sm.Sem.load_le(p, m1, 1n+addr)),
          Sm.Sem.byte_get(m1, addr), Sm.Sem.byte_get(m2, addr), hb),
        Equal.cong(Word(Nat.mul(p, 8n)), Word(Nat.add(8n, Nat.mul(p, 8n))), r => Sd.Word.cat(8n, Nat.mul(p, 8n), Sm.Sem.byte_get(m2, addr), r),
          Sm.Sem.load_le(p, m1, 1n+addr), Sm.Sem.load_le(p, m2, 1n+addr), hr))

# Immortal Tup memory helper: writes `[p..p+24)` with `rc == 0` header, `va`, `vb`.
def RcP.imm_tup_mem(+mem: List<&2, Word(8n)>, +p: Word(64n), +va: Word(64n), +vb: Word(64n)) -> List<&2, Word(8n)>:
  Sm.Sem.store64(Sm.Sem.store64(Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr()),
    Sm.Sem.addr32(p, 8), va), Sm.Sem.addr32(p, 16), vb)

def RcP.imm_tup_mem_agree_below(
  +mem: List<&2, Word(8n)>, +p: Word(64n), +va: Word(64n), +vb: Word(64n)
) -> BSp.BSp.MemAgreeBelow(RcP.imm_tup_mem(mem, p, va, vb), mem, Sm.Sem.addr32(p, 0)):
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +ha0 = LP.LP.addr32_zero(p)
  +m1 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr())
  +m2 = Sm.Sem.store64(m1, Sm.Sem.addr32(p, 8), va)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 16), vb)
  +h1 = RcP.store64_agree_below(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr(), Sm.Sem.addr32(p, 0), Bp.BirP.lt_succ_self(Sm.Sem.addr32(p, 0)))
  +h2 = RcP.store64_agree_below(m1, Sm.Sem.addr32(p, 8), va, Sm.Sem.addr32(p, 0),
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 8n)) == True{} : Bool};
     (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 8n)) == True{} : Bool};
      (%LP.LP.nat_add_succ_r(p0, 8n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool};
       BSp.BSp.nat_lt_add_l(p0, 0n, 9n, {==})))))
  +h3 = RcP.store64_agree_below(m2, Sm.Sem.addr32(p, 16), vb, Sm.Sem.addr32(p, 0),
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
     (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
      (%LP.LP.nat_add_succ_r(p0, 16n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool};
       BSp.BSp.nat_lt_add_l(p0, 0n, 17n, {==})))))
  BSp.BSp.mem_agree_below_trans(m3, m2, mem, Sm.Sem.addr32(p, 0), h3,
    BSp.BSp.mem_agree_below_trans(m2, m1, mem, Sm.Sem.addr32(p, 0), h2, h1))

def RcP.imm_tup_mem_agree_above(
  +mem: List<&2, Word(8n)>, +p: Word(64n), +va: Word(64n), +vb: Word(64n)
) -> RcP.MemAgreeAbove(RcP.imm_tup_mem(mem, p, va, vb), mem, Nat.add(Sm.Sem.addr32(p, 0), 24n)):
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +ha0 = LP.LP.addr32_zero(p)
  +hi = Nat.add(Sm.Sem.addr32(p, 0), 24n)
  +m1 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr())
  +m2 = Sm.Sem.store64(m1, Sm.Sem.addr32(p, 8), va)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 16), vb)
  h1 = RcP.store64_agree_above(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr(), hi,
    RcP.add_8_le_24(Sm.Sem.addr32(p, 0), hi, Bp.BirP.lt_succ_self(hi)))
  h2 = RcP.store64_agree_above(m1, Sm.Sem.addr32(p, 8), va, hi,
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(Nat.add(Nat.add(p0, 8n), 8n), 1n+Nat.add(_, 24n)) == True{} : Bool};
     RcP.add_16_le_24(p0, Nat.add(p0, 24n), Bp.BirP.lt_succ_self(Nat.add(p0, 24n)))))
  h3 = RcP.store64_agree_above(m2, Sm.Sem.addr32(p, 16), vb, hi,
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(Nat.add(Nat.add(p0, 16n), 8n), 1n+Nat.add(_, 24n)) == True{} : Bool};
     (%Equal.sym(Nat, Nat.add(Nat.add(p0, 16n), 8n), Nat.add(p0, 24n), RcP.add_24_eq(p0)) :
       {Nat.is_lt(_, 1n+Nat.add(p0, 24n)) == True{} : Bool};
      Bp.BirP.lt_succ_self(Nat.add(p0, 24n)))))
  RcP.mem_agree_above_trans(m3, m2, mem, hi, h3, RcP.mem_agree_above_trans(m2, m1, mem, hi, h2, h1))

# Pure execution part of `Rc.emit_write_imm_tup` (reused by `emit_write_imm_wcon_sound`).
def RcP.emit_write_imm_tup_exec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +addr_e: Ir.Bir.Expr, +a_e: Ir.Bir.Expr, +b_e: Ir.Bir.Expr,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +va: Word(64n), +vb: Word(64n),
  +hp0: {Sm.Sem.eval_expr(addr_e, regs, mem) == p : Word(64n)},
  +hp1: {Sm.Sem.eval_expr(addr_e, regs, Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr())) == p : Word(64n)},
  +hp2: {Sm.Sem.eval_expr(addr_e, regs, Sm.Sem.store64(Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p, 8), va)) == p : Word(64n)},
  +ha1: {Sm.Sem.eval_expr(a_e, regs, Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr())) == va : Word(64n)},
  +hb2: {Sm.Sem.eval_expr(b_e, regs, Sm.Sem.store64(Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p, 8), va)) == vb : Word(64n)}
) ->
  BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_write_imm_tup(addr_e, a_e, b_e), regs, mem,
    Sm.Bir.Step.cont{regs, RcP.imm_tup_mem(mem, p, va, vb)}):
  +hdr = Rc.Rc.immortal_tup_hdr()
  +m1 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), hdr)
  +m2 = Sm.Sem.store64(m1, Sm.Sem.addr32(p, 8), va)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 16), vb)
  +s0 = {Ir.Bir.Stmt.store64{addr_e, 0, Ir.Bir.Expr.const64{hdr}} : Ir.Bir.Stmt}
  +s8 = {Ir.Bir.Stmt.store64{addr_e, 8, a_e} : Ir.Bir.Stmt}
  +s16 = {Ir.Bir.Stmt.store64{addr_e, 16, b_e} : Ir.Bir.Stmt}
  +e0 = {(%Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(mem, Sm.Sem.addr32(w, 0), hdr),
      Sm.Sem.eval_expr(addr_e, regs, mem), p, hp0) :
    BSp.BSp.ExecTo(~on_call, s0, regs, mem, Sm.Bir.Step.cont{regs, _});
    BSp.BSp.exec_to_store64(~on_call, addr_e, 0, Ir.Bir.Expr.const64{hdr}, regs, mem)) :
    BSp.BSp.ExecTo(~on_call, s0, regs, mem, Sm.Bir.Step.cont{regs, m1})}
  +em2 = Equal.trans(List<&2, Word(8n)>,
    Sm.Sem.store64(m1, Sm.Sem.addr32(Sm.Sem.eval_expr(addr_e, regs, m1), 8), Sm.Sem.eval_expr(a_e, regs, m1)),
    Sm.Sem.store64(m1, Sm.Sem.addr32(p, 8), Sm.Sem.eval_expr(a_e, regs, m1)), m2,
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m1, Sm.Sem.addr32(w, 8), Sm.Sem.eval_expr(a_e, regs, m1)),
      Sm.Sem.eval_expr(addr_e, regs, m1), p, hp1),
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m1, Sm.Sem.addr32(p, 8), w),
      Sm.Sem.eval_expr(a_e, regs, m1), va, ha1))
  +e8 = {(%em2 : BSp.BSp.ExecTo(~on_call, s8, regs, m1, Sm.Bir.Step.cont{regs, _});
    BSp.BSp.exec_to_store64(~on_call, addr_e, 8, a_e, regs, m1)) :
    BSp.BSp.ExecTo(~on_call, s8, regs, m1, Sm.Bir.Step.cont{regs, m2})}
  +em3 = Equal.trans(List<&2, Word(8n)>,
    Sm.Sem.store64(m2, Sm.Sem.addr32(Sm.Sem.eval_expr(addr_e, regs, m2), 16), Sm.Sem.eval_expr(b_e, regs, m2)),
    Sm.Sem.store64(m2, Sm.Sem.addr32(p, 16), Sm.Sem.eval_expr(b_e, regs, m2)), m3,
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m2, Sm.Sem.addr32(w, 16), Sm.Sem.eval_expr(b_e, regs, m2)),
      Sm.Sem.eval_expr(addr_e, regs, m2), p, hp2),
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m2, Sm.Sem.addr32(p, 16), w),
      Sm.Sem.eval_expr(b_e, regs, m2), vb, hb2))
  +e16 = {(%em3 : BSp.BSp.ExecTo(~on_call, s16, regs, m2, Sm.Bir.Step.cont{regs, _});
    BSp.BSp.exec_to_store64(~on_call, addr_e, 16, b_e, regs, m2)) :
    BSp.BSp.ExecTo(~on_call, s16, regs, m2, Sm.Bir.Step.cont{regs, m3})}
  BSp.BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s8, s16}, regs, mem, regs, m1, Sm.Bir.Step.cont{regs, m3}, {==}, e0,
    BSp.BSp.exec_to_seq(~on_call, s8, s16, regs, m1, regs, m2, Sm.Bir.Step.cont{regs, m3}, {==}, e8, e16))

def RcP.emit_write_imm_wcon_sound.rel_tup(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +va: Word(64n), +vb: Word(64n), +a: Bk.Term, +b: Bk.Term, +bound: Nat,
  +halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +hfit: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 24n), 1n+bound) == True{} : Bool},
  hrela: RcP.ValRelBound(labs, RcP.imm_tup_mem(mem, p, va, vb), va, a, bound),
  hrelb: RcP.ValRelBound(labs, RcP.imm_tup_mem(mem, p, va, vb), vb, b, bound)
) -> RcP.ValRelBound(labs, RcP.imm_tup_mem(mem, p, va, vb), p, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, bound):
  +hdr = Rc.Rc.immortal_tup_hdr()
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +m1 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), hdr)
  +m2 = Sm.Sem.store64(m1, Sm.Sem.addr32(p, 8), va)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 16), vb)
  +ha0 = LP.LP.addr32_zero(p)
  +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m1, Sm.Sem.addr32(p, 0)),
    Vl.Node.header(0, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2),
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
      {Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), _) == Sm.Sem.load64(m1, _) : Word(64n)};
     Equal.trans(Word(64n),
       Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), p0),
       Sm.Sem.load64(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), p0), Sm.Sem.load64(m1, p0),
       LP.LP.load64_store64_plus16(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), p0, vb),
       LP.LP.load64_store64_plus8(m1, p0, va))),
    Bp.BirP.load64_store64_same(mem, Sm.Sem.addr32(p, 0), hdr))
  +hld8 = Equal.trans(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 8)), va,
    LP.LP.load64_store64_8_16(m2, p0, vb), Bp.BirP.load64_store64_same(m1, Sm.Sem.addr32(p, 8), va))
  +hld16 = Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 16), vb)
  (0, (halign, (hnn, (hfit, (hld0,
    ((%Equal.sym(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), va, hld8) : RcP.ValRelBound(labs, m3, _, a, bound); hrela),
     (%Equal.sym(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 16)), vb, hld16) : RcP.ValRelBound(labs, m3, _, b, bound); hrelb)))))))

def RcP.emit_write_imm_wcon_sound.rel_tup_after(
  +labs: List<&2, Lo.NameEntry>, +m_pre: List<&2, Word(8n)>, +m_fin: List<&2, Word(8n)>,
  +p: Word(64n), +va: Word(64n), +vb: Word(64n), +a: Bk.Term, +b: Bk.Term, +bound: Nat, +ag_b: Nat,
  +halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +hfit: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 24n), 1n+bound) == True{} : Bool},
  +hfit_ag: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 24n), 1n+ag_b) == True{} : Bool},
  +hag: BSp.BSp.MemAgreeBelow(m_fin, RcP.imm_tup_mem(m_pre, p, va, vb), ag_b),
  hrela: RcP.ValRelBound(labs, m_fin, va, a, bound),
  hrelb: RcP.ValRelBound(labs, m_fin, vb, b, bound)
) -> RcP.ValRelBound(labs, m_fin, p, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, bound):
  +hdr = Rc.Rc.immortal_tup_hdr()
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +m1 = Sm.Sem.store64(m_pre, Sm.Sem.addr32(p, 0), hdr)
  +m2 = Sm.Sem.store64(m1, Sm.Sem.addr32(p, 8), va)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 16), vb)
  +ha0 = LP.LP.addr32_zero(p)
  +hld0_3 = Equal.trans(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m1, Sm.Sem.addr32(p, 0)),
    Vl.Node.header(0, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2),
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
      {Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), _) == Sm.Sem.load64(m1, _) : Word(64n)};
     Equal.trans(Word(64n),
       Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), p0),
       Sm.Sem.load64(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), p0), Sm.Sem.load64(m1, p0),
       LP.LP.load64_store64_plus16(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), p0, vb),
       LP.LP.load64_store64_plus8(m1, p0, va))),
    Bp.BirP.load64_store64_same(m_pre, Sm.Sem.addr32(p, 0), hdr))
  +hld8_3 = Equal.trans(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 8)), va,
    LP.LP.load64_store64_8_16(m2, p0, vb), Bp.BirP.load64_store64_same(m1, Sm.Sem.addr32(p, 8), va))
  +hld16_3 = Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 16), vb)
  +hfit_ag0 : {Nat.is_lt(Nat.add(p0, 24n), 1n+ag_b) == True{} : Bool} = (%ha0 : {Nat.is_lt(Nat.add(_, 24n), 1n+ag_b) == True{} : Bool}; hfit_ag)
  +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(m_fin, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 0)),
    Vl.Node.header(0, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2),
    BSp.BSp.load_le_agree_below(8n, m_fin, m3, Sm.Sem.addr32(p, 0), ag_b, hag, RcP.add_8_le_24(Sm.Sem.addr32(p, 0), ag_b, hfit_ag)), hld0_3)
  +hld8 = Equal.trans(Word(64n), Sm.Sem.load64(m_fin, Sm.Sem.addr32(p, 8)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), va,
    BSp.BSp.load_le_agree_below(8n, m_fin, m3, Sm.Sem.addr32(p, 8), ag_b, hag, RcP.add_16_le_24(p0, ag_b, hfit_ag0)), hld8_3)
  +hld16 = Equal.trans(Word(64n), Sm.Sem.load64(m_fin, Sm.Sem.addr32(p, 16)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 16)), vb,
    BSp.BSp.load_le_agree_below(8n, m_fin, m3, Sm.Sem.addr32(p, 16), ag_b, hag,
      (%Equal.sym(Nat, Nat.add(Nat.add(p0, 16n), 8n), Nat.add(p0, 24n), RcP.add_24_eq(p0)) : {Nat.is_lt(_, 1n+ag_b) == True{} : Bool}; hfit_ag0)), hld16_3)
  (0, (halign, (hnn, (hfit, (hld0,
    ((%Equal.sym(Word(64n), Sm.Sem.load64(m_fin, Sm.Sem.addr32(p, 8)), va, hld8) : RcP.ValRelBound(labs, m_fin, _, a, bound); hrela),
     (%Equal.sym(Word(64n), Sm.Sem.load64(m_fin, Sm.Sem.addr32(p, 16)), vb, hld16) : RcP.ValRelBound(labs, m_fin, _, b, bound); hrelb)))))))

# Theorem 5.5: `Rc.emit_write_imm_tup` writes an immortal (`rc == 0`) Q1 Tup node at `p`,
# establishing `RcP.ValRelBound` and preserving all bytes `< p0` and `>= p0 + 24`!
def RcP.emit_write_imm_tup_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +addr_e: Ir.Bir.Expr, +a_e: Ir.Bir.Expr, +b_e: Ir.Bir.Expr,
  +a: Bk.Term, +b: Bk.Term,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +va: Word(64n), +vb: Word(64n), +bound: Nat,
  +hp0: {Sm.Sem.eval_expr(addr_e, regs, mem) == p : Word(64n)},
  +hp1: {Sm.Sem.eval_expr(addr_e, regs, Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr())) == p : Word(64n)},
  +hp2: {Sm.Sem.eval_expr(addr_e, regs, Sm.Sem.store64(Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p, 8), va)) == p : Word(64n)},
  +ha1: {Sm.Sem.eval_expr(a_e, regs, Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr())) == va : Word(64n)},
  +hb2: {Sm.Sem.eval_expr(b_e, regs, Sm.Sem.store64(Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p, 8), va)) == vb : Word(64n)},
  +halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +hfit: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 24n), 1n+bound) == True{} : Bool},
  hrela: RcP.ValRelBound(labs, RcP.imm_tup_mem(mem, p, va, vb), va, a, bound),
  hrelb: RcP.ValRelBound(labs, RcP.imm_tup_mem(mem, p, va, vb), vb, b, bound)
) ->
  BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_write_imm_tup(addr_e, a_e, b_e), regs, mem,
    Sm.Bir.Step.cont{regs, RcP.imm_tup_mem(mem, p, va, vb)}) &
  RcP.ValRelBound(labs, RcP.imm_tup_mem(mem, p, va, vb), p, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, bound) &
  BSp.BSp.MemAgreeBelow(RcP.imm_tup_mem(mem, p, va, vb), mem, Sm.Sem.addr32(p, 0)) &
  RcP.MemAgreeAbove(RcP.imm_tup_mem(mem, p, va, vb), mem, Nat.add(Sm.Sem.addr32(p, 0), 24n)):
  +hdr = Rc.Rc.immortal_tup_hdr()
  +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +m1 = Sm.Sem.store64(mem, Sm.Sem.addr32(p, 0), hdr)
  +m2 = Sm.Sem.store64(m1, Sm.Sem.addr32(p, 8), va)
  +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 16), vb)
  +s0 = {Ir.Bir.Stmt.store64{addr_e, 0, Ir.Bir.Expr.const64{hdr}} : Ir.Bir.Stmt}
  +s8 = {Ir.Bir.Stmt.store64{addr_e, 8, a_e} : Ir.Bir.Stmt}
  +s16 = {Ir.Bir.Stmt.store64{addr_e, 16, b_e} : Ir.Bir.Stmt}
  +e0 = {(%Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(mem, Sm.Sem.addr32(w, 0), hdr),
      Sm.Sem.eval_expr(addr_e, regs, mem), p, hp0) :
    BSp.BSp.ExecTo(~on_call, s0, regs, mem, Sm.Bir.Step.cont{regs, _});
    BSp.BSp.exec_to_store64(~on_call, addr_e, 0, Ir.Bir.Expr.const64{hdr}, regs, mem)) :
    BSp.BSp.ExecTo(~on_call, s0, regs, mem, Sm.Bir.Step.cont{regs, m1})}
  +em2 = Equal.trans(List<&2, Word(8n)>,
    Sm.Sem.store64(m1, Sm.Sem.addr32(Sm.Sem.eval_expr(addr_e, regs, m1), 8), Sm.Sem.eval_expr(a_e, regs, m1)),
    Sm.Sem.store64(m1, Sm.Sem.addr32(p, 8), Sm.Sem.eval_expr(a_e, regs, m1)), m2,
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m1, Sm.Sem.addr32(w, 8), Sm.Sem.eval_expr(a_e, regs, m1)),
      Sm.Sem.eval_expr(addr_e, regs, m1), p, hp1),
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m1, Sm.Sem.addr32(p, 8), w),
      Sm.Sem.eval_expr(a_e, regs, m1), va, ha1))
  +e8 = {(%em2 : BSp.BSp.ExecTo(~on_call, s8, regs, m1, Sm.Bir.Step.cont{regs, _});
    BSp.BSp.exec_to_store64(~on_call, addr_e, 8, a_e, regs, m1)) :
    BSp.BSp.ExecTo(~on_call, s8, regs, m1, Sm.Bir.Step.cont{regs, m2})}
  +em3 = Equal.trans(List<&2, Word(8n)>,
    Sm.Sem.store64(m2, Sm.Sem.addr32(Sm.Sem.eval_expr(addr_e, regs, m2), 16), Sm.Sem.eval_expr(b_e, regs, m2)),
    Sm.Sem.store64(m2, Sm.Sem.addr32(p, 16), Sm.Sem.eval_expr(b_e, regs, m2)), m3,
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m2, Sm.Sem.addr32(w, 16), Sm.Sem.eval_expr(b_e, regs, m2)),
      Sm.Sem.eval_expr(addr_e, regs, m2), p, hp2),
    Equal.cong(Word(64n), List<&2, Word(8n)>, w => Sm.Sem.store64(m2, Sm.Sem.addr32(p, 16), w),
      Sm.Sem.eval_expr(b_e, regs, m2), vb, hb2))
  +e16 = {(%em3 : BSp.BSp.ExecTo(~on_call, s16, regs, m2, Sm.Bir.Step.cont{regs, _});
    BSp.BSp.exec_to_store64(~on_call, addr_e, 16, b_e, regs, m2)) :
    BSp.BSp.ExecTo(~on_call, s16, regs, m2, Sm.Bir.Step.cont{regs, m3})}
  +e_all = BSp.BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s8, s16}, regs, mem, regs, m1, Sm.Bir.Step.cont{regs, m3}, {==}, e0,
    BSp.BSp.exec_to_seq(~on_call, s8, s16, regs, m1, regs, m2, Sm.Bir.Step.cont{regs, m3}, {==}, e8, e16))
  +ha0 = LP.LP.addr32_zero(p)
  +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m1, Sm.Sem.addr32(p, 0)),
    Vl.Node.header(0, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2),
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
      {Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), _) == Sm.Sem.load64(m1, _) : Word(64n)};
     Equal.trans(Word(64n),
       Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), p0),
       Sm.Sem.load64(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), p0), Sm.Sem.load64(m1, p0),
       LP.LP.load64_store64_plus16(Sm.Sem.store64(m1, Nat.add(p0, 8n), va), p0, vb),
       LP.LP.load64_store64_plus8(m1, p0, va))),
    Bp.BirP.load64_store64_same(mem, Sm.Sem.addr32(p, 0), hdr))
  +hld8 = Equal.trans(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 8)), va,
    LP.LP.load64_store64_8_16(m2, p0, vb), Bp.BirP.load64_store64_same(m1, Sm.Sem.addr32(p, 8), va))
  +hld16 = Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 16), vb)
  +hrel : RcP.ValRelBound(labs, m3, p, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, bound) =
    (0, (halign, (hnn, (hfit, (hld0,
      ((%Equal.sym(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), va, hld8) : RcP.ValRelBound(labs, m3, _, a, bound); hrela),
       (%Equal.sym(Word(64n), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 16)), vb, hld16) : RcP.ValRelBound(labs, m3, _, b, bound); hrelb)))))))
  (e_all, (hrel, (RcP.imm_tup_mem_agree_below(mem, p, va, vb), RcP.imm_tup_mem_agree_above(mem, p, va, vb))))

# Immortal WCon memory helper: writes 3 contiguous immortal Tups at `[p..p+72)`.
def RcP.imm_wcon_mem(+mem: List<&2, Word(8n)>, +p: Word(64n), +vbit: Word(64n), +vtail: Word(64n)) -> List<&2, Word(8n)>:
  +p1 = Word.add(64n, p, Lo.Lower.w64(24))
  +p2 = Word.add(64n, p, Lo.Lower.w64(48))
  +m1 = RcP.imm_tup_mem(mem, p, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wcon()), Vl.Val.tag.lab()), p1)
  +m2 = RcP.imm_tup_mem(m1, p1, vbit, p2)
  RcP.imm_tup_mem(m2, p2, vtail, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()))

# Theorem 5.6: `Rc.emit_write_imm_wcon` writes an immortal (`rc == 0`) `WCon{x, t}`
# (3 Tups = 72 bytes at `[p..p+72)`), establishing `RcP.ValRelBound` and preserving
# all bytes `< p0` and `>= p0 + 72`!
def RcP.emit_write_imm_wcon_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +addr_r: Nat, +bit_e: Ir.Bir.Expr, +tail_e: Ir.Bir.Expr,
  +k: Nat, +x: Bool, +t: Word(k),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +vbit: Word(64n), +vtail: Word(64n), +bound: Nat,
  +hp: {Sm.Sem.reg_get(regs, addr_r) == p : Word(64n)},
  +hbit_e: {Sm.Sem.eval_expr(bit_e, regs, Sm.Sem.store64(RcP.imm_tup_mem(mem, p, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wcon()), Vl.Val.tag.lab()), Word.add(64n, p, Lo.Lower.w64(24))), Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(24)), 0), Rc.Rc.immortal_tup_hdr())) == vbit : Word(64n)},
  +htail_e: {Sm.Sem.eval_expr(tail_e, regs, Sm.Sem.store64(RcP.imm_tup_mem(RcP.imm_tup_mem(mem, p, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wcon()), Vl.Val.tag.lab()), Word.add(64n, p, Lo.Lower.w64(24))), Word.add(64n, p, Lo.Lower.w64(24)), vbit, Word.add(64n, p, Lo.Lower.w64(48))), Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(48)), 0), Rc.Rc.immortal_tup_hdr())) == vtail : Word(64n)},
  +halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  +halign1: {Sd.Word.low(3n, 61n, Word.add(64n, p, Lo.Lower.w64(24))) == Word.zero(3n) : Word(3n)},
  +halign2: {Sd.Word.low(3n, 61n, Word.add(64n, p, Lo.Lower.w64(48))) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +hnn1: {Sd.Word.is_zero(64n, Word.add(64n, p, Lo.Lower.w64(24))) == False{} : Bool},
  +hnn2: {Sd.Word.is_zero(64n, Word.add(64n, p, Lo.Lower.w64(48))) == False{} : Bool},
  +ha1: {Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(24)), 0) == Nat.add(Sm.Sem.addr32(p, 0), 24n) : Nat},
  +ha2: {Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(48)), 0) == Nat.add(Sm.Sem.addr32(p, 0), 48n) : Nat},
  +hfit: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 72n), 1n+bound) == True{} : Bool},
  +hbit_rel: RcP.ValRelBound(labs, mem, vbit, Pg.Program.bit(x), Sm.Sem.addr32(p, 0)),
  +htail_rel: RcP.ValRelBound(labs, mem, vtail, Pg.Program.word(k, t), Sm.Sem.addr32(p, 0))
) ->
  BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_write_imm_wcon(addr_r, bit_e, tail_e), regs, mem,
    Sm.Bir.Step.cont{regs, RcP.imm_wcon_mem(mem, p, vbit, vtail)}) &
  RcP.ValRelBound(labs, RcP.imm_wcon_mem(mem, p, vbit, vtail), p, Pg.Program.word(1n+k, WCon{x, t}), bound) &
  BSp.BSp.MemAgreeBelow(RcP.imm_wcon_mem(mem, p, vbit, vtail), mem, Sm.Sem.addr32(p, 0)) &
  RcP.MemAgreeAbove(RcP.imm_wcon_mem(mem, p, vbit, vtail), mem, Nat.add(Sm.Sem.addr32(p, 0), 72n)):
  +p0 = Sm.Sem.addr32(p, 0)
  +p1 = Word.add(64n, p, Lo.Lower.w64(24))
  +p2 = Word.add(64n, p, Lo.Lower.w64(48))
  +p1_e = {Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{addr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(24)}} : Ir.Bir.Expr}
  +p2_e = {Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{addr_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(48)}} : Ir.Bir.Expr}
  +wcon_v = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wcon()), Vl.Val.tag.lab())
  +unit_v = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab())
  +m1 = RcP.imm_tup_mem(mem, p, wcon_v, p1)
  +m2 = RcP.imm_tup_mem(m1, p1, vbit, p2)
  +m3 = RcP.imm_tup_mem(m2, p2, vtail, unit_v)
  +hble1 : BSp.BSp.MemAgreeBelow(m1, mem, p0) = RcP.imm_tup_mem_agree_below(mem, p, wcon_v, p1)
  +hble2 : BSp.BSp.MemAgreeBelow(m2, m1, Nat.add(p0, 24n)) =
    (%ha1 : BSp.BSp.MemAgreeBelow(m2, m1, _); RcP.imm_tup_mem_agree_below(m1, p1, vbit, p2))
  +hble3 : BSp.BSp.MemAgreeBelow(m3, m2, Nat.add(p0, 48n)) =
    (%ha2 : BSp.BSp.MemAgreeBelow(m3, m2, _); RcP.imm_tup_mem_agree_below(m2, p2, vtail, unit_v))
  +hble2_0 : BSp.BSp.MemAgreeBelow(m2, m1, p0) =
    BSp.BSp.mem_agree_below_weaken(m2, m1, p0, Nat.add(p0, 24n),
      (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 24n)) == True{} : Bool};
       (%LP.LP.nat_add_succ_r(p0, 24n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 0n, 25n, {==}))), hble2)
  +hble3_0 : BSp.BSp.MemAgreeBelow(m3, m2, p0) =
    BSp.BSp.mem_agree_below_weaken(m3, m2, p0, Nat.add(p0, 48n),
      (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 48n)) == True{} : Bool};
       (%LP.LP.nat_add_succ_r(p0, 48n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 0n, 49n, {==}))), hble3)
  +hble_all : BSp.BSp.MemAgreeBelow(m3, mem, p0) =
    BSp.BSp.mem_agree_below_trans(m3, m2, mem, p0, hble3_0, BSp.BSp.mem_agree_below_trans(m2, m1, mem, p0, hble2_0, hble1))
  h_abv1 : RcP.MemAgreeAbove(m1, mem, Nat.add(p0, 72n)) =
    RcP.mem_agree_above_weaken(m1, mem, Nat.add(p0, 24n), Nat.add(p0, 72n),
      (%LP.LP.nat_add_succ_r(p0, 72n) : {Nat.is_lt(Nat.add(p0, 24n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 24n, 73n, {==})),
      RcP.imm_tup_mem_agree_above(mem, p, wcon_v, p1))
  h_abv2 : RcP.MemAgreeAbove(m2, m1, Nat.add(p0, 72n)) =
    RcP.mem_agree_above_weaken(m2, m1, Nat.add(p0, 48n), Nat.add(p0, 72n),
      (%LP.LP.nat_add_succ_r(p0, 72n) : {Nat.is_lt(Nat.add(p0, 48n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 48n, 73n, {==})),
      (%Equal.trans(Nat, Nat.add(Sm.Sem.addr32(p1, 0), 24n), Nat.add(Nat.add(p0, 24n), 24n), Nat.add(p0, 48n),
         Equal.cong(Nat, Nat, q => Nat.add(q, 24n), Sm.Sem.addr32(p1, 0), Nat.add(p0, 24n), ha1),
         BSp.BSp.nat_add_assoc(p0, 24n, 24n)) : RcP.MemAgreeAbove(m2, m1, _);
       RcP.imm_tup_mem_agree_above(m1, p1, vbit, p2)))
  h_abv3 : RcP.MemAgreeAbove(m3, m2, Nat.add(p0, 72n)) =
    (%Equal.trans(Nat, Nat.add(Sm.Sem.addr32(p2, 0), 24n), Nat.add(Nat.add(p0, 48n), 24n), Nat.add(p0, 72n),
       Equal.cong(Nat, Nat, q => Nat.add(q, 24n), Sm.Sem.addr32(p2, 0), Nat.add(p0, 48n), ha2),
       BSp.BSp.nat_add_assoc(p0, 48n, 24n)) : RcP.MemAgreeAbove(m3, m2, _);
     RcP.imm_tup_mem_agree_above(m2, p2, vtail, unit_v))
  h_abv_all : RcP.MemAgreeAbove(m3, mem, Nat.add(p0, 72n)) =
    RcP.mem_agree_above_trans(m3, m2, mem, Nat.add(p0, 72n), h_abv3,
      RcP.mem_agree_above_trans(m2, m1, mem, Nat.add(p0, 72n), h_abv2, h_abv1))
  +hp0_le_b : {Nat.is_lt(p0, 1n+bound) == True{} : Bool} =
    BSp.BSp.nat_le_trans(p0, Nat.add(p0, 72n), bound,
      (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 72n)) == True{} : Bool};
       (%LP.LP.nat_add_succ_r(p0, 72n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 0n, 73n, {==}))), hfit)
  +hfit0 : {Nat.is_lt(Nat.add(p0, 24n), 1n+bound) == True{} : Bool} =
    BSp.BSp.nat_le_trans(Nat.add(p0, 24n), Nat.add(p0, 72n), bound,
      (%LP.LP.nat_add_succ_r(p0, 72n) : {Nat.is_lt(Nat.add(p0, 24n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 24n, 73n, {==})), hfit)
  +hfit1 : {Nat.is_lt(Nat.add(Sm.Sem.addr32(p1, 0), 24n), 1n+bound) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(Sm.Sem.addr32(p1, 0), 24n), Nat.add(p0, 48n),
       Equal.trans(Nat, Nat.add(Sm.Sem.addr32(p1, 0), 24n), Nat.add(Nat.add(p0, 24n), 24n), Nat.add(p0, 48n),
         Equal.cong(Nat, Nat, q => Nat.add(q, 24n), Sm.Sem.addr32(p1, 0), Nat.add(p0, 24n), ha1),
         BSp.BSp.nat_add_assoc(p0, 24n, 24n))) : {Nat.is_lt(_, 1n+bound) == True{} : Bool};
     BSp.BSp.nat_le_trans(Nat.add(p0, 48n), Nat.add(p0, 72n), bound,
       (%LP.LP.nat_add_succ_r(p0, 72n) : {Nat.is_lt(Nat.add(p0, 48n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 48n, 73n, {==})), hfit))
  +hfit2 : {Nat.is_lt(Nat.add(Sm.Sem.addr32(p2, 0), 24n), 1n+bound) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(Sm.Sem.addr32(p2, 0), 24n), Nat.add(p0, 72n),
       Equal.trans(Nat, Nat.add(Sm.Sem.addr32(p2, 0), 24n), Nat.add(Nat.add(p0, 48n), 24n), Nat.add(p0, 72n),
         Equal.cong(Nat, Nat, q => Nat.add(q, 24n), Sm.Sem.addr32(p2, 0), Nat.add(p0, 48n), ha2),
         BSp.BSp.nat_add_assoc(p0, 48n, 24n))) : {Nat.is_lt(_, 1n+bound) == True{} : Bool}; hfit)
  +hbit_m3 : RcP.ValRelBound(labs, m3, vbit, Pg.Program.bit(x), bound) =
    RcP.val_rel_bound_weaken(labs, m3, Pg.Program.bit(x), vbit, p0, bound, hp0_le_b,
      RcP.val_rel_bound_frame_below(labs, mem, m3, Pg.Program.bit(x), vbit, p0, hble_all, hbit_rel))
  +htail_m3 : RcP.ValRelBound(labs, m3, vtail, Pg.Program.word(k, t), bound) =
    RcP.val_rel_bound_weaken(labs, m3, Pg.Program.word(k, t), vtail, p0, bound, hp0_le_b,
      RcP.val_rel_bound_frame_below(labs, mem, m3, Pg.Program.word(k, t), vtail, p0, hble_all, htail_rel))
  +hp1_eq : {Word.add(64n, Sm.Sem.reg_get(regs, addr_r), Lo.Lower.w64(24)) == p1 : Word(64n)} =
    Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(24)), Sm.Sem.reg_get(regs, addr_r), p, hp)
  +hp2_eq : {Word.add(64n, Sm.Sem.reg_get(regs, addr_r), Lo.Lower.w64(48)) == p2 : Word(64n)} =
    Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(48)), Sm.Sem.reg_get(regs, addr_r), p, hp)
  +s0 = Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.get{addr_r}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), p1_e)
  +s1 = Rc.Rc.emit_write_imm_tup(p1_e, bit_e, p2_e)
  +s2 = Rc.Rc.emit_write_imm_tup(p2_e, tail_e, Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  # Execute s0 -> s1 -> s2; build ValRelBound bottom-up in `m3`!
  +r_tup2 : RcP.ValRelBound(labs, m3, p2, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}, bound) =
    RcP.emit_write_imm_wcon_sound.rel_tup(labs, m2, p2, vtail, unit_v, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}, bound,
      halign2, hnn2, hfit2, htail_m3, (Lo.Lower.lab.unit(), (hl_unit, {==})))
  +r_tup1 : RcP.ValRelBound(labs, m3, p1, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(x),
              Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}}, bound) =
    RcP.emit_write_imm_wcon_sound.rel_tup_after(labs, m1, m3, p1, vbit, p2, Pg.Program.bit(x),
      Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}, bound, Nat.add(p0, 48n),
      halign1, hnn1, hfit1,
      (%Equal.sym(Nat, Sm.Sem.addr32(p1, 0), Nat.add(p0, 24n), ha1) : {Nat.is_lt(Nat.add(_, 24n), 1n+Nat.add(p0, 48n)) == True{} : Bool};
       (%Equal.sym(Nat, Nat.add(Nat.add(p0, 24n), 24n), Nat.add(p0, 48n), BSp.BSp.nat_add_assoc(p0, 24n, 24n)) :
         {Nat.is_lt(_, 1n+Nat.add(p0, 48n)) == True{} : Bool}; Bp.BirP.lt_succ_self(Nat.add(p0, 48n)))),
      hble3, hbit_m3, r_tup2)
  +hble23_24 : BSp.BSp.MemAgreeBelow(m3, m1, Nat.add(p0, 24n)) =
    BSp.BSp.mem_agree_below_trans(m3, m2, m1, Nat.add(p0, 24n),
      BSp.BSp.mem_agree_below_weaken(m3, m2, Nat.add(p0, 24n), Nat.add(p0, 48n),
        (%LP.LP.nat_add_succ_r(p0, 48n) : {Nat.is_lt(Nat.add(p0, 24n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 24n, 49n, {==})), hble3),
      hble2)
  +r_tup0 : RcP.ValRelBound(labs, m3, p, Pg.Program.word(1n+k, WCon{x, t}), bound) =
    RcP.emit_write_imm_wcon_sound.rel_tup_after(labs, mem, m3, p, wcon_v, p1, Bk.Term.Lab{Pg.Program.name.wcon()},
      Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(x),
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}}, bound, Nat.add(p0, 24n),
      halign, hnn, hfit0, Bp.BirP.lt_succ_self(Nat.add(p0, 24n)), hble23_24, (Lo.Lower.lab.wcon(), (hl_wcon, {==})), r_tup1)
  +e0 = RcP.emit_write_imm_tup_exec(~on_call, Ir.Bir.Expr.get{addr_r}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), p1_e, regs, mem, p, wcon_v, p1,
    hp, hp, hp, {==}, hp1_eq)
  +e1 = RcP.emit_write_imm_tup_exec(~on_call, p1_e, bit_e, p2_e, regs, m1, p1, vbit, p2,
    hp1_eq, hp1_eq, hp1_eq, hbit_e, hp2_eq)
  +e2 = RcP.emit_write_imm_tup_exec(~on_call, p2_e, tail_e, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs, m2, p2, vtail, unit_v,
    hp2_eq, hp2_eq, hp2_eq, htail_e, {==})
  +e_all = BSp.BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s1, s2}, regs, mem, regs, m1, Sm.Bir.Step.cont{regs, m3}, {==}, e0,
    BSp.BSp.exec_to_seq(~on_call, s1, s2, regs, m1, regs, m2, Sm.Bir.Step.cont{regs, m3}, {==}, e1, e2))
  (e_all, (r_tup0, (hble_all, h_abv_all)))

# --- 5C. `ValRelPage0` (skips `[512..520)`) & `nat_word` Ring Helpers ---

# Strengthened `ValRelBound` recording that every reachable heap node lies outside `[512..520)`,
# so the final `store64(512, 0, 1)` flag write preserves ALL page-0 DAG nodes!
def RcP.ValRelPage0(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v64: Word(64n), t: Bk.Term, +bound: Nat
) -> Data:
  match t:
    case Bk.Term.Lab{name}:
      LP.LP.Exists2(U32, id =>
        LP.LP.And2({Lo.Lower.lookup_name(labs, name) == Some{id} : Maybe<&2, U32>},
                   {v64 == Vl.Val.pack_imm(Lo.Lower.w64(id), Vl.Val.tag.lab()) : Word(64n)}))
    case Bk.Term.Rfl{}:
      {v64 == Vl.Val.pack_imm(Lo.Lower.w64(Vl.Val.spec.rfl()), Vl.Val.tag.spec()) : Word(64n)}
    case Bk.Term.Tup{q, +a, +b}:
      LP.LP.Exists2(U32, rc =>
        LP.LP.And2({Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
        LP.LP.And2({Sd.Word.is_zero(64n, v64) == False{} : Bool},
        LP.LP.And2({Nat.is_lt(Nat.add(Sm.Sem.addr32(v64, 0), 24n), 1n+bound) == True{} : Bool},
        LP.LP.And2(BSp.BSp.Or2<{Nat.is_lt(Nat.add(Sm.Sem.addr32(v64, 0), 24n), 513n) == True{} : Bool},
                               {Nat.is_lt(519n, Sm.Sem.addr32(v64, 0)) == True{} : Bool}>,
        LP.LP.And2({Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
        LP.LP.And2(RcP.ValRelPage0(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), a, bound),
                   RcP.ValRelPage0(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), b, bound))))))))
    case _:
      Empty

def RcP.val_rel_page0_to_bound(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n), +bound: Nat,
  rel: RcP.ValRelPage0(labs, mem, v64, t, bound)
) -> RcP.ValRelBound(labs, mem, v64, t, bound):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{_, a, b}:
      (+rc, (hal, (hnn, (hfit, (_, (hhdr, (ra, rb))))))) = rel
      (rc, (hal, (hnn, (hfit, (hhdr,
        (RcP.val_rel_page0_to_bound(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), bound, ra),
         RcP.val_rel_page0_to_bound(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), bound, rb)))))))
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

def RcP.val_rel_page0_weaken(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n),
  +b1: Nat, +b2: Nat, +hle: {Nat.is_lt(b1, 1n+b2) == True{} : Bool},
  rel: RcP.ValRelPage0(labs, mem, v64, t, b1)
) -> RcP.ValRelPage0(labs, mem, v64, t, b2):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{_, a, b}:
      (+rc, (hal, (hnn, (hfit, (hskip, (hhdr, (ra, rb))))))) = rel
      (rc, (hal, (hnn, (BSp.BSp.nat_le_trans(Nat.add(Sm.Sem.addr32(v64, 0), 24n), b1, b2, hfit, hle), (hskip, (hhdr,
        (RcP.val_rel_page0_weaken(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), b1, b2, hle, ra),
         RcP.val_rel_page0_weaken(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), b1, b2, hle, rb))))))))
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

def RcP.val_rel_page0_frame_below(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  t: Bk.Term, +v64: Word(64n), +bound: Nat,
  +hag: BSp.BSp.MemAgreeBelow(m2, m1, bound),
  rel: RcP.ValRelPage0(labs, m1, v64, t, bound)
) -> RcP.ValRelPage0(labs, m2, v64, t, bound):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{q, +a, +b}:
      (+rc, (hal, (hnn, (+hfit, (hskip, (hhdr, (ra, rb))))))) = rel
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, v64))
      +ha0 = LP.LP.addr32_zero(v64)
      +hfit0 : {Nat.is_lt(Nat.add(p0, 24n), 1n+bound) == True{} : Bool} =
        (%ha0 : {Nat.is_lt(Nat.add(_, 24n), 1n+bound) == True{} : Bool}; hfit)
      +he0 = BSp.BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 0), bound, hag, RcP.add_8_le_24(Sm.Sem.addr32(v64, 0), bound, hfit))
      +he8 = BSp.BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 8), bound, hag, RcP.add_16_le_24(p0, bound, hfit0))
      +he16 = BSp.BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 16), bound, hag,
        (%Equal.sym(Nat, Nat.add(Nat.add(p0, 16n), 8n), Nat.add(p0, 24n), RcP.add_24_eq(p0)) : {Nat.is_lt(_, 1n+bound) == True{} : Bool}; hfit0))
      (rc, (hal, (hnn, (hfit, (hskip, (Equal.trans(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 0)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 0)),
        Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2), he0, hhdr),
        ((%Equal.sym(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 8)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 8)), he8) :
           RcP.ValRelPage0(labs, m2, _, a, bound);
          RcP.val_rel_page0_frame_below(labs, m1, m2, a, Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 8)), bound, hag, ra)),
         (%Equal.sym(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 16)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 16)), he16) :
           RcP.ValRelPage0(labs, m2, _, b, bound);
          RcP.val_rel_page0_frame_below(labs, m1, m2, b, Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 16)), bound, hag, rb)))))))))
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

def RcP.val_rel_page0_frame_512.loads(
  +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +v64: Word(64n),
  +hlo: BSp.BSp.MemAgreeBelow(m2, m1, 512n),
  +hhi: RcP.MemAgreeAbove(m2, m1, 520n),
  hskip: BSp.BSp.Or2<{Nat.is_lt(Nat.add(Sm.Sem.addr32(v64, 0), 24n), 513n) == True{} : Bool},
                     {Nat.is_lt(519n, Sm.Sem.addr32(v64, 0)) == True{} : Bool}>
) ->
  {Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 0)) == Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 0)) : Word(64n)} &
  {Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 8)) == Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 8)) : Word(64n)} &
  {Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 16)) == Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 16)) : Word(64n)}:
  match hskip:
    case BSp.BSp.Or2.inl{+hfit}:
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, v64))
      +ha0 = LP.LP.addr32_zero(v64)
      +hfit0 : {Nat.is_lt(Nat.add(p0, 24n), 513n) == True{} : Bool} = (%ha0 : {Nat.is_lt(Nat.add(_, 24n), 513n) == True{} : Bool}; hfit)
      (BSp.BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 0), 512n, hlo, RcP.add_8_le_24(Sm.Sem.addr32(v64, 0), 512n, hfit)),
      (BSp.BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 8), 512n, hlo, RcP.add_16_le_24(p0, 512n, hfit0)),
       BSp.BSp.load_le_agree_below(8n, m2, m1, Sm.Sem.addr32(v64, 16), 512n, hlo,
         (%Equal.sym(Nat, Nat.add(Nat.add(p0, 16n), 8n), Nat.add(p0, 24n), RcP.add_24_eq(p0)) : {Nat.is_lt(_, 513n) == True{} : Bool}; hfit0))))
    case BSp.BSp.Or2.inr{+hge}:
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, v64))
      +ha0 = LP.LP.addr32_zero(v64)
      +hge0 : {Nat.is_lt(520n, 1n+p0) == True{} : Bool} = (%ha0 : {Nat.is_lt(520n, 1n+_) == True{} : Bool}; hge)
      (RcP.load_le_agree_above(8n, m2, m1, Sm.Sem.addr32(v64, 0), 520n, hhi, hge),
      (RcP.load_le_agree_above(8n, m2, m1, Sm.Sem.addr32(v64, 8), 520n, hhi,
         BSp.BSp.nat_le_trans(520n, p0, Nat.add(p0, 8n), hge0,
           (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 8n)) == True{} : Bool};
            (%LP.LP.nat_add_succ_r(p0, 8n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 0n, 9n, {==}))))),
       RcP.load_le_agree_above(8n, m2, m1, Sm.Sem.addr32(v64, 16), 520n, hhi,
         BSp.BSp.nat_le_trans(520n, p0, Nat.add(p0, 16n), hge0,
           (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
            (%LP.LP.nat_add_succ_r(p0, 16n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 0n, 17n, {==})))))))

def RcP.val_rel_page0_frame_512.fin(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +v64: Word(64n), +bound: Nat, +rc: U32,
  +hal: {Sd.Word.low(3n, 61n, v64) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, v64) == False{} : Bool},
  +hfit: {Nat.is_lt(Nat.add(Sm.Sem.addr32(v64, 0), 24n), 1n+bound) == True{} : Bool},
  +hskip: BSp.BSp.Or2<{Nat.is_lt(Nat.add(Sm.Sem.addr32(v64, 0), 24n), 513n) == True{} : Bool},
                      {Nat.is_lt(519n, Sm.Sem.addr32(v64, 0)) == True{} : Bool}>,
  +hhdr: {Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2) : Word(64n)},
  ra2: RcP.ValRelPage0(labs, m2, Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 8)), a, bound),
  rb2: RcP.ValRelPage0(labs, m2, Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 16)), b, bound),
  lds: {Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 0)) == Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 0)) : Word(64n)} &
       {Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 8)) == Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 8)) : Word(64n)} &
       {Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 16)) == Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 16)) : Word(64n)}
) -> RcP.ValRelPage0(labs, m2, v64, Bk.Term.Tup{q, a, b}, bound):
  (he0, (he8, he16)) = lds
  (rc, (hal, (hnn, (hfit, (hskip, (Equal.trans(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 0)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 0)),
    Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(q), 2), he0, hhdr),
    ((%Equal.sym(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 8)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 8)), he8) :
       RcP.ValRelPage0(labs, m2, _, a, bound); ra2),
     (%Equal.sym(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(v64, 16)), Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 16)), he16) :
       RcP.ValRelPage0(labs, m2, _, b, bound); rb2))))))))

def RcP.val_rel_page0_frame_512(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  t: Bk.Term, +v64: Word(64n), +bound: Nat,
  +hlo: BSp.BSp.MemAgreeBelow(m2, m1, 512n),
  +hhi: RcP.MemAgreeAbove(m2, m1, 520n),
  rel: RcP.ValRelPage0(labs, m1, v64, t, bound)
) -> RcP.ValRelPage0(labs, m2, v64, t, bound):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{q, +a, +b}:
      (+rc, (hal, (hnn, (hfit, (+hskip, (hhdr, (ra, rb))))))) = rel
      RcP.val_rel_page0_frame_512.fin(labs, m1, m2, q, a, b, v64, bound, rc, hal, hnn, hfit, hskip, hhdr,
        RcP.val_rel_page0_frame_512(labs, m1, m2, a, Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 8)), bound, hlo, hhi, ra),
        RcP.val_rel_page0_frame_512(labs, m1, m2, b, Sm.Sem.load64(m1, Sm.Sem.addr32(v64, 16)), bound, hlo, hhi, rb),
        RcP.val_rel_page0_frame_512.loads(m1, m2, v64, hlo, hhi, hskip))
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

def RcP.val_rel_bound_to_page0_below512(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n), +bound: Nat,
  +h512: {Nat.is_lt(bound, 513n) == True{} : Bool},
  rel: RcP.ValRelBound(labs, mem, v64, t, bound)
) -> RcP.ValRelPage0(labs, mem, v64, t, bound):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{_, a, b}:
      (+rc, (hal, (hnn, (+hfit, (hhdr, (ra, rb)))))) = rel
      (rc, (hal, (hnn, (hfit, (BSp.BSp.Or2.inl{BSp.BSp.nat_le_trans(Nat.add(Sm.Sem.addr32(v64, 0), 24n), bound, 512n, hfit, h512)}, (hhdr,
        (RcP.val_rel_bound_to_page0_below512(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), bound, h512, ra),
         RcP.val_rel_bound_to_page0_below512(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), bound, h512, rb))))))))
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

# Convert a `Nat` to a `k`-bit `Word(k)` via `Word.inc`.
def RcP.nat_word(+k: Nat, n: Nat) -> Word(k):
  match n:
    case 0n: Word.zero(k)
    case 1n+p: Word.inc(k, RcP.nat_word(k, p))

def RcP.nat_word_double(+p: Nat, n: Nat) ->
  {RcP.nat_word(1n+p, Nat.double(n)) == WCon{False{}, RcP.nat_word(p, n)} : Word(1n+p)}:
  match n:
    case 0n: {==}
    case 1n+q:
      Equal.cong(Word(1n+p), Word(1n+p), w => Word.inc(1n+p, Word.inc(1n+p, w)),
        RcP.nat_word(1n+p, Nat.double(q)), WCon{False{}, RcP.nat_word(p, q)},
        RcP.nat_word_double(p, q))

def RcP.nat_word_of_to_nat(k: Nat, w: Word(k)) -> {RcP.nat_word(k, Word.to_nat(k, w)) == w : Word(k)}:
  match k w:
    case 0n WNil{}: {==}
    case 1n+(+p) WCon{False{}, +t}:
      Equal.trans(Word(1n+p), RcP.nat_word(1n+p, Nat.double(Word.to_nat(p, t))),
        WCon{False{}, RcP.nat_word(p, Word.to_nat(p, t))}, WCon{False{}, t},
        RcP.nat_word_double(p, Word.to_nat(p, t)),
        Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, RcP.nat_word(p, Word.to_nat(p, t)), t, RcP.nat_word_of_to_nat(p, t)))
    case 1n+(+p) WCon{True{}, +t}:
      Equal.trans(Word(1n+p), Word.inc(1n+p, RcP.nat_word(1n+p, Nat.double(Word.to_nat(p, t)))),
        WCon{True{}, RcP.nat_word(p, Word.to_nat(p, t))}, WCon{True{}, t},
        Equal.cong(Word(1n+p), Word(1n+p), w => Word.inc(1n+p, w),
          RcP.nat_word(1n+p, Nat.double(Word.to_nat(p, t))), WCon{False{}, RcP.nat_word(p, Word.to_nat(p, t))},
          RcP.nat_word_double(p, Word.to_nat(p, t))),
        Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r}, RcP.nat_word(p, Word.to_nat(p, t)), t, RcP.nat_word_of_to_nat(p, t)))

def RcP.nat_word_resize(k: Nat, w: Word(k), +m: Nat) ->
  {Sd.Word.resize(k, Nat.add(k, m), w) == Sd.Word.cat(k, m, w, Word.zero(m)) : Word(Nat.add(k, m))}:
  match k w:
    case 0n WNil{}:
      match m:
        case 0n: {==}
        case 1n+_: {==}
    case 1n+p WCon{x, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{x, r},
        Sd.Word.resize(p, Nat.add(p, m), t), Sd.Word.cat(p, m, t, Word.zero(m)), RcP.nat_word_resize(p, t, m))

def RcP.word_to_nat_zero(m: Nat) -> {Word.to_nat(m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(p, Word.zero(p)), 0n, RcP.word_to_nat_zero(p))

def RcP.word_to_nat_cat_zero(k: Nat, +m: Nat, w: Word(k)) ->
  {Word.to_nat(Nat.add(k, m), Sd.Word.cat(k, m, w, Word.zero(m))) == Word.to_nat(k, w) : Nat}:
  match k w:
    case 0n WNil{}: RcP.word_to_nat_zero(m)
    case 1n+p WCon{False{}, t}:
      Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, Word.zero(m))),
        Word.to_nat(p, t), RcP.word_to_nat_cat_zero(p, m, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Nat, Nat, x => 1n+Nat.double(x), Word.to_nat(Nat.add(p, m), Sd.Word.cat(p, m, t, Word.zero(m))),
        Word.to_nat(p, t), RcP.word_to_nat_cat_zero(p, m, t))

def RcP.nat_word_64_of_word(+k: Nat, +m: Nat, +w: Word(k)) ->
  {RcP.nat_word(Nat.add(k, m), Word.to_nat(k, w)) == Sd.Word.cat(k, m, w, Word.zero(m)) : Word(Nat.add(k, m))}:
  Equal.trans(Word(Nat.add(k, m)),
    RcP.nat_word(Nat.add(k, m), Word.to_nat(k, w)),
    RcP.nat_word(Nat.add(k, m), Word.to_nat(Nat.add(k, m), Sd.Word.cat(k, m, w, Word.zero(m)))),
    Sd.Word.cat(k, m, w, Word.zero(m)),
    Equal.cong(Nat, Word(Nat.add(k, m)), n => RcP.nat_word(Nat.add(k, m), n),
      Word.to_nat(k, w), Word.to_nat(Nat.add(k, m), Sd.Word.cat(k, m, w, Word.zero(m))),
      Equal.sym(Nat, Word.to_nat(Nat.add(k, m), Sd.Word.cat(k, m, w, Word.zero(m))), Word.to_nat(k, w),
        RcP.word_to_nat_cat_zero(k, m, w))),
    RcP.nat_word_of_to_nat(Nat.add(k, m), Sd.Word.cat(k, m, w, Word.zero(m))))

# `init_word_dag` scalar block: writes immortal `False{}`@256, `True{}`@280, `WNil{}`@304, `Nil{}`@328!
def RcP.init_word_dag_scalars_stmt() -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(256)}, Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
    Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(280)}, Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
    Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(304)}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
    Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(328)}, Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  ])

def RcP.init_word_dag_scalars_mem(+mem: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  +u = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab())
  +m1 = RcP.imm_tup_mem(mem, Lo.Lower.w64(256), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab()), u)
  +m2 = RcP.imm_tup_mem(m1, Lo.Lower.w64(280), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.true()), Vl.Val.tag.lab()), u)
  +m3 = RcP.imm_tup_mem(m2, Lo.Lower.w64(304), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wnil()), Vl.Val.tag.lab()), u)
  RcP.imm_tup_mem(m3, Lo.Lower.w64(328), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab()), u)

# Opaque Data wrapper preventing concrete-bound unfolding (e.g. 256 / 22384 / 65536).
type RcP.MemBelow<m1: List<&2, Word(8n)>, m2: List<&2, Word(8n)>, bound: Nat> is Data:
  RcP.MemBelow.mk{v: BSp.BSp.MemAgreeBelow(m1, m2, bound)}

def RcP.mem_below_unwrap(+m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +b: Nat, h: RcP.MemBelow<m1, m2, b>) ->
  BSp.BSp.MemAgreeBelow(m1, m2, b):
  match h:
    case RcP.MemBelow.mk{v}: v

def RcP.mem_below_refl(+m: List<&2, Word(8n)>, +b: Nat) -> RcP.MemBelow<m, m, b>:
  RcP.MemBelow.mk{BSp.BSp.mem_agree_below_refl(m, b)}

def RcP.mem_below_trans(+m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +m3: List<&2, Word(8n)>, +b: Nat,
  h12: RcP.MemBelow<m1, m2, b>, h23: RcP.MemBelow<m2, m3, b>
) -> RcP.MemBelow<m1, m3, b>:
  RcP.MemBelow.mk{BSp.BSp.mem_agree_below_trans(m1, m2, m3, b, RcP.mem_below_unwrap(m1, m2, b, h12), RcP.mem_below_unwrap(m2, m3, b, h23))}

def RcP.mem_below_weaken(+m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +b1: Nat, +b2: Nat,
  hle: {Nat.is_lt(b1, 1n+b2) == True{} : Bool}, h: RcP.MemBelow<m1, m2, b2>
) -> RcP.MemBelow<m1, m2, b1>:
  RcP.MemBelow.mk{BSp.BSp.mem_agree_below_weaken(m1, m2, b1, b2, hle, RcP.mem_below_unwrap(m1, m2, b2, h))}

type RcP.ScalarsRel<labs: List<&2, Lo.NameEntry>, mem: List<&2, Word(8n)>> is Data:
  RcP.ScalarsRel.mk{
    rf: RcP.ValRelPage0(labs, RcP.init_word_dag_scalars_mem(mem), Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
    rt: RcP.ValRelPage0(labs, RcP.init_word_dag_scalars_mem(mem), Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
    rw: RcP.ValRelPage0(labs, RcP.init_word_dag_scalars_mem(mem), Lo.Lower.w64(304), Pg.Program.word(0n, WNil{}), 352n),
    rn: RcP.ValRelPage0(labs, RcP.init_word_dag_scalars_mem(mem), Lo.Lower.w64(328), Pg.Program.bytes([]), 352n),
    hble: RcP.MemBelow<RcP.init_word_dag_scalars_mem(mem), mem, 256n>,
    habv: RcP.MemAgreeAbove(RcP.init_word_dag_scalars_mem(mem), mem, 352n)
  }

def RcP.init_word_dag_scalars_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.init_word_dag_scalars_stmt(), regs, mem, Sm.Bir.Step.cont{regs, RcP.init_word_dag_scalars_mem(mem)}),
                RcP.ScalarsRel<labs, mem>):
  (+hl_unit, (+hl_false, (+hl_true, (+hl_nil, (_, (+hl_wnil, _)))))) = hlabs
  +u = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab())
  +vf = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab())
  +vt = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.true()), Vl.Val.tag.lab())
  +vw = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wnil()), Vl.Val.tag.lab())
  +vn = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab())
  +m1 = RcP.imm_tup_mem(mem, Lo.Lower.w64(256), vf, u)
  +m2 = RcP.imm_tup_mem(m1, Lo.Lower.w64(280), vt, u)
  +m3 = RcP.imm_tup_mem(m2, Lo.Lower.w64(304), vw, u)
  +m4 = RcP.imm_tup_mem(m3, Lo.Lower.w64(328), vn, u)
  +s1 = Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(256)}, Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  +s2 = Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(280)}, Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  +s3 = Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(304)}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  +s4 = Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(328)}, Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  +e1 = RcP.emit_write_imm_tup_exec(~on_call, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}, Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs, mem, Lo.Lower.w64(256), vf, u, {==}, {==}, {==}, {==}, {==})
  +e2 = RcP.emit_write_imm_tup_exec(~on_call, Ir.Bir.Expr.const64{Lo.Lower.w64(280)}, Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs, m1, Lo.Lower.w64(280), vt, u, {==}, {==}, {==}, {==}, {==})
  +e3 = RcP.emit_write_imm_tup_exec(~on_call, Ir.Bir.Expr.const64{Lo.Lower.w64(304)}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs, m2, Lo.Lower.w64(304), vw, u, {==}, {==}, {==}, {==}, {==})
  +e4 = RcP.emit_write_imm_tup_exec(~on_call, Ir.Bir.Expr.const64{Lo.Lower.w64(328)}, Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs, m3, Lo.Lower.w64(328), vn, u, {==}, {==}, {==}, {==}, {==})
  +e_all = BSp.BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, Ir.Bir.Stmt.seq{s3, s4}}, regs, mem, regs, m1, Sm.Bir.Step.cont{regs, m4}, {==}, e1,
    BSp.BSp.exec_to_seq(~on_call, s2, Ir.Bir.Stmt.seq{s3, s4}, regs, m1, regs, m2, Sm.Bir.Step.cont{regs, m4}, {==}, e2,
      BSp.BSp.exec_to_seq(~on_call, s3, s4, regs, m2, regs, m3, Sm.Bir.Step.cont{regs, m4}, {==}, e3, e4)))
  +hb1 : BSp.BSp.MemAgreeBelow(m1, mem, 256n) = RcP.imm_tup_mem_agree_below(mem, Lo.Lower.w64(256), vf, u)
  +hb2 : BSp.BSp.MemAgreeBelow(m2, m1, 280n) = RcP.imm_tup_mem_agree_below(m1, Lo.Lower.w64(280), vt, u)
  +hb3 : BSp.BSp.MemAgreeBelow(m3, m2, 304n) = RcP.imm_tup_mem_agree_below(m2, Lo.Lower.w64(304), vw, u)
  +hb4 : BSp.BSp.MemAgreeBelow(m4, m3, 328n) = RcP.imm_tup_mem_agree_below(m3, Lo.Lower.w64(328), vn, u)
  +hb4_304 : BSp.BSp.MemAgreeBelow(m4, m2, 304n) =
    BSp.BSp.mem_agree_below_trans(m4, m3, m2, 304n, BSp.BSp.mem_agree_below_weaken(m4, m3, 304n, 328n, {==}, hb4), hb3)
  +hb4_280 : BSp.BSp.MemAgreeBelow(m4, m1, 280n) =
    BSp.BSp.mem_agree_below_trans(m4, m2, m1, 280n, BSp.BSp.mem_agree_below_weaken(m4, m2, 280n, 304n, {==}, hb4_304), hb2)
  +hb4_256 : BSp.BSp.MemAgreeBelow(m4, mem, 256n) =
    BSp.BSp.mem_agree_below_trans(m4, m1, mem, 256n, BSp.BSp.mem_agree_below_weaken(m4, m1, 256n, 280n, {==}, hb4_280), hb1)
  ha1 = RcP.mem_agree_above_weaken(m1, mem, 280n, 352n, {==}, RcP.imm_tup_mem_agree_above(mem, Lo.Lower.w64(256), vf, u))
  ha2 = RcP.mem_agree_above_weaken(m2, m1, 304n, 352n, {==}, RcP.imm_tup_mem_agree_above(m1, Lo.Lower.w64(280), vt, u))
  ha3 = RcP.mem_agree_above_weaken(m3, m2, 328n, 352n, {==}, RcP.imm_tup_mem_agree_above(m2, Lo.Lower.w64(304), vw, u))
  ha4 = RcP.imm_tup_mem_agree_above(m3, Lo.Lower.w64(328), vn, u)
  ha_all = RcP.mem_agree_above_trans(m4, m3, mem, 352n, ha4, RcP.mem_agree_above_trans(m3, m2, mem, 352n, ha3, RcP.mem_agree_above_trans(m2, m1, mem, 352n, ha2, ha1)))
  +ru : RcP.ValRelBound(labs, m4, u, Bk.Term.Lab{Pg.Program.name.unit()}, 352n) = (Lo.Lower.lab.unit(), (hl_unit, {==}))
  +rf = RcP.val_rel_bound_to_page0_below512(labs, m4, Pg.Program.bit(False{}), Lo.Lower.w64(256), 352n, {==},
    RcP.emit_write_imm_wcon_sound.rel_tup_after(labs, mem, m4, Lo.Lower.w64(256), vf, u, Bk.Term.Lab{Pg.Program.name.false()}, Bk.Term.Lab{Pg.Program.name.unit()},
      352n, 280n, {==}, {==}, {==}, {==}, hb4_280, (Lo.Lower.lab.false(), (hl_false, {==})), ru))
  +rt = RcP.val_rel_bound_to_page0_below512(labs, m4, Pg.Program.bit(True{}), Lo.Lower.w64(280), 352n, {==},
    RcP.emit_write_imm_wcon_sound.rel_tup_after(labs, m1, m4, Lo.Lower.w64(280), vt, u, Bk.Term.Lab{Pg.Program.name.true()}, Bk.Term.Lab{Pg.Program.name.unit()},
      352n, 304n, {==}, {==}, {==}, {==}, hb4_304, (Lo.Lower.lab.true(), (hl_true, {==})), ru))
  +rw = RcP.val_rel_bound_to_page0_below512(labs, m4, Pg.Program.word(0n, WNil{}), Lo.Lower.w64(304), 352n, {==},
    RcP.emit_write_imm_wcon_sound.rel_tup_after(labs, m2, m4, Lo.Lower.w64(304), vw, u, Bk.Term.Lab{Pg.Program.name.wnil()}, Bk.Term.Lab{Pg.Program.name.unit()},
      352n, 328n, {==}, {==}, {==}, {==}, hb4, (Lo.Lower.lab.wnil(), (hl_wnil, {==})), ru))
  +rn = RcP.val_rel_bound_to_page0_below512(labs, m4, Pg.Program.bytes([]), Lo.Lower.w64(328), 352n, {==},
    RcP.emit_write_imm_wcon_sound.rel_tup(labs, m3, Lo.Lower.w64(328), vn, u, Bk.Term.Lab{Pg.Program.name.nil()}, Bk.Term.Lab{Pg.Program.name.unit()},
      352n, {==}, {==}, {==}, (Lo.Lower.lab.nil(), (hl_nil, {==})), ru))
  Tuple{e_all, RcP.ScalarsRel.mk{rf, rt, rw, rn, RcP.MemBelow.mk{hb4_256}, ha_all}}

# --- 5D. `nat_word` Ring Identities & `init_levels_1_7` / `init_level_8` / `init_word_dag_first_run` ---

def RcP.word_adc_inc_r(k: Nat, a: Word(k), b: Word(k)) ->
  {Word.adc(k, a, Word.inc(k, b), False{}, False{}) == Word.adc(k, a, b, False{}, True{}) : Word(k)}:
  match k a b:
    case 0n WNil{} WNil{}: {==}
    case 1n+p WCon{False{}, ta} WCon{False{}, tb}: {==}
    case 1n+p WCon{True{}, ta} WCon{False{}, tb}: {==}
    case 1n+p WCon{False{}, ta} WCon{True{}, tb}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.adc(p, ta, Word.inc(p, tb), False{}, False{}),
        Word.adc(p, ta, tb, False{}, True{}), RcP.word_adc_inc_r(p, ta, tb))
    case 1n+p WCon{True{}, ta} WCon{True{}, tb}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r},
        Word.adc(p, ta, Word.inc(p, tb), False{}, False{}),
        Word.adc(p, ta, tb, False{}, True{}), RcP.word_adc_inc_r(p, ta, tb))

def RcP.word_adc_true_inc(k: Nat, a: Word(k), b: Word(k)) ->
  {Word.adc(k, a, b, False{}, True{}) == Word.inc(k, Word.adc(k, a, b, False{}, False{})) : Word(k)}:
  match k a b:
    case 0n WNil{} WNil{}: {==}
    case 1n+p WCon{False{}, ta} WCon{False{}, tb}: {==}
    case 1n+p WCon{True{}, ta} WCon{False{}, tb}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.adc(p, ta, tb, False{}, True{}),
        Word.inc(p, Word.adc(p, ta, tb, False{}, False{})), RcP.word_adc_true_inc(p, ta, tb))
    case 1n+p WCon{False{}, ta} WCon{True{}, tb}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.adc(p, ta, tb, False{}, True{}),
        Word.inc(p, Word.adc(p, ta, tb, False{}, False{})), RcP.word_adc_true_inc(p, ta, tb))
    case 1n+p WCon{True{}, ta} WCon{True{}, tb}: {==}

def RcP.nat_word_add(+k: Nat, +a: Nat, b: Nat) ->
  {Word.add(k, RcP.nat_word(k, a), RcP.nat_word(k, b)) == RcP.nat_word(k, Nat.add(a, b)) : Word(k)}:
  match b:
    case 0n:
      Equal.trans(Word(k), Word.add(k, RcP.nat_word(k, a), Word.zero(k)), RcP.nat_word(k, a), RcP.nat_word(k, Nat.add(a, 0n)),
        BSp.BSp.word_add_zero_r(k, RcP.nat_word(k, a)),
        Equal.cong(Nat, Word(k), n => RcP.nat_word(k, n), a, Nat.add(a, 0n), Equal.sym(Nat, Nat.add(a, 0n), a, LP.LP.nat_add_zero_r(a))))
    case 1n+(+q):
      Equal.trans(Word(k),
        Word.add(k, RcP.nat_word(k, a), Word.inc(k, RcP.nat_word(k, q))),
        Word.inc(k, Word.add(k, RcP.nat_word(k, a), RcP.nat_word(k, q))),
        RcP.nat_word(k, Nat.add(a, 1n+q)),
        Equal.trans(Word(k),
          Word.adc(k, RcP.nat_word(k, a), Word.inc(k, RcP.nat_word(k, q)), False{}, False{}),
          Word.adc(k, RcP.nat_word(k, a), RcP.nat_word(k, q), False{}, True{}),
          Word.inc(k, Word.adc(k, RcP.nat_word(k, a), RcP.nat_word(k, q), False{}, False{})),
          RcP.word_adc_inc_r(k, RcP.nat_word(k, a), RcP.nat_word(k, q)),
          RcP.word_adc_true_inc(k, RcP.nat_word(k, a), RcP.nat_word(k, q))),
        Equal.trans(Word(k),
          Word.inc(k, Word.add(k, RcP.nat_word(k, a), RcP.nat_word(k, q))),
          Word.inc(k, RcP.nat_word(k, Nat.add(a, q))),
          RcP.nat_word(k, Nat.add(a, 1n+q)),
          Equal.cong(Word(k), Word(k), w => Word.inc(k, w),
            Word.add(k, RcP.nat_word(k, a), RcP.nat_word(k, q)), RcP.nat_word(k, Nat.add(a, q)), RcP.nat_word_add(k, a, q)),
          Equal.cong(Nat, Word(k), n => RcP.nat_word(k, n), 1n+Nat.add(a, q), Nat.add(a, 1n+q),
            Equal.sym(Nat, Nat.add(a, 1n+q), 1n+Nat.add(a, q), LP.LP.nat_add_succ_r(a, q)))))

def RcP.shl_put_true_inc(p: Nat, w: Word(p)) ->
  {Word.shl.put(p, True{}, w) == Word.inc(p, Word.shl.put(p, False{}, w)) : Word(p)}:
  match p w:
    case 0n WNil{}: {==}
    case 1n+q WCon{_, _}: {==}

def RcP.word_shl_put_inc(p: Nat, w: Word(p)) ->
  {Word.shl.put(p, False{}, Word.inc(p, w)) == Word.inc(p, Word.shl.put(p, True{}, w)) : Word(p)}:
  match p w:
    case 0n WNil{}: {==}
    case 1n+q WCon{False{}, t}:
      Equal.cong(Word(q), Word(1n+q), r => WCon{False{}, r},
        Word.shl.put(q, True{}, t), Word.inc(q, Word.shl.put(q, False{}, t)), RcP.shl_put_true_inc(q, t))
    case 1n+q WCon{True{}, t}:
      Equal.cong(Word(q), Word(1n+q), r => WCon{False{}, r},
        Word.shl.put(q, False{}, Word.inc(q, t)), Word.inc(q, Word.shl.put(q, True{}, t)),
        RcP.word_shl_put_inc(q, t))

def RcP.word_shl_inc(p: Nat, w: Word(1n+p)) ->
  {Word.shl(1n+p, Word.inc(1n+p, w)) == Word.inc(1n+p, Word.inc(1n+p, Word.shl(1n+p, w))) : Word(1n+p)}:
  match w:
    case WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.shl.put(p, True{}, t), Word.inc(p, Word.shl.put(p, False{}, t)), RcP.shl_put_true_inc(p, t))
    case WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
        Word.shl.put(p, False{}, Word.inc(p, t)), Word.inc(p, Word.shl.put(p, True{}, t)),
        RcP.word_shl_put_inc(p, t))

def RcP.shl_put_zero_eq(p: Nat) -> {WCon{False{}, Word.shl.put(p, False{}, Word.zero(p))} == Word.zero(1n+p) : Word(1n+p)}:
  match p:
    case 0n: {==}
    case 1n+q:
      Equal.cong(Word(1n+q), Word(2n+q), r => WCon{False{}, r},
        WCon{False{}, Word.shl.put(q, False{}, Word.zero(q))}, Word.zero(1n+q), RcP.shl_put_zero_eq(q))

def RcP.nat_word_shl(+p: Nat, n: Nat) ->
  {Word.shl(1n+p, RcP.nat_word(1n+p, n)) == RcP.nat_word(1n+p, Nat.double(n)) : Word(1n+p)}:
  match n:
    case 0n: RcP.shl_put_zero_eq(p)
    case 1n+(+q):
      Equal.trans(Word(1n+p),
        Word.shl(1n+p, Word.inc(1n+p, RcP.nat_word(1n+p, q))),
        Word.inc(1n+p, Word.inc(1n+p, Word.shl(1n+p, RcP.nat_word(1n+p, q)))),
        Word.inc(1n+p, Word.inc(1n+p, RcP.nat_word(1n+p, Nat.double(q)))),
        RcP.word_shl_inc(p, RcP.nat_word(1n+p, q)),
        Equal.cong(Word(1n+p), Word(1n+p), w => Word.inc(1n+p, Word.inc(1n+p, w)),
          Word.shl(1n+p, RcP.nat_word(1n+p, q)), RcP.nat_word(1n+p, Nat.double(q)), RcP.nat_word_shl(p, q)))

def RcP.word_mul_go_zero(m: Nat, +b: Word(64n), +acc: Word(64n)) ->
  {Word.mul.go(64n, m, Word.zero(m), b, acc) == acc : Word(64n)}:
  match m:
    case 0n: {==}
    case 1n+p: RcP.word_mul_go_zero(p, Word.shl(64n, b), acc)

def RcP.nat_add_self_double(b: Nat) -> {Nat.add(b, b) == Nat.double(b) : Nat}:
  match b:
    case 0n: {==}
    case 1n+(+p):
      Equal.trans(Nat, 1n+Nat.add(p, 1n+p), 2n+Nat.add(p, p), 2n+Nat.double(p),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+p), 1n+Nat.add(p, p), LP.LP.nat_add_succ_r(p, p)),
        Equal.cong(Nat, Nat, x => 2n+x, Nat.add(p, p), Nat.double(p), RcP.nat_add_self_double(p)))

def RcP.nat_mul_double_l(a: Nat, +b: Nat) -> {Nat.mul(Nat.double(a), b) == Nat.mul(a, Nat.double(b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+(+p):
      +ih = RcP.nat_mul_double_l(p, b)
      Equal.trans(Nat,
        Nat.add(b, Nat.add(b, Nat.mul(Nat.double(p), b))),
        Nat.add(b, Nat.add(b, Nat.mul(p, Nat.double(b)))),
        Nat.add(Nat.double(b), Nat.mul(p, Nat.double(b))),
        Equal.cong(Nat, Nat, x => Nat.add(b, Nat.add(b, x)), Nat.mul(Nat.double(p), b), Nat.mul(p, Nat.double(b)), ih),
        Equal.trans(Nat,
          Nat.add(b, Nat.add(b, Nat.mul(p, Nat.double(b)))),
          Nat.add(Nat.add(b, b), Nat.mul(p, Nat.double(b))),
          Nat.add(Nat.double(b), Nat.mul(p, Nat.double(b))),
          Equal.sym(Nat, Nat.add(Nat.add(b, b), Nat.mul(p, Nat.double(b))), Nat.add(b, Nat.add(b, Nat.mul(p, Nat.double(b)))),
            BSp.BSp.nat_add_assoc(b, b, Nat.mul(p, Nat.double(b)))),
          Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(p, Nat.double(b))), Nat.add(b, b), Nat.double(b), RcP.nat_add_self_double(b))))

def RcP.nat_word_mul_go(m: Nat, a: Word(m), +b_n: Nat, +acc_n: Nat) ->
  {Word.mul.go(64n, m, a, RcP.nat_word(64n, b_n), RcP.nat_word(64n, acc_n))
    == RcP.nat_word(64n, Nat.add(acc_n, Nat.mul(Word.to_nat(m, a), b_n))) : Word(64n)}:
  match m a:
    case 0n WNil{}:
      Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n), acc_n, Nat.add(acc_n, 0n),
        Equal.sym(Nat, Nat.add(acc_n, 0n), acc_n, LP.LP.nat_add_zero_r(acc_n)))
    case 1n+(+p) WCon{False{}, +t}:
      Equal.trans(Word(64n),
        Word.mul.go(64n, p, t, Word.shl(64n, RcP.nat_word(64n, b_n)), RcP.nat_word(64n, acc_n)),
        Word.mul.go(64n, p, t, RcP.nat_word(64n, Nat.double(b_n)), RcP.nat_word(64n, acc_n)),
        RcP.nat_word(64n, Nat.add(acc_n, Nat.mul(Nat.double(Word.to_nat(p, t)), b_n))),
        Equal.cong(Word(64n), Word(64n), w => Word.mul.go(64n, p, t, w, RcP.nat_word(64n, acc_n)),
          Word.shl(64n, RcP.nat_word(64n, b_n)), RcP.nat_word(64n, Nat.double(b_n)), RcP.nat_word_shl(63n, b_n)),
        Equal.trans(Word(64n),
          Word.mul.go(64n, p, t, RcP.nat_word(64n, Nat.double(b_n)), RcP.nat_word(64n, acc_n)),
          RcP.nat_word(64n, Nat.add(acc_n, Nat.mul(Word.to_nat(p, t), Nat.double(b_n)))),
          RcP.nat_word(64n, Nat.add(acc_n, Nat.mul(Nat.double(Word.to_nat(p, t)), b_n))),
          RcP.nat_word_mul_go(p, t, Nat.double(b_n), acc_n),
          Equal.cong(Nat, Word(64n), x => RcP.nat_word(64n, Nat.add(acc_n, x)),
            Nat.mul(Word.to_nat(p, t), Nat.double(b_n)), Nat.mul(Nat.double(Word.to_nat(p, t)), b_n),
            Equal.sym(Nat, Nat.mul(Nat.double(Word.to_nat(p, t)), b_n), Nat.mul(Word.to_nat(p, t), Nat.double(b_n)),
              RcP.nat_mul_double_l(Word.to_nat(p, t), b_n)))))
    case 1n+(+p) WCon{True{}, +t}:
      Equal.trans(Word(64n),
        Word.mul.go(64n, p, t, Word.shl(64n, RcP.nat_word(64n, b_n)), Word.add(64n, RcP.nat_word(64n, acc_n), RcP.nat_word(64n, b_n))),
        Word.mul.go(64n, p, t, RcP.nat_word(64n, Nat.double(b_n)), RcP.nat_word(64n, Nat.add(acc_n, b_n))),
        RcP.nat_word(64n, Nat.add(acc_n, Nat.add(b_n, Nat.mul(Nat.double(Word.to_nat(p, t)), b_n)))),
        Equal.trans(Word(64n),
          Word.mul.go(64n, p, t, Word.shl(64n, RcP.nat_word(64n, b_n)), Word.add(64n, RcP.nat_word(64n, acc_n), RcP.nat_word(64n, b_n))),
          Word.mul.go(64n, p, t, RcP.nat_word(64n, Nat.double(b_n)), Word.add(64n, RcP.nat_word(64n, acc_n), RcP.nat_word(64n, b_n))),
          Word.mul.go(64n, p, t, RcP.nat_word(64n, Nat.double(b_n)), RcP.nat_word(64n, Nat.add(acc_n, b_n))),
          Equal.cong(Word(64n), Word(64n), w => Word.mul.go(64n, p, t, w, Word.add(64n, RcP.nat_word(64n, acc_n), RcP.nat_word(64n, b_n))),
            Word.shl(64n, RcP.nat_word(64n, b_n)), RcP.nat_word(64n, Nat.double(b_n)), RcP.nat_word_shl(63n, b_n)),
          Equal.cong(Word(64n), Word(64n), w => Word.mul.go(64n, p, t, RcP.nat_word(64n, Nat.double(b_n)), w),
            Word.add(64n, RcP.nat_word(64n, acc_n), RcP.nat_word(64n, b_n)), RcP.nat_word(64n, Nat.add(acc_n, b_n)),
            RcP.nat_word_add(64n, acc_n, b_n))),
        Equal.trans(Word(64n),
          Word.mul.go(64n, p, t, RcP.nat_word(64n, Nat.double(b_n)), RcP.nat_word(64n, Nat.add(acc_n, b_n))),
          RcP.nat_word(64n, Nat.add(Nat.add(acc_n, b_n), Nat.mul(Word.to_nat(p, t), Nat.double(b_n)))),
          RcP.nat_word(64n, Nat.add(acc_n, Nat.add(b_n, Nat.mul(Nat.double(Word.to_nat(p, t)), b_n)))),
          RcP.nat_word_mul_go(p, t, Nat.double(b_n), Nat.add(acc_n, b_n)),
          Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n),
            Nat.add(Nat.add(acc_n, b_n), Nat.mul(Word.to_nat(p, t), Nat.double(b_n))),
            Nat.add(acc_n, Nat.add(b_n, Nat.mul(Nat.double(Word.to_nat(p, t)), b_n))),
            Equal.trans(Nat,
              Nat.add(Nat.add(acc_n, b_n), Nat.mul(Word.to_nat(p, t), Nat.double(b_n))),
              Nat.add(acc_n, Nat.add(b_n, Nat.mul(Word.to_nat(p, t), Nat.double(b_n)))),
              Nat.add(acc_n, Nat.add(b_n, Nat.mul(Nat.double(Word.to_nat(p, t)), b_n))),
              BSp.BSp.nat_add_assoc(acc_n, b_n, Nat.mul(Word.to_nat(p, t), Nat.double(b_n))),
              Equal.cong(Nat, Nat, x => Nat.add(acc_n, Nat.add(b_n, x)),
                Nat.mul(Word.to_nat(p, t), Nat.double(b_n)), Nat.mul(Nat.double(Word.to_nat(p, t)), b_n),
                Equal.sym(Nat, Nat.mul(Nat.double(Word.to_nat(p, t)), b_n), Nat.mul(Word.to_nat(p, t), Nat.double(b_n)),
                  RcP.nat_mul_double_l(Word.to_nat(p, t), b_n)))))))

def RcP.nat_word_mul(+a_n: Nat, +b_n: Nat) ->
  {Word.mul(64n, RcP.nat_word(64n, a_n), RcP.nat_word(64n, b_n))
    == RcP.nat_word(64n, Nat.mul(Word.to_nat(64n, RcP.nat_word(64n, a_n)), b_n)) : Word(64n)}:
  RcP.nat_word_mul_go(64n, RcP.nat_word(64n, a_n), b_n, 0n)

# Fast O(32) U32-to-Nat comparison & arithmetic helpers (avoid unary `65536n` blowup!)
def RcP.nat_lt_of_u32(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.trans(Bool, Cmp.is_lt(Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wb))),
        Cmp.is_lt(Word.cmp(32n, wa, wb)), True{},
        Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wb)),
          Word.cmp(32n, wa, wb), Ar.cmp.nat(32n, wa, wb)), h)

def RcP.nat_word_u32(u: U32) -> {RcP.nat_word(64n, U32.to_nat(u)) == Lo.Lower.w64(u) : Word(64n)}:
  match u:
    case U32{w}:
      RcP.nat_word_64_of_word(32n, 32n, w)

def RcP.u32_add_to_nat(a: U32, b: U32,
  h: {Ar.cout(32n, Ar.bits(a), Ar.bits(b), False{}) == False{} : Bool}
) -> {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+wa} U32{+wb}:
      Ar.nc(32n, wa, wb, False{}, h)

def RcP.word_low_cat(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) ->
  {Sd.Word.low(n, m, Sd.Word.cat(n, m, a, b)) == a : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n+p WCon{x, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{x, r},
        Sd.Word.low(p, m, Sd.Word.cat(p, m, t, b)), t, RcP.word_low_cat(p, m, t, b))

def RcP.addr32_w64_u32(u: U32) -> {Sm.Sem.addr32(Lo.Lower.w64(u), 0) == U32.to_nat(u) : Nat}:
  match u:
    case U32{+w}:
      Equal.trans(Nat, Sm.Sem.addr32(Sd.Word.cat(32n, 32n, w, Word.zero(32n)), 0),
        Word.to_nat(32n, Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, w, Word.zero(32n)))),
        Word.to_nat(32n, w),
        LP.LP.addr32_zero(Sd.Word.cat(32n, 32n, w, Word.zero(32n))),
        Equal.cong(Word(32n), Nat, x => Word.to_nat(32n, x),
          Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, w, Word.zero(32n))), w,
          RcP.word_low_cat(32n, 32n, w, Word.zero(32n))))

def RcP.w64_u32_add(+a: U32, +b: U32,
  h: {Ar.cout(32n, Ar.bits(a), Ar.bits(b), False{}) == False{} : Bool}
) -> {Word.add(64n, Lo.Lower.w64(a), Lo.Lower.w64(b)) == Lo.Lower.w64(U32.add(a, b)) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.add(64n, Lo.Lower.w64(a), Lo.Lower.w64(b)),
    Word.add(64n, RcP.nat_word(64n, U32.to_nat(a)), RcP.nat_word(64n, U32.to_nat(b))),
    Lo.Lower.w64(U32.add(a, b)),
    Equal.trans(Word(64n),
      Word.add(64n, Lo.Lower.w64(a), Lo.Lower.w64(b)),
      Word.add(64n, RcP.nat_word(64n, U32.to_nat(a)), Lo.Lower.w64(b)),
      Word.add(64n, RcP.nat_word(64n, U32.to_nat(a)), RcP.nat_word(64n, U32.to_nat(b))),
      Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(b)), Lo.Lower.w64(a), RcP.nat_word(64n, U32.to_nat(a)),
        Equal.sym(Word(64n), RcP.nat_word(64n, U32.to_nat(a)), Lo.Lower.w64(a), RcP.nat_word_u32(a))),
      Equal.cong(Word(64n), Word(64n), w => Word.add(64n, RcP.nat_word(64n, U32.to_nat(a)), w), Lo.Lower.w64(b), RcP.nat_word(64n, U32.to_nat(b)),
        Equal.sym(Word(64n), RcP.nat_word(64n, U32.to_nat(b)), Lo.Lower.w64(b), RcP.nat_word_u32(b)))),
    Equal.trans(Word(64n),
      Word.add(64n, RcP.nat_word(64n, U32.to_nat(a)), RcP.nat_word(64n, U32.to_nat(b))),
      RcP.nat_word(64n, Nat.add(U32.to_nat(a), U32.to_nat(b))),
      Lo.Lower.w64(U32.add(a, b)),
      RcP.nat_word_add(64n, U32.to_nat(a), U32.to_nat(b)),
      Equal.trans(Word(64n),
        RcP.nat_word(64n, Nat.add(U32.to_nat(a), U32.to_nat(b))),
        RcP.nat_word(64n, U32.to_nat(U32.add(a, b))),
        Lo.Lower.w64(U32.add(a, b)),
        Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n), Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(U32.add(a, b)),
          Equal.sym(Nat, U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), RcP.u32_add_to_nat(a, b, h))),
        RcP.nat_word_u32(U32.add(a, b)))))

# Shared inner-body statement executed by BOTH `init_levels_1_7` and `init_level_8`
# after computing `addr_r`: `[pick_bit; emit_write_imm_wcon; v_r = v_r + 1]`.
def RcP.init_dag_step_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  +prev_r = {2n+tmp_base : Nat}
  +v_r = {4n+tmp_base : Nat}
  +addr_r = {5n+tmp_base : Nat}
  +bit_r = {6n+tmp_base : Nat}
  +pick_bit = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
    Ir.Bir.Stmt.set{bit_r, Ir.Bir.Expr.const64{Lo.Lower.w64(280)}},
    Ir.Bir.Stmt.set{bit_r, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}}
  } : Ir.Bir.Stmt}
  +tail_expr = {Ir.Bir.Expr.op{Ir.Bir.Op.add{},
    Ir.Bir.Expr.get{prev_r},
    Ir.Bir.Expr.op{Ir.Bir.Op.mul{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}} : Ir.Bir.Expr}
  Ir.Bir.do([
    pick_bit,
    Rc.Rc.emit_write_imm_wcon(addr_r, Ir.Bir.Expr.get{bit_r}, tail_expr),
    Ir.Bir.Stmt.set{v_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{v_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
  ])

# `Word(64n)` value of `bit` register (`280` if `True{}`, `256` if `False{}`).
def RcP.bit_addr(x: Bool) -> Word(64n):
  match x:
    case True{}: Lo.Lower.w64(280)
    case False{}: Lo.Lower.w64(256)

def RcP.val_rel_bound_to_page0_above520.fin2(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +p1: Word(64n), +p2: Word(64n), +k: Nat, +x: Bool, +t: Word(k), +bound: Nat,
  +rc0: U32,
  +hal0: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  +hnn0: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +hfit0: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 24n), 1n+bound) == True{} : Bool},
  +hge0: {Nat.is_lt(519n, Sm.Sem.addr32(p, 0)) == True{} : Bool},
  +hhdr0: {Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)) == Vl.Node.header(rc0, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2) : Word(64n)},
  rl_wcon: RcP.ValRelPage0(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8)), Bk.Term.Lab{Pg.Program.name.wcon()}, bound),
  +rc1: U32,
  +hal1: {Sd.Word.low(3n, 61n, p1) == Word.zero(3n) : Word(3n)},
  +hnn1: {Sd.Word.is_zero(64n, p1) == False{} : Bool},
  +hfit1: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p1, 0), 24n), 1n+bound) == True{} : Bool},
  +hge1: {Nat.is_lt(519n, Sm.Sem.addr32(p1, 0)) == True{} : Bool},
  +hhdr1: {Sm.Sem.load64(mem, Sm.Sem.addr32(p1, 0)) == Vl.Node.header(rc1, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2) : Word(64n)},
  +hge2: {Nat.is_lt(519n, Sm.Sem.addr32(p2, 0)) == True{} : Bool},
  +hld0_16: {Sm.Sem.load64(mem, Sm.Sem.addr32(p, 16)) == p1 : Word(64n)},
  +hld1_16: {Sm.Sem.load64(mem, Sm.Sem.addr32(p1, 16)) == p2 : Word(64n)},
  r2_p2: RcP.ValRelBound(labs, mem, p2, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}, bound),
  rbit: RcP.ValRelPage0(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(p1, 8)), Pg.Program.bit(x), bound),
  rtail: RcP.ValRelPage0(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(p2, 8)), Pg.Program.word(k, t), bound)
) -> RcP.ValRelPage0(labs, mem, p, Pg.Program.word(1n+k, WCon{x, t}), bound):
  (+rc2, (hal2, (hnn2, (hfit2, (hhdr2, (_, rl_unit)))))) = r2_p2
  +r2_ok : RcP.ValRelPage0(labs, mem, p2, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}, bound) =
    (rc2, (hal2, (hnn2, (hfit2, (BSp.BSp.Or2.inr{hge2}, (hhdr2, (rtail, rl_unit)))))))
  +r1_ok : RcP.ValRelPage0(labs, mem, p1, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(x),
             Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}}, bound) =
    (rc1, (hal1, (hnn1, (hfit1, (BSp.BSp.Or2.inr{hge1}, (hhdr1, (rbit,
      (%Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(p1, 16)), p2, hld1_16) :
        RcP.ValRelPage0(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}, bound); r2_ok))))))))
  (rc0, (hal0, (hnn0, (hfit0, (BSp.BSp.Or2.inr{hge0}, (hhdr0, (rl_wcon,
    (%Equal.sym(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(p, 16)), p1, hld0_16) :
      RcP.ValRelPage0(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(x),
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}}, bound); r1_ok))))))))

def RcP.val_rel_bound_to_page0_above520.fin(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +p1: Word(64n), +p2: Word(64n), +k: Nat, +x: Bool, +t: Word(k), +bound: Nat,
  +rc0: U32,
  +hal0: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  +hnn0: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +hfit0: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 24n), 1n+bound) == True{} : Bool},
  +hge0: {Nat.is_lt(519n, Sm.Sem.addr32(p, 0)) == True{} : Bool},
  +hhdr0: {Sm.Sem.load64(mem, Sm.Sem.addr32(p, 0)) == Vl.Node.header(rc0, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2) : Word(64n)},
  rl_wcon: RcP.ValRelPage0(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(p, 8)), Bk.Term.Lab{Pg.Program.name.wcon()}, bound),
  +hge1: {Nat.is_lt(519n, Sm.Sem.addr32(p1, 0)) == True{} : Bool},
  +hge2: {Nat.is_lt(519n, Sm.Sem.addr32(p2, 0)) == True{} : Bool},
  +hld0_16: {Sm.Sem.load64(mem, Sm.Sem.addr32(p, 16)) == p1 : Word(64n)},
  +hld1_16: {Sm.Sem.load64(mem, Sm.Sem.addr32(p1, 16)) == p2 : Word(64n)},
  r1_p1: RcP.ValRelBound(labs, mem, p1, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(x),
           Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}}, bound),
  rbit: RcP.ValRelPage0(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(p1, 8)), Pg.Program.bit(x), bound),
  rtail: RcP.ValRelPage0(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(p2, 8)), Pg.Program.word(k, t), bound)
) -> RcP.ValRelPage0(labs, mem, p, Pg.Program.word(1n+k, WCon{x, t}), bound):
  (+rc1, (hal1, (hnn1, (hfit1, (hhdr1, (_, r2)))))) = r1_p1
  +r2_p2 : RcP.ValRelBound(labs, mem, p2, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}, bound) =
    (%hld1_16 : RcP.ValRelBound(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}, bound); r2)
  RcP.val_rel_bound_to_page0_above520.fin2(labs, mem, p, p1, p2, k, x, t, bound,
    rc0, hal0, hnn0, hfit0, hge0, hhdr0, rl_wcon, rc1, hal1, hnn1, hfit1, hge1, hhdr1, hge2, hld0_16, hld1_16, r2_p2, rbit, rtail)

def RcP.val_rel_bound_to_page0_above520(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +k: Nat, +x: Bool, +t: Word(k), +bound: Nat,
  +hge520: {Nat.is_lt(519n, Sm.Sem.addr32(p, 0)) == True{} : Bool},
  +ha1: {Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(24)), 0) == Nat.add(Sm.Sem.addr32(p, 0), 24n) : Nat},
  +ha2: {Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(48)), 0) == Nat.add(Sm.Sem.addr32(p, 0), 48n) : Nat},
  +hld0_16: {Sm.Sem.load64(mem, Sm.Sem.addr32(p, 16)) == Word.add(64n, p, Lo.Lower.w64(24)) : Word(64n)},
  +hld1_16: {Sm.Sem.load64(mem, Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(24)), 16)) == Word.add(64n, p, Lo.Lower.w64(48)) : Word(64n)},
  rel: RcP.ValRelBound(labs, mem, p, Pg.Program.word(1n+k, WCon{x, t}), bound),
  rbit: RcP.ValRelPage0(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(24)), 8)), Pg.Program.bit(x), bound),
  rtail: RcP.ValRelPage0(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(48)), 8)), Pg.Program.word(k, t), bound)
) -> RcP.ValRelPage0(labs, mem, p, Pg.Program.word(1n+k, WCon{x, t}), bound):
  (+rc0, (hal0, (hnn0, (hfit0, (hhdr0, (rl_wcon, r1)))))) = rel
  +p1 = Word.add(64n, p, Lo.Lower.w64(24))
  +p2 = Word.add(64n, p, Lo.Lower.w64(48))
  +p0 = Sm.Sem.addr32(p, 0)
  +hge1 : {Nat.is_lt(519n, Sm.Sem.addr32(p1, 0)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p1, 0), Nat.add(p0, 24n), ha1) : {Nat.is_lt(519n, _) == True{} : Bool};
     BSp.BSp.nat_le_trans(520n, p0, Nat.add(p0, 24n), hge520,
       (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 24n)) == True{} : Bool};
        (%LP.LP.nat_add_succ_r(p0, 24n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 0n, 25n, {==})))))
  +hge2 : {Nat.is_lt(519n, Sm.Sem.addr32(p2, 0)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p2, 0), Nat.add(p0, 48n), ha2) : {Nat.is_lt(519n, _) == True{} : Bool};
     BSp.BSp.nat_le_trans(520n, p0, Nat.add(p0, 48n), hge520,
       (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 48n)) == True{} : Bool};
        (%LP.LP.nat_add_succ_r(p0, 48n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 0n, 49n, {==})))))
  +r1_p1 : RcP.ValRelBound(labs, mem, p1, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(x),
             Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}}, bound) =
    (%hld0_16 : RcP.ValRelBound(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(x),
       Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(k, t), Bk.Term.Lab{Pg.Program.name.unit()}}}, bound); r1)
  RcP.val_rel_bound_to_page0_above520.fin(labs, mem, p, p1, p2, k, x, t, bound,
    rc0, hal0, hnn0, hfit0, hge520, hhdr0, rl_wcon, hge1, hge2, hld0_16, hld1_16, r1_p1, rbit, rtail)

def RcP.word_and_zero_r(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.and(p, t, Word.zero(p)), Word.zero(p), RcP.word_and_zero_r(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.and(p, t, Word.zero(p)), Word.zero(p), RcP.word_and_zero_r(p, t))

def RcP.is_nonzero_wcon_true(+t: Word(63n)) -> {Sm.Sem.is_nonzero(WCon{True{}, t}) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), Cmp.is_eq(Word.cmp(64n, WCon{True{}, t}, Word.zero(64n))), False{},
    LP.LP.word_cmp_ne_false(64n, WCon{True{}, t}, Word.zero(64n),
      heq => LP.LP.tf(Empty, Equal.cong(Word(64n), Bool, w => RcP.w_head(63n, w), WCon{True{}, t}, Word.zero(64n), heq))))

def RcP.pick_bit_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  x: Bool, +v_hi: Word(63n),
  +hv: {Sm.Sem.reg_get(regs, 4n+tmp_base) == WCon{x, v_hi} : Word(64n)}
) ->
  BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(280)}},
      Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}}
    }, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 6n+tmp_base, RcP.bit_addr(x)), mem}):
  match x:
    case True{}:
      +ce = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}} : Ir.Bir.Expr}
      +st = {Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(280)}} : Ir.Bir.Stmt}
      +sf = {Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}} : Ir.Bir.Stmt}
      +hcond : {Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(1))) == True{} : Bool} =
        Equal.trans(Bool,
          Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(1))),
          Sm.Sem.is_nonzero(WCon{True{}, Word.and(63n, v_hi, Word.zero(63n))}), True{},
          Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Word.and(64n, w, Lo.Lower.w64(1))),
            Sm.Sem.reg_get(regs, 4n+tmp_base), WCon{True{}, v_hi}, hv),
          RcP.is_nonzero_wcon_true(Word.and(63n, v_hi, Word.zero(63n))))
      BSp.BSp.exec_to_if_true(~on_call, ce, st, sf, regs, mem,
        Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 6n+tmp_base, Lo.Lower.w64(280)), mem}, hcond,
        BSp.BSp.exec_to_set(~on_call, 6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(280)}, regs, mem))
    case False{}:
      +ce = {Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}} : Ir.Bir.Expr}
      +st = {Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(280)}} : Ir.Bir.Stmt}
      +sf = {Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}} : Ir.Bir.Stmt}
      +hcond : {Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(1))) == False{} : Bool} =
        Equal.trans(Bool,
          Sm.Sem.is_nonzero(Word.and(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(1))),
          Sm.Sem.is_nonzero(WCon{False{}, Word.and(63n, v_hi, Word.zero(63n))}), False{},
          Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Word.and(64n, w, Lo.Lower.w64(1))),
            Sm.Sem.reg_get(regs, 4n+tmp_base), WCon{False{}, v_hi}, hv),
          Equal.cong(Word(63n), Bool, r => Sm.Sem.is_nonzero(WCon{False{}, r}),
            Word.and(63n, v_hi, Word.zero(63n)), Word.zero(63n), RcP.word_and_zero_r(63n, v_hi)))
      BSp.BSp.exec_to_if_false(~on_call, ce, st, sf, regs, mem,
        Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 6n+tmp_base, Lo.Lower.w64(256)), mem}, hcond,
        BSp.BSp.exec_to_set(~on_call, 6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}, regs, mem))

def RcP.init_dag_step_sound.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +tmp_base: Nat, +k: Nat, +x: Bool, +t: Word(k),
  +regs: List<&2, Word(64n)>, +r1: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +v_w: Word(64n), +vbit: Word(64n), +vtail: Word(64n), +bound: Nat,
  +hge520: {Nat.is_lt(519n, Sm.Sem.addr32(p, 0)) == True{} : Bool},
  +ha1: {Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(24)), 0) == Nat.add(Sm.Sem.addr32(p, 0), 24n) : Nat},
  +ha2: {Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(48)), 0) == Nat.add(Sm.Sem.addr32(p, 0), 48n) : Nat},
  +hfit: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 72n), 1n+bound) == True{} : Bool},
  +e_pb: BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(280)}},
      Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}}
    }, regs, mem, Sm.Bir.Step.cont{r1, mem}),
  +hv1: {Sm.Sem.reg_get(r1, 4n+tmp_base) == v_w : Word(64n)},
  +rbit_p0: RcP.ValRelPage0(labs, mem, vbit, Pg.Program.bit(x), Sm.Sem.addr32(p, 0)),
  +rtail_p0: RcP.ValRelPage0(labs, mem, vtail, Pg.Program.word(k, t), Sm.Sem.addr32(p, 0)),
  wres: BSp.BSp.ExecTo(~on_call,
          Rc.Rc.emit_write_imm_wcon(5n+tmp_base, Ir.Bir.Expr.get{6n+tmp_base},
            Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{2n+tmp_base},
              Ir.Bir.Expr.op{Ir.Bir.Op.mul{},
                Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
                Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}),
          r1, mem, Sm.Bir.Step.cont{r1, RcP.imm_wcon_mem(mem, p, vbit, vtail)}) &
        RcP.ValRelBound(labs, RcP.imm_wcon_mem(mem, p, vbit, vtail), p, Pg.Program.word(1n+k, WCon{x, t}), bound) &
        BSp.BSp.MemAgreeBelow(RcP.imm_wcon_mem(mem, p, vbit, vtail), mem, Sm.Sem.addr32(p, 0)) &
        RcP.MemAgreeAbove(RcP.imm_wcon_mem(mem, p, vbit, vtail), mem, Nat.add(Sm.Sem.addr32(p, 0), 72n))
) ->
  BSp.BSp.ExecTo(~on_call, RcP.init_dag_step_stmt(tmp_base), regs, mem,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, 4n+tmp_base, Word.inc(64n, v_w)), RcP.imm_wcon_mem(mem, p, vbit, vtail)}) &
  RcP.ValRelPage0(labs, RcP.imm_wcon_mem(mem, p, vbit, vtail), p, Pg.Program.word(1n+k, WCon{x, t}), bound) &
  BSp.BSp.MemAgreeBelow(RcP.imm_wcon_mem(mem, p, vbit, vtail), mem, Sm.Sem.addr32(p, 0)) &
  RcP.MemAgreeAbove(RcP.imm_wcon_mem(mem, p, vbit, vtail), mem, Nat.add(Sm.Sem.addr32(p, 0), 72n)):
  (e_wc, (r_bd, (+hble, habv))) = wres
  +m2 = RcP.imm_wcon_mem(mem, p, vbit, vtail)
  +p0 = Sm.Sem.addr32(p, 0)
  +p1 = Word.add(64n, p, Lo.Lower.w64(24))
  +p2 = Word.add(64n, p, Lo.Lower.w64(48))
  +wcon_v = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wcon()), Vl.Val.tag.lab())
  +unit_v = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab())
  +ma = RcP.imm_tup_mem(mem, p, wcon_v, p1)
  +mb = RcP.imm_tup_mem(ma, p1, vbit, p2)
  +hp0_le_b : {Nat.is_lt(p0, 1n+bound) == True{} : Bool} =
    BSp.BSp.nat_le_trans(p0, Nat.add(p0, 72n), bound,
      (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 72n)) == True{} : Bool};
       (%LP.LP.nat_add_succ_r(p0, 72n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 0n, 73n, {==}))), hfit)
  +hble_2 : BSp.BSp.MemAgreeBelow(mb, ma, Nat.add(p0, 24n)) =
    (%ha1 : BSp.BSp.MemAgreeBelow(mb, ma, _); RcP.imm_tup_mem_agree_below(ma, p1, vbit, p2))
  +hble_3 : BSp.BSp.MemAgreeBelow(m2, mb, Nat.add(p0, 48n)) =
    (%ha2 : BSp.BSp.MemAgreeBelow(m2, mb, _); RcP.imm_tup_mem_agree_below(mb, p2, vtail, unit_v))
  +hble_23 : BSp.BSp.MemAgreeBelow(m2, ma, Nat.add(p0, 24n)) =
    BSp.BSp.mem_agree_below_trans(m2, mb, ma, Nat.add(p0, 24n),
      BSp.BSp.mem_agree_below_weaken(m2, mb, Nat.add(p0, 24n), Nat.add(p0, 48n),
        (%LP.LP.nat_add_succ_r(p0, 48n) : {Nat.is_lt(Nat.add(p0, 24n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 24n, 49n, {==})), hble_3), hble_2)
  +p0_raw = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
  +ha0 = LP.LP.addr32_zero(p)
  +hld0_16 : {Sm.Sem.load64(m2, Sm.Sem.addr32(p, 16)) == p1 : Word(64n)} =
    Equal.trans(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 16)), Sm.Sem.load64(ma, Sm.Sem.addr32(p, 16)), p1,
      BSp.BSp.load_le_agree_below(8n, m2, ma, Sm.Sem.addr32(p, 16), Nat.add(p0, 24n), hble_23,
        (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0_raw, ha0) : {Nat.is_lt(Nat.add(Nat.add(p0_raw, 16n), 8n), 1n+Nat.add(_, 24n)) == True{} : Bool};
         (%Equal.sym(Nat, Nat.add(Nat.add(p0_raw, 16n), 8n), Nat.add(p0_raw, 24n), RcP.add_24_eq(p0_raw)) :
           {Nat.is_lt(_, 1n+Nat.add(p0_raw, 24n)) == True{} : Bool}; Bp.BirP.lt_succ_self(Nat.add(p0_raw, 24n))))),
      Bp.BirP.load64_store64_same(Sm.Sem.store64(Sm.Sem.store64(mem, p0, Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p, 8), wcon_v), Sm.Sem.addr32(p, 16), p1))
  +p1_raw = Word.to_nat(32n, Sd.Word.low(32n, 32n, p1))
  +ha1_0 = LP.LP.addr32_zero(p1)
  +hfit1_48 : {Nat.is_lt(Nat.add(p1_raw, 24n), 1n+Nat.add(p0, 48n)) == True{} : Bool} =
    (%ha1_0 : {Nat.is_lt(Nat.add(_, 24n), 1n+Nat.add(p0, 48n)) == True{} : Bool};
     (%Equal.sym(Nat, Sm.Sem.addr32(p1, 0), Nat.add(p0, 24n), ha1) : {Nat.is_lt(Nat.add(_, 24n), 1n+Nat.add(p0, 48n)) == True{} : Bool};
      (%Equal.sym(Nat, Nat.add(Nat.add(p0, 24n), 24n), Nat.add(p0, 48n), BSp.BSp.nat_add_assoc(p0, 24n, 24n)) :
        {Nat.is_lt(_, 1n+Nat.add(p0, 48n)) == True{} : Bool}; Bp.BirP.lt_succ_self(Nat.add(p0, 48n)))))
  +hld1_8 : {Sm.Sem.load64(m2, Sm.Sem.addr32(p1, 8)) == vbit : Word(64n)} =
    Equal.trans(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(p1, 8)), Sm.Sem.load64(mb, Sm.Sem.addr32(p1, 8)), vbit,
      BSp.BSp.load_le_agree_below(8n, m2, mb, Sm.Sem.addr32(p1, 8), Nat.add(p0, 48n), hble_3, RcP.add_16_le_24(p1_raw, Nat.add(p0, 48n), hfit1_48)),
      Equal.trans(Word(64n), Sm.Sem.load64(mb, Sm.Sem.addr32(p1, 8)),
        Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(ma, Sm.Sem.addr32(p1, 0), Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p1, 8), vbit), Sm.Sem.addr32(p1, 8)), vbit,
        LP.LP.load64_store64_8_16(Sm.Sem.store64(Sm.Sem.store64(ma, Sm.Sem.addr32(p1, 0), Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p1, 8), vbit), p1_raw, p2),
        Bp.BirP.load64_store64_same(Sm.Sem.store64(ma, Sm.Sem.addr32(p1, 0), Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p1, 8), vbit)))
  +hld1_16 : {Sm.Sem.load64(m2, Sm.Sem.addr32(p1, 16)) == p2 : Word(64n)} =
    Equal.trans(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(p1, 16)), Sm.Sem.load64(mb, Sm.Sem.addr32(p1, 16)), p2,
      BSp.BSp.load_le_agree_below(8n, m2, mb, Sm.Sem.addr32(p1, 16), Nat.add(p0, 48n), hble_3,
        (%Equal.sym(Nat, Nat.add(Nat.add(p1_raw, 16n), 8n), Nat.add(p1_raw, 24n), RcP.add_24_eq(p1_raw)) :
          {Nat.is_lt(_, 1n+Nat.add(p0, 48n)) == True{} : Bool}; hfit1_48)),
      Bp.BirP.load64_store64_same(Sm.Sem.store64(Sm.Sem.store64(ma, Sm.Sem.addr32(p1, 0), Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p1, 8), vbit), Sm.Sem.addr32(p1, 16), p2))
  +p2_raw = Word.to_nat(32n, Sd.Word.low(32n, 32n, p2))
  +hld2_8 : {Sm.Sem.load64(m2, Sm.Sem.addr32(p2, 8)) == vtail : Word(64n)} =
    Equal.trans(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(p2, 8)),
      Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(mb, Sm.Sem.addr32(p2, 0), Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p2, 8), vtail), Sm.Sem.addr32(p2, 8)), vtail,
      LP.LP.load64_store64_8_16(Sm.Sem.store64(Sm.Sem.store64(mb, Sm.Sem.addr32(p2, 0), Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p2, 8), vtail), p2_raw, unit_v),
      Bp.BirP.load64_store64_same(Sm.Sem.store64(mb, Sm.Sem.addr32(p2, 0), Rc.Rc.immortal_tup_hdr()), Sm.Sem.addr32(p2, 8), vtail))
  +rbit_m2 : RcP.ValRelPage0(labs, m2, Sm.Sem.load64(m2, Sm.Sem.addr32(p1, 8)), Pg.Program.bit(x), bound) =
    %Equal.sym(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(p1, 8)), vbit, hld1_8) : RcP.ValRelPage0(labs, m2, _, Pg.Program.bit(x), bound)
    RcP.val_rel_page0_weaken(labs, m2, Pg.Program.bit(x), vbit, p0, bound, hp0_le_b,
      RcP.val_rel_page0_frame_below(labs, mem, m2, Pg.Program.bit(x), vbit, p0, hble, rbit_p0))
  +rtail_m2 : RcP.ValRelPage0(labs, m2, Sm.Sem.load64(m2, Sm.Sem.addr32(p2, 8)), Pg.Program.word(k, t), bound) =
    %Equal.sym(Word(64n), Sm.Sem.load64(m2, Sm.Sem.addr32(p2, 8)), vtail, hld2_8) : RcP.ValRelPage0(labs, m2, _, Pg.Program.word(k, t), bound)
    RcP.val_rel_page0_weaken(labs, m2, Pg.Program.word(k, t), vtail, p0, bound, hp0_le_b,
      RcP.val_rel_page0_frame_below(labs, mem, m2, Pg.Program.word(k, t), vtail, p0, hble, rtail_p0))
  +r_p0 = RcP.val_rel_bound_to_page0_above520(labs, m2, p, k, x, t, bound, hge520, ha1, ha2, hld0_16, hld1_16, r_bd, rbit_m2, rtail_m2)
  +hinc_eval : {Word.add(64n, Sm.Sem.reg_get(r1, 4n+tmp_base), Lo.Lower.w64(1)) == Word.inc(64n, v_w) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, Sm.Sem.reg_get(r1, 4n+tmp_base), Lo.Lower.w64(1)), Word.add(64n, v_w, Lo.Lower.w64(1)), Word.inc(64n, v_w),
      Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(1)), Sm.Sem.reg_get(r1, 4n+tmp_base), v_w, hv1),
      BSp.BSp.word_add_one_eq_inc(v_w))
  +s_inc = {Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
  +e_inc = {(%hinc_eval : BSp.BSp.ExecTo(~on_call, s_inc, r1, m2, Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, 4n+tmp_base, _), m2});
    BSp.BSp.exec_to_set(~on_call, 4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, r1, m2)) :
    BSp.BSp.ExecTo(~on_call, s_inc, r1, m2, Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, 4n+tmp_base, Word.inc(64n, v_w)), m2})}
  +s_pb = {Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
    Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(280)}},
    Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}}
  } : Ir.Bir.Stmt}
  +s_wc = Rc.Rc.emit_write_imm_wcon(5n+tmp_base, Ir.Bir.Expr.get{6n+tmp_base},
    Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{2n+tmp_base},
      Ir.Bir.Expr.op{Ir.Bir.Op.mul{},
        Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}})
  +e_all = BSp.BSp.exec_to_seq(~on_call, s_pb, Ir.Bir.Stmt.seq{s_wc, s_inc}, regs, mem, r1, mem,
    Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, 4n+tmp_base, Word.inc(64n, v_w)), m2}, {==}, e_pb,
    BSp.BSp.exec_to_seq(~on_call, s_wc, s_inc, r1, mem, r1, m2,
      Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, 4n+tmp_base, Word.inc(64n, v_w)), m2}, {==}, e_wc, e_inc))
  (e_all, (r_p0, (hble, habv)))

def RcP.init_dag_step_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +k: Nat, +x: Bool, +t: Word(k),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +p: Word(64n), +prev_w: Word(64n), +v_hi: Word(63n), +bound: Nat,
  +hprev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == prev_w : Word(64n)},
  +hv: {Sm.Sem.reg_get(regs, 4n+tmp_base) == WCon{x, v_hi} : Word(64n)},
  +haddr: {Sm.Sem.reg_get(regs, 5n+tmp_base) == p : Word(64n)},
  +halign: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  +halign1: {Sd.Word.low(3n, 61n, Word.add(64n, p, Lo.Lower.w64(24))) == Word.zero(3n) : Word(3n)},
  +halign2: {Sd.Word.low(3n, 61n, Word.add(64n, p, Lo.Lower.w64(48))) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, p) == False{} : Bool},
  +hnn1: {Sd.Word.is_zero(64n, Word.add(64n, p, Lo.Lower.w64(24))) == False{} : Bool},
  +hnn2: {Sd.Word.is_zero(64n, Word.add(64n, p, Lo.Lower.w64(48))) == False{} : Bool},
  +hge520: {Nat.is_lt(519n, Sm.Sem.addr32(p, 0)) == True{} : Bool},
  +ha1: {Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(24)), 0) == Nat.add(Sm.Sem.addr32(p, 0), 24n) : Nat},
  +ha2: {Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(48)), 0) == Nat.add(Sm.Sem.addr32(p, 0), 48n) : Nat},
  +hfit: {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 72n), 1n+bound) == True{} : Bool},
  +rbit_p0: RcP.ValRelPage0(labs, mem, RcP.bit_addr(x), Pg.Program.bit(x), Sm.Sem.addr32(p, 0)),
  +rtail_p0: RcP.ValRelPage0(labs, mem,
               Word.add(64n, prev_w, Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72))),
               Pg.Program.word(k, t), Sm.Sem.addr32(p, 0))
) ->
  BSp.BSp.ExecTo(~on_call, RcP.init_dag_step_stmt(tmp_base), regs, mem,
    Sm.Bir.Step.cont{
      Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 6n+tmp_base, RcP.bit_addr(x)), 4n+tmp_base, Word.inc(64n, WCon{x, v_hi})),
      RcP.imm_wcon_mem(mem, p, RcP.bit_addr(x), Word.add(64n, prev_w, Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72))))}) &
  RcP.ValRelPage0(labs,
    RcP.imm_wcon_mem(mem, p, RcP.bit_addr(x), Word.add(64n, prev_w, Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
    p, Pg.Program.word(1n+k, WCon{x, t}), bound) &
  BSp.BSp.MemAgreeBelow(
    RcP.imm_wcon_mem(mem, p, RcP.bit_addr(x), Word.add(64n, prev_w, Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
    mem, Sm.Sem.addr32(p, 0)) &
  RcP.MemAgreeAbove(
    RcP.imm_wcon_mem(mem, p, RcP.bit_addr(x), Word.add(64n, prev_w, Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
    mem, Nat.add(Sm.Sem.addr32(p, 0), 72n)):
  +v_w = {WCon{x, v_hi} : Word(64n)}
  +vbit = RcP.bit_addr(x)
  +vtail = Word.add(64n, prev_w, Word.mul(64n, Word.shr(64n, v_w), Lo.Lower.w64(72)))
  +r1 = Sm.Sem.reg_set(regs, 6n+tmp_base, vbit)
  +hprev1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, 2n+tmp_base), Sm.Sem.reg_get(regs, 2n+tmp_base), prev_w,
    Bp.BirP.reg_get_set_other(regs, 6n+tmp_base, 2n+tmp_base, vbit)(Bp.BirP.lt_ne(2n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(3n, 2n+tmp_base))), hprev)
  +hv1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, 4n+tmp_base), Sm.Sem.reg_get(regs, 4n+tmp_base), v_w,
    Bp.BirP.reg_get_set_other(regs, 6n+tmp_base, 4n+tmp_base, vbit)(Bp.BirP.lt_ne(4n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(1n, 4n+tmp_base))), hv)
  +haddr1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, 5n+tmp_base), Sm.Sem.reg_get(regs, 5n+tmp_base), p,
    Bp.BirP.reg_get_set_other(regs, 6n+tmp_base, 5n+tmp_base, vbit)(Bp.BirP.lt_ne(5n+tmp_base, 6n+tmp_base, Bp.BirP.lt_succ_self(5n+tmp_base))), haddr)
  +hbit1 = Bp.BirP.reg_get_set_same(regs, 6n+tmp_base, vbit)
  +htail1 : {Word.add(64n, Sm.Sem.reg_get(r1, 2n+tmp_base), Word.mul(64n, Word.shr(64n, Sm.Sem.reg_get(r1, 4n+tmp_base)), Lo.Lower.w64(72))) == vtail : Word(64n)} =
    Equal.trans(Word(64n),
      Word.add(64n, Sm.Sem.reg_get(r1, 2n+tmp_base), Word.mul(64n, Word.shr(64n, Sm.Sem.reg_get(r1, 4n+tmp_base)), Lo.Lower.w64(72))),
      Word.add(64n, prev_w, Word.mul(64n, Word.shr(64n, Sm.Sem.reg_get(r1, 4n+tmp_base)), Lo.Lower.w64(72))), vtail,
      Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Word.mul(64n, Word.shr(64n, Sm.Sem.reg_get(r1, 4n+tmp_base)), Lo.Lower.w64(72))),
        Sm.Sem.reg_get(r1, 2n+tmp_base), prev_w, hprev1),
      Equal.cong(Word(64n), Word(64n), w => Word.add(64n, prev_w, Word.mul(64n, Word.shr(64n, w), Lo.Lower.w64(72))),
        Sm.Sem.reg_get(r1, 4n+tmp_base), v_w, hv1))
  +tail_e = {Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{2n+tmp_base},
    Ir.Bir.Expr.op{Ir.Bir.Op.mul{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}} : Ir.Bir.Expr}
  +e_pb = RcP.pick_bit_sound(~on_call, tmp_base, regs, mem, x, v_hi, hv)
  RcP.init_dag_step_sound.fin(~on_call, labs, tmp_base, k, x, t, regs, r1, mem, p, v_w, vbit, vtail, bound,
    hge520, ha1, ha2, hfit, e_pb, hv1, rbit_p0, rtail_p0,
    RcP.emit_write_imm_wcon_sound(~on_call, labs, hl_unit, hl_wcon, 5n+tmp_base, Ir.Bir.Expr.get{6n+tmp_base}, tail_e,
      k, x, t, r1, mem, p, vbit, vtail, bound, haddr1, hbit1, htail1, halign, halign1, halign2, hnn, hnn1, hnn2, ha1, ha2, hfit,
      RcP.val_rel_page0_to_bound(labs, mem, Pg.Program.bit(x), vbit, Sm.Sem.addr32(p, 0), rbit_p0),
      RcP.val_rel_page0_to_bound(labs, mem, Pg.Program.word(k, t), vtail, Sm.Sem.addr32(p, 0), rtail_p0)))

# Arithmetic helpers for `init_levels_1_7` & `init_level_8`
def RcP.pow2(k: Nat) -> Nat:
  match k:
    case 0n: 1n
    case 1n+p: Nat.double(RcP.pow2(p))

def RcP.nat_lt_double(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n: h
    case 0n 1n+_: {==}
    case 1n+_ 0n: h
    case 1n+p 1n+q: RcP.nat_lt_double(p, q, h)

def RcP.nat_lt_succ_double(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(1n+Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n: h
    case 0n 1n+_: {==}
    case 1n+_ 0n: h
    case 1n+p 1n+q: RcP.nat_lt_succ_double(p, q, h)

def RcP.w_to_nat_lt_pow2(k: Nat, w: Word(k)) -> {Nat.is_lt(Word.to_nat(k, w), RcP.pow2(k)) == True{} : Bool}:
  match k w:
    case 0n WNil{}: {==}
    case 1n+(+p) WCon{False{}, +t}: RcP.nat_lt_double(Word.to_nat(p, t), RcP.pow2(p), RcP.w_to_nat_lt_pow2(p, t))
    case 1n+(+p) WCon{True{}, +t}: RcP.nat_lt_succ_double(Word.to_nat(p, t), RcP.pow2(p), RcP.w_to_nat_lt_pow2(p, t))

def RcP.nat_lt_of_double(a: Nat, b: Nat, h: {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n: h
    case 0n 1n+_: {==}
    case 1n+_ 0n: h
    case 1n+p 1n+q: RcP.nat_lt_of_double(p, q, h)

def RcP.word_to_nat_inc_lt(k: Nat, w: Word(k), h: {Nat.is_lt(1n+Word.to_nat(k, w), RcP.pow2(k)) == True{} : Bool}) ->
  {Word.to_nat(k, Word.inc(k, w)) == 1n+Word.to_nat(k, w) : Nat}:
  match k w:
    case 0n WNil{}: Empty.absurd({0n == 1n : Nat}, LP.LP.ft_empty(h))
    case 1n+_ WCon{False{}, _}: {==}
    case 1n+(+p) WCon{True{}, +t}:
      +h2 : {Nat.is_lt(1n+Word.to_nat(p, t), RcP.pow2(p)) == True{} : Bool} =
        RcP.nat_lt_of_double(1n+Word.to_nat(p, t), RcP.pow2(p), h)
      Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t),
        RcP.word_to_nat_inc_lt(p, t, h2))

def RcP.nat_word_to_nat_lt(+k: Nat, n: Nat, +h: {Nat.is_lt(n, RcP.pow2(k)) == True{} : Bool}) ->
  {Word.to_nat(k, RcP.nat_word(k, n)) == n : Nat}:
  match n:
    case 0n: RcP.word_to_nat_zero(k)
    case 1n+(+p):
      +hp : {Nat.is_lt(p, RcP.pow2(k)) == True{} : Bool} =
        BSp.BSp.nat_lt_trans(p, 1n+p, RcP.pow2(k), Bp.BirP.lt_succ_self(p), h)
      +ih = RcP.nat_word_to_nat_lt(k, p, hp)
      +hinc : {Nat.is_lt(1n+Word.to_nat(k, RcP.nat_word(k, p)), RcP.pow2(k)) == True{} : Bool} =
        (%Equal.sym(Nat, Word.to_nat(k, RcP.nat_word(k, p)), p, ih) : {Nat.is_lt(1n+_, RcP.pow2(k)) == True{} : Bool}; h)
      Equal.trans(Nat, Word.to_nat(k, Word.inc(k, RcP.nat_word(k, p))), 1n+Word.to_nat(k, RcP.nat_word(k, p)), 1n+p,
        RcP.word_to_nat_inc_lt(k, RcP.nat_word(k, p), hinc),
        Equal.cong(Nat, Nat, x => 1n+x, Word.to_nat(k, RcP.nat_word(k, p)), p, ih))

def RcP.w_to_nat_eq_inj(+k: Nat, +a: Word(k), +b: Word(k), h: {Word.to_nat(k, a) == Word.to_nat(k, b) : Nat}) ->
  {a == b : Word(k)}:
  Equal.trans(Word(k), a, RcP.nat_word(k, Word.to_nat(k, a)), b,
    Equal.sym(Word(k), RcP.nat_word(k, Word.to_nat(k, a)), a, RcP.nat_word_of_to_nat(k, a)),
    Equal.trans(Word(k), RcP.nat_word(k, Word.to_nat(k, a)), RcP.nat_word(k, Word.to_nat(k, b)), b,
      Equal.cong(Nat, Word(k), n => RcP.nat_word(k, n), Word.to_nat(k, a), Word.to_nat(k, b), h),
      RcP.nat_word_of_to_nat(k, b)))

def RcP.nat_lt_succ_split.lift(+p: Nat, +q: Nat,
  o: BSp.BSp.Or2<{Nat.is_lt(p, q) == True{} : Bool}, {p == q : Nat}>
) -> BSp.BSp.Or2<{Nat.is_lt(1n+p, 1n+q) == True{} : Bool}, {1n+p == 1n+q : Nat}>:
  match o:
    case BSp.BSp.Or2.inl{hlt}: BSp.BSp.Or2.inl{hlt}
    case BSp.BSp.Or2.inr{heq}: BSp.BSp.Or2.inr{Equal.cong(Nat, Nat, x => 1n+x, p, q, heq)}

def RcP.nat_lt_succ_split(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) ->
  BSp.BSp.Or2<{Nat.is_lt(a, b) == True{} : Bool}, {a == b : Nat}>:
  match a b:
    case 0n 0n: BSp.BSp.Or2.inr{{==}}
    case 0n 1n+_: BSp.BSp.Or2.inl{{==}}
    case 1n 0n: Empty.absurd(BSp.BSp.Or2<{Nat.is_lt(1n, 0n) == True{} : Bool}, {1n == 0n : Nat}>, LP.LP.ft_empty(h))
    case 2n+p 0n: Empty.absurd(BSp.BSp.Or2<{Nat.is_lt(2n+p, 0n) == True{} : Bool}, {2n+p == 0n : Nat}>, LP.LP.ft_empty(h))
    case 1n+(+p) 1n+(+q):
      RcP.nat_lt_succ_split.lift(p, q, RcP.nat_lt_succ_split(p, q, h))

def RcP.low3_add_zero(a: Word(64n), b: Word(64n),
  ha: {Sd.Word.low(3n, 61n, a) == Word.zero(3n) : Word(3n)},
  hb: {Sd.Word.low(3n, 61n, b) == Word.zero(3n) : Word(3n)}
) -> {Sd.Word.low(3n, 61n, Word.add(64n, a, b)) == Word.zero(3n) : Word(3n)}:
  +ea = Equal.trans(Word(64n), a, Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, a), Sd.Word.high(3n, 61n, a)),
    Sd.Word.cat(3n, 61n, Word.zero(3n), Sd.Word.high(3n, 61n, a)),
    Equal.sym(Word(64n), Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, a), Sd.Word.high(3n, 61n, a)), a, Bp.BirP.word_cat_low_high(3n, 61n, a)),
    Equal.cong(Word(3n), Word(64n), l => Sd.Word.cat(3n, 61n, l, Sd.Word.high(3n, 61n, a)), Sd.Word.low(3n, 61n, a), Word.zero(3n), ha))
  +eb = Equal.trans(Word(64n), b, Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, b), Sd.Word.high(3n, 61n, b)),
    Sd.Word.cat(3n, 61n, Word.zero(3n), Sd.Word.high(3n, 61n, b)),
    Equal.sym(Word(64n), Sd.Word.cat(3n, 61n, Sd.Word.low(3n, 61n, b), Sd.Word.high(3n, 61n, b)), b, Bp.BirP.word_cat_low_high(3n, 61n, b)),
    Equal.cong(Word(3n), Word(64n), l => Sd.Word.cat(3n, 61n, l, Sd.Word.high(3n, 61n, b)), Sd.Word.low(3n, 61n, b), Word.zero(3n), hb))
  %Equal.sym(Word(64n), a, Sd.Word.cat(3n, 61n, Word.zero(3n), Sd.Word.high(3n, 61n, a)), ea) :
    {Sd.Word.low(3n, 61n, Word.add(64n, _, b)) == Word.zero(3n) : Word(3n)}
  %Equal.sym(Word(64n), b, Sd.Word.cat(3n, 61n, Word.zero(3n), Sd.Word.high(3n, 61n, b)), eb) :
    {Sd.Word.low(3n, 61n, Word.add(64n, Sd.Word.cat(3n, 61n, Word.zero(3n), Sd.Word.high(3n, 61n, a)), _)) == Word.zero(3n) : Word(3n)}
  {==}

def RcP.w64_gt0_nonzero(a: Word(64n), h: {Nat.is_lt(0n, Word.to_nat(64n, a)) == True{} : Bool}) ->
  {Sd.Word.is_zero(64n, a) == False{} : Bool}:
  LP.LP.word_cmp_ne_false(64n, a, Word.zero(64n),
    heq => LP.LP.ft_empty(
      (%Equal.trans(Nat, Word.to_nat(64n, a), Word.to_nat(64n, Word.zero(64n)), 0n,
         Equal.cong(Word(64n), Nat, w => Word.to_nat(64n, w), a, Word.zero(64n), heq),
         RcP.word_to_nat_zero(64n)) : {Nat.is_lt(0n, _) == True{} : Bool}; h)))

def RcP.cat_zero_eq_pad(n: Nat, +m: Nat, w: Word(n)) ->
  {Sd.Word.cat(n, m, w, Word.zero(m)) == Sd.Word.pad(n, m, w) : Word(Nat.add(n, m))}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{x, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{x, r},
        Sd.Word.cat(p, m, t, Word.zero(m)), Sd.Word.pad(p, m, t), RcP.cat_zero_eq_pad(p, m, t))

def RcP.u32_high16_cout(a: U32, b: U32,
  ha: {Sd.Word.high(16n, 16n, Ar.bits(a)) == Word.zero(16n) : Word(16n)},
  hb: {Sd.Word.high(16n, 16n, Ar.bits(b)) == Word.zero(16n) : Word(16n)}
) -> {Ar.cout(32n, Ar.bits(a), Ar.bits(b), False{}) == False{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      +la = Sd.Word.low(16n, 16n, wa)
      +lb = Sd.Word.low(16n, 16n, wb)
      +ea = Equal.trans(Word(32n), wa, Sd.Word.cat(16n, 16n, la, Sd.Word.high(16n, 16n, wa)), Sd.Word.cat(16n, 16n, la, Word.zero(16n)),
        Equal.sym(Word(32n), Sd.Word.cat(16n, 16n, la, Sd.Word.high(16n, 16n, wa)), wa, Bp.BirP.word_cat_low_high(16n, 16n, wa)),
        Equal.cong(Word(16n), Word(32n), r => Sd.Word.cat(16n, 16n, la, r), Sd.Word.high(16n, 16n, wa), Word.zero(16n), ha))
      +eb = Equal.trans(Word(32n), wb, Sd.Word.cat(16n, 16n, lb, Sd.Word.high(16n, 16n, wb)), Sd.Word.cat(16n, 16n, lb, Word.zero(16n)),
        Equal.sym(Word(32n), Sd.Word.cat(16n, 16n, lb, Sd.Word.high(16n, 16n, wb)), wb, Bp.BirP.word_cat_low_high(16n, 16n, wb)),
        Equal.cong(Word(16n), Word(32n), r => Sd.Word.cat(16n, 16n, lb, r), Sd.Word.high(16n, 16n, wb), Word.zero(16n), hb))
      %Equal.sym(Word(32n), wa, Sd.Word.pad(16n, 16n, la), Equal.trans(Word(32n), wa, Sd.Word.cat(16n, 16n, la, Word.zero(16n)), Sd.Word.pad(16n, 16n, la), ea, RcP.cat_zero_eq_pad(16n, 16n, la))) :
        {Ar.cout(32n, _, wb, False{}) == False{} : Bool}
      %Equal.sym(Word(32n), wb, Sd.Word.pad(16n, 16n, lb), Equal.trans(Word(32n), wb, Sd.Word.cat(16n, 16n, lb, Word.zero(16n)), Sd.Word.pad(16n, 16n, lb), eb, RcP.cat_zero_eq_pad(16n, 16n, lb))) :
        {Ar.cout(32n, Sd.Word.pad(16n, 16n, la), _, False{}) == False{} : Bool}
      Ar.cout.pad(16n, 15n, la, lb, False{})

def RcP.word_high_pad(n: Nat, +m: Nat, w: Word(n)) ->
  {Sd.Word.high(n, m, Sd.Word.pad(n, m, w)) == Word.zero(m) : Word(m)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{_, t}: RcP.word_high_pad(p, m, t)

def RcP.u32_le_65535_hi16(u: U32, h: {U32.is_le(u, 65535) == True{} : Bool}) ->
  {Sd.Word.high(16n, 16n, Ar.bits(u)) == Word.zero(16n) : Word(16n)}:
  match u:
    case U32{+w}:
      Equal.trans(Word(16n),
        Sd.Word.high(16n, 16n, w),
        Sd.Word.high(16n, 16n, Sd.Word.pad(16n, 16n, Sd.Word.low(16n, 16n, w))),
        Word.zero(16n),
        Equal.cong(Word(32n), Word(16n), x => Sd.Word.high(16n, 16n, x), w,
          Sd.Word.pad(16n, 16n, Sd.Word.low(16n, 16n, w)),
          Ar.hz(16n, 16n, w, Word.not(16n, Word.zero(16n)), h)),
        RcP.word_high_pad(16n, 16n, Sd.Word.low(16n, 16n, w)))

def RcP.w64_u32_add_small(+a: U32, +b: U32,
  ha: {U32.is_le(a, 65535) == True{} : Bool},
  hb: {U32.is_le(b, 65535) == True{} : Bool}
) ->
  {Word.add(64n, Lo.Lower.w64(a), Lo.Lower.w64(b)) == Lo.Lower.w64(U32.add(a, b)) : Word(64n)} &
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +hc = RcP.u32_high16_cout(a, b, RcP.u32_le_65535_hi16(a, ha), RcP.u32_le_65535_hi16(b, hb))
  (RcP.w64_u32_add(a, b, hc), RcP.u32_add_to_nat(a, b, hc))

def RcP.shr_pad_zero_eq(m: Nat) -> {Word.shr.pad(m, Word.zero(m)) == Word.zero(1n+m) : Word(1n+m)}:
  match m:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Word(1n+p), Word(2n+p), r => WCon{False{}, r},
        Word.shr.pad(p, Word.zero(p)), Word.zero(1n+p), RcP.shr_pad_zero_eq(p))

def RcP.shr_pad_resize(k: Nat, m: Nat, t: Word(k), hle: {Nat.is_lt(k, 1n+m) == True{} : Bool}) ->
  {Word.shr.pad(m, Sd.Word.resize(k, m, t)) == Sd.Word.resize(k, 1n+m, t) : Word(1n+m)}:
  match k m t:
    case 0n 0n WNil{}: {==}
    case 0n 1n+q WNil{}: RcP.shr_pad_zero_eq(1n+q)
    case 1n 0n WCon{_, _}:
      Empty.absurd({Word.shr.pad(0n, Sd.Word.resize(1n, 0n, t)) == Sd.Word.resize(1n, 1n, t) : Word(1n)}, LP.LP.ft_empty(hle))
    case 2n+p 0n WCon{_, _}:
      Empty.absurd({Word.shr.pad(0n, Sd.Word.resize(2n+p, 0n, t)) == Sd.Word.resize(2n+p, 1n, t) : Word(1n)}, LP.LP.ft_empty(hle))
    case 1n+p 1n+q WCon{b, r}:
      Equal.cong(Word(1n+q), Word(2n+q), u => WCon{b, u},
        Word.shr.pad(q, Sd.Word.resize(p, q, r)), Sd.Word.resize(p, 1n+q, r),
        RcP.shr_pad_resize(p, q, r, hle))

def RcP.shr1_resize_64(+k: Nat, +x: Bool, +t: Word(k), hle: {Nat.is_lt(k, 64n) == True{} : Bool}) ->
  {Word.shr(64n, Sd.Word.resize(1n+k, 64n, WCon{x, t})) == Sd.Word.resize(k, 64n, t) : Word(64n)}:
  RcP.shr_pad_resize(k, 63n, t, hle)

# `nat_word(64n, Word.to_nat(k, w)) == Sd.Word.resize(k, 64n, w)` for `k <= 64`.
def RcP.nat_word_eq_resize(+k: Nat, +m: Nat, +e: {Nat.add(k, m) == 64n : Nat}, +w: Word(k)) ->
  {RcP.nat_word(64n, Word.to_nat(k, w)) == Sd.Word.resize(k, 64n, w) : Word(64n)}:
  %e : {RcP.nat_word(_, Word.to_nat(k, w)) == Sd.Word.resize(k, _, w) : Word(_)}
  Equal.trans(Word(Nat.add(k, m)),
    RcP.nat_word(Nat.add(k, m), Word.to_nat(k, w)),
    Sd.Word.cat(k, m, w, Word.zero(m)),
    Sd.Word.resize(k, Nat.add(k, m), w),
    RcP.nat_word_64_of_word(k, m, w),
    Equal.sym(Word(Nat.add(k, m)), Sd.Word.resize(k, Nat.add(k, m), w), Sd.Word.cat(k, m, w, Word.zero(m)),
      RcP.nat_word_resize(k, w, m)))

def RcP.nat_word_to_nat_64(+k: Nat, +m: Nat, +e: {Nat.add(k, m) == 64n : Nat}, +a: Nat,
  ha: {Nat.is_lt(a, RcP.pow2(k)) == True{} : Bool}
) -> {Word.to_nat(64n, RcP.nat_word(64n, a)) == a : Nat}:
  +w = RcP.nat_word(k, a)
  +hw : {Word.to_nat(k, w) == a : Nat} = RcP.nat_word_to_nat_lt(k, a, ha)
  +ecat : {RcP.nat_word(Nat.add(k, m), a) == Sd.Word.cat(k, m, w, Word.zero(m)) : Word(Nat.add(k, m))} =
    Equal.trans(Word(Nat.add(k, m)), RcP.nat_word(Nat.add(k, m), a),
      RcP.nat_word(Nat.add(k, m), Word.to_nat(k, w)), Sd.Word.cat(k, m, w, Word.zero(m)),
      Equal.cong(Nat, Word(Nat.add(k, m)), n => RcP.nat_word(Nat.add(k, m), n), a, Word.to_nat(k, w),
        Equal.sym(Nat, Word.to_nat(k, w), a, hw)),
      RcP.nat_word_64_of_word(k, m, w))
  %e : {Word.to_nat(_, RcP.nat_word(_, a)) == a : Nat}
  Equal.trans(Nat, Word.to_nat(Nat.add(k, m), RcP.nat_word(Nat.add(k, m), a)),
    Word.to_nat(Nat.add(k, m), Sd.Word.cat(k, m, w, Word.zero(m))), a,
    Equal.cong(Word(Nat.add(k, m)), Nat, x => Word.to_nat(Nat.add(k, m), x),
      RcP.nat_word(Nat.add(k, m), a), Sd.Word.cat(k, m, w, Word.zero(m)), ecat),
    Equal.trans(Nat, Word.to_nat(Nat.add(k, m), Sd.Word.cat(k, m, w, Word.zero(m))), Word.to_nat(k, w), a,
      RcP.word_to_nat_cat_zero(k, m, w), hw))

# `Word.cmp(64n, nat_word(64n, a), nat_word(64n, b)) == Nat.cmp(a, b)` when `a, b < 512`.
def RcP.cmp_w64_nat_lt(+a: Nat, +b: Nat,
  ha: {Nat.is_lt(a, RcP.pow2(9n)) == True{} : Bool},
  hb: {Nat.is_lt(b, RcP.pow2(9n)) == True{} : Bool}
) -> {Word.cmp(64n, RcP.nat_word(64n, a), RcP.nat_word(64n, b)) == Nat.cmp(a, b) : Cmp}:
  +ea : {Word.to_nat(64n, RcP.nat_word(64n, a)) == a : Nat} = RcP.nat_word_to_nat_64(9n, 55n, {==}, a, ha)
  +eb : {Word.to_nat(64n, RcP.nat_word(64n, b)) == b : Nat} = RcP.nat_word_to_nat_64(9n, 55n, {==}, b, hb)
  Equal.trans(Cmp,
    Word.cmp(64n, RcP.nat_word(64n, a), RcP.nat_word(64n, b)),
    Nat.cmp(Word.to_nat(64n, RcP.nat_word(64n, a)), Word.to_nat(64n, RcP.nat_word(64n, b))),
    Nat.cmp(a, b),
    Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, RcP.nat_word(64n, a)), Word.to_nat(64n, RcP.nat_word(64n, b))),
      Word.cmp(64n, RcP.nat_word(64n, a), RcP.nat_word(64n, b)),
      Ar.cmp.nat(64n, RcP.nat_word(64n, a), RcP.nat_word(64n, b))),
    (%Equal.sym(Nat, Word.to_nat(64n, RcP.nat_word(64n, a)), a, ea) : {Nat.cmp(_, Word.to_nat(64n, RcP.nat_word(64n, b))) == Nat.cmp(a, b) : Cmp};
     %Equal.sym(Nat, Word.to_nat(64n, RcP.nat_word(64n, b)), b, eb) : {Nat.cmp(a, _) == Nat.cmp(a, b) : Cmp}; {==}))

# Per-level invariant for `init_levels_1_7` (`Data`, reusable with `+`!):
# every `p < stop_n` is represented as an immortal page-0 node at `base_u + p * 72`, bounded by `bound`.
def RcP.DagLevelOk(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +lvl: Nat, +base_u: U32, stop_n: Nat, +bound: Nat
) -> Data:
  match stop_n:
    case 0n: Unit
    case 1n+p:
      LP.LP.And2(
        RcP.ValRelPage0(labs, mem,
          Word.add(64n, Lo.Lower.w64(base_u), Word.mul(64n, RcP.nat_word(64n, p), Lo.Lower.w64(72))),
          Pg.Program.word(lvl, RcP.nat_word(lvl, p)), bound),
        RcP.DagLevelOk(labs, mem, lvl, base_u, p, bound))

def RcP.dag_level_ok_get.sp(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +lvl: Nat, +base_u: U32, +p: Nat, +bound: Nat, +w: Word(lvl),
  hd: RcP.ValRelPage0(labs, mem,
        Word.add(64n, Lo.Lower.w64(base_u), Word.mul(64n, RcP.nat_word(64n, p), Lo.Lower.w64(72))),
        Pg.Program.word(lvl, RcP.nat_word(lvl, p)), bound),
  tl: RcP.DagLevelOk(labs, mem, lvl, base_u, p, bound),
  sp: BSp.BSp.Or2<{Nat.is_lt(Word.to_nat(lvl, w), p) == True{} : Bool}, {Word.to_nat(lvl, w) == p : Nat}>,
  rec: {Nat.is_lt(Word.to_nat(lvl, w), p) == True{} : Bool} ->
       RcP.DagLevelOk(labs, mem, lvl, base_u, p, bound) ->
       RcP.ValRelPage0(labs, mem,
         Word.add(64n, Lo.Lower.w64(base_u), Word.mul(64n, RcP.nat_word(64n, Word.to_nat(lvl, w)), Lo.Lower.w64(72))),
         Pg.Program.word(lvl, w), bound)
) -> RcP.ValRelPage0(labs, mem,
       Word.add(64n, Lo.Lower.w64(base_u), Word.mul(64n, RcP.nat_word(64n, Word.to_nat(lvl, w)), Lo.Lower.w64(72))),
       Pg.Program.word(lvl, w), bound):
  match sp:
    case BSp.BSp.Or2.inl{hlt2}: rec(hlt2, tl)
    case BSp.BSp.Or2.inr{+heq}:
      +ew : {RcP.nat_word(lvl, p) == w : Word(lvl)} =
        Equal.trans(Word(lvl), RcP.nat_word(lvl, p), RcP.nat_word(lvl, Word.to_nat(lvl, w)), w,
          Equal.cong(Nat, Word(lvl), n => RcP.nat_word(lvl, n), p, Word.to_nat(lvl, w), Equal.sym(Nat, Word.to_nat(lvl, w), p, heq)),
          RcP.nat_word_of_to_nat(lvl, w))
      %Equal.sym(Nat, Word.to_nat(lvl, w), p, heq) : RcP.ValRelPage0(labs, mem,
               Word.add(64n, Lo.Lower.w64(base_u), Word.mul(64n, RcP.nat_word(64n, _), Lo.Lower.w64(72))),
               Pg.Program.word(lvl, w), bound)
      %ew :
        RcP.ValRelPage0(labs, mem,
          Word.add(64n, Lo.Lower.w64(base_u), Word.mul(64n, RcP.nat_word(64n, p), Lo.Lower.w64(72))),
          Pg.Program.word(lvl, _), bound)
      hd

def RcP.nat_lt_zero_empty(n: Nat, h: {Nat.is_lt(n, 0n) == True{} : Bool}) -> Empty:
  match n:
    case 0n: LP.LP.ft_empty(h)
    case 1n+_: LP.LP.ft_empty(h)

def RcP.dag_level_ok_get(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +lvl: Nat, +base_u: U32, stop_n: Nat, +bound: Nat, +w: Word(lvl),
  hlt: {Nat.is_lt(Word.to_nat(lvl, w), stop_n) == True{} : Bool},
  ok: RcP.DagLevelOk(labs, mem, lvl, base_u, stop_n, bound)
) -> RcP.ValRelPage0(labs, mem,
       Word.add(64n, Lo.Lower.w64(base_u), Word.mul(64n, RcP.nat_word(64n, Word.to_nat(lvl, w)), Lo.Lower.w64(72))),
       Pg.Program.word(lvl, w), bound):
  match stop_n:
    case 0n:
      Empty.absurd(
        RcP.ValRelPage0(labs, mem,
          Word.add(64n, Lo.Lower.w64(base_u), Word.mul(64n, RcP.nat_word(64n, Word.to_nat(lvl, w)), Lo.Lower.w64(72))),
          Pg.Program.word(lvl, w), bound),
        RcP.nat_lt_zero_empty(Word.to_nat(lvl, w), hlt))
    case 1n+(+p):
      match ok:
        case Tuple{hd, tl}:
          RcP.dag_level_ok_get.sp(labs, mem, lvl, base_u, p, bound, w, hd, tl,
            RcP.nat_lt_succ_split(Word.to_nat(lvl, w), p, hlt),
            hlt2 => tl2 => RcP.dag_level_ok_get(labs, mem, lvl, base_u, p, bound, w, hlt2, tl2))

def RcP.dag_level_ok_weaken(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +lvl: Nat, +base_u: U32, stop_n: Nat, +b1: Nat, +b2: Nat,
  +hle: {Nat.is_lt(b1, 1n+b2) == True{} : Bool},
  ok: RcP.DagLevelOk(labs, mem, lvl, base_u, stop_n, b1)
) -> RcP.DagLevelOk(labs, mem, lvl, base_u, stop_n, b2):
  match stop_n:
    case 0n: Unit{}
    case 1n+(+p):
      match ok:
        case Tuple{hd, tl}:
          Tuple{
            RcP.val_rel_page0_weaken(labs, mem, Pg.Program.word(lvl, RcP.nat_word(lvl, p)),
              Word.add(64n, Lo.Lower.w64(base_u), Word.mul(64n, RcP.nat_word(64n, p), Lo.Lower.w64(72))), b1, b2, hle, hd),
            RcP.dag_level_ok_weaken(labs, mem, lvl, base_u, p, b1, b2, hle, tl)
          }

# Level-8 table invariant (`Data`, reusable with `+`!):
# every `p < stop_n` is represented as an immortal page-0 node at `RcP.tbl_word_addr(nat_word(8n, p))`, bounded by `bound`.
def RcP.DagTbl8Ok(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  stop_n: Nat, +bound: Nat
) -> Data:
  match stop_n:
    case 0n: Unit
    case 1n+p:
      LP.LP.And2(
        RcP.ValRelPage0(labs, mem, RcP.tbl_word_addr(RcP.nat_word(8n, p)), Pg.Program.word(8n, RcP.nat_word(8n, p)), bound),
        RcP.DagTbl8Ok(labs, mem, p, bound))

def RcP.Tbl8BoundOk(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  stop_n: Nat, +bound: Nat
) -> Data:
  match stop_n:
    case 0n: Unit
    case 1n+p:
      LP.LP.And2(
        RcP.ValRelBound(labs, mem, RcP.tbl_word_addr(RcP.nat_word(8n, p)), Pg.Program.word(8n, RcP.nat_word(8n, p)), bound),
        RcP.Tbl8BoundOk(labs, mem, p, bound))

def RcP.tbl8_bound_ok_get.sp(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +p: Nat, +bound: Nat, +b: Word(8n),
  hd: RcP.ValRelBound(labs, mem, RcP.tbl_word_addr(RcP.nat_word(8n, p)), Pg.Program.word(8n, RcP.nat_word(8n, p)), bound),
  tl: RcP.Tbl8BoundOk(labs, mem, p, bound),
  sp: BSp.BSp.Or2<{Nat.is_lt(Word.to_nat(8n, b), p) == True{} : Bool}, {Word.to_nat(8n, b) == p : Nat}>,
  rec: {Nat.is_lt(Word.to_nat(8n, b), p) == True{} : Bool} ->
       RcP.Tbl8BoundOk(labs, mem, p, bound) ->
       RcP.ValRelBound(labs, mem, RcP.tbl_word_addr(b), Pg.Program.word(8n, b), bound)
) -> RcP.ValRelBound(labs, mem, RcP.tbl_word_addr(b), Pg.Program.word(8n, b), bound):
  match sp:
    case BSp.BSp.Or2.inl{hlt2}: rec(hlt2, tl)
    case BSp.BSp.Or2.inr{+heq}:
      +eb : {RcP.nat_word(8n, p) == b : Word(8n)} =
        Equal.trans(Word(8n), RcP.nat_word(8n, p), RcP.nat_word(8n, Word.to_nat(8n, b)), b,
          Equal.cong(Nat, Word(8n), n => RcP.nat_word(8n, n), p, Word.to_nat(8n, b), Equal.sym(Nat, Word.to_nat(8n, b), p, heq)),
          RcP.nat_word_of_to_nat(8n, b))
      %eb :
        RcP.ValRelBound(labs, mem, RcP.tbl_word_addr(_), Pg.Program.word(8n, _), bound)
      hd

def RcP.tbl8_bound_ok_get(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  stop_n: Nat, +bound: Nat, +b: Word(8n),
  hlt: {Nat.is_lt(Word.to_nat(8n, b), stop_n) == True{} : Bool},
  ok: RcP.Tbl8BoundOk(labs, mem, stop_n, bound)
) -> RcP.ValRelBound(labs, mem, RcP.tbl_word_addr(b), Pg.Program.word(8n, b), bound):
  match stop_n:
    case 0n:
      Empty.absurd(RcP.ValRelBound(labs, mem, RcP.tbl_word_addr(b), Pg.Program.word(8n, b), bound),
        RcP.nat_lt_zero_empty(Word.to_nat(8n, b), hlt))
    case 1n+(+p):
      match ok:
        case Tuple{hd, tl}:
          RcP.tbl8_bound_ok_get.sp(labs, mem, p, bound, b, hd, tl,
            RcP.nat_lt_succ_split(Word.to_nat(8n, b), p, hlt),
            hlt2 => tl2 => RcP.tbl8_bound_ok_get(labs, mem, p, bound, b, hlt2, tl2))

def RcP.tbl8_bound_ok_frame_below(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  stop_n: Nat, +bound: Nat,
  +hag: BSp.BSp.MemAgreeBelow(m2, m1, bound),
  ok: RcP.Tbl8BoundOk(labs, m1, stop_n, bound)
) -> RcP.Tbl8BoundOk(labs, m2, stop_n, bound):
  match stop_n:
    case 0n: Unit{}
    case 1n+(+p):
      match ok:
        case Tuple{hd, tl}:
          Tuple{
            RcP.val_rel_bound_frame_below(labs, m1, m2, Pg.Program.word(8n, RcP.nat_word(8n, p)),
              RcP.tbl_word_addr(RcP.nat_word(8n, p)), bound, hag, hd),
            RcP.tbl8_bound_ok_frame_below(labs, m1, m2, p, bound, hag, tl)
          }

def RcP.dag_tbl8_to_bound_frame_512(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  stop_n: Nat, +bound: Nat,
  +hlo: BSp.BSp.MemAgreeBelow(m2, m1, 512n),
  +hhi: RcP.MemAgreeAbove(m2, m1, 520n),
  ok: RcP.DagTbl8Ok(labs, m1, stop_n, bound)
) -> RcP.Tbl8BoundOk(labs, m2, stop_n, bound):
  match stop_n:
    case 0n: Unit{}
    case 1n+(+p):
      match ok:
        case Tuple{hd, tl}:
          Tuple{
            RcP.val_rel_page0_to_bound(labs, m2, Pg.Program.word(8n, RcP.nat_word(8n, p)),
              RcP.tbl_word_addr(RcP.nat_word(8n, p)), bound,
              RcP.val_rel_page0_frame_512(labs, m1, m2, Pg.Program.word(8n, RcP.nat_word(8n, p)),
                RcP.tbl_word_addr(RcP.nat_word(8n, p)), bound, hlo, hhi, hd)),
            RcP.dag_tbl8_to_bound_frame_512(labs, m1, m2, p, bound, hlo, hhi, tl)
          }

# Page-0 Immortal Word(0..8) DAG invariant (`RcP.WordDagOk` — `Data`, reusable with `+`):
#   - `mem[512] != 0` (initialized flag)
#   - `[256..280)`: `False{}`, `[280..304)`: `True{}`, `[304..328)`: `WNil{}`, `[328..352)`: `Nil{}`
#   - `[32768..65536)`: all 256 `Word(8n)` entries at `RcP.tbl_word_addr(b)`, all with `rc == 0`
#     and every reachable node strictly inside `< 65536`.
type RcP.WordDagOk<labs: List<&2, Lo.NameEntry>, mem: List<&2, Word(8n)>> is Data:
  RcP.WordDagOk.mk{
    hflg: {Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)) == False{} : Bool},
    rf: RcP.ValRelBound(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), RcP.PAGE0_END()),
    rt: RcP.ValRelBound(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), RcP.PAGE0_END()),
    rwn: RcP.ValRelBound(labs, mem, Lo.Lower.w64(304), Pg.Program.word(0n, WNil{}), RcP.PAGE0_END()),
    rn: RcP.ValRelBound(labs, mem, Lo.Lower.w64(328), Pg.Program.bytes([]), RcP.PAGE0_END()),
    rtbl: RcP.Tbl8BoundOk(labs, mem, RcP.pow2(8n), RcP.PAGE0_END())
  }

def RcP.word_dag_ok_flag(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, hdag: RcP.WordDagOk<labs, mem>) ->
  {Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)) == False{} : Bool}:
  match hdag:
    case RcP.WordDagOk.mk{hflg, _, _, _, _, _}: hflg

def RcP.word_dag_ok_nil(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, hdag: RcP.WordDagOk<labs, mem>) ->
  RcP.ValRelBound(labs, mem, Lo.Lower.w64(328), Pg.Program.bytes([]), RcP.PAGE0_END()):
  match hdag:
    case RcP.WordDagOk.mk{_, _, _, _, rn, _}: rn

def RcP.word_dag_ok_get(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, hdag: RcP.WordDagOk<labs, mem>, +b: Word(8n)) ->
  RcP.ValRelBound(labs, mem, RcP.tbl_word_addr(b), Pg.Program.word(8n, b), RcP.PAGE0_END()):
  match hdag:
    case RcP.WordDagOk.mk{_, _, _, _, _, rtbl}:
      RcP.tbl8_bound_ok_get(labs, mem, RcP.pow2(8n), RcP.PAGE0_END(), b, RcP.w_to_nat_lt_pow2(8n, b), rtbl)

# `RcP.WordDagOk` is preserved by ANY memory update that agrees below `65536`
# (i.e. all dynamic heap allocations and host buffers at `>= 65536`!)!
def RcP.word_dag_ok_frame_below(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  +hag: BSp.BSp.MemAgreeBelow(m2, m1, RcP.PAGE0_END()),
  hdag: RcP.WordDagOk<labs, m1>
) -> RcP.WordDagOk<labs, m2>:
  match hdag:
    case RcP.WordDagOk.mk{hflg, rf, rt, rwn, rn, rtbl}:
      +h520_lt : {Nat.is_lt(520n, 1n+RcP.PAGE0_END()) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(520n, 1n+U32.to_nat(65536)), Cmp.is_lt(Nat.cmp(U32.to_nat(520), U32.to_nat(65537))), True{},
          {==}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(U32.to_nat(520), U32.to_nat(65537)), LT{},
            Equal.trans(Cmp, Nat.cmp(U32.to_nat(520), U32.to_nat(65537)), Word.cmp(32n, Ar.bits(520), Ar.bits(65537)), LT{},
              Ar.cmp.nat(32n, Ar.bits(520), Ar.bits(65537)), {==})))
      +hflg2 : {Sd.Word.is_zero(64n, Sm.Sem.load64(m2, 512n)) == False{} : Bool} =
        (%Equal.sym(Word(64n), Sm.Sem.load64(m2, 512n), Sm.Sem.load64(m1, 512n),
           BSp.BSp.load_le_agree_below(8n, m2, m1, 512n, RcP.PAGE0_END(), hag, h520_lt)) :
          {Sd.Word.is_zero(64n, _) == False{} : Bool}; hflg)
      RcP.WordDagOk.mk{
        hflg2,
        RcP.val_rel_bound_frame_below(labs, m1, m2, Pg.Program.bit(False{}), Lo.Lower.w64(256), RcP.PAGE0_END(), hag, rf),
        RcP.val_rel_bound_frame_below(labs, m1, m2, Pg.Program.bit(True{}), Lo.Lower.w64(280), RcP.PAGE0_END(), hag, rt),
        RcP.val_rel_bound_frame_below(labs, m1, m2, Pg.Program.word(0n, WNil{}), Lo.Lower.w64(304), RcP.PAGE0_END(), hag, rwn),
        RcP.val_rel_bound_frame_below(labs, m1, m2, Pg.Program.bytes([]), Lo.Lower.w64(328), RcP.PAGE0_END(), hag, rn),
        RcP.tbl8_bound_ok_frame_below(labs, m1, m2, RcP.pow2(8n), RcP.PAGE0_END(), hag, rtbl)
      }

# Deterministic register & memory trace of `init_level_inner` (zero existentials!).
def RcP.init_level_inner_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.while{
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{1n+tmp_base}},
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.get{3n+tmp_base},
        Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
      RcP.init_dag_step_stmt(tmp_base)
    }
  }

def RcP.init_level_inner_regs(
  +tmp_base: Nat, rem: Nat, +prev_u: U32, +cur_u: U32, +v_n: Nat, +regs: List<&2, Word(64n)>
) -> List<&2, Word(64n)>:
  match rem:
    case 0n: regs
    case 1n+(+r):
      +v_w = RcP.nat_word(64n, v_n)
      +p = Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, v_w, Lo.Lower.w64(72)))
      +r1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p)
      +r2 = Sm.Sem.reg_set(r1, 6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, v_w)))
      +r3 = Sm.Sem.reg_set(r2, 4n+tmp_base, Word.inc(64n, v_w))
      RcP.init_level_inner_regs(tmp_base, r, prev_u, cur_u, 1n+v_n, r3)

def RcP.init_level_inner_mem(
  rem: Nat, +prev_u: U32, +cur_u: U32, +v_n: Nat, +mem: List<&2, Word(8n)>
) -> List<&2, Word(8n)>:
  match rem:
    case 0n: mem
    case 1n+(+r):
      +v_w = RcP.nat_word(64n, v_n)
      +p = Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, v_w, Lo.Lower.w64(72)))
      +vbit = RcP.bit_addr(RcP.w_head(63n, v_w))
      +vtail = Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, v_w), Lo.Lower.w64(72)))
      RcP.init_level_inner_mem(r, prev_u, cur_u, 1n+v_n, RcP.imm_wcon_mem(mem, p, vbit, vtail))

def RcP.init_level8_while_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.while{
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}},
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
      RcP.init_dag_step_stmt(tmp_base)
    }
  }

def RcP.init_level8_regs(
  +tmp_base: Nat, rem: Nat, +v_n: Nat, +regs: List<&2, Word(64n)>
) -> List<&2, Word(64n)>:
  match rem:
    case 0n: regs
    case 1n+(+r):
      +v_w = RcP.nat_word(64n, v_n)
      +p = Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, v_w))
      +r1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p)
      +r2 = Sm.Sem.reg_set(r1, 6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, v_w)))
      +r3 = Sm.Sem.reg_set(r2, 4n+tmp_base, Word.inc(64n, v_w))
      RcP.init_level8_regs(tmp_base, r, 1n+v_n, r3)

def RcP.init_level8_mem(
  rem: Nat, +v_n: Nat, +mem: List<&2, Word(8n)>
) -> List<&2, Word(8n)>:
  match rem:
    case 0n: mem
    case 1n+(+r):
      +v_w = RcP.nat_word(64n, v_n)
      +p = Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, v_w))
      +vbit = RcP.bit_addr(RcP.w_head(63n, v_w))
      +vtail = Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, v_w), Lo.Lower.w64(72)))
      RcP.init_level8_mem(r, 1n+v_n, RcP.imm_wcon_mem(mem, p, vbit, vtail))

def RcP.nat_le_of_lt_succ(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) ->
  {Cmp.is_le(Nat.cmp(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n 0n: Empty.absurd({False{} == True{} : Bool}, LP.LP.ft_empty(h))
    case 2n+_ 0n: Empty.absurd({False{} == True{} : Bool}, LP.LP.ft_empty(h))
    case 1n+p 1n+q: RcP.nat_le_of_lt_succ(p, q, h)

def RcP.u32_le_of_nat_lt(a: U32, b: U32, h: {Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_le(a, b) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.trans(Bool, Cmp.is_le(Word.cmp(32n, wa, wb)), Cmp.is_le(Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wb))), True{},
        Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(32n, wa, wb), Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wb)),
          Equal.sym(Cmp, Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wb)), Word.cmp(32n, wa, wb), Ar.cmp.nat(32n, wa, wb))),
        RcP.nat_le_of_lt_succ(Word.to_nat(32n, wa), Word.to_nat(32n, wb), h))

def RcP.nat_cmp_lt_true(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Cmp.is_lt(Nat.cmp(a, b)) == True{} : Bool}:
  h

def RcP.nat_cmp_self_lt_false(a: Nat) -> {Cmp.is_lt(Nat.cmp(a, a)) == False{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: RcP.nat_cmp_self_lt_false(p)

def RcP.nat_add_pos_lt(a: Nat, b: Nat) -> {Nat.is_lt(a, Nat.add(a, 1n+b)) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: RcP.nat_add_pos_lt(p, b)

def RcP.nat_lt_trans_pow2(+a: Nat, +b: Nat, +c: Nat,
  hab: {Nat.is_lt(a, b) == True{} : Bool}, hbc: {Nat.is_lt(b, 1n+c) == True{} : Bool}
) -> {Nat.is_lt(a, c) == True{} : Bool}:
  BSp.BSp.nat_le_trans(1n+a, b, c, hab, hbc)

def RcP.w64_to_nat_u32(u: U32) -> {Word.to_nat(64n, Lo.Lower.w64(u)) == U32.to_nat(u) : Nat}:
  match u:
    case U32{w}: RcP.word_to_nat_cat_zero(32n, 32n, w)

def RcP.u32_add_72_props(+p_u: U32,
  +hp_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_u)) == Word.zero(3n) : Word(3n)},
  +hp_ge520: {Nat.is_lt(519n, U32.to_nat(p_u)) == True{} : Bool},
  +hp_le: {U32.is_le(p_u, 65535) == True{} : Bool}
) ->
  {Sd.Word.low(3n, 61n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(24))) == Word.zero(3n) : Word(3n)} &
  {Sd.Word.low(3n, 61n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(48))) == Word.zero(3n) : Word(3n)} &
  {Sd.Word.is_zero(64n, Lo.Lower.w64(p_u)) == False{} : Bool} &
  {Sd.Word.is_zero(64n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(24))) == False{} : Bool} &
  {Sd.Word.is_zero(64n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(48))) == False{} : Bool} &
  {Sm.Sem.addr32(Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(24)), 0) == Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 24n) : Nat} &
  {Sm.Sem.addr32(Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(48)), 0) == Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 48n) : Nat}:
  +p = Lo.Lower.w64(p_u)
  +hal1 = RcP.low3_add_zero(p, Lo.Lower.w64(24), hp_al, {==})
  +hal2 = RcP.low3_add_zero(p, Lo.Lower.w64(48), hp_al, {==})
  +hc24 = RcP.u32_high16_cout(p_u, 24, RcP.u32_le_65535_hi16(p_u, hp_le), {==})
  +hc48 = RcP.u32_high16_cout(p_u, 48, RcP.u32_le_65535_hi16(p_u, hp_le), {==})
  +ew24 = RcP.w64_u32_add(p_u, 24, hc24)
  +en24 = RcP.u32_add_to_nat(p_u, 24, hc24)
  +ew48 = RcP.w64_u32_add(p_u, 48, hc48)
  +en48 = RcP.u32_add_to_nat(p_u, 48, hc48)
  +hgt0 : {Nat.is_lt(0n, U32.to_nat(p_u)) == True{} : Bool} = BSp.BSp.nat_lt_trans(0n, 519n, U32.to_nat(p_u), {==}, hp_ge520)
  +hnn0 = RcP.w64_gt0_nonzero(p, (%Equal.sym(Nat, Word.to_nat(64n, p), U32.to_nat(p_u), RcP.w64_to_nat_u32(p_u)) : {Nat.is_lt(0n, _) == True{} : Bool}; hgt0))
  +hnn1 : {Sd.Word.is_zero(64n, Word.add(64n, p, Lo.Lower.w64(24))) == False{} : Bool} =
    %Equal.sym(Word(64n), Word.add(64n, p, Lo.Lower.w64(24)), Lo.Lower.w64(U32.add(p_u, 24)), ew24) : {Sd.Word.is_zero(64n, _) == False{} : Bool}
    RcP.w64_gt0_nonzero(Lo.Lower.w64(U32.add(p_u, 24)),
      (%Equal.sym(Nat, Word.to_nat(64n, Lo.Lower.w64(U32.add(p_u, 24))), U32.to_nat(U32.add(p_u, 24)), RcP.w64_to_nat_u32(U32.add(p_u, 24))) : {Nat.is_lt(0n, _) == True{} : Bool};
       %Equal.sym(Nat, U32.to_nat(U32.add(p_u, 24)), Nat.add(U32.to_nat(p_u), 24n), en24) : {Nat.is_lt(0n, _) == True{} : Bool};
       BSp.BSp.nat_lt_trans(0n, U32.to_nat(p_u), Nat.add(U32.to_nat(p_u), 24n), hgt0, RcP.nat_add_pos_lt(U32.to_nat(p_u), 23n))))
  +hnn2 : {Sd.Word.is_zero(64n, Word.add(64n, p, Lo.Lower.w64(48))) == False{} : Bool} =
    %Equal.sym(Word(64n), Word.add(64n, p, Lo.Lower.w64(48)), Lo.Lower.w64(U32.add(p_u, 48)), ew48) : {Sd.Word.is_zero(64n, _) == False{} : Bool}
    RcP.w64_gt0_nonzero(Lo.Lower.w64(U32.add(p_u, 48)),
      (%Equal.sym(Nat, Word.to_nat(64n, Lo.Lower.w64(U32.add(p_u, 48))), U32.to_nat(U32.add(p_u, 48)), RcP.w64_to_nat_u32(U32.add(p_u, 48))) : {Nat.is_lt(0n, _) == True{} : Bool};
       %Equal.sym(Nat, U32.to_nat(U32.add(p_u, 48)), Nat.add(U32.to_nat(p_u), 48n), en48) : {Nat.is_lt(0n, _) == True{} : Bool};
       BSp.BSp.nat_lt_trans(0n, U32.to_nat(p_u), Nat.add(U32.to_nat(p_u), 48n), hgt0, RcP.nat_add_pos_lt(U32.to_nat(p_u), 47n))))
  +ha1 : {Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(24)), 0) == Nat.add(Sm.Sem.addr32(p, 0), 24n) : Nat} =
    Equal.trans(Nat, Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(24)), 0), Sm.Sem.addr32(Lo.Lower.w64(U32.add(p_u, 24)), 0), Nat.add(Sm.Sem.addr32(p, 0), 24n),
      Equal.cong(Word(64n), Nat, w => Sm.Sem.addr32(w, 0), Word.add(64n, p, Lo.Lower.w64(24)), Lo.Lower.w64(U32.add(p_u, 24)), ew24),
      Equal.trans(Nat, Sm.Sem.addr32(Lo.Lower.w64(U32.add(p_u, 24)), 0), U32.to_nat(U32.add(p_u, 24)), Nat.add(Sm.Sem.addr32(p, 0), 24n),
        RcP.addr32_w64_u32(U32.add(p_u, 24)),
        Equal.trans(Nat, U32.to_nat(U32.add(p_u, 24)), Nat.add(U32.to_nat(p_u), 24n), Nat.add(Sm.Sem.addr32(p, 0), 24n),
          en24, Equal.cong(Nat, Nat, q => Nat.add(q, 24n), U32.to_nat(p_u), Sm.Sem.addr32(p, 0), Equal.sym(Nat, Sm.Sem.addr32(p, 0), U32.to_nat(p_u), RcP.addr32_w64_u32(p_u))))))
  +ha2 : {Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(48)), 0) == Nat.add(Sm.Sem.addr32(p, 0), 48n) : Nat} =
    Equal.trans(Nat, Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(48)), 0), Sm.Sem.addr32(Lo.Lower.w64(U32.add(p_u, 48)), 0), Nat.add(Sm.Sem.addr32(p, 0), 48n),
      Equal.cong(Word(64n), Nat, w => Sm.Sem.addr32(w, 0), Word.add(64n, p, Lo.Lower.w64(48)), Lo.Lower.w64(U32.add(p_u, 48)), ew48),
      Equal.trans(Nat, Sm.Sem.addr32(Lo.Lower.w64(U32.add(p_u, 48)), 0), U32.to_nat(U32.add(p_u, 48)), Nat.add(Sm.Sem.addr32(p, 0), 48n),
        RcP.addr32_w64_u32(U32.add(p_u, 48)),
        Equal.trans(Nat, U32.to_nat(U32.add(p_u, 48)), Nat.add(U32.to_nat(p_u), 48n), Nat.add(Sm.Sem.addr32(p, 0), 48n),
          en48, Equal.cong(Nat, Nat, q => Nat.add(q, 48n), U32.to_nat(p_u), Sm.Sem.addr32(p, 0), Equal.sym(Nat, Sm.Sem.addr32(p, 0), U32.to_nat(p_u), RcP.addr32_w64_u32(p_u))))))
  (hal1, (hal2, (hnn0, (hnn1, (hnn2, (ha1, ha2))))))

type RcP.WordDecomp<k: Nat, w_cur: Word(1n+k), v_n: Nat> is Data:
  RcP.WordDecomp.mk{
    x: Bool, t: Word(k), v_hi: Word(63n),
    hw_eq: {w_cur == WCon{x, t} : Word(1n+k)},
    evw: {RcP.nat_word(64n, v_n) == WCon{x, v_hi} : Word(64n)},
    eshr: {Word.shr(64n, WCon{x, v_hi}) == RcP.nat_word(64n, Word.to_nat(k, t)) : Word(64n)}
  }

# Helper: `nat_word(64n, v_n)` decomposes into `WCon{x, v_hi}` matching `w_cur = nat_word(1n+k, v_n)`.
def RcP.nat_word_decomp_step(
  +k: Nat, +m: Nat, +e64: {Nat.add(1n+k, m) == 64n : Nat}, +v_n: Nat,
  w_cur: Word(1n+k), +hw_eq: {RcP.nat_word(1n+k, v_n) == w_cur : Word(1n+k)},
  +hv_lt: {Nat.is_lt(v_n, RcP.pow2(1n+k)) == True{} : Bool},
  +hk64: {Nat.is_lt(k, 64n) == True{} : Bool}
) -> RcP.WordDecomp<k, w_cur, v_n>:
  match w_cur:
    case WCon{+x, +t}:
      +htn : {Word.to_nat(1n+k, WCon{x, t}) == v_n : Nat} =
        Equal.trans(Nat, Word.to_nat(1n+k, WCon{x, t}), Word.to_nat(1n+k, RcP.nat_word(1n+k, v_n)), v_n,
          Equal.cong(Word(1n+k), Nat, w => Word.to_nat(1n+k, w), WCon{x, t}, RcP.nat_word(1n+k, v_n),
            Equal.sym(Word(1n+k), RcP.nat_word(1n+k, v_n), WCon{x, t}, hw_eq)),
          RcP.nat_word_to_nat_lt(1n+k, v_n, hv_lt))
      +evw : {RcP.nat_word(64n, v_n) == WCon{x, Sd.Word.resize(k, 63n, t)} : Word(64n)} =
        Equal.trans(Word(64n), RcP.nat_word(64n, v_n), RcP.nat_word(64n, Word.to_nat(1n+k, WCon{x, t})),
          Sd.Word.resize(1n+k, 64n, WCon{x, t}),
          Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n), v_n, Word.to_nat(1n+k, WCon{x, t}),
            Equal.sym(Nat, Word.to_nat(1n+k, WCon{x, t}), v_n, htn)),
          RcP.nat_word_eq_resize(1n+k, m, e64, WCon{x, t}))
      +e64_k : {Nat.add(k, 1n+m) == 64n : Nat} =
        Equal.trans(Nat, Nat.add(k, 1n+m), 1n+Nat.add(k, m), 64n, LP.LP.nat_add_succ_r(k, m), e64)
      +eshr : {Word.shr(64n, WCon{x, Sd.Word.resize(k, 63n, t)}) == RcP.nat_word(64n, Word.to_nat(k, t)) : Word(64n)} =
        Equal.trans(Word(64n), Word.shr(64n, Sd.Word.resize(1n+k, 64n, WCon{x, t})), Sd.Word.resize(k, 64n, t),
          RcP.nat_word(64n, Word.to_nat(k, t)),
          RcP.shr1_resize_64(k, x, t, hk64),
          Equal.sym(Word(64n), RcP.nat_word(64n, Word.to_nat(k, t)), Sd.Word.resize(k, 64n, t),
            RcP.nat_word_eq_resize(k, 1n+m, e64_k, t)))
      RcP.WordDecomp.mk{x, t, Sd.Word.resize(k, 63n, t), {==}, evw, eshr}

# Helper: `cur_u + (1+v_n) * 72 == (cur_u + v_n * 72) + 72` in `Word(64n)`.
def RcP.mul72_step_w64(+cur_u: U32, +v_n: Nat, +p_u: U32,
  +hv1_lt: {Nat.is_lt(1n+v_n, RcP.pow2(9n)) == True{} : Bool},
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))) : Word(64n)},
  +hp_le: {U32.is_le(p_u, 65535) == True{} : Bool}
) ->
  {Lo.Lower.w64(U32.add(p_u, 72)) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72))) : Word(64n)} &
  {U32.to_nat(U32.add(p_u, 72)) == Nat.add(U32.to_nat(p_u), 72n) : Nat}:
  +hc72 = RcP.u32_high16_cout(p_u, 72, RcP.u32_le_65535_hi16(p_u, hp_le), {==})
  +en72 = RcP.u32_add_to_nat(p_u, 72, hc72)
  +ew72 = RcP.w64_u32_add(p_u, 72, hc72)
  +hv_lt : {Nat.is_lt(v_n, RcP.pow2(9n)) == True{} : Bool} = BSp.BSp.nat_lt_trans(v_n, 1n+v_n, RcP.pow2(9n), Bp.BirP.lt_succ_self(v_n), hv1_lt)
  +hv64 : {Word.to_nat(64n, RcP.nat_word(64n, v_n)) == v_n : Nat} = RcP.nat_word_to_nat_64(9n, 55n, {==}, v_n, hv_lt)
  +hv64_1 : {Word.to_nat(64n, RcP.nat_word(64n, 1n+v_n)) == 1n+v_n : Nat} =
    RcP.nat_word_to_nat_64(9n, 55n, {==}, 1n+v_n, hv1_lt)
  +em0 : {Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72)) == RcP.nat_word(64n, Nat.mul(v_n, 72n)) : Word(64n)} =
    Equal.trans(Word(64n), Word.mul(64n, RcP.nat_word(64n, v_n), RcP.nat_word(64n, 72n)),
      RcP.nat_word(64n, Nat.mul(Word.to_nat(64n, RcP.nat_word(64n, v_n)), 72n)), RcP.nat_word(64n, Nat.mul(v_n, 72n)),
      RcP.nat_word_mul(v_n, 72n),
      Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, Nat.mul(n, 72n)), Word.to_nat(64n, RcP.nat_word(64n, v_n)), v_n, hv64))
  +em1 : {Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72)) == RcP.nat_word(64n, Nat.add(Nat.mul(v_n, 72n), 72n)) : Word(64n)} =
    Equal.trans(Word(64n), Word.mul(64n, RcP.nat_word(64n, 1n+v_n), RcP.nat_word(64n, 72n)),
      RcP.nat_word(64n, Nat.mul(Word.to_nat(64n, RcP.nat_word(64n, 1n+v_n)), 72n)),
      RcP.nat_word(64n, Nat.add(Nat.mul(v_n, 72n), 72n)),
      RcP.nat_word_mul(1n+v_n, 72n),
      Equal.trans(Word(64n),
        RcP.nat_word(64n, Nat.mul(Word.to_nat(64n, RcP.nat_word(64n, 1n+v_n)), 72n)),
        RcP.nat_word(64n, Nat.add(72n, Nat.mul(v_n, 72n))),
        RcP.nat_word(64n, Nat.add(Nat.mul(v_n, 72n), 72n)),
        Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, Nat.mul(n, 72n)), Word.to_nat(64n, RcP.nat_word(64n, 1n+v_n)), 1n+v_n, hv64_1),
        Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n), Nat.add(72n, Nat.mul(v_n, 72n)), Nat.add(Nat.mul(v_n, 72n), 72n),
          BSp.BSp.nat_add_comm(72n, Nat.mul(v_n, 72n)))))
  +ecur = RcP.nat_word_u32(cur_u)
  +elhs : {Lo.Lower.w64(U32.add(p_u, 72)) == RcP.nat_word(64n, Nat.add(Nat.add(U32.to_nat(cur_u), Nat.mul(v_n, 72n)), 72n)) : Word(64n)} =
    Equal.trans(Word(64n), Lo.Lower.w64(U32.add(p_u, 72)), Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(72)),
      RcP.nat_word(64n, Nat.add(Nat.add(U32.to_nat(cur_u), Nat.mul(v_n, 72n)), 72n)),
      Equal.sym(Word(64n), Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(72)), Lo.Lower.w64(U32.add(p_u, 72)), ew72),
      Equal.trans(Word(64n), Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(72)),
        Word.add(64n, RcP.nat_word(64n, Nat.add(U32.to_nat(cur_u), Nat.mul(v_n, 72n))), RcP.nat_word(64n, 72n)),
        RcP.nat_word(64n, Nat.add(Nat.add(U32.to_nat(cur_u), Nat.mul(v_n, 72n)), 72n)),
        Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(72)), Lo.Lower.w64(p_u),
          RcP.nat_word(64n, Nat.add(U32.to_nat(cur_u), Nat.mul(v_n, 72n))),
          Equal.trans(Word(64n), Lo.Lower.w64(p_u), Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
            RcP.nat_word(64n, Nat.add(U32.to_nat(cur_u), Nat.mul(v_n, 72n))), hp_eq,
            Equal.trans(Word(64n), Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
              Word.add(64n, RcP.nat_word(64n, U32.to_nat(cur_u)), RcP.nat_word(64n, Nat.mul(v_n, 72n))),
              RcP.nat_word(64n, Nat.add(U32.to_nat(cur_u), Nat.mul(v_n, 72n))),
              Equal.trans(Word(64n),
                Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
                Word.add(64n, RcP.nat_word(64n, U32.to_nat(cur_u)), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
                Word.add(64n, RcP.nat_word(64n, U32.to_nat(cur_u)), RcP.nat_word(64n, Nat.mul(v_n, 72n))),
                Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
                  Lo.Lower.w64(cur_u), RcP.nat_word(64n, U32.to_nat(cur_u)), Equal.sym(Word(64n), RcP.nat_word(64n, U32.to_nat(cur_u)), Lo.Lower.w64(cur_u), ecur)),
                Equal.cong(Word(64n), Word(64n), w => Word.add(64n, RcP.nat_word(64n, U32.to_nat(cur_u)), w),
                  Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72)), RcP.nat_word(64n, Nat.mul(v_n, 72n)), em0)),
              RcP.nat_word_add(64n, U32.to_nat(cur_u), Nat.mul(v_n, 72n))))),
        RcP.nat_word_add(64n, Nat.add(U32.to_nat(cur_u), Nat.mul(v_n, 72n)), 72n)))
  +erhs : {Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72)))
           == RcP.nat_word(64n, Nat.add(U32.to_nat(cur_u), Nat.add(Nat.mul(v_n, 72n), 72n))) : Word(64n)} =
    Equal.trans(Word(64n),
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72))),
      Word.add(64n, RcP.nat_word(64n, U32.to_nat(cur_u)), RcP.nat_word(64n, Nat.add(Nat.mul(v_n, 72n), 72n))),
      RcP.nat_word(64n, Nat.add(U32.to_nat(cur_u), Nat.add(Nat.mul(v_n, 72n), 72n))),
      Equal.trans(Word(64n),
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72))),
        Word.add(64n, RcP.nat_word(64n, U32.to_nat(cur_u)), Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72))),
        Word.add(64n, RcP.nat_word(64n, U32.to_nat(cur_u)), RcP.nat_word(64n, Nat.add(Nat.mul(v_n, 72n), 72n))),
        Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72))),
          Lo.Lower.w64(cur_u), RcP.nat_word(64n, U32.to_nat(cur_u)), Equal.sym(Word(64n), RcP.nat_word(64n, U32.to_nat(cur_u)), Lo.Lower.w64(cur_u), ecur)),
        Equal.cong(Word(64n), Word(64n), w => Word.add(64n, RcP.nat_word(64n, U32.to_nat(cur_u)), w),
          Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72)), RcP.nat_word(64n, Nat.add(Nat.mul(v_n, 72n), 72n)), em1)),
      RcP.nat_word_add(64n, U32.to_nat(cur_u), Nat.add(Nat.mul(v_n, 72n), 72n)))
  (Equal.trans(Word(64n), Lo.Lower.w64(U32.add(p_u, 72)),
     RcP.nat_word(64n, Nat.add(Nat.add(U32.to_nat(cur_u), Nat.mul(v_n, 72n)), 72n)),
     Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72))),
     elhs,
     Equal.trans(Word(64n),
       RcP.nat_word(64n, Nat.add(Nat.add(U32.to_nat(cur_u), Nat.mul(v_n, 72n)), 72n)),
       RcP.nat_word(64n, Nat.add(U32.to_nat(cur_u), Nat.add(Nat.mul(v_n, 72n), 72n))),
       Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72))),
       Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n),
         Nat.add(Nat.add(U32.to_nat(cur_u), Nat.mul(v_n, 72n)), 72n),
         Nat.add(U32.to_nat(cur_u), Nat.add(Nat.mul(v_n, 72n), 72n)),
         BSp.BSp.nat_add_assoc(U32.to_nat(cur_u), Nat.mul(v_n, 72n), 72n)),
       Equal.sym(Word(64n),
         Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72))),
         RcP.nat_word(64n, Nat.add(U32.to_nat(cur_u), Nat.add(Nat.mul(v_n, 72n), 72n))), erhs))),
   en72)

def RcP.dag_level_ok_frame_below(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  +lvl: Nat, +base_u: U32, stop_n: Nat, +bound: Nat,
  +hble: BSp.BSp.MemAgreeBelow(m2, m1, bound),
  ok: RcP.DagLevelOk(labs, m1, lvl, base_u, stop_n, bound)
) -> RcP.DagLevelOk(labs, m2, lvl, base_u, stop_n, bound):
  match stop_n:
    case 0n: Unit{}
    case 1n+(+p):
      match ok:
        case Tuple{hd, tl}:
          Tuple{
            RcP.val_rel_page0_frame_below(labs, m1, m2, Pg.Program.word(lvl, RcP.nat_word(lvl, p)),
              Word.add(64n, Lo.Lower.w64(base_u), Word.mul(64n, RcP.nat_word(64n, p), Lo.Lower.w64(72))), bound, hble, hd),
            RcP.dag_level_ok_frame_below(labs, m1, m2, lvl, base_u, p, bound, hble, tl)
          }

def RcP.init_level_inner_step_cur_ok(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +m1: List<&2, Word(8n)>,
  +k: Nat, +cur_u: U32, +v_n: Nat, +p_u: U32, +p_next: U32,
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))) : Word(64n)},
  +hle_pn: {Nat.is_lt(U32.to_nat(p_u), 1n+U32.to_nat(p_next)) == True{} : Bool},
  +hble: BSp.BSp.MemAgreeBelow(m1, mem, U32.to_nat(p_u)),
  +r_new: RcP.ValRelPage0(labs, m1, Lo.Lower.w64(p_u), Pg.Program.word(1n+k, RcP.nat_word(1n+k, v_n)), U32.to_nat(p_next)),
  +cur_ok: RcP.DagLevelOk(labs, mem, 1n+k, cur_u, v_n, U32.to_nat(p_u))
) -> RcP.DagLevelOk(labs, m1, 1n+k, cur_u, 1n+v_n, U32.to_nat(p_next)):
  Tuple{
    (%hp_eq : RcP.ValRelPage0(labs, m1, _, Pg.Program.word(1n+k, RcP.nat_word(1n+k, v_n)), U32.to_nat(p_next)); r_new),
    RcP.dag_level_ok_weaken(labs, m1, 1n+k, cur_u, v_n, U32.to_nat(p_u), U32.to_nat(p_next), hle_pn,
      RcP.dag_level_ok_frame_below(labs, mem, m1, 1n+k, cur_u, v_n, U32.to_nat(p_u), hble, cur_ok))
  }

def RcP.pick_bit_rel(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, x: Bool,
  rf: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  rt: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n)
) -> RcP.ValRelPage0(labs, mem, RcP.bit_addr(x), Pg.Program.bit(x), 352n):
  match x:
    case False{}: rf
    case True{}: rt

def RcP.init_level_inner_step.pack(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +tmp_base: Nat, +k: Nat, +prev_u: U32, +cur_u: U32, +v_n: Nat, +p_u: U32, +p_next: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +x: Bool, +t: Word(k), +v_hi: Word(63n),
  +hw_eq: {RcP.nat_word(1n+k, v_n) == WCon{x, t} : Word(1n+k)},
  +evw: {RcP.nat_word(64n, v_n) == WCon{x, v_hi} : Word(64n)},
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))) : Word(64n)},
  +ha0: {Sm.Sem.addr32(Lo.Lower.w64(p_u), 0) == U32.to_nat(p_u) : Nat},
  +hp_next_eq: {U32.to_nat(p_next) == Nat.add(U32.to_nat(p_u), 72n) : Nat},
  e_addr: BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
      Ir.Bir.Expr.get{3n+tmp_base},
      Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)), mem}),
  step_out:
    BSp.BSp.ExecTo(~on_call, RcP.init_dag_step_stmt(tmp_base), Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)), mem,
      Sm.Bir.Step.cont{
        Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)), 6n+tmp_base, RcP.bit_addr(x)), 4n+tmp_base, Word.inc(64n, WCon{x, v_hi})),
        RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x), Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72))))}) &
    RcP.ValRelPage0(labs,
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x), Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
      Lo.Lower.w64(p_u), Pg.Program.word(1n+k, WCon{x, t}), U32.to_nat(p_next)) &
    BSp.BSp.MemAgreeBelow(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x), Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
      mem, Sm.Sem.addr32(Lo.Lower.w64(p_u), 0)) &
    RcP.MemAgreeAbove(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x), Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
      mem, Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 72n))
) ->
  BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.get{3n+tmp_base},
        Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
      RcP.init_dag_step_stmt(tmp_base)
    }, regs, mem,
    Sm.Bir.Step.cont{
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72)))),
        6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
        4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}) &
  RcP.ValRelPage0(labs,
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    Lo.Lower.w64(p_u), Pg.Program.word(1n+k, RcP.nat_word(1n+k, v_n)), U32.to_nat(p_next)) &
  BSp.BSp.MemAgreeBelow(
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_u)) &
  RcP.MemAgreeAbove(
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_next)):
  (e_step, (r_new, (hble, habv))) = step_out
  +s_addr = {Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
    Ir.Bir.Expr.get{3n+tmp_base},
    Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}} : Ir.Bir.Stmt}
  +e_both = BSp.BSp.exec_to_seq(~on_call, s_addr, RcP.init_dag_step_stmt(tmp_base), regs, mem,
    Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)), mem,
    Sm.Bir.Step.cont{
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)), 6n+tmp_base, RcP.bit_addr(x)), 4n+tmp_base, Word.inc(64n, WCon{x, v_hi})),
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x), Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72))))},
    {==}, e_addr, e_step)
  +e_hd : {RcP.w_head(63n, RcP.nat_word(64n, v_n)) == x : Bool} =
    Equal.cong(Word(64n), Bool, w => RcP.w_head(63n, w), RcP.nat_word(64n, v_n), WCon{x, v_hi}, evw)
  +epn : {Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 72n) == U32.to_nat(p_next) : Nat} =
    Equal.trans(Nat, Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 72n), Nat.add(U32.to_nat(p_u), 72n), U32.to_nat(p_next),
      Equal.cong(Nat, Nat, q => Nat.add(q, 72n), Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), U32.to_nat(p_u), ha0),
      Equal.sym(Nat, U32.to_nat(p_next), Nat.add(U32.to_nat(p_u), 72n), hp_next_eq))
  %hp_eq :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{s_addr, RcP.init_dag_step_stmt(tmp_base)}, regs, mem,
      Sm.Bir.Step.cont{
        Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, _),
          6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
          4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
        RcP.imm_wcon_mem(mem, _,
          RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
          Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}) &
    RcP.ValRelPage0(labs,
      RcP.imm_wcon_mem(mem, _,
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      Lo.Lower.w64(p_u), Pg.Program.word(1n+k, RcP.nat_word(1n+k, v_n)), U32.to_nat(p_next)) &
    BSp.BSp.MemAgreeBelow(
      RcP.imm_wcon_mem(mem, _,
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_u)) &
    RcP.MemAgreeAbove(
      RcP.imm_wcon_mem(mem, _,
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_next))
  %Equal.sym(Bool, RcP.w_head(63n, RcP.nat_word(64n, v_n)), x, e_hd) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{s_addr, RcP.init_dag_step_stmt(tmp_base)}, regs, mem,
      Sm.Bir.Step.cont{
        Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)),
          6n+tmp_base, RcP.bit_addr(_)),
          4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
        RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(_),
          Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}) &
    RcP.ValRelPage0(labs,
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(_),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      Lo.Lower.w64(p_u), Pg.Program.word(1n+k, RcP.nat_word(1n+k, v_n)), U32.to_nat(p_next)) &
    BSp.BSp.MemAgreeBelow(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(_),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_u)) &
    RcP.MemAgreeAbove(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(_),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_next))
  %Equal.sym(Word(64n), RcP.nat_word(64n, v_n), WCon{x, v_hi}, evw) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{s_addr, RcP.init_dag_step_stmt(tmp_base)}, regs, mem,
      Sm.Bir.Step.cont{
        Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)),
          6n+tmp_base, RcP.bit_addr(x)),
          4n+tmp_base, Word.inc(64n, _)),
        RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
          Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, _), Lo.Lower.w64(72))))}) &
    RcP.ValRelPage0(labs,
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, _), Lo.Lower.w64(72)))),
      Lo.Lower.w64(p_u), Pg.Program.word(1n+k, RcP.nat_word(1n+k, v_n)), U32.to_nat(p_next)) &
    BSp.BSp.MemAgreeBelow(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, _), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_u)) &
    RcP.MemAgreeAbove(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, _), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_next))
  %Equal.sym(Word(1n+k), RcP.nat_word(1n+k, v_n), WCon{x, t}, hw_eq) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{s_addr, RcP.init_dag_step_stmt(tmp_base)}, regs, mem,
      Sm.Bir.Step.cont{
        Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)),
          6n+tmp_base, RcP.bit_addr(x)),
          4n+tmp_base, Word.inc(64n, WCon{x, v_hi})),
        RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
          Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72))))}) &
    RcP.ValRelPage0(labs,
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
      Lo.Lower.w64(p_u), Pg.Program.word(1n+k, _), U32.to_nat(p_next)) &
    BSp.BSp.MemAgreeBelow(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_u)) &
    RcP.MemAgreeAbove(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_next))
  (e_both, (r_new,
    ((%ha0 : BSp.BSp.MemAgreeBelow(
        RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
          Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
        mem, _); hble),
     (%epn : RcP.MemAgreeAbove(
        RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
          Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
        mem, _); habv))))

def RcP.init_level_inner_step.go(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +k: Nat, +prev_u: U32, +cur_u: U32, +v_n: Nat, +p_u: U32, +p_next: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +x: Bool, +t: Word(k), +v_hi: Word(63n),
  +hw_eq: {RcP.nat_word(1n+k, v_n) == WCon{x, t} : Word(1n+k)},
  +evw: {RcP.nat_word(64n, v_n) == WCon{x, v_hi} : Word(64n)},
  +eshr: {Word.shr(64n, WCon{x, v_hi}) == RcP.nat_word(64n, Word.to_nat(k, t)) : Word(64n)},
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))) : Word(64n)},
  +hp_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_u)) == Word.zero(3n) : Word(3n)},
  +hp_ge520: {Nat.is_lt(519n, U32.to_nat(p_u)) == True{} : Bool},
  +hp_le: {U32.is_le(p_u, 65535) == True{} : Bool},
  +hp_cur: {Nat.is_lt(U32.to_nat(cur_u), 1n+U32.to_nat(p_u)) == True{} : Bool},
  +hcur_ge352: {Nat.is_lt(352n, 1n+U32.to_nat(cur_u)) == True{} : Bool},
  +hp_next_eq: {U32.to_nat(p_next) == Nat.add(U32.to_nat(p_u), 72n) : Nat},
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(prev_u) : Word(64n)},
  +hreg_cur: {Sm.Sem.reg_get(regs, 3n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)},
  +hreg_v: {Sm.Sem.reg_get(regs, 4n+tmp_base) == RcP.nat_word(64n, v_n) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  prev_ok: RcP.DagLevelOk(labs, mem, k, prev_u, RcP.pow2(k), U32.to_nat(cur_u)),
  props: {Sd.Word.low(3n, 61n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(24))) == Word.zero(3n) : Word(3n)} &
         {Sd.Word.low(3n, 61n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(48))) == Word.zero(3n) : Word(3n)} &
         {Sd.Word.is_zero(64n, Lo.Lower.w64(p_u)) == False{} : Bool} &
         {Sd.Word.is_zero(64n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(24))) == False{} : Bool} &
         {Sd.Word.is_zero(64n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(48))) == False{} : Bool} &
         {Sm.Sem.addr32(Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(24)), 0) == Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 24n) : Nat} &
         {Sm.Sem.addr32(Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(48)), 0) == Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 48n) : Nat}
) ->
  BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.get{3n+tmp_base},
        Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
      RcP.init_dag_step_stmt(tmp_base)
    }, regs, mem,
    Sm.Bir.Step.cont{
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72)))),
        6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
        4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}) &
  RcP.ValRelPage0(labs,
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    Lo.Lower.w64(p_u), Pg.Program.word(1n+k, RcP.nat_word(1n+k, v_n)), U32.to_nat(p_next)) &
  BSp.BSp.MemAgreeBelow(
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_u)) &
  RcP.MemAgreeAbove(
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_next)):
  (hal1, (hal2, (hnn0, (hnn1, (hnn2, (ha1, ha2)))))) = props
  +p = Lo.Lower.w64(p_u)
  +ha0 = RcP.addr32_w64_u32(p_u)
  +r1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p)
  +e_addr_val : {Word.add(64n, Sm.Sem.reg_get(regs, 3n+tmp_base), Word.mul(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(72))) == p : Word(64n)} =
    Equal.trans(Word(64n),
      Word.add(64n, Sm.Sem.reg_get(regs, 3n+tmp_base), Word.mul(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(72))),
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))), p,
      (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 3n+tmp_base), Lo.Lower.w64(cur_u), hreg_cur) :
        {Word.add(64n, _, Word.mul(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(72))) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))) : Word(64n)};
       Equal.cong(Word(64n), Word(64n), w => Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, w, Lo.Lower.w64(72))),
         Sm.Sem.reg_get(regs, 4n+tmp_base), RcP.nat_word(64n, v_n), hreg_v)),
      Equal.sym(Word(64n), p, Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))), hp_eq))
  +s_addr = {Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
    Ir.Bir.Expr.get{3n+tmp_base},
    Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}} : Ir.Bir.Stmt}
  +e_addr = {(%e_addr_val : BSp.BSp.ExecTo(~on_call, s_addr, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 5n+tmp_base, _), mem});
    BSp.BSp.exec_to_set(~on_call, 5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
      Ir.Bir.Expr.get{3n+tmp_base},
      Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}, regs, mem)) :
    BSp.BSp.ExecTo(~on_call, s_addr, regs, mem, Sm.Bir.Step.cont{r1, mem})}
  +hprev1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, 2n+tmp_base), Sm.Sem.reg_get(regs, 2n+tmp_base), Lo.Lower.w64(prev_u),
    Bp.BirP.reg_get_set_other(regs, 5n+tmp_base, 2n+tmp_base, p)(Bp.BirP.lt_ne(2n+tmp_base, 5n+tmp_base, BSp.BSp.nat_lt_plus(2n, 2n+tmp_base))), hreg_prev)
  +hv1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, 4n+tmp_base), RcP.nat_word(64n, v_n), WCon{x, v_hi},
    Equal.trans(Word(64n), Sm.Sem.reg_get(r1, 4n+tmp_base), Sm.Sem.reg_get(regs, 4n+tmp_base), RcP.nat_word(64n, v_n),
      Bp.BirP.reg_get_set_other(regs, 5n+tmp_base, 4n+tmp_base, p)(Bp.BirP.lt_ne(4n+tmp_base, 5n+tmp_base, Bp.BirP.lt_succ_self(4n+tmp_base))), hreg_v), evw)
  +haddr1 = Bp.BirP.reg_get_set_same(regs, 5n+tmp_base, p)
  +hp_ge352 : {Nat.is_lt(352n, 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool} =
    %Equal.sym(Nat, Sm.Sem.addr32(p, 0), U32.to_nat(p_u), ha0) : {Nat.is_lt(352n, 1n+_) == True{} : Bool}
    BSp.BSp.nat_le_trans(352n, U32.to_nat(cur_u), U32.to_nat(p_u), hcur_ge352, hp_cur)
  +rbit_p0 : RcP.ValRelPage0(labs, mem, RcP.bit_addr(x), Pg.Program.bit(x), Sm.Sem.addr32(p, 0)) =
    RcP.val_rel_page0_weaken(labs, mem, Pg.Program.bit(x), RcP.bit_addr(x), 352n, Sm.Sem.addr32(p, 0), hp_ge352,
      RcP.pick_bit_rel(labs, mem, x, rf_ok, rt_ok))
  +rtail_p0 : RcP.ValRelPage0(labs, mem,
                Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72))),
                Pg.Program.word(k, t), Sm.Sem.addr32(p, 0)) =
    %Equal.sym(Word(64n), Word.shr(64n, WCon{x, v_hi}), RcP.nat_word(64n, Word.to_nat(k, t)), eshr) :
      RcP.ValRelPage0(labs, mem, Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, _, Lo.Lower.w64(72))), Pg.Program.word(k, t), Sm.Sem.addr32(p, 0))
    RcP.val_rel_page0_weaken(labs, mem, Pg.Program.word(k, t),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, RcP.nat_word(64n, Word.to_nat(k, t)), Lo.Lower.w64(72))),
      U32.to_nat(cur_u), Sm.Sem.addr32(p, 0),
      (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), U32.to_nat(p_u), ha0) : {Nat.is_lt(U32.to_nat(cur_u), 1n+_) == True{} : Bool}; hp_cur),
      RcP.dag_level_ok_get(labs, mem, k, prev_u, RcP.pow2(k), U32.to_nat(cur_u), t, RcP.w_to_nat_lt_pow2(k, t), prev_ok))
  +hge520_p : {Nat.is_lt(519n, Sm.Sem.addr32(p, 0)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), U32.to_nat(p_u), ha0) : {Nat.is_lt(519n, _) == True{} : Bool}; hp_ge520)
  +hfit_p : {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 72n), 1n+U32.to_nat(p_next)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), U32.to_nat(p_u), ha0) : {Nat.is_lt(Nat.add(_, 72n), 1n+U32.to_nat(p_next)) == True{} : Bool};
     (%Equal.sym(Nat, U32.to_nat(p_next), Nat.add(U32.to_nat(p_u), 72n), hp_next_eq) : {Nat.is_lt(Nat.add(U32.to_nat(p_u), 72n), 1n+_) == True{} : Bool}; Bp.BirP.lt_succ_self(Nat.add(U32.to_nat(p_u), 72n))))
  RcP.init_level_inner_step.pack(~on_call, labs, tmp_base, k, prev_u, cur_u, v_n, p_u, p_next, regs, mem,
    x, t, v_hi, hw_eq, evw, hp_eq, ha0, hp_next_eq, e_addr,
    RcP.init_dag_step_sound(~on_call, labs, hl_unit, hl_wcon, tmp_base, k, x, t, r1, mem,
      p, Lo.Lower.w64(prev_u), v_hi, U32.to_nat(p_next), hprev1, hv1, haddr1,
      hp_al, hal1, hal2, hnn0, hnn1, hnn2, hge520_p, ha1, ha2, hfit_p, rbit_p0, rtail_p0))

def RcP.init_level_inner_sound.run_step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +k: Nat, +prev_u: U32, +cur_u: U32, +v_n: Nat, +p_u: U32, +p_next: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))) : Word(64n)},
  +hp_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_u)) == Word.zero(3n) : Word(3n)},
  +hp_ge520: {Nat.is_lt(519n, U32.to_nat(p_u)) == True{} : Bool},
  +hp_le: {U32.is_le(p_u, 65535) == True{} : Bool},
  +hp_cur: {Nat.is_lt(U32.to_nat(cur_u), 1n+U32.to_nat(p_u)) == True{} : Bool},
  +hcur_ge352: {Nat.is_lt(352n, 1n+U32.to_nat(cur_u)) == True{} : Bool},
  +hp_next_eq: {U32.to_nat(p_next) == Nat.add(U32.to_nat(p_u), 72n) : Nat},
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(prev_u) : Word(64n)},
  +hreg_cur: {Sm.Sem.reg_get(regs, 3n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)},
  +hreg_v: {Sm.Sem.reg_get(regs, 4n+tmp_base) == RcP.nat_word(64n, v_n) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  prev_ok: RcP.DagLevelOk(labs, mem, k, prev_u, RcP.pow2(k), U32.to_nat(cur_u)),
  decomp: RcP.WordDecomp<k, RcP.nat_word(1n+k, v_n), v_n>
) ->
  BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.get{3n+tmp_base},
        Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
      RcP.init_dag_step_stmt(tmp_base)
    }, regs, mem,
    Sm.Bir.Step.cont{
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72)))),
        6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
        4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}) &
  RcP.ValRelPage0(labs,
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    Lo.Lower.w64(p_u), Pg.Program.word(1n+k, RcP.nat_word(1n+k, v_n)), U32.to_nat(p_next)) &
  BSp.BSp.MemAgreeBelow(
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_u)) &
  RcP.MemAgreeAbove(
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_next)):
  match decomp:
    case RcP.WordDecomp.mk{+x, +t, +v_hi, +hw_eq, +evw, +eshr}:
      RcP.init_level_inner_step.go(~on_call, labs, hl_unit, hl_wcon, tmp_base, k, prev_u, cur_u, v_n, p_u, p_next,
        regs, mem, x, t, v_hi, hw_eq, evw, eshr, hp_eq, hp_al, hp_ge520, hp_le, hp_cur, hcur_ge352, hp_next_eq,
        hreg_prev, hreg_cur, hreg_v, rf_ok, rt_ok, prev_ok, RcP.u32_add_72_props(p_u, hp_al, hp_ge520, hp_le))

def RcP.nat_lt_succ_of_le(a: Nat, b: Nat, h: {Cmp.is_le(Nat.cmp(a, b)) == True{} : Bool}) ->
  {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n 0n: Empty.absurd({False{} == True{} : Bool}, LP.LP.ft_empty(h))
    case 2n+_ 0n: Empty.absurd({False{} == True{} : Bool}, LP.LP.ft_empty(h))
    case 1n+p 1n+q: RcP.nat_lt_succ_of_le(p, q, h)

def RcP.nat_le_of_u32(a: U32, b: U32, h: {U32.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      RcP.nat_lt_succ_of_le(Word.to_nat(32n, wa), Word.to_nat(32n, wb),
        Equal.trans(Bool, Cmp.is_le(Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wb))), Cmp.is_le(Word.cmp(32n, wa, wb)), True{},
          Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wb)), Word.cmp(32n, wa, wb),
            Ar.cmp.nat(32n, wa, wb)), h))

def RcP.init_level_inner_regs_other(
  +tmp_base: Nat, rem: Nat, +prev_u: U32, +cur_u: U32, +v_n: Nat,
  +regs: List<&2, Word(64n)>, +r: Nat, +hlt: {Nat.is_lt(r, 4n+tmp_base) == True{} : Bool}
) -> {Sm.Sem.reg_get(RcP.init_level_inner_regs(tmp_base, rem, prev_u, cur_u, v_n, regs), r) == Sm.Sem.reg_get(regs, r) : Word(64n)}:
  match rem:
    case 0n: {==}
    case 1n+q:
      +v_w = RcP.nat_word(64n, v_n)
      +p = Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, v_w, Lo.Lower.w64(72)))
      +r1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p)
      +r2 = Sm.Sem.reg_set(r1, 6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, v_w)))
      +r3 = Sm.Sem.reg_set(r2, 4n+tmp_base, Word.inc(64n, v_w))
      +e1 = Bp.BirP.reg_get_set_other(regs, 5n+tmp_base, r, p)(Bp.BirP.lt_ne(r, 5n+tmp_base, BSp.BSp.nat_lt_trans(r, 4n+tmp_base, 5n+tmp_base, hlt, Bp.BirP.lt_succ_self(4n+tmp_base))))
      +e2 = Bp.BirP.reg_get_set_other(r1, 6n+tmp_base, r, RcP.bit_addr(RcP.w_head(63n, v_w)))(Bp.BirP.lt_ne(r, 6n+tmp_base, BSp.BSp.nat_lt_trans(r, 4n+tmp_base, 6n+tmp_base, hlt, BSp.BSp.nat_lt_plus(1n, 4n+tmp_base))))
      +e3 = Bp.BirP.reg_get_set_other(r2, 4n+tmp_base, r, Word.inc(64n, v_w))(Bp.BirP.lt_ne(r, 4n+tmp_base, hlt))
      Equal.trans(Word(64n), Sm.Sem.reg_get(RcP.init_level_inner_regs(tmp_base, q, prev_u, cur_u, 1n+v_n, r3), r), Sm.Sem.reg_get(r3, r), Sm.Sem.reg_get(regs, r),
        RcP.init_level_inner_regs_other(tmp_base, q, prev_u, cur_u, 1n+v_n, r3, r, hlt),
        Equal.trans(Word(64n), Sm.Sem.reg_get(r3, r), Sm.Sem.reg_get(r2, r), Sm.Sem.reg_get(regs, r), e3,
          Equal.trans(Word(64n), Sm.Sem.reg_get(r2, r), Sm.Sem.reg_get(r1, r), Sm.Sem.reg_get(regs, r), e2, e1)))

def RcP.init_level8_regs_other(
  +tmp_base: Nat, rem: Nat, +v_n: Nat,
  +regs: List<&2, Word(64n)>, +r: Nat, +hlt: {Nat.is_lt(r, 4n+tmp_base) == True{} : Bool}
) -> {Sm.Sem.reg_get(RcP.init_level8_regs(tmp_base, rem, v_n, regs), r) == Sm.Sem.reg_get(regs, r) : Word(64n)}:
  match rem:
    case 0n: {==}
    case 1n+q:
      +v_w = RcP.nat_word(64n, v_n)
      +p = Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, v_w))
      +r1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p)
      +r2 = Sm.Sem.reg_set(r1, 6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, v_w)))
      +r3 = Sm.Sem.reg_set(r2, 4n+tmp_base, Word.inc(64n, v_w))
      +e1 = Bp.BirP.reg_get_set_other(regs, 5n+tmp_base, r, p)(Bp.BirP.lt_ne(r, 5n+tmp_base, BSp.BSp.nat_lt_trans(r, 4n+tmp_base, 5n+tmp_base, hlt, Bp.BirP.lt_succ_self(4n+tmp_base))))
      +e2 = Bp.BirP.reg_get_set_other(r1, 6n+tmp_base, r, RcP.bit_addr(RcP.w_head(63n, v_w)))(Bp.BirP.lt_ne(r, 6n+tmp_base, BSp.BSp.nat_lt_trans(r, 4n+tmp_base, 6n+tmp_base, hlt, BSp.BSp.nat_lt_plus(1n, 4n+tmp_base))))
      +e3 = Bp.BirP.reg_get_set_other(r2, 4n+tmp_base, r, Word.inc(64n, v_w))(Bp.BirP.lt_ne(r, 4n+tmp_base, hlt))
      Equal.trans(Word(64n), Sm.Sem.reg_get(RcP.init_level8_regs(tmp_base, q, 1n+v_n, r3), r), Sm.Sem.reg_get(r3, r), Sm.Sem.reg_get(regs, r),
        RcP.init_level8_regs_other(tmp_base, q, 1n+v_n, r3, r, hlt),
        Equal.trans(Word(64n), Sm.Sem.reg_get(r3, r), Sm.Sem.reg_get(r2, r), Sm.Sem.reg_get(regs, r), e3,
          Equal.trans(Word(64n), Sm.Sem.reg_get(r2, r), Sm.Sem.reg_get(r1, r), Sm.Sem.reg_get(regs, r), e2, e1)))

def RcP.nat_add_zero_r(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, q => 1n+q, Nat.add(p, 0n), p, RcP.nat_add_zero_r(p))

def RcP.nat_add_le_r(a: Nat, +b: Nat) -> {Nat.is_lt(a, 1n+Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: RcP.nat_add_le_r(p, b)

def RcP.init_level_inner_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +k: Nat,
  +prev_u: U32, +cur_u: U32, +r: Nat, +v_n: Nat, +p_u: U32, +p_next: U32, +end_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hpn_le_end: {Nat.is_lt(U32.to_nat(p_next), 1n+U32.to_nat(end_u)) == True{} : Bool},
  +hp_le_pn: {Nat.is_lt(U32.to_nat(p_u), 1n+U32.to_nat(p_next)) == True{} : Bool},
  +hguard_nz: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{1n+tmp_base}}, regs, mem)) == True{} : Bool},
  e_step: BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.get{3n+tmp_base},
        Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
      RcP.init_dag_step_stmt(tmp_base)
    }, regs, mem,
    Sm.Bir.Step.cont{
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72)))),
        6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
        4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}),
  +hble_step: BSp.BSp.MemAgreeBelow(
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_u)),
  habv_step: RcP.MemAgreeAbove(
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_next)),
  rest_out:
    BSp.BSp.ExecTo(~on_call, RcP.init_level_inner_stmt(tmp_base),
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72)))),
        6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
        4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      Sm.Bir.Step.cont{
        RcP.init_level_inner_regs(tmp_base, 1n+r, prev_u, cur_u, v_n, regs),
        RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem)}) &
    RcP.DagLevelOk(labs, RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem), 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) &
    BSp.BSp.MemAgreeBelow(RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      U32.to_nat(p_next)) &
    RcP.MemAgreeAbove(RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      U32.to_nat(end_u))
) ->
  BSp.BSp.ExecTo(~on_call, RcP.init_level_inner_stmt(tmp_base), regs, mem,
    Sm.Bir.Step.cont{
      RcP.init_level_inner_regs(tmp_base, 1n+r, prev_u, cur_u, v_n, regs),
      RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem)}) &
  RcP.DagLevelOk(labs, RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem), 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) &
  BSp.BSp.MemAgreeBelow(RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem), mem, U32.to_nat(p_u)) &
  RcP.MemAgreeAbove(RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem), mem, U32.to_nat(end_u)):
  (e_rest, (ok_final, (hble_rest, habv_rest))) = rest_out
  +v_w = RcP.nat_word(64n, v_n)
  +p_w = Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, v_w, Lo.Lower.w64(72)))
  +r3 = Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, p_w), 6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, v_w))), 4n+tmp_base, Word.inc(64n, v_w))
  +m1 = RcP.imm_wcon_mem(mem, p_w, RcP.bit_addr(RcP.w_head(63n, v_w)), Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, v_w), Lo.Lower.w64(72))))
  +m_fin = RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem)
  +e_all = BSp.BSp.exec_to_while_step(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{1n+tmp_base}},
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.get{3n+tmp_base},
        Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
      RcP.init_dag_step_stmt(tmp_base)
    }, regs, mem, r3, m1,
    Sm.Bir.Step.cont{RcP.init_level_inner_regs(tmp_base, 1n+r, prev_u, cur_u, v_n, regs), m_fin},
    hguard_nz, {==}, e_step, e_rest)
  +hble_fin = BSp.BSp.mem_agree_below_trans(m_fin, m1, mem, U32.to_nat(p_u),
    BSp.BSp.mem_agree_below_weaken(m_fin, m1, U32.to_nat(p_u), U32.to_nat(p_next), hp_le_pn, hble_rest),
    hble_step)
  +habv_fin = Equal.trans(List<&2, Word(8n)>, RcP.mem_drop(U32.to_nat(end_u), m_fin), RcP.mem_drop(U32.to_nat(end_u), m1), RcP.mem_drop(U32.to_nat(end_u), mem),
    habv_rest, RcP.mem_agree_above_weaken(m1, mem, U32.to_nat(p_next), U32.to_nat(end_u), hpn_le_end, habv_step))
  (e_all, (ok_final, (hble_fin, habv_fin)))

def RcP.init_level_inner_sound.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +k: Nat,
  +prev_u: U32, +cur_u: U32, +r: Nat, +v_n: Nat, +p_u: U32, +p_next: U32, +end_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hpn_le_end: {Nat.is_lt(U32.to_nat(p_next), 1n+U32.to_nat(end_u)) == True{} : Bool},
  +hp_le_pn: {Nat.is_lt(U32.to_nat(p_u), 1n+U32.to_nat(p_next)) == True{} : Bool},
  +hguard_nz: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{1n+tmp_base}}, regs, mem)) == True{} : Bool},
  step_res:
    BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
          Ir.Bir.Expr.get{3n+tmp_base},
          Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
        RcP.init_dag_step_stmt(tmp_base)
      }, regs, mem,
      Sm.Bir.Step.cont{
        Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base,
          Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72)))),
          6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
          4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
        RcP.imm_wcon_mem(mem,
          Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
          RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
          Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}) &
    RcP.ValRelPage0(labs,
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      Lo.Lower.w64(p_u), Pg.Program.word(1n+k, RcP.nat_word(1n+k, v_n)), U32.to_nat(p_next)) &
    BSp.BSp.MemAgreeBelow(
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_u)) &
    RcP.MemAgreeAbove(
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_next)),
  rest_fn:
    @+_: BSp.BSp.MemAgreeBelow(
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_u)) ->
    RcP.ValRelPage0(labs,
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      Lo.Lower.w64(p_u), Pg.Program.word(1n+k, RcP.nat_word(1n+k, v_n)), U32.to_nat(p_next)) ->
    BSp.BSp.ExecTo(~on_call, RcP.init_level_inner_stmt(tmp_base),
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72)))),
        6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
        4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      Sm.Bir.Step.cont{
        RcP.init_level_inner_regs(tmp_base, 1n+r, prev_u, cur_u, v_n, regs),
        RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem)}) &
    RcP.DagLevelOk(labs, RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem), 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) &
    BSp.BSp.MemAgreeBelow(RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      U32.to_nat(p_next)) &
    RcP.MemAgreeAbove(RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      U32.to_nat(end_u))
) ->
  BSp.BSp.ExecTo(~on_call, RcP.init_level_inner_stmt(tmp_base), regs, mem,
    Sm.Bir.Step.cont{
      RcP.init_level_inner_regs(tmp_base, 1n+r, prev_u, cur_u, v_n, regs),
      RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem)}) &
  RcP.DagLevelOk(labs, RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem), 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) &
  BSp.BSp.MemAgreeBelow(RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem), mem, U32.to_nat(p_u)) &
  RcP.MemAgreeAbove(RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem), mem, U32.to_nat(end_u)):
  (e_step, (r_new, (+hble_step, habv_step))) = step_res
  RcP.init_level_inner_sound.join(~on_call, labs, tmp_base, k, prev_u, cur_u, r, v_n, p_u, p_next, end_u, regs, mem,
    hpn_le_end, hp_le_pn, hguard_nz, e_step, hble_step, habv_step, rest_fn(hble_step, r_new))

def RcP.init_level_inner_sound.step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +k: Nat, +m: Nat, +e64: {Nat.add(1n+k, m) == 64n : Nat},
  +hk64: {Nat.is_lt(k, 64n) == True{} : Bool},
  +hpow_le: {Nat.is_lt(RcP.pow2(1n+k), RcP.pow2(9n)) == True{} : Bool},
  +prev_u: U32, +cur_u: U32, +r: Nat, +v_n: Nat, +p_u: U32, +end_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hv_lt: {Nat.is_lt(v_n, RcP.pow2(1n+k)) == True{} : Bool},
  +hv1_rem: {Nat.add(1n+v_n, r) == RcP.pow2(1n+k) : Nat},
  +hv_lt9: {Nat.is_lt(v_n, RcP.pow2(9n)) == True{} : Bool},
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))) : Word(64n)},
  +hp_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_u)) == Word.zero(3n) : Word(3n)},
  +hp_ge520: {Nat.is_lt(519n, U32.to_nat(p_u)) == True{} : Bool},
  +hp_cur: {Nat.is_lt(U32.to_nat(cur_u), 1n+U32.to_nat(p_u)) == True{} : Bool},
  +hcur_ge352: {Nat.is_lt(352n, 1n+U32.to_nat(cur_u)) == True{} : Bool},
  +hp_end: {Nat.add(U32.to_nat(p_u), Nat.mul(1n+r, 72n)) == U32.to_nat(end_u) : Nat},
  +hp_le: {U32.is_le(p_u, 65535) == True{} : Bool},
  +hend_le: {U32.is_le(end_u, 65535) == True{} : Bool},
  +hreg_cnt: {Sm.Sem.reg_get(regs, 1n+tmp_base) == RcP.nat_word(64n, RcP.pow2(1n+k)) : Word(64n)},
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(prev_u) : Word(64n)},
  +hreg_cur: {Sm.Sem.reg_get(regs, 3n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)},
  +hreg_v: {Sm.Sem.reg_get(regs, 4n+tmp_base) == RcP.nat_word(64n, v_n) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +prev_ok: RcP.DagLevelOk(labs, mem, k, prev_u, RcP.pow2(k), U32.to_nat(cur_u)),
  +cur_ok: RcP.DagLevelOk(labs, mem, 1n+k, cur_u, v_n, U32.to_nat(p_u)),
  mul_step:
    {Lo.Lower.w64(U32.add(p_u, 72)) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72))) : Word(64n)} &
    {U32.to_nat(U32.add(p_u, 72)) == Nat.add(U32.to_nat(p_u), 72n) : Nat},
  rec:
    @+p_next: U32 -> @+r3: List<&2, Word(64n)> -> @+m1: List<&2, Word(8n)> ->
    {Nat.add(1n+v_n, r) == RcP.pow2(1n+k) : Nat} ->
    {Lo.Lower.w64(p_next) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, 1n+v_n), Lo.Lower.w64(72))) : Word(64n)} ->
    {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_next)) == Word.zero(3n) : Word(3n)} ->
    {Nat.is_lt(519n, U32.to_nat(p_next)) == True{} : Bool} ->
    {Nat.is_lt(U32.to_nat(cur_u), 1n+U32.to_nat(p_next)) == True{} : Bool} ->
    {Nat.is_lt(352n, 1n+U32.to_nat(cur_u)) == True{} : Bool} ->
    {Nat.add(U32.to_nat(p_next), Nat.mul(r, 72n)) == U32.to_nat(end_u) : Nat} ->
    {U32.is_le(end_u, 65535) == True{} : Bool} ->
    {Sm.Sem.reg_get(r3, 1n+tmp_base) == RcP.nat_word(64n, RcP.pow2(1n+k)) : Word(64n)} ->
    {Sm.Sem.reg_get(r3, 2n+tmp_base) == Lo.Lower.w64(prev_u) : Word(64n)} ->
    {Sm.Sem.reg_get(r3, 3n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)} ->
    {Sm.Sem.reg_get(r3, 4n+tmp_base) == RcP.nat_word(64n, 1n+v_n) : Word(64n)} ->
    RcP.ValRelPage0(labs, m1, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n) ->
    RcP.ValRelPage0(labs, m1, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n) ->
    RcP.DagLevelOk(labs, m1, k, prev_u, RcP.pow2(k), U32.to_nat(cur_u)) ->
    RcP.DagLevelOk(labs, m1, 1n+k, cur_u, 1n+v_n, U32.to_nat(p_next)) ->
    BSp.BSp.ExecTo(~on_call, RcP.init_level_inner_stmt(tmp_base), r3, m1,
      Sm.Bir.Step.cont{RcP.init_level_inner_regs(tmp_base, r, prev_u, cur_u, 1n+v_n, r3), RcP.init_level_inner_mem(r, prev_u, cur_u, 1n+v_n, m1)}) &
    RcP.DagLevelOk(labs, RcP.init_level_inner_mem(r, prev_u, cur_u, 1n+v_n, m1), 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) &
    BSp.BSp.MemAgreeBelow(RcP.init_level_inner_mem(r, prev_u, cur_u, 1n+v_n, m1), m1, U32.to_nat(p_next)) &
    RcP.MemAgreeAbove(RcP.init_level_inner_mem(r, prev_u, cur_u, 1n+v_n, m1), m1, U32.to_nat(end_u))
) ->
  BSp.BSp.ExecTo(~on_call, RcP.init_level_inner_stmt(tmp_base), regs, mem,
    Sm.Bir.Step.cont{
      RcP.init_level_inner_regs(tmp_base, 1n+r, prev_u, cur_u, v_n, regs),
      RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem)}) &
  RcP.DagLevelOk(labs, RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem), 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) &
  BSp.BSp.MemAgreeBelow(RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem), mem, U32.to_nat(p_u)) &
  RcP.MemAgreeAbove(RcP.init_level_inner_mem(1n+r, prev_u, cur_u, v_n, mem), mem, U32.to_nat(end_u)):
  (+hp_next_w, +hp_next_eq) = mul_step
  +p_next = U32.add(p_u, 72)
  +hpn_end : {Nat.add(U32.to_nat(p_next), Nat.mul(r, 72n)) == U32.to_nat(end_u) : Nat} =
    Equal.trans(Nat, Nat.add(U32.to_nat(p_next), Nat.mul(r, 72n)),
      Nat.add(U32.to_nat(p_u), Nat.add(72n, Nat.mul(r, 72n))), U32.to_nat(end_u),
      Equal.trans(Nat, Nat.add(U32.to_nat(p_next), Nat.mul(r, 72n)),
        Nat.add(Nat.add(U32.to_nat(p_u), 72n), Nat.mul(r, 72n)),
        Nat.add(U32.to_nat(p_u), Nat.add(72n, Nat.mul(r, 72n))),
        Equal.cong(Nat, Nat, q => Nat.add(q, Nat.mul(r, 72n)), U32.to_nat(p_next), Nat.add(U32.to_nat(p_u), 72n), hp_next_eq),
        BSp.BSp.nat_add_assoc(U32.to_nat(p_u), 72n, Nat.mul(r, 72n))),
      hp_end)
  +hpn_le_end : {Nat.is_lt(U32.to_nat(p_next), 1n+U32.to_nat(end_u)) == True{} : Bool} =
    %hpn_end : {Nat.is_lt(U32.to_nat(p_next), 1n+_) == True{} : Bool}
    RcP.nat_add_le_r(U32.to_nat(p_next), Nat.mul(r, 72n))
  +hp_le_pn : {Nat.is_lt(U32.to_nat(p_u), 1n+U32.to_nat(p_next)) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(p_next), Nat.add(U32.to_nat(p_u), 72n), hp_next_eq) : {Nat.is_lt(U32.to_nat(p_u), 1n+_) == True{} : Bool}
    RcP.nat_add_le_r(U32.to_nat(p_u), 72n)
  +hc72 = RcP.u32_high16_cout(p_u, 72, RcP.u32_le_65535_hi16(p_u, hp_le), {==})
  +hpn_al : {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_next)) == Word.zero(3n) : Word(3n)} =
    %RcP.w64_u32_add(p_u, 72, hc72) : {Sd.Word.low(3n, 61n, _) == Word.zero(3n) : Word(3n)}
    RcP.low3_add_zero(Lo.Lower.w64(p_u), Lo.Lower.w64(72), hp_al, {==})
  +hpn_ge520 : {Nat.is_lt(519n, U32.to_nat(p_next)) == True{} : Bool} =
    BSp.BSp.nat_le_trans(520n, U32.to_nat(p_u), U32.to_nat(p_next), hp_ge520, hp_le_pn)
  +hpn_cur : {Nat.is_lt(U32.to_nat(cur_u), 1n+U32.to_nat(p_next)) == True{} : Bool} =
    BSp.BSp.nat_le_trans(U32.to_nat(cur_u), U32.to_nat(p_u), U32.to_nat(p_next), hp_cur, hp_le_pn)
  +hcmp : {Cmp.is_lt(Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base))) == True{} : Bool} =
    Equal.trans(Bool,
      Cmp.is_lt(Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base))),
      Cmp.is_lt(Word.cmp(64n, RcP.nat_word(64n, v_n), RcP.nat_word(64n, RcP.pow2(1n+k)))), True{},
      (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 4n+tmp_base), RcP.nat_word(64n, v_n), hreg_v) :
        {Cmp.is_lt(Word.cmp(64n, _, Sm.Sem.reg_get(regs, 1n+tmp_base))) == Cmp.is_lt(Word.cmp(64n, RcP.nat_word(64n, v_n), RcP.nat_word(64n, RcP.pow2(1n+k)))) : Bool};
       Equal.cong(Word(64n), Bool, w => Cmp.is_lt(Word.cmp(64n, RcP.nat_word(64n, v_n), w)),
         Sm.Sem.reg_get(regs, 1n+tmp_base), RcP.nat_word(64n, RcP.pow2(1n+k)), hreg_cnt)),
      Equal.trans(Bool,
        Cmp.is_lt(Word.cmp(64n, RcP.nat_word(64n, v_n), RcP.nat_word(64n, RcP.pow2(1n+k)))),
        Cmp.is_lt(Nat.cmp(v_n, RcP.pow2(1n+k))), True{},
        Equal.cong(Cmp, Bool, c => Cmp.is_lt(c),
          Word.cmp(64n, RcP.nat_word(64n, v_n), RcP.nat_word(64n, RcP.pow2(1n+k))),
          Nat.cmp(v_n, RcP.pow2(1n+k)),
          RcP.cmp_w64_nat_lt(v_n, RcP.pow2(1n+k), hv_lt9, hpow_le)),
        hv_lt))
  +hguard_nz : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{1n+tmp_base}}, regs, mem)) == True{} : Bool} =
    %Equal.sym(Bool, Cmp.is_lt(Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base))), True{}, hcmp) :
      {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(_)) == True{} : Bool}
    {==}
  +v_w = RcP.nat_word(64n, v_n)
  +p_w = Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, v_w, Lo.Lower.w64(72)))
  +r1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p_w)
  +r2 = Sm.Sem.reg_set(r1, 6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, v_w)))
  +r3 = Sm.Sem.reg_set(r2, 4n+tmp_base, Word.inc(64n, v_w))
  +m1 = RcP.imm_wcon_mem(mem, p_w, RcP.bit_addr(RcP.w_head(63n, v_w)), Word.add(64n, Lo.Lower.w64(prev_u), Word.mul(64n, Word.shr(64n, v_w), Lo.Lower.w64(72))))
  +hreg_cnt3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, 1n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base), RcP.nat_word(64n, RcP.pow2(1n+k)),
    RcP.init_level_inner_regs_other(tmp_base, 1n, prev_u, cur_u, v_n, regs, 1n+tmp_base, BSp.BSp.nat_lt_plus(2n, 1n+tmp_base)), hreg_cnt)
  +hreg_prev3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, 2n+tmp_base), Sm.Sem.reg_get(regs, 2n+tmp_base), Lo.Lower.w64(prev_u),
    RcP.init_level_inner_regs_other(tmp_base, 1n, prev_u, cur_u, v_n, regs, 2n+tmp_base, BSp.BSp.nat_lt_plus(1n, 2n+tmp_base)), hreg_prev)
  +hreg_cur3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, 3n+tmp_base), Sm.Sem.reg_get(regs, 3n+tmp_base), Lo.Lower.w64(cur_u),
    RcP.init_level_inner_regs_other(tmp_base, 1n, prev_u, cur_u, v_n, regs, 3n+tmp_base, Bp.BirP.lt_succ_self(3n+tmp_base)), hreg_cur)
  +hreg_v3 = Bp.BirP.reg_get_set_same(r2, 4n+tmp_base, Word.inc(64n, v_w))
  +decomp = RcP.nat_word_decomp_step(k, m, e64, v_n, RcP.nat_word(1n+k, v_n), {==}, hv_lt, hk64)
  RcP.init_level_inner_sound.fin(~on_call, labs, tmp_base, k, prev_u, cur_u, r, v_n, p_u, p_next, end_u, regs, mem,
    hpn_le_end, hp_le_pn, hguard_nz,
    RcP.init_level_inner_sound.run_step(~on_call, labs, hl_unit, hl_wcon, tmp_base, k, prev_u, cur_u, v_n, p_u, p_next,
      regs, mem, hp_eq, hp_al, hp_ge520, hp_le, hp_cur, hcur_ge352, hp_next_eq,
      hreg_prev, hreg_cur, hreg_v, rf_ok, rt_ok, prev_ok, decomp),
    +hble_step => r_new =>
      +hble_352 = BSp.BSp.mem_agree_below_weaken(m1, mem, 352n, U32.to_nat(p_u), BSp.BSp.nat_le_trans(352n, U32.to_nat(cur_u), U32.to_nat(p_u), hcur_ge352, hp_cur), hble_step)
      +hble_cur = BSp.BSp.mem_agree_below_weaken(m1, mem, U32.to_nat(cur_u), U32.to_nat(p_u), hp_cur, hble_step)
      +rf1 = RcP.val_rel_page0_frame_below(labs, mem, m1, Pg.Program.bit(False{}), Lo.Lower.w64(256), 352n, hble_352, rf_ok)
      +rt1 = RcP.val_rel_page0_frame_below(labs, mem, m1, Pg.Program.bit(True{}), Lo.Lower.w64(280), 352n, hble_352, rt_ok)
      prev1 = RcP.dag_level_ok_frame_below(labs, mem, m1, k, prev_u, RcP.pow2(k), U32.to_nat(cur_u), hble_cur, prev_ok)
      +cur1 = RcP.init_level_inner_step_cur_ok(labs, mem, m1, k, cur_u, v_n, p_u, p_next,
        hp_eq, hp_le_pn, hble_step, r_new, cur_ok)
      rec(p_next, r3, m1, hv1_rem, hp_next_w, hpn_al, hpn_ge520, hpn_cur, hcur_ge352, hpn_end, hend_le,
        hreg_cnt3, hreg_prev3, hreg_cur3, hreg_v3, rf1, rt1, prev1, cur1))

def RcP.init_level_inner_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +k: Nat, +m: Nat, +e64: {Nat.add(1n+k, m) == 64n : Nat},
  +hk64: {Nat.is_lt(k, 64n) == True{} : Bool},
  +hpow_le: {Nat.is_lt(RcP.pow2(1n+k), RcP.pow2(9n)) == True{} : Bool},
  +prev_u: U32, +cur_u: U32, rem: Nat, +v_n: Nat, +p_u: U32, +end_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hv_rem: {Nat.add(v_n, rem) == RcP.pow2(1n+k) : Nat},
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, RcP.nat_word(64n, v_n), Lo.Lower.w64(72))) : Word(64n)},
  +hp_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_u)) == Word.zero(3n) : Word(3n)},
  +hp_ge520: {Nat.is_lt(519n, U32.to_nat(p_u)) == True{} : Bool},
  +hp_cur: {Nat.is_lt(U32.to_nat(cur_u), 1n+U32.to_nat(p_u)) == True{} : Bool},
  +hcur_ge352: {Nat.is_lt(352n, 1n+U32.to_nat(cur_u)) == True{} : Bool},
  +hp_end: {Nat.add(U32.to_nat(p_u), Nat.mul(rem, 72n)) == U32.to_nat(end_u) : Nat},
  +hend_le: {U32.is_le(end_u, 65535) == True{} : Bool},
  +hreg_cnt: {Sm.Sem.reg_get(regs, 1n+tmp_base) == RcP.nat_word(64n, RcP.pow2(1n+k)) : Word(64n)},
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(prev_u) : Word(64n)},
  +hreg_cur: {Sm.Sem.reg_get(regs, 3n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)},
  +hreg_v: {Sm.Sem.reg_get(regs, 4n+tmp_base) == RcP.nat_word(64n, v_n) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  prev_ok: RcP.DagLevelOk(labs, mem, k, prev_u, RcP.pow2(k), U32.to_nat(cur_u)),
  cur_ok: RcP.DagLevelOk(labs, mem, 1n+k, cur_u, v_n, U32.to_nat(p_u))
) ->
  BSp.BSp.ExecTo(~on_call, RcP.init_level_inner_stmt(tmp_base), regs, mem,
    Sm.Bir.Step.cont{
      RcP.init_level_inner_regs(tmp_base, rem, prev_u, cur_u, v_n, regs),
      RcP.init_level_inner_mem(rem, prev_u, cur_u, v_n, mem)}) &
  RcP.DagLevelOk(labs, RcP.init_level_inner_mem(rem, prev_u, cur_u, v_n, mem), 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) &
  BSp.BSp.MemAgreeBelow(RcP.init_level_inner_mem(rem, prev_u, cur_u, v_n, mem), mem, U32.to_nat(p_u)) &
  RcP.MemAgreeAbove(RcP.init_level_inner_mem(rem, prev_u, cur_u, v_n, mem), mem, U32.to_nat(end_u)):
  match rem:
    case 0n:
      +ev_eq : {v_n == RcP.pow2(1n+k) : Nat} =
        Equal.trans(Nat, v_n, Nat.add(v_n, 0n), RcP.pow2(1n+k), Equal.sym(Nat, Nat.add(v_n, 0n), v_n, RcP.nat_add_zero_r(v_n)), hv_rem)
      +ep_end_eq : {U32.to_nat(p_u) == U32.to_nat(end_u) : Nat} =
        Equal.trans(Nat, U32.to_nat(p_u), Nat.add(U32.to_nat(p_u), 0n), U32.to_nat(end_u),
          Equal.sym(Nat, Nat.add(U32.to_nat(p_u), 0n), U32.to_nat(p_u), RcP.nat_add_zero_r(U32.to_nat(p_u))), hp_end)
      +hcmp : {Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base)) == EQ{} : Cmp} =
        Equal.trans(Cmp, Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base)),
          Word.cmp(64n, RcP.nat_word(64n, RcP.pow2(1n+k)), RcP.nat_word(64n, RcP.pow2(1n+k))), EQ{},
          (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 4n+tmp_base), RcP.nat_word(64n, RcP.pow2(1n+k)),
             Equal.trans(Word(64n), Sm.Sem.reg_get(regs, 4n+tmp_base), RcP.nat_word(64n, v_n), RcP.nat_word(64n, RcP.pow2(1n+k)),
               hreg_v, Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n), v_n, RcP.pow2(1n+k), ev_eq))) :
             {Word.cmp(64n, _, Sm.Sem.reg_get(regs, 1n+tmp_base)) == Word.cmp(64n, RcP.nat_word(64n, RcP.pow2(1n+k)), RcP.nat_word(64n, RcP.pow2(1n+k))) : Cmp};
           Equal.cong(Word(64n), Cmp, w => Word.cmp(64n, RcP.nat_word(64n, RcP.pow2(1n+k)), w),
             Sm.Sem.reg_get(regs, 1n+tmp_base), RcP.nat_word(64n, RcP.pow2(1n+k)), hreg_cnt)),
          LP.LP.word_cmp_refl(64n, RcP.nat_word(64n, RcP.pow2(1n+k))))
      +hguard_z : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{1n+tmp_base}}, regs, mem)) == False{} : Bool} =
        %Equal.sym(Cmp, Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base)), EQ{}, hcmp) :
          {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(_))) == False{} : Bool}
        {==}
      +e_done = BSp.BSp.exec_to_while_done(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.get{1n+tmp_base}},
        Ir.Bir.Stmt.seq{
          Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
            Ir.Bir.Expr.get{3n+tmp_base},
            Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
          RcP.init_dag_step_stmt(tmp_base)
        }, regs, mem, hguard_z)
      ok_done : RcP.DagLevelOk(labs, mem, 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) =
        %ev_eq : RcP.DagLevelOk(labs, mem, 1n+k, cur_u, _, U32.to_nat(end_u))
        %ep_end_eq : RcP.DagLevelOk(labs, mem, 1n+k, cur_u, v_n, _)
        cur_ok
      (e_done, (ok_done, (BSp.BSp.mem_agree_below_refl(mem, U32.to_nat(p_u)), {==})))
    case 1n+(+r):
      +hv_lt : {Nat.is_lt(v_n, RcP.pow2(1n+k)) == True{} : Bool} =
        %hv_rem : {Nat.is_lt(v_n, _) == True{} : Bool}
        RcP.nat_add_pos_lt(v_n, r)
      +hv1_rem : {Nat.add(1n+v_n, r) == RcP.pow2(1n+k) : Nat} =
        Equal.trans(Nat, Nat.add(1n+v_n, r), Nat.add(v_n, 1n+r), RcP.pow2(1n+k),
          Equal.sym(Nat, Nat.add(v_n, 1n+r), 1n+Nat.add(v_n, r), LP.LP.nat_add_succ_r(v_n, r)), hv_rem)
      +hv1_lt9 : {Nat.is_lt(1n+v_n, RcP.pow2(9n)) == True{} : Bool} =
        BSp.BSp.nat_le_trans(1n+v_n, RcP.pow2(1n+k), 511n,
          (%hv1_rem : {Nat.is_lt(1n+v_n, 1n+_) == True{} : Bool}; RcP.nat_add_le_r(1n+v_n, r)), hpow_le)
      +hv_lt9 : {Nat.is_lt(v_n, RcP.pow2(9n)) == True{} : Bool} =
        BSp.BSp.nat_lt_trans(v_n, 1n+v_n, RcP.pow2(9n), Bp.BirP.lt_succ_self(v_n), hv1_lt9)
      +hp_le_end : {Nat.is_lt(U32.to_nat(p_u), 1n+U32.to_nat(end_u)) == True{} : Bool} =
        %hp_end : {Nat.is_lt(U32.to_nat(p_u), 1n+_) == True{} : Bool}
        RcP.nat_add_le_r(U32.to_nat(p_u), Nat.mul(1n+r, 72n))
      +hp_le : {U32.is_le(p_u, 65535) == True{} : Bool} =
        RcP.u32_le_of_nat_lt(p_u, 65535, BSp.BSp.nat_le_trans(U32.to_nat(p_u), U32.to_nat(end_u), U32.to_nat(65535), hp_le_end,
          RcP.nat_le_of_u32(end_u, 65535, hend_le)))
      RcP.init_level_inner_sound.step(~on_call, labs, hl_unit, hl_wcon, tmp_base, k, m, e64, hk64, hpow_le,
        prev_u, cur_u, r, v_n, p_u, end_u, regs, mem,
        hv_lt, hv1_rem, hv_lt9, hp_eq, hp_al, hp_ge520, hp_cur, hcur_ge352, hp_end, hp_le, hend_le,
        hreg_cnt, hreg_prev, hreg_cur, hreg_v, rf_ok, rt_ok, prev_ok, cur_ok,
        RcP.mul72_step_w64(cur_u, v_n, p_u, hv1_lt9, hp_eq, hp_le),
        p_next => r3 => m1 => hv1r => hp1w => hp1al => hp1ge => hp1c => hcge => hp1e => hele => hrc => hrp => hrcu => hrv => rf1 => rt1 => pr1 => cu1 =>
          RcP.init_level_inner_sound(~on_call, labs, hl_unit, hl_wcon, tmp_base, k, m, e64, hk64, hpow_le,
            prev_u, cur_u, r, 1n+v_n, p_next, end_u, r3, m1,
            hv1r, hp1w, hp1al, hp1ge, hp1c, hcge, hp1e, hele,
            hrc, hrp, hrcu, hrv, rf1, rt1, pr1, cu1))


# --- Section 5E: Outer `init_levels_1_7`, `init_level_8`, and Full `Rc.emit_init_word_dag` ---

def RcP.u32_to_nat_add_eq(+a: U32, +b: U32, +c: U32,
  ha: {U32.is_le(a, 65535) == True{} : Bool},
  hb: {U32.is_le(b, 65535) == True{} : Bool},
  hsum: {U32.add(a, b) == c : U32}
) -> {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat}:
  +hc = RcP.u32_high16_cout(a, b, RcP.u32_le_65535_hi16(a, ha), RcP.u32_le_65535_hi16(b, hb))
  Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(U32.add(a, b)), U32.to_nat(c),
    Equal.sym(Nat, U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), RcP.u32_add_to_nat(a, b, hc)),
    Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(a, b), c, hsum))

def RcP.nat_mul_double_add(n: Nat, +c: Nat) -> {Nat.mul(Nat.double(n), c) == Nat.add(Nat.mul(n, c), Nat.mul(n, c)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+(+p):
      +ih = RcP.nat_mul_double_add(p, c)
      +h1 : {Nat.add(c, Nat.add(c, Nat.mul(Nat.double(p), c))) == Nat.add(c, Nat.add(c, Nat.add(Nat.mul(p, c), Nat.mul(p, c)))) : Nat} =
        Equal.cong(Nat, Nat, x => Nat.add(c, Nat.add(c, x)), Nat.mul(Nat.double(p), c), Nat.add(Nat.mul(p, c), Nat.mul(p, c)), ih)
      +h2 : {Nat.add(c, Nat.add(Nat.mul(p, c), Nat.mul(p, c))) == Nat.add(Nat.mul(p, c), Nat.add(c, Nat.mul(p, c))) : Nat} =
        Equal.trans(Nat,
          Nat.add(c, Nat.add(Nat.mul(p, c), Nat.mul(p, c))),
          Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(p, c)),
          Nat.add(Nat.mul(p, c), Nat.add(c, Nat.mul(p, c))),
          Equal.sym(Nat, Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(p, c)), Nat.add(c, Nat.add(Nat.mul(p, c), Nat.mul(p, c))),
            BSp.BSp.nat_add_assoc(c, Nat.mul(p, c), Nat.mul(p, c))),
          BSp.BSp.nat_add_comm(Nat.add(c, Nat.mul(p, c)), Nat.mul(p, c)))
      Equal.trans(Nat, Nat.add(c, Nat.add(c, Nat.mul(Nat.double(p), c))),
        Nat.add(c, Nat.add(Nat.mul(p, c), Nat.add(c, Nat.mul(p, c)))),
        Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.add(c, Nat.mul(p, c))),
        Equal.trans(Nat, Nat.add(c, Nat.add(c, Nat.mul(Nat.double(p), c))),
          Nat.add(c, Nat.add(c, Nat.add(Nat.mul(p, c), Nat.mul(p, c)))),
          Nat.add(c, Nat.add(Nat.mul(p, c), Nat.add(c, Nat.mul(p, c)))),
          h1, Equal.cong(Nat, Nat, x => Nat.add(c, x), Nat.add(c, Nat.add(Nat.mul(p, c), Nat.mul(p, c))), Nat.add(Nat.mul(p, c), Nat.add(c, Nat.mul(p, c))), h2)),
        Equal.sym(Nat, Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.add(c, Nat.mul(p, c))),
          Nat.add(c, Nat.add(Nat.mul(p, c), Nat.add(c, Nat.mul(p, c)))),
          BSp.BSp.nat_add_assoc(c, Nat.mul(p, c), Nat.add(c, Nat.mul(p, c)))))

def RcP.mul_pow2_u32_step(+k: Nat, +c: Nat, +u: U32, +u2: U32,
  +hu: {Nat.mul(RcP.pow2(k), c) == U32.to_nat(u) : Nat},
  +hu_le: {U32.is_le(u, 65535) == True{} : Bool},
  hsum: {U32.add(u, u) == u2 : U32}
) -> {Nat.mul(RcP.pow2(1n+k), c) == U32.to_nat(u2) : Nat}:
  Equal.trans(Nat, Nat.mul(Nat.double(RcP.pow2(k)), c),
    Nat.add(Nat.mul(RcP.pow2(k), c), Nat.mul(RcP.pow2(k), c)), U32.to_nat(u2),
    RcP.nat_mul_double_add(RcP.pow2(k), c),
    Equal.trans(Nat, Nat.add(Nat.mul(RcP.pow2(k), c), Nat.mul(RcP.pow2(k), c)),
      Nat.add(U32.to_nat(u), U32.to_nat(u)), U32.to_nat(u2),
      (%Equal.sym(Nat, Nat.mul(RcP.pow2(k), c), U32.to_nat(u), hu) :
        {Nat.add(_, Nat.mul(RcP.pow2(k), c)) == Nat.add(U32.to_nat(u), U32.to_nat(u)) : Nat};
       Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(u), x), Nat.mul(RcP.pow2(k), c), U32.to_nat(u), hu)),
      RcP.u32_to_nat_add_eq(u, u, u2, hu_le, hu_le, hsum)))

def RcP.mul72_p1() -> {Nat.mul(RcP.pow2(1n), 72n) == U32.to_nat(144) : Nat}: {==}
def RcP.mul72_p2() -> {Nat.mul(RcP.pow2(2n), 72n) == U32.to_nat(288) : Nat}:
  RcP.mul_pow2_u32_step(1n, 72n, 144, 288, RcP.mul72_p1(), {==}, {==})
def RcP.mul72_p3() -> {Nat.mul(RcP.pow2(3n), 72n) == U32.to_nat(576) : Nat}:
  RcP.mul_pow2_u32_step(2n, 72n, 288, 576, RcP.mul72_p2(), {==}, {==})
def RcP.mul72_p4() -> {Nat.mul(RcP.pow2(4n), 72n) == U32.to_nat(1152) : Nat}:
  RcP.mul_pow2_u32_step(3n, 72n, 576, 1152, RcP.mul72_p3(), {==}, {==})
def RcP.mul72_p5() -> {Nat.mul(RcP.pow2(5n), 72n) == U32.to_nat(2304) : Nat}:
  RcP.mul_pow2_u32_step(4n, 72n, 1152, 2304, RcP.mul72_p4(), {==}, {==})
def RcP.mul72_p6() -> {Nat.mul(RcP.pow2(6n), 72n) == U32.to_nat(4608) : Nat}:
  RcP.mul_pow2_u32_step(5n, 72n, 2304, 4608, RcP.mul72_p5(), {==}, {==})
def RcP.mul72_p7() -> {Nat.mul(RcP.pow2(7n), 72n) == U32.to_nat(9216) : Nat}:
  RcP.mul_pow2_u32_step(6n, 72n, 4608, 9216, RcP.mul72_p6(), {==}, {==})

def RcP.mul128_p0() -> {Nat.mul(RcP.pow2(0n), 128n) == U32.to_nat(128) : Nat}: {==}
def RcP.mul128_p1() -> {Nat.mul(RcP.pow2(1n), 128n) == U32.to_nat(256) : Nat}:
  RcP.mul_pow2_u32_step(0n, 128n, 128, 256, RcP.mul128_p0(), {==}, {==})
def RcP.mul128_p2() -> {Nat.mul(RcP.pow2(2n), 128n) == U32.to_nat(512) : Nat}:
  RcP.mul_pow2_u32_step(1n, 128n, 256, 512, RcP.mul128_p1(), {==}, {==})
def RcP.mul128_p3() -> {Nat.mul(RcP.pow2(3n), 128n) == U32.to_nat(1024) : Nat}:
  RcP.mul_pow2_u32_step(2n, 128n, 512, 1024, RcP.mul128_p2(), {==}, {==})
def RcP.mul128_p4() -> {Nat.mul(RcP.pow2(4n), 128n) == U32.to_nat(2048) : Nat}:
  RcP.mul_pow2_u32_step(3n, 128n, 1024, 2048, RcP.mul128_p3(), {==}, {==})
def RcP.mul128_p5() -> {Nat.mul(RcP.pow2(5n), 128n) == U32.to_nat(4096) : Nat}:
  RcP.mul_pow2_u32_step(4n, 128n, 2048, 4096, RcP.mul128_p4(), {==}, {==})
def RcP.mul128_p6() -> {Nat.mul(RcP.pow2(6n), 128n) == U32.to_nat(8192) : Nat}:
  RcP.mul_pow2_u32_step(5n, 128n, 4096, 8192, RcP.mul128_p5(), {==}, {==})
def RcP.mul128_p7() -> {Nat.mul(RcP.pow2(7n), 128n) == U32.to_nat(16384) : Nat}:
  RcP.mul_pow2_u32_step(6n, 128n, 8192, 16384, RcP.mul128_p6(), {==}, {==})
def RcP.mul128_p8() -> {Nat.mul(RcP.pow2(8n), 128n) == U32.to_nat(32768) : Nat}:
  RcP.mul_pow2_u32_step(7n, 128n, 16384, 32768, RcP.mul128_p7(), {==}, {==})

def RcP.nat_lt_of_u32_lt(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.trans(Bool, Cmp.is_lt(Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wb))), Cmp.is_lt(Word.cmp(32n, wa, wb)), True{},
        Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wb)), Word.cmp(32n, wa, wb),
          Ar.cmp.nat(32n, wa, wb)), h)

def RcP.init_level_outer_body(+tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
    RcP.init_level_inner_stmt(tmp_base),
    Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.get{3n+tmp_base}},
    Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
      Ir.Bir.Expr.get{3n+tmp_base},
      Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}},
    Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
  ])

def RcP.init_level_outer_regs(
  +tmp_base: Nat, +k: Nat, +prev_u: U32, +cur_u: U32, +end_u: U32, +cnt_u: U32, +lvl_u: U32,
  +regs: List<&2, Word(64n)>
) -> List<&2, Word(64n)>:
  +r0 = Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n))
  +r1 = RcP.init_level_inner_regs(tmp_base, RcP.pow2(1n+k), prev_u, cur_u, 0n, r0)
  +r2 = Sm.Sem.reg_set(r1, 2n+tmp_base, Lo.Lower.w64(cur_u))
  +r3 = Sm.Sem.reg_set(r2, 3n+tmp_base, Lo.Lower.w64(end_u))
  +r4 = Sm.Sem.reg_set(r3, 1n+tmp_base, Word.shl(64n, Lo.Lower.w64(cnt_u)))
  Sm.Sem.reg_set(r4, tmp_base, Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1)))

def RcP.init_level_outer_regs_lt(
  +tmp_base: Nat, +k: Nat, +prev_u: U32, +cur_u: U32, +end_u: U32, +cnt_u: U32, +lvl_u: U32,
  +regs: List<&2, Word(64n)>, +r: Nat, +hlt: {Nat.is_lt(r, tmp_base) == True{} : Bool}
) -> {Sm.Sem.reg_get(RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs), r) == Sm.Sem.reg_get(regs, r) : Word(64n)}:
  +r0 = Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n))
  +r1 = RcP.init_level_inner_regs(tmp_base, RcP.pow2(1n+k), prev_u, cur_u, 0n, r0)
  +r2 = Sm.Sem.reg_set(r1, 2n+tmp_base, Lo.Lower.w64(cur_u))
  +r3 = Sm.Sem.reg_set(r2, 3n+tmp_base, Lo.Lower.w64(end_u))
  +r4 = Sm.Sem.reg_set(r3, 1n+tmp_base, Word.shl(64n, Lo.Lower.w64(cnt_u)))
  +h0 = Bp.BirP.lt_ne(r, tmp_base, hlt)
  +h1 = Bp.BirP.lt_ne(r, 1n+tmp_base, BSp.BSp.nat_lt_trans(r, tmp_base, 1n+tmp_base, hlt, Bp.BirP.lt_succ_self(tmp_base)))
  +h2 = Bp.BirP.lt_ne(r, 2n+tmp_base, BSp.BSp.nat_lt_trans(r, tmp_base, 2n+tmp_base, hlt, BSp.BSp.nat_lt_plus(1n, tmp_base)))
  +h3 = Bp.BirP.lt_ne(r, 3n+tmp_base, BSp.BSp.nat_lt_trans(r, tmp_base, 3n+tmp_base, hlt, BSp.BSp.nat_lt_plus(2n, tmp_base)))
  +h4_lt = BSp.BSp.nat_lt_trans(r, tmp_base, 4n+tmp_base, hlt, BSp.BSp.nat_lt_plus(3n, tmp_base))
  +h4 = Bp.BirP.lt_ne(r, 4n+tmp_base, h4_lt)
  Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(r4, tmp_base, Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1))), r), Sm.Sem.reg_get(r4, r), Sm.Sem.reg_get(regs, r),
    Bp.BirP.reg_get_set_other(r4, tmp_base, r, Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1)))(h0),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r4, r), Sm.Sem.reg_get(r3, r), Sm.Sem.reg_get(regs, r),
      Bp.BirP.reg_get_set_other(r3, 1n+tmp_base, r, Word.shl(64n, Lo.Lower.w64(cnt_u)))(h1),
      Equal.trans(Word(64n), Sm.Sem.reg_get(r3, r), Sm.Sem.reg_get(r2, r), Sm.Sem.reg_get(regs, r),
        Bp.BirP.reg_get_set_other(r2, 3n+tmp_base, r, Lo.Lower.w64(end_u))(h3),
        Equal.trans(Word(64n), Sm.Sem.reg_get(r2, r), Sm.Sem.reg_get(r1, r), Sm.Sem.reg_get(regs, r),
          Bp.BirP.reg_get_set_other(r1, 2n+tmp_base, r, Lo.Lower.w64(cur_u))(h2),
          Equal.trans(Word(64n), Sm.Sem.reg_get(r1, r), Sm.Sem.reg_get(r0, r), Sm.Sem.reg_get(regs, r),
            RcP.init_level_inner_regs_other(tmp_base, RcP.pow2(1n+k), prev_u, cur_u, 0n, r0, r, h4_lt),
            Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, r, Word.zero(64n))(h4))))))

def RcP.nat_is_eq_comm(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: RcP.nat_is_eq_comm(p, q)

def RcP.lt_ne_sym(+a: Nat, +b: Nat, hlt: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(b, a), False{}, RcP.nat_is_eq_comm(a, b), Bp.BirP.lt_ne(a, b, hlt))

def RcP.init_level_outer_step.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +k: Nat,
  +prev_u: U32, +cur_u: U32, +end_u: U32, +cnt_u: U32, +lvl_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hreg_lvl: {Sm.Sem.reg_get(regs, tmp_base) == Lo.Lower.w64(lvl_u) : Word(64n)},
  +hreg_cnt: {Sm.Sem.reg_get(regs, 1n+tmp_base) == Lo.Lower.w64(cnt_u) : Word(64n)},
  +hreg_cur: {Sm.Sem.reg_get(regs, 3n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)},
  +hcur_end_w: {Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, Lo.Lower.w64(cnt_u), Lo.Lower.w64(72))) == Lo.Lower.w64(end_u) : Word(64n)},
  inner_out:
    BSp.BSp.ExecTo(~on_call, RcP.init_level_inner_stmt(tmp_base),
      Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n)), mem,
      Sm.Bir.Step.cont{
        RcP.init_level_inner_regs(tmp_base, RcP.pow2(1n+k), prev_u, cur_u, 0n, Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n))),
        RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem)}) &
    RcP.DagLevelOk(labs, RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem), 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) &
    BSp.BSp.MemAgreeBelow(RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem), mem, U32.to_nat(cur_u)) &
    RcP.MemAgreeAbove(RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem), mem, U32.to_nat(end_u))
) ->
  BSp.BSp.ExecTo(~on_call, RcP.init_level_outer_body(tmp_base), regs, mem,
    Sm.Bir.Step.cont{
      RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs),
      RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem)}) &
  RcP.DagLevelOk(labs, RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem), 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) &
  BSp.BSp.MemAgreeBelow(RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem), mem, U32.to_nat(cur_u)) &
  RcP.MemAgreeAbove(RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem), mem, U32.to_nat(end_u)):
  (e_in, (ok_cur, (hble, habv))) = inner_out
  +r0 = Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n))
  +r1 = RcP.init_level_inner_regs(tmp_base, RcP.pow2(1n+k), prev_u, cur_u, 0n, r0)
  +m1 = RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem)
  +r2 = Sm.Sem.reg_set(r1, 2n+tmp_base, Lo.Lower.w64(cur_u))
  +r3 = Sm.Sem.reg_set(r2, 3n+tmp_base, Lo.Lower.w64(end_u))
  +r4 = Sm.Sem.reg_set(r3, 1n+tmp_base, Word.shl(64n, Lo.Lower.w64(cnt_u)))
  +r5 = Sm.Sem.reg_set(r4, tmp_base, Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1)))
  +hlvl1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, tmp_base), Sm.Sem.reg_get(r0, tmp_base), Lo.Lower.w64(lvl_u),
    RcP.init_level_inner_regs_other(tmp_base, RcP.pow2(1n+k), prev_u, cur_u, 0n, r0, tmp_base, BSp.BSp.nat_lt_plus(3n, tmp_base)),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r0, tmp_base), Sm.Sem.reg_get(regs, tmp_base), Lo.Lower.w64(lvl_u),
      Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(tmp_base, 4n+tmp_base, BSp.BSp.nat_lt_plus(3n, tmp_base))), hreg_lvl))
  +hcnt1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, 1n+tmp_base), Sm.Sem.reg_get(r0, 1n+tmp_base), Lo.Lower.w64(cnt_u),
    RcP.init_level_inner_regs_other(tmp_base, RcP.pow2(1n+k), prev_u, cur_u, 0n, r0, 1n+tmp_base, BSp.BSp.nat_lt_plus(2n, 1n+tmp_base)),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r0, 1n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base), Lo.Lower.w64(cnt_u),
      Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, 1n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(1n+tmp_base, 4n+tmp_base, BSp.BSp.nat_lt_plus(2n, 1n+tmp_base))), hreg_cnt))
  +hcur1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, 3n+tmp_base), Sm.Sem.reg_get(r0, 3n+tmp_base), Lo.Lower.w64(cur_u),
    RcP.init_level_inner_regs_other(tmp_base, RcP.pow2(1n+k), prev_u, cur_u, 0n, r0, 3n+tmp_base, Bp.BirP.lt_succ_self(3n+tmp_base)),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r0, 3n+tmp_base), Sm.Sem.reg_get(regs, 3n+tmp_base), Lo.Lower.w64(cur_u),
      Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, 3n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(3n+tmp_base, 4n+tmp_base, Bp.BirP.lt_succ_self(3n+tmp_base))), hreg_cur))
  +e_setv = BSp.BSp.exec_to_set(~on_call, 4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, regs, mem)
  +s_p = {Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.get{3n+tmp_base}} : Ir.Bir.Stmt}
  +e_p = {(%hcur1 : BSp.BSp.ExecTo(~on_call, s_p, r1, m1, Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, 2n+tmp_base, _), m1});
    BSp.BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.get{3n+tmp_base}, r1, m1)) :
    BSp.BSp.ExecTo(~on_call, s_p, r1, m1, Sm.Bir.Step.cont{r2, m1})}
  +hcur2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, 3n+tmp_base), Sm.Sem.reg_get(r1, 3n+tmp_base), Lo.Lower.w64(cur_u),
    Bp.BirP.reg_get_set_other(r1, 2n+tmp_base, 3n+tmp_base, Lo.Lower.w64(cur_u))(RcP.lt_ne_sym(2n+tmp_base, 3n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base))), hcur1)
  +hcnt2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, 1n+tmp_base), Sm.Sem.reg_get(r1, 1n+tmp_base), Lo.Lower.w64(cnt_u),
    Bp.BirP.reg_get_set_other(r1, 2n+tmp_base, 1n+tmp_base, Lo.Lower.w64(cur_u))(Bp.BirP.lt_ne(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base))), hcnt1)
  +hlvl2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, tmp_base), Sm.Sem.reg_get(r1, tmp_base), Lo.Lower.w64(lvl_u),
    Bp.BirP.reg_get_set_other(r1, 2n+tmp_base, tmp_base, Lo.Lower.w64(cur_u))(Bp.BirP.lt_ne(tmp_base, 2n+tmp_base, BSp.BSp.nat_lt_plus(1n, tmp_base))), hlvl1)
  +ecur_ev : {Word.add(64n, Sm.Sem.reg_get(r2, 3n+tmp_base), Word.mul(64n, Sm.Sem.reg_get(r2, 1n+tmp_base), Lo.Lower.w64(72))) == Lo.Lower.w64(end_u) : Word(64n)} =
    Equal.trans(Word(64n),
      Word.add(64n, Sm.Sem.reg_get(r2, 3n+tmp_base), Word.mul(64n, Sm.Sem.reg_get(r2, 1n+tmp_base), Lo.Lower.w64(72))),
      Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, Lo.Lower.w64(cnt_u), Lo.Lower.w64(72))), Lo.Lower.w64(end_u),
      (%Equal.sym(Word(64n), Sm.Sem.reg_get(r2, 3n+tmp_base), Lo.Lower.w64(cur_u), hcur2) :
        {Word.add(64n, _, Word.mul(64n, Sm.Sem.reg_get(r2, 1n+tmp_base), Lo.Lower.w64(72))) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, Lo.Lower.w64(cnt_u), Lo.Lower.w64(72))) : Word(64n)};
       Equal.cong(Word(64n), Word(64n), w => Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, w, Lo.Lower.w64(72))), Sm.Sem.reg_get(r2, 1n+tmp_base), Lo.Lower.w64(cnt_u), hcnt2)),
      hcur_end_w)
  +s_cur = {Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
    Ir.Bir.Expr.get{3n+tmp_base},
    Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}} : Ir.Bir.Stmt}
  +e_cur = {(%ecur_ev : BSp.BSp.ExecTo(~on_call, s_cur, r2, m1, Sm.Bir.Step.cont{Sm.Sem.reg_set(r2, 3n+tmp_base, _), m1});
    BSp.BSp.exec_to_set(~on_call, 3n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
      Ir.Bir.Expr.get{3n+tmp_base},
      Ir.Bir.Expr.op{Ir.Bir.Op.mul{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(72)}}}, r2, m1)) :
    BSp.BSp.ExecTo(~on_call, s_cur, r2, m1, Sm.Bir.Step.cont{r3, m1})}
  +hcnt3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, 1n+tmp_base), Sm.Sem.reg_get(r2, 1n+tmp_base), Lo.Lower.w64(cnt_u),
    Bp.BirP.reg_get_set_other(r2, 3n+tmp_base, 1n+tmp_base, Lo.Lower.w64(end_u))(Bp.BirP.lt_ne(1n+tmp_base, 3n+tmp_base, BSp.BSp.nat_lt_plus(1n, 1n+tmp_base))), hcnt2)
  +hlvl3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, tmp_base), Sm.Sem.reg_get(r2, tmp_base), Lo.Lower.w64(lvl_u),
    Bp.BirP.reg_get_set_other(r2, 3n+tmp_base, tmp_base, Lo.Lower.w64(end_u))(Bp.BirP.lt_ne(tmp_base, 3n+tmp_base, BSp.BSp.nat_lt_plus(2n, tmp_base))), hlvl2)
  +s_cnt = {Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
  +ecnt_ev : {Sm.Sem.shl_n(1n, Sm.Sem.reg_get(r3, 1n+tmp_base)) == Word.shl(64n, Lo.Lower.w64(cnt_u)) : Word(64n)} =
    Equal.cong(Word(64n), Word(64n), w => Word.shl(64n, w), Sm.Sem.reg_get(r3, 1n+tmp_base), Lo.Lower.w64(cnt_u), hcnt3)
  +e_cnt = {(%ecnt_ev : BSp.BSp.ExecTo(~on_call, s_cnt, r3, m1, Sm.Bir.Step.cont{Sm.Sem.reg_set(r3, 1n+tmp_base, _), m1});
    BSp.BSp.exec_to_set(~on_call, 1n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, r3, m1)) :
    BSp.BSp.ExecTo(~on_call, s_cnt, r3, m1, Sm.Bir.Step.cont{r4, m1})}
  +hlvl4 = Equal.trans(Word(64n), Sm.Sem.reg_get(r4, tmp_base), Sm.Sem.reg_get(r3, tmp_base), Lo.Lower.w64(lvl_u),
    Bp.BirP.reg_get_set_other(r3, 1n+tmp_base, tmp_base, Word.shl(64n, Lo.Lower.w64(cnt_u)))(Bp.BirP.lt_ne(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base))), hlvl3)
  +s_lvl = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
  +elvl_ev : {Word.add(64n, Sm.Sem.reg_get(r4, tmp_base), Lo.Lower.w64(1)) == Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1)) : Word(64n)} =
    Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(1)), Sm.Sem.reg_get(r4, tmp_base), Lo.Lower.w64(lvl_u), hlvl4)
  +e_lvl = {(%elvl_ev : BSp.BSp.ExecTo(~on_call, s_lvl, r4, m1, Sm.Bir.Step.cont{Sm.Sem.reg_set(r4, tmp_base, _), m1});
    BSp.BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, r4, m1)) :
    BSp.BSp.ExecTo(~on_call, s_lvl, r4, m1, Sm.Bir.Step.cont{r5, m1})}
  +e_tail = BSp.BSp.exec_to_seq(~on_call, s_p, Ir.Bir.Stmt.seq{s_cur, Ir.Bir.Stmt.seq{s_cnt, s_lvl}}, r1, m1, r2, m1, Sm.Bir.Step.cont{r5, m1}, {==}, e_p,
    BSp.BSp.exec_to_seq(~on_call, s_cur, Ir.Bir.Stmt.seq{s_cnt, s_lvl}, r2, m1, r3, m1, Sm.Bir.Step.cont{r5, m1}, {==}, e_cur,
      BSp.BSp.exec_to_seq(~on_call, s_cnt, s_lvl, r3, m1, r4, m1, Sm.Bir.Step.cont{r5, m1}, {==}, e_cnt, e_lvl)))
  +e_all = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.seq{RcP.init_level_inner_stmt(tmp_base), Ir.Bir.Stmt.seq{s_p, Ir.Bir.Stmt.seq{s_cur, Ir.Bir.Stmt.seq{s_cnt, s_lvl}}}},
    regs, mem, r0, mem, Sm.Bir.Step.cont{r5, m1}, {==}, e_setv,
    BSp.BSp.exec_to_seq(~on_call, RcP.init_level_inner_stmt(tmp_base), Ir.Bir.Stmt.seq{s_p, Ir.Bir.Stmt.seq{s_cur, Ir.Bir.Stmt.seq{s_cnt, s_lvl}}},
      r0, mem, r1, m1, Sm.Bir.Step.cont{r5, m1}, {==}, e_in, e_tail))
  (e_all, (ok_cur, (hble, habv)))

def RcP.word_add_zero_r(n: Nat, w: Word(n)) -> {Word.add(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{False{}, t}: Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.add(p, t, Word.zero(p)), t, RcP.word_add_zero_r(p, t))
    case 1n+p WCon{True{}, t}: Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r}, Word.add(p, t, Word.zero(p)), t, RcP.word_add_zero_r(p, t))

def RcP.init_level_outer_step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +k: Nat, +m: Nat, +e64: {Nat.add(1n+k, m) == 64n : Nat},
  +hk64: {Nat.is_lt(k, 64n) == True{} : Bool},
  +hpow_le: {Nat.is_lt(RcP.pow2(1n+k), RcP.pow2(9n)) == True{} : Bool},
  +prev_u: U32, +cur_u: U32, +end_u: U32, +cnt_u: U32, +lvl_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hcnt_eq: {Lo.Lower.w64(cnt_u) == RcP.nat_word(64n, RcP.pow2(1n+k)) : Word(64n)},
  +hcur_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(cur_u)) == Word.zero(3n) : Word(3n)},
  +hcur_ge520: {Nat.is_lt(519n, U32.to_nat(cur_u)) == True{} : Bool},
  +hcur_ge352: {Nat.is_lt(352n, 1n+U32.to_nat(cur_u)) == True{} : Bool},
  +hcur_end: {Nat.add(U32.to_nat(cur_u), Nat.mul(RcP.pow2(1n+k), 72n)) == U32.to_nat(end_u) : Nat},
  +hcur_end_w: {Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, Lo.Lower.w64(cnt_u), Lo.Lower.w64(72))) == Lo.Lower.w64(end_u) : Word(64n)},
  +hend_le: {U32.is_le(end_u, 65535) == True{} : Bool},
  +hreg_lvl: {Sm.Sem.reg_get(regs, tmp_base) == Lo.Lower.w64(lvl_u) : Word(64n)},
  +hreg_cnt: {Sm.Sem.reg_get(regs, 1n+tmp_base) == Lo.Lower.w64(cnt_u) : Word(64n)},
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(prev_u) : Word(64n)},
  +hreg_cur: {Sm.Sem.reg_get(regs, 3n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +prev_ok: RcP.DagLevelOk(labs, mem, k, prev_u, RcP.pow2(k), U32.to_nat(cur_u))
) ->
  BSp.BSp.ExecTo(~on_call, RcP.init_level_outer_body(tmp_base), regs, mem,
    Sm.Bir.Step.cont{
      RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs),
      RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem)}) &
  RcP.DagLevelOk(labs, RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem), 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) &
  BSp.BSp.MemAgreeBelow(RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem), mem, U32.to_nat(cur_u)) &
  RcP.MemAgreeAbove(RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem), mem, U32.to_nat(end_u)):
  +r0 = Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n))
  +hcnt0 = Equal.trans(Word(64n), Sm.Sem.reg_get(r0, 1n+tmp_base), Lo.Lower.w64(cnt_u), RcP.nat_word(64n, RcP.pow2(1n+k)),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r0, 1n+tmp_base), Sm.Sem.reg_get(regs, 1n+tmp_base), Lo.Lower.w64(cnt_u),
      Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, 1n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(1n+tmp_base, 4n+tmp_base, BSp.BSp.nat_lt_plus(2n, 1n+tmp_base))), hreg_cnt),
    hcnt_eq)
  +hprev0 = Equal.trans(Word(64n), Sm.Sem.reg_get(r0, 2n+tmp_base), Sm.Sem.reg_get(regs, 2n+tmp_base), Lo.Lower.w64(prev_u),
    Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, 2n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(2n+tmp_base, 4n+tmp_base, BSp.BSp.nat_lt_plus(1n, 2n+tmp_base))), hreg_prev)
  +hcur0 = Equal.trans(Word(64n), Sm.Sem.reg_get(r0, 3n+tmp_base), Sm.Sem.reg_get(regs, 3n+tmp_base), Lo.Lower.w64(cur_u),
    Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, 3n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(3n+tmp_base, 4n+tmp_base, Bp.BirP.lt_succ_self(3n+tmp_base))), hreg_cur)
  +hv0 = Bp.BirP.reg_get_set_same(regs, 4n+tmp_base, Word.zero(64n))
  +hp0_eq : {Lo.Lower.w64(cur_u) == Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, Word.zero(64n), Lo.Lower.w64(72))) : Word(64n)} =
    Equal.sym(Word(64n), Word.add(64n, Lo.Lower.w64(cur_u), Word.zero(64n)), Lo.Lower.w64(cur_u), RcP.word_add_zero_r(64n, Lo.Lower.w64(cur_u)))
  RcP.init_level_outer_step.fin(~on_call, labs, tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs, mem,
    hreg_lvl, hreg_cnt, hreg_cur, hcur_end_w,
    RcP.init_level_inner_sound(~on_call, labs, hl_unit, hl_wcon, tmp_base, k, m, e64, hk64, hpow_le,
      prev_u, cur_u, RcP.pow2(1n+k), 0n, cur_u, end_u, r0, mem,
      {==}, hp0_eq, hcur_al, hcur_ge520, Bp.BirP.lt_succ_self(U32.to_nat(cur_u)), hcur_ge352, hcur_end, hend_le,
      hcnt0, hprev0, hcur0, hv0, rf_ok, rt_ok, prev_ok, Unit{}))

def RcP.init_levels_while_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.while{
    Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
    RcP.init_level_outer_body(tmp_base)
  }

def RcP.init_levels_1_7_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}},
    Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
    Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(304)}},
    Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(4096)}},
    RcP.init_levels_while_stmt(tmp_base)
  ])

def RcP.RegsAgreeBelow(+r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, n: Nat) -> Data:
  match n:
    case 0n: Unit
    case 1n+p:
      LP.LP.And2({Sm.Sem.reg_get(r1, p) == Sm.Sem.reg_get(r2, p) : Word(64n)},
                 RcP.RegsAgreeBelow(r1, r2, p))

def RcP.regs_agree_below_refl(+r: List<&2, Word(64n)>, n: Nat) -> RcP.RegsAgreeBelow(r, r, n):
  match n:
    case 0n: Unit{}
    case 1n+p: Tuple{{==}, RcP.regs_agree_below_refl(r, p)}

def RcP.regs_agree_below_trans(
  +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, +r3: List<&2, Word(64n)>, n: Nat,
  h12: RcP.RegsAgreeBelow(r1, r2, n), h23: RcP.RegsAgreeBelow(r2, r3, n)
) -> RcP.RegsAgreeBelow(r1, r3, n):
  match n:
    case 0n: Unit{}
    case 1n+(+p):
      match h12 h23:
        case Tuple{e1, t1} Tuple{e2, t2}:
          Tuple{
            Equal.trans(Word(64n), Sm.Sem.reg_get(r1, p), Sm.Sem.reg_get(r2, p), Sm.Sem.reg_get(r3, p), e1, e2),
            RcP.regs_agree_below_trans(r1, r2, r3, p, t1, t2)
          }

def RcP.regs_agree_below_get.sp(
  +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, +p: Nat, +i: Nat,
  hd: {Sm.Sem.reg_get(r1, p) == Sm.Sem.reg_get(r2, p) : Word(64n)},
  tl: RcP.RegsAgreeBelow(r1, r2, p),
  sp: BSp.BSp.Or2<{Nat.is_lt(i, p) == True{} : Bool}, {i == p : Nat}>,
  rec: {Nat.is_lt(i, p) == True{} : Bool} -> RcP.RegsAgreeBelow(r1, r2, p) -> {Sm.Sem.reg_get(r1, i) == Sm.Sem.reg_get(r2, i) : Word(64n)}
) -> {Sm.Sem.reg_get(r1, i) == Sm.Sem.reg_get(r2, i) : Word(64n)}:
  match sp:
    case BSp.BSp.Or2.inl{hlt}: rec(hlt, tl)
    case BSp.BSp.Or2.inr{heq}:
      %Equal.sym(Nat, i, p, heq) : {Sm.Sem.reg_get(r1, _) == Sm.Sem.reg_get(r2, _) : Word(64n)}
      hd

def RcP.regs_agree_below_get(
  +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, n: Nat, +i: Nat,
  hlt: {Nat.is_lt(i, n) == True{} : Bool}, h: RcP.RegsAgreeBelow(r1, r2, n)
) -> {Sm.Sem.reg_get(r1, i) == Sm.Sem.reg_get(r2, i) : Word(64n)}:
  match n:
    case 0n: Empty.absurd({Sm.Sem.reg_get(r1, i) == Sm.Sem.reg_get(r2, i) : Word(64n)}, RcP.nat_lt_zero_empty(i, hlt))
    case 1n+(+p):
      match h:
        case Tuple{hd, tl}:
          RcP.regs_agree_below_get.sp(r1, r2, p, i, hd, tl, RcP.nat_lt_succ_split(i, p, hlt),
            hlt2 => tl2 => RcP.regs_agree_below_get(r1, r2, p, i, hlt2, tl2))

def RcP.regs_agree_below_set_ge(
  +regs: List<&2, Word(64n)>, +k: Nat, +v: Word(64n), n: Nat,
  +hle: {Nat.is_lt(n, 1n+k) == True{} : Bool}
) -> RcP.RegsAgreeBelow(Sm.Sem.reg_set(regs, k, v), regs, n):
  match n:
    case 0n: Unit{}
    case 1n+(+p):
      Tuple{
        Bp.BirP.reg_get_set_other(regs, k, p, v)(Bp.BirP.lt_ne(p, k, hle)),
        RcP.regs_agree_below_set_ge(regs, k, v, p, BSp.BSp.nat_lt_trans(p, 1n+p, 1n+k, Bp.BirP.lt_succ_self(p), hle))
      }

def RcP.regs_agree_below_outer_go(
  +tmp_base: Nat, +k: Nat, +prev_u: U32, +cur_u: U32, +end_u: U32, +cnt_u: U32, +lvl_u: U32,
  +regs: List<&2, Word(64n)>, n: Nat, +hle: {Nat.is_lt(n, 1n+tmp_base) == True{} : Bool}
) -> RcP.RegsAgreeBelow(RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs), regs, n):
  match n:
    case 0n: Unit{}
    case 1n+(+p):
      Tuple{
        RcP.init_level_outer_regs_lt(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs, p, hle),
        RcP.regs_agree_below_outer_go(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs, p,
          BSp.BSp.nat_lt_trans(p, 1n+p, 1n+tmp_base, Bp.BirP.lt_succ_self(p), hle))
      }

def RcP.init_level_outer_regs_state(
  +tmp_base: Nat, +k: Nat, +prev_u: U32, +cur_u: U32, +end_u: U32, +cnt_u: U32, +lvl_u: U32,
  +next_cnt_u: U32, +next_lvl_u: U32, +regs: List<&2, Word(64n)>,
  hnc: {Word.shl(64n, Lo.Lower.w64(cnt_u)) == Lo.Lower.w64(next_cnt_u) : Word(64n)},
  hnl: {Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1)) == Lo.Lower.w64(next_lvl_u) : Word(64n)}
) ->
  {Sm.Sem.reg_get(RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs), tmp_base) == Lo.Lower.w64(next_lvl_u) : Word(64n)} &
  {Sm.Sem.reg_get(RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs), 1n+tmp_base) == Lo.Lower.w64(next_cnt_u) : Word(64n)} &
  {Sm.Sem.reg_get(RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs), 2n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)} &
  {Sm.Sem.reg_get(RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs), 3n+tmp_base) == Lo.Lower.w64(end_u) : Word(64n)}:
  +r0 = Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n))
  +r1 = RcP.init_level_inner_regs(tmp_base, RcP.pow2(1n+k), prev_u, cur_u, 0n, r0)
  +r2 = Sm.Sem.reg_set(r1, 2n+tmp_base, Lo.Lower.w64(cur_u))
  +r3 = Sm.Sem.reg_set(r2, 3n+tmp_base, Lo.Lower.w64(end_u))
  +r4 = Sm.Sem.reg_set(r3, 1n+tmp_base, Word.shl(64n, Lo.Lower.w64(cnt_u)))
  +r5 = Sm.Sem.reg_set(r4, tmp_base, Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1)))
  +elvl = Equal.trans(Word(64n), Sm.Sem.reg_get(r5, tmp_base), Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1)), Lo.Lower.w64(next_lvl_u),
    Bp.BirP.reg_get_set_same(r4, tmp_base, Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1))), hnl)
  +ecnt = Equal.trans(Word(64n), Sm.Sem.reg_get(r5, 1n+tmp_base), Sm.Sem.reg_get(r4, 1n+tmp_base), Lo.Lower.w64(next_cnt_u),
    Bp.BirP.reg_get_set_other(r4, tmp_base, 1n+tmp_base, Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1)))(RcP.lt_ne_sym(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r4, 1n+tmp_base), Word.shl(64n, Lo.Lower.w64(cnt_u)), Lo.Lower.w64(next_cnt_u),
      Bp.BirP.reg_get_set_same(r3, 1n+tmp_base, Word.shl(64n, Lo.Lower.w64(cnt_u))), hnc))
  +eprev = Equal.trans(Word(64n), Sm.Sem.reg_get(r5, 2n+tmp_base), Sm.Sem.reg_get(r4, 2n+tmp_base), Lo.Lower.w64(cur_u),
    Bp.BirP.reg_get_set_other(r4, tmp_base, 2n+tmp_base, Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1)))(RcP.lt_ne_sym(tmp_base, 2n+tmp_base, BSp.BSp.nat_lt_plus(1n, tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r4, 2n+tmp_base), Sm.Sem.reg_get(r3, 2n+tmp_base), Lo.Lower.w64(cur_u),
      Bp.BirP.reg_get_set_other(r3, 1n+tmp_base, 2n+tmp_base, Word.shl(64n, Lo.Lower.w64(cnt_u)))(RcP.lt_ne_sym(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base))),
      Equal.trans(Word(64n), Sm.Sem.reg_get(r3, 2n+tmp_base), Sm.Sem.reg_get(r2, 2n+tmp_base), Lo.Lower.w64(cur_u),
        Bp.BirP.reg_get_set_other(r2, 3n+tmp_base, 2n+tmp_base, Lo.Lower.w64(end_u))(Bp.BirP.lt_ne(2n+tmp_base, 3n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base))),
        Bp.BirP.reg_get_set_same(r1, 2n+tmp_base, Lo.Lower.w64(cur_u)))))
  +ecur = Equal.trans(Word(64n), Sm.Sem.reg_get(r5, 3n+tmp_base), Sm.Sem.reg_get(r4, 3n+tmp_base), Lo.Lower.w64(end_u),
    Bp.BirP.reg_get_set_other(r4, tmp_base, 3n+tmp_base, Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1)))(RcP.lt_ne_sym(tmp_base, 3n+tmp_base, BSp.BSp.nat_lt_plus(2n, tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(r4, 3n+tmp_base), Sm.Sem.reg_get(r3, 3n+tmp_base), Lo.Lower.w64(end_u),
      Bp.BirP.reg_get_set_other(r3, 1n+tmp_base, 3n+tmp_base, Word.shl(64n, Lo.Lower.w64(cnt_u)))(RcP.lt_ne_sym(1n+tmp_base, 3n+tmp_base, BSp.BSp.nat_lt_plus(1n, 1n+tmp_base))),
      Bp.BirP.reg_get_set_same(r2, 3n+tmp_base, Lo.Lower.w64(end_u))))
  (elvl, (ecnt, (eprev, ecur)))

# Opaque Data wrappers preventing concrete-bound unfolding (e.g. 22384 / 65536 / 128 / 256).
type RcP.DagLevelOkW<labs: List<&2, Lo.NameEntry>, mem: List<&2, Word(8n)>, lvl: Nat, base_u: U32, stop_n: Nat, bound: Nat> is Data:
  RcP.DagLevelOkW.mk{v: RcP.DagLevelOk(labs, mem, lvl, base_u, stop_n, bound)}

def RcP.dag_level_okw_unwrap(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +lvl: Nat, +base_u: U32, +stop_n: Nat, +bound: Nat,
  h: RcP.DagLevelOkW<labs, mem, lvl, base_u, stop_n, bound>
) -> RcP.DagLevelOk(labs, mem, lvl, base_u, stop_n, bound):
  match h:
    case RcP.DagLevelOkW.mk{v}: v

# Symbolic existential outcome for `init_levels_while_stmt` (avoids unfolding concrete 128n / 22384!).
def RcP.LevelsWhileOut(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +cur_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> Data:
  LP.LP.Exists2(List<&2, Word(64n)>, r_fin =>
  LP.LP.Exists2(List<&2, Word(8n)>, m_fin =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.init_levels_while_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{r_fin, m_fin}),
    LP.LP.And2(RcP.DagLevelOkW<labs, m_fin, 7n, 13168, 128n, U32.to_nat(22384)>,
    LP.LP.And2(RcP.MemBelow<m_fin, mem, U32.to_nat(cur_u)>,
    LP.LP.And2(RcP.MemAgreeAbove(m_fin, mem, U32.to_nat(22384)),
    LP.LP.And2(RcP.RegsAgreeBelow(r_fin, regs, tmp_base),
               {Sm.Sem.reg_get(r_fin, 2n+tmp_base) == Lo.Lower.w64(13168) : Word(64n)})))))))

def RcP.init_level_outer_chain.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +cur_u: U32, +end_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r1: List<&2, Word(64n)>, +m1: List<&2, Word(8n)>,
  +hcur_le_end: {Nat.is_lt(U32.to_nat(cur_u), 1n+U32.to_nat(end_u)) == True{} : Bool},
  +hend_le_22384: {Nat.is_lt(U32.to_nat(end_u), 1n+U32.to_nat(22384)) == True{} : Bool},
  +hguard: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}, regs, mem)) == True{} : Bool},
  e_step: BSp.BSp.ExecTo(~on_call, RcP.init_level_outer_body(tmp_base), regs, mem, Sm.Bir.Step.cont{r1, m1}),
  +hble_step: RcP.MemBelow<m1, mem, U32.to_nat(cur_u)>,
  habv_step: RcP.MemAgreeAbove(m1, mem, U32.to_nat(end_u)),
  hreg_step: RcP.RegsAgreeBelow(r1, regs, tmp_base),
  rest_out: RcP.LevelsWhileOut(~on_call, labs, tmp_base, end_u, r1, m1)
) -> RcP.LevelsWhileOut(~on_call, labs, tmp_base, cur_u, regs, mem):
  match rest_out:
    case Tuple{+r_fin, Tuple{+m_fin, Tuple{e_rest, Tuple{ok7, Tuple{hble_rest, Tuple{habv_rest, Tuple{hreg_rest, hprev}}}}}}}:
      +e_all = BSp.BSp.exec_to_while_step(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
        RcP.init_level_outer_body(tmp_base), regs, mem, r1, m1,
        Sm.Bir.Step.cont{r_fin, m_fin}, hguard, {==}, e_step, e_rest)
      +hble_all = RcP.mem_below_trans(m_fin, m1, mem, U32.to_nat(cur_u),
        RcP.mem_below_weaken(m_fin, m1, U32.to_nat(cur_u), U32.to_nat(end_u), hcur_le_end, hble_rest), hble_step)
      +habv_all = Equal.trans(List<&2, Word(8n)>, RcP.mem_drop(U32.to_nat(22384), m_fin), RcP.mem_drop(U32.to_nat(22384), m1), RcP.mem_drop(U32.to_nat(22384), mem),
        habv_rest, RcP.mem_agree_above_weaken(m1, mem, U32.to_nat(end_u), U32.to_nat(22384), hend_le_22384, habv_step))
      +hreg_all = RcP.regs_agree_below_trans(r_fin, r1, regs, tmp_base, hreg_rest, hreg_step)
      Tuple{r_fin, Tuple{m_fin, Tuple{e_all, Tuple{ok7, Tuple{hble_all, Tuple{habv_all, Tuple{hreg_all, hprev}}}}}}}

def RcP.init_level_outer_chain.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +k: Nat,
  +prev_u: U32, +cur_u: U32, +end_u: U32, +cnt_u: U32, +lvl_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r1: List<&2, Word(64n)>, +m1: List<&2, Word(8n)>,
  +hcur_le_end: {Nat.is_lt(U32.to_nat(cur_u), 1n+U32.to_nat(end_u)) == True{} : Bool},
  +hend_le_22384: {Nat.is_lt(U32.to_nat(end_u), 1n+U32.to_nat(22384)) == True{} : Bool},
  +hguard: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}, regs, mem)) == True{} : Bool},
  step_out:
    BSp.BSp.ExecTo(~on_call, RcP.init_level_outer_body(tmp_base), regs, mem, Sm.Bir.Step.cont{r1, m1}) &
    RcP.DagLevelOk(labs, m1, 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)) &
    BSp.BSp.MemAgreeBelow(m1, mem, U32.to_nat(cur_u)) &
    RcP.MemAgreeAbove(m1, mem, U32.to_nat(end_u)),
  hreg_step: RcP.RegsAgreeBelow(r1, regs, tmp_base),
  rest_fn:
    @+_: RcP.DagLevelOkW<labs, m1, 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)> ->
    @+_: BSp.BSp.MemAgreeBelow(m1, mem, U32.to_nat(cur_u)) ->
    RcP.LevelsWhileOut(~on_call, labs, tmp_base, end_u, r1, m1)
) -> RcP.LevelsWhileOut(~on_call, labs, tmp_base, cur_u, regs, mem):
  (e_step, (+ok_cur, (+hble_step, habv_step))) = step_out
  RcP.init_level_outer_chain.join(~on_call, labs, tmp_base, cur_u, end_u, regs, mem, r1, m1,
    hcur_le_end, hend_le_22384, hguard, e_step, RcP.MemBelow.mk{hble_step}, habv_step, hreg_step,
    rest_fn(RcP.DagLevelOkW.mk{ok_cur}, hble_step))

def RcP.init_level_outer_chain.st(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +k: Nat, +m: Nat, +e64: {Nat.add(1n+k, m) == 64n : Nat},
  +hk64: {Nat.is_lt(k, 64n) == True{} : Bool},
  +hpow_le: {Nat.is_lt(RcP.pow2(1n+k), RcP.pow2(9n)) == True{} : Bool},
  +prev_u: U32, +cur_u: U32, +end_u: U32, +cnt_u: U32, +lvl_u: U32, +next_cnt_u: U32, +next_lvl_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hcnt_eq: {Lo.Lower.w64(cnt_u) == RcP.nat_word(64n, RcP.pow2(1n+k)) : Word(64n)},
  +hcur_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(cur_u)) == Word.zero(3n) : Word(3n)},
  +hcur_ge520: {Nat.is_lt(519n, U32.to_nat(cur_u)) == True{} : Bool},
  +hcur_ge352: {Nat.is_lt(352n, 1n+U32.to_nat(cur_u)) == True{} : Bool},
  +hcur_end: {Nat.add(U32.to_nat(cur_u), Nat.mul(RcP.pow2(1n+k), 72n)) == U32.to_nat(end_u) : Nat},
  +hcur_end_w: {Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, Lo.Lower.w64(cnt_u), Lo.Lower.w64(72))) == Lo.Lower.w64(end_u) : Word(64n)},
  +hcur_le_end: {Nat.is_lt(U32.to_nat(cur_u), 1n+U32.to_nat(end_u)) == True{} : Bool},
  +hend_le: {U32.is_le(end_u, 65535) == True{} : Bool},
  +hend_le_22384: {Nat.is_lt(U32.to_nat(end_u), 1n+U32.to_nat(22384)) == True{} : Bool},
  +hlvl_le7: {Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, Lo.Lower.w64(lvl_u), Lo.Lower.w64(7))) == True{} : Bool},
  +hreg_lvl: {Sm.Sem.reg_get(regs, tmp_base) == Lo.Lower.w64(lvl_u) : Word(64n)},
  +hreg_cnt: {Sm.Sem.reg_get(regs, 1n+tmp_base) == Lo.Lower.w64(cnt_u) : Word(64n)},
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(prev_u) : Word(64n)},
  +hreg_cur: {Sm.Sem.reg_get(regs, 3n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +prev_ok: RcP.DagLevelOkW<labs, mem, k, prev_u, RcP.pow2(k), U32.to_nat(cur_u)>,
  st_next:
    {Sm.Sem.reg_get(RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs), tmp_base) == Lo.Lower.w64(next_lvl_u) : Word(64n)} &
    {Sm.Sem.reg_get(RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs), 1n+tmp_base) == Lo.Lower.w64(next_cnt_u) : Word(64n)} &
    {Sm.Sem.reg_get(RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs), 2n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)} &
    {Sm.Sem.reg_get(RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs), 3n+tmp_base) == Lo.Lower.w64(end_u) : Word(64n)},
  cont:
    @+r1: List<&2, Word(64n)> -> @+m1: List<&2, Word(8n)> ->
    {Sm.Sem.reg_get(r1, tmp_base) == Lo.Lower.w64(next_lvl_u) : Word(64n)} ->
    {Sm.Sem.reg_get(r1, 1n+tmp_base) == Lo.Lower.w64(next_cnt_u) : Word(64n)} ->
    {Sm.Sem.reg_get(r1, 2n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)} ->
    {Sm.Sem.reg_get(r1, 3n+tmp_base) == Lo.Lower.w64(end_u) : Word(64n)} ->
    RcP.ValRelPage0(labs, m1, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n) ->
    RcP.ValRelPage0(labs, m1, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n) ->
    RcP.DagLevelOkW<labs, m1, 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)> ->
    RcP.LevelsWhileOut(~on_call, labs, tmp_base, end_u, r1, m1)
) -> RcP.LevelsWhileOut(~on_call, labs, tmp_base, cur_u, regs, mem):
  (elvl_n, (ecnt_n, (eprev_n, ecur_n))) = st_next
  +hguard : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}, regs, mem)) == True{} : Bool} =
    %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, tmp_base), Lo.Lower.w64(lvl_u), hreg_lvl) :
      {Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, _, Lo.Lower.w64(7))) == True{} : Bool}
    hlvl_le7
  +r1 = RcP.init_level_outer_regs(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs)
  +m1 = RcP.init_level_inner_mem(RcP.pow2(1n+k), prev_u, cur_u, 0n, mem)
  RcP.init_level_outer_chain.fin(~on_call, labs, tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs, mem, r1, m1,
    hcur_le_end, hend_le_22384, hguard,
    RcP.init_level_outer_step(~on_call, labs, hl_unit, hl_wcon, tmp_base, k, m, e64, hk64, hpow_le,
      prev_u, cur_u, end_u, cnt_u, lvl_u, regs, mem,
      hcnt_eq, hcur_al, hcur_ge520, hcur_ge352, hcur_end, hcur_end_w, hend_le,
      hreg_lvl, hreg_cnt, hreg_prev, hreg_cur, rf_ok, rt_ok,
      RcP.dag_level_okw_unwrap(labs, mem, k, prev_u, RcP.pow2(k), U32.to_nat(cur_u), prev_ok)),
    RcP.regs_agree_below_outer_go(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, regs, tmp_base, Bp.BirP.lt_succ_self(tmp_base)),
    +ok_cur => +hble_step =>
      +hble_352 = BSp.BSp.mem_agree_below_weaken(m1, mem, 352n, U32.to_nat(cur_u), hcur_ge352, hble_step)
      +rf1 = RcP.val_rel_page0_frame_below(labs, mem, m1, Pg.Program.bit(False{}), Lo.Lower.w64(256), 352n, hble_352, rf_ok)
      +rt1 = RcP.val_rel_page0_frame_below(labs, mem, m1, Pg.Program.bit(True{}), Lo.Lower.w64(280), 352n, hble_352, rt_ok)
      cont(r1, m1, elvl_n, ecnt_n, eprev_n, ecur_n, rf1, rt1, ok_cur))

def RcP.init_level_outer_chain(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +k: Nat, +m: Nat, +e64: {Nat.add(1n+k, m) == 64n : Nat},
  +hk64: {Nat.is_lt(k, 64n) == True{} : Bool},
  +hpow_le: {Nat.is_lt(RcP.pow2(1n+k), RcP.pow2(9n)) == True{} : Bool},
  +prev_u: U32, +cur_u: U32, +end_u: U32, +cnt_u: U32, +lvl_u: U32, +next_cnt_u: U32, +next_lvl_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hcnt_eq: {Lo.Lower.w64(cnt_u) == RcP.nat_word(64n, RcP.pow2(1n+k)) : Word(64n)},
  +hcur_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(cur_u)) == Word.zero(3n) : Word(3n)},
  +hcur_ge520: {Nat.is_lt(519n, U32.to_nat(cur_u)) == True{} : Bool},
  +hcur_ge352: {Nat.is_lt(352n, 1n+U32.to_nat(cur_u)) == True{} : Bool},
  +hcur_end: {Nat.add(U32.to_nat(cur_u), Nat.mul(RcP.pow2(1n+k), 72n)) == U32.to_nat(end_u) : Nat},
  +hcur_end_w: {Word.add(64n, Lo.Lower.w64(cur_u), Word.mul(64n, Lo.Lower.w64(cnt_u), Lo.Lower.w64(72))) == Lo.Lower.w64(end_u) : Word(64n)},
  +hcur_le_end: {Nat.is_lt(U32.to_nat(cur_u), 1n+U32.to_nat(end_u)) == True{} : Bool},
  +hend_le: {U32.is_le(end_u, 65535) == True{} : Bool},
  +hend_le_22384: {Nat.is_lt(U32.to_nat(end_u), 1n+U32.to_nat(22384)) == True{} : Bool},
  +hlvl_le7: {Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, Lo.Lower.w64(lvl_u), Lo.Lower.w64(7))) == True{} : Bool},
  +hnc: {Word.shl(64n, Lo.Lower.w64(cnt_u)) == Lo.Lower.w64(next_cnt_u) : Word(64n)},
  +hnl: {Word.add(64n, Lo.Lower.w64(lvl_u), Lo.Lower.w64(1)) == Lo.Lower.w64(next_lvl_u) : Word(64n)},
  +hreg_lvl: {Sm.Sem.reg_get(regs, tmp_base) == Lo.Lower.w64(lvl_u) : Word(64n)},
  +hreg_cnt: {Sm.Sem.reg_get(regs, 1n+tmp_base) == Lo.Lower.w64(cnt_u) : Word(64n)},
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(prev_u) : Word(64n)},
  +hreg_cur: {Sm.Sem.reg_get(regs, 3n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +prev_ok: RcP.DagLevelOkW<labs, mem, k, prev_u, RcP.pow2(k), U32.to_nat(cur_u)>,
  cont:
    @+r1: List<&2, Word(64n)> -> @+m1: List<&2, Word(8n)> ->
    {Sm.Sem.reg_get(r1, tmp_base) == Lo.Lower.w64(next_lvl_u) : Word(64n)} ->
    {Sm.Sem.reg_get(r1, 1n+tmp_base) == Lo.Lower.w64(next_cnt_u) : Word(64n)} ->
    {Sm.Sem.reg_get(r1, 2n+tmp_base) == Lo.Lower.w64(cur_u) : Word(64n)} ->
    {Sm.Sem.reg_get(r1, 3n+tmp_base) == Lo.Lower.w64(end_u) : Word(64n)} ->
    RcP.ValRelPage0(labs, m1, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n) ->
    RcP.ValRelPage0(labs, m1, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n) ->
    RcP.DagLevelOkW<labs, m1, 1n+k, cur_u, RcP.pow2(1n+k), U32.to_nat(end_u)> ->
    RcP.LevelsWhileOut(~on_call, labs, tmp_base, end_u, r1, m1)
) -> RcP.LevelsWhileOut(~on_call, labs, tmp_base, cur_u, regs, mem):
  RcP.init_level_outer_chain.st(~on_call, labs, hl_unit, hl_wcon, tmp_base, k, m, e64, hk64, hpow_le,
    prev_u, cur_u, end_u, cnt_u, lvl_u, next_cnt_u, next_lvl_u, regs, mem,
    hcnt_eq, hcur_al, hcur_ge520, hcur_ge352, hcur_end, hcur_end_w, hcur_le_end, hend_le, hend_le_22384, hlvl_le7,
    hreg_lvl, hreg_cnt, hreg_prev, hreg_cur, rf_ok, rt_ok, prev_ok,
    RcP.init_level_outer_regs_state(tmp_base, k, prev_u, cur_u, end_u, cnt_u, lvl_u, next_cnt_u, next_lvl_u, regs, hnc, hnl),
    cont)

def RcP.cur_end_nat(+cur_u: U32, +delta_u: U32, +end_u: U32, +k: Nat,
  hcur_le: {U32.is_le(cur_u, 65535) == True{} : Bool},
  hd_le: {U32.is_le(delta_u, 65535) == True{} : Bool},
  hsum: {U32.add(cur_u, delta_u) == end_u : U32},
  hmul: {Nat.mul(RcP.pow2(1n+k), 72n) == U32.to_nat(delta_u) : Nat}
) -> {Nat.add(U32.to_nat(cur_u), Nat.mul(RcP.pow2(1n+k), 72n)) == U32.to_nat(end_u) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(cur_u), Nat.mul(RcP.pow2(1n+k), 72n)),
    Nat.add(U32.to_nat(cur_u), U32.to_nat(delta_u)), U32.to_nat(end_u),
    Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(cur_u), x), Nat.mul(RcP.pow2(1n+k), 72n), U32.to_nat(delta_u), hmul),
    RcP.u32_to_nat_add_eq(cur_u, delta_u, end_u, hcur_le, hd_le, hsum))

def RcP.Levels17Out(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> Data:
  LP.LP.Exists2(List<&2, Word(64n)>, r_fin =>
  LP.LP.Exists2(List<&2, Word(8n)>, m_fin =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.init_levels_1_7_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{r_fin, m_fin}),
    LP.LP.And2(RcP.DagLevelOkW<labs, m_fin, 7n, 13168, 128n, U32.to_nat(22384)>,
    LP.LP.And2(RcP.MemBelow<m_fin, mem, U32.to_nat(4096)>,
    LP.LP.And2(RcP.MemAgreeAbove(m_fin, mem, U32.to_nat(22384)),
    LP.LP.And2(RcP.RegsAgreeBelow(r_fin, regs, tmp_base),
               {Sm.Sem.reg_get(r_fin, 2n+tmp_base) == Lo.Lower.w64(13168) : Word(64n)})))))))

def RcP.init_levels_1_7_sound.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  wout: RcP.LevelsWhileOut(~on_call, labs, tmp_base, 4096,
    Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs,
      tmp_base, Lo.Lower.w64(1)), 1n+tmp_base, Lo.Lower.w64(2)), 2n+tmp_base, Lo.Lower.w64(304)), 3n+tmp_base, Lo.Lower.w64(4096)),
    mem)
) -> RcP.Levels17Out(~on_call, labs, tmp_base, regs, mem):
  match wout:
    case Tuple{+r_fin, Tuple{+m_fin, Tuple{e_loop, Tuple{ok7, Tuple{hble, Tuple{habv, Tuple{hreg_w, hprev}}}}}}}:
      +s0 = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}} : Ir.Bir.Stmt}
      +s1 = {Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}} : Ir.Bir.Stmt}
      +s2 = {Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(304)}} : Ir.Bir.Stmt}
      +s3 = {Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(4096)}} : Ir.Bir.Stmt}
      +ra = Sm.Sem.reg_set(regs, tmp_base, Lo.Lower.w64(1))
      +rb = Sm.Sem.reg_set(ra, 1n+tmp_base, Lo.Lower.w64(2))
      +rc = Sm.Sem.reg_set(rb, 2n+tmp_base, Lo.Lower.w64(304))
      +rd = Sm.Sem.reg_set(rc, 3n+tmp_base, Lo.Lower.w64(4096))
      +e_all = BSp.BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s1, Ir.Bir.Stmt.seq{s2, Ir.Bir.Stmt.seq{s3, RcP.init_levels_while_stmt(tmp_base)}}},
        regs, mem, ra, mem, Sm.Bir.Step.cont{r_fin, m_fin}, {==},
        BSp.BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, regs, mem),
        BSp.BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, Ir.Bir.Stmt.seq{s3, RcP.init_levels_while_stmt(tmp_base)}},
          ra, mem, rb, mem, Sm.Bir.Step.cont{r_fin, m_fin}, {==},
          BSp.BSp.exec_to_set(~on_call, 1n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}, ra, mem),
          BSp.BSp.exec_to_seq(~on_call, s2, Ir.Bir.Stmt.seq{s3, RcP.init_levels_while_stmt(tmp_base)},
            rb, mem, rc, mem, Sm.Bir.Step.cont{r_fin, m_fin}, {==},
            BSp.BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(304)}, rb, mem),
            BSp.BSp.exec_to_seq(~on_call, s3, RcP.init_levels_while_stmt(tmp_base),
              rc, mem, rd, mem, Sm.Bir.Step.cont{r_fin, m_fin}, {==},
              BSp.BSp.exec_to_set(~on_call, 3n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(4096)}, rc, mem),
              e_loop))))
      +hreg_0 = RcP.regs_agree_below_trans(rd, rc, regs, tmp_base,
        RcP.regs_agree_below_set_ge(rc, 3n+tmp_base, Lo.Lower.w64(4096), tmp_base, BSp.BSp.nat_lt_plus(3n, tmp_base)),
        RcP.regs_agree_below_trans(rc, rb, regs, tmp_base,
          RcP.regs_agree_below_set_ge(rb, 2n+tmp_base, Lo.Lower.w64(304), tmp_base, BSp.BSp.nat_lt_plus(2n, tmp_base)),
          RcP.regs_agree_below_trans(rb, ra, regs, tmp_base,
            RcP.regs_agree_below_set_ge(ra, 1n+tmp_base, Lo.Lower.w64(2), tmp_base, BSp.BSp.nat_lt_plus(1n, tmp_base)),
            RcP.regs_agree_below_set_ge(regs, tmp_base, Lo.Lower.w64(1), tmp_base, Bp.BirP.lt_succ_self(tmp_base)))))
      +hreg_all = RcP.regs_agree_below_trans(r_fin, rd, regs, tmp_base, hreg_w, hreg_0)
      Tuple{r_fin, Tuple{m_fin, Tuple{e_all, Tuple{ok7, Tuple{hble, Tuple{habv, Tuple{hreg_all, hprev}}}}}}}

# Theorem 5.7: Full levels 1..7 shared DAG initialization (`[4096..22384)`).
def RcP.init_levels_1_7_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +rwn_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(304), Pg.Program.word(0n, WNil{}), 352n)
) -> RcP.Levels17Out(~on_call, labs, tmp_base, regs, mem):
  +ra = Sm.Sem.reg_set(regs, tmp_base, Lo.Lower.w64(1))
  +rb = Sm.Sem.reg_set(ra, 1n+tmp_base, Lo.Lower.w64(2))
  +rc = Sm.Sem.reg_set(rb, 2n+tmp_base, Lo.Lower.w64(304))
  +r0 = Sm.Sem.reg_set(rc, 3n+tmp_base, Lo.Lower.w64(4096))
  +h0_lvl : {Sm.Sem.reg_get(r0, tmp_base) == Lo.Lower.w64(1) : Word(64n)} =
    Equal.trans(Word(64n), Sm.Sem.reg_get(r0, tmp_base), Sm.Sem.reg_get(rc, tmp_base), Lo.Lower.w64(1),
      Bp.BirP.reg_get_set_other(rc, 3n+tmp_base, tmp_base, Lo.Lower.w64(4096))(Bp.BirP.lt_ne(tmp_base, 3n+tmp_base, BSp.BSp.nat_lt_plus(2n, tmp_base))),
      Equal.trans(Word(64n), Sm.Sem.reg_get(rc, tmp_base), Sm.Sem.reg_get(rb, tmp_base), Lo.Lower.w64(1),
        Bp.BirP.reg_get_set_other(rb, 2n+tmp_base, tmp_base, Lo.Lower.w64(304))(Bp.BirP.lt_ne(tmp_base, 2n+tmp_base, BSp.BSp.nat_lt_plus(1n, tmp_base))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(rb, tmp_base), Sm.Sem.reg_get(ra, tmp_base), Lo.Lower.w64(1),
          Bp.BirP.reg_get_set_other(ra, 1n+tmp_base, tmp_base, Lo.Lower.w64(2))(Bp.BirP.lt_ne(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base))),
          Bp.BirP.reg_get_set_same(regs, tmp_base, Lo.Lower.w64(1)))))
  +h0_cnt : {Sm.Sem.reg_get(r0, 1n+tmp_base) == Lo.Lower.w64(2) : Word(64n)} =
    Equal.trans(Word(64n), Sm.Sem.reg_get(r0, 1n+tmp_base), Sm.Sem.reg_get(rc, 1n+tmp_base), Lo.Lower.w64(2),
      Bp.BirP.reg_get_set_other(rc, 3n+tmp_base, 1n+tmp_base, Lo.Lower.w64(4096))(Bp.BirP.lt_ne(1n+tmp_base, 3n+tmp_base, BSp.BSp.nat_lt_plus(1n, 1n+tmp_base))),
      Equal.trans(Word(64n), Sm.Sem.reg_get(rc, 1n+tmp_base), Sm.Sem.reg_get(rb, 1n+tmp_base), Lo.Lower.w64(2),
        Bp.BirP.reg_get_set_other(rb, 2n+tmp_base, 1n+tmp_base, Lo.Lower.w64(304))(Bp.BirP.lt_ne(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base))),
        Bp.BirP.reg_get_set_same(ra, 1n+tmp_base, Lo.Lower.w64(2))))
  +h0_prev : {Sm.Sem.reg_get(r0, 2n+tmp_base) == Lo.Lower.w64(304) : Word(64n)} =
    Equal.trans(Word(64n), Sm.Sem.reg_get(r0, 2n+tmp_base), Sm.Sem.reg_get(rc, 2n+tmp_base), Lo.Lower.w64(304),
      Bp.BirP.reg_get_set_other(rc, 3n+tmp_base, 2n+tmp_base, Lo.Lower.w64(4096))(Bp.BirP.lt_ne(2n+tmp_base, 3n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base))),
      Bp.BirP.reg_get_set_same(rb, 2n+tmp_base, Lo.Lower.w64(304)))
  +h0_cur : {Sm.Sem.reg_get(r0, 3n+tmp_base) == Lo.Lower.w64(4096) : Word(64n)} =
    Bp.BirP.reg_get_set_same(rc, 3n+tmp_base, Lo.Lower.w64(4096))
  +prev0 : RcP.DagLevelOkW<labs, mem, 0n, 304, 1n, U32.to_nat(4096)> =
    RcP.DagLevelOkW.mk{
      Tuple{
        RcP.val_rel_page0_weaken(labs, mem, Pg.Program.word(0n, WNil{}), Lo.Lower.w64(304), 352n, U32.to_nat(4096),
          RcP.nat_le_of_u32(352, 4096, {==}), rwn_ok),
        Unit{}}}
  RcP.init_levels_1_7_sound.fin(~on_call, labs, tmp_base, regs, mem,
    RcP.init_level_outer_chain(~on_call, labs, hl_unit, hl_wcon, tmp_base, 0n, 63n, {==}, {==}, {==},
      304, 4096, 4240, 2, 1, 4, 2, r0, mem,
      {==}, {==}, RcP.nat_lt_of_u32_lt(519, 4096, {==}), RcP.nat_le_of_u32(352, 4096, {==}),
      RcP.cur_end_nat(4096, 144, 4240, 0n, {==}, {==}, {==}, RcP.mul72_p1()),
      {==}, RcP.nat_le_of_u32(4096, 4240, {==}), {==}, RcP.nat_le_of_u32(4240, 22384, {==}), {==}, {==}, {==},
      h0_lvl, h0_cnt, h0_prev, h0_cur, rf_ok, rt_ok, prev0,
      +r1 => +m1 => hl1 => hc1 => hp1 => hcu1 => rf1 => rt1 => ok1 =>
        RcP.init_level_outer_chain(~on_call, labs, hl_unit, hl_wcon, tmp_base, 1n, 62n, {==}, {==}, {==},
          4096, 4240, 4528, 4, 2, 8, 3, r1, m1,
          {==}, {==}, RcP.nat_lt_of_u32_lt(519, 4240, {==}), RcP.nat_le_of_u32(352, 4240, {==}),
          RcP.cur_end_nat(4240, 288, 4528, 1n, {==}, {==}, {==}, RcP.mul72_p2()),
          {==}, RcP.nat_le_of_u32(4240, 4528, {==}), {==}, RcP.nat_le_of_u32(4528, 22384, {==}), {==}, {==}, {==},
          hl1, hc1, hp1, hcu1, rf1, rt1, ok1,
          +r2 => +m2 => hl2 => hc2 => hp2 => hcu2 => rf2 => rt2 => ok2 =>
            RcP.init_level_outer_chain(~on_call, labs, hl_unit, hl_wcon, tmp_base, 2n, 61n, {==}, {==}, {==},
              4240, 4528, 5104, 8, 3, 16, 4, r2, m2,
              {==}, {==}, RcP.nat_lt_of_u32_lt(519, 4528, {==}), RcP.nat_le_of_u32(352, 4528, {==}),
              RcP.cur_end_nat(4528, 576, 5104, 2n, {==}, {==}, {==}, RcP.mul72_p3()),
              {==}, RcP.nat_le_of_u32(4528, 5104, {==}), {==}, RcP.nat_le_of_u32(5104, 22384, {==}), {==}, {==}, {==},
              hl2, hc2, hp2, hcu2, rf2, rt2, ok2,
              +r3 => +m3 => hl3 => hc3 => hp3 => hcu3 => rf3 => rt3 => ok3 =>
                RcP.init_level_outer_chain(~on_call, labs, hl_unit, hl_wcon, tmp_base, 3n, 60n, {==}, {==}, {==},
                  4528, 5104, 6256, 16, 4, 32, 5, r3, m3,
                  {==}, {==}, RcP.nat_lt_of_u32_lt(519, 5104, {==}), RcP.nat_le_of_u32(352, 5104, {==}),
                  RcP.cur_end_nat(5104, 1152, 6256, 3n, {==}, {==}, {==}, RcP.mul72_p4()),
                  {==}, RcP.nat_le_of_u32(5104, 6256, {==}), {==}, RcP.nat_le_of_u32(6256, 22384, {==}), {==}, {==}, {==},
                  hl3, hc3, hp3, hcu3, rf3, rt3, ok3,
                  +r4 => +m4 => hl4 => hc4 => hp4 => hcu4 => rf4 => rt4 => ok4 =>
                    RcP.init_level_outer_chain(~on_call, labs, hl_unit, hl_wcon, tmp_base, 4n, 59n, {==}, {==}, {==},
                      5104, 6256, 8560, 32, 5, 64, 6, r4, m4,
                      {==}, {==}, RcP.nat_lt_of_u32_lt(519, 6256, {==}), RcP.nat_le_of_u32(352, 6256, {==}),
                      RcP.cur_end_nat(6256, 2304, 8560, 4n, {==}, {==}, {==}, RcP.mul72_p5()),
                      {==}, RcP.nat_le_of_u32(6256, 8560, {==}), {==}, RcP.nat_le_of_u32(8560, 22384, {==}), {==}, {==}, {==},
                      hl4, hc4, hp4, hcu4, rf4, rt4, ok4,
                      +r5 => +m5 => hl5 => hc5 => hp5 => hcu5 => rf5 => rt5 => ok5 =>
                        RcP.init_level_outer_chain(~on_call, labs, hl_unit, hl_wcon, tmp_base, 5n, 58n, {==}, {==}, {==},
                          6256, 8560, 13168, 64, 6, 128, 7, r5, m5,
                          {==}, {==}, RcP.nat_lt_of_u32_lt(519, 8560, {==}), RcP.nat_le_of_u32(352, 8560, {==}),
                          RcP.cur_end_nat(8560, 4608, 13168, 5n, {==}, {==}, {==}, RcP.mul72_p6()),
                          {==}, RcP.nat_le_of_u32(8560, 13168, {==}), {==}, RcP.nat_le_of_u32(13168, 22384, {==}), {==}, {==}, {==},
                          hl5, hc5, hp5, hcu5, rf5, rt5, ok5,
                          +r6 => +m6 => hl6 => hc6 => hp6 => hcu6 => rf6 => rt6 => ok6 =>
                            RcP.init_level_outer_chain(~on_call, labs, hl_unit, hl_wcon, tmp_base, 6n, 57n, {==}, {==}, {==},
                              8560, 13168, 22384, 128, 7, 256, 8, r6, m6,
                              {==}, {==}, RcP.nat_lt_of_u32_lt(519, 13168, {==}), RcP.nat_le_of_u32(352, 13168, {==}),
                              RcP.cur_end_nat(13168, 9216, 22384, 6n, {==}, {==}, {==}, RcP.mul72_p7()),
                              {==}, RcP.nat_le_of_u32(13168, 22384, {==}), {==}, Bp.BirP.lt_succ_self(U32.to_nat(22384)), {==}, {==}, {==},
                              hl6, hc6, hp6, hcu6, rf6, rt6, ok6,
                              +r7 => +m7 => hl7 => _ => hp7 => _ => _ => _ => ok7 =>
                                Tuple{r7, Tuple{m7, Tuple{
                                  BSp.BSp.exec_to_while_done(~on_call,
                                    Ir.Bir.Expr.op{Ir.Bir.Op.le_u{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}},
                                    RcP.init_level_outer_body(tmp_base), r7, m7,
                                    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r7, tmp_base), Lo.Lower.w64(8), hl7) :
                                      {Sm.Sem.is_nonzero(Sm.Sem.eval_op(Ir.Bir.Op.le_u{}, _, Lo.Lower.w64(7))) == False{} : Bool};
                                     {==})),
                                  Tuple{ok7, Tuple{RcP.mem_below_refl(m7, U32.to_nat(22384)), Tuple{{==}, Tuple{RcP.regs_agree_below_refl(r7, tmp_base), hp7}}}}}}}))))))))


# --- Level 8 (`Word(8n)` 256-entry table at `[32768..65536)`) & Full `Rc.emit_init_word_dag` ---

type RcP.DagTbl8OkW<labs: List<&2, Lo.NameEntry>, mem: List<&2, Word(8n)>, stop_n: Nat, bound: Nat> is Data:
  RcP.DagTbl8OkW.mk{v: RcP.DagTbl8Ok(labs, mem, stop_n, bound)}

def RcP.dag_tbl8_okw_unwrap(+labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +stop_n: Nat, +bound: Nat,
  h: RcP.DagTbl8OkW<labs, mem, stop_n, bound>
) -> RcP.DagTbl8Ok(labs, mem, stop_n, bound):
  match h:
    case RcP.DagTbl8OkW.mk{v}: v

def RcP.dag_tbl8_ok_frame_below(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  stop_n: Nat, +bound: Nat,
  +hble: BSp.BSp.MemAgreeBelow(m2, m1, bound),
  ok: RcP.DagTbl8Ok(labs, m1, stop_n, bound)
) -> RcP.DagTbl8Ok(labs, m2, stop_n, bound):
  match stop_n:
    case 0n: Unit{}
    case 1n+(+p):
      match ok:
        case Tuple{hd, tl}:
          Tuple{
            RcP.val_rel_page0_frame_below(labs, m1, m2, Pg.Program.word(8n, RcP.nat_word(8n, p)),
              RcP.tbl_word_addr(RcP.nat_word(8n, p)), bound, hble, hd),
            RcP.dag_tbl8_ok_frame_below(labs, m1, m2, p, bound, hble, tl)
          }

def RcP.dag_tbl8_ok_weaken(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  stop_n: Nat, +b1: Nat, +b2: Nat,
  +hle: {Nat.is_lt(b1, 1n+b2) == True{} : Bool},
  ok: RcP.DagTbl8Ok(labs, mem, stop_n, b1)
) -> RcP.DagTbl8Ok(labs, mem, stop_n, b2):
  match stop_n:
    case 0n: Unit{}
    case 1n+(+p):
      match ok:
        case Tuple{hd, tl}:
          Tuple{
            RcP.val_rel_page0_weaken(labs, mem, Pg.Program.word(8n, RcP.nat_word(8n, p)),
              RcP.tbl_word_addr(RcP.nat_word(8n, p)), b1, b2, hle, hd),
            RcP.dag_tbl8_ok_weaken(labs, mem, p, b1, b2, hle, tl)
          }

def RcP.shl7_nat_word_eq_tbl(+v_n: Nat, hv_lt: {Nat.is_lt(v_n, RcP.pow2(8n)) == True{} : Bool}) ->
  {Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))) == RcP.tbl_word_addr(RcP.nat_word(8n, v_n)) : Word(64n)}:
  +b = RcP.nat_word(8n, v_n)
  +eb : {RcP.nat_word(64n, v_n) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)} =
    Equal.trans(Word(64n), RcP.nat_word(64n, v_n), RcP.nat_word(64n, Word.to_nat(8n, b)), Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
      Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n), v_n, Word.to_nat(8n, b), Equal.sym(Nat, Word.to_nat(8n, b), v_n, RcP.nat_word_to_nat_lt(8n, v_n, hv_lt))),
      Equal.trans(Word(64n), RcP.nat_word(64n, Word.to_nat(8n, b)), Sd.Word.resize(8n, 64n, b), Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
        RcP.nat_word_eq_resize(8n, 56n, {==}, b), RcP.nat_word_resize(8n, b, 56n)))
  Equal.cong(Word(64n), Word(64n), w => Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, w)),
    RcP.nat_word(64n, v_n), Sd.Word.cat(8n, 56n, b, Word.zero(56n)), eb)

def RcP.nat_double_add(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 2n+x, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), RcP.nat_double_add(p, b))

def RcP.nat_mul_one_r(n: Nat) -> {Nat.mul(n, 1n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.mul(p, 1n), p, RcP.nat_mul_one_r(p))

def RcP.nat_mul_double_r(a: Nat, +b: Nat) -> {Nat.double(Nat.mul(a, b)) == Nat.mul(a, Nat.double(b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.double(Nat.add(b, Nat.mul(p, b))),
        Nat.add(Nat.double(b), Nat.double(Nat.mul(p, b))), Nat.add(Nat.double(b), Nat.mul(p, Nat.double(b))),
        RcP.nat_double_add(b, Nat.mul(p, b)),
        Equal.cong(Nat, Nat, x => Nat.add(Nat.double(b), x), Nat.double(Nat.mul(p, b)), Nat.mul(p, Nat.double(b)), RcP.nat_mul_double_r(p, b)))

def RcP.nat_word_shl_n(s: Nat, +v_n: Nat) -> {Sm.Sem.shl_n(s, RcP.nat_word(64n, v_n)) == RcP.nat_word(64n, Nat.mul(v_n, RcP.pow2(s))) : Word(64n)}:
  match s:
    case 0n:
      Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n), v_n, Nat.mul(v_n, 1n), Equal.sym(Nat, Nat.mul(v_n, 1n), v_n, RcP.nat_mul_one_r(v_n)))
    case 1n+(+sp):
      Equal.trans(Word(64n),
        Sm.Sem.shl_n(sp, Word.shl(64n, RcP.nat_word(64n, v_n))),
        Sm.Sem.shl_n(sp, RcP.nat_word(64n, Nat.double(v_n))),
        RcP.nat_word(64n, Nat.mul(v_n, Nat.double(RcP.pow2(sp)))),
        Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shl_n(sp, w), Word.shl(64n, RcP.nat_word(64n, v_n)), RcP.nat_word(64n, Nat.double(v_n)), RcP.nat_word_shl(63n, v_n)),
        Equal.trans(Word(64n), Sm.Sem.shl_n(sp, RcP.nat_word(64n, Nat.double(v_n))),
          RcP.nat_word(64n, Nat.mul(Nat.double(v_n), RcP.pow2(sp))),
          RcP.nat_word(64n, Nat.mul(v_n, Nat.double(RcP.pow2(sp)))),
          RcP.nat_word_shl_n(sp, Nat.double(v_n)),
          Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n), Nat.mul(Nat.double(v_n), RcP.pow2(sp)), Nat.mul(v_n, Nat.double(RcP.pow2(sp))),
            RcP.nat_mul_double_l(v_n, RcP.pow2(sp)))))

def RcP.word_add_eq_nat_word(+k: Nat, +a: Word(k), +b: Word(k)) ->
  {Word.add(k, a, b) == RcP.nat_word(k, Nat.add(Word.to_nat(k, a), Word.to_nat(k, b))) : Word(k)}:
  +ea = Equal.sym(Word(k), RcP.nat_word(k, Word.to_nat(k, a)), a, RcP.nat_word_of_to_nat(k, a))
  +eb = Equal.sym(Word(k), RcP.nat_word(k, Word.to_nat(k, b)), b, RcP.nat_word_of_to_nat(k, b))
  Equal.trans(Word(k), Word.add(k, a, b),
    Word.add(k, RcP.nat_word(k, Word.to_nat(k, a)), RcP.nat_word(k, Word.to_nat(k, b))),
    RcP.nat_word(k, Nat.add(Word.to_nat(k, a), Word.to_nat(k, b))),
    Equal.trans(Word(k), Word.add(k, a, b), Word.add(k, RcP.nat_word(k, Word.to_nat(k, a)), b),
      Word.add(k, RcP.nat_word(k, Word.to_nat(k, a)), RcP.nat_word(k, Word.to_nat(k, b))),
      Equal.cong(Word(k), Word(k), x => Word.add(k, x, b), a, RcP.nat_word(k, Word.to_nat(k, a)), ea),
      Equal.cong(Word(k), Word(k), y => Word.add(k, RcP.nat_word(k, Word.to_nat(k, a)), y), b, RcP.nat_word(k, Word.to_nat(k, b)), eb)),
    RcP.nat_word_add(k, Word.to_nat(k, a), Word.to_nat(k, b)))

def RcP.word_add_assoc(+k: Nat, +a: Word(k), +b: Word(k), +c: Word(k)) ->
  {Word.add(k, Word.add(k, a, b), c) == Word.add(k, a, Word.add(k, b, c)) : Word(k)}:
  +an = Word.to_nat(k, a)
  +bn = Word.to_nat(k, b)
  +cn = Word.to_nat(k, c)
  +ea = Equal.sym(Word(k), RcP.nat_word(k, an), a, RcP.nat_word_of_to_nat(k, a))
  +ec = Equal.sym(Word(k), RcP.nat_word(k, cn), c, RcP.nat_word_of_to_nat(k, c))
  +el : {Word.add(k, Word.add(k, a, b), c) == RcP.nat_word(k, Nat.add(Nat.add(an, bn), cn)) : Word(k)} =
    Equal.trans(Word(k), Word.add(k, Word.add(k, a, b), c),
      Word.add(k, RcP.nat_word(k, Nat.add(an, bn)), RcP.nat_word(k, cn)),
      RcP.nat_word(k, Nat.add(Nat.add(an, bn), cn)),
      Equal.trans(Word(k), Word.add(k, Word.add(k, a, b), c),
        Word.add(k, RcP.nat_word(k, Nat.add(an, bn)), c),
        Word.add(k, RcP.nat_word(k, Nat.add(an, bn)), RcP.nat_word(k, cn)),
        Equal.cong(Word(k), Word(k), x => Word.add(k, x, c), Word.add(k, a, b), RcP.nat_word(k, Nat.add(an, bn)), RcP.word_add_eq_nat_word(k, a, b)),
        Equal.cong(Word(k), Word(k), y => Word.add(k, RcP.nat_word(k, Nat.add(an, bn)), y), c, RcP.nat_word(k, cn), ec)),
      RcP.nat_word_add(k, Nat.add(an, bn), cn))
  +er : {Word.add(k, a, Word.add(k, b, c)) == RcP.nat_word(k, Nat.add(an, Nat.add(bn, cn))) : Word(k)} =
    Equal.trans(Word(k), Word.add(k, a, Word.add(k, b, c)),
      Word.add(k, RcP.nat_word(k, an), RcP.nat_word(k, Nat.add(bn, cn))),
      RcP.nat_word(k, Nat.add(an, Nat.add(bn, cn))),
      Equal.trans(Word(k), Word.add(k, a, Word.add(k, b, c)),
        Word.add(k, RcP.nat_word(k, an), Word.add(k, b, c)),
        Word.add(k, RcP.nat_word(k, an), RcP.nat_word(k, Nat.add(bn, cn))),
        Equal.cong(Word(k), Word(k), x => Word.add(k, x, Word.add(k, b, c)), a, RcP.nat_word(k, an), ea),
        Equal.cong(Word(k), Word(k), y => Word.add(k, RcP.nat_word(k, an), y), Word.add(k, b, c), RcP.nat_word(k, Nat.add(bn, cn)), RcP.word_add_eq_nat_word(k, b, c))),
      RcP.nat_word_add(k, an, Nat.add(bn, cn)))
  Equal.trans(Word(k), Word.add(k, Word.add(k, a, b), c),
    RcP.nat_word(k, Nat.add(Nat.add(an, bn), cn)), Word.add(k, a, Word.add(k, b, c)),
    el,
    Equal.trans(Word(k), RcP.nat_word(k, Nat.add(Nat.add(an, bn), cn)),
      RcP.nat_word(k, Nat.add(an, Nat.add(bn, cn))), Word.add(k, a, Word.add(k, b, c)),
      Equal.cong(Nat, Word(k), n => RcP.nat_word(k, n), Nat.add(Nat.add(an, bn), cn), Nat.add(an, Nat.add(bn, cn)), BSp.BSp.nat_add_assoc(an, bn, cn)),
      Equal.sym(Word(k), Word.add(k, a, Word.add(k, b, c)), RcP.nat_word(k, Nat.add(an, Nat.add(bn, cn))), er)))

def RcP.shl7_step_w64(+v_n: Nat, +p_u: U32,
  +hv1_lt: {Nat.is_lt(1n+v_n, RcP.pow2(9n)) == True{} : Bool},
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))) : Word(64n)},
  +hp_le: {U32.is_le(p_u, 65535) == True{} : Bool}
) ->
  {Lo.Lower.w64(U32.add(p_u, 128)) == Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, 1n+v_n))) : Word(64n)} &
  {U32.to_nat(U32.add(p_u, 128)) == Nat.add(U32.to_nat(p_u), 128n) : Nat}:
  +hc128 = RcP.u32_high16_cout(p_u, 128, RcP.u32_le_65535_hi16(p_u, hp_le), {==})
  +en128 = RcP.u32_add_to_nat(p_u, 128, hc128)
  +ew128 = RcP.w64_u32_add(p_u, 128, hc128)
  +e_sh_add : {Word.add(64n, Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(128))
               == Sm.Sem.shl_n(7n, RcP.nat_word(64n, 1n+v_n)) : Word(64n)} =
    Equal.trans(Word(64n),
      Word.add(64n, Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n)), RcP.nat_word(64n, 128n)),
      RcP.nat_word(64n, Nat.add(Nat.mul(v_n, 128n), 128n)),
      Sm.Sem.shl_n(7n, RcP.nat_word(64n, 1n+v_n)),
      Equal.trans(Word(64n),
        Word.add(64n, Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n)), RcP.nat_word(64n, 128n)),
        Word.add(64n, RcP.nat_word(64n, Nat.mul(v_n, 128n)), RcP.nat_word(64n, 128n)),
        RcP.nat_word(64n, Nat.add(Nat.mul(v_n, 128n), 128n)),
        Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, RcP.nat_word(64n, 128n)),
          Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n)), RcP.nat_word(64n, Nat.mul(v_n, 128n)), RcP.nat_word_shl_n(7n, v_n)),
        RcP.nat_word_add(64n, Nat.mul(v_n, 128n), 128n)),
      Equal.trans(Word(64n),
        RcP.nat_word(64n, Nat.add(Nat.mul(v_n, 128n), 128n)),
        RcP.nat_word(64n, Nat.mul(1n+v_n, 128n)),
        Sm.Sem.shl_n(7n, RcP.nat_word(64n, 1n+v_n)),
        Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n),
          Nat.add(Nat.mul(v_n, 128n), 128n), Nat.add(128n, Nat.mul(v_n, 128n)),
          BSp.BSp.nat_add_comm(Nat.mul(v_n, 128n), 128n)),
        Equal.sym(Word(64n), Sm.Sem.shl_n(7n, RcP.nat_word(64n, 1n+v_n)), RcP.nat_word(64n, Nat.mul(1n+v_n, 128n)),
          RcP.nat_word_shl_n(7n, 1n+v_n))))
  (Equal.trans(Word(64n), Lo.Lower.w64(U32.add(p_u, 128)),
     Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(128)),
     Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, 1n+v_n))),
     Equal.sym(Word(64n), Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(128)), Lo.Lower.w64(U32.add(p_u, 128)), ew128),
     Equal.trans(Word(64n), Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(128)),
       Word.add(64n, Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))), Lo.Lower.w64(128)),
       Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, 1n+v_n))),
       Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(128)),
         Lo.Lower.w64(p_u), Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))), hp_eq),
       Equal.trans(Word(64n),
         Word.add(64n, Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))), Lo.Lower.w64(128)),
         Word.add(64n, Lo.Lower.w64(32768), Word.add(64n, Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(128))),
         Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, 1n+v_n))),
         RcP.word_add_assoc(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(128)),
         Equal.cong(Word(64n), Word(64n), w => Word.add(64n, Lo.Lower.w64(32768), w),
           Word.add(64n, Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(128)),
           Sm.Sem.shl_n(7n, RcP.nat_word(64n, 1n+v_n)), e_sh_add)))),
   en128)

def RcP.dag_level_okw_frame_below(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  +lvl: Nat, +base_u: U32, +stop_n: Nat, +bound: Nat,
  hble: RcP.MemBelow<m2, m1, bound>,
  ok: RcP.DagLevelOkW<labs, m1, lvl, base_u, stop_n, bound>
) -> RcP.DagLevelOkW<labs, m2, lvl, base_u, stop_n, bound>:
  RcP.DagLevelOkW.mk{
    RcP.dag_level_ok_frame_below(labs, m1, m2, lvl, base_u, stop_n, bound,
      RcP.mem_below_unwrap(m2, m1, bound, hble),
      RcP.dag_level_okw_unwrap(labs, m1, lvl, base_u, stop_n, bound, ok))}

def RcP.dag_level_okw_get(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>,
  +lvl: Nat, +base_u: U32, +stop_n: Nat, +bound: Nat, +w: Word(lvl),
  hlt: {Nat.is_lt(Word.to_nat(lvl, w), stop_n) == True{} : Bool},
  ok: RcP.DagLevelOkW<labs, mem, lvl, base_u, stop_n, bound>
) -> RcP.ValRelPage0(labs, mem,
       Word.add(64n, Lo.Lower.w64(base_u), Word.mul(64n, RcP.nat_word(64n, Word.to_nat(lvl, w)), Lo.Lower.w64(72))),
       Pg.Program.word(lvl, w), bound):
  RcP.dag_level_ok_get(labs, mem, lvl, base_u, stop_n, bound, w, hlt,
    RcP.dag_level_okw_unwrap(labs, mem, lvl, base_u, stop_n, bound, ok))

def RcP.dag_tbl8_okw_cons(
  +labs: List<&2, Lo.NameEntry>, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>,
  +v_n: Nat, +b1: Nat, +b2: Nat,
  hle: {Nat.is_lt(b1, 1n+b2) == True{} : Bool},
  hble: RcP.MemBelow<m2, m1, b1>,
  r_new: RcP.ValRelPage0(labs, m2, RcP.tbl_word_addr(RcP.nat_word(8n, v_n)), Pg.Program.word(8n, RcP.nat_word(8n, v_n)), b2),
  cur_ok: RcP.DagTbl8OkW<labs, m1, v_n, b1>
) -> RcP.DagTbl8OkW<labs, m2, 1n+v_n, b2>:
  RcP.DagTbl8OkW.mk{
    Tuple{r_new,
      RcP.dag_tbl8_ok_weaken(labs, m2, v_n, b1, b2, hle,
        RcP.dag_tbl8_ok_frame_below(labs, m1, m2, v_n, b1,
          RcP.mem_below_unwrap(m2, m1, b1, hble),
          RcP.dag_tbl8_okw_unwrap(labs, m1, v_n, b1, cur_ok)))}}

def RcP.nat_add_le_of_le_r(a: Nat, +b: Nat, +c: Nat, hbc: {Nat.is_lt(b, 1n+c) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, b), 1n+Nat.add(a, c)) == True{} : Bool}:
  match a:
    case 0n: hbc
    case 1n+p: RcP.nat_add_le_of_le_r(p, b, c, hbc)

def RcP.init_level8_step.pack(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +v_n: Nat, +p_u: U32, +p_next: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +x: Bool, +t: Word(7n), +v_hi: Word(63n),
  +hw_eq: {RcP.nat_word(8n, v_n) == WCon{x, t} : Word(8n)},
  +evw: {RcP.nat_word(64n, v_n) == WCon{x, v_hi} : Word(64n)},
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))) : Word(64n)},
  +ha0: {Sm.Sem.addr32(Lo.Lower.w64(p_u), 0) == U32.to_nat(p_u) : Nat},
  +hp_next_eq: {U32.to_nat(p_next) == Nat.add(U32.to_nat(p_u), 128n) : Nat},
  e_addr: BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
      Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
      Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
    regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)), mem}),
  step_out:
    BSp.BSp.ExecTo(~on_call, RcP.init_dag_step_stmt(tmp_base), Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)), mem,
      Sm.Bir.Step.cont{
        Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)), 6n+tmp_base, RcP.bit_addr(x)), 4n+tmp_base, Word.inc(64n, WCon{x, v_hi})),
        RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x), Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72))))}) &
    RcP.ValRelPage0(labs,
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x), Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
      Lo.Lower.w64(p_u), Pg.Program.word(8n, WCon{x, t}), U32.to_nat(p_next)) &
    BSp.BSp.MemAgreeBelow(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x), Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
      mem, Sm.Sem.addr32(Lo.Lower.w64(p_u), 0)) &
    RcP.MemAgreeAbove(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x), Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72)))),
      mem, Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 72n))
) ->
  BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
      RcP.init_dag_step_stmt(tmp_base)
    }, regs, mem,
    Sm.Bir.Step.cont{
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base,
        Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n)))),
        6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
        4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}) &
  RcP.ValRelPage0(labs,
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    Lo.Lower.w64(p_u), Pg.Program.word(8n, RcP.nat_word(8n, v_n)), U32.to_nat(p_next)) &
  RcP.MemBelow<
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_u)> &
  RcP.MemAgreeAbove(
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_next)):
  (e_step, (r_new, (hble, habv))) = step_out
  +s_addr = {Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
    Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
    Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}} : Ir.Bir.Stmt}
  +m_raw = RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x), Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72))))
  +e_both = BSp.BSp.exec_to_seq(~on_call, s_addr, RcP.init_dag_step_stmt(tmp_base), regs, mem,
    Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)), mem,
    Sm.Bir.Step.cont{
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)), 6n+tmp_base, RcP.bit_addr(x)), 4n+tmp_base, Word.inc(64n, WCon{x, v_hi})),
      m_raw},
    {==}, e_addr, e_step)
  +e_hd : {RcP.w_head(63n, RcP.nat_word(64n, v_n)) == x : Bool} =
    Equal.cong(Word(64n), Bool, w => RcP.w_head(63n, w), RcP.nat_word(64n, v_n), WCon{x, v_hi}, evw)
  +hle_72_pn : {Nat.is_lt(Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 72n), 1n+U32.to_nat(p_next)) == True{} : Bool} =
    %Equal.sym(Nat, Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), U32.to_nat(p_u), ha0) : {Nat.is_lt(Nat.add(_, 72n), 1n+U32.to_nat(p_next)) == True{} : Bool}
    %Equal.sym(Nat, U32.to_nat(p_next), Nat.add(U32.to_nat(p_u), 128n), hp_next_eq) : {Nat.is_lt(Nat.add(U32.to_nat(p_u), 72n), 1n+_) == True{} : Bool}
    RcP.nat_add_le_of_le_r(U32.to_nat(p_u), 72n, 128n, {==})
  +habv2 = RcP.mem_agree_above_weaken(m_raw, mem, Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 72n), U32.to_nat(p_next), hle_72_pn, habv)
  %hp_eq :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{s_addr, RcP.init_dag_step_stmt(tmp_base)}, regs, mem,
      Sm.Bir.Step.cont{
        Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, _),
          6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
          4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
        RcP.imm_wcon_mem(mem, _,
          RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
          Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}) &
    RcP.ValRelPage0(labs,
      RcP.imm_wcon_mem(mem, _,
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      Lo.Lower.w64(p_u), Pg.Program.word(8n, RcP.nat_word(8n, v_n)), U32.to_nat(p_next)) &
    RcP.MemBelow<
      RcP.imm_wcon_mem(mem, _,
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_u)> &
    RcP.MemAgreeAbove(
      RcP.imm_wcon_mem(mem, _,
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_next))
  %Equal.sym(Bool, RcP.w_head(63n, RcP.nat_word(64n, v_n)), x, e_hd) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{s_addr, RcP.init_dag_step_stmt(tmp_base)}, regs, mem,
      Sm.Bir.Step.cont{
        Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)),
          6n+tmp_base, RcP.bit_addr(_)),
          4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
        RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(_),
          Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}) &
    RcP.ValRelPage0(labs,
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(_),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      Lo.Lower.w64(p_u), Pg.Program.word(8n, RcP.nat_word(8n, v_n)), U32.to_nat(p_next)) &
    RcP.MemBelow<
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(_),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_u)> &
    RcP.MemAgreeAbove(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(_),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_next))
  %Equal.sym(Word(64n), RcP.nat_word(64n, v_n), WCon{x, v_hi}, evw) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{s_addr, RcP.init_dag_step_stmt(tmp_base)}, regs, mem,
      Sm.Bir.Step.cont{
        Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)),
          6n+tmp_base, RcP.bit_addr(x)),
          4n+tmp_base, Word.inc(64n, _)),
        RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
          Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, _), Lo.Lower.w64(72))))}) &
    RcP.ValRelPage0(labs,
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, _), Lo.Lower.w64(72)))),
      Lo.Lower.w64(p_u), Pg.Program.word(8n, RcP.nat_word(8n, v_n)), U32.to_nat(p_next)) &
    RcP.MemBelow<
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, _), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_u)> &
    RcP.MemAgreeAbove(
      RcP.imm_wcon_mem(mem, Lo.Lower.w64(p_u), RcP.bit_addr(x),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, _), Lo.Lower.w64(72)))),
      mem, U32.to_nat(p_next))
  %Equal.sym(Word(8n), RcP.nat_word(8n, v_n), WCon{x, t}, hw_eq) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.seq{s_addr, RcP.init_dag_step_stmt(tmp_base)}, regs, mem,
      Sm.Bir.Step.cont{
        Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base, Lo.Lower.w64(p_u)),
          6n+tmp_base, RcP.bit_addr(x)),
          4n+tmp_base, Word.inc(64n, WCon{x, v_hi})),
        m_raw}) &
    RcP.ValRelPage0(labs, m_raw, Lo.Lower.w64(p_u), Pg.Program.word(8n, _), U32.to_nat(p_next)) &
    RcP.MemBelow<m_raw, mem, U32.to_nat(p_u)> &
    RcP.MemAgreeAbove(m_raw, mem, U32.to_nat(p_next))
  (e_both, (r_new, (RcP.MemBelow.mk{(%ha0 : BSp.BSp.MemAgreeBelow(m_raw, mem, _); hble)}, habv2)))

def RcP.init_level8_step.go(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +v_n: Nat, +p_u: U32, +p_next: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +x: Bool, +t: Word(7n), +v_hi: Word(63n),
  +hw_eq: {RcP.nat_word(8n, v_n) == WCon{x, t} : Word(8n)},
  +evw: {RcP.nat_word(64n, v_n) == WCon{x, v_hi} : Word(64n)},
  +eshr: {Word.shr(64n, WCon{x, v_hi}) == RcP.nat_word(64n, Word.to_nat(7n, t)) : Word(64n)},
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))) : Word(64n)},
  +hp_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_u)) == Word.zero(3n) : Word(3n)},
  +hp_ge520: {Nat.is_lt(519n, U32.to_nat(p_u)) == True{} : Bool},
  +hp_le: {U32.is_le(p_u, 65535) == True{} : Bool},
  +hp_ge32768: {Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat(p_u)) == True{} : Bool},
  +hp_next_eq: {U32.to_nat(p_next) == Nat.add(U32.to_nat(p_u), 128n) : Nat},
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(13168) : Word(64n)},
  +hreg_v: {Sm.Sem.reg_get(regs, 4n+tmp_base) == RcP.nat_word(64n, v_n) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +prev_ok: RcP.DagLevelOkW<labs, mem, 7n, 13168, 128n, U32.to_nat(22384)>,
  props: {Sd.Word.low(3n, 61n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(24))) == Word.zero(3n) : Word(3n)} &
         {Sd.Word.low(3n, 61n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(48))) == Word.zero(3n) : Word(3n)} &
         {Sd.Word.is_zero(64n, Lo.Lower.w64(p_u)) == False{} : Bool} &
         {Sd.Word.is_zero(64n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(24))) == False{} : Bool} &
         {Sd.Word.is_zero(64n, Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(48))) == False{} : Bool} &
         {Sm.Sem.addr32(Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(24)), 0) == Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 24n) : Nat} &
         {Sm.Sem.addr32(Word.add(64n, Lo.Lower.w64(p_u), Lo.Lower.w64(48)), 0) == Nat.add(Sm.Sem.addr32(Lo.Lower.w64(p_u), 0), 48n) : Nat}
) ->
  BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
      RcP.init_dag_step_stmt(tmp_base)
    }, regs, mem,
    Sm.Bir.Step.cont{
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base,
        Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n)))),
        6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
        4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}) &
  RcP.ValRelPage0(labs,
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    Lo.Lower.w64(p_u), Pg.Program.word(8n, RcP.nat_word(8n, v_n)), U32.to_nat(p_next)) &
  RcP.MemBelow<
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_u)> &
  RcP.MemAgreeAbove(
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_next)):
  (hal1, (hal2, (hnn0, (hnn1, (hnn2, (ha1, ha2)))))) = props
  +p = Lo.Lower.w64(p_u)
  +ha0 = RcP.addr32_w64_u32(p_u)
  +r1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p)
  +e_addr_val : {Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, Sm.Sem.reg_get(regs, 4n+tmp_base))) == p : Word(64n)} =
    Equal.trans(Word(64n),
      Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, Sm.Sem.reg_get(regs, 4n+tmp_base))),
      Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))), p,
      Equal.cong(Word(64n), Word(64n), w => Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, w)),
        Sm.Sem.reg_get(regs, 4n+tmp_base), RcP.nat_word(64n, v_n), hreg_v),
      Equal.sym(Word(64n), p, Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))), hp_eq))
  +s_addr = {Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
    Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
    Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}} : Ir.Bir.Stmt}
  +e_addr = {(%e_addr_val : BSp.BSp.ExecTo(~on_call, s_addr, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 5n+tmp_base, _), mem});
    BSp.BSp.exec_to_set(~on_call, 5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
      Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
      Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}, regs, mem)) :
    BSp.BSp.ExecTo(~on_call, s_addr, regs, mem, Sm.Bir.Step.cont{r1, mem})}
  +hprev1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, 2n+tmp_base), Sm.Sem.reg_get(regs, 2n+tmp_base), Lo.Lower.w64(13168),
    Bp.BirP.reg_get_set_other(regs, 5n+tmp_base, 2n+tmp_base, p)(Bp.BirP.lt_ne(2n+tmp_base, 5n+tmp_base, BSp.BSp.nat_lt_plus(2n, 2n+tmp_base))), hreg_prev)
  +hv1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, 4n+tmp_base), RcP.nat_word(64n, v_n), WCon{x, v_hi},
    Equal.trans(Word(64n), Sm.Sem.reg_get(r1, 4n+tmp_base), Sm.Sem.reg_get(regs, 4n+tmp_base), RcP.nat_word(64n, v_n),
      Bp.BirP.reg_get_set_other(regs, 5n+tmp_base, 4n+tmp_base, p)(Bp.BirP.lt_ne(4n+tmp_base, 5n+tmp_base, Bp.BirP.lt_succ_self(4n+tmp_base))), hreg_v), evw)
  +haddr1 = Bp.BirP.reg_get_set_same(regs, 5n+tmp_base, p)
  +hp_ge352 : {Nat.is_lt(352n, 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool} =
    %Equal.sym(Nat, Sm.Sem.addr32(p, 0), U32.to_nat(p_u), ha0) : {Nat.is_lt(352n, 1n+_) == True{} : Bool}
    BSp.BSp.nat_le_trans(352n, U32.to_nat(32768), U32.to_nat(p_u), RcP.nat_le_of_u32(352, 32768, {==}), hp_ge32768)
  +hp_ge22384 : {Nat.is_lt(U32.to_nat(22384), 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool} =
    %Equal.sym(Nat, Sm.Sem.addr32(p, 0), U32.to_nat(p_u), ha0) : {Nat.is_lt(U32.to_nat(22384), 1n+_) == True{} : Bool}
    BSp.BSp.nat_le_trans(U32.to_nat(22384), U32.to_nat(32768), U32.to_nat(p_u), RcP.nat_le_of_u32(22384, 32768, {==}), hp_ge32768)
  +rbit_p0 = RcP.val_rel_page0_weaken(labs, mem, Pg.Program.bit(x), RcP.bit_addr(x), 352n, Sm.Sem.addr32(p, 0), hp_ge352,
    RcP.pick_bit_rel(labs, mem, x, rf_ok, rt_ok))
  +rtail_p0 : RcP.ValRelPage0(labs, mem,
                Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, WCon{x, v_hi}), Lo.Lower.w64(72))),
                Pg.Program.word(7n, t), Sm.Sem.addr32(p, 0)) =
    %Equal.sym(Word(64n), Word.shr(64n, WCon{x, v_hi}), RcP.nat_word(64n, Word.to_nat(7n, t)), eshr) :
      RcP.ValRelPage0(labs, mem, Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, _, Lo.Lower.w64(72))), Pg.Program.word(7n, t), Sm.Sem.addr32(p, 0))
    RcP.val_rel_page0_weaken(labs, mem, Pg.Program.word(7n, t),
      Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, RcP.nat_word(64n, Word.to_nat(7n, t)), Lo.Lower.w64(72))),
      U32.to_nat(22384), Sm.Sem.addr32(p, 0), hp_ge22384,
      RcP.dag_level_okw_get(labs, mem, 7n, 13168, 128n, U32.to_nat(22384), t, RcP.w_to_nat_lt_pow2(7n, t), prev_ok))
  +hge520_p : {Nat.is_lt(519n, Sm.Sem.addr32(p, 0)) == True{} : Bool} =
    (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), U32.to_nat(p_u), ha0) : {Nat.is_lt(519n, _) == True{} : Bool}; hp_ge520)
  +hfit_p : {Nat.is_lt(Nat.add(Sm.Sem.addr32(p, 0), 72n), 1n+U32.to_nat(p_next)) == True{} : Bool} =
    %Equal.sym(Nat, Sm.Sem.addr32(p, 0), U32.to_nat(p_u), ha0) : {Nat.is_lt(Nat.add(_, 72n), 1n+U32.to_nat(p_next)) == True{} : Bool}
    %Equal.sym(Nat, U32.to_nat(p_next), Nat.add(U32.to_nat(p_u), 128n), hp_next_eq) : {Nat.is_lt(Nat.add(U32.to_nat(p_u), 72n), 1n+_) == True{} : Bool}
    RcP.nat_add_le_of_le_r(U32.to_nat(p_u), 72n, 128n, {==})
  RcP.init_level8_step.pack(~on_call, labs, tmp_base, v_n, p_u, p_next, regs, mem,
    x, t, v_hi, hw_eq, evw, hp_eq, ha0, hp_next_eq, e_addr,
    RcP.init_dag_step_sound(~on_call, labs, hl_unit, hl_wcon, tmp_base, 7n, x, t, r1, mem,
      p, Lo.Lower.w64(13168), v_hi, U32.to_nat(p_next), hprev1, hv1, haddr1,
      hp_al, hal1, hal2, hnn0, hnn1, hnn2, hge520_p, ha1, ha2, hfit_p, rbit_p0, rtail_p0))

def RcP.init_level8_step.run(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +v_n: Nat, +p_u: U32, +p_next: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))) : Word(64n)},
  +hp_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_u)) == Word.zero(3n) : Word(3n)},
  +hp_ge520: {Nat.is_lt(519n, U32.to_nat(p_u)) == True{} : Bool},
  +hp_le: {U32.is_le(p_u, 65535) == True{} : Bool},
  +hp_ge32768: {Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat(p_u)) == True{} : Bool},
  +hp_next_eq: {U32.to_nat(p_next) == Nat.add(U32.to_nat(p_u), 128n) : Nat},
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(13168) : Word(64n)},
  +hreg_v: {Sm.Sem.reg_get(regs, 4n+tmp_base) == RcP.nat_word(64n, v_n) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +prev_ok: RcP.DagLevelOkW<labs, mem, 7n, 13168, 128n, U32.to_nat(22384)>,
  decomp: RcP.WordDecomp<7n, RcP.nat_word(8n, v_n), v_n>
) ->
  BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
      RcP.init_dag_step_stmt(tmp_base)
    }, regs, mem,
    Sm.Bir.Step.cont{
      Sm.Sem.reg_set(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, 5n+tmp_base,
        Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n)))),
        6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n)))),
        4n+tmp_base, Word.inc(64n, RcP.nat_word(64n, v_n))),
      RcP.imm_wcon_mem(mem,
        Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
        RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
        Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72))))}) &
  RcP.ValRelPage0(labs,
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    Lo.Lower.w64(p_u), Pg.Program.word(8n, RcP.nat_word(8n, v_n)), U32.to_nat(p_next)) &
  RcP.MemBelow<
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_u)> &
  RcP.MemAgreeAbove(
    RcP.imm_wcon_mem(mem,
      Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))),
      RcP.bit_addr(RcP.w_head(63n, RcP.nat_word(64n, v_n))),
      Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, RcP.nat_word(64n, v_n)), Lo.Lower.w64(72)))),
    mem, U32.to_nat(p_next)):
  match decomp:
    case RcP.WordDecomp.mk{+x, +t, +v_hi, +hw_eq, +evw, +eshr}:
      RcP.init_level8_step.go(~on_call, labs, hl_unit, hl_wcon, tmp_base, v_n, p_u, p_next,
        regs, mem, x, t, v_hi, hw_eq, evw, eshr, hp_eq, hp_al, hp_ge520, hp_le, hp_ge32768, hp_next_eq,
        hreg_prev, hreg_v, rf_ok, rt_ok, prev_ok, RcP.u32_add_72_props(p_u, hp_al, hp_ge520, hp_le))

def RcP.Level8WhileOut(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +p_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> Data:
  LP.LP.Exists2(List<&2, Word(64n)>, r_fin =>
  LP.LP.Exists2(List<&2, Word(8n)>, m_fin =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.init_level8_while_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{r_fin, m_fin}),
    LP.LP.And2(RcP.DagTbl8OkW<labs, m_fin, RcP.pow2(8n), RcP.PAGE0_END()>,
    LP.LP.And2(RcP.MemBelow<m_fin, mem, U32.to_nat(p_u)>,
    LP.LP.And2(RcP.MemAgreeAbove(m_fin, mem, RcP.PAGE0_END()),
               RcP.RegsAgreeBelow(r_fin, regs, tmp_base)))))))

def RcP.init_level8_while_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +v_n: Nat, +p_u: U32, +p_next: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r3: List<&2, Word(64n)>, +m1: List<&2, Word(8n)>,
  +hpn_le_end: {Nat.is_lt(U32.to_nat(p_next), 1n+RcP.PAGE0_END()) == True{} : Bool},
  +hp_le_pn: {Nat.is_lt(U32.to_nat(p_u), 1n+U32.to_nat(p_next)) == True{} : Bool},
  +hguard_nz: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}}, regs, mem)) == True{} : Bool},
  e_step: BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.seq{
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
      RcP.init_dag_step_stmt(tmp_base)
    }, regs, mem, Sm.Bir.Step.cont{r3, m1}),
  +hble_step: RcP.MemBelow<m1, mem, U32.to_nat(p_u)>,
  habv_step: RcP.MemAgreeAbove(m1, mem, U32.to_nat(p_next)),
  hreg_step: RcP.RegsAgreeBelow(r3, regs, tmp_base),
  rest_out: RcP.Level8WhileOut(~on_call, labs, tmp_base, p_next, r3, m1)
) -> RcP.Level8WhileOut(~on_call, labs, tmp_base, p_u, regs, mem):
  match rest_out:
    case Tuple{+r_fin, Tuple{+m_fin, Tuple{e_rest, Tuple{ok_fin, Tuple{hble_rest, Tuple{habv_rest, hreg_rest}}}}}}:
      +e_all = BSp.BSp.exec_to_while_step(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}},
        Ir.Bir.Stmt.seq{
          Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
            Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
          RcP.init_dag_step_stmt(tmp_base)
        }, regs, mem, r3, m1, Sm.Bir.Step.cont{r_fin, m_fin}, hguard_nz, {==}, e_step, e_rest)
      +hble_fin = RcP.mem_below_trans(m_fin, m1, mem, U32.to_nat(p_u),
        RcP.mem_below_weaken(m_fin, m1, U32.to_nat(p_u), U32.to_nat(p_next), hp_le_pn, hble_rest), hble_step)
      +habv_fin = Equal.trans(List<&2, Word(8n)>, RcP.mem_drop(RcP.PAGE0_END(), m_fin), RcP.mem_drop(RcP.PAGE0_END(), m1), RcP.mem_drop(RcP.PAGE0_END(), mem),
        habv_rest, RcP.mem_agree_above_weaken(m1, mem, U32.to_nat(p_next), RcP.PAGE0_END(), hpn_le_end, habv_step))
      +hreg_fin = RcP.regs_agree_below_trans(r_fin, r3, regs, tmp_base, hreg_rest, hreg_step)
      Tuple{r_fin, Tuple{m_fin, Tuple{e_all, Tuple{ok_fin, Tuple{hble_fin, Tuple{habv_fin, hreg_fin}}}}}}

def RcP.init_level8_while_sound.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +v_n: Nat, +p_u: U32, +p_next: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r3: List<&2, Word(64n)>, +m1: List<&2, Word(8n)>,
  +hpn_le_end: {Nat.is_lt(U32.to_nat(p_next), 1n+RcP.PAGE0_END()) == True{} : Bool},
  +hp_le_pn: {Nat.is_lt(U32.to_nat(p_u), 1n+U32.to_nat(p_next)) == True{} : Bool},
  +hguard_nz: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}}, regs, mem)) == True{} : Bool},
  hreg_step: RcP.RegsAgreeBelow(r3, regs, tmp_base),
  step_res:
    BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
          Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
        RcP.init_dag_step_stmt(tmp_base)
      }, regs, mem, Sm.Bir.Step.cont{r3, m1}) &
    RcP.ValRelPage0(labs, m1, Lo.Lower.w64(p_u), Pg.Program.word(8n, RcP.nat_word(8n, v_n)), U32.to_nat(p_next)) &
    RcP.MemBelow<m1, mem, U32.to_nat(p_u)> &
    RcP.MemAgreeAbove(m1, mem, U32.to_nat(p_next)),
  rest_fn:
    @+_: RcP.MemBelow<m1, mem, U32.to_nat(p_u)> ->
    RcP.ValRelPage0(labs, m1, Lo.Lower.w64(p_u), Pg.Program.word(8n, RcP.nat_word(8n, v_n)), U32.to_nat(p_next)) ->
    RcP.Level8WhileOut(~on_call, labs, tmp_base, p_next, r3, m1)
) -> RcP.Level8WhileOut(~on_call, labs, tmp_base, p_u, regs, mem):
  (e_step, (r_new, (+hble_step, habv_step))) = step_res
  RcP.init_level8_while_sound.join(~on_call, labs, tmp_base, v_n, p_u, p_next, regs, mem, r3, m1,
    hpn_le_end, hp_le_pn, hguard_nz, e_step, hble_step, habv_step, hreg_step, rest_fn(hble_step, r_new))

def RcP.regs_agree_below_lvl8_go(
  +tmp_base: Nat, +rem: Nat, +v_n: Nat, +regs: List<&2, Word(64n)>, n: Nat,
  +hle: {Nat.is_lt(n, 1n+tmp_base) == True{} : Bool}
) -> RcP.RegsAgreeBelow(RcP.init_level8_regs(tmp_base, rem, v_n, regs), regs, n):
  match n:
    case 0n: Unit{}
    case 1n+(+p):
      Tuple{
        RcP.init_level8_regs_other(tmp_base, rem, v_n, regs, p, BSp.BSp.nat_lt_trans(p, tmp_base, 4n+tmp_base, hle, BSp.BSp.nat_lt_plus(3n, tmp_base))),
        RcP.regs_agree_below_lvl8_go(tmp_base, rem, v_n, regs, p, BSp.BSp.nat_lt_trans(p, 1n+p, 1n+tmp_base, Bp.BirP.lt_succ_self(p), hle))
      }

def RcP.init_level8_while_sound.step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +r: Nat, +v_n: Nat, +p_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hv_lt: {Nat.is_lt(v_n, RcP.pow2(8n)) == True{} : Bool},
  +hv1_rem: {Nat.add(1n+v_n, r) == RcP.pow2(8n) : Nat},
  +hv_lt9: {Nat.is_lt(v_n, RcP.pow2(9n)) == True{} : Bool},
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))) : Word(64n)},
  +hp_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_u)) == Word.zero(3n) : Word(3n)},
  +hp_ge520: {Nat.is_lt(519n, U32.to_nat(p_u)) == True{} : Bool},
  +hp_ge32768: {Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat(p_u)) == True{} : Bool},
  +hp_end: {Nat.add(U32.to_nat(p_u), Nat.mul(1n+r, 128n)) == RcP.PAGE0_END() : Nat},
  +hp_le: {U32.is_le(p_u, 65535) == True{} : Bool},
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(13168) : Word(64n)},
  +hreg_v: {Sm.Sem.reg_get(regs, 4n+tmp_base) == RcP.nat_word(64n, v_n) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +prev_ok: RcP.DagLevelOkW<labs, mem, 7n, 13168, 128n, U32.to_nat(22384)>,
  +cur_ok: RcP.DagTbl8OkW<labs, mem, v_n, U32.to_nat(p_u)>,
  shl_step:
    {Lo.Lower.w64(U32.add(p_u, 128)) == Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, 1n+v_n))) : Word(64n)} &
    {U32.to_nat(U32.add(p_u, 128)) == Nat.add(U32.to_nat(p_u), 128n) : Nat},
  rec:
    @+p_next: U32 -> @+r3: List<&2, Word(64n)> -> @+m1: List<&2, Word(8n)> ->
    {Nat.add(1n+v_n, r) == RcP.pow2(8n) : Nat} ->
    {Lo.Lower.w64(p_next) == Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, 1n+v_n))) : Word(64n)} ->
    {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_next)) == Word.zero(3n) : Word(3n)} ->
    {Nat.is_lt(519n, U32.to_nat(p_next)) == True{} : Bool} ->
    {Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat(p_next)) == True{} : Bool} ->
    {Nat.add(U32.to_nat(p_next), Nat.mul(r, 128n)) == RcP.PAGE0_END() : Nat} ->
    {Sm.Sem.reg_get(r3, 2n+tmp_base) == Lo.Lower.w64(13168) : Word(64n)} ->
    {Sm.Sem.reg_get(r3, 4n+tmp_base) == RcP.nat_word(64n, 1n+v_n) : Word(64n)} ->
    RcP.ValRelPage0(labs, m1, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n) ->
    RcP.ValRelPage0(labs, m1, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n) ->
    RcP.DagLevelOkW<labs, m1, 7n, 13168, 128n, U32.to_nat(22384)> ->
    RcP.DagTbl8OkW<labs, m1, 1n+v_n, U32.to_nat(p_next)> ->
    RcP.Level8WhileOut(~on_call, labs, tmp_base, p_next, r3, m1)
) -> RcP.Level8WhileOut(~on_call, labs, tmp_base, p_u, regs, mem):
  (+hp_next_w, +hp_next_eq) = shl_step
  +p_next = U32.add(p_u, 128)
  +hpn_end : {Nat.add(U32.to_nat(p_next), Nat.mul(r, 128n)) == RcP.PAGE0_END() : Nat} =
    Equal.trans(Nat, Nat.add(U32.to_nat(p_next), Nat.mul(r, 128n)),
      Nat.add(U32.to_nat(p_u), Nat.add(128n, Nat.mul(r, 128n))), RcP.PAGE0_END(),
      Equal.trans(Nat, Nat.add(U32.to_nat(p_next), Nat.mul(r, 128n)),
        Nat.add(Nat.add(U32.to_nat(p_u), 128n), Nat.mul(r, 128n)),
        Nat.add(U32.to_nat(p_u), Nat.add(128n, Nat.mul(r, 128n))),
        Equal.cong(Nat, Nat, q => Nat.add(q, Nat.mul(r, 128n)), U32.to_nat(p_next), Nat.add(U32.to_nat(p_u), 128n), hp_next_eq),
        BSp.BSp.nat_add_assoc(U32.to_nat(p_u), 128n, Nat.mul(r, 128n))),
      hp_end)
  +hpn_le_end : {Nat.is_lt(U32.to_nat(p_next), 1n+RcP.PAGE0_END()) == True{} : Bool} =
    %hpn_end : {Nat.is_lt(U32.to_nat(p_next), 1n+_) == True{} : Bool}
    RcP.nat_add_le_r(U32.to_nat(p_next), Nat.mul(r, 128n))
  +hp_le_pn : {Nat.is_lt(U32.to_nat(p_u), 1n+U32.to_nat(p_next)) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(p_next), Nat.add(U32.to_nat(p_u), 128n), hp_next_eq) : {Nat.is_lt(U32.to_nat(p_u), 1n+_) == True{} : Bool}
    RcP.nat_add_le_r(U32.to_nat(p_u), 128n)
  +hc128 = RcP.u32_high16_cout(p_u, 128, RcP.u32_le_65535_hi16(p_u, hp_le), {==})
  +hpn_al : {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_next)) == Word.zero(3n) : Word(3n)} =
    %RcP.w64_u32_add(p_u, 128, hc128) : {Sd.Word.low(3n, 61n, _) == Word.zero(3n) : Word(3n)}
    RcP.low3_add_zero(Lo.Lower.w64(p_u), Lo.Lower.w64(128), hp_al, {==})
  +hpn_ge520 = BSp.BSp.nat_le_trans(520n, U32.to_nat(p_u), U32.to_nat(p_next), hp_ge520, hp_le_pn)
  +hpn_ge32768 = BSp.BSp.nat_le_trans(U32.to_nat(32768), U32.to_nat(p_u), U32.to_nat(p_next), hp_ge32768, hp_le_pn)
  +hcmp : {Cmp.is_lt(Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(256))) == True{} : Bool} =
    Equal.trans(Bool,
      Cmp.is_lt(Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(256))),
      Cmp.is_lt(Word.cmp(64n, RcP.nat_word(64n, v_n), RcP.nat_word(64n, RcP.pow2(8n)))), True{},
      Equal.cong(Word(64n), Bool, w => Cmp.is_lt(Word.cmp(64n, w, Lo.Lower.w64(256))), Sm.Sem.reg_get(regs, 4n+tmp_base), RcP.nat_word(64n, v_n), hreg_v),
      Equal.trans(Bool,
        Cmp.is_lt(Word.cmp(64n, RcP.nat_word(64n, v_n), RcP.nat_word(64n, RcP.pow2(8n)))),
        Cmp.is_lt(Nat.cmp(v_n, RcP.pow2(8n))), True{},
        Equal.cong(Cmp, Bool, c => Cmp.is_lt(c),
          Word.cmp(64n, RcP.nat_word(64n, v_n), RcP.nat_word(64n, RcP.pow2(8n))),
          Nat.cmp(v_n, RcP.pow2(8n)),
          RcP.cmp_w64_nat_lt(v_n, RcP.pow2(8n), hv_lt9, {==})),
        hv_lt))
  +hguard_nz : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}}, regs, mem)) == True{} : Bool} =
    %Equal.sym(Bool, Cmp.is_lt(Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(256))), True{}, hcmp) :
      {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(_)) == True{} : Bool}
    {==}
  +v_w = RcP.nat_word(64n, v_n)
  +p_w = Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, v_w))
  +r1 = Sm.Sem.reg_set(regs, 5n+tmp_base, p_w)
  +r2 = Sm.Sem.reg_set(r1, 6n+tmp_base, RcP.bit_addr(RcP.w_head(63n, v_w)))
  +r3 = Sm.Sem.reg_set(r2, 4n+tmp_base, Word.inc(64n, v_w))
  +m1 = RcP.imm_wcon_mem(mem, p_w, RcP.bit_addr(RcP.w_head(63n, v_w)), Word.add(64n, Lo.Lower.w64(13168), Word.mul(64n, Word.shr(64n, v_w), Lo.Lower.w64(72))))
  +hreg_prev3 = Equal.trans(Word(64n), Sm.Sem.reg_get(r3, 2n+tmp_base), Sm.Sem.reg_get(regs, 2n+tmp_base), Lo.Lower.w64(13168),
    RcP.init_level8_regs_other(tmp_base, 1n, v_n, regs, 2n+tmp_base, BSp.BSp.nat_lt_plus(1n, 2n+tmp_base)), hreg_prev)
  +hreg_v3 = Bp.BirP.reg_get_set_same(r2, 4n+tmp_base, Word.inc(64n, v_w))
  +decomp = RcP.nat_word_decomp_step(7n, 56n, {==}, v_n, RcP.nat_word(8n, v_n), {==}, hv_lt, {==})
  +ep_tbl : {Lo.Lower.w64(p_u) == RcP.tbl_word_addr(RcP.nat_word(8n, v_n)) : Word(64n)} =
    Equal.trans(Word(64n), Lo.Lower.w64(p_u), Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, v_w)), RcP.tbl_word_addr(RcP.nat_word(8n, v_n)),
      hp_eq, RcP.shl7_nat_word_eq_tbl(v_n, hv_lt))
  RcP.init_level8_while_sound.fin(~on_call, labs, tmp_base, v_n, p_u, p_next, regs, mem, r3, m1,
    hpn_le_end, hp_le_pn, hguard_nz,
    RcP.regs_agree_below_lvl8_go(tmp_base, 1n, v_n, regs, tmp_base, Bp.BirP.lt_succ_self(tmp_base)),
    RcP.init_level8_step.run(~on_call, labs, hl_unit, hl_wcon, tmp_base, v_n, p_u, p_next,
      regs, mem, hp_eq, hp_al, hp_ge520, hp_le, hp_ge32768, hp_next_eq,
      hreg_prev, hreg_v, rf_ok, rt_ok, prev_ok, decomp),
    +hble_step => r_new =>
      +hble_352 = RcP.mem_below_unwrap(m1, mem, 352n,
        RcP.mem_below_weaken(m1, mem, 352n, U32.to_nat(p_u),
          BSp.BSp.nat_le_trans(352n, U32.to_nat(32768), U32.to_nat(p_u), RcP.nat_le_of_u32(352, 32768, {==}), hp_ge32768), hble_step))
      +hble_22384 = RcP.mem_below_weaken(m1, mem, U32.to_nat(22384), U32.to_nat(p_u),
        BSp.BSp.nat_le_trans(U32.to_nat(22384), U32.to_nat(32768), U32.to_nat(p_u), RcP.nat_le_of_u32(22384, 32768, {==}), hp_ge32768), hble_step)
      +rf1 = RcP.val_rel_page0_frame_below(labs, mem, m1, Pg.Program.bit(False{}), Lo.Lower.w64(256), 352n, hble_352, rf_ok)
      +rt1 = RcP.val_rel_page0_frame_below(labs, mem, m1, Pg.Program.bit(True{}), Lo.Lower.w64(280), 352n, hble_352, rt_ok)
      +prev1 = RcP.dag_level_okw_frame_below(labs, mem, m1, 7n, 13168, 128n, U32.to_nat(22384), hble_22384, prev_ok)
      +cur1 = RcP.dag_tbl8_okw_cons(labs, mem, m1, v_n, U32.to_nat(p_u), U32.to_nat(p_next), hp_le_pn, hble_step,
        (%ep_tbl : RcP.ValRelPage0(labs, m1, _, Pg.Program.word(8n, RcP.nat_word(8n, v_n)), U32.to_nat(p_next)); r_new), cur_ok)
      rec(p_next, r3, m1, hv1_rem, hp_next_w, hpn_al, hpn_ge520, hpn_ge32768, hpn_end, hreg_prev3, hreg_v3, rf1, rt1, prev1, cur1))

def RcP.init_level8_while_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, rem: Nat, +v_n: Nat, +p_u: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hv_rem: {Nat.add(v_n, rem) == RcP.pow2(8n) : Nat},
  +hp_eq: {Lo.Lower.w64(p_u) == Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, RcP.nat_word(64n, v_n))) : Word(64n)},
  +hp_al: {Sd.Word.low(3n, 61n, Lo.Lower.w64(p_u)) == Word.zero(3n) : Word(3n)},
  +hp_ge520: {Nat.is_lt(519n, U32.to_nat(p_u)) == True{} : Bool},
  +hp_ge32768: {Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat(p_u)) == True{} : Bool},
  +hp_end: {Nat.add(U32.to_nat(p_u), Nat.mul(rem, 128n)) == RcP.PAGE0_END() : Nat},
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(13168) : Word(64n)},
  +hreg_v: {Sm.Sem.reg_get(regs, 4n+tmp_base) == RcP.nat_word(64n, v_n) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +prev_ok: RcP.DagLevelOkW<labs, mem, 7n, 13168, 128n, U32.to_nat(22384)>,
  +cur_ok: RcP.DagTbl8OkW<labs, mem, v_n, U32.to_nat(p_u)>
) -> RcP.Level8WhileOut(~on_call, labs, tmp_base, p_u, regs, mem):
  match rem:
    case 0n:
      +ev_eq : {v_n == RcP.pow2(8n) : Nat} =
        Equal.trans(Nat, v_n, Nat.add(v_n, 0n), RcP.pow2(8n), Equal.sym(Nat, Nat.add(v_n, 0n), v_n, RcP.nat_add_zero_r(v_n)), hv_rem)
      +ep_end_eq : {U32.to_nat(p_u) == RcP.PAGE0_END() : Nat} =
        Equal.trans(Nat, U32.to_nat(p_u), Nat.add(U32.to_nat(p_u), 0n), RcP.PAGE0_END(),
          Equal.sym(Nat, Nat.add(U32.to_nat(p_u), 0n), U32.to_nat(p_u), RcP.nat_add_zero_r(U32.to_nat(p_u))), hp_end)
      +hcmp : {Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(256)) == EQ{} : Cmp} =
        Equal.trans(Cmp, Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(256)),
          Word.cmp(64n, RcP.nat_word(64n, RcP.pow2(8n)), RcP.nat_word(64n, RcP.pow2(8n))), EQ{},
          Equal.cong(Word(64n), Cmp, w => Word.cmp(64n, w, Lo.Lower.w64(256)), Sm.Sem.reg_get(regs, 4n+tmp_base), RcP.nat_word(64n, RcP.pow2(8n)),
            Equal.trans(Word(64n), Sm.Sem.reg_get(regs, 4n+tmp_base), RcP.nat_word(64n, v_n), RcP.nat_word(64n, RcP.pow2(8n)),
              hreg_v, Equal.cong(Nat, Word(64n), n => RcP.nat_word(64n, n), v_n, RcP.pow2(8n), ev_eq))),
          LP.LP.word_cmp_refl(64n, RcP.nat_word(64n, RcP.pow2(8n))))
      +hguard_z : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}}, regs, mem)) == False{} : Bool} =
        %Equal.sym(Cmp, Word.cmp(64n, Sm.Sem.reg_get(regs, 4n+tmp_base), Lo.Lower.w64(256)), EQ{}, hcmp) :
          {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(_))) == False{} : Bool}
        {==}
      +e_done = BSp.BSp.exec_to_while_done(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}},
        Ir.Bir.Stmt.seq{
          Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
            Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{4n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
          RcP.init_dag_step_stmt(tmp_base)
        }, regs, mem, hguard_z)
      +ok_done : RcP.DagTbl8OkW<labs, mem, RcP.pow2(8n), RcP.PAGE0_END()> =
        %ev_eq : RcP.DagTbl8OkW<labs, mem, _, RcP.PAGE0_END()>
        %ep_end_eq : RcP.DagTbl8OkW<labs, mem, v_n, _>
        cur_ok
      Tuple{regs, Tuple{mem, Tuple{e_done, Tuple{ok_done, Tuple{RcP.mem_below_refl(mem, U32.to_nat(p_u)), Tuple{{==}, RcP.regs_agree_below_refl(regs, tmp_base)}}}}}}
    case 1n+(+r):
      +hv_lt : {Nat.is_lt(v_n, RcP.pow2(8n)) == True{} : Bool} =
        %hv_rem : {Nat.is_lt(v_n, _) == True{} : Bool}
        RcP.nat_add_pos_lt(v_n, r)
      +hv1_rem : {Nat.add(1n+v_n, r) == RcP.pow2(8n) : Nat} =
        Equal.trans(Nat, Nat.add(1n+v_n, r), Nat.add(v_n, 1n+r), RcP.pow2(8n),
          Equal.sym(Nat, Nat.add(v_n, 1n+r), 1n+Nat.add(v_n, r), LP.LP.nat_add_succ_r(v_n, r)), hv_rem)
      +hv1_lt9 : {Nat.is_lt(1n+v_n, RcP.pow2(9n)) == True{} : Bool} =
        BSp.BSp.nat_le_trans(1n+v_n, RcP.pow2(8n), 511n,
          (%hv1_rem : {Nat.is_lt(1n+v_n, 1n+_) == True{} : Bool}; RcP.nat_add_le_r(1n+v_n, r)), {==})
      +hv_lt9 : {Nat.is_lt(v_n, RcP.pow2(9n)) == True{} : Bool} =
        BSp.BSp.nat_lt_trans(v_n, 1n+v_n, RcP.pow2(9n), Bp.BirP.lt_succ_self(v_n), hv1_lt9)
      +hp_lt_end : {Nat.is_lt(U32.to_nat(p_u), RcP.PAGE0_END()) == True{} : Bool} =
        %hp_end : {Nat.is_lt(U32.to_nat(p_u), _) == True{} : Bool}
        RcP.nat_add_pos_lt(U32.to_nat(p_u), Nat.add(127n, Nat.mul(r, 128n)))
      +hp_le : {U32.is_le(p_u, 65535) == True{} : Bool} =
        RcP.u32_le_of_nat_lt(p_u, 65535,
          (%Equal.sym(Nat, U32.to_nat(65536), 1n+U32.to_nat(65535), RcP.u32_to_nat_add_eq(65535, 1, 65536, {==}, {==}, {==})) :
            {Nat.is_lt(U32.to_nat(p_u), _) == True{} : Bool}; hp_lt_end))
      RcP.init_level8_while_sound.step(~on_call, labs, hl_unit, hl_wcon, tmp_base, r, v_n, p_u, regs, mem,
        hv_lt, hv1_rem, hv_lt9, hp_eq, hp_al, hp_ge520, hp_ge32768, hp_end, hp_le, hreg_prev, hreg_v, rf_ok, rt_ok, prev_ok, cur_ok,
        RcP.shl7_step_w64(v_n, p_u, hv1_lt9, hp_eq, hp_le),
        p_next => r3 => m1 => hv1r => hp1w => hp1al => hp1ge => hp1g32 => hp1e => hrp => hrv => rf1 => rt1 => pr1 => cu1 =>
          RcP.init_level8_while_sound(~on_call, labs, hl_unit, hl_wcon, tmp_base, r, 1n+v_n, p_next, r3, m1,
            hv1r, hp1w, hp1al, hp1ge, hp1g32, hp1e, hrp, hrv, rf1, rt1, pr1, cu1))

def RcP.init_level8_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.seq{
    Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
    RcP.init_level8_while_stmt(tmp_base)
  }

def RcP.Level8Out(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> Data:
  LP.LP.Exists2(List<&2, Word(64n)>, r_fin =>
  LP.LP.Exists2(List<&2, Word(8n)>, m_fin =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.init_level8_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{r_fin, m_fin}),
    LP.LP.And2(RcP.DagTbl8OkW<labs, m_fin, RcP.pow2(8n), RcP.PAGE0_END()>,
    LP.LP.And2(RcP.MemBelow<m_fin, mem, U32.to_nat(32768)>,
    LP.LP.And2(RcP.MemAgreeAbove(m_fin, mem, RcP.PAGE0_END()),
               RcP.RegsAgreeBelow(r_fin, regs, tmp_base)))))))

def RcP.init_level8_sound.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r0: List<&2, Word(64n)>,
  e_set: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, regs, mem, Sm.Bir.Step.cont{r0, mem}),
  hreg0: RcP.RegsAgreeBelow(r0, regs, tmp_base),
  w_out: RcP.Level8WhileOut(~on_call, labs, tmp_base, 32768, r0, mem)
) -> RcP.Level8Out(~on_call, labs, tmp_base, regs, mem):
  match w_out:
    case Tuple{+r_fin, Tuple{+m_fin, Tuple{e_w, Tuple{ok8, Tuple{hble, Tuple{habv, hreg_w}}}}}}:
      +e_all = BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
        RcP.init_level8_while_stmt(tmp_base), regs, mem, r0, mem, Sm.Bir.Step.cont{r_fin, m_fin}, {==}, e_set, e_w)
      +hreg_all = RcP.regs_agree_below_trans(r_fin, r0, regs, tmp_base, hreg_w, hreg0)
      Tuple{r_fin, Tuple{m_fin, Tuple{e_all, Tuple{ok8, Tuple{hble, Tuple{habv, hreg_all}}}}}}

# Theorem 5.8: Full Level-8 256-entry immortal `Word(8n)` table initialization (`[32768..65536)`).
def RcP.init_level8_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hreg_prev: {Sm.Sem.reg_get(regs, 2n+tmp_base) == Lo.Lower.w64(13168) : Word(64n)},
  +rf_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_ok: RcP.ValRelPage0(labs, mem, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +prev_ok: RcP.DagLevelOkW<labs, mem, 7n, 13168, 128n, U32.to_nat(22384)>
) -> RcP.Level8Out(~on_call, labs, tmp_base, regs, mem):
  +r0 = Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n))
  +hprev0 = Equal.trans(Word(64n), Sm.Sem.reg_get(r0, 2n+tmp_base), Sm.Sem.reg_get(regs, 2n+tmp_base), Lo.Lower.w64(13168),
    Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, 2n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(2n+tmp_base, 4n+tmp_base, BSp.BSp.nat_lt_plus(1n, 2n+tmp_base))), hreg_prev)
  +hv0 = Bp.BirP.reg_get_set_same(regs, 4n+tmp_base, Word.zero(64n))
  +hp0_end : {Nat.add(U32.to_nat(32768), Nat.mul(RcP.pow2(8n), 128n)) == RcP.PAGE0_END() : Nat} =
    Equal.trans(Nat, Nat.add(U32.to_nat(32768), Nat.mul(RcP.pow2(8n), 128n)),
      Nat.add(U32.to_nat(32768), U32.to_nat(32768)), U32.to_nat(65536),
      Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(32768), x), Nat.mul(RcP.pow2(8n), 128n), U32.to_nat(32768), RcP.mul128_p8()),
      RcP.u32_to_nat_add_eq(32768, 32768, 65536, {==}, {==}, {==}))
  +hp0_eq : {Lo.Lower.w64(32768) == Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, Word.zero(64n))) : Word(64n)} =
    Equal.sym(Word(64n), Word.add(64n, Lo.Lower.w64(32768), Word.zero(64n)), Lo.Lower.w64(32768), RcP.word_add_zero_r(64n, Lo.Lower.w64(32768)))
  RcP.init_level8_sound.fin(~on_call, labs, tmp_base, regs, mem, r0,
    BSp.BSp.exec_to_set(~on_call, 4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, regs, mem),
    RcP.regs_agree_below_set_ge(regs, 4n+tmp_base, Word.zero(64n), tmp_base, BSp.BSp.nat_lt_plus(4n, tmp_base)),
    RcP.init_level8_while_sound(~on_call, labs, hl_unit, hl_wcon, tmp_base, RcP.pow2(8n), 0n, 32768, r0, mem,
      {==}, hp0_eq, {==}, RcP.nat_lt_of_u32_lt(519, 32768, {==}), Bp.BirP.lt_succ_self(U32.to_nat(32768)), hp0_end,
      hprev0, hv0, rf_ok, rt_ok, prev_ok, RcP.DagTbl8OkW.mk{Unit{}}))

def RcP.InitDagOut(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>
) -> Data:
  LP.LP.Exists2(List<&2, Word(64n)>, r_fin =>
  LP.LP.Exists2(List<&2, Word(8n)>, m_fin =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_init_word_dag(tmp_base), regs, mem, Sm.Bir.Step.cont{r_fin, m_fin}),
    LP.LP.And2(RcP.WordDagOk<labs, m_fin>,
    LP.LP.And2(RcP.MemBelow<m_fin, mem, 256n>,
    LP.LP.And2(RcP.MemAgreeAbove(m_fin, mem, RcP.PAGE0_END()),
               RcP.RegsAgreeBelow(r_fin, regs, tmp_base)))))))

def RcP.init_word_dag_scalars_chain(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +rest: Ir.Bir.Stmt, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r_out: List<&2, Word(64n)>, +m_out: List<&2, Word(8n)>,
  e_rest: BSp.BSp.ExecTo(~on_call, rest, regs, RcP.init_word_dag_scalars_mem(mem), Sm.Bir.Step.cont{r_out, m_out})
) ->
  BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.seq{
      Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(256)}, Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
      Ir.Bir.Stmt.seq{
        Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(280)}, Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
        Ir.Bir.Stmt.seq{
          Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(304)}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.seq{
            Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(328)}, Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
            rest}}}},
    regs, mem, Sm.Bir.Step.cont{r_out, m_out}):
  +u = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab())
  +vf = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.false()), Vl.Val.tag.lab())
  +vt = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.true()), Vl.Val.tag.lab())
  +vw = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.wnil()), Vl.Val.tag.lab())
  +vn = Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab())
  +m1 = RcP.imm_tup_mem(mem, Lo.Lower.w64(256), vf, u)
  +m2 = RcP.imm_tup_mem(m1, Lo.Lower.w64(280), vt, u)
  +m3 = RcP.imm_tup_mem(m2, Lo.Lower.w64(304), vw, u)
  +m4 = RcP.imm_tup_mem(m3, Lo.Lower.w64(328), vn, u)
  +s1 = Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(256)}, Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  +s2 = Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(280)}, Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  +s3 = Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(304)}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  +s4 = Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(328)}, Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()))
  +e1 = RcP.emit_write_imm_tup_exec(~on_call, Ir.Bir.Expr.const64{Lo.Lower.w64(256)}, Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs, mem, Lo.Lower.w64(256), vf, u, {==}, {==}, {==}, {==}, {==})
  +e2 = RcP.emit_write_imm_tup_exec(~on_call, Ir.Bir.Expr.const64{Lo.Lower.w64(280)}, Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs, m1, Lo.Lower.w64(280), vt, u, {==}, {==}, {==}, {==}, {==})
  +e3 = RcP.emit_write_imm_tup_exec(~on_call, Ir.Bir.Expr.const64{Lo.Lower.w64(304)}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs, m2, Lo.Lower.w64(304), vw, u, {==}, {==}, {==}, {==}, {==})
  +e4 = RcP.emit_write_imm_tup_exec(~on_call, Ir.Bir.Expr.const64{Lo.Lower.w64(328)}, Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs, m3, Lo.Lower.w64(328), vn, u, {==}, {==}, {==}, {==}, {==})
  +out : Sm.Bir.Step = Sm.Bir.Step.cont{r_out, m_out}
  BSp.BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, Ir.Bir.Stmt.seq{s3, Ir.Bir.Stmt.seq{s4, rest}}}, regs, mem, regs, m1, out, {==}, e1,
    BSp.BSp.exec_to_seq(~on_call, s2, Ir.Bir.Stmt.seq{s3, Ir.Bir.Stmt.seq{s4, rest}}, regs, m1, regs, m2, out, {==}, e2,
      BSp.BSp.exec_to_seq(~on_call, s3, Ir.Bir.Stmt.seq{s4, rest}, regs, m2, regs, m3, out, {==}, e3,
        BSp.BSp.exec_to_seq(~on_call, s4, rest, regs, m3, regs, m4, out, {==}, e4, e_rest))))

def RcP.init_word_dag_first_run.fin2(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r1: List<&2, Word(64n)>, +m1: List<&2, Word(8n)>,
  +hz: {Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)) == True{} : Bool},
  +hb_sc: RcP.MemBelow<RcP.init_word_dag_scalars_mem(mem), mem, 256n>,
  +ha_sc: RcP.MemAgreeAbove(RcP.init_word_dag_scalars_mem(mem), mem, 352n),
  +rf1: RcP.ValRelPage0(labs, m1, Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt1: RcP.ValRelPage0(labs, m1, Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +rw1: RcP.ValRelPage0(labs, m1, Lo.Lower.w64(304), Pg.Program.word(0n, WNil{}), 352n),
  +rn1: RcP.ValRelPage0(labs, m1, Lo.Lower.w64(328), Pg.Program.bytes([]), 352n),
  e17: BSp.BSp.ExecTo(~on_call, RcP.init_levels_1_7_stmt(tmp_base), regs, RcP.init_word_dag_scalars_mem(mem), Sm.Bir.Step.cont{r1, m1}),
  +hb17: RcP.MemBelow<m1, RcP.init_word_dag_scalars_mem(mem), U32.to_nat(4096)>,
  +ha17: RcP.MemAgreeAbove(m1, RcP.init_word_dag_scalars_mem(mem), U32.to_nat(22384)),
  hreg17: RcP.RegsAgreeBelow(r1, regs, tmp_base),
  l8_out: RcP.Level8Out(~on_call, labs, tmp_base, r1, m1)
) -> RcP.InitDagOut(~on_call, labs, tmp_base, regs, mem):
  match l8_out:
    case Tuple{+r2, Tuple{+m2, Tuple{e8, Tuple{ok8, Tuple{+hb8, Tuple{ha8, hreg8}}}}}}:
      +m3 = Sm.Sem.store64(m2, 512n, Lo.Lower.w64(1))
      +s_flg = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.const64{Lo.Lower.w64(512)}, 0, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}} : Ir.Bir.Stmt}
      +e_flg = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.const64{Lo.Lower.w64(512)}, 0, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, r2, m2)
      +e_tail = BSp.BSp.exec_to_seq(~on_call, RcP.init_levels_1_7_stmt(tmp_base),
        Ir.Bir.Stmt.seq{RcP.init_level8_stmt(tmp_base), s_flg},
        regs, RcP.init_word_dag_scalars_mem(mem), r1, m1, Sm.Bir.Step.cont{r2, m3}, {==}, e17,
        BSp.BSp.exec_to_seq(~on_call, RcP.init_level8_stmt(tmp_base), s_flg,
          r1, m1, r2, m2, Sm.Bir.Step.cont{r2, m3}, {==}, e8, e_flg))
      +e_then = RcP.init_word_dag_scalars_chain(~on_call,
        Ir.Bir.Stmt.seq{RcP.init_levels_1_7_stmt(tmp_base), Ir.Bir.Stmt.seq{RcP.init_level8_stmt(tmp_base), s_flg}},
        regs, mem, r2, m3, e_tail)
      +hcond = Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)),
        Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)), True{}, hz)
      +e_if = BSp.BSp.exec_to_if_true(~on_call,
        Ir.Bir.Expr.eqz{Ir.Bir.Expr.load64{Ir.Bir.Expr.const64{Lo.Lower.w64(512)}, 0}},
        Ir.Bir.Stmt.seq{
          Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(256)}, Lo.Lower.imm_lab(Lo.Lower.lab.false()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.seq{
            Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(280)}, Lo.Lower.imm_lab(Lo.Lower.lab.true()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
            Ir.Bir.Stmt.seq{
              Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(304)}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
              Ir.Bir.Stmt.seq{
                Rc.Rc.emit_write_imm_tup(Ir.Bir.Expr.const64{Lo.Lower.w64(328)}, Lo.Lower.imm_lab(Lo.Lower.lab.nil()), Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
                Ir.Bir.Stmt.seq{RcP.init_levels_1_7_stmt(tmp_base), Ir.Bir.Stmt.seq{RcP.init_level8_stmt(tmp_base), s_flg}}}}}},
        Ir.Bir.Stmt.nop{}, regs, mem, Sm.Bir.Step.cont{r2, m3}, hcond, e_then)
      +hble8_352 = RcP.mem_below_unwrap(m2, m1, 352n,
        RcP.mem_below_weaken(m2, m1, 352n, U32.to_nat(32768), RcP.nat_le_of_u32(352, 32768, {==}), hb8))
      +hlo_512 = RcP.store64_agree_below(m2, 512n, Lo.Lower.w64(1), 512n, {==})
      +hhi_520 = RcP.store64_agree_above(m2, 512n, Lo.Lower.w64(1), 520n, {==})
      +h352_end = RcP.nat_le_of_u32(352, 65536, {==})
      +rf3 = RcP.val_rel_bound_weaken(labs, m3, Pg.Program.bit(False{}), Lo.Lower.w64(256), 352n, RcP.PAGE0_END(), h352_end,
        RcP.val_rel_page0_to_bound(labs, m3, Pg.Program.bit(False{}), Lo.Lower.w64(256), 352n,
          RcP.val_rel_page0_frame_512(labs, m2, m3, Pg.Program.bit(False{}), Lo.Lower.w64(256), 352n, hlo_512, hhi_520,
            RcP.val_rel_page0_frame_below(labs, m1, m2, Pg.Program.bit(False{}), Lo.Lower.w64(256), 352n, hble8_352, rf1))))
      +rt3 = RcP.val_rel_bound_weaken(labs, m3, Pg.Program.bit(True{}), Lo.Lower.w64(280), 352n, RcP.PAGE0_END(), h352_end,
        RcP.val_rel_page0_to_bound(labs, m3, Pg.Program.bit(True{}), Lo.Lower.w64(280), 352n,
          RcP.val_rel_page0_frame_512(labs, m2, m3, Pg.Program.bit(True{}), Lo.Lower.w64(280), 352n, hlo_512, hhi_520,
            RcP.val_rel_page0_frame_below(labs, m1, m2, Pg.Program.bit(True{}), Lo.Lower.w64(280), 352n, hble8_352, rt1))))
      +rw3 = RcP.val_rel_bound_weaken(labs, m3, Pg.Program.word(0n, WNil{}), Lo.Lower.w64(304), 352n, RcP.PAGE0_END(), h352_end,
        RcP.val_rel_page0_to_bound(labs, m3, Pg.Program.word(0n, WNil{}), Lo.Lower.w64(304), 352n,
          RcP.val_rel_page0_frame_512(labs, m2, m3, Pg.Program.word(0n, WNil{}), Lo.Lower.w64(304), 352n, hlo_512, hhi_520,
            RcP.val_rel_page0_frame_below(labs, m1, m2, Pg.Program.word(0n, WNil{}), Lo.Lower.w64(304), 352n, hble8_352, rw1))))
      +rn3 = RcP.val_rel_bound_weaken(labs, m3, Pg.Program.bytes([]), Lo.Lower.w64(328), 352n, RcP.PAGE0_END(), h352_end,
        RcP.val_rel_page0_to_bound(labs, m3, Pg.Program.bytes([]), Lo.Lower.w64(328), 352n,
          RcP.val_rel_page0_frame_512(labs, m2, m3, Pg.Program.bytes([]), Lo.Lower.w64(328), 352n, hlo_512, hhi_520,
            RcP.val_rel_page0_frame_below(labs, m1, m2, Pg.Program.bytes([]), Lo.Lower.w64(328), 352n, hble8_352, rn1))))
      +rtbl3 = RcP.dag_tbl8_to_bound_frame_512(labs, m2, m3, RcP.pow2(8n), RcP.PAGE0_END(), hlo_512, hhi_520,
        RcP.dag_tbl8_okw_unwrap(labs, m2, RcP.pow2(8n), RcP.PAGE0_END(), ok8))
      +hflg3 : {Sd.Word.is_zero(64n, Sm.Sem.load64(m3, 512n)) == False{} : Bool} =
        Equal.cong(Word(64n), Bool, w => Sd.Word.is_zero(64n, w),
          Sm.Sem.load64(m3, 512n), Lo.Lower.w64(1), Bp.BirP.load64_store64_same(m2, 512n, Lo.Lower.w64(1)))
      +hdag3 : RcP.WordDagOk<labs, m3> = RcP.WordDagOk.mk{hflg3, rf3, rt3, rw3, rn3, rtbl3}
      +hble_256 = RcP.mem_below_trans(m3, m2, mem, 256n,
        RcP.mem_below_weaken(m3, m2, 256n, 512n, {==}, RcP.MemBelow.mk{hlo_512}),
        RcP.mem_below_trans(m2, m1, mem, 256n,
          RcP.mem_below_weaken(m2, m1, 256n, U32.to_nat(32768), RcP.nat_le_of_u32(256, 32768, {==}), hb8),
          RcP.mem_below_trans(m1, RcP.init_word_dag_scalars_mem(mem), mem, 256n,
            RcP.mem_below_weaken(m1, RcP.init_word_dag_scalars_mem(mem), 256n, U32.to_nat(4096), RcP.nat_le_of_u32(256, 4096, {==}), hb17),
            hb_sc)))
      +habv_end = RcP.mem_agree_above_trans(m3, m2, mem, RcP.PAGE0_END(),
        RcP.mem_agree_above_weaken(m3, m2, 520n, RcP.PAGE0_END(), RcP.nat_le_of_u32(520, 65536, {==}), hhi_520),
        RcP.mem_agree_above_trans(m2, m1, mem, RcP.PAGE0_END(), ha8,
          RcP.mem_agree_above_trans(m1, RcP.init_word_dag_scalars_mem(mem), mem, RcP.PAGE0_END(),
            RcP.mem_agree_above_weaken(m1, RcP.init_word_dag_scalars_mem(mem), U32.to_nat(22384), RcP.PAGE0_END(),
              RcP.nat_le_of_u32(22384, 65536, {==}), ha17),
            RcP.mem_agree_above_weaken(RcP.init_word_dag_scalars_mem(mem), mem, 352n, RcP.PAGE0_END(), h352_end, ha_sc))))
      +hreg_all = RcP.regs_agree_below_trans(r2, r1, regs, tmp_base, hreg8, hreg17)
      Tuple{r2, Tuple{m3, Tuple{e_if, Tuple{hdag3, Tuple{hble_256, Tuple{habv_end, hreg_all}}}}}}

def RcP.init_word_dag_first_run.fin1(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hz: {Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)) == True{} : Bool},
  +rf_sc: RcP.ValRelPage0(labs, RcP.init_word_dag_scalars_mem(mem), Lo.Lower.w64(256), Pg.Program.bit(False{}), 352n),
  +rt_sc: RcP.ValRelPage0(labs, RcP.init_word_dag_scalars_mem(mem), Lo.Lower.w64(280), Pg.Program.bit(True{}), 352n),
  +rw_sc: RcP.ValRelPage0(labs, RcP.init_word_dag_scalars_mem(mem), Lo.Lower.w64(304), Pg.Program.word(0n, WNil{}), 352n),
  +rn_sc: RcP.ValRelPage0(labs, RcP.init_word_dag_scalars_mem(mem), Lo.Lower.w64(328), Pg.Program.bytes([]), 352n),
  +hb_sc: RcP.MemBelow<RcP.init_word_dag_scalars_mem(mem), mem, 256n>,
  +ha_sc: RcP.MemAgreeAbove(RcP.init_word_dag_scalars_mem(mem), mem, 352n),
  l17_out: RcP.Levels17Out(~on_call, labs, tmp_base, regs, RcP.init_word_dag_scalars_mem(mem))
) -> RcP.InitDagOut(~on_call, labs, tmp_base, regs, mem):
  match l17_out:
    case Tuple{+r1, Tuple{+m1, Tuple{e17, Tuple{ok7, Tuple{+hb17, Tuple{ha17, Tuple{hreg17, hprev1}}}}}}}:
      +hble17_352 = RcP.mem_below_unwrap(m1, RcP.init_word_dag_scalars_mem(mem), 352n,
        RcP.mem_below_weaken(m1, RcP.init_word_dag_scalars_mem(mem), 352n, U32.to_nat(4096), RcP.nat_le_of_u32(352, 4096, {==}), hb17))
      +rf1 = RcP.val_rel_page0_frame_below(labs, RcP.init_word_dag_scalars_mem(mem), m1, Pg.Program.bit(False{}), Lo.Lower.w64(256), 352n, hble17_352, rf_sc)
      +rt1 = RcP.val_rel_page0_frame_below(labs, RcP.init_word_dag_scalars_mem(mem), m1, Pg.Program.bit(True{}), Lo.Lower.w64(280), 352n, hble17_352, rt_sc)
      +rw1 = RcP.val_rel_page0_frame_below(labs, RcP.init_word_dag_scalars_mem(mem), m1, Pg.Program.word(0n, WNil{}), Lo.Lower.w64(304), 352n, hble17_352, rw_sc)
      +rn1 = RcP.val_rel_page0_frame_below(labs, RcP.init_word_dag_scalars_mem(mem), m1, Pg.Program.bytes([]), Lo.Lower.w64(328), 352n, hble17_352, rn_sc)
      RcP.init_word_dag_first_run.fin2(~on_call, labs, tmp_base, regs, mem, r1, m1, hz, hb_sc, ha_sc,
        rf1, rt1, rw1, rn1, e17, hb17, ha17, hreg17,
        RcP.init_level8_sound(~on_call, labs, hl_unit, hl_wcon, tmp_base, r1, m1, hprev1, rf1, rt1, ok7))

def RcP.init_word_dag_first_run.sc(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hz: {Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)) == True{} : Bool},
  sc: LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.init_word_dag_scalars_stmt(), regs, mem, Sm.Bir.Step.cont{regs, RcP.init_word_dag_scalars_mem(mem)}),
                 RcP.ScalarsRel<labs, mem>)
) -> RcP.InitDagOut(~on_call, labs, tmp_base, regs, mem):
  match sc:
    case Tuple{_, RcP.ScalarsRel.mk{+rf_sc, +rt_sc, +rw_sc, +rn_sc, +hb_sc, +ha_sc}}:
      RcP.init_word_dag_first_run.fin1(~on_call, labs, hl_unit, hl_wcon, tmp_base, regs, mem, hz,
        rf_sc, rt_sc, rw_sc, rn_sc, hb_sc, ha_sc,
        RcP.init_levels_1_7_sound(~on_call, labs, hl_unit, hl_wcon, tmp_base, regs, RcP.init_word_dag_scalars_mem(mem),
          rf_sc, rt_sc, rw_sc))

# Theorem 5.9: `Rc.emit_init_word_dag` first-run full soundness!
def RcP.init_word_dag_first_run(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hz: {Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)) == True{} : Bool}
) -> RcP.InitDagOut(~on_call, labs, tmp_base, regs, mem):
  (+hl_unit, (_, (_, (_, (_, (_, +hl_wcon)))))) = hlabs
  RcP.init_word_dag_first_run.sc(~on_call, labs, hl_unit, hl_wcon, tmp_base, regs, mem, hz,
    RcP.init_word_dag_scalars_sound(~on_call, labs, hlabs, regs, mem))

# Theorem 5.10: Complete `Rc.emit_init_word_dag` soundness (BOTH already-initialized fast path
# and first-run full DAG construction)!
def RcP.init_word_dag_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hpre: BSp.BSp.Or2<RcP.WordDagOk<labs, mem>, {Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)) == True{} : Bool}>
) -> RcP.InitDagOut(~on_call, labs, tmp_base, regs, mem):
  match hpre:
    case BSp.BSp.Or2.inl{+hdag}:
      Tuple{regs, Tuple{mem, Tuple{
        RcP.init_word_dag_already_init(~on_call, tmp_base, regs, mem, RcP.word_dag_ok_flag(labs, mem, hdag)),
        Tuple{hdag, Tuple{RcP.mem_below_refl(mem, 256n), Tuple{{==}, RcP.regs_agree_below_refl(regs, tmp_base)}}}}}}
    case BSp.BSp.Or2.inr{+hz}:
      RcP.init_word_dag_first_run(~on_call, labs, hlabs, tmp_base, regs, mem, hz)


# ==============================================================================
# 6. Fast Codec (`emit_decode_bytes_fast`, `emit_encode_bytes_fast`) & `entry_wrapper`
# ==============================================================================

# --- 6A. `Rc.emit_decode_bytes_fast` Soundness ---

def RcP.AllocTupRcOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +stmt: Ir.Bir.Stmt, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +t: Bk.Term, +hp: Nat
) -> Data:
  BSp.BSp.Or2<
    LP.LP.Exists2(Word(64n), p =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
    LP.LP.Exists2(Nat, hp2 =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, dst, p), mem2}),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp2) == True{} : Bool},
      LP.LP.And2(RcP.MemBelow<mem2, mem, hp>,
                 RcP.ValRelBound(labs, mem2, p, t, hp2))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      BSp.BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.halt{1, mem2}))>

# Bounded allocation of `Lower.emit_alloc_tup(a_e, b_e, dst)` under `RcP.ValRelBound`
# (supports arbitrary `rc` on children, including immortal `rc == 0` page-0 nodes!).
def RcP.emit_alloc_tup_rc_bound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +a_e: Ir.Bir.Expr, +b_e: Ir.Bir.Expr, +dst: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ta: Bk.Term, +tb: Bk.Term, +hp: Nat,
  +ha_ok: {BSp.BSp.expr_pure_no_reg(a_e, dst) == True{} : Bool},
  +hb_ok: {BSp.BSp.expr_pure_no_reg(b_e, dst) == True{} : Bool},
  +hrela: RcP.ValRelBound(labs, mem, Sm.Sem.eval_expr(a_e, regs, mem), ta, hp),
  +hrelb: RcP.ValRelBound(labs, mem, Sm.Sem.eval_expr(b_e, regs, mem), tb, hp),
  halloc_st: BSp.BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(2)], mem), mem, 2, hp)
) ->
  RcP.AllocTupRcOutcome(~on_call, labs, Lo.Lower.emit_alloc_tup(a_e, b_e, dst), dst, regs, mem,
    Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}, hp):
  match halloc_st:
    case BSp.BSp.Or2.inl{ok_st}:
      (+p, r1) = ok_st
      (+mem1, r2) = r1
      (+hp2, r3) = r2
      (hcall, r4) = r3
      (halign, r5) = r4
      (+hnn, r6) = r5
      (+hp_le_p, r7) = r6
      (+hp2_ge, hag1) = r7
      +va = Sm.Sem.eval_expr(a_e, regs, mem)
      +vb = Sm.Sem.eval_expr(b_e, regs, mem)
      +hdr = Lo.Lower.tup_header(Bk.Quan.Q1{})
      +regs1 = Sm.Sem.reg_set(regs, dst, p)
      +m2 = Sm.Sem.store64(mem1, Sm.Sem.addr32(p, 0), hdr)
      +m3 = Sm.Sem.store64(m2, Sm.Sem.addr32(p, 8), va)
      +m4 = Sm.Sem.store64(m3, Sm.Sem.addr32(p, 16), vb)
      +hdst = Bp.BirP.reg_get_set_same(regs, dst, p)
      +p0 = Word.to_nat(32n, Sd.Word.low(32n, 32n, p))
      +ha0 = LP.LP.addr32_zero(p)
      +hp_le_hp2 = BSp.BSp.nat_le_trans(hp, Sm.Sem.addr32(p, 0), hp2, hp_le_p,
        BSp.BSp.nat_le_trans(Sm.Sem.addr32(p, 0), Nat.add(Sm.Sem.addr32(p, 0), 24n), hp2,
          BSp.BSp.nat_lt_add_r(Sm.Sem.addr32(p, 0), 1n+Sm.Sem.addr32(p, 0), 24n, Bp.BirP.lt_succ_self(Sm.Sem.addr32(p, 0))), hp2_ge))
      +s0 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}} : Ir.Bir.Stmt}
      +s8 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, a_e} : Ir.Bir.Stmt}
      +s16 = {Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, b_e} : Ir.Bir.Stmt}
      +e0 = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}, regs1, mem1)
      +e8_raw = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 8, a_e, regs1, m2)
      +e16_raw = BSp.BSp.exec_to_store64(~on_call, Ir.Bir.Expr.get{dst}, 16, b_e, regs1, m3)
      +e16 = {(%hdst : BSp.BSp.ExecTo(~on_call, s16, regs1, m3,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(_, 16), vb)});
        %BSp.BSp.eval_expr_pure_no_reg(b_e, dst, regs, mem, m3, p, hb_ok) : BSp.BSp.ExecTo(~on_call, s16, regs1, m3,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m3, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, dst), 16), _)}); e16_raw) :
        BSp.BSp.ExecTo(~on_call, s16, regs1, m3, Sm.Bir.Step.cont{regs1, m4})}
      +e8 = {(%hdst : BSp.BSp.ExecTo(~on_call, s8, regs1, m2,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(_, 8), va)});
        %BSp.BSp.eval_expr_pure_no_reg(a_e, dst, regs, mem, m2, p, ha_ok) : BSp.BSp.ExecTo(~on_call, s8, regs1, m2,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(m2, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, dst), 8), _)}); e8_raw) :
        BSp.BSp.ExecTo(~on_call, s8, regs1, m2, Sm.Bir.Step.cont{regs1, m3})}
      +e0_ok = {(%hdst : BSp.BSp.ExecTo(~on_call, s0, regs1, mem1,
          Sm.Bir.Step.cont{regs1, Sm.Sem.store64(mem1, Sm.Sem.addr32(_, 0), hdr)}); e0) :
        BSp.BSp.ExecTo(~on_call, s0, regs1, mem1, Sm.Bir.Step.cont{regs1, m2})}
      +e_body = BSp.BSp.exec_to_seq(~on_call, s0, Ir.Bir.Stmt.seq{s8, s16}, regs1, mem1, regs1, m2, Sm.Bir.Step.cont{regs1, m4}, {==},
        e0_ok, BSp.BSp.exec_to_seq(~on_call, s8, s16, regs1, m2, regs1, m3, Sm.Bir.Step.cont{regs1, m4}, {==}, e8, e16))
      +hcond = Equal.trans(Bool,
        Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs1, dst)))),
        Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p))), False{},
        Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(regs1, dst), p, hdst),
        Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, p), False{}, hnn))
      +e_all = BSp.BSp.exec_to_seq(~on_call,
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
        Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}},
        regs, mem, regs1, mem1, Sm.Bir.Step.cont{regs1, m4}, {==},
        BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst, regs, mem, p, mem1, hcall),
        BSp.BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1},
          Ir.Bir.Stmt.seq{s0, Ir.Bir.Stmt.seq{s8, s16}}, regs1, mem1, Sm.Bir.Step.cont{regs1, m4}, hcond, e_body))
      +hag_m4_m1 : BSp.BSp.MemAgreeBelow(m4, mem1, Sm.Sem.addr32(p, 0)) =
        BSp.BSp.mem_agree_below_trans(m4, m3, mem1, Sm.Sem.addr32(p, 0),
          RcP.store64_agree_below(m3, Sm.Sem.addr32(p, 16), vb, Sm.Sem.addr32(p, 0),
            (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
             (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 16n)) == True{} : Bool};
              (%LP.LP.nat_add_succ_r(p0, 16n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 0n, 17n, {==}))))),
          BSp.BSp.mem_agree_below_trans(m3, m2, mem1, Sm.Sem.addr32(p, 0),
            RcP.store64_agree_below(m2, Sm.Sem.addr32(p, 8), va, Sm.Sem.addr32(p, 0),
              (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) : {Nat.is_lt(_, 1n+Nat.add(p0, 8n)) == True{} : Bool};
               (%LP.LP.nat_add_zero_r(p0) : {Nat.is_lt(_, 1n+Nat.add(p0, 8n)) == True{} : Bool};
                (%LP.LP.nat_add_succ_r(p0, 8n) : {Nat.is_lt(Nat.add(p0, 0n), _) == True{} : Bool}; BSp.BSp.nat_lt_add_l(p0, 0n, 9n, {==}))))),
            RcP.store64_agree_below(mem1, Sm.Sem.addr32(p, 0), hdr, Sm.Sem.addr32(p, 0), Bp.BirP.lt_succ_self(Sm.Sem.addr32(p, 0)))))
      +hag_all : BSp.BSp.MemAgreeBelow(m4, mem, hp) =
        BSp.BSp.mem_agree_below_trans(m4, mem1, mem, hp,
          BSp.BSp.mem_agree_below_weaken(m4, mem1, hp, Sm.Sem.addr32(p, 0), hp_le_p, hag_m4_m1), hag1)
      +hld0 = Equal.trans(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 0)), Sm.Sem.load64(m2, Sm.Sem.addr32(p, 0)),
        Vl.Node.header(1, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2),
        (%Equal.sym(Nat, Sm.Sem.addr32(p, 0), p0, ha0) :
          {Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), _) == Sm.Sem.load64(m2, _) : Word(64n)};
         Equal.trans(Word(64n),
           Sm.Sem.load64(Sm.Sem.store64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), Nat.add(p0, 16n), vb), p0),
           Sm.Sem.load64(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0), Sm.Sem.load64(m2, p0),
           LP.LP.load64_store64_plus16(Sm.Sem.store64(m2, Nat.add(p0, 8n), va), p0, vb),
           LP.LP.load64_store64_plus8(m2, p0, va))),
        Bp.BirP.load64_store64_same(mem1, Sm.Sem.addr32(p, 0), hdr))
      +hld8 = Equal.trans(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)), Sm.Sem.load64(m3, Sm.Sem.addr32(p, 8)), va,
        LP.LP.load64_store64_8_16(m3, p0, vb), Bp.BirP.load64_store64_same(m2, Sm.Sem.addr32(p, 8), va))
      +hld16 = Bp.BirP.load64_store64_same(m3, Sm.Sem.addr32(p, 16), vb)
      +hra4 = RcP.val_rel_bound_weaken(labs, m4, ta, va, hp, hp2, hp_le_hp2,
        RcP.val_rel_bound_frame_below(labs, mem, m4, ta, va, hp, hag_all, hrela))
      +hrb4 = RcP.val_rel_bound_weaken(labs, m4, tb, vb, hp, hp2, hp_le_hp2,
        RcP.val_rel_bound_frame_below(labs, mem, m4, tb, vb, hp, hag_all, hrelb))
      +hrel_p : RcP.ValRelBound(labs, m4, p, Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}, hp2) =
        (1, (halign, (hnn, (hp2_ge, (hld0,
          ((%Equal.sym(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 8)), va, hld8) : RcP.ValRelBound(labs, m4, _, ta, hp2); hra4),
           (%Equal.sym(Word(64n), Sm.Sem.load64(m4, Sm.Sem.addr32(p, 16)), vb, hld16) : RcP.ValRelBound(labs, m4, _, tb, hp2); hrb4)))))))
      BSp.BSp.Or2.inl{(p, (m4, (hp2, (e_all, (hp_le_hp2, (RcP.MemBelow.mk{hag_all}, hrel_p))))))}
    case BSp.BSp.Or2.inr{(+mem1, hoom)}:
      +regs1 = Sm.Sem.reg_set(regs, dst, Word.zero(64n))
      +hcond = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))),
        Sm.Sem.reg_get(regs1, dst), Word.zero(64n), Bp.BirP.reg_get_set_same(regs, dst, Word.zero(64n)))
      +hdr = Lo.Lower.tup_header(Bk.Quan.Q1{})
      +s_body : Ir.Bir.Stmt = Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 0, Ir.Bir.Expr.const64{hdr}},
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 8, a_e}, Ir.Bir.Stmt.store64{Ir.Bir.Expr.get{dst}, 16, b_e}}}
      BSp.BSp.Or2.inr{(mem1, BSp.BSp.exec_to_seq(~on_call,
        Ir.Bir.Stmt.call{Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst},
        Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, s_body},
        regs, mem, regs1, mem1, Sm.Bir.Step.halt{1, mem1}, {==},
        BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_alloc(), [Ir.Bir.Expr.const64{Lo.Lower.w64(2)}], dst, regs, mem, Word.zero(64n), mem1, hoom),
        BSp.BSp.exec_to_if_true(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{dst}}, Ir.Bir.Stmt.halt{1}, s_body,
          regs1, mem1, Sm.Bir.Step.halt{1, mem1}, hcond, BSp.BSp.exec_to_halt(~on_call, 1, regs1, mem1))))}

def RcP.decode_fast_read_byte_stmt(+ptr_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  +i_r = tmp_base
  +byte_r = {1n+tmp_base : Nat}
  +t1_r = {3n+tmp_base : Nat}
  +t2_r = {4n+tmp_base : Nat}
  Ir.Bir.do([
    Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{i_r}}},
    Ir.Bir.Stmt.set{t2_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}},
    Ir.Bir.Stmt.set{byte_r, Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.load32{Ir.Bir.Expr.get{t2_r}, 0},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
          Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(255)}}}
  ])

def RcP.decode_fast_read_byte_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +ptr_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +i_w: Word(64n),
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hi: {Sm.Sem.reg_get(regs, tmp_base) == i_w : Word(64n)},
  +hhi: {Sd.Word.high(32n, 32n, Word.add(64n, ptr_w, i_w)) == Word.zero(32n) : Word(32n)}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.decode_fast_read_byte_stmt(ptr_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs2, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs2, regs, 1n+tmp_base),
               {Sm.Sem.reg_get(regs2, 1n+tmp_base)
                 == Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_w), 0)), Word.zero(56n)) : Word(64n)}))):
  +t1_r = {3n+tmp_base : Nat}
  +t2_r = {4n+tmp_base : Nat}
  +byte_r = {1n+tmp_base : Nat}
  +addr = Word.add(64n, ptr_w, i_w)
  +t2_v = Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, addr))
  +b_val = Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(addr, 0)), Word.zero(56n))
  +regs1 = Sm.Sem.reg_set(regs, t1_r, addr)
  +regs2 = Sm.Sem.reg_set(regs1, t2_r, t2_v)
  +regs3 = Sm.Sem.reg_set(regs2, byte_r, b_val)
  +h_add = {(%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, ptr_r), ptr_w, hptr) :
    {Word.add(64n, _, Sm.Sem.reg_get(regs, tmp_base)) == addr : Word(64n)};
    Equal.cong(Word(64n), Word(64n), w => Word.add(64n, ptr_w, w), Sm.Sem.reg_get(regs, tmp_base), i_w, hi)) :
    {Word.add(64n, Sm.Sem.reg_get(regs, ptr_r), Sm.Sem.reg_get(regs, tmp_base)) == addr : Word(64n)}}
  +e1 = {(%h_add : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{tmp_base}}},
      regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, t1_r, _), mem});
    BSp.BSp.exec_to_set(~on_call, t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{tmp_base}}, regs, mem)) :
    BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{tmp_base}}},
      regs, mem, Sm.Bir.Step.cont{regs1, mem})}
  +ht1_1 = Bp.BirP.reg_get_set_same(regs, t1_r, addr)
  +h_t2 = Equal.cong(Word(64n), Word(64n), w => Sm.Sem.shl_n(2n, Sm.Sem.shr_n(2n, w)), Sm.Sem.reg_get(regs1, t1_r), addr, ht1_1)
  +s2 = {Ir.Bir.Stmt.set{t2_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}} : Ir.Bir.Stmt}
  +e2 = {(%h_t2 : BSp.BSp.ExecTo(~on_call, s2, regs1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, t2_r, _), mem});
    BSp.BSp.exec_to_set(~on_call, t2_r, Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
      Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(2)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(2)}}, regs1, mem)) :
    BSp.BSp.ExecTo(~on_call, s2, regs1, mem, Sm.Bir.Step.cont{regs2, mem})}
  +ht2_2 = Bp.BirP.reg_get_set_same(regs1, t2_r, t2_v)
  +ht1_2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, t1_r), Sm.Sem.reg_get(regs1, t1_r), addr,
    Bp.BirP.reg_get_set_other(regs1, t2_r, t1_r, t2_v)(Bp.BirP.lt_ne(t1_r, t2_r, Bp.BirP.lt_succ_self(t1_r))), ht1_1)
  +e_byte_expr = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
      Ir.Bir.Expr.load32{Ir.Bir.Expr.get{t2_r}, 0},
      Ir.Bir.Expr.op{Ir.Bir.Op.shl{},
        Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{t1_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(3)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(3)}}},
    Ir.Bir.Expr.const64{Lo.Lower.w64(255)}} : Ir.Bir.Expr}
  +h_bval = Equal.trans(Word(64n), Sm.Sem.eval_expr(e_byte_expr, regs2, mem), BSp.BSp.read_byte_val(mem, addr), b_val,
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, t2_r), t2_v, ht2_2) :
      {Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Word.and(64n, Sm.Sem.reg_get(regs2, t1_r), Lo.Lower.w64(3)))),
        Sm.Sem.load32(mem, Sm.Sem.addr32(_, 0))), Lo.Lower.w64(255)) == BSp.BSp.read_byte_val(mem, addr) : Word(64n)};
     Equal.cong(Word(64n), Word(64n), w => Word.and(64n, Sm.Sem.shr_n(Sm.Sem.shift_amt(Sm.Sem.shl_n(3n, Word.and(64n, w, Lo.Lower.w64(3)))),
       Sm.Sem.load32(mem, Sm.Sem.addr32(t2_v, 0))), Lo.Lower.w64(255)), Sm.Sem.reg_get(regs2, t1_r), addr, ht1_2)),
    BSp.BSp.read_byte_exact(mem, addr, hhi))
  +s3 = {Ir.Bir.Stmt.set{byte_r, e_byte_expr} : Ir.Bir.Stmt}
  +e3 = {(%h_bval : BSp.BSp.ExecTo(~on_call, s3, regs2, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, byte_r, _), mem});
    BSp.BSp.exec_to_set(~on_call, byte_r, e_byte_expr, regs2, mem)) :
    BSp.BSp.ExecTo(~on_call, s3, regs2, mem, Sm.Bir.Step.cont{regs3, mem})}
  +e_all = BSp.BSp.exec_to_seq(~on_call,
    Ir.Bir.Stmt.set{t1_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{ptr_r}, Ir.Bir.Expr.get{tmp_base}}},
    Ir.Bir.Stmt.seq{s2, s3}, regs, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e1,
    BSp.BSp.exec_to_seq(~on_call, s2, s3, regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e2, e3))
  +hrag = BSp.BSp.regs_agree_below_trans(regs3, regs2, regs, 1n+tmp_base,
    BSp.BSp.regs_agree_below_set_above(regs2, byte_r, b_val, 1n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base)),
    BSp.BSp.regs_agree_below_trans(regs2, regs1, regs, 1n+tmp_base,
      BSp.BSp.regs_agree_below_set_above(regs1, t2_r, t2_v, 1n+tmp_base, BSp.BSp.nat_lt_plus(3n, 1n+tmp_base)),
      BSp.BSp.regs_agree_below_set_above(regs, t1_r, addr, 1n+tmp_base, BSp.BSp.nat_lt_plus(2n, 1n+tmp_base))))
  (regs3, (e_all, (hrag, Bp.BirP.reg_get_set_same(regs2, byte_r, b_val))))

def RcP.decode_fast_cons_stmt(+dst_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base),
    Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.get{3n+tmp_base}, 4n+tmp_base),
    Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{4n+tmp_base}, dst_r)
  ])

def RcP.DecodeFastConsOut(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b: Word(8n), +acc: List<&2, Word(8n)>, +hp: Nat
) -> Data:
  BSp.BSp.Or2<
    LP.LP.Exists2(Word(64n), p_new =>
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.Exists2(Nat, hp_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.decode_fast_cons_stmt(dst_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2({Sm.Sem.reg_get(regs_f, dst_r) == p_new : Word(64n)},
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs, dst_r, p_new), 1n+tmp_base),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp_f) == True{} : Bool},
      LP.LP.And2(RcP.MemBelow<mem_f, mem, hp>,
                 RcP.ValRelBound(labs, mem_f, p_new, Pg.Program.bytes(Con{b, acc}), hp_f)))))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem_h =>
      BSp.BSp.ExecTo(~on_call, RcP.decode_fast_cons_stmt(dst_r, tmp_base), regs, mem, Sm.Bir.Step.halt{1, mem_h}))>

def RcP.decode_fast_cons_sound.s3(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r1: List<&2, Word(64n)>, +m1: List<&2, Word(8n)>, +hp1: Nat,
  +r2: List<&2, Word(64n)>, +m2: List<&2, Word(8n)>, +hp2: Nat,
  +b: Word(8n), +acc: List<&2, Word(8n)>, +hp: Nat,
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +e1: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base),
         regs, mem, Sm.Bir.Step.cont{r1, m1}),
  +e2: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.get{3n+tmp_base}, 4n+tmp_base),
         r1, m1, Sm.Bir.Step.cont{r2, m2}),
  +hrag2_0: BSp.BSp.RegsAgreeBelow(r2, regs, 1n+tmp_base),
  +hhp1: {Nat.is_lt(hp, 1n+hp1) == True{} : Bool},
  +hhp2: {Nat.is_lt(hp1, 1n+hp2) == True{} : Bool},
  +hag1: RcP.MemBelow<m1, mem, hp>,
  +hag2: RcP.MemBelow<m2, m1, hp1>,
  out3: RcP.AllocTupRcOutcome(~on_call, labs, Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{4n+tmp_base}, dst_r),
          dst_r, r2, m2, Pg.Program.bytes(Con{b, acc}), hp2)
) -> RcP.DecodeFastConsOut(~on_call, labs, dst_r, tmp_base, regs, mem, b, acc, hp):
  match out3:
    case BSp.BSp.Or2.inr{(+mh, eh)}:
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.get{3n+tmp_base}, 4n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{4n+tmp_base}, dst_r)
      BSp.BSp.Or2.inr{(mh, BSp.BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, r1, m1, Sm.Bir.Step.halt{1, mh}, {==}, e1,
        BSp.BSp.exec_to_seq(~on_call, s2, s3, r1, m1, r2, m2, Sm.Bir.Step.halt{1, mh}, {==}, e2, eh)))}
    case BSp.BSp.Or2.inl{(+p3, (+m3, (+hp3, (e3, (+hhp3, (+hag3, hrel3))))))}:
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.get{3n+tmp_base}, 4n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{4n+tmp_base}, dst_r)
      +r3 = Sm.Sem.reg_set(r2, dst_r, p3)
      +hhp12 = BSp.BSp.nat_le_trans(hp, hp1, hp2, hhp1, hhp2)
      +hhp_all = BSp.BSp.nat_le_trans(hp, hp2, hp3, hhp12, hhp3)
      +hag_all = RcP.mem_below_trans(m3, m2, mem, hp, RcP.mem_below_weaken(m3, m2, hp, hp2, hhp12, hag3),
        RcP.mem_below_trans(m2, m1, mem, hp, RcP.mem_below_weaken(m2, m1, hp, hp1, hhp1, hag2), hag1))
      +hrag3 = BSp.BSp.regs_agree_below_set_congr(1n+tmp_base, r2, regs, dst_r, p3, hrag2_0)
      +e_all = BSp.BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, r1, m1, Sm.Bir.Step.cont{r3, m3}, {==}, e1,
        BSp.BSp.exec_to_seq(~on_call, s2, s3, r1, m1, r2, m2, Sm.Bir.Step.cont{r3, m3}, {==}, e2, e3))
      BSp.BSp.Or2.inl{(p3, (r3, (m3, (hp3, (e_all, (Bp.BirP.reg_get_set_same(r2, dst_r, p3), (hrag3, (hhp_all, (hag_all, hrel3)))))))))}

def RcP.decode_fast_cons_sound.s2(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>,
  +hl_con: {Lo.Lower.lookup_name(labs, Pg.Program.name.con()) == Some{Lo.Lower.lab.con()} : Maybe<&2, U32>},
  +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r1: List<&2, Word(64n)>, +m1: List<&2, Word(8n)>, +hp1: Nat,
  +b: Word(8n), +acc: List<&2, Word(8n)>, +hp: Nat,
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +e1: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base),
         regs, mem, Sm.Bir.Step.cont{r1, m1}),
  +hrag1_0: BSp.BSp.RegsAgreeBelow(r1, regs, 1n+tmp_base),
  +hhp1: {Nat.is_lt(hp, 1n+hp1) == True{} : Bool},
  +hag1: RcP.MemBelow<m1, mem, hp>,
  out2: RcP.AllocTupRcOutcome(~on_call, labs, Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.get{3n+tmp_base}, 4n+tmp_base),
          4n+tmp_base, r1, m1,
          Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(acc), Bk.Term.Lab{Pg.Program.name.unit()}}}, hp1)
) -> RcP.DecodeFastConsOut(~on_call, labs, dst_r, tmp_base, regs, mem, b, acc, hp):
  match out2:
    case BSp.BSp.Or2.inr{(+mh, eh)}:
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.get{3n+tmp_base}, 4n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{4n+tmp_base}, dst_r)
      BSp.BSp.Or2.inr{(mh, BSp.BSp.exec_to_seq(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, r1, m1, Sm.Bir.Step.halt{1, mh}, {==}, e1,
        BSp.BSp.exec_to_seq_halt(~on_call, s2, s3, r1, m1, 1, mh, eh)))}
    case BSp.BSp.Or2.inl{(+p2, (+m2, (+hp2, (e2, (+hhp2, (+hag2, hrel2))))))}:
      +r2 = Sm.Sem.reg_set(r1, 4n+tmp_base, p2)
      +hrag2_0 = BSp.BSp.regs_agree_below_trans(r2, r1, regs, 1n+tmp_base,
        BSp.BSp.regs_agree_below_set_above(r1, 4n+tmp_base, p2, 1n+tmp_base, BSp.BSp.nat_lt_plus(3n, 1n+tmp_base)), hrag1_0)
      +hb_ok : {Bool.not(Nat.is_eq(dst_r, 4n+tmp_base)) == True{} : Bool} =
        Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(dst_r, 4n+tmp_base), False{},
          RcP.lt_ne_sym(dst_r, 4n+tmp_base, BSp.BSp.nat_lt_trans(dst_r, tmp_base, 4n+tmp_base, hdst_lt, BSp.BSp.nat_lt_plus(3n, tmp_base))))
      +hrel2_r : RcP.ValRelBound(labs, m2, Sm.Sem.reg_get(r2, 4n+tmp_base),
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(acc), Bk.Term.Lab{Pg.Program.name.unit()}}}, hp2) =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r2, 4n+tmp_base), p2, Bp.BirP.reg_get_set_same(r1, 4n+tmp_base, p2)) :
          RcP.ValRelBound(labs, m2, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(acc), Bk.Term.Lab{Pg.Program.name.unit()}}}, hp2); hrel2)
      RcP.decode_fast_cons_sound.s3(~on_call, labs, dst_r, tmp_base, regs, mem, r1, m1, hp1, r2, m2, hp2, b, acc, hp,
        hdst_lt, e1, e2, hrag2_0, hhp1, hhp2, hag1, hag2,
        RcP.emit_alloc_tup_rc_bound(~on_call, labs, Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{4n+tmp_base}, dst_r,
          r2, m2, Bk.Term.Lab{Pg.Program.name.con()},
          Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(acc), Bk.Term.Lab{Pg.Program.name.unit()}}},
          hp2, {==}, hb_ok, (Lo.Lower.lab.con(), (hl_con, {==})), hrel2_r, alloc(m2, 2, hp2)))

def RcP.decode_fast_cons_sound.s1(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>,
  +hl_con: {Lo.Lower.lookup_name(labs, Pg.Program.name.con()) == Some{Lo.Lower.lab.con()} : Maybe<&2, U32>},
  +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b: Word(8n), +acc: List<&2, Word(8n)>, +hp: Nat,
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hrel_w: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, 2n+tmp_base), Pg.Program.word(8n, b), hp),
  out1: RcP.AllocTupRcOutcome(~on_call, labs, Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base),
          3n+tmp_base, regs, mem, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(acc), Bk.Term.Lab{Pg.Program.name.unit()}}, hp)
) -> RcP.DecodeFastConsOut(~on_call, labs, dst_r, tmp_base, regs, mem, b, acc, hp):
  match out1:
    case BSp.BSp.Or2.inr{(+mh, eh)}:
      +s1 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base)
      +s2 = Lo.Lower.emit_alloc_tup(Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.get{3n+tmp_base}, 4n+tmp_base)
      +s3 = Lo.Lower.emit_alloc_tup(Lo.Lower.imm_lab(Lo.Lower.lab.con()), Ir.Bir.Expr.get{4n+tmp_base}, dst_r)
      BSp.BSp.Or2.inr{(mh, BSp.BSp.exec_to_seq_halt(~on_call, s1, Ir.Bir.Stmt.seq{s2, s3}, regs, mem, 1, mh, eh))}
    case BSp.BSp.Or2.inl{(+p1, (+m1, (+hp1, (e1, (+hhp1, (+hag1, hrel1))))))}:
      +r1 = Sm.Sem.reg_set(regs, 3n+tmp_base, p1)
      +hrag1_0 = BSp.BSp.regs_agree_below_set_above(regs, 3n+tmp_base, p1, 1n+tmp_base, BSp.BSp.nat_lt_plus(2n, 1n+tmp_base))
      +ha2_ok : {Bool.not(Nat.is_eq(4n+tmp_base, 2n+tmp_base)) == True{} : Bool} =
        Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(4n+tmp_base, 2n+tmp_base), False{},
          Bp.BirP.lt_ne(2n+tmp_base, 4n+tmp_base, BSp.BSp.nat_lt_plus(1n, 2n+tmp_base)))
      +hb2_ok : {Bool.not(Nat.is_eq(4n+tmp_base, 3n+tmp_base)) == True{} : Bool} =
        Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(4n+tmp_base, 3n+tmp_base), False{},
          Bp.BirP.lt_ne(3n+tmp_base, 4n+tmp_base, Bp.BirP.lt_succ_self(3n+tmp_base)))
      +hw1_eq = Bp.BirP.reg_get_set_other(regs, 3n+tmp_base, 2n+tmp_base, p1)(Bp.BirP.lt_ne(2n+tmp_base, 3n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base)))
      +hrel_w1 : RcP.ValRelBound(labs, m1, Sm.Sem.reg_get(r1, 2n+tmp_base), Pg.Program.word(8n, b), hp1) =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 2n+tmp_base), Sm.Sem.reg_get(regs, 2n+tmp_base), hw1_eq) :
          RcP.ValRelBound(labs, m1, _, Pg.Program.word(8n, b), hp1);
         RcP.val_rel_bound_weaken(labs, m1, Pg.Program.word(8n, b), Sm.Sem.reg_get(regs, 2n+tmp_base), hp, hp1, hhp1,
           RcP.val_rel_bound_frame_below(labs, mem, m1, Pg.Program.word(8n, b), Sm.Sem.reg_get(regs, 2n+tmp_base), hp,
             RcP.mem_below_unwrap(m1, mem, hp, hag1), hrel_w)))
      +hrel1_r : RcP.ValRelBound(labs, m1, Sm.Sem.reg_get(r1, 3n+tmp_base),
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(acc), Bk.Term.Lab{Pg.Program.name.unit()}}, hp1) =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r1, 3n+tmp_base), p1, Bp.BirP.reg_get_set_same(regs, 3n+tmp_base, p1)) :
          RcP.ValRelBound(labs, m1, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(acc), Bk.Term.Lab{Pg.Program.name.unit()}}, hp1); hrel1)
      RcP.decode_fast_cons_sound.s2(~on_call, ~alloc, labs, hl_con, dst_r, tmp_base, regs, mem, r1, m1, hp1, b, acc, hp,
        hdst_lt, e1, hrag1_0, hhp1, hag1,
        RcP.emit_alloc_tup_rc_bound(~on_call, labs, Ir.Bir.Expr.get{2n+tmp_base}, Ir.Bir.Expr.get{3n+tmp_base}, 4n+tmp_base,
          r1, m1, Pg.Program.word(8n, b), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(acc), Bk.Term.Lab{Pg.Program.name.unit()}},
          hp1, ha2_ok, hb2_ok, hrel_w1, hrel1_r, alloc(m1, 2, hp1)))

def RcP.decode_fast_cons_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +b: Word(8n), +acc: List<&2, Word(8n)>, +hp: Nat,
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hrel_w: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, 2n+tmp_base), Pg.Program.word(8n, b), hp),
  +hrel_acc: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r), Pg.Program.bytes(acc), hp)
) -> RcP.DecodeFastConsOut(~on_call, labs, dst_r, tmp_base, regs, mem, b, acc, hp):
  (+hl_unit, (_, (_, (_, (+hl_con, _))))) = hlabs
  +ha1_ok : {Bool.not(Nat.is_eq(3n+tmp_base, dst_r)) == True{} : Bool} =
    Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(3n+tmp_base, dst_r), False{},
      Bp.BirP.lt_ne(dst_r, 3n+tmp_base, BSp.BSp.nat_lt_trans(dst_r, tmp_base, 3n+tmp_base, hdst_lt, BSp.BSp.nat_lt_plus(2n, tmp_base))))
  RcP.decode_fast_cons_sound.s1(~on_call, ~alloc, labs, hl_con, dst_r, tmp_base, regs, mem, b, acc, hp, hdst_lt, hrel_w,
    RcP.emit_alloc_tup_rc_bound(~on_call, labs, Ir.Bir.Expr.get{dst_r}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), 3n+tmp_base,
      regs, mem, Pg.Program.bytes(acc), Bk.Term.Lab{Pg.Program.name.unit()}, hp, ha1_ok, {==},
      hrel_acc, (Lo.Lower.lab.unit(), (hl_unit, {==})), alloc(mem, 2, hp)))

def RcP.decode_fast_body_stmt(+ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    RcP.decode_fast_read_byte_stmt(ptr_r, tmp_base),
    Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
      Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
      Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
    RcP.decode_fast_cons_stmt(dst_r, tmp_base)
  ])

def RcP.DecodeFastOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +stmt: Ir.Bir.Stmt, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +bs: List<&2, Word(8n)>, +hp: Nat, +mem_lo: Nat
) -> Data:
  BSp.BSp.Or2<
    LP.LP.Exists2(Word(64n), p_res =>
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.Exists2(Nat, hp_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2({Sm.Sem.reg_get(regs_f, dst_r) == p_res : Word(64n)},
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs, dst_r, p_res), tmp_base),
      LP.LP.And2({Nat.is_lt(hp, 1n+hp_f) == True{} : Bool},
      LP.LP.And2(RcP.MemBelow<mem_f, mem, mem_lo>,
      LP.LP.And2(RcP.WordDagOk<labs, mem_f>,
                 RcP.ValRelBound(labs, mem_f, p_res, Pg.Program.bytes(bs), hp_f))))))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem_h =>
      BSp.BSp.ExecTo(~on_call, stmt, regs, mem, Sm.Bir.Step.halt{1, mem_h}))>

def RcP.decode_fast_loop_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +regs_b: List<&2, Word(64n)>, +mem_b: List<&2, Word(8n)>, +p_b: Word(64n), +hp_b: Nat,
  +bs_all: List<&2, Word(8n)>, +hp: Nat,
  +hguard: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, tmp_base)) == True{} : Bool},
  +e_body: BSp.BSp.ExecTo(~on_call, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_b, mem_b}),
  +hrag_b: BSp.BSp.RegsAgreeBelow(regs_b, Sm.Sem.reg_set(regs, dst_r, p_b), tmp_base),
  +hhp_b: {Nat.is_lt(hp, 1n+hp_b) == True{} : Bool},
  +hag_b: RcP.MemBelow<mem_b, mem, hp>,
  rec: RcP.DecodeFastOutcome(~on_call, labs,
         Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)},
         dst_r, tmp_base, regs_b, mem_b, bs_all, hp_b, hp_b)
) ->
  RcP.DecodeFastOutcome(~on_call, labs,
    Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)},
    dst_r, tmp_base, regs, mem, bs_all, hp, hp):
  match rec:
    case BSp.BSp.Or2.inr{(+mh, eh)}:
      +body = RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)
      BSp.BSp.Or2.inr{(mh, BSp.BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{tmp_base}, body,
        regs, mem, regs_b, mem_b, Sm.Bir.Step.halt{1, mh}, hguard, {==}, e_body, eh))}
    case BSp.BSp.Or2.inl{(+p_f, (+regs_f, (+mem_f, (+hp_f, (e_rest, (hdst_f, (hrag_f, (+hhp_f, (+hag_f, (hdag_f, hrel_f))))))))))}:
      +body = RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)
      +e_all = BSp.BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{tmp_base}, body,
        regs, mem, regs_b, mem_b, Sm.Bir.Step.cont{regs_f, mem_f}, hguard, {==}, e_body, e_rest)
      +hrag_all = BSp.BSp.regs_agree_below_trans(regs_f, Sm.Sem.reg_set(regs_b, dst_r, p_f), Sm.Sem.reg_set(regs, dst_r, p_f), tmp_base,
        hrag_f, BSp.BSp.regs_agree_below_trans(Sm.Sem.reg_set(regs_b, dst_r, p_f),
          Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst_r, p_b), dst_r, p_f), Sm.Sem.reg_set(regs, dst_r, p_f), tmp_base,
          BSp.BSp.regs_agree_below_set_congr(tmp_base, regs_b, Sm.Sem.reg_set(regs, dst_r, p_b), dst_r, p_f, hrag_b),
          BSp.BSp.regs_agree_below_set_same_twice(tmp_base, regs, dst_r, p_b, p_f)))
      +hag_all = RcP.mem_below_trans(mem_f, mem_b, mem, hp, RcP.mem_below_weaken(mem_f, mem_b, hp, hp_b, hhp_b, hag_f), hag_b)
      BSp.BSp.Or2.inl{(p_f, (regs_f, (mem_f, (hp_f, (e_all, (hdst_f, (hrag_all, (BSp.BSp.nat_le_trans(hp, hp_b, hp_f, hhp_b, hhp_f),
        (hag_all, (hdag_f, hrel_f))))))))))}

def RcP.decode_fast_loop_sound.on_cons(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +m: Nat, +acc_len: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem0: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>, +regs3: List<&2, Word(64n)>,
  +ptr_w: Word(64n), +i_prev: Word(64n), +b: Word(8n), +hp: Nat,
  +hptr_lt: {Nat.is_lt(ptr_r, tmp_base) == True{} : Bool},
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hptr_ne_dst: {Nat.is_eq(dst_r, ptr_r) == False{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hptr_eq: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hguard: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, tmp_base)) == True{} : Bool},
  +e_dec: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
            regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e_rb: BSp.BSp.ExecTo(~on_call, RcP.decode_fast_read_byte_stmt(ptr_r, tmp_base), regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e_w: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
          Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
          Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}},
          regs2, mem, Sm.Bir.Step.cont{regs3, mem}),
  +hi3: {Sm.Sem.reg_get(regs3, tmp_base) == i_prev : Word(64n)},
  +hrag3_0: BSp.BSp.RegsAgreeBelow(regs3, regs, tmp_base),
  +hdag: RcP.WordDagOk<labs, mem>,
  +hb_eq: {b == Sm.Sem.byte_get(mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)) : Word(8n)},
  r_cons: RcP.DecodeFastConsOut(~on_call, labs, dst_r, tmp_base, regs3, mem, b,
            BSp.BSp.slice_bytes(acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), 1n+m)), hp),
  rec_fn:
    @+regs_b: List<&2, Word(64n)> -> @+mem_b: List<&2, Word(8n)> -> @+hp_b: Nat ->
    {Nat.is_lt(RcP.PAGE0_END(), 1n+hp_b) == True{} : Bool} ->
    {Nat.is_lt(hp, 1n+hp_b) == True{} : Bool} ->
    RcP.MemBelow<mem_b, mem, hp> ->
    {Sm.Sem.reg_get(regs_b, ptr_r) == ptr_w : Word(64n)} ->
    {Sm.Sem.reg_get(regs_b, tmp_base) == i_prev : Word(64n)} ->
    RcP.WordDagOk<labs, mem_b> ->
    RcP.ValRelBound(labs, mem_b, Sm.Sem.reg_get(regs_b, dst_r),
      Pg.Program.bytes(BSp.BSp.slice_bytes(1n+acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m))), hp_b) ->
    RcP.DecodeFastOutcome(~on_call, labs,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)},
      dst_r, tmp_base, regs_b, mem_b,
      BSp.BSp.slice_bytes(Nat.add(m, 1n+acc_len), mem0, Sm.Sem.addr32(ptr_w, 0)), hp_b, hp_b)
) ->
  RcP.DecodeFastOutcome(~on_call, labs,
    Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)},
    dst_r, tmp_base, regs, mem,
    BSp.BSp.slice_bytes(Nat.add(1n+m, acc_len), mem0, Sm.Sem.addr32(ptr_w, 0)), hp, hp):
  match r_cons:
    case BSp.BSp.Or2.inr{(+mh, eh)}:
      +s_dec = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
      +s_rb = RcP.decode_fast_read_byte_stmt(ptr_r, tmp_base)
      +s_w = {Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}} : Ir.Bir.Stmt}
      +s_c = RcP.decode_fast_cons_stmt(dst_r, tmp_base)
      +body = RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)
      +e_body_h = BSp.BSp.exec_to_seq(~on_call, s_dec, Ir.Bir.Stmt.seq{s_rb, Ir.Bir.Stmt.seq{s_w, s_c}},
        regs, mem, regs1, mem, Sm.Bir.Step.halt{1, mh}, {==}, e_dec,
        BSp.BSp.exec_to_seq(~on_call, s_rb, Ir.Bir.Stmt.seq{s_w, s_c}, regs1, mem, regs2, mem, Sm.Bir.Step.halt{1, mh}, {==}, e_rb,
          BSp.BSp.exec_to_seq(~on_call, s_w, s_c, regs2, mem, regs3, mem, Sm.Bir.Step.halt{1, mh}, {==}, e_w, eh)))
      BSp.BSp.Or2.inr{(mh, BSp.BSp.exec_to_while_halt(~on_call, Ir.Bir.Expr.get{tmp_base}, body, regs, mem, 1, mh, hguard, e_body_h))}
    case BSp.BSp.Or2.inl{(+p_b, (+regs_b, (+mem_b, (+hp_b, (e_c, (+hdst_b, (+hrag_b3, (+hhp_b, (+hag_b, hrel_b))))))))) }:
      +s_dec = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}} : Ir.Bir.Stmt}
      +s_rb = RcP.decode_fast_read_byte_stmt(ptr_r, tmp_base)
      +s_w = {Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{},
        Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}} : Ir.Bir.Stmt}
      +s_c = RcP.decode_fast_cons_stmt(dst_r, tmp_base)
      +body = RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)
      +elen : {Nat.add(m, 1n+acc_len) == Nat.add(1n+m, acc_len) : Nat} = LP.LP.nat_add_succ_r(m, acc_len)
      +e_body = BSp.BSp.exec_to_seq(~on_call, s_dec, Ir.Bir.Stmt.seq{s_rb, Ir.Bir.Stmt.seq{s_w, s_c}},
        regs, mem, regs1, mem, Sm.Bir.Step.cont{regs_b, mem_b}, {==}, e_dec,
        BSp.BSp.exec_to_seq(~on_call, s_rb, Ir.Bir.Stmt.seq{s_w, s_c}, regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs_b, mem_b}, {==}, e_rb,
          BSp.BSp.exec_to_seq(~on_call, s_w, s_c, regs2, mem, regs3, mem, Sm.Bir.Step.cont{regs_b, mem_b}, {==}, e_w, e_c)))
      +hrag_b = BSp.BSp.regs_agree_below_trans(regs_b, Sm.Sem.reg_set(regs3, dst_r, p_b), Sm.Sem.reg_set(regs, dst_r, p_b), tmp_base,
        BSp.BSp.regs_agree_below_weaken(regs_b, Sm.Sem.reg_set(regs3, dst_r, p_b), tmp_base, 1n+tmp_base,
          Bp.BirP.lt_step(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base)), hrag_b3),
        BSp.BSp.regs_agree_below_set_congr(tmp_base, regs3, regs, dst_r, p_b, hrag3_0))
      +hptr_b = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, ptr_r), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst_r, p_b), ptr_r), ptr_w,
        BSp.BSp.regs_agree_below_get(regs_b, Sm.Sem.reg_set(regs, dst_r, p_b), tmp_base, ptr_r, hrag_b, hptr_lt),
        Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst_r, p_b), ptr_r), Sm.Sem.reg_get(regs, ptr_r), ptr_w,
          Bp.BirP.reg_get_set_other(regs, dst_r, ptr_r, p_b)(hptr_ne_dst), hptr_eq))
      +hi_b = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, tmp_base), Sm.Sem.reg_get(Sm.Sem.reg_set(regs3, dst_r, p_b), tmp_base), i_prev,
        BSp.BSp.regs_agree_below_get(regs_b, Sm.Sem.reg_set(regs3, dst_r, p_b), 1n+tmp_base, tmp_base, hrag_b3, Bp.BirP.lt_succ_self(tmp_base)),
        Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs3, dst_r, p_b), tmp_base), Sm.Sem.reg_get(regs3, tmp_base), i_prev,
          Bp.BirP.reg_get_set_other(regs3, dst_r, tmp_base, p_b)(RcP.lt_ne_sym(dst_r, tmp_base, hdst_lt)), hi3))
      +hpage0_b = BSp.BSp.nat_le_trans(RcP.PAGE0_END(), hp, hp_b, hpage0_hp, hhp_b)
      +hdag_b = RcP.word_dag_ok_frame_below(labs, mem, mem_b,
        RcP.mem_below_unwrap(mem_b, mem, RcP.PAGE0_END(), RcP.mem_below_weaken(mem_b, mem, RcP.PAGE0_END(), hp, hpage0_hp, hag_b)), hdag)
      +esl : {Con{b, BSp.BSp.slice_bytes(acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), 1n+m))}
              == BSp.BSp.slice_bytes(1n+acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)) : List<&2, Word(8n)>} =
        %Equal.sym(Word(8n), b, Sm.Sem.byte_get(mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)), hb_eq) :
          {Con{_, BSp.BSp.slice_bytes(acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), 1n+m))}
           == Con{Sm.Sem.byte_get(mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)),
                  BSp.BSp.slice_bytes(acc_len, mem0, 1n+Nat.add(Sm.Sem.addr32(ptr_w, 0), m))} : List<&2, Word(8n)>}
        Equal.cong(Nat, List<&2, Word(8n)>, n => Con{Sm.Sem.byte_get(mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)), BSp.BSp.slice_bytes(acc_len, mem0, n)},
          Nat.add(Sm.Sem.addr32(ptr_w, 0), 1n+m), 1n+Nat.add(Sm.Sem.addr32(ptr_w, 0), m), LP.LP.nat_add_succ_r(Sm.Sem.addr32(ptr_w, 0), m))
      +hrel_b_ok : RcP.ValRelBound(labs, mem_b, Sm.Sem.reg_get(regs_b, dst_r),
        Pg.Program.bytes(BSp.BSp.slice_bytes(1n+acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m))), hp_b) =
        %Equal.sym(Word(64n), Sm.Sem.reg_get(regs_b, dst_r), p_b, hdst_b) :
          RcP.ValRelBound(labs, mem_b, _, Pg.Program.bytes(BSp.BSp.slice_bytes(1n+acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m))), hp_b)
        %esl : RcP.ValRelBound(labs, mem_b, p_b, Pg.Program.bytes(_), hp_b)
        hrel_b
      %elen : RcP.DecodeFastOutcome(~on_call, labs,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, body}, dst_r, tmp_base, regs, mem,
        BSp.BSp.slice_bytes(_, mem0, Sm.Sem.addr32(ptr_w, 0)), hp, hp)
      RcP.decode_fast_loop_sound.join(~on_call, labs, ptr_r, dst_r, tmp_base, regs, mem, regs_b, mem_b, p_b, hp_b,
        BSp.BSp.slice_bytes(Nat.add(m, 1n+acc_len), mem0, Sm.Sem.addr32(ptr_w, 0)), hp,
        hguard, e_body, hrag_b, hhp_b, hag_b,
        rec_fn(regs_b, mem_b, hp_b, hpage0_b, hhp_b, hag_b, hptr_b, hi_b, hdag_b, hrel_b_ok))

def RcP.decode_fast_loop_sound.on_rb(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat, +m: Nat, +acc_len: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem0: List<&2, Word(8n)>,
  +regs1: List<&2, Word(64n)>, +ptr_w: Word(64n), +i_prev: Word(64n), +hp: Nat,
  +hptr_lt: {Nat.is_lt(ptr_r, tmp_base) == True{} : Bool},
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hptr_ne_dst: {Nat.is_eq(dst_r, ptr_r) == False{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hptr_eq: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hguard: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, tmp_base)) == True{} : Bool},
  +e_dec: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
            regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +hi1: {Sm.Sem.reg_get(regs1, tmp_base) == i_prev : Word(64n)},
  +hrag1_0: BSp.BSp.RegsAgreeBelow(regs1, regs, tmp_base),
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel_acc: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r),
    Pg.Program.bytes(BSp.BSp.slice_bytes(acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), 1n+m))), hp),
  +hb_eq: {Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0)) == Sm.Sem.byte_get(mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)) : Word(8n)},
  rb_res:
    LP.LP.Exists2(List<&2, Word(64n)>, regs2 =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.decode_fast_read_byte_stmt(ptr_r, tmp_base), regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs2, regs1, 1n+tmp_base),
                 {Sm.Sem.reg_get(regs2, 1n+tmp_base)
                   == Sd.Word.cat(8n, 56n, Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0)), Word.zero(56n)) : Word(64n)}))),
  rec_fn:
    @+regs_b: List<&2, Word(64n)> -> @+mem_b: List<&2, Word(8n)> -> @+hp_b: Nat ->
    {Nat.is_lt(RcP.PAGE0_END(), 1n+hp_b) == True{} : Bool} ->
    {Nat.is_lt(hp, 1n+hp_b) == True{} : Bool} ->
    RcP.MemBelow<mem_b, mem, hp> ->
    {Sm.Sem.reg_get(regs_b, ptr_r) == ptr_w : Word(64n)} ->
    {Sm.Sem.reg_get(regs_b, tmp_base) == i_prev : Word(64n)} ->
    RcP.WordDagOk<labs, mem_b> ->
    RcP.ValRelBound(labs, mem_b, Sm.Sem.reg_get(regs_b, dst_r),
      Pg.Program.bytes(BSp.BSp.slice_bytes(1n+acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m))), hp_b) ->
    RcP.DecodeFastOutcome(~on_call, labs,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)},
      dst_r, tmp_base, regs_b, mem_b,
      BSp.BSp.slice_bytes(Nat.add(m, 1n+acc_len), mem0, Sm.Sem.addr32(ptr_w, 0)), hp_b, hp_b)
) ->
  RcP.DecodeFastOutcome(~on_call, labs,
    Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)},
    dst_r, tmp_base, regs, mem,
    BSp.BSp.slice_bytes(Nat.add(1n+m, acc_len), mem0, Sm.Sem.addr32(ptr_w, 0)), hp, hp):
  (+regs2, (e_rb, (hrag2_1, hbyte2))) = rb_res
  +b = Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0))
  +w_addr = RcP.tbl_word_addr(b)
  +regs3 = Sm.Sem.reg_set(regs2, 2n+tmp_base, w_addr)
  +e_w_expr = {Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.const64{Lo.Lower.w64(32768)},
    Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.get{1n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}} : Ir.Bir.Expr}
  +ew_val : {Sm.Sem.eval_expr(e_w_expr, regs2, mem) == w_addr : Word(64n)} =
    Equal.cong(Word(64n), Word(64n), w => Word.add(64n, Lo.Lower.w64(32768), Sm.Sem.shl_n(7n, w)),
      Sm.Sem.reg_get(regs2, 1n+tmp_base), Sd.Word.cat(8n, 56n, b, Word.zero(56n)), hbyte2)
  +e_w : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, e_w_expr}, regs2, mem, Sm.Bir.Step.cont{regs3, mem}) =
    (%ew_val : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, e_w_expr}, regs2, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, 2n+tmp_base, _), mem});
     BSp.BSp.exec_to_set(~on_call, 2n+tmp_base, e_w_expr, regs2, mem))
  +hrag3_1 = BSp.BSp.regs_agree_below_trans(regs3, regs2, regs1, 1n+tmp_base,
    BSp.BSp.regs_agree_below_set_above(regs2, 2n+tmp_base, w_addr, 1n+tmp_base, BSp.BSp.nat_lt_plus(1n, 1n+tmp_base)), hrag2_1)
  +hrag3_0 = BSp.BSp.regs_agree_below_trans(regs3, regs1, regs, tmp_base,
    BSp.BSp.regs_agree_below_weaken(regs3, regs1, tmp_base, 1n+tmp_base, Bp.BirP.lt_step(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base)), hrag3_1),
    hrag1_0)
  +hi3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, tmp_base), Sm.Sem.reg_get(regs1, tmp_base), i_prev,
    BSp.BSp.regs_agree_below_get(regs3, regs1, 1n+tmp_base, tmp_base, hrag3_1, Bp.BirP.lt_succ_self(tmp_base)), hi1)
  +hdst3 = BSp.BSp.regs_agree_below_get(regs3, regs, tmp_base, dst_r, hrag3_0, hdst_lt)
  +hrel_w3 : RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs3, 2n+tmp_base), Pg.Program.word(8n, b), hp) =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, 2n+tmp_base), w_addr, Bp.BirP.reg_get_set_same(regs2, 2n+tmp_base, w_addr)) :
      RcP.ValRelBound(labs, mem, _, Pg.Program.word(8n, b), hp);
     RcP.val_rel_bound_weaken(labs, mem, Pg.Program.word(8n, b), w_addr, RcP.PAGE0_END(), hp, hpage0_hp,
       RcP.word_dag_ok_get(labs, mem, hdag, b)))
  +hrel_acc3 : RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs3, dst_r),
    Pg.Program.bytes(BSp.BSp.slice_bytes(acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), 1n+m))), hp) =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, dst_r), Sm.Sem.reg_get(regs, dst_r), hdst3) :
      RcP.ValRelBound(labs, mem, _, Pg.Program.bytes(BSp.BSp.slice_bytes(acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), 1n+m))), hp); hrel_acc)
  RcP.decode_fast_loop_sound.on_cons(~on_call, labs, ptr_r, dst_r, tmp_base, m, acc_len,
    regs, mem, mem0, regs1, regs2, regs3, ptr_w, i_prev, b, hp,
    hptr_lt, hdst_lt, hptr_ne_dst, hpage0_hp, hptr_eq, hguard, e_dec, e_rb, e_w, hi3, hrag3_0, hdag, hb_eq,
    RcP.decode_fast_cons_sound(~on_call, ~alloc, labs, hlabs, dst_r, tmp_base, regs3, mem, b,
      BSp.BSp.slice_bytes(acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), 1n+m)), hp, hdst_lt, hrel_w3, hrel_acc3),
    rec_fn)

def RcP.decode_fast_loop_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +ptr_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  rem: Nat, +acc_len: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem0: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +i_w: Word(64n), +lo: Nat, +hp: Nat,
  +hptr_lt: {Nat.is_lt(ptr_r, tmp_base) == True{} : Bool},
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hptr_ne_dst: {Nat.is_eq(dst_r, ptr_r) == False{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hslice_lo: {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), Nat.add(rem, acc_len)), 1n+lo) == True{} : Bool},
  +hag0: RcP.MemBelow<mem, mem0, lo>,
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hi: {Sm.Sem.reg_get(regs, tmp_base) == i_w : Word(64n)},
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel_acc: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r),
    Pg.Program.bytes(BSp.BSp.slice_bytes(acc_len, mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), rem))), hp),
  hrange: BSp.BSp.AddrRangeOk(rem, ptr_w, i_w)
) ->
  RcP.DecodeFastOutcome(~on_call, labs,
    Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)},
    dst_r, tmp_base, regs, mem,
    BSp.BSp.slice_bytes(Nat.add(rem, acc_len), mem0, Sm.Sem.addr32(ptr_w, 0)), hp, hp):
  match rem:
    case 0n:
      +hi0 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs, tmp_base), i_w, Word.zero(64n), hi, hrange)
      +hguard_z : {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, tmp_base)) == False{} : Bool} =
        Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, tmp_base), Word.zero(64n), hi0)
      +e_done = BSp.BSp.exec_to_while_done(~on_call, Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base), regs, mem, hguard_z)
      +hrel0 : RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r), Pg.Program.bytes(BSp.BSp.slice_bytes(acc_len, mem0, Sm.Sem.addr32(ptr_w, 0))), hp) =
        (%LP.LP.nat_add_zero_r(Sm.Sem.addr32(ptr_w, 0)) :
          RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, dst_r), Pg.Program.bytes(BSp.BSp.slice_bytes(acc_len, mem0, _)), hp); hrel_acc)
      BSp.BSp.Or2.inl{(Sm.Sem.reg_get(regs, dst_r), (regs, (mem, (hp,
        (e_done, ({==}, (BSp.BSp.regs_agree_below_set_same_id(tmp_base, regs, dst_r),
          (Bp.BirP.lt_succ_self(hp), (RcP.mem_below_refl(mem, hp), (hdag, hrel0)))))))))) }
    case 1n+(+m):
      (+i_prev, (+hi_inc, (+hi_nz, (+hhi, (+haddr_m, hr_prev))))) = hrange
      +hguard : {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, tmp_base)) == True{} : Bool} =
        Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, tmp_base)), Sm.Sem.is_nonzero(i_w), True{},
          Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, tmp_base), i_w, hi),
          Equal.cong(Bool, Bool, x => Bool.not(x), Sd.Word.is_zero(64n, i_w), False{}, hi_nz))
      +hsub1 : {Word.sub(64n, Sm.Sem.reg_get(regs, tmp_base), Lo.Lower.w64(1)) == i_prev : Word(64n)} =
        Equal.trans(Word(64n), Word.sub(64n, Sm.Sem.reg_get(regs, tmp_base), Lo.Lower.w64(1)),
          Word.sub(64n, Word.inc(64n, i_prev), Lo.Lower.w64(1)), i_prev,
          Equal.cong(Word(64n), Word(64n), w => Word.sub(64n, w, Lo.Lower.w64(1)), Sm.Sem.reg_get(regs, tmp_base), Word.inc(64n, i_prev),
            Equal.trans(Word(64n), Sm.Sem.reg_get(regs, tmp_base), i_w, Word.inc(64n, i_prev), hi, hi_inc)),
          BSp.BSp.word_sub_one_inc(i_prev))
      +regs1 = Sm.Sem.reg_set(regs, tmp_base, i_prev)
      +e_dec : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
        regs, mem, Sm.Bir.Step.cont{regs1, mem}) =
        (%hsub1 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
          regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, tmp_base, _), mem});
         BSp.BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, regs, mem))
      +hrag1_0 = BSp.BSp.regs_agree_below_set_above(regs, tmp_base, i_prev, tmp_base, Bp.BirP.lt_succ_self(tmp_base))
      +hptr1 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, ptr_r), Sm.Sem.reg_get(regs, ptr_r), ptr_w,
        BSp.BSp.regs_agree_below_get(regs1, regs, tmp_base, ptr_r, hrag1_0, hptr_lt), hptr)
      +hm_lt_lo : {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), m), lo) == True{} : Bool} =
        LP.LP.lt_base_from_add(Nat.add(Sm.Sem.addr32(ptr_w, 0), m), acc_len, lo,
          (%Equal.sym(Nat, Nat.add(Nat.add(Sm.Sem.addr32(ptr_w, 0), m), 1n+acc_len), Nat.add(Sm.Sem.addr32(ptr_w, 0), Nat.add(1n+m, acc_len)),
             Equal.trans(Nat, Nat.add(Nat.add(Sm.Sem.addr32(ptr_w, 0), m), 1n+acc_len),
               Nat.add(Sm.Sem.addr32(ptr_w, 0), Nat.add(m, 1n+acc_len)), Nat.add(Sm.Sem.addr32(ptr_w, 0), Nat.add(1n+m, acc_len)),
               BSp.BSp.nat_add_assoc(Sm.Sem.addr32(ptr_w, 0), m, 1n+acc_len),
               Equal.cong(Nat, Nat, n => Nat.add(Sm.Sem.addr32(ptr_w, 0), n), Nat.add(m, 1n+acc_len), Nat.add(1n+m, acc_len), LP.LP.nat_add_succ_r(m, acc_len)))) :
            {Nat.is_lt(_, 1n+lo) == True{} : Bool}; hslice_lo))
      +hb_eq : {Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0)) == Sm.Sem.byte_get(mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)) : Word(8n)} =
        Equal.trans(Word(8n), Sm.Sem.byte_get(mem, Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0)),
          Sm.Sem.byte_get(mem, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)), Sm.Sem.byte_get(mem0, Nat.add(Sm.Sem.addr32(ptr_w, 0), m)),
          Equal.cong(Nat, Word(8n), a => Sm.Sem.byte_get(mem, a), Sm.Sem.addr32(Word.add(64n, ptr_w, i_prev), 0), Nat.add(Sm.Sem.addr32(ptr_w, 0), m), haddr_m),
          BSp.BSp.mem_agree_below_get(mem, mem0, lo, Nat.add(Sm.Sem.addr32(ptr_w, 0), m), RcP.mem_below_unwrap(mem, mem0, lo, hag0), hm_lt_lo))
      +hslice_lo_m : {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), Nat.add(m, 1n+acc_len)), 1n+lo) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(m, 1n+acc_len), Nat.add(1n+m, acc_len), LP.LP.nat_add_succ_r(m, acc_len)) :
          {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), _), 1n+lo) == True{} : Bool}; hslice_lo)
      RcP.decode_fast_loop_sound.on_rb(~on_call, ~alloc, labs, hlabs, ptr_r, dst_r, tmp_base, m, acc_len,
        regs, mem, mem0, regs1, ptr_w, i_prev, hp, hptr_lt, hdst_lt, hptr_ne_dst, hpage0_hp, hptr, hguard, e_dec,
        Bp.BirP.reg_get_set_same(regs, tmp_base, i_prev), hrag1_0, hdag, hrel_acc, hb_eq,
        RcP.decode_fast_read_byte_sound(~on_call, ptr_r, tmp_base, regs1, mem, ptr_w, i_prev, hptr1, Bp.BirP.reg_get_set_same(regs, tmp_base, i_prev), hhi),
        regs_b => mem_b => hp_b => hpage0_b => hhp_b => hag_b => hptr_b => hi_b => hdag_b => hrel_b =>
          RcP.decode_fast_loop_sound(~on_call, ~alloc, labs, hlabs, ptr_r, dst_r, tmp_base, m, 1n+acc_len,
            regs_b, mem_b, mem0, ptr_w, i_prev, lo, hp_b, hptr_lt, hdst_lt, hptr_ne_dst, hpage0_b,
            BSp.BSp.nat_le_trans(lo, hp, hp_b, hlo_hp, hhp_b), hslice_lo_m,
            RcP.mem_below_trans(mem_b, mem, mem0, lo, RcP.mem_below_weaken(mem_b, mem, lo, hp, hlo_hp, hag_b), hag0),
            hptr_b, hi_b, hdag_b, hrel_b, hr_prev))

def RcP.slice_bytes_agree_above(
  len: Nat, +m1: List<&2, Word(8n)>, +m2: List<&2, Word(8n)>, +ptr: Nat, +lo: Nat,
  +hag: RcP.MemAgreeAbove(m1, m2, lo),
  +hle: {Nat.is_lt(lo, 1n+ptr) == True{} : Bool}
) -> {BSp.BSp.slice_bytes(len, m1, ptr) == BSp.BSp.slice_bytes(len, m2, ptr) : List<&2, Word(8n)>}:
  match len:
    case 0n: {==}
    case 1n+p:
      +hb = RcP.mem_agree_above_get(m1, m2, lo, ptr, hag, hle)
      +hr = RcP.slice_bytes_agree_above(p, m1, m2, 1n+ptr, lo, hag, Bp.BirP.lt_step(lo, 1n+ptr, hle))
      %Equal.sym(Word(8n), Sm.Sem.byte_get(m1, ptr), Sm.Sem.byte_get(m2, ptr), hb) :
        {Con{_, BSp.BSp.slice_bytes(p, m1, 1n+ptr)} == Con{Sm.Sem.byte_get(m2, ptr), BSp.BSp.slice_bytes(p, m2, 1n+ptr)} : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => Con{Sm.Sem.byte_get(m2, ptr), xs},
        BSp.BSp.slice_bytes(p, m1, 1n+ptr), BSp.BSp.slice_bytes(p, m2, 1n+ptr), hr)

def RcP.regs_agree_below_rc_to_bsp(
  +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, n: Nat,
  h: RcP.RegsAgreeBelow(r1, r2, n)
) -> BSp.BSp.RegsAgreeBelow(r1, r2, n):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match h:
        case Tuple{hd, tl}: Tuple{hd, RcP.regs_agree_below_rc_to_bsp(r1, r2, p, tl)}

def RcP.emit_decode_bytes_fast_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +ptr_r: Nat, +len_r: Nat, +dst_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r_dag: List<&2, Word(64n)>, +m_dag: List<&2, Word(8n)>,
  +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>,
  +bs: List<&2, Word(8n)>, +hp: Nat,
  +h256_hp: {Nat.is_lt(256n, 1n+hp) == True{} : Bool},
  +e_dag: BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_init_word_dag(tmp_base), regs, mem, Sm.Bir.Step.cont{r_dag, m_dag}),
  +e_nil: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{dst_r, Ir.Bir.Expr.const64{Lo.Lower.w64(328)}}, r_dag, m_dag, Sm.Bir.Step.cont{r1, m_dag}),
  +e_i: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}}, r1, m_dag, Sm.Bir.Step.cont{r2, m_dag}),
  +hble_dag: RcP.MemBelow<m_dag, mem, 256n>,
  +hrag2_0: BSp.BSp.RegsAgreeBelow(r2, Sm.Sem.reg_set(regs, dst_r, Lo.Lower.w64(328)), tmp_base),
  w_out: RcP.DecodeFastOutcome(~on_call, labs,
           Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)},
           dst_r, tmp_base, r2, m_dag, bs, hp, hp)
) ->
  RcP.DecodeFastOutcome(~on_call, labs, Rc.Rc.emit_decode_bytes_fast(ptr_r, len_r, dst_r, tmp_base),
    dst_r, tmp_base, regs, mem, bs, hp, 256n):
  match w_out:
    case BSp.BSp.Or2.inr{(+mh, eh)}:
      +s_dag = Rc.Rc.emit_init_word_dag(tmp_base)
      +s_nil = {Ir.Bir.Stmt.set{dst_r, Ir.Bir.Expr.const64{Lo.Lower.w64(328)}} : Ir.Bir.Stmt}
      +s_i = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}} : Ir.Bir.Stmt}
      +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)} : Ir.Bir.Stmt}
      BSp.BSp.Or2.inr{(mh, BSp.BSp.exec_to_seq(~on_call, s_dag, Ir.Bir.Stmt.seq{s_nil, Ir.Bir.Stmt.seq{s_i, s_wh}},
        regs, mem, r_dag, m_dag, Sm.Bir.Step.halt{1, mh}, {==}, e_dag,
        BSp.BSp.exec_to_seq(~on_call, s_nil, Ir.Bir.Stmt.seq{s_i, s_wh}, r_dag, m_dag, r1, m_dag, Sm.Bir.Step.halt{1, mh}, {==}, e_nil,
          BSp.BSp.exec_to_seq(~on_call, s_i, s_wh, r1, m_dag, r2, m_dag, Sm.Bir.Step.halt{1, mh}, {==}, e_i, eh))))}
    case BSp.BSp.Or2.inl{(+p_res, (+regs_f, (+mem_f, (+hp_f, (e_wh, (hdst_f, (hrag_f, (hhp_f, (hag_f, (hdag_f, hrel_f))))))))))}:
      +s_dag = Rc.Rc.emit_init_word_dag(tmp_base)
      +s_nil = {Ir.Bir.Stmt.set{dst_r, Ir.Bir.Expr.const64{Lo.Lower.w64(328)}} : Ir.Bir.Stmt}
      +s_i = {Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}} : Ir.Bir.Stmt}
      +s_wh = {Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)} : Ir.Bir.Stmt}
      +e_all = BSp.BSp.exec_to_seq(~on_call, s_dag, Ir.Bir.Stmt.seq{s_nil, Ir.Bir.Stmt.seq{s_i, s_wh}},
        regs, mem, r_dag, m_dag, Sm.Bir.Step.cont{regs_f, mem_f}, {==}, e_dag,
        BSp.BSp.exec_to_seq(~on_call, s_nil, Ir.Bir.Stmt.seq{s_i, s_wh}, r_dag, m_dag, r1, m_dag, Sm.Bir.Step.cont{regs_f, mem_f}, {==}, e_nil,
          BSp.BSp.exec_to_seq(~on_call, s_i, s_wh, r1, m_dag, r2, m_dag, Sm.Bir.Step.cont{regs_f, mem_f}, {==}, e_i, e_wh)))
      +hrag_all = BSp.BSp.regs_agree_below_trans(regs_f, Sm.Sem.reg_set(r2, dst_r, p_res), Sm.Sem.reg_set(regs, dst_r, p_res), tmp_base,
        hrag_f, BSp.BSp.regs_agree_below_trans(Sm.Sem.reg_set(r2, dst_r, p_res),
          Sm.Sem.reg_set(Sm.Sem.reg_set(regs, dst_r, Lo.Lower.w64(328)), dst_r, p_res), Sm.Sem.reg_set(regs, dst_r, p_res), tmp_base,
          BSp.BSp.regs_agree_below_set_congr(tmp_base, r2, Sm.Sem.reg_set(regs, dst_r, Lo.Lower.w64(328)), dst_r, p_res, hrag2_0),
          BSp.BSp.regs_agree_below_set_same_twice(tmp_base, regs, dst_r, Lo.Lower.w64(328), p_res)))
      +hag_all = RcP.mem_below_trans(mem_f, m_dag, mem, 256n, RcP.mem_below_weaken(mem_f, m_dag, 256n, hp, h256_hp, hag_f), hble_dag)
      BSp.BSp.Or2.inl{(p_res, (regs_f, (mem_f, (hp_f, (e_all, (hdst_f, (hrag_all, (hhp_f, (hag_all, (hdag_f, hrel_f))))))))))}

def RcP.emit_decode_bytes_fast_sound.on_dag(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +ptr_r: Nat, +len_r: Nat, +dst_r: Nat, +tmp_base: Nat, +len: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +len_w: Word(64n), +lo: Nat, +hp: Nat,
  +hptr_lt: {Nat.is_lt(ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(len_r, tmp_base) == True{} : Bool},
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hptr_ne_dst: {Nat.is_eq(dst_r, ptr_r) == False{} : Bool},
  +hlen_ne_dst: {Nat.is_eq(dst_r, len_r) == False{} : Bool},
  +hpage0_ptr: {Nat.is_lt(RcP.PAGE0_END(), 1n+Sm.Sem.addr32(ptr_w, 0)) == True{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hslice_lo: {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), len), 1n+lo) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, len_r) == len_w : Word(64n)},
  hrange: BSp.BSp.AddrRangeOk(len, ptr_w, len_w),
  dag_out: RcP.InitDagOut(~on_call, labs, tmp_base, regs, mem)
) ->
  RcP.DecodeFastOutcome(~on_call, labs, Rc.Rc.emit_decode_bytes_fast(ptr_r, len_r, dst_r, tmp_base),
    dst_r, tmp_base, regs, mem, BSp.BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)), hp, 256n):
  match dag_out:
    case Tuple{+r_dag, Tuple{+m_dag, Tuple{e_dag, Tuple{+hdag, Tuple{+hble_dag, Tuple{habv_dag, hreg_dag}}}}}}:
      +hrag_dag = RcP.regs_agree_below_rc_to_bsp(r_dag, regs, tmp_base, hreg_dag)
      +r1 = Sm.Sem.reg_set(r_dag, dst_r, Lo.Lower.w64(328))
      +r2 = Sm.Sem.reg_set(r1, tmp_base, len_w)
      +hlen1 = Equal.trans(Word(64n), Sm.Sem.reg_get(r1, len_r), Sm.Sem.reg_get(r_dag, len_r), len_w,
        Bp.BirP.reg_get_set_other(r_dag, dst_r, len_r, Lo.Lower.w64(328))(hlen_ne_dst),
        Equal.trans(Word(64n), Sm.Sem.reg_get(r_dag, len_r), Sm.Sem.reg_get(regs, len_r), len_w,
          BSp.BSp.regs_agree_below_get(r_dag, regs, tmp_base, len_r, hrag_dag, hlen_lt), hlen))
      +e_nil = BSp.BSp.exec_to_set(~on_call, dst_r, Ir.Bir.Expr.const64{Lo.Lower.w64(328)}, r_dag, m_dag)
      +e_i : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}}, r1, m_dag, Sm.Bir.Step.cont{r2, m_dag}) =
        (%hlen1 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{len_r}}, r1, m_dag, Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, tmp_base, _), m_dag});
         BSp.BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.get{len_r}, r1, m_dag))
      +hrag2_0 = BSp.BSp.regs_agree_below_trans(r2, r1, Sm.Sem.reg_set(regs, dst_r, Lo.Lower.w64(328)), tmp_base,
        BSp.BSp.regs_agree_below_set_above(r1, tmp_base, len_w, tmp_base, Bp.BirP.lt_succ_self(tmp_base)),
        BSp.BSp.regs_agree_below_set_congr(tmp_base, r_dag, regs, dst_r, Lo.Lower.w64(328), hrag_dag))
      +hptr2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, ptr_r), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst_r, Lo.Lower.w64(328)), ptr_r), ptr_w,
        BSp.BSp.regs_agree_below_get(r2, Sm.Sem.reg_set(regs, dst_r, Lo.Lower.w64(328)), tmp_base, ptr_r, hrag2_0, hptr_lt),
        Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, dst_r, Lo.Lower.w64(328)), ptr_r), Sm.Sem.reg_get(regs, ptr_r), ptr_w,
          Bp.BirP.reg_get_set_other(regs, dst_r, ptr_r, Lo.Lower.w64(328))(hptr_ne_dst), hptr))
      +hdst2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, dst_r), Sm.Sem.reg_get(r1, dst_r), Lo.Lower.w64(328),
        Bp.BirP.reg_get_set_other(r1, tmp_base, dst_r, len_w)(Bp.BirP.lt_ne(dst_r, tmp_base, hdst_lt)),
        Bp.BirP.reg_get_set_same(r_dag, dst_r, Lo.Lower.w64(328)))
      +hrel_nil : RcP.ValRelBound(labs, m_dag, Sm.Sem.reg_get(r2, dst_r), Pg.Program.bytes([]), hp) =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r2, dst_r), Lo.Lower.w64(328), hdst2) : RcP.ValRelBound(labs, m_dag, _, Pg.Program.bytes([]), hp);
         RcP.val_rel_bound_weaken(labs, m_dag, Pg.Program.bytes([]), Lo.Lower.w64(328), RcP.PAGE0_END(), hp, hpage0_hp,
           RcP.word_dag_ok_nil(labs, m_dag, hdag)))
      +hslice_lo0 : {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), Nat.add(len, 0n)), 1n+lo) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(len, 0n), len, LP.LP.nat_add_zero_r(len)) :
          {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), _), 1n+lo) == True{} : Bool}; hslice_lo)
      +w_raw = RcP.decode_fast_loop_sound(~on_call, ~alloc, labs, hlabs, ptr_r, dst_r, tmp_base, len, 0n,
        r2, m_dag, m_dag, ptr_w, len_w, lo, hp, hptr_lt, hdst_lt, hptr_ne_dst, hpage0_hp, hlo_hp, hslice_lo0,
        RcP.mem_below_refl(m_dag, lo), hptr2, Bp.BirP.reg_get_set_same(r1, tmp_base, len_w), hdag, hrel_nil, hrange)
      +esl_eq : {BSp.BSp.slice_bytes(Nat.add(len, 0n), m_dag, Sm.Sem.addr32(ptr_w, 0))
                 == BSp.BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)) : List<&2, Word(8n)>} =
        Equal.trans(List<&2, Word(8n)>,
          BSp.BSp.slice_bytes(Nat.add(len, 0n), m_dag, Sm.Sem.addr32(ptr_w, 0)),
          BSp.BSp.slice_bytes(len, m_dag, Sm.Sem.addr32(ptr_w, 0)),
          BSp.BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)),
          Equal.cong(Nat, List<&2, Word(8n)>, n => BSp.BSp.slice_bytes(n, m_dag, Sm.Sem.addr32(ptr_w, 0)),
            Nat.add(len, 0n), len, LP.LP.nat_add_zero_r(len)),
          RcP.slice_bytes_agree_above(len, m_dag, mem, Sm.Sem.addr32(ptr_w, 0), RcP.PAGE0_END(), habv_dag, hpage0_ptr))
      +w_out : RcP.DecodeFastOutcome(~on_call, labs,
          Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)},
          dst_r, tmp_base, r2, m_dag, BSp.BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)), hp, hp) =
        (%esl_eq : RcP.DecodeFastOutcome(~on_call, labs,
          Ir.Bir.Stmt.while{Ir.Bir.Expr.get{tmp_base}, RcP.decode_fast_body_stmt(ptr_r, dst_r, tmp_base)},
          dst_r, tmp_base, r2, m_dag, _, hp, hp); w_raw)
      RcP.emit_decode_bytes_fast_sound.join(~on_call, labs, ptr_r, len_r, dst_r, tmp_base, regs, mem,
        r_dag, m_dag, r1, r2, BSp.BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)), hp,
        BSp.BSp.nat_le_trans(256n, RcP.PAGE0_END(), hp, RcP.nat_le_of_u32(256, 65536, {==}), hpage0_hp),
        e_dag, e_nil, e_i, hble_dag, hrag2_0, w_out)

# Theorem 6.1: Full `Rc.emit_decode_bytes_fast` Soundness (O(1) immortal Word(8) table + 3 Tups/byte)!
def RcP.emit_decode_bytes_fast_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +ptr_r: Nat, +len_r: Nat, +dst_r: Nat, +tmp_base: Nat, +len: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +len_w: Word(64n), +lo: Nat, +hp: Nat,
  +hptr_lt: {Nat.is_lt(ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(len_r, tmp_base) == True{} : Bool},
  +hdst_lt: {Nat.is_lt(dst_r, tmp_base) == True{} : Bool},
  +hptr_ne_dst: {Nat.is_eq(dst_r, ptr_r) == False{} : Bool},
  +hlen_ne_dst: {Nat.is_eq(dst_r, len_r) == False{} : Bool},
  +hpage0_ptr: {Nat.is_lt(RcP.PAGE0_END(), 1n+Sm.Sem.addr32(ptr_w, 0)) == True{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hslice_lo: {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), len), 1n+lo) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, ptr_r) == ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, len_r) == len_w : Word(64n)},
  hrange: BSp.BSp.AddrRangeOk(len, ptr_w, len_w),
  hpre: BSp.BSp.Or2<RcP.WordDagOk<labs, mem>, {Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)) == True{} : Bool}>
) ->
  RcP.DecodeFastOutcome(~on_call, labs, Rc.Rc.emit_decode_bytes_fast(ptr_r, len_r, dst_r, tmp_base),
    dst_r, tmp_base, regs, mem, BSp.BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)), hp, 256n):
  RcP.emit_decode_bytes_fast_sound.on_dag(~on_call, ~alloc, labs, hlabs, ptr_r, len_r, dst_r, tmp_base, len,
    regs, mem, ptr_w, len_w, lo, hp, hptr_lt, hlen_lt, hdst_lt, hptr_ne_dst, hlen_ne_dst,
    hpage0_ptr, hpage0_hp, hlo_hp, hslice_lo, hptr, hlen, hrange,
    RcP.init_word_dag_sound(~on_call, labs, hlabs, tmp_base, regs, mem, hpre))


# --- 6B. `Rc.emit_encode_bytes_fast` Soundness (O(1) Table Fast Path + Dynamic Slow Fallback) ---

def RcP.word_add_one_eq_inc(+k: Nat, +w: Word(k)) -> {Word.add(k, w, RcP.nat_word(k, 1n)) == Word.inc(k, w) : Word(k)}:
  +n = Word.to_nat(k, w)
  +ew = RcP.nat_word_of_to_nat(k, w)
  Equal.trans(Word(k), Word.add(k, w, RcP.nat_word(k, 1n)),
    RcP.nat_word(k, Nat.add(n, 1n)), Word.inc(k, w),
    Equal.trans(Word(k), Word.add(k, w, RcP.nat_word(k, 1n)),
      Word.add(k, RcP.nat_word(k, n), RcP.nat_word(k, 1n)), RcP.nat_word(k, Nat.add(n, 1n)),
      Equal.cong(Word(k), Word(k), x => Word.add(k, x, RcP.nat_word(k, 1n)), w, RcP.nat_word(k, n), Equal.sym(Word(k), RcP.nat_word(k, n), w, ew)),
      RcP.nat_word_add(k, n, 1n)),
    Equal.trans(Word(k), RcP.nat_word(k, Nat.add(n, 1n)), Word.inc(k, RcP.nat_word(k, n)), Word.inc(k, w),
      Equal.cong(Nat, Word(k), m => RcP.nat_word(k, m), Nat.add(n, 1n), 1n+n,
        Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n, LP.LP.nat_add_succ_r(n, 0n),
          Equal.cong(Nat, Nat, m => 1n+m, Nat.add(n, 0n), n, LP.LP.nat_add_zero_r(n)))),
      Equal.cong(Word(k), Word(k), x => Word.inc(k, x), RcP.nat_word(k, n), w, ew)))

def RcP.val_rel_bound_to_rel(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, t: Bk.Term, +v64: Word(64n), +bound: Nat,
  rel: RcP.ValRelBound(labs, mem, v64, t, bound)
) -> RcP.ValRel(labs, mem, v64, t):
  match t:
    case Bk.Term.Lab{_}: rel
    case Bk.Term.Rfl{}: rel
    case Bk.Term.Tup{_, a, b}:
      (+rc, (hal, (hnn, (_, (hhdr, (ra, rb)))))) = rel
      (rc, (hal, (hnn, (hhdr,
        (RcP.val_rel_bound_to_rel(labs, mem, a, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 8)), bound, ra),
         RcP.val_rel_bound_to_rel(labs, mem, b, Sm.Sem.load64(mem, Sm.Sem.addr32(v64, 16)), bound, rb))))))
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

def RcP.not_is_lt_eq_is_ge(c: Cmp) -> {Bool.not(Cmp.is_lt(c)) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def RcP.low2_of_low3(w: Word(64n), h: {Sd.Word.low(3n, 61n, w) == Word.zero(3n) : Word(3n)}) ->
  {Sd.Word.low(2n, 62n, w) == Word.zero(2n) : Word(2n)}:
  match w:
    case WCon{b0, WCon{b1, WCon{_, _}}}:
      Equal.cong(Word(3n), Word(2n), x => Sd.Word.low(2n, 1n, x), Sd.Word.low(3n, 61n, w), Word.zero(3n), h)

def RcP.tup_q1_lo_hdr(rc: U32) ->
  {Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2)))
    == Lo.Lower.w64(Lo.Lower.tup_q1_lo()) : Word(64n)}:
  match rc:
    case U32{rw}:
      Equal.cong(Word(32n), Word(64n), w => Sd.Word.pad(32n, 32n, w),
        Sd.Word.low(32n, 32n, Sd.Word.cat(32n, 32n, Ar.bits(Lo.Lower.tup_q1_lo()), rw)),
        Ar.bits(Lo.Lower.tup_q1_lo()),
        RcP.word_low_cat(32n, 32n, Ar.bits(Lo.Lower.tup_q1_lo()), rw))

def RcP.exec_check_tup_raw(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +r: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +rc: U32,
  +hal: {Sd.Word.low(3n, 61n, Sm.Sem.reg_get(regs, r)) == Word.zero(3n) : Word(3n)},
  +hnn: {Sd.Word.is_zero(64n, Sm.Sem.reg_get(regs, r)) == False{} : Bool},
  +hhdr: {Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, r), 0)) == Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2) : Word(64n)}
) -> BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(r), regs, mem, Sm.Bir.Step.cont{regs, mem}):
  +v = Sm.Sem.reg_get(regs, r)
  +is_ptr = {Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    Ir.Bir.Expr.op{Ir.Bir.Op.ne{}, Ir.Bir.Expr.get{r}, Ir.Bir.Expr.const64{Word.zero(64n)}}} : Ir.Bir.Expr}
  +hptr_ok = RcP.prj_is_ptr_true(r, regs, mem, hal, hnn)
  +hld32 : {Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)) == Lo.Lower.w64(Lo.Lower.tup_q1_lo()) : Word(64n)} =
    Equal.trans(Word(64n), Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)),
      Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)))),
      Lo.Lower.w64(Lo.Lower.tup_q1_lo()),
      LP.LP.load32_from_load64(mem, Sm.Sem.addr32(v, 0)),
      Equal.trans(Word(64n),
        Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)))),
        Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2))),
        Lo.Lower.w64(Lo.Lower.tup_q1_lo()),
        Equal.cong(Word(64n), Word(64n), w => Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, w)),
          Sm.Sem.load64(mem, Sm.Sem.addr32(v, 0)),
          Vl.Node.header(rc, Vl.NodeKind.tup{}, LP.LP.tup_flags(Bk.Quan.Q1{}), 2), hhdr),
        RcP.tup_q1_lo_hdr(rc)))
  +htup_ok : {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lo.Lower.w64(Lo.Lower.tup_q1_lo()))))) == True{} : Bool} =
    Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Lo.Lower.w64(Lo.Lower.tup_q1_lo()))))),
      Sm.Sem.load32(mem, Sm.Sem.addr32(v, 0)), Lo.Lower.w64(Lo.Lower.tup_q1_lo()), hld32)
  BSp.BSp.exec_to_if_true(~on_call, is_ptr,
    Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(Lo.Lower.tup_q1_lo())}},
      Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}},
    Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.cont{regs, mem}, hptr_ok,
    BSp.BSp.exec_to_if_true(~on_call,
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.load32{Ir.Bir.Expr.get{r}, 0}, Ir.Bir.Expr.const64{Lo.Lower.w64(Lo.Lower.tup_q1_lo())}},
      Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}, regs, mem, Sm.Bir.Step.cont{regs, mem}, htup_ok,
      BSp.BSp.exec_to_nop(~on_call, regs, mem)))

def RcP.exec_check_tup_ok(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +r: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term,
  hrel: RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, r), Bk.Term.Tup{Bk.Quan.Q1{}, a, b})
) -> BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(r), regs, mem, Sm.Bir.Step.cont{regs, mem}):
  (+rc, (+hal, (+hnn, (+hhdr, _)))) = hrel
  RcP.exec_check_tup_raw(~on_call, r, regs, mem, rc, hal, hnn, hhdr)

# Count pass under `RcP.ValRel` (handles immortal `Nil{}` at 328 AND any `rc` on `Con` nodes!)
def RcP.encode_count_while_sound.cons_join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +out_len_r: Nat, +tmp_base: Nat, +rest: List<&2, Word(8n)>,
  +regs: List<&2, Word(64n)>, +regs5: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +acc: Word(64n),
  +hguard: {Sm.Sem.is_nonzero(Sm.Sem.reg_get(regs, 8n+tmp_base)) == True{} : Bool},
  +e_body: BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_count_body_stmt(out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs5, mem}),
  +hrag5: BSp.BSp.RegsAgreeBelow(regs5, Sm.Sem.reg_set(regs, out_len_r, Word.inc(64n, acc)), tmp_base),
  rec:
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.BSp.encode_count_body_stmt(out_len_r, tmp_base)},
        regs5, mem, Sm.Bir.Step.cont{regs_f, mem}),
      LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.BSp.word64_add_nat(List.length(&2, Word(8n), rest), Word.inc(64n, acc)) : Word(64n)},
                 BSp.BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs5, out_len_r, BSp.BSp.word64_add_nat(List.length(&2, Word(8n), rest), Word.inc(64n, acc))), tmp_base))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.BSp.encode_count_body_stmt(out_len_r, tmp_base)},
      regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.BSp.word64_add_nat(List.length(&2, Word(8n), rest), Word.inc(64n, acc)) : Word(64n)},
               BSp.BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs, out_len_r, BSp.BSp.word64_add_nat(List.length(&2, Word(8n), rest), Word.inc(64n, acc))), tmp_base)))):
  (+regs_f, (e_rest, (hlen_f, hrag_f))) = rec
  +w_f = BSp.BSp.word64_add_nat(List.length(&2, Word(8n), rest), Word.inc(64n, acc))
  +hrag_all = BSp.BSp.regs_agree_below_trans(regs_f, Sm.Sem.reg_set(regs5, out_len_r, w_f), Sm.Sem.reg_set(regs, out_len_r, w_f), tmp_base,
    hrag_f, BSp.BSp.regs_agree_below_trans(Sm.Sem.reg_set(regs5, out_len_r, w_f),
      Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, Word.inc(64n, acc)), out_len_r, w_f), Sm.Sem.reg_set(regs, out_len_r, w_f), tmp_base,
      BSp.BSp.regs_agree_below_set_congr(tmp_base, regs5, Sm.Sem.reg_set(regs, out_len_r, Word.inc(64n, acc)), out_len_r, w_f, hrag5),
      BSp.BSp.regs_agree_below_set_same_twice(tmp_base, regs, out_len_r, Word.inc(64n, acc), w_f)))
  (regs_f, (BSp.BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{8n+tmp_base}, BSp.BSp.encode_count_body_stmt(out_len_r, tmp_base),
    regs, mem, regs5, mem, Sm.Bir.Step.cont{regs_f, mem}, hguard, {==}, e_body, e_rest), (hlen_f, hrag_all)))

def RcP.encode_count_while_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +out_len_r: Nat, +tmp_base: Nat, out: List<&2, Word(8n)>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +acc: Word(64n),
  +hout_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hdone1: {Sm.Sem.reg_get(regs, 8n+tmp_base) == Lo.Lower.w64(1) : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, out_len_r) == acc : Word(64n)},
  +hrel: RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, tmp_base), Pg.Program.bytes(out))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.get{8n+tmp_base}, BSp.BSp.encode_count_body_stmt(out_len_r, tmp_base)},
      regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.BSp.word64_add_nat(List.length(&2, Word(8n), out), acc) : Word(64n)},
               BSp.BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs, out_len_r, BSp.BSp.word64_add_nat(List.length(&2, Word(8n), out), acc)), tmp_base)))):
  (+hl_unit, (_, (_, (+hl_nil, (+hl_con, _))))) = hlabs
  match out:
    case Nil{}:
      (_, (_, (_, (_, (r_tag, r_u))))) = hrel
      +cur = Sm.Sem.reg_get(regs, tmp_base)
      +tag_v = Sm.Sem.load64(mem, Sm.Sem.addr32(cur, 8))
      +fs_v = Sm.Sem.load64(mem, Sm.Sem.addr32(cur, 16))
      +htag_nil = RcP.val_rel_lab_eq(labs, mem, tag_v, Pg.Program.name.nil(), Lo.Lower.lab.nil(), hl_nil, r_tag)
      +hfs_u = RcP.val_rel_lab_eq(labs, mem, fs_v, Pg.Program.name.unit(), Lo.Lower.lab.unit(), hl_unit, r_u)
      +regs1 = Sm.Sem.reg_set(regs, 1n+tmp_base, tag_v)
      +regs2 = Sm.Sem.reg_set(regs1, 2n+tmp_base, fs_v)
      +regs3 = Sm.Sem.reg_set(regs2, 8n+tmp_base, Word.zero(64n))
      +e_chk = RcP.exec_check_tup_ok(~on_call, labs, tmp_base, regs, mem,
        Bk.Term.Lab{Pg.Program.name.nil()}, Bk.Term.Lab{Pg.Program.name.unit()}, hrel)
      +e_tag = BSp.BSp.exec_to_set(~on_call, 1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}, regs, mem)
      +hcur1 = Bp.BirP.reg_get_set_other(regs, 1n+tmp_base, tmp_base, tag_v)(Bp.BirP.lt_ne(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base)))
      +e_fs : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}) =
        (%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs1, tmp_base), cur, hcur1) :
          BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, 2n+tmp_base, _), mem});
         BSp.BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}, regs1, mem))
      +htag2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 1n+tmp_base), Sm.Sem.reg_get(regs1, 1n+tmp_base),
        Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab()),
        Bp.BirP.reg_get_set_other(regs1, 2n+tmp_base, 1n+tmp_base, fs_v)(Bp.BirP.lt_ne(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 1n+tmp_base), tag_v,
          Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab()),
          Bp.BirP.reg_get_set_same(regs, 1n+tmp_base, tag_v), htag_nil))
      +hcond_nil = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab()))))),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab()), htag2)
      +hfs2_u = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 2n+tmp_base), fs_v,
        Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()), Bp.BirP.reg_get_set_same(regs1, 2n+tmp_base, fs_v), hfs_u)
      +e_exp = BSp.BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs2, mem, hfs2_u)
      +e_done0 = BSp.BSp.exec_to_set(~on_call, 8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, regs2, mem)
      +s_else : Ir.Bir.Stmt = Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.con())},
        Ir.Bir.do([
          Lo.Lower.emit_check_tup(2n+tmp_base),
          Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
          Lo.Lower.emit_check_tup(2n+tmp_base),
          Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
          Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}]),
        Ir.Bir.Stmt.halt{2}}
      +s_if : Ir.Bir.Stmt = Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.nil())},
        Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}}, s_else}
      +e_body = BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(tmp_base),
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}},
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if}},
        regs, mem, regs, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e_chk,
        BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}},
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if},
          regs, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e_tag,
          BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if,
            regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e_fs,
            BSp.BSp.exec_to_if_true(~on_call,
              Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.nil())},
              Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
                Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}}, s_else,
              regs2, mem, Sm.Bir.Step.cont{regs3, mem}, hcond_nil,
              BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
                Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
                regs2, mem, regs2, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e_exp, e_done0)))))
      +hguard1 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, 8n+tmp_base), Lo.Lower.w64(1), hdone1)
      +hguard0 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs3, 8n+tmp_base), Word.zero(64n),
        Bp.BirP.reg_get_set_same(regs2, 8n+tmp_base, Word.zero(64n)))
      +e_all = BSp.BSp.exec_to_while_step(~on_call, Ir.Bir.Expr.get{8n+tmp_base}, BSp.BSp.encode_count_body_stmt(out_len_r, tmp_base),
        regs, mem, regs3, mem, Sm.Bir.Step.cont{regs3, mem}, hguard1, {==}, e_body,
        BSp.BSp.exec_to_while_done(~on_call, Ir.Bir.Expr.get{8n+tmp_base}, BSp.BSp.encode_count_body_stmt(out_len_r, tmp_base), regs3, mem, hguard0))
      +hrag3 = BSp.BSp.regs_agree_below_trans(regs3, regs2, regs, tmp_base,
        BSp.BSp.regs_agree_below_set_above(regs2, 8n+tmp_base, Word.zero(64n), tmp_base, BSp.BSp.nat_lt_plus(8n, tmp_base)),
        BSp.BSp.regs_agree_below_trans(regs2, regs1, regs, tmp_base,
          BSp.BSp.regs_agree_below_set_above(regs1, 2n+tmp_base, fs_v, tmp_base, BSp.BSp.nat_lt_plus(2n, tmp_base)),
          BSp.BSp.regs_agree_below_set_above(regs, 1n+tmp_base, tag_v, tmp_base, BSp.BSp.nat_lt_plus(1n, tmp_base))))
      +hlen3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, out_len_r), Sm.Sem.reg_get(regs, out_len_r), acc,
        BSp.BSp.regs_agree_below_get(regs3, regs, tmp_base, out_len_r, hrag3, hout_lt), hlen)
      +hrag_fin = BSp.BSp.regs_agree_below_trans(regs3, regs, Sm.Sem.reg_set(regs, out_len_r, acc), tmp_base, hrag3,
        (%hlen : BSp.BSp.RegsAgreeBelow(regs, Sm.Sem.reg_set(regs, out_len_r, _), tmp_base); BSp.BSp.regs_agree_below_set_same_id(tmp_base, regs, out_len_r)))
      (regs3, (e_all, (hlen3, hrag_fin)))
    case Con{+b, +rest}:
      (_, (_, (_, (_, (r_tag, +r_fs1))))) = hrel
      (_, (_, (_, (_, (_, +r_fs2))))) = r_fs1
      (_, (_, (_, (_, (r_tail, r_u))))) = r_fs2
      +cur = Sm.Sem.reg_get(regs, tmp_base)
      +tag_v = Sm.Sem.load64(mem, Sm.Sem.addr32(cur, 8))
      +fs1_v = Sm.Sem.load64(mem, Sm.Sem.addr32(cur, 16))
      +fs2_v = Sm.Sem.load64(mem, Sm.Sem.addr32(fs1_v, 16))
      +tail_v = Sm.Sem.load64(mem, Sm.Sem.addr32(fs2_v, 8))
      +u_v = Sm.Sem.load64(mem, Sm.Sem.addr32(fs2_v, 16))
      +htag_con = RcP.val_rel_lab_eq(labs, mem, tag_v, Pg.Program.name.con(), Lo.Lower.lab.con(), hl_con, r_tag)
      +hu_eq = RcP.val_rel_lab_eq(labs, mem, u_v, Pg.Program.name.unit(), Lo.Lower.lab.unit(), hl_unit, r_u)
      +regs1 = Sm.Sem.reg_set(regs, 1n+tmp_base, tag_v)
      +regs2 = Sm.Sem.reg_set(regs1, 2n+tmp_base, fs1_v)
      +regs3 = Sm.Sem.reg_set(regs2, 2n+tmp_base, fs2_v)
      +regs4 = Sm.Sem.reg_set(regs3, tmp_base, tail_v)
      +regs5 = Sm.Sem.reg_set(regs4, out_len_r, Word.inc(64n, acc))
      +e_chk0 = RcP.exec_check_tup_ok(~on_call, labs, tmp_base, regs, mem, Bk.Term.Lab{Pg.Program.name.con()},
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}}, hrel)
      +e_tag = BSp.BSp.exec_to_set(~on_call, 1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}, regs, mem)
      +hcur1 = Bp.BirP.reg_get_set_other(regs, 1n+tmp_base, tmp_base, tag_v)(Bp.BirP.lt_ne(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base)))
      +e_fs1 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}) =
        (%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs1, tmp_base), cur, hcur1) :
          BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, 2n+tmp_base, _), mem});
         BSp.BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}, regs1, mem))
      +htag2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 1n+tmp_base), Sm.Sem.reg_get(regs1, 1n+tmp_base),
        Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.con()), Vl.Val.tag.lab()),
        Bp.BirP.reg_get_set_other(regs1, 2n+tmp_base, 1n+tmp_base, fs1_v)(Bp.BirP.lt_ne(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 1n+tmp_base), tag_v,
          Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.con()), Vl.Val.tag.lab()),
          Bp.BirP.reg_get_set_same(regs, 1n+tmp_base, tag_v), htag_con))
      +hcond_nnil = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.nil()), Vl.Val.tag.lab()))))),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.con()), Vl.Val.tag.lab()), htag2)
      +hcond_con = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_eq(Word.cmp(64n, w, Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.con()), Vl.Val.tag.lab()))))),
        Sm.Sem.reg_get(regs2, 1n+tmp_base), Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.con()), Vl.Val.tag.lab()), htag2)
      +hfs1_2 = Bp.BirP.reg_get_set_same(regs1, 2n+tmp_base, fs1_v)
      +e_chk1 = RcP.exec_check_tup_ok(~on_call, labs, 2n+tmp_base, regs2, mem, Pg.Program.word(8n, b),
        Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}},
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 2n+tmp_base), fs1_v, hfs1_2) :
          RcP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(8n, b), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}}); r_fs1))
      +e_fs2 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem}) =
        (%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs2, 2n+tmp_base), fs1_v, hfs1_2) :
          BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs2, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, 2n+tmp_base, _), mem});
         BSp.BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, regs2, mem))
      +hfs2_3 = Bp.BirP.reg_get_set_same(regs2, 2n+tmp_base, fs2_v)
      +e_chk2 = RcP.exec_check_tup_ok(~on_call, labs, 2n+tmp_base, regs3, mem, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()},
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, 2n+tmp_base), fs2_v, hfs2_3) :
          RcP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}); r_fs2))
      +hu3 = Equal.trans(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs3, 2n+tmp_base), 16)), u_v,
        Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()),
        Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs3, 2n+tmp_base), fs2_v, hfs2_3), hu_eq)
      +e_exp = BSp.BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs3, mem, hu3)
      +e_tail : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs3, mem, Sm.Bir.Step.cont{regs4, mem}) =
        (%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(regs3, 2n+tmp_base), fs2_v, hfs2_3) :
          BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs3, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs3, tmp_base, _), mem});
         BSp.BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}, regs3, mem))
      +hrag4_0 = BSp.BSp.regs_agree_below_trans(regs4, regs3, regs, tmp_base,
        BSp.BSp.regs_agree_below_set_above(regs3, tmp_base, tail_v, tmp_base, Bp.BirP.lt_succ_self(tmp_base)),
        BSp.BSp.regs_agree_below_trans(regs3, regs2, regs, tmp_base,
          BSp.BSp.regs_agree_below_set_above(regs2, 2n+tmp_base, fs2_v, tmp_base, BSp.BSp.nat_lt_plus(2n, tmp_base)),
          BSp.BSp.regs_agree_below_trans(regs2, regs1, regs, tmp_base,
            BSp.BSp.regs_agree_below_set_above(regs1, 2n+tmp_base, fs1_v, tmp_base, BSp.BSp.nat_lt_plus(2n, tmp_base)),
            BSp.BSp.regs_agree_below_set_above(regs, 1n+tmp_base, tag_v, tmp_base, BSp.BSp.nat_lt_plus(1n, tmp_base)))))
      +hlen4 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs4, out_len_r), Sm.Sem.reg_get(regs, out_len_r), acc,
        BSp.BSp.regs_agree_below_get(regs4, regs, tmp_base, out_len_r, hrag4_0, hout_lt), hlen)
      +hadd1 = Equal.trans(Word(64n), Word.add(64n, Sm.Sem.reg_get(regs4, out_len_r), Lo.Lower.w64(1)), Word.add(64n, acc, Lo.Lower.w64(1)), Word.inc(64n, acc),
        Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(1)), Sm.Sem.reg_get(regs4, out_len_r), acc, hlen4),
        RcP.word_add_one_eq_inc(64n, acc))
      +e_inc : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
        regs4, mem, Sm.Bir.Step.cont{regs5, mem}) =
        (%hadd1 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
          regs4, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs4, out_len_r, _), mem});
         BSp.BSp.exec_to_set(~on_call, out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, regs4, mem))
      +s_con_b : Ir.Bir.Stmt = Ir.Bir.do([
        Lo.Lower.emit_check_tup(2n+tmp_base),
        Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
        Lo.Lower.emit_check_tup(2n+tmp_base),
        Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
        Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
        Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}])
      +e_con_b = BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base),
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
          Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(2n+tmp_base),
            Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
              Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
                Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}}}}},
        regs2, mem, regs2, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_chk1,
        BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
          Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(2n+tmp_base),
            Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
              Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
                Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}}}},
          regs2, mem, regs3, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_fs2,
          BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base),
            Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
              Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
                Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}}},
            regs3, mem, regs3, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_chk2,
            BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
              Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
                Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}},
              regs3, mem, regs3, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_exp,
              BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
                Ir.Bir.Stmt.set{out_len_r, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{out_len_r}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
                regs3, mem, regs4, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_tail, e_inc)))))
      +s_if : Ir.Bir.Stmt = Ir.Bir.Stmt.if{
        Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.nil())},
        Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
          Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}},
        Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.con())}, s_con_b, Ir.Bir.Stmt.halt{2}}}
      +e_body = BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(tmp_base),
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}},
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if}},
        regs, mem, regs, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_chk0,
        BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 8}},
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if},
          regs, mem, regs1, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_tag,
          BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, s_if,
            regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs5, mem}, {==}, e_fs1,
            BSp.BSp.exec_to_if_false(~on_call,
              Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.nil())},
              Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.get{2n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
                Ir.Bir.Stmt.set{8n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}},
              Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.con())}, s_con_b, Ir.Bir.Stmt.halt{2}},
              regs2, mem, Sm.Bir.Step.cont{regs5, mem}, hcond_nnil,
              BSp.BSp.exec_to_if_true(~on_call,
                Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.con())},
                s_con_b, Ir.Bir.Stmt.halt{2}, regs2, mem, Sm.Bir.Step.cont{regs5, mem}, hcond_con, e_con_b)))))
      +hdone5 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs5, 8n+tmp_base), Sm.Sem.reg_get(regs, 8n+tmp_base), Lo.Lower.w64(1),
        Equal.trans(Word(64n), Sm.Sem.reg_get(regs5, 8n+tmp_base), Sm.Sem.reg_get(regs4, 8n+tmp_base), Sm.Sem.reg_get(regs, 8n+tmp_base),
          Bp.BirP.reg_get_set_other(regs4, out_len_r, 8n+tmp_base, Word.inc(64n, acc))(RcP.lt_ne_sym(out_len_r, 8n+tmp_base,
            BSp.BSp.nat_lt_trans(out_len_r, tmp_base, 8n+tmp_base, hout_lt, BSp.BSp.nat_lt_plus(7n, tmp_base)))),
          Equal.trans(Word(64n), Sm.Sem.reg_get(regs4, 8n+tmp_base), Sm.Sem.reg_get(regs3, 8n+tmp_base), Sm.Sem.reg_get(regs, 8n+tmp_base),
            Bp.BirP.reg_get_set_other(regs3, tmp_base, 8n+tmp_base, tail_v)(RcP.lt_ne_sym(tmp_base, 8n+tmp_base, BSp.BSp.nat_lt_plus(7n, tmp_base))),
            Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 8n+tmp_base), Sm.Sem.reg_get(regs2, 8n+tmp_base), Sm.Sem.reg_get(regs, 8n+tmp_base),
              Bp.BirP.reg_get_set_other(regs2, 2n+tmp_base, 8n+tmp_base, fs2_v)(RcP.lt_ne_sym(2n+tmp_base, 8n+tmp_base, BSp.BSp.nat_lt_plus(5n, 2n+tmp_base))),
              Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 8n+tmp_base), Sm.Sem.reg_get(regs1, 8n+tmp_base), Sm.Sem.reg_get(regs, 8n+tmp_base),
                Bp.BirP.reg_get_set_other(regs1, 2n+tmp_base, 8n+tmp_base, fs1_v)(RcP.lt_ne_sym(2n+tmp_base, 8n+tmp_base, BSp.BSp.nat_lt_plus(5n, 2n+tmp_base))),
                Bp.BirP.reg_get_set_other(regs, 1n+tmp_base, 8n+tmp_base, tag_v)(RcP.lt_ne_sym(1n+tmp_base, 8n+tmp_base, BSp.BSp.nat_lt_plus(6n, 1n+tmp_base))))))),
        hdone1)
      +hcur5 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs5, tmp_base), Sm.Sem.reg_get(regs4, tmp_base), tail_v,
        Bp.BirP.reg_get_set_other(regs4, out_len_r, tmp_base, Word.inc(64n, acc))(RcP.lt_ne_sym(out_len_r, tmp_base, hout_lt)),
        Bp.BirP.reg_get_set_same(regs3, tmp_base, tail_v))
      +hrel5 : RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs5, tmp_base), Pg.Program.bytes(rest)) =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs5, tmp_base), tail_v, hcur5) : RcP.ValRel(labs, mem, _, Pg.Program.bytes(rest)); r_tail)
      +hguard1 = Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(w), Sm.Sem.reg_get(regs, 8n+tmp_base), Lo.Lower.w64(1), hdone1)
      +hrag5 = BSp.BSp.regs_agree_below_set_congr(tmp_base, regs4, regs, out_len_r, Word.inc(64n, acc), hrag4_0)
      RcP.encode_count_while_sound.cons_join(~on_call, out_len_r, tmp_base, rest, regs, regs5, mem, acc, hguard1, e_body, hrag5,
        RcP.encode_count_while_sound(~on_call, labs, hlabs, out_len_r, tmp_base, rest, regs5, mem, Word.inc(64n, acc),
          hout_lt, hdone5, Bp.BirP.reg_get_set_same(regs4, out_len_r, Word.inc(64n, acc)), hrel5))

def RcP.encode_count_pass_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_len_r: Nat, +tmp_base: Nat, +out: List<&2, Word(8n)>,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hout_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hne_len_val: {Nat.is_eq(out_len_r, val_r) == False{} : Bool},
  hrel: RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, val_r), Pg.Program.bytes(out))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)) : Word(64n)},
               BSp.BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(regs, out_len_r, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))), tmp_base)))):
  +v = Sm.Sem.reg_get(regs, val_r)
  +regs1 = Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n))
  +regs2 = Sm.Sem.reg_set(regs1, tmp_base, v)
  +regs3 = Sm.Sem.reg_set(regs2, 8n+tmp_base, Lo.Lower.w64(1))
  +e1 = BSp.BSp.exec_to_set(~on_call, out_len_r, Ir.Bir.Expr.const64{Word.zero(64n)}, regs, mem)
  +hv1 = Bp.BirP.reg_get_set_other(regs, out_len_r, val_r, Word.zero(64n))(hne_len_val)
  +e2 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}) =
    (%hv1 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}}, regs1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, tmp_base, _), mem});
     BSp.BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.get{val_r}, regs1, mem))
  +e3 = BSp.BSp.exec_to_set(~on_call, 8n+tmp_base, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, regs2, mem)
  +hcur3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, tmp_base), Sm.Sem.reg_get(regs2, tmp_base), v,
    Bp.BirP.reg_get_set_other(regs2, 8n+tmp_base, tmp_base, Lo.Lower.w64(1))(Bp.BirP.lt_ne(tmp_base, 8n+tmp_base, BSp.BSp.nat_lt_plus(7n, tmp_base))),
    Bp.BirP.reg_get_set_same(regs1, tmp_base, v))
  +hout3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, out_len_r), Sm.Sem.reg_get(regs2, out_len_r), Word.zero(64n),
    Bp.BirP.reg_get_set_other(regs2, 8n+tmp_base, out_len_r, Lo.Lower.w64(1))(Bp.BirP.lt_ne(out_len_r, 8n+tmp_base,
      BSp.BSp.nat_lt_trans(out_len_r, tmp_base, 8n+tmp_base, hout_lt, BSp.BSp.nat_lt_plus(7n, tmp_base)))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, out_len_r), Sm.Sem.reg_get(regs1, out_len_r), Word.zero(64n),
      Bp.BirP.reg_get_set_other(regs1, tmp_base, out_len_r, v)(Bp.BirP.lt_ne(out_len_r, tmp_base, hout_lt)),
      Bp.BirP.reg_get_set_same(regs, out_len_r, Word.zero(64n))))
  +hrel3 : RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs3, tmp_base), Pg.Program.bytes(out)) =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, tmp_base), v, hcur3) : RcP.ValRel(labs, mem, _, Pg.Program.bytes(out)); hrel)
  BSp.BSp.encode_count_pass_sound.join(~on_call, val_r, out_len_r, tmp_base, out, regs, mem, v, e1, e2, e3,
    RcP.encode_count_while_sound(~on_call, labs, hlabs, out_len_r, tmp_base, out, regs3, mem, Word.zero(64n),
      hout_lt, Bp.BirP.reg_get_set_same(regs2, 8n+tmp_base, Lo.Lower.w64(1)), hout3, hrel3))

# Fast-path vs Slow-path `decode_word` in `Rc.emit_encode_bytes_fast`!
def RcP.is_tbl_word_expr(+tmp_base: Nat) -> Ir.Bir.Expr:
  Ir.Bir.Expr.op{Ir.Bir.Op.and{},
    Ir.Bir.Expr.op{Ir.Bir.Op.and{},
      Ir.Bir.Expr.op{Ir.Bir.Op.ge_u{}, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(32768)}},
      Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(65536)}}},
    Ir.Bir.Expr.eqz{Ir.Bir.Expr.op{Ir.Bir.Op.and{}, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(127)}}}}

def RcP.is_tbl_word_expr_eq(+tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>) ->
  {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(RcP.is_tbl_word_expr(tmp_base), regs, mem))
    == RcP.is_tbl_word_cond(Sm.Sem.reg_get(regs, 3n+tmp_base)) : Bool}:
  +v = Sm.Sem.reg_get(regs, 3n+tmp_base)
  Equal.cong(Bool, Bool, b =>
    Sm.Sem.is_nonzero(Word.and(64n,
      Word.and(64n, Sm.Sem.w64_bool(b), Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, v, Lo.Lower.w64(65536))))),
      Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Word.and(64n, v, Lo.Lower.w64(127)))))),
    Bool.not(Cmp.is_lt(Word.cmp(64n, v, Lo.Lower.w64(32768)))),
    Cmp.is_ge(Word.cmp(64n, v, Lo.Lower.w64(32768))),
    RcP.not_is_lt_eq_is_ge(Word.cmp(64n, v, Lo.Lower.w64(32768))))

def RcP.encode_decode_word_fast_stmt(+tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.Stmt.if{
    RcP.is_tbl_word_expr(tmp_base),
    Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
      Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(32768)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    BSp.BSp.encode_decode_word_stmt(tmp_base)
  }

# Theorem 6.2a: O(1) Immortal-Table Fast Path of `decode_word`:
# When `word_r in [32768..65536)` and `(word_r & 127) == 0`, `(word_r - 32768) >> 7 == pad(8, 56, b)`
# by `RcP.is_tbl_word_extract` + `RcP.word_dag_ok_get` + `RcP.val_rel_word_det`!
def RcP.encode_decode_word_fast_path.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_f: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  +hl_t: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +b: Word(8n),
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel: RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(8n, b)),
  +hcond: {RcP.is_tbl_word_cond(Sm.Sem.reg_get(regs, 3n+tmp_base)) == True{} : Bool},
  ext: LP.LP.Exists2(Word(8n), b2 =>
         LP.LP.And2({Sm.Sem.reg_get(regs, 3n+tmp_base) == RcP.tbl_word_addr(b2) : Word(64n)},
                    {Sm.Sem.shr_n(7n, Word.sub(64n, Sm.Sem.reg_get(regs, 3n+tmp_base), Lo.Lower.w64(32768)))
                      == Sd.Word.cat(8n, 56n, b2, Word.zero(56n)) : Word(64n)}))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.encode_decode_word_fast_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
               {Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))):
  (+b2, (+hw_eq, +hshr_eq)) = ext
  +r_tbl : RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(8n, b2)) =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 3n+tmp_base), RcP.tbl_word_addr(b2), hw_eq) : RcP.ValRel(labs, mem, _, Pg.Program.word(8n, b2));
     RcP.val_rel_bound_to_rel(labs, mem, Pg.Program.word(8n, b2), RcP.tbl_word_addr(b2), RcP.PAGE0_END(), RcP.word_dag_ok_get(labs, mem, hdag, b2)))
  +hb_eq : {b2 == b : Word(8n)} = RcP.val_rel_word_det(labs, mem, hl_f, hl_t, 8n, Sm.Sem.reg_get(regs, 3n+tmp_base), b2, b, r_tbl, hrel)
  +hval_b : {Sm.Sem.shr_n(7n, Word.sub(64n, Sm.Sem.reg_get(regs, 3n+tmp_base), Lo.Lower.w64(32768))) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)} =
    Equal.trans(Word(64n), Sm.Sem.shr_n(7n, Word.sub(64n, Sm.Sem.reg_get(regs, 3n+tmp_base), Lo.Lower.w64(32768))),
      Sd.Word.cat(8n, 56n, b2, Word.zero(56n)), Sd.Word.cat(8n, 56n, b, Word.zero(56n)),
      hshr_eq, Equal.cong(Word(8n), Word(64n), x => Sd.Word.cat(8n, 56n, x, Word.zero(56n)), b2, b, hb_eq))
  +b64 = Sd.Word.cat(8n, 56n, b, Word.zero(56n))
  +regs1 = Sm.Sem.reg_set(regs, 4n+tmp_base, b64)
  +e_then : BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
        Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(32768)}},
        Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}) =
    (%hval_b : BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
          Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(32768)}},
          Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}}, regs, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs, 4n+tmp_base, _), mem});
     BSp.BSp.exec_to_set(~on_call, 4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
       Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(32768)}},
       Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}, regs, mem))
  +e_if = BSp.BSp.exec_to_if_true(~on_call, RcP.is_tbl_word_expr(tmp_base),
    Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
      Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(32768)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    BSp.BSp.encode_decode_word_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs1, mem},
    Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(RcP.is_tbl_word_expr(tmp_base), regs, mem)),
      RcP.is_tbl_word_cond(Sm.Sem.reg_get(regs, 3n+tmp_base)), True{},
      RcP.is_tbl_word_expr_eq(tmp_base, regs, mem), hcond), e_then)
  +h6 = Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, 6n+tmp_base, b64)(RcP.lt_ne_sym(4n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(1n, 4n+tmp_base)))
  (regs1, (e_if, (BSp.BSp.regs_agree_below_set_above(regs, 4n+tmp_base, b64, 1n+tmp_base, BSp.BSp.nat_lt_plus(3n, 1n+tmp_base)),
    (h6, Bp.BirP.reg_get_set_same(regs, 4n+tmp_base, b64)))))

def RcP.encode_decode_word_fast_path(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +b: Word(8n),
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel: RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(8n, b)),
  +hcond: {RcP.is_tbl_word_cond(Sm.Sem.reg_get(regs, 3n+tmp_base)) == True{} : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.encode_decode_word_fast_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
               {Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))):
  (_, (+hl_f, (+hl_t, _))) = hlabs
  RcP.encode_decode_word_fast_path.fin(~on_call, labs, hl_f, hl_t, tmp_base, regs, mem, b, hdag, hrel, hcond,
    RcP.is_tbl_word_extract(Sm.Sem.reg_get(regs, 3n+tmp_base), hcond))

# Dynamic-word slow fallback (`decode_word_slow`) under `RcP.ValRel` (any `rc: U32`)!
def RcP.encode_decode_bit_tail(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +tmp_base: Nat, +p: Nat, +rest: Word(p),
  +regs_b: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +fs1: Word(64n), +next_byte: Word(64n), +k_w: Word(64n), +k_next: Word(64n),
  +hfs1: {Sm.Sem.reg_get(regs_b, 2n+tmp_base) == fs1 : Word(64n)},
  +hbyte: {Sm.Sem.reg_get(regs_b, 4n+tmp_base) == next_byte : Word(64n)},
  +hk: {Sm.Sem.reg_get(regs_b, 5n+tmp_base) == k_w : Word(64n)},
  +hadd_k: {Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
  +r_fs2: RcP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16)),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}})
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_bit_tail_stmt(tmp_base), regs_b, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs_b, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs_b, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  (_, (_, (_, (_, (r_wnxt, r_u))))) = r_fs2
  +fs2 = Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16))
  +w_nxt = Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 8))
  +end_u = Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 16))
  +hu = RcP.val_rel_lab_eq(labs, mem, end_u, Pg.Program.name.unit(), Lo.Lower.lab.unit(), hl_unit, r_u)
  +regs1 = Sm.Sem.reg_set(regs_b, 2n+tmp_base, fs2)
  +regs2 = Sm.Sem.reg_set(regs1, 3n+tmp_base, w_nxt)
  +regs3 = Sm.Sem.reg_set(regs2, 5n+tmp_base, k_next)
  +e1 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs_b, mem, Sm.Bir.Step.cont{regs1, mem}) =
    (%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs_b, 2n+tmp_base), fs1, hfs1) :
      BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, regs_b, mem,
        Sm.Bir.Step.cont{Sm.Sem.reg_set(regs_b, 2n+tmp_base, _), mem});
     BSp.BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, regs_b, mem))
  +hfs2_1 = Bp.BirP.reg_get_set_same(regs_b, 2n+tmp_base, fs2)
  +e2 = RcP.exec_check_tup_ok(~on_call, labs, 2n+tmp_base, regs1, mem, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()},
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs2, hfs2_1) :
      RcP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}); r_fs2))
  +hu1 = Equal.trans(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs1, 2n+tmp_base), 16)), end_u,
    Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs2, hfs2_1), hu)
  +e3 = BSp.BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs1, mem, hu1)
  +e4 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}) =
    (%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs2, hfs2_1) :
      BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem,
        Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, 3n+tmp_base, _), mem});
     BSp.BSp.exec_to_set(~on_call, 3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}, regs1, mem))
  +hk2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 5n+tmp_base), Sm.Sem.reg_get(regs1, 5n+tmp_base), k_w,
    Bp.BirP.reg_get_set_other(regs1, 3n+tmp_base, 5n+tmp_base, w_nxt)(RcP.lt_ne_sym(3n+tmp_base, 5n+tmp_base, BSp.BSp.nat_lt_plus(1n, 3n+tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 5n+tmp_base), Sm.Sem.reg_get(regs_b, 5n+tmp_base), k_w,
      Bp.BirP.reg_get_set_other(regs_b, 2n+tmp_base, 5n+tmp_base, fs2)(RcP.lt_ne_sym(2n+tmp_base, 5n+tmp_base, BSp.BSp.nat_lt_plus(2n, 2n+tmp_base))), hk))
  +hk_add = Equal.trans(Word(64n), Word.add(64n, Sm.Sem.reg_get(regs2, 5n+tmp_base), Lo.Lower.w64(1)), Word.add(64n, k_w, Lo.Lower.w64(1)), k_next,
    Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(1)), Sm.Sem.reg_get(regs2, 5n+tmp_base), k_w, hk2), hadd_k)
  +e5 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    regs2, mem, Sm.Bir.Step.cont{regs3, mem}) =
    (%hk_add : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
      regs2, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, 5n+tmp_base, _), mem});
     BSp.BSp.exec_to_set(~on_call, 5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, regs2, mem))
  +e_tail = BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
    Ir.Bir.do([Lo.Lower.emit_check_tup(2n+tmp_base),
      Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
      Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
      Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}]),
    regs_b, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e1,
    BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base),
      Ir.Bir.do([Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
        Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
        Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}]),
      regs1, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e2,
      BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
          Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}},
        regs1, mem, regs1, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e3,
        BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
          Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
          regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs3, mem}, {==}, e4, e5))))
  +hrag = BSp.BSp.regs_agree_below_trans(regs3, regs2, regs_b, 1n+tmp_base,
    BSp.BSp.regs_agree_below_set_above(regs2, 5n+tmp_base, k_next, 1n+tmp_base, BSp.BSp.nat_lt_plus(4n, 1n+tmp_base)),
    BSp.BSp.regs_agree_below_trans(regs2, regs1, regs_b, 1n+tmp_base,
      BSp.BSp.regs_agree_below_set_above(regs1, 3n+tmp_base, w_nxt, 1n+tmp_base, BSp.BSp.nat_lt_plus(2n, 1n+tmp_base)),
      BSp.BSp.regs_agree_below_set_above(regs_b, 2n+tmp_base, fs2, 1n+tmp_base, BSp.BSp.nat_lt_plus(1n, 1n+tmp_base))))
  +h6 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 6n+tmp_base), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs_b, 6n+tmp_base),
    Bp.BirP.reg_get_set_other(regs2, 5n+tmp_base, 6n+tmp_base, k_next)(RcP.lt_ne_sym(5n+tmp_base, 6n+tmp_base, Bp.BirP.lt_succ_self(5n+tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs1, 6n+tmp_base), Sm.Sem.reg_get(regs_b, 6n+tmp_base),
      Bp.BirP.reg_get_set_other(regs1, 3n+tmp_base, 6n+tmp_base, w_nxt)(RcP.lt_ne_sym(3n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(2n, 3n+tmp_base))),
      Bp.BirP.reg_get_set_other(regs_b, 2n+tmp_base, 6n+tmp_base, fs2)(RcP.lt_ne_sym(2n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(3n, 2n+tmp_base)))))
  +h4 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 4n+tmp_base), Sm.Sem.reg_get(regs2, 4n+tmp_base), next_byte,
    Bp.BirP.reg_get_set_other(regs2, 5n+tmp_base, 4n+tmp_base, k_next)(Bp.BirP.lt_ne(4n+tmp_base, 5n+tmp_base, Bp.BirP.lt_succ_self(4n+tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 4n+tmp_base), Sm.Sem.reg_get(regs1, 4n+tmp_base), next_byte,
      Bp.BirP.reg_get_set_other(regs1, 3n+tmp_base, 4n+tmp_base, w_nxt)(RcP.lt_ne_sym(3n+tmp_base, 4n+tmp_base, Bp.BirP.lt_succ_self(3n+tmp_base))),
      Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 4n+tmp_base), Sm.Sem.reg_get(regs_b, 4n+tmp_base), next_byte,
        Bp.BirP.reg_get_set_other(regs_b, 2n+tmp_base, 4n+tmp_base, fs2)(RcP.lt_ne_sym(2n+tmp_base, 4n+tmp_base, BSp.BSp.nat_lt_plus(1n, 2n+tmp_base))), hbyte)))
  +h3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 3n+tmp_base), Sm.Sem.reg_get(regs2, 3n+tmp_base), w_nxt,
    Bp.BirP.reg_get_set_other(regs2, 5n+tmp_base, 3n+tmp_base, k_next)(Bp.BirP.lt_ne(3n+tmp_base, 5n+tmp_base, BSp.BSp.nat_lt_plus(1n, 3n+tmp_base))),
    Bp.BirP.reg_get_set_same(regs1, 3n+tmp_base, w_nxt))
  +r_w3 : RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs3, 3n+tmp_base), Pg.Program.word(p, rest)) =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, 3n+tmp_base), w_nxt, h3) : RcP.ValRel(labs, mem, _, Pg.Program.word(p, rest)); r_wnxt)
  (regs3, (e_tail, (hrag, (h6, (h4, (Bp.BirP.reg_get_set_same(regs2, 5n+tmp_base, k_next), r_w3))))))

def RcP.encode_decode_bit_step.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +p: Nat, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>, +regs3: List<&2, Word(64n)>,
  +regs_b: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +next_byte: Word(64n), +k_next: Word(64n),
  +h6_b: {Sm.Sem.reg_get(regs_b, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
  +hrag_b_0: BSp.BSp.RegsAgreeBelow(regs_b, regs, 1n+tmp_base),
  +e1: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(3n+tmp_base), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e2: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e3: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e4: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base), regs1, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e5: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e6: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(7n+tmp_base), regs2, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e7: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())), regs2, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e8: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem}),
  +e_br: BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
      Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{4n+tmp_base},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
      Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
        Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}}}, regs3, mem, Sm.Bir.Step.cont{regs_b, mem}),
  tail_res:
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_bit_tail_stmt(tmp_base), regs_b, mem, Sm.Bir.Step.cont{regs_f, mem}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs_b, 1n+tmp_base),
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs_b, 6n+tmp_base) : Word(64n)},
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
                 RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest))))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  (+regs_f, (e_tail, (hrag_f, (h6_f, (h4_f, (h5_f, r_wf)))))) = tail_res
  +s_br : Ir.Bir.Stmt = Ir.Bir.Stmt.if{
    Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
    Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{4n+tmp_base},
      Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
    Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
      Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}}}
  +st = BSp.BSp.encode_decode_bit_tail_stmt(tmp_base)
  +e_bt = BSp.BSp.exec_to_seq(~on_call, s_br, st, regs3, mem, regs_b, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e_br, e_tail)
  +e_all = BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(3n+tmp_base),
    Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())),
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}},
        Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(2n+tmp_base),
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
            Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(7n+tmp_base),
              Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
                Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}},
                  Ir.Bir.Stmt.seq{s_br, st}}}}}}}},
    regs, mem, regs, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e1,
    BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())),
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}},
        Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(2n+tmp_base),
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
            Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(7n+tmp_base),
              Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
                Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}},
                  Ir.Bir.Stmt.seq{s_br, st}}}}}}},
      regs, mem, regs, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e2,
      BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}},
        Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(2n+tmp_base),
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
            Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(7n+tmp_base),
              Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
                Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}},
                  Ir.Bir.Stmt.seq{s_br, st}}}}}},
        regs, mem, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e3,
        BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base),
          Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
            Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(7n+tmp_base),
              Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
                Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}},
                  Ir.Bir.Stmt.seq{s_br, st}}}}},
          regs1, mem, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e4,
          BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
            Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(7n+tmp_base),
              Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
                Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}},
                  Ir.Bir.Stmt.seq{s_br, st}}}},
            regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e5,
            BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(7n+tmp_base),
              Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
                Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}},
                  Ir.Bir.Stmt.seq{s_br, st}}},
              regs2, mem, regs2, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e6,
              BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
                Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}},
                  Ir.Bir.Stmt.seq{s_br, st}},
                regs2, mem, regs2, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e7,
                BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}},
                  Ir.Bir.Stmt.seq{s_br, st}, regs2, mem, regs3, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e8, e_bt))))))))
  (regs_f, (e_all, (BSp.BSp.regs_agree_below_trans(regs_f, regs_b, regs, 1n+tmp_base, hrag_f, hrag_b_0),
    (Equal.trans(Word(64n), Sm.Sem.reg_get(regs_f, 6n+tmp_base), Sm.Sem.reg_get(regs_b, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base), h6_f, h6_b),
     (h4_f, (h5_f, r_wf))))))

def RcP.encode_decode_bit_step.on_br2(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +tmp_base: Nat, +p: Nat, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>, +regs3: List<&2, Word(64n)>, +regs_b: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +fs1: Word(64n), +cur_byte: Word(64n), +next_byte: Word(64n), +k_w: Word(64n), +k_next: Word(64n), +bit: Bool,
  +hadd_k: {Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
  +hbyte_eq: {BSp.BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) == next_byte : Word(64n)},
  +hfs1_3: {Sm.Sem.reg_get(regs3, 2n+tmp_base) == fs1 : Word(64n)},
  +hk_3: {Sm.Sem.reg_get(regs3, 5n+tmp_base) == k_w : Word(64n)},
  +h6_3: {Sm.Sem.reg_get(regs3, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
  +hrag3_0: BSp.BSp.RegsAgreeBelow(regs3, regs, 1n+tmp_base),
  +e1: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(3n+tmp_base), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e2: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e3: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e4: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base), regs1, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e5: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e6: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(7n+tmp_base), regs2, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e7: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())), regs2, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e8: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem}),
  +r_fs2: RcP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16)),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}),
  +e_br: BSp.BSp.ExecTo(~on_call,
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
      Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{4n+tmp_base},
        Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
      Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
        Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}}}, regs3, mem, Sm.Bir.Step.cont{regs_b, mem}),
  +hbyte_b: {Sm.Sem.reg_get(regs_b, 4n+tmp_base) == BSp.BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) : Word(64n)},
  +hrag_b: BSp.BSp.RegsAgreeBelow(regs_b, Sm.Sem.reg_set(regs3, 4n+tmp_base, BSp.BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte)), 9n+tmp_base)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  +nb0 = BSp.BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte)
  +hfs1_b = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, 2n+tmp_base), Sm.Sem.reg_get(regs3, 2n+tmp_base), fs1,
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, 2n+tmp_base), Sm.Sem.reg_get(Sm.Sem.reg_set(regs3, 4n+tmp_base, nb0), 2n+tmp_base), Sm.Sem.reg_get(regs3, 2n+tmp_base),
      BSp.BSp.regs_agree_below_get(regs_b, Sm.Sem.reg_set(regs3, 4n+tmp_base, nb0), 9n+tmp_base, 2n+tmp_base, hrag_b, BSp.BSp.nat_lt_plus(6n, 2n+tmp_base)),
      Bp.BirP.reg_get_set_other(regs3, 4n+tmp_base, 2n+tmp_base, nb0)(Bp.BirP.lt_ne(2n+tmp_base, 4n+tmp_base, BSp.BSp.nat_lt_plus(1n, 2n+tmp_base)))), hfs1_3)
  +hk_b = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, 5n+tmp_base), Sm.Sem.reg_get(regs3, 5n+tmp_base), k_w,
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, 5n+tmp_base), Sm.Sem.reg_get(Sm.Sem.reg_set(regs3, 4n+tmp_base, nb0), 5n+tmp_base), Sm.Sem.reg_get(regs3, 5n+tmp_base),
      BSp.BSp.regs_agree_below_get(regs_b, Sm.Sem.reg_set(regs3, 4n+tmp_base, nb0), 9n+tmp_base, 5n+tmp_base, hrag_b, BSp.BSp.nat_lt_plus(3n, 5n+tmp_base)),
      Bp.BirP.reg_get_set_other(regs3, 4n+tmp_base, 5n+tmp_base, nb0)(RcP.lt_ne_sym(4n+tmp_base, 5n+tmp_base, Bp.BirP.lt_succ_self(4n+tmp_base)))), hk_3)
  +h6_b = Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, 6n+tmp_base), Sm.Sem.reg_get(regs3, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, 6n+tmp_base), Sm.Sem.reg_get(Sm.Sem.reg_set(regs3, 4n+tmp_base, nb0), 6n+tmp_base), Sm.Sem.reg_get(regs3, 6n+tmp_base),
      BSp.BSp.regs_agree_below_get(regs_b, Sm.Sem.reg_set(regs3, 4n+tmp_base, nb0), 9n+tmp_base, 6n+tmp_base, hrag_b, BSp.BSp.nat_lt_plus(2n, 6n+tmp_base)),
      Bp.BirP.reg_get_set_other(regs3, 4n+tmp_base, 6n+tmp_base, nb0)(RcP.lt_ne_sym(4n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(1n, 4n+tmp_base)))), h6_3)
  +hrag_b_0 = BSp.BSp.regs_agree_below_trans(regs_b, regs3, regs, 1n+tmp_base,
    BSp.BSp.regs_agree_below_trans(regs_b, Sm.Sem.reg_set(regs3, 4n+tmp_base, nb0), regs3, 1n+tmp_base,
      BSp.BSp.regs_agree_below_weaken(regs_b, Sm.Sem.reg_set(regs3, 4n+tmp_base, nb0), 1n+tmp_base, 9n+tmp_base, BSp.BSp.nat_lt_plus(8n, 1n+tmp_base), hrag_b),
      BSp.BSp.regs_agree_below_set_above(regs3, 4n+tmp_base, nb0, 1n+tmp_base, BSp.BSp.nat_lt_plus(3n, 1n+tmp_base))), hrag3_0)
  RcP.encode_decode_bit_step.join(~on_call, labs, tmp_base, p, rest, regs, regs1, regs2, regs3, regs_b, mem, next_byte, k_next,
    h6_b, hrag_b_0, e1, e2, e3, e4, e5, e6, e7, e8, e_br,
    RcP.encode_decode_bit_tail(~on_call, labs, hl_unit, tmp_base, p, rest, regs_b, mem, fs1, next_byte, k_w, k_next,
      hfs1_b, Equal.trans(Word(64n), Sm.Sem.reg_get(regs_b, 4n+tmp_base), nb0, next_byte, hbyte_b, hbyte_eq), hk_b, hadd_k, r_fs2))

def RcP.encode_decode_bit_step.on_br(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +tmp_base: Nat, +p: Nat, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>, +regs3: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +fs1: Word(64n), +cur_byte: Word(64n), +next_byte: Word(64n), +k_w: Word(64n), +k_next: Word(64n), +bit: Bool,
  +hadd_k: {Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
  +hbyte_eq: {BSp.BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) == next_byte : Word(64n)},
  +hfs1_3: {Sm.Sem.reg_get(regs3, 2n+tmp_base) == fs1 : Word(64n)},
  +hk_3: {Sm.Sem.reg_get(regs3, 5n+tmp_base) == k_w : Word(64n)},
  +h6_3: {Sm.Sem.reg_get(regs3, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
  +hrag3_0: BSp.BSp.RegsAgreeBelow(regs3, regs, 1n+tmp_base),
  +e1: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(3n+tmp_base), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e2: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon())), regs, mem, Sm.Bir.Step.cont{regs, mem}),
  +e3: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e4: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(2n+tmp_base), regs1, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e5: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e6: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_check_tup(7n+tmp_base), regs2, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e7: BSp.BSp.ExecTo(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())), regs2, mem, Sm.Bir.Step.cont{regs2, mem}),
  +e8: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem}),
  +r_fs2: RcP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16)),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}),
  br_res:
    LP.LP.Exists2(List<&2, Word(64n)>, regs_b =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.true())},
          Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.or{}, Ir.Bir.Expr.get{4n+tmp_base},
            Ir.Bir.Expr.op{Ir.Bir.Op.shl{}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}, Ir.Bir.Expr.get{5n+tmp_base}}}},
          Ir.Bir.Stmt.if{Ir.Bir.Expr.op{Ir.Bir.Op.eq{}, Ir.Bir.Expr.get{1n+tmp_base}, Lo.Lower.imm_lab(Lo.Lower.lab.false())},
            Ir.Bir.Stmt.nop{}, Ir.Bir.Stmt.halt{2}}}, regs3, mem, Sm.Bir.Step.cont{regs_b, mem}),
      LP.LP.And2({Sm.Sem.reg_get(regs_b, 4n+tmp_base) == BSp.BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) : Word(64n)},
                 BSp.BSp.RegsAgreeBelow(regs_b, Sm.Sem.reg_set(regs3, 4n+tmp_base, BSp.BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte)), 9n+tmp_base))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  (+regs_b, (e_br, (hbyte_b, hrag_b))) = br_res
  RcP.encode_decode_bit_step.on_br2(~on_call, labs, hl_unit, tmp_base, p, rest,
    regs, regs1, regs2, regs3, regs_b, mem, fs1, cur_byte, next_byte, k_w, k_next, bit,
    hadd_k, hbyte_eq, hfs1_3, hk_3, h6_3, hrag3_0, e1, e2, e3, e4, e5, e6, e7, e8, r_fs2, e_br, hbyte_b, hrag_b)

def RcP.bit_rel_unpack(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +bv: Word(64n), bit: Bool,
  r_bit: RcP.ValRel(labs, mem, bv, Pg.Program.bit(bit))
) -> RcP.ValRel(labs, mem, bv, Bk.Term.Tup{Bk.Quan.Q1{}, BSp.BSp.bit_lab(bit), Bk.Term.Lab{Pg.Program.name.unit()}}):
  match bit:
    case True{}: r_bit
    case False{}: r_bit

def RcP.bit_lab_rc_to_lp(
  +labs: List<&2, Lo.NameEntry>, +mem: List<&2, Word(8n)>, +v: Word(64n), bit: Bool,
  r: RcP.ValRel(labs, mem, v, BSp.BSp.bit_lab(bit))
) -> LP.LP.ValRel(labs, mem, v, BSp.BSp.bit_lab(bit)):
  match bit:
    case True{}: r
    case False{}: r

def RcP.encode_decode_bit_step.go(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_false: {Lo.Lower.lookup_name(labs, Pg.Program.name.false()) == Some{Lo.Lower.lab.false()} : Maybe<&2, U32>},
  +hl_true: {Lo.Lower.lookup_name(labs, Pg.Program.name.true()) == Some{Lo.Lower.lab.true()} : Maybe<&2, U32>},
  +hl_wcon: {Lo.Lower.lookup_name(labs, Pg.Program.name.wcon()) == Some{Lo.Lower.lab.wcon()} : Maybe<&2, U32>},
  +tmp_base: Nat, +p: Nat, +bit: Bool, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +cur_byte: Word(64n), +next_byte: Word(64n), +k_w: Word(64n), +k_next: Word(64n),
  +hbyte: {Sm.Sem.reg_get(regs, 4n+tmp_base) == cur_byte : Word(64n)},
  +hk: {Sm.Sem.reg_get(regs, 5n+tmp_base) == k_w : Word(64n)},
  +hadd_k: {Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
  +hbyte_eq: {BSp.BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) == next_byte : Word(64n)},
  +hrel: RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(1n+p, WCon{bit, rest})),
  +r_wcon: RcP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 8)), Bk.Term.Lab{Pg.Program.name.wcon()}),
  +r_fs1: RcP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 16)),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}}),
  +r_bit_u: RcP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 16)), 8)),
              Bk.Term.Tup{Bk.Quan.Q1{}, BSp.BSp.bit_lab(bit), Bk.Term.Lab{Pg.Program.name.unit()}}),
  +r_fs2: RcP.ValRel(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 16)), 16)),
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}})
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  (_, (_, (_, (_, (r_btag, r_bu))))) = r_bit_u
  +wv = Sm.Sem.reg_get(regs, 3n+tmp_base)
  +fs1 = Sm.Sem.load64(mem, Sm.Sem.addr32(wv, 16))
  +bv = Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 8))
  +btag = Sm.Sem.load64(mem, Sm.Sem.addr32(bv, 8))
  +bu = Sm.Sem.load64(mem, Sm.Sem.addr32(bv, 16))
  +hwcon = RcP.val_rel_lab_eq(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(wv, 8)), Pg.Program.name.wcon(), Lo.Lower.lab.wcon(), hl_wcon, r_wcon)
  +regs1 = Sm.Sem.reg_set(regs, 2n+tmp_base, fs1)
  +regs2 = Sm.Sem.reg_set(regs1, 7n+tmp_base, bv)
  +regs3 = Sm.Sem.reg_set(regs2, 1n+tmp_base, btag)
  +e1 = RcP.exec_check_tup_ok(~on_call, labs, 3n+tmp_base, regs, mem, Bk.Term.Lab{Pg.Program.name.wcon()},
    Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}}, hrel)
  +e2 = BSp.BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wcon()), regs, mem, hwcon)
  +e3 = BSp.BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}, regs, mem)
  +hfs1_1 = Bp.BirP.reg_get_set_same(regs, 2n+tmp_base, fs1)
  +e4 = RcP.exec_check_tup_ok(~on_call, labs, 2n+tmp_base, regs1, mem, Pg.Program.bit(bit),
    Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}},
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs1, hfs1_1) :
      RcP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bit(bit), Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, rest), Bk.Term.Lab{Pg.Program.name.unit()}}}); r_fs1))
  +e5 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}) =
    (%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs1, hfs1_1) :
      BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, regs1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs1, 7n+tmp_base, _), mem});
     BSp.BSp.exec_to_set(~on_call, 7n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}, regs1, mem))
  +hbv2 = Bp.BirP.reg_get_set_same(regs1, 7n+tmp_base, bv)
  +e6 = RcP.exec_check_tup_ok(~on_call, labs, 7n+tmp_base, regs2, mem, BSp.BSp.bit_lab(bit), Bk.Term.Lab{Pg.Program.name.unit()},
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 7n+tmp_base), bv, hbv2) :
      RcP.ValRel(labs, mem, _, Bk.Term.Tup{Bk.Quan.Q1{}, BSp.BSp.bit_lab(bit), Bk.Term.Lab{Pg.Program.name.unit()}}); r_bit_u))
  +hbu2 = Equal.trans(Word(64n), Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs2, 7n+tmp_base), 16)), bu,
    Vl.Val.pack_imm(Lo.Lower.w64(Lo.Lower.lab.unit()), Vl.Val.tag.lab()),
    Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(regs2, 7n+tmp_base), bv, hbv2),
    RcP.val_rel_lab_eq(labs, mem, bu, Pg.Program.name.unit(), Lo.Lower.lab.unit(), hl_unit, r_bu))
  +e7 = BSp.BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs2, mem, hbu2)
  +e8 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, regs2, mem, Sm.Bir.Step.cont{regs3, mem}) =
    (%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(regs2, 7n+tmp_base), bv, hbv2) :
      BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}}, regs2, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(regs2, 1n+tmp_base, _), mem});
     BSp.BSp.exec_to_set(~on_call, 1n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{7n+tmp_base}, 8}, regs2, mem))
  +hfs1_3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 2n+tmp_base), Sm.Sem.reg_get(regs2, 2n+tmp_base), fs1,
    Bp.BirP.reg_get_set_other(regs2, 1n+tmp_base, 2n+tmp_base, btag)(RcP.lt_ne_sym(1n+tmp_base, 2n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 2n+tmp_base), Sm.Sem.reg_get(regs1, 2n+tmp_base), fs1,
      Bp.BirP.reg_get_set_other(regs1, 7n+tmp_base, 2n+tmp_base, bv)(Bp.BirP.lt_ne(2n+tmp_base, 7n+tmp_base, BSp.BSp.nat_lt_plus(4n, 2n+tmp_base))), hfs1_1))
  +hbyte_3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 4n+tmp_base), Sm.Sem.reg_get(regs2, 4n+tmp_base), cur_byte,
    Bp.BirP.reg_get_set_other(regs2, 1n+tmp_base, 4n+tmp_base, btag)(RcP.lt_ne_sym(1n+tmp_base, 4n+tmp_base, BSp.BSp.nat_lt_plus(2n, 1n+tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 4n+tmp_base), Sm.Sem.reg_get(regs1, 4n+tmp_base), cur_byte,
      Bp.BirP.reg_get_set_other(regs1, 7n+tmp_base, 4n+tmp_base, bv)(Bp.BirP.lt_ne(4n+tmp_base, 7n+tmp_base, BSp.BSp.nat_lt_plus(2n, 4n+tmp_base))),
      Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 4n+tmp_base), Sm.Sem.reg_get(regs, 4n+tmp_base), cur_byte,
        Bp.BirP.reg_get_set_other(regs, 2n+tmp_base, 4n+tmp_base, fs1)(RcP.lt_ne_sym(2n+tmp_base, 4n+tmp_base, BSp.BSp.nat_lt_plus(1n, 2n+tmp_base))), hbyte)))
  +hk_3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 5n+tmp_base), Sm.Sem.reg_get(regs2, 5n+tmp_base), k_w,
    Bp.BirP.reg_get_set_other(regs2, 1n+tmp_base, 5n+tmp_base, btag)(RcP.lt_ne_sym(1n+tmp_base, 5n+tmp_base, BSp.BSp.nat_lt_plus(3n, 1n+tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 5n+tmp_base), Sm.Sem.reg_get(regs1, 5n+tmp_base), k_w,
      Bp.BirP.reg_get_set_other(regs1, 7n+tmp_base, 5n+tmp_base, bv)(Bp.BirP.lt_ne(5n+tmp_base, 7n+tmp_base, BSp.BSp.nat_lt_plus(1n, 5n+tmp_base))),
      Equal.trans(Word(64n), Sm.Sem.reg_get(regs1, 5n+tmp_base), Sm.Sem.reg_get(regs, 5n+tmp_base), k_w,
        Bp.BirP.reg_get_set_other(regs, 2n+tmp_base, 5n+tmp_base, fs1)(RcP.lt_ne_sym(2n+tmp_base, 5n+tmp_base, BSp.BSp.nat_lt_plus(2n, 2n+tmp_base))), hk)))
  +h6_3 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs3, 6n+tmp_base), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
    Bp.BirP.reg_get_set_other(regs2, 1n+tmp_base, 6n+tmp_base, btag)(RcP.lt_ne_sym(1n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(4n, 1n+tmp_base))),
    Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs1, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
      Bp.BirP.reg_get_set_other(regs1, 7n+tmp_base, 6n+tmp_base, bv)(Bp.BirP.lt_ne(6n+tmp_base, 7n+tmp_base, Bp.BirP.lt_succ_self(6n+tmp_base))),
      Bp.BirP.reg_get_set_other(regs, 2n+tmp_base, 6n+tmp_base, fs1)(RcP.lt_ne_sym(2n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(3n, 2n+tmp_base)))))
  +hrag3_0 = BSp.BSp.regs_agree_below_trans(regs3, regs2, regs, 1n+tmp_base,
    BSp.BSp.regs_agree_below_set_above(regs2, 1n+tmp_base, btag, 1n+tmp_base, Bp.BirP.lt_succ_self(1n+tmp_base)),
    BSp.BSp.regs_agree_below_trans(regs2, regs1, regs, 1n+tmp_base,
      BSp.BSp.regs_agree_below_set_above(regs1, 7n+tmp_base, bv, 1n+tmp_base, BSp.BSp.nat_lt_plus(6n, 1n+tmp_base)),
      BSp.BSp.regs_agree_below_set_above(regs, 2n+tmp_base, fs1, 1n+tmp_base, BSp.BSp.nat_lt_plus(1n, 1n+tmp_base))))
  +r_btag_lp : LP.LP.ValRel(labs, mem, Sm.Sem.reg_get(regs3, 1n+tmp_base), BSp.BSp.bit_lab(bit)) =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs3, 1n+tmp_base), btag, Bp.BirP.reg_get_set_same(regs2, 1n+tmp_base, btag)) :
      LP.LP.ValRel(labs, mem, _, BSp.BSp.bit_lab(bit)); RcP.bit_lab_rc_to_lp(labs, mem, btag, bit, r_btag))
  RcP.encode_decode_bit_step.on_br(~on_call, labs, hl_unit, tmp_base, p, rest, regs, regs1, regs2, regs3, mem,
    fs1, cur_byte, next_byte, k_w, k_next, bit, hadd_k, hbyte_eq, hfs1_3, hk_3, h6_3, hrag3_0,
    e1, e2, e3, e4, e5, e6, e7, e8, r_fs2,
    BSp.BSp.encode_decode_bit_branch(~on_call, labs, hl_false, hl_true, tmp_base, regs3, mem, cur_byte, k_w, bit, hbyte_3, hk_3, r_btag_lp))

def RcP.encode_decode_bit_step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +tmp_base: Nat, +p: Nat, +bit: Bool, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +cur_byte: Word(64n), +next_byte: Word(64n), +k_w: Word(64n), +k_next: Word(64n),
  +hbyte: {Sm.Sem.reg_get(regs, 4n+tmp_base) == cur_byte : Word(64n)},
  +hk: {Sm.Sem.reg_get(regs, 5n+tmp_base) == k_w : Word(64n)},
  +hadd_k: {Word.add(64n, k_w, Lo.Lower.w64(1)) == k_next : Word(64n)},
  +hbyte_eq: {BSp.BSp.if_w64(bit, Word.or(64n, cur_byte, Sm.Sem.shl_n(Sm.Sem.shift_amt(k_w), Lo.Lower.w64(1))), cur_byte) == next_byte : Word(64n)},
  +hrel: RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(1n+p, WCon{bit, rest}))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == next_byte : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 5n+tmp_base) == k_next : Word(64n)},
               RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(p, rest)))))))):
  (+hl_unit, (+hl_false, (+hl_true, (_, (_, (_, +hl_wcon)))))) = hlabs
  (_, (_, (_, (_, (+r_wcon, +r_fs1))))) = hrel
  (_, (_, (_, (_, (+r_bit, +r_fs2))))) = r_fs1
  RcP.encode_decode_bit_step.go(~on_call, labs, hl_unit, hl_false, hl_true, hl_wcon, tmp_base, p, bit, rest,
    regs, mem, cur_byte, next_byte, k_w, k_next, hbyte, hk, hadd_k, hbyte_eq, hrel, r_wcon, r_fs1,
    RcP.bit_rel_unpack(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs, 3n+tmp_base), 16)), 8)), bit, r_bit),
    r_fs2)

def RcP.encode_decode_word_while.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +final_byte: Word(64n),
  +hguard: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}, regs, mem)) == True{} : Bool},
  +e_step: BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +hrag1: BSp.BSp.RegsAgreeBelow(regs1, regs, 1n+tmp_base),
  +h6_1: {Sm.Sem.reg_get(regs1, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
  rec:
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
          BSp.BSp.encode_decode_bit_body_stmt(tmp_base)}, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs1, 1n+tmp_base),
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs1, 6n+tmp_base) : Word(64n)},
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == final_byte : Word(64n)},
                 RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{})))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        BSp.BSp.encode_decode_bit_body_stmt(tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == final_byte : Word(64n)},
               RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{}))))))):
  (+regs_f, (e_rest, (hrag_f, (h6_f, (h4_f, r_wn))))) = rec
  (regs_f, (BSp.BSp.exec_to_while_step(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
    BSp.BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}, hguard, {==}, e_step, e_rest),
    (BSp.BSp.regs_agree_below_trans(regs_f, regs1, regs, 1n+tmp_base, hrag_f, hrag1),
     (Equal.trans(Word(64n), Sm.Sem.reg_get(regs_f, 6n+tmp_base), Sm.Sem.reg_get(regs1, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base), h6_f, h6_1),
      (h4_f, r_wn)))))

def RcP.encode_decode_word_while.on_step(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +tmp_base: Nat, +p: Nat, +rest: Word(p),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +next_byte: Word(64n), +k_next: Word(64n), +final_byte: Word(64n),
  +hguard: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}, regs, mem)) == True{} : Bool},
  st_res:
    LP.LP.Exists2(List<&2, Word(64n)>, regs1 =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs1, mem}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs1, regs, 1n+tmp_base),
      LP.LP.And2({Sm.Sem.reg_get(regs1, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
      LP.LP.And2({Sm.Sem.reg_get(regs1, 4n+tmp_base) == next_byte : Word(64n)},
      LP.LP.And2({Sm.Sem.reg_get(regs1, 5n+tmp_base) == k_next : Word(64n)},
                 RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs1, 3n+tmp_base), Pg.Program.word(p, rest)))))))),
  rec_fn:
    @+regs1: List<&2, Word(64n)> ->
    {Sm.Sem.reg_get(regs1, 4n+tmp_base) == next_byte : Word(64n)} ->
    {Sm.Sem.reg_get(regs1, 5n+tmp_base) == k_next : Word(64n)} ->
    RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs1, 3n+tmp_base), Pg.Program.word(p, rest)) ->
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
          BSp.BSp.encode_decode_bit_body_stmt(tmp_base)}, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs1, 1n+tmp_base),
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs1, 6n+tmp_base) : Word(64n)},
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == final_byte : Word(64n)},
                 RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{})))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        BSp.BSp.encode_decode_bit_body_stmt(tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == final_byte : Word(64n)},
               RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{}))))))):
  (+regs1, (e_step, (hrag1, (h6_1, (h4_1, (h5_1, r_w1)))))) = st_res
  RcP.encode_decode_word_while.join(~on_call, labs, tmp_base, regs, regs1, mem, final_byte, hguard, e_step, hrag1, h6_1,
    rec_fn(regs1, h4_1, h5_1, r_w1))

def RcP.encode_decode_word_while(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +tmp_base: Nat, n: Nat, w: Word(n),
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +cur_byte: Word(64n), +k_w: Word(64n), +b_final: Word(8n),
  +hbyte: {Sm.Sem.reg_get(regs, 4n+tmp_base) == cur_byte : Word(64n)},
  +hk: {Sm.Sem.reg_get(regs, 5n+tmp_base) == k_w : Word(64n)},
  hrel: RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(n, w)),
  plan: BSp.BSp.EncodeBitPlan(n, k_w, cur_byte, w, b_final)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        BSp.BSp.encode_decode_bit_body_stmt(tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b_final, Word.zero(56n)) : Word(64n)},
               RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{}))))))):
  match n w:
    case 0n WNil{}:
      (hlt_f, hbf) = plan
      +hguard_z : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}, regs, mem)) == False{} : Bool} =
        Equal.trans(Bool,
          Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, Sm.Sem.reg_get(regs, 5n+tmp_base), Lo.Lower.w64(8))))),
          Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, k_w, Lo.Lower.w64(8))))), False{},
          Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, x, Lo.Lower.w64(8))))),
            Sm.Sem.reg_get(regs, 5n+tmp_base), k_w, hk),
          Equal.cong(Bool, Bool, x => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(x)), Cmp.is_lt(Word.cmp(64n, k_w, Lo.Lower.w64(8))), False{}, hlt_f))
      (regs, (BSp.BSp.exec_to_while_done(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
        BSp.BSp.encode_decode_bit_body_stmt(tmp_base), regs, mem, hguard_z),
        (BSp.BSp.regs_agree_below_refl(regs, 1n+tmp_base), ({==}, (Equal.trans(Word(64n), Sm.Sem.reg_get(regs, 4n+tmp_base), cur_byte, Sd.Word.cat(8n, 56n, b_final, Word.zero(56n)), hbyte, hbf), hrel)))))
    case 1n+(+p) WCon{+bit, +rest}:
      (+k_next, (+next_byte, (hlt_t, (hadd_k, (hbyte_eq, plan_p))))) = plan
      +hguard : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}}, regs, mem)) == True{} : Bool} =
        Equal.trans(Bool,
          Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, Sm.Sem.reg_get(regs, 5n+tmp_base), Lo.Lower.w64(8))))),
          Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, k_w, Lo.Lower.w64(8))))), True{},
          Equal.cong(Word(64n), Bool, x => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, x, Lo.Lower.w64(8))))),
            Sm.Sem.reg_get(regs, 5n+tmp_base), k_w, hk),
          Equal.cong(Bool, Bool, x => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(x)), Cmp.is_lt(Word.cmp(64n, k_w, Lo.Lower.w64(8))), True{}, hlt_t))
      RcP.encode_decode_word_while.on_step(~on_call, labs, tmp_base, p, rest, regs, mem, next_byte, k_next, Sd.Word.cat(8n, 56n, b_final, Word.zero(56n)), hguard,
        RcP.encode_decode_bit_step(~on_call, labs, hlabs, tmp_base, p, bit, rest, regs, mem, cur_byte, next_byte, k_w, k_next, hbyte, hk, hadd_k, hbyte_eq, hrel),
        regs1 => h4_1 => h5_1 => r_w1 =>
          RcP.encode_decode_word_while(~on_call, labs, hlabs, tmp_base, p, rest, regs1, mem, next_byte, k_next, b_final, h4_1, h5_1, r_w1, plan_p))

def RcP.encode_decode_word_slow_path.fin(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>,
  +hl_unit: {Lo.Lower.lookup_name(labs, Pg.Program.name.unit()) == Some{Lo.Lower.lab.unit()} : Maybe<&2, U32>},
  +hl_wnil: {Lo.Lower.lookup_name(labs, Pg.Program.name.wnil()) == Some{Lo.Lower.lab.wnil()} : Maybe<&2, U32>},
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +regs1: List<&2, Word(64n)>, +regs2: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +b: Word(8n),
  +e1: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, regs, mem, Sm.Bir.Step.cont{regs1, mem}),
  +e2: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, regs1, mem, Sm.Bir.Step.cont{regs2, mem}),
  +hrag2: BSp.BSp.RegsAgreeBelow(regs2, regs, 1n+tmp_base),
  +h6_2: {Sm.Sem.reg_get(regs2, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
  w_res:
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
          BSp.BSp.encode_decode_bit_body_stmt(tmp_base)}, regs2, mem, Sm.Bir.Step.cont{regs_f, mem}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs2, 1n+tmp_base),
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs2, 6n+tmp_base) : Word(64n)},
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)},
                 RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs_f, 3n+tmp_base), Pg.Program.word(0n, WNil{})))))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_word_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
               {Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))):
  (+regs_f, (e_wh, (hrag_f, (h6_f, (h4_f, r_wn))))) = w_res
  (+rc_wn, (+hal_wn, (+hnn_wn, (+hhdr_wn, (r_tag, r_u))))) = r_wn
  +e_chk = RcP.exec_check_tup_raw(~on_call, 3n+tmp_base, regs_f, mem, rc_wn, hal_wn, hnn_wn, hhdr_wn)
  +e_eq1 = BSp.BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil()), regs_f, mem,
    RcP.val_rel_lab_eq(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs_f, 3n+tmp_base), 8)), Pg.Program.name.wnil(), Lo.Lower.lab.wnil(), hl_wnil, r_tag))
  +e_eq2 = BSp.BSp.exec_expect_eq_ok(~on_call, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()), regs_f, mem,
    RcP.val_rel_lab_eq(labs, mem, Sm.Sem.load64(mem, Sm.Sem.addr32(Sm.Sem.reg_get(regs_f, 3n+tmp_base), 16)), Pg.Program.name.unit(), Lo.Lower.lab.unit(), hl_unit, r_u))
  +s_wh : Ir.Bir.Stmt = Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{5n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(8)}},
    BSp.BSp.encode_decode_bit_body_stmt(tmp_base)}
  +s_end : Ir.Bir.Stmt = Ir.Bir.Stmt.seq{Lo.Lower.emit_check_tup(3n+tmp_base),
    Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil())),
      Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()))}}
  +e_end = BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_check_tup(3n+tmp_base),
    Ir.Bir.Stmt.seq{Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil())),
      Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit()))},
    regs_f, mem, regs_f, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e_chk,
    BSp.BSp.exec_to_seq(~on_call, Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 8}, Lo.Lower.imm_lab(Lo.Lower.lab.wnil())),
      Lo.Lower.emit_expect_eq(Ir.Bir.Expr.load64{Ir.Bir.Expr.get{3n+tmp_base}, 16}, Lo.Lower.imm_lab(Lo.Lower.lab.unit())),
      regs_f, mem, regs_f, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e_eq1, e_eq2))
  +e_all = BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, Ir.Bir.Stmt.seq{s_wh, s_end}},
    regs, mem, regs1, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e1,
    BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{5n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
      Ir.Bir.Stmt.seq{s_wh, s_end}, regs1, mem, regs2, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e2,
      BSp.BSp.exec_to_seq(~on_call, s_wh, s_end, regs2, mem, regs_f, mem, Sm.Bir.Step.cont{regs_f, mem}, {==}, e_wh, e_end)))
  (regs_f, (e_all, (BSp.BSp.regs_agree_below_trans(regs_f, regs2, regs, 1n+tmp_base, hrag_f, hrag2),
    (Equal.trans(Word(64n), Sm.Sem.reg_get(regs_f, 6n+tmp_base), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base), h6_f, h6_2), h4_f))))

# Theorem 6.2b: Dynamic-Word Slow Fallback of `decode_word` under `RcP.ValRel` (handles any `rc: U32`!).
def RcP.encode_decode_word_slow_path(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +b: Word(8n),
  +hrel: RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(8n, b))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_word_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
               {Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))):
  (+hl_unit, (_, (_, (_, (_, (+hl_wnil, _)))))) = hlabs
  +regs1 = Sm.Sem.reg_set(regs, 4n+tmp_base, Word.zero(64n))
  +regs2 = Sm.Sem.reg_set(regs1, 5n+tmp_base, Word.zero(64n))
  +e1 = BSp.BSp.exec_to_set(~on_call, 4n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, regs, mem)
  +e2 = BSp.BSp.exec_to_set(~on_call, 5n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, regs1, mem)
  +hbyte2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 4n+tmp_base), Sm.Sem.reg_get(regs1, 4n+tmp_base), Word.zero(64n),
    Bp.BirP.reg_get_set_other(regs1, 5n+tmp_base, 4n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(4n+tmp_base, 5n+tmp_base, Bp.BirP.lt_succ_self(4n+tmp_base))),
    Bp.BirP.reg_get_set_same(regs, 4n+tmp_base, Word.zero(64n)))
  +hw2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 3n+tmp_base), Sm.Sem.reg_get(regs1, 3n+tmp_base), Sm.Sem.reg_get(regs, 3n+tmp_base),
    Bp.BirP.reg_get_set_other(regs1, 5n+tmp_base, 3n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(3n+tmp_base, 5n+tmp_base, BSp.BSp.nat_lt_plus(1n, 3n+tmp_base))),
    Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, 3n+tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(3n+tmp_base, 4n+tmp_base, Bp.BirP.lt_succ_self(3n+tmp_base))))
  +h6_2 = Equal.trans(Word(64n), Sm.Sem.reg_get(regs2, 6n+tmp_base), Sm.Sem.reg_get(regs1, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
    Bp.BirP.reg_get_set_other(regs1, 5n+tmp_base, 6n+tmp_base, Word.zero(64n))(RcP.lt_ne_sym(5n+tmp_base, 6n+tmp_base, Bp.BirP.lt_succ_self(5n+tmp_base))),
    Bp.BirP.reg_get_set_other(regs, 4n+tmp_base, 6n+tmp_base, Word.zero(64n))(RcP.lt_ne_sym(4n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(1n, 4n+tmp_base))))
  +hrag2 = BSp.BSp.regs_agree_below_trans(regs2, regs1, regs, 1n+tmp_base,
    BSp.BSp.regs_agree_below_set_above(regs1, 5n+tmp_base, Word.zero(64n), 1n+tmp_base, BSp.BSp.nat_lt_plus(4n, 1n+tmp_base)),
    BSp.BSp.regs_agree_below_set_above(regs, 4n+tmp_base, Word.zero(64n), 1n+tmp_base, BSp.BSp.nat_lt_plus(3n, 1n+tmp_base)))
  +hrel2 : RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs2, 3n+tmp_base), Pg.Program.word(8n, b)) =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(regs2, 3n+tmp_base), Sm.Sem.reg_get(regs, 3n+tmp_base), hw2) :
      RcP.ValRel(labs, mem, _, Pg.Program.word(8n, b)); hrel)
  RcP.encode_decode_word_slow_path.fin(~on_call, labs, hl_unit, hl_wnil, tmp_base, regs, regs1, regs2, mem, b, e1, e2, hrag2, h6_2,
    RcP.encode_decode_word_while(~on_call, labs, hlabs, tmp_base, 8n, b, regs2, mem, Word.zero(64n), Word.zero(64n),
      b, hbyte2, Bp.BirP.reg_get_set_same(regs1, 5n+tmp_base, Word.zero(64n)), hrel2,
      BSp.BSp.encode_bit_plan_8(b)))

# Theorem 6.2: Combined `decode_word` soundness — BOTH O(1) immortal-table fast path AND dynamic-word fallback!
def RcP.encode_decode_word_both_paths.wrap_slow(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +b: Word(8n),
  +hcond_f: {RcP.is_tbl_word_cond(Sm.Sem.reg_get(regs, 3n+tmp_base)) == False{} : Bool},
  slow_res:
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_decode_word_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
      LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
                 {Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)}))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.encode_decode_word_fast_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
               {Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))):
  (+regs_f, (e_slow, (hrag, (h6, h4)))) = slow_res
  (regs_f, (BSp.BSp.exec_to_if_false(~on_call, RcP.is_tbl_word_expr(tmp_base),
    Ir.Bir.Stmt.set{4n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.shr_u{},
      Ir.Bir.Expr.op{Ir.Bir.Op.sub{}, Ir.Bir.Expr.get{3n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(32768)}},
      Ir.Bir.Expr.const64{Lo.Lower.w64(7)}}},
    BSp.BSp.encode_decode_word_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem},
    Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.eval_expr(RcP.is_tbl_word_expr(tmp_base), regs, mem)),
      RcP.is_tbl_word_cond(Sm.Sem.reg_get(regs, 3n+tmp_base)), False{},
      RcP.is_tbl_word_expr_eq(tmp_base, regs, mem), hcond_f), e_slow), (hrag, (h6, h4))))

def RcP.encode_decode_word_both_paths.sp(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +b: Word(8n),
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel: RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(8n, b)),
  cond: Bool, hcond: {RcP.is_tbl_word_cond(Sm.Sem.reg_get(regs, 3n+tmp_base)) == cond : Bool}
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.encode_decode_word_fast_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
               {Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))):
  match cond:
    case True{}:
      RcP.encode_decode_word_fast_path(~on_call, labs, hlabs, tmp_base, regs, mem, b, hdag, hrel, hcond)
    case False{}:
      RcP.encode_decode_word_both_paths.wrap_slow(~on_call, tmp_base, regs, mem, b, hcond,
        RcP.encode_decode_word_slow_path(~on_call, labs, hlabs, tmp_base, regs, mem, b, hrel))

def RcP.encode_decode_word_both_paths(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +tmp_base: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +b: Word(8n),
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel: RcP.ValRel(labs, mem, Sm.Sem.reg_get(regs, 3n+tmp_base), Pg.Program.word(8n, b))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.encode_decode_word_fast_stmt(tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, 1n+tmp_base),
    LP.LP.And2({Sm.Sem.reg_get(regs_f, 6n+tmp_base) == Sm.Sem.reg_get(regs, 6n+tmp_base) : Word(64n)},
               {Sm.Sem.reg_get(regs_f, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))):
  RcP.encode_decode_word_both_paths.sp(~on_call, labs, hlabs, tmp_base, regs, mem, b, hdag, hrel,
    RcP.is_tbl_word_cond(Sm.Sem.reg_get(regs, 3n+tmp_base)), {==})

# Fast `write_pass` statement & soundness!
def RcP.encode_write_body_fast_stmt(+out_ptr_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}},
    Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
    Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
    Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
    RcP.encode_decode_word_fast_stmt(tmp_base),
    BSp.BSp.encode_store_byte_stmt(out_ptr_r, tmp_base),
    Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
  ])

def RcP.encode_write_pass_fast_stmt(+val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat) -> Ir.Bir.Stmt:
  Ir.Bir.do([
    Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
    Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}},
    Ir.Bir.Stmt.while{
      Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
      RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)
    }
  ])

def RcP.encode_write_while_fast_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat, +b: Word(8n), +rest: List<&2, Word(8n)>,
  +regs: List<&2, Word(64n)>, +regs_s: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +mem2: List<&2, Word(8n)>,
  +addr_w: Word(64n),
  +hguard: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, regs, mem)) == True{} : Bool},
  +e_body: BSp.BSp.ExecTo(~on_call, RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_s, mem2}),
  +hrag_s: BSp.BSp.RegsAgreeBelow(regs_s, regs, tmp_base),
  +hb_set: {Sm.Sem.byte_get(mem2, Sm.Sem.addr32(addr_w, 0)) == b : Word(8n)},
  +hag_s: RcP.MemBelow<mem2, mem, Sm.Sem.addr32(addr_w, 0)>,
  +haddr_inc: {Sm.Sem.addr32(Word.inc(64n, addr_w), 0) == 1n+Sm.Sem.addr32(addr_w, 0) : Nat},
  rec:
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
          RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}, regs_s, mem2, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs_s, tmp_base),
      LP.LP.And2(RcP.MemBelow<mem_f, mem2, Sm.Sem.addr32(Word.inc(64n, addr_w), 0)>,
                 {BSp.BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(Word.inc(64n, addr_w), 0)) == rest : List<&2, Word(8n)>})))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(RcP.MemBelow<mem_f, mem, Sm.Sem.addr32(addr_w, 0)>,
               {BSp.BSp.slice_bytes(1n+List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(addr_w, 0)) == Con{b, rest} : List<&2, Word(8n)>}))))):
  (+regs_f, (+mem_f, (e_rest, (hrag_f, (+hag_f, hslice_f))))) = rec
  +hag_f1 : RcP.MemBelow<mem_f, mem2, 1n+Sm.Sem.addr32(addr_w, 0)> =
    (%haddr_inc : RcP.MemBelow<mem_f, mem2, _>; hag_f)
  +hb_f = Equal.trans(Word(8n), Sm.Sem.byte_get(mem_f, Sm.Sem.addr32(addr_w, 0)), Sm.Sem.byte_get(mem2, Sm.Sem.addr32(addr_w, 0)), b,
    BSp.BSp.mem_agree_below_get(mem_f, mem2, 1n+Sm.Sem.addr32(addr_w, 0), Sm.Sem.addr32(addr_w, 0),
      RcP.mem_below_unwrap(mem_f, mem2, 1n+Sm.Sem.addr32(addr_w, 0), hag_f1), Bp.BirP.lt_succ_self(Sm.Sem.addr32(addr_w, 0))), hb_set)
  +hslice_tail : {BSp.BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, 1n+Sm.Sem.addr32(addr_w, 0)) == rest : List<&2, Word(8n)>} =
    (%haddr_inc : {BSp.BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, _) == rest : List<&2, Word(8n)>}; hslice_f)
  +hslice_all : {Con{Sm.Sem.byte_get(mem_f, Sm.Sem.addr32(addr_w, 0)), BSp.BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, 1n+Sm.Sem.addr32(addr_w, 0))} == Con{b, rest} : List<&2, Word(8n)>} =
    %Equal.sym(Word(8n), Sm.Sem.byte_get(mem_f, Sm.Sem.addr32(addr_w, 0)), b, hb_f) :
      {Con{_, BSp.BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, 1n+Sm.Sem.addr32(addr_w, 0))} == Con{b, rest} : List<&2, Word(8n)>}
    Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => Con{b, xs},
      BSp.BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, 1n+Sm.Sem.addr32(addr_w, 0)), rest, hslice_tail)
  +hag_all = RcP.mem_below_trans(mem_f, mem2, mem, Sm.Sem.addr32(addr_w, 0),
    RcP.mem_below_weaken(mem_f, mem2, Sm.Sem.addr32(addr_w, 0), 1n+Sm.Sem.addr32(addr_w, 0),
      Bp.BirP.lt_step(Sm.Sem.addr32(addr_w, 0), 1n+Sm.Sem.addr32(addr_w, 0), Bp.BirP.lt_succ_self(Sm.Sem.addr32(addr_w, 0))), hag_f1), hag_s)
  (regs_f, (mem_f, (BSp.BSp.exec_to_while_step(~on_call,
    Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
    RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base), regs, mem, regs_s, mem2, Sm.Bir.Step.cont{regs_f, mem_f}, hguard, {==}, e_body, e_rest),
    (BSp.BSp.regs_agree_below_trans(regs_f, regs_s, regs, tmp_base, hrag_f, hrag_s), (hag_all, hslice_all)))))

def RcP.encode_write_while_fast_sound.on_st(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +b: Word(8n), +rest: List<&2, Word(8n)>, +hp: Nat,
  +regs: List<&2, Word(64n)>, +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, +r3: List<&2, Word(64n)>, +r4: List<&2, Word(64n)>, +r_dw: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +out_ptr_w: Word(64n), +idx_w: Word(64n), +len_w: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hhp_le: {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, out_len_r) == len_w : Word(64n)},
  +hidx_dw: {Sm.Sem.reg_get(r_dw, 6n+tmp_base) == idx_w : Word(64n)},
  +hrag_dw: BSp.BSp.RegsAgreeBelow(r_dw, regs, tmp_base),
  +hcur_dw: {Sm.Sem.reg_get(r_dw, tmp_base) == Sm.Sem.reg_get(r4, tmp_base) : Word(64n)},
  +r_tail: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(r4, tmp_base), Pg.Program.bytes(rest), hp),
  +hdag: RcP.WordDagOk<labs, mem>,
  +hguard: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, regs, mem)) == True{} : Bool},
  +e1: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs, mem, Sm.Bir.Step.cont{r1, mem}),
  +e2: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, r1, mem, Sm.Bir.Step.cont{r2, mem}),
  +e3: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, r2, mem, Sm.Bir.Step.cont{r3, mem}),
  +e4: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, r3, mem, Sm.Bir.Step.cont{r4, mem}),
  +e_dw: BSp.BSp.ExecTo(~on_call, RcP.encode_decode_word_fast_stmt(tmp_base), r4, mem, Sm.Bir.Step.cont{r_dw, mem}),
  +hadd_inc: {Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)) == Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)) : Word(64n)},
  +haddr_inc: {Sm.Sem.addr32(Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)), 0) == 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0) : Nat},
  st_res:
    LP.LP.Exists2(List<&2, Word(64n)>, r_st =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem2 =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_store_byte_stmt(out_ptr_r, tmp_base), r_dw, mem, Sm.Bir.Step.cont{r_st, mem2}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(r_st, r_dw, 1n+tmp_base),
      LP.LP.And2({Sm.Sem.reg_get(r_st, 6n+tmp_base) == Sm.Sem.reg_get(r_dw, 6n+tmp_base) : Word(64n)},
      LP.LP.And2({Sm.Sem.byte_get(mem2, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == b : Word(8n)},
      LP.LP.And2(BSp.BSp.MemAgreeBelow(mem2, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)),
                 BSp.BSp.TailZero4(mem2, Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)))))))))),
  rec_fn:
    @+r_s: List<&2, Word(64n)> -> @+mem2: List<&2, Word(8n)> ->
    RcP.WordDagOk<labs, mem2> ->
    RcP.ValRelBound(labs, mem2, Sm.Sem.reg_get(r_s, tmp_base), Pg.Program.bytes(rest), hp) ->
    {Sm.Sem.reg_get(r_s, out_ptr_r) == out_ptr_w : Word(64n)} ->
    {Sm.Sem.reg_get(r_s, out_len_r) == len_w : Word(64n)} ->
    {Sm.Sem.reg_get(r_s, 6n+tmp_base) == Word.inc(64n, idx_w) : Word(64n)} ->
    {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)) == True{} : Bool} ->
    BSp.BSp.TailZero4(mem2, Word.add(64n, out_ptr_w, Word.inc(64n, idx_w))) ->
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
          RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}, r_s, mem2, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, r_s, tmp_base),
      LP.LP.And2(RcP.MemBelow<mem_f, mem2, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)>,
                 {BSp.BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)) == rest : List<&2, Word(8n)>})))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(RcP.MemBelow<mem_f, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)>,
               {BSp.BSp.slice_bytes(1n+List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == Con{b, rest} : List<&2, Word(8n)>}))))):
  (+r_st, (+mem2, (e_st, (+hrag_st, (h6_st, (hb_set, (+hag_st, htz2))))))) = st_res
  +addr_w = Word.add(64n, out_ptr_w, idx_w)
  +idx1 = Word.inc(64n, idx_w)
  +r_s = Sm.Sem.reg_set(r_st, 6n+tmp_base, idx1)
  +h6_eq = Equal.trans(Word(64n), Sm.Sem.reg_get(r_st, 6n+tmp_base), Sm.Sem.reg_get(r_dw, 6n+tmp_base), idx_w, h6_st, hidx_dw)
  +hinc_eq = Equal.trans(Word(64n), Word.add(64n, Sm.Sem.reg_get(r_st, 6n+tmp_base), Lo.Lower.w64(1)), Word.add(64n, idx_w, Lo.Lower.w64(1)), idx1,
    Equal.cong(Word(64n), Word(64n), w => Word.add(64n, w, Lo.Lower.w64(1)), Sm.Sem.reg_get(r_st, 6n+tmp_base), idx_w, h6_eq),
    RcP.word_add_one_eq_inc(64n, idx_w))
  +e_inc : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
    r_st, mem2, Sm.Bir.Step.cont{r_s, mem2}) =
    (%hinc_eq : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}},
      r_st, mem2, Sm.Bir.Step.cont{Sm.Sem.reg_set(r_st, 6n+tmp_base, _), mem2});
     BSp.BSp.exec_to_set(~on_call, 6n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}, r_st, mem2))
  +s_dw = RcP.encode_decode_word_fast_stmt(tmp_base)
  +s_sb = BSp.BSp.encode_store_byte_stmt(out_ptr_r, tmp_base)
  +s_inc : Ir.Bir.Stmt = Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.op{Ir.Bir.Op.add{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.const64{Lo.Lower.w64(1)}}}
  +e_body = BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
          Ir.Bir.Stmt.seq{s_dw, Ir.Bir.Stmt.seq{s_sb, s_inc}}}}},
    regs, mem, r1, mem, Sm.Bir.Step.cont{r_s, mem2}, {==}, e1,
    BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
      Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
          Ir.Bir.Stmt.seq{s_dw, Ir.Bir.Stmt.seq{s_sb, s_inc}}}},
      r1, mem, r2, mem, Sm.Bir.Step.cont{r_s, mem2}, {==}, e2,
      BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}},
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
          Ir.Bir.Stmt.seq{s_dw, Ir.Bir.Stmt.seq{s_sb, s_inc}}},
        r2, mem, r3, mem, Sm.Bir.Step.cont{r_s, mem2}, {==}, e3,
        BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}},
          Ir.Bir.Stmt.seq{s_dw, Ir.Bir.Stmt.seq{s_sb, s_inc}},
          r3, mem, r4, mem, Sm.Bir.Step.cont{r_s, mem2}, {==}, e4,
          BSp.BSp.exec_to_seq(~on_call, s_dw, Ir.Bir.Stmt.seq{s_sb, s_inc}, r4, mem, r_dw, mem, Sm.Bir.Step.cont{r_s, mem2}, {==}, e_dw,
            BSp.BSp.exec_to_seq(~on_call, s_sb, s_inc, r_dw, mem, r_st, mem2, Sm.Bir.Step.cont{r_s, mem2}, {==}, e_st, e_inc))))))
  +hrag_s_dw = BSp.BSp.regs_agree_below_trans(r_s, r_st, r_dw, 1n+tmp_base,
    BSp.BSp.regs_agree_below_set_above(r_st, 6n+tmp_base, idx1, 1n+tmp_base, BSp.BSp.nat_lt_plus(5n, 1n+tmp_base)), hrag_st)
  +hrag_s = BSp.BSp.regs_agree_below_trans(r_s, r_dw, regs, tmp_base,
    BSp.BSp.regs_agree_below_weaken(r_s, r_dw, tmp_base, 1n+tmp_base, Bp.BirP.lt_step(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base)), hrag_s_dw),
    hrag_dw)
  +hcur_s = Equal.trans(Word(64n), Sm.Sem.reg_get(r_s, tmp_base), Sm.Sem.reg_get(r_dw, tmp_base), Sm.Sem.reg_get(r4, tmp_base),
    BSp.BSp.regs_agree_below_get(r_s, r_dw, 1n+tmp_base, tmp_base, hrag_s_dw, Bp.BirP.lt_succ_self(tmp_base)), hcur_dw)
  +hag_hp = BSp.BSp.mem_agree_below_weaken(mem2, mem, hp, Sm.Sem.addr32(addr_w, 0), hhp_le, hag_st)
  +hdag2 = RcP.word_dag_ok_frame_below(labs, mem, mem2,
    BSp.BSp.mem_agree_below_weaken(mem2, mem, RcP.PAGE0_END(), hp, hpage0_hp, hag_hp), hdag)
  +r_tail2 : RcP.ValRelBound(labs, mem2, Sm.Sem.reg_get(r_s, tmp_base), Pg.Program.bytes(rest), hp) =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r_s, tmp_base), Sm.Sem.reg_get(r4, tmp_base), hcur_s) :
      RcP.ValRelBound(labs, mem2, _, Pg.Program.bytes(rest), hp);
     RcP.val_rel_bound_frame_below(labs, mem, mem2, Pg.Program.bytes(rest), Sm.Sem.reg_get(r4, tmp_base), hp, hag_hp, r_tail))
  +hptr_s = Equal.trans(Word(64n), Sm.Sem.reg_get(r_s, out_ptr_r), Sm.Sem.reg_get(regs, out_ptr_r), out_ptr_w,
    BSp.BSp.regs_agree_below_get(r_s, regs, tmp_base, out_ptr_r, hrag_s, hptr_lt), hptr)
  +hlen_s = Equal.trans(Word(64n), Sm.Sem.reg_get(r_s, out_len_r), Sm.Sem.reg_get(regs, out_len_r), len_w,
    BSp.BSp.regs_agree_below_get(r_s, regs, tmp_base, out_len_r, hrag_s, hlen_lt), hlen)
  +hhp_next : {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx1), 0)) == True{} : Bool} =
    %Equal.sym(Word(64n), Word.add(64n, out_ptr_w, idx1), Word.inc(64n, addr_w), hadd_inc) : {Nat.is_lt(hp, 1n+Sm.Sem.addr32(_, 0)) == True{} : Bool}
    %Equal.sym(Nat, Sm.Sem.addr32(Word.inc(64n, addr_w), 0), 1n+Sm.Sem.addr32(addr_w, 0), haddr_inc) : {Nat.is_lt(hp, 1n+_) == True{} : Bool}
    Bp.BirP.lt_step(hp, 1n+Sm.Sem.addr32(addr_w, 0), hhp_le)
  +htz_next : BSp.BSp.TailZero4(mem2, Word.add(64n, out_ptr_w, idx1)) =
    (%Equal.sym(Word(64n), Word.add(64n, out_ptr_w, idx1), Word.inc(64n, addr_w), hadd_inc) : BSp.BSp.TailZero4(mem2, _); htz2)
  +rec_raw = rec_fn(r_s, mem2, hdag2, r_tail2, hptr_s, hlen_s, Bp.BirP.reg_get_set_same(r_st, 6n+tmp_base, idx1), hhp_next, htz_next)
  +rec_eq :
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
          RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}, r_s, mem2, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, r_s, tmp_base),
      LP.LP.And2(RcP.MemBelow<mem_f, mem2, Sm.Sem.addr32(Word.inc(64n, addr_w), 0)>,
                 {BSp.BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(Word.inc(64n, addr_w), 0)) == rest : List<&2, Word(8n)>}))))) =
    (%hadd_inc :
      LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
      LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
        LP.LP.And2(BSp.BSp.ExecTo(~on_call,
          Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
            RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}, r_s, mem2, Sm.Bir.Step.cont{regs_f, mem_f}),
        LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, r_s, tmp_base),
        LP.LP.And2(RcP.MemBelow<mem_f, mem2, Sm.Sem.addr32(_, 0)>,
                   {BSp.BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(_, 0)) == rest : List<&2, Word(8n)>}))))); rec_raw)
  RcP.encode_write_while_fast_sound.join(~on_call, out_ptr_r, out_len_r, tmp_base, b, rest, regs, r_s, mem, mem2, addr_w,
    hguard, e_body, hrag_s, hb_set, RcP.MemBelow.mk{hag_st}, haddr_inc, rec_eq)

def RcP.encode_write_while_fast_sound.on_dw(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +b: Word(8n), +rest: List<&2, Word(8n)>, +hp: Nat,
  +regs: List<&2, Word(64n)>, +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, +r3: List<&2, Word(64n)>, +r4: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +out_ptr_w: Word(64n), +idx_w: Word(64n), +len_w: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hlow2: {Sd.Word.low(2n, 62n, out_ptr_w) == Word.zero(2n) : Word(2n)},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hhp_le: {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, out_len_r) == len_w : Word(64n)},
  +hidx4: {Sm.Sem.reg_get(r4, 6n+tmp_base) == idx_w : Word(64n)},
  +hrag4_0: BSp.BSp.RegsAgreeBelow(r4, regs, tmp_base),
  +r_tail: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(r4, tmp_base), Pg.Program.bytes(rest), hp),
  +hdag: RcP.WordDagOk<labs, mem>,
  +hguard: {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, regs, mem)) == True{} : Bool},
  +e1: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}}, regs, mem, Sm.Bir.Step.cont{r1, mem}),
  +e2: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, r1, mem, Sm.Bir.Step.cont{r2, mem}),
  +e3: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, r2, mem, Sm.Bir.Step.cont{r3, mem}),
  +e4: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, r3, mem, Sm.Bir.Step.cont{r4, mem}),
  +hhi: {Sd.Word.high(32n, 32n, Word.add(64n, out_ptr_w, idx_w)) == Word.zero(32n) : Word(32n)},
  +hadd_inc: {Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)) == Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)) : Word(64n)},
  +haddr_inc: {Sm.Sem.addr32(Word.inc(64n, Word.add(64n, out_ptr_w, idx_w)), 0) == 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0) : Nat},
  htz: BSp.BSp.TailZero4(mem, Word.add(64n, out_ptr_w, idx_w)),
  dw_res:
    LP.LP.Exists2(List<&2, Word(64n)>, r_dw =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.encode_decode_word_fast_stmt(tmp_base), r4, mem, Sm.Bir.Step.cont{r_dw, mem}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(r_dw, r4, 1n+tmp_base),
      LP.LP.And2({Sm.Sem.reg_get(r_dw, 6n+tmp_base) == Sm.Sem.reg_get(r4, 6n+tmp_base) : Word(64n)},
                 {Sm.Sem.reg_get(r_dw, 4n+tmp_base) == Sd.Word.cat(8n, 56n, b, Word.zero(56n)) : Word(64n)})))),
  rec_fn:
    @+r_s: List<&2, Word(64n)> -> @+mem2: List<&2, Word(8n)> ->
    RcP.WordDagOk<labs, mem2> ->
    RcP.ValRelBound(labs, mem2, Sm.Sem.reg_get(r_s, tmp_base), Pg.Program.bytes(rest), hp) ->
    {Sm.Sem.reg_get(r_s, out_ptr_r) == out_ptr_w : Word(64n)} ->
    {Sm.Sem.reg_get(r_s, out_len_r) == len_w : Word(64n)} ->
    {Sm.Sem.reg_get(r_s, 6n+tmp_base) == Word.inc(64n, idx_w) : Word(64n)} ->
    {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)) == True{} : Bool} ->
    BSp.BSp.TailZero4(mem2, Word.add(64n, out_ptr_w, Word.inc(64n, idx_w))) ->
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
          RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}, r_s, mem2, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, r_s, tmp_base),
      LP.LP.And2(RcP.MemBelow<mem_f, mem2, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)>,
                 {BSp.BSp.slice_bytes(List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.inc(64n, idx_w)), 0)) == rest : List<&2, Word(8n)>})))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(RcP.MemBelow<mem_f, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)>,
               {BSp.BSp.slice_bytes(1n+List.length(&2, Word(8n), rest), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == Con{b, rest} : List<&2, Word(8n)>}))))):
  (+r_dw, (e_dw, (+hrag_dw4, (h6_dw, hbyte_dw)))) = dw_res
  +hrag_dw = BSp.BSp.regs_agree_below_trans(r_dw, r4, regs, tmp_base,
    BSp.BSp.regs_agree_below_weaken(r_dw, r4, tmp_base, 1n+tmp_base, Bp.BirP.lt_step(tmp_base, 1n+tmp_base, Bp.BirP.lt_succ_self(tmp_base)), hrag_dw4),
    hrag4_0)
  +hptr_dw = Equal.trans(Word(64n), Sm.Sem.reg_get(r_dw, out_ptr_r), Sm.Sem.reg_get(regs, out_ptr_r), out_ptr_w,
    BSp.BSp.regs_agree_below_get(r_dw, regs, tmp_base, out_ptr_r, hrag_dw, hptr_lt), hptr)
  +hidx_dw = Equal.trans(Word(64n), Sm.Sem.reg_get(r_dw, 6n+tmp_base), Sm.Sem.reg_get(r4, 6n+tmp_base), idx_w, h6_dw, hidx4)
  +hcur_dw = BSp.BSp.regs_agree_below_get(r_dw, r4, 1n+tmp_base, tmp_base, hrag_dw4, Bp.BirP.lt_succ_self(tmp_base))
  RcP.encode_write_while_fast_sound.on_st(~on_call, labs, out_ptr_r, out_len_r, tmp_base, b, rest, hp,
    regs, r1, r2, r3, r4, r_dw, mem, out_ptr_w, idx_w, len_w,
    hptr_lt, hlen_lt, hpage0_hp, hhp_le, hptr, hlen, hidx_dw, hrag_dw, hcur_dw, r_tail, hdag, hguard,
    e1, e2, e3, e4, e_dw, hadd_inc, haddr_inc,
    BSp.BSp.encode_store_byte_sound(~on_call, out_ptr_r, tmp_base, r_dw, mem, out_ptr_w, idx_w, b,
      hptr_lt, hptr_dw, hidx_dw, hbyte_dw, hlow2, hhi, htz),
    rec_fn)

def RcP.encode_write_while_fast_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  out: List<&2, Word(8n)>, +hp: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +out_ptr_w: Word(64n), +idx_w: Word(64n), +len_w: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hlow2: {Sd.Word.low(2n, 62n, out_ptr_w) == Word.zero(2n) : Word(2n)},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, tmp_base), Pg.Program.bytes(out), hp),
  +hptr: {Sm.Sem.reg_get(regs, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, out_len_r) == len_w : Word(64n)},
  +hidx: {Sm.Sem.reg_get(regs, 6n+tmp_base) == idx_w : Word(64n)},
  +hhp_le: {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == True{} : Bool},
  htz: BSp.BSp.TailZero4(mem, Word.add(64n, out_ptr_w, idx_w)),
  hrange: BSp.BSp.WriteRangeOk(List.length(&2, Word(8n), out), out_ptr_w, idx_w, len_w)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call,
      Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}, regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(RcP.MemBelow<mem_f, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)>,
               {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)) == out : List<&2, Word(8n)>}))))):
  match out:
    case Nil{}:
      +hguard_z : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, regs, mem)) == False{} : Bool} =
        %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 6n+tmp_base), idx_w, hidx) :
          {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, _, Sm.Sem.reg_get(regs, out_len_r))))) == False{} : Bool}
        %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, out_len_r), len_w, hlen) :
          {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, idx_w, _)))) == False{} : Bool}
        Equal.cong(Bool, Bool, x => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(x)), Cmp.is_lt(Word.cmp(64n, idx_w, len_w)), False{}, hrange)
      (regs, (mem, (BSp.BSp.exec_to_while_done(~on_call,
        Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base), regs, mem, hguard_z),
        (BSp.BSp.regs_agree_below_refl(regs, tmp_base), (RcP.mem_below_refl(mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, idx_w), 0)), {==})))))
    case Con{+b, +rest}:
      (_, (_, (_, (_, (_, (_, +r_fs1)))))) = hrel
      (_, (_, (_, (_, (_, (+r_w, +r_fs2)))))) = r_fs1
      (_, (_, (_, (_, (_, (+r_tail, _)))))) = r_fs2
      (hlt_t, (hhi, (hadd_inc, (haddr_inc, hr_rest)))) = hrange
      +cur = Sm.Sem.reg_get(regs, tmp_base)
      +fs1 = Sm.Sem.load64(mem, Sm.Sem.addr32(cur, 16))
      +wv = Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 8))
      +fs2 = Sm.Sem.load64(mem, Sm.Sem.addr32(fs1, 16))
      +tail_v = Sm.Sem.load64(mem, Sm.Sem.addr32(fs2, 8))
      +r1 = Sm.Sem.reg_set(regs, 2n+tmp_base, fs1)
      +r2 = Sm.Sem.reg_set(r1, 3n+tmp_base, wv)
      +r3 = Sm.Sem.reg_set(r2, 2n+tmp_base, fs2)
      +r4 = Sm.Sem.reg_set(r3, tmp_base, tail_v)
      +e1 = BSp.BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{tmp_base}, 16}, regs, mem)
      +hfs1_1 = Bp.BirP.reg_get_set_same(regs, 2n+tmp_base, fs1)
      +e2 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, r1, mem, Sm.Bir.Step.cont{r2, mem}) =
        (%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(r1, 2n+tmp_base), fs1, hfs1_1) :
          BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, r1, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(r1, 3n+tmp_base, _), mem});
         BSp.BSp.exec_to_set(~on_call, 3n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}, r1, mem))
      +hfs1_2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, 2n+tmp_base), Sm.Sem.reg_get(r1, 2n+tmp_base), fs1,
        Bp.BirP.reg_get_set_other(r1, 3n+tmp_base, 2n+tmp_base, wv)(Bp.BirP.lt_ne(2n+tmp_base, 3n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base))), hfs1_1)
      +e3 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, r2, mem, Sm.Bir.Step.cont{r3, mem}) =
        (%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 16)), Sm.Sem.reg_get(r2, 2n+tmp_base), fs1, hfs1_2) :
          BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}}, r2, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(r2, 2n+tmp_base, _), mem});
         BSp.BSp.exec_to_set(~on_call, 2n+tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 16}, r2, mem))
      +hfs2_3 = Bp.BirP.reg_get_set_same(r2, 2n+tmp_base, fs2)
      +e4 : BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, r3, mem, Sm.Bir.Step.cont{r4, mem}) =
        (%Equal.cong(Word(64n), Word(64n), w => Sm.Sem.load64(mem, Sm.Sem.addr32(w, 8)), Sm.Sem.reg_get(r3, 2n+tmp_base), fs2, hfs2_3) :
          BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}}, r3, mem, Sm.Bir.Step.cont{Sm.Sem.reg_set(r3, tmp_base, _), mem});
         BSp.BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.load64{Ir.Bir.Expr.get{2n+tmp_base}, 8}, r3, mem))
      +hw4 = Equal.trans(Word(64n), Sm.Sem.reg_get(r4, 3n+tmp_base), Sm.Sem.reg_get(r3, 3n+tmp_base), wv,
        Bp.BirP.reg_get_set_other(r3, tmp_base, 3n+tmp_base, tail_v)(RcP.lt_ne_sym(tmp_base, 3n+tmp_base, BSp.BSp.nat_lt_plus(2n, tmp_base))),
        Equal.trans(Word(64n), Sm.Sem.reg_get(r3, 3n+tmp_base), Sm.Sem.reg_get(r2, 3n+tmp_base), wv,
          Bp.BirP.reg_get_set_other(r2, 2n+tmp_base, 3n+tmp_base, fs2)(RcP.lt_ne_sym(2n+tmp_base, 3n+tmp_base, Bp.BirP.lt_succ_self(2n+tmp_base))),
          Bp.BirP.reg_get_set_same(r1, 3n+tmp_base, wv)))
      +hidx4 = Equal.trans(Word(64n), Sm.Sem.reg_get(r4, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base), idx_w,
        Equal.trans(Word(64n), Sm.Sem.reg_get(r4, 6n+tmp_base), Sm.Sem.reg_get(r3, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
          Bp.BirP.reg_get_set_other(r3, tmp_base, 6n+tmp_base, tail_v)(RcP.lt_ne_sym(tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(5n, tmp_base))),
          Equal.trans(Word(64n), Sm.Sem.reg_get(r3, 6n+tmp_base), Sm.Sem.reg_get(r2, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
            Bp.BirP.reg_get_set_other(r2, 2n+tmp_base, 6n+tmp_base, fs2)(RcP.lt_ne_sym(2n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(3n, 2n+tmp_base))),
            Equal.trans(Word(64n), Sm.Sem.reg_get(r2, 6n+tmp_base), Sm.Sem.reg_get(r1, 6n+tmp_base), Sm.Sem.reg_get(regs, 6n+tmp_base),
              Bp.BirP.reg_get_set_other(r1, 3n+tmp_base, 6n+tmp_base, wv)(RcP.lt_ne_sym(3n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(2n, 3n+tmp_base))),
              Bp.BirP.reg_get_set_other(regs, 2n+tmp_base, 6n+tmp_base, fs1)(RcP.lt_ne_sym(2n+tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(3n, 2n+tmp_base)))))), hidx)
      +hrag4_0 = BSp.BSp.regs_agree_below_trans(r4, r3, regs, tmp_base,
        BSp.BSp.regs_agree_below_set_above(r3, tmp_base, tail_v, tmp_base, Bp.BirP.lt_succ_self(tmp_base)),
        BSp.BSp.regs_agree_below_trans(r3, r2, regs, tmp_base,
          BSp.BSp.regs_agree_below_set_above(r2, 2n+tmp_base, fs2, tmp_base, BSp.BSp.nat_lt_plus(2n, tmp_base)),
          BSp.BSp.regs_agree_below_trans(r2, r1, regs, tmp_base,
            BSp.BSp.regs_agree_below_set_above(r1, 3n+tmp_base, wv, tmp_base, BSp.BSp.nat_lt_plus(3n, tmp_base)),
            BSp.BSp.regs_agree_below_set_above(regs, 2n+tmp_base, fs1, tmp_base, BSp.BSp.nat_lt_plus(2n, tmp_base)))))
      +hguard : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, regs, mem)) == True{} : Bool} =
        %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, 6n+tmp_base), idx_w, hidx) :
          {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, _, Sm.Sem.reg_get(regs, out_len_r))))) == True{} : Bool}
        %Equal.sym(Word(64n), Sm.Sem.reg_get(regs, out_len_r), len_w, hlen) :
          {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, idx_w, _)))) == True{} : Bool}
        Equal.cong(Bool, Bool, x => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(x)), Cmp.is_lt(Word.cmp(64n, idx_w, len_w)), True{}, hlt_t)
      +r_w4 : RcP.ValRel(labs, mem, Sm.Sem.reg_get(r4, 3n+tmp_base), Pg.Program.word(8n, b)) =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r4, 3n+tmp_base), wv, hw4) : RcP.ValRel(labs, mem, _, Pg.Program.word(8n, b));
         RcP.val_rel_bound_to_rel(labs, mem, Pg.Program.word(8n, b), wv, hp, r_w))
      +r_tail4 : RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(r4, tmp_base), Pg.Program.bytes(rest), hp) =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r4, tmp_base), tail_v, Bp.BirP.reg_get_set_same(r3, tmp_base, tail_v)) :
          RcP.ValRelBound(labs, mem, _, Pg.Program.bytes(rest), hp); r_tail)
      RcP.encode_write_while_fast_sound.on_dw(~on_call, labs, out_ptr_r, out_len_r, tmp_base, b, rest, hp,
        regs, r1, r2, r3, r4, mem, out_ptr_w, idx_w, len_w, hptr_lt, hlen_lt, hlow2, hpage0_hp, hhp_le,
        hptr, hlen, hidx4, hrag4_0, r_tail4, hdag, hguard, e1, e2, e3, e4, hhi, hadd_inc, haddr_inc, htz,
        RcP.encode_decode_word_both_paths(~on_call, labs, hlabs, tmp_base, r4, mem, b, hdag, r_w4),
        r_s => mem2 => hdag2 => r_tail2 => hptr_s => hlen_s => hidx_s => hhp_next => htz_next =>
          RcP.encode_write_while_fast_sound(~on_call, labs, hlabs, out_ptr_r, out_len_r, tmp_base, rest, hp,
            r_s, mem2, out_ptr_w, Word.inc(64n, idx_w), len_w, hptr_lt, hlen_lt, hlow2, hpage0_hp,
            hdag2, r_tail2, hptr_s, hlen_s, hidx_s, hhp_next, htz_next, hr_rest))

def RcP.encode_write_pass_fast_sound.join(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat, +out: List<&2, Word(8n)>, +out_ptr_w: Word(64n),
  +regs: List<&2, Word(64n)>, +r1: List<&2, Word(64n)>, +r2: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +e1: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}}, regs, mem, Sm.Bir.Step.cont{r1, mem}),
  +e2: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, r1, mem, Sm.Bir.Step.cont{r2, mem}),
  +hrag2: BSp.BSp.RegsAgreeBelow(r2, regs, tmp_base),
  w_res:
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
          RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}, r2, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, r2, tmp_base),
      LP.LP.And2(RcP.MemBelow<mem_f, mem, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.zero(64n)), 0)>,
                 {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.zero(64n)), 0)) == out : List<&2, Word(8n)>})))))
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.encode_write_pass_fast_stmt(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(RcP.MemBelow<mem_f, mem, Sm.Sem.addr32(out_ptr_w, 0)>,
               {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>}))))):
  (+regs_f, (+mem_f, (e_wh, (hrag_f, (hag_f, hslice_f))))) = w_res
  +hadd0 = BSp.BSp.word_add_zero_r(64n, out_ptr_w)
  +s_wh : Ir.Bir.Stmt = Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
    RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}
  +hag0 : RcP.MemBelow<mem_f, mem, Sm.Sem.addr32(out_ptr_w, 0)> =
    (%hadd0 : RcP.MemBelow<mem_f, mem, Sm.Sem.addr32(_, 0)>; hag_f)
  +hslice0 : {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>} =
    (%hadd0 : {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(_, 0)) == out : List<&2, Word(8n)>}; hslice_f)
  (regs_f, (mem_f, (BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, s_wh},
    regs, mem, r1, mem, Sm.Bir.Step.cont{regs_f, mem_f}, {==}, e1,
    BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, s_wh,
      r1, mem, r2, mem, Sm.Bir.Step.cont{regs_f, mem_f}, {==}, e2, e_wh)),
    (BSp.BSp.regs_agree_below_trans(regs_f, r2, regs, tmp_base, hrag_f, hrag2), (hag0, hslice0)))))

def RcP.encode_write_pass_fast_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +out: List<&2, Word(8n)>, +hp: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +out_ptr_w: Word(64n), +len_w: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hlow2: {Sd.Word.low(2n, 62n, out_ptr_w) == Word.zero(2n) : Word(2n)},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, val_r), Pg.Program.bytes(out), hp),
  +hptr: {Sm.Sem.reg_get(regs, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, out_len_r) == len_w : Word(64n)},
  +hhp_le: {Nat.is_lt(hp, 1n+Sm.Sem.addr32(out_ptr_w, 0)) == True{} : Bool},
  hrange: BSp.BSp.WriteRangeOk(List.length(&2, Word(8n), out), out_ptr_w, Word.zero(64n), len_w)
) ->
  LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
    LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.encode_write_pass_fast_stmt(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
    LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, regs, tmp_base),
    LP.LP.And2(RcP.MemBelow<mem_f, mem, Sm.Sem.addr32(out_ptr_w, 0)>,
               {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>}))))):
  +v = Sm.Sem.reg_get(regs, val_r)
  +r1 = Sm.Sem.reg_set(regs, tmp_base, v)
  +r2 = Sm.Sem.reg_set(r1, 6n+tmp_base, Word.zero(64n))
  +e1 = BSp.BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.get{val_r}, regs, mem)
  +e2 = BSp.BSp.exec_to_set(~on_call, 6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, r1, mem)
  +hrag2 = BSp.BSp.regs_agree_below_trans(r2, r1, regs, tmp_base,
    BSp.BSp.regs_agree_below_set_above(r1, 6n+tmp_base, Word.zero(64n), tmp_base, BSp.BSp.nat_lt_plus(6n, tmp_base)),
    BSp.BSp.regs_agree_below_set_above(regs, tmp_base, v, tmp_base, Bp.BirP.lt_succ_self(tmp_base)))
  +hcur2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, tmp_base), Sm.Sem.reg_get(r1, tmp_base), v,
    Bp.BirP.reg_get_set_other(r1, 6n+tmp_base, tmp_base, Word.zero(64n))(Bp.BirP.lt_ne(tmp_base, 6n+tmp_base, BSp.BSp.nat_lt_plus(5n, tmp_base))),
    Bp.BirP.reg_get_set_same(regs, tmp_base, v))
  +hrel2 : RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(r2, tmp_base), Pg.Program.bytes(out), hp) =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r2, tmp_base), v, hcur2) : RcP.ValRelBound(labs, mem, _, Pg.Program.bytes(out), hp); hrel)
  +hptr2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, out_ptr_r), Sm.Sem.reg_get(regs, out_ptr_r), out_ptr_w,
    BSp.BSp.regs_agree_below_get(r2, regs, tmp_base, out_ptr_r, hrag2, hptr_lt), hptr)
  +hlen2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r2, out_len_r), Sm.Sem.reg_get(regs, out_len_r), len_w,
    BSp.BSp.regs_agree_below_get(r2, regs, tmp_base, out_len_r, hrag2, hlen_lt), hlen)
  +hadd0 = BSp.BSp.word_add_zero_r(64n, out_ptr_w)
  +hhp0 : {Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, out_ptr_w, Word.zero(64n)), 0)) == True{} : Bool} =
    (%Equal.sym(Word(64n), Word.add(64n, out_ptr_w, Word.zero(64n)), out_ptr_w, hadd0) : {Nat.is_lt(hp, 1n+Sm.Sem.addr32(_, 0)) == True{} : Bool}; hhp_le)
  +htz0 : BSp.BSp.TailZero4(mem, Word.add(64n, out_ptr_w, Word.zero(64n))) =
    (%Equal.sym(Word(64n), Word.add(64n, out_ptr_w, Word.zero(64n)), out_ptr_w, hadd0) : BSp.BSp.TailZero4(mem, _);
     BSp.BSp.tail_zero4_of_low2_zero(mem, out_ptr_w, hlow2))
  RcP.encode_write_pass_fast_sound.join(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, out, out_ptr_w, regs, r1, r2, mem, e1, e2, hrag2,
    RcP.encode_write_while_fast_sound(~on_call, labs, hlabs, out_ptr_r, out_len_r, tmp_base, out, hp,
      r2, mem, out_ptr_w, Word.zero(64n), len_w, hptr_lt, hlen_lt, hlow2, hpage0_hp, hdag, hrel2, hptr2, hlen2,
      Bp.BirP.reg_get_set_same(r1, 6n+tmp_base, Word.zero(64n)), hhp0, htz0, hrange))

# Full `Rc.emit_encode_bytes_fast` outcome & soundness!
def RcP.EncodeFastOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +out: List<&2, Word(8n)>
) -> Data:
  BSp.BSp.Or2<
    LP.LP.Exists2(Word(64n), out_ptr_w =>
    LP.LP.Exists2(List<&2, Word(64n)>, regs_f =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_encode_bytes_fast(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{regs_f, mem_f}),
      LP.LP.And2({Sm.Sem.reg_get(regs_f, out_ptr_r) == out_ptr_w : Word(64n)},
      LP.LP.And2({Sm.Sem.reg_get(regs_f, out_len_r) == BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)) : Word(64n)},
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(regs_f, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))), out_ptr_r, out_ptr_w), tmp_base),
      LP.LP.And2({Sm.Sem.load32(mem_f, 0n) == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, out_ptr_w)) : Word(64n)},
      LP.LP.And2({Sm.Sem.load32(mem_f, 4n) == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)))) : Word(64n)},
                 {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>}))))))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem_h =>
      BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_encode_bytes_fast(val_r, out_ptr_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.halt{1, mem_h}))>

def RcP.emit_encode_bytes_fast_sound.on_hdr(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat, +out: List<&2, Word(8n)>,
  +regs: List<&2, Word(64n)>, +r_cnt: List<&2, Word(64n)>, +r_al: List<&2, Word(64n)>, +r_w: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +m_al: List<&2, Word(8n)>, +m_w: List<&2, Word(8n)>, +out_ptr_w: Word(64n),
  +hptr_w: {Sm.Sem.reg_get(r_w, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen_w: {Sm.Sem.reg_get(r_w, out_len_r) == BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)) : Word(64n)},
  +hrag_f: BSp.BSp.RegsAgreeBelow(r_w, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))), out_ptr_r, out_ptr_w), tmp_base),
  +e_cnt: BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{r_cnt, mem}),
  +e_al: BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), r_cnt, mem, Sm.Bir.Step.cont{r_al, m_al}),
  +e_wp: BSp.BSp.ExecTo(~on_call, RcP.encode_write_pass_fast_stmt(val_r, out_ptr_r, out_len_r, tmp_base), r_al, m_al, Sm.Bir.Step.cont{r_w, m_w}),
  +hslice_w: {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), m_w, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>},
  +hdisj: BSp.BSp.Or2<{out == [] : List<&2, Word(8n)>}, {Nat.is_lt(7n, Sm.Sem.addr32(out_ptr_w, 0)) == True{} : Bool}>,
  hdr_res:
    LP.LP.And2(
      BSp.BSp.ExecTo(~on_call,
        Ir.Bir.Stmt.seq{
          Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
          Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}},
        r_w, m_w, Sm.Bir.Step.cont{r_w, Sm.Sem.store32(Sm.Sem.store32(m_w, 0n, out_ptr_w), 4n, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)))}),
    LP.LP.And2(
      {Sm.Sem.load32(Sm.Sem.store32(Sm.Sem.store32(m_w, 0n, out_ptr_w), 4n, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))), 0n)
        == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, out_ptr_w)) : Word(64n)},
      {Sm.Sem.load32(Sm.Sem.store32(Sm.Sem.store32(m_w, 0n, out_ptr_w), 4n, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))), 4n)
        == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)))) : Word(64n)}))
) -> RcP.EncodeFastOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, out):
  (e_hdr, (hld0, hld4)) = hdr_res
  +len_w = BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))
  +m_f = Sm.Sem.store32(Sm.Sem.store32(m_w, 0n, out_ptr_w), 4n, len_w)
  +s_hdr : Ir.Bir.Stmt = Ir.Bir.Stmt.seq{
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}}
  +e_all = BSp.BSp.exec_to_seq(~on_call, BSp.BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base),
    Ir.Bir.Stmt.seq{BSp.BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base),
      Ir.Bir.Stmt.seq{RcP.encode_write_pass_fast_stmt(val_r, out_ptr_r, out_len_r, tmp_base), s_hdr}},
    regs, mem, r_cnt, mem, Sm.Bir.Step.cont{r_w, m_f}, {==}, e_cnt,
    BSp.BSp.exec_to_seq(~on_call, BSp.BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base),
      Ir.Bir.Stmt.seq{RcP.encode_write_pass_fast_stmt(val_r, out_ptr_r, out_len_r, tmp_base), s_hdr},
      r_cnt, mem, r_al, m_al, Sm.Bir.Step.cont{r_w, m_f}, {==}, e_al,
      BSp.BSp.exec_to_seq(~on_call, RcP.encode_write_pass_fast_stmt(val_r, out_ptr_r, out_len_r, tmp_base), s_hdr,
        r_al, m_al, r_w, m_w, Sm.Bir.Step.cont{r_w, m_f}, {==}, e_wp, e_hdr)))
  +hslice_f = BSp.BSp.emit_encode_bytes_sound.slice_hdr(out, m_w, out_ptr_w, len_w, hslice_w, hdisj)
  BSp.BSp.Or2.inl{(out_ptr_w, (r_w, (m_f, (e_all, (hptr_w, (hlen_w, (hrag_f, (hld0, (hld4, hslice_f)))))))))}

def RcP.emit_encode_bytes_fast_sound.on_wp(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat, +out: List<&2, Word(8n)>,
  +regs: List<&2, Word(64n)>, +r_cnt: List<&2, Word(64n)>, +r_al: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +m_al: List<&2, Word(8n)>, +out_ptr_w: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hptr_al: {Sm.Sem.reg_get(r_al, out_ptr_r) == out_ptr_w : Word(64n)},
  +hlen_al: {Sm.Sem.reg_get(r_al, out_len_r) == BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)) : Word(64n)},
  +hrag_al: BSp.BSp.RegsAgreeBelow(r_al, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))), out_ptr_r, out_ptr_w), tmp_base),
  +e_cnt: BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{r_cnt, mem}),
  +e_al: BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), r_cnt, mem, Sm.Bir.Step.cont{r_al, m_al}),
  +hdisj: BSp.BSp.Or2<{out == [] : List<&2, Word(8n)>}, {Nat.is_lt(7n, Sm.Sem.addr32(out_ptr_w, 0)) == True{} : Bool}>,
  wp_res:
    LP.LP.Exists2(List<&2, Word(64n)>, r_w =>
    LP.LP.Exists2(List<&2, Word(8n)>, m_w =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, RcP.encode_write_pass_fast_stmt(val_r, out_ptr_r, out_len_r, tmp_base), r_al, m_al, Sm.Bir.Step.cont{r_w, m_w}),
      LP.LP.And2(BSp.BSp.RegsAgreeBelow(r_w, r_al, tmp_base),
      LP.LP.And2(RcP.MemBelow<m_w, m_al, Sm.Sem.addr32(out_ptr_w, 0)>,
                 {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), m_w, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>})))))
) -> RcP.EncodeFastOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, out):
  (+r_w, (+m_w, (e_wp, (+hrag_w, (_, hslice_w))))) = wp_res
  +len_w = BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))
  +hptr_w = Equal.trans(Word(64n), Sm.Sem.reg_get(r_w, out_ptr_r), Sm.Sem.reg_get(r_al, out_ptr_r), out_ptr_w,
    BSp.BSp.regs_agree_below_get(r_w, r_al, tmp_base, out_ptr_r, hrag_w, hptr_lt), hptr_al)
  +hlen_w = Equal.trans(Word(64n), Sm.Sem.reg_get(r_w, out_len_r), Sm.Sem.reg_get(r_al, out_len_r), len_w,
    BSp.BSp.regs_agree_below_get(r_w, r_al, tmp_base, out_len_r, hrag_w, hlen_lt), hlen_al)
  +hrag_f = BSp.BSp.regs_agree_below_trans(r_w, r_al, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, len_w), out_ptr_r, out_ptr_w), tmp_base, hrag_w, hrag_al)
  RcP.emit_encode_bytes_fast_sound.on_hdr(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, out,
    regs, r_cnt, r_al, r_w, mem, m_al, m_w, out_ptr_w, hptr_w, hlen_w, hrag_f, e_cnt, e_al, e_wp, hslice_w, hdisj,
    BSp.BSp.encode_write_header_sound(~on_call, out_ptr_r, out_len_r, r_w, m_w, out_ptr_w, len_w, hptr_w, hlen_w))

def RcP.emit_encode_bytes_fast_sound.on_wr(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +b0: Word(8n), +rest: List<&2, Word(8n)>, +hp: Nat,
  +regs: List<&2, Word(64n)>, +r_cnt: List<&2, Word(64n)>, +r_al: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +m_al: List<&2, Word(8n)>, +p: Word(64n),
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hlow2_p8: {Sd.Word.low(2n, 62n, Word.add(64n, p, Lo.Lower.w64(8))) == Word.zero(2n) : Word(2n)},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hdag_al: RcP.WordDagOk<labs, m_al>,
  +hrel_al: RcP.ValRelBound(labs, m_al, Sm.Sem.reg_get(r_al, val_r), Pg.Program.bytes(Con{b0, rest}), hp),
  +hptr_al: {Sm.Sem.reg_get(r_al, out_ptr_r) == Word.add(64n, p, Lo.Lower.w64(8)) : Word(64n)},
  +hlen_al: {Sm.Sem.reg_get(r_al, out_len_r) == BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest)) : Word(64n)},
  +hrag_al: BSp.BSp.RegsAgreeBelow(r_al, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))), out_ptr_r, Word.add(64n, p, Lo.Lower.w64(8))), tmp_base),
  +e_cnt: BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{r_cnt, mem}),
  +e_al: BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), r_cnt, mem, Sm.Bir.Step.cont{r_al, m_al}),
  wr: LP.LP.And2({Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(8)), 0)) == True{} : Bool},
                 BSp.BSp.WriteRangeOk(1n+List.length(&2, Word(8n), rest), Word.add(64n, p, Lo.Lower.w64(8)), Word.zero(64n), BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))))
) -> RcP.EncodeFastOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, Con{b0, rest}):
  (+hhp_p8, hwr) = wr
  +p8 = Word.add(64n, p, Lo.Lower.w64(8))
  +len_w = BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))
  +h7_lt : {Nat.is_lt(7n, Sm.Sem.addr32(p8, 0)) == True{} : Bool} =
    BSp.BSp.nat_le_trans(8n, RcP.PAGE0_END(), Sm.Sem.addr32(p8, 0), RcP.nat_le_of_u32(8, 65536, {==}),
      BSp.BSp.nat_le_trans(RcP.PAGE0_END(), hp, Sm.Sem.addr32(p8, 0), hpage0_hp, hhp_p8))
  RcP.emit_encode_bytes_fast_sound.on_wp(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, Con{b0, rest},
    regs, r_cnt, r_al, mem, m_al, p8, hptr_lt, hlen_lt, hptr_al, hlen_al, hrag_al, e_cnt, e_al,
    BSp.BSp.Or2.inr{h7_lt},
    RcP.encode_write_pass_fast_sound(~on_call, labs, hlabs, val_r, out_ptr_r, out_len_r, tmp_base, Con{b0, rest}, hp,
      r_al, m_al, p8, len_w, hptr_lt, hlen_lt, hlow2_p8, hpage0_hp, hdag_al, hrel_al, hptr_al, hlen_al, hhp_p8, hwr))

def RcP.emit_encode_bytes_fast_sound.on_al_ok(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +b0: Word(8n), +rest: List<&2, Word(8n)>, +hp: Nat,
  +regs: List<&2, Word(64n)>, +r_cnt: List<&2, Word(64n)>, +r_al: List<&2, Word(64n)>,
  +mem: List<&2, Word(8n)>, +m_al: List<&2, Word(8n)>, +p: Word(64n),
  +hval_lt: {Nat.is_lt(val_r, tmp_base) == True{} : Bool},
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hne_len_val: {Nat.is_eq(out_len_r, val_r) == False{} : Bool},
  +hne_ptr_val: {Nat.is_eq(out_ptr_r, val_r) == False{} : Bool},
  +hne_ptr_len: {Nat.is_eq(out_ptr_r, out_len_r) == False{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, val_r), Pg.Program.bytes(Con{b0, rest}), hp),
  +e_cnt: BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{r_cnt, mem}),
  +hlen_cnt: {Sm.Sem.reg_get(r_cnt, out_len_r) == BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest)) : Word(64n)},
  +hrag_cnt: BSp.BSp.RegsAgreeBelow(r_cnt, Sm.Sem.reg_set(regs, out_len_r, BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))), tmp_base),
  +e_al: BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base), r_cnt, mem, Sm.Bir.Step.cont{r_al, m_al}),
  +hptr_al: {Sm.Sem.reg_get(r_al, out_ptr_r) == Word.add(64n, p, Lo.Lower.w64(8)) : Word(64n)},
  +hrag_al_c: BSp.BSp.RegsAgreeBelow(r_al, Sm.Sem.reg_set(r_cnt, out_ptr_r, Word.add(64n, p, Lo.Lower.w64(8))), tmp_base),
  +hal_p: {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)},
  +hal_p8: {Sd.Word.low(3n, 61n, Word.add(64n, p, Lo.Lower.w64(8))) == Word.zero(3n) : Word(3n)},
  +hp_le_p: {Nat.is_lt(hp, 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool},
  +hag_al: BSp.BSp.MemAgreeBelow(m_al, mem, hp),
  hwr_ok: @+q: Word(64n) -> {Sd.Word.low(3n, 61n, q) == Word.zero(3n) : Word(3n)} ->
          {Nat.is_lt(hp, 1n+Sm.Sem.addr32(q, 0)) == True{} : Bool} ->
          LP.LP.And2({Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, q, Lo.Lower.w64(8)), 0)) == True{} : Bool},
                     BSp.BSp.WriteRangeOk(1n+List.length(&2, Word(8n), rest), Word.add(64n, q, Lo.Lower.w64(8)), Word.zero(64n), BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))))
) -> RcP.EncodeFastOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, Con{b0, rest}):
  +p8 = Word.add(64n, p, Lo.Lower.w64(8))
  +len_w = BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))
  +hlow2_p8 = RcP.low2_of_low3(p8, hal_p8)
  +hrag_al = BSp.BSp.regs_agree_below_trans(r_al, Sm.Sem.reg_set(r_cnt, out_ptr_r, p8),
    Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, len_w), out_ptr_r, p8), tmp_base,
    hrag_al_c, BSp.BSp.regs_agree_below_set_congr(tmp_base, r_cnt, Sm.Sem.reg_set(regs, out_len_r, len_w), out_ptr_r, p8, hrag_cnt))
  +hlen_al = Equal.trans(Word(64n), Sm.Sem.reg_get(r_al, out_len_r), Sm.Sem.reg_get(Sm.Sem.reg_set(r_cnt, out_ptr_r, p8), out_len_r), len_w,
    BSp.BSp.regs_agree_below_get(r_al, Sm.Sem.reg_set(r_cnt, out_ptr_r, p8), tmp_base, out_len_r, hrag_al_c, hlen_lt),
    Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(r_cnt, out_ptr_r, p8), out_len_r), Sm.Sem.reg_get(r_cnt, out_len_r), len_w,
      Bp.BirP.reg_get_set_other(r_cnt, out_ptr_r, out_len_r, p8)(hne_ptr_len), hlen_cnt))
  +hval_al = Equal.trans(Word(64n), Sm.Sem.reg_get(r_al, val_r), Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, len_w), out_ptr_r, p8), val_r), Sm.Sem.reg_get(regs, val_r),
    BSp.BSp.regs_agree_below_get(r_al, Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, len_w), out_ptr_r, p8), tmp_base, val_r, hrag_al, hval_lt),
    Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(regs, out_len_r, len_w), out_ptr_r, p8), val_r), Sm.Sem.reg_get(Sm.Sem.reg_set(regs, out_len_r, len_w), val_r), Sm.Sem.reg_get(regs, val_r),
      Bp.BirP.reg_get_set_other(Sm.Sem.reg_set(regs, out_len_r, len_w), out_ptr_r, val_r, p8)(hne_ptr_val),
      Bp.BirP.reg_get_set_other(regs, out_len_r, val_r, len_w)(hne_len_val)))
  +hdag_al = RcP.word_dag_ok_frame_below(labs, mem, m_al,
    BSp.BSp.mem_agree_below_weaken(m_al, mem, RcP.PAGE0_END(), hp, hpage0_hp, hag_al), hdag)
  +hrel_al : RcP.ValRelBound(labs, m_al, Sm.Sem.reg_get(r_al, val_r), Pg.Program.bytes(Con{b0, rest}), hp) =
    (%Equal.sym(Word(64n), Sm.Sem.reg_get(r_al, val_r), Sm.Sem.reg_get(regs, val_r), hval_al) :
      RcP.ValRelBound(labs, m_al, _, Pg.Program.bytes(Con{b0, rest}), hp);
     RcP.val_rel_bound_frame_below(labs, mem, m_al, Pg.Program.bytes(Con{b0, rest}), Sm.Sem.reg_get(regs, val_r), hp, hag_al, hrel))
  RcP.emit_encode_bytes_fast_sound.on_wr(~on_call, labs, hlabs, val_r, out_ptr_r, out_len_r, tmp_base,
    b0, rest, hp, regs, r_cnt, r_al, mem, m_al, p, hptr_lt, hlen_lt, hlow2_p8, hpage0_hp,
    hdag_al, hrel_al, hptr_al, hlen_al, hrag_al, e_cnt, e_al, hwr_ok(p, hal_p, hp_le_p))

def RcP.emit_encode_bytes_fast_sound.on_al(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +b0: Word(8n), +rest: List<&2, Word(8n)>, +hp: Nat, +words: U32,
  +regs: List<&2, Word(64n)>, +r_cnt: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hval_lt: {Nat.is_lt(val_r, tmp_base) == True{} : Bool},
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hne_len_val: {Nat.is_eq(out_len_r, val_r) == False{} : Bool},
  +hne_ptr_val: {Nat.is_eq(out_ptr_r, val_r) == False{} : Bool},
  +hne_ptr_len: {Nat.is_eq(out_ptr_r, out_len_r) == False{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, val_r), Pg.Program.bytes(Con{b0, rest}), hp),
  +e_cnt: BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{r_cnt, mem}),
  +hlen_cnt: {Sm.Sem.reg_get(r_cnt, out_len_r) == BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest)) : Word(64n)},
  +hrag_cnt: BSp.BSp.RegsAgreeBelow(r_cnt, Sm.Sem.reg_set(regs, out_len_r, BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest))), tmp_base),
  hwr_ok: @+p: Word(64n) -> {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)} ->
          {Nat.is_lt(hp, 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool} ->
          LP.LP.And2({Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(8)), 0)) == True{} : Bool},
                     BSp.BSp.WriteRangeOk(1n+List.length(&2, Word(8n), rest), Word.add(64n, p, Lo.Lower.w64(8)), Word.zero(64n), BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest)))),
  al_out: BSp.BSp.EncodeAllocNonzeroOutcome(~on_call, out_ptr_r, out_len_r, tmp_base, r_cnt, mem, words, hp)
) -> RcP.EncodeFastOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, Con{b0, rest}):
  match al_out:
    case BSp.BSp.Or2.inr{(+mh, eh)}:
      +s_hdr : Ir.Bir.Stmt = Ir.Bir.Stmt.seq{
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{out_ptr_r}},
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{out_len_r}}}
      BSp.BSp.Or2.inr{(mh, BSp.BSp.exec_to_seq(~on_call, BSp.BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base),
        Ir.Bir.Stmt.seq{BSp.BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base),
          Ir.Bir.Stmt.seq{RcP.encode_write_pass_fast_stmt(val_r, out_ptr_r, out_len_r, tmp_base), s_hdr}},
        regs, mem, r_cnt, mem, Sm.Bir.Step.halt{1, mh}, {==}, e_cnt,
        BSp.BSp.exec_to_seq_halt(~on_call, BSp.BSp.encode_alloc_buf_stmt(out_ptr_r, out_len_r, tmp_base),
          Ir.Bir.Stmt.seq{RcP.encode_write_pass_fast_stmt(val_r, out_ptr_r, out_len_r, tmp_base), s_hdr}, r_cnt, mem, 1, mh, eh)))}
    case BSp.BSp.Or2.inl{(+p, (+r_al, (+m_al, (_, (e_al, (+hptr_al, (+hrag_al_c, (+hal_p, (+hal_p8, (+hp_le_p, (_, hag_al))))))))))) }:
      RcP.emit_encode_bytes_fast_sound.on_al_ok(~on_call, labs, hlabs, val_r, out_ptr_r, out_len_r, tmp_base,
        b0, rest, hp, regs, r_cnt, r_al, mem, m_al, p, hval_lt, hptr_lt, hlen_lt, hne_len_val, hne_ptr_val, hne_ptr_len,
        hpage0_hp, hdag, hrel, e_cnt, hlen_cnt, hrag_cnt, e_al, hptr_al, hrag_al_c, hal_p, hal_p8, hp_le_p, hag_al, hwr_ok)

def RcP.emit_encode_bytes_fast_sound.on_cnt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  out: List<&2, Word(8n)>, +hp: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hval_lt: {Nat.is_lt(val_r, tmp_base) == True{} : Bool},
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hne_len_val: {Nat.is_eq(out_len_r, val_r) == False{} : Bool},
  +hne_ptr_val: {Nat.is_eq(out_ptr_r, val_r) == False{} : Bool},
  +hne_ptr_len: {Nat.is_eq(out_ptr_r, out_len_r) == False{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, val_r), Pg.Program.bytes(out), hp),
  hfit: BSp.BSp.EncodeFit(~on_call, mem, hp, out),
  hwr_ok: @+p: Word(64n) -> {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)} ->
          {Nat.is_lt(hp, 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool} ->
          LP.LP.And2({Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(8)), 0)) == True{} : Bool},
                     BSp.BSp.WriteRangeOk(List.length(&2, Word(8n), out), Word.add(64n, p, Lo.Lower.w64(8)), Word.zero(64n), BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)))),
  cnt_res:
    LP.LP.Exists2(List<&2, Word(64n)>, r_cnt =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, BSp.BSp.encode_count_pass_stmt(val_r, out_len_r, tmp_base), regs, mem, Sm.Bir.Step.cont{r_cnt, mem}),
      LP.LP.And2({Sm.Sem.reg_get(r_cnt, out_len_r) == BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)) : Word(64n)},
                 BSp.BSp.RegsAgreeBelow(r_cnt, Sm.Sem.reg_set(regs, out_len_r, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))), tmp_base))))
) -> RcP.EncodeFastOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, out):
  match out:
    case Nil{}:
      (+r_cnt, (e_cnt, (+hlen_cnt, hrag_cnt))) = cnt_res
      +r_al = Sm.Sem.reg_set(r_cnt, out_ptr_r, Word.zero(64n))
      +e_al = BSp.BSp.encode_alloc_buf_zero(~on_call, out_ptr_r, out_len_r, tmp_base, r_cnt, mem, hlen_cnt)
      +hptr_al = Bp.BirP.reg_get_set_same(r_cnt, out_ptr_r, Word.zero(64n))
      +hlen_al = Equal.trans(Word(64n), Sm.Sem.reg_get(r_al, out_len_r), Sm.Sem.reg_get(r_cnt, out_len_r), Word.zero(64n),
        Bp.BirP.reg_get_set_other(r_cnt, out_ptr_r, out_len_r, Word.zero(64n))(hne_ptr_len), hlen_cnt)
      +hrag_al = BSp.BSp.regs_agree_below_set_congr(tmp_base, r_cnt, Sm.Sem.reg_set(regs, out_len_r, Word.zero(64n)), out_ptr_r, Word.zero(64n), hrag_cnt)
      +r_w1 = Sm.Sem.reg_set(r_al, tmp_base, Sm.Sem.reg_get(r_al, val_r))
      +r_w2 = Sm.Sem.reg_set(r_w1, 6n+tmp_base, Word.zero(64n))
      +e_w1 = BSp.BSp.exec_to_set(~on_call, tmp_base, Ir.Bir.Expr.get{val_r}, r_al, mem)
      +e_w2 = BSp.BSp.exec_to_set(~on_call, 6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}, r_w1, mem)
      +hrag_w2 = BSp.BSp.regs_agree_below_trans(r_w2, r_w1, r_al, tmp_base,
        BSp.BSp.regs_agree_below_set_above(r_w1, 6n+tmp_base, Word.zero(64n), tmp_base, BSp.BSp.nat_lt_plus(6n, tmp_base)),
        BSp.BSp.regs_agree_below_set_above(r_al, tmp_base, Sm.Sem.reg_get(r_al, val_r), tmp_base, Bp.BirP.lt_succ_self(tmp_base)))
      +hlen_w2 = Equal.trans(Word(64n), Sm.Sem.reg_get(r_w2, out_len_r), Sm.Sem.reg_get(r_al, out_len_r), Word.zero(64n),
        BSp.BSp.regs_agree_below_get(r_w2, r_al, tmp_base, out_len_r, hrag_w2, hlen_lt), hlen_al)
      +hgz : {Sm.Sem.is_nonzero(Sm.Sem.eval_expr(Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}}, r_w2, mem)) == False{} : Bool} =
        %Equal.sym(Word(64n), Sm.Sem.reg_get(r_w2, 6n+tmp_base), Word.zero(64n), Bp.BirP.reg_get_set_same(r_w1, 6n+tmp_base, Word.zero(64n))) :
          {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, _, Sm.Sem.reg_get(r_w2, out_len_r))))) == False{} : Bool}
        %Equal.sym(Word(64n), Sm.Sem.reg_get(r_w2, out_len_r), Word.zero(64n), hlen_w2) :
          {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Cmp.is_lt(Word.cmp(64n, Word.zero(64n), _)))) == False{} : Bool}
        {==}
      +s_wh : Ir.Bir.Stmt = Ir.Bir.Stmt.while{Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
        RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base)}
      +e_wp = BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{tmp_base, Ir.Bir.Expr.get{val_r}},
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, s_wh},
        r_al, mem, r_w1, mem, Sm.Bir.Step.cont{r_w2, mem}, {==}, e_w1,
        BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.set{6n+tmp_base, Ir.Bir.Expr.const64{Word.zero(64n)}}, s_wh,
          r_w1, mem, r_w2, mem, Sm.Bir.Step.cont{r_w2, mem}, {==}, e_w2,
          BSp.BSp.exec_to_while_done(~on_call,
            Ir.Bir.Expr.op{Ir.Bir.Op.lt_u{}, Ir.Bir.Expr.get{6n+tmp_base}, Ir.Bir.Expr.get{out_len_r}},
            RcP.encode_write_body_fast_stmt(out_ptr_r, tmp_base), r_w2, mem, hgz)))
      RcP.emit_encode_bytes_fast_sound.on_wp(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, [],
        regs, r_cnt, r_al, mem, mem, Word.zero(64n), hptr_lt, hlen_lt, hptr_al, hlen_al, hrag_al, e_cnt, e_al,
        BSp.BSp.Or2.inl{{==}}, (r_w2, (mem, (e_wp, (hrag_w2, (RcP.mem_below_refl(mem, 0n), {==}))))))
    case Con{+b0, +rest}:
      (+words, (+hlen_nz, (+hwords, halloc))) = hfit
      (+r_cnt, (e_cnt, (+hlen_cnt, hrag_cnt))) = cnt_res
      RcP.emit_encode_bytes_fast_sound.on_al(~on_call, labs, hlabs, val_r, out_ptr_r, out_len_r, tmp_base,
        b0, rest, hp, words, regs, r_cnt, mem, hval_lt, hptr_lt, hlen_lt, hne_len_val, hne_ptr_val, hne_ptr_len,
        hpage0_hp, hdag, hrel, e_cnt, hlen_cnt, hrag_cnt, hwr_ok,
        BSp.BSp.encode_alloc_buf_nonzero(~on_call, out_ptr_r, out_len_r, tmp_base, r_cnt, mem,
          BSp.BSp.word64_of_nat(1n+List.length(&2, Word(8n), rest)), words, hp, hlen_cnt, hlen_nz, hwords, halloc))

# Theorem 6.3: Full `Rc.emit_encode_bytes_fast` Soundness (BOTH O(1) immortal-table fast path
# AND dynamic-word fallback, plus clean `halt{1}` on OOM)!
def RcP.emit_encode_bytes_fast_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +val_r: Nat, +out_ptr_r: Nat, +out_len_r: Nat, +tmp_base: Nat,
  +out: List<&2, Word(8n)>, +hp: Nat,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +hval_lt: {Nat.is_lt(val_r, tmp_base) == True{} : Bool},
  +hptr_lt: {Nat.is_lt(out_ptr_r, tmp_base) == True{} : Bool},
  +hlen_lt: {Nat.is_lt(out_len_r, tmp_base) == True{} : Bool},
  +hne_len_val: {Nat.is_eq(out_len_r, val_r) == False{} : Bool},
  +hne_ptr_val: {Nat.is_eq(out_ptr_r, val_r) == False{} : Bool},
  +hne_ptr_len: {Nat.is_eq(out_ptr_r, out_len_r) == False{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hdag: RcP.WordDagOk<labs, mem>,
  +hrel: RcP.ValRelBound(labs, mem, Sm.Sem.reg_get(regs, val_r), Pg.Program.bytes(out), hp),
  hfit: BSp.BSp.EncodeFit(~on_call, mem, hp, out),
  hwr_ok: @+p: Word(64n) -> {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)} ->
          {Nat.is_lt(hp, 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool} ->
          LP.LP.And2({Nat.is_lt(hp, 1n+Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(8)), 0)) == True{} : Bool},
                     BSp.BSp.WriteRangeOk(List.length(&2, Word(8n), out), Word.add(64n, p, Lo.Lower.w64(8)), Word.zero(64n), BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))))
) -> RcP.EncodeFastOutcome(~on_call, val_r, out_ptr_r, out_len_r, tmp_base, regs, mem, out):
  RcP.emit_encode_bytes_fast_sound.on_cnt(~on_call, labs, hlabs, val_r, out_ptr_r, out_len_r, tmp_base,
    out, hp, regs, mem, hval_lt, hptr_lt, hlen_lt, hne_len_val, hne_ptr_val, hne_ptr_len, hpage0_hp, hdag, hrel, hfit, hwr_ok,
    RcP.encode_count_pass_sound(~on_call, labs, hlabs, val_r, out_len_r, tmp_base, out, regs, mem, hlen_lt, hne_len_val,
      RcP.val_rel_bound_to_rel(labs, mem, Pg.Program.bytes(out), Sm.Sem.reg_get(regs, val_r), hp, hrel)))


# --- 6C. `Rc.entry_wrapper` Soundness (Fast Codec + Main Call + Post-Encode `rt_dec(res)`) ---

def RcP.entry_wrapper_bir_func(ok: Bool, fn_idx: U32) -> Ir.Bir.Func:
  match ok:
    case False{}:
      Ir.Bir.Func{2n, 0n, Ir.Bir.Stmt.halt{2}, 0}
    case True{}:
      +body = Ir.Bir.do([
        Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n),
        Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([
            Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n),
            Rc.Rc.emit_dec(3n, 6n)
          ])
        },
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])
      Ir.Bir.Func{2n, 13n, body, 0}

def RcP.entry_wrapper_bir_body(ok: Bool, fn_idx: U32) -> Ir.Bir.Stmt:
  match ok:
    case False{}:
      Ir.Bir.Stmt.halt{2}
    case True{}:
      Ir.Bir.do([
        Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n),
        Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n},
        Ir.Bir.Stmt.if{
          Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}},
          Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
          Ir.Bir.do([
            Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n),
            Rc.Rc.emit_dec(3n, 6n)
          ])
        },
        Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
      ])

def RcP.entry_wrapper_body_unit_eq(ok: Bool, +fn_idx: U32) ->
  {Rc.Rc.entry_wrapper.body(ok, fn_idx) ==
   Em.Emit.unit(0, Word.zero(64n), [fn_idx], RcP.entry_wrapper_bir_func(ok, fn_idx)) : BkEnd.CompiledUnit}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def RcP.entry_wrapper_unit_eq(+nm: List<&2, Word(8n)>, +fn_idx: U32, +ar: Nat, +qm: U32) ->
  {Rc.Rc.entry_wrapper(Lo.DefSig{nm, fn_idx, ar, qm}) ==
   Em.Emit.unit(0, Word.zero(64n), [fn_idx],
     RcP.entry_wrapper_bir_func(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx)) : BkEnd.CompiledUnit}:
  RcP.entry_wrapper_body_unit_eq(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx)

# Theorem 6.4a: `Rc.entry_wrapper` on an invalid `main` signature halts with status 2.
def RcP.entry_wrapper_bad_sig_halt(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +ar: Nat, +qm: U32,
  +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  hbad: {(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1)) == False{} : Bool}
) -> BSp.BSp.ExecTo(~on_call, RcP.entry_wrapper_bir_body(Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), fn_idx),
       regs, mem, Sm.Bir.Step.halt{2, mem}):
  %Equal.sym(Bool, Nat.is_eq(ar, 1n) && U32.is_eq(U32.and(qm, 1), 1), False{}, hbad) :
    BSp.BSp.ExecTo(~on_call, RcP.entry_wrapper_bir_body(_, fn_idx), regs, mem, Sm.Bir.Step.halt{2, mem})
  BSp.BSp.exec_to_halt(~on_call, 2, regs, mem)

# Specification of post-encode `rt_dec(res)` in `Rc.entry_wrapper`:
# returns cleanly without disturbing the output header `mem[0..8)` or the freshly
# allocated output buffer `mem[out_ptr .. out_ptr + len(out))`.
def RcP.PostEncodeDecOk(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +p_res: Word(64n), +mem_enc: List<&2, Word(8n)>, +out_ptr_w: Word(64n), +out: List<&2, Word(8n)>
) -> Data:
  LP.LP.Exists2(Word(64n), dv =>
  LP.LP.Exists2(List<&2, Word(8n)>, mem_fin =>
    LP.LP.And2({on_call(Em.Emit.fn.rt_dec(), [p_res], mem_enc) == Sm.Bir.Step.ret{dv, mem_fin} : Sm.Bir.Step},
    LP.LP.And2({Sm.Sem.load32(mem_fin, 0n) == Sm.Sem.load32(mem_enc, 0n) : Word(64n)},
    LP.LP.And2({Sm.Sem.load32(mem_fin, 4n) == Sm.Sem.load32(mem_enc, 4n) : Word(64n)},
               {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), mem_fin, Sm.Sem.addr32(out_ptr_w, 0))
                 == BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), mem_enc, Sm.Sem.addr32(out_ptr_w, 0)) : List<&2, Word(8n)>})))))

def RcP.EntryWrapperOutcome(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>, +out: List<&2, Word(8n)>
) -> Data:
  +body = RcP.entry_wrapper_bir_body(True{}, fn_idx)
  BSp.BSp.Or2<
    LP.LP.Exists2(Word(64n), out_ptr_w =>
    LP.LP.Exists2(List<&2, Word(8n)>, mem_f =>
      LP.LP.And2(BSp.BSp.ExecTo(~on_call, body, regs, mem, Sm.Bir.Step.ret{Word.zero(64n), mem_f}),
      LP.LP.And2({Sm.Sem.load32(mem_f, 0n) == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, out_ptr_w)) : Word(64n)},
      LP.LP.And2({Sm.Sem.load32(mem_f, 4n) == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)))) : Word(64n)},
                 {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), mem_f, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>}))))),
    LP.LP.Exists2(List<&2, Word(8n)>, mem_h =>
      BSp.BSp.ExecTo(~on_call, body, regs, mem, Sm.Bir.Step.halt{1, mem_h}))>

def RcP.entry_wrapper_sound.on_dec(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r_dec: List<&2, Word(64n)>, +m_dec: List<&2, Word(8n)>,
  +r_call: List<&2, Word(64n)>, +m_call: List<&2, Word(8n)>,
  +r_enc: List<&2, Word(64n)>, +m_enc: List<&2, Word(8n)>,
  +p_res: Word(64n), +out_ptr_w: Word(64n), +out: List<&2, Word(8n)>,
  +e_dec: BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n), regs, mem, Sm.Bir.Step.cont{r_dec, m_dec}),
  +e_call: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, r_dec, m_dec, Sm.Bir.Step.cont{r_call, m_call}),
  +hcond_nz: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r_call, 3n)))) == False{} : Bool},
  +e_enc: BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), r_call, m_call, Sm.Bir.Step.cont{r_enc, m_enc}),
  +hres_enc: {Sm.Sem.reg_get(r_enc, 3n) == p_res : Word(64n)},
  +hld0: {Sm.Sem.load32(m_enc, 0n) == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, out_ptr_w)) : Word(64n)},
  +hld4: {Sm.Sem.load32(m_enc, 4n) == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)))) : Word(64n)},
  +hslice: {BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), m_enc, Sm.Sem.addr32(out_ptr_w, 0)) == out : List<&2, Word(8n)>},
  dec_res: RcP.PostEncodeDecOk(~on_call, p_res, m_enc, out_ptr_w, out)
) -> RcP.EntryWrapperOutcome(~on_call, fn_idx, regs, mem, out):
  (+dv, (+m_fin, (hdec_call, (heq0, (heq4, heq_sl))))) = dec_res
  +r_fin = Sm.Sem.reg_set(r_enc, 6n, dv)
  +hcall_rt : {on_call(Em.Emit.fn.rt_dec(), [Sm.Sem.reg_get(r_enc, 3n)], m_enc) == Sm.Bir.Step.ret{dv, m_fin} : Sm.Bir.Step} =
    Equal.trans(Sm.Bir.Step, on_call(Em.Emit.fn.rt_dec(), [Sm.Sem.reg_get(r_enc, 3n)], m_enc),
      on_call(Em.Emit.fn.rt_dec(), [p_res], m_enc), Sm.Bir.Step.ret{dv, m_fin},
      Equal.cong(Word(64n), Sm.Bir.Step, w => on_call(Em.Emit.fn.rt_dec(), [w], m_enc), Sm.Sem.reg_get(r_enc, 3n), p_res, hres_enc), hdec_call)
  +e_rtdec = BSp.BSp.exec_to_call_ret(~on_call, Em.Emit.fn.rt_dec(), [Ir.Bir.Expr.get{3n}], 6n, r_enc, m_enc, dv, m_fin, hcall_rt)
  +s_else : Ir.Bir.Stmt = Ir.Bir.Stmt.seq{Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)}
  +s_if : Ir.Bir.Stmt = Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}, s_else}
  +s_ret : Ir.Bir.Stmt = Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
  +e_if = BSp.BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
    s_else, r_call, m_call, Sm.Bir.Step.cont{r_fin, m_fin}, hcond_nz,
    BSp.BSp.exec_to_seq(~on_call, Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n),
      r_call, m_call, r_enc, m_enc, Sm.Bir.Step.cont{r_fin, m_fin}, {==}, e_enc, e_rtdec))
  +e_all = BSp.BSp.exec_to_seq(~on_call, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n),
    Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, Ir.Bir.Stmt.seq{s_if, s_ret}},
    regs, mem, r_dec, m_dec, Sm.Bir.Step.ret{Word.zero(64n), m_fin}, {==}, e_dec,
    BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, Ir.Bir.Stmt.seq{s_if, s_ret},
      r_dec, m_dec, r_call, m_call, Sm.Bir.Step.ret{Word.zero(64n), m_fin}, {==}, e_call,
      BSp.BSp.exec_to_seq(~on_call, s_if, s_ret, r_call, m_call, r_fin, m_fin, Sm.Bir.Step.ret{Word.zero(64n), m_fin}, {==}, e_if,
        BSp.BSp.exec_to_ret(~on_call, Ir.Bir.Expr.const64{Word.zero(64n)}, r_fin, m_fin))))
  BSp.BSp.Or2.inl{(out_ptr_w, (m_fin, (e_all,
    (Equal.trans(Word(64n), Sm.Sem.load32(m_fin, 0n), Sm.Sem.load32(m_enc, 0n), Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, out_ptr_w)), heq0, hld0),
    (Equal.trans(Word(64n), Sm.Sem.load32(m_fin, 4n), Sm.Sem.load32(m_enc, 4n), Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out)))), heq4, hld4),
     Equal.trans(List<&2, Word(8n)>,
       BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), m_fin, Sm.Sem.addr32(out_ptr_w, 0)),
       BSp.BSp.slice_bytes(List.length(&2, Word(8n), out), m_enc, Sm.Sem.addr32(out_ptr_w, 0)), out, heq_sl, hslice))))))}

def RcP.entry_wrapper_sound.on_enc(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +fn_idx: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r_dec: List<&2, Word(64n)>, +m_dec: List<&2, Word(8n)>,
  +r_call: List<&2, Word(64n)>, +m_call: List<&2, Word(8n)>,
  +p_res: Word(64n), +out: List<&2, Word(8n)>,
  +e_dec: BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n), regs, mem, Sm.Bir.Step.cont{r_dec, m_dec}),
  +e_call: BSp.BSp.ExecTo(~on_call, Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, r_dec, m_dec, Sm.Bir.Step.cont{r_call, m_call}),
  +hres_call: {Sm.Sem.reg_get(r_call, 3n) == p_res : Word(64n)},
  +hcond_nz: {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r_call, 3n)))) == False{} : Bool},
  hdec_ok: @+out_ptr_w: Word(64n) -> @+m_enc: List<&2, Word(8n)> ->
           RcP.PostEncodeDecOk(~on_call, p_res, m_enc, out_ptr_w, out),
  enc_out: RcP.EncodeFastOutcome(~on_call, 3n, 4n, 5n, 6n, r_call, m_call, out)
) -> RcP.EntryWrapperOutcome(~on_call, fn_idx, regs, mem, out):
  match enc_out:
    case BSp.BSp.Or2.inr{(+mh, eh)}:
      +s_else : Ir.Bir.Stmt = Ir.Bir.Stmt.seq{Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)}
      +s_if : Ir.Bir.Stmt = Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}, s_else}
      +s_ret : Ir.Bir.Stmt = Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
      BSp.BSp.Or2.inr{(mh, BSp.BSp.exec_to_seq(~on_call, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n),
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, Ir.Bir.Stmt.seq{s_if, s_ret}},
        regs, mem, r_dec, m_dec, Sm.Bir.Step.halt{1, mh}, {==}, e_dec,
        BSp.BSp.exec_to_seq(~on_call, Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, Ir.Bir.Stmt.seq{s_if, s_ret},
          r_dec, m_dec, r_call, m_call, Sm.Bir.Step.halt{1, mh}, {==}, e_call,
          BSp.BSp.exec_to_seq_halt(~on_call, s_if, s_ret, r_call, m_call, 1, mh,
            BSp.BSp.exec_to_if_false(~on_call, Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}},
              s_else, r_call, m_call, Sm.Bir.Step.halt{1, mh}, hcond_nz,
              BSp.BSp.exec_to_seq_halt(~on_call, Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n), r_call, m_call, 1, mh, eh))))))}
    case BSp.BSp.Or2.inl{(+out_ptr_w, (+r_enc, (+m_enc, (e_enc, (_, (_, (hrag_enc, (hld0, (hld4, hslice)))))))))}:
      +len_w = BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))
      +hres_enc = Equal.trans(Word(64n), Sm.Sem.reg_get(r_enc, 3n),
        Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(r_call, 5n, len_w), 4n, out_ptr_w), 3n), p_res,
        BSp.BSp.regs_agree_below_get(r_enc, Sm.Sem.reg_set(Sm.Sem.reg_set(r_call, 5n, len_w), 4n, out_ptr_w), 6n, 3n, hrag_enc, {==}),
        Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(Sm.Sem.reg_set(r_call, 5n, len_w), 4n, out_ptr_w), 3n),
          Sm.Sem.reg_get(Sm.Sem.reg_set(r_call, 5n, len_w), 3n), p_res,
          Bp.BirP.reg_get_set_other(Sm.Sem.reg_set(r_call, 5n, len_w), 4n, 3n, out_ptr_w)({==}),
          Equal.trans(Word(64n), Sm.Sem.reg_get(Sm.Sem.reg_set(r_call, 5n, len_w), 3n), Sm.Sem.reg_get(r_call, 3n), p_res,
            Bp.BirP.reg_get_set_other(r_call, 5n, 3n, len_w)({==}), hres_call)))
      RcP.entry_wrapper_sound.on_dec(~on_call, fn_idx, regs, mem, r_dec, m_dec, r_call, m_call, r_enc, m_enc,
        p_res, out_ptr_w, out, e_dec, e_call, hcond_nz, e_enc, hres_enc, hld0, hld4, hslice, hdec_ok(out_ptr_w, m_enc))

def RcP.EncodeRangeFast(+hp2: Nat, +out: List<&2, Word(8n)>) -> Type:
  @+p: Word(64n) -> {Sd.Word.low(3n, 61n, p) == Word.zero(3n) : Word(3n)} ->
    {Nat.is_lt(hp2, 1n+Sm.Sem.addr32(p, 0)) == True{} : Bool} ->
    LP.LP.And2({Nat.is_lt(hp2, 1n+Sm.Sem.addr32(Word.add(64n, p, Lo.Lower.w64(8)), 0)) == True{} : Bool},
               BSp.BSp.WriteRangeOk(List.length(&2, Word(8n), out), Word.add(64n, p, Lo.Lower.w64(8)), Word.zero(64n), BSp.BSp.word64_of_nat(List.length(&2, Word(8n), out))))

def RcP.MainFastRes(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +fn_idx: U32,
  +p_arg: Word(64n), +m_dec: List<&2, Word(8n)>, +out: List<&2, Word(8n)>
) -> Type:
  Sigma<Word(64n), p_res =>
  Sigma<List<&2, Word(8n)>, m_call =>
  Sigma<Nat, hp2 =>
    Sigma<{on_call(fn_idx, [p_arg], m_dec) == Sm.Bir.Step.ret{p_res, m_call} : Sm.Bir.Step}, _ =>
    Sigma<{Nat.is_lt(RcP.PAGE0_END(), 1n+hp2) == True{} : Bool}, _ =>
    Sigma<RcP.WordDagOk<labs, m_call>, _ =>
    Sigma<RcP.ValRelBound(labs, m_call, p_res, Pg.Program.bytes(out), hp2), _ =>
    Sigma<BSp.BSp.EncodeFit(~on_call, m_call, hp2, out), _ =>
      RcP.EncodeRangeFast(hp2, out)>>>>>>>>

def RcP.entry_wrapper_sound.on_main(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +fn_idx: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +r_dec: List<&2, Word(64n)>, +m_dec: List<&2, Word(8n)>, +p_arg: Word(64n), +out: List<&2, Word(8n)>,
  +e_dec: BSp.BSp.ExecTo(~on_call, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n), regs, mem, Sm.Bir.Step.cont{r_dec, m_dec}),
  +harg_dec: {Sm.Sem.reg_get(r_dec, 2n) == p_arg : Word(64n)},
  main_ok: RcP.MainFastRes(~on_call, labs, fn_idx, p_arg, m_dec, out),
  hdec_ok: @+p_res: Word(64n) -> @+out_ptr_w: Word(64n) -> @+m_enc: List<&2, Word(8n)> ->
           RcP.PostEncodeDecOk(~on_call, p_res, m_enc, out_ptr_w, out)
) -> RcP.EntryWrapperOutcome(~on_call, fn_idx, regs, mem, out):
  match main_ok:
    case Tuple{+p_res, Tuple{+m_call, Tuple{+hp2, Tuple{hmain_call, Tuple{+hpage0_2, Tuple{+hdag2, Tuple{+hrel2, Tuple{hfit2, hwr2}}}}}}}}:
      +r_call = Sm.Sem.reg_set(r_dec, 3n, p_res)
      +hcall_main : {on_call(fn_idx, [Sm.Sem.reg_get(r_dec, 2n)], m_dec) == Sm.Bir.Step.ret{p_res, m_call} : Sm.Bir.Step} =
        Equal.trans(Sm.Bir.Step, on_call(fn_idx, [Sm.Sem.reg_get(r_dec, 2n)], m_dec),
          on_call(fn_idx, [p_arg], m_dec), Sm.Bir.Step.ret{p_res, m_call},
          Equal.cong(Word(64n), Sm.Bir.Step, w => on_call(fn_idx, [w], m_dec), Sm.Sem.reg_get(r_dec, 2n), p_arg, harg_dec), hmain_call)
      +e_call = BSp.BSp.exec_to_call_ret(~on_call, fn_idx, [Ir.Bir.Expr.get{2n}], 3n, r_dec, m_dec, p_res, m_call, hcall_main)
      +hres_call = Bp.BirP.reg_get_set_same(r_dec, 3n, p_res)
      +hp_nz = RcP.rc_val_rel_nonzero(labs, m_call, Pg.Program.bytes(out), p_res,
        RcP.val_rel_bound_to_rel(labs, m_call, Pg.Program.bytes(out), p_res, hp2, hrel2))
      +hcond_nz : {Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r_call, 3n)))) == False{} : Bool} =
        Equal.trans(Bool, Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, Sm.Sem.reg_get(r_call, 3n)))),
          Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, p_res))), False{},
          Equal.cong(Word(64n), Bool, w => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(Sd.Word.is_zero(64n, w))), Sm.Sem.reg_get(r_call, 3n), p_res, hres_call),
          Equal.cong(Bool, Bool, b => Sm.Sem.is_nonzero(Sm.Sem.w64_bool(b)), Sd.Word.is_zero(64n, p_res), False{}, hp_nz))
      +hrel_r3 : RcP.ValRelBound(labs, m_call, Sm.Sem.reg_get(r_call, 3n), Pg.Program.bytes(out), hp2) =
        (%Equal.sym(Word(64n), Sm.Sem.reg_get(r_call, 3n), p_res, hres_call) : RcP.ValRelBound(labs, m_call, _, Pg.Program.bytes(out), hp2); hrel2)
      RcP.entry_wrapper_sound.on_enc(~on_call, fn_idx, regs, mem, r_dec, m_dec, r_call, m_call, p_res, out,
        e_dec, e_call, hres_call, hcond_nz, hdec_ok(p_res),
        RcP.emit_encode_bytes_fast_sound(~on_call, labs, hlabs, 3n, 4n, 5n, 6n, out, hp2, r_call, m_call,
          {==}, {==}, {==}, {==}, {==}, {==}, hpage0_2, hdag2, hrel_r3, hfit2, hwr2))

def RcP.entry_wrapper_sound.on_decode(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +fn_idx: U32, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +inp: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +hp: Nat,
  main_spec:
    @+p_arg: Word(64n) -> @+m_dec: List<&2, Word(8n)> -> @+hp1: Nat ->
    RcP.WordDagOk<labs, m_dec> ->
    RcP.ValRelBound(labs, m_dec, p_arg, Pg.Program.bytes(inp), hp1) ->
    RcP.MainFastRes(~on_call, labs, fn_idx, p_arg, m_dec, out),
  hdec_ok: @+p_res: Word(64n) -> @+out_ptr_w: Word(64n) -> @+m_enc: List<&2, Word(8n)> ->
           RcP.PostEncodeDecOk(~on_call, p_res, m_enc, out_ptr_w, out),
  dec_out: RcP.DecodeFastOutcome(~on_call, labs, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n), 2n, 6n, regs, mem, inp, hp, 256n)
) -> RcP.EntryWrapperOutcome(~on_call, fn_idx, regs, mem, out):
  match dec_out:
    case BSp.BSp.Or2.inr{(+mh, eh)}:
      +s_else : Ir.Bir.Stmt = Ir.Bir.Stmt.seq{Rc.Rc.emit_encode_bytes_fast(3n, 4n, 5n, 6n), Rc.Rc.emit_dec(3n, 6n)}
      +s_if : Ir.Bir.Stmt = Ir.Bir.Stmt.if{Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{3n}}, Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}, s_else}
      +s_ret : Ir.Bir.Stmt = Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
      BSp.BSp.Or2.inr{(mh, BSp.BSp.exec_to_seq_halt(~on_call, Rc.Rc.emit_decode_bytes_fast(0n, 1n, 2n, 6n),
        Ir.Bir.Stmt.seq{Ir.Bir.Stmt.call{fn_idx, [Ir.Bir.Expr.get{2n}], 3n}, Ir.Bir.Stmt.seq{s_if, s_ret}}, regs, mem, 1, mh, eh))}
    case BSp.BSp.Or2.inl{(+p_arg, (+r_dec, (+m_dec, (+hp1, (e_dec, (harg_dec, (_, (_, (_, (hdag1, hrel1))))))))))}:
      RcP.entry_wrapper_sound.on_main(~on_call, labs, hlabs, fn_idx, regs, mem, r_dec, m_dec, p_arg, out,
        e_dec, harg_dec, main_spec(p_arg, m_dec, hp1, hdag1, hrel1), hdec_ok)

# Theorem 6.4b: Complete `Rc.entry_wrapper` Soundness (fast decode -> main -> fast encode -> rt_dec(res) -> ret 0, or clean OOM halt{1})!
def RcP.entry_wrapper_sound(
  ~on_call: U32 -> List<&2, Word(64n)> -> List<&2, Word(8n)> -> Sm.Bir.Step,
  ~alloc: @+m: List<&2, Word(8n)> -> @+w: U32 -> @+hp: Nat -> BSp.BSp.AllocStep(on_call(Em.Emit.fn.rt_alloc(), [Lo.Lower.w64(w)], m), m, w, hp),
  +labs: List<&2, Lo.NameEntry>, +hlabs: BSp.BSp.LabsHasCodec(labs),
  +fn_idx: U32, +len: Nat, +regs: List<&2, Word(64n)>, +mem: List<&2, Word(8n)>,
  +ptr_w: Word(64n), +len_w: Word(64n), +lo: Nat, +hp: Nat, +out: List<&2, Word(8n)>,
  +hpage0_ptr: {Nat.is_lt(RcP.PAGE0_END(), 1n+Sm.Sem.addr32(ptr_w, 0)) == True{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hslice_lo: {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), len), 1n+lo) == True{} : Bool},
  +hptr: {Sm.Sem.reg_get(regs, 0n) == ptr_w : Word(64n)},
  +hlen: {Sm.Sem.reg_get(regs, 1n) == len_w : Word(64n)},
  hrange: BSp.BSp.AddrRangeOk(len, ptr_w, len_w),
  hpre: BSp.BSp.Or2<RcP.WordDagOk<labs, mem>, {Sd.Word.is_zero(64n, Sm.Sem.load64(mem, 512n)) == True{} : Bool}>,
  main_spec:
    @+p_arg: Word(64n) -> @+m_dec: List<&2, Word(8n)> -> @+hp1: Nat ->
    RcP.WordDagOk<labs, m_dec> ->
    RcP.ValRelBound(labs, m_dec, p_arg, Pg.Program.bytes(BSp.BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0))), hp1) ->
    RcP.MainFastRes(~on_call, labs, fn_idx, p_arg, m_dec, out),
  hdec_ok: @+p_res: Word(64n) -> @+out_ptr_w: Word(64n) -> @+m_enc: List<&2, Word(8n)> ->
           RcP.PostEncodeDecOk(~on_call, p_res, m_enc, out_ptr_w, out)
) -> RcP.EntryWrapperOutcome(~on_call, fn_idx, regs, mem, out):
  RcP.entry_wrapper_sound.on_decode(~on_call, labs, hlabs, fn_idx, regs, mem,
    BSp.BSp.slice_bytes(len, mem, Sm.Sem.addr32(ptr_w, 0)), out, hp, main_spec, hdec_ok,
    RcP.emit_decode_bytes_fast_sound(~on_call, ~alloc, labs, hlabs, 0n, 1n, 2n, 6n, len, regs, mem,
      ptr_w, len_w, lo, hp, {==}, {==}, {==}, {==}, {==}, hpage0_ptr, hpage0_hp, hlo_hp, hslice_lo, hptr, hlen, hrange, hpre))

# Concrete `~on_call`/`~alloc` instantiation witness for BendTT model synthesis (ensures 0 `out of scope` warnings!)
def RcP.entry_wrapper_oom_witness(
  +fn_idx: U32, +ptr_w: Word(64n), +lo: Nat, +hp: Nat,
  +hpage0_ptr: {Nat.is_lt(RcP.PAGE0_END(), 1n+Sm.Sem.addr32(ptr_w, 0)) == True{} : Bool},
  +hpage0_hp: {Nat.is_lt(RcP.PAGE0_END(), 1n+hp) == True{} : Bool},
  +hlo_hp: {Nat.is_lt(lo, 1n+hp) == True{} : Bool},
  +hslice_lo: {Nat.is_lt(Nat.add(Sm.Sem.addr32(ptr_w, 0), 0n), 1n+lo) == True{} : Bool},
  main_spec:
    @+p_arg: Word(64n) -> @+m_dec: List<&2, Word(8n)> -> @+hp1: Nat ->
    RcP.WordDagOk<Lo.Lower.seed_labs(), m_dec> ->
    RcP.ValRelBound(Lo.Lower.seed_labs(), m_dec, p_arg, Pg.Program.bytes([]), hp1) ->
    RcP.MainFastRes(~BSp.BSp.oom_on_call, Lo.Lower.seed_labs(), fn_idx, p_arg, m_dec, []),
  hdec_ok: @+p_res: Word(64n) -> @+out_ptr_w: Word(64n) -> @+m_enc: List<&2, Word(8n)> ->
           RcP.PostEncodeDecOk(~BSp.BSp.oom_on_call, p_res, m_enc, out_ptr_w, [])
) -> RcP.EntryWrapperOutcome(~BSp.BSp.oom_on_call, fn_idx, [ptr_w, Word.zero(64n)], [], []):
  RcP.entry_wrapper_sound(~BSp.BSp.oom_on_call, ~BSp.BSp.oom_alloc,
    Lo.Lower.seed_labs(), BSp.BSp.seed_labs_has_codec(), fn_idx, 0n,
    [ptr_w, Word.zero(64n)], [], ptr_w, Word.zero(64n), lo, hp, [],
    hpage0_ptr, hpage0_hp, hlo_hp, hslice_lo, {==}, {==}, {==},
    BSp.BSp.Or2.inr{{==}}, main_spec, hdec_ok)

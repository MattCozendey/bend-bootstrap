# Link: X86 world, CallMemEq, StoreRel, DefInit, and FnWorld
# ==========================================================
#
# Provides:
# 1. CallMemTrace / CallMemEq: unified memory-modification trace for any function
#    execution (stack <= bound, data < 1MB, heap64, heap8) preserving CodeSame,
#    FnEntry, stack slots > bound, caller locals/stack/saved-regs.
# 2. StoreRel: correspondence between Ex.Wasm.Store and (Mc.Env, XM.Bytes), with
#    update lemmas for BelowEq, OverEq, global.set, store/store8/flat_store, grow.
# 3. InitMask / LocalsMatch / DefInit: uninitialized local safety for Em.Fun.put
#    and Export.{alloc, run, save, load} + Filler.
# 4. DepthOk & FnWorld: Ob.Code.depth bounds (peak + Sets <= ps < 2^31 -> SpillsFit)
#    and full function-table / CodeSpan / Mv.Fn.valid / DefInit world for Sl.Slots.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../Wasm/shared/exec.bend as Ex
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/exec.bend as XE
import ../../../X86/shared/elf.bend as XEl
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/fixed.bend as Fx
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/items.bend as It
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/typed.bend as T
import ../../shared/wasm/modvalid.bend as Mv
import ../../shared/wasm/inst.bend as InW
import ../../shared/x86/word.bend as X
import ./nums.bend as Nu
import ./low.bend as Lo
import ./adds.bend as Ad
import ./slots.bend as Sl
import ./laid_bytes.bend as Lb
import ./object.bend as Oj
import ./valid.bend as Va
import ./x86_emit.bend as Xe
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc
import ./x86_op.bend as Op
import ./x86_instr.bend as In
import ./x86_ctrl.bend as Ct
import ./x86_call.bend as Ca

def Bs() -> Data:
  List<&2, Word(8n)>

# ---------------------------------------------------------------------------
# 1. CallMemTrace & CallMemEq
# ---------------------------------------------------------------------------
# Tracks every memory write performed by a function or callee:
#   - stack  : aligned-8 stack write at addr <= bound (Hi >= 28672)
#   - data   : aligned-8 data write at H.W64(256, off) with off < 1048576
#              (covers globals 0..56, page counts 64..72, and overflow args 128..1MB)
#   - heap64 : 64-bit write in Heap (512) or Flat (514) with carry(lo, 7) == False
#   - heap8  : 8-bit write in Heap (512)

type CallMemTrace<-x0: XM.Bytes, -bound: Word(64n)> is Data:
  CallMemTrace.refl{}
  CallMemTrace.stack{addr: Word(64n), w: Word(64n),
    ha: St.Aligned8(addr), hr: Iv.StackRange(addr),
    hle: {XW.U64.le_u(addr, bound) == True{} : Bool},
    prev: CallMemTrace<x0, bound>}
  CallMemTrace.data{off: U32, w: Word(64n),
    ha: St.Aligned8(H.W64(256, off)),
    hlt: {U32.is_lt(off, 1048576) == True{} : Bool},
    hne: {Bool.or(U32.is_lt(off, 80), U32.is_ge(off, 128)) == True{} : Bool},
    prev: CallMemTrace<x0, bound>}
  CallMemTrace.heap64{is_flat: Bool, lo: U32, w: Word(64n),
    hnc7: {H.carry(lo, 7) == False{} : Bool},
    prev: CallMemTrace<x0, bound>}
  CallMemTrace.heap8{lo: U32, b: Word(8n),
    prev: CallMemTrace<x0, bound>}

def CallMemTrace.m(+x0: XM.Bytes, -bound: Word(64n), t: CallMemTrace<x0, bound>) -> XM.Bytes:
  match t:
    case CallMemTrace.refl{}: x0
    case CallMemTrace.stack{addr, w, _, _, _, prev}:
      St.Bytes.store64(CallMemTrace.m(x0, bound, prev), addr, w)
    case CallMemTrace.data{off, w, _, _, _, prev}:
      St.Bytes.store64(CallMemTrace.m(x0, bound, prev), H.W64(256, off), w)
    case CallMemTrace.heap64{is_flat, lo, w, _, prev}:
      St.Bytes.store64(CallMemTrace.m(x0, bound, prev), H.W64(Bool.pick(U32, is_flat, 514, 512), lo), w)
    case CallMemTrace.heap8{lo, b, prev}:
      XM.Bytes.set(CallMemTrace.m(x0, bound, prev), H.W64(512, lo), b)

def CallMemEq(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n)) -> Data:
  Sigma<&2, &2, CallMemTrace<x0, bound>, t => {CallMemTrace.m(x0, bound, t) == x1 : XM.Bytes}>

def call_mem.refl(+x0: XM.Bytes, +bound: Word(64n)) -> CallMemEq(x0, x0, bound):
  (CallMemTrace.refl{}, {==})

def call_mem.stack(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n), +addr: Word(64n), +w: Word(64n),
  hc: CallMemEq(x0, x1, bound), ha: St.Aligned8(addr), hr: Iv.StackRange(addr),
  hle: {XW.U64.le_u(addr, bound) == True{} : Bool}) ->
  CallMemEq(x0, St.Bytes.store64(x1, addr, w), bound):
  (t, e) = hc
  (CallMemTrace.stack{addr, w, ha, hr, hle, t},
   Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, addr, w), CallMemTrace.m(x0, bound, t), x1, e))

def call_mem.data(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n), +off: U32, +w: Word(64n),
  hc: CallMemEq(x0, x1, bound), ha: St.Aligned8(H.W64(256, off)),
  hlt: {U32.is_lt(off, 1048576) == True{} : Bool},
  hne: {Bool.or(U32.is_lt(off, 80), U32.is_ge(off, 128)) == True{} : Bool}) ->
  CallMemEq(x0, St.Bytes.store64(x1, H.W64(256, off), w), bound):
  (t, e) = hc
  (CallMemTrace.data{off, w, ha, hlt, hne, t},
   Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, H.W64(256, off), w), CallMemTrace.m(x0, bound, t), x1, e))

def call_mem.heap64(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n), +is_flat: Bool, +lo: U32, +w: Word(64n),
  hc: CallMemEq(x0, x1, bound), hnc7: {H.carry(lo, 7) == False{} : Bool}) ->
  CallMemEq(x0, St.Bytes.store64(x1, H.W64(Bool.pick(U32, is_flat, 514, 512), lo), w), bound):
  (t, e) = hc
  (CallMemTrace.heap64{is_flat, lo, w, hnc7, t},
   Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, H.W64(Bool.pick(U32, is_flat, 514, 512), lo), w), CallMemTrace.m(x0, bound, t), x1, e))

def call_mem.heap8(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n), +lo: U32, +b: Word(8n),
  hc: CallMemEq(x0, x1, bound)) ->
  CallMemEq(x0, XM.Bytes.set(x1, H.W64(512, lo), b), bound):
  (t, e) = hc
  (CallMemTrace.heap8{lo, b, t},
   Equal.cong(XM.Bytes, XM.Bytes, z => XM.Bytes.set(z, H.W64(512, lo), b), CallMemTrace.m(x0, bound, t), x1, e))

# Transitivity
def call_mem.trans.go(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n),
  hc1: CallMemEq(x0, x1, bound), t2: CallMemTrace<x1, bound>) ->
  CallMemEq(x0, CallMemTrace.m(x1, bound, t2), bound):
  match t2:
    case CallMemTrace.refl{}: hc1
    case CallMemTrace.stack{+addr, +w, ha, hr, hle, +prev}:
      call_mem.stack(x0, CallMemTrace.m(x1, bound, prev), bound, addr, w, call_mem.trans.go(x0, x1, bound, hc1, prev), ha, hr, hle)
    case CallMemTrace.data{+off, +w, ha, hlt, hne, +prev}:
      call_mem.data(x0, CallMemTrace.m(x1, bound, prev), bound, off, w, call_mem.trans.go(x0, x1, bound, hc1, prev), ha, hlt, hne)
    case CallMemTrace.heap64{+is_flat, +lo, +w, hnc7, +prev}:
      call_mem.heap64(x0, CallMemTrace.m(x1, bound, prev), bound, is_flat, lo, w, call_mem.trans.go(x0, x1, bound, hc1, prev), hnc7)
    case CallMemTrace.heap8{+lo, +b, +prev}:
      call_mem.heap8(x0, CallMemTrace.m(x1, bound, prev), bound, lo, b, call_mem.trans.go(x0, x1, bound, hc1, prev))

def call_mem.trans(+x0: XM.Bytes, +x1: XM.Bytes, +x2: XM.Bytes, +bound: Word(64n),
  hc1: CallMemEq(x0, x1, bound), hc2: CallMemEq(x1, x2, bound)) -> CallMemEq(x0, x2, bound):
  (+t2, e2) = hc2
  %e2 : CallMemEq(x0, _, bound)
  call_mem.trans.go(x0, x1, bound, hc1, t2)

# Widening bound (b1 <= b2)
def call_mem.widen.go(+x0: XM.Bytes, +b1: Word(64n), +b2: Word(64n),
  +h12: {XW.U64.le_u(b1, b2) == True{} : Bool}, t: CallMemTrace<x0, b1>) ->
  CallMemEq(x0, CallMemTrace.m(x0, b1, t), b2):
  match t:
    case CallMemTrace.refl{}: call_mem.refl(x0, b2)
    case CallMemTrace.stack{+addr, +w, ha, hr, hle, +prev}:
      call_mem.stack(x0, CallMemTrace.m(x0, b1, prev), b2, addr, w,
        call_mem.widen.go(x0, b1, b2, h12, prev), ha, hr, Iv.cmp.trans.le(64n, addr, b1, b2, hle, h12))
    case CallMemTrace.data{+off, +w, ha, hlt, hne, +prev}:
      call_mem.data(x0, CallMemTrace.m(x0, b1, prev), b2, off, w, call_mem.widen.go(x0, b1, b2, h12, prev), ha, hlt, hne)
    case CallMemTrace.heap64{+is_flat, +lo, +w, hnc7, +prev}:
      call_mem.heap64(x0, CallMemTrace.m(x0, b1, prev), b2, is_flat, lo, w, call_mem.widen.go(x0, b1, b2, h12, prev), hnc7)
    case CallMemTrace.heap8{+lo, +b, +prev}:
      call_mem.heap8(x0, CallMemTrace.m(x0, b1, prev), b2, lo, b, call_mem.widen.go(x0, b1, b2, h12, prev))

def call_mem.widen(+x0: XM.Bytes, +x1: XM.Bytes, +b1: Word(64n), +b2: Word(64n),
  +h12: {XW.U64.le_u(b1, b2) == True{} : Bool}, hc: CallMemEq(x0, x1, b1)) -> CallMemEq(x0, x1, b2):
  (+t, e) = hc
  %e : CallMemEq(x0, _, b2)
  call_mem.widen.go(x0, b1, b2, h12, t)

# Embeddings from BelowEq, OverEq, global store, Grow.bytes_next, GrowBytesRel
def call_mem.of_below.go(+x0: XM.Bytes, +bound: Word(64n), t: Op.BelowTrace<x0, bound>) ->
  CallMemEq(x0, Op.BelowTrace.m(x0, bound, t), bound):
  match t:
    case Op.BelowTrace.refl{}: call_mem.refl(x0, bound)
    case Op.BelowTrace.store{+addr, +w, ha, hr, hle, +prev}:
      call_mem.stack(x0, Op.BelowTrace.m(x0, bound, prev), bound, addr, w, call_mem.of_below.go(x0, bound, prev), ha, hr, hle)

def call_mem.of_below(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n), hb: Op.BelowEq(x0, x1, bound)) ->
  CallMemEq(x0, x1, bound):
  (+t, e) = hb
  %e : CallMemEq(x0, _, bound)
  call_mem.of_below.go(x0, bound, t)

def bool.or_true_r(a: Bool, b: Bool, hb: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: hb

def call_mem.of_over.go(+x0: XM.Bytes, +bound: Word(64n), t: Ca.OverTrace<x0>) ->
  CallMemEq(x0, Ca.OverTrace.m(x0, t), bound):
  match t:
    case Ca.OverTrace.refl{}: call_mem.refl(x0, bound)
    case Ca.OverTrace.store{+off, +w, hal, hge, hlt, +prev}:
      call_mem.data(x0, Ca.OverTrace.m(x0, prev), bound, off, w, call_mem.of_over.go(x0, bound, prev), hal, hlt,
        bool.or_true_r(U32.is_lt(off, 80), U32.is_ge(off, 128), hge))

def call_mem.of_over(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n), ho: Ca.OverEq(x0, x1)) ->
  CallMemEq(x0, x1, bound):
  (+t, e) = ho
  %e : CallMemEq(x0, _, bound)
  call_mem.of_over.go(x0, bound, t)

def call_mem.of_glob(+x0: XM.Bytes, +bound: Word(64n), +i: U32, +w: Word(64n),
  +hi: {U32.is_lt(i, 8) == True{} : Bool}) ->
  CallMemEq(x0, St.Bytes.store64(x0, H.W64(256, U32.shln(i, 3n)), w), bound):
  +ha = In.data.slot.aligned8(i, hi)
  +hlt: {U32.is_lt(U32.shln(i, 3n), 1048576) == True{} : Bool} =
    In.u32.lt8.elim(x => {U32.is_lt(U32.shln(x, 3n), 1048576) == True{} : Bool}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  +hne: {Bool.or(U32.is_lt(U32.shln(i, 3n), 80), U32.is_ge(U32.shln(i, 3n), 128)) == True{} : Bool} =
    In.u32.lt8.elim(x => {Bool.or(U32.is_lt(U32.shln(x, 3n), 80), U32.is_ge(U32.shln(x, 3n), 128)) == True{} : Bool}, i, hi, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  call_mem.data(x0, x0, bound, U32.shln(i, 3n), w, call_mem.refl(x0, bound), ha, hlt, hne)

def grow_off_al8(is_flat: Bool) -> St.Aligned8(H.W64(256, Bool.pick(U32, is_flat, 72, 64))):
  match is_flat:
    case False{}: ({==}, ({==}, {==}))
    case True{}: ({==}, ({==}, {==}))

def grow_off_ne_ro(is_flat: Bool) ->
  {Bool.or(U32.is_lt(Bool.pick(U32, is_flat, 72, 64), 80), U32.is_ge(Bool.pick(U32, is_flat, 72, 64), 128)) == True{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def call_mem.of_grow_bytes.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +xb: XM.Bytes, +p: U32, +d: U32, +bound: Word(64n),
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool}) ->
  CallMemEq(xb, Ct.Grow.bytes_next(is_flat, e, xb, p, d), bound):
  match gr:
    case True{}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        CallMemEq(xb, Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), xb), bound)
      call_mem.data(xb, xb, bound, Bool.pick(U32, is_flat, 72, 64), H.W64(0, U32.add(p, d)),
        call_mem.refl(xb, bound), grow_off_al8(is_flat), Ct.grow_off_lt_1m(is_flat), grow_off_ne_ro(is_flat))
    case False{}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        CallMemEq(xb, Bool.pick(XM.Bytes, _, St.Bytes.store64(xb, H.W64(256, Bool.pick(U32, is_flat, 72, 64)), H.W64(0, U32.add(p, d))), xb), bound)
      call_mem.refl(xb, bound)

def call_mem.of_grow_rel(+is_flat: Bool, +e: Mc.Env, +xb0: XM.Bytes, +xb_end: XM.Bytes, +p: U32, +d: U32, +bound: Word(64n),
  hr: Ct.GrowBytesRel(is_flat, e, xb0, xb_end, p, d, bound)) ->
  CallMemEq(xb0, xb_end, bound):
  (+xb_p, (hb1, hb2)) = hr
  +xb2 = Ct.Grow.bytes_next(is_flat, e, xb_p, p, d)
  call_mem.trans(xb0, xb2, xb_end, bound,
    call_mem.trans(xb0, xb_p, xb2, bound,
      call_mem.of_below(xb0, xb_p, bound, hb1),
      call_mem.of_grow_bytes.if(Ct.Grow.granted(e, p, d), is_flat, e, xb_p, p, d, bound, {==})),
    call_mem.of_below(xb2, xb_end, bound, hb2))

# Preservation lemmas for CallMemEq
def heap_hb_ne_0(is_flat: Bool) -> {U32.is_eq(Bool.pick(U32, is_flat, 514, 512), 0) == False{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def heap_hb_ne_256(is_flat: Bool) -> {U32.is_eq(Bool.pick(U32, is_flat, 514, 512), 256) == False{} : Bool}:
  match is_flat:
    case False{}: {==}
    case True{}: {==}

def heap_hb_ne_stack(is_flat: Bool, +c: Word(64n), hge: {U32.is_ge(St.Hi(c), 28672) == True{} : Bool}) ->
  {U32.is_eq(Bool.pick(U32, is_flat, 514, 512), St.Hi(c)) == False{} : Bool}:
  match is_flat:
    case False{}:
      Op.u32.lt.ne(512, St.Hi(c), Op.u32.lt_le_lt(512, 28672, St.Hi(c), {==}, Op.u32.ge.to_le(St.Hi(c), 28672, hge)))
    case True{}:
      Op.u32.lt.ne(514, St.Hi(c), Op.u32.lt_le_lt(514, 28672, St.Hi(c), {==}, Op.u32.ge.to_le(St.Hi(c), 28672, hge)))

def call_mem.code_same.go(+x0: XM.Bytes, +m0: XM.Bytes, +bound: Word(64n),
  cs: St.CodeSame(x0, m0), t: CallMemTrace<x0, bound>) -> St.CodeSame(CallMemTrace.m(x0, bound, t), m0):
  match t:
    case CallMemTrace.refl{}: cs
    case CallMemTrace.stack{+addr, +w, ha, hr, _, +prev}:
      Iv.code_same.store64.aligned(CallMemTrace.m(x0, bound, prev), m0, addr, w,
        call_mem.code_same.go(x0, m0, bound, cs, prev), ha,
        Op.stack_hi.ne_lt28672(addr, 0, hr, {==}))
    case CallMemTrace.data{+off, +w, ha, _, _, +prev}:
      Iv.code_same.store64.aligned(CallMemTrace.m(x0, bound, prev), m0, H.W64(256, off), w,
        call_mem.code_same.go(x0, m0, bound, cs, prev), ha,
        (%Equal.sym(U32, St.Hi(H.W64(256, off)), 256, H.hi.of(256, off)) : {U32.is_eq(_, 0) == False{} : Bool}; {==}))
    case CallMemTrace.heap64{+is_flat, +lo, +w, hnc7, +prev}:
      Iv.code_same.store64.no_carry(CallMemTrace.m(x0, bound, prev), m0, Bool.pick(U32, is_flat, 514, 512), lo, w,
        call_mem.code_same.go(x0, m0, bound, cs, prev), hnc7, heap_hb_ne_0(is_flat))
    case CallMemTrace.heap8{+lo, +b, +prev}:
      St.code_same.set(CallMemTrace.m(x0, bound, prev), m0, H.W64(512, lo), b,
        call_mem.code_same.go(x0, m0, bound, cs, prev),
        (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, H.hi.of(512, lo)) : {U32.is_eq(_, 0) == False{} : Bool}; {==}))

def call_mem.code_same(+x0: XM.Bytes, +x1: XM.Bytes, +m0: XM.Bytes, +bound: Word(64n),
  cs: St.CodeSame(x0, m0), hc: CallMemEq(x0, x1, bound)) -> St.CodeSame(x1, m0):
  (+t, e) = hc
  %e : St.CodeSame(_, m0)
  call_mem.code_same.go(x0, m0, bound, cs, t)

def call_mem.load64_fntab.go(+x0: XM.Bytes, +bound: Word(64n), +a: U32,
  +ha_al: St.Aligned8(H.W64(256, a)), +hge: {U32.is_ge(a, 1048576) == True{} : Bool},
  t: CallMemTrace<x0, bound>) ->
  {St.Bytes.load64(CallMemTrace.m(x0, bound, t), H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}:
  match t:
    case CallMemTrace.refl{}: {==}
    case CallMemTrace.stack{+addr, +w, ha, hr, _, +prev}:
      +hne_hi: {U32.is_eq(St.Hi(addr), St.Hi(H.W64(256, a))) == False{} : Bool} =
        (%Equal.sym(U32, St.Hi(H.W64(256, a)), 256, H.hi.of(256, a)) : {U32.is_eq(St.Hi(addr), _) == False{} : Bool};
         Op.stack_hi.ne_lt28672(addr, 256, hr, {==}))
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(CallMemTrace.m(x0, bound, prev), addr, w), H.W64(256, a)),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), H.W64(256, a)),
        St.Bytes.load64(x0, H.W64(256, a)),
        Iv.load64.store64.hi_ne(CallMemTrace.m(x0, bound, prev), addr, H.W64(256, a), w, ha, ha_al, hne_hi),
        call_mem.load64_fntab.go(x0, bound, a, ha_al, hge, prev))
    case CallMemTrace.data{+off, +w, ha, hlt, _, +prev}:
      +hlt_a: {U32.is_lt(off, a) == True{} : Bool} =
        Op.u32.lt_le_lt(off, 1048576, a, hlt, Op.u32.ge.to_le(a, 1048576, hge))
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(CallMemTrace.m(x0, bound, prev), H.W64(256, off), w), H.W64(256, a)),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), H.W64(256, a)),
        St.Bytes.load64(x0, H.W64(256, a)),
        St.load64.store64.ne_aligned(CallMemTrace.m(x0, bound, prev), H.W64(256, off), H.W64(256, a), w, ha, ha_al,
          Ca.over.u64_ne_of_lt(off, a, hlt_a)),
        call_mem.load64_fntab.go(x0, bound, a, ha_al, hge, prev))
    case CallMemTrace.heap64{+is_flat, +lo, +w, hnc7, +prev}:
      +hne_hi: {U32.is_eq(Bool.pick(U32, is_flat, 514, 512), St.Hi(H.W64(256, a))) == False{} : Bool} =
        (%Equal.sym(U32, St.Hi(H.W64(256, a)), 256, H.hi.of(256, a)) : {U32.is_eq(Bool.pick(U32, is_flat, 514, 512), _) == False{} : Bool};
         heap_hb_ne_256(is_flat))
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(CallMemTrace.m(x0, bound, prev), H.W64(Bool.pick(U32, is_flat, 514, 512), lo), w), H.W64(256, a)),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), H.W64(256, a)),
        St.Bytes.load64(x0, H.W64(256, a)),
        Iv.load64.store64.no_carry_hi_ne(CallMemTrace.m(x0, bound, prev), Bool.pick(U32, is_flat, 514, 512), lo, H.W64(256, a), w, hnc7, ha_al, hne_hi),
        call_mem.load64_fntab.go(x0, bound, a, ha_al, hge, prev))
    case CallMemTrace.heap8{+lo, +b, +prev}:
      +hne_hi: {U32.is_eq(St.Hi(H.W64(512, lo)), St.Hi(H.W64(256, a))) == False{} : Bool} =
        (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, H.hi.of(512, lo)) : {U32.is_eq(_, St.Hi(H.W64(256, a))) == False{} : Bool};
         %Equal.sym(U32, St.Hi(H.W64(256, a)), 256, H.hi.of(256, a)) : {U32.is_eq(512, _) == False{} : Bool}; {==})
      Equal.trans(Word(64n),
        St.Bytes.load64(XM.Bytes.set(CallMemTrace.m(x0, bound, prev), H.W64(512, lo), b), H.W64(256, a)),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), H.W64(256, a)),
        St.Bytes.load64(x0, H.W64(256, a)),
        In.load64.set.hi_ne(CallMemTrace.m(x0, bound, prev), H.W64(512, lo), H.W64(256, a), b, ha_al, hne_hi),
        call_mem.load64_fntab.go(x0, bound, a, ha_al, hge, prev))

def u64.eq.sym.go(b: Bool, +x: Word(64n), +y: Word(64n),
  e: {XW.U64.eq(y, x) == b : Bool}, h: {XW.U64.eq(x, y) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      +exy: {x == y : Word(64n)} = Equal.sym(Word(64n), y, x, X.u64.eq.sound(y, x, e))
      +ht: {XW.U64.eq(x, y) == True{} : Bool} = (%exy : {XW.U64.eq(x, _) == True{} : Bool}; X.u64.eq.refl(x))
      Equal.trans(Bool, True{}, XW.U64.eq(x, y), False{}, Equal.sym(Bool, XW.U64.eq(x, y), True{}, ht), h)

def u64.eq.sym_false(+x: Word(64n), +y: Word(64n), h: {XW.U64.eq(x, y) == False{} : Bool}) -> {XW.U64.eq(y, x) == False{} : Bool}:
  u64.eq.sym.go(XW.U64.eq(y, x), x, y, {==}, h)

def ro_ne_u64.if(lt80: Bool, +off: U32, +a: U32,
  elt: {U32.is_lt(off, 80) == lt80 : Bool},
  hne: {Bool.or(U32.is_lt(off, 80), U32.is_ge(off, 128)) == True{} : Bool},
  hge80: {U32.is_ge(a, 80) == True{} : Bool}, hlt128: {U32.is_lt(a, 128) == True{} : Bool}) ->
  {XW.U64.eq(H.W64(256, off), H.W64(256, a)) == False{} : Bool}:
  match lt80:
    case True{}:
      Ca.over.u64_ne_of_lt(off, a, Op.u32.lt_le_lt(off, 80, a, elt, Op.u32.ge.to_le(a, 80, hge80)))
    case False{}:
      +hge128: {U32.is_ge(off, 128) == True{} : Bool} = (%elt : {Bool.or(_, U32.is_ge(off, 128)) == True{} : Bool}; hne)
      +hlt_a: {U32.is_lt(a, off) == True{} : Bool} = Op.u32.lt_le_lt(a, 128, off, hlt128, Op.u32.ge.to_le(off, 128, hge128))
      u64.eq.sym_false(H.W64(256, a), H.W64(256, off), Ca.over.u64_ne_of_lt(a, off, hlt_a))

def call_mem.load64_ro_data.go(+x0: XM.Bytes, +bound: Word(64n), +a: U32,
  +ha_al: St.Aligned8(H.W64(256, a)), +hge80: {U32.is_ge(a, 80) == True{} : Bool}, +hlt128: {U32.is_lt(a, 128) == True{} : Bool},
  t: CallMemTrace<x0, bound>) ->
  {St.Bytes.load64(CallMemTrace.m(x0, bound, t), H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}:
  match t:
    case CallMemTrace.refl{}: {==}
    case CallMemTrace.stack{+addr, +w, ha, hr, _, +prev}:
      +hne_hi: {U32.is_eq(St.Hi(addr), St.Hi(H.W64(256, a))) == False{} : Bool} =
        (%Equal.sym(U32, St.Hi(H.W64(256, a)), 256, H.hi.of(256, a)) : {U32.is_eq(St.Hi(addr), _) == False{} : Bool};
         Op.stack_hi.ne_lt28672(addr, 256, hr, {==}))
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(CallMemTrace.m(x0, bound, prev), addr, w), H.W64(256, a)),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), H.W64(256, a)),
        St.Bytes.load64(x0, H.W64(256, a)),
        Iv.load64.store64.hi_ne(CallMemTrace.m(x0, bound, prev), addr, H.W64(256, a), w, ha, ha_al, hne_hi),
        call_mem.load64_ro_data.go(x0, bound, a, ha_al, hge80, hlt128, prev))
    case CallMemTrace.data{+off, +w, ha, _, hne, +prev}:
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(CallMemTrace.m(x0, bound, prev), H.W64(256, off), w), H.W64(256, a)),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), H.W64(256, a)),
        St.Bytes.load64(x0, H.W64(256, a)),
        St.load64.store64.ne_aligned(CallMemTrace.m(x0, bound, prev), H.W64(256, off), H.W64(256, a), w, ha, ha_al,
          ro_ne_u64.if(U32.is_lt(off, 80), off, a, {==}, hne, hge80, hlt128)),
        call_mem.load64_ro_data.go(x0, bound, a, ha_al, hge80, hlt128, prev))
    case CallMemTrace.heap64{+is_flat, +lo, +w, hnc7, +prev}:
      +hne_hi: {U32.is_eq(Bool.pick(U32, is_flat, 514, 512), St.Hi(H.W64(256, a))) == False{} : Bool} =
        (%Equal.sym(U32, St.Hi(H.W64(256, a)), 256, H.hi.of(256, a)) : {U32.is_eq(Bool.pick(U32, is_flat, 514, 512), _) == False{} : Bool};
         heap_hb_ne_256(is_flat))
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(CallMemTrace.m(x0, bound, prev), H.W64(Bool.pick(U32, is_flat, 514, 512), lo), w), H.W64(256, a)),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), H.W64(256, a)),
        St.Bytes.load64(x0, H.W64(256, a)),
        Iv.load64.store64.no_carry_hi_ne(CallMemTrace.m(x0, bound, prev), Bool.pick(U32, is_flat, 514, 512), lo, H.W64(256, a), w, hnc7, ha_al, hne_hi),
        call_mem.load64_ro_data.go(x0, bound, a, ha_al, hge80, hlt128, prev))
    case CallMemTrace.heap8{+lo, +b, +prev}:
      +hne_hi: {U32.is_eq(St.Hi(H.W64(512, lo)), St.Hi(H.W64(256, a))) == False{} : Bool} =
        (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, H.hi.of(512, lo)) : {U32.is_eq(_, St.Hi(H.W64(256, a))) == False{} : Bool};
         %Equal.sym(U32, St.Hi(H.W64(256, a)), 256, H.hi.of(256, a)) : {U32.is_eq(512, _) == False{} : Bool}; {==})
      Equal.trans(Word(64n),
        St.Bytes.load64(XM.Bytes.set(CallMemTrace.m(x0, bound, prev), H.W64(512, lo), b), H.W64(256, a)),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), H.W64(256, a)),
        St.Bytes.load64(x0, H.W64(256, a)),
        In.load64.set.hi_ne(CallMemTrace.m(x0, bound, prev), H.W64(512, lo), H.W64(256, a), b, ha_al, hne_hi),
        call_mem.load64_ro_data.go(x0, bound, a, ha_al, hge80, hlt128, prev))

def call_mem.load64_ro_data(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n), +a: U32,
  +ha_al: St.Aligned8(H.W64(256, a)), +hge80: {U32.is_ge(a, 80) == True{} : Bool}, +hlt128: {U32.is_lt(a, 128) == True{} : Bool},
  hc: CallMemEq(x0, x1, bound)) ->
  {St.Bytes.load64(x1, H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}:
  (+t, e) = hc
  %e : {St.Bytes.load64(_, H.W64(256, a)) == St.Bytes.load64(x0, H.W64(256, a)) : Word(64n)}
  call_mem.load64_ro_data.go(x0, bound, a, ha_al, hge80, hlt128, t)

def call_mem.fn_entry(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n),
  +i: U32, +va: Word(64n), +ar: U32,
  +hge1: {U32.is_ge(U32.add(1048576, U32.shln(i, 4n)), 1048576) == True{} : Bool},
  +hge2: {U32.is_ge(U32.add(1048576, U32.add(U32.shln(i, 4n), 8)), 1048576) == True{} : Bool},
  hf: Iv.FnEntry(x0, i, va, ar), hc: CallMemEq(x0, x1, bound)) -> Iv.FnEntry(x1, i, va, ar):
  (e_va, e_ar) = hf
  (+t, e) = hc
  +off = U32.shln(i, 4n)
  +a1 = U32.add(1048576, off)
  +a2 = U32.add(1048576, U32.add(off, 8))
  +ha1 = Op.u32.aligned8.add(1048576, off, ({==}, ({==}, {==})), Op.u32.aligned8.shl4(i))
  +ha2 = Op.u32.aligned8.add(1048576, U32.add(off, 8), ({==}, ({==}, {==})),
           Op.u32.aligned8.add(off, 8, Op.u32.aligned8.shl4(i), ({==}, ({==}, {==}))))
  %e : Iv.FnEntry(_, i, va, ar)
  (Equal.trans(Word(64n), St.Bytes.load64(CallMemTrace.m(x0, bound, t), H.W64(256, a1)), St.Bytes.load64(x0, H.W64(256, a1)), va,
     call_mem.load64_fntab.go(x0, bound, a1, ha1, hge1, t), e_va),
   Equal.trans(Word(64n), St.Bytes.load64(CallMemTrace.m(x0, bound, t), H.W64(256, a2)), St.Bytes.load64(x0, H.W64(256, a2)), H.W64(0, ar),
     call_mem.load64_fntab.go(x0, bound, a2, ha2, hge2, t), e_ar))

# Stack load64 above bound (a > bound, Hi(a) >= 28672)
def call_mem.load64_gt.go(+x0: XM.Bytes, +bound: Word(64n), +c: Word(64n),
  +hc_al: St.Aligned8(c), +hhi: {U32.is_ge(St.Hi(c), 28672) == True{} : Bool},
  +hgt: {XW.U64.lt_u(bound, c) == True{} : Bool}, t: CallMemTrace<x0, bound>) ->
  {St.Bytes.load64(CallMemTrace.m(x0, bound, t), c) == St.Bytes.load64(x0, c) : Word(64n)}:
  match t:
    case CallMemTrace.refl{}: {==}
    case CallMemTrace.stack{+addr, +w, ha, _, hle, +prev}:
      +hlt = XMm.cmp.trans.le_lt(64n, addr, bound, c, hle, hgt)
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(CallMemTrace.m(x0, bound, prev), addr, w), c),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), c),
        St.Bytes.load64(x0, c),
        St.load64.store64.ne_aligned(CallMemTrace.m(x0, bound, prev), addr, c, w, ha, hc_al, Op.u64.lt.ne_false(addr, c, hlt)),
        call_mem.load64_gt.go(x0, bound, c, hc_al, hhi, hgt, prev))
    case CallMemTrace.data{+off, +w, ha, _, _, +prev}:
      +hne_hi: {U32.is_eq(St.Hi(H.W64(256, off)), St.Hi(c)) == False{} : Bool} =
        (%Equal.sym(U32, St.Hi(H.W64(256, off)), 256, H.hi.of(256, off)) : {U32.is_eq(_, St.Hi(c)) == False{} : Bool};
         Op.u32.lt.ne(256, St.Hi(c), Op.u32.lt_le_lt(256, 28672, St.Hi(c), {==}, Op.u32.ge.to_le(St.Hi(c), 28672, hhi))))
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(CallMemTrace.m(x0, bound, prev), H.W64(256, off), w), c),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), c),
        St.Bytes.load64(x0, c),
        Iv.load64.store64.hi_ne(CallMemTrace.m(x0, bound, prev), H.W64(256, off), c, w, ha, hc_al, hne_hi),
        call_mem.load64_gt.go(x0, bound, c, hc_al, hhi, hgt, prev))
    case CallMemTrace.heap64{+is_flat, +lo, +w, hnc7, +prev}:
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(CallMemTrace.m(x0, bound, prev), H.W64(Bool.pick(U32, is_flat, 514, 512), lo), w), c),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), c),
        St.Bytes.load64(x0, c),
        Iv.load64.store64.no_carry_hi_ne(CallMemTrace.m(x0, bound, prev), Bool.pick(U32, is_flat, 514, 512), lo, c, w, hnc7, hc_al, heap_hb_ne_stack(is_flat, c, hhi)),
        call_mem.load64_gt.go(x0, bound, c, hc_al, hhi, hgt, prev))
    case CallMemTrace.heap8{+lo, +b, +prev}:
      +hne_hi: {U32.is_eq(St.Hi(H.W64(512, lo)), St.Hi(c)) == False{} : Bool} =
        (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, H.hi.of(512, lo)) : {U32.is_eq(_, St.Hi(c)) == False{} : Bool};
         heap_hb_ne_stack(False{}, c, hhi))
      Equal.trans(Word(64n),
        St.Bytes.load64(XM.Bytes.set(CallMemTrace.m(x0, bound, prev), H.W64(512, lo), b), c),
        St.Bytes.load64(CallMemTrace.m(x0, bound, prev), c),
        St.Bytes.load64(x0, c),
        In.load64.set.hi_ne(CallMemTrace.m(x0, bound, prev), H.W64(512, lo), c, b, hc_al, hne_hi),
        call_mem.load64_gt.go(x0, bound, c, hc_al, hhi, hgt, prev))

def call_mem.load64_gt(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n), +c: Word(64n),
  +hc_al: St.Aligned8(c), +hhi: {U32.is_ge(St.Hi(c), 28672) == True{} : Bool},
  +hgt: {XW.U64.lt_u(bound, c) == True{} : Bool}, hc: CallMemEq(x0, x1, bound)) ->
  {St.Bytes.load64(x1, c) == St.Bytes.load64(x0, c) : Word(64n)}:
  (+t, e) = hc
  %e : {St.Bytes.load64(_, c) == St.Bytes.load64(x0, c) : Word(64n)}
  call_mem.load64_gt.go(x0, bound, c, hc_al, hhi, hgt, t)

# Caller LocalsRel preserved across CallMemEq(x0, x1, bound) when bound < SlotAddr(rbp, m+1)
def call_mem.locals_rel(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n), +rbp: Word(64n), +m: U32,
  locs: List<&2, Sx.Wasm.Value>, +i: U32,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  +hm_lt: {U32.is_lt(m, 4294967295) == True{} : Bool},
  +hb_le: {XW.U64.le_u(bound, Iv.SlotAddr(rbp, U32.inc(m))) == True{} : Bool},
  hf: Op.LocalsFit(i, locs, m), hl: Iv.LocalsRel(x0, rbp, i, locs),
  +hc: CallMemEq(x0, x1, bound)) -> Iv.LocalsRel(x1, rbp, i, locs):
  match locs:
    case Nil{}: Unit{}
    case Con{+v, +rest}:
      (h_lt, hf_r) = hf
      (e0, hl_r) = hl
      +slot = Ob.Local.slot(i)
      +sa = Iv.SlotAddr(rbp, slot)
      +hsa_al = Iv.slot_addr.aligned8(rbp, slot, hal)
      +hsa_hi: {U32.is_ge(St.Hi(sa), 28672) == True{} : Bool} =
        Op.u32.le.to_ge(St.Hi(sa), 28672,
          Iv.cmp.trans.le(32n, H.bits(28672), H.bits(28673), H.bits(St.Hi(sa)), {==},
            Op.u32.ge.to_le(St.Hi(sa), 28673, Op.slot_addr.hi_ge(rbp, slot, hhi))))
      +hgt_m1: {XW.U64.lt_u(Iv.SlotAddr(rbp, U32.inc(m)), sa) == True{} : Bool} =
        Op.slot_addr.lt_of_gt(rbp, slot, U32.inc(m), hhi, XMm.u32.lt.inc_lt(i, m, h_lt, hm_lt))
      +hgt: {XW.U64.lt_u(bound, sa) == True{} : Bool} =
        XMm.cmp.trans.le_lt(64n, bound, Iv.SlotAddr(rbp, U32.inc(m)), sa, hb_le, hgt_m1)
      (Equal.trans(Word(64n), St.Bytes.load64(x1, sa), St.Bytes.load64(x0, sa), St.Val64(v),
         call_mem.load64_gt(x0, x1, bound, sa, hsa_al, hsa_hi, hgt, hc), e0),
       call_mem.locals_rel(x0, x1, bound, rbp, m, rest, U32.inc(i), hal, hhi, hm_lt, hb_le, hf_r, hl_r, hc))

# Caller StackRel preserved across CallMemEq when bound < every spill slot in stk
def call_mem.slot_val.if(lt8: Bool, +rs: XE.Regs, +x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n),
  +rbp: Word(64n), +ctx: Ob.Ctx, +d: U32,
  +elt: {U32.is_lt(d, 8) == lt8 : Bool},
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  hgt: Bool.pick(Data, lt8, Unit, {XW.U64.lt_u(bound, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d))) == True{} : Bool}),
  hc: CallMemEq(x0, x1, bound)) ->
  {Iv.SlotVal(rs, x1, rbp, ctx, d) == Iv.SlotVal(rs, x0, rbp, ctx, d) : Word(64n)}:
  match lt8 elt hgt:
    case True{} +e _:
      %Equal.sym(Bool, U32.is_lt(d, 8), True{}, e) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(x1, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(x0, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      {==}
    case False{} +e hgt0:
      %Equal.sym(Bool, U32.is_lt(d, 8), False{}, e) :
        {Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(x1, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) ==
         Bool.pick(Word(64n), _, XE.Regs.get(rs, Ob.Slot.reg(d)), St.Bytes.load64(x0, Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d)))) : Word(64n)}
      +sa = Iv.SlotAddr(rbp, Ob.Spill.slot(ctx, d))
      +hsa_hi: {U32.is_ge(St.Hi(sa), 28672) == True{} : Bool} =
        Op.u32.le.to_ge(St.Hi(sa), 28672,
          Iv.cmp.trans.le(32n, H.bits(28672), H.bits(28673), H.bits(St.Hi(sa)), {==},
            Op.u32.ge.to_le(St.Hi(sa), 28673, Op.slot_addr.hi_ge(rbp, Ob.Spill.slot(ctx, d), hhi))))
      call_mem.load64_gt(x0, x1, bound, sa, Iv.slot_addr.aligned8(rbp, Ob.Spill.slot(ctx, d), hal), hsa_hi, hgt0, hc)

def call_mem.stack_rel(+rs: XE.Regs, +x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n),
  +rbp: Word(64n), +ctx: Ob.Ctx, stk: List<&2, Sx.Wasm.Value>,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool},
  ha: Op.AboveSpill(bound, rbp, ctx, stk), +hc: CallMemEq(x0, x1, bound),
  hstk: Iv.StackRel(rs, x0, rbp, ctx, stk)) -> Iv.StackRel(rs, x1, rbp, ctx, stk):
  match stk:
    case Nil{}: Unit{}
    case Con{+v, +rest}:
      (h0, ha_r) = ha
      (e0, hs_r) = hstk
      +d = U32.from_nat(List.length(&2, Sx.Wasm.Value, rest))
      (Equal.trans(Word(64n), Iv.SlotVal(rs, x1, rbp, ctx, d), Iv.SlotVal(rs, x0, rbp, ctx, d), St.Val64(v),
         call_mem.slot_val.if(U32.is_lt(d, 8), rs, x0, x1, bound, rbp, ctx, d, {==}, hal, hhi, h0, hc), e0),
       call_mem.stack_rel(rs, x0, x1, bound, rbp, ctx, rest, hal, hhi, ha_r, hc, hs_r))

# Caller SavedAt preserved across CallMemEq(x0, x1, bound) when bound < rsp0 - d_bound
def sr_pair.hi_ge(+x: Word(64n), +a: Word(64n),
  p: K.P2(Iv.StackRange(x), {XW.U64.le_u(x, a) == True{} : Bool})) ->
  {U32.is_ge(St.Hi(x), 28672) == True{} : Bool}:
  (sr, _) = p
  (hge, _) = sr
  hge

def sub_nat.hi_ge28672(+a: Word(64n), +k: Nat,
  +hhi: {U32.is_ge(St.Hi(a), 28673) == True{} : Bool},
  +hle: {XW.U64.le_u(a, XEl.Stack.rsp()) == True{} : Bool},
  hk: {Nat.is_le(k, 160n) == True{} : Bool}) ->
  {U32.is_ge(St.Hi(Word.sub(64n, a, XW.U64.from_nat(k))), 28672) == True{} : Bool}:
  +eq = Ct.u64_from_nat.eq_w64(k, N.fits.le(32n, k, 160n, hk, {==}))
  %Equal.sym(Word(64n), XW.U64.from_nat(k), H.W64(0, U32.from_nat(k)), eq) :
    {U32.is_ge(St.Hi(Word.sub(64n, a, _)), 28672) == True{} : Bool}
  sr_pair.hi_ge(Word.sub(64n, a, H.W64(0, U32.from_nat(k))), a, Op.sub_small.stack_range(a, U32.from_nat(k), hhi, hle))

def call_mem.saved_at(regs: List<&2, U32>, +x0: XM.Bytes, +x1: XM.Bytes, +rsp0: Word(64n), +k: Nat, +d_bound: Nat, +rs0: XE.Regs,
  +hal: St.Aligned8(rsp0), +hhi: {U32.is_ge(St.Hi(rsp0), 28673) == True{} : Bool}, +hle: {XW.U64.le_u(rsp0, XEl.Stack.rsp()) == True{} : Bool},
  +hk_al: St.Aligned8(XW.U64.from_nat(k)),
  +hd_le: {Nat.is_le(d_bound, 160n) == True{} : Bool},
  +hk_lt: {Nat.is_lt(Nat.add(k, Nat.mul(8n, List.length(&2, U32, regs))), d_bound) == True{} : Bool},
  +hc: CallMemEq(x0, x1, Word.sub(64n, rsp0, XW.U64.from_nat(d_bound))),
  hsav: Ct.SavedAt(x0, rsp0, k, regs, rs0)) -> Ct.SavedAt(x1, rsp0, k, regs, rs0):
  match regs hk_lt hsav:
    case Nil{} _ _: Unit{}
    case Con{+r, +rest} hl0 p:
      (e0, hr0) = p
      +off = Nat.add(k, 8n)
      +a = Word.sub(64n, rsp0, XW.U64.from_nat(off))
      +eq_sum: {Nat.add(k, Nat.mul(8n, 1n+List.length(&2, U32, rest))) == Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest))) : Nat} =
        Equal.trans(Nat, Nat.add(k, Nat.mul(8n, 1n+List.length(&2, U32, rest))),
          Nat.add(k, Nat.add(8n, Nat.mul(8n, List.length(&2, U32, rest)))),
          Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest))),
          Equal.cong(Nat, Nat, z => Nat.add(k, z), Nat.mul(8n, 1n+List.length(&2, U32, rest)), Nat.add(8n, Nat.mul(8n, List.length(&2, U32, rest))),
            Ca.nat.mul.succ_r(8n, List.length(&2, U32, rest))),
          Equal.sym(Nat, Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest))), Nat.add(k, Nat.add(8n, Nat.mul(8n, List.length(&2, U32, rest)))),
            K.add.assoc(k, 8n, Nat.mul(8n, List.length(&2, U32, rest)))))
      +hl_next: {Nat.is_lt(Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest))), d_bound) == True{} : Bool} =
        (%eq_sum : {Nat.is_lt(_, d_bound) == True{} : Bool}; hl0)
      +ho_le: {Nat.is_le(off, Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest)))) == True{} : Bool} =
        (%K.add.comm(Nat.mul(8n, List.length(&2, U32, rest)), off) : {Nat.is_le(off, _) == True{} : Bool};
         Ca.nat.le.add_left(off, Nat.mul(8n, List.length(&2, U32, rest))))
      +hk8_lt: {Nat.is_lt(off, d_bound) == True{} : Bool} =
        Ca.nat.le_lt.trans(off, Nat.add(off, Nat.mul(8n, List.length(&2, U32, rest))), d_bound, ho_le, hl_next)
      +hk8_le: {Nat.is_le(off, 160n) == True{} : Bool} =
        K.le.trans(off, d_bound, 160n, Ct.nat.lt.to_le(off, d_bound, hk8_lt), hd_le)
      +hoff_al: St.Aligned8(XW.U64.from_nat(off)) = Ct.aligned8.from_nat_add8(k, hk_al)
      +ha_al: St.Aligned8(a) = Ct.aligned8.sub(rsp0, XW.U64.from_nat(off), hal, hoff_al)
      +hhi_a: {U32.is_ge(St.Hi(a), 28672) == True{} : Bool} =
        sub_nat.hi_ge28672(rsp0, off, hhi, hle, hk8_le)
      +hgt: {XW.U64.lt_u(Word.sub(64n, rsp0, XW.U64.from_nat(d_bound)), a) == True{} : Bool} =
        Ct.sub_nat.lt_of_gt(rsp0, off, d_bound, hhi, hk8_lt, hd_le)
      (Equal.trans(Word(64n), St.Bytes.load64(x1, a), St.Bytes.load64(x0, a), XE.Regs.get(rs0, r),
         call_mem.load64_gt(x0, x1, Word.sub(64n, rsp0, XW.U64.from_nat(d_bound)), a, ha_al, hhi_a, hgt, hc), e0),
       call_mem.saved_at(rest, x0, x1, rsp0, off, d_bound, rs0, hal, hhi, hle, hoff_al, hd_le, hl_next, hc, hr0))

# ---------------------------------------------------------------------------
# 2. StoreRel & Store update lemmas
# ---------------------------------------------------------------------------

def StoreRel(+e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab) -> Data:
  Sigma<&2, &2, U32, p0 =>
  Sigma<&2, &2, U32, p1 =>
  Sigma<&2, &2, WmM.Wasm.Bytes, wb0 =>
  Sigma<&2, &2, WmM.Wasm.Bytes, wb1 =>
    K.P2({Ex.Wasm.Store.mems(s) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
    K.P2({Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
    K.P2({Ct.Env.p1(e) == H.W64(0, p1) : Word(64n)},
    K.P2({U32.is_ge(p0, 1) == True{} : Bool},
    K.P2({U32.is_le(p0, 65536) == True{} : Bool},
    K.P2({U32.is_ge(p1, 1) == True{} : Bool},
    K.P2({U32.is_le(p1, 65536) == True{} : Bool},
    K.P2(St.MemBytes(xb, 512, wb0),
    K.P2(St.MemBytes(xb, 514, wb1),
    K.P2({Ex.Wasm.Store.tables(s) == [tab] : List<&2, Ex.Wasm.Tab>},
    K.P2({Ex.Wasm.Store.grows(s) == Ct.Env.grows(e) : List<&2, Bool>},
    K.P2({Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s))) == True{} : Bool},
    K.P2(Iv.GlobRel(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc),
         St.CodeSame(xb, Mc.Env.m0(e)))))))))))))))>>>>

def store_rel.code_same(+e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  sr: StoreRel(e, xb, s, nf, argc, tab)) -> St.CodeSame(xb, Mc.Env.m0(e)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, cs))))))))))))))))) = sr
  cs

# StoreRel preserved across BelowEq
def store_rel.below(+e: Mc.Env, +xb0: XM.Bytes, +xb1: XM.Bytes, +bound: Word(64n),
  +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  sr: StoreRel(e, xb0, s, nf, argc, tab), +hb: Op.BelowEq(xb0, xb1, bound)) ->
  StoreRel(e, xb1, s, nf, argc, tab):
  (+p0, (+p1, (+wb0, (+wb1, (em, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l, (mb0, (mb1, (et, (eg, (hgl, (hg, cs))))))))))))))))) = sr
  (p0, (p1, (wb0, (wb1,
    (em, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l,
    (Op.below.mem_bytes(xb0, xb1, 512, wb0, bound, {==}, mb0, hb),
    (Op.below.mem_bytes(xb0, xb1, 514, wb1, bound, {==}, mb1, hb),
    (et, (eg, (hgl,
    (Op.below.glob_rel(xb0, xb1, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc, bound, hg, hb),
     Op.below.code_same(xb0, xb1, Mc.Env.m0(e), bound, cs, hb))))))))))))))))))

# StoreRel preserved across OverEq
def store_rel.over(+e: Mc.Env, +xb0: XM.Bytes, +xb1: XM.Bytes,
  +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  sr: StoreRel(e, xb0, s, nf, argc, tab), +ho: Ca.OverEq(xb0, xb1)) ->
  StoreRel(e, xb1, s, nf, argc, tab):
  (+p0, (+p1, (+wb0, (+wb1, (em, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l, (mb0, (mb1, (et, (eg, (hgl, (hg, cs))))))))))))))))) = sr
  (p0, (p1, (wb0, (wb1,
    (em, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l,
    (Ca.over.mem_bytes(xb0, xb1, 512, wb0, ho, mb0, {==}),
    (Ca.over.mem_bytes(xb0, xb1, 514, wb1, ho, mb1, {==}),
    (et, (eg, (hgl,
    (Ca.over.glob_rel(xb0, xb1, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc, ho, hg),
     Ca.over.code_same(xb0, xb1, Mc.Env.m0(e), ho, cs))))))))))))))))))

# StoreRel preserved when Env changes only depth/calls (call / ret)
def Env.with_dc(e: Mc.Env, d: Nat, cs: List<&2, Nat>) -> Mc.Env:
  match e:
    case Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, _, pages, grows, _, stdin, stdout, mode}:
      Mc.Env{bss, lo, hi, m0, batch, p0, p1, nxt, d, pages, grows, cs, stdin, stdout, mode}

def env_dc.p0(e: Mc.Env, +d: Nat, +cs: List<&2, Nat>) -> {Ct.Env.p0(Env.with_dc(e, d, cs)) == Ct.Env.p0(e) : Word(64n)}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_dc.p1(e: Mc.Env, +d: Nat, +cs: List<&2, Nat>) -> {Ct.Env.p1(Env.with_dc(e, d, cs)) == Ct.Env.p1(e) : Word(64n)}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_dc.grows(e: Mc.Env, +d: Nat, +cs: List<&2, Nat>) -> {Ct.Env.grows(Env.with_dc(e, d, cs)) == Ct.Env.grows(e) : List<&2, Bool>}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def env_dc.m0(e: Mc.Env, +d: Nat, +cs: List<&2, Nat>) -> {Mc.Env.m0(Env.with_dc(e, d, cs)) == Mc.Env.m0(e) : XM.Bytes}:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def store_rel.with_dc(+e: Mc.Env, +d: Nat, +cs_l: List<&2, Nat>, +xb: XM.Bytes,
  +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  sr: StoreRel(e, xb, s, nf, argc, tab)) ->
  StoreRel(Env.with_dc(e, d, cs_l), xb, s, nf, argc, tab):
  (+p0, (+p1, (+wb0, (+wb1, (em, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l, (mb0, (mb1, (et, (eg, (hgl, (hg, cs))))))))))))))))) = sr
  +e2 = Env.with_dc(e, d, cs_l)
  (p0, (p1, (wb0, (wb1,
    (em,
    (Equal.trans(Word(64n), Ct.Env.p0(e2), Ct.Env.p0(e), H.W64(0, p0), env_dc.p0(e, d, cs_l), ep0),
    (Equal.trans(Word(64n), Ct.Env.p1(e2), Ct.Env.p1(e), H.W64(0, p1), env_dc.p1(e, d, cs_l), ep1),
    (h0g, (h0l, (h1g, (h1l, (mb0, (mb1, (et,
    (Equal.trans(List<&2, Bool>, Ex.Wasm.Store.grows(s), Ct.Env.grows(e), Ct.Env.grows(e2), eg,
       Equal.sym(List<&2, Bool>, Ct.Env.grows(e2), Ct.Env.grows(e), env_dc.grows(e, d, cs_l))),
    (hgl, (hg,
     (%Equal.sym(XM.Bytes, Mc.Env.m0(e2), Mc.Env.m0(e), env_dc.m0(e, d, cs_l)) : St.CodeSame(xb, _); cs))))))))))))))))))

# StoreRel preserved on global.set (reg_set i v, i < 8)
def put.len.if(-A: Data, z: Bool, x: A, y: A, rest: List<&2, A>, more: Unit -> List<&2, A>,
  hm: {List.length(&2, A, more(Unit{})) == List.length(&2, A, rest) : Nat}) ->
  {List.length(&2, A, Ex.Wasm.put.if(A, z, x, y, rest, more)) == 1n+List.length(&2, A, rest) : Nat}:
  match z:
    case True{}: {==}
    case False{}: Equal.cong(Nat, Nat, q => 1n+q, List.length(&2, A, more(Unit{})), List.length(&2, A, rest), hm)

def wasm_put.len(-A: Data, xs: List<&2, A>, +i: U32, +y: A) ->
  {List.length(&2, A, Ex.Wasm.put(A, xs, i, y)) == List.length(&2, A, xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{x, +rest}:
      put.len.if(A, U32.is_zero(i), x, y, rest, u => Ex.Wasm.put(A, rest, U32.sub(i, 1), y), wasm_put.len(A, rest, U32.sub(i, 1), y))

def store_with_globals.mems(s: Ex.Wasm.Store, gs: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_globals(s, gs)) == Ex.Wasm.Store.mems(s) : List<&2, WmM.Wasm.Mem>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def store_with_globals.tables(s: Ex.Wasm.Store, gs: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.Store.tables(Ex.Wasm.Store.with_globals(s, gs)) == Ex.Wasm.Store.tables(s) : List<&2, Ex.Wasm.Tab>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def store_with_globals.grows(s: Ex.Wasm.Store, gs: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.Store.grows(Ex.Wasm.Store.with_globals(s, gs)) == Ex.Wasm.Store.grows(s) : List<&2, Bool>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def store_with_globals.globals(s: Ex.Wasm.Store, gs: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.Store.globals(Ex.Wasm.Store.with_globals(s, gs)) == gs : List<&2, Sx.Wasm.Value>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def store_rel.glob_put(+e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +i: U32, +v: Sx.Wasm.Value, +hi: {U32.is_lt(i, 8) == True{} : Bool},
  sr: StoreRel(e, xb, s, nf, argc, tab)) ->
  StoreRel(e, St.Bytes.store64(xb, H.W64(256, U32.shln(i, 3n)), St.Val64(v)),
    Ex.Wasm.Store.with_globals(s, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), i, v)), nf, argc, tab):
  (+p0, (+p1, (+wb0, (+wb1, (em, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l, (mb0, (mb1, (et, (eg, (+hgl, (hg, cs))))))))))))))))) = sr
  +a = H.W64(256, U32.shln(i, 3n))
  +ha = In.data.slot.aligned8(i, hi)
  +gs2 = Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), i, v)
  +s2 = Ex.Wasm.Store.with_globals(s, gs2)
  +xb2 = St.Bytes.store64(xb, a, St.Val64(v))
  +ehi_a: {St.Hi(a) == 256 : U32} = H.hi.of(256, U32.shln(i, 3n))
  +hne512: {U32.is_eq(St.Hi(a), 512) == False{} : Bool} = (%Equal.sym(U32, St.Hi(a), 256, ehi_a) : {U32.is_eq(_, 512) == False{} : Bool}; {==})
  +hne514: {U32.is_eq(St.Hi(a), 514) == False{} : Bool} = (%Equal.sym(U32, St.Hi(a), 256, ehi_a) : {U32.is_eq(_, 514) == False{} : Bool}; {==})
  +hne0: {U32.is_eq(St.Hi(a), 0) == False{} : Bool} = (%Equal.sym(U32, St.Hi(a), 256, ehi_a) : {U32.is_eq(_, 0) == False{} : Bool}; {==})
  (p0, (p1, (wb0, (wb1,
    (Equal.trans(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s2), Ex.Wasm.Store.mems(s), [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}], store_with_globals.mems(s, gs2), em),
    (ep0, (ep1, (h0g, (h0l, (h1g, (h1l,
    (Iv.mem_bytes.store64.aligned_other(xb, 512, wb0, a, St.Val64(v), mb0, ha, hne512),
    (Iv.mem_bytes.store64.aligned_other(xb, 514, wb1, a, St.Val64(v), mb1, ha, hne514),
    (Equal.trans(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(s2), Ex.Wasm.Store.tables(s), [tab], store_with_globals.tables(s, gs2), et),
    (Equal.trans(List<&2, Bool>, Ex.Wasm.Store.grows(s2), Ex.Wasm.Store.grows(s), Ct.Env.grows(e), store_with_globals.grows(s, gs2), eg),
    ((%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), gs2, store_with_globals.globals(s, gs2)) : {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, _)) == True{} : Bool};
      %Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, gs2), List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s)), wasm_put.len(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), i, v)) : {Nat.is_le(8n, _) == True{} : Bool}; hgl),
    ((%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), gs2, store_with_globals.globals(s, gs2)) : Iv.GlobRel(xb2, _, H.W64(0, p0), H.W64(0, p1), nf, argc);
      In.glob_rel.put(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc, i, v, hi, hgl, hg)),
     Iv.code_same.store64.aligned(xb, Mc.Env.m0(e), a, St.Val64(v), cs, ha, hne0))))))))))))))))))

# StoreRel preserved on heap / flat 64-bit store & heap 8-bit store
def store_with_mem.mems(s: Ex.Wasm.Store, x: U32, m: WmM.Wasm.Mem) ->
  {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_mem(s, x, m)) == Ex.Wasm.put(WmM.Wasm.Mem, Ex.Wasm.Store.mems(s), x, m) : List<&2, WmM.Wasm.Mem>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def store_with_mem.tables(s: Ex.Wasm.Store, x: U32, m: WmM.Wasm.Mem) ->
  {Ex.Wasm.Store.tables(Ex.Wasm.Store.with_mem(s, x, m)) == Ex.Wasm.Store.tables(s) : List<&2, Ex.Wasm.Tab>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def store_with_mem.grows(s: Ex.Wasm.Store, x: U32, m: WmM.Wasm.Mem) ->
  {Ex.Wasm.Store.grows(Ex.Wasm.Store.with_mem(s, x, m)) == Ex.Wasm.Store.grows(s) : List<&2, Bool>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def store_with_mem.globals(s: Ex.Wasm.Store, x: U32, m: WmM.Wasm.Mem) ->
  {Ex.Wasm.Store.globals(Ex.Wasm.Store.with_mem(s, x, m)) == Ex.Wasm.Store.globals(s) : List<&2, Sx.Wasm.Value>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def store_rel.heap64(+e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes,
  +em: {Ex.Wasm.Store.mems(s) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)}, +ep1: {Ct.Env.p1(e) == H.W64(0, p1) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +h1g: {U32.is_ge(p1, 1) == True{} : Bool}, +h1l: {U32.is_le(p1, 65536) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0), +mb1: St.MemBytes(xb, 514, wb1),
  +et: {Ex.Wasm.Store.tables(s) == [tab] : List<&2, Ex.Wasm.Tab>},
  +eg: {Ex.Wasm.Store.grows(s) == Ct.Env.grows(e) : List<&2, Bool>},
  +hgl: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s))) == True{} : Bool},
  +hg: Iv.GlobRel(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +lo: U32, +w: Word(64n), +hnc7: {H.carry(lo, 7) == False{} : Bool}) ->
  StoreRel(e, St.Bytes.store64(xb, H.W64(512, lo), w),
    Ex.Wasm.Store.with_mem(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, lo), wb0, w)}),
    nf, argc, tab):
  +wb0_2 = WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, lo), wb0, w)
  +m0_2: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_2}
  +s2 = Ex.Wasm.Store.with_mem(s, 0, m0_2)
  +xb2 = St.Bytes.store64(xb, H.W64(512, lo), w)
  +em2: {Ex.Wasm.Store.mems(s2) == [m0_2, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>} =
    Equal.trans(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s2), Ex.Wasm.put(WmM.Wasm.Mem, Ex.Wasm.Store.mems(s), 0, m0_2),
      [m0_2, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}],
      store_with_mem.mems(s, 0, m0_2),
      (%Equal.sym(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s), [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}], em) :
        {Ex.Wasm.put(WmM.Wasm.Mem, _, 0, m0_2) == [m0_2, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>}; {==}))
  (p0, (p1, (wb0_2, (wb1,
    (em2, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l,
    (Iv.mem_bytes.store64(xb, 512, wb0, lo, w, mb0, hnc7),
    (Iv.mem_bytes.store64.no_carry_other(xb, 512, lo, 514, wb1, w, mb1, hnc7, {==}),
    (Equal.trans(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(s2), Ex.Wasm.Store.tables(s), [tab], store_with_mem.tables(s, 0, m0_2), et),
    (Equal.trans(List<&2, Bool>, Ex.Wasm.Store.grows(s2), Ex.Wasm.Store.grows(s), Ct.Env.grows(e), store_with_mem.grows(s, 0, m0_2), eg),
    ((%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s), store_with_mem.globals(s, 0, m0_2)) : {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, _)) == True{} : Bool}; hgl),
    ((%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s), store_with_mem.globals(s, 0, m0_2)) : Iv.GlobRel(xb2, _, H.W64(0, p0), H.W64(0, p1), nf, argc);
      Iv.glob_rel.store64.no_carry_hi_ne(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc, 512, lo, w, hg, hnc7, {==})),
     Iv.code_same.store64.no_carry(xb, Mc.Env.m0(e), 512, lo, w, cs, hnc7, {==}))))))))))))))))))

def store_rel.flat64(+e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes,
  +em: {Ex.Wasm.Store.mems(s) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)}, +ep1: {Ct.Env.p1(e) == H.W64(0, p1) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +h1g: {U32.is_ge(p1, 1) == True{} : Bool}, +h1l: {U32.is_le(p1, 65536) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0), +mb1: St.MemBytes(xb, 514, wb1),
  +et: {Ex.Wasm.Store.tables(s) == [tab] : List<&2, Ex.Wasm.Tab>},
  +eg: {Ex.Wasm.Store.grows(s) == Ct.Env.grows(e) : List<&2, Bool>},
  +hgl: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s))) == True{} : Bool},
  +hg: Iv.GlobRel(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +lo: U32, +w: Word(64n), +hnc7: {H.carry(lo, 7) == False{} : Bool}) ->
  StoreRel(e, St.Bytes.store64(xb, H.W64(514, lo), w),
    Ex.Wasm.Store.with_mem(s, 1, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, lo), wb1, w)}),
    nf, argc, tab):
  +wb1_2 = WmM.Wasm.Bytes.write(8n, False{}, H.W64(0, lo), wb1, w)
  +m1_2: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1_2}
  +s2 = Ex.Wasm.Store.with_mem(s, 1, m1_2)
  +xb2 = St.Bytes.store64(xb, H.W64(514, lo), w)
  +em2: {Ex.Wasm.Store.mems(s2) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, m1_2] : List<&2, WmM.Wasm.Mem>} =
    Equal.trans(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s2), Ex.Wasm.put(WmM.Wasm.Mem, Ex.Wasm.Store.mems(s), 1, m1_2),
      [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, m1_2],
      store_with_mem.mems(s, 1, m1_2),
      (%Equal.sym(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s), [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}], em) :
        {Ex.Wasm.put(WmM.Wasm.Mem, _, 1, m1_2) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, m1_2] : List<&2, WmM.Wasm.Mem>}; {==}))
  (p0, (p1, (wb0, (wb1_2,
    (em2, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l,
    (Iv.mem_bytes.store64.no_carry_other(xb, 514, lo, 512, wb0, w, mb0, hnc7, {==}),
    (Iv.mem_bytes.store64(xb, 514, wb1, lo, w, mb1, hnc7),
    (Equal.trans(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(s2), Ex.Wasm.Store.tables(s), [tab], store_with_mem.tables(s, 1, m1_2), et),
    (Equal.trans(List<&2, Bool>, Ex.Wasm.Store.grows(s2), Ex.Wasm.Store.grows(s), Ct.Env.grows(e), store_with_mem.grows(s, 1, m1_2), eg),
    ((%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s), store_with_mem.globals(s, 1, m1_2)) : {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, _)) == True{} : Bool}; hgl),
    ((%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s), store_with_mem.globals(s, 1, m1_2)) : Iv.GlobRel(xb2, _, H.W64(0, p0), H.W64(0, p1), nf, argc);
      Iv.glob_rel.store64.no_carry_hi_ne(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc, 514, lo, w, hg, hnc7, {==})),
     Iv.code_same.store64.no_carry(xb, Mc.Env.m0(e), 514, lo, w, cs, hnc7, {==}))))))))))))))))))

def store_rel.heap8(+e: Mc.Env, +xb: XM.Bytes, +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes,
  +em: {Ex.Wasm.Store.mems(s) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)}, +ep1: {Ct.Env.p1(e) == H.W64(0, p1) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +h1g: {U32.is_ge(p1, 1) == True{} : Bool}, +h1l: {U32.is_le(p1, 65536) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0), +mb1: St.MemBytes(xb, 514, wb1),
  +et: {Ex.Wasm.Store.tables(s) == [tab] : List<&2, Ex.Wasm.Tab>},
  +eg: {Ex.Wasm.Store.grows(s) == Ct.Env.grows(e) : List<&2, Bool>},
  +hgl: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s))) == True{} : Bool},
  +hg: Iv.GlobRel(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +lo: U32, +b: Word(8n)) ->
  StoreRel(e, XM.Bytes.set(xb, H.W64(512, lo), b),
    Ex.Wasm.Store.with_mem(s, 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, WmM.Wasm.Bytes.write(1n, False{}, H.W64(0, lo), wb0, b)}),
    nf, argc, tab):
  +wb0_2 = WmM.Wasm.Bytes.write(1n, False{}, H.W64(0, lo), wb0, b)
  +m0_2: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0_2}
  +s2 = Ex.Wasm.Store.with_mem(s, 0, m0_2)
  +xb2 = XM.Bytes.set(xb, H.W64(512, lo), b)
  +ehi: {St.Hi(H.W64(512, lo)) == 512 : U32} = H.hi.of(512, lo)
  +hne514: {U32.is_eq(St.Hi(H.W64(512, lo)), 514) == False{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, ehi) : {U32.is_eq(_, 514) == False{} : Bool}; {==})
  +hne256: {U32.is_eq(St.Hi(H.W64(512, lo)), 256) == False{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, ehi) : {U32.is_eq(_, 256) == False{} : Bool}; {==})
  +hne0: {U32.is_eq(St.Hi(H.W64(512, lo)), 0) == False{} : Bool} = (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, ehi) : {U32.is_eq(_, 0) == False{} : Bool}; {==})
  +em2: {Ex.Wasm.Store.mems(s2) == [m0_2, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>} =
    Equal.trans(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s2), Ex.Wasm.put(WmM.Wasm.Mem, Ex.Wasm.Store.mems(s), 0, m0_2),
      [m0_2, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}],
      store_with_mem.mems(s, 0, m0_2),
      (%Equal.sym(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s), [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}], em) :
        {Ex.Wasm.put(WmM.Wasm.Mem, _, 0, m0_2) == [m0_2, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>}; {==}))
  (p0, (p1, (wb0_2, (wb1,
    (em2, (ep0, (ep1, (h0g, (h0l, (h1g, (h1l,
    (Iv.mem_bytes.store8(xb, 512, wb0, lo, b, mb0),
    (St.mem_bytes.set_other(xb, 514, wb1, H.W64(512, lo), b, mb1, hne514),
    (Equal.trans(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(s2), Ex.Wasm.Store.tables(s), [tab], store_with_mem.tables(s, 0, m0_2), et),
    (Equal.trans(List<&2, Bool>, Ex.Wasm.Store.grows(s2), Ex.Wasm.Store.grows(s), Ct.Env.grows(e), store_with_mem.grows(s, 0, m0_2), eg),
    ((%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s), store_with_mem.globals(s, 0, m0_2)) : {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, _)) == True{} : Bool}; hgl),
    ((%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s), store_with_mem.globals(s, 0, m0_2)) : Iv.GlobRel(xb2, _, H.W64(0, p0), H.W64(0, p1), nf, argc);
      In.glob_rel.set.hi_ne(xb, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc, H.W64(512, lo), b, hg, hne256)),
     St.code_same.set(xb, Mc.Env.m0(e), H.W64(512, lo), b, cs, hne0))))))))))))))))))

# StoreRel preserved on grow / flat_grow (matches Ex.Wasm.grow32!)
def grow_env.p0.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p0: U32, +p: U32, +d: U32,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool},
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)}) ->
  {Ct.Env.p0(Ct.Grow.env_next(is_flat, e, p, d)) == Ct.Grow.p0_next(is_flat, e, H.W64(0, p0), p, d) : Word(64n)}:
  match gr is_flat e ep0:
    case True{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} _:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Ct.Env.p0(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) ==
         Bool.pick(Word(64n), _, H.W64(0, U32.add(p, d)), H.W64(0, p0)) : Word(64n)}
      {==}
    case True{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} ep:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Ct.Env.p0(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == H.W64(0, p0) : Word(64n)}
      ep
    case False{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} ep:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Ct.Env.p0(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) ==
         Bool.pick(Word(64n), _, H.W64(0, U32.add(p, d)), H.W64(0, p0)) : Word(64n)}
      ep
    case False{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} ep:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Ct.Env.p0(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == H.W64(0, p0) : Word(64n)}
      ep

def grow_env.p1.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p1: U32, +p: U32, +d: U32,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool},
  +ep1: {Ct.Env.p1(e) == H.W64(0, p1) : Word(64n)}) ->
  {Ct.Env.p1(Ct.Grow.env_next(is_flat, e, p, d)) == Ct.Grow.p1_next(is_flat, e, H.W64(0, p1), p, d) : Word(64n)}:
  match gr is_flat e ep1:
    case True{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} ep:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Ct.Env.p1(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == H.W64(0, p1) : Word(64n)}
      ep
    case True{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} _:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Ct.Env.p1(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) ==
         Bool.pick(Word(64n), _, H.W64(0, U32.add(p, d)), H.W64(0, p1)) : Word(64n)}
      {==}
    case False{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} ep:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Ct.Env.p1(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == H.W64(0, p1) : Word(64n)}
      ep
    case False{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} ep:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Ct.Env.p1(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) ==
         Bool.pick(Word(64n), _, H.W64(0, U32.add(p, d)), H.W64(0, p1)) : Word(64n)}
      ep

def grow_env.grows.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool}) ->
  {Ct.Env.grows(Ct.Grow.env_next(is_flat, e, p, d)) == Ct.Grow.grows_next(e, p, d) : List<&2, Bool>}:
  match gr is_flat e:
    case True{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Ct.Env.grows(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ct.Grow.grows_next(e, p, d) : List<&2, Bool>}
      {==}
    case True{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Ct.Env.grows(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ct.Grow.grows_next(e, p, d) : List<&2, Bool>}
      {==}
    case False{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Ct.Env.grows(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ct.Grow.grows_next(e, p, d) : List<&2, Bool>}
      {==}
    case False{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Ct.Env.grows(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ct.Grow.grows_next(e, p, d) : List<&2, Bool>}
      {==}

def grow_env.pages.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool}) ->
  {Ct.Env.pages(Ct.Grow.env_next(is_flat, e, p, d)) == Ct.Env.pages(e) : Word(64n)}:
  match gr is_flat e:
    case True{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Ct.Env.pages(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ct.Env.pages(e) : Word(64n)}
      {==}
    case True{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Ct.Env.pages(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ct.Env.pages(e) : Word(64n)}
      {==}
    case False{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Ct.Env.pages(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ct.Env.pages(e) : Word(64n)}
      {==}
    case False{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Ct.Env.pages(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ct.Env.pages(e) : Word(64n)}
      {==}

def grow_env.bss.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool}) ->
  {Mc.Env.bss(Ct.Grow.env_next(is_flat, e, p, d)) == Mc.Env.bss(e) : U32}:
  match gr is_flat e:
    case True{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Mc.Env.bss(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.bss(e) : U32}
      {==}
    case True{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Mc.Env.bss(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.bss(e) : U32}
      {==}
    case False{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Mc.Env.bss(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.bss(e) : U32}
      {==}
    case False{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Mc.Env.bss(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.bss(e) : U32}
      {==}

def grow_env.depth.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool}) ->
  {Mc.Env.depth(Ct.Grow.env_next(is_flat, e, p, d)) == Mc.Env.depth(e) : Nat}:
  match gr is_flat e:
    case True{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Mc.Env.depth(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.depth(e) : Nat}
      {==}
    case True{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Mc.Env.depth(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.depth(e) : Nat}
      {==}
    case False{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Mc.Env.depth(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.depth(e) : Nat}
      {==}
    case False{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Mc.Env.depth(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Mc.Env.depth(e) : Nat}
      {==}

def grow_env.calls.if(gr: Bool, +is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32,
  +egr: {Ct.Grow.granted(e, p, d) == gr : Bool}) ->
  {Ca.Env.calls(Ct.Grow.env_next(is_flat, e, p, d)) == Ca.Env.calls(e) : List<&2, Nat>}:
  match gr is_flat e:
    case True{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Ca.Env.calls(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ca.Env.calls(e) : List<&2, Nat>}
      {==}
    case True{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), True{}, egr) :
        {Ca.Env.calls(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ca.Env.calls(e) : List<&2, Nat>}
      {==}
    case False{} False{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Ca.Env.calls(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, False{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ca.Env.calls(e) : List<&2, Nat>}
      {==}
    case False{} True{} Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, Ct.Grow.granted(e, p, d), False{}, egr) :
        {Ca.Env.calls(Bool.pick(Mc.Env, _, Ct.Env.with_grow(e, True{}, H.W64(0, U32.add(p, d)), Ct.Grow.grows_next(e, p, d)), Ct.Env.with_grows(e, Ct.Grow.grows_next(e, p, d)))) == Ca.Env.calls(e) : List<&2, Nat>}
      {==}

def grow_env.pages(+is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32) ->
  {Ct.Env.pages(Ct.Grow.env_next(is_flat, e, p, d)) == Ct.Env.pages(e) : Word(64n)}:
  grow_env.pages.if(Ct.Grow.granted(e, p, d), is_flat, e, p, d, {==})

def grow_env.bss(+is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32) ->
  {Mc.Env.bss(Ct.Grow.env_next(is_flat, e, p, d)) == Mc.Env.bss(e) : U32}:
  grow_env.bss.if(Ct.Grow.granted(e, p, d), is_flat, e, p, d, {==})

def grow_env.depth(+is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32) ->
  {Mc.Env.depth(Ct.Grow.env_next(is_flat, e, p, d)) == Mc.Env.depth(e) : Nat}:
  grow_env.depth.if(Ct.Grow.granted(e, p, d), is_flat, e, p, d, {==})

def grow_env.calls(+is_flat: Bool, +e: Mc.Env, +p: U32, +d: U32) ->
  {Ca.Env.calls(Ct.Grow.env_next(is_flat, e, p, d)) == Ca.Env.calls(e) : List<&2, Nat>}:
  grow_env.calls.if(Ct.Grow.granted(e, p, d), is_flat, e, p, d, {==})

# Wasm.Store.grow(in, s) matches Ct.Grow.granted & Ct.Grow.grows_next!
def wasm_grow_store.eq(in_l: Bool, +e: Mc.Env, +s: Ex.Wasm.Store, +p: U32, +d: U32,
  +eg: {Ex.Wasm.Store.grows(s) == Ct.Env.grows(e) : List<&2, Bool>},
  +ein: {Ct.Grow.in_lim(e, p, d) == in_l : Bool}) ->
  {Ex.Wasm.Store.grow(in_l, s) ==
    (Ct.Grow.granted(e, p, d), Bool.pick(Ex.Wasm.Store, in_l, Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s))
    : Bool & Ex.Wasm.Store}:
  match in_l:
    case True{}:
      %Equal.sym(Bool, Ct.Grow.in_lim(e, p, d), True{}, ein) :
        {(Ex.Wasm.grants(Ex.Wasm.Store.grows(s)), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n))) ==
         (Bool.and(_, Ex.Wasm.grants(Ct.Env.grows(e))), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n))) : Bool & Ex.Wasm.Store}
      %Equal.sym(List<&2, Bool>, Ex.Wasm.Store.grows(s), Ct.Env.grows(e), eg) :
        {(Ex.Wasm.grants(_), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n))) ==
         (Ex.Wasm.grants(Ct.Env.grows(e)), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n))) : Bool & Ex.Wasm.Store}
      {==}
    case False{}:
      %Equal.sym(Bool, Ct.Grow.in_lim(e, p, d), False{}, ein) :
        {(False{}, s) == (Bool.and(_, Ex.Wasm.grants(Ct.Env.grows(e))), s) : Bool & Ex.Wasm.Store}
      {==}

def store_with_grows.grows(s: Ex.Wasm.Store, ws: List<&2, Bool>) ->
  {Ex.Wasm.Store.grows(Ex.Wasm.Store.with_grows(s, ws)) == ws : List<&2, Bool>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def grow_store_next.grows(in_l: Bool, +e: Mc.Env, +s: Ex.Wasm.Store, +p: U32, +d: U32,
  +eg: {Ex.Wasm.Store.grows(s) == Ct.Env.grows(e) : List<&2, Bool>},
  +ein: {Ct.Grow.in_lim(e, p, d) == in_l : Bool}) ->
  {Ex.Wasm.Store.grows(Bool.pick(Ex.Wasm.Store, in_l, Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s)) ==
   Ct.Grow.grows_next(e, p, d) : List<&2, Bool>}:
  match in_l:
    case True{}:
      %Equal.sym(Bool, Ct.Grow.in_lim(e, p, d), True{}, ein) :
        {Ex.Wasm.Store.grows(Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n))) ==
         Bool.pick(List<&2, Bool>, _, List.drop(&2, Bool, Ct.Env.grows(e), 1n), Ct.Env.grows(e)) : List<&2, Bool>}
      Equal.trans(List<&2, Bool>,
        Ex.Wasm.Store.grows(Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n))),
        List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n),
        List.drop(&2, Bool, Ct.Env.grows(e), 1n),
        store_with_grows.grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, z => List.drop(&2, Bool, z, 1n), Ex.Wasm.Store.grows(s), Ct.Env.grows(e), eg))
    case False{}:
      %Equal.sym(Bool, Ct.Grow.in_lim(e, p, d), False{}, ein) :
        {Ex.Wasm.Store.grows(s) == Bool.pick(List<&2, Bool>, _, List.drop(&2, Bool, Ct.Env.grows(e), 1n), Ct.Env.grows(e)) : List<&2, Bool>}
      eg

def pick_with_grows.mems(in_l: Bool, s: Ex.Wasm.Store, ws: List<&2, Bool>) ->
  {Ex.Wasm.Store.mems(Bool.pick(Ex.Wasm.Store, in_l, Ex.Wasm.Store.with_grows(s, ws), s)) == Ex.Wasm.Store.mems(s) : List<&2, WmM.Wasm.Mem>}:
  match in_l s:
    case True{} Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}
    case False{} _: {==}

def pick_with_grows.tables(in_l: Bool, s: Ex.Wasm.Store, ws: List<&2, Bool>) ->
  {Ex.Wasm.Store.tables(Bool.pick(Ex.Wasm.Store, in_l, Ex.Wasm.Store.with_grows(s, ws), s)) == Ex.Wasm.Store.tables(s) : List<&2, Ex.Wasm.Tab>}:
  match in_l s:
    case True{} Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}
    case False{} _: {==}

def pick_with_grows.globals(in_l: Bool, s: Ex.Wasm.Store, ws: List<&2, Bool>) ->
  {Ex.Wasm.Store.globals(Bool.pick(Ex.Wasm.Store, in_l, Ex.Wasm.Store.with_grows(s, ws), s)) == Ex.Wasm.Store.globals(s) : List<&2, Sx.Wasm.Value>}:
  match in_l s:
    case True{} Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}
    case False{} _: {==}

def store_rel.grow.fin(gr: Bool, is_flat: Bool, +e: Mc.Env, +xb_end: XM.Bytes,
  +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes, +d: U32,
  +em_sgr: {Ex.Wasm.Store.mems(Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, Bool.pick(U32, is_flat, p1, p0), d),
              Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s)) ==
            [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +h1g: {U32.is_ge(p1, 1) == True{} : Bool}, +h1l: {U32.is_le(p1, 65536) == True{} : Bool},
  +mb0_2: St.MemBytes(xb_end, 512, wb0), +mb1_2: St.MemBytes(xb_end, 514, wb1),
  +et2: {Ex.Wasm.Store.tables(Ex.Wasm.Store.with_mem(
           Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, Bool.pick(U32, is_flat, p1, p0), d),
             Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s),
           Bool.pick(U32, is_flat, 1, 0),
           WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, gr, U32.add(Bool.pick(U32, is_flat, p1, p0), d), Bool.pick(U32, is_flat, p1, p0))), None{},
             Bool.pick(WmM.Wasm.Bytes, is_flat, wb1, wb0)})) == [tab] : List<&2, Ex.Wasm.Tab>},
  +eg2: {Ex.Wasm.Store.grows(Ex.Wasm.Store.with_mem(
           Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, Bool.pick(U32, is_flat, p1, p0), d),
             Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s),
           Bool.pick(U32, is_flat, 1, 0),
           WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, gr, U32.add(Bool.pick(U32, is_flat, p1, p0), d), Bool.pick(U32, is_flat, p1, p0))), None{},
             Bool.pick(WmM.Wasm.Bytes, is_flat, wb1, wb0)})) == Ct.Env.grows(Ct.Grow.env_next(is_flat, e, Bool.pick(U32, is_flat, p1, p0), d)) : List<&2, Bool>},
  +egl2: {Ex.Wasm.Store.globals(Ex.Wasm.Store.with_mem(
           Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, Bool.pick(U32, is_flat, p1, p0), d),
             Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s),
           Bool.pick(U32, is_flat, 1, 0),
           WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, gr, U32.add(Bool.pick(U32, is_flat, p1, p0), d), Bool.pick(U32, is_flat, p1, p0))), None{},
             Bool.pick(WmM.Wasm.Bytes, is_flat, wb1, wb0)})) == Ex.Wasm.Store.globals(s) : List<&2, Sx.Wasm.Value>},
  +hgl2: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(Ex.Wasm.Store.with_mem(
           Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, Bool.pick(U32, is_flat, p1, p0), d),
             Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s),
           Bool.pick(U32, is_flat, 1, 0),
           WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, gr, U32.add(Bool.pick(U32, is_flat, p1, p0), d), Bool.pick(U32, is_flat, p1, p0))), None{},
             Bool.pick(WmM.Wasm.Bytes, is_flat, wb1, wb0)})))) == True{} : Bool},
  +cs2: St.CodeSame(xb_end, Mc.Env.m0(Ct.Grow.env_next(is_flat, e, Bool.pick(U32, is_flat, p1, p0), d))),
  +egr: {Ct.Grow.granted(e, Bool.pick(U32, is_flat, p1, p0), d) == gr : Bool},
  +ep0_2: {Ct.Env.p0(Ct.Grow.env_next(is_flat, e, Bool.pick(U32, is_flat, p1, p0), d)) == Ct.Grow.p0_next(is_flat, e, H.W64(0, p0), Bool.pick(U32, is_flat, p1, p0), d) : Word(64n)},
  +ep1_2: {Ct.Env.p1(Ct.Grow.env_next(is_flat, e, Bool.pick(U32, is_flat, p1, p0), d)) == Ct.Grow.p1_next(is_flat, e, H.W64(0, p1), Bool.pick(U32, is_flat, p1, p0), d) : Word(64n)},
  +hg2_raw: Iv.GlobRel(xb_end, Ex.Wasm.Store.globals(s),
    Ct.Grow.p0_next(is_flat, e, H.W64(0, p0), Bool.pick(U32, is_flat, p1, p0), d),
    Ct.Grow.p1_next(is_flat, e, H.W64(0, p1), Bool.pick(U32, is_flat, p1, p0), d), nf, argc)) ->
  StoreRel(Ct.Grow.env_next(is_flat, e, Bool.pick(U32, is_flat, p1, p0), d), xb_end,
    Ex.Wasm.Store.with_mem(
      Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, Bool.pick(U32, is_flat, p1, p0), d),
        Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s),
      Bool.pick(U32, is_flat, 1, 0),
      WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, gr, U32.add(Bool.pick(U32, is_flat, p1, p0), d), Bool.pick(U32, is_flat, p1, p0))), None{},
        Bool.pick(WmM.Wasm.Bytes, is_flat, wb1, wb0)}),
    nf, argc, tab):
  match gr is_flat em_sgr et2 eg2 egl2 hgl2 cs2 egr ep0_2 ep1_2 hg2_raw:
    case True{} False{} em_s et_0 eg_0 egl_0 hgl_0 cs_0 egr0 ep0_0 ep1_0 hg_0:
      +e2 = Ct.Grow.env_next(False{}, e, p0, d)
      +s_gr = Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p0, d), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s)
      +m_new: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, U32.add(p0, d)), None{}, wb0}
      +s2 = Ex.Wasm.Store.with_mem(s_gr, 0, m_new)
      +hin = K.and.l(Ct.Grow.in_lim(e, p0, d), Ex.Wasm.grants(Ct.Env.grows(e)), egr0)
      +hge_p0 = K.and.l(U32.is_ge(U32.add(p0, d), p0), U32.is_le(U32.add(p0, d), Ex.Wasm.limit32(Ct.Env.pages(e), None{})), hin)
      +hle_lim = K.and.r(U32.is_ge(U32.add(p0, d), p0), U32.is_le(U32.add(p0, d), Ex.Wasm.limit32(Ct.Env.pages(e), None{})), hin)
      +h0g2: {U32.is_ge(U32.add(p0, d), 1) == True{} : Bool} =
        Op.u32.le.to_ge(U32.add(p0, d), 1,
          Op.u32.le.trans(1, p0, U32.add(p0, d), Op.u32.ge.to_le(p0, 1, h0g), Op.u32.ge.to_le(U32.add(p0, d), p0, hge_p0)))
      +h0l2: {U32.is_le(U32.add(p0, d), 65536) == True{} : Bool} =
        Op.u32.le.trans(U32.add(p0, d), Ex.Wasm.limit32(Ct.Env.pages(e), None{}), 65536, hle_lim, Ct.wasm_limit32.le_65536(Ct.Env.pages(e)))
      +em2: {Ex.Wasm.Store.mems(s2) == [m_new, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>} =
        Equal.trans(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s2), Ex.Wasm.put(WmM.Wasm.Mem, Ex.Wasm.Store.mems(s_gr), 0, m_new),
          [m_new, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}],
          store_with_mem.mems(s_gr, 0, m_new),
          (%Equal.sym(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s_gr), [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}], em_s) :
            {Ex.Wasm.put(WmM.Wasm.Mem, _, 0, m_new) == [m_new, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>}; {==}))
      +ep0_f: {Ct.Env.p0(e2) == H.W64(0, U32.add(p0, d)) : Word(64n)} =
        (%egr0 : {Ct.Env.p0(e2) == Bool.pick(Word(64n), _, H.W64(0, U32.add(p0, d)), H.W64(0, p0)) : Word(64n)}; ep0_0)
      +hg_f: Iv.GlobRel(xb_end, Ex.Wasm.Store.globals(s2), H.W64(0, U32.add(p0, d)), H.W64(0, p1), nf, argc) =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s), egl_0) : Iv.GlobRel(xb_end, _, H.W64(0, U32.add(p0, d)), H.W64(0, p1), nf, argc);
         %egr0 : Iv.GlobRel(xb_end, Ex.Wasm.Store.globals(s), Bool.pick(Word(64n), _, H.W64(0, U32.add(p0, d)), H.W64(0, p0)), H.W64(0, p1), nf, argc); hg_0)
      (U32.add(p0, d), (p1, (wb0, (wb1, (em2, (ep0_f, (ep1_0, (h0g2, (h0l2, (h1g, (h1l, (mb0_2, (mb1_2, (et_0, (eg_0, (hgl_0, (hg_f, cs_0)))))))))))))))))
    case True{} True{} em_s et_0 eg_0 egl_0 hgl_0 cs_0 egr0 ep0_0 ep1_0 hg_0:
      +e2 = Ct.Grow.env_next(True{}, e, p1, d)
      +s_gr = Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p1, d), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s)
      +m_new: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, U32.add(p1, d)), None{}, wb1}
      +s2 = Ex.Wasm.Store.with_mem(s_gr, 1, m_new)
      +hin = K.and.l(Ct.Grow.in_lim(e, p1, d), Ex.Wasm.grants(Ct.Env.grows(e)), egr0)
      +hge_p1 = K.and.l(U32.is_ge(U32.add(p1, d), p1), U32.is_le(U32.add(p1, d), Ex.Wasm.limit32(Ct.Env.pages(e), None{})), hin)
      +hle_lim = K.and.r(U32.is_ge(U32.add(p1, d), p1), U32.is_le(U32.add(p1, d), Ex.Wasm.limit32(Ct.Env.pages(e), None{})), hin)
      +h1g2: {U32.is_ge(U32.add(p1, d), 1) == True{} : Bool} =
        Op.u32.le.to_ge(U32.add(p1, d), 1,
          Op.u32.le.trans(1, p1, U32.add(p1, d), Op.u32.ge.to_le(p1, 1, h1g), Op.u32.ge.to_le(U32.add(p1, d), p1, hge_p1)))
      +h1l2: {U32.is_le(U32.add(p1, d), 65536) == True{} : Bool} =
        Op.u32.le.trans(U32.add(p1, d), Ex.Wasm.limit32(Ct.Env.pages(e), None{}), 65536, hle_lim, Ct.wasm_limit32.le_65536(Ct.Env.pages(e)))
      +em2: {Ex.Wasm.Store.mems(s2) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, m_new] : List<&2, WmM.Wasm.Mem>} =
        Equal.trans(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s2), Ex.Wasm.put(WmM.Wasm.Mem, Ex.Wasm.Store.mems(s_gr), 1, m_new),
          [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, m_new],
          store_with_mem.mems(s_gr, 1, m_new),
          (%Equal.sym(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s_gr), [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}], em_s) :
            {Ex.Wasm.put(WmM.Wasm.Mem, _, 1, m_new) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, m_new] : List<&2, WmM.Wasm.Mem>}; {==}))
      +ep1_f: {Ct.Env.p1(e2) == H.W64(0, U32.add(p1, d)) : Word(64n)} =
        (%egr0 : {Ct.Env.p1(e2) == Bool.pick(Word(64n), _, H.W64(0, U32.add(p1, d)), H.W64(0, p1)) : Word(64n)}; ep1_0)
      +hg_f: Iv.GlobRel(xb_end, Ex.Wasm.Store.globals(s2), H.W64(0, p0), H.W64(0, U32.add(p1, d)), nf, argc) =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s), egl_0) : Iv.GlobRel(xb_end, _, H.W64(0, p0), H.W64(0, U32.add(p1, d)), nf, argc);
         %egr0 : Iv.GlobRel(xb_end, Ex.Wasm.Store.globals(s), H.W64(0, p0), Bool.pick(Word(64n), _, H.W64(0, U32.add(p1, d)), H.W64(0, p1)), nf, argc); hg_0)
      (p0, (U32.add(p1, d), (wb0, (wb1, (em2, (ep0_0, (ep1_f, (h0g, (h0l, (h1g2, (h1l2, (mb0_2, (mb1_2, (et_0, (eg_0, (hgl_0, (hg_f, cs_0)))))))))))))))))
    case False{} False{} em_s et_0 eg_0 egl_0 hgl_0 cs_0 egr0 ep0_0 ep1_0 hg_0:
      +e2 = Ct.Grow.env_next(False{}, e, p0, d)
      +s_gr = Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p0, d), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s)
      +m_new: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}
      +s2 = Ex.Wasm.Store.with_mem(s_gr, 0, m_new)
      +em2: {Ex.Wasm.Store.mems(s2) == [m_new, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>} =
        Equal.trans(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s2), Ex.Wasm.put(WmM.Wasm.Mem, Ex.Wasm.Store.mems(s_gr), 0, m_new),
          [m_new, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}],
          store_with_mem.mems(s_gr, 0, m_new),
          (%Equal.sym(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s_gr), [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}], em_s) :
            {Ex.Wasm.put(WmM.Wasm.Mem, _, 0, m_new) == [m_new, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>}; {==}))
      +ep0_f: {Ct.Env.p0(e2) == H.W64(0, p0) : Word(64n)} =
        (%egr0 : {Ct.Env.p0(e2) == Bool.pick(Word(64n), _, H.W64(0, U32.add(p0, d)), H.W64(0, p0)) : Word(64n)}; ep0_0)
      +hg_f: Iv.GlobRel(xb_end, Ex.Wasm.Store.globals(s2), H.W64(0, p0), H.W64(0, p1), nf, argc) =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s), egl_0) : Iv.GlobRel(xb_end, _, H.W64(0, p0), H.W64(0, p1), nf, argc);
         %egr0 : Iv.GlobRel(xb_end, Ex.Wasm.Store.globals(s), Bool.pick(Word(64n), _, H.W64(0, U32.add(p0, d)), H.W64(0, p0)), H.W64(0, p1), nf, argc); hg_0)
      (p0, (p1, (wb0, (wb1, (em2, (ep0_f, (ep1_0, (h0g, (h0l, (h1g, (h1l, (mb0_2, (mb1_2, (et_0, (eg_0, (hgl_0, (hg_f, cs_0)))))))))))))))))
    case False{} True{} em_s et_0 eg_0 egl_0 hgl_0 cs_0 egr0 ep0_0 ep1_0 hg_0:
      +e2 = Ct.Grow.env_next(True{}, e, p1, d)
      +s_gr = Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p1, d), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s)
      +m_new: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}
      +s2 = Ex.Wasm.Store.with_mem(s_gr, 1, m_new)
      +em2: {Ex.Wasm.Store.mems(s2) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, m_new] : List<&2, WmM.Wasm.Mem>} =
        Equal.trans(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s2), Ex.Wasm.put(WmM.Wasm.Mem, Ex.Wasm.Store.mems(s_gr), 1, m_new),
          [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, m_new],
          store_with_mem.mems(s_gr, 1, m_new),
          (%Equal.sym(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s_gr), [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}], em_s) :
            {Ex.Wasm.put(WmM.Wasm.Mem, _, 1, m_new) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, m_new] : List<&2, WmM.Wasm.Mem>}; {==}))
      +ep1_f: {Ct.Env.p1(e2) == H.W64(0, p1) : Word(64n)} =
        (%egr0 : {Ct.Env.p1(e2) == Bool.pick(Word(64n), _, H.W64(0, U32.add(p1, d)), H.W64(0, p1)) : Word(64n)}; ep1_0)
      +hg_f: Iv.GlobRel(xb_end, Ex.Wasm.Store.globals(s2), H.W64(0, p0), H.W64(0, p1), nf, argc) =
        (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s), egl_0) : Iv.GlobRel(xb_end, _, H.W64(0, p0), H.W64(0, p1), nf, argc);
         %egr0 : Iv.GlobRel(xb_end, Ex.Wasm.Store.globals(s), H.W64(0, p0), Bool.pick(Word(64n), _, H.W64(0, U32.add(p1, d)), H.W64(0, p1)), nf, argc); hg_0)
      (p0, (p1, (wb0, (wb1, (em2, (ep0_0, (ep1_f, (h0g, (h0l, (h1g, (h1l, (mb0_2, (mb1_2, (et_0, (eg_0, (hgl_0, (hg_f, cs_0)))))))))))))))))

def store_rel.grow.go(+gr: Bool, +is_flat: Bool, +e: Mc.Env, +xb0: XM.Bytes, +xb_end: XM.Bytes, +b: Word(64n),
  +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +p0: U32, +p1: U32, +wb0: WmM.Wasm.Bytes, +wb1: WmM.Wasm.Bytes, +d: U32,
  +em: {Ex.Wasm.Store.mems(s) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>},
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)}, +ep1: {Ct.Env.p1(e) == H.W64(0, p1) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +h1g: {U32.is_ge(p1, 1) == True{} : Bool}, +h1l: {U32.is_le(p1, 65536) == True{} : Bool},
  +mb0: St.MemBytes(xb0, 512, wb0), +mb1: St.MemBytes(xb0, 514, wb1),
  +et: {Ex.Wasm.Store.tables(s) == [tab] : List<&2, Ex.Wasm.Tab>},
  +eg: {Ex.Wasm.Store.grows(s) == Ct.Env.grows(e) : List<&2, Bool>},
  +hgl: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s))) == True{} : Bool},
  +hg: Iv.GlobRel(xb0, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc),
  +cs: St.CodeSame(xb0, Mc.Env.m0(e)),
  +egr: {Ct.Grow.granted(e, Bool.pick(U32, is_flat, p1, p0), d) == gr : Bool},
  +hr: Ct.GrowBytesRel(is_flat, e, xb0, xb_end, Bool.pick(U32, is_flat, p1, p0), d, b)) ->
  StoreRel(Ct.Grow.env_next(is_flat, e, Bool.pick(U32, is_flat, p1, p0), d), xb_end,
    Ex.Wasm.Store.with_mem(
      Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, Bool.pick(U32, is_flat, p1, p0), d),
        Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s),
      Bool.pick(U32, is_flat, 1, 0),
      WmM.Wasm.Mem{False{}, H.W64(0, Bool.pick(U32, gr, U32.add(Bool.pick(U32, is_flat, p1, p0), d), Bool.pick(U32, is_flat, p1, p0))), None{},
        Bool.pick(WmM.Wasm.Bytes, is_flat, wb1, wb0)}),
    nf, argc, tab):
  +p = Bool.pick(U32, is_flat, p1, p0)
  +e2 = Ct.Grow.env_next(is_flat, e, p, d)
  +s_gr = Bool.pick(Ex.Wasm.Store, Ct.Grow.in_lim(e, p, d), Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), s)
  +p_new = Bool.pick(U32, gr, U32.add(p, d), p)
  +m_new: WmM.Wasm.Mem = WmM.Wasm.Mem{False{}, H.W64(0, p_new), None{}, Bool.pick(WmM.Wasm.Bytes, is_flat, wb1, wb0)}
  +s2 = Ex.Wasm.Store.with_mem(s_gr, Bool.pick(U32, is_flat, 1, 0), m_new)
  +eg_sgr: {Ex.Wasm.Store.grows(s_gr) == Ct.Grow.grows_next(e, p, d) : List<&2, Bool>} =
    grow_store_next.grows(Ct.Grow.in_lim(e, p, d), e, s, p, d, eg, {==})
  +eg_e2: {Ct.Env.grows(e2) == Ct.Grow.grows_next(e, p, d) : List<&2, Bool>} = grow_env.grows.if(gr, is_flat, e, p, d, egr)
  +eg2: {Ex.Wasm.Store.grows(s2) == Ct.Env.grows(e2) : List<&2, Bool>} =
    Equal.trans(List<&2, Bool>, Ex.Wasm.Store.grows(s2), Ex.Wasm.Store.grows(s_gr), Ct.Env.grows(e2),
      store_with_mem.grows(s_gr, Bool.pick(U32, is_flat, 1, 0), m_new),
      Equal.trans(List<&2, Bool>, Ex.Wasm.Store.grows(s_gr), Ct.Grow.grows_next(e, p, d), Ct.Env.grows(e2),
        eg_sgr, Equal.sym(List<&2, Bool>, Ct.Env.grows(e2), Ct.Grow.grows_next(e, p, d), eg_e2)))
  +em_sgr: {Ex.Wasm.Store.mems(s_gr) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>} =
    Equal.trans(List<&2, WmM.Wasm.Mem>, Ex.Wasm.Store.mems(s_gr), Ex.Wasm.Store.mems(s),
      [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}],
      pick_with_grows.mems(Ct.Grow.in_lim(e, p, d), s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), em)
  +et_sgr = pick_with_grows.tables(Ct.Grow.in_lim(e, p, d), s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n))
  +egl_sgr = pick_with_grows.globals(Ct.Grow.in_lim(e, p, d), s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n))
  +et2: {Ex.Wasm.Store.tables(s2) == [tab] : List<&2, Ex.Wasm.Tab>} =
    Equal.trans(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(s2), Ex.Wasm.Store.tables(s_gr), [tab],
      store_with_mem.tables(s_gr, Bool.pick(U32, is_flat, 1, 0), m_new),
      Equal.trans(List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store.tables(s_gr), Ex.Wasm.Store.tables(s), [tab], et_sgr, et))
  +egl2: {Ex.Wasm.Store.globals(s2) == Ex.Wasm.Store.globals(s) : List<&2, Sx.Wasm.Value>} =
    Equal.trans(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s_gr), Ex.Wasm.Store.globals(s),
      store_with_mem.globals(s_gr, Bool.pick(U32, is_flat, 1, 0), m_new), egl_sgr)
  +hgl2: {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s2))) == True{} : Bool} =
    (%Equal.sym(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.globals(s2), Ex.Wasm.Store.globals(s), egl2) : {Nat.is_le(8n, List.length(&2, Sx.Wasm.Value, _)) == True{} : Bool}; hgl)
  +mb0_2 = Ct.grow_rel.mem_bytes(is_flat, e, xb0, xb_end, p, d, b, 512, wb0, {==}, {==}, mb0, hr)
  +mb1_2 = Ct.grow_rel.mem_bytes(is_flat, e, xb0, xb_end, p, d, b, 514, wb1, {==}, {==}, mb1, hr)
  +cs2 = Ct.grow_rel.code_same(is_flat, e, xb0, xb_end, p, d, b, cs, hr)
  +hg2_raw = Ct.grow_rel.glob_rel(is_flat, e, xb0, xb_end, p, d, b, Ex.Wasm.Store.globals(s), H.W64(0, p0), H.W64(0, p1), nf, argc, hg, hr)
  +ep0_2 = grow_env.p0.if(gr, is_flat, e, p0, p, d, egr, ep0)
  +ep1_2 = grow_env.p1.if(gr, is_flat, e, p1, p, d, egr, ep1)
  store_rel.grow.fin(gr, is_flat, e, xb_end, s, nf, argc, tab, p0, p1, wb0, wb1, d, em_sgr, h0g, h0l, h1g, h1l, mb0_2, mb1_2, et2, eg2, egl2, hgl2, cs2, egr, ep0_2, ep1_2, hg2_raw)

# ---------------------------------------------------------------------------
# 3. InitMask, LocalsMatch, GhostLocals, DefInit, CallArityOk
# ---------------------------------------------------------------------------

type InitMask is Data:
  InitMask{n: U32, t: U32, has_t: Bool, has_h: Bool}

def InitMask.n(m: InitMask) -> U32:
  match m:
    case InitMask{n, _, _, _}: n

def InitMask.has(m: InitMask, +i: U32) -> Bool:
  match m:
    case InitMask{n, +t, has_t, has_h}:
      U32.is_lt(i, n) || ((has_t && U32.is_eq(i, t)) || (has_h && U32.is_eq(i, U32.inc(t))))

def InitMask.set(m: InitMask, +i: U32) -> InitMask:
  match m:
    case InitMask{+n, +t, has_t, has_h}:
      InitMask{Bool.pick(U32, U32.is_eq(i, n), U32.inc(n), n), t,
        has_t || U32.is_eq(i, t), has_h || U32.is_eq(i, U32.inc(t))}

def u32.eq.true_of_eq(+a: U32, +b: U32, e: {a == b : U32}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %e : {U32.is_eq(a, _) == True{} : Bool}
  Op.u32.eq.refl(a)

def u32.eq.sym.go(b: Bool, +x: U32, +y: U32, e: {U32.is_eq(y, x) == b : Bool}, h: {U32.is_eq(x, y) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      +eyx: {y == x : U32} = Q.eq.of(y, x, e)
      +ht: {U32.is_eq(x, y) == True{} : Bool} = u32.eq.true_of_eq(x, y, Equal.sym(U32, y, x, eyx))
      Equal.trans(Bool, True{}, U32.is_eq(x, y), False{}, Equal.sym(Bool, U32.is_eq(x, y), True{}, ht), h)

def u32.eq.sym_false(+x: U32, +y: U32, h: {U32.is_eq(x, y) == False{} : Bool}) -> {U32.is_eq(y, x) == False{} : Bool}:
  u32.eq.sym.go(U32.is_eq(y, x), x, y, {==}, h)

def u32.eq.ne_of_eq_r.go(b: Bool, +i: U32, +j: U32, +t: U32,
  eb: {U32.is_eq(i, t) == b : Bool}, hne: {U32.is_eq(i, j) == False{} : Bool}, ejt: {U32.is_eq(j, t) == True{} : Bool}) ->
  {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      +eit: {i == t : U32} = Q.eq.of(i, t, eb)
      +ejt2: {j == t : U32} = Q.eq.of(j, t, ejt)
      +eij: {i == j : U32} = Equal.trans(U32, i, t, j, eit, Equal.sym(U32, j, t, ejt2))
      Equal.trans(Bool, True{}, U32.is_eq(i, j), False{}, Equal.sym(Bool, U32.is_eq(i, j), True{}, u32.eq.true_of_eq(i, j, eij)), hne)

def u32.eq.ne_of_eq_r(+i: U32, +j: U32, +t: U32, hne: {U32.is_eq(i, j) == False{} : Bool}, ejt: {U32.is_eq(j, t) == True{} : Bool}) ->
  {U32.is_eq(i, t) == False{} : Bool}:
  u32.eq.ne_of_eq_r.go(U32.is_eq(i, t), i, j, t, {==}, hne, ejt)

def bool.or_false(a: Bool) -> {Bool.or(a, False{}) == a : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def bool.and_false(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def nat.eq.of(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n++pb hf: K.ff({0n == 1n+pb : Nat}, hf)
    case 1n++pa 0n hf: K.ff({1n+pa == 0n : Nat}, hf)
    case 1n++pa 1n++pb h0: Equal.cong(Nat, Nat, z => 1n+z, pa, pb, nat.eq.of(pa, pb, h0))

def nat.lt.succ_ne(a: Nat, b: Nat, hne: {Nat.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_lt(a, 1n+b) == Nat.is_lt(a, b) : Bool}:
  match a b hne:
    case 0n 0n h: K.ft({True{} == False{} : Bool}, h)
    case 0n 1n+_ _: {==}
    case 1n+0n 0n _: {==}
    case 1n+(1n+_) 0n _: {==}
    case 1n+pa 1n+pb h: nat.lt.succ_ne(pa, pb, h)

def u32.ne.to_nat.go(eq: Bool, +a: U32, +b: U32, e: {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == eq : Bool}, hne: {U32.is_eq(a, b) == False{} : Bool}) ->
  {eq == False{} : Bool}:
  match eq:
    case False{}: {==}
    case True{}:
      +en: {U32.to_nat(a) == U32.to_nat(b) : Nat} = nat.eq.of(U32.to_nat(a), U32.to_nat(b), e)
      +eab: {a == b : U32} =
        Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), b,
          Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Op.u32.from_to_nat(a)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b)), b,
            Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), U32.to_nat(b), en),
            Op.u32.from_to_nat(b)))
      Equal.trans(Bool, True{}, U32.is_eq(a, b), False{}, Equal.sym(Bool, U32.is_eq(a, b), True{}, u32.eq.true_of_eq(a, b, eab)), hne)

def u32.lt.to_nat_eq(a: U32, b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(32n, wa, wb), Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wb)), Q.cmp.to(32n, wa, wb))

def u32.le.to_nat_eq(a: U32, b: U32) -> {U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(32n, wa, wb), Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wb)), Q.cmp.to(32n, wa, wb))

def u32.lt.to_le(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), u32.le.to_nat_eq(a, b)) : {_ == True{} : Bool}
  Ct.nat.lt.to_le(U32.to_nat(a), U32.to_nat(b), (%u32.lt.to_nat_eq(a, b) : {_ == True{} : Bool}; h))

def u32.zero.to_nat(+a: U32, h: {U32.is_zero(a) == True{} : Bool}) -> {U32.to_nat(a) == 0n : Nat}:
  Equal.cong(U32, Nat, z => U32.to_nat(z), a, 0, Q.eq.of(a, 0, h))

def u32.lt.inc(+a: U32, h: {U32.is_lt(a, 4294967295) == True{} : Bool}) -> {U32.is_lt(a, U32.inc(a)) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(a, U32.inc(a)), Nat.is_lt(U32.to_nat(a), U32.to_nat(U32.inc(a))), u32.lt.to_nat_eq(a, U32.inc(a))) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), In.u32.inc.to_nat(a, h)) : {Nat.is_lt(U32.to_nat(a), _) == True{} : Bool}
  K.le.lt(U32.to_nat(a), 1n+U32.to_nat(a), K.le.refl(U32.to_nat(a)))

def nat.le.not_lt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+_ _: {==}
    case 1n+_ 0n hf: K.ff({True{} == False{} : Bool}, hf)
    case 1n+pa 1n+pb h0: nat.le.not_lt(pa, pb, h0)

def u32.le.not_lt(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> {U32.is_lt(b, a) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(b, a), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), u32.lt.to_nat_eq(b, a)) : {_ == False{} : Bool}
  nat.le.not_lt(U32.to_nat(a), U32.to_nat(b), (%u32.le.to_nat_eq(a, b) : {_ == True{} : Bool}; h))

def u32.lt.inc_ne(+j: U32, +n: U32, +hn: {U32.is_lt(n, 4294967295) == True{} : Bool}, +hne: {U32.is_eq(j, n) == False{} : Bool}) ->
  {U32.is_lt(j, U32.inc(n)) == U32.is_lt(j, n) : Bool}:
  +e1 = u32.lt.to_nat_eq(j, U32.inc(n))
  +e2 = u32.lt.to_nat_eq(j, n)
  +e_inc = In.u32.inc.to_nat(n, hn)
  +hne_nat: {Nat.is_eq(U32.to_nat(j), U32.to_nat(n)) == False{} : Bool} = u32.ne.to_nat.go(Nat.is_eq(U32.to_nat(j), U32.to_nat(n)), j, n, {==}, hne)
  Equal.trans(Bool, U32.is_lt(j, U32.inc(n)), Nat.is_lt(U32.to_nat(j), U32.to_nat(U32.inc(n))), U32.is_lt(j, n), e1,
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), U32.to_nat(U32.inc(n))), Nat.is_lt(U32.to_nat(j), 1n+U32.to_nat(n)), U32.is_lt(j, n),
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(j), z), U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), e_inc),
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), 1n+U32.to_nat(n)), Nat.is_lt(U32.to_nat(j), U32.to_nat(n)), U32.is_lt(j, n),
        nat.lt.succ_ne(U32.to_nat(j), U32.to_nat(n), hne_nat),
        Equal.sym(Bool, U32.is_lt(j, n), Nat.is_lt(U32.to_nat(j), U32.to_nat(n)), e2))))

def init_mask.flag_other.if(ej: Bool, +f: Bool, +i: U32, +j: U32, +t: U32,
  +e: {U32.is_eq(j, t) == ej : Bool}, hne: {U32.is_eq(i, j) == False{} : Bool}) ->
  {Bool.and(Bool.or(f, U32.is_eq(i, t)), U32.is_eq(j, t)) == Bool.and(f, U32.is_eq(j, t)) : Bool}:
  match ej:
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, t), False{}, e) :
        {Bool.and(Bool.or(f, U32.is_eq(i, t)), _) == Bool.and(f, _) : Bool}
      Equal.trans(Bool, Bool.and(Bool.or(f, U32.is_eq(i, t)), False{}), False{}, Bool.and(f, False{}),
        bool.and_false(Bool.or(f, U32.is_eq(i, t))),
        Equal.sym(Bool, Bool.and(f, False{}), False{}, bool.and_false(f)))
    case True{}:
      +hneq: {U32.is_eq(i, t) == False{} : Bool} = u32.eq.ne_of_eq_r(i, j, t, hne, e)
      %Equal.sym(Bool, U32.is_eq(i, t), False{}, hneq) :
        {Bool.and(Bool.or(f, _), U32.is_eq(j, t)) == Bool.and(f, U32.is_eq(j, t)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(z, U32.is_eq(j, t)), Bool.or(f, False{}), f, bool.or_false(f))

def init_mask.lt_other.if(eq: Bool, +i: U32, +j: U32, +n: U32,
  +e: {U32.is_eq(i, n) == eq : Bool}, +hn: {U32.is_lt(n, 4294967295) == True{} : Bool}, hne: {U32.is_eq(i, j) == False{} : Bool}) ->
  {U32.is_lt(j, Bool.pick(U32, eq, U32.inc(n), n)) == U32.is_lt(j, n) : Bool}:
  match eq:
    case False{}: {==}
    case True{}:
      +ein: {i == n : U32} = Q.eq.of(i, n, e)
      +hjn: {U32.is_eq(j, n) == False{} : Bool} =
        (%ein : {U32.is_eq(j, _) == False{} : Bool}; u32.eq.sym_false(i, j, hne))
      u32.lt.inc_ne(j, n, hn, hjn)

def init_mask.has_set_other(m: InitMask, +i: U32, +j: U32,
  +hn: {U32.is_lt(InitMask.n(m), 4294967295) == True{} : Bool},
  +hne: {U32.is_eq(i, j) == False{} : Bool}) ->
  {InitMask.has(InitMask.set(m, i), j) == InitMask.has(m, j) : Bool}:
  match m hn:
    case InitMask{+n, +t, +has_t, +has_h} hn0:
      +e_lt = init_mask.lt_other.if(U32.is_eq(i, n), i, j, n, {==}, hn0, hne)
      +e_t = init_mask.flag_other.if(U32.is_eq(j, t), has_t, i, j, t, {==}, hne)
      +e_h = init_mask.flag_other.if(U32.is_eq(j, U32.inc(t)), has_h, i, j, U32.inc(t), {==}, hne)
      %Equal.sym(Bool, U32.is_lt(j, Bool.pick(U32, U32.is_eq(i, n), U32.inc(n), n)), U32.is_lt(j, n), e_lt) :
        {Bool.or(_, Bool.or(Bool.and(Bool.or(has_t, U32.is_eq(i, t)), U32.is_eq(j, t)), Bool.and(Bool.or(has_h, U32.is_eq(i, U32.inc(t))), U32.is_eq(j, U32.inc(t))))) ==
         Bool.or(U32.is_lt(j, n), Bool.or(Bool.and(has_t, U32.is_eq(j, t)), Bool.and(has_h, U32.is_eq(j, U32.inc(t))))) : Bool}
      %Equal.sym(Bool, Bool.and(Bool.or(has_t, U32.is_eq(i, t)), U32.is_eq(j, t)), Bool.and(has_t, U32.is_eq(j, t)), e_t) :
        {Bool.or(U32.is_lt(j, n), Bool.or(_, Bool.and(Bool.or(has_h, U32.is_eq(i, U32.inc(t))), U32.is_eq(j, U32.inc(t))))) ==
         Bool.or(U32.is_lt(j, n), Bool.or(Bool.and(has_t, U32.is_eq(j, t)), Bool.and(has_h, U32.is_eq(j, U32.inc(t))))) : Bool}
      %Equal.sym(Bool, Bool.and(Bool.or(has_h, U32.is_eq(i, U32.inc(t))), U32.is_eq(j, U32.inc(t))), Bool.and(has_h, U32.is_eq(j, U32.inc(t))), e_h) :
        {Bool.or(U32.is_lt(j, n), Bool.or(Bool.and(has_t, U32.is_eq(j, t)), _)) ==
         Bool.or(U32.is_lt(j, n), Bool.or(Bool.and(has_t, U32.is_eq(j, t)), Bool.and(has_h, U32.is_eq(j, U32.inc(t))))) : Bool}
      {==}

def init_mask.set_n_le.if(eq: Bool, +i: U32, +n: U32, +lim: U32,
  +e: {U32.is_eq(i, n) == eq : Bool}, +hn: {U32.is_le(n, lim) == True{} : Bool},
  +hi: {U32.is_lt(i, lim) == True{} : Bool}, +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool}) ->
  {U32.is_le(Bool.pick(U32, eq, U32.inc(n), n), lim) == True{} : Bool}:
  match eq:
    case False{}: hn
    case True{}:
      +ein: {i == n : U32} = Q.eq.of(i, n, e)
      +hnl: {U32.is_lt(n, lim) == True{} : Bool} = (%ein : {U32.is_lt(_, lim) == True{} : Bool}; hi)
      Op.u32.inc.le_of_lt(n, lim, hnl)

def init_mask.set_n_le(m: InitMask, +i: U32, +lim: U32,
  +hn: {U32.is_le(InitMask.n(m), lim) == True{} : Bool},
  +hi: {U32.is_lt(i, lim) == True{} : Bool},
  +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool}) ->
  {U32.is_le(InitMask.n(InitMask.set(m, i)), lim) == True{} : Bool}:
  match m hn:
    case InitMask{+n, _, _, _} hn0:
      init_mask.set_n_le.if(U32.is_eq(i, n), i, n, lim, {==}, hn0, hi, hlim)

# LocalsMatch & GhostLocals
def LocalsMatch(+xb: XM.Bytes, +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>, +m: InitMask, +idx: U32) -> Data:
  match locs:
    case Nil{}: Unit
    case Con{v, rest}:
      K.P2(Bool.pick(Data, InitMask.has(m, idx), {St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(v) : Word(64n)}, Unit),
           LocalsMatch(xb, rbp, rest, m, U32.inc(idx)))

def GhostLocals(+xb: XM.Bytes, +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>, +m: InitMask, +idx: U32) -> List<&2, Sx.Wasm.Value>:
  match locs:
    case Nil{}: Nil{}
    case Con{v, rest}:
      +vx = Bool.pick(Sx.Wasm.Value, InitMask.has(m, idx), v, Sx.Wasm.Value.i64{St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx)))})
      Con{vx, GhostLocals(xb, rbp, rest, m, U32.inc(idx))}

def ghost_locals.len(+xb: XM.Bytes, +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>, +m: InitMask, +idx: U32) ->
  {List.length(&2, Sx.Wasm.Value, GhostLocals(xb, rbp, locs, m, idx)) == List.length(&2, Sx.Wasm.Value, locs) : Nat}:
  match locs:
    case Nil{}: {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, GhostLocals(xb, rbp, rest, m, U32.inc(idx))), List.length(&2, Sx.Wasm.Value, rest),
        ghost_locals.len(xb, rbp, rest, m, U32.inc(idx)))

def ghost_locals.fit(+xb: XM.Bytes, +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>, +m: InitMask, +idx: U32, +lim: U32,
  hf: Op.LocalsFit(idx, locs, lim)) -> Op.LocalsFit(idx, GhostLocals(xb, rbp, locs, m, idx), lim):
  match locs hf:
    case Nil{} _: Unit{}
    case Con{_, +rest} p:
      (h0, hr) = p
      (h0, ghost_locals.fit(xb, rbp, rest, m, U32.inc(idx), lim, hr))

def ghost_locals.rel.one(b: Bool, +xb: XM.Bytes, +rbp: Word(64n), +v: Sx.Wasm.Value, +idx: U32,
  h: Bool.pick(Data, b, {St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(v) : Word(64n)}, Unit)) ->
  {St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) ==
   St.Val64(Bool.pick(Sx.Wasm.Value, b, v, Sx.Wasm.Value.i64{St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx)))})) : Word(64n)}:
  match b h:
    case True{} e: e
    case False{} _: {==}

def ghost_locals.rel(+xb: XM.Bytes, +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>, +m: InitMask, +idx: U32,
  hl: LocalsMatch(xb, rbp, locs, m, idx)) -> Iv.LocalsRel(xb, rbp, idx, GhostLocals(xb, rbp, locs, m, idx)):
  match locs hl:
    case Nil{} _: Unit{}
    case Con{+v, +rest} p:
      (h0, hr) = p
      (ghost_locals.rel.one(InitMask.has(m, idx), xb, rbp, v, idx, h0),
       ghost_locals.rel(xb, rbp, rest, m, U32.inc(idx), hr))

def ghost_locals.at.if(z: Bool, +xb: XM.Bytes, +rbp: Word(64n), +v: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +m: InitMask, +idx: U32, +off: U32, +target: U32,
  +ez: {U32.is_zero(off) == z : Bool}, +hm_nc: {U32.is_lt(idx, 4294967295) == True{} : Bool},
  +et: {U32.to_nat(target) == Nat.add(U32.to_nat(idx), U32.to_nat(off)) : Nat},
  +hhas: {InitMask.has(m, target) == True{} : Bool},
  rec: {U32.to_nat(target) == Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))) : Nat} ->
    {Ex.Wasm.at(Sx.Wasm.Value, GhostLocals(xb, rbp, rest, m, U32.inc(idx)), U32.sub(off, 1)) == Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(off, 1)) : Maybe<&2, Sx.Wasm.Value>}) ->
  {Ex.Wasm.at.if(Sx.Wasm.Value, U32.is_zero(off),
     Bool.pick(Sx.Wasm.Value, InitMask.has(m, idx), v, Sx.Wasm.Value.i64{St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx)))}),
     u => Ex.Wasm.at(Sx.Wasm.Value, GhostLocals(xb, rbp, rest, m, U32.inc(idx)), U32.sub(off, 1))) ==
   Ex.Wasm.at.if(Sx.Wasm.Value, U32.is_zero(off), v, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(off, 1))) : Maybe<&2, Sx.Wasm.Value>}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(off), True{}, ez) :
        {Ex.Wasm.at.if(Sx.Wasm.Value, _,
           Bool.pick(Sx.Wasm.Value, InitMask.has(m, idx), v, Sx.Wasm.Value.i64{St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx)))}),
           u => Ex.Wasm.at(Sx.Wasm.Value, GhostLocals(xb, rbp, rest, m, U32.inc(idx)), U32.sub(off, 1))) ==
         Ex.Wasm.at.if(Sx.Wasm.Value, _, v, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(off, 1))) : Maybe<&2, Sx.Wasm.Value>}
      +eoff0: {U32.to_nat(off) == 0n : Nat} = u32.zero.to_nat(off, ez)
      +et_idx: {U32.to_nat(target) == U32.to_nat(idx) : Nat} =
        Equal.trans(Nat, U32.to_nat(target), Nat.add(U32.to_nat(idx), U32.to_nat(off)), U32.to_nat(idx), et,
          Equal.trans(Nat, Nat.add(U32.to_nat(idx), U32.to_nat(off)), Nat.add(U32.to_nat(idx), 0n), U32.to_nat(idx),
            Equal.cong(Nat, Nat, q => Nat.add(U32.to_nat(idx), q), U32.to_nat(off), 0n, eoff0),
            K.add.zero(U32.to_nat(idx))))
      +etarget: {target == idx : U32} =
        Equal.trans(U32, target, U32.from_nat(U32.to_nat(target)), idx,
          Equal.sym(U32, U32.from_nat(U32.to_nat(target)), target, Op.u32.from_to_nat(target)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(target)), U32.from_nat(U32.to_nat(idx)), idx,
            Equal.cong(Nat, U32, q => U32.from_nat(q), U32.to_nat(target), U32.to_nat(idx), et_idx),
            Op.u32.from_to_nat(idx)))
      +hidx: {InitMask.has(m, idx) == True{} : Bool} = (%etarget : {InitMask.has(m, _) == True{} : Bool}; hhas)
      %Equal.sym(Bool, InitMask.has(m, idx), True{}, hidx) :
        {Some{Bool.pick(Sx.Wasm.Value, _, v, Sx.Wasm.Value.i64{St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx)))})} == Some{v} : Maybe<&2, Sx.Wasm.Value>}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_zero(off), False{}, ez) :
        {Ex.Wasm.at.if(Sx.Wasm.Value, _,
           Bool.pick(Sx.Wasm.Value, InitMask.has(m, idx), v, Sx.Wasm.Value.i64{St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx)))}),
           u => Ex.Wasm.at(Sx.Wasm.Value, GhostLocals(xb, rbp, rest, m, U32.inc(idx)), U32.sub(off, 1))) ==
         Ex.Wasm.at.if(Sx.Wasm.Value, _, v, u => Ex.Wasm.at(Sx.Wasm.Value, rest, U32.sub(off, 1))) : Maybe<&2, Sx.Wasm.Value>}
      +hge1 = In.u32.to_nat.ge1(off, ez)
      +et2: {U32.to_nat(target) == Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))) : Nat} =
        Equal.trans(Nat, U32.to_nat(target), Nat.add(U32.to_nat(idx), U32.to_nat(off)), Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))), et,
          Equal.trans(Nat, Nat.add(U32.to_nat(idx), U32.to_nat(off)), Nat.add(U32.to_nat(idx), 1n+Nat.sub(U32.to_nat(off), 1n)), Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))),
            Equal.cong(Nat, Nat, q => Nat.add(U32.to_nat(idx), q), U32.to_nat(off), 1n+Nat.sub(U32.to_nat(off), 1n), Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(off), 1n), U32.to_nat(off), K.le.sub(1n, U32.to_nat(off), hge1))),
            Equal.trans(Nat, Nat.add(U32.to_nat(idx), 1n+Nat.sub(U32.to_nat(off), 1n)), 1n+Nat.add(U32.to_nat(idx), Nat.sub(U32.to_nat(off), 1n)), Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))),
              K.add.succ(U32.to_nat(idx), Nat.sub(U32.to_nat(off), 1n)),
              Equal.trans(Nat, 1n+Nat.add(U32.to_nat(idx), Nat.sub(U32.to_nat(off), 1n)), Nat.add(U32.to_nat(U32.inc(idx)), Nat.sub(U32.to_nat(off), 1n)), Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))),
                Equal.cong(Nat, Nat, q => Nat.add(q, Nat.sub(U32.to_nat(off), 1n)), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)), Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), In.u32.inc.to_nat(idx, hm_nc))),
                Equal.cong(Nat, Nat, q => Nat.add(U32.to_nat(U32.inc(idx)), q), Nat.sub(U32.to_nat(off), 1n), U32.to_nat(U32.sub(off, 1)), Equal.sym(Nat, U32.to_nat(U32.sub(off, 1)), Nat.sub(U32.to_nat(off), 1n), Op.u32.sub.to_nat(off, 1, hge1)))))))
      rec(et2)

def ghost_locals.at(+xb: XM.Bytes, +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>, +m: InitMask, +idx: U32, +off: U32, +target: U32, +lim: U32,
  +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool},
  +et: {U32.to_nat(target) == Nat.add(U32.to_nat(idx), U32.to_nat(off)) : Nat},
  +hhas: {InitMask.has(m, target) == True{} : Bool}, hf: Op.LocalsFit(idx, locs, lim)) ->
  {Ex.Wasm.at(Sx.Wasm.Value, GhostLocals(xb, rbp, locs, m, idx), off) == Ex.Wasm.at(Sx.Wasm.Value, locs, off) : Maybe<&2, Sx.Wasm.Value>}:
  match locs hf:
    case Nil{} _: {==}
    case Con{+v, +rest} p:
      (h0, hfr) = p
      +hidx_nc: {U32.is_lt(idx, 4294967295) == True{} : Bool} = Op.u32.lt_trans(idx, lim, 4294967295, h0, hlim)
      ghost_locals.at.if(U32.is_zero(off), xb, rbp, v, rest, m, idx, off, target, {==}, hidx_nc, et, hhas,
        et2 => ghost_locals.at(xb, rbp, rest, m, U32.inc(idx), U32.sub(off, 1), target, lim, hlim, et2, hhas, hfr))

# Extract LocalsMatch after In.step.store_local on GhostLocals!
def pick_data_eq(b: Bool, +xb: XM.Bytes, +rbp: Word(64n), +idx: U32, +v: Sx.Wasm.Value,
  h: {St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(v) : Word(64n)}) ->
  Bool.pick(Data, b, {St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(v) : Word(64n)}, Unit):
  match b:
    case True{}: h
    case False{}: Unit{}

def pick_data_ghost(b: Bool, +xb0: XM.Bytes, +xb1: XM.Bytes, +rbp: Word(64n), +idx: U32, +v: Sx.Wasm.Value,
  h: {St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) ==
      St.Val64(Bool.pick(Sx.Wasm.Value, b, v, Sx.Wasm.Value.i64{St.Bytes.load64(xb0, Iv.SlotAddr(rbp, Ob.Local.slot(idx)))})) : Word(64n)}) ->
  Bool.pick(Data, b, {St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(v) : Word(64n)}, Unit):
  match b h:
    case True{} e: e
    case False{} _: Unit{}

def locals_match.of_ghost_rel(+xb0: XM.Bytes, +xb1: XM.Bytes, +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>,
  +m: InitMask, +idx: U32, +target: U32, +lim: U32,
  +hn: {U32.is_lt(InitMask.n(m), 4294967295) == True{} : Bool},
  +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool},
  +hlt_t: {U32.is_lt(target, idx) == True{} : Bool},
  hf: Op.LocalsFit(idx, locs, lim),
  hr: Iv.LocalsRel(xb1, rbp, idx, GhostLocals(xb0, rbp, locs, m, idx))) ->
  LocalsMatch(xb1, rbp, locs, InitMask.set(m, target), idx):
  match locs hf hr:
    case Nil{} _ _: Unit{}
    case Con{+v, +rest} pf pr:
      (h0, hfr) = pf
      (e0, hrr) = pr
      +hne: {U32.is_eq(target, idx) == False{} : Bool} = Op.u32.lt.ne(target, idx, hlt_t)
      +ehas = init_mask.has_set_other(m, target, idx, hn, hne)
      +h0_m: Bool.pick(Data, InitMask.has(InitMask.set(m, target), idx), {St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(v) : Word(64n)}, Unit) =
        (%Equal.sym(Bool, InitMask.has(InitMask.set(m, target), idx), InitMask.has(m, idx), ehas) :
          Bool.pick(Data, _, {St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(v) : Word(64n)}, Unit);
         pick_data_ghost(InitMask.has(m, idx), xb0, xb1, rbp, idx, v, e0))
      +hidx_nc: {U32.is_lt(idx, 4294967295) == True{} : Bool} = Op.u32.lt_trans(idx, lim, 4294967295, h0, hlim)
      +hlt_inc: {U32.is_lt(target, U32.inc(idx)) == True{} : Bool} = Op.u32.lt_trans(target, idx, U32.inc(idx), hlt_t, u32.lt.inc(idx, hidx_nc))
      (h0_m, locals_match.of_ghost_rel(xb0, xb1, rbp, rest, m, U32.inc(idx), target, lim, hn, hlim, hlt_inc, hfr, hrr))

def locals_match.of_ghost_put.if(z: Bool, +xb0: XM.Bytes, +xb1: XM.Bytes, +rbp: Word(64n), +x: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Value>,
  +m: InitMask, +idx: U32, +off: U32, +target: U32, +lim: U32, +v: Sx.Wasm.Value,
  +ez: {U32.is_zero(off) == z : Bool},
  +hn: {U32.is_lt(InitMask.n(m), 4294967295) == True{} : Bool},
  +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool},
  +et: {U32.to_nat(target) == Nat.add(U32.to_nat(idx), U32.to_nat(off)) : Nat},
  +h0: {U32.is_lt(idx, lim) == True{} : Bool}, hfr: Op.LocalsFit(U32.inc(idx), rest, lim),
  hr: Iv.LocalsRel(xb1, rbp, idx,
    Ex.Wasm.put.if(Sx.Wasm.Value, z,
      Bool.pick(Sx.Wasm.Value, InitMask.has(m, idx), x, Sx.Wasm.Value.i64{St.Bytes.load64(xb0, Iv.SlotAddr(rbp, Ob.Local.slot(idx)))}),
      v, GhostLocals(xb0, rbp, rest, m, U32.inc(idx)),
      u => Ex.Wasm.put(Sx.Wasm.Value, GhostLocals(xb0, rbp, rest, m, U32.inc(idx)), U32.sub(off, 1), v))),
  rec: {U32.to_nat(target) == Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))) : Nat} ->
    Op.LocalsFit(U32.inc(idx), rest, lim) ->
    Iv.LocalsRel(xb1, rbp, U32.inc(idx), Ex.Wasm.put(Sx.Wasm.Value, GhostLocals(xb0, rbp, rest, m, U32.inc(idx)), U32.sub(off, 1), v)) ->
    LocalsMatch(xb1, rbp, Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(off, 1), v), InitMask.set(m, target), U32.inc(idx))) ->
  LocalsMatch(xb1, rbp,
    Ex.Wasm.put.if(Sx.Wasm.Value, z, x, v, rest, u => Ex.Wasm.put(Sx.Wasm.Value, rest, U32.sub(off, 1), v)),
    InitMask.set(m, target), idx):
  match z hr:
    case True{} p:
      (e0, hrr) = p
      +hidx_nc: {U32.is_lt(idx, 4294967295) == True{} : Bool} = Op.u32.lt_trans(idx, lim, 4294967295, h0, hlim)
      +eoff0 = u32.zero.to_nat(off, ez)
      +et_idx: {U32.to_nat(target) == U32.to_nat(idx) : Nat} =
        Equal.trans(Nat, U32.to_nat(target), Nat.add(U32.to_nat(idx), U32.to_nat(off)), U32.to_nat(idx), et,
          Equal.trans(Nat, Nat.add(U32.to_nat(idx), U32.to_nat(off)), Nat.add(U32.to_nat(idx), 0n), U32.to_nat(idx),
            Equal.cong(Nat, Nat, q => Nat.add(U32.to_nat(idx), q), U32.to_nat(off), 0n, eoff0),
            K.add.zero(U32.to_nat(idx))))
      +etarget: {target == idx : U32} =
        Equal.trans(U32, target, U32.from_nat(U32.to_nat(target)), idx,
          Equal.sym(U32, U32.from_nat(U32.to_nat(target)), target, Op.u32.from_to_nat(target)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(target)), U32.from_nat(U32.to_nat(idx)), idx,
            Equal.cong(Nat, U32, q => U32.from_nat(q), U32.to_nat(target), U32.to_nat(idx), et_idx),
            Op.u32.from_to_nat(idx)))
      +hlt_inc: {U32.is_lt(target, U32.inc(idx)) == True{} : Bool} =
        (%Equal.sym(U32, target, idx, etarget) : {U32.is_lt(_, U32.inc(idx)) == True{} : Bool}; u32.lt.inc(idx, hidx_nc))
      (pick_data_eq(InitMask.has(InitMask.set(m, target), idx), xb1, rbp, idx, v, e0),
       locals_match.of_ghost_rel(xb0, xb1, rbp, rest, m, U32.inc(idx), target, lim, hn, hlim, hlt_inc, hfr, hrr))
    case False{} p:
      (e0, hrr) = p
      +hidx_nc: {U32.is_lt(idx, 4294967295) == True{} : Bool} = Op.u32.lt_trans(idx, lim, 4294967295, h0, hlim)
      +hge1 = In.u32.to_nat.ge1(off, ez)
      +et2: {U32.to_nat(target) == Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))) : Nat} =
        Equal.trans(Nat, U32.to_nat(target), Nat.add(U32.to_nat(idx), U32.to_nat(off)), Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))), et,
          Equal.trans(Nat, Nat.add(U32.to_nat(idx), U32.to_nat(off)), Nat.add(U32.to_nat(idx), 1n+Nat.sub(U32.to_nat(off), 1n)), Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))),
            Equal.cong(Nat, Nat, q => Nat.add(U32.to_nat(idx), q), U32.to_nat(off), 1n+Nat.sub(U32.to_nat(off), 1n), Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(off), 1n), U32.to_nat(off), K.le.sub(1n, U32.to_nat(off), hge1))),
            Equal.trans(Nat, Nat.add(U32.to_nat(idx), 1n+Nat.sub(U32.to_nat(off), 1n)), 1n+Nat.add(U32.to_nat(idx), Nat.sub(U32.to_nat(off), 1n)), Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))),
              K.add.succ(U32.to_nat(idx), Nat.sub(U32.to_nat(off), 1n)),
              Equal.trans(Nat, 1n+Nat.add(U32.to_nat(idx), Nat.sub(U32.to_nat(off), 1n)), Nat.add(U32.to_nat(U32.inc(idx)), Nat.sub(U32.to_nat(off), 1n)), Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))),
                Equal.cong(Nat, Nat, q => Nat.add(q, Nat.sub(U32.to_nat(off), 1n)), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)), Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), In.u32.inc.to_nat(idx, hidx_nc))),
                Equal.cong(Nat, Nat, q => Nat.add(U32.to_nat(U32.inc(idx)), q), Nat.sub(U32.to_nat(off), 1n), U32.to_nat(U32.sub(off, 1)), Equal.sym(Nat, U32.to_nat(U32.sub(off, 1)), Nat.sub(U32.to_nat(off), 1n), Op.u32.sub.to_nat(off, 1, hge1)))))))
      +hlt_idx_t_nat: {Nat.is_lt(U32.to_nat(idx), U32.to_nat(target)) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(target), Nat.add(U32.to_nat(U32.inc(idx)), U32.to_nat(U32.sub(off, 1))), et2) : {Nat.is_lt(U32.to_nat(idx), _) == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), In.u32.inc.to_nat(idx, hidx_nc)) : {Nat.is_lt(U32.to_nat(idx), Nat.add(_, U32.to_nat(U32.sub(off, 1)))) == True{} : Bool};
         K.le.lt(U32.to_nat(idx), 1n+Nat.add(U32.to_nat(idx), U32.to_nat(U32.sub(off, 1))), K.le.add(U32.to_nat(idx), U32.to_nat(U32.sub(off, 1)))))
      +hlt_idx_t: {U32.is_lt(idx, target) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_lt(idx, target), Nat.is_lt(U32.to_nat(idx), U32.to_nat(target)), u32.lt.to_nat_eq(idx, target)) : {_ == True{} : Bool}; hlt_idx_t_nat)
      +hne: {U32.is_eq(target, idx) == False{} : Bool} = u32.eq.sym_false(idx, target, Op.u32.lt.ne(idx, target, hlt_idx_t))
      +ehas = init_mask.has_set_other(m, target, idx, hn, hne)
      +h0_m: Bool.pick(Data, InitMask.has(InitMask.set(m, target), idx), {St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(x) : Word(64n)}, Unit) =
        (%Equal.sym(Bool, InitMask.has(InitMask.set(m, target), idx), InitMask.has(m, idx), ehas) :
          Bool.pick(Data, _, {St.Bytes.load64(xb1, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(x) : Word(64n)}, Unit);
         pick_data_ghost(InitMask.has(m, idx), xb0, xb1, rbp, idx, x, e0))
      (h0_m, rec(et2, hfr, hrr))

def locals_match.of_ghost_put(+xb0: XM.Bytes, +xb1: XM.Bytes, +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>,
  +m: InitMask, +idx: U32, +off: U32, +target: U32, +lim: U32, +v: Sx.Wasm.Value,
  +hn: {U32.is_lt(InitMask.n(m), 4294967295) == True{} : Bool},
  +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool},
  +et: {U32.to_nat(target) == Nat.add(U32.to_nat(idx), U32.to_nat(off)) : Nat},
  hf: Op.LocalsFit(idx, locs, lim),
  hr: Iv.LocalsRel(xb1, rbp, idx, Ex.Wasm.put(Sx.Wasm.Value, GhostLocals(xb0, rbp, locs, m, idx), off, v))) ->
  LocalsMatch(xb1, rbp, Ex.Wasm.put(Sx.Wasm.Value, locs, off, v), InitMask.set(m, target), idx):
  match locs hf hr:
    case Nil{} _ _: Unit{}
    case Con{+x, +rest} pf hr0:
      (h0, hfr) = pf
      locals_match.of_ghost_put.if(U32.is_zero(off), xb0, xb1, rbp, x, rest, m, idx, off, target, lim, v, {==}, hn, hlim, et, h0, hfr, hr0,
        et2 => hf2 => hr2 => locals_match.of_ghost_put(xb0, xb1, rbp, rest, m, U32.inc(idx), U32.sub(off, 1), target, lim, v, hn, hlim, et2, hf2, hr2))

# LocalsMatch preservation across BelowEq, CallMemEq, and function entry
def locals_match.one_load_eq(b: Bool, +xb0: XM.Bytes, +xb1: XM.Bytes, +a: Word(64n), +v: Sx.Wasm.Value,
  eq: {St.Bytes.load64(xb1, a) == St.Bytes.load64(xb0, a) : Word(64n)},
  h: Bool.pick(Data, b, {St.Bytes.load64(xb0, a) == St.Val64(v) : Word(64n)}, Unit)) ->
  Bool.pick(Data, b, {St.Bytes.load64(xb1, a) == St.Val64(v) : Word(64n)}, Unit):
  match b h:
    case True{} h0: Equal.trans(Word(64n), St.Bytes.load64(xb1, a), St.Bytes.load64(xb0, a), St.Val64(v), eq, h0)
    case False{} _: Unit{}

def locals_match.below(+x0: XM.Bytes, +x1: XM.Bytes, +rbp: Word(64n), +lim: U32, locs: List<&2, Sx.Wasm.Value>, +m: InitMask, +idx: U32,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool},
  hf: Op.LocalsFit(idx, locs, lim), hl: LocalsMatch(x0, rbp, locs, m, idx),
  +hb: Op.BelowEq(x0, x1, Iv.SlotAddr(rbp, U32.inc(lim)))) ->
  LocalsMatch(x1, rbp, locs, m, idx):
  match locs hf hl:
    case Nil{} _ _: Unit{}
    case Con{+v, +rest} pf pl:
      (h0, hfr) = pf
      (l0, lr) = pl
      +sl = Ob.Local.slot(idx)
      +hgt = Op.slot_addr.lt_of_gt(rbp, sl, U32.inc(lim), hhi, XMm.u32.lt.inc_lt(idx, lim, h0, hlim))
      +eq = Op.below.load64_gt(x0, x1, Iv.SlotAddr(rbp, U32.inc(lim)), Iv.SlotAddr(rbp, sl), Iv.slot_addr.aligned8(rbp, sl, hal), hgt, hb)
      (locals_match.one_load_eq(InitMask.has(m, idx), x0, x1, Iv.SlotAddr(rbp, sl), v, eq, l0),
       locals_match.below(x0, x1, rbp, lim, rest, m, U32.inc(idx), hal, hhi, hlim, hfr, lr, hb))

def locals_match.call_mem(+x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n), +rbp: Word(64n), +lim: U32,
  locs: List<&2, Sx.Wasm.Value>, +m: InitMask, +idx: U32,
  +hal: St.Aligned8(rbp), +hhi: {U32.is_ge(St.Hi(rbp), 28681) == True{} : Bool}, +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool},
  +hb_le: {XW.U64.le_u(bound, Iv.SlotAddr(rbp, U32.inc(lim))) == True{} : Bool},
  hf: Op.LocalsFit(idx, locs, lim), hl: LocalsMatch(x0, rbp, locs, m, idx),
  +hc: CallMemEq(x0, x1, bound)) ->
  LocalsMatch(x1, rbp, locs, m, idx):
  match locs hf hl:
    case Nil{} _ _: Unit{}
    case Con{+v, +rest} pf pl:
      (h0, hfr) = pf
      (l0, lr) = pl
      +sl = Ob.Local.slot(idx)
      +sa = Iv.SlotAddr(rbp, sl)
      +hsa_hi: {U32.is_ge(St.Hi(sa), 28672) == True{} : Bool} =
        Op.u32.le.to_ge(St.Hi(sa), 28672, Op.u32.le.trans(28672, 28673, St.Hi(sa), {==}, Op.u32.ge.to_le(St.Hi(sa), 28673, Op.slot_addr.hi_ge(rbp, sl, hhi))))
      +hgt_m1 = Op.slot_addr.lt_of_gt(rbp, sl, U32.inc(lim), hhi, XMm.u32.lt.inc_lt(idx, lim, h0, hlim))
      +hgt = XMm.cmp.trans.le_lt(64n, bound, Iv.SlotAddr(rbp, U32.inc(lim)), sa, hb_le, hgt_m1)
      +eq = call_mem.load64_gt(x0, x1, bound, sa, Iv.slot_addr.aligned8(rbp, sl, hal), hsa_hi, hgt, hc)
      (locals_match.one_load_eq(InitMask.has(m, idx), x0, x1, sa, v, eq, l0),
       locals_match.call_mem(x0, x1, bound, rbp, lim, rest, m, U32.inc(idx), hal, hhi, hlim, hb_le, hfr, lr, hc))

def locals_match.uninit(+xb: XM.Bytes, +rbp: Word(64n), extra: List<&2, Sx.Wasm.Value>, +p: U32, +t: U32, +idx: U32, +lim: U32,
  +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool},
  +hge: {U32.is_le(p, idx) == True{} : Bool},
  hf: Op.LocalsFit(idx, extra, lim)) ->
  LocalsMatch(xb, rbp, extra, InitMask{p, t, False{}, False{}}, idx):
  match extra hf:
    case Nil{} _: Unit{}
    case Con{+v, +rest} pf:
      (h0, hfr) = pf
      +hnot_lt: {U32.is_lt(idx, p) == False{} : Bool} = u32.le.not_lt(p, idx, hge)
      +hhas_f: {InitMask.has(InitMask{p, t, False{}, False{}}, idx) == False{} : Bool} =
        (%Equal.sym(Bool, U32.is_lt(idx, p), False{}, hnot_lt) : {Bool.or(_, False{}) == False{} : Bool}; {==})
      +hidx_nc: {U32.is_lt(idx, 4294967295) == True{} : Bool} = Op.u32.lt_trans(idx, lim, 4294967295, h0, hlim)
      +hge_next: {U32.is_le(p, U32.inc(idx)) == True{} : Bool} =
        Op.u32.le.trans(p, idx, U32.inc(idx), hge, u32.lt.to_le(idx, U32.inc(idx), u32.lt.inc(idx, hidx_nc)))
      ((%Equal.sym(Bool, InitMask.has(InitMask{p, t, False{}, False{}}, idx), False{}, hhas_f) :
          Bool.pick(Data, _, {St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(v) : Word(64n)}, Unit); Unit{}),
       locals_match.uninit(xb, rbp, rest, p, t, U32.inc(idx), lim, hlim, hge_next, hfr))

def locals_match.entry(+xb: XM.Bytes, +rbp: Word(64n), args: List<&2, Sx.Wasm.Value>, +extra: List<&2, Sx.Wasm.Value>,
  +p: U32, +t: U32, +idx: U32, +lim: U32,
  +hlim: {U32.is_lt(lim, 4294967295) == True{} : Bool},
  +ep: {U32.to_nat(p) == Nat.add(U32.to_nat(idx), List.length(&2, Sx.Wasm.Value, args)) : Nat},
  hf: Op.LocalsFit(idx, K.app(Sx.Wasm.Value, args, extra), lim),
  hl: Iv.LocalsRel(xb, rbp, idx, args)) ->
  LocalsMatch(xb, rbp, K.app(Sx.Wasm.Value, args, extra), InitMask{p, t, False{}, False{}}, idx):
  match args ep hf hl:
    case Nil{} ep0 hf0 _:
      +ep_idx: {p == idx : U32} =
        Equal.trans(U32, p, U32.from_nat(U32.to_nat(p)), idx,
          Equal.sym(U32, U32.from_nat(U32.to_nat(p)), p, Op.u32.from_to_nat(p)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(p)), U32.from_nat(U32.to_nat(idx)), idx,
            Equal.cong(Nat, U32, q => U32.from_nat(q), U32.to_nat(p), U32.to_nat(idx),
              Equal.trans(Nat, U32.to_nat(p), Nat.add(U32.to_nat(idx), 0n), U32.to_nat(idx), ep0, K.add.zero(U32.to_nat(idx)))),
            Op.u32.from_to_nat(idx)))
      +hge: {U32.is_le(p, idx) == True{} : Bool} = (%Equal.sym(U32, p, idx, ep_idx) : {U32.is_le(_, idx) == True{} : Bool}; Op.u32.le.refl(idx))
      locals_match.uninit(xb, rbp, extra, p, t, idx, lim, hlim, hge, hf0)
    case Con{+v, +rest} ep0 pf pl:
      (h0, hfr) = pf
      (e0, hlr) = pl
      +hidx_nc: {U32.is_lt(idx, 4294967295) == True{} : Bool} = Op.u32.lt_trans(idx, lim, 4294967295, h0, hlim)
      +ep2: {U32.to_nat(p) == Nat.add(U32.to_nat(U32.inc(idx)), List.length(&2, Sx.Wasm.Value, rest)) : Nat} =
        Equal.trans(Nat, U32.to_nat(p), Nat.add(U32.to_nat(idx), 1n+List.length(&2, Sx.Wasm.Value, rest)), Nat.add(U32.to_nat(U32.inc(idx)), List.length(&2, Sx.Wasm.Value, rest)), ep0,
          Equal.trans(Nat, Nat.add(U32.to_nat(idx), 1n+List.length(&2, Sx.Wasm.Value, rest)), 1n+Nat.add(U32.to_nat(idx), List.length(&2, Sx.Wasm.Value, rest)), Nat.add(U32.to_nat(U32.inc(idx)), List.length(&2, Sx.Wasm.Value, rest)),
            K.add.succ(U32.to_nat(idx), List.length(&2, Sx.Wasm.Value, rest)),
            Equal.cong(Nat, Nat, q => Nat.add(q, List.length(&2, Sx.Wasm.Value, rest)), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)), Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), In.u32.inc.to_nat(idx, hidx_nc)))))
      (pick_data_eq(InitMask.has(InitMask{p, t, False{}, False{}}, idx), xb, rbp, idx, v, e0),
       locals_match.entry(xb, rbp, rest, extra, p, t, U32.inc(idx), lim, hlim, ep2, hfr, hlr))

# DefInit and CallArityOk predicates
def DefInit(xs: List<&2, Em.Instr>, +m: InitMask) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{Em.Instr.get{i}, rest}:
      InitMask.has(m, i) && DefInit(rest, m)
    case Con{Em.Instr.set{i}, rest}:
      DefInit(rest, InitMask.set(m, i))
    case Con{Em.Instr.tee{i}, rest}:
      DefInit(rest, InitMask.set(m, i))
    case Con{Em.Instr.if{a, b}, rest}:
      DefInit(a, m) && (DefInit(b, m) && DefInit(rest, m))
    case Con{Em.Instr.when{a}, rest}:
      DefInit(a, m) && DefInit(rest, m)
    case Con{_, rest}:
      DefInit(rest, m)

def bool.impl(a: Bool, b: Bool) -> Bool:
  match a:
    case False{}: True{}
    case True{}: b

def bool.impl.refl(a: Bool) -> {bool.impl(a, a) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def bool.impl.trans(a: Bool, b: Bool, c: Bool, hab: {bool.impl(a, b) == True{} : Bool}, hbc: {bool.impl(b, c) == True{} : Bool}) ->
  {bool.impl(a, c) == True{} : Bool}:
  match a b c hab hbc:
    case False{} _ _ _ _: {==}
    case True{} True{} _ _ h: h
    case True{} False{} _ hf _: K.ff({c == True{} : Bool}, hf)

def bool.impl.or_r(a: Bool, b: Bool) -> {bool.impl(a, Bool.or(a, b)) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def MaskLe(m1: InitMask, m2: InitMask) -> Data:
  match m1 m2:
    case InitMask{n1, t1, ht1, hh1} InitMask{n2, t2, ht2, hh2}:
      K.P2({t1 == t2 : U32},
      K.P2({U32.is_le(n1, n2) == True{} : Bool},
      K.P2({bool.impl(ht1, ht2) == True{} : Bool},
           {bool.impl(hh1, hh2) == True{} : Bool})))

def mask_le.refl(m: InitMask) -> MaskLe(m, m):
  match m:
    case InitMask{+n, _, +ht, +hh}:
      ({==}, (Op.u32.le.refl(n), (bool.impl.refl(ht), bool.impl.refl(hh))))

def mask_le.trans(m1: InitMask, m2: InitMask, m3: InitMask, h12: MaskLe(m1, m2), h23: MaskLe(m2, m3)) -> MaskLe(m1, m3):
  match m1 m2 m3 h12 h23:
    case InitMask{+n1, +t1, +ht1, +hh1} InitMask{+n2, +t2, +ht2, +hh2} InitMask{+n3, +t3, +ht3, +hh3} p12 p23:
      (et12, (en12, (eht12, ehh12))) = p12
      (et23, (en23, (eht23, ehh23))) = p23
      (Equal.trans(U32, t1, t2, t3, et12, et23),
       (Op.u32.le.trans(n1, n2, n3, en12, en23),
        (bool.impl.trans(ht1, ht2, ht3, eht12, eht23),
         bool.impl.trans(hh1, hh2, hh3, ehh12, ehh23))))

def mask_le.set.if(eq: Bool, +n: U32, +hn: {U32.is_lt(n, 4294967295) == True{} : Bool}) ->
  {U32.is_le(n, Bool.pick(U32, eq, U32.inc(n), n)) == True{} : Bool}:
  match eq:
    case True{}: u32.lt.to_le(n, U32.inc(n), u32.lt.inc(n, hn))
    case False{}: Op.u32.le.refl(n)

def mask_le.set(m: InitMask, +i: U32, +hn: {U32.is_lt(InitMask.n(m), 4294967295) == True{} : Bool}) ->
  MaskLe(m, InitMask.set(m, i)):
  match m hn:
    case InitMask{+n, +t, +ht, +hh} hn0:
      ({==}, (mask_le.set.if(U32.is_eq(i, n), n, hn0), (bool.impl.or_r(ht, U32.is_eq(i, t)), bool.impl.or_r(hh, U32.is_eq(i, U32.inc(t))))))

def bool.or_true_of(a: Bool, b: Bool, c: Bool, d: Bool,
  hac: {a == True{} : Bool} -> {c == True{} : Bool},
  hbd: {b == True{} : Bool} -> {d == True{} : Bool},
  hab: {Bool.or(a, b) == True{} : Bool}) -> {Bool.or(c, d) == True{} : Bool}:
  match a c hab:
    case True{} _ _:
      %Equal.sym(Bool, c, True{}, hac({==})) : {Bool.or(_, d) == True{} : Bool}
      {==}
    case False{} True{} _: {==}
    case False{} False{} hb: hbd(hb)

def bool.and_impl(a: Bool, b: Bool, +x: Bool, hi: {bool.impl(a, b) == True{} : Bool}, h: {Bool.and(a, x) == True{} : Bool}) ->
  {Bool.and(b, x) == True{} : Bool}:
  match a hi h:
    case False{} _ hf: K.ff({Bool.and(b, x) == True{} : Bool}, hf)
    case True{} hb hx:
      %Equal.sym(Bool, b, True{}, hb) : {Bool.and(_, x) == True{} : Bool}
      hx

def mask_le.has.go(+n1: U32, +t1: U32, +ht1: Bool, +hh1: Bool, +n2: U32, +t2: U32, +ht2: Bool, +hh2: Bool, +i: U32,
  +et: {t1 == t2 : U32}, +en: {U32.is_le(n1, n2) == True{} : Bool},
  +eht: {bool.impl(ht1, ht2) == True{} : Bool}, +ehh: {bool.impl(hh1, hh2) == True{} : Bool},
  h0: {InitMask.has(InitMask{n1, t1, ht1, hh1}, i) == True{} : Bool}) ->
  {InitMask.has(InitMask{n2, t2, ht2, hh2}, i) == True{} : Bool}:
  bool.or_true_of(U32.is_lt(i, n1), Bool.or(Bool.and(ht1, U32.is_eq(i, t1)), Bool.and(hh1, U32.is_eq(i, U32.inc(t1)))),
    U32.is_lt(i, n2), Bool.or(Bool.and(ht2, U32.is_eq(i, t2)), Bool.and(hh2, U32.is_eq(i, U32.inc(t2)))),
    hlt => Op.u32.lt_le_lt(i, n1, n2, hlt, en),
    hrest => bool.or_true_of(Bool.and(ht1, U32.is_eq(i, t1)), Bool.and(hh1, U32.is_eq(i, U32.inc(t1))),
      Bool.and(ht2, U32.is_eq(i, t2)), Bool.and(hh2, U32.is_eq(i, U32.inc(t2))),
      h1 => (%et : {Bool.and(ht2, U32.is_eq(i, _)) == True{} : Bool}; bool.and_impl(ht1, ht2, U32.is_eq(i, t1), eht, h1)),
      h2 => (%et : {Bool.and(hh2, U32.is_eq(i, U32.inc(_))) == True{} : Bool}; bool.and_impl(hh1, hh2, U32.is_eq(i, U32.inc(t1)), ehh, h2)),
      hrest),
    h0)

def mask_le.has(m1: InitMask, m2: InitMask, +i: U32, hm: MaskLe(m1, m2), h: {InitMask.has(m1, i) == True{} : Bool}) ->
  {InitMask.has(m2, i) == True{} : Bool}:
  match m1 m2 hm h:
    case InitMask{+n1, +t1, +ht1, +hh1} InitMask{+n2, +t2, +ht2, +hh2} p h0:
      (et, (en, (eht, ehh))) = p
      mask_le.has.go(n1, t1, ht1, hh1, n2, t2, ht2, hh2, i, et, en, eht, ehh, h0)

def locals_match.weaken.one(b: Bool, +xb: XM.Bytes, +rbp: Word(64n), +v: Sx.Wasm.Value,
  +m1: InitMask, +m2: InitMask, +idx: U32,
  eb: {InitMask.has(m1, idx) == b : Bool}, hm: MaskLe(m1, m2),
  h0: Bool.pick(Data, InitMask.has(m2, idx), {St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(v) : Word(64n)}, Unit)) ->
  Bool.pick(Data, b, {St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(v) : Word(64n)}, Unit):
  match b eb:
    case False{} _: Unit{}
    case True{} eb1:
      %mask_le.has(m1, m2, idx, hm, eb1) : Bool.pick(Data, _, {St.Bytes.load64(xb, Iv.SlotAddr(rbp, Ob.Local.slot(idx))) == St.Val64(v) : Word(64n)}, Unit)
      h0

def locals_match.weaken(+xb: XM.Bytes, +rbp: Word(64n), locs: List<&2, Sx.Wasm.Value>,
  +m1: InitMask, +m2: InitMask, +idx: U32, +hm: MaskLe(m1, m2),
  hl: LocalsMatch(xb, rbp, locs, m2, idx)) -> LocalsMatch(xb, rbp, locs, m1, idx):
  match locs hl:
    case Nil{} _: Unit{}
    case Con{+v, +rest} p:
      (h0, hr) = p
      (locals_match.weaken.one(InitMask.has(m1, idx), xb, rbp, v, m1, m2, idx, {==}, hm, h0),
       locals_match.weaken(xb, rbp, rest, m1, m2, U32.inc(idx), hm, hr))


def Jump.idx(f: Nt.Fn, +n: Nu.Nums) -> U32:
  match f:
    case Nt.Fn.def{s, k, u}: Nu.Fun(n, s, k, u)
    case Nt.Fn.rt{u}: U32.from_nat(u)

def Ty.arity_eq(t: Maybe<&2, It.Ty>, k: U32) -> Bool:
  match t:
    case Some{It.Ty{p, _}}: Nat.is_eq(p, U32.to_nat(k))
    case None{}: False{}

def CallArityOk(xs: List<&2, Em.Instr>, +n: Nu.Nums, +cn: V.Cn) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{Em.Instr.load{off}, rest}:
      U32.is_lt(off, 2147483648) && CallArityOk(rest, n, cn)
    case Con{Em.Instr.store{off}, rest}:
      U32.is_lt(off, 2147483648) && CallArityOk(rest, n, cn)
    case Con{Em.Instr.lab{k}, rest}:
      Fx.is_cut(Nu.Lab(n, k)) && CallArityOk(rest, n, cn)
    case Con{Em.Instr.ref{_, s, k, u}, rest}:
      Fx.is_cut(Nu.Fun(n, s, k, u)) && CallArityOk(rest, n, cn)
    case Con{Em.Instr.call{f, k}, rest}:
      Ty.arity_eq(V.Cn.sig(cn, f), k) && CallArityOk(rest, n, cn)
    case Con{Em.Instr.jump{f, k}, rest}:
      Ty.arity_eq(V.Cn.sig(cn, Jump.idx(f, n)), k) && CallArityOk(rest, n, cn)
    case Con{Em.Instr.goto{t}, rest}:
      U32.is_le(2, t) && CallArityOk(rest, n, cn)
    case Con{Em.Instr.if{a, b}, rest}:
      CallArityOk(a, n, cn) && (CallArityOk(b, n, cn) && CallArityOk(rest, n, cn))
    case Con{Em.Instr.when{a}, rest}:
      CallArityOk(a, n, cn) && CallArityOk(rest, n, cn)
    case Con{_, rest}:
      CallArityOk(rest, n, cn)

# ---------------------------------------------------------------------------
# 4. DepthOk, SpillsFit, StackTyped, SlotsAt, SlotInv, FnWorld
# ---------------------------------------------------------------------------

def u32.max.ge_l.if(lt: Bool, +a: U32, +b: U32, e: {U32.is_lt(a, b) == lt : Bool}) ->
  {U32.is_le(a, Bool.pick(U32, lt, b, a)) == True{} : Bool}:
  match lt:
    case True{}: u32.lt.to_le(a, b, e)
    case False{}: Op.u32.le.refl(a)

def u32.max.ge_l(a: U32, b: U32) -> {U32.is_le(a, U32.max(a, b)) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      u32.max.ge_l.if(U32.is_lt(U32{wa}, U32{wb}), U32{wa}, U32{wb}, {==})

def nat.not_lt.le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+_ hf: K.ft({False{} == True{} : Bool}, hf)
    case 1n+_ 0n _: {==}
    case 1n+pa 1n+pb h0: nat.not_lt.le(pa, pb, h0)

def u32.max.ge_r.if(lt: Bool, +a: U32, +b: U32, e: {U32.is_lt(a, b) == lt : Bool}) ->
  {U32.is_le(b, Bool.pick(U32, lt, b, a)) == True{} : Bool}:
  match lt:
    case True{}: Op.u32.le.refl(b)
    case False{}:
      %Equal.sym(Bool, U32.is_le(b, a), Nat.is_le(U32.to_nat(b), U32.to_nat(a)), u32.le.to_nat_eq(b, a)) : {_ == True{} : Bool}
      nat.not_lt.le(U32.to_nat(a), U32.to_nat(b), (%u32.lt.to_nat_eq(a, b) : {_ == False{} : Bool}; e))

def u32.max.ge_r(a: U32, b: U32) -> {U32.is_le(b, U32.max(a, b)) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      u32.max.ge_r.if(U32.is_lt(U32{wa}, U32{wb}), U32{wa}, U32{wb}, {==})

def depth.op.peak(op: Em.Opcode, +d: U32, +p: U32, +ps: U32) ->
  {Ob.Depth.peak(Ob.Opcode.depth(op, d, p, ps)) == p : U32}:
  match op:
    case Em.Opcode.unreachable{}: {==}
    case Em.Opcode.return{}: {==}
    case Em.Opcode.select{}: {==}
    case Em.Opcode.eqz{}: {==}
    case Em.Opcode.eqz32{}: {==}
    case Em.Opcode.wrap{}: {==}
    case Em.Opcode.extend{}: {==}
    case Em.Opcode.extend_s{}: {==}
    case Em.Opcode.add{}: {==}
    case Em.Opcode.sub{}: {==}
    case Em.Opcode.mul{}: {==}
    case Em.Opcode.div{}: {==}
    case Em.Opcode.rem{}: {==}
    case Em.Opcode.and{}: {==}
    case Em.Opcode.or{}: {==}
    case Em.Opcode.xor{}: {==}
    case Em.Opcode.shl{}: {==}
    case Em.Opcode.shr{}: {==}
    case Em.Opcode.eq{}: {==}
    case Em.Opcode.lt{}: {==}
    case Em.Opcode.ge{}: {==}
    case Em.Opcode.ge_s{}: {==}
    case Em.Opcode.add32{}: {==}
    case Em.Opcode.sub32{}: {==}
    case Em.Opcode.mul32{}: {==}
    case Em.Opcode.and32{}: {==}
    case Em.Opcode.or32{}: {==}
    case Em.Opcode.shl32{}: {==}
    case Em.Opcode.shr32{}: {==}

def depth.peak.mono(xs: List<&2, Em.Instr>, st: Ob.Depth) ->
  {U32.is_le(Ob.Depth.peak(st), Ob.Depth.peak(Ob.Code.depth(xs, st))) == True{} : Bool}:
  match xs st:
    case Nil{} Ob.Depth{_, +p, _}: Op.u32.le.refl(p)
    case Con{Em.Instr.op{+op}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Opcode.depth(op, d, p, ps)
      %depth.op.peak(op, d, p, ps) : {U32.is_le(_, Ob.Depth.peak(Ob.Code.depth(rest, s1))) == True{} : Bool}
      depth.peak.mono(rest, s1)
    case Con{Em.Instr.i64{_, _}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(p, U32.max(U32.inc(d), p), Ob.Depth.peak(Ob.Code.depth(rest, s1)), u32.max.ge_r(U32.inc(d), p), depth.peak.mono(rest, s1))
    case Con{Em.Instr.mask{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(p, U32.max(U32.inc(d), p), Ob.Depth.peak(Ob.Code.depth(rest, s1)), u32.max.ge_r(U32.inc(d), p), depth.peak.mono(rest, s1))
    case Con{Em.Instr.ctor{_, _, _}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(p, U32.max(U32.inc(d), p), Ob.Depth.peak(Ob.Code.depth(rest, s1)), u32.max.ge_r(U32.inc(d), p), depth.peak.mono(rest, s1))
    case Con{Em.Instr.kind{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(p, U32.max(U32.inc(d), p), Ob.Depth.peak(Ob.Code.depth(rest, s1)), u32.max.ge_r(U32.inc(d), p), depth.peak.mono(rest, s1))
    case Con{Em.Instr.lab{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(p, U32.max(U32.inc(d), p), Ob.Depth.peak(Ob.Code.depth(rest, s1)), u32.max.ge_r(U32.inc(d), p), depth.peak.mono(rest, s1))
    case Con{Em.Instr.ref{_, _, _, _}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(p, U32.max(U32.inc(d), p), Ob.Depth.peak(Ob.Code.depth(rest, s1)), u32.max.ge_r(U32.inc(d), p), depth.peak.mono(rest, s1))
    case Con{Em.Instr.i32{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(p, U32.max(U32.inc(d), p), Ob.Depth.peak(Ob.Code.depth(rest, s1)), u32.max.ge_r(U32.inc(d), p), depth.peak.mono(rest, s1))
    case Con{Em.Instr.get{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(p, U32.max(U32.inc(d), p), Ob.Depth.peak(Ob.Code.depth(rest, s1)), u32.max.ge_r(U32.inc(d), p), depth.peak.mono(rest, s1))
    case Con{Em.Instr.set{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, Ob.Ps.inc(ps)})
    case Con{Em.Instr.tee{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.reg{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(p, U32.max(U32.inc(d), p), Ob.Depth.peak(Ob.Code.depth(rest, s1)), u32.max.ge_r(U32.inc(d), p), depth.peak.mono(rest, s1))
    case Con{Em.Instr.reg_set{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps})
    case Con{Em.Instr.load{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.store{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.load8{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.store8{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.grow{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.flat_load{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.flat_store{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.flat_grow{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.call{_, +k}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(U32.sub(d, k)), p, Ob.Ps.inc(ps))
      Op.u32.le.trans(p, U32.max(U32.inc(U32.sub(d, k)), p), Ob.Depth.peak(Ob.Code.depth(rest, s1)), u32.max.ge_r(U32.inc(U32.sub(d, k)), p), depth.peak.mono(rest, s1))
    case Con{Em.Instr.jump{_, _}, +rest} Ob.Depth{_, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{0, p, ps})
    case Con{Em.Instr.goto{_}, +rest} Ob.Depth{_, +p, +ps}:
      depth.peak.mono(rest, Ob.Depth{0, p, ps})
    case Con{Em.Instr.if{+a, +b}, +rest} Ob.Depth{+d, +p, +ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +s3 = Ob.Depth.set(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2))
      Op.u32.le.trans(p, Ob.Depth.peak(s1), Ob.Depth.peak(Ob.Code.depth(rest, s3)),
        depth.peak.mono(a, Ob.Depth{d0, p, ps}),
        Op.u32.le.trans(Ob.Depth.peak(s1), Ob.Depth.peak(s2), Ob.Depth.peak(Ob.Code.depth(rest, s3)),
          depth.peak.mono(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}),
          Op.u32.le.trans(Ob.Depth.peak(s2), U32.max(d, Ob.Depth.peak(s2)), Ob.Depth.peak(Ob.Code.depth(rest, s3)),
            u32.max.ge_r(d, Ob.Depth.peak(s2)), depth.peak.mono(rest, s3))))
    case Con{Em.Instr.when{+a}, +rest} Ob.Depth{+d, +p, +ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      Op.u32.le.trans(p, Ob.Depth.peak(s1), Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})),
        depth.peak.mono(a, Ob.Depth{d0, p, ps}),
        depth.peak.mono(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}))

def nat.sub.mono_l(a: Nat, b: Nat, c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, c), Nat.sub(b, c)) == True{} : Bool}:
  match a b c h:
    case _ _ 0n h0: h0
    case 0n 0n 1n+_ _: {==}
    case 0n 1n++pb 1n++pc _: K.le.of_zero(Nat.sub(pb, pc))
    case 1n++pa 0n 1n++pc hf: K.ff({Nat.is_le(Nat.sub(pa, pc), 0n) == True{} : Bool}, hf)
    case 1n+pa 1n+pb 1n+pc h0: nat.sub.mono_l(pa, pb, pc, h0)

def spills_of.mono.if(la: Bool, lb: Bool, +a: U32, +b: U32,
  ea: {U32.is_lt(8, a) == la : Bool}, eb: {U32.is_lt(8, b) == lb : Bool},
  hab: {U32.is_le(a, b) == True{} : Bool}) ->
  {U32.is_le(Ob.If.u32(la, u => U32.sub(a, 8), u => 0), Ob.If.u32(lb, u => U32.sub(b, 8), u => 0)) == True{} : Bool}:
  match la lb:
    case False{} False{}: {==}
    case False{} True{}:
      %Equal.sym(Bool, U32.is_le(0, U32.sub(b, 8)), Nat.is_le(0n, U32.to_nat(U32.sub(b, 8))), u32.le.to_nat_eq(0, U32.sub(b, 8))) : {_ == True{} : Bool}
      K.le.of_zero(U32.to_nat(U32.sub(b, 8)))
    case True{} False{}:
      +h8b: {U32.is_lt(8, b) == True{} : Bool} = Op.u32.lt_le_lt(8, a, b, ea, hab)
      K.ff({U32.is_le(U32.sub(a, 8), 0) == True{} : Bool}, Equal.trans(Bool, False{}, U32.is_lt(8, b), True{}, Equal.sym(Bool, U32.is_lt(8, b), False{}, eb), h8b))
    case True{} True{}:
      +ha8: {Nat.is_le(8n, U32.to_nat(a)) == True{} : Bool} = Ct.nat.lt.to_le(8n, U32.to_nat(a), (%u32.lt.to_nat_eq(8, a) : {_ == True{} : Bool}; ea))
      +hb8: {Nat.is_le(8n, U32.to_nat(b)) == True{} : Bool} = Ct.nat.lt.to_le(8n, U32.to_nat(b), (%u32.lt.to_nat_eq(8, b) : {_ == True{} : Bool}; eb))
      +hab_n: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool} = (%u32.le.to_nat_eq(a, b) : {_ == True{} : Bool}; hab)
      %Equal.sym(Bool, U32.is_le(U32.sub(a, 8), U32.sub(b, 8)), Nat.is_le(U32.to_nat(U32.sub(a, 8)), U32.to_nat(U32.sub(b, 8))), u32.le.to_nat_eq(U32.sub(a, 8), U32.sub(b, 8))) : {_ == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat(U32.sub(a, 8)), Nat.sub(U32.to_nat(a), 8n), Op.u32.sub.to_nat(a, 8, ha8)) : {Nat.is_le(_, U32.to_nat(U32.sub(b, 8))) == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat(U32.sub(b, 8)), Nat.sub(U32.to_nat(b), 8n), Op.u32.sub.to_nat(b, 8, hb8)) : {Nat.is_le(Nat.sub(U32.to_nat(a), 8n), _) == True{} : Bool}
      nat.sub.mono_l(U32.to_nat(a), U32.to_nat(b), 8n, hab_n)

def spills_of.mono(+a: U32, +b: U32, hab: {U32.is_le(a, b) == True{} : Bool}) ->
  {U32.is_le(Ob.Spills.of(a), Ob.Spills.of(b)) == True{} : Bool}:
  spills_of.mono.if(U32.is_lt(8, a), U32.is_lt(8, b), a, b, {==}, {==}, hab)

def spills_fit.of_le(+m: U32, +peak: U32, +d: U32,
  hnc: {H.carry(m, Ob.Spills.of(peak)) == False{} : Bool},
  hlt: {U32.is_lt(U32.add(m, Ob.Spills.of(peak)), 4294967294) == True{} : Bool},
  hd: {U32.is_le(d, peak) == True{} : Bool}) ->
  Op.SpillsFit(Ob.Ctx{m, Ob.Spills.of(peak)}, d):
  (hnc, (hlt, spills_of.mono(d, peak, hd)))

# StackTyped: exact i64/i32 correspondence with T.As.typed's vs: List<&2, Bool>
def ValTyped(v: Sx.Wasm.Value, w: Bool) -> Data:
  match v w:
    case Sx.Wasm.Value.i64{_} True{}: Unit
    case Sx.Wasm.Value.i32{_} False{}: Unit
    case _ _: Empty

def StackTyped(stk: List<&2, Sx.Wasm.Value>, vs: List<&2, Bool>) -> Data:
  match stk vs:
    case Nil{} Nil{}: Unit
    case Con{v, r1} Con{w, r2}: K.P2(ValTyped(v, w), StackTyped(r1, r2))
    case _ _: Empty

def stack_typed.len(stk: List<&2, Sx.Wasm.Value>, vs: List<&2, Bool>, h: StackTyped(stk, vs)) ->
  {List.length(&2, Sx.Wasm.Value, stk) == List.length(&2, Bool, vs) : Nat}:
  match stk vs h:
    case Nil{} Nil{} _: {==}
    case Con{_, +r1} Con{_, +r2} p:
      (_, hr) = p
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Value, r1), List.length(&2, Bool, r2), stack_typed.len(r1, r2, hr))
    case Nil{} Con{_, +r2} e: Empty.absurd({0n == 1n+List.length(&2, Bool, r2) : Nat}, e)
    case Con{_, +r1} Nil{} e: Empty.absurd({1n+List.length(&2, Sx.Wasm.Value, r1) == 0n : Nat}, e)

def stack_typed.app(s1: List<&2, Sx.Wasm.Value>, v1: List<&2, Bool>, +s2: List<&2, Sx.Wasm.Value>, +v2: List<&2, Bool>,
  h1: StackTyped(s1, v1), h2: StackTyped(s2, v2)) ->
  StackTyped(K.app(Sx.Wasm.Value, s1, s2), K.app(Bool, v1, v2)):
  match s1 v1 h1:
    case Nil{} Nil{} _: h2
    case Con{_, +r1} Con{_, +r2} p:
      (hv, hr) = p
      (hv, stack_typed.app(r1, r2, s2, v2, hr, h2))
    case Nil{} Con{w, r2} e: Empty.absurd(StackTyped(s2, Con{w, K.app(Bool, r2, v2)}), e)
    case Con{v, r1} Nil{} e: Empty.absurd(StackTyped(Con{v, K.app(Sx.Wasm.Value, r1, s2)}, v2), e)

# SlotsAt, SlotInv, FnWorld
def Seen.locals(r: Em.Seen) -> U32:
  match r:
    case Em.Seen{m, _}: m

def Slot.code(s: Sl.Slot, +n: Nu.Nums) -> Bs():
  match s:
    case Sl.Slot.empty{}: [Sd.Byte.from_u32(15), Sd.Byte.from_u32(11)]
    case Sl.Slot.fun{d}: Xe.Body.bytes(Em.Fun.put(d), n, Nil{})
    case Sl.Slot.alloc{}: Xe.Body.bytes(Md.Export.alloc(), n, Nil{})
    case Sl.Slot.run{}: Xe.Body.bytes(Md.Export.run(), n, Nil{})
    case Sl.Slot.save{}: Xe.Body.bytes(Md.Export.save(), n, Nil{})
    case Sl.Slot.load{}: Xe.Body.bytes(Md.Export.load(), n, Nil{})

def Slot.init_mask(s: Sl.Slot) -> InitMask:
  match s:
    case Sl.Slot.fun{Nt.Fun{_, +k, +c}}:
      +w = U32.from_nat(k)
      InitMask{w, Seen.locals(Em.Ins.seen(c, w, Em.Seen{0, False{}})), False{}, False{}}
    case Sl.Slot.alloc{}: InitMask{1, 1, False{}, False{}}
    case Sl.Slot.run{}: InitMask{2, 2, False{}, False{}}
    case Sl.Slot.save{}: InitMask{1, 1, False{}, False{}}
    case Sl.Slot.load{}: InitMask{1, 1, False{}, False{}}
    case Sl.Slot.empty{}: InitMask{1, 1, False{}, False{}}

def SlotsAt(+e: Mc.Env, +xb: XM.Bytes, ss: List<&2, Sl.Slot>, +n: Nu.Nums, +va: Word(64n), +idx: U32) -> Data:
  match ss:
    case Nil{}: Unit
    case Con{s, rest}:
      +code_va = Word.add(64n, va, XW.U64.from_nat(16n))
      +next_va = Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), Lb.Slot.piece(s, n, Nil{}))))
      K.P2(Iv.FnEntry(xb, idx, code_va, Lb.Slot.t_out(s)),
      K.P2(Mc.CodeSpan(Slot.code(s, n), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), code_va),
           SlotsAt(e, xb, rest, n, next_va, U32.inc(idx))))

# Fast O(32) binary lemmas for FnTab indices (no unary 2^31 reduction!)
def u32.inc.to_nat_of_fits(+idx: U32, hfit: {N.fits(32n, 1n+U32.to_nat(idx)) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(idx)) == 1n+U32.to_nat(idx) : Nat}:
  +e0: {idx == U32{N.from(32n, U32.to_nat(idx))} : U32} =
    Equal.trans(U32, idx, U32.from_nat(U32.to_nat(idx)), U32{N.from(32n, U32.to_nat(idx))},
      Equal.sym(U32, U32.from_nat(U32.to_nat(idx)), idx, Op.u32.from_to_nat(idx)),
      N.u32.from(U32.to_nat(idx)))
  %Equal.sym(U32, idx, U32{N.from(32n, U32.to_nat(idx))}, e0) : {U32.to_nat(U32.inc(_)) == 1n+U32.to_nat(idx) : Nat}
  N.fits.eq(32n, 1n+U32.to_nat(idx), hfit)

def shl_put.zero(k: Nat) -> {Word.shl.put(k, False{}, Word.zero(k)) == Word.zero(k) : Word(k)}:
  match k:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.shl.put(p, False{}, Word.zero(p)), Word.zero(p), shl_put.zero(p))

def add_succ(n: Nat, +k: Nat) -> {Nat.add(n, 1n+k) == 1n+Nat.add(n, k) : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+k), 1n+Nat.add(p, k), add_succ(p, k))

def nat.pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def nat.eq.zero_succ(+p: Nat, e: {0n == 1n+p : Nat}) -> {True{} == False{} : Bool}:
  Equal.cong(Nat, Bool, z => Nat.is_eq(0n, z), 0n, 1n+p, e)

def nat.eq.succ_zero(+p: Nat, e: {1n+p == 0n : Nat}) -> {True{} == False{} : Bool}:
  Equal.sym(Bool, False{}, True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(0n, z), 1n+p, 0n, e))

def word.cast(m1: Nat, m2: Nat, e: {m1 == m2 : Nat}, w: Word(m1)) -> Word(m2):
  match m1 m2 e w:
    case 0n 0n _ WNil{}: WNil{}
    case 1n+p1 1n+p2 e0 WCon{b, t}:
      WCon{b, word.cast(p1, p2, Equal.cong(Nat, Nat, z => nat.pred(z), 1n+p1, 1n+p2, e0), t)}
    case 0n 1n+p2 e0 WNil{}:
      K.ff(Word(1n+p2), Equal.sym(Bool, True{}, False{}, nat.eq.zero_succ(p2, e0)))
    case 1n+p1 0n e0 WCon{_, _}:
      K.ff(Word(0n), Equal.sym(Bool, True{}, False{}, nat.eq.succ_zero(p1, e0)))

def word.cast.irrel(m1: Nat, m2: Nat, e1: {m1 == m2 : Nat}, e2: {m1 == m2 : Nat}, w: Word(m1)) ->
  {word.cast(m1, m2, e1, w) == word.cast(m1, m2, e2, w) : Word(m2)}:
  match m1 m2 e1 e2 w:
    case 0n 0n _ _ WNil{}: {==}
    case 1n++p1 1n++p2 e10 e20 WCon{+b, +t}:
      +e1p = Equal.cong(Nat, Nat, z => nat.pred(z), 1n+p1, 1n+p2, e10)
      +e2p = Equal.cong(Nat, Nat, z => nat.pred(z), 1n+p1, 1n+p2, e20)
      Equal.cong(Word(p2), Word(1n+p2), z => WCon{b, z},
        word.cast(p1, p2, e1p, t), word.cast(p1, p2, e2p, t), word.cast.irrel(p1, p2, e1p, e2p, t))
    case 0n 1n++p2 e10 e20 WNil{}:
      K.ff({word.cast(0n, 1n+p2, e10, WNil{}) == word.cast(0n, 1n+p2, e20, WNil{}) : Word(1n+p2)},
        Equal.sym(Bool, True{}, False{}, nat.eq.zero_succ(p2, e10)))
    case 1n++p1 0n e10 e20 WCon{+b, +t}:
      K.ff({word.cast(1n+p1, 0n, e10, WCon{b, t}) == word.cast(1n+p1, 0n, e20, WCon{b, t}) : Word(0n)},
        Equal.sym(Bool, True{}, False{}, nat.eq.succ_zero(p1, e10)))

def word.cast.refl(m: Nat, e: {m == m : Nat}, w: Word(m)) -> {word.cast(m, m, e, w) == w : Word(m)}:
  match m e w:
    case 0n _ WNil{}: {==}
    case 1n++p e0 WCon{+b, +t}:
      +ep = Equal.cong(Nat, Nat, z => nat.pred(z), 1n+p, 1n+p, e0)
      Equal.cong(Word(p), Word(1n+p), z => WCon{b, z}, word.cast(p, p, ep, t), t, word.cast.refl(p, ep, t))

def word.cast.con(+m1: Nat, +m2: Nat, +e: {m1 == m2 : Nat}, +b: Bool, +w: Word(m1)) ->
  {word.cast(1n+m1, 1n+m2, Equal.cong(Nat, Nat, z => 1n+z, m1, m2, e), WCon{b, w}) == WCon{b, word.cast(m1, m2, e, w)} : Word(1n+m2)}:
  +ep = Equal.cong(Nat, Nat, z => nat.pred(z), 1n+m1, 1n+m2, Equal.cong(Nat, Nat, z => 1n+z, m1, m2, e))
  Equal.cong(Word(m2), Word(1n+m2), z => WCon{b, z}, word.cast(m1, m2, ep, w), word.cast(m1, m2, e, w), word.cast.irrel(m1, m2, ep, e, w))

def pad.shl.put(n: Nat, +k: Nat, b: Bool, w: Word(n)) ->
  {word.cast(Nat.add(n, 1n+k), 1n+Nat.add(n, k), add_succ(n, k), Word.shl.put(Nat.add(n, 1n+k), b, Sd.Word.pad(n, 1n+k, w))) ==
   Sd.Word.pad(1n+n, k, WCon{b, w}) : Word(1n+Nat.add(n, k))}:
  match n w:
    case 0n WNil{}:
      Equal.trans(Word(1n+k),
        word.cast(1n+k, 1n+k, {==}, WCon{b, Word.shl.put(k, False{}, Word.zero(k))}),
        WCon{b, Word.shl.put(k, False{}, Word.zero(k))},
        WCon{b, Word.zero(k)},
        word.cast.refl(1n+k, {==}, WCon{b, Word.shl.put(k, False{}, Word.zero(k))}),
        Equal.cong(Word(k), Word(1n+k), z => WCon{b, z}, Word.shl.put(k, False{}, Word.zero(k)), Word.zero(k), shl_put.zero(k)))
    case 1n++p WCon{+h, +t}:
      Equal.trans(Word(1n+(1n+Nat.add(p, k))),
        word.cast(1n+Nat.add(p, 1n+k), 1n+(1n+Nat.add(p, k)),
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+k), 1n+Nat.add(p, k), add_succ(p, k)),
          WCon{b, Word.shl.put(Nat.add(p, 1n+k), h, Sd.Word.pad(p, 1n+k, t))}),
        WCon{b, word.cast(Nat.add(p, 1n+k), 1n+Nat.add(p, k), add_succ(p, k), Word.shl.put(Nat.add(p, 1n+k), h, Sd.Word.pad(p, 1n+k, t)))},
        WCon{b, Sd.Word.pad(1n+p, k, WCon{h, t})},
        word.cast.con(Nat.add(p, 1n+k), 1n+Nat.add(p, k), add_succ(p, k), b, Word.shl.put(Nat.add(p, 1n+k), h, Sd.Word.pad(p, 1n+k, t))),
        Equal.cong(Word(1n+Nat.add(p, k)), Word(1n+(1n+Nat.add(p, k))), z => WCon{b, z},
          word.cast(Nat.add(p, 1n+k), 1n+Nat.add(p, k), add_succ(p, k), Word.shl.put(Nat.add(p, 1n+k), h, Sd.Word.pad(p, 1n+k, t))),
          Sd.Word.pad(1n+p, k, WCon{h, t}),
          pad.shl.put(p, k, h, t)))

def pad.shl1(+n: Nat, +k: Nat, +w: Word(n)) ->
  {word.cast(Nat.add(n, 1n+k), 1n+Nat.add(n, k), add_succ(n, k), Word.shl(Nat.add(n, 1n+k), Sd.Word.pad(n, 1n+k, w))) ==
   Sd.Word.pad(1n+n, k, WCon{False{}, w}) : Word(1n+Nat.add(n, k))}:
  Equal.trans(Word(1n+Nat.add(n, k)),
    word.cast(Nat.add(n, 1n+k), 1n+Nat.add(n, k), add_succ(n, k), Word.shl(Nat.add(n, 1n+k), Sd.Word.pad(n, 1n+k, w))),
    word.cast(Nat.add(n, 1n+k), 1n+Nat.add(n, k), add_succ(n, k), Word.shl.put(Nat.add(n, 1n+k), False{}, Sd.Word.pad(n, 1n+k, w))),
    Sd.Word.pad(1n+n, k, WCon{False{}, w}),
    Equal.cong(Word(Nat.add(n, 1n+k)), Word(1n+Nat.add(n, k)), z => word.cast(Nat.add(n, 1n+k), 1n+Nat.add(n, k), add_succ(n, k), z),
      Word.shl(Nat.add(n, 1n+k), Sd.Word.pad(n, 1n+k, w)),
      Word.shl.put(Nat.add(n, 1n+k), False{}, Sd.Word.pad(n, 1n+k, w)),
      Q.shl.put(Nat.add(n, 1n+k), Sd.Word.pad(n, 1n+k, w))),
    pad.shl.put(n, k, False{}, w))

def pad27.shl4(+w: Word(27n)) ->
  {U32.shln(U32{Sd.Word.pad(27n, 5n, w)}, 4n) == U32{Sd.Word.pad(31n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}})} : U32}:
  +e1: {Word.shl(32n, Sd.Word.pad(27n, 5n, w)) == Sd.Word.pad(28n, 4n, WCon{False{}, w}) : Word(32n)} =
    Equal.trans(Word(32n), Word.shl(32n, Sd.Word.pad(27n, 5n, w)),
      word.cast(32n, 32n, add_succ(27n, 4n), Word.shl(32n, Sd.Word.pad(27n, 5n, w))),
      Sd.Word.pad(28n, 4n, WCon{False{}, w}),
      Equal.sym(Word(32n), word.cast(32n, 32n, add_succ(27n, 4n), Word.shl(32n, Sd.Word.pad(27n, 5n, w))), Word.shl(32n, Sd.Word.pad(27n, 5n, w)),
        word.cast.refl(32n, add_succ(27n, 4n), Word.shl(32n, Sd.Word.pad(27n, 5n, w)))),
      pad.shl1(27n, 4n, w))
  +e2: {Word.shl(32n, Sd.Word.pad(28n, 4n, WCon{False{}, w})) == Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}}) : Word(32n)} =
    Equal.trans(Word(32n), Word.shl(32n, Sd.Word.pad(28n, 4n, WCon{False{}, w})),
      word.cast(32n, 32n, add_succ(28n, 3n), Word.shl(32n, Sd.Word.pad(28n, 4n, WCon{False{}, w}))),
      Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}}),
      Equal.sym(Word(32n), word.cast(32n, 32n, add_succ(28n, 3n), Word.shl(32n, Sd.Word.pad(28n, 4n, WCon{False{}, w}))), Word.shl(32n, Sd.Word.pad(28n, 4n, WCon{False{}, w})),
        word.cast.refl(32n, add_succ(28n, 3n), Word.shl(32n, Sd.Word.pad(28n, 4n, WCon{False{}, w})))),
      pad.shl1(28n, 3n, WCon{False{}, w}))
  +e3: {Word.shl(32n, Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}})) == Sd.Word.pad(30n, 2n, WCon{False{}, WCon{False{}, WCon{False{}, w}}}) : Word(32n)} =
    Equal.trans(Word(32n), Word.shl(32n, Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}})),
      word.cast(32n, 32n, add_succ(29n, 2n), Word.shl(32n, Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}}))),
      Sd.Word.pad(30n, 2n, WCon{False{}, WCon{False{}, WCon{False{}, w}}}),
      Equal.sym(Word(32n), word.cast(32n, 32n, add_succ(29n, 2n), Word.shl(32n, Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}}))), Word.shl(32n, Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}})),
        word.cast.refl(32n, add_succ(29n, 2n), Word.shl(32n, Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}})))),
      pad.shl1(29n, 2n, WCon{False{}, WCon{False{}, w}}))
  +e4: {Word.shl(32n, Sd.Word.pad(30n, 2n, WCon{False{}, WCon{False{}, WCon{False{}, w}}})) == Sd.Word.pad(31n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}) : Word(32n)} =
    Equal.trans(Word(32n), Word.shl(32n, Sd.Word.pad(30n, 2n, WCon{False{}, WCon{False{}, WCon{False{}, w}}})),
      word.cast(32n, 32n, add_succ(30n, 1n), Word.shl(32n, Sd.Word.pad(30n, 2n, WCon{False{}, WCon{False{}, WCon{False{}, w}}}))),
      Sd.Word.pad(31n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}),
      Equal.sym(Word(32n), word.cast(32n, 32n, add_succ(30n, 1n), Word.shl(32n, Sd.Word.pad(30n, 2n, WCon{False{}, WCon{False{}, WCon{False{}, w}}}))), Word.shl(32n, Sd.Word.pad(30n, 2n, WCon{False{}, WCon{False{}, WCon{False{}, w}}})),
        word.cast.refl(32n, add_succ(30n, 1n), Word.shl(32n, Sd.Word.pad(30n, 2n, WCon{False{}, WCon{False{}, WCon{False{}, w}}})))),
      pad.shl1(30n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, w}}}))
  Equal.cong(Word(32n), U32, z => U32{z},
    Word.shl(32n, Word.shl(32n, Word.shl(32n, Word.shl(32n, Sd.Word.pad(27n, 5n, w))))),
    Sd.Word.pad(31n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}),
    Equal.trans(Word(32n),
      Word.shl(32n, Word.shl(32n, Word.shl(32n, Word.shl(32n, Sd.Word.pad(27n, 5n, w))))),
      Word.shl(32n, Word.shl(32n, Word.shl(32n, Sd.Word.pad(28n, 4n, WCon{False{}, w})))),
      Sd.Word.pad(31n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}),
      Equal.cong(Word(32n), Word(32n), z => Word.shl(32n, Word.shl(32n, Word.shl(32n, z))), Word.shl(32n, Sd.Word.pad(27n, 5n, w)), Sd.Word.pad(28n, 4n, WCon{False{}, w}), e1),
      Equal.trans(Word(32n),
        Word.shl(32n, Word.shl(32n, Word.shl(32n, Sd.Word.pad(28n, 4n, WCon{False{}, w})))),
        Word.shl(32n, Word.shl(32n, Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}}))),
        Sd.Word.pad(31n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}),
        Equal.cong(Word(32n), Word(32n), z => Word.shl(32n, Word.shl(32n, z)), Word.shl(32n, Sd.Word.pad(28n, 4n, WCon{False{}, w})), Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}}), e2),
        Equal.trans(Word(32n),
          Word.shl(32n, Word.shl(32n, Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}}))),
          Word.shl(32n, Sd.Word.pad(30n, 2n, WCon{False{}, WCon{False{}, WCon{False{}, w}}})),
          Sd.Word.pad(31n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}),
          Equal.cong(Word(32n), Word(32n), z => Word.shl(32n, z), Word.shl(32n, Sd.Word.pad(29n, 3n, WCon{False{}, WCon{False{}, w}})), Sd.Word.pad(30n, 2n, WCon{False{}, WCon{False{}, WCon{False{}, w}}}), e3),
          e4))))

def pad31.add8(+w: Word(27n)) ->
  {U32.add(U32{Sd.Word.pad(31n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}})}, 8) ==
   U32{Sd.Word.pad(31n, 1n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}})} : U32}:
  Equal.cong(Word(28n), U32, z => U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, z}}}}},
    Word.adc(28n, Sd.Word.pad(27n, 1n, w), Word.zero(28n), False{}, False{}),
    Sd.Word.pad(27n, 1n, w),
    W.adc.zero(28n, Sd.Word.pad(27n, 1n, w)))

def carry_1m_pad31(+x: Word(31n)) -> {H.carry(1048576, U32{Sd.Word.pad(31n, 1n, x)}) == False{} : Bool}:
  +e1m: {H.bits(1048576) == Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(1048576)), WCon{False{}, WNil{}}) : Word(32n)} = {==}
  %Equal.sym(Word(32n), H.bits(1048576), Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(1048576)), WCon{False{}, WNil{}}), e1m) :
    {W.out(32n, _, Sd.Word.pad(31n, 1n, x), False{}, False{}) == False{} : Bool}
  %Ct.cat.zero_pad(31n, 1n, x) :
    {W.out(32n, Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(1048576)), WCon{False{}, WNil{}}), _, False{}, False{}) == False{} : Bool}
  XMm.out.msb_false(31n, Sd.Word.low(31n, 1n, H.bits(1048576)), x, False{})

def u32.fntab.ge_1m(+i: U32, +nf: Nat,
  +hi: {Nat.is_lt(U32.to_nat(i), nf) == True{} : Bool},
  +hnf: {N.fits(27n, nf) == True{} : Bool}) ->
  K.P2({U32.is_ge(U32.add(1048576, U32.shln(i, 4n)), 1048576) == True{} : Bool},
       {U32.is_ge(U32.add(1048576, U32.add(U32.shln(i, 4n), 8)), 1048576) == True{} : Bool}):
  +fi: {N.fits(27n, U32.to_nat(i)) == True{} : Bool} = N.fits.le(27n, U32.to_nat(i), nf, Ct.nat.lt.to_le(U32.to_nat(i), nf, hi), hnf)
  +w = N.from(27n, U32.to_nat(i))
  +ei: {i == U32{Sd.Word.pad(27n, 5n, w)} : U32} =
    Equal.trans(U32, i, U32.from_nat(U32.to_nat(i)), U32{Sd.Word.pad(27n, 5n, w)},
      Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, Op.u32.from_to_nat(i)),
      Equal.trans(U32, U32.from_nat(U32.to_nat(i)), U32{N.from(32n, U32.to_nat(i))}, U32{Sd.Word.pad(27n, 5n, w)},
        N.u32.from(U32.to_nat(i)),
        Equal.cong(Word(32n), U32, z => U32{z}, N.from(32n, U32.to_nat(i)), Sd.Word.pad(27n, 5n, w),
          Equal.sym(Word(32n), Sd.Word.pad(27n, 5n, w), N.from(32n, U32.to_nat(i)), N.pad(U32.to_nat(i), 27n, 5n, fi)))))
  +off = U32.shln(i, 4n)
  +x0: Word(31n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}
  +x1: Word(31n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}
  +eoff: {off == U32{Sd.Word.pad(31n, 1n, x0)} : U32} =
    Equal.trans(U32, off, U32.shln(U32{Sd.Word.pad(27n, 5n, w)}, 4n), U32{Sd.Word.pad(31n, 1n, x0)},
      Equal.cong(U32, U32, z => U32.shln(z, 4n), i, U32{Sd.Word.pad(27n, 5n, w)}, ei), pad27.shl4(w))
  +eoff8: {U32.add(off, 8) == U32{Sd.Word.pad(31n, 1n, x1)} : U32} =
    Equal.trans(U32, U32.add(off, 8), U32.add(U32{Sd.Word.pad(31n, 1n, x0)}, 8), U32{Sd.Word.pad(31n, 1n, x1)},
      Equal.cong(U32, U32, z => U32.add(z, 8), off, U32{Sd.Word.pad(31n, 1n, x0)}, eoff), pad31.add8(w))
  +hnc1: {H.carry(1048576, off) == False{} : Bool} =
    (%Equal.sym(U32, off, U32{Sd.Word.pad(31n, 1n, x0)}, eoff) : {H.carry(1048576, _) == False{} : Bool}; carry_1m_pad31(x0))
  +hnc2: {H.carry(1048576, U32.add(off, 8)) == False{} : Bool} =
    (%Equal.sym(U32, U32.add(off, 8), U32{Sd.Word.pad(31n, 1n, x1)}, eoff8) : {H.carry(1048576, _) == False{} : Bool}; carry_1m_pad31(x1))
  (XMm.u32.add.ge_l(1048576, off, hnc1), XMm.u32.add.ge_l(1048576, U32.add(off, 8), hnc2))

def slots_at.call_mem(+e: Mc.Env, +x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n),
  ss: List<&2, Sl.Slot>, +n: Nu.Nums, +va: Word(64n), +idx: U32, +nf: Nat,
  +hnf: {N.fits(27n, nf) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(U32.to_nat(idx), List.length(&2, Sl.Slot, ss)), nf) == True{} : Bool},
  +hc: CallMemEq(x0, x1, bound), hs: SlotsAt(e, x0, ss, n, va, idx)) ->
  SlotsAt(e, x1, ss, n, va, idx):
  match ss hle hs:
    case Nil{} _ _: Unit{}
    case Con{+s, +rest} hle0 p:
      (hf0, (hcs0, hsr)) = p
      +hinc_le: {Nat.is_le(1n+U32.to_nat(idx), nf) == True{} : Bool} =
        K.le.trans(1n+U32.to_nat(idx), Nat.add(U32.to_nat(idx), 1n+List.length(&2, Sl.Slot, rest)), nf,
          (%Equal.sym(Nat, Nat.add(U32.to_nat(idx), 1n+List.length(&2, Sl.Slot, rest)), 1n+Nat.add(U32.to_nat(idx), List.length(&2, Sl.Slot, rest)), K.add.succ(U32.to_nat(idx), List.length(&2, Sl.Slot, rest))) :
            {Nat.is_le(1n+U32.to_nat(idx), _) == True{} : Bool};
           K.le.add(U32.to_nat(idx), List.length(&2, Sl.Slot, rest))), hle0)
      +hlt_i: {Nat.is_lt(U32.to_nat(idx), nf) == True{} : Bool} = K.le.lt(U32.to_nat(idx), nf, hinc_le)
      +hge_pair = u32.fntab.ge_1m(idx, nf, hlt_i, hnf)
      +hge1 = K.p2.fst({U32.is_ge(U32.add(1048576, U32.shln(idx, 4n)), 1048576) == True{} : Bool}, {U32.is_ge(U32.add(1048576, U32.add(U32.shln(idx, 4n), 8)), 1048576) == True{} : Bool}, hge_pair)
      +hge2 = K.p2.snd({U32.is_ge(U32.add(1048576, U32.shln(idx, 4n)), 1048576) == True{} : Bool}, {U32.is_ge(U32.add(1048576, U32.add(U32.shln(idx, 4n), 8)), 1048576) == True{} : Bool}, hge_pair)
      +hfit_inc: {N.fits(32n, 1n+U32.to_nat(idx)) == True{} : Bool} =
        N.fits.le(32n, 1n+U32.to_nat(idx), nf, hinc_le, N.fits.more(27n, 5n, nf, hnf))
      +hle_next: {Nat.is_le(Nat.add(U32.to_nat(U32.inc(idx)), List.length(&2, Sl.Slot, rest)), nf) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), u32.inc.to_nat_of_fits(idx, hfit_inc)) : {Nat.is_le(Nat.add(_, List.length(&2, Sl.Slot, rest)), nf) == True{} : Bool};
         %K.add.succ(U32.to_nat(idx), List.length(&2, Sl.Slot, rest)) : {Nat.is_le(_, nf) == True{} : Bool}; hle0)
      +code_va = Word.add(64n, va, XW.U64.from_nat(16n))
      +next_va = Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), Lb.Slot.piece(s, n, Nil{}))))
      (call_mem.fn_entry(x0, x1, bound, idx, code_va, Lb.Slot.t_out(s), hge1, hge2, hf0, hc),
       (hcs0, slots_at.call_mem(e, x0, x1, bound, rest, n, next_va, U32.inc(idx), nf, hnf, hle_next, hc, hsr)))

def slots_at.with_env(+e1: Mc.Env, +e2: Mc.Env, +xb: XM.Bytes, ss: List<&2, Sl.Slot>, +n: Nu.Nums, +va: Word(64n), +idx: U32,
  +ebss: {Mc.Env.bss(e2) == Mc.Env.bss(e1) : U32},
  +elo: {Mc.Env.lo(e2) == Mc.Env.lo(e1) : U32},
  +ehi: {Mc.Env.hi(e2) == Mc.Env.hi(e1) : U32},
  +em0: {Mc.Env.m0(e2) == Mc.Env.m0(e1) : XM.Bytes},
  hs: SlotsAt(e1, xb, ss, n, va, idx)) ->
  SlotsAt(e2, xb, ss, n, va, idx):
  match ss hs:
    case Nil{} _: Unit{}
    case Con{+s, +rest} p:
      (hf0, (hcs0, hsr)) = p
      +code_va = Word.add(64n, va, XW.U64.from_nat(16n))
      +next_va = Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), Lb.Slot.piece(s, n, Nil{}))))
      +hcs2: Mc.CodeSpan(Slot.code(s, n), Mc.Env.bss(e2), Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), code_va) =
        (%Equal.sym(U32, Mc.Env.bss(e2), Mc.Env.bss(e1), ebss) : Mc.CodeSpan(Slot.code(s, n), _, Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), code_va);
         %Equal.sym(U32, Mc.Env.lo(e2), Mc.Env.lo(e1), elo) : Mc.CodeSpan(Slot.code(s, n), Mc.Env.bss(e1), _, Mc.Env.hi(e2), Mc.Env.m0(e2), code_va);
         %Equal.sym(U32, Mc.Env.hi(e2), Mc.Env.hi(e1), ehi) : Mc.CodeSpan(Slot.code(s, n), Mc.Env.bss(e1), Mc.Env.lo(e1), _, Mc.Env.m0(e2), code_va);
         %Equal.sym(XM.Bytes, Mc.Env.m0(e2), Mc.Env.m0(e1), em0) : Mc.CodeSpan(Slot.code(s, n), Mc.Env.bss(e1), Mc.Env.lo(e1), Mc.Env.hi(e1), _, code_va); hcs0)
      (hf0, (hcs2, slots_at.with_env(e1, e2, xb, rest, n, next_va, U32.inc(idx), ebss, elo, ehi, em0, hsr)))

def slots_at.get(+e: Mc.Env, +xb: XM.Bytes, ss: List<&2, Sl.Slot>, i: Nat, +s: Sl.Slot, +n: Nu.Nums, +va: Word(64n), +idx: U32,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(idx), i)) == True{} : Bool},
  hat: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>},
  hs: SlotsAt(e, xb, ss, n, va, idx)) ->
  Sigma<&2, &2, Word(64n), code_va =>
    K.P2(Iv.FnEntry(xb, U32.from_nat(Nat.add(U32.to_nat(idx), i)), code_va, Lb.Slot.t_out(s)),
         Mc.CodeSpan(Slot.code(s, n), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), code_va))>:
  match ss i hat hs:
    case Nil{} _ h _:
      K.none.some(Sl.Slot, Sigma<&2, &2, Word(64n), code_va => K.P2(Iv.FnEntry(xb, U32.from_nat(Nat.add(U32.to_nat(idx), i)), code_va, Lb.Slot.t_out(s)), Mc.CodeSpan(Slot.code(s, n), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), code_va))>, s, h)
    case Con{+t, +rest} 0n h p:
      (hf0, (hcs0, _)) = p
      +ets: {t == s : Sl.Slot} = K.some.inj(Sl.Slot, t, s, h)
      +eidx: {U32.from_nat(Nat.add(U32.to_nat(idx), 0n)) == idx : U32} =
        Equal.trans(U32, U32.from_nat(Nat.add(U32.to_nat(idx), 0n)), U32.from_nat(U32.to_nat(idx)), idx,
          Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(U32.to_nat(idx), 0n), U32.to_nat(idx), K.add.zero(U32.to_nat(idx))),
          Op.u32.from_to_nat(idx))
      +code_va = Word.add(64n, va, XW.U64.from_nat(16n))
      (code_va,
       ((%Equal.sym(U32, U32.from_nat(Nat.add(U32.to_nat(idx), 0n)), idx, eidx) : Iv.FnEntry(xb, _, code_va, Lb.Slot.t_out(s));
         %ets : Iv.FnEntry(xb, idx, code_va, Lb.Slot.t_out(_)); hf0),
        (%ets : Mc.CodeSpan(Slot.code(_, n), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), code_va); hcs0)))
    case Con{+t, +rest} 1n++j h p:
      (_, (_, hsr)) = p
      +hinc_le: {Nat.is_le(1n+U32.to_nat(idx), Nat.add(U32.to_nat(idx), 1n+j)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(U32.to_nat(idx), 1n+j), 1n+Nat.add(U32.to_nat(idx), j), K.add.succ(U32.to_nat(idx), j)) :
          {Nat.is_le(1n+U32.to_nat(idx), _) == True{} : Bool}; K.le.add(U32.to_nat(idx), j))
      +hfit_inc: {N.fits(32n, 1n+U32.to_nat(idx)) == True{} : Bool} =
        N.fits.le(32n, 1n+U32.to_nat(idx), Nat.add(U32.to_nat(idx), 1n+j), hinc_le, hfit)
      +esum: {Nat.add(U32.to_nat(U32.inc(idx)), j) == Nat.add(U32.to_nat(idx), 1n+j) : Nat} =
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(idx)), j), 1n+Nat.add(U32.to_nat(idx), j), Nat.add(U32.to_nat(idx), 1n+j),
          Equal.cong(Nat, Nat, z => Nat.add(z, j), U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), u32.inc.to_nat_of_fits(idx, hfit_inc)),
          Equal.sym(Nat, Nat.add(U32.to_nat(idx), 1n+j), 1n+Nat.add(U32.to_nat(idx), j), K.add.succ(U32.to_nat(idx), j)))
      +next_va = Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), Lb.Slot.piece(t, n, Nil{}))))
      %esum : Sigma<&2, &2, Word(64n), code_va => K.P2(Iv.FnEntry(xb, U32.from_nat(_), code_va, Lb.Slot.t_out(s)), Mc.CodeSpan(Slot.code(s, n), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), code_va))>
      slots_at.get(e, xb, rest, j, s, n, next_va, U32.inc(idx),
        (%Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(idx)), j), Nat.add(U32.to_nat(idx), 1n+j), esum) : {N.fits(32n, _) == True{} : Bool}; hfit), h, hsr)

# SlotInv & SlotsInv: per-slot static guarantees
def Body.ctx(b: Em.Body) -> Ob.Ctx:
  match b:
    case Em.Body{t, ls, xs}:
      +p = Ob.Body.arity(t)
      Ob.Ctx{Ob.Locals.total(p, ls), Ob.Spills.of(Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})))}

def Body.xs(b: Em.Body) -> List<&2, Em.Instr>:
  match b:
    case Em.Body{_, _, xs}: xs

def Body.t(b: Em.Body) -> U32:
  match b:
    case Em.Body{t, _, _}: t

def Body.ls(b: Em.Body) -> Maybe<&2, U32>:
  match b:
    case Em.Body{_, ls, _}: ls

def SlotInv(s: Sl.Slot, +n: Nu.Nums, +cn: V.Cn) -> Data:
  match s:
    case Sl.Slot.empty{}: Unit
    case +s0:
      +b = Sl.Slot.body(s0)
      +ctx = Body.ctx(b)
      K.P2({Sl.Body.ps_ok(b) == True{} : Bool},
      K.P2({Mv.Fn.valid(Lo.Low.fn(b, n), cn) == True{} : Bool},
      K.P2({DefInit(Body.xs(b), Slot.init_mask(s0)) == True{} : Bool},
      K.P2({CallArityOk(Body.xs(b), n, cn) == True{} : Bool},
      K.P2({H.carry(Op.Ctx.m(ctx), Op.Ctx.sp(ctx)) == False{} : Bool},
      K.P2({U32.is_lt(U32.add(Op.Ctx.m(ctx), Op.Ctx.sp(ctx)), 4294967294) == True{} : Bool},
      K.P2({U32.is_lt(Op.Ctx.m(ctx), 4294967294) == True{} : Bool},
           {U32.to_nat(Op.Ctx.m(ctx)) == Nat.add(U32.to_nat(Ob.Body.arity(Body.t(b))), Mv.Locals.count(Body.ls(b))) : Nat})))))))

def SlotsInv(ss: List<&2, Sl.Slot>, +n: Nu.Nums, +cn: V.Cn) -> Data:
  match ss:
    case Nil{}: Unit
    case Con{s, rest}: K.P2(SlotInv(s, n, cn), SlotsInv(rest, n, cn))

def slots_inv.get(ss: List<&2, Sl.Slot>, i: Nat, +s: Sl.Slot, +n: Nu.Nums, +cn: V.Cn,
  hat: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}, hi: SlotsInv(ss, n, cn)) -> SlotInv(s, n, cn):
  match ss i hat hi:
    case Nil{} _ h _: K.none.some(Sl.Slot, SlotInv(s, n, cn), s, h)
    case Con{+t, _} 0n h p:
      (h0, _) = p
      %K.some.inj(Sl.Slot, t, s, h) : SlotInv(_, n, cn)
      h0
    case Con{_, +rest} 1n+j h p:
      (_, hr) = p
      slots_inv.get(rest, j, s, n, cn, h, hr)

# FnWorld: everything x86_step and x86_sim need about the compiled program
def FnWorld(+e: Mc.Env, +xb: XM.Bytes, +ss: List<&2, Sl.Slot>, +n: Nu.Nums,
  +w: Nat, +a: Nat, +r: Nat, +ns: Bs()) -> Data:
  +gs = Sl.Slots.fns(ss, n)
  +cn = Va.Cn(w, gs, a, r, ns)
  +nf = U32.from_nat(List.length(&2, Sl.Slot, ss))
  K.P2({N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  K.P2({Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  K.P2({U32.is_le(1048576, Mc.Env.bss(e)) == True{} : Bool},
  K.P2({U32.is_le(Md.Bss.memsz(nf), Mc.Env.bss(e)) == True{} : Bool},
  K.P2({XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  K.P2({St.Bytes.load64(xb, H.W64(256, 96)) == St.Grow.va() : Word(64n)},
  K.P2({St.Bytes.load64(xb, H.W64(256, 104)) == St.FlatGrow.va() : Word(64n)},
  K.P2(Mc.CodeSpan(Ct.Grow.bytes(False{}), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), St.Grow.va()),
  K.P2(Mc.CodeSpan(Ct.Grow.bytes(True{}), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), St.FlatGrow.va()),
  K.P2(SlotsAt(e, xb, ss, n, St.Slots.va(), 0),
  K.P2(SlotsInv(ss, n, cn),
       {InW.Mod.fine(Mp.Mod(w, gs, a, r, ns)) == True{} : Bool})))))))))))

def fn_world.call_mem(+e: Mc.Env, +x0: XM.Bytes, +x1: XM.Bytes, +bound: Word(64n),
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(),
  +hc: CallMemEq(x0, x1, bound), fw: FnWorld(e, x0, ss, n, w, a, r, ns)) ->
  FnWorld(e, x1, ss, n, w, a, r, ns):
  (+hnf, (hw, (hb1, (hb2, (hcode, (hp0, (hp1, (hg0, (hg1, (hsat, (hsinv, hfine))))))))))) = fw
  +hp0_2 = Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 96)), St.Bytes.load64(x0, H.W64(256, 96)), St.Grow.va(),
    call_mem.load64_ro_data(x0, x1, bound, 96, ({==}, ({==}, {==})), {==}, {==}, hc), hp0)
  +hp1_2 = Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 104)), St.Bytes.load64(x0, H.W64(256, 104)), St.FlatGrow.va(),
    call_mem.load64_ro_data(x0, x1, bound, 104, ({==}, ({==}, {==})), {==}, {==}, hc), hp1)
  (hnf, (hw, (hb1, (hb2, (hcode, (hp0_2, (hp1_2, (hg0, (hg1,
    (slots_at.call_mem(e, x0, x1, bound, ss, n, St.Slots.va(), 0, List.length(&2, Sl.Slot, ss), hnf, K.le.refl(List.length(&2, Sl.Slot, ss)), hc, hsat),
     (hsinv, hfine)))))))))))

def fn_world.with_env(+e1: Mc.Env, +e2: Mc.Env, +xb: XM.Bytes,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(),
  +ebss: {Mc.Env.bss(e2) == Mc.Env.bss(e1) : U32},
  +elo: {Mc.Env.lo(e2) == Mc.Env.lo(e1) : U32},
  +ehi: {Mc.Env.hi(e2) == Mc.Env.hi(e1) : U32},
  +em0: {Mc.Env.m0(e2) == Mc.Env.m0(e1) : XM.Bytes},
  fw: FnWorld(e1, xb, ss, n, w, a, r, ns)) ->
  FnWorld(e2, xb, ss, n, w, a, r, ns):
  (hnf, (hw, (hb1, (hb2, (hcode, (hp0, (hp1, (hg0, (hg1, (hsat, (hsinv, hfine))))))))))) = fw
  +nf = U32.from_nat(List.length(&2, Sl.Slot, ss))
  +hb1_2: {U32.is_le(1048576, Mc.Env.bss(e2)) == True{} : Bool} =
    (%Equal.sym(U32, Mc.Env.bss(e2), Mc.Env.bss(e1), ebss) : {U32.is_le(1048576, _) == True{} : Bool}; hb1)
  +hb2_2: {U32.is_le(Md.Bss.memsz(nf), Mc.Env.bss(e2)) == True{} : Bool} =
    (%Equal.sym(U32, Mc.Env.bss(e2), Mc.Env.bss(e1), ebss) : {U32.is_le(Md.Bss.memsz(nf), _) == True{} : Bool}; hb2)
  +hcode_2: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e2), Mc.Env.lo(e2)))), St.Data.va()) == True{} : Bool} =
    (%Equal.sym(U32, Mc.Env.hi(e2), Mc.Env.hi(e1), ehi) : {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(_, Mc.Env.lo(e2)))), St.Data.va()) == True{} : Bool};
     %Equal.sym(U32, Mc.Env.lo(e2), Mc.Env.lo(e1), elo) : {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e1), _))), St.Data.va()) == True{} : Bool}; hcode)
  +hg0_2: Mc.CodeSpan(Ct.Grow.bytes(False{}), Mc.Env.bss(e2), Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), St.Grow.va()) =
    (%Equal.sym(U32, Mc.Env.bss(e2), Mc.Env.bss(e1), ebss) : Mc.CodeSpan(Ct.Grow.bytes(False{}), _, Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), St.Grow.va());
     %Equal.sym(U32, Mc.Env.lo(e2), Mc.Env.lo(e1), elo) : Mc.CodeSpan(Ct.Grow.bytes(False{}), Mc.Env.bss(e1), _, Mc.Env.hi(e2), Mc.Env.m0(e2), St.Grow.va());
     %Equal.sym(U32, Mc.Env.hi(e2), Mc.Env.hi(e1), ehi) : Mc.CodeSpan(Ct.Grow.bytes(False{}), Mc.Env.bss(e1), Mc.Env.lo(e1), _, Mc.Env.m0(e2), St.Grow.va());
     %Equal.sym(XM.Bytes, Mc.Env.m0(e2), Mc.Env.m0(e1), em0) : Mc.CodeSpan(Ct.Grow.bytes(False{}), Mc.Env.bss(e1), Mc.Env.lo(e1), Mc.Env.hi(e1), _, St.Grow.va()); hg0)
  +hg1_2: Mc.CodeSpan(Ct.Grow.bytes(True{}), Mc.Env.bss(e2), Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), St.FlatGrow.va()) =
    (%Equal.sym(U32, Mc.Env.bss(e2), Mc.Env.bss(e1), ebss) : Mc.CodeSpan(Ct.Grow.bytes(True{}), _, Mc.Env.lo(e2), Mc.Env.hi(e2), Mc.Env.m0(e2), St.FlatGrow.va());
     %Equal.sym(U32, Mc.Env.lo(e2), Mc.Env.lo(e1), elo) : Mc.CodeSpan(Ct.Grow.bytes(True{}), Mc.Env.bss(e1), _, Mc.Env.hi(e2), Mc.Env.m0(e2), St.FlatGrow.va());
     %Equal.sym(U32, Mc.Env.hi(e2), Mc.Env.hi(e1), ehi) : Mc.CodeSpan(Ct.Grow.bytes(True{}), Mc.Env.bss(e1), Mc.Env.lo(e1), _, Mc.Env.m0(e2), St.FlatGrow.va());
     %Equal.sym(XM.Bytes, Mc.Env.m0(e2), Mc.Env.m0(e1), em0) : Mc.CodeSpan(Ct.Grow.bytes(True{}), Mc.Env.bss(e1), Mc.Env.lo(e1), Mc.Env.hi(e1), _, St.FlatGrow.va()); hg1)
  (hnf, (hw, (hb1_2, (hb2_2, (hcode_2, (hp0, (hp1, (hg0_2, (hg1_2, (slots_at.with_env(e1, e2, xb, ss, n, St.Slots.va(), 0, ebss, elo, ehi, em0, hsat), (hsinv, hfine)))))))))))
